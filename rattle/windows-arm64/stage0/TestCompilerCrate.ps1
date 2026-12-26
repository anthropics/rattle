#requires -Version 7.4
# Build the original libraries in dependency order. A common prefix lets
# related compiler tests share cached layers and translation fragments.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)]
    [ValidateSet('expansion','types','traits','layout','foreign','field_order','resolve','typeck','compile','driver','lower','borrowck',IgnoreCase=$false)][string]$Crate,
    [string]$Checker,
    [string]$Emitter,
    [ValidateRange(1,64)][int]$MemoryGiB = 8,
    [ValidateRange(1,100000000)][int]$ArenaNodes = 14000000,
    [string]$StageCache,
    [string]$ModuleCache,
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1,
    [ValidateRange(0,3)][int]$Optimization = 0,
    [switch]$MirOnly
)
# This one is there to compile the compiler, so its speed matters.
if ($Crate -ceq 'driver' -and !$PSBoundParameters.ContainsKey('Optimization')) { $Optimization = 1 }
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
if (!$PSBoundParameters.ContainsKey('ArenaNodes')) {
    if ($Crate -in 'compile','driver') { $ArenaNodes = 48000000 }
    elseif ($Crate -in 'resolve','typeck') { $ArenaNodes = 28000000 }
}
$win = (Resolve-Path "$PSScriptRoot/..").Path
$rattle = (Resolve-Path "$win/..").Path
. "$PSScriptRoot/BootstrapGraph.ps1"
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/$Crate tests $([guid]::NewGuid())").FullName
Write-Host "Compiler build directory $root"
if ($Crate -eq 'layout') {
    $labels = @('compiler/encoding','compiler/backend/abi/layout')
    $sizes = @{ mir=160; layout=120 }
    $edges = @{ app=@('std','mir','layout','limits') }
} elseif ($Crate -eq 'expansion') {
    $labels = @('compiler/syntax','compiler/syntax/expand:expansion')
    $sizes = @{ syntax=160; encoding=300; expansion=120 }
    $edges = @{ app=@('std','base','limits','syntax','expansion') }
} else {
    $labels = @('compiler/encoding','compiler/pool/parallel','compiler/types')
    $sizes = @{ types=80 }
    $edges = @{ app=@('std','types') }
    if ($Crate -eq 'traits') {
        $labels += 'compiler/traits'
        $sizes.traits = 120
        $edges.app += 'traits'
    } elseif ($Crate -in 'foreign','field_order','resolve','typeck','compile','driver','lower','borrowck') {
        $labels += 'compiler/backend/abi/ffi/foreign'
        $sizes.mir = 160
        $sizes.foreign = 100
        $edges.app += 'base'
        if ($Crate -notin 'compile','driver') { $edges.app += $Crate }
        if ($Crate -in 'field_order','resolve','typeck','compile','driver') {
            $labels += 'compiler/lower/order:field_order'
            $sizes.layout = 120
            $sizes.field_order = 90
        }
        if ($Crate -in 'lower','borrowck') {
            $labels += 'compiler/backend/object','compiler/body','compiler/known',"compiler/$Crate"
            $sizes.body = 140
            $sizes.known = 120
        }
        if ($Crate -eq 'borrowck') {
            $sizes.borrowck = 80
            $edges.app += 'body'
        }
        if ($Crate -eq 'lower') {
            $sizes.lower = 100
            $edges.app += 'body','known','mir','encoding'
        }
        if ($Crate -in 'resolve','typeck','compile','driver') {
            $labels += 'compiler/syntax','compiler/syntax/expand:expansion','compiler/traits','compiler/resolve'
            $sizes.syntax = 160
            $sizes.expansion = 120
            $sizes.traits = 120
            $sizes.resolve = 80
            $edges.app += 'pool','syntax'
            if ($Crate -in 'typeck','compile','driver') {
                $labels += 'compiler/typeck'
                $sizes.typeck = 80
                $edges.app += 'resolve','traits'
            }
            if ($Crate -in 'compile','driver') {
                $labels += 'compiler/elaborate','compiler/lower','compiler/borrowck'
                $sizes.body = 120
                $sizes.held = 80
                $sizes.elaborate = 80
                $sizes.object = 120
                $sizes.known = 120
                $sizes.lower = 100
                $sizes.borrowck = 80
                $edges.app += 'typeck','elaborate','borrowck','known','lower','mir','encoding'
            }
            if ($Crate -eq 'driver') {
                # Continue the compile build's order so that its cached
                # libraries also serve this one.
                $labels += 'compiler/engine','compiler/types/lang_items','compiler/driver/files',
                    'compiler/interpreter','compiler/backend/bodies:mir_library','compiler/driver'
                foreach ($name in 'engine','lang_items','files','interpreter','mir_library','codegen') { $sizes[$name] = 80 }
                $sizes.driver = 60
                $edges.app += 'engine','files','limits','mir_library','driver'
            }
        }
    }
}
$split = @()
$groups = @{}
if ($Crate -in 'resolve','typeck','compile','driver') {
    $split = @('resolve')
    # The first nine items include the three crate attributes. Keep
    # the large scope module separate and resolve imports at the end.
    $groups.resolve = @(9,3,3,1)
    if ($Crate -in 'typeck','compile','driver') {
        $split += 'typeck'
        $groups.typeck = @(4)
    }
    if ($Crate -in 'compile','driver') {
        $split += 'elaborate','borrowck'
        $groups.elaborate = @(14,14)
    }
    if ($Crate -eq 'driver') {
        $split += 'interpreter','codegen','mir_library','driver'
        $groups.driver = @(14,14)
    }
}
$replaced = Get-ReplacedDependencies
$ordered = [ordered]@{}
foreach ($label in $labels) {
    foreach ($dep in Get-BootstrapGraph $label $replaced) { $ordered[$dep.Label] = $dep }
}
$libraries = foreach ($dep in $ordered.Values) {
    # The Windows runtime supplies core, std and their dependencies.
    if ($dep.Label -like 'library/*') { continue }
    $name = $dep.Name
    if ($edges.ContainsKey($name)) { throw "Repeated compiler crate name $name." }
    if ($dep.Label -eq 'compiler/pool') {
        New-SingleThreadPool "$root/pool"
        $edges.pool = @('std')
    } elseif ($dep.Label -eq 'compiler/backend/codegen') {
        New-WindowsCodegen "$root/codegen"
        $edges.codegen = @($dep.Dependencies | Where-Object { $_ -ne 'library/core' } | ForEach-Object { ($_ -split '[:/]')[-1] })
    } else {
        $lacks = $name -cin 'interpreter','mir_library','driver'
        if ($lacks -and !$edges.ContainsKey('more')) {
            Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/more" -Destination "$root/more" -Recurse -Exclude '*.rs'
            $edges.more = @('std')
            "$root/more"
        }
        Copy-CompilerCrate ($dep.Label.Split(':')[0].Substring('compiler/'.Length)) "$root/$name"
        if ($dep.Label -eq 'compiler/traits/held') {
            # Adapt only the unavailable standard-library import. All the
            # solver's queue operations still use a greatest-first binary heap.
            $rules = "$root/held/rules.rt"
            $text = [IO.File]::ReadAllText($rules)
            $import = 'use std::collections::{BinaryHeap, HashMap};'
            if (!$text.Contains($import)) { throw 'Unexpected held imports.' }
            [IO.File]::WriteAllText($rules, $text.Replace($import, "use std::collections::HashMap;`nuse crate::heap::BinaryHeap;"))
            [IO.File]::AppendAllText("$root/held/lib.rt", "`nmod heap;`n")
            Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/heap.rt" -Destination "$root/held/heap.rt"
        }
        $edges[$name] = @($dep.Dependencies | ForEach-Object {
            if ($_ -notlike 'library/*' -or $_ -eq 'library/std') { ($_ -split '[:/]')[-1] }
        })
        if ($lacks) {
            $edges[$name] += 'more'
            switch ($name) {
                interpreter { Update-Interpreter "$root/$name" }
                driver { Update-Driver "$root/$name" }
                default { Add-MissingLibrary "$root/$name" }
            }
        }
    }
}
$program = switch ($Crate) { compile { 'rattle-compile' } driver { 'rattle-build' } default { $Crate } }
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/$program.rt" -Library $libraries -Dependencies $edges `
    -Backend LLVM -Runtime -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB `
    -Staged -StageCache $StageCache -StreamBatches -InParts:($Crate -ceq 'driver') -BatchesPerCheck $BatchesPerCheck -BatchSize $sizes -ArenaNodes $ArenaNodes `
    -ModuleCache $ModuleCache -SplitNames $split -DeclarationGroups $groups `
    -StackReserveMiB 32 -Optimization $Optimization -Run:(!$MirOnly -and $Crate -notin 'compile','driver') -MirOnly:$MirOnly
if ($MirOnly -or $Crate -in 'compile','driver') { return $built }
Test-BootstrapProgram $built $Crate $root
if ($Crate -eq 'lower') {
    foreach ($level in 0,2) {
        & "$root/check$level.exe" "$root/typed$level.rmi"
        if ($LASTEXITCODE -ne 42) { throw "Writing lowered MIR at -O$level failed ($LASTEXITCODE)." }
    }
    if ((Get-FileHash "$root/typed0.rmi").Hash -cne (Get-FileHash "$root/typed2.rmi").Hash) {
        throw 'Lowering produced different packed MIR at the two optimization levels.'
    }
    if (!$Emitter) {
        . "$win/Tools.ps1"
        $Emitter = Get-PackagedTool rattle-arm64
    }
    if ($Emitter) {
        $programs = foreach ($level in 0,2) {
            $program = & "$win/CompileArm64.ps1" "$root/typed$level.rmi" -Directory "$root/native$level" `
                -Checker $Checker -Emitter $Emitter -Run
            if ($program.NativeExit -ne 42 -or $program.ModelExit -ne 42) {
                throw "Incorrect lowered program result at -O$level."
            }
            $program
        }
        foreach ($kind in 'Object','Executable') {
            if ((Get-FileHash $programs[0].$kind).Hash -cne (Get-FileHash $programs[1].$kind).Hash) {
                throw "Different $kind from the two lowering builds."
            }
        }
        $programs[1]
    }
}
