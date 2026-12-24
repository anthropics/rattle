#requires -Version 7.4
# Build the original libraries in dependency order. A common prefix lets
# related compiler tests share cached layers and translation fragments.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)]
    [ValidateSet('expansion','types','traits','layout','foreign','field_order','resolve','typeck','lower','borrowck',IgnoreCase=$false)][string]$Crate,
    [string]$Checker,
    [string]$Emitter,
    [ValidateRange(1,64)][int]$MemoryGiB = 8,
    [ValidateRange(1,100000000)][int]$ArenaNodes = 14000000,
    [string]$StageCache,
    [string]$ModuleCache,
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1,
    [switch]$MirOnly
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$rattle = (Resolve-Path "$win/..").Path
. "$PSScriptRoot/BootstrapGraph.ps1"
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/$Crate tests $([guid]::NewGuid())").FullName
Write-Host "Compiler $Crate test directory $root"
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
    } elseif ($Crate -in 'foreign','field_order','resolve','typeck','lower','borrowck') {
        $labels += 'compiler/backend/abi/ffi/foreign'
        $sizes.mir = 160
        $sizes.foreign = 100
        $edges.app += 'base',$Crate
        if ($Crate -in 'field_order','resolve','typeck') {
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
        if ($Crate -in 'resolve','typeck') {
            $labels += 'compiler/syntax','compiler/syntax/expand:expansion','compiler/traits','compiler/resolve'
            $sizes.syntax = 160
            $sizes.expansion = 120
            $sizes.traits = 120
            $sizes.resolve = 80
            $edges.app += 'pool','syntax'
            if ($Crate -eq 'typeck') {
                $labels += 'compiler/typeck'
                $sizes.typeck = 80
                $edges.app += 'resolve','traits'
            }
        }
    }
}
$split = @()
$groups = @{}
if ($Crate -in 'resolve','typeck') {
    $split = @('resolve')
    # The first nine items include the three crate attributes. Keep
    # the large scope module separate and resolve imports at the end.
    $groups.resolve = @(9,3,3,1)
    if ($Crate -eq 'typeck') {
        $split += 'typeck'
        $groups.typeck = @(4)
    }
}
$ordered = [ordered]@{}
foreach ($label in $labels) {
    foreach ($dep in Get-BootstrapGraph $label) { $ordered[$dep.Label] = $dep }
}
$libraries = foreach ($dep in $ordered.Values) {
    # The Windows runtime supplies core, std and their dependencies.
    if ($dep.Label -like 'library/*') { continue }
    $name = $dep.Name
    if ($edges.ContainsKey($name)) { throw "Repeated compiler crate name $name." }
    if ($dep.Label -eq 'compiler/pool') {
        New-SingleThreadPool "$root/pool"
        $edges.pool = @('std')
    } else {
        Copy-CompilerCrate ($dep.Label.Split(':')[0].Substring('compiler/'.Length)) "$root/$name"
        $edges[$name] = @($dep.Dependencies | ForEach-Object {
            if ($_ -notlike 'library/*' -or $_ -eq 'library/std') { ($_ -split '[:/]')[-1] }
        })
    }
}
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/$Crate.rt" -Library $libraries -Dependencies $edges `
    -Backend LLVM -Runtime -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB `
    -Staged -StageCache $StageCache -StreamBatches -BatchesPerCheck $BatchesPerCheck -BatchSize $sizes -ArenaNodes $ArenaNodes `
    -ModuleCache $ModuleCache -SplitNames $split -DeclarationGroups $groups `
    -StackReserveMiB 32 -Optimization 0 -Run:(!$MirOnly) -MirOnly:$MirOnly
if ($MirOnly) { return $built }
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
