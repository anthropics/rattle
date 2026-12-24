#requires -Version 7.4
# Build the original libraries in dependency order. A common prefix lets
# related compiler tests share cached layers and translation fragments.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)]
    [ValidateSet('expansion','types','traits','layout',IgnoreCase=$false)][string]$Crate,
    [string]$Checker,
    [ValidateRange(1,64)][int]$MemoryGiB = 8,
    [ValidateRange(1,100000000)][int]$ArenaNodes = 14000000,
    [string]$StageCache,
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
    $sizes = @{ types=160 }
    $edges = @{ app=@('std','types') }
    if ($Crate -eq 'traits') {
        $labels += 'compiler/traits'
        $sizes.traits = 120
        $edges.app += 'traits'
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
    -Staged -StageCache $StageCache -StreamBatches -BatchSize $sizes -ArenaNodes $ArenaNodes `
    -StackReserveMiB 32 -Optimization 0 -Run:(!$MirOnly) -MirOnly:$MirOnly
if ($MirOnly) { return $built }
Test-BootstrapProgram $built $Crate $root
