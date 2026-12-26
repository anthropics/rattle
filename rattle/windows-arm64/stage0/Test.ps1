#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [switch]$Smoke)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$driver = "$win/Stage0.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/tests $([guid]::NewGuid())").FullName
function Test-Program([string]$File, [int]$Expected) {
    $base = [IO.Path]::GetFileNameWithoutExtension($File)
    $built = & $driver -Source $File -Run -Directory "$root/$base" -Checker $Checker
    if ($built.Target -cne 'aarch64-windows' -or
        $built.NativeExit -ne $Expected -or $built.ModelExit -ne $Expected) {
        throw "$base did not return $Expected."
    }
    Write-Host "$base returned $Expected on Windows and the ARM64 model."
    [IO.File]::ReadAllText($built.Mir)
}
$mir = Test-Program "$win/examples/stage0.rt" 42
foreach ($operation in '-- target aarch64-windows','M.call','M.loop','M.cond','M.exit','M.with_storage','M.binary','M.mul') {
    if (!$mir.Contains($operation)) { throw "Missing $operation in the reference MIR." }
}
if ($Smoke) { return }
$null = Test-Program "$win/examples/answer.rt" 42

function Test-Rejection([string]$Name,[string]$Body,[string]$Expected) {
    $file = "$root/$Name.rt"
    [IO.File]::WriteAllText($file,"fn main() -> u8 { $Body }")
    try { & $driver -Source $file -Run -Directory "$root/$Name" -Checker $Checker | Out-Null }
    catch {
        if ($_.Exception.Message -notlike $Expected) { throw }
        if (Test-Path -LiteralPath "$root/$Name/$Name.exe") { throw "Published invalid executable for $Name." }
        Write-Host "$Name rejected as expected."
        return
    }
    throw "Accepted $Name."
}
Test-Rejection types 'true' 'Reference front end rejected*invalid*mismatched types*'
Test-Rejection unsupported 'let x: u8 = 84; x / 2' 'Unsupported MIR: bad_operator*'
$only = & $driver -Source "$root/unsupported.rt" -Directory "$root/mir only" -MirOnly -Checker $Checker
if (![IO.File]::ReadAllText($only.Mir).Contains('M.div') -or (Test-Path "$root/mir only/entry.s")) {
    throw 'Expected an inspectable MIR function with division and no assembly.'
}
Test-Rejection overflow 'let x: u8 = 255; x + 1' 'Machine fault*'
Test-Rejection underflow 'let x: u8 = 1; x - 2' 'Machine fault*'
Test-Rejection syntax 'let a: u8 = ;' 'Reference front end rejected*invalid*'
Write-Host 'Stage 0 reference MIR, Windows ARM64 and rejection tests passed.'
