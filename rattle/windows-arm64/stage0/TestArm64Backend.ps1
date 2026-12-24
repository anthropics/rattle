#requires -Version 7.4
[CmdletBinding()]
param([string]$Emitter, [string]$Checker, [string]$StageCache, [switch]$Smoke)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$win/Tools.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/backend tests $([guid]::NewGuid())").FullName
if (!$Emitter) { $Emitter = Get-PackagedTool rattle-arm64 }
$checked = @()
if (!$Emitter) {
    $build = & "$PSScriptRoot/BuildArm64Backend.ps1" -Checker $Checker -StageCache $StageCache
    $Emitter = $build.Executable
    foreach ($level in 0,2) {
        $path = "$root/check$level.exe"
        New-BootstrapTestExecutable $build 'huffman/checked.c' checked_entry $level $path
        $checked += $path
    }
}
function Get-Section([string]$Path, [string]$Name) {
    $data = [IO.File]::ReadAllBytes($Path)
    $pe = [BitConverter]::ToInt32($data,60)
    $count = [BitConverter]::ToUInt16($data,$pe + 6)
    for ($i=0; $i -lt $count; $i++) {
        $at = $pe + 264 + 40 * $i
        if ([Text.Encoding]::ASCII.GetString($data,$at,8).TrimEnd([char]0) -cne $Name) { continue }
        $length = [BitConverter]::ToInt32($data,$at + 8)
        $file = [BitConverter]::ToInt32($data,$at + 20)
        return [Convert]::ToHexString($data,$file,$length)
    }
    throw "Missing $Name section."
}
function Test-Source([string]$File, [int]$Exit) {
    $name = [IO.Path]::GetFileNameWithoutExtension($File)
    $dest = "$root/$name 東京"
    $actual = & "$win/CompileArm64.ps1" $File -Emitter $Emitter -Directory $dest -Checker $Checker -Run
    if ($actual.NativeExit -ne $Exit -or $actual.ModelExit -ne $Exit) { throw "Wrong result for $File." }
    if ($Smoke) { return }
    $expected = & "$win/Stage0.ps1" $File -Directory "$root/$name-clang" -Checker $Checker
    foreach ($section in '.text','.pdata') {
        if ((Get-Section $actual.Executable $section) -cne (Get-Section $expected.Executable $section)) {
            throw "$section differs for $File."
        }
    }
    foreach ($tool in $checked) {
        & $tool object --baseline --crate-name app --output "$root/checked.rto" "$dest/selection.txt"
        if ($LASTEXITCODE -or (Get-FileHash "$root/checked.rto").Hash -cne (Get-FileHash $actual.Object).Hash) {
            throw "Checked object failed for $File with exit $LASTEXITCODE."
        }
        & $tool link --unproved --crate-name app --output "$root/checked.exe" "$root/checked.rto"
        if ($LASTEXITCODE -or (Get-FileHash "$root/checked.exe").Hash -cne (Get-FileHash $actual.Executable).Hash) {
            throw "Checked emitter failed for $File with exit $LASTEXITCODE."
        }
    }
    Write-Host "$name returned $Exit. Code and unwind records match Clang."
}

Test-Source "$win/examples/stage0.rt" 42
if ($Smoke) { return }
Test-Source "$win/examples/answer.rt" 42
@'
fn main() -> u8 {
    if less(1, 2) != 0 { above(8, 4) } else { 0 }
}
fn less(x: u8, y: u8) -> u8 { if x < y { 1 } else { 0 } }
fn above(x: u8, y: u8) -> u8 {
    if x > y { if x >= 8 { 255 } else { 1 } } else { 2 }
}
'@ | Set-Content -LiteralPath "$root/compare.rt"
Test-Source "$root/compare.rt" 255

# Malformed streams must fail without publishing anything over existing files.
$valid = [IO.File]::ReadAllText("$root/answer 東京/selection.txt")
$bad = @(
    $valid.Replace('"return"','"unexpected"'),
    $valid.Replace('"return"','"end"'),
    $valid.Replace('"return"','"exit"'),
    $valid.Replace('"finish"','"block"'),
    $valid.Replace('"return"','"else"'),
    ($valid -replace '"frame", \d+', '"frame", 121'),
    ($valid -replace '"entry", \d+', '"entry", 999999999'),
    $valid.TrimEnd()
)
[IO.File]::WriteAllText("$root/keep.rto",'old')
foreach ($text in $bad) {
    if ($text -ceq $valid) { throw 'Negative test did not change its input.' }
    [IO.File]::WriteAllText("$root/bad.txt",$text)
    foreach ($tool in @($Emitter) + $checked) {
        $msg = & $tool object --baseline --crate-name app --output "$root/keep.rto" "$root/bad.txt" 2>&1 | Out-String
        if ($LASTEXITCODE -ne 1 -or !$msg.Contains('unsupported or malformed') -or [IO.File]::ReadAllText("$root/keep.rto") -cne 'old') {
            throw "Unexpected rejection result $LASTEXITCODE."
        }
    }
}
$object = "$root/answer 東京/answer.rto"
$bytes = [IO.File]::ReadAllBytes($object)
$bytes[0] = $bytes[0] -bxor 1
[IO.File]::WriteAllBytes("$root/bad.rto",$bytes)
[IO.File]::WriteAllText("$root/keep.exe",'old')
foreach ($tool in @($Emitter) + $checked) {
    foreach ($case in @(
        @('link','--crate-name','app',$object),
        @('link','--unproved','--crate-name','wrong',$object),
        @('link','--unproved','--crate-name','app',"$root/bad.rto"),
        @('link','--unproved','--crate-name','app','--stack-size','65536',$object)
    )) {
        $msg = & $tool @case --output "$root/keep.exe" 2>&1 | Out-String
        if ($LASTEXITCODE -ne 1 -or !$msg.Contains('error:') -or [IO.File]::ReadAllText("$root/keep.exe") -cne 'old') {
            throw "Unexpected link rejection for $case with exit $LASTEXITCODE."
        }
    }
}
foreach ($case in @('let x: u8 = 255; x + 1','let x: u8 = 0; x - 1','let x: u8 = 16; x * x','let x: u8 = 84; x / 2')) {
    [IO.File]::WriteAllText("$root/fault.rt", "fn main() -> u8 { $case }")
    $expected = if ($case.Contains('/')) { 'ARM64 object step failed*unsupported or malformed*' } else { 'Machine fault*' }
    try {
        & "$win/CompileArm64.ps1" "$root/fault.rt" -Emitter $Emitter -Checker $Checker -Directory "$root/fault"
        throw 'Unexpected success.'
    } catch {
        if ($_.Exception.Message -notlike $expected) { throw }
    }
    if (Test-Path "$root/fault/fault.exe") { throw 'Published rejected program.' }
}
Write-Host 'ARM64 Rattle backend and rejection checks passed.'
