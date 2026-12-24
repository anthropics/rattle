#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/cache tests $([guid]::NewGuid())").FullName
$lib = [IO.Directory]::CreateDirectory("$dir/values").FullName
$cache = "$dir/cache"
$options = @{
    Source="$dir/app.rt"; Library=$lib; Backend='LLVM'; Staged=$true; StageCache=$cache
    Checker=$Checker; Run=$true; Dependencies=@{ values=@(); app=@('values') }
}
function Test-Run([string]$Name, [int]$Exit, [int]$Expected) {
    $out = "$dir/$Name"
    $build = & "$win/Stage0.ps1" @options -Directory $out
    if ($build.NativeExit -ne $Exit) { throw "$Name returned $($build.NativeExit)." }
    $checks = @(Get-ChildItem -LiteralPath $out -Filter 'stage-*.log')
    if ($checks.Count -ne $Expected) { throw "$Name evaluated $($checks.Count) stages, expected $Expected." }
}
Set-Content "$lib/lib.rt" 'pub fn value() -> u8 { 40 }'
Set-Content "$dir/app.rt" 'fn main() -> u8 { values::value() + 2 }'
Test-Run cold 42 2
Set-Content "$dir/app.rt" 'fn main() -> u8 { values::value() + 1 }'
Test-Run warm 41 0
Set-Content "$lib/lib.rt" 'pub fn value() -> u8 { 41 }'
Test-Run changed 42 1
# A cache hit must not let damaged text reach the front end.
foreach ($file in Get-ChildItem -LiteralPath $cache -Filter '*.antt') {
    [IO.File]::AppendAllText($file.FullName, 'corrupt')
}
Test-Run repaired 42 2
Test-Run restored 42 0
Write-Host 'Stage cache reuse, source invalidation and corruption recovery passed.'
