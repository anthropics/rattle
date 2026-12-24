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
# Keep an independent fragment per item. Names and the final link are
# always checked, including after a partial cache hit.
$options.StreamBatches = $true
$options.BatchSize = @{ values=1 }
Set-Content "$lib/lib.rt" 'pub fn value() -> u8 { second() } fn second() -> u8 { 41 }'
Test-Run fragments 42 4
Set-Content "$dir/app.rt" 'fn main() -> u8 { values::value() }'
Test-Run reused 41 1
$fragments = @(Get-ChildItem "$cache/fragments" -Filter '*.antt')
if ($fragments.Count -ne 3) { throw 'Expected separate fragments for the module and both functions.' }
[IO.File]::AppendAllText($fragments[0].FullName, 'corrupt')
Test-Run partial 41 2
Set-Content "$lib/lib.rt" 'pub fn value() -> u8 { second() } fn second() -> u8 { 43 }'
Test-Run edits 43 4
# Inject one resource error before AnTT sees the oversized request.
# All successful results, including the two smaller batches, come from
# the real checker. The second build must restore them without retrying.
. "$win/Tools.ps1"
if (!$Checker) { $Checker = Get-PackagedTool antt }
if (!$Checker) { $Checker = "$win/../../antt/target/release/antt.exe" }
$realChecker = (Resolve-Path -LiteralPath $Checker).Path
Set-Content "$dir/limited.ps1" @'
if ([IO.File]::ReadAllText($args[-2]).Contains('translate_fragment Snapshot.items 3 3')) {
    Write-Error 'not printed [ResourceLimit]' -ErrorAction Continue
    exit 3
}
& $realChecker @args
exit $LASTEXITCODE
'@
$options.Checker = "$dir/limited.ps1"
$options.BatchSize = @{ values=3 }
Test-Run split 43 5
Test-Run split_reused 43 1
foreach ($file in 'app.mir','selection.txt','program.ll') {
    if ((Get-FileHash "$dir/edits/$file").Hash -ne (Get-FileHash "$dir/split/$file").Hash) {
        throw "$file changed after reducing a batch."
    }
}
Write-Host 'Stage and fragment cache reuse, source invalidation and corruption recovery passed.'
