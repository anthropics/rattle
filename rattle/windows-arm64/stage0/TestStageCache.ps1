#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [switch]$Grouped)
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
# The resolved names and each item have independent cache entries.
# The application and final link are evaluated on every build.
$options.StreamBatches = $true
$options.BatchSize = @{ values=1 }
Set-Content "$lib/lib.rt" 'pub fn value() -> u8 { second() } fn second() -> u8 { 41 }'
Test-Run fragments 42 4
Set-Content "$dir/app.rt" 'fn main() -> u8 { values::value() }'
Test-Run reused 41 0
$pending = @(Get-ChildItem -LiteralPath $cache -Filter '*.antt' | Where-Object {
    [IO.File]::ReadAllText($_.FullName).Contains('abbrev pub saved : Pending')
})
if ($pending.Count -ne 1) { throw 'Expected one resolution checkpoint.' }
[IO.File]::AppendAllText($pending[0].FullName, 'corrupt')
Test-Run repaired_names 41 1
$fragments = @(Get-ChildItem "$cache/fragments" -Filter '*.antt')
if ($fragments.Count -ne 3) { throw 'Expected separate fragments for the module and both functions.' }
[IO.File]::AppendAllText($fragments[0].FullName, 'corrupt')
Test-Run partial 41 1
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
Test-Run split_reused 43 0
foreach ($file in 'app.mir','selection.txt','program.ll') {
    if ((Get-FileHash "$dir/edits/$file").Hash -ne (Get-FileHash "$dir/split/$file").Hash) {
        throw "$file changed after reducing a batch."
    }
}
if ($Grouped) {
    # A group of three queries should load its checked snapshot only once.
    # Deliberately use a new cache, then repair just the middle fragment.
    $options.Checker = $realChecker
    $options.StageCache = "$dir/group-cache"
    $options.BatchSize = @{ values=1 }
    $options.BatchesPerCheck = 3
    Test-Run grouped 43 3
    Test-Run grouped_warm 43 0
    $fragments = @(Get-ChildItem "$dir/group-cache/fragments" -Filter '*.antt')
    if ($fragments.Count -ne 3) { throw 'Grouping lost an independent fragment.' }
    [IO.File]::AppendAllText($fragments[1].FullName, 'corrupt')
    Test-Run grouped_repair 43 1
    # Force a failure after one answer, then require a clean replay in
    # separate sessions. Incomplete output must never reach the cache.
    Set-Content "$dir/group-limit.ps1" @'
    if ($args[-1] -eq 'result_1' -and $args[-2] -eq 'result_2') {
        Write-Output 'partial output'
        Write-Error 'not printed [ResourceLimit]' -ErrorAction Continue
        exit 3
    }
    & $realChecker @args
    exit $LASTEXITCODE
'@
    $options.Checker = "$dir/group-limit.ps1"
    Test-Run grouped_limit 43 6
    Test-Run grouped_retry 43 0
    $options.Checker = $realChecker
    $options.SplitNames = @('values')
    Test-Run imports 43 3
    Test-Run imports_warm 43 0
    $split = Get-FileHash "$dir/imports/src/Pending1.antt"
    $entry = @(Get-ChildItem "$dir/group-cache" -Filter '*.antt' | Where-Object {
        (Get-FileHash $_.FullName).Hash -eq $split.Hash
    })
    if (!$entry.Count) { throw 'Missing split header checkpoint.' }
    foreach ($candidate in $entry) { [IO.File]::AppendAllText($candidate.FullName, 'corrupt') }
    Test-Run imports_repair 43 1
    if (!(Test-Path "$dir/imports_repair/stage-1-names.log")) { throw 'Expected to reuse resolved imports.' }
    foreach ($file in 'app.mir','selection.txt','program.ll') {
        $expected = (Get-FileHash "$dir/edits/$file").Hash
        foreach ($case in 'grouped','grouped_repair','grouped_limit','imports','imports_repair') {
            if ((Get-FileHash "$dir/$case/$file").Hash -ne $expected) {
                throw "$file changed in $case."
            }
        }
    }
    # A missing import or pending state can be rebuilt from the declaration
    # groups. Changing the boundaries must not reuse a different prefix.
    $options.DeclarationGroups = @{ values=1 }
    Test-Run declarations 43 5
    Test-Run declarations_warm 43 0
    $options.DeclarationGroups = @{ values=2 }
    Test-Run regrouped 43 5
    foreach ($case in 'declarations','regrouped') {
        foreach ($file in 'Imported1','Pending1') {
            if ((Get-FileHash "$dir/imports/src/$file.antt").Hash -ne (Get-FileHash "$dir/$case/src/$file.antt").Hash) {
                throw "$file changed in $case."
            }
        }
    }
    foreach ($entry in Get-ChildItem "$dir/group-cache" -Filter '*.antt') {
        $contents = [IO.File]::ReadAllText($entry.FullName)
        if ($contents -match 'abbrev pub saved : (Pending|Imported)' -or
            ($contents.Contains('abbrev pub saved : Declared') -and $contents.Contains('; next = none}'))) {
            [IO.File]::AppendAllText($entry.FullName, 'corrupt')
        }
    }
    Test-Run declarations_repair 43 3
    if (!(Test-Path "$dir/declarations_repair/stage-1-declare-1.log")) { throw 'Expected to reuse first declaration group.' }
    $options.DeclarationGroups = @{}
    # Reuse elaborated modules across separate checker invocations.
    # A changed snapshot must invalidate them even with the same crate name.
    $options.StageCache = ''
    $options.BatchesPerCheck = 1
    $options.SplitNames = @()
    $options.ModuleCache = "$dir/module cache"
    $beforeCache = $env:ANTT_CACHE_DIR
    Test-Run modules 43 5
    if ($env:ANTT_CACHE_DIR -cne $beforeCache) { throw 'Changed the caller module cache.' }
    $artifacts = @(Get-ChildItem -LiteralPath $options.ModuleCache -Filter '*.oantt' -Recurse)
    if (!$artifacts.Count) { throw 'No AnTT module artifacts.' }
    foreach ($file in 'app.mir','selection.txt','program.ll') {
        if ((Get-FileHash "$dir/edits/$file").Hash -ne (Get-FileHash "$dir/modules/$file").Hash) {
            throw "$file changed with module caching."
        }
    }
    Set-Content "$lib/lib.rt" 'pub fn value() -> u8 { second() } fn second() -> u8 { 44 }'
    Test-Run modules_changed 44 5
}
Write-Host 'Stage and fragment cache reuse, source invalidation and corruption recovery passed.'
