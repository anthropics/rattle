#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache,
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1, [switch]$PackExamples)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/arm64 backend $([guid]::NewGuid())").FullName
$graph = New-ObjectGraph $root
Add-ExecutableWriter $graph $root
$graph.Library += Copy-CompilerCrate 'base/stack' "$root/stack"
$graph.Dependencies.stack = @('goal_lemmas','limits','std')
$graph.Library += Copy-CompilerCrate 'mir' "$root/mir"
$graph.Dependencies.mir = @('base','stack','encoding','goal_lemmas','std_lemmas','limits','std')
$graph.BatchSize.mir = 160
$settings = @{
    Backend='LLVM'; Runtime=$true; Collections=$true; Directory="$root/out"
    Checker=$Checker; MemoryGiB=$MemoryGiB; StageCache=$StageCache; Optimization=2
    StreamBatches=$true; ArenaNodes=14000000; StackReserveMiB=32; BatchesPerCheck=$BatchesPerCheck
}
if ($PackExamples) {
    $graph.Dependencies.app = @('std','mir','base','encoding')
    return & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/packed_examples.rt" @graph @settings
}
$graph.BatchSize.cli = 160
$graph.Dependencies.cli = @('mir','encoding','object','sparse_file','std','pool','limits','base')
$graph.Dependencies.app = @('std','pool','cli')
$graph.Library += "$root/cli"
[void][IO.Directory]::CreateDirectory("$root/app")
Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/arm64" -Destination "$root/cli" -Recurse
. "$PSScriptRoot/ArgumentSources.ps1"
New-ArgumentSources "$root/cli"
$entry = Get-Content -Raw -LiteralPath "$win/../compiler/cli/bootstrap/src/main.rt"
$entry = $entry.Replace('#![targets("x86_64-linux")]','#![targets("aarch64-windows")]')
$modules = @'
#![targets("aarch64-windows")]
pub mod arguments;
mod cli_text;
mod emit;
mod pe;
mod packed;
mod selection;
'@
# The Windows writer publishes atomically after compilation succeeds.
$entry = $entry.Replace('use cli::disk;', '').Replace('disk::remove_old_output(arguments.output)?;', 'cli::check_options(words)?;')
if (!$entry.Contains('use cli::arguments::Arguments;') -or !$entry.Contains('cli::check_options(words)?;')) {
    throw 'Unexpected bootstrap entry point.'
}
[IO.File]::WriteAllText("$root/app/main.rt", $entry)
$finish = Get-CompilerDefinitions 'cli/src/lib.rt' @('^#\[unconfined\]\npub fn finish\(.*?^\}')
$cli = Get-Content -Raw -LiteralPath "$root/cli/lib.rt"
[IO.File]::WriteAllText("$root/cli/lib.rt", "$modules`n$cli`n$finish`n" + (Get-ExecutableWriter) + "`n")
& "$win/Stage0.ps1" "$root/app" @graph @settings
