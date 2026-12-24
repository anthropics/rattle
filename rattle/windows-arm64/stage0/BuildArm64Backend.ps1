#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/arm64 backend $([guid]::NewGuid())").FullName
$graph = New-ObjectGraph $root
Add-ExecutableWriter $graph $root
$graph.Dependencies.cli = @('object','sparse_file','std','pool','limits','base')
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
& "$win/Stage0.ps1" "$root/app" @graph -Backend LLVM -Runtime -Collections -Directory "$root/out" `
    -Checker $Checker -MemoryGiB $MemoryGiB -StageCache $StageCache -Optimization 2
