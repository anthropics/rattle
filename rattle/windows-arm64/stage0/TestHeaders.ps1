#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/header tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
$graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')
$graph.Library += Copy-CompilerCrate 'cli/header' "$root/file_header"
$graph.Dependencies.file_header = @('std')
& "$PSScriptRoot/New-BootstrapSources.ps1" -Checker $Checker
Copy-Item -LiteralPath "$win/../build/compiler/cli/source-hash/src" -Destination "$root/compiler_source" -Recurse
$graph.Library += "$root/compiler_source"
$graph.Dependencies.compiler_source = @()

# Use only the codec and checksum list. Recording complete interfaces also
# requires resolve and codegen, which are outside this test's graph.
$versions = Get-CompilerDefinitions 'backend/link/versions/src/lib.rt' @(
    '^type Version = [^;]+;',
    '^type List = [^;]+;',
    '^#\[derive\(Drop\)\]\npub struct Versions \{.*?^\}',
    '^    pub fn none\(\).*?^    \}',
    '^    pub fn add_checksum\(.*?^    \}',
    '^    pub fn checksums\(.*?^    \}',
    '^    pub fn into_bytes\(.*?^    \}',
    '^    pub fn from_bytes\(.*?^    \}'
)
$codec = @('use base::{IdVec, Name};', ($versions[0..2] -join "`n"), 'impl Versions {', ($versions[3..7] -join "`n"), '}')
[void][IO.Directory]::CreateDirectory("$root/link_versions")
[IO.File]::WriteAllText("$root/link_versions/lib.rt", ($codec -join "`n") + "`n")
$graph.Library += "$root/link_versions"
$graph.Dependencies.link_versions = @('base','encoding','std')
$graph.Dependencies.app = @('compiler_source','file_header','link_versions','std')
$app = [IO.Directory]::CreateDirectory("$root/headers").FullName
Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/headers.rt" -Destination "$app/main.rt"
foreach ($module in 'header','source_hash') {
    Copy-Item -LiteralPath "$win/../compiler/cli/src/$module.rt" -Destination $app
}
$damaged = Get-CompilerDefinitions 'cli/src/disk.rt' @('^pub fn damaged\(.*?^\}')
[IO.File]::WriteAllText("$app/disk.rt", $damaged + "`n")
$built = & "$win/Stage0.ps1" $app @graph -Backend LLVM -Runtime -Collections -Directory "$root/out" `
    -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built headers $root
