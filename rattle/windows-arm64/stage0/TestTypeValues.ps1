#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/type values $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
$graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')
$graph.Dependencies.app = @('std','base','encoding','limits')
$app = "$root/app"
[void][IO.Directory]::CreateDirectory("$app/head")
foreach ($module in 'full_name.rt','head.rt','head/wide.rt','level.rt') {
    Copy-Item -LiteralPath "$win/../compiler/types/src/$module" -Destination "$app/$module"
}
Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/type_values.rt" -Destination "$app/main.rt"
$built = & "$win/Stage0.ps1" $app @graph -Backend LLVM -Runtime -StackReserveMiB 32 -Optimization 0 `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built type_values $root
