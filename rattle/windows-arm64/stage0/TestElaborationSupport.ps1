#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/elaboration support $([guid]::NewGuid())").FullName
[void][IO.Directory]::CreateDirectory("$root/test")
Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/elaboration_support.rt" -Destination "$root/test/main.rt"
Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/heap.rt" -Destination "$root/test/heap.rt"
$built = & "$win/Stage0.ps1" "$root/test" -Backend LLVM -Runtime -Collections `
    -Staged -StageCache $StageCache -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run
Test-BootstrapProgram $built elaboration_support $root
