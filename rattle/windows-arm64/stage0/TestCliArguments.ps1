#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/ArgumentSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/parser tests $([guid]::NewGuid())").FullName
$graph = New-LimitsGraph $root
$app = [IO.Directory]::CreateDirectory("$root/app").FullName
New-ArgumentSources $app
$main = Get-Content -Raw -LiteralPath "$PSScriptRoot/bootstrap/cli_arguments.rt"
$finish = Get-CompilerDefinitions 'cli/src/lib.rt' @('^#\[unconfined\]\npub fn finish\(.*?^\}')
[IO.File]::WriteAllText("$app/main.rt", "$main`n$finish`n")
$built = & "$win/Stage0.ps1" $app @graph -Backend LLVM -Runtime -Collections -Directory "$root/out" `
    -Checker $Checker -MemoryGiB $MemoryGiB -StageCache $StageCache -Optimization 0
foreach ($level in 0,2) {
    $exe = "$root/check$level.exe"
    New-BootstrapTestExecutable $built 'huffman/checked.c' checked_entry $level $exe
    function Test-Parse([string[]]$Words, [string]$ErrorText) {
        $message = & $exe @Words 2>&1 | Out-String
        $expected = if ($ErrorText) { 1 } else { 42 }
        if ($LASTEXITCODE -ne $expected -or ($ErrorText -and !$message.Contains($ErrorText)) -or
            (!$ErrorText -and $message)) {
            throw "Parser returned $LASTEXITCODE for $Words at -O$level. $message"
        }
    }
    $link = 'link','--crate-name','codec','--output','tool.exe','codec.rto'
    Test-Parse ($link + '--unproved')
    Test-Parse $link 'needs `--unproved`'
    Test-Parse ($link + @('--unproved','--threads','0')) "isn't a positive number"
    Test-Parse ($link + @('--unproved','--output','codec.rto')) 'overwrite an input'
    Test-Parse ($link + @('--unproved','--output','源.rt')) 'overwrite an input'
    Test-Parse ($link + @('--unproved','--crate-name','2bad')) "isn't an identifier"
    Test-Parse ($link + @('--unproved','--crate-name','self')) "can't be named"
    Test-Parse ($link + @('--unproved','--invalid','value')) 'unknown option'
    $build = 'build','--crate-name','codec','--output','tool.exe','--unproved','codec=codec.rt'
    Test-Parse ($build + '--tests') "doesn't take"
    Test-Parse ($build + @('--feature','other/fast')) "isn't a crate of this build"
    $interpret = 'interpret','--crate-name','codec','--output','result','--seed'
    Test-Parse ($interpret + '18446744073709551615')
    Test-Parse ($interpret + '18446744073709551616') "isn't a number below 2^64"
    Test-Parse @('object','--crate-name','codec','--output','test files/東京.rto','--baseline',
        '--threads','3','--edition','codec/2018','--edition','codec/2024','--env','codec/PATH=a=β',
        '--feature','codec/fast','codec.rtb')
    Write-Host "Compiler CLI parsing, diagnostics and allocation checks passed at -O$level."
}
