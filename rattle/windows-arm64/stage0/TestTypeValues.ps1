#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 8, [string]$StageCache, [switch]$Resolver)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$test = if ($Resolver) { 'resolver_values' } else { 'type_values' }
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/$test $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
$graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')
$graph.Dependencies.app = @('std','base','encoding','limits')
$app = "$root/app"
[void][IO.Directory]::CreateDirectory("$app/head")
foreach ($module in 'full_name.rt','head.rt','head/wide.rt','level.rt') {
    Copy-Item -LiteralPath "$win/../compiler/types/src/$module" -Destination "$app/$module"
}
if ($Resolver) {
    $source = [IO.File]::ReadAllText("$win/../compiler/resolve/src/body/decimal.rt")
    if (!$source.Contains('use types::FloatTy;')) { throw 'Unexpected decimal parser imports.' }
    [IO.File]::WriteAllText("$app/decimal.rt", $source.Replace('use types::FloatTy;', 'use crate::head::FloatTy;'))
    $parts = @(
        Get-Content -Raw -LiteralPath "$PSScriptRoot/bootstrap/resolver_values.rt"
        Get-CompilerDefinitions 'syntax/src/operator.rt' @(
            '^#\[derive\(Clone, Copy, Debug, PartialEq, Eq\)\]\npub enum ArithmeticOp \{.*?^\}'
        )
        Get-CompilerDefinitions 'resolve/src/constant.rt' @(
            '^pub fn integer_bits\(.*?^\}', '^fn exact_bits\(.*?^\}', '^fn combine\(.*?^\}',
            '^fn all_ones\(.*?^\}', '^fn power_of_two\(.*?^\}'
        )
    )
    [IO.File]::WriteAllText("$app/main.rt", $parts -join "`n`n")
} else {
    Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/type_values.rt" -Destination "$app/main.rt"
}
$built = & "$win/Stage0.ps1" $app @graph -Backend LLVM -Runtime -StackReserveMiB 32 -Optimization 0 `
    -Collections -Directory "$root/out" -Checker $Checker -MemoryGiB $MemoryGiB -Run -StageCache $StageCache
Test-BootstrapProgram $built $test $root
