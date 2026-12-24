#requires -Version 7.4
[CmdletBinding()]
param([string]$Parser, [string]$StageCache, [switch]$CompilerSource, [switch]$BootstrapSource)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$rattle = (Resolve-Path "$win/..").Path
. "$win/Tools.ps1"
if (!$Parser) { $Parser = Get-PackagedTool rattle-parse }
if (!$Parser) { $Parser = (& "$PSScriptRoot/BuildSyntax.ps1" -StageCache $StageCache).Executable }
$Parser = (Resolve-Path -LiteralPath $Parser).Path
$work = [IO.Directory]::CreateDirectory("$win/build/stage0/parser command $([guid]::NewGuid())").FullName
function Test-ParseResult([string[]]$Paths, [int]$Expected, [string]$Message) {
    $out = & $Parser @Paths 2>&1 | Out-String
    if ($LASTEXITCODE -ne $Expected -or ($Message -and !$out.Contains($Message)) -or (!$Message -and $out)) {
        throw "Expected exit $Expected, got $LASTEXITCODE for $($Paths[0]) $out"
    }
}

$good = "$work/東京 🙂.rt"
$bad = "$work/bad.rt"
[IO.File]::WriteAllText($good, 'fn main() -> u8 { 42 }')
Test-ParseResult @($good) 0
Test-ParseResult @("$work/missing.rt") 2 'missing.rt'
[IO.File]::WriteAllText($bad, 'fn broken( {')
Test-ParseResult @($bad) 1 'invalid item'
foreach ($source in @(
    'fn broken() { let x = ; }',
    'mod a { fn broken() { let x = ; } }',
    'trait A { fn broken(&self) { let x = ; } }',
    'impl A { fn broken(&self) { let x = ; } }'
)) {
    [IO.File]::WriteAllText($bad, $source)
    Test-ParseResult @($good, $bad, $good) 1 'invalid body of broken'
}
[IO.File]::WriteAllBytes($bad, [byte[]](0xff,0xff))
Test-ParseResult @($bad) 2 'invalid data'

$files = @(Get-ChildItem -LiteralPath "$rattle/compiler/syntax/src" -Recurse -File -Filter '*.rt' | ForEach-Object FullName)
if ($files.Count -ne 51) { throw "Expected all syntax sources, found $($files.Count)." }
if ($CompilerSource -or $BootstrapSource) {
    . "$PSScriptRoot/BootstrapGraph.ps1"
    $entry = if ($CompilerSource) { 'compiler/cli/rattle' } else { 'compiler/cli/bootstrap' }
    $files = foreach ($crate in Get-BootstrapGraph $entry) {
        if (!$crate.Root) { throw "Missing $($crate.Label). Run New-BootstrapSources.ps1 first." }
        $folder = Split-Path -Parent "$rattle/$($crate.Root)"
        Get-ChildItem -LiteralPath $folder -Recurse -File -Filter '*.rt' | ForEach-Object FullName
    }
}
$files = @($files | Sort-Object -Unique)
for ($i = 0; $i -lt $files.Count; $i += 64) {
    $last = [Math]::Min($i + 63, $files.Count - 1)
    Test-ParseResult $files[$i..$last] 0
}
Write-Host "Native Rattle parser accepted $($files.Count) source files and rejected invalid input."
