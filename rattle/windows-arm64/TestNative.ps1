#requires -Version 7.4
# Build and run a program with a compiler that BuildNative.ps1 or TestCompilerCrate.ps1
# made, and check that it refuses wrong ones. Each of those names its error after `//=`.
[CmdletBinding()]
param([Parameter(Mandatory)][string]$Compiler)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/Tools.ps1"
$Compiler = (Resolve-Path -LiteralPath $Compiler).Path
$root = "$PSScriptRoot/build/native/tests"
$built = & "$PSScriptRoot/BuildNative.ps1" "$PSScriptRoot/native/tests/words.rt" -Compiler $Compiler -Directory "$root/words"
$said = (& $built.Executable) -join "`n"
$status = $LASTEXITCODE
# Words that are as frequent come in the order of `sort`, reversed.
$expected = "the: 3`nand: 2`ndog: 1`ncat: 1`nbird: 1`ntotal 2997000`n   3.142|0xff|Some(`"ok`")"
if ($status -ne 0 -or $said -cne $expected) { throw "words returned $status and printed:`n$said" }
foreach ($file in Get-ChildItem "$PSScriptRoot/native/tests/*.rt" | Where-Object Name -ne 'words.rt') {
    $wanted = ([IO.File]::ReadAllLines($file.FullName)[0] -replace '^//= ','')
    $failed = $false
    $said = try { & "$PSScriptRoot/BuildNative.ps1" $file.FullName -Compiler $Compiler -Directory "$root/$($file.BaseName)" 6>&1 } catch { $failed = $true; "$_" }
    # The messages came before the exception, so ask the compiler once more.
    Push-Location "$PSScriptRoot/.."
    try { $text = (& $Compiler ([IO.Path]::GetRelativePath($PWD.Path, "$root/$($file.BaseName)/manifest.txt").Replace('\','/')) ([IO.Path]::GetRelativePath($PWD.Path, "$root/$($file.BaseName)/mir").Replace('\','/')) 2>&1) -join "`n" }
    finally { Pop-Location }
    if (!$failed -or !$text.Contains($wanted)) { throw "$($file.Name) should fail with $wanted. The compiler said:`n$text" }
    Write-Host "$($file.Name) was refused as it should be."
}
Write-Host 'Native tests passed.'
