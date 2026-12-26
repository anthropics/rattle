#requires -Version 7.4
# Build and run the programs in native/tests/library, one for each area of the
# Windows library. Each runs in an empty folder and has to print `ok` and return 0.
# A first line `//= exit N` changes the code, NAME.txt has another output, and
# NAME.err a text that the error output has to contain.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Compiler,
    [string[]]$Only = @()
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$Compiler = (Resolve-Path -LiteralPath $Compiler).Path
$sources = "$PSScriptRoot/native/tests/library"
$root = "$PSScriptRoot/build/native/library-tests"
$programs = @(Get-ChildItem "$sources/*.rt" | Where-Object { !$Only -or $_.BaseName -in $Only } | Sort-Object Name)
if ($Only | Where-Object { $_ -notin $programs.BaseName }) { throw "There is no test for each of $Only." }

# Run a program and return what it printed, its errors and its code.
function Invoke-Program([string]$Path, [string]$Arguments, [string]$Folder, [hashtable]$Variables = @{}, [byte[]]$Data = @()) {
    $start = [Diagnostics.ProcessStartInfo]@{
        FileName = $Path; Arguments = $Arguments; WorkingDirectory = $Folder; UseShellExecute = $false
        RedirectStandardInput = $true; RedirectStandardOutput = $true; RedirectStandardError = $true
        StandardOutputEncoding = [Text.UTF8Encoding]::new($false); StandardErrorEncoding = [Text.UTF8Encoding]::new($false)
    }
    foreach ($name in $Variables.Keys) { $start.Environment[$name] = $Variables[$name] }
    $process = [Diagnostics.Process]::Start($start)
    try {
        $output = $process.StandardOutput.ReadToEndAsync()
        $errors = $process.StandardError.ReadToEndAsync()
        if ($Data.Count) { $process.StandardInput.BaseStream.Write($Data) }
        $process.StandardInput.Close()
        if (!$process.WaitForExit(20000)) { $process.Kill($true); throw "$Path ran for more than 20 s." }
        $process.WaitForExit()
        [pscustomobject]@{ Output = $output.Result.Replace("`r`n","`n"); Errors = $errors.Result; Code = $process.ExitCode }
    } finally { $process.Dispose() }
}

function Assert-Equal([string]$What, $Wanted, $Got) {
    if ($Wanted -cne $Got) { throw "$What should be:`n$Wanted`nbut is:`n$Got" }
}

# Programs that need more than an empty folder.
$special = @{
    arguments = {
        param($Path, $Work)
        # What Windows's own C runtime makes of these.
        foreach ($case in @(
            @('one "two words" tö😀', 'one', 'two words', 'tö😀'),
            @('"" x', '', 'x'),
            @('"a\"b" c\"d', 'a"b', 'c"d'),
            @('"C:\dir\\" next', 'C:\dir\', 'next'),
            @('a\\b "a\\b"', 'a\\b', 'a\\b'),
            @('"a""b"', 'a"b'),
            @(" `t  a `t b  ", 'a', 'b')
        )) {
            $got = Invoke-Program $Path $case[0] $Work @{ RATTLE_TEST = 'tö €😀' }
            $wanted = (@($case | Select-Object -Skip 1 | ForEach-Object { "[$_]" }) + 'tö €😀') -join "`n"
            Assert-Equal "What $($case[0]) gives" "$wanted`n0" "$($got.Output)$($got.Code)$($got.Errors)"
        }
    }
}

function Test-Program([IO.FileInfo]$File) {
    $name = $File.BaseName
    $said = @()
    try {
        $built = & "$PSScriptRoot/BuildNative.ps1" $File.FullName -Compiler $Compiler -Directory "$root/$name" -InformationVariable said 6>$null
    } catch { throw "$_`n$($said -join "`n")" }
    $work = "$root/$name/work"
    if (Test-Path -LiteralPath $work) { Remove-Item -LiteralPath $work -Recurse -Force }
    [void][IO.Directory]::CreateDirectory($work)
    $code = if ([IO.File]::ReadAllLines($File.FullName)[0] -cmatch '^//= exit (\d+)$') { [int]$Matches[1] } else { 0 }
    $wanted = if (Test-Path "$sources/$name.txt") { [IO.File]::ReadAllText("$sources/$name.txt").Replace("`r`n","`n") } else { "ok`n" }
    if ($special.Contains($name)) {
        & $special[$name] $built.Executable $work
        return
    }
    $got = Invoke-Program $built.Executable '' $work
    Assert-Equal "The code of $name" "$code`n" "$($got.Code)`n$(if ($got.Code -ne $code) { $got.Output + $got.Errors })"
    Assert-Equal "The output of $name" $wanted $got.Output
    if (Test-Path "$sources/$name.err") {
        $part = [IO.File]::ReadAllText("$sources/$name.err").Trim()
        if (!$got.Errors.Contains($part)) { throw "The errors of $name should have:`n$part`nbut are:`n$($got.Errors)" }
    }
}

$failed = @()
foreach ($file in $programs) {
    try { Test-Program $file; Write-Host "$($file.BaseName) passed." }
    catch { $failed += $file.BaseName; Write-Host "$($file.BaseName) FAILED. $_" }
}
if ($failed) { throw "Failed: $($failed -join ', ')." }
Write-Host "Library tests passed: $($programs.Count)."
