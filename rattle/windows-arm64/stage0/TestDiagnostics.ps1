#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/BootstrapSources.ps1"
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/diagnostics $([guid]::NewGuid())").FullName
Set-Content -LiteralPath "$dir/diagnostics.rt" -Value (Get-DiagnosticsProbe)
$built = & "$win/Stage0.ps1" "$dir/diagnostics.rt" -Backend LLVM -Runtime `
    -Checker $Checker -MemoryGiB 4 -Directory "$dir/out"

$objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
foreach ($name in 'debug','console','closed') {
    $entry = if ($name -eq 'closed') { 'closed_entry' } else { 'checked_entry' }
    $options = @()
    if ($name -eq 'console') { $options += '-DTEST_CONSOLE' }
    & clang --target=aarch64-w64-windows-gnu -O0 -ffreestanding -nostdlib -Wall -Werror @options `
        "-Wl,--entry,$entry,--subsystem,console" $built.LLVM "$PSScriptRoot/bootstrap/stderr.c" @objects -lkernel32 -o "$dir/$name.exe"
    if ($LASTEXITCODE) { throw "Failed to link $name diagnostic test." }
}

function Test-Report([string]$Exe, [string[]]$Words, [int]$Exit, [string]$Expected, [switch]$Wide) {
    $info = [Diagnostics.ProcessStartInfo]::new($Exe)
    $info.UseShellExecute = $false
    $info.CreateNoWindow = $true
    $info.RedirectStandardOutput = $true
    $info.RedirectStandardError = $true
    foreach ($word in $Words) { $info.ArgumentList.Add($word) }
    $process = [Diagnostics.Process]::Start($info)
    $bytes = [IO.MemoryStream]::new()
    try {
        $stdout = $process.StandardOutput.ReadToEndAsync()
        $copy = $process.StandardError.BaseStream.CopyToAsync($bytes)
        if (!$process.WaitForExit(15000)) { $process.Kill(); throw "Timeout in $Exe." }
        $copy.GetAwaiter().GetResult() | Out-Null
        if ($process.ExitCode -ne $Exit) { throw "$Exe returned $($process.ExitCode), expected $Exit." }
        if ($stdout.GetAwaiter().GetResult().Length) { throw "$Exe wrote to stdout." }
        $encoding = if ($Wide) { [Text.Encoding]::Unicode } else { [Text.Encoding]::UTF8 }
        if (![Linq.Enumerable]::SequenceEqual[byte]($encoding.GetBytes($Expected), $bytes.ToArray())) {
            throw "$Exe emitted unexpected diagnostic bytes for $($Words.Count) arguments."
        }
    } finally { $process.Dispose(); $bytes.Dispose() }
}

$path = "$dir/missing 東京 🙂.rt"
# End the first 1024-byte chunk inside a supplementary character.
$long = ('a' * 1017) + ('🙂λ' * 5000)
foreach ($exe in $built.Executable,"$dir/debug.exe") {
    Test-Report $exe @() 42 ''
    Test-Report $exe @('read',"$dir/diagnostics.rt") 0 ''
    Test-Report $exe @('read',$path) 1 "error: can't read ${path}: file or path not found (Windows error 2)`n"
    Test-Report $exe @('damaged',$path) 1 "error: $path is damaged, or is the wrong kind of file`n"
    Test-Report $exe @('numbers',$path) 0 "note: $path.4294967295.partial`n"
    Test-Report $exe @('note',$long) 0 "note: $long`n"
    Write-Host "$exe passed compiler formatting, error, exit code and stderr tests."
}
Test-Report "$dir/console.exe" @('note',$long) 0 "note: $long`n" -Wide
Test-Report "$dir/closed.exe" @('note','unwritable') 1 ''
Test-Report "$dir/closed.exe" @('damaged',$path) 1 ''
Write-Host 'Console conversion, short writes and unavailable stderr passed.'
