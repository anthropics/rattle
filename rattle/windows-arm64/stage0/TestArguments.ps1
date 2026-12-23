#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/argument tests $([guid]::NewGuid())").FullName
$built = & "$win/Stage0.ps1" "$win/examples/arguments.rt" -Directory $dir -Backend LLVM -Runtime -Checker $Checker
# Relink with the allocation counter to catch leaks in the owned strings,
# their vector, and the argument buffer on success and early return.
$objects = @($built.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
& clang --target=aarch64-w64-windows-gnu -O0 -ffreestanding -nostdlib -Wall -Werror `
    '-Wl,--entry,checked_entry,--subsystem,console' $built.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/debug.exe"
if ($LASTEXITCODE) { throw 'Failed to link checked argument test.' }

function Test-Words([string]$Exe, [string[]]$Words, [int]$Exit = 0) {
    $info = [Diagnostics.ProcessStartInfo]::new($Exe)
    $info.UseShellExecute = $false
    $info.CreateNoWindow = $true
    $info.RedirectStandardOutput = $true
    foreach ($word in $Words) { $info.ArgumentList.Add($word) }
    $process = [Diagnostics.Process]::Start($info)
    $bytes = [IO.MemoryStream]::new()
    try {
        $copy = $process.StandardOutput.BaseStream.CopyToAsync($bytes)
        if (!$process.WaitForExit(15000)) { $process.Kill(); throw "Timeout in $Exe with $($Words.Count) arguments." }
        $copy.GetAwaiter().GetResult() | Out-Null
        if ($process.ExitCode -ne $Exit) { throw "$Exe returned $($process.ExitCode), expected $Exit." }
        $text = if ($Exit) { '' } else { ($Words -join "`0") + "`0" }
        $expected = [Text.Encoding]::UTF8.GetBytes($text)
        if (![Linq.Enumerable]::SequenceEqual[byte]($expected, $bytes.ToArray())) {
            throw "$Exe corrupted an argument in a list of $($Words.Count) words."
        }
    } finally { $process.Dispose(); $bytes.Dispose() }
}

foreach ($exe in $built.Executable,"$dir/debug.exe") {
    Test-Words $exe @() 42
    Test-Words $exe @('')
    Test-Words $exe @('interface','--output','C:\build dir\','a"b','', "a`tb",'x\"y','a.rt')
    Test-Words $exe @('café','東京','🙂','Привіт')
    # Exercise even and odd runs of backslashes before quotes and closing delimiters.
    $escaped = foreach ($n in 0..8) {
        'before' + ('\' * $n) + '"after'
        'with space' + ('\' * $n)
    }
    Test-Words $exe $escaped
    Test-Words $exe @('λ' * 12000)
    Test-Words $exe @(1..128 | ForEach-Object { "word $_" })
    Test-Words $exe @([string][char]0xd800) 1
    Write-Host "$exe passed argument, UTF-8 and exit status tests."
}
