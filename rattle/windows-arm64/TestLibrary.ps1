#requires -Version 7.4
# Build and run the programs in native/tests/library, one for each area of the
# Windows library. Each runs in an empty folder and has to print `ok` and return 0.
# A first line `//= exit N` changes the code, NAME.txt has another output, and
# NAME.err a text that the error output has to contain. Those in native/tests/refused
# can't be built, and name what the build has to say. Nothing may need another DLL than
# Windows's own.
[CmdletBinding()]
param(
    [Parameter(Mandatory)][string]$Compiler,
    [string[]]$Only = @()
)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$Compiler = (Resolve-Path -LiteralPath $Compiler).Path
$sources = "$PSScriptRoot/native/tests/library"
$refused = "$PSScriptRoot/native/tests/refused"
$root = "$PSScriptRoot/build/native/library-tests"
$programs = @(Get-ChildItem "$sources/*.rt", "$refused/*.rt" | Where-Object { !$Only -or $_.BaseName -in $Only } | Sort-Object Name)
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

# Types a text, Enter, Ctrl+Z and Enter at a console. It runs in a hidden console of its own.
$typing = @'
$text, $program, $out = $env:RATTLE_TEXT, $env:RATTLE_PROGRAM, $env:RATTLE_OUT
$calls = Add-Type -PassThru -Name Calls -Namespace Typing -MemberDefinition @"
[DllImport("kernel32", CharSet = CharSet.Unicode, SetLastError = true)]
public static extern IntPtr CreateFileW(string name, uint access, uint share, IntPtr security, uint how, uint flags, IntPtr template);
[DllImport("kernel32", SetLastError = true)]
public static extern bool WriteConsoleInputW(IntPtr console, byte[] records, uint count, out uint done);
"@
$console = $calls::CreateFileW('CONIN$', 3221225472, 3, [IntPtr]::Zero, 3, 0, [IntPtr]::Zero)
foreach ($unit in "$text`r$([char]26)`r".ToCharArray()) {
    foreach ($isDown in 1,0) {
        # An INPUT_RECORD with a KEY_EVENT.
        $key = if ($unit -eq "`r") { 13 } else { 0 }
        [byte[]]$record = [BitConverter]::GetBytes([uint32]1) + [BitConverter]::GetBytes([uint32]$isDown) +
            [BitConverter]::GetBytes([uint16]1) + [BitConverter]::GetBytes([uint16]$key) +
            [BitConverter]::GetBytes([uint16]0) + [BitConverter]::GetBytes([uint16]$unit) + [byte[]]::new(4)
        $done = 0
        if (!$calls::WriteConsoleInputW($console, $record, 1, [ref]$done)) { exit 9 }
    }
}
# This process may have another input than its console.
cmd /c "`"`"$program`" < CONIN$ > `"$out`"`""
exit $LASTEXITCODE
'@

function Invoke-AtConsole([string]$Path, [string]$Text, [string]$Out) {
    $start = [Diagnostics.ProcessStartInfo]@{
        FileName = (Get-Process -Id $PID).Path; UseShellExecute = $false; CreateNoWindow = $true
        Arguments = '-NoProfile -NonInteractive -EncodedCommand ' + [Convert]::ToBase64String([Text.Encoding]::Unicode.GetBytes($typing))
    }
    $start.Environment['RATTLE_TEXT'] = $Text
    $start.Environment['RATTLE_PROGRAM'] = $Path
    $start.Environment['RATTLE_OUT'] = $Out
    $process = [Diagnostics.Process]::Start($start)
    try {
        if (!$process.WaitForExit(8000)) { $process.Kill($true); throw "$Path waited at the console for more than 8 s." }
        [pscustomobject]@{ Output = [IO.File]::ReadAllText($Out).Replace("`r`n","`n"); Code = $process.ExitCode }
    } finally { $process.Dispose() }
}

# Programs that need more than an empty folder.
$special = @{
    errors = {
        param($Path, $Work)
        [void][IO.Directory]::CreateDirectory("$Work/folder")
        [IO.File]::WriteAllText("$Work/there.txt", 'there')
        $held = [IO.File]::Open("$Work/held.txt", 'Create', 'ReadWrite', 'None')
        try { $got = Invoke-Program $Path '' $Work } finally { $held.Dispose() }
        Assert-Equal 'What errors gives' "ok`n0" "$($got.Output)$($got.Code)$($got.Errors)"
    }
    files = {
        param($Path, $Work)
        $name = '0123456789' * 10
        [void][IO.Directory]::CreateDirectory("\\?\$($Work.Replace('/','\'))\$name\$name\$name\$name")
        $got = Invoke-Program $Path '' $Work
        Assert-Equal 'What files gives' "ok`n0" "$($got.Output)$($got.Code)$($got.Errors)"
    }
    environment = {
        param($Path, $Work)
        $got = Invoke-Program $Path '' $Work @{ Rattle_Test = 'one=two' }
        Assert-Equal 'What environment gives' "ok`n0" "$($got.Output)$($got.Code)$($got.Errors)"
    }
    clocks = {
        param($Path, $Work)
        $got = Invoke-Program $Path "$([DateTimeOffset]::UtcNow.ToUnixTimeSeconds()) $([Environment]::ProcessorCount)" $Work
        Assert-Equal 'What clocks gives' "ok`n0" "$($got.Output)$($got.Code)$($got.Errors)"
    }
    folders = {
        param($Path, $Work)
        foreach ($name in 'tree/closed','target','broken') { [void][IO.Directory]::CreateDirectory("$Work/$name") }
        [IO.File]::WriteAllText("$Work/target/kept.txt", 'kept')
        [IO.File]::WriteAllText("$Work/tree/closed/inside.txt", 'x')
        foreach ($name in 'tree/closed/inside.txt','tree/closed') { (Get-Item "$Work/$name").Attributes += 'ReadOnly' }
        foreach ($name in 'tree/junction','junction') { [void](New-Item -ItemType Junction -Path "$Work/$name" -Target "$Work/target") }
        # Half of a surrogate pair.
        foreach ($name in 'a.txt',"b$([char]0xd83d).txt",'c.txt') { [IO.File]::WriteAllText("$Work/broken/$name", 'x') }
        $got = Invoke-Program $Path '' $Work
        Assert-Equal 'What folders gives' "ok`n0" "$($got.Output)$($got.Code)$($got.Errors)"
    }
    metadata = {
        param($Path, $Work)
        $held = [IO.File]::Open("$Work/held.txt", 'Create', 'ReadWrite', 'None')
        try { $got = Invoke-Program $Path '' $Work } finally { $held.Dispose() }
        Assert-Equal 'What metadata gives' "ok`n0" "$($got.Output)$($got.Code)$($got.Errors)"
    }
    console = {
        param($Path, $Work)
        $wanted = "195 169 226 130 172 240 159 152 128 10`n`"`"`n0"
        $got = Invoke-Program $Path '' $Work -Data ([Text.Encoding]::UTF8.GetBytes("é€😀`n"))
        Assert-Equal 'What a pipe gives' $wanted "$($got.Output)$($got.Code)$($got.Errors)"
        $got = Invoke-AtConsole $Path 'é€😀' "$Work/typed.txt"
        Assert-Equal 'What a console gives' $wanted "$($got.Output)$($got.Code)"
    }
    output = {
        param($Path, $Work)
        # Read one line, and then nothing more.
        $process = [Diagnostics.Process]::Start([Diagnostics.ProcessStartInfo]@{
            FileName = $Path; WorkingDirectory = $Work; UseShellExecute = $false; RedirectStandardOutput = $true
        })
        try {
            Assert-Equal 'The first line' 'line 0' $process.StandardOutput.ReadLine()
            $process.StandardOutput.Close()
            if (!$process.WaitForExit(10000)) { $process.Kill($true); throw 'It still ran 10 s after its reader was gone.' }
            Assert-Equal 'The code after its reader was gone' 3 $process.ExitCode
        } finally { $process.Dispose() }
    }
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

# A program needs Windows, and the C runtime that clang links until Rattle writes the .exe.
function Assert-Imports([string]$Path) {
    $names = @(llvm-readobj --coff-imports $Path | Where-Object { $_ -match '^  Name: (.+)$' } | ForEach-Object { $Matches[1] })
    if ($LASTEXITCODE -ne 0 -or !$names) { throw "llvm-readobj found no imports in $Path." }
    $other = $names | Where-Object { $_ -notin 'KERNEL32.dll','bcrypt.dll','api-ms-win-core-synch-l1-2-0.dll' -and $_ -notlike 'api-ms-win-crt-*.dll' }
    if ($other) { throw "$Path needs $($other -join ', ')." }
}

function Test-Program([IO.FileInfo]$File) {
    $name = $File.BaseName
    $said = @()
    try {
        $built = & "$PSScriptRoot/BuildNative.ps1" $File.FullName -Compiler $Compiler -Directory "$root/$name" -InformationVariable said 6>$null
    } catch { throw "$_`n$($said -join "`n")" }
    Assert-Imports $built.Executable
    $work = "$root/$name/work"
    # A failed test may have left names that need this kind of path, such as `nul`.
    if (Test-Path -LiteralPath $work) { cmd /c rd /s /q "\\?\$([IO.Path]::GetFullPath($work))" }
    if (Test-Path -LiteralPath $work) { throw "$work can't be removed." }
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

# Programs in refused can't be built. The lines after `//=` have to be in what the build says.
function Test-Refused([IO.FileInfo]$File) {
    $said = @()
    $built = $null
    try { $built = & "$PSScriptRoot/BuildNative.ps1" $File.FullName -Compiler $Compiler -Directory "$root/$($File.BaseName)" -InformationVariable said 6>$null }
    catch { $said += "$_" }
    $text = $said -join "`n"
    if ($built) { throw "It was built.`n$text" }
    foreach ($line in [IO.File]::ReadAllLines($File.FullName) | Where-Object { $_.StartsWith('//= ') }) {
        if (!$text.Contains($line.Substring(4))) { throw "The build should say:`n$($line.Substring(4))`nbut says:`n$text" }
    }
}

$failed = @()
if (!$Only) { Assert-Imports $Compiler }
foreach ($file in $programs) {
    try {
        if ($file.DirectoryName -ceq (Get-Item $refused).FullName) { Test-Refused $file } else { Test-Program $file }
        Write-Host "$($file.BaseName) passed."
    }
    catch { $failed += $file.BaseName; Write-Host "$($file.BaseName) FAILED. $_" }
}
if ($failed) { throw "Failed: $($failed -join ', ')." }
Write-Host "Library tests passed: $($programs.Count)."
