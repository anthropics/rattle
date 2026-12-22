#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$driver = "$win/Stage0.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/targets $([guid]::NewGuid())").FullName
if (!$Checker) {
    . "$win/Tools.ps1"
    $Checker = Get-PackagedTool antt
    if (!$Checker) { $Checker = "$win/../../antt/target/release/antt.exe" }
}
& $Checker check -j 1 --no-cache --memory-limit 2GiB "$PSScriptRoot/src"
if ($LASTEXITCODE) { throw 'Target and layout checks failed.' }

function New-TestCrate([string]$Name,[string]$Options) {
    $file = "$root/$Name.rt"
    [IO.File]::WriteAllText($file, $Options + "`nfn main() -> u8 { 42 }`n")
    $file
}
function Test-TargetError([string]$Name,[string]$Options,[string]$Reason) {
    $file = New-TestCrate $Name $Options
    try { & $driver $file -Checker $Checker -Directory "$root/$Name" -MirOnly | Out-Null }
    catch {
        if ($_.Exception.Message -notlike "Reference front end rejected*invalid*$Reason*") { throw }
        if (Test-Path "$root/$Name/$Name.mir") { throw "Published rejected MIR for $Name." }
        Write-Host "Rejected $Name."
        return
    }
    throw "Accepted $Name."
}
$both = New-TestCrate 'both' '#![targets("aarch64-windows", "x86_64-linux")]'
foreach ($target in 'aarch64-windows','x86_64-linux') {
    $out = "$root/$target"
    $built = & $driver $both -Directory $out -Target $target -MirOnly -Checker $Checker
    if ($built.Target -cne $target -or ![IO.File]::ReadAllText($built.Mir).StartsWith("-- target $target`n")) {
        throw "Wrong target in $($built.Mir)."
    }
    $selection = [IO.File]::ReadAllText("$out/selection.txt")
    if ($selection.Contains('"frame"') -ne ($target -eq 'aarch64-windows')) {
        throw "Incorrect instruction selection for $target."
    }
}
$rejected = $false
try { & $driver $both -Target x86_64-linux -Checker $Checker -Directory "$root/linux" | Out-Null }
catch {
    if ($_.Exception.Message -notlike 'x86_64-linux requires -MirOnly*') { throw }
    $rejected = $true
}
if (!$rejected -or (Test-Path "$root/linux/entry.s")) { throw 'Linux reached the Windows emitter.' }
Test-TargetError mismatch '#![targets("x86_64-linux")]' 'crate excludes selected target'
Test-TargetError unknown '#![targets("aarch64-windows", "unknown")]' 'unknown target'
Test-TargetError repeated '#![targets("aarch64-windows")] #![targets("aarch64-windows")]' 'repeated targets'
Test-TargetError empty '#![targets()]' 'crate excludes selected target'
Test-TargetError misplaced 'mod m { #![targets("aarch64-windows")] }' 'targets is a crate attribute'
Write-Host 'Windows and Linux target selection and rejection tests passed.'
