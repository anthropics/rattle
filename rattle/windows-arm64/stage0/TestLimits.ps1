#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/limits tests $([guid]::NewGuid())").FullName
# Use the complete upstream sources and the same direct dependencies as BUILD.bazel.
$crates = [ordered]@{ std_lemmas='lemmas/std'; goal_lemmas='lemmas/goals'; limits='limits' }
$libs = foreach ($name in $crates.Keys) {
    $lib = "$dir/$name"
    Copy-Item -LiteralPath "$win/../compiler/$($crates[$name])/src" -Destination $lib -Recurse
    $lib
}
$file = "$dir/limits/lib.rt"
$source = [IO.File]::ReadAllText($file)
[IO.File]::WriteAllText($file, $source.Replace('#![targets("x86_64-linux")]','#![targets("aarch64-windows")]'))
$deps = @{
    std_lemmas=@('std'); goal_lemmas=@('std_lemmas','std')
    limits=@('goal_lemmas','std'); app=@('limits','std')
}
$built = & "$win/Stage0.ps1" "$PSScriptRoot/bootstrap/limits.rt" -Library $libs -Backend LLVM `
    -Runtime -Staged -Dependencies $deps -Checker $Checker -MemoryGiB 4 -Run -Directory "$dir/out"
if ($built.NativeExit -ne 42) { throw "Compiler limits returned $($built.NativeExit)." }
& clang --target=aarch64-w64-windows-gnu -O0 -nostdlib '-Wl,--entry,entry,--subsystem,console' `
    $built.LLVM @($built.LinkInputs) -lkernel32 -o "$dir/debug.exe"
if ($LASTEXITCODE) { throw 'Failed to link compiler limits at -O0.' }
& "$dir/debug.exe"
if ($LASTEXITCODE -ne 42) { throw "Compiler limits returned $LASTEXITCODE at -O0." }
Write-Host 'Staged compiler limits passed defaults, saturation, equality and debug formatting at -O0 and -O2.'
