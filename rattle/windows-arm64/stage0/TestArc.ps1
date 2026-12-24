#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/BootstrapSources.ps1"
$win = (Resolve-Path "$PSScriptRoot/..").Path
$dir = [IO.Directory]::CreateDirectory("$win/build/stage0/arc tests $([guid]::NewGuid())").FullName
$lib = [IO.Directory]::CreateDirectory("$dir/shared_bytes").FullName
Set-Content -LiteralPath "$lib/lib.rt" -Value (Get-ArcProbe)
Set-Content -LiteralPath "$dir/app.rt" -Value 'fn main() -> u8 { shared_bytes::check() }'
$options = @{
    Source="$dir/app.rt"; Library=$lib; Backend='LLVM'; Runtime=$true
    Checker=$Checker; MemoryGiB=4; Run=$true
}
$direct = & "$win/Stage0.ps1" @options -Directory "$dir/direct"
$graph = @{ shared_bytes=@('std'); app=@('shared_bytes','std') }
$staged = & "$win/Stage0.ps1" @options -Staged -Dependencies $graph -Directory "$dir/staged" `
    -BatchSize @{ shared_bytes=8 }
if (!(Test-Path -LiteralPath "$dir/staged/stage-1-names.log") -or
    @(Get-ChildItem "$dir/staged" -Filter 'stage-1-*.log').Count -lt 3) {
    throw 'Expected multiple translation batches for SharedBytes.'
}
$streamed = & "$win/Stage0.ps1" @options -Staged -StreamBatches -Dependencies $graph -Directory "$dir/streamed" `
    -BatchSize @{ shared_bytes=8 }
if (@(Get-ChildItem "$dir/streamed" -Filter 'stage-1-*.code').Count -lt 2) {
    throw 'Expected multiple emitted fragments for SharedBytes.'
}
if ($direct.NativeExit -ne 42 -or $staged.NativeExit -ne 42 -or $streamed.NativeExit -ne 42) {
    throw 'SharedBytes failed.'
}
foreach ($name in 'app.mir','selection.txt','program.ll') {
    $expected = (Get-FileHash "$dir/direct/$name").Hash
    foreach ($mode in 'staged','streamed') {
        if ((Get-FileHash "$dir/$mode/$name").Hash -ne $expected) {
            throw "$name differs between one-shot and $mode compilation."
        }
    }
}
$objects = @($staged.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
foreach ($level in 0,2) {
    & clang --target=aarch64-w64-windows-gnu "-O$level" -ffreestanding -nostdlib -Wall -Werror `
        '-Wl,--entry,checked_entry,--subsystem,console' $staged.LLVM "$PSScriptRoot/huffman/checked.c" @objects -lkernel32 -o "$dir/check$level.exe"
    if ($LASTEXITCODE) { throw "Cannot link checked Arc test at -O$level." }
    & "$dir/check$level.exe"
    if ($LASTEXITCODE -ne 42) { throw "Checked Arc returned $LASTEXITCODE at -O$level." }
}
# Empty import lists must hide earlier crates even though their MIR is available.
$support = [IO.Directory]::CreateDirectory("$dir/support").FullName
Set-Content -LiteralPath "$support/lib.rt" -Value 'pub fn answer() -> u8 { 42 }'
Set-Content -LiteralPath "$dir/hidden.rt" -Value 'fn main() -> u8 { support::answer() }'
try {
    & "$win/Stage0.ps1" "$dir/hidden.rt" -Backend LLVM -Staged -Library $support -MirOnly `
        -Dependencies @{ app=@() } -Directory "$dir/hidden" -Checker $Checker -MemoryGiB 4
    throw 'The application could see an undeclared library.'
} catch {
    if ($_.Exception.Message -notlike 'Reference front end rejected the source*invalid*nothing visible has this name*') {
        throw
    }
}
Write-Host 'SharedBytes, Arc allocation balance, staged equivalence and dependency visibility passed.'
