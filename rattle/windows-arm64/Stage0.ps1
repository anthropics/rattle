#requires -Version 7.4
# Compile one trusted, standalone source file via the upstream reference front end.
[CmdletBinding()]
param(
    [Parameter(Position=0)][string]$Source = "$PSScriptRoot/examples/stage0.rt",
    [ValidateSet('aarch64-windows','x86_64-linux', IgnoreCase=$false)]
    [string]$Target = 'aarch64-windows',
    [ValidateSet('Direct','LLVM')][string]$Backend = 'Direct',
    [ValidateRange(0,3)][int]$Optimization = 2,
    [switch]$MirOnly,
    [switch]$Run,
    [string]$Directory,
    [string]$Checker,
    [ValidateRange(1,100000)][int]$Fuel = 4096,
    [ValidateRange(1,64)][int]$MemoryGiB = 2
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
if ($Run -and $MirOnly) { throw 'Choose either -MirOnly or -Run.' }
if ($Target -eq 'x86_64-linux' -and !$MirOnly) { throw 'x86_64-linux requires -MirOnly in this driver.' }
$platform = if ($Target -eq 'aarch64-windows') { 'arm64_windows' } else { 'x64_linux' }
if ($Run -and [Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'Arm64') {
    throw 'Native execution requires Windows ARM64.'
}
. "$PSScriptRoot/Tools.ps1"
if (!$Checker) {
    $Checker = Get-PackagedTool antt
    if (!$Checker) { $Checker = "$PSScriptRoot/../../antt/target/release/antt.exe" }
}
$Checker = (Resolve-Path -LiteralPath $Checker).Path
$sourcePath = (Resolve-Path -LiteralPath $Source).Path
$name = [IO.Path]::GetFileNameWithoutExtension($sourcePath)
if ($name -cnotmatch '^[a-zA-Z0-9_-]+$') { throw 'Use a simple filename for the input crate.' }
if (!$Directory) {
    $sub = if ($Backend -eq 'LLVM') { "llvm/$name" } else { $name }
    $Directory = "$PSScriptRoot/build/stage0/$sub"
}
if (!$PSBoundParameters.ContainsKey('Directory') -and $Target -eq 'x86_64-linux') {
    $Directory = "$PSScriptRoot/build/stage0/$Target/$name"
}
$dir = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($Directory,$PWD.Path)).FullName
[void][IO.Directory]::CreateDirectory("$dir/src")
function Get-StageMount([string]$Path) {
    [IO.Path]::GetRelativePath($dir, (Resolve-Path -LiteralPath $Path).Path).Replace('\','/')
}
$project = @{
    name = 'StageInput'
    mounts = @{
        WinStage0 = Get-StageMount "$PSScriptRoot/stage0"
        RattleReference = Get-StageMount "$PSScriptRoot/../reference"
        RattleLanguage = Get-StageMount "$PSScriptRoot/../logic/semantics/language"
    }
    'native-extensions' = @('nat','char','string')
}
[IO.File]::WriteAllText("$dir/antt-project.json", ($project | ConvertTo-Json).ReplaceLineEndings("`n"))

# Pass UTF-8 bytes as data. Chunk the list so no source text can become
# AnTT code and the elaborator need not handle one deeply nested literal.
$utf8 = [Text.UTF8Encoding]::new($false,$true)
$sourceText = [IO.File]::ReadAllText($sourcePath,$utf8).ReplaceLineEndings("`n")
$bytes = $utf8.GetBytes($sourceText)
$chunks = for ($i=0; $i -lt $bytes.Length; $i+=64) {
    $last = [Math]::Min($i+63, $bytes.Length-1)
    '[ ' + ($bytes[$i..$last] -join ', ') + ' ]'
}
$compilerName = if ($Backend -eq 'LLVM') { 'compile_llvm' } else { 'compile' }
$module = @"
from WinStage0 use $compilerName, Output
from RattleReference.Prelude use [], flat_map, ◌∷◌
use RattleLanguage.Syntax as M
from RattleLanguage.Target use $platform

pub result : Output
result = $compilerName $platform (flat_map (λ chunk. chunk) [ $($chunks -join ",`n  ") ])
"@
$file = "$dir/src/Lib.antt"
[IO.File]::WriteAllText($file, $module.ReplaceLineEndings("`n")+"`n")
$log = "$dir/antt.log"
$answer = & $Checker nf -j 1 --no-cache --whole --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 $file result 2> $log
if ($LASTEXITCODE) { throw "Stage 0 AnTT evaluation failed. See $log. $([IO.File]::ReadAllText($log))" }
if ("$answer" -cnotmatch '^\("ok", (.+), "([a-z0-9_-]+)", (.+)\)$') {
    throw "Reference front end rejected the source: $answer"
}
$code = $Matches[1]
if ($Matches[2] -cne $Target) { throw "Reference returned $($Matches[2]) for $Target." }
$mir = "$dir/$name.mir"
[IO.File]::WriteAllText($mir, "-- target $Target`n"+$Matches[3]+"`n")
[IO.File]::WriteAllText("$dir/selection.txt", $code+"`n")
Write-Host "Reference MIR written to $mir"
if ($MirOnly) { return [pscustomobject]@{ Target=$Target; Mir=$mir } }

if ($Backend -eq 'LLVM') {
    $emitter = Get-PackagedTool mir-llvm
    if (!$emitter) {
        $emitter = "$PSScriptRoot/build/mir-llvm.exe"
        $src = "$PSScriptRoot/stage0/llvm.rs"
        [void][IO.Directory]::CreateDirectory("$PSScriptRoot/build")
        if (!(Test-Path -LiteralPath $emitter) -or
            (Get-Item -LiteralPath $src).LastWriteTimeUtc -gt (Get-Item -LiteralPath $emitter).LastWriteTimeUtc) {
            & rustc +stable-aarch64-pc-windows-gnullvm --edition 2024 $src -o $emitter
            if ($LASTEXITCODE) { throw 'Failed to build the MIR to LLVM emitter.' }
        }
    }
    $llvm = "$dir/program.ll"
    & $emitter "$dir/selection.txt" $llvm
    if ($LASTEXITCODE) { throw 'LLVM emission failed. See selection.txt and the MIR.' }
    $exe = "$dir/$name.exe"
    $candidate = "$dir/$([guid]::NewGuid()).exe"
    $native = $null
    try {
        & clang --target=aarch64-w64-windows-gnu "-O$Optimization" -nostdlib `
            '-Wl,--entry,entry,--subsystem,console,--no-insert-timestamp' $llvm -lkernel32 -o $candidate
        if ($LASTEXITCODE) { throw 'Failed to link LLVM IR for ARM64.' }
        # Trusted inputs only. There is no model check or fuel limit for LLVM.
        if ($Run) {
            & $candidate
            $native = $LASTEXITCODE
            if ($native -eq 256) { throw 'LLVM runtime fault.' }
            if ($native -lt 0 -or $native -gt 255) { throw "Unexpected Windows exit code $native." }
        }
        [IO.File]::Move($candidate, $exe, $true)
    } finally {
        if (Test-Path -LiteralPath $candidate) { Remove-Item -LiteralPath $candidate }
    }
    return [pscustomobject]@{ Target=$Target; Backend='LLVM'; NativeExit=$native; Executable=$exe; Mir=$mir; LLVM=$llvm }
}

. "$PSScriptRoot/stage0/Emit.ps1"
$assembly = ConvertTo-StageAssembly $code
$assembly | Set-Content -LiteralPath "$dir/entry.s" -Encoding ascii
$candidate = "$dir/linked.tmp"
& clang --target=aarch64-w64-windows-gnu -nostdlib '-Wl,--entry,entry,--subsystem,console,--no-insert-timestamp' "$dir/entry.s" -o $candidate
if ($LASTEXITCODE) { throw 'Failed to link the ARM64 executable.' }

# Execute the actual linked image on the model first. Faults, strict
# arithmetic overflow and exhausted fuel must not launch the candidate.
$model = & "$PSScriptRoot/../../arm64-model/arm64-run/Run.ps1" -PE $candidate -Checker $Checker -Fuel $Fuel -Directory "$dir/model"
if ($model.ExitCode -gt 255) { throw 'Modeled main returned a non-byte value.' }
$exe = "$dir/$name.exe"
Move-Item -LiteralPath $candidate -Destination $exe -Force
$native = $null
if ($Run) {
    & $exe
    $native = $LASTEXITCODE
    if ($native -ne $model.ExitCode) { throw "ARM64 model returned $($model.ExitCode), native Windows returned $native." }
}
[pscustomobject]@{ Target=$Target; ModelExit=$model.ExitCode; NativeExit=$native; Executable=$exe; Mir=$mir }
