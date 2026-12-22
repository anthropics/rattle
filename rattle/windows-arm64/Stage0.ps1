#requires -Version 7.4
# Compile one trusted, standalone source file via the upstream reference front end.
[CmdletBinding()]
param(
    [Parameter(Position=0)][string]$Source = "$PSScriptRoot/examples/stage0.rt",
    [ValidateSet('aarch64-windows','x86_64-linux', IgnoreCase=$false)]
    [string]$Target = 'aarch64-windows',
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
if (!$Directory) { $Directory = "$PSScriptRoot/build/stage0/$name" }
if (!$PSBoundParameters.ContainsKey('Directory') -and $Target -eq 'x86_64-linux') {
    $Directory = "$PSScriptRoot/build/stage0/$Target/$name"
}
$dir = [IO.Directory]::CreateDirectory($Directory).FullName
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
$module = @"
from WinStage0 use compile, Output
from RattleReference.Prelude use [], flat_map, ◌∷◌
use RattleLanguage.Syntax as M
from RattleLanguage.Target use $platform

pub result : Output
result = compile $platform (flat_map (λ chunk. chunk) [ $($chunks -join ",`n  ") ])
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
