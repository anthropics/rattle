#requires -Version 7.4
[CmdletBinding()]
param([string]$Emitter, [string]$Packer, [string]$Checker, [string]$StageCache,
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1, [string]$Directory)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$win/Tools.ps1"
if (!$Directory) { $Directory = "$win/build/stage0/packed tests $([guid]::NewGuid())" }
$root = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($Directory,$PWD.Path)).FullName
$settings = @{Checker=$Checker; StageCache=$StageCache; BatchesPerCheck=$BatchesPerCheck}
if (!$Emitter) { $Emitter = Get-PackagedTool rattle-arm64 }
if (!$Emitter) { $Emitter = (& "$PSScriptRoot/BuildArm64Backend.ps1" @settings).Executable }
if (!$Packer) { $Packer = (& "$PSScriptRoot/BuildArm64Backend.ps1" @settings -PackExamples).Executable }

$programs = @('loop','missing','division','expired','version','wide_store','wide_load' | ForEach-Object { "$root/$_.rmi" })
& $Packer @programs
if ($LASTEXITCODE -ne 42) { throw "Packing examples failed ($LASTEXITCODE)." }
$actual = & "$win/CompileArm64.ps1" $programs[0] -Directory "$root/native 東京" -Checker $Checker -Emitter $Emitter -Run
if ($actual.ModelExit -ne 42 -or $actual.NativeExit -ne 42) { throw 'Incorrect packed program result.' }

# The two input paths must agree all the way through object serialization,
# including unwind data. Use compact IDs for the textual stream.
$ops = @(
    'entry 1 0','function 1 0','frame 5 0','imm 0 0','save 0 0','block','loop',
    'load','save 0 1','load 1 1','imm 0 42','lo','save 0 2','load 0 2','if',
    'load 0 1','imm 1 7','call 2 2','save 0 1','load 0 1','save','exit',
    'else','exit 1 0','fi','repeat','end','load','save 0 1','load 0 1','return','finish',
    'function 2 2','frame 3 0','load 1 0','load 0 1','add','save 0 2','load 0 2','return','finish'
)
$records = foreach ($op in $ops) {
    $tag,$a,$b = ($op + ' 0 0').Split(' ')[0..2]
    '("' + $tag + '", ' + $a + ', ' + $b + ') ∷ '
}
[IO.File]::WriteAllText("$root/expected.txt",($records -join '') + "[]`n")
& $Emitter object --baseline --crate-name app --output "$root/expected.rto" "$root/expected.txt"
if ($LASTEXITCODE -or (Get-FileHash "$root/expected.rto").Hash -cne (Get-FileHash $actual.Object).Hash) {
    throw 'The Rattle MIR selector and the expected instruction sequence produced different objects.'
}
$bytes = [IO.File]::ReadAllBytes($programs[0])
$bytes[0] = $bytes[0] -bxor 1
[IO.File]::WriteAllBytes("$root/corrupt.rmi",$bytes)
[IO.File]::WriteAllBytes("$root/short.rmi",[byte[]]@(1,2))
[IO.File]::WriteAllText("$root/keep.rto",'old')
foreach ($path in @($programs[1..6]) + @("$root/corrupt.rmi","$root/short.rmi")) {
    $errorText = & $Emitter object --baseline --crate-name app --output "$root/keep.rto" $path 2>&1 | Out-String
    if ($LASTEXITCODE -ne 1 -or !$errorText.Contains('unsupported or malformed') -or
        [IO.File]::ReadAllText("$root/keep.rto") -cne 'old') { throw "Failed to reject $path. $errorText" }
}
Write-Host "Packed MIR loop returned 42 in the model and on Windows. The objects match and all eight rejection cases passed."
$actual
