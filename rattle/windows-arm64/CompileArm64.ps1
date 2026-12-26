#requires -Version 7.4
# Compile trusted scalar programs. The native Rattle backend writes the PE.
# AnTT executes it before publication and also supplies the default front end.
[CmdletBinding()]
param(
    [Parameter(Position=0)][string]$Source = "$PSScriptRoot/examples/stage0.rt",
    [string[]]$Library = @(),
    [string]$Emitter,
    [string]$Compiler,
    [string]$Directory,
    [string]$Checker,
    [ValidateRange(1,100000)][int]$Fuel = 4096,
    [switch]$Run
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
. "$PSScriptRoot/Tools.ps1"
if (!$Emitter) { $Emitter = Get-PackagedTool rattle-arm64 }
if (!$Emitter) { throw 'Build stage0/BuildArm64Backend.ps1 and pass its Executable path to -Emitter.' }
$Emitter = (Resolve-Path -LiteralPath $Emitter).Path
if (!$Directory) { $Directory = "$PSScriptRoot/build/arm64/$([guid]::NewGuid())" }
$buildId = [guid]::NewGuid()
if ($Compiler) {
    if ($Library.Count) { throw 'The Rattle front end takes one trusted source file.' }
    $sourceFile = Get-Item -LiteralPath $Source -ErrorAction Stop
    if ($sourceFile.PSIsContainer -or $sourceFile.Extension -cne '.rt') {
        throw 'Pass one .rt file with -Compiler.'
    }
    $Compiler = (Resolve-Path -LiteralPath $Compiler).Path
    $dir = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($Directory,$PWD.Path)).FullName
    $inputPath = "$dir/candidate-$buildId.rmi"
    $front = [pscustomobject]@{ Mir="$dir/$($sourceFile.BaseName).rmi"; Target='aarch64-windows' }
} elseif ($Source.EndsWith('.rmi', [StringComparison]::Ordinal)) {
    if ($Library.Count) { throw 'A packed MIR program must already contain every function.' }
    $inputPath = (Get-Item -LiteralPath $Source -ErrorAction Stop).FullName
    $dir = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($Directory,$PWD.Path)).FullName
    $front = [pscustomobject]@{ Mir=$inputPath; Target='aarch64-windows' }
} else {
    $front = & "$PSScriptRoot/Stage0.ps1" $Source -Library $Library -Checker $Checker -Directory $Directory -MirOnly
    $dir = Split-Path -Parent $front.Mir
    $inputPath = "$dir/selection.txt"
}
$output = Join-Path $dir ([IO.Path]::GetFileName($front.Mir))
$exe = [IO.Path]::ChangeExtension($output,'exe')
$candidate = "$dir/candidate-$buildId.exe"
$pendingObject = "$dir/candidate-$buildId.rto"
$object = [IO.Path]::ChangeExtension($output,'rto')
try {
    if ($Compiler) {
        $message = & $Compiler $sourceFile.FullName $inputPath 2>&1 | Out-String
        if ($LASTEXITCODE) { throw "Rattle front end failed ($LASTEXITCODE). $message" }
    }
    # Direct emits one closed program, named identically at both steps.
    $message = & $Emitter object --baseline --crate-name app --output $pendingObject $inputPath 2>&1 | Out-String
    if ($LASTEXITCODE) { throw "ARM64 object step failed ($LASTEXITCODE). $message" }
    $message = & $Emitter link --unproved --crate-name app --output $candidate $pendingObject 2>&1 | Out-String
    if ($LASTEXITCODE) { throw "ARM64 link step failed ($LASTEXITCODE). $message" }
    $model = & "$PSScriptRoot/../../arm64-model/arm64-run/Run.ps1" -PE $candidate -Checker $Checker `
        -Fuel $Fuel -Directory "$dir/model"
    if ($model.ExitCode -gt 255) { throw 'Modeled main returned a non-byte value.' }
    if ($Compiler) { [IO.File]::Move($inputPath, $front.Mir, $true) }
    [IO.File]::Move($pendingObject, $object, $true)
    [IO.File]::Move($candidate, $exe, $true)
} finally {
    if ($Compiler) { [IO.File]::Delete($inputPath) }
    [IO.File]::Delete($pendingObject)
    [IO.File]::Delete($candidate)
}
$native = $null
if ($Run) {
    & $exe
    $native = $LASTEXITCODE
    if ($native -ne $model.ExitCode) { throw "ARM64 model returned $($model.ExitCode), native Windows returned $native." }
}
[pscustomobject]@{
    Target=$front.Target; Backend='Rattle'; ModelExit=$model.ExitCode; NativeExit=$native
    Executable=$exe; Object=$object; Mir=$front.Mir
}
