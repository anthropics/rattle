#requires -Version 7.4
# Compile trusted scalar Rattle sources. Only the reference front end and
# the executable model use AnTT. The native Rattle backend writes the PE.
[CmdletBinding()]
param(
    [Parameter(Position=0)][string]$Source = "$PSScriptRoot/examples/stage0.rt",
    [string[]]$Library = @(),
    [string]$Emitter,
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
$front = & "$PSScriptRoot/Stage0.ps1" $Source -Library $Library -Checker $Checker -Directory $Directory -MirOnly
$dir = Split-Path -Parent $front.Mir
$exe = [IO.Path]::ChangeExtension($front.Mir,'exe')
$candidate = "$dir/candidate-$([guid]::NewGuid()).exe"
$object = [IO.Path]::ChangeExtension($front.Mir,'rto')
try {
    # Direct emits one closed program, named identically at both steps.
    $message = & $Emitter object --baseline --crate-name app --output $object "$dir/selection.txt" 2>&1 | Out-String
    if ($LASTEXITCODE) { throw "ARM64 object step failed ($LASTEXITCODE). $message" }
    $message = & $Emitter link --unproved --crate-name app --output $candidate $object 2>&1 | Out-String
    if ($LASTEXITCODE) { throw "ARM64 link step failed ($LASTEXITCODE). $message" }
    $model = & "$PSScriptRoot/../../arm64-model/arm64-run/Run.ps1" -PE $candidate -Checker $Checker `
        -Fuel $Fuel -Directory "$dir/model"
    if ($model.ExitCode -gt 255) { throw 'Modeled main returned a non-byte value.' }
    [IO.File]::Move($candidate, $exe, $true)
} finally { [IO.File]::Delete($candidate) }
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
