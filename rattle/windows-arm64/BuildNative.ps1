#requires -Version 7.4
# Build one program, and every crate below it, from the sources in this repository.
# rattle-build checks the crates and writes their MIR. mir-native turns the MIR
# into LLVM IR, and clang makes the executable from that and native/linux.c.
[CmdletBinding()]
param(
    [Parameter(Mandatory,Position=0)][string]$Source,
    [Parameter(Mandatory)][string]$Compiler,
    # Labels as in BUILD.bazel. library/std is always there.
    [string[]]$Crate = @(),
    [Parameter(Mandatory)][string]$Directory,
    [ValidateRange(0,3)][int]$Optimization = 1,
    [ValidateRange(1,64)][int]$Jobs = 6
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = $PSScriptRoot
$rattle = (Resolve-Path "$win/..").Path
. "$win/Tools.ps1"
. "$win/stage0/BootstrapGraph.ps1"
. "$win/stage0/BootstrapSources.ps1"
. "$win/native/Library.ps1"
. "$win/native/Compiler.ps1"
$Source = (Resolve-Path -LiteralPath $Source).Path
$Compiler = (Resolve-Path -LiteralPath $Compiler).Path
$folder = [IO.Directory]::CreateDirectory([IO.Path]::GetFullPath($Directory, $PWD.Path)).FullName
foreach ($name in 'mir','ir') {
    # Only files of an earlier run of this script are here.
    $path = [IO.Directory]::CreateDirectory("$folder/$name").FullName
    Get-ChildItem -LiteralPath $path -File | Where-Object Extension -in '.mir','.ll','.o' | Remove-Item
}

# The compiler gets paths from the rattle folder, so that its output does not
# depend on where the repository is.
function Get-ShortPath([string]$Path) { [IO.Path]::GetRelativePath($rattle, $Path).Replace('\','/') }

# A compiler from Stage 0 builds for Linux, and any other counts a crate for Linux as
# one for Windows. Sources that Stage 0 builds too name both.
function Copy-ForNative([string]$From, [string]$To) {
    $text = [IO.File]::ReadAllText($From).Replace('#![targets("aarch64-windows", "x86_64-linux")]', '#![targets("x86_64-linux")]')
    [IO.File]::WriteAllText($To, $text)
}
if ((Split-Path $Source) -ceq (Resolve-Path "$win/stage0/bootstrap").Path) {
    # The path is the same for each generation, since it is in their MIR.
    [void][IO.Directory]::CreateDirectory("$win/build/native/app")
    $copy = "$win/build/native/app/$(Split-Path $Source -Leaf)"
    Copy-ForNative $Source $copy
    $Source = $copy
}

$replaced = @{}
$roots = @{}
$windows = New-WindowsLibrary "$win/build/native/library"
foreach ($label in $windows.Keys) { $roots[$label] = Get-ShortPath $windows[$label] }
$codegen = 'compiler/backend/codegen'
if ($Crate -like 'compiler/*') {
    $replaced = Get-ReplacedDependencies
    $stand = New-WindowsCodegen "$win/build/native/codegen"
    Copy-ForNative "$stand/lib.rt" "$stand/lib.rt"
    $roots[$codegen] = Get-ShortPath "$stand/lib.rt"
    $changed = New-WindowsCompiler "$win/build/native/compiler"
    foreach ($label in $changed.Keys) { $roots[$label] = Get-ShortPath $changed[$label] }
}
$ordered = [ordered]@{}
foreach ($label in @('library/std') + $Crate) {
    foreach ($it in Get-BootstrapGraph $label $replaced) { $ordered[$it.Label] = $it }
}
function Get-CrateName([string]$Label) { ($Label -split '[:/]')[-1] }
$names = [Collections.Generic.List[string]]::new()
$lines = foreach ($it in $ordered.Values) {
    if ($names.Contains($it.Name)) { throw "Repeated crate name $($it.Name)." }
    $names.Add($it.Name)
    $file = if ($roots.ContainsKey($it.Label)) { $roots[$it.Label] } else { $it.Root }
    if (!$file) { throw "No source for $($it.Label)." }
    $kind = if ($it.Label -like 'library/*') { 'library' } else { 'crate' }
    '{0}|{1}|{2}|{3}' -f $it.Name, $file, $kind, (@($it.Dependencies | ForEach-Object { Get-CrateName $_ } | Select-Object -Unique) -join ',')
}
$main = [IO.Path]::GetFileNameWithoutExtension($Source).Replace('-','_')
$needs = @('core','std') + @($Crate | ForEach-Object { Get-CrateName $_ }) | Select-Object -Unique
$lines = @($lines) + "$main|$(Get-ShortPath $Source)|crate|$($needs -join ',')"
$names.Add($main)
[IO.File]::WriteAllText("$folder/manifest.txt", ($lines -join "`n") + "`n")

function Invoke-Step([string]$Step, [scriptblock]$Command) {
    $clock = [Diagnostics.Stopwatch]::StartNew()
    & $Command | ForEach-Object { Write-Host $_ }
    if ($LASTEXITCODE -ne 0) { throw "$Step failed ($LASTEXITCODE)." }
    Write-Host ('{0} took {1:n1} s' -f $Step, $clock.Elapsed.TotalSeconds)
}
Push-Location $rattle
try { Invoke-Step 'Rattle' { & $Compiler (Get-ShortPath "$folder/manifest.txt") (Get-ShortPath "$folder/mir") 2>&1 } }
finally { Pop-Location }

$emitter = "$win/build/native/mir-native.exe"
$newest = (Get-ChildItem "$win/native/*.rs" | Measure-Object LastWriteTimeUtc -Maximum).Maximum
[void][IO.Directory]::CreateDirectory("$win/build/native")
Invoke-Alone $emitter {
    if (!(Test-Path $emitter) -or (Get-Item $emitter).LastWriteTimeUtc -lt $newest) {
        Invoke-Step 'rustc' { rustc --edition 2024 -O "$win/native/main.rs" -o $emitter }
    }
}
$files = $names | ForEach-Object { "$folder/mir/$_.mir" }
Invoke-Step 'mir-native' { & $emitter $main "$folder/ir" ($Jobs * 4) @files }

Copy-Item -LiteralPath "$win/native/linux.c" -Destination "$folder/ir/linux.c"
$clock = [Diagnostics.Stopwatch]::StartNew()
$objects = Get-ChildItem "$folder/ir/*" -Include '*.ll','linux.c' | Sort-Object Length -Descending |
    ForEach-Object -ThrottleLimit $Jobs -Parallel {
        $said = clang "-O$using:Optimization" -Wno-override-module -c $_.FullName -o "$($_.FullName).o" 2>&1
        if ($LASTEXITCODE -ne 0) { throw "clang failed on $($_.Name): $($said | Select-Object -First 5)" }
        "$($_.FullName).o"
    }
Write-Host ('clang took {0:n1} s' -f $clock.Elapsed.TotalSeconds)
$executable = "$folder/$main.exe"
# A response file keeps the command short.
[IO.File]::WriteAllLines("$folder/ir/objects.txt", @($objects | Sort-Object | ForEach-Object { '"' + $_.Replace('\','/') + '"' }))
Invoke-Step 'link' { clang "@$folder/ir/objects.txt" -o $executable -lsynchronization -lbcrypt '-Wl,--no-insert-timestamp' }
[pscustomobject]@{ Executable=$executable; Mir="$folder/mir"; Manifest="$folder/manifest.txt" }
