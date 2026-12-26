function New-BootstrapTestExecutable($Build, [string]$Adapter, [string]$Entry, [int]$Level, [string]$Path, [string[]]$Flags = @()) {
    $objects = @($Build.LinkInputs | Where-Object { (Split-Path -Leaf $_) -ne 'runtime.obj' })
    if ($Build.PSObject.Properties['StackFlags']) { $Flags += $Build.StackFlags }
    & clang --target=aarch64-w64-windows-gnu "-O$Level" @Flags -ffunction-sections -ffreestanding -nostdlib -Wall -Werror `
        "-Wl,--entry,$Entry,--subsystem,console" $Build.LLVM "$PSScriptRoot/$Adapter" @objects -lkernel32 -o $Path
    if ($LASTEXITCODE) { throw "Failed to link $Adapter at -O$Level." }
}

function Test-BootstrapRace($Build, [int]$Level, [string]$Path) {
    New-BootstrapTestExecutable $Build 'bootstrap/race.c' race_entry $Level $Path
    # A fresh process initializes a new shared static for each race.
    foreach ($round in 1..16) {
        & $Path
        if ($LASTEXITCODE -ne 42) { throw "Race $round returned $LASTEXITCODE at -O$Level." }
    }
}

function Test-BootstrapProgram($Build, [string]$Name, [string]$Directory) {
    if ($Build.NativeExit -ne 42) { throw "Compiler $Name returned $($Build.NativeExit)." }
    foreach ($level in 0,2) {
        $exe = "$Directory/check$level.exe"
        New-BootstrapTestExecutable $Build 'huffman/checked.c' checked_entry $level $exe
        & $exe
        if ($LASTEXITCODE -ne 42) { throw "Checked $Name returned $LASTEXITCODE at -O$level." }
        Write-Host "Compiler $Name and allocation checks passed at -O$level."
    }
}
