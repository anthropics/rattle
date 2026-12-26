#requires -Version 7.4
# Run in a fresh PowerShell process. Rebuild everything from the archive alone.
[CmdletBinding()]
param([string]$Archive = "$PSScriptRoot/build/rattle-windows-arm64.zip", [switch]$Smoke)
$ErrorActionPreference = 'Stop'
$llvm = if ($Smoke) { '' } else { Split-Path -Parent (Get-Command clang.exe -CommandType Application).Source }
$dest = Join-Path "$PSScriptRoot/build" "portable test $([guid]::NewGuid())"
[IO.Compression.ZipFile]::ExtractToDirectory((Resolve-Path -LiteralPath $Archive).Path, $dest)
$win = "$dest/rattle/windows-arm64"
Write-Host "Testing extracted kit in $dest"
if (Test-Path -LiteralPath "$win/build") { throw 'Archive contains build outputs.' }
$test = @'
$ErrorActionPreference = 'Stop'
Set-Location -LiteralPath $env:RATTLE_TEST_ROOT
$env:PATH = "$env:RATTLE_TEST_LLVM;$PSHOME;$env:SystemRoot\System32;$env:SystemRoot"
$env:CARGO_HOME = "$PWD/empty/cargo"
$env:RUSTUP_HOME = "$PWD/empty/rustup"
foreach ($tool in 'cargo','rustc','rustup') {
    if (Get-Command $tool -ErrorAction SilentlyContinue) { throw "Unexpected tool $tool" }
}
$executables = @('antt','frontend','rt-kernel','mir-llvm','rattle-arm64','rattle-parse')
$hasCompiler = Test-Path -LiteralPath "$PWD/tools/rattle-compile.exe"
if ($hasCompiler) { $executables += 'rattle-compile' }
foreach ($name in $executables) {
    $pe = [IO.File]::ReadAllBytes("$PWD/tools/$name.exe")
    if ([BitConverter]::ToUInt16($pe, [BitConverter]::ToInt32($pe, 60) + 4) -ne 0xaa64) {
        throw "$name is not ARM64"
    }
}
$tools = $env:PATH
try {
    $env:PATH = "$PSHOME;$env:SystemRoot\System32;$env:SystemRoot"
    foreach ($tool in 'clang','lld','link','rustc','cargo','rustup') {
        if (Get-Command $tool -ErrorAction SilentlyContinue) { throw "Unexpected tool $tool" }
    }
    ./stage0/TestSourceText.ps1
    ./stage0/TestArm64Backend.ps1 -Smoke
    ./stage0/TestParser.ps1
    if ($hasCompiler) { $null = ./stage0/TestNativeCompiler.ps1 }
    $program = ./CompileArm64.ps1 examples/loop.rmi -Run
    if ($program.NativeExit -ne 42 -or $program.ModelExit -ne 42) { throw 'Incorrect packed example result.' }
    $report = [IO.Directory]::CreateDirectory("$PWD/build/image stamp").FullName
    [IO.File]::WriteAllText("$report/antt-project.json",'{"name":"View","src":"."}')
    [IO.File]::WriteAllText("$report/Lib.antt","value : Type 1`nvalue = Type 0`n")
    $doc = & ./tools/antt.exe report --no-cache "$report/Lib.antt" | ConvertFrom-Json -AsHashtable
    $expected = (Get-FileHash ./tools/antt.exe).Hash.ToLowerInvariant()
    if ($LASTEXITCODE -or !$doc.antt.kernel_build.EndsWith(".bid-$expected")) {
        throw 'The packaged checker reported an incorrect Windows build ID.'
    }
    if ($env:RATTLE_TEST_SMOKE -eq '1') { exit 0 }
} finally { $env:PATH = $tools }
./Test.ps1
./TestControl.ps1
./stage0/Test.ps1 -Smoke
./stage0/TestLLVM.ps1 -Smoke
./stage0/TestArguments.ps1
./stage0/TestFiles.ps1
./stage0/TestDisk.ps1
./stage0/TestDiagnostics.ps1
./stage0/TestMemo.ps1
./stage0/TestArc.ps1
./stage0/TestLimits.ps1
./stage0/TestBase.ps1
./stage0/TestCodes.ps1
./stage0/TestInflate.ps1
./stage0/TestZlib.ps1
$checker = "$PWD/tools/antt.exe"
& $checker check -j 1 --no-cache --memory-limit 2GiB ./stage0/src
if ($LASTEXITCODE) { throw 'Reference target checks failed.' }
& $checker check -j 1 --no-cache ../../arm64-model/arm64/src
if ($LASTEXITCODE) { throw 'ARM64 core failed to check.' }
& $checker check -j 1 --no-cache ../../arm64-model/arm64-mir/src
if ($LASTEXITCODE) { throw 'ARM64 MIR proofs failed to check.' }
../../arm64-model/arm64-run/Test.ps1 -Checker $checker
../../arm64-model/hardware/Test.ps1 -Checker $checker
../../arm64-model/arm64-user/Test.ps1 -Checker $checker
./zlib/LLVM.ps1 -Verify
./zlib/Test.ps1 -LLVM
./stage0/TestRuntime.ps1 -Smoke -WithCodec
'hello' | ./build/llvm/compress.exe 6 > ./build/hello.zlib
./zlib/Verify.ps1 -StreamPath ./build/hello.zlib
./zlib/TestVerification.ps1
'@
$process = [Diagnostics.ProcessStartInfo]::new("$PSHOME/pwsh.exe")
$process.Environment['RATTLE_TEST_ROOT'] = $win
$process.Environment['RATTLE_TEST_SMOKE'] = if ($Smoke) { '1' } else { '0' }
$process.WindowStyle = [Diagnostics.ProcessWindowStyle]::Hidden
$process.Environment['RATTLE_TEST_LLVM'] = $llvm
$process.ArgumentList.Add('-NoProfile')
$process.ArgumentList.Add('-NonInteractive')
$process.ArgumentList.Add('-Command')
$process.ArgumentList.Add($test)
$child = [Diagnostics.Process]::Start($process)
$child.WaitForExit()
if ($child.ExitCode) { throw "Portable build or tests failed in $dest" }
Write-Host "Portable ARM64 tests passed without Rust. Built programs remain in $win/build"
