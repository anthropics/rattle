#requires -Version 7.4
# Run once on a developer machine. The extracted kit needs only PowerShell and LLVM MinGW.
[CmdletBinding()]
param(
    [string]$StageCache = "$PSScriptRoot/build/compiler-cache",
    [string]$AnttTargetDir = "$PSScriptRoot/../../antt/target",
    [switch]$WithCompiler
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $true
$root = (Resolve-Path "$PSScriptRoot/../..").Path
$build = (New-Item -ItemType Directory -Force "$PSScriptRoot/build").FullName
$frontend = "$PSScriptRoot/frontend/dialect"
$toolchain = '+stable-aarch64-pc-windows-gnullvm'
$AnttTargetDir = [IO.Path]::GetFullPath($AnttTargetDir, $PWD.Path)
cargo $toolchain build --release --locked --manifest-path "$root/antt/Cargo.toml" --target-dir $AnttTargetDir -j 4 -p antt
$checker = (Resolve-Path "$AnttTargetDir/release/antt.exe").Path
cargo $toolchain build --release --locked --manifest-path "$frontend/Cargo.toml" --target-dir "$frontend/target" --bin rt-kernel
rustc $toolchain --edition 2024 -O "$PSScriptRoot/frontend/main.rs" -o "$build/control-release.exe"
rustc $toolchain --edition 2024 -O "$PSScriptRoot/stage0/llvm.rs" -o "$build/mir-llvm-release.exe"

$options = @{ Checker=$checker; BatchesPerCheck=4; StageCache=$StageCache }
$backend = & "$PSScriptRoot/stage0/BuildArm64Backend.ps1" @options
$packed = & "$PSScriptRoot/stage0/TestPackedMir.ps1" @options -Emitter $backend.Executable
& "$PSScriptRoot/stage0/TestArm64Backend.ps1" -Checker $checker -Emitter $backend.Executable -Smoke
$parser = & "$PSScriptRoot/stage0/BuildSyntax.ps1" -Checker $checker -BatchesPerCheck 4 -StageCache $StageCache
& "$PSScriptRoot/stage0/TestParser.ps1" -Parser $parser.Executable
if ($WithCompiler) {
    $compiler = & "$PSScriptRoot/stage0/TestCompilerCrate.ps1" compile @options -Optimization 2 `
        -ModuleCache "$build/checker-cache"
    $null = & "$PSScriptRoot/stage0/TestNativeCompiler.ps1" -Compiler $compiler.Executable `
        -Emitter $backend.Executable -Checker $checker
}
$win = 'rattle/windows-arm64'
$archive = "$build/rattle-windows-arm64.zip"
$temp = "$build/$([guid]::NewGuid()).zip"
$zip = [IO.Compression.ZipFile]::Open($temp, 'Create')
function Add-KitFile([string]$Path, [string]$Name) {
    if (!$Name) { $Name = [IO.Path]::GetRelativePath($root, $Path).Replace('\','/') }
    # Opening each file follows the AnTT library symlinks even on a checkout
    # where tar would have stored links to files outside the kit.
    [void][IO.Compression.ZipFileExtensions]::CreateEntryFromFile($zip, $Path, $Name)
}
try {
    Add-KitFile $checker "$win/tools/antt.exe"
    Add-KitFile "$frontend/target/release/rt-kernel.exe" "$win/tools/rt-kernel.exe"
    Add-KitFile "$build/mir-llvm-release.exe" "$win/tools/mir-llvm.exe"
    Add-KitFile $backend.Executable "$win/tools/rattle-arm64.exe"
    Add-KitFile $packed.Mir "$win/examples/loop.rmi"
    if ($WithCompiler) { Add-KitFile $compiler.Executable "$win/tools/rattle-compile.exe" }
    Add-KitFile $parser.Executable "$win/tools/rattle-parse.exe"
    Add-KitFile "$build/control-release.exe" "$win/tools/frontend.exe"
    Add-KitFile "$PSScriptRoot/Portable.md" 'README.md'
    foreach ($pattern in @(
        'LICENSE','antt/LICENSE','rattle/LICENSE','rattle/third_party/adler2/LICENSE-*',
        'rattle/third_party/lean-zip/LICENSE','antt/lib/antt-project.json','antt/lib/native/antt-project.json',
        "$win/Build.ps1","$win/Control.ps1","$win/Tools.ps1","$win/Test.ps1","$win/TestControl.ps1",
        "$win/CompileArm64.ps1","$win/stage0/BuildArm64Backend.ps1","$win/stage0/TestArm64Backend.ps1",
        "$win/stage0/bootstrap/arm64/*.rt","$win/stage0/TestPackedMir.ps1","$win/stage0/bootstrap/packed_examples.rt",
        "$win/stage0/TestTypeSupport.ps1","$win/stage0/bootstrap/type_support.rt","$win/stage0/InspectPending.ps1",
        "$win/stage0/BuildSyntax.ps1","$win/stage0/TestSyntax.ps1","$win/stage0/TestParser.ps1",
        "$win/stage0/bootstrap/rattle-parse.rt","$win/stage0/bootstrap/syntax.rt",
        "$win/stage0/TestCompilerCrate.ps1","$win/stage0/BootstrapGraph.ps1",
        "$win/stage0/bootstrap/expansion.rt","$win/stage0/bootstrap/types.rt","$win/stage0/bootstrap/traits.rt",
        "$win/stage0/TestResolverSupport.ps1","$win/stage0/bootstrap/resolver_support.rt",
        "$win/stage0/bootstrap/resolver_values.rt","$win/stage0/bootstrap/resolve.rt","$win/stage0/bootstrap/lower.rt",
        "$win/stage0/TestElaborationSupport.ps1","$win/stage0/bootstrap/elaboration_support.rt",
        "$win/stage0/bootstrap/heap.rt","$win/stage0/bootstrap/rattle-compile.rt","$win/stage0/TestNativeCompiler.ps1",
        "$win/stage0/bootstrap/borrowck.rt","$win/stage0/bootstrap/typeck.rt",
        'rattle/library/std/src/third_party/llvm_libc/LICENSE.TXT',
        "$win/stage0/bootstrap/layout.rt","$win/stage0/bootstrap/foreign.rt","$win/stage0/bootstrap/field_order.rt",
        "$win/stage0/TestCliArguments.ps1","$win/stage0/ArgumentSources.ps1",
        "$win/stage0/bootstrap/cli_arguments.rt","$win/stage0/bootstrap/cli_text.rt",
        'rattle/compiler/cli/bootstrap/src/main.rt','rattle/compiler/cli/src/arguments.rt',
        'rattle/compiler/backend/runtime/src/launch.rt',
        "$win/stage0/SourceText.cs","$win/stage0/TestSourceText.ps1",
        "$win/Stage0.ps1","$win/stage0/Emit.ps1","$win/stage0/TestLLVM.ps1","$win/stage0/Test.ps1","$win/stage0/TestTargets.ps1",
        "$win/stage0/Zlib.ps1","$win/stage0/TestZlib.ps1",
        "$win/stage0/Inflate.ps1","$win/stage0/TestInflate.ps1",
        "$win/stage0/huffman/inflater/main.rt","$win/stage0/huffman/checked.c",
        "$win/stage0/TestCodes.ps1","$win/stage0/core.rt","$win/stage0/compiler_integers.rt","$win/stage0/memory.c",
        "$win/stage0/huffman/main.rt","$win/stage0/huffman/fixed/main.rt","$win/stage0/huffman/common/lib.rt","$win/stage0/huffman/bytes/lib.rt",
        "$win/stage0/TestRuntime.ps1","$win/stage0/TestArguments.ps1","$win/stage0/runtime.c","$win/stage0/std/*.rt",
        "$win/stage0/TestFiles.ps1","$win/stage0/bootstrap/files.rt",'rattle/compiler/cli/header/src/lib.rt',
        "$win/stage0/TestDriverFiles.ps1","$win/stage0/bootstrap/driver_files.rt",'rattle/compiler/driver/files/src/*.rt',
        "$win/stage0/TestDisk.ps1","$win/stage0/BootstrapSources.ps1","$win/stage0/bootstrap/disk.rt",
        "$win/stage0/TestDiagnostics.ps1","$win/stage0/bootstrap/diagnostics.rt","$win/stage0/bootstrap/stderr.c",'rattle/compiler/cli/src/lib.rt',
        "$win/stage0/TestMemo.ps1","$win/stage0/bootstrap/memo.rt",'rattle/compiler/base/memo/src/lib.rt',
        "$win/stage0/Stages.ps1","$win/stage0/Fragments.ps1","$win/stage0/TestStageCache.ps1",
        "$win/stage0/TestArc.ps1","$win/stage0/bootstrap/arc.rt",
        "$win/stage0/TestEncoding.ps1","$win/stage0/bootstrap/encoding.rt",'rattle/compiler/encoding/src/*.rt',
        'rattle/compiler/encoding/src/catalog/*.rt','rattle/compiler/encoding/src/compact/*.rt',
        "$win/stage0/slice_get.rt","$win/stage0/stream_get.rt",
        "$win/stage0/compiler_sync.rt","$win/stage0/compiler_traits.rt","$win/stage0/compiler_collections.rt",
        "$win/stage0/compiler_text.rt","$win/stage0/TestTypeValues.ps1","$win/stage0/bootstrap/type_values.rt",
        "$win/stage0/TestStack.ps1","$win/stage0/bootstrap/stack.rt",'rattle/compiler/base/stack/src/*.rt',
        "$win/stage0/TestPool.ps1","$win/stage0/bootstrap/pool.rt","$win/stage0/bootstrap/pool/lib.rt",
        'rattle/compiler/pool/src/agenda.rt','rattle/compiler/pool/src/chunk.rt',
        "$win/stage0/TestParallel.ps1","$win/stage0/bootstrap/parallel.rt",'rattle/compiler/pool/parallel/src/*.rt',
        "$win/stage0/TestObject.ps1","$win/stage0/bootstrap/object.rt",'rattle/compiler/backend/object/src/*.rt',
        'rattle/compiler/backend/object/src/stored/*.rt',
        "$win/stage0/TestExecutable.ps1","$win/stage0/bootstrap/executable.rt",'rattle/compiler/cli/sparse/src/*.rt',
        "$win/stage0/TestMir.ps1","$win/stage0/bootstrap/mir.rt",'rattle/compiler/mir/src/*.rt',
        "$win/stage0/TestWalk.ps1","$win/stage0/bootstrap/walk.rt",'rattle/compiler/base/walk/src/*.rt',
        'rattle/compiler/base/walk/src/third_party/*.rt','rattle/compiler/base/walk/src/third_party/delayed_set/*',
        "$win/stage0/TestBase.ps1","$win/stage0/bootstrap/base.rt","$win/stage0/bootstrap/reports.rt",
        "$win/stage0/bootstrap/source.rt","$win/stage0/bootstrap/claims.rt",
        "$win/stage0/BootstrapChecks.ps1","$win/stage0/bootstrap/filter.rt",
        "$win/stage0/bootstrap/index.rt",'rattle/compiler/base/src/*.rt',
        'rattle/compiler/base/src/item_index/*.rt','rattle/compiler/base/src/item/*.rt',
        "$win/stage0/TestLimits.ps1","$win/stage0/bootstrap/limits.rt",'rattle/compiler/limits/src/*.rt',
        'rattle/compiler/lemmas/std/src/lib.rt','rattle/compiler/lemmas/goals/src/lib.rt',
        "$win/stage0/bootstrap/race.rt","$win/stage0/bootstrap/race.c",
        'rattle/compiler/cli/src/disk.rt','rattle/library/os/src/intrinsics.rt',
        'rattle/examples/zlib/benchmark/sources.txt','rattle/examples/zlib/benchmark/corpus.sha256',
        "$win/zlib/Benchmark.ps1","$win/zlib/Prepare.ps1","$win/zlib/baselines.c",
        "$win/zlib/LLVM.ps1","$win/zlib/Filter.ps1","$win/zlib/Test.ps1",
        "$win/zlib/Verify.ps1","$win/zlib/TestVerification.ps1","$win/zlib/TestHuffman.ps1"
    )) {
        foreach ($file in Get-Item "$root/$pattern") { Add-KitFile $file.FullName }
    }
    # The compiler crate tests read dependency edges from the same
    # manifests as the checkout. The runtime replaces the library sources.
    $rattle = "$root/rattle"
    . "$PSScriptRoot/stage0/BootstrapGraph.ps1"
    $manifests = foreach ($label in 'compiler/elaborate','compiler/lower','compiler/borrowck') {
        foreach ($dep in Get-BootstrapGraph $label) { $dep.Label.Split(':')[0] }
    }
    foreach ($folder in $manifests | Sort-Object -Unique) {
        Add-KitFile "$rattle/$folder/BUILD.bazel"
    }
    foreach ($folder in 'syntax','syntax/expand','types','traits','backend/abi/layout','backend/abi/ffi/foreign','lower/order','resolve','typeck','traits/held','elaborate','body','known','lower','borrowck') {
        Get-ChildItem -LiteralPath "$rattle/compiler/$folder/src" -Recurse -File -Filter '*.rt' |
            ForEach-Object { Add-KitFile $_.FullName }
    }
    foreach ($notice in 'COPYRIGHT','LICENSE-APACHE','LICENSE-MIT') {
        Add-KitFile "$rattle/compiler/lower/order/src/third_party/field_order/$notice"
        Add-KitFile "$rattle/compiler/backend/abi/layout/src/third_party/enum_layout/$notice"
    }
    # Follow the reference front end's project graph, including the language
    # libraries shared with the MIR proofs. Resolve the rattle/antt/lib
    # symlink to the kit's single copy of AnTT. Some mounts refer to self.
    $pending = [Collections.Generic.Queue[string]]::new()
    $seen = [Collections.Generic.HashSet[string]]::new()
    $pending.Enqueue("$win/stage0")
    while ($pending.Count) {
        $library = $pending.Dequeue()
        if (!$seen.Add($library)) { continue }
        $name = "$library/antt-project.json"
        $project = Get-Content -Raw -LiteralPath "$root/$name" | ConvertFrom-Json -AsHashtable
        foreach ($key in @($project.mounts.Keys)) {
            $path = [IO.Path]::GetFullPath("$root/$library/$($project.mounts[$key])")
            $dest = [IO.Path]::GetRelativePath($root,$path).Replace('\','/')
            if ($dest -match '^rattle/(antt/lib(?:/.*)?)$') {
                $project.mounts[$key] = [IO.Path]::GetRelativePath("$root/$library","$root/$($Matches[1])").Replace('\','/')
            } elseif ($dest.StartsWith('rattle/')) {
                $pending.Enqueue($dest)
            } elseif (!$dest.StartsWith('antt/lib')) { throw "Unexpected stage 0 mount: $dest" }
        }
        $writer = [IO.StreamWriter]::new($zip.CreateEntry($name).Open())
        try { $writer.Write(($project | ConvertTo-Json -Depth 8).ReplaceLineEndings("`n") + "`n") }
        finally { $writer.Dispose() }
        Get-ChildItem -LiteralPath "$root/$library/src" -Recurse -File -Filter *.antt |
            ForEach-Object { Add-KitFile $_.FullName }
    }
    foreach ($dir in @(
        'arm64-model/arm64','arm64-model/arm64-user','arm64-model/arm64-run','arm64-model/hardware',
        'arm64-model/arm64-mir','antt/lib/native-text',
        'antt/lib/src','antt/lib/native/src',"$win/examples","$win/model","$win/control",
        "$win/stage0/zlib","$win/zlib/llvm","$win/zlib/proof",'rattle/examples/zlib/format/specs',
        'rattle/examples/zlib/format/src','rattle/examples/zlib/lemmas/specs','rattle/third_party/adler2/checksum',
        'rattle/third_party/lean-zip','rattle/examples/zlib/variants/faster/src',
        'rattle/examples/zlib/variants/lean_zip/src'
    ) + @('bytes','common','blocks','deflate','inflate','zip' | ForEach-Object { "rattle/examples/zlib/$_/src" })) {
        Get-ChildItem "$root/$dir" -File -Recurse -Include *.rt,*.antt,antt-project.json,*.c,*.h,*.s,Image.ps1,Run.ps1,Test.ps1 |
            ForEach-Object { Add-KitFile $_.FullName }
    }
} finally { $zip.Dispose() }
Move-Item -LiteralPath $temp -Destination $archive -Force
Get-FileHash -LiteralPath $archive
