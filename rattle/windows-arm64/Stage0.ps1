#requires -Version 7.4
# Compile a trusted program via the upstream reference front end.
[CmdletBinding()]
param(
    [Parameter(Position=0)][string]$Source = "$PSScriptRoot/examples/stage0.rt",
    [ValidateSet('aarch64-windows','x86_64-linux', IgnoreCase=$false)]
    [string]$Target = 'aarch64-windows',
    [ValidateSet('Direct','LLVM')][string]$Backend = 'Direct',
    [ValidateRange(0,3)][int]$Optimization = 2,
    [ValidateRange(1,1024)][int]$StackReserveMiB,
    [string[]]$Library = @(),
    [switch]$Runtime,
    [switch]$StreamOnly,
    [switch]$Collections,
    [switch]$Staged,
    [switch]$StreamBatches,
    # Do the largest steps in smaller processes, for a program that needs more memory than there is.
    [switch]$InParts,
    [string]$ModuleCache,
    [string[]]$SplitNames = @(),
    [hashtable]$DeclarationGroups = @{},
    [ValidateRange(1,16)][int]$BatchesPerCheck = 1,
    [string]$StageCache,
    [hashtable]$BatchSize = @{},
    [hashtable]$Dependencies = @{},
    [switch]$MirOnly,
    [switch]$Run,
    [string[]]$ArgumentList = @(),
    [string]$Directory,
    [string]$Checker,
    [ValidateRange(1,100000)][int]$Fuel = 4096,
    [ValidateRange(1,100000000)][int]$ArenaNodes,
    [ValidateRange(1,64)][int]$MemoryGiB = 2
)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$arenaFlags = @()
if ($ArenaNodes) { $arenaFlags = @('--arena-nodes', $ArenaNodes) }
if ($StreamOnly -and !$Runtime) { throw '-StreamOnly requires -Runtime.' }
if ($Collections -and (!$Runtime -or $StreamOnly)) { throw '-Collections requires the full -Runtime profile.' }
if ($Staged -and $Backend -ne 'LLVM') { throw '-Staged requires -Backend LLVM.' }
if ($StackReserveMiB -and $Backend -ne 'LLVM') { throw '-StackReserveMiB requires -Backend LLVM.' }
if ($Dependencies.Count -and !$Staged) { throw '-Dependencies requires -Staged.' }
if ($ModuleCache -and !$StreamBatches) { throw '-ModuleCache requires -StreamBatches.' }
if ($ModuleCache) { $ModuleCache = [IO.Path]::GetFullPath($ModuleCache, $PWD.Path) }
if ($DeclarationGroups.Count -and !$SplitNames.Count) { throw '-DeclarationGroups requires -SplitNames.' }
if ($SplitNames.Count -and !$StreamBatches) { throw '-SplitNames requires -StreamBatches.' }
if ($BatchesPerCheck -gt 1 -and !$StreamBatches) { throw '-BatchesPerCheck requires -StreamBatches.' }
if ($BatchSize.Count -and !$Staged) { throw '-BatchSize requires -Staged.' }
if ($StageCache -and !$Staged) { throw '-StageCache requires -Staged.' }
if ($Runtime -and ($Backend -ne 'LLVM' -or $Target -ne 'aarch64-windows')) {
    throw 'The Windows runtime requires -Backend LLVM -Target aarch64-windows.'
}
if ($Run -and $MirOnly) { throw 'Choose either -MirOnly or -Run.' }
if ($ArgumentList.Count -and !($Run -and $Runtime)) { throw '-ArgumentList requires -Run and -Runtime.' }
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
$isTree = Test-Path -LiteralPath $sourcePath -PathType Container
$name = if ($isTree) { (Get-Item -LiteralPath $sourcePath).Name } else { [IO.Path]::GetFileNameWithoutExtension($sourcePath) }
if ($name -cnotmatch '^[a-zA-Z0-9_-]+$') { throw 'Use a simple filename for the input crate.' }
if (!$Directory) {
    $sub = if ($Backend -eq 'LLVM') { "llvm/$name" } else { $name }
    if ($Runtime) { $sub = "runtime/$name" }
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
        RattleIeee = Get-StageMount "$PSScriptRoot/../logic/semantics/ieee"
    }
    'native-extensions' = @('nat','char','string')
}
if ($Staged) {
    $project.mounts['Rattle.body.specs'] = Get-StageMount "$PSScriptRoot/../reference/mounts/body"
    $project.mounts['Rattle.syntax.specs'] = Get-StageMount "$PSScriptRoot/../reference/mounts/syntax"
    $project.mounts['Rattle.syntax.types'] = Get-StageMount "$PSScriptRoot/../reference/mounts/syntax_types"
}
[IO.File]::WriteAllText("$dir/antt-project.json", ($project | ConvertTo-Json).ReplaceLineEndings("`n"))

# Only ASCII bytes that survive a round trip through the reference's
# text function can be quoted. Preserve all remaining bytes numerically.
# Key the session's Add-Type cache by content across checkouts and extracted kits.
Add-Type -TypeDefinition ([IO.File]::ReadAllText("$PSScriptRoot/stage0/SourceText.cs"))
$utf8 = [Text.UTF8Encoding]::new($false,$true)
function ConvertTo-Source([string[]]$Paths) {
    $sourceText = $(foreach ($path in $Paths) { [IO.File]::ReadAllText($path,$utf8) }) -join "`n"
    $sourceText = $sourceText.ReplaceLineEndings("`n")
    [WinStage0.SourceText]::Source($utf8.GetBytes($sourceText))
}
function Get-CrateFiles([string]$Root,[string]$Entry) {
    $first = (Resolve-Path -LiteralPath "$Root/$Entry.rt").Path
    $files = @("([], $(ConvertTo-Source $first))")
    foreach ($item in Get-ChildItem -LiteralPath $Root -File -Recurse -Filter '*.rt' | Sort-Object FullName) {
        if ($item.FullName -eq $first) { continue }
        $parts = [IO.Path]::GetRelativePath($Root,$item.FullName) -replace '\.rt$','' -split '[\\/]'
        $segments = foreach ($part in $parts) {
            if ($part -cnotmatch '^[A-Za-z_][A-Za-z0-9_]*$') { throw "Invalid module path $part." }
            'text "' + $part + '"'
        }
        $files += "([ $($segments -join ', ') ], $(ConvertTo-Source $item.FullName))"
    }
    "[ $($files -join ",`n  ") ]"
}
$files = if ($isTree) { Get-CrateFiles $sourcePath main } else { "[ ([], $(ConvertTo-Source $sourcePath)) ]" }
$names = @('app','core','std')
$deps = foreach ($path in $Library) {
    $root = Get-Item -LiteralPath $path
    $lib = $root.Name
    if (!$root.PSIsContainer -or $lib -cnotmatch '^[A-Za-z_][A-Za-z0-9_]*$' -or $names -contains $lib) {
        throw "Expected a unique library directory with a crate identifier, got $path."
    }
    $names += $lib
    '(text "' + $lib + '", ' + (Get-CrateFiles $root.FullName lib) + ')'
}
$std = '[]'
if ($Runtime) {
    $profileFile = if ($StreamOnly) { 'stream.rt' } else { 'cli.rt' }
    $stdFiles = @("$PSScriptRoot/stage0/std/lib.rt","$PSScriptRoot/stage0/std/$profileFile")
    if ($Collections) { $stdFiles += "$PSScriptRoot/stage0/std/with_collections.rt" }
    $rootFile = ConvertTo-Source $stdFiles
    $sources = @("$PSScriptRoot/../library/os/src/intrinsics.rt")
    if (!$StreamOnly) { $sources += "$PSScriptRoot/stage0/std/atomics.rt" }
    $intrinsics = ConvertTo-Source $sources
    $modules = @("([], $rootFile)", ('([ text "intrinsics" ], ' + $intrinsics + ')'))
    if (!$StreamOnly) {
        $modules += '([ text "fmt" ], ' + (ConvertTo-Source "$PSScriptRoot/stage0/std/fmt.rt") + ')'
        $modules += '([ text "fs" ], ' + (ConvertTo-Source "$PSScriptRoot/stage0/std/fs.rt") + ')'
        $modules += '([ text "sync" ], ' + (ConvertTo-Source "$PSScriptRoot/stage0/std/sync.rt") + ')'
        if ($Collections) {
            $modules += '([ text "collections" ], ' + (ConvertTo-Source "$PSScriptRoot/stage0/std/collections.rt") + ')'
        }
    }
    $std = '[ ' + ($modules -join ', ') + ' ]'
}
$libraries = if ($Library.Count) { "[ $($deps -join ",`n  ") ]" } else { '[]' }
$core = if ($Backend -eq 'LLVM') {
    $coreFiles = @("$PSScriptRoot/stage0/core.rt")
    if ($StreamOnly) {
        # Keep the zlib build within the existing checker memory limit.
        $coreFiles += "$PSScriptRoot/stage0/stream_get.rt"
    } else {
        $coreFiles += "$PSScriptRoot/stage0/slice_get.rt","$PSScriptRoot/stage0/compiler_integers.rt"
        if ($Runtime) {
            $coreFiles += "$PSScriptRoot/stage0/compiler_sync.rt","$PSScriptRoot/stage0/compiler_traits.rt"
            if ($Collections) {
                $coreFiles += "$PSScriptRoot/stage0/compiler_collections.rt","$PSScriptRoot/stage0/compiler_text.rt"
            }
        }
    }
    ConvertTo-Source $coreFiles
} else { '(text "#[lang = \"copy\"] pub trait Copy {}")' }
$compilerName = if ($Backend -eq 'LLVM') { 'compile_llvm' } else { 'compile' }
if ($StreamBatches) {
    if (!$Staged -or $Target -cne 'aarch64-windows' -or !$Library.Count -or !$BatchSize.ContainsKey($names[-1])) {
        throw '-StreamBatches needs a staged ARM64 build with a batch size for the final library.'
    }
    . "$PSScriptRoot/stage0/Fragments.ps1"
    $fragmentPaths = [Collections.Generic.List[string]]::new()
}
$module = if ($Staged) {
    . "$PSScriptRoot/stage0/Stages.ps1"
    New-StageInput $core $std @($deps) $files
} else {
@"
from WinStage0 use $compilerName, Output
from RattleIeee.Float use binary32, binary64
from RattleReference.Prelude use [], flat_map, text, ◌∷◌
use RattleLanguage.Syntax as M
from RattleLanguage.Target use $platform

pub result : Output
result = $compilerName $platform $core ($std) ($libraries) ($files)
"@
}
$file = "$dir/src/Lib.antt"
[IO.File]::WriteAllText($file, $module.ReplaceLineEndings("`n")+"`n")
$log = "$dir/antt.log"
if ($InParts) {
    if (!$StreamBatches) { throw '-InParts needs -StreamBatches.' }
    $answer = & "$PSScriptRoot/stage0/AssembleInParts.ps1" $dir -Checker $Checker
} else {
    $answer = & $Checker nf -j 1 --no-cache --whole @arenaFlags --memory-limit "$($MemoryGiB)GiB" --step-limit 400000000000 $file result 2> $log
    if ($LASTEXITCODE) { throw "Stage 0 AnTT evaluation failed. See $log. $([IO.File]::ReadAllText($log))" }
}
if ($StreamBatches) {
    $joined = Join-StageFragments $answer
    $code = $joined.Code
    $functions = $joined.Mir
} else {
    if ("$answer" -cnotmatch '^\("ok", (.+), "([a-z0-9_-]+)", (.+)\)$') {
        throw "Reference front end rejected the source: $answer"
    }
    if ($Matches[2] -cne $Target) { throw "Reference returned $($Matches[2]) for $Target." }
    $code = $Matches[1]
    $functions = $Matches[3]
}
if ($Staged) {
    # resume_llvm emits a nonempty prefix and one nonempty list per
    # definition. Rejoin them in order for the same flat emitter input.
    $end = ') ∷ []'
    if (!$code.StartsWith('((') -or !$code.EndsWith(" ∷ []$end")) {
        throw 'Malformed staged instruction stream.'
    }
    $code = $code.Substring(1, $code.Length - 1 - $end.Length).Replace(' ∷ []) ∷ (', ' ∷ ')
}
$mir = "$dir/$name.mir"
[IO.File]::WriteAllText($mir, "-- target $Target`n"+$functions+"`n")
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
            (Get-ChildItem "$PSScriptRoot/stage0/*.rs" | Where-Object LastWriteTimeUtc -gt (Get-Item -LiteralPath $emitter).LastWriteTimeUtc)) {
            & rustc +stable-aarch64-pc-windows-gnullvm --edition 2024 -O $src -o $emitter
            if ($LASTEXITCODE) { throw 'Failed to build the MIR to LLVM emitter.' }
        }
    }
    $llvm = "$dir/program.ll"
    $parts = if ($InParts) { 24 } else { @() }
    & $emitter "$dir/selection.txt" $llvm @parts
    if ($LASTEXITCODE) { throw 'LLVM emission failed. See selection.txt and the MIR.' }
    $exe = "$dir/$name.exe"
    $candidate = "$dir/$([guid]::NewGuid()).exe"
    $native = $null
    # Larger frames use compiler-rt's Windows stack probe. Bulk operations
    # and aggregate copies may call memcpy, memmove or memset even at -O0.
    $builtins = & clang --target=aarch64-w64-windows-gnu -print-libgcc-file-name
    if ($LASTEXITCODE -or !(Test-Path -LiteralPath $builtins)) { throw 'Missing ARM64 LLVM MinGW compiler builtins.' }
    & clang --target=aarch64-w64-windows-gnu -O2 -ffreestanding -fno-builtin -Wall -Werror -c "$PSScriptRoot/stage0/memory.c" -o "$dir/memory.obj"
    if ($LASTEXITCODE) { throw 'Failed to build ARM64 memory helpers.' }
    $objects = @("$dir/memory.obj")
    if ($Runtime) {
        $objects += "$dir/runtime.obj"
        & clang --target=aarch64-w64-windows-gnu -O2 -ffreestanding -Wall -Werror -c "$PSScriptRoot/stage0/runtime.c" -o "$dir/runtime.obj"
        if ($LASTEXITCODE) { throw 'Failed to compile the Windows runtime.' }
    }
    $stackFlags = @()
    if ($StackReserveMiB) { $stackFlags += "-Wl,--stack,$($StackReserveMiB * 1MB)" }
    # The unoptimized compiler exceeds the ARM64 BL range. Give the
    # linker section boundaries where it can insert branch thunks.
    $sectionFlags = @()
    if ($StreamBatches) { $sectionFlags += '-ffunction-sections' }
    $code = @($llvm)
    if ($InParts) {
        # One module of this size takes clang 29 GB at -O1, and a part of it about 1 GB.
        $code = 0..($parts - 1) | ForEach-Object -ThrottleLimit 6 -Parallel {
            $part = [IO.Path]::ChangeExtension($using:llvm, "$_")
            $said = & clang --target=aarch64-w64-windows-gnu "-O$using:Optimization" @using:sectionFlags `
                -Wno-override-module -c "$part.ll" -o "$part.obj" 2>&1
            if ($LASTEXITCODE) { throw "Cannot compile part $_. $($said | Select-Object -First 5)" }
            "$part.obj"
        } | Sort-Object
        if (@($code).Count -ne $parts) { throw 'Some parts of the program did not compile.' }
    }
    try {
        & clang --target=aarch64-w64-windows-gnu "-O$Optimization" -nostdlib @stackFlags @sectionFlags `
            '-Wl,--entry,entry,--subsystem,console,--no-insert-timestamp' @code @objects $builtins -lkernel32 -o $candidate
        if ($LASTEXITCODE) { throw 'Failed to link LLVM IR for ARM64.' }
        # Trusted inputs only. There is no model check or fuel limit for LLVM.
        if ($Run) {
            # Inherit native handles. Binary stdout must not become PowerShell
            # pipeline objects mixed with the build result.
            $start = [Diagnostics.ProcessStartInfo]::new($candidate)
            $start.UseShellExecute = $false
            $start.WorkingDirectory = $PWD.Path
            foreach ($word in $ArgumentList) { $start.ArgumentList.Add($word) }
            $process = [Diagnostics.Process]::Start($start)
            try {
                $process.WaitForExit()
                $native = $process.ExitCode
            } finally { $process.Dispose() }
            if ($native -eq 256) { throw 'LLVM runtime fault.' }
            if ($native -eq 257) { throw 'Windows heap allocation failed.' }
            if ($native -eq 258) { throw 'Windows standard input failed.' }
            if ($native -eq 259) { throw 'Windows standard output failed.' }
            if ($native -lt 0 -or $native -gt 255) { throw "Unexpected Windows exit code $native." }
        }
        [IO.File]::Move($candidate, $exe, $true)
    } finally {
        if (Test-Path -LiteralPath $candidate) { Remove-Item -LiteralPath $candidate }
    }
    return [pscustomobject]@{ Target=$Target; Backend='LLVM'; NativeExit=$native; Executable=$exe; Mir=$mir; LLVM=$llvm; LinkInputs=($objects + $builtins); StackFlags=$stackFlags }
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
