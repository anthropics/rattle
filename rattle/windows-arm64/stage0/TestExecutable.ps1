#requires -Version 7.4
[CmdletBinding()]
param([string]$Checker, [ValidateRange(1,64)][int]$MemoryGiB = 6, [string]$StageCache)
$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
Set-StrictMode -Version Latest
$win = (Resolve-Path "$PSScriptRoot/..").Path
. "$PSScriptRoot/BootstrapSources.ps1"
. "$PSScriptRoot/BootstrapChecks.ps1"
$root = [IO.Directory]::CreateDirectory("$win/build/stage0/executable tests $([guid]::NewGuid())").FullName
$graph = New-BaseGraph $root (New-LimitsGraph $root)
$graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
$graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')

# Preserve the object crate's full Rope module and upstream buffering logic.
$object = [IO.Directory]::CreateDirectory("$root/object").FullName
Copy-Item -LiteralPath "$win/../compiler/backend/object/src/rope.rt" -Destination $object
Set-Content "$object/lib.rt" 'mod rope; pub use rope::Rope;'
$graph.Library += $object
$graph.Dependencies.object = @('encoding','limits','std')
Add-ExecutableWriter $graph $root
$graph.Dependencies.app = @('object','sparse_file','std')
$disk = Get-ExecutableWriter
$main = Get-Content -Raw -LiteralPath "$PSScriptRoot/bootstrap/executable.rt"
[IO.File]::WriteAllText("$root/writer.rt",$main + "`n" + $disk)
$built = & "$win/Stage0.ps1" "$root/writer.rt" @graph -Backend LLVM -Runtime -Collections -Directory "$root/out" `
    -Checker $Checker -MemoryGiB $MemoryGiB -StageCache $StageCache
$program = & "$win/Stage0.ps1" "$win/examples/stage0.rt" -Directory "$root/input" -Checker $Checker
$inputBytes = [IO.File]::ReadAllBytes($program.Executable)
[byte[]]$expected = $inputBytes + [byte[]]::new(131073) + [Text.Encoding]::ASCII.GetBytes('tail')
foreach ($level in 0,2) {
    $exe = "$root/check$level.exe"
    New-BootstrapTestExecutable $built 'huffman/checked.c' checked_entry $level $exe
    $path = "$root/program $level 東京.exe"
    [IO.File]::WriteAllText($path,'old')
    [IO.File]::WriteAllText("$path.0.partial",'busy')
    & $exe $program.Executable $path $root
    if ($LASTEXITCODE -ne 42) { throw "Executable writer returned $LASTEXITCODE at -O$level." }
    if ([IO.File]::ReadAllText("$path.0.partial") -cne 'busy' -or
        (Test-Path -LiteralPath "$path.1.partial") -or
        ![Linq.Enumerable]::SequenceEqual[byte]($expected, [IO.File]::ReadAllBytes("$path.data")) -or
        ![Linq.Enumerable]::SequenceEqual[byte]($inputBytes, [IO.File]::ReadAllBytes($path))) {
        throw 'Incorrect bytes or partial file cleanup.'
    }
    & $path
    if ($LASTEXITCODE -ne 42) { throw "Published executable returned $LASTEXITCODE." }
    Write-Host "Executable publication and zero-filled runs passed at -O$level."
}
