# Load complete top-level definitions from the compiler. Fail on source drift
# instead of silently running a local copy of the implementation.
function Get-CompilerDefinitions([string]$File, [string[]]$Patterns) {
    $source = (Get-Content -LiteralPath "$PSScriptRoot/../../compiler/$File" -Raw).ReplaceLineEndings("`n")
    foreach ($pattern in $Patterns) {
        $found = [regex]::Matches($source, "(?ms)$pattern")
        if ($found.Count -ne 1) { throw "Expected one definition in $File matching $pattern." }
        $found[0].Value
    }
}

function Get-DiskProbe {
    $parts = Get-CompilerDefinitions 'cli/src/disk.rt' @(
        '^#\[derive\(Drop\)\]\n#\[partial\]\n#\[never_panics\]\npub\(crate\) struct Opened \{.*?^\}',
        '^impl Opened \{.*?^\}',
        '^const TAIL_LENGTH_BYTES: usize = [0-9]+;',
        '^#\[unconfined\]\nfn read_head\(.*?^\}',
        '^#\[unconfined\]\nfn append_from\(.*?^\}',
        '^#\[unconfined\]\npub fn is_file\(.*?^\}',
        '^#\[unconfined\]\nfn create\(.*?^\}'
    )
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/disk.rt" -Raw
    $main + "`n" + ($parts -join "`n`n")
}

function Get-DiagnosticsProbe {
    $parts = @(
        Get-CompilerDefinitions 'cli/src/lib.rt' @('^#\[unconfined\]\npub fn finish\(.*?^\}')
        Get-CompilerDefinitions 'cli/src/disk.rt' @(
            '^const TAIL_LENGTH_BYTES: usize = [0-9]+;',
            '^#\[unconfined\]\npub fn append_tail\(.*?^\}',
            '^#\[unconfined\]\nfn append_from\(.*?^\}',
            '^pub fn cannot\(.*?^\}',
            '^#\[unconfined\]\npub fn note\(.*?^\}',
            '^pub fn damaged\(.*?^\}'
        )
    )
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/diagnostics.rt" -Raw
    $main + "`n" + ($parts -join "`n`n")
}

function Get-ArcProbe {
    $parts = Get-CompilerDefinitions 'encoding/src/shared.rt' @(
        '^#\[derive\(Drop\)\]\npub struct SharedBytes \{.*?^\}',
        '^impl Model for SharedBytes \{.*?^\}',
        '^impl SharedBytes \{.*?^\}',
        '^impl Clone for SharedBytes \{.*?^\}'
    )
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/arc.rt" -Raw
    $main + "`n" + ($parts -join "`n`n")
}

function Get-ItemIdSource {
    # Buckets and ItemIndex need only the bit representation, without the global claims log.
    $item = Get-CompilerDefinitions 'base/src/item.rt' @(
        '^#\[derive\(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash\)\]\npub struct ItemId \{.*?^\}',
        '^impl Model for ItemId \{.*?^\}',
        '^    #\[inline\]\n    pub fn from_bits\(hash: u64\).*?^    \}',
        '^    #\[inline\]\n    pub fn to_bits\(self\).*?^    \}'
    )
    @($item[0], $item[1], 'impl ItemId {', $item[2], $item[3], '}') -join "`n"
}

function Get-BaseProbe {
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/base.rt" -Raw
    $main + "`n" + (Get-ItemIdSource)
}

function Get-FilterProbe {
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/filter.rt" -Raw
    $main + "`n" + (Get-ItemIdSource)
}

function Get-IndexProbe {
    $full = Get-CompilerDefinitions 'base/src/id.rt' @('^pub fn table_is_full\(\) -> ! \{.*?^\}')
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/index.rt" -Raw
    @($main, (Get-ItemIdSource), $full) -join "`n"
}

function Copy-CompilerCrate([string]$Source, [string]$Destination) {
    Copy-Item -LiteralPath "$PSScriptRoot/../../compiler/$Source/src" -Destination $Destination -Recurse
    $file = "$Destination/lib.rt"
    $sourceText = [IO.File]::ReadAllText($file)
    $windows = $sourceText.Replace('#![targets("x86_64-linux")]','#![targets("aarch64-windows")]')
    if ($windows -cne $sourceText) { [IO.File]::WriteAllText($file, $windows) }
    $Destination
}

function New-LimitsGraph([string]$Directory) {
    # Use the complete upstream sources and the same direct dependencies as BUILD.bazel.
    $crates = [ordered]@{ std_lemmas='lemmas/std'; goal_lemmas='lemmas/goals'; limits='limits' }
    $libs = foreach ($name in $crates.Keys) {
        Copy-CompilerCrate $crates[$name] "$Directory/$name"
    }
    $deps = @{
        std_lemmas=@('std'); goal_lemmas=@('std_lemmas','std')
        limits=@('goal_lemmas','std'); app=@('limits','std')
    }
    @{ Library=$libs; Dependencies=$deps; Staged=$true }
}

function New-BaseGraph([string]$Directory, [hashtable]$Limits) {
    $lib = Copy-CompilerCrate 'base' "$Directory/base"
    $deps = $Limits.Dependencies.Clone()
    $deps.base = @('goal_lemmas','std_lemmas','limits','std')
    $deps.app = @('std','base')
    @{ Library=@($Limits.Library) + $lib; Dependencies=$deps; Staged=$true }
}

function New-StackGraph([string]$Directory) {
    $graph = New-LimitsGraph $Directory
    $graph.Library += Copy-CompilerCrate 'base/stack' "$Directory/stack"
    $graph.Dependencies.stack = @('goal_lemmas','limits','std')
    $graph.Dependencies.app = @('stack','std')
    $graph
}

function New-SingleThreadPool([string]$Destination) {
    $chunk = Get-CompilerDefinitions 'pool/src/chunk.rt' @('^pub fn map_in_order<.*?^\}')
    [void][IO.Directory]::CreateDirectory($Destination)
    Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/pool/lib.rt" -Destination $Destination
    Copy-Item -LiteralPath "$PSScriptRoot/../../compiler/pool/src/agenda.rt" -Destination $Destination
    [IO.File]::WriteAllText("$Destination/chunk.rt", $chunk + "`n")
    $Destination
}

function New-ObjectGraph([string]$root) {
    $graph = New-BaseGraph $root (New-LimitsGraph $root)
    $graph.Library += Copy-CompilerCrate 'encoding' "$root/encoding"
    $graph.Dependencies.encoding = @('base','goal_lemmas','std_lemmas','limits','std')
    $graph.Library += New-SingleThreadPool "$root/pool"
    $graph.Dependencies.pool = @('std')
    $graph.Library += Copy-CompilerCrate 'backend/object' "$root/object"
    $graph.Dependencies.object = @('base','encoding','goal_lemmas','std_lemmas','limits','pool','std')
    $graph.Dependencies.app = @('base','object','pool','std')
    $graph.BatchSize = @{ object=300 }
    $graph
}

function Add-ExecutableWriter([hashtable]$graph, [string]$root) {
    $sparse = Copy-CompilerCrate 'cli/sparse' "$root/sparse_file"
    $graph.Library += $sparse
    $graph.Dependencies.sparse_file = @('object','std')
    $writer = [IO.File]::ReadAllText("$sparse/lib.rt").ReplaceLineEndings("`n")
    $positional = Get-CompilerDefinitions 'cli/sparse/src/lib.rt' @('^fn write_all_at\(.*?^\}')
    if (!$writer.Contains('use std::fs::logged::Logged;') -or !$writer.Contains($positional)) {
        throw 'Unexpected sparse writer implementation.'
    }
    # This handle is exclusive until end_executable closes it. Every write has
    # its own absolute offset. The Windows runtime handles partial writes.
    $writer = $writer.Replace('use std::fs::logged::Logged;', 'use std::io::{Seek, SeekFrom, Write};')
    $writer = $writer.Replace($positional, @'
fn write_all_at(file: &mut File, bytes: &[u8], offset: usize) -> io::Result<()> {
    if bytes.is_empty() { return Ok(()); }
    file.seek(SeekFrom::Start(offset as u64))?;
    file.write_all(bytes)
}
'@)
    [IO.File]::WriteAllText("$sparse/lib.rt", $writer)
}

function Get-ExecutableWriter {
    $parts = Get-CompilerDefinitions 'cli/src/disk.rt' @(
        '^#\[unconfined\]\npub fn write_executable\(.*?^\}',
        '^#\[unconfined\]\npub fn begin_executable\(.*?^\}',
        '^#\[unconfined\]\nfn create_executable\(.*?^\}',
        '^#\[unconfined\]\npub fn end_executable\(.*?^\}',
        '^pub fn cannot\(.*?^\}'
    )
    $disk = $parts -join "`n`n"
    if (!$disk.Contains('.mode(0o777)') -or !$disk.Contains('remove_old(partial)')) {
        throw 'Unexpected CLI executable output implementation.'
    }
    # Windows has no POSIX execute bits. Cleanup is confined to the exclusive
    # staging name, which always ends in .partial and cannot be a Rust shim.
    $disk = $disk.Replace('.mode(0o777)','').Replace('remove_old(partial)','fs::remove_file(partial)')
    $disk
}
