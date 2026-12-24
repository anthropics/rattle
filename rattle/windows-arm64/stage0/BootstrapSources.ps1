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

function Get-IndexProbe {
    $full = Get-CompilerDefinitions 'base/src/id.rt' @('^pub fn table_is_full\(\) -> ! \{.*?^\}')
    $main = @'
use std::marker::Model;
mod item_index;
use item_index::ItemIndex;
fn main() -> u8 {
    let a = ItemId::from_bits(1);
    let mut index = ItemIndex::new();
    index.insert(a, 42);
    let Some(found) = index.get(a) else { return 1; };
    found as u8
}
'@
    @($main, (Get-ItemIdSource), $full) -join "`n"
}

function New-LimitsGraph([string]$Directory) {
    # Use the complete upstream sources and the same direct dependencies as BUILD.bazel.
    $crates = [ordered]@{ std_lemmas='lemmas/std'; goal_lemmas='lemmas/goals'; limits='limits' }
    $libs = foreach ($name in $crates.Keys) {
        $lib = "$Directory/$name"
        Copy-Item -LiteralPath "$PSScriptRoot/../../compiler/$($crates[$name])/src" -Destination $lib -Recurse
        $lib
    }
    $file = "$Directory/limits/lib.rt"
    $source = [IO.File]::ReadAllText($file)
    [IO.File]::WriteAllText($file, $source.Replace('#![targets("x86_64-linux")]','#![targets("aarch64-windows")]'))
    $deps = @{
        std_lemmas=@('std'); goal_lemmas=@('std_lemmas','std')
        limits=@('goal_lemmas','std'); app=@('limits','std')
    }
    @{ Library=$libs; Dependencies=$deps; Staged=$true }
}
