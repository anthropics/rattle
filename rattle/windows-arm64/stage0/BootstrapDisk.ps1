# Load complete top-level definitions from the compiler. Fail on source drift
# instead of silently running a local copy of the implementation.
function Get-DiskProbe {
    $source = (Get-Content -LiteralPath "$PSScriptRoot/../../compiler/cli/src/disk.rt" -Raw).ReplaceLineEndings("`n")
    $parts = foreach ($pattern in @(
        '^#\[derive\(Drop\)\]\n#\[partial\]\n#\[never_panics\]\npub\(crate\) struct Opened \{.*?^\}',
        '^impl Opened \{.*?^\}',
        '^const TAIL_LENGTH_BYTES: usize = [0-9]+;',
        '^#\[unconfined\]\nfn read_head\(.*?^\}',
        '^#\[unconfined\]\nfn append_from\(.*?^\}',
        '^#\[unconfined\]\npub fn is_file\(.*?^\}',
        '^#\[unconfined\]\nfn create\(.*?^\}'
    )) {
        $found = [regex]::Matches($source, "(?ms)$pattern")
        if ($found.Count -ne 1) { throw "Expected one compiler disk definition matching $pattern." }
        $found[0].Value
    }
    $main = Get-Content -LiteralPath "$PSScriptRoot/bootstrap/disk.rt" -Raw
    $main + "`n" + ($parts -join "`n`n")
}
