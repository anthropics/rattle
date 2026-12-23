# Load complete top-level definitions from the compiler. Fail on source drift
# instead of silently running a local copy of the implementation.
function Get-CompilerDefinitions([string]$File, [string[]]$Patterns) {
    $source = (Get-Content -LiteralPath "$PSScriptRoot/../../compiler/cli/src/$File" -Raw).ReplaceLineEndings("`n")
    foreach ($pattern in $Patterns) {
        $found = [regex]::Matches($source, "(?ms)$pattern")
        if ($found.Count -ne 1) { throw "Expected one definition in $File matching $pattern." }
        $found[0].Value
    }
}

function Get-DiskProbe {
    $parts = Get-CompilerDefinitions 'disk.rt' @(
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
        Get-CompilerDefinitions 'lib.rt' @('^#\[unconfined\]\npub fn finish\(.*?^\}')
        Get-CompilerDefinitions 'disk.rt' @(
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
