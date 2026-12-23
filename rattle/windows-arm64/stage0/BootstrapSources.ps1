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
