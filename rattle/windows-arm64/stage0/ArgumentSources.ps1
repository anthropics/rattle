function New-ArgumentSources([string]$Destination) {
    $source = (Get-Content -Raw -LiteralPath "$PSScriptRoot/../../compiler/cli/src/arguments.rt").ReplaceLineEndings("`n")
    # Keep the option parser and all of its checks. The codegen runtime
    # builder is only called after parsing and depends on the x86 backend.
    $builder = Get-CompilerDefinitions 'cli/src/arguments.rt' @('^    pub fn runtime\(&self\) -> RuntimeConfig \{.*?^    \}')
    $tests = Get-CompilerDefinitions 'syntax/expand/src/conditions.rt' @('^#\[derive\(Clone, Copy, PartialEq, Eq\)\]\npub enum Tests \{.*?^\}')
    $maximum = Get-CompilerDefinitions 'backend/runtime/src/launch.rt' @('^pub const MAX_STACK_BYTES: u64 = .*?;')
    $source = $source.Replace($builder, '').Replace('use driver::Tests;', $tests)
    $source = $source.Replace('use runtime::RuntimeConfig;', "use crate::cli_text::{CliText, digit, identifier_byte};`n$maximum")
    $source = $source.Replace('runtime::MAX_STACK_BYTES', 'MAX_STACK_BYTES')
    # The Windows bootstrap core has no char pattern or string iterator.
    # Match the parser's ASCII literals in UTF-8 and retain the original slices.
    $changes = [ordered]@{
        'for &(option, is_given) in &unused' = 'for (option, is_given) in unused'
        'word.starts_with("-' = 'word.as_str().starts_with("-'
        "word.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')" = 'word.as_bytes().iter().all(|c| identifier_byte(*c))'
        'word.starts_with(|c: char| c.is_ascii_digit())' = '(!word.is_empty() && digit(word.as_bytes()[0]))'
        "split_once('/')" = 'split_once("/")'
        "split_once('=')" = 'split_once("=")'
        "rsplit_once('.')" = 'rsplit_once(".")'
        "contains('=')" = 'contains("=")'
        'self.codegen_output.or(self.export_output)' = '(if self.codegen_output.is_some() { self.codegen_output } else { self.export_output })'
        '.iter().rfind(|it| it.0 == krate)' = '.iter().rev().filter(|it| it.0 == krate).next()'
    }
    foreach ($pattern in $changes.Keys) {
        if (!$source.Contains($pattern)) { throw "Unexpected argument parser. Missing $pattern." }
        $source = $source.Replace($pattern,$changes[$pattern])
    }
    [IO.File]::WriteAllText("$Destination/arguments.rt",$source)
    Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/cli_text.rt" -Destination $Destination
}
