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

# What the crates depend on when New-WindowsCodegen supplies the codegen crate.
# Neither names the x86-64 parts that upstream links in.
function Get-ReplacedDependencies {
    $unused = 'compiler/backend/codegen/baseline:x64_backend','compiler/backend/x86/assembler',
        'compiler/backend/abi/tables/recipes'
    @{
        'compiler/backend/codegen' = @('compiler/backend/abi/layout','compiler/backend/object','compiler/base',
            'compiler/encoding','compiler/lemmas/goals:goal_lemmas','compiler/lemmas/std:std_lemmas',
            'compiler/limits','compiler/mir','compiler/pool','library/std')
        'compiler/driver' = @(Get-Content -LiteralPath "$PSScriptRoot/../../compiler/driver/BUILD.bazel" |
            Where-Object { $_ -cmatch '^ *(?:deps = \[)?"//([^"]+)' } | ForEach-Object { ($_ -split '"')[1].Substring(2) } |
            Where-Object { $_ -notin $unused })
    }
}

# Keep upstream's MIR units and declaration index. Everything that would
# select x86-64 instructions is refused by bootstrap/codegen/lib.rt.
function New-WindowsCodegen([string]$Destination) {
    [void][IO.Directory]::CreateDirectory($Destination)
    Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/codegen/lib.rt" -Destination $Destination
    $codegen = "$PSScriptRoot/../../compiler/backend/codegen"
    foreach ($file in 'src/unit.rt','src/declarations.rt','baseline/src/refusal.rt') {
        Copy-Item -LiteralPath "$codegen/$file" -Destination $Destination
    }
    # The recipes belong to the x86-64 backend.
    $refusal = "$Destination/refusal.rt"
    $text = [IO.File]::ReadAllText($refusal).ReplaceLineEndings("`n")
    $short = $text -creplace '(?s)\nimpl From<recipes::Error> for Refusal \{.*?\n\}\n', ''
    if ($short.Contains('recipes::') -or $short -ceq $text) { throw 'Unexpected refusals.' }
    [IO.File]::WriteAllText($refusal, $short)
    $Destination
}

function Update-CompilerText([string]$Path, [string]$Old, [string]$New) {
    $text = [IO.File]::ReadAllText($Path).ReplaceLineEndings("`n")
    if ($text.Split($Old).Count -ne 2) { throw "Expected one occurrence in $Path of $Old" }
    [IO.File]::WriteAllText($Path, $text.Replace($Old, $New))
}

# Give a compiler crate what Stage 0's standard library lacks. The names are
# those of the traits' methods in bootstrap/more/lib.rt.
function Add-MissingLibrary([string]$Crate) {
    $methods = 'unbounded_sh[lr]|overflowing_(?:add|sub)|carrying_(?:add|mul)|borrowing_sub|swap_bytes|reverse_bits|' +
        'is_multiple_of|checked_next_multiple_of|is_lt|is_ne|then_with|swap_remove|sort_unstable_by|dedup_by_key|' +
        'unwrap_or_default|unwrap_or_else|unzip|as_deref|err|unwrap|or|wrapping_mul|leading_zeros|trailing_zeros|' +
        'rotate_right|checked_div|checked_rem|div_ceil|clamp|ok|is_ok_and|map'
    foreach ($file in Get-ChildItem -LiteralPath $Crate -File -Recurse -Filter '*.rt') {
        $text = [IO.File]::ReadAllText($file.FullName).ReplaceLineEndings("`n")
        if ($text -cnotmatch "\.(?:$methods)\(") { continue }
        # An import has to follow the comments and the attributes of the whole file.
        $head = [regex]::Match($text, '\A(?:(?://[^\n]*|#!\[[^\n]*|[ \t]*)\n)*')
        [IO.File]::WriteAllText($file.FullName, $text.Insert($head.Length, "use more::*;`n"))
    }
}

# Stage 0 has no floats, so the constants of generation 1 take theirs from number.rt.
function Update-Interpreter([string]$Crate) {
    Add-MissingLibrary $Crate
    Update-CompilerText "$Crate/machine/platform.rt" 'use std::collections::VecDeque;' 'use more::VecDeque;'
    Copy-Item -LiteralPath "$PSScriptRoot/bootstrap/interpreter/number.rt" -Destination "$Crate/language/number.rt"
    Update-CompilerText "$Crate/language.rt" 'pub(crate) mod floats;' "pub(crate) mod floats;`npub(crate) mod number;"
    foreach ($name in 'floats','operators') {
        $file = "$Crate/language/$name.rt"
        Update-CompilerText $file '#![dialect(Rust)]' ''
        Update-CompilerText $file 'use std::lang::rust::native::{Eq, Ord, PartialEq, PartialOrd};' ''
    }
    # The small library has an owned vector's iterator under another name.
    Update-CompilerText "$Crate/denotation/frame.rt" 'use std::{mem, vec};' "use std::collections::VecIter;`nuse std::mem;"
    Update-CompilerText "$Crate/denotation/frame.rt" 'vec::IntoIter<' 'VecIter<'
    # The map here has no iterator from its end. Blocks are disjoint, so the last to start
    # before that end is still the only one that can overlap.
    Update-CompilerText "$Crate/machine/memory.rt" 'let (_, id) = self.by_address.range(..addresses.end()).next_back()?;' @"
let mut last = None;
        for (start, id) in self.by_address.range(0..) {
            if *start >= addresses.end() { break; }
            last = Some(id);
        }
        let id = last?;
"@.ReplaceLineEndings("`n")
    $file = "$Crate/language/floats.rt"
    $edits = [ordered]@{
        'pub(crate) type Number = f64;' = 'pub(crate) use crate::language::number::Number;'
        'f64::INFINITY' = 'Number::infinity()'
        'f32::from_bits((bits & 0xffff_ffff) as u32) as f64' = 'Number::from_short((bits & 0xffff_ffff) as u32)'
        'f64::from_bits(bits)' = 'Number::from_bits(bits)'
        '(number as f32).to_bits() as u64' = 'number.to_short() as u64'
        'integer.magnitude() as f32 as f64' = 'Number::from_whole_shortened(integer.magnitude())'
        'integer.magnitude() as f64' = 'Number::from_whole(integer.magnitude())'
        '-magnitude' = 'magnitude.neg()'
        '(a as f32).mul_add(b as f32, c as f32) as f64' = 'unreachable!()'
        'a.mul_add(b, c)' = 'unreachable!()'
        'number.abs() as u128' = 'number.magnitude()'
        'number < 0.0' = 'number.is_less(Number::from_bits(0))'
    }
    foreach ($old in $edits.Keys) { Update-CompilerText $file $old $edits[$old] }
    $file = "$Crate/language/casts.rt"
    Update-CompilerText $file 'a.number().trunc() == a.number()' 'a.number().trunc().is_equal(a.number())'
    Update-CompilerText $file 'rounded.number() == a.number()' 'rounded.number().is_equal(a.number())'
    $file = "$Crate/language/operators.rt"
    $edits = [ordered]@{
        'x < y || x == y && a.is_sign_negative()' = 'x.is_less(y) || x.is_equal(y) && a.is_sign_negative()'
        'x + y' = 'x.add(y)'
        'x - y' = 'x.sub(y)'
        'x * y' = 'x.mul(y)'
        'x / y' = 'x.div(y)'
        'x.is_nan() || y < x' = 'x.is_nan() || y.is_less(x)'
        'x.is_nan() || x < y' = 'x.is_nan() || x.is_less(y)'
        'x.partial_cmp(&y)' = 'x.compare(y)'
        'x % y' = 'unreachable!()'
        'x.sqrt()' = 'unreachable!()'
    }
    foreach ($old in $edits.Keys) { Update-CompilerText $file $old $edits[$old] }
}

function Update-Driver([string]$Crate) {
    Add-MissingLibrary $Crate
    Update-CompilerText "$Crate/passes/locations.rt" 'bytes.chunks(8)' 'more::chunks(bytes, 8)'
    Update-CompilerText "$Crate/back/lasting.rt" 'all.extend(kept.by_ref().take(self.runs[index]).map(|it| it.clone()));' (
        'for _ in 0..self.runs[index] { if let Some(it) = kept.next() { all.push(it.clone()); } }')
    # The map here has no mutable iterator.
    Update-CompilerText "$Crate/modules/asked.rt" 'for siblings in asked.values_mut() {' @"
let mut parents = Vec::new();
    for (parent, _) in asked.iter() { parents.push(*parent); }
    for parent in parents {
        let Some(mut siblings) = asked.remove(&parent) else { continue; };
"@.ReplaceLineEndings("`n")
    Update-CompilerText "$Crate/modules/asked.rt" 'has_forgotten |= siblings.len() != count;' (
        'has_forgotten |= siblings.len() != count;' + "`n        asked.insert(parent, siblings);")
    # Methods, conversions and receivers that Stage 0 lacks.
    $edits = @(
        @('back/lasting.rt', @'
now.extend(
                    batch
                        .unit
                        .declarations()
                        .iter()
                        .map(|it| (it.id(), it.item())),
                );
'@, 'for it in batch.unit.declarations() { now.insert(it.id(), it.item()); }'),
        @('constants/worker.rt', 'settled.kept = bodies.zip(self.lasting_claims.take());',
            'settled.kept = match (bodies, self.lasting_claims.take()) { (Some(a), Some(b)) => Some((a, b)), _ => None };'),
        @('modules/rs_files.rt', "let end = rest.find('\n').unwrap_or(rest.len());",
            "let end = rest.as_bytes().iter().position(|it| *it == b'\n').unwrap_or(rest.len());"),
        # The line's end is a boundary of the text.
        @('modules/rs_files.rt', '_ => rest.get(end..),', '_ => std::str::from_utf8(&rest.as_bytes()[end..]).ok(),'),
        # The pool has one thread here. Nothing else tells the reference the second closure's error type.
        @('modules.rt', 'for outcome in pool.map(&next, |place| {', 'for outcome in next.iter().map(|place| {'),
        @('modules.rt', 'for found in pool.map(&level, |parent| {',
            'for found in level.iter().map(|parent| -> Result<Vec<Child>, (String, LoadError)> {'),
        @('modules.rt', @'
for child in pool.map(
                &children,
                |child| excused(child.is_certain, locate(files, child)),
            ) {
'@, 'for child in children.iter().map(|child| excused(child.is_certain, locate(files, child))) {'),
        @('modules.rt', "#[derive(Debug, Drop)]`npub enum LoadError {", "#[derive(Drop)]`npub enum LoadError {"),
        @('passes/constants.rt', 'out.into_lowered()', 'crate::checked::Gathering::into_lowered(out)'),
        @('passes/stages.rt', 'out.finish(scratch.claims.clone(), printed)', 'Gathering::finish(out, scratch.claims.clone(), printed)'),
        # Every path is far below 4 GiB.
        @('passes/locations.rt', 'u8::try_from(path.len()).ok()?', 'u8::try_from(path.len() as u32).ok()?'),
        @('passes/locations.rt', 'bits.wrapping_shl(8) |', '(bits << 8) |'),
        @('passes/locations.rt', 'u128::from(byte)', 'byte as u128'),
        @('scope/below.rt', 'for name in interface.names_of(id) {',
            "let mut names = interface.names_of(id);`n                for at in 0..2usize {`n                    let name = names[at].take();"),
        @('scratch.rt', 'self.tested.insert(tested)',
            "self.tested = Some(tested);`n        match &mut self.tested { Some(it) => it, None => unreachable!() }")
    )
    foreach ($edit in $edits) {
        Update-CompilerText "$Crate/$($edit[0])" $edit[1].ReplaceLineEndings("`n") $edit[2].ReplaceLineEndings("`n")
    }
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
