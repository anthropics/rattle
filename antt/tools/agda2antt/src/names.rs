// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From Agda qualified names to antt modules and identifiers.
//!
//! An entry's module is the longest dotted prefix of its qualified name that is a source file
//! under one of the roots (the libraries' include directories, Agda's primitive library); all
//! names with one module hash share it. The local name is the rest with anonymous-module
//! segments ('_') and empty segments (Agda prints a pattern lambda as 'M..extendedlambda0')
//! dropped and the remaining segments joined by '-' (antt names cannot contain '.'), and then
//! spelled as the port's table says ([`Spellings`]); collisions within a module — distinct internal names that print alike — get subscript
//! suffixes in dump order. A named module that is called like its file is the file: its segment is dropped too.
//! Then [`Names::place`] moves the names of the named modules that become antt modules (emit/modules.rs).

use crate::antt_library::Import;
use crate::syntax::{Defn, Entry, QName};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};

/// antt's reserved words (a test compares them with tools/words/words.json), and `V`, its four kin and the signs of cofibrations, which are names of `Prim`: never emitted as identifiers.
pub const RESERVED: &[&str] = &[
    "..",
    "data",
    "record",
    "where",
    "deriving",
    "module",
    "mutual",
    "use",
    "mod",
    "pub",
    "package",
    "open",
    "unfolding",
    "unfoldable",
    "abbrev",
    "axiom",
    "unfold",
    "ruleset",
    "let",
    "in",
    "do",
    "elim",
    "as",
    "infix",
    "infixl",
    "infixr",
    "Type",
    "𝕀",
    "𝔽",
    "coe",
    "fcoe",
    "tcoe",
    "hcom",
    "com",
    "V",
    "vin",
    "vproj",
    "in_s",
    "out_s",
    "λ",
    "→",
    "×",
    ":",
    "=",
    "↦",
    "∀",
    "∧",
    "∨",
    "|",
    "[",
    "]",
    "_",
];

/// The characters that end an antt name, besides white space. The same test checks them.
pub const DELIMITERS: &str = "(){}⦃⦄.;,@\"«»";

/// What marks an argument's place in an antt name, where Agda has '_' (antt_text::atoms::HOLE).
pub const HOLE: char = '◌';

/// Make an Agda-side string into a legal antt identifier: [`HOLE`] for each '_', apostrophes for primes, none of [`DELIMITERS`],
/// no whitespace, and no part between the places reserved, a numeral, or starting with '?' or "--".
pub fn sanitize(raw: &str) -> String {
    let mut s: String = (raw.replace('′', "'").replace('″', "''").replace('‴', "'''"))
        .chars()
        .map(|c| match c {
            c if DELIMITERS.contains(c) || c.is_whitespace() || c.is_control() => '-',
            c => c,
        })
        .collect();
    if s.is_empty() || s == "_" {
        s = "x".into();
    }
    // antt wants every part of a name between its places to be a name by itself
    // (a whole name is its own one part): Agda's '_×_' and '_≃[_]_' are renamed part by part
    let parts = |s: &str| {
        let parts: Vec<_> = s.split(['_', HOLE]).map(name_part).collect();
        parts.join(&HOLE.to_string())
    };
    s = parts(&s);
    // a run starting with '[' must end with ']' (and conversely) or antt reads a tight bracket;
    // the dashes that replace the brackets can begin a part with "--", so the parts are redone
    if s.starts_with('[') != s.ends_with(']') {
        s = parts(&s.replace(['[', ']'], "-"));
    }
    s
}

/// Rewrites one part of a name so that antt lexes it as a name on its own.
fn name_part(part: &str) -> String {
    let mut p = part.to_string();
    // "--" opens a comment at the start of a run; Agda's absurd binder "()" would become it
    if p.starts_with("--") {
        p = format!("x{}", p.trim_start_matches('-'));
    }
    if p.starts_with('?') {
        p.insert(0, 'q');
    }
    // antt also takes for a numeral what begins "0x", "0o" or "0b" (or "0X", "0O", "0B") and goes on in ASCII letters and digits
    let prefixed = matches!(p.as_bytes(), [b'0', b'x' | b'X' | b'o' | b'O' | b'b' | b'B', rest @ ..]
        if rest.iter().all(u8::is_ascii_alphanumeric));
    let a_byte = matches!(p.as_bytes(), [b'b', b'\'', c, b'\''] if *c != b'\'');
    if !p.is_empty() && p.chars().all(|c| c.is_ascii_digit()) || prefixed || a_byte {
        p.insert(0, 'n');
    }
    if RESERVED.contains(&p.as_str()) {
        p.push('\'');
    }
    p
}

/// A binder's spelling: [`sanitize`] of the name with each place written '-', since a place
/// would make the binder an operator with name parts, and then each hyphen inside it written
/// '_'. A binder made from an operator that begins with an underscore begins with '-'. After
/// '{' antt would read that as the start of a block comment, so the printers put a space there
/// (antt.rs 'braced'). A front of two hyphens would be a line comment; 'sanitize' writes 'x'
/// there instead ('_-_' is 'x', '_-ᴺ_' is 'xᴺ-'). The names that the emitter invents for its
/// helper definitions have a hyphen inside ('f-split', 'f-λ₀', 'f-pointwise', 'self-f'), so no
/// term or dimension binder made from an Agda variable's name can be spelled like one. (A level
/// variable keeps its hyphens: antt has levels in a namespace of their own.)
pub fn sanitize_binder(raw: &str) -> String {
    if raw.chars().all(|c| c == '_') {
        return "x".into();
    }
    let dashed = sanitize(&raw.replace(['_', HOLE], "-"));
    let last = dashed.chars().count() - 1;
    let inside = |(k, c): (usize, char)| match c {
        '-' if 0 < k && k < last => '_',
        c => c,
    };
    name_part(&dashed.chars().enumerate().map(inside).collect::<String>())
}

/// How a port spells names and parts of modules' names that it does not spell as the converter would (the port's SPELLINGS.tsv).
#[derive(Clone, Default)]
pub struct Spellings(HashMap<String, String>);

impl Spellings {
    /// One row a line: the converter's spelling, a tab, the port's. A line that begins with '# ' is a comment.
    pub fn read(table: &str) -> Result<Spellings, String> {
        let rows = table
            .lines()
            .filter(|l| !l.is_empty() && !l.starts_with("# "));
        rows.map(|row| match row.split_once('\t') {
            Some((ours, theirs)) => Ok((ours.to_string(), theirs.to_string())),
            None => Err(format!("a row of the spellings has no tab: {row}")),
        })
        .collect::<Result<_, _>>()
        .map(Spellings)
    }

    pub fn name(&self, ours: String) -> String {
        self.0.get(&ours).cloned().unwrap_or(ours)
    }

    /// A row may hold for one module alone, 'M.N.x'.
    pub fn name_in(&self, module: &str, ours: String) -> String {
        let its_own = self.0.get(&format!("{module}.{ours}"));
        its_own.cloned().unwrap_or_else(|| self.name(ours))
    }

    /// The name under which a module is brought in ([`crate::emit::alias_of`]).
    pub fn alias(&self, module: &str) -> String {
        self.name(crate::emit::alias_of(module))
    }

    pub fn module(&self, dotted: &str) -> String {
        let parts: Vec<_> = dotted.split('.').map(|p| self.name(p.into())).collect();
        parts.join(".")
    }
}

pub fn subscript(n: usize) -> String {
    const DIGITS: [char; 10] = ['₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉'];
    n.to_string()
        .chars()
        .map(|d| DIGITS[d.to_digit(10).unwrap() as usize])
        .collect()
}

#[derive(Clone, Debug)]
pub struct Named {
    /// the antt module that declares it, dotted
    pub module: String,
    /// identifier within the module
    pub local: String,
    /// the module of its Agda file (the Agda module's name, as the port spells it)
    pub file: String,
    /// the module in which other files find it
    pub found_in: String,
    /// the named module of the file that holds it, if that can be an antt module, and its name there; a record at the
    /// top of the file lies in its own module; None for a constructor and a field
    pub inner: Option<(String, String)>,
}

/// A module below a file's own that holds some of the file's declarations.
struct Part {
    file: String,
    /// where other files find what it declares: 'F.S' for the named module 'S' of the file 'F', 'F' for the file's private module
    found_in: String,
}

/// Where the names of one file go (emit/modules.rs).
pub struct Layout {
    pub file: String,
    /// the private module below the file that holds what the file both passes on and uses
    pub private: Option<String>,
    /// each named module that becomes an antt module, with the module that declares its names
    pub modules: BTreeMap<String, String>,
    /// each name that moves, with the named module that it goes to (None: the private module)
    pub moved: Vec<(QName, Option<String>)>,
}

pub struct Names {
    roots: Vec<PathBuf>,
    module_of_hash: HashMap<u64, String>,
    named: HashMap<QName, Named>,
    /// for each module that had to be guessed, one name that showed it: no dotted prefix of
    /// the name is a source file under the roots
    guessed: Vec<String>,
    pub spellings: Spellings,
    /// the antt library's name, with which 'use' lines and whole paths begin
    pub library: String,
    parts: BTreeMap<String, Part>,
    /// by file, its private module
    private: HashMap<String, String>,
}

/// The last name of a path.
pub fn last(path: &str) -> &str {
    path.rsplit('.').next().unwrap_or(path)
}

impl Names {
    /// 'roots': directories under which 'A/B/C.agda' (or .lagda*) means module A.B.C exists.
    pub fn new(roots: Vec<PathBuf>) -> Names {
        Names {
            roots,
            module_of_hash: HashMap::new(),
            named: HashMap::new(),
            guessed: Vec::new(),
            spellings: Spellings::default(),
            library: String::new(),
            parts: BTreeMap::new(),
            private: HashMap::new(),
        }
    }

    /// One name for each module that 'assign' had to guess (see 'module_for').
    pub fn guessed(&self) -> &[String] {
        &self.guessed
    }

    /// The source file of a module under the roots, if there is one.
    pub fn source_file(&self, dotted: &str) -> Option<PathBuf> {
        if dotted.split('.').any(str::is_empty) {
            return None;
        }
        let rel: PathBuf = dotted.split('.').collect();
        self.roots.iter().find_map(|r| {
            [
                "agda",
                "lagda",
                "lagda.md",
                "lagda.tex",
                "lagda.rst",
                "lagda.org",
            ]
            .iter()
            .map(|ext| r.join(&rel).with_extension(ext))
            .find(|p| p.is_file())
        })
    }

    fn is_module(&self, dotted: &str) -> bool {
        // A name with an empty part is never a module name: 'A.B.' would otherwise find A/B.agda,
        // the empty last component being dropped from the path. Agda's own names have such
        // parts: 'A.B..generalizedField-x', 'A.B._..extendedlambda0'.
        if dotted.split('.').any(str::is_empty) {
            return false;
        }
        let rel: PathBuf = dotted.split('.').collect();
        self.roots.iter().any(|r| {
            [
                "agda",
                "lagda",
                "lagda.md",
                "lagda.tex",
                "lagda.rst",
                "lagda.org",
            ]
            .iter()
            .any(|ext| r.join(&rel).with_extension(ext).is_file())
        })
    }

    /// The module (file) that declares q: what 'dump --own --closure' asks for each name that a
    /// file's own definitions mention, to know which files are still to dump.
    pub fn module_of(&mut self, q: &QName) -> String {
        self.module_for(q)
    }

    fn module_for(&mut self, q: &QName) -> String {
        if let Some(m) = self.module_of_hash.get(&q.module_hash) {
            return m.clone();
        }
        let segs: Vec<&str> = q.text.split('.').collect();
        let mut best = None;
        for k in (1..segs.len()).rev() {
            let cand = segs[..k].join(".");
            if self.is_module(&cand) {
                best = Some(cand);
                break;
            }
        }
        // Not on disk (should not happen with correct roots): the module is guessed from the
        // name, so the run degrades visibly rather than aborting.
        let m = best.unwrap_or_else(|| {
            eprintln!(
                "agda2antt: no source file found for any prefix of {}; guessing its module",
                q.text
            );
            self.guessed.push(q.text.to_string());
            // The guess: the name without its last part, and without the run of empty and
            // anonymous ('_') parts that stands directly before it, which cannot be file names
            // ('A.B._..extendedlambda0' is guessed into 'A.B'); 'Unknown' where nothing is left.
            let mut parts = &segs[..segs.len().saturating_sub(1)];
            while let Some((last, rest)) = parts.split_last()
                && (last.is_empty() || *last == "_")
            {
                parts = rest;
            }
            if parts.is_empty() {
                "Unknown".to_string()
            } else {
                parts.join(".")
            }
        });
        self.module_of_hash.insert(q.module_hash, m.clone());
        m
    }

    /// Assign antt names to every entry. Collision suffixes go by the names' internal identity
    /// (module hash, index — Agda's source order within a file), not by the order the walk met
    /// them, so adding or reordering roots cannot move a suffix from one definition to another.
    pub fn assign(&mut self, entries: &[Entry]) {
        let mut entries: Vec<&Entry> = entries.iter().collect();
        entries.sort_by_key(|e| (e.name.module_hash, e.name.idx));
        let mut taken: HashMap<String, [HashSet<String>; 2]> = HashMap::new();
        let mut counters: BTreeMap<(String, String), usize> = BTreeMap::new();
        // constructors are D-qualified and fields R-qualified in Agda's names (Nat.suc,
        // Σ.fst); antt resolves constructors by type and fields by projection, so they keep
        // just their own segment
