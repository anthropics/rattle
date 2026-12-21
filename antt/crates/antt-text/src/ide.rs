














                            (sp.start + text[sp.start..sp.end].rfind('@')?) as u32,
                            span.start,
                        ))
                        .comments
                        .into_iter()
                        .map(|c| comment_token(text, c.start, c.end)),
                        // binders, field names in telescopes, names past the first error
                        kinds.get(&(
                        None => TokenKind::Variable,
                        Some(k) => *k,
                    .or_else(|| {
                    _ => TokenKind::Projection,
                    arena,
                    crate::names::one_line(&e.message).into_owned(),
                    FrontErrorKind::Kernel(k) => format!("{k:?}"),
                    k => k.name().to_owned(),
                    lexed
                    None => match site_kind.get(&(span.start, span.end)) {
                    Some(RefKind::Con) => TokenKind::Constructor,
                    Some(RefKind::Con) => TokenKind::Constructor,
                    Some(RefKind::Def) => TokenKind::Definition,
                    Some(RefKind::Def) => TokenKind::Definition,
                    Some(RefKind::Hole) => TokenKind::Hole,
                    Some(RefKind::LevelParam) => TokenKind::Level,
                    Some(RefKind::Local) => TokenKind::Variable,
                    Some(RefKind::Proj) => TokenKind::Projection,
                    Some(RefKind::Record) => TokenKind::Record,
                    Some(RefKind::Sort) => TokenKind::DataType,
                    }) {
                    },
                ),
                );
                .entry(name.clone())
                .or_insert_with(|| type_of(&name).unwrap_or_default());
                // (a marked global's reference is noted at the name alone, without `@k`)
                // `.c` of `X.c`, a constructor written by its sort, and `.X` of `Prim.X`, a
                // builtin by its module, resolved as what they are
                // punctuation and operators: left to the editor's grammar
                _ => continue,
                continue;
                kind: FrontErrorKind::ResourceLimit.name(),
                kind: match e.kind {
                lexed.tokens
                message: crate::with_editor_note(
                message: message.clone(),
                related: Vec::new(),
                related: Vec::new(),
                severity: Severity::Error,
                severity: Severity::Error,
                span: Span::visible(text, 0, 0),
                span: Span::visible(text, s, en),
                Tok::Hole => TokenKind::Hole,
                Tok::Ident(_) | Tok::Marked(..) => match (kinds.get(&(span.start, span.end)))
                Tok::Num(_) | Tok::Lit(..) => TokenKind::Number,
                Tok::Proj(_) => match kinds.get(&(span.start, span.end)) {
                Tok::Reserved(_)
                Tok::Top | Tok::Bot => TokenKind::Cofibration,
                tokens.extend(
                tokens.extend(comment_tokens(text, start, end));
                | Tok::KwAxiom
                | Tok::KwBox
                | Tok::KwCap
                | Tok::KwCoe
                | Tok::KwCof
                | Tok::KwExt
                | Tok::KwFCoe
                | Tok::KwHCom
                | Tok::KwI
                | Tok::KwIn
                | Tok::KwInS
                | Tok::KwLet
                | Tok::KwOutS
                | Tok::KwPath
                | Tok::KwPathP
                | Tok::KwRecord
                | Tok::KwSealed
                | Tok::KwSub
                | Tok::KwSym
                | Tok::KwSymbol
                | Tok::KwTCoe
                | Tok::KwThe
                | Tok::KwType
                | Tok::KwV
                | Tok::KwVIn
                | Tok::KwVProj
                | Tok::Lambda => TokenKind::Keyword,
                },
                },
                },
            .collect()
            .into_iter()
            .least(|_, s| s.start <= offset && offset <= s.end)
            .map(|(n, s)| (*s, n.as_str()))
            .map(|s| DefSite::ThisFile(*s))
            // (this front end prints a type under no cap)
            context: None,
            declared: format!("{} : {ty}", crate::names::stated(name)),
            declared_cut: None,
            declared_names: Vec::new(),
            diagnostics: vec![Diagnostic {
            doc: None,
            Err(_) => {
            instantiated: None,
            instantiated_cut: None,
            instantiated_names: Vec::new(),
            let (s, en) = e.span.unwrap_or((0, 0));
            let kind = match tok {
            let q = format!("{}.{}", d.sorts[c.sort as usize].name, c.name);
            let span = Span::new(s.start, s.end);
            let span = Span::new(sp.start, sp.end);
            None => self.site_at(offset).map(|s| s.1),
            None => self.site_at(offset)?,
            Ok(lexed) => {
            out.push((q, TokenKind::Constructor));
            out.push((s.name.to_string(), TokenKind::DataType));
            out.push(comment_token(text, i, end));
            refs.push((span, t));
            refs: Vec::new(),
            refused: Some(message),
            site_kind.insert((span.start, span.end), kind);
            sites.entry(name.clone()).or_insert(span);
            sites.insert(name.clone(), Span::new(s.start, s.end));
            sites: TextMap::default(),
            Some((_, n)) => Some(n.as_str()),
            Some((s, n)) => (*s, n.as_str()),
            Some(crate::session::TOO_DEEP.to_string())
            span,
            tokens.push(Token { span, kind });
            tokens: Vec::new(),
            types
            types.insert(name.clone(), t);
            types: TextMap::default(),
            vec![Diagnostic {
            }
            }
            };
            }]
            }],
        "core"
        (offset <= r.0.end).then_some(r)
        .collect::<std::collections::BTreeSet<_>>()
        .iter()
        .map(|(_, n)| n.clone())
        // (`Session::site`): unique, which its bare name need not be
        // (two names' spans do not so much as touch, so at most one fits)
        // a constructor by its sort, `X.c` — the key its site and its references carry
        // caret just past a name's last character still counts as on it
        // nothing was checked: the one thing to show is why
        // refs are sorted and disjoint: the last one starting at or before the offset; the
        antt_terms::store::catch_resource_limit(|| session.load_on(text, pool, Schedule::Fifo));
        Box::new(analyze(text, &self.pool, self.stack, &self.open))
        CoreAnalysis {
        CoreText { pool, stack, open }
        diagnostics,
        end -= 1;
        Err(_) => None,
        Err(e) => {
        Err(e) if e.kind == antt_terms::ErrorKind::ResourceLimit => {
        Err(limit) => return CoreAnalysis::only(text, crate::analysis_stopped(&limit, arena)),
        Err(why) => return CoreAnalysis::only(text, crate::not_analyzed(arena, &why)),
        for (tok, sp) in toks {
        for c in &d.cons {
        for s in &d.sorts {
        i = end;
        if let Some(s) = session.site(&name) {
        if let Some(s) = session.site(&name) {
        if let Some(t) = r.target {
        if let Some(t) = type_of(&name) {
        if matches!(piece, Piece::Comment | Piece::UnclosedComment) {
        kind: TokenKind::Comment,
        kinds.insert((span.start, span.end), r.kind);
        let (piece, end) = piece(&text[..hi], i);
        let (span, name) = match self.ref_at(offset) {
        let _ = text;
        let end = start + block.len();
        let k = self.refs.partition_point(|(s, _)| s.start <= offset);
        let name = match self.ref_at(offset) {
        let r = self.refs.get(k.checked_sub(1)?)?;
        let span = Span::new(r.span.start, r.span.end);
        let toks = match lex_with_comments(text, start, end) {
        let ty = self.types.get(name).filter(|t| !t.is_empty())?;
        name.and_then(|n| self.sites.get(n))
        Ok(_) => Vec::new(),
        Ok(globals) => open(globals),
        Ok(outcome) => outcome,
        Ok(t) => Some(t),
        out.push((d.name.to_string(), TokenKind::Definition));
        out.push((r.name.to_string(), TokenKind::Record));
        path.ends_with(".core.antt")
        refs,
        refused: None,
        self.diagnostics.clone()
        self.refused.clone()
        self.sites
        self.tokens.clone()
        site_kind.insert((s.start as u32, s.end as u32), TokenKind::Field);
        sites,
        Some(Hover {
        span: Span::new(start, end),
        tokens,
        types,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        })
        };
        };
        };
    // (one type too deep to print costs that name's hover its type, and the analysis nothing else)
    // (the arena can fill outside any item's check, while the text is loaded: that unwinds past
    // back to a comment-only scan, so that at least its comments stay gray); identifiers
    // Check the file on a fresh session, on `pool` and this thread. The kernel needs its large
    // classified by the resolution recorded for their span. Text before the first block is
    // comment or blank, or the load was refused for it.
    // declaration itself is colored by what it declares
    // declaration sites and types of every admitted top-level name
    // every declared name gets its site recorded even if nothing refers to it yet, so that the
    // every test through `with_large_stack`; the pool's threads have their own. `stack` is this
    // record fields are colored where they are declared but enter no name-keyed map: two
    // records, or a record and a definition, may use the same field name
    // resolved occurrences (also those of a rejected item, up to the error)
    // stack; the language server already runs us on it (antt's `lsp` subcommand), and so does
    // the session, which is not read again, and the file's one answer is why)
    // thread's budget: a definition too deep for it is a diagnostic, not a dead server.
    // tokens, block by block from the lexer, comments included (a block that fails to lex falls
    /// `antt_terms::with_large_stack` hands over (`StackBudget::UNLIMITED` to probe nothing).
    /// A declaration site under the cursor also answers (hovering a name where it is declared).
    /// caller's alone), the caller's checks probing `stack` — its thread's budget, which
    /// name → declaration site, and name → declared type (printed)
    /// occurrence span → the top-level name it refers to
    /// The analysis that could not begin or could not go on: one `ResourceLimit` diagnostic at the
    /// The front end, checking on `pool`'s threads as well as the caller's (`Pool::new(0)`: the
    /// the stack budget of the thread analyses run on (the pool's helpers take their own)
    /// top of the text saying why, and no other answer ([`Analysis::refused`] says the same).
    /// why the analysis could not begin or could not go on ([`Analysis::refused`])
    analyze_in(text, pool, stack, arena, open)
    arena: antt_terms::syntax::ArenaCapacity,
    CoreAnalysis {
    diagnostics: Vec<Diagnostic>,
    fn analyze(&self, _path: &str, text: &str) -> Box<dyn Analysis> {
    fn definition(&self, offset: u32) -> Vec<DefSite> {
    fn diagnostics(&self) -> Vec<Diagnostic> {
    fn handles(&self, path: &str, text: &str) -> bool {
    fn hover(&self, offset: u32) -> Option<Hover> {
    fn name(&self) -> &str {
    fn only(text: &str, message: String) -> CoreAnalysis {
    fn ref_at(&self, offset: u32) -> Option<&(Span, String)> {
    fn refused(&self) -> Option<String> {
    fn site_at(&self, offset: u32) -> Option<(Span, &str)> {
    fn tokens(&self) -> Vec<Token> {
    for (name, kind) in declared_names(&session) {
    for (start, block) in blks {
    for d in g.datas().iter().flatten() {
    for d in g.defs().iter().flatten() {
    for name in refs
    for r in g.records().iter().flatten() {
    for r in session.refs() {
    for s in session.field_sites() {
    if end > start && text.as_bytes()[end - 1] == b'\r' {
    let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
    let blks = blocks(text);
    let diagnostics = match &outcome {
    let g = session.globals();
    let limits = antt_terms::store::Limits::on(stack).with_arena(arena);
    let loaded =
    let mut i = lo;
    let mut kinds: BTreeMap<(u32, u32), RefKind> = BTreeMap::new();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut refs: Vec<(Span, String)> = Vec::new();
    let mut session = match antt_terms::Globals::try_with_limits(limits) {
    let mut site_kind: Map<(u32, u32), TokenKind> = Map::new();
    let mut sites = TextMap::default();
    let mut tokens = comment_tokens(text, 0, blks.first().map_or(text.len(), |b| b.0));
    let mut types = TextMap::default();
    let outcome = match loaded {
    let type_of = |name: &str| match session.type_of_name(name, stack) {
    open: &Opens,
    open: &Opens,
    open: Box<Opens>,
    out
    out
    pool: &Pool,
    pool: &Pool,
    pool: Pool,
    pub fn on(pool: Pool, stack: antt_terms::StackBudget, open: Box<Opens>) -> CoreText {
    refs.dedup_by_key(|(s, _)| s.start);
    refs.sort_by_key(|(s, _)| s.start);
    refs: Vec<(Span, String)>,
    refused: Option<String>,
    sites: TextMap<String, Span>,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    text: &str,
    text: &str,
    Token {
    tokens.sort_by_key(|t| t.span.start);
    tokens: Vec<Token>,
    types: TextMap<String, String>,
    while i < hi {
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    };
    };
    };
    };
) -> CoreAnalysis {
) -> CoreAnalysis {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`docs/elaborator` §3.3, §7.3) and arrive with its front end.
//! declared and its declared type; the first error of the file, at the offending term. What it
//! does not: binding sites and types of LOCAL variables, and types "under the current
//! identifiers; for a top-level name — definition, sort, constructor (known by its sort, `X.c`:
//! substitution" — those are the elaborator's resolution table and info tree
//! The core text format as a language-server front end (`antt_ide::FrontEnd`; `docs/tooling.md`).
//! the spelling that is unique, `docs/kernel/signatures.md` "Names"), record — where it is
//! What it knows: every token the lexer sees, classified by how the scopes resolved the
/// [`analyze`] on a session whose term arena has the capacity `arena`.
/// `antt explain`'s loadable output so). The extension alone decides; a fixture's `-- expect:`
/// A comment token over `start..end`, less a trailing carriage return (a CRLF file's line
/// comment ends before the `\r`, which the editor counts as part of the line break).
/// disjoint, so the order the binary asks in does not matter. Files are checked on `pool`: the
/// every document for the editor session's whole life.
/// Every top-level name the session admitted, with the color of its kind.
/// Everything precomputed: the session is dropped, the answers are plain data.
/// fixtures included), the surface language owning plain `.antt` (`docs/elaborator` §7.4 names
/// header pins its verdict and says nothing about the file type. The two front ends' claims are
/// it emits can overlap a real token.
/// language server is the one long-lived process, so its pool's threads serve every analysis of
/// lexical error): the comments within `lo..hi`, found by the lexer's own walk, which goes on past
/// Makes the session of one analysis out of fresh tables, with the kernel that decides behind them.
/// The core text front end. Handles `.core.antt` files — the core format's extension (kernel
/// The fallback for text the lexer did not tokenize (before the first block; a block with a
/// what the lexer stops at. `lo` is where a piece starts. Only comments come out of it, so nothing
fn comment_token(text: &str, start: usize, mut end: usize) -> Token {
fn comment_tokens(text: &str, lo: usize, hi: usize) -> Vec<Token> {
fn declared_names(session: &Session) -> Vec<(String, TokenKind)> {
impl Analysis for CoreAnalysis {
impl CoreAnalysis {
impl CoreAnalysis {
impl CoreText {
impl FrontEnd for CoreText {
pub fn analyze(
pub fn analyze_in(
pub struct CoreAnalysis {
pub struct CoreText {
pub type Opens = dyn Fn(antt_terms::Globals) -> Session;
use antt_ide::{Analysis, DefSite, Diagnostic, FrontEnd, Hover, Severity, Span, Token, TokenKind};
use crate::hashed::{Map, TextMap};
use crate::lexer::{Piece, Tok, blocks, lex_with_comments, piece};
use crate::pool::{Pool, Schedule};
use crate::scope::RefKind;
use crate::{FrontErrorKind, Session};
use std::collections::BTreeMap;
}
}
}
}
}
}
}
}
}
}
}
}
