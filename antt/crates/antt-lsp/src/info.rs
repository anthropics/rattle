// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt info FILE:LINE:COL` and `antt tokens FILE` — the editor's questions asked from the command line
//! (`docs/tooling.md`: "every query it answers … is also a command-line/JSON query, because the
//! agent will mostly use the latter and reviewers the former"). Same front ends, same
//! [`antt_ide::Analysis`]; only the rendering differs: plain text for a terminal, or one JSON
//! object (`antt info --json`; `antt tokens` always). Kinds are named in antt's words (`constructor`,
//! `data-type`), not the editor legend's.

use antt_ide::{Analysis, Cut, DefSite, Diagnostic, FrontEnd, Hover, Severity, Token, TokenKind};
use serde_json::{Value, json};
use std::borrow::Cow;

/// A 1-based (line, column-in-characters) position, as people read it.
pub type Pos = (usize, usize);

/// For a text, the function that gives the [`Pos`] of a byte offset in it: the front end's convention,
/// passed in so that this crate does not restate it. It takes the text first and returns the function
/// from an offset, so that a text's line starts are found once, however many offsets are asked.
pub type LineCol<'a> = &'a dyn for<'t> Fn(&'t str) -> InText<'t>;

/// The [`Pos`] of a byte offset in one text.
pub type InText<'t> = Box<dyn Fn(usize) -> Pos + 't>;

/// For a path, the text that lies there; `None` if there is none, or it cannot be read.
pub type TextAt<'a> = &'a dyn Fn(&str) -> Option<String>;

/// What is at byte `offset` of `text` (the file `path`, analyzed by the first front end that
/// handles it): the token there, the hover, the definition site, and the file's diagnostics.
/// `None` if no front end reads the file.
pub fn info(
    front_ends: &[&dyn FrontEnd],
    path: &str,
    text: &str,
    offset: usize,
    line_col: LineCol<'_>,
) -> Option<Info> {
    let fe = front_ends.iter().find(|f| f.handles(path, text))?;
    let a = fe.analyze(path, text);
    let off = offset as u32;
    let token = (a.tokens().into_iter())
        .find(|t| t.span.start <= off && off < t.span.end.max(t.span.start + 1));
    let (hover, definitions, made_from) = (a.hover(off), a.definition(off), a.made_from(off));
    let (brings, joins) = (a.brings(off), a.joins(off));
    let in_the_hover = (hover.iter())
        .flat_map(|h| h.declared_names.iter().chain(&h.instantiated_names))
        .map(|name| &name.site);
    let brought = (brings.iter().chain(&joins).flatten()).flat_map(|name| &name.sites);
    let sites = (definitions.iter().chain(&made_from)).chain(brought);
    let others = read(
        sites.chain(in_the_hover).filter_map(|d| match d {
            DefSite::OtherFile { path, .. } => Some(path.clone()),
            _ => None,
        }),
        &from_disk,
    );
    let mut files = Files::default();
    let place = Placer::new(path, text, &others, line_col).place(
        off,
        token,
        hover,
        &definitions,
        made_from.as_ref(),
        [brings.as_deref(), joins.as_deref()],
        &mut files,
    );
    Some(Info {
        path: path.to_owned(),
        files: files.listed,
        homes: files.homes,
        place,
        diagnostics: diagnostics(&*a, text, line_col),
        refused: Refusal::of(&*a),
        caught: a.caught(),
    })
}

/// [`info`] for a chosen stretch of `text`, the bytes `from..to`: the type of the term that stands there ([`Analysis::type_of`]), and the
/// file's diagnostics. White space at the stretch's ends does not count. [`Place::term`] says which term the answer is about. Where that is one
/// token, a name for the most part, the answer has the token and its definition sites, as at a position; else it has neither.
pub fn info_of_a_stretch(
    front_ends: &[&dyn FrontEnd],
    path: &str,
    text: &str,
    (from, to): (usize, usize),
    line_col: LineCol<'_>,
) -> Option<Info> {
    let fe = front_ends.iter().find(|f| f.handles(path, text))?;
    let a = fe.analyze(path, text);
    let chosen = text.get(from..to).unwrap_or("");
    let from = from + (chosen.len() - chosen.trim_start().len());
    let chosen = antt_ide::Span::new(from, from + chosen.trim().len());
    let hover = a.type_of(chosen);
    let about = hover.as_ref().map_or(chosen, |h| h.span);
    // (a label written tight, `p.f`, is the token `.f`, and the term is `f`)
    let holds = |t: &Token| t.span.start <= about.start && about.end <= t.span.end;
    let token = (hover.as_ref()).and_then(|_| a.tokens().into_iter().find(holds));
    let definitions = token.map_or_else(Vec::new, |_| a.definition(about.start));
    let in_the_hover = (hover.iter())
        .flat_map(|h| h.declared_names.iter().chain(&h.instantiated_names))
        .map(|name| &name.site);
    let others = read(
        (definitions.iter().chain(in_the_hover)).filter_map(|d| match d {
            DefSite::OtherFile { path, .. } => Some(path.clone()),
            _ => None,
        }),
        &from_disk,
    );
    let mut files = Files::default();
    let placer = Placer::new(path, text, &others, line_col);
    let mut place = placer.place(
        about.start,
        token,
        hover,
        &definitions,
        None,
        [None, None],
        &mut files,
    );
    place.of_a_stretch = true;
    place.term = place.hover.is_some().then(|| {
        let term = text.get(about.start as usize..about.end as usize);
        (
            (placer.here)(about.end as usize),
            term.unwrap_or("").to_owned(),
        )
    });
    Some(Info {
        path: path.to_owned(),
        files: files.listed,
        homes: files.homes,
        place,
        diagnostics: diagnostics(&*a, text, line_col),
        refused: Refusal::of(&*a),
        caught: a.caught(),
    })
}

/// Why an analysis could not begin or go on ([`antt_ide::Analysis::refused`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Refusal {
    pub why: String,
    /// the kind of the diagnostic that says so (`NoModule`, `ResourceLimit`); empty if none does
    pub kind: String,
}

impl Refusal {
    fn of(a: &dyn Analysis) -> Option<Refusal> {
        let why = a.refused()?;
        let said = a.diagnostics().into_iter().find(|d| d.message == why);
        let kind = said.map_or_else(String::new, |d| d.kind);
        Some(Refusal { why, kind })
    }
}

/// [`info`] for a whole file, from one analysis of it, written to `out` as one JSON object: under `tokens`, what
/// stands at the first byte of each of its tokens ([`Analysis::tokens`]: what the editor colors, so no
/// punctuation), in source order, each with the keys of [`Info::json`] other than `version`, `file`, `files`, `files_in`,
/// `diagnostics`, `refused` and `caught`, which stand once. It is written token by token, so that one token's answer is
/// held at a time and not the file's. `None` if no front end reads the file; else, once all is written, why
/// the analysis was refused, as [`Info::refused`].
pub fn write_tokens(
    front_ends: &[&dyn FrontEnd],
    path: &str,
    text: &str,
    line_col: LineCol<'_>,
    out: &mut dyn std::io::Write,
) -> Option<std::io::Result<Option<Refusal>>> {
    let fe = front_ends.iter().find(|f| f.handles(path, text))?;
    let a = fe.analyze(path, text);
    Some(write_tokens_of(&*a, path, text, line_col, out))
}

/// [`write_tokens`] from an analysis that is already made: `a` is a front end's analysis of `text`, the file `path`. For a
/// caller that asks the analysis other things too, and would not make it twice.
pub fn write_tokens_of(
    a: &dyn Analysis,
    path: &str,
    text: &str,
    line_col: LineCol<'_>,
    out: &mut dyn std::io::Write,
) -> std::io::Result<Option<Refusal>> {
    write_tokens_reading(a, path, text, line_col, &from_disk, out)
}

/// [`write_tokens_of`] for a host some of whose texts are no files on disk: `read_by` gives the text at each path under which the
/// analysis places something ([`Analysis::other_files`]), or `None` if there is none, and the disk is not asked. `read_by` is asked once
/// for each path. The text is what a place's line and columns are counted in, so a place under a path with no text has none.
pub fn write_tokens_reading(
    a: &dyn Analysis,
    path: &str,
    text: &str,
    line_col: LineCol<'_>,
    read_by: TextAt<'_>,
    out: &mut dyn std::io::Write,
) -> std::io::Result<Option<Refusal>> {
    let others = read(a.other_files(), read_by);
    let placer = Placer::new(path, text, &others, line_col);
    let mut files = Files::default();
    let mut write = || {
        write!(
            out,
            "{{\"version\":{VERSION},\"file\":{},\"tokens\":[",
            json!(path)
        )?;
        for (k, token) in a.tokens().into_iter().enumerate() {
            if k > 0 {
                out.write_all(b",")?;
            }
            let off = token.span.start;
            (placer.place(
                off,
                Some(token),
                a.hover(off),
                &a.definition(off),
                a.made_from(off).as_ref(),
                [a.brings(off).as_deref(), a.joins(off).as_deref()],
                &mut files,
            ))
            .write_json(out)?;
        }
        write!(
            out,
            "],\"files\":{},\"files_in\":{},\"diagnostics\":{},\"refused\":{},\"caught\":{}}}",
            json!(files.listed),
            keys_sorted(homes_json(&files.homes)),
            keys_sorted(diagnostics_json(&diagnostics(a, text, line_col))),
            json!(a.refused()),
            keys_sorted(caught_json(&a.caught())),
        )
    };
    write().map(|()| Refusal::of(a))
}

/// The text of each of `paths`, as `by` gives it, asked once (`None`: it cannot be read).
fn read(
    paths: impl IntoIterator<Item = String>,
    by: TextAt<'_>,
) -> std::collections::BTreeMap<String, Option<String>> {
    let mut texts = std::collections::BTreeMap::new();
    for path in paths {
        texts.entry(path).or_insert_with_key(|path| by(path));
    }
    texts
}

/// The text of the file at `path`.
fn from_disk(path: &str) -> Option<String> {
    std::fs::read_to_string(path).ok()
}

/// Says where binding sites stand, in lines and columns.
struct Placer<'t> {
    path: &'t str,
    text: &'t str,
    line_col: LineCol<'t>,
    here: InText<'t>,
    /// by path, for each other file that could be read
    there: std::collections::BTreeMap<&'t str, InText<'t>>,
    /// by name, for each text compiled into the front end that a site has been in so far
    built_in: std::cell::RefCell<std::collections::BTreeMap<&'static str, InText<'static>>>,
}

impl<'t> Placer<'t> {
    /// For the file `path`, which holds `text`; `others` are the other files in which a site may stand ([`read`]).
    fn new(
        path: &'t str,
        text: &'t str,
        others: &'t std::collections::BTreeMap<String, Option<String>>,
        line_col: LineCol<'t>,
    ) -> Placer<'t> {
        Placer {
            path,
            text,
            line_col,
            here: line_col(text),
            there: (others.iter())
                .filter_map(|(path, text)| Some((path.as_str(), line_col(text.as_ref()?))))
                .collect(),
            built_in: Default::default(),
        }
    }

    /// What a site lies in.
    fn home<'d>(&'d self, d: &'d DefSite) -> Home<&'d str> {
        match d {
            DefSite::ThisFile(_) => Home::File(self.path),
            DefSite::OtherFile { path, .. } => Home::File(path),
            DefSite::BuiltIn { name, .. } => Home::Prelude(name),
            DefSite::Built { module, .. } => Home::Built(module),
        }
    }

    /// A site as an answer gives it.
    fn site(&self, d: &DefSite) -> Site {
        (
            self.home(d).file().into_owned(),
            self.position(d),
            Self::item(d),
        )
    }

    /// Where a site starts, and the column just past its end if it ends on the line on which it starts. (A name
    /// does. A place that a host's plug-in gives may run over lines.) `None` if the file could not be read.
    fn position(&self, d: &DefSite) -> Option<(Pos, Option<usize>)> {
        let within = |lc: &dyn Fn(usize) -> Pos, s: &antt_ide::Span| {
            let (start, end) = (lc(s.start as usize), lc(s.end as usize));
            (start, (end.0 == start.0).then_some(end.1))
        };
        match d {
            DefSite::ThisFile(s) => Some(within(&*self.here, s)),
            DefSite::OtherFile { path, span } => {
                self.there.get(path.as_str()).map(|lc| within(&**lc, span))
            }
            DefSite::BuiltIn { name, text, span } => {
                let mut built_in = self.built_in.borrow_mut();
                let lc = built_in
                    .entry(*name)
                    .or_insert_with(|| (self.line_col)(text));
                Some(within(&**lc, span))
            }
            // (there is no file to count lines in)
            DefSite::Built { .. } => None,
        }
    }

    /// The whole name of the item at a site in a module that a host built ([`DefSite::Built`]).
    fn item(d: &DefSite) -> Option<String> {
        match d {
            DefSite::Built { name, .. } => name.clone(),
            DefSite::ThisFile(_) | DefSite::OtherFile { .. } | DefSite::BuiltIn { .. } => None,
        }
    }

    /// What stands at the byte offset `off`, given the token there, if any, and the analysis's answers there. `of_a_glob`: what it brings, and what it joins.
    fn place(
        &self,
        off: u32,
        token: Option<Token>,
        hover: Option<Hover>,
        definitions: &[DefSite],
        made_from: Option<&DefSite>,
        of_a_glob: [Option<&[antt_ide::Brought]>; 2],
        files: &mut Files,
    ) -> Place {
        let mut rows = |names: &[antt_ide::NameInText]| {
            (names.iter())
                .map(|n| {
                    (
                        n.span,
                        files.place_of(self.home(&n.site)),
                        self.position(&n.site),
                    )
                })
                .collect()
        };
        let [brings, joins]: [Option<Vec<BroughtRow>>; 2] = of_a_glob.map(|names| {
            let sites = |n: &antt_ide::Brought| {
                (n.sites.iter().map(|d| (self.site(d), self.home(d).kept()))).collect()
            };
            let row = |n: &antt_ide::Brought| (n.name.clone(), n.kind, sites(n), n.unfoldable);
            names.map(|names| names.iter().map(row).collect())
        });
        Place {
            pos: (self.here)(off as usize),
            token: token.map(|t| {
                let s = (self.text)
                    .get(t.span.start as usize..t.span.end as usize)
                    .unwrap_or("")
                    .to_owned();
                (t, s)
            }),
            names: hover.as_ref().map_or_else(Default::default, |h| {
                [rows(&h.declared_names), rows(&h.instantiated_names)]
            }),
            hover: hover.map(|h| ((self.here)(h.span.start as usize), h)),
            definitions: definitions.iter().map(|d| self.site(d)).collect(),
            homes: definitions.iter().map(|d| self.home(d).kept()).collect(),
            made_from: made_from.map(|d| (self.site(d), self.home(d).kept())),
            brings,
            joins,
            of_a_stretch: false,
            term: None,
        }
    }
}

fn diagnostics(a: &dyn Analysis, text: &str, line_col: LineCol<'_>) -> Diagnostics {
    let here = line_col(text);
    let lc = |o: u32| here(o as usize);
    (a.diagnostics().into_iter())
        .map(|d| {
            let places = (d.related.iter())
                .map(|r| (lc(r.span.start), lc(r.span.end)))
                .collect();
            (lc(d.span.start), lc(d.span.end), d, places)
        })
        .collect()
}

/// Where something starts and ends.
pub type Range = (Pos, Pos);

/// Each diagnostic of a file: where it starts and ends, the diagnostic, and where each of its related
/// places ([`Diagnostic::related`], in that order) starts and ends.
pub type Diagnostics = Vec<(Pos, Pos, Diagnostic, Vec<Range>)>;

/// What stands at one position. Positions are 1-based (line, column in characters).
pub struct Place {
    /// The position, clamped into the text.
    pub pos: Pos,
    pub token: Option<(Token, String)>,
    pub hover: Option<(Pos, Hover)>,
    /// The names in the hover's `declared`, then those in its `instantiated` ([`Hover::declared_names`]).
    pub names: [Vec<NameRow>; 2],
    /// Each candidate binding site (one, except for a name not yet disambiguated).
    pub definitions: Vec<Site>,
    /// What each of `definitions` lies in, in their order.
    pub homes: Vec<Home>,
    /// What the declaration that is named here was made from ([`Analysis::made_from`]), and what that place lies in.
    pub made_from: Option<(Site, Home)>,
    /// What the glob that stands here brings into the file ([`Analysis::brings`]).
    pub brings: Option<Vec<BroughtRow>>,
    /// What that glob joins ([`Analysis::joins`]).
    pub joins: Option<Vec<BroughtRow>>,
    /// Whether the answer is about a chosen stretch ([`info_of_a_stretch`]) and not about a position.
    pub of_a_stretch: bool,
    /// In an answer about a chosen stretch: the term that the answer is about, which begins at `pos`: the position just past its end, and its
    /// text. `None` where no term holds the stretch, which then begins at `pos`.
    pub term: Option<(Pos, String)>,
}

/// A name in a hover's text: the bytes of that text at which it is written; its binding site's file, as a place in
/// the answer's list of files ([`Info::files`]); and the site's position, as in a [`Site`].
pub type NameRow = (antt_ide::Span, usize, Option<(Pos, Option<usize>)>);

/// A name that a glob brings or joins: the name as a text writes it, the kind that a token of it has, each of its binding sites with what that lies in, and
/// whether the glob passes on the right to unfold it ([`antt_ide::Brought::unfoldable`]).
pub type BroughtRow = (String, TokenKind, Vec<(Site, Home)>, bool);

/// A binding site: the file and, when it could be read, the position in it at which the site starts and the
/// column just past its end, if it ends on the same line. For a text compiled into the front end the file reads
/// `prelude:` and the text's name. For a module that a host built as data, which is no file, the file reads `built:` and the
/// module's name, there is no position, and the last part is the item's whole name, or `None` for the module as a whole
/// ([`DefSite::Built`]). The first part is for a person to read: a program goes by the site's [`Home`], which stands beside it.
pub type Site = (String, Option<(Pos, Option<usize>)>, Option<String>);

/// What a site lies in, with that thing's own name, whole. `S` is the type of the name: an answer keeps `String`s, and
/// [`Home::read`] lends what it was given.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Home<S = String> {
    /// a file: its path
    File(S),
    /// a text compiled into the front end: its name ([`DefSite::BuiltIn`])
    Prelude(S),
    /// a module that a host built as data, which is no file: the module's name ([`DefSite::Built`])
    Built(S),
}

impl Home {
    /// The same, with the name borrowed.
    pub fn lent(&self) -> Home<&str> {
        match self {
            Home::File(path) => Home::File(path),
            Home::Prelude(name) => Home::Prelude(name),
            Home::Built(module) => Home::Built(module),
