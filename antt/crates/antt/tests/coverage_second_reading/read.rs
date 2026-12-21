// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From source text to what [`crate::decide`] reads: antt's own parser and scope checker, driven by
//! a session that admits every group by its names alone. Nothing is elaborated here and the clause
//! compiler is never entered, so what comes out is the patterns and declarations as written, with
//! names resolved, and each `pattern abbrev` written out from its text.

use std::collections::BTreeMap;
use std::rc::Rc;

use antt_elab::ast::{
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, GlobalId, Head, Pat, PatHead, Tm, TmRef,
};
use antt_elab::scope::{
    Admit, Available, Clause, ClauseLhs, DataDecl, FieldOpened, FieldsOpened, FileId, GlobalEntry,
    GlobalKind, GlobalTable, Import, ModuleExports, ModuleRow, ModuleRows, OpenedName, ScopeError,
    Scoped, ScopedKind, Scoper, Site, Toks, enter_unscoped,
};
use antt_elab::session::{self, Modules};
use antt_elab::span::Span;
use antt_elab::token::TokIx;
use antt_native::{char, nat, string};
use antt_terms::StackBudget;
use antt_terms::native::NativeModule;
use antt_text::atoms::Unmarked;

use crate::decide::{
    Con, Def, Home, Place, Program, Readings, Shape, Sort, Text, read_function, refutable,
    telescope,
};

/// The session's side of scope checking, names only: a function becomes a definition, a data
/// declaration its sort and constructors, a record itself and its fields.
struct Names {
    file: FileId,
    groups: Vec<Scoped>,
    declared: BTreeMap<TokIx, GlobalId>,
    /// the groups the scope checker refused: each one's first name, where it stands, and why
    unscoped: Vec<(String, Span, String)>,
    /// [`Admit::fields_of_the_open`]
    fields_opened: Option<FieldsOpened>,
}

/// The fields that the names of an `open` line may be. No type is known here, so of the records read so far the last is taken that has all the
/// fields which one group lists. Only an operator's fixity hangs on it.
fn fields_by_their_names(
    toks: Toks<'_>,
    globals: &GlobalTable,
    names: &[OpenedName],
) -> FieldsOpened {
    let mut records: BTreeMap<GlobalId, BTreeMap<&str, GlobalId>> = BTreeMap::new();
    for (k, row) in globals.entries.iter().enumerate() {
        if let GlobalKind::Field { record, .. } = row.kind {
            let fields = records.entry(record).or_default();
            fields.insert(&row.name, GlobalId(k as u32));
        }
    }
    let of_a_group = |group: &[OpenedName]| -> FieldsOpened {
        let all = |fields: &BTreeMap<&str, GlobalId>| -> Option<FieldsOpened> {
            let field = |n: &OpenedName| {
                let (row, labels) = (Some(*fields.get(toks.text(n.field))?), Vec::new());
                Some(FieldOpened {
                    row,
                    labels,
                    fixity: None,
                })
            };
            group.iter().map(field).collect()
        };
        (records.values().rev().find_map(all))
            .unwrap_or_else(|| vec![Default::default(); group.len()])
    };
    (names.chunk_by(|a, b| a.under == b.under))
        .flat_map(of_a_group)
        .collect()
}

impl Names {
    fn enter(
        &self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
        out: &mut Vec<(TokIx, GlobalId)>,
    ) {
        group.declares(&mut |tok, kind| {
            let site = Site {
                file: self.file,
                span: toks.span(tok),
            };
            let id = globals.push(GlobalEntry {
                name: toks.text(tok).to_string(),
                kind,
                site,
            });
            out.push((tok, id));
            id
        });
    }
}

impl Admit for Names {
    fn admit(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        group: &Scoped,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        let mut out = Vec::new();
        self.enter(toks, globals, group, &mut out);
        self.declared.extend(out.iter().copied());
        self.groups.push(group.clone());
        if let ScopedKind::Open { names, .. } = &group.kind {
            self.fields_opened = Some(fields_by_their_names(toks, globals, names));
        }
        Ok(out)
    }

    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
        self.fields_opened.take()
    }

    fn fields_ahead(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        mut so_far: &Scoped,
    ) -> Option<FieldsOpened> {
        loop {
            match &so_far.kind {
                ScopedKind::Function { clauses, .. } => {
                    so_far = (clauses.iter().flat_map(|c| &c.where_).last()).expect("the line")
                }
                ScopedKind::Open { names, .. } => {
                    return Some(fields_by_their_names(toks, globals, names));
                }
                ScopedKind::Record(r) => {
                    let line = r.field_opened.iter().flatten().next_back();
                    let names = &line.expect("it ends in the line").names;
                    let one = |n| fields_by_their_names(toks, globals, std::slice::from_ref(n));
                    return (!names.is_empty()).then(|| names.iter().flat_map(one).collect());
                }
                _ => unreachable!("a function or a record is cut off at an `open` line"),
            }
        }
    }

    fn unscoped(
        &mut self,
        toks: Toks<'_>,
        globals: &mut GlobalTable,
        file: FileId,
        group: Option<TokIx>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        err: &ScopeError,
    ) -> Vec<(TokIx, GlobalId)> {
        let refused = |g: TokIx| {
            (
                toks.text(g).to_string(),
                toks.span(g),
                err.message.finding(),
            )
        };
        self.unscoped.extend(group.map(refused));
        let entered = enter_unscoped(toks, globals, file, names);
        self.declared.extend(entered.iter().copied());
        entered
    }
}

/// How many `elim` expressions stand in those declarations of a group that are no functions with
/// clauses.
fn elims_elsewhere(group: &Scoped) -> usize {
    let is_elim = |n: &u32| matches!(group.ast.get(TmRef(*n)), Tm::Elim { .. });
    match &group.kind {
        ScopedKind::Function { clauses, .. } if !clauses.is_empty() => 0,
        ScopedKind::Mutual(members) => members.iter().map(elims_elsewhere).sum(),
        _ => (0..group.ast.len() as u32).filter(is_elim).count(),
    }
}

fn each_written_out(prog: &Program, pats: &[ArgPat], blank: TokIx) -> Option<Vec<ArgPat>> {
    let one = |p: &ArgPat| match p {
        ArgPat::Explicit(p) => Some(ArgPat::Explicit(written_out(prog, p, blank)?)),
        ArgPat::Named(n, p) => Some(ArgPat::Named(*n, written_out(prog, p, blank)?)),
    };
    pats.iter().map(one).collect()
}

/// `p` with each `pattern abbrev` replaced by what its clause writes. `None`: one writes more than constructors, tuples, `tt`, its arguments and such names. `blank`: a token for a `_`.
fn written_out(prog: &Program, p: &Pat, blank: TokIx) -> Option<Pat> {
    Some(match p {
        Pat::Tuple(parts) => {
            let parts = parts.iter().map(|p| written_out(prog, p, blank));
            Pat::Tuple(parts.collect::<Option<_>>()?)
        }
        Pat::Record(span, labels, parts) => {
            let parts = parts.iter().map(|p| written_out(prog, p, blank));
            Pat::Record(*span, labels.clone(), parts.collect::<Option<_>>()?)
        }
        Pat::Con { con, span, pats } => {
            let pats = each_written_out(prog, pats, blank)?;
            let PatHead::Def(g) = con else {
                let (con, span) = (con.clone(), *span);
                return Some(Pat::Con { con, span, pats });
            };
            let def = prog.defs.get(g)?;
            let (ast, (names, body)) = (&def.home.ast, def.under_its_binders()?);
            let binder = |x: TokIx| BinderId::at(def.home.text.toks.span(x));
            let mut given = Vec::new();
            for (x, p) in names.iter().zip(&pats) {
                let ArgPat::Explicit(p) = p else { return None };
                given.push((binder(*x), Some(p.clone())));
            }
            let whole = (names.len() == pats.len()).then_some(body)?;
            written_out(
                prog,
                &as_a_pattern(prog, ast, whole, &mut given, *span, blank)?,
                blank,
            )?
        }
        leaf => leaf.clone(),
    })
}

/// The term `t` as a pattern, with what is `given` for each variable where it first stands, and `_` where it stands again.
fn as_a_pattern(
    prog: &Program,
    ast: &Ast,
    t: TmRef,
    given: &mut Vec<(BinderId, Option<Pat>)>,
    span: Span,
    blank: TokIx,
) -> Option<Pat> {
    let (mut head, mut args) = (t, Vec::new());
    while let Tm::App(f, arg) = ast.get(head) {
        if let Arg::Explicit(a) = arg {
            args.insert(0, *a);
        }
        head = *f;
    }
    let head = match ast.get(head) {
        Tm::Tuple(parts) => {
            let parts = (parts.iter()).map(|p| as_a_pattern(prog, ast, *p, given, span, blank));
            return Some(Pat::Tuple(parts.collect::<Option<_>>()?));
        }
        Tm::OpApp {
            op, args: holes, ..
        } => {
            args.splice(0..0, holes.iter().copied().collect::<Option<Vec<_>>>()?);
            op
        }
        Tm::Head(head) => head,
        _ => return None,
    };
    let con = match head {
        Head::Local(x) if args.is_empty() => {
            let (_, p) = given.iter_mut().find(|(y, _)| y == x)?;
            return Some(p.take().unwrap_or(Pat::Anon(blank)));
        }
        Head::Global(g, _) if prog.table.patterns.contains(g) => PatHead::Def(*g),
        Head::Global(g, _)
            if prog.table.get(*g).name == "tt"
                && prog.table.get(*g).site.file == session::PRIM_FILE =>
        {
            return Some(Pat::Anon(blank));
        }
        Head::Con(named) => PatHead::Con(named.clone()),
        _ => return None,
    };
    let arg = |a: &TmRef| {
        Some(ArgPat::Explicit(as_a_pattern(
            prog, ast, *a, given, span, blank,
        )?))
    };
    let pats = args.iter().map(arg).collect::<Option<_>>()?;
    Some(Pat::Con { con, span, pats })
}

/// A function with at least one clause, top-level or `where`-bound.
pub struct Function {
    pub home: Rc<Home>,
    pub name: TokIx,
    pub ty: TmRef,
    pub clauses: Vec<Clause>,
    /// the top-level declaration it belongs to, under which antt reports it: itself, or the
    /// function whose `where` block (at any depth) holds it
    pub owner: TokIx,
    /// the parameters of the `mod _` blocks it stands in
    pub module_parameters: Vec<TokIx>,
    /// for a `where`-bound function: the function and (by its body) the clause whose block holds it
    pub under: Option<(TokIx, TmRef)>,
}

impl Function {
    pub fn spelled(&self) -> &str {
        self.home.text.spelled(self.name)
    }

    /// What the second reading makes of it, the variables `fixed` being bound outside it
    /// ([`Module::readings`]); with `without`, of it less that one clause.
    pub fn readings(&self, prog: &Program, fixed: &[TokIx], without: Option<usize>) -> Readings {
        let mut clauses = self.clauses.clone();
        if let Some(k) = without {
            clauses.remove(k);
        }
        read_function(prog, &self.home, self.name, self.ty, &clauses, fixed)
    }

    /// From its signature's name to its last clause's end.
    pub fn extent(&self) -> Span {
        let name = self.home.text.toks.span(self.name);
        self.clauses.iter().fold(name, |all, c| all.join(c.span))
    }

    /// No pattern of it is a constructor or a tuple: its clauses cover whatever its types are.
    pub fn only_variables(&self) -> bool {
        self.clauses.iter().all(|c| match &c.lhs {
            ClauseLhs::Patterns { pats, .. } => !pats.iter().any(refutable),
            ClauseLhs::Alias => true,
        })
    }
}

/// One text, read.
pub struct Module {
    pub text: Rc<Text>,
    pub functions: Vec<Function>,
    /// the groups that the scope checker refused, or that are not read for a `pattern abbrev`: a name of each, where it stands, and why
    pub unscoped: Vec<(String, Span, String)>,
    /// why the scope checker (or the parser) stopped before the text's end, if it did
    pub stopped: Option<String>,
    /// `elim` expressions in declarations that are no functions with clauses: not read
    pub elims_elsewhere: usize,
}

impl Module {
    /// The second reading of every function, in order; beside each, the variables bound outside it
    /// that nothing it does can refine: its modules' parameters and, for a `where`-bound function,
    /// what its owner has of those and the variables that the owner's clause leaves undetermined.
    pub fn readings(&self, prog: &Program) -> Vec<(Readings, Vec<TokIx>)> {
        let mut inside: BTreeMap<(TokIx, u32), Vec<TokIx>> = BTreeMap::new();
        let read = |f: &Function| {
            let fixed = match f.under.and_then(|(f, body)| inside.get(&(f, body.0))) {
                Some(fixed) => fixed.clone(),
                None => f.module_parameters.clone(),
            };
            let readings = f.readings(prog, &fixed, None);
            for clause in &f.clauses {
                inside.insert((f.name, clause.body.0), fixed.clone());
            }
            for (body, variable) in &readings.free {
                inside.entry((f.name, body.0)).or_default().push(*variable);
            }
            (readings, fixed)
        };
        self.functions.iter().map(read).collect()
    }
}

/// The module that the refusal `why` names, if any: `why` begins with a dotted name in backticks. Each prefix of the name is tried as written, the longest first, then behind each of
/// `below` (`lib.A.`). The first is taken that names a module with a text, other than `from`.
fn module_on_the_path(
    why: &str,
    from: &str,
    below: &[String],
    resolve: &mut dyn Modules,
) -> Option<String> {
    let path = why.strip_prefix('`')?.split('`').next()?;
    let path = path.strip_prefix("package.").unwrap_or(path);
    // (a `use` line among declarations names a whole module, so the whole path is tried first)
    let whole = why.contains("leads to no module").then_some(path.len());
    let dots = path.rmatch_indices('.').map(|(at, _)| at);
    let ends: Vec<usize> = whole.into_iter().chain(dots).collect();
    let starts = std::iter::once("").chain(below.iter().map(String::as_str));
    starts.into_iter().find_map(|start| {
        ends.iter().find_map(|&end| {
            let written = format!("{start}{}", &path[..end]);
            let module = resolve.resolve(Some(from), &written).ok()?;
            (module != from && resolve.read(&module).is_ok()).then_some(module)
        })
    })
}

/// The texts read so far, in one table of names.
pub struct Reader {
    pub prog: Program,
    prim: std::sync::Arc<ModuleExports>,
    axiom: std::sync::Arc<ModuleExports>,
    /// the modules of the extensions `nat`, `char` and `string`
    native_nat: std::sync::Arc<ModuleExports>,
    native_char: std::sync::Arc<ModuleExports>,
    native_string: std::sync::Arc<ModuleExports>,
    exports: BTreeMap<String, Result<std::sync::Arc<ModuleExports>, String>>,
    pub modules: BTreeMap<String, Module>,
    next_file: u32,
    /// the functions of the text at hand that are not read, as [`Module::unscoped`] lists them
    passed_over: Vec<(String, Span, String)>,
}

impl Reader {
    /// A reader that has read the built-in prelude, `Prim.Axiom` and the modules of the extensions `nat`, `char` and `string`.
    pub fn new() -> Reader {
        let nothing = std::sync::Arc::new(ModuleExports {
            taken_at: Default::default(),
            block_in: 0,
            takes: Default::default(),
            module: String::new(),
            whole: true,
            file: FileId(0),
            names: Default::default(),
            modules: Default::default(),
            hidden: Default::default(),
            sealed: Default::default(),
            namespaces: Default::default(),
            beside_a_child: Vec::new(),
            syntax: Vec::new(),
            identity: String::new(),
            reach: Default::default(),
        });
        let mut r = Reader {
            prog: Program::default(),
            prim: std::sync::Arc::clone(&nothing),
            axiom: std::sync::Arc::clone(&nothing),
            native_nat: std::sync::Arc::clone(&nothing),
            native_char: std::sync::Arc::clone(&nothing),
            native_string: nothing,
            exports: BTreeMap::new(),
            modules: BTreeMap::new(),
            next_file: 1,
            passed_over: Vec::new(),
        };
        let built_in = |r: &mut Reader, name: &str, src: &str| {
            let (module, exports) = r.text(name, src.to_string(), &mut session::NoModules);
            assert!(
                module.stopped.is_none() && module.unscoped.is_empty(),
                "the built-in module {name} does not scope: {:?} {:?}",
                module.stopped,
                module.unscoped
            );
            exports.expect("a text that did not stop has exports")
        };
        // (the kernel's own builtins are the prelude's exports too, with no text in it, and so are the tactics)
        let mut prim = (*built_in(&mut r, session::PRIM_MODULE_NAME, session::PRIM_SRC)).clone();
        let builtins = ["Fiber", "IsContr", "Equiv"].map(|spelling| (spelling, GlobalKind::Def));
        let tactics = session::prim_tactics().map(|(name, t)| {
