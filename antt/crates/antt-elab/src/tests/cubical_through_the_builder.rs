// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Every cubical form of antt, built by a front end that is not antt's. It uses what is public, and the
//! tests' rig for records (`Entry::open_recording`). It reads a small language of its own and makes
//! declaration groups through the surface builder (`antt_elab::build`) and the session entry
//! (`antt_elab::session::entry`), as a host's reader does.
//!
//! The language is s-expressions. `Front::term` has one arm for each form of a term, and
//! `Front::member`, `Front::declaration` and `check_as` have those of the declarations: each is the
//! worked example of that form's builder call. The programs at the end use each arm once or more.
//! Their declarations must be ADMITTED by the kernel, but for the few that a test says must not be.
//!
//! What it shows: nothing cubical needs antt's parser. What it does not show: that the trees are
//! the ones antt's own scope checker would make of the same program (`build.rs`, beside
//! this file, holds the builder to that over the fixtures and the libraries).

use antt_elab::ast::{BinderKind, Derived, Fixity, GlobalId};
use antt_elab::build::{
    ArgPat, Argument, Bind, Blank, Builder, Case, Coe, Cof, Com, Dim, Face, Group, Hcom, LamBind,
    Let, LetBind, Level, Lhs, Module, Node, OpHead, Pat, PatHead, Tube, TuplePattern, Var,
    WhereFunction, mutual,
};
use antt_elab::cst::Assoc;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::names::{NameRef, NameTable, branded};
use antt_elab::project::{Library, Project};
use antt_elab::scope::GlobalKind;
use antt_elab::session::entry::{Built, Entry, ImportLine, ModuleRecords, Records};
use antt_elab::session::{
    BUILT_IN_AXIOMS, CheckOptions, DeclReport, MemoryModules, ModuleText, Modules, ProjectModules,
    Status,
};
use antt_elab::span::Span;
use antt_text::digest::Hashed as _;
use std::collections::BTreeMap;

/// The name that `text` spells in antt's own notation, or else the atom of those characters.
fn nm(text: &str) -> antt_elab::names::Name {
    use antt_elab::names::Name;
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
}

/// An s-expression, with its place in the text.
#[derive(Debug)]
enum Sx {
    Atom(String, Span),
    List(Vec<Sx>, Span),
}

impl Sx {
    fn at(&self) -> Span {
        match self {
            Sx::Atom(_, at) | Sx::List(_, at) => *at,
        }
    }
    fn atom(&self) -> (&str, Span) {
        match self {
            Sx::Atom(a, at) => (a, *at),
            Sx::List(..) => panic!("a name was wanted: {self:?}"),
        }
    }
    fn list(&self) -> &[Sx] {
        match self {
            Sx::List(l, _) => l,
            Sx::Atom(..) => panic!("a list was wanted: {self:?}"),
        }
    }
}

fn read(src: &str) -> Vec<Sx> {
    let mut stack: Vec<(Vec<Sx>, usize)> = vec![(Vec::new(), 0)];
    let mut chars = src.char_indices().peekable();
    while let Some((k, c)) = chars.next() {
        match c {
            '(' => stack.push((Vec::new(), k)),
            ')' => {
                let (items, from) = stack.pop().expect("a ( for this )");
                let list = Sx::List(items, Span::new(from, k + 1));
                stack.last_mut().expect("a ( for this )").0.push(list);
            }
            ';' => while chars.next_if(|&(_, c)| c != '\n').is_some() {},
            c if c.is_whitespace() => {}
            _ => {
                let mut end = k + c.len_utf8();
                while let Some((j, d)) =
                    chars.next_if(|&(_, d)| !d.is_whitespace() && !"();".contains(d))
                {
                    end = j + d.len_utf8();
                }
                stack
                    .last_mut()
                    .unwrap()
                    .0
                    .push(Sx::Atom(src[k..end].into(), Span::new(k, end)));
            }
        }
    }
    assert_eq!(stack.len(), 1, "a ( is not closed");
    stack.pop().unwrap().0
}

/// What a name of the text denotes outside the locals.
#[derive(Clone)]
enum Denotes<'t> {
    /// a definition, a data type: admitted by an earlier group, or the prelude's
    Global(GlobalId),
    /// the admitted constructors of that name
    Cons(Vec<GlobalId>),
    /// declared by the group that is being built, at this occurrence
    Sibling(NameRef<'t>),
    /// a `where`-function of the clause that is being read, declared by this `NameRef`
    Where(NameRef<'t>),
}

struct Front<'s, 't> {
    names: NameTable<'s, 't>,
    table: BTreeMap<String, Denotes<'t>>,
    locals: Vec<(String, Var<'t>)>,
    /// the level parameters of the declaration being read, in order
    levels: Vec<String>,
    /// the first binder of each spelling in the declaration being read
    first: BTreeMap<String, Var<'t>>,
}

/// How this front end finds antt modules: the files of antt's own library, `lib/src`. (A front end brings its
/// own [`Modules`]; `antt_elab::session` has three: none, a project's, in memory.) It names them as their own `use` lines
/// do, behind the library's name: `std` is the root, `lib/src/Lib.antt`, and `std.Nat.Fin` is `lib/src/Nat/Fin.antt`.
struct Lib(std::path::PathBuf);

impl Lib {
    fn file(&self, module: &str) -> Option<std::path::PathBuf> {
        let below = match module {
            "std" => "Lib",
            _ => module.strip_prefix("std.")?,
        };
        Some(self.0.join(below.replace('.', "/")).with_extension("antt"))
    }
}

impl Modules for Lib {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
        let path = (self.file(name)).ok_or_else(|| format!("`{name}` is no module of `std`"))?;
        let src = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(ModuleText {
            name: name.into(),
            path: Some(path),
            library: None,
            src: src.into(),
            plugin: None,
        })
    }
    // (a module's children the session reads off the `mod` lines of the text handed over above)
}

impl<'t> Front<'_, 't> {
    /// `x` binds at its own place. `@x` binds again the occurrence that first bound an `x`.
    fn bind(&mut self, x: &Sx) -> Var<'t> {
        let (text, at) = x.atom();
        let (text, v) = match text.strip_prefix('@') {
            Some(x) => (x, self.first[x]),
            None => {
                let v =
                    Var::named(&mut self.names, &nm(text), at).unwrap_or_else(|e| panic!("{e}"));
                self.first.entry(text.into()).or_insert(v);
                (text, v)
            }
        };
        self.locals.push((text.into(), v));
        v
    }

    /// a number, or a level parameter by its place in the declaration's list; (+ ℓ n); (max ℓ ℓ')
    fn level(&self, g: &mut Group<'t>, l: &Sx) -> Level {
        if let Sx::List(parts, at) = l {
            let a = self.level(g, &parts[1]);
            return match parts[0].atom().0 {
                "+" => g.level_plus(a, parts[2].atom().0.parse().unwrap(), *at),
                "max" => {
                    let b = self.level(g, &parts[2]);
                    g.level_max(a, b, *at)
                }
                other => panic!("no level {other}"),
            };
        }
        let l = l.atom().0;
        match self.levels.iter().position(|p| p == l) {
            Some(k) => Level::param(k as u32),
            None => Level::num(l.parse().unwrap_or_else(|_| panic!("no level {l}"))),
        }
    }

    /// One part of the tuple pattern of a λ or a `let`. x: a name   _: no name   (tup p q …): a tuple inside it
    fn tuple_pattern(&mut self, g: &mut Group<'t>, p: &Sx) -> TuplePattern<'t> {
        match p {
            Sx::Atom(a, at) if a == "_" => TuplePattern::anon(
                Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")),
            ),
            Sx::Atom(..) => TuplePattern::name(self.bind(p)),
            Sx::List(l, at) => {
                let ps = l[1..].iter().map(|q| self.tuple_pattern(g, q)).collect();
                g.tuple_tuple(ps, *at)
            }
        }
    }

    /// Enter an export set: what each spelling denotes, constructors of one spelling together.
    fn enter(&mut self, entry: &Entry<'t>, exports: &antt_elab::scope::ModuleExports) {
        for i in &exports.names {
            let con = matches!(
                entry.global(i.global).map(|g| &g.kind),
                Some(GlobalKind::Con { .. })
            );
            match (con, self.table.get_mut(&i.spelling)) {
                (true, Some(Denotes::Cons(ids))) => ids.push(i.global),
                (true, _) => drop(
                    self.table
                        .insert(i.spelling.clone(), Denotes::Cons(vec![i.global])),
                ),
                (false, _) => drop(
                    self.table
                        .insert(i.spelling.clone(), Denotes::Global(i.global)),
                ),
            }
        }
        // a module that this one passes on: its names are written behind its own, `OrdCont.bind`
        for row in &exports.modules {
            for i in &row.table.names {
                let written = format!("{}.{}", row.spelling.characters(), i.spelling);
                self.table.insert(written, Denotes::Global(i.global));
            }
        }
    }

    fn local(&self, x: &str) -> Option<Var<'t>> {
        self.locals
            .iter()
            .rev()
            .find(|(y, _)| y == x)
            .map(|(_, v)| *v)
    }

    fn dim(&self, r: &Sx) -> Dim<'t> {
        match r.atom().0 {
            "0" => Dim::ZERO,
            "1" => Dim::ONE,
            i => Dim::var(self.local(i).unwrap_or_else(|| panic!("no dimension {i}"))),
        }
    }

    /// (= r s)  (and φ ψ)  (or φ ψ)  (all i φ)  and a cofibration variable
    fn cof(&mut self, g: &mut Group<'t>, c: &Sx) -> Cof<'t> {
        let at = c.at();
        let Sx::List(l, _) = c else {
            return Cof::var(self.local(c.atom().0).expect("a cofibration variable"));
        };
        match l[0].atom().0 {
            "=" => Cof::eq(self.dim(&l[1]), self.dim(&l[2])),
            "and" => {
                let (a, b) = (self.cof(g, &l[1]), self.cof(g, &l[2]));
                g.cof_and(a, b, at)
            }
            "or" => {
                let (a, b) = (self.cof(g, &l[1]), self.cof(g, &l[2]));
                g.cof_or(a, b, at)
            }
            "all" => {
                let depth = self.locals.len();
                let i = self.bind(&l[1]);
                let body = self.cof(g, &l[2]);
                self.locals.truncate(depth);
                g.cof_forall(i, body, at)
            }
            other => panic!("no cofibration {other}"),
        }
    }

    /// (φ u) …
    fn faces(&mut self, g: &mut Group<'t>, fs: &[Sx]) -> Vec<Face<'t>> {
        let mut out = Vec::new();
        for f in fs {
            let f = f.list();
            let cof = self.cof(g, &f[0]);
            let body = self.term(g, &f[1]);
            out.push(Face {
                cof,
                at: f[0].at(),
                body,
            });
        }
        out
    }

    /// (φ j u) …
    fn tubes(&mut self, g: &mut Group<'t>, ts: &[Sx]) -> Vec<Tube<'t>> {
        let mut out = Vec::new();
        for t in ts {
            let t = t.list();
            let cof = self.cof(g, &t[0]);
            let depth = self.locals.len();
            let dim = self.bind(&t[1]);
            let body = self.term(g, &t[2]);
            self.locals.truncate(depth);
            out.push(Tube {
                cof,
                at: t[0].at(),
                dim,
                body,
            });
        }
        out
    }

    /// (x A): explicit   (imp x A): implicit   (cof φ): a [φ] that binds nothing   (dom A): A →
    fn binders(&mut self, g: &mut Group<'t>, bs: &[Sx]) -> Vec<Bind<'t>> {
        let mut out = Vec::new();
        for b in bs {
            let l = b.list();
            out.push(match l[0].atom().0 {
                "cof" => {
                    let c = self.cof(g, &l[1]);
                    let ty = g.prf(c, l[1].at());
                    Bind::Domain {
                        kind: BinderKind::Cof,
                        ty,
                        marker: l[0].at(),
                    }
                }
                "dom" => {
                    let ty = self.term(g, &l[1]);
                    Bind::Domain {
                        kind: BinderKind::Explicit,
                        ty,
                        marker: l[0].at(),
                    }
                }
                "imp" => {
                    let ty = self.term(g, &l[2]);
                    Bind::Named {
                        name: self.bind(&l[1]),
                        kind: BinderKind::Implicit,
                        ty,
                    }
                }
                _ => {
                    let ty = self.term(g, &l[1]);
                    Bind::Named {
                        name: self.bind(&l[0]),
                        kind: BinderKind::Explicit,
                        ty,
                    }
                }
            });
        }
        out
    }

    /// (where h T e nested …): the where-function `h : T ; h = e`, with where-functions of its own.
    /// Each DECLARATION takes a `NameRef` of its own: built again under another clause, `h` is minted
    /// again, at the one written place. (`where-by-one-name` breaks that rule, by way of `declared`.)
    fn where_function(
        &mut self,
        builder: &mut Builder<'t>,
        levels: &[NameRef<'t>],
        w: &Sx,
        declared: &mut BTreeMap<String, NameRef<'t>>,
    ) -> WhereFunction<'t> {
        let w = w.list();
        let nested = w[4..].iter();
        let nested = nested.map(|n| self.where_function(builder, levels, n, declared));
        let nested: Vec<WhereFunction<'t>> = nested.collect();
        let (h, at) = w[1].atom();
        let mint = self
            .names
            .name(&nm(h), at)
            .unwrap_or_else(|e| panic!("{e}"));
        let own = match w[0].atom().0 {
            "where-by-one-name" => *declared.entry(h.into()).or_insert(mint),
            _ => mint,
        };
        let mut g = builder.group(levels, &[]);
        let (bound, ty) = (self.locals.len(), self.term(&mut g, &w[2]));
        let body = self.term(&mut g, &w[3]);
        self.locals.truncate(bound);
        g.clause(Lhs::Alias, body, nested, w[3].at());
        self.table.insert(h.into(), Denotes::Where(own));
        g.where_function(own, ty)
            .unwrap_or_else(|m| panic!("{h}: {m}"))
    }

    /// a pattern: a name binds; _ binds nothing; (c p …) matches a constructor; (tup p q …) a tuple;
    /// (ih x h), in a case of an `elim`, binds a recursive field and its induction hypothesis
    fn pat(&mut self, g: &mut Group<'t>, p: &Sx) -> Pat<'t> {
        match p {
            Sx::Atom(a, at) if a == "_" => {
                Pat::anon(Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")))
            }
            Sx::Atom(..) => Pat::var(self.bind(p)),
            Sx::List(l, at) if matches!(&l[0], Sx::Atom(w, _) if w == "tup") => {
                let ps = l[1..].iter().map(|q| self.pat(g, q)).collect();
                g.pat_tuple(ps, *at)
            }
            Sx::List(l, _) if matches!(&l[0], Sx::Atom(w, _) if w == "ih") => {
                let x = self.bind(&l[1]);
                Pat::hyp(x, self.bind(&l[2]))
            }
            Sx::List(l, _) => {
                let head = self.pat_head(l[0].atom().0);
                let pats = l[1..]
                    .iter()
                    .map(|q| ArgPat::explicit(self.pat(g, q)))
                    .collect();
                // (the place is where the constructor's name stands)
                g.pat_con(head, pats, l[0].at())
            }
        }
    }

    fn pat_head(&self, c: &str) -> PatHead<'t> {
        match self.table.get(c) {
            Some(Denotes::Cons(ids)) => PatHead::Con(ids.clone()),
            Some(Denotes::Sibling(n)) => PatHead::Sibling(*n),
            _ => panic!("no constructor {c}"),
        }
    }

    fn term(&mut self, g: &mut Group<'t>, t: &Sx) -> Node {
        let at = t.at();
        let l = match t {
            Sx::Atom(a, _) => {
                return match (
                    a.as_str(),
                    self.local(a),
                    self.table.get(a.as_str()).cloned(),
                ) {
                    (_, Some(x), _) => g.local(x, at),
                    ("I", ..) => g.interval(at),
                    ("F", ..) => g.cofibrations(at),
                    ("0", ..) => g.dim(Dim::ZERO, at),
                    ("1", ..) => g.dim(Dim::ONE, at),
                    // a hole with no name, and a term left for antt to find
                    ("?", ..) => g.hole(None, None, at),
                    ("_", ..) => g.placeholder(at),
                    (_, _, Some(Denotes::Global(id))) => g.global(id, at),
                    (_, _, Some(Denotes::Cons(ids))) => g.constructor_ref(ids, at),
                    (_, _, Some(Denotes::Sibling(n))) => g.sibling(n, at),
                    (_, _, Some(Denotes::Where(n))) => g.where_ref(n, at),
                    _ => panic!("{a} is not in scope"),
                };
            }
            Sx::List(l, _) => l,
        };
        let depth = self.locals.len();
        let head = match &l[0] {
            Sx::Atom(a, _) if self.local(a).is_none() => a.as_str(),
            _ => "",
        };
        let node = match head {
            "Type" => {
                let level = self.level(g, &l[1]);
                g.universe(level, at)
            }
            // (num 104): a number, read by the type expected. (A bare 0 or 1 is `Group::dim`'s.)
            "num" => g.numeral(l[1].atom().0, at),
            // (? x): a hole named x. (! e): a hole with contents, which antt tries and reports on
            "?" => {
                let (x, x_at) = l[1].atom();
                let x = self
                    .names
                    .name(&nm(x), x_at)
                    .unwrap_or_else(|e| panic!("{e}"));
                g.hole(Some(x), None, at)
            }
            "!" => {
                let contents = self.term(g, &l[1]);
                g.hole(None, Some(contents), at)
            }
            // (-> binder … B)
            "->" => {
                let binds = self.binders(g, &l[1..l.len() - 1]);
                let cod = self.term(g, &l[l.len() - 1]);
                g.pi(binds, cod, at)
            }
            // (fn x … body): one λ for terms, dimensions and cofibrations
            "fn" => {
                let binds = l[1..l.len() - 1]
                    .iter()
                    .map(|x| match x {
                        // (tup x y …): the components of a tuple   (: x A): λ (x : A)
                        Sx::List(t, _) if t[0].atom().0 == "tup" => LamBind::Tuple(
                            t[1..].iter().map(|p| self.tuple_pattern(g, p)).collect(),
                        ),
                        Sx::List(t, _) if t[0].atom().0 == ":" => {
                            let ty = self.term(g, &t[2]);
                            let name = self.bind(&t[1]);
                            LamBind::Typed { name, ty }
                        }
                        // (imp x): the implicit argument named x, bound as x
                        Sx::List(imp, _) => {
                            assert_eq!(imp[0].atom().0, "imp");
                            let name = self.bind(&imp[1]);
                            let field = name.name().expect("a written name");
                            LamBind::Implicit { field, name }
                        }
                        Sx::Atom(a, at) if a == "_" => LamBind::Anon(
                            Blank::at(&mut self.names, *at).unwrap_or_else(|e| panic!("{e}")),
                        ),
                        Sx::Atom(..) => LamBind::Name(self.bind(x)),
                    })
                    .collect();
                let body = self.term(g, &l[l.len() - 1]);
                g.lam(binds, body, at)
            }
            // (let x e b)   (let x T e b)   and (tup x y …) for x
            "let" => {
                let ty = (l.len() == 5).then(|| self.term(g, &l[2]));
                let value = self.term(g, &l[l.len() - 2]);
                let pat = match &l[1] {
                    Sx::List(t, _) => {
                        LetBind::Tuple(t[1..].iter().map(|p| self.tuple_pattern(g, p)).collect())
                    }
                    x => LetBind::Name(self.bind(x)),
                };
                let body = self.term(g, &l[l.len() - 1]);
                let parts = Let {
                    pat,
                    ty,
                    value,
                    body,
                };
                g.let_(parts, at)
            }
            // (derived D no_confusion): a definition that antt derives for the data type D, `D.no_confusion`
            "derived" => {
                let Some(Denotes::Global(sort)) = self.table.get(l[1].atom().0).cloned() else {
                    panic!("no {:?}", l[1]);
                };
                assert_eq!(l[2].atom().0, "no_confusion");
                g.derived(sort, Derived::NoConfusionFn, at)
            }
            // (op _+_ a b): an operator applied, once the front end has settled precedence; _+_ stands where its one name part does
            "op" => {
                let (f, f_at) = l[1].atom();
                let head = match (self.local(f), self.table.get(f).cloned()) {
                    (Some(x), _) => OpHead::Local(x),
                    (_, Some(Denotes::Global(id))) => OpHead::Global(id),
                    (_, Some(Denotes::Cons(ids))) => OpHead::Con(ids),
                    (_, Some(Denotes::Sibling(n))) => OpHead::Sibling(n),
                    (_, Some(Denotes::Where(n))) => OpHead::Where(n),
                    _ => panic!("{f} is not in scope"),
                };
                let args = l[2..].iter().map(|a| Some(self.term(g, a))).collect();
                g.op_app(head, vec![f_at], args, at)
            }
            // (ext (i j) A (φ u) …): the extension type; paths, lines and squares are these
            "ext" => {
                let dims = l[1].list().iter().map(|i| self.bind(i)).collect();
                let ty = self.term(g, &l[2]);
                let faces = self.faces(g, &l[3..]);
                g.ext(dims, ty, faces, at)
            }
            // (sub A (φ u) …)   (in_s e)   (out_s e)
            "sub" => {
                let ty = self.term(g, &l[1]);
                let faces = self.faces(g, &l[2..]);
                g.sub(ty, faces, at)
            }
            "in_s" => {
                let e = self.term(g, &l[1]);
                g.in_s(e, at)
            }
            "out_s" => {
                let e = self.term(g, &l[1]);
                g.out_s(e, at)
            }
            // (sys (φ u) …): a partial element
            "sys" => {
                let faces = self.faces(g, &l[1..]);
                g.sys(faces, at)
            }
            // (prf φ): [φ] as a type    (the-cof φ): a cofibration where a term stands
            "prf" => {
                let c = self.cof(g, &l[1]);
                g.prf(c, at)
            }
            "the-cof" => {
                let c = self.cof(g, &l[1]);
                g.cof(c, at)
            }
            // (coe r s i A a)
            "coe" => {
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let body = self.term(g, &l[5]);
                let dim = self.bind(&l[3]);
                let line = self.term(g, &l[4]);
                g.coe(
                    Coe {
                        from,
                        to,
                        dim,
                        line,
                        body,
                    },
                    at,
                )
            }
            // (hcom r s cap (φ j u) …)
            "hcom" => {
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let cap = self.term(g, &l[3]);
                let tubes = self.tubes(g, &l[4..]);
                g.hcom(
                    Hcom {
                        from,
                        to,
                        cap,
                        tubes,
                    },
                    at,
                )
            }
            // (com r s i A cap (φ j u) …)
            "com" => {
                let (from, to) = (self.term(g, &l[1]), self.term(g, &l[2]));
                let cap = self.term(g, &l[5]);
                let tubes = self.tubes(g, &l[6..]);
                let dim = self.bind(&l[3]);
                let line = self.term(g, &l[4]);
                g.com(
                    Com {
                        from,
                        to,
                        dim,
                        line,
                        cap,
                        tubes,
                    },
                    at,
                )
            }
            // (V r A B e)   (vin r a b)   (vproj r v e)
            "V" => {
                let p = [1, 2, 3, 4].map(|k| self.term(g, &l[k]));
                g.v(p, at)
            }
            "vin" => {
                let p = [1, 2, 3].map(|k| self.term(g, &l[k]));
                g.vin(p, at)
            }
            "vproj" => {
                let p = [1, 2, 3].map(|k| self.term(g, &l[k]));
                g.vproj(p, at)
            }
            // (times binder … ): a × chain    (tuple a b …)    (proj k e)
            "times" => {
                let binds = self.binders(g, &l[1..]);
                g.times(binds, at)
            }
            "tuple" => {
                let es = l[1..].iter().map(|e| self.term(g, e)).collect();
                g.tuple(es, at)
            }
            "proj" => {
                let e = self.term(g, &l[2]);
                g.proj_n(e, l[1].atom().0.parse().unwrap(), at)
            }
            // (field f e): e .f, a field of a declared record, named by the f written here
            "field" => {
                let (f, f_at) = l[1].atom();
                let field = self
                    .names
                    .name(&nm(f), f_at)
                    .unwrap_or_else(|e| panic!("{e}"));
                let e = self.term(g, &l[2]);
                g.proj(e, field, at)
            }
            // (as-global c)   (op-global c a …): a front end's MISTAKE, a constructor named the way a
            // definition is, as a head and as an operator's head
            "as-global" | "op-global" => {
                let Some(Denotes::Cons(ids)) = self.table.get(l[1].atom().0).cloned() else {
                    panic!("no constructor")
                };
                match head {
                    "as-global" => g.global(ids[0], at),
                    _ => {
                        let args = l[2..].iter().map(|a| Some(self.term(g, a))).collect();
                        g.op_app(OpHead::Global(ids[0]), vec![l[1].at()], args, at)
                    }
                }
            }
            // (tactic x k e …): a call of `x` by the shape numbered k, whatever `x` is and however many arguments follow
            "tactic" => {
                let Some(Denotes::Global(x)) = self.table.get(l[1].atom().0).cloned() else {
                    panic!("no such name")
                };
                let shape = l[2].atom().0.parse().expect("a number");
                let args = l[3..].iter().map(|a| self.term(g, a)).collect();
                g.tactic(x, shape, l[1].at(), args, at)
            }
            // (record (f e) …): a literal of a declared record, each field by its name
            "record" => {
                let mut fields = Vec::new();
                for f in &l[1..] {
                    let f = f.list();
                    let (x, x_at) = f[0].atom();
                    let field = self
                        .names
                        .name(&nm(x), x_at)
                        .unwrap_or_else(|e| panic!("{e}"));
                    fields.push((field, self.term(g, &f[1])));
                }
                g.record_lit(fields, at)
            }
            // (rw e t)   (rw-back e t): rewrite the goal along a path, left to right and right to left
            "rw" | "rw-back" => {
                let args = vec![self.term(g, &l[1]), self.term(g, &l[2])];
                // (the tactic is the prelude's, found by its name like any other; of `rw`'s two shapes the second is `rw L t`)
                let (name, shape) = if head == "rw" {
                    ("rw", 1)
                } else {
                    ("rw⁻¹", 0)
                };
                let Some(Denotes::Global(tactic)) = self.table.get(name).cloned() else {
                    panic!("the prelude exports {name}")
                };
                g.tactic(tactic, shape, l[0].at(), args, at)
            }
            // (elim e (c x … body) …): a path constructor's case binds its dimensions like fields
            // (elim-with M e case …): with its motive   (cases case …): a function, with no scrutinee
            "elim" | "elim-with" | "cases" => {
                let motives = match head {
                    "elim-with" => vec![self.term(g, &l[1])],
                    _ => Vec::new(),
                };
                let first = match head {
                    "elim-with" => 3,
                    "elim" => 2,
                    _ => 1,
                };
                let scrut = (head != "cases").then(|| self.term(g, &l[first - 1]));
                let mut cases = Vec::new();
                for c in &l[first..] {
                    let c = c.list();
                    let inner = self.locals.len();
                    let con = self.pat_head(c[0].atom().0);
                    let pats = (c[1..c.len() - 1].iter())
                        .map(|p| ArgPat::explicit(self.pat(g, p)))
                        .collect();
                    let body = self.term(g, &c[c.len() - 1]);
                    self.locals.truncate(inner);
                    cases.push(Case {
                        con,
                        at: c[0].at(),
                        pats,
                        body,
                    });
                }
                g.elim(scrut, motives, cases, at)
            }
            // (f a b …): one application for functions and paths
            _ => {
                let mut f = self.term(g, &l[0]);
                for a in &l[1..] {
                    let arg = match a {
                        // (levels ℓ …): the level arguments
                        Sx::List(n, _) if matches!(&n[0], Sx::Atom(w, _) if w == "levels") => {
                            Argument::Levels(n[1..].iter().map(|l| self.level(g, l)).collect())
                        }
                        // (named x e): an implicit argument, by its name
                        Sx::List(n, _) if matches!(&n[0], Sx::Atom(w, _) if w == "named") => {
                            let (x, x_at) = n[1].atom();
                            let field = self
                                .names
                                .name(&nm(x), x_at)
                                .unwrap_or_else(|e| panic!("{e}"));
                            Argument::Named(field, self.term(g, &n[2]))
                        }
                        _ => Argument::Explicit(self.term(g, a)),
                    };
                    f = g.app(f, arg, Span::new(at.start as usize, a.at().end as usize));
                }
                f
            }
        };
        self.locals.truncate(depth);
        node
    }
}

/// What stands around a declaration: the level names and the blocks of the section that it is in, and how many
/// locals the section's parameters are.
struct Around<'m, 't> {
    levels: &'m [NameRef<'t>],
    blocks: Vec<&'m Module<'t>>,
    locals: usize,
}

impl<'t> Front<'_, 't> {
    /// The name that a declaration goes by, and its place: f, or (f ℓ …) with its level parameters. Under
    /// (private …), (infixl n …) and (unfolding (g …) …) it is the inner declaration's, and of a (mutual …) the
    /// first member's.
    fn declared_name<'d>(&self, d: &'d [Sx]) -> (&'d str, Span) {
        match d[0].atom().0 {
            "private" | "mutual" => self.declared_name(d[1].list()),
            "infixl" | "unfolding" => self.declared_name(d[2].list()),
            _ => match &d[1] {
                Sx::List(l, _) => l[0].atom(),
                a => a.atom(),
            },
        }
    }

    /// The declaration's name is minted, and from here on denotes a member of the group being built.
    fn declare(&mut self, d: &[Sx]) -> NameRef<'t> {
        let (name, at) = self.declared_name(d);
        let own = self
            .names
            .name(&nm(name), at)
            .unwrap_or_else(|e| panic!("{e}"));
        self.table.insert(name.into(), Denotes::Sibling(own));
        own
    }

    /// One group. (mutual declaration …): every member's name is declared before any member is built.
    fn declaration(
        &mut self,
        builder: &mut Builder<'t>,
        around: &Around<'_, 't>,
        d: &[Sx],
        cons: &mut Vec<String>,
    ) -> Built<'t> {
        if d[0].atom().0 != "mutual" {
            let own = self.declare(d);
            return self.member(builder, around, d, own, cons);
        }
        let owns: Vec<NameRef<'t>> = d[1..].iter().map(|m| self.declare(m.list())).collect();
        let members = (d[1..].iter().zip(owns))
            .map(|(m, own)| self.member(builder, around, m.list(), own, cons))
            .collect();
        mutual(around.levels, members, false)
            .unwrap_or_else(|m| panic!("a misuse of the builder: {m}"))
    }

    /// One declaration, whose name `own` is declared already: a group of its own, or a member of a `mutual`
    /// block. The names of a data type's constructors are added to `cons`.
    fn member(
        &mut self,
        builder: &mut Builder<'t>,
        around: &Around<'_, 't>,
        d: &[Sx],
        own: NameRef<'t>,
        cons: &mut Vec<String>,
    ) -> Built<'t> {
        // (private declaration)   (infixl n declaration)
        // (unfolding (g …) declaration): its body computes with the definitions g …. The lists in the programs below name
        // all that a body computes with, abbreviations too: a name that unfolds everywhere already is idle on such a list,
        // so a list holds whichever of its names a library makes abstract. (An abstract one must be `unfoldable` there.)
        let (private, fixity, unfolded, d) = match d[0].atom().0 {
            "private" => (true, None, &[][..], d[1].list()),
            "infixl" => {
                let level = d[1].atom().0.parse().unwrap();
                let assoc = Assoc::Left;
                (false, Some(Fixity { assoc, level }), &[][..], d[2].list())
            }
            "unfolding" => (false, None, d[1].list(), d[2].list()),
            _ => (false, None, &[][..], d),
        };
        let (name, name_at) = self.declared_name(d);
        // the section's level names, then its own
        let mut level_names: Vec<NameRef<'t>> = around.levels.to_vec();
        if let Sx::List(l, _) = &d[1] {
            for p in &l[1..] {
                let p = self.names.name(&nm(p.atom().0), p.at());
                level_names.push(p.unwrap_or_else(|e| panic!("{e}")));
            }
        }
        self.levels = level_names
            .iter()
            .map(|n| self.names.text(*n).to_string())
            .collect();
        let mut g = builder.group(&level_names, &around.blocks);
        if private {
            g.set_private();
        }
        if let Some(f) = fixity {
            g.fixity(own, f);
        }
        for name in unfolded {
            let (name, at) = name.atom();
            let Some(Denotes::Global(id)) = self.table.get(name) else {
                panic!("no definition {name}");
            };
            g.unfold(*id, at);
        }
        self.first.clear();
        let built = match d[0].atom().0 {
            // (def f T e)
            "def" => {
                let ty = self.term(&mut g, &d[2]);
                let body = self.term(&mut g, &d[3]);
                g.clause(Lhs::Alias, body, Vec::new(), d[3].at());
                g.function(own, ty)
            }
            // (fun f T ((p …) e) …): by clauses
            "fun" => {
                let ty = self.term(&mut g, &d[2]);
                for c in &d[3..] {
                    let cl = c.list();
                    let pats = (cl[0].list().iter())
                        .map(|p| ArgPat::explicit(self.pat(&mut g, p)))
                        .collect();
                    let body = self.term(&mut g, &cl[1]);
                    self.locals.truncate(around.locals);
                    g.clause(
                        Lhs::Patterns {
                            pats,
                            head_parts: vec![name_at],
                        },
                        body,
                        Vec::new(),
                        c.at(),
                    );
                }
                g.function(own, ty)
            }
            // (fn f (binder …) T ((p …) e) …): ONE parameter list, which is the signature's telescope. A clause
            // writes patterns for its LAST parameters only, and binds the others again from the same `Var`s.
            // (fn f (binder …) T (where h T' e' …) ((p …) e) …): one written where-function, built under each clause
            "fn" => {
                let binds = self.binders(&mut g, d[2].list());
                let named = |b: &Bind<'t>| match b {
                    Bind::Named { name, kind, .. } => Some((*name, *kind)),
                    _ => None,
                };
                let params: Vec<(Var<'t>, BinderKind)> = binds.iter().filter_map(named).collect();
                let cod = self.term(&mut g, &d[3]);
                let whole = Span::new(d[2].at().start as usize, d[3].at().end as usize);
                let ty = g.pi(binds, cod, whole);
                let helper = matches!(d[4].list()[0], Sx::Atom(..)).then_some(&d[4]);
                let mut declared = BTreeMap::from([(name.to_string(), own)]);
                for c in &d[4 + usize::from(helper.is_some())..] {
                    let cl = c.list();
                    let keep = params.len() - cl[0].list().len();
                    self.locals.truncate(around.locals + keep);
                    let by_name = params[..keep].iter().map(|(v, kind)| match kind {
                        BinderKind::Implicit => {
                            ArgPat::named(v.name().expect("a written name"), Pat::var(*v))
                        }
                        _ => ArgPat::explicit(Pat::var(*v)),
                    });
                    let mut pats: Vec<ArgPat<'t>> = by_name.collect();
                    for p in cl[0].list() {
                        pats.push(ArgPat::explicit(self.pat(&mut g, p)));
                    }
                    let wheres = helper
                        .map(|w| self.where_function(builder, &level_names, w, &mut declared));
                    let body = self.term(&mut g, &cl[1]);
                    let head_parts = vec![name_at];
                    let lhs = Lhs::Patterns { pats, head_parts };
                    g.clause(lhs, body, wheres.into_iter().collect(), c.at());
                }
                self.locals.truncate(around.locals);
                g.function(own, ty)
            }
            // (data D (binder …) T (c T) …): a path constructor's type ends in an (ext (i …) D face …): its
            // dimensions, its target and its boundary. (A Π over I into a (sub D …) is rejected.)
            "data" => {
                let params = self.binders(&mut g, d[2].list());
                let ty = self.term(&mut g, &d[3]);
                for c in &d[4..] {
                    let c = c.list();
                    let (cn, c_at) = c[0].atom();
                    let n = self
                        .names
                        .name(&nm(cn), c_at)
                        .unwrap_or_else(|e| panic!("{e}"));
                    let cty = self.term(&mut g, &c[1]);
                    g.constructor_decl(&[n], cty);
                    self.table.insert(cn.into(), Denotes::Sibling(n));
                    cons.push(cn.into());
                }
                self.locals.truncate(around.locals);
                g.data(own, params, ty)
            }
            // (record R (binder …) T (f T) …): each field is in scope in the types of the fields after it
            "record" => {
                let params = self.binders(&mut g, d[2].list());
                let ty = self.term(&mut g, &d[3]);
                for f in &d[4..] {
                    let f = f.list();
                    let fty = self.term(&mut g, &f[1]);
                    g.field_decl(self.bind(&f[0]), fty, None);
                }
                self.locals.truncate(around.locals);
                g.record(own, params, ty)
            }
            // (open x R e): the record value e, an R, is opened, and its field x brought
            "open" => {
                let Some(Denotes::Global(record)) = self.table.get(d[2].atom().0).cloned() else {
                    panic!("no {:?}", d[2]);
                };
                let value = self.term(&mut g, &d[3]);
                g.open_record(record, value, &[own.into()])
            }
            other => panic!("no declaration {other}"),
        };
        built.unwrap_or_else(|m| panic!("{name}: a misuse of the builder: {m}"))
    }
}

/// Read `src`, build and submit each declaration, and say how each fared: (name, status, errors).
fn check(src: &str) -> Vec<(String, Status, String)> {
    check_then(src, |_| ()).0
}

/// [`check_under`], and the definitions that the kernel then holds by their type alone.
fn check_with_holes(src: &str, allowed: bool) -> Under<Vec<String>> {
    check_under(src, allowed, |g| {
        let assumed = antt_elab::session::trust_but_for_idle_axioms(g).assumed;
        assumed.iter().map(|n| n.to_string()).collect()
    })
}

/// One item as the kernel holds it.
struct Held {
    /// whether the kernel checked it, or took it by its type alone or on trust
    admission: antt_terms::trust::Admission,
    /// The item's content hashes (SHA-256). A definition has two: of its type with the number of its level
    /// parameters, and of its body. A data type or a record has one, of its whole signature.
    digests: Vec<String>,
    /// a definition's type and body as the plain printer writes them
    text: Vec<String>,
}

/// Every item of a finished module's kernel session, the prelude's and the imports' too, by its
/// kernel name (a `mutual` block of data types is one item, under its first type's name).
fn held(g: &antt_terms::Globals) -> BTreeMap<String, Held> {
    let print = antt_text::print::Printer::of(g, antt_terms::StackBudget::UNLIMITED);
    let defs = g.defs().iter().flatten().map(|d| {
        let held = Held {
            admission: d.admission,
            digests: [g.lookup(&d.name).expect("held")]
                .into_iter()
                .flat_map(|id| [g.iface_hash(id), g.body_hash(id)])
                .map(|h| h.expect("held").to_hex())
                .collect(),
            text: ([d.ty].into_iter().chain(d.body.term()))
                .map(|t| print.term(&[], t))
                .collect(),
        };
        (d.name.to_string(), held)
    });
    let signature = |name: &str, admission, hash: antt_text::hash::Digest| {
        let held = Held {
            admission,
            digests: vec![hash.to_hex()],
            text: Vec::new(),
        };
        (name.to_string(), held)
    };
    let datas = (g.datas().iter().flatten()).map(|d| {
        signature(
            &d.sorts[0].name,
            d.admission,
            g.data_hash(d.id).expect("held"),
        )
    });
    let records = (g.records().iter().flatten())
        .map(|r| signature(&r.name, r.admission, g.record_hash(r.id).expect("held")));
    defs.chain(datas).chain(records).collect()
}

/// [`check`], and what `then` makes of the kernel session when the module is finished.
fn check_then<T: Send + 'static>(
    src: &str,
    then: fn(&antt_terms::Globals) -> T,
) -> (Vec<(String, Status, String)>, T) {
    let under = check_under(src, false, then);
    (under.fared, under.made)
}

/// What [`check_under`] gives back.
struct Under<T> {
    /// as [`check`] has it
    fared: Vec<(String, Status, String)>,
    /// each declaration's report as `Entry::submit` gave it
    at_once: Vec<DeclReport>,
    /// and as `Entry::finish` did
    at_the_end: Vec<DeclReport>,
    /// what `then` made of the kernel session
    made: T,
    /// the declarations whose groups were installed from a record and not elaborated
    installed: Vec<String>,
    /// each module's records, of an entry that records
    records: Vec<ModuleRecords>,
    /// what the text exports
    exports: Exports,
}

/// Each exported spelling with its fixity, by spelling. What is private is not among them.
type Exports = Vec<(String, Option<Fixity>)>;

fn exported(exports: &antt_elab::scope::ModuleExports) -> Exports {
    let open = exports.names.iter().filter(|i| i.public);
    let mut names: Vec<_> = open.map(|i| (i.spelling.clone(), i.fixity)).collect();
    names.sort_by(|a, b| a.0.cmp(&b.0));
    names
}

/// The name that a text's module goes by, and how the modules that it imports are found.
#[derive(Clone, Copy)]
struct Home {
    module: &'static str,
    modules: fn() -> Box<dyn Modules>,
}

/// antt's folder.
fn antt() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// antt's own library, found by this front end's own resolver. `Cubical` is no file of it.
const LIB: Home = Home {
    module: "Cubical",
    modules: || Box::new(Lib(antt().join("lib/src"))),
};

/// [`check_then`] with or without `CheckOptions::allow_holes`, and with the reports whole as well.
fn check_under<T: Send + 'static>(
    src: &str,
    allow_holes: bool,
    then: fn(&antt_terms::Globals) -> T,
) -> Under<T> {
    check_at(LIB, src, allow_holes, then)
}

/// [`check_under`] for a module of the name, and with the resolver, that `home` says.
fn check_at<T: Send + 'static>(
    home: Home,
    src: &str,
    allow_holes: bool,
    then: fn(&antt_terms::Globals) -> T,
) -> Under<T> {
    check_as(home, src, allow_holes, None, then)
}

/// [`check_at`]. With `earlier` the entry records: it is handed those packs ([`ModuleRecords::bytes`]), installs what it
/// can of them, unchecked, and gives its own packs back.
fn check_as<T: Send + 'static>(
    home: Home,
    src: &str,
    allow_holes: bool,
    earlier: Option<Vec<Vec<u8>>>,
    then: fn(&antt_terms::Globals) -> T,
) -> Under<T> {
    let src = src.to_string();
    antt_terms::with_large_stack(move |stack| {
        let opts = CheckOptions {
            allow_holes,
            ..CheckOptions::on(stack)
        };
        let text = read(&src);
        // (import M): the import lines go to Entry::open, with their places in this text
        let is_import = |d: &&Sx| d.list()[0].atom().0 == "import";
        let lines: Vec<ImportLine> = (text.iter().filter(is_import))
            .map(|d| ImportLine {
                module: d.list()[1].atom().0.into(),
                at: d.at(),
            })
            .collect();
        let mut modules = (home.modules)();
        branded(|brand| {
            let opened = match &earlier {
                None => Entry::open(home.module, &lines, &mut *modules, opts),
                Some(packs) => {
                    let records = Records {
                        earlier: &packs.iter().map(Vec::as_slice).collect::<Vec<_>>(),
                    };
                    Entry::open_recording(home.module, &lines, &mut *modules, opts, records)
                }
            };
            let mut entry = opened.expect("the entry opens");
            let mut builder = entry.builder();
            let mut front = Front {
                names: NameTable::new(&src, brand),
                table: BTreeMap::new(),
                locals: Vec::new(),
                levels: Vec::new(),
                first: BTreeMap::new(),
            };
            // the prelude's names and each import's, as any front end gets them
            let prelude = entry.prelude().clone();
            front.enter(&entry, &prelude);
            for line in &lines {
                let found = entry.import(&line.module).expect("a line names it").clone();
                front.enter(
                    &entry,
                    &found.unwrap_or_else(|why| panic!("{}: {why}", line.module)),
                );
            }
            let (mut out, mut whole, mut installed) = (Vec::new(), Vec::new(), Vec::new());
            for whole_d in text.iter().filter(|d| !is_import(d)) {
                let d = whole_d.list();
                // (module M): the declarations from here on are module M's
                if d[0].atom().0 == "module" {
                    let next = entry.next_module(d[1].atom().0);
                    next.unwrap_or_else(|why| panic!("{why}"));
                    continue;
                }
                let mut cons: Vec<String> = Vec::new();
                // (section (ℓ …) (binder …) declaration …): `mod _ {ℓ …} (binder …) where`. The header is a group of its
                // own, closed once; each declaration of the body is given the block, and the block's level names before its own
                let section = (d[0].atom().0 == "section").then(|| {
                    let levels: Vec<_> = (d[1].list().iter())
                        .map(|p| {
                            front
                                .names
                                .name(&nm(p.atom().0), p.at())
                                .unwrap_or_else(|e| panic!("{e}"))
                        })
                        .collect();
                    front.levels = levels
                        .iter()
                        .map(|n| front.names.text(*n).to_string())
                        .collect();
                    let mut header = builder.module_group(&levels);
                    let params = front.binders(&mut header, d[2].list());
                    let block = header.module_header(params, d[2].at());
                    (
                        levels,
                        block.unwrap_or_else(|m| panic!("a misuse of the builder: {m}")),
                    )
                });
                let around = Around {
                    levels: section.as_ref().map_or(&[], |(levels, _)| levels),
                    blocks: section.iter().map(|(_, block)| block).collect(),
                    locals: front.locals.len(),
                };
                let body = match &section {
                    Some(_) => &d[3..],
                    None => std::slice::from_ref(whole_d),
                };
                for d in body {
                    let d = d.list();
                    let name = front.declared_name(d).0.to_string();
                    let built = front.declaration(&mut builder, &around, d, &mut cons);
                    let done = entry.submit(&front.names, &built);
                    let refused = (done.refused.iter())
                        .map(|e| format!("the session refused the group: {e:?}"));
                    // what the group declared, for the groups after it
                    for (n, id) in &done.minted {
                        let text = front.names.text(*n).to_string();
                        let denotes = match cons.contains(&text) {
                            true => Denotes::Cons(vec![*id]),
                            false => Denotes::Global(*id),
                        };
                        front.table.insert(text, denotes);
                    }
                    assert!(
                        !done.reports.is_empty() || d[0].atom().0 == "open",
                        "{name}: every group here but an accepted `open` declares something, and is reported"
                    );
                    for r in done.reports {
                        if done.installed {
                            installed.push(r.name.clone());
                        }
                        // (the whole error, for its kind and marks, and then its words in one piece)
                        let errors = (r.errors.iter()).map(|e| format!("{e:?}\n{}", e.words()));
                        let errors: Vec<String> = errors.chain(refused.clone()).collect();
                        out.push((r.name.clone(), r.status, errors.join("\n")));
                        whole.push(r);
                    }
                }
                front.locals.clear();
            }
            let finished = entry.finish(&front.names);
            Under {
                fared: out,
                at_once: whole,
                made: then(&finished.globals),
                at_the_end: finished.report.decls,
                installed,
                records: finished.records,
                exports: exported(&finished.exports),
            }
        })
    })
}

fn admitted(src: &str) {
    let reports = check(src);
    assert!(!reports.is_empty());
    for (name, status, errors) in reports {
        assert_eq!(status, Status::Admitted, "{name}: {errors}");
    }
    from_records_as_fresh(LIB, src);
}

/// Asserts that `src`, which a plain entry admits whole, fares the same in an entry that records. One more run is
/// handed that run's packs. It must install every declaration, give the same packs back and leave items of the same digests.
fn from_records_as_fresh(home: Home, src: &str) {
    let digests = |held: &BTreeMap<String, Held>| -> Vec<(String, Vec<String>)> {
        let item = |(name, held): (&String, &Held)| (name.clone(), held.digests.clone());
        held.iter().map(item).collect()
    };
    let run = |earlier: &[ModuleRecords]| {
        let packs = earlier.iter().map(|m| m.bytes.clone().expect("a pack"));
        check_as(home, src, true, Some(packs.collect()), held)
    };
    let plain = check_at(home, src, false, held);
    let first = run(&[]);
    assert_eq!(first.fared, plain.fared);
    assert_eq!(moved(&first.made, &plain.made), [""; 0]);
    assert_eq!(first.installed, [""; 0]);
    let declared: Vec<&String> = first.fared.iter().map(|(name, ..)| name).collect();
    let second = run(&first.records);
    // (the kernel holds the text's own items on trust, where in the first run it checked them)
    let own = format!("{}.", home.module);
    let on_trust: Vec<&String> = (first.made.keys())
        .filter(|name| name.starts_with(&own))
        .collect();
    assert_eq!(
        moved(&second.made, &first.made).iter().collect::<Vec<_>>(),
        on_trust
    );
    assert_eq!(second.installed.iter().collect::<Vec<_>>(), declared);
    assert_eq!(second.fared, first.fared);
    assert!(digests(&second.made) == digests(&first.made));
    assert_eq!(second.records.len(), first.records.len());
    for (a, b) in second.records.iter().zip(&first.records) {
        // (an accepted `open` has no report: the counts tell of it)
        assert_eq!(
            (&a.module, a.dropped, a.made, a.installed),
            (&b.module, 0, 0, b.made)
        );
        assert!(a.bytes == b.bytes, "{}", a.module);
    }
}

const BASE: &str = "
(data Bool () (Type 0) (true Bool) (false Bool))
(data Nat () (Type 0) (zero Nat) (suc (-> (dom Nat) Nat)))
(def Path (-> (A (Type 0)) (a A) (b A) (Type 0))
  (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
(def refl (-> (A (Type 0)) (a A) (Path A a a)) (fn A a i a))
(def Path1 (-> (A (Type 1)) (a A) (b A) (Type 1))
  (fn A a b (ext (i) A ((= i 0) a) ((= i 1) b))))
";

#[test]
fn the_interval_dimensions_and_extension_types() {
    admitted(&format!(
        "{BASE}
; a line with no boundary, a path, its ends by application, a square with a partial boundary
(def line (-> (A (Type 0)) (a A) (ext (i) A)) (fn A a i a))
(def at_zero (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) A) (fn A a b p (p 0)))
(def ends (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A (p 0) (p 1))) (fn A a b p i (p i)))
(def square (-> (A (Type 0)) (a A) (ext (i j) A ((= i 0) a) ((= j 1) a))) (fn A a i j a))
(def funext
  (-> (A (Type 0)) (B (Type 0)) (f (-> (dom A) B)) (h (-> (dom A) B))
      (e (-> (x A) (Path B (f x) (h x))))
      (Path (-> (dom A) B) f h))
  (fn A B f h e i x (e x i)))
; a function that takes a dimension
(def along (-> (A (Type 0)) (a A) (i I) A) (fn A a i a))
; not cubical, but arms of this front end: products, implicit arguments found and given by name
(def pair (times (dom Bool) (dom Nat)) (tuple true zero))
(def second Nat (proj 1 pair))
(def Sig (Type 1) (times (A (Type 0)) (dom A)))
(def sig Sig (tuple Bool true))
(def idi (-> (imp A (Type 0)) (a A) A) (fn a a))
(def found Bool (idi true))
(def given Bool (idi (named A Bool) true))
"
    ));
}

#[test]
fn cofibrations_partial_elements_and_subtypes() {
    admitted(&format!(
        "{BASE}
; [φ] → A: a partial element, by a system. A proof of φ is never written: no λ binds one, no argument gives one
(def partial (-> (i I) (cof (or (= i 0) (= i 1))) Bool) (fn i (sys ((= i 0) true) ((= i 1) false))))
; 𝔽 as a binder's type, a cofibration variable in a [φ]
(def constant (-> (p F) (cof p) Bool) (fn p true))
; each cofibration former, where a term stands: an argument for a (p : 𝔽)
(def face (-> (i I) (j I) (cof (or (and (= i 0) (= j 1)) (= i 1))) Bool)
  (fn i j (constant (the-cof (or (and (= i 0) (= j 1)) (= i 1))))))
(def every (-> (j I) (cof (all i (or (= i 0) (or (= i 1) (= j 0))))) Bool)
  (fn j (constant (the-cof (all i (or (= i 0) (or (= i 1) (= j 0))))))))
(def variable (-> (p F) (cof p) Bool) (fn p (constant (the-cof p))))
; ∀ computes: the formula above holds just where j = 0
(def every-computes (-> (j I) (cof (= j 0)) Bool)
  (fn j (constant (the-cof (all i (or (= i 0) (or (= i 1) (= j 0))))))))
; [φ] standing as a type in an unnamed domain
(def proof-domain (-> (i I) (dom (prf (= i 0))) Bool) (fn i true))
; A [φ ↦ u]: the elaborator puts in_s and out_s in where a subtype meets its base
(def inside (-> (i I) (sub Bool ((= i 0) true))) (fn i true))
(def outside (-> (i I) (s (sub Bool ((= i 0) true))) Bool) (fn i s s))
"
    ));
    // WRITTEN, they are rejected, in antt's own text as through the builder: the formers are there,
    // the elaborator's rule is not. (When the rule is written, move these two among the admitted
    // programs above.)
    for written in [
        "(def inside (-> (i I) (sub Bool ((= i 0) true))) (fn i (in_s true)))",
        "(def outside (-> (i I) (s (sub Bool ((= i 0) true))) Bool) (fn i s (out_s s)))",
    ] {
        let reports = check(&format!("{BASE}{written}"));
        let (name, status, errors) = reports.last().unwrap();
        assert_eq!(*status, Status::Rejected, "{name}");
        assert!(errors.contains("NotYetSupported"), "{name}: {errors}");
    }
}

#[test]
fn the_kan_operations() {
    admitted(&format!(
        "{BASE}
(def transport (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) B)
  (fn A B p a (coe 0 1 i (p i) a)))
(def sym (-> (A (Type 0)) (a A) (b A) (p (Path A a b)) (Path A b a))
  (fn A a b p i (hcom 0 1 a ((= i 0) j (p j)) ((= i 1) j a))))
(def trans (-> (A (Type 0)) (a A) (b A) (c A) (p (Path A a b)) (q (Path A b c)) (Path A a c))
  (fn A a b c p q i (hcom 0 1 (p i) ((= i 0) j a) ((= i 1) j (q j)))))
(def com-const (-> (A (Type 0)) (a A) (Path A a a))
  (fn A a i (com 0 1 k A a ((= i 0) j a) ((= i 1) j a))))
; com along a line that varies, alone and with a tube over the line
(def com-line (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) B)
  (fn A B p a (com 0 1 k (p k) a)))
(def com-tube (-> (A (Type 0)) (B (Type 0)) (p (Path1 (Type 0) A B)) (a A) (i I) B)
  (fn A B p a i (com 0 1 k (p k) a ((= i 0) j (coe 0 j m (p m) a)))))
