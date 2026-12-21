// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The deciding part: whether a function's clauses cover, from its patterns, its written type and
//! the data declarations it matches on. There is no type checker here and no evaluator but one step:
//! a definition of one clause whose patterns are all variables is replaced by its body. A written
//! term is read as far as it is then visibly a variable, a constructor applied, a data type applied,
//! a `×` type or a function type ([`Scope::read`]), and everything else is [`Term::Unread`] with the
//! reason. A verdict that would rest on an unread term is [`Verdict::Undecided`] with that reason,
//! never a guess; the one thing read where the type is unread is a column's sort
//! ([`Walk::sort_named`]), and what rests on that is counted apart.
//!
//! The words used below. A *sort* is a declared data type's name. A *place* is an argument position
//! of a function, constructor or sort. The patterns are a matrix: a *row* per clause, a *column* per
//! place that the patterns reach. A *leaf* is where some row has no constructor left to match. An
//! *absurd clause* is one whose whole body is `elim y [ ]`, `y` a variable of its own patterns. A
//! *tail* is a body `elim [ … ]`, which matches the function's next argument.
//!
//! The rules are those of docs/elaborator/matches/: matches §4.1 (which argument place a
//! pattern stands at), matches §8.1 (tuples are taken apart on the spot; a pattern at a place that a match
//! elsewhere has determined), matches §4.5 (which argument is split)
//! and matches §7.2 (when a constructor cannot occur at the indices wanted). A case that no clause reaches
//! needs none only if its own index equations rule it out: no other argument is searched for an empty
//! type. Where one shows that a case is impossible, the text says so by an absurd clause, which is a
//! split of that argument with every case ruled out. And, for an `elim` with a motive
//! for each sort of a `mutual` block, s4 §4.10 ([`Walk::constructor_without_a_case`]). The walk over the pattern
//! matrix is Maranget's ("Warnings for pattern matching", JFP 2007, §3.1), asked of a row of
//! wildcards.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use antt_elab::ast::{
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, Case, GlobalId, Head, LamBinder, Pat, PatHead,
    Tm, TmRef,
};
use antt_elab::scope::{Clause, ClauseLhs, FileId, GlobalKind, GlobalTable};
use antt_elab::token::{TokIx, Tokens};

// ------------------------------------------------------------------------------ what is read

/// A source text after scope checking: what its tokens spell, and the global each declaring token
/// became.
pub struct Text {
    pub file: FileId,
    pub src: String,
    pub toks: Tokens,
    pub declared: BTreeMap<TokIx, GlobalId>,
}

impl Text {
    pub fn spelled(&self, t: TokIx) -> &str {
        self.toks.text(&self.src, t)
    }

    fn binder(&self, t: TokIx) -> BinderId {
        BinderId::at(self.toks.span(t))
    }
}

/// Where one declaration group's terms live: its arena, and the text its tokens index.
pub struct Home {
    pub text: Rc<Text>,
    pub ast: Ast,
}

/// How a pattern (or an argument) reaches an argument place.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Takes {
    /// an explicit place: the next pattern written without braces
    Positional,
    /// an implicit place: `{x}` or `{x = p}`, or nothing
    ByName,
    /// a `[φ]` proof: never written
    Nothing,
}

/// One argument place of a function, a constructor or a data type.
#[derive(Clone)]
pub struct Place {
    pub name: Option<TokIx>,
    pub spelled: Option<String>,
    pub takes: Takes,
    /// its type as written; `None` for a dimension or a `[φ]` proof, where nothing is matched
    pub ty: Option<TmRef>,
}

impl Place {
    pub fn of(home: &Home, b: &Binder) -> Place {
        let takes = match b.kind {
            BinderKind::Explicit => Takes::Positional,
            BinderKind::Implicit | BinderKind::Instance => Takes::ByName,
            BinderKind::Cof => Takes::Nothing,
        };
        let matched = takes != Takes::Nothing && !matches!(home.ast.get(b.ty), Tm::I);
        Place {
            name: b.name,
            spelled: b.name.map(|n| home.text.spelled(n).to_string()),
            takes,
            ty: matched.then_some(b.ty),
        }
    }

    fn is_dimension(&self) -> bool {
        self.ty.is_none() && self.takes == Takes::Positional
    }
}

/// The places that the written type `(x : A) → {y : B} → (i : 𝕀) → C [ … ]` binds, and what stands
/// after them.
pub fn telescope(home: &Home, mut t: TmRef) -> (Vec<Place>, TmRef) {
    let mut places = Vec::new();
    loop {
        match home.ast.get(t) {
            Tm::Pi(binders, after) => {
                places.extend(binders.iter().map(|b| Place::of(home, b)));
                t = *after;
            }
            Tm::Ext(dimensions, after, _) => {
                places.extend(dimensions.iter().map(|d| Place {
                    name: Some(*d),
                    spelled: None,
                    takes: Takes::Positional,
                    ty: None,
                }));
                t = *after;
            }
            _ => return (places, t),
        }
    }
}

/// What matches §7 may conclude from two constructors of a sort standing against each other.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// No sort of its declaration has an index or a path constructor: constructors are injective
    /// and disjoint. `alone`: the declaration has this one sort, so the cycle rule applies too.
    Plain { alone: bool },
    /// It has a path constructor: its constructors are neither injective nor disjoint, ever.
    Higher,
    /// Indexed, or declared together with an indexed or a higher sort: this reading does not say.
    Mixed,
}

pub struct Sort {
    pub home: Rc<Home>,
    pub params: Vec<Place>,
    pub indices: Vec<Place>,
    pub cons: Vec<GlobalId>,
    pub shape: Shape,
    /// the sorts of its declaration, in order, itself among them: those of a `mutual` block, or it alone
    pub block: Vec<GlobalId>,
}

#[derive(Clone)]
pub struct Con {
    pub sort: GlobalId,
    /// its fields, a path constructor's written dimensions among them
    pub fields: Vec<Place>,
    /// per field: its type is the constructor's own sort applied (a direct recursive field)
    pub direct: Vec<bool>,
    pub target: TmRef,
}

impl Con {
    /// Whether it visibly takes a dimension, or ends in something other than its sort applied (a
    /// path type by a library's name, `x ≡ y`).
    pub fn is_path(&self, ends_in_its_sort: bool) -> bool {
        !ends_in_its_sort || self.fields.iter().any(Place::is_dimension)
    }
}

/// A definition that a type may be unfolded through: `f x̄ = e`, one clause, every pattern a variable.
pub struct Def {
    pub home: Rc<Home>,
    /// the places of its written type
    pub places: Vec<Place>,
    pub pats: Vec<ArgPat>,
    pub body: TmRef,
}

impl Def {
    /// The names of its explicit arguments, on the left and under the λs that begin its body, and what stands beneath those.
    pub fn under_its_binders(&self) -> Option<(Vec<TokIx>, TmRef)> {
        let explicit = |p: &ArgPat| match p {
            ArgPat::Explicit(Pat::Var(x)) => Some(*x),
            _ => None,
        };
        let (mut names, mut body): (Vec<_>, _) =
            (self.pats.iter().filter_map(explicit).collect(), self.body);
        while let Tm::Lam(binders, under) = self.home.ast.get(body) {
            for b in binders {
                let (LamBinder::Name(x) | LamBinder::Typed { name: x, .. }) = b else {
                    return None;
                };
                names.push(*x);
            }
            body = *under;
        }
        Some((names, body))
    }
}

/// Every name, every data declaration and every such definition of the texts read.
#[derive(Default)]
pub struct Program {
    pub table: GlobalTable,
    pub sorts: BTreeMap<GlobalId, Sort>,
    pub cons: BTreeMap<GlobalId, Con>,
    pub defs: BTreeMap<GlobalId, Def>,
}

/// Why the reading cannot decide. Each is counted on its own.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Why {
    Definition,
    AppliedVariable,
    Numeral,
    OtherTerm,
    OverloadedConstructor,
    ImplicitNotWritten,
    ImplicitIndex,
    PartialApplication,
    DeclarationNotFound,
    PathConstructorTarget,
    OuterVariable,
    FixedVariable,
    VariableFromBeforeTheElim,
    IndexNotPlain,
    IndexNoConstructorForm,
    OccursOtherwise,
    NamedArgumentNotFound,
    PatternBeyondWrittenType,
    PatternAtNoDataType,
    PatternAtDeterminedPlace,
    TupleShape,
    ScrutineeNotRead,
    EmptyHigherFamily,
    TooManyCases,
    TooManyUnfoldings,
}

impl Why {
    pub fn words(self) -> &'static str {
        match self {
            Why::Definition => "a type or index is a definition that this reading does not unfold",
            Why::AppliedVariable => {
                "a type or index is one of the function's own variables applied"
            }
            Why::Numeral => "a numeral in a type",
            Why::OtherTerm => {
                "a type or index is some other term (λ, let, projection, section, hole, tuple)"
            }
            Why::OverloadedConstructor => {
                "an overloaded constructor in a type, at a place whose sort is not visible"
            }
            Why::ImplicitNotWritten => {
                "an implicit argument of a data type or constructor is left out in a type"
            }
            Why::ImplicitIndex => "a data type with an implicit index",
            Why::PartialApplication => {
                "a data type or constructor applied to too few or too many arguments"
            }
            Why::DeclarationNotFound => "the data declaration was not found",
            Why::PathConstructorTarget => {
                "a path constructor of an indexed family whose indices are not visible"
            }
            Why::OuterVariable => {
                "a type or index mentions a variable of the enclosing clause, or (in a data declaration) of a module block"
            }
            Why::FixedVariable => "an index equation at a variable bound outside the function",
            Why::VariableFromBeforeTheElim => {
                "inside an elim expression, an index equation at a variable from before it"
            }
            Why::IndexNotPlain => {
                "an index equation between constructors of an indexed or mixed declaration"
            }
            Why::IndexNoConstructorForm => "an index equation at a tuple, a type or a function",
            Why::OccursOtherwise => {
                "an index equation between a variable and a term holding it, not a cycle of matches §7.4"
            }
            Why::NamedArgumentNotFound => {
                "a pattern {x = p} whose place is not in the written type"
            }
            Why::PatternBeyondWrittenType => "more patterns than the written type has places",
            Why::PatternAtNoDataType => {
                "a constructor pattern at a type that is a variable, a function type or a record"
            }
            Why::PatternAtDeterminedPlace => {
                "a pattern where a match elsewhere has fixed the value, and not to a constructor applied"
            }
            Why::TupleShape => {
                "a record's pattern, or a tuple pattern at no × type or of another arity"
            }
            Why::ScrutineeNotRead => "an elim expression whose scrutinee's type is not read",
            Why::EmptyHigherFamily => {
                "a case that only an indexed higher inductive type with no constructor that fits would excuse"
            }
            Why::TooManyCases => "the walk gave up after 200,000 nodes",
            Why::TooManyUnfoldings => "the reading gave up after unfolding 10,000 definitions",
        }
    }
}

/// A variable that the function's patterns range over: an argument, a constructor's field, a
/// tuple's component. An index into [`State`].
pub type Var = usize;

/// A written term or type, as far as it can be seen without evaluating anything.
#[derive(Clone)]
pub enum Term {
    Var(Var),
    /// one of those variables applied: no data type and no constructor form while it has no value
    Applied(Var),
    /// a variable bound outside the function that nothing the function does can refine
    /// ([`Scope::fixed`])
    Fixed,
    /// a constructor on all its fields
    Con(GlobalId, Vec<Term>),
    Tuple(Vec<Term>),
    /// a data type: its sort, its own parameters, its indices
    Data(GlobalId, Vec<Term>, Vec<Term>),
    /// a `×` type; each component's type is read when a tuple pattern takes it apart
    Product(Rc<Scope>, Rc<[Binder]>),
    /// a function type or a path type, at its node; its places are read when patterns reach them
    Function(Rc<Scope>, TmRef),
    /// visibly none of these, whatever is substituted: a universe, a cubical subtype, a record
    /// type, a module parameter applied
    Neither,
    Unread(Why),
}

/// What the local variables of one arena stand for. One that is bound neither here nor in `fixed` is
/// bound further out and is unread: for a `where`-bound function, by the clause it belongs to, whose
/// own matches have determined it; for a data declaration, by a `mod _` block, which a use from
/// outside instantiates.
#[derive(Clone)]
pub struct Scope {
    home: Rc<Home>,
    env: Rc<BTreeMap<BinderId, Term>>,
    /// The variables bound outside the function being read that nothing it does can refine: the
    /// parameters of the `mod _` blocks it stands in (whatever else those blocks declare means,
    /// seen from the function, itself at these same parameters) and, for a `where`-bound function,
    /// the variables of the enclosing clauses that no match there has determined.
    fixed: Rc<BTreeSet<(FileId, BinderId)>>,
    /// how many definitions deep this scope may still unfold
    depth: u8,
    /// how many unfoldings the reading of this function may still make, all its scopes together
    unfoldings: Rc<Cell<u32>>,
}

impl Scope {
    /// The scope of a function to which the variables `fixed` are bound outside it and fixed.
    fn new(home: &Rc<Home>, fixed: &[TokIx]) -> Scope {
        let place = |t: &TokIx| (home.text.file, home.text.binder(*t));
        Scope {
            home: Rc::clone(home),
            env: Rc::default(),
            fixed: Rc::new(fixed.iter().map(place).collect()),
            depth: 32,
            unfoldings: Rc::new(Cell::new(10_000)),
        }
    }

    /// A scope for another declaration's terms, nothing bound yet, seen from the same function.
    fn of(&self, home: &Rc<Home>) -> Scope {
        Scope {
            home: Rc::clone(home),
            env: Rc::default(),
            ..self.clone()
        }
    }

    fn bind(&mut self, name: Option<TokIx>, value: Term) {
        if let Some(t) = name {
            Rc::make_mut(&mut self.env).insert(self.home.text.binder(t), value);
        }
    }

    /// The written term `t`. `want` is the sort of the type it stands at, where that is visible:
    /// it picks among constructors that share a name.
    pub fn read(&self, prog: &Program, t: TmRef, want: Option<GlobalId>) -> Term {
        let ast = &self.home.ast;
        // the head of the application and its arguments, level arguments apart
        let (mut head, mut args) = (t, Vec::new());
        while let Tm::App(f, a) = ast.get(head) {
            if !matches!(a, Arg::Levels(_)) {
                args.push(a.clone());
            }
            head = *f;
        }
        args.reverse();
        let head = match ast.get(head) {
            Tm::Head(h) => h,
            Tm::OpApp {
                op, args: holes, ..
            } => {
                let Some(filled) = holes.iter().copied().collect::<Option<Vec<TmRef>>>() else {
                    return Term::Unread(Why::OtherTerm); // a section
                };
                args.splice(0..0, filled.into_iter().map(Arg::Explicit));
                op
            }
            Tm::Pi(..) | Tm::Ext(..) => return Term::Function(Rc::new(self.clone()), t),
            Tm::Sub(..) | Tm::Type(_) | Tm::I | Tm::F | Tm::Prf(_) => return Term::Neither,
            Tm::Times(parts) => return Term::Product(Rc::new(self.clone()), parts.clone().into()),
            Tm::Numeral(_) | Tm::Dim(_) => return Term::Unread(Why::Numeral),
            _ => return Term::Unread(Why::OtherTerm),
        };
        let global = |g: GlobalId| match prog.table.get(g).kind {
            GlobalKind::Sort => self.data(prog, g, &args),
            GlobalKind::Con { .. } => self.con(prog, g, &args),
            GlobalKind::Record => Term::Neither,
            _ => self.unfold(prog, g, &args, want),
        };
        match head {
            Head::Local(b) => match (self.env.get(b), args.is_empty()) {
                (Some(value), true) => value.clone(),
                (Some(Term::Var(x)), false) => Term::Applied(*x),
                (Some(_), false) => Term::Unread(Why::AppliedVariable),
                (None, bare) if self.fixed.contains(&(self.home.text.file, *b)) => {
                    if bare {
                        Term::Fixed
                    } else {
                        Term::Neither
                    }
                }
                (None, _) => Term::Unread(Why::OuterVariable),
            },
            Head::Global(g, _) => global(*g),
            Head::Sibling(tok) => match self.home.text.declared.get(tok) {
                Some(g) => global(*g),
                None => Term::Unread(Why::Definition),
            },
            Head::Con(named) => {
                let wanted = |c: &&GlobalId| prog.cons.get(c).map(|k| k.sort) == want;
                match (named.iter().find(wanted), named.as_slice()) {
                    (Some(c), _) | (None, [c]) => self.con(prog, *c, &args),
                    _ => Term::Unread(Why::OverloadedConstructor),
                }
            }
            Head::Where(_) | Head::Derived(_) => Term::Unread(Why::Definition),
            _ => Term::Unread(Why::OtherTerm),
        }
    }

    /// Definition `g` applied to `args`: its body, read with its clause's variables standing for
    /// the arguments, if it is a [`Def`] applied to exactly what its clause takes.
    fn unfold(&self, prog: &Program, g: GlobalId, args: &[Arg], want: Option<GlobalId>) -> Term {
        let (Some(def), Some(depth)) = (prog.defs.get(&g), self.depth.checked_sub(1)) else {
            return Term::Unread(Why::Definition);
        };
        let Some(left) = self.unfoldings.get().checked_sub(1) else {
            return Term::Unread(Why::TooManyUnfoldings);
        };
        self.unfoldings.set(left);
        let Ok((cells, [])) = align(&def.home.text, &def.places, &def.pats) else {
            return Term::Unread(Why::Definition);
        };
        let mut body = self.of(&def.home);
        body.depth = depth;
        let mut written = args.iter().filter_map(explicit);
        for (place, cell) in def.places.iter().zip(cells) {
            let value = match (place.takes, &place.spelled) {
                (Takes::Positional, _) => match written.next() {
                    Some(e) => self.read(prog, e, None),
                    None => return Term::Unread(Why::PartialApplication),
                },
                (Takes::ByName, Some(name)) => self.named(prog, name, args, None),
                _ => Term::Unread(Why::ImplicitNotWritten),
            };
            if let Some(Pat::Var(x)) = cell {
                body.bind(Some(*x), value);
            }
        }
        match written.next() {
            Some(_) => Term::Unread(Why::Definition),
            None => body.read(prog, def.body, want),
        }
    }

    /// The sort of the data type that the written type `ty` visibly is.
    fn sort_of(&self, prog: &Program, ty: Option<TmRef>) -> Option<GlobalId> {
        match self.read(prog, ty?, None) {
            Term::Data(sort, ..) => Some(sort),
            _ => None,
        }
    }

    /// The argument written `{name = e}` among `args`.
    fn named(&self, prog: &Program, name: &str, args: &[Arg], want: Option<GlobalId>) -> Term {
        let written = args.iter().find_map(|a| match a {
            Arg::Named(n, e) if self.home.text.spelled(n.tok) == name => Some(*e),
            _ => None,
        });
        written.map_or(Term::Unread(Why::ImplicitNotWritten), |e| {
            self.read(prog, e, want)
        })
    }

    /// Sort `g` applied to `args`. Its indices are the last explicit arguments and its own
    /// parameters stand before those; from outside a `mod _` block that the sort is declared
    /// in, the block's parameters come first, and are passed over.
    fn data(&self, prog: &Program, g: GlobalId, args: &[Arg]) -> Term {
        let Some(sort) = prog.sorts.get(&g) else {
            return Term::Unread(Why::DeclarationNotFound);
        };
        if sort.indices.iter().any(|p| p.takes != Takes::Positional) {
            return Term::Unread(Why::ImplicitIndex);
        }
        let explicit: Vec<TmRef> = args.iter().filter_map(explicit).collect();
        let own = sort
            .params
            .iter()
            .filter(|p| p.takes == Takes::Positional)
            .count();
        let Some(first) = explicit.len().checked_sub(own + sort.indices.len()) else {
            return Term::Unread(Why::PartialApplication);
        };
        let mut written = explicit[first..].iter();
        let mut decl = self.of(&sort.home);
        let mut at = |place: &Place| {
            let want = decl.sort_of(prog, place.ty);
            let value = match (place.takes, &place.spelled) {
                (Takes::Positional, _) => self.read(prog, *written.next().unwrap(), want),
                (_, Some(name)) => self.named(prog, name, args, want),
                (_, None) => Term::Unread(Why::ImplicitNotWritten),
            };
            decl.bind(place.name, value.clone());
            value
        };
        let params = sort.params.iter().map(&mut at).collect();
        let indices = sort.indices.iter().map(&mut at).collect();
        Term::Data(g, params, indices)
    }

    /// Constructor `c` applied to `args`: one term per field.
    fn con(&self, prog: &Program, c: GlobalId, args: &[Arg]) -> Term {
        let Some(con) = prog.cons.get(&c) else {
            return Term::Unread(Why::DeclarationNotFound);
        };
        let home = &prog.sorts[&con.sort].home;
        let decl = self.of(home);
        let mut written = args.iter().filter_map(explicit);
        let mut fields = Vec::with_capacity(con.fields.len());
        for place in &con.fields {
            let want = decl.sort_of(prog, place.ty);
            fields.push(match (place.takes, &place.spelled) {
                (Takes::Positional, _) => match written.next() {
                    Some(e) => self.read(prog, e, want),
                    None => return Term::Unread(Why::PartialApplication),
                },
                (Takes::ByName, Some(name)) => self.named(prog, name, args, want),
                _ => Term::Unread(Why::ImplicitNotWritten),
            });
        }
        match written.next() {
            Some(_) => Term::Unread(Why::PartialApplication),
            None => Term::Con(c, fields),
        }
    }
}

fn explicit(a: &Arg) -> Option<TmRef> {
    match a {
        Arg::Explicit(e) => Some(*e),
        _ => None,
    }
}

// ------------------------------------------------------------------------------ index equations

/// The variables met so far on one path of the walk: each one's type, and its value once a split
/// or an index equation has given it one.
#[derive(Clone, Default)]
pub struct State {
    types: Vec<Term>,
    values: Vec<Option<Term>>,
    /// An index equation above was beyond this reading, so antt may know more here than this
    /// reading does: "a case is missing" can no longer be said on this path, "impossible" still can.
    doubt: Option<Why>,
    /// Inside an `elim` expression: the first variable that descends from its scrutinee. Only from
    /// there on does this reading solve a variable.
    from: Var,
}

/// What came of a constructor's index equations (matches §7).
enum Fit {
    /// conflict or cycle: the constructor cannot occur
    No,
    /// every equation solved
    Yes,
    /// An equation that no rule of matches §7.4 simplifies and no evaluation could change (one of the
    /// function's variables against itself, two constructors of a higher inductive type): the
    /// constructor stays, and antt learns nothing from the later equations either.
    Kept,
    Stuck(Why),
}

enum Occurs {
    No,
    /// beneath constructors of its own plain sort, at direct recursive fields all the way down
    Cycle,
    Otherwise,
}

impl State {
    fn fresh(&mut self, ty: Term) -> Term {
        self.types.push(ty);
        self.values.push(None);
        Term::Var(self.types.len() - 1)
    }

    /// `t` with every variable that has a value replaced by it.
    fn resolve(&self, t: &Term) -> Term {
        let all = |ts: &[Term]| ts.iter().map(|t| self.resolve(t)).collect();
        match t {
            Term::Var(x) => self.values[*x]
                .as_ref()
                .map_or(Term::Var(*x), |v| self.resolve(v)),
            Term::Applied(x) => match self.resolve(&Term::Var(*x)) {
                Term::Var(y) => Term::Applied(y),
                Term::Fixed => Term::Neither,
                _ => Term::Unread(Why::AppliedVariable),
            },
            Term::Con(c, fields) => Term::Con(*c, all(fields)),
            Term::Tuple(parts) => Term::Tuple(all(parts)),
            Term::Data(s, params, indices) => Term::Data(*s, all(params), all(indices)),
            other => other.clone(),
        }
    }

    /// Constructor `c` at parameters `params`, a fresh variable for each field: the fields, and
    /// the indices of its target.
    fn instance(
        &mut self,
        prog: &Program,
        from: &Scope,
        c: GlobalId,
        params: &[Term],
    ) -> (Vec<Term>, Vec<Term>) {
        let con = &prog.cons[&c];
        let sort = &prog.sorts[&con.sort];
        let mut scope = from.of(&sort.home);
        for (place, value) in sort.params.iter().zip(params) {
            scope.bind(place.name, value.clone());
        }
        let mut fields = Vec::with_capacity(con.fields.len());
        for place in &con.fields {
            let ty = place
                .ty
                .map_or(Term::Neither, |ty| scope.read(prog, ty, None));
            let field = self.fresh(ty);
            scope.bind(place.name, field.clone());
            fields.push(field);
        }
        let indices = match scope.read(prog, con.target, None) {
            Term::Data(s, _, indices) if s == con.sort => indices,
            _ => vec![Term::Unread(Why::PathConstructorTarget); sort.indices.len()],
        };
        (fields, indices)
    }

    /// matches §7's work list, head first, stopping where antt's stops.
    fn unify(&mut self, prog: &Program, equations: impl Iterator<Item = (Term, Term)>) -> Fit {
        let mut work: VecDeque<(Term, Term)> = equations.collect();
        // A variable was solved to a term with an unread part. antt, which sees that part, may have
        // found the variable in it (a cycle, or an equation it leaves stuck): the solution is kept
        // for what follows, and neither "it fits" nor a later conflict is relied on.
        let mut past_unread: Option<Why> = None;
        while let Some((a, b)) = work.pop_front() {
            match (self.resolve(&a), self.resolve(&b)) {
                (Term::Var(x), Term::Var(y)) if x == y => return Fit::Kept,
                (Term::Var(x), Term::Var(y)) if x < self.from && self.from <= y => {
                    self.values[y] = Some(Term::Var(x));
                }
                (Term::Var(x), t) | (t, Term::Var(x)) => match occurs(prog, x, &t, true) {
                    // (Whether an `elim` expression refines a variable from before it depends on how
                    // its motive is made, matches §5.1: in the goal it may, in the context never.)
                    Occurs::No if x < self.from => {
                        return Fit::Stuck(Why::VariableFromBeforeTheElim);
                    }
                    Occurs::No => {
                        past_unread = past_unread.or(unread_in(&t));
                        self.values[x] = Some(t);
                    }
                    Occurs::Cycle => return past_unread.map_or(Fit::No, Fit::Stuck),
                    Occurs::Otherwise => return Fit::Stuck(Why::OccursOtherwise),
                },
                (Term::Con(c, xs), Term::Con(d, ys)) => match prog.sorts[&prog.cons[&c].sort].shape
                {
                    Shape::Higher => return Fit::Kept,
                    Shape::Mixed => return Fit::Stuck(Why::IndexNotPlain),
                    Shape::Plain { .. } if c != d => {
                        return past_unread.map_or(Fit::No, Fit::Stuck);
                    }
                    Shape::Plain { .. } => {
                        for equation in xs.into_iter().zip(ys).rev() {
                            work.push_front(equation);
                        }
                    }
                },
                (Term::Unread(why), _) | (_, Term::Unread(why)) => return Fit::Stuck(why),
                (Term::Fixed, _) | (_, Term::Fixed) => return Fit::Stuck(Why::FixedVariable),
                _ => return Fit::Stuck(Why::IndexNoConstructorForm),
            }
        }
        past_unread.map_or(Fit::Yes, Fit::Stuck)
    }
}

/// The first unread part of the resolved term `t`.
fn unread_in(t: &Term) -> Option<Why> {
    match t {
        Term::Unread(why) => Some(*why),
        // (an applied variable's arguments, and what a type closes over, are not looked into)
        Term::Applied(_) => Some(Why::AppliedVariable),
        Term::Function(..) | Term::Product(..) => Some(Why::IndexNoConstructorForm),
        Term::Con(_, parts) | Term::Tuple(parts) => parts.iter().find_map(unread_in),
        Term::Data(_, params, indices) => params.iter().chain(indices).find_map(unread_in),
        _ => None,
    }
}

/// Where variable `x` stands in the resolved term `t`; `direct`: every layer above `t` was a
/// constructor of one plain sort declared alone, entered at a direct recursive field. (What an
/// unread part holds cannot be seen: `x` then gets a value with an unread part, and whatever
/// comes to rest on that part is undecided.)
fn occurs(prog: &Program, x: Var, t: &Term, direct: bool) -> Occurs {
    let among = |parts: &mut dyn Iterator<Item = (&Term, bool)>| {
        let mut found = Occurs::No;
        for (part, direct) in parts {
            match occurs(prog, x, part, direct) {
                Occurs::Cycle => return Occurs::Cycle,
                Occurs::Otherwise => found = Occurs::Otherwise,
                Occurs::No => {}
            }
        }
        found
    };
    match t {
