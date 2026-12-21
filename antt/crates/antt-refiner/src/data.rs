// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `data` declarations (s4 §4.9).

use crate::block::Shared;
use crate::decl::Places;
use crate::determined::{Reads, Telescope};
use crate::seal::First;
use crate::skeleton::Implicit;
use crate::unify::Asked;
use crate::wait::Mark;
use crate::{Called, Cx, El, Res};
use antt_tree::Place;
use antt_tree::finding::parts::{NotExplicit, Sortless};
use antt_tree::finding::{
    BlankOrigin, ExpectedType, ImplicitNotDetermined, Meta, Shown, Sym, Thing, TypeMismatch,
    Unsupported,
};
use antt_tree::ids::{self, Table};
use antt_tree::made::{Ask, Made, Signature, What};
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::{
    Binder, BinderKind, DeclId, DeclKind, Label, LevelId, List, Tm as Text, TmId, Var,
};
use antt_values::write::{ConOf, FieldOf, Named};
use antt_values::{self as values, BlankId, ConId, DataId, Level, Name, Node, Tm};

/// A term with the context in which it was read.
pub type At = (values::Cx, Tm);
pub type Tele = Vec<(Name, At)>;

/// The parameters of a declaration, those of the blocks first.
#[derive(Clone)]
pub struct Params {
    pub cx: Cx,
    pub tele: Tele,
    pub places: Places,
    /// its own
    pub vars: Vec<Var>,
}

pub struct SortOf {
    pub d: DeclId,
    pub params: Params,
    pub indices: Tele,
    pub places: Places,
}

#[derive(Clone)]
pub enum Field {
    Ext(At),
    Rec {
        doms: Tele,
        sort: u32,
        indices: Vec<At>,
    },
}

#[derive(Clone)]
pub struct Con {
    pub name: Label,
    pub sort: u32,
    pub fields: Vec<(Option<Var>, Field)>,
    pub places: Places,
    pub indices: Vec<At>,
    pub dims: Vec<Name>,
    pub boundary: Vec<[At; 2]>,
    /// of the faces' terms
    pub faces_at: Vec<Place>,
}

impl Field {
    pub fn terms(&self) -> Vec<Tm> {
        match self {
            Field::Ext(ty) => vec![ty.1],
            Field::Rec { doms, indices, .. } => (doms.iter().map(|it| it.1.1))
                .chain(indices.iter().map(|it| it.1))
                .collect(),
        }
    }
}

impl Con {
    fn terms(&self) -> Vec<Tm> {
        let more = self
            .indices
            .iter()
            .chain(self.boundary.as_flattened())
            .map(|it| it.1);
        self.fields
            .iter()
            .flat_map(|it| it.1.terms())
            .chain(more)
            .collect()
    }
}

/// A signature, as far as it has been read.
pub struct Sig {
    pub sorts: Vec<SortOf>,
    pub cons: Vec<Con>,
    /// of what the universe has to hold
    pub levels: Vec<Level>,
    pub universe: Level,
    /// path types, each with the universe in which it takes its family, its place and that of its level
    pub spelled: Vec<(Thing, Level, Place, Option<Place>)>,
    pub wire: u32,
    pub own: (DataId, ConId),
}

pub fn not_explicit(kind: BinderKind) -> NotExplicit {
    match kind {
        BinderKind::Instance => NotExplicit::Instance,
        BinderKind::Cof => NotExplicit::Proofs,
        _ => NotExplicit::Implicit,
    }
}

impl El<'_, '_> {
    /// One for each position.
    pub fn names_of_binder(&self, b: Binder) -> Vec<Option<Var>> {
        match b.vars.is_empty() {
            true => vec![None],
            false => self.tree[b.vars].iter().copied().map(Some).collect(),
        }
    }

    /// The names of a binder whose type lies in a universe, bound in turn; `refuse` says what else it is.
    pub fn kan_binder(
        &mut self,
        cx: &mut Cx,
        b: Binder,
        sig: &mut Sig,
        refuse: impl Fn(Option<Thing>, Sortless, Shown) -> ExpectedType,
    ) -> Res<Tele> {
        let (mut known, mut all) = (None, Tele::new());
        for x in self.names_of_binder(b) {
            let (ty, sort) = self.type_of_group(*cx, b.ty, &mut known)?;
            let no =
                |is| refuse(x.map(Thing::Var), is, self.show_tm(*cx, ty.tm)).at(self.tree.at(b.ty));
            sig.levels.push(sort.kan().map_err(no)?);
            let x = x.map_or(Called::Hint(Name(0)), Called::Var);
            all.push((self.binder_name(x), (cx.k, ty.tm)));
            *cx = self.bind(*cx, x, ty.val).0;
        }
        Ok(all)
    }

    fn no_member(&self, ty: TmId) -> Res {
        let member = |t| matches!(self.tree[t], Text::Sibling(_));
        match self
            .names_a_member(ty)
            .then(|| self.find_text(ty, member))
            .flatten()
            .map(|t| (t, self.tree[t]))
        {
            Some((t, Text::Sibling(d))) => Err(Unsupported::InductionInduction {
                member: Thing::Decl(d),
            }
            .at(self.tree.at(t))),
            _ => Ok(()),
        }
    }

    /// The parameters of a declaration (s4 §4.9). `first`: those of the block's first member, which these repeat.
    pub fn params(
        &mut self,
        shared: &Shared,
        d: DeclId,
        written: List<Binder>,
        first: Option<&SortOf>,
    ) -> Res<Params> {
        if let Some((k, at, parameter_is)) = shared.sortless {
            let (x, ty) = shared.binders[k];
            let (parameter, ty) = (
                Some(Thing::Var(x)),
                Some(self.show_tm(shared.read_in[k], ty)),
            );
            return Err(ExpectedType::ParameterOfABlockInNoUniverse {
                parameter,
                parameter_is,
                ty,
            }
            .at(at));
        }
        // (each member reads the blocks' parameters, and two blanks are not equal)
        if let (Some(first), Some((k, at))) = (first, shared.open) {
            let again = self.shared()?;
            let [expected, actual] = [shared.cx, again.cx].map(|cx| {
                let ty = self.m.type_at(cx.k, k as u32);
                self.show(cx, ty)
            });
            let (declared, first, nth) = (Thing::Decl(d), Thing::Decl(first.d), k as u32 + 1);
            let found = TypeMismatch::MutualDataDifferInTheTypeOfAParameter {
                declared,
                first,
                nth,
                expected,
                actual,
            };
            return Err(found.at(at));
        }
        let each = |(cx, &(x, ty)): (&Cx, &(Var, Tm))| (self.name(self.tree[x].name), (cx.k, ty));
        let mut it = Params {
            tele: shared
                .read_in
                .iter()
                .zip(&shared.binders)
                .map(each)
                .collect(),
            cx: self.with_ambient(shared.cx, |it| (it.declared_type, it.decl) = (true, d)),
            places: shared.places.clone(),
            vars: Vec::new(),
        };
        self.add_places(written, &mut it.places);
        let (declared, at) = (Thing::Decl(d), self.tree[d].name.at);
        if let Some(first) = first.filter(|f| f.params.tele.len() != it.places.at.len()) {
            let (takes, first_takes) = (it.places.at.len() as u32, first.params.tele.len() as u32);
            let found = TypeMismatch::MutualDataDifferInTheNumberOfParameters {
                declared,
                takes,
                first: Thing::Decl(first.d),
                first_takes,
            };
            return Err(found.at(at));
        }
        for &b in &self.tree[written] {
            let (mut known, place) = (None, self.tree.at(b.ty));
            for x in self.names_of_binder(b) {
                self.no_member(b.ty)?;
                let (mut ty, sort) = self.type_of_group(it.cx, b.ty, &mut known)?;
                if let Err(parameter_is) = sort.kan() {
                    let (parameter, ty) = (x.map(Thing::Var), Some(self.show_tm(it.cx, ty.tm)));
                    return Err(ExpectedType::ParameterInNoUniverse {
                        parameter,
                        parameter_is,
                        ty,
                    }
                    .at(place));
                }
                let x = x.ok_or_else(|| TypeMismatch::ParameterWithoutAName.at(place))?;
                if let Some(first) = first {
                    let theirs = self.m.type_at(first.params.cx.k, it.cx.depth());
                    let there = self.m.outer(first.params.cx.k, it.cx.depth());
                    let theirs = self.m.quote(there, theirs);
                    let theirs = self.eval(it.cx, theirs);
                    if self.ask(it.cx, None, ty.val, theirs) != Asked::Yes {
                        let found = TypeMismatch::MutualDataDifferInTheTypeOfAParameter {
                            declared,
                            first: Thing::Decl(first.d),
                            nth: it.cx.depth() + 1,
                            expected: self.show(it.cx, theirs),
                            actual: self.show(it.cx, ty.val),
                        };
                        return Err(found.at(place));
                    }
                    self.owe_type(it.cx, ty.tm, place);
                    ty.val = theirs;
                }
                it.tele
                    .push((self.name(self.tree[x].name), (it.cx.k, ty.tm)));
                it.cx = self.bind(it.cx, Called::Var(x), ty.val).0;
                it.vars.push(x);
            }
        }
        if let Some(first) = first
            && let Some(k) = (it.places.implicit.iter().zip(&first.params.places.implicit))
                .position(|(a, b)| a != b)
        {
            let found = TypeMismatch::MutualDataDifferInImplicitParameters {
                declared,
                first: Thing::Decl(first.d),
                nth: k as u32 + 1,
            };
            return Err(found.at(at));
        }
        Ok(it)
    }

    /// A blank in a declaration's universe is the join of what it has to hold.
    pub fn universe_is_joined(&mut self, mark: Mark, blank: Option<u32>, holds: &[Level]) -> Res {
        if let Some(p) = blank {
            self.text_ends(mark)?;
            let join = holds
                .iter()
                .fold(self.m.level_nat(0), |all, &l| self.m.level_max(all, l));
            let join = self.m.solved_level(join);
            self.m.solve_level(p, join);
        }
        Ok(())
    }

    /// `false`: it is not put.
    pub fn declaration_ends(&mut self, mark: Mark, made: &mut Made) -> Res<bool> {
        self.text_ends(mark)?;
        (made.signature, made.unsolved) = (Signature::HasHoles, self.unsolved(mark));
        Ok(self.holes_met() == 0 && made.unsolved.is_empty())
    }

    /// The parameters as the kernel has them: `_` is `p<k>`, primed past the names that are taken.
    pub fn named_params(&mut self, tele: &Tele, taken: &Tele) -> Named {
        let (mut all, levels) = (self.all_settled(tele), self.level_names());
        for (k, it) in (1..).zip(&mut all).filter(|it| it.1.0 == Name(0)) {
            let mut name = format!("p{k}");
            it.0 = self.m.name(&name);
            while tele.iter().chain(taken).any(|x| x.0 == it.0) || levels.contains(&&*name) {
                name.push('\'');
                it.0 = self.m.name(&name);
            }
        }
        all
    }

    pub fn settled(&mut self, (k, t): At) -> Tm {
        self.m.zonk(k, t)
    }

    pub fn pis(&mut self, tele: &[(Name, At)], end: Tm) -> Tm {
        tele.iter().rev().fold(end, |t, &(x, a)| {
            let a = self.settled(a);
            self.m.out().pi(x, a, t)
        })
    }

    /// The row of a type former.
    pub fn former_row(
        &mut self,
        d: DeclId,
        params: &Params,
        more: (&Tele, &Places),
        universe: Level,
    ) -> Res<antt_tree::made::Declared> {
        let (mut places, end) = (params.places.clone(), self.mk(Node::Type(universe)));
        places.implicit.extend(&more.1.implicit);
        places.at.extend(&more.1.at);
        let (ty, empty) = (
            self.pis(&[&params.tele[..], more.0].concat(), end),
            self.empty_cx(),
        );
        let determined = self.determined(
            empty,
            &Telescope {
                ty,
                places: &places,
                reads: Reads::AFunction,
            },
            Thing::Decl(d),
        )?;
        Ok(self.declared(
            self.tree[d].name.at,
            Kernel::Unadmitted,
            &places,
            &determined,
        ))
    }

    fn sort_declared(
        &mut self,
        shared: &Shared,
        d: DeclId,
        sig: &mut Sig,
    ) -> Res<(LevelId, Place)> {
        let DeclKind::Data { params, mut ty, .. } = self.tree[d].kind else {
            unreachable!("a data type")
        };
        let params = self.params(shared, d, params, sig.sorts.first())?;
        let (mut cx, mut indices, mut places) = (params.cx, Vec::new(), Places::default());
        while let Text::Pi(binders, cod) = self.tree[ty] {
            self.mark_read(ty);
            self.add_places(binders, &mut places);
            for &b in &self.tree[binders] {
                self.no_member(b.ty)?;
