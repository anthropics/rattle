// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constructors (s4 §4.5).

use crate::call::{Applied, Const, End, Give, Gives, Head, Infers, Leading, Prefix};
use crate::drive::blames_the_text;
use crate::fit::LevelArgs;
use crate::rules::of_a_term;
use crate::told::blank;
use crate::unify::Compared;
use crate::wait::{Late, On, Role, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res};
use antt_tree::finding::{
    Aside, Blank, BlankOrigin, CannotInfer, ConstructorOfWrongType, DependsOnUnadmitted,
    ExpectedFunctionType, Matter, Meets, Thing, TypeMismatch, parts::InACall, parts::Solvers,
    parts::Unleveled,
};
use antt_tree::made::Shows;
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{Arg, ArgKind, List, Marks, Tm as Text, TmId};
use antt_tree::{Finding, Item, Place};
use antt_values::hash::Map;
use antt_values::kept::{TYPE_OF_CON, of_item};
use antt_values::value::atom_bit;
use antt_values::{
    Binder, BitSet, BlankId, ConId, DataId, DefId, Held, Lenv, Machine, Name, Node, Open, Ren,
    Scope, Tm, Val, View,
};

#[derive(Default)]
pub struct State {
    known: Map<Item, Known>,
    /// a short constructor's λ is being tried, for words
    as_a_lambda: bool,
}

impl State {
    pub fn again(self) -> State {
        let known = crate::drive::emptied(self.known);
        State {
            known,
            as_a_lambda: false,
        }
    }
}

/// What a call needs of a constructor.
#[derive(Clone, Copy)]
struct Known {
    item: Item,
    con: ConId,
    sort: (DataId, u32),
    /// closed: over the parameters and the fields, to the target, or the dimensions and the target
    ty: Tm,
    levels: u32,
    /// the levels and parameters of the blocks that the group shares with it
    shared: (u32, u32),
    params: u32,
    fields: u32,
    explicit: u32,
    dims: u32,
    /// its type has no parameter, level or index
    plain: bool,
    skeleton: u32,
}

impl Known {
    fn prefix(self, levels: LevelArgs, leading: Leading, at: Place) -> Prefix {
        let what = if self.dims == 0 {
            Const::Con
        } else {
            Const::PathCon
        };
        Prefix {
            head: Head::Const(what(self.con), self.ty, levels, leading),
            skeleton: self.skeleton,
            thing: Thing::Item(self.item),
            at,
        }
    }
}

/// What the expected type ends in, behind its binders.
#[derive(Clone, Copy)]
struct Behind {
    terms: u32,
    dims: u32,
    /// what stands behind the binders of terms
    cube: Val,
    end: Val,
}

/// A constructor as it is written.
#[derive(Clone, Copy)]
struct Written<'g> {
    e: TmId,
    name: Place,
    cons: List<Item>,
    gives: Gives<'g>,
    /// how many explicit arguments, and how many places that a section leaves open, which `gives` does not hold
    explicit: u32,
    open: u32,
    /// it is not written by its name in the blocks around, so they give it nothing
    fresh: bool,
}

impl Written<'_> {
    fn here(&self, it: Known) -> Known {
        let shared = if self.fresh { (0, 0) } else { it.shared };
        Known { shared, ..it }
    }
}

/// The function type over the parameters and the fields.
fn over_fields(m: &mut Machine, con: ConId, end: Tm) -> Tm {
    let (_, data, own, info) = m.con_of(con);
    let all = (data.names.iter().zip(&data.params)).chain(own.names.iter().zip(&info.fields));
    all.rev()
        .fold(end, |cod, (&x, &dom)| m.out().pi(x, dom, cod))
}

impl El<'_, '_> {
    /// None: its data type was not admitted.
    fn known_con(&mut self, g: Item) -> Option<Known> {
        if let Some(&known) = self.calls.cons.known.get(&g) {
            return Some(known);
        }
        let row = self.looks.row(g);
        let Kernel::Con(id) = row.kernel else {
            return None;
        };
        let con = self.m.con_id(id.data, id.con);
        let shared = (row.shared_with(&self.looks.around().blocks)).unwrap_or_default();
        let (d, data, own, info) = self.m.con_of(con);
        let (params, fields) = (data.params.len() as u32, info.fields.len() as u32);
        let ty = match &info.path {
            Some(path) => path.ty,
            None => {
                let find = |m: &mut Machine| {
                    let levels = m.out().identity(data.levels);
                    let sort = m.reference(Node::Data(d, own.sort, levels));
                    let param = |k| m.out().var(params + fields - 1 - k);
                    let args = Vec::from_iter((0..params).map(param));
                    let target = m.out().app(sort, &[&args[..], &info.target].concat());
                    over_fields(m, con, target)
                };
                let keep = |m: &mut Machine, _| {
                    let ty = find(m);
                    [m.keep_term(ty).0.into(), 0]
                };
                let kept = of_item(self.m, |m| m, (TYPE_OF_CON, DefId(con.0), Held::NONE), keep);
                kept.map_or_else(|| find(self.m), |it| Tm(it[0] as u32))
            }
        };
        let implicit = row.telescope.iter().take(fields as usize).flatten().count() as u32;
        let indexed = !data.sorts[own.sort as usize].indices.is_empty();
        let known = Known {
            item: g,
            con,
            sort: (d, own.sort),
            ty,
            levels: data.levels,
            shared,
            params,
            fields,
            explicit: fields - implicit,
            dims: own.dims,
            plain: data.levels + params == 0 && !indexed,
            skeleton: self.skeleton_of_row(g, 0),
        };
        self.calls.cons.known.insert(g, known);
        Some(known)
    }

    pub fn is_plain_con(&mut self, cons: List<Item>) -> bool {
        matches!(self.tree[cons], [g] if self.known_con(g).is_some_and(|it| it.plain))
    }

    /// The constructor of the data type `ty`, by its place there, and what is written for each field.
    pub fn fields_written(
        &mut self,
        cons: List<Item>,
        args: List<Arg>,
        ty: Val,
    ) -> Option<(u32, Vec<Option<TmId>>)> {
        let View::Data(d, sort, ..) = self.m.view(ty) else {
            return None;
        };
        let all = self.tree[cons].iter();
        let known = (all.filter_map(|&g| self.known_con(g)))
            .find(|it| it.sort == (d, sort) && it.dims == 0)?;
        let mut written = self.tree[args].iter().filter_map(|a| match a.kind {
            ArgKind::Explicit(e) => Some(e),
            _ => None,
        });
        let places = self.places(known.skeleton).chain(std::iter::repeat(None));
        let each = |it: Option<_>| if it.is_none() { written.next() } else { None };
        let all = places.take(known.fields as usize).map(each).collect();
        Some((known.con.0 - self.m.data(d).first_con.0, all))
    }

    /// One constructor, at all its fields and dimensions, to which no block around gives parameters.
    pub fn is_applied_whole(&mut self, cons: List<Item>, args: List<Arg>) -> bool {
        let written = self.tree[args]
            .iter()
            .filter(|a| matches!(a.kind, ArgKind::Explicit(_)));
        let whole =
            |it: Known| it.shared == (0, 0) && written.count() as u32 == it.explicit + it.dims;
        matches!(self.tree[cons], [g] if self.known_con(g).is_some_and(whole))
    }

    pub fn con_infers(&mut self, cons: List<Item>, args: List<Arg>) -> Infers {
        if !self.is_applied_whole(cons, args) {
            return Infers::No;
        }
        let it = self.known_con(self.tree[cons][0]).expect("one constructor");
        match it.levels + it.params == 0 && !self.may_leave_out(it.skeleton) {
            true => Infers::Yes,
            false => Infers::ByItsGoal,
        }
    }

    fn written_con<'g>(
        &mut self,
        e: TmId,
        h: TmId,
        gives: Gives<'g>,
        open: u32,
    ) -> Res<Written<'g>> {
        let name = self.tree.at(h);
        let Text::Con(cons) = self.tree[h] else {
            let Text::OwnCon(d, k) = self.tree[h] else {
                unreachable!("a constructor")
            };
            let member = Thing::OwnCon(d, k);
            return Err(
                antt_tree::finding::Unsupported::RefersToItsOwnDeclarationGroup { member }.at(name),
            );
        };
        let text = &self.tree[gives.text];
        if let Some(first) = text
            .first()
            .filter(|a| matches!(a.kind, ArgKind::Levels(_)))
        {
            if let [g] = self.tree[cons]
                && self.known_con(g).is_some_and(|it| it.fields + it.dims == 0)
            {
                let (constructor, call) = (Thing::Item(g), self.tree.at(e));
                let it = TypeMismatch::TooManyArgumentsForThisConstructor { constructor, call };
                return Err(it.at(first.upto));
            }
            let after = Unleveled::Constructor;
            return Err(TypeMismatch::TakesNoLevelArguments { after }.at(first.upto));
        }
        let explicit = text
            .iter()
            .filter(|a| matches!(a.kind, ArgKind::Explicit(_)));
        let more = (gives.more.iter()).filter(|a| matches!(a.0, Give::Text(_) | Give::Have(..)));
        Ok(Written {
            e,
            name,
            cons,
            gives,
            explicit: (explicit.count() + more.count()) as u32,
            open,
            fresh: self.is_apart_from_its_blocks(h),
        })
    }

    pub fn is_apart_from_its_blocks(&self, h: TmId) -> bool {
        self.tree.marks(h).has(Marks::WHOLE_PATH)
    }

    /// The data type `ty` has the levels and parameters of the blocks around.
    fn in_its_blocks(&mut self, cx: Cx, known: Known, ty: Val, at: Place) -> Res {
        let shared = self.shared_here(cx, known.item, known.shared);
        if shared == (0, 0) {
            return Ok(());
        }
        let levels = self.m.levels_at(ty);
        let mut levels = self.m.terms.levels(levels).to_vec();
        let own = self.levels_left_out(cx, known.item, shared.0, shared, at)?;
        levels[..shared.0 as usize].copy_from_slice(self.m.terms.levels(own.all));
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let mut args = self.m.parts(ty).from(2).to_vec();
        for k in 0..shared.1 as usize {
            let dom = match self.calls.heads.left_open {
                true => {
                    let dom = self.m.data(known.sort.0).params[k];
                    self.m.eval_with(Scope::empty(lv), &args[..k], dom)
                }
                false => Val::NONE,
            };
            args[k] = self.block_parameter_at(cx, k, dom, at)?;
        }
        let own = self.m.data_value(known.sort.0, known.sort.1, lv, &args);
        let refuse = move |el: &mut El<'_, '_>, reason| {
            TypeMismatch::BareConstructorAtOtherParameters {
                constructor: Thing::Item(known.item),
                expected: el.show(cx, ty),
                reason,
            }
            .at(at)
        };
        let site = Site::new(cx, at, Late::Says(std::rc::Rc::new(refuse)));
        self.same(site, None, [ty, own], false, refuse).map(drop)
    }

    /// The one constructor of that name.
    fn only_con(&mut self, w: &Written) -> Res<Option<Known>> {
        let (all, call) = (&self.tree[w.cons], self.tree.at(w.e));
        let known = all
            .iter()
            .map(|&g| self.known_con(g))
            .collect::<Option<Vec<_>>>();
        let unadmitted =
            || DependsOnUnadmitted::DataTypeOfAConstructorNotAdmitted { call }.at(w.name);
        Ok(known
            .ok_or_else(unadmitted)?
            .pop()
            .filter(|_| all.len() == 1)
            .map(|it| w.here(it)))
    }

    fn behind_binders(&mut self, cx: Cx, ty: Val) -> Behind {
        let (mut terms, mut dims, mut end) = (0, 0, self.m.former(ty));
        let mut cube = end;
        loop {
            let depth = cx.depth() + terms + dims;
            cube = if dims == 0 { end } else { cube };
            let next = match self.m.view(end) {
                View::Pi(..) => {
                    let dom = self.m.pi_dom(end);
                    match self.m.view(dom) {
                        View::Interval => dims += 1,
                        View::CofSort | View::ProofSort(_) => break,
                        _ if dims > 0 => break,
                        _ => terms += 1,
                    }
                    let x = self.m.variable(depth, dom).1;
                    self.m.pi_cod(end, x)
                }
                View::Ext(n, ..) => {
                    let at = self.m.new_dims(depth, end);
                    dims += n;
                    self.m.family(end, at)
                }
                _ => break,
            };
            end = self.m.former(next);
        }
        Behind {
            terms,
            dims,
            cube,
            end,
        }
    }

    /// The type shows fewer binders, and what stands behind them is stuck on a hole.
    pub fn a_hole_binds_the_rest(&mut self, cx: Cx, ty: Val, binders: u32) -> bool {
        self.sketch && {
            let behind = self.behind_binders(cx, ty);
            behind.terms + behind.dims < binders && self.is_a_holes(behind.end)
        }
    }

    pub fn check_con(&mut self, cx: Cx, e: TmId, h: TmId, gives: Gives, goal: Goal) -> Res<Out> {
        if gives.more.is_empty() {
            self.now.around += 1;
            let found = self.chain(cx, e, goal);
            self.now.around -= 1;
            if let Some(out) = found? {
                return Ok(out);
            }
        }
        let w = self.written_con(e, h, gives, 0)?;
        self.check_written(cx, w, goal)
    }

    /// Constructors of data types with no index at just their fields, each the last field of the one before.
    /// It is a loop, however long the literal is. None: the text is no such constructor.
    fn chain(&mut self, mut cx: Cx, mut e: TmId, goal: Goal) -> Res<Option<Out>> {
        self.m.meter.probe();
        let (mut open, mut ty, want) = (Vec::new(), goal.ty, goal.want);
        let goal = |ty, named| Goal {
            want: want || named,
            ..Goal::part(ty)
        };
        let mut last = loop {
            let (h, args) = self.head_and_args(e);
            let form = match self.tree[h] {
                Text::Con(_) => self.m.former(ty),
                _ => self.m.open(ty),
            };
            let known = match (self.tree[h], self.m.view(form)) {
                (Text::Con(cons), View::Data(d, sort, ..)) => (self.tree[cons].iter())
                    .filter_map(|&g| self.known_con(g))
                    .find(|it| it.sort == (d, sort) && it.dims == 0 && it.explicit == it.fields),
                _ => None,
            };
            let written = |a: &Arg| matches!(a.kind, ArgKind::Explicit(_));
            let whole =
                |it: &Known| args.len() as u32 == it.fields && self.tree[args].iter().all(written);
            let known =
                known.filter(|it| it.fields > 0 && whole(it) && self.m.indices(form).is_empty());
            let Some(known) = known else {
                let Some(&(call, known, _, _, so_far, _)) = open.last() else {
                    return Ok(None);
                };
                let (moves, found) = (self.m.moves(), self.check(cx, e, goal(ty, false)));
                break found
                    .map_err(|no| self.in_a_field(cx, (call, e), known, so_far, moves, no))?;
            };
            if !open.is_empty() {
                self.m.a_rule();
                cx = self.arrived(cx, e);
            }
            if !self.is_apart_from_its_blocks(h) {
                self.in_its_blocks(cx, known, form, self.tree.at(h))?;
            }
            let (info, at) = (
                self.m.con_of(known.con).3,
                Scope::empty(Lenv::of(self.m.part(form, 0))),
            );
            let (mut values, mut terms, call, own) =
                (self.m.params(form).to_vec(), Vec::new(), e, ty);
            for (k, arg) in self.tree[args].iter().enumerate() {
                let ArgKind::Explicit(field) = arg.kind else {
                    unreachable!()
                };
                (e, ty) = (field, self.m.eval_with(at, &values, info.fields[k]));
                if k + 1 < args.len() {
                    let (moves, found) =
                        (self.m.moves(), self.check(cx, e, goal(ty, info.named[k])));
                    let out = found.map_err(|no| {
                        let so_far = (at, self.m.mk_tuple(values.iter().copied()));
                        self.in_a_field(cx, (call, e), known, so_far, moves, no)
                    })?;
                    values.push(out.val.some().unwrap_or(Val::STAR));
                    terms.push(out.tm);
                }
            }
            let so_far = (at, self.m.mk_tuple(values));
            open.push((call, known, cx, terms, so_far, own));
        };
        while let Some((e, known, cx, mut terms, (at, so_far), ty)) = open.pop() {
            terms.push(last.tm);
            let fields = self.m.parts(so_far).from(known.params as usize).iter();
            last.val = match want {
                true => self
                    .m
                    .con_value(known.con, &Vec::from_iter(fields.chain([last.val]))),
                false => Val::NONE,
            };
            last.tm = self.mk(Node::Con(known.con, &terms));
            if self.mode.hovers {
                let it = (Thing::Item(known.item), known.skeleton, known.ty);
                self.hover_link((cx, e), it, (at, so_far), &terms);
            }
            if !open.is_empty() {
                self.hover_node(cx, e, Shows::Checked, last.tm, ty);
            }
            self.mark_read(e);
            self.mark_read_as(e, last.tm);
            if self.mode.asked.goals && !open.is_empty() {
                self.note_the_goal(cx, e, ty);
            }
            if !open.is_empty() {
                self.hover_node(cx, e, Shows::Checked, last.tm, ty);
            }
            self.stands_at(last.tm, self.tree.at(e));
        }
        Ok(Some(last))
    }

    /// The refusal of a field, with the constructor at the parameters and fields before it.
    #[cold]
    fn in_a_field(
        &mut self,
        cx: Cx,
        (call, field): (TmId, TmId),
        known: Known,
        (at, before): (Scope, Val),
        moves: u32,
        no: Finding,
    ) -> Finding {
        let before = self.m.parts(before).to_vec();
        let past = |t, _| match self.m.node(t) {
            Node::Pi(_, cod) => cod,
            _ => unreachable!(),
        };
        let ty = before.iter().fold(known.ty, past);
        let ty = self.m.eval_with(at, &before, ty);
        no.within(InACall {
            call: self.tree.at(call),
            argument: self.tree.at(field),
            head: Thing::Item(known.item),
            ty: self.show(cx, ty),
            solved: self.m.moves() != moves,
        })
    }

    fn check_written(&mut self, cx: Cx, w: Written, goal: Goal) -> Res<Out> {
        self.m.meter.probe();
        let (behind, at) = (self.behind_binders(cx, goal.ty), self.tree.at(w.e));
        if w.open > behind.terms && (behind.dims > 0 || !behind.end.stuck()) {
            return Err(self.leaves_more_open(cx, &w, goal, behind.terms));
        }
        let View::Data(d, sort, ..) = self.m.view(behind.end) else {
            if let Some(b) = self.m.blocker(behind.end) {
                return self.con_at_an_open_type(cx, w, goal, behind, b);
            }
            let expected = self.show(cx, goal.ty);
            return Err(ConstructorOfWrongType::AtNoDataType { expected }.at(at));
        };
        let mut all = self.tree[w.cons].iter();
        let of_it = |&g| (self.known_con(g).filter(|it| it.sort == (d, sort))).map(|it| w.here(it));
        let Some(known) = all.find_map(of_it) else {
            let (call, expected) = (at, self.show(cx, goal.ty));
            return Err(ConstructorOfWrongType::OfAnotherDataType { call, expected }.at(w.name));
        };
        if known.dims > 0 {
            return self.check_path_con(cx, w, known, goal, behind);
        }
        if behind.dims > 0 {
            return Err(TypeMismatch::PointConstructorAtAPath {
                constructor: Thing::Item(known.item),
                expected: self.show(cx, goal.ty),
                own: None,
            }
            .at(at));
        }
        match self.lacks_fields(&w, known) && self.missing(known, w.explicit) == behind.terms {
            true => self.check_function_form(cx, w, known, goal),
            false => self.check_point(cx, w, known, goal, behind.terms),
        }
    }

    /// A point constructor, in no section, that lacks explicit arguments.
    fn lacks_fields(&self, w: &Written, known: Known) -> bool {
        known.dims == 0
            && w.explicit < known.explicit
            && !matches!(self.tree[w.e], Text::Section(..))
    }

    fn check_function_form(&mut self, cx: Cx, w: Written, known: Known, goal: Goal) -> Res<Out> {
        let found = self.as_its_function(cx, w, known, goal);
        found.map_err(|no| self.as_its_lambda(cx, w, known, goal, no))
    }

    /// For words: the refusal that the λ over its missing fields would get; if that λ fits, the refusal says so.
    #[cold]
    fn as_its_lambda(&mut self, cx: Cx, w: Written, it: Known, goal: Goal, no: Finding) -> Finding {
        let whole = matches!(
            no.matter,
            Matter::TypeMismatch(TypeMismatch::OfATerm { .. })
        );
        if !self.wording || !whole || no.at != self.tree.at(w.e) || self.calls.cons.as_a_lambda {
            return no;
        }
        // (what has been read may have told another type)
        let (left, behind) = (
            self.missing(it, w.explicit),
            self.behind_binders(cx, goal.ty),
        );
        let own =
            matches!(self.m.view(behind.end), View::Data(d, sort, ..) if (d, sort) == it.sort);
        if (behind.terms, behind.dims) != (left, 0) || !own && !behind.end.stuck() {
            return no;
        }
        let (trial, mark) = (self.begin_trial(), self.mark());
        self.calls.cons.as_a_lambda = true;
        let its = self.check_point(cx, w, it, goal, left).err();
        self.calls.cons.as_a_lambda = false;
        // (a signature's implicit places want binders of their own)
        let fits = its.is_none() && self.still_waiting(mark).is_empty() && goal.ahead == 0;
        let no = self.refusal_of(trial, its.filter(blames_the_text), no);
        match fits {
            true => no.aside(Aside::ItsLambdaFits(Thing::Item(it.item), left)),
            false => no,
        }
    }

    /// It is the function of its signature, and meets the goal as a name does. The goal binds the fields that remain, and the term is the
    /// constructor over them.
    fn as_its_function(&mut self, cx: Cx, w: Written, known: Known, goal: Goal) -> Res<Out> {
        let left = self.missing(known, w.explicit);
        let (inner, names, end) = self.past_binders(cx, goal.ty, left);
        // (all is read at the depth of the term's body, out of the binders' reach)
        let apart = (self.m).restate(inner.k, &Vec::from_iter(cx.depth()..inner.depth()));
        let apart = self.with_values(inner, apart);
        let end = self.m.former(end);
        let shown = matches!(self.m.view(end), View::Data(d, sort, ..) if (d, sort) == known.sort);
        // (what fills a hole may name no binder, so until then it is read as its λ)
        let mut open = Vec::new();
        if shown && self.sketch {
            self.open_in_value(end, &mut open);
        }
        if (open.iter()).any(|&on| matches!(on, On::Blank(b) if self.role(b) == Role::Hole)) {
            return self.check_point(cx, w, known, goal, left);
        }
        if shown {
            self.in_its_blocks(inner, known, end, w.name)?;
        }
        let mut prefix = match shown {
            true => self.con_outside([apart, inner], known, (end, cx.depth()), w.name)?,
            false => self.stating(apart, known, w.name)?,
        };
        if let Head::Const(what, ..) = &mut prefix.head {
            *what = Const::Short(known.con);
        }
        let body = (self.apply(apart, w.e, prefix, w.gives, End::Check(goal), false)?)
            .out
            .tm;
        let lam = |t, &x| self.m.out().lam(x, Binder::Term, t);
        Ok(Out::term(names.iter().rev().fold(body, lam)))
    }

    /// The constructor at the parameters of `ty`, its data type, as they are outside the binders, which begin at level `from`.
    /// `Val::STAR` stands for a parameter that is left to be found.
    fn con_outside(
        &mut self,
        [apart, inner]: [Cx; 2],
        known: Known,
        (ty, from): (Val, u32),
        at: Place,
    ) -> Res<Prefix> {
        let (mut prefix, mut all) = (self.con_at(known, ty, at), self.m.params(ty).to_vec());
        let (lv, params) = (
            Lenv::of(self.m.part(ty, 0)),
            &self.m.data(known.sort.0).params,
        );
        // (those that a later type names, and those that are not known to be as they are shown)
        let (mut named, mut left) = (BitSet::NONE, BitSet::NONE);
        for (k, &dom) in params.iter().enumerate() {
            (self.m.variables_in(dom).iter()).for_each(|x| named.add(k - 1 - x));
        }
        for (k, &dom) in params.iter().enumerate() {
            let (shown, named) = (all[k], named.has(k));
            // (it has its type only at those before it as they are shown)
            let waits = (self.m.variables_in(dom).iter()).any(|x| left.has(k - 1 - x));
            // (what is compared with one that is stuck on a blank would wait)
            let outside = self.m.reach(shown, &mut self.matches.reach) <= from;
            let head = (!named && shown.meta()).then(|| match outside {
                true => self.m.open(shown),
                false => self.m.former(shown),
            });
            let stuck = head.filter(|&it| !it.waits() && self.m.blocker(it).is_some());
            let bare = stuck.is_none_or(|it| matches!(self.m.view(it), View::Blank(..)));
            if !waits && bare && outside {
                continue;
            }
            if waits || stuck.is_some() {
                all[k] = Val::STAR;
                left.add(k);
                continue;
            }
            let (con, part) = (prefix.thing, Thing::Position(k as u32));
            let dom = self.m.eval_with(Scope::empty(lv), &all[..k], dom);
            let applied = false;
            let origin = BlankOrigin::StatedByCon { con, part, applied };
            all[k] = self.blank(apart, dom, at, origin, Role::Free).1.val;
            // (what differs is told of the whole type)
            let site = Site::new(inner, at, Late::Types);
            let held = self.compare(site, Some(dom), all[k], shown, false)?;
            if !matches!(held, Compared::Held) {
                left.add(k);
            }
        }
        if let Head::Const(.., leading) = &mut prefix.head {
            *leading = Leading::Shown(self.m.mk_tuple(all));
        }
        Ok(prefix)
    }

    /// The first binders of the type, so many at most: where they are bound, their names, and what stands behind them.
    fn past_binders(&mut self, mut cx: Cx, mut ty: Val, most: u32) -> (Cx, Vec<Name>, Val) {
        let mut names = Vec::new();
        while (names.len() as u32) < most
            && let pi = self.m.former(ty)
            && let View::Pi(..) = self.m.view(pi)
        {
            let (dom, name) = (self.m.pi_dom(pi), self.m.terms.binder(self.m.text_in(pi)));
            let x;
            (cx, x) = self.bind(cx, Called::Hint(name), dom);
            // (what does not name the binder does not hold it)
            let named = matches!(self.m.view(pi), View::Pi(_, cod) if self.m.names_inner(cod, 1));
            ty = self.m.pi_cod(pi, if named { x } else { Val::ZERO });
            names.push(name);
        }
        (cx, names, ty)
    }

    #[cold]
    fn leaves_more_open(&mut self, cx: Cx, w: &Written, goal: Goal, binds: u32) -> Finding {
        let (open, expected) = (w.open, self.show(cx, goal.ty));
        let it = ExpectedFunctionType::SectionLeavesMoreOpenThanIsBound {
            open,
            expected,
            binds,
        };
        it.at(self.tree.at(w.e))
    }

    /// Behind so many binders stands its data type, or an open type, which it says.
    fn check_point(
        &mut self,
        cx: Cx,
        w: Written,
        known: Known,
        goal: Goal,
        binders: u32,
    ) -> Res<Out> {
        let (fits, at) = (
            self.fits_the_binders(cx, &w, known, goal, binders),
            self.tree.at(w.e),
        );
        if w.open > binders {
            return Err(self.leaves_more_open(cx, &w, goal, binders));
        }
        self.under_binders(cx, w, goal, binders, &mut |el, inner, gives, rest| {
            let mut ty = el.m.former(rest.ty);
            if let (true, (d, sort)) = (ty.stuck(), known.sort) {
                let indices = &el.m.data(d).sorts[sort as usize].indices;
                let from = el.m.blocker(ty).map(blank);
                let (lv, args) = el.stated_anew(inner, known, (indices, from), at)?;
                let own = el.m.data_value(d, sort, lv, &args);
                el.builds((inner, at), known, (cx, goal.ty), [ty, own])?;
                ty = own;
            }
            el.in_its_blocks(inner, known, ty, w.name)?;
            let prefix = el.con_at(known, ty, w.name);
            // what is written is told before the count
            if let Err(no) = &fits {
                el.apply(inner, w.e, prefix, gives, End::Keep, false)?;
                return Err(no.clone());
            }
            let end = End::Check(rest);
            Ok(el.apply(inner, w.e, prefix, gives, end, rest.want)?.out)
        })
    }
