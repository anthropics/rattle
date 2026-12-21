























                            [a, b].map(|it| self.m.entry_type(it, FIELDS, k, |_, j| earlier[j]));
                            all.push(under.at(self.m.family(a, there), [u, w]));
                            return Some(under.at(ty, types));
                        .take_while(|&k| ours.len() == theirs.len() && ours[k] == theirs[k])
                        [a, b].map(|v| self.m.proj(v, l)),
                        earlier.push(self.bind(depth, &mut under, ours[k], types[0]));
                        if let [Some(u), Some(w)] = [a, b].map(|it| self.m.on_a_face(it, there)) {
                        if self.differ(depth, &under.at(ty, types)) {
                        let mut there = dims.to_vec();
                        let there = self.m.run_of(&there);
                        let types =
                        return Some(doms);
                        self.m.field_type(ty, a, k),
                        there.sides[k] = sides[k];
                        there[k] = end;
                        }
                        }
                    (!over_a_proof(self, a)).then_some(())?;
                    )
                    ..it.clone()
                    .all(|v| matches!(v.tag(), Tag::Con | Tag::Con0))
                    .iter()
                    .or(last);
                    .then_some(there)
                    [a, b].map(|e| self.m.ext_app(e, dims, ty)),
                    [xs.get(k), ys.get(k)],
                    apart += self.differ(depth, &it.at(ty, [u, w])) as u32;
                    continue;
                    for (k, end) in (0..dims.len()).flat_map(|k| [(k, Val::ZERO), (k, Val::ONE)]) {
                    for k in (0..ours.len())
                    if read(self, &there.at(there.ty, [sides[k]; 2]), SHORT) == Some(true) {
                    if self.differ(depth, &doms) {
                    if self.m.parts(e).from(1).same(self.m.parts(f).from(1)) =>
                    it.at(
                    let [e, f] = [e, f].map(|it| self.eliminator(it));
                    let [ours, theirs] = [ours, theirs].map(|it| self.m.terms.labels(it));
                    let [x, y] = heads.map(|v| self.spine(v));
                    let [xs, ys] = [e, f].map(|it| self.m.parts(it).from(2));
                    let all = self.arguments(it, a, xs, ys);
                    let all = self.arguments(it, a, xs, ys);
                    let dims = self.dimensions(depth, &mut under, a);
                    let doms = it.at(ty, [a, b].map(|pi| self.m.pi_dom(pi)));
                    let mut all = vec![under.at(ty, [a, b].map(|it| self.m.family(it, dims)))];
                    let mut earlier = Vec::new();
                    let ty = self.type_at(&x.at(k))?;
                    let x = self.bind(depth, &mut under, binder(self, a), doms.sides[0]);
                    None
                    past_metas: false,
                    Q::new(depth + under).until(until),
                    self.arguments(it, e, xs, ys)
                    self.below(depth, &it)
                    self.between_spines(depth, &it, &x, &y)
                    self.first_of(depth, all, false)
                    self.first_of(depth, all, false)
                    self.first_of(depth, all, false)
                    self.first_of(depth, vec![it.at(ty, [x, y])], false)
                    self.in_head_form(&mut it);
                    self.m.entry_type(ty, at, k, |_, j| xs.get(j)),
                    self.m.family(ty, dims),
                    Some(under.at(ty, [a, b].map(|pi| self.m.pi_cod(pi, x))))
                    Unfolding::Nothing.into(),
                    v,
                    {
                    }
                    }
                    }
                    }
                &Pair {
                (&Frame::App(u), &Frame::App(w)) => vec![it.at(self.type_at(&x.at(k))?, [u, w])],
                (&Frame::Elim(e), &Frame::Elim(f)) => {
                (&Frame::ExtApp(e), &Frame::ExtApp(f))
                (Frame::Proj(f), Frame::Proj(g)) if f == g => continue,
                (View::Data(d, s, _, xs), View::Data(e, t, _, ys)) if (d, s) == (e, t) => {
                (View::Ext(n, ..), View::Ext(k, ..)) if n == k => {
                (View::Pi(..), View::Pi(..)) => {
                (View::Record(d, _, xs), View::Record(e, _, ys)) if d == e => {
                (View::RecTy(ours, _), View::RecTy(theirs, _)) => {
                (View::Sub(x, ..), View::Sub(y, ..)) => {
                )
                )
                ))
                ..first
                // (`first_of` has found a part that ends elsewhere)
                _ => None,
                _ => return false,
                _ => return None,
                _ if self.m.is_frame(v) => self.m.open(self.m.part(v, 0)),
                break;
                break;
                depth,
                false => {
                for k in (0..2).filter(|_| computed) {
                if let (&Frame::App(u), &Frame::App(w)) = both {
                it.at(
                Kind::Elim | Kind::StuckHCom => return true,
                Kind::StuckCoe | Kind::StuckTCoe => self.m.force(self.m.part(v, 3)),
                let (name, dom) = (binder(self, ty), self.m.pi_dom(ty));
                let [x, y] = [a, b].map(|v| self.spine(v));
                let dims = self.dimensions(depth, &mut under, ty);
                let field = |(k, &l)| {
                let fields = labels.map(field).collect();
                let labels = self.m.terms.labels(self.m.labels(ty)).iter().enumerate();
                let mut there = Pair { sides: heads, ..it };
                let x = self.bind(depth, &mut under, name, dom);
                matches!(self.m.view(it.ty), View::Data(of, ..) if of == self.m.con_ref(c).data);
                None => break,
                None => {}
                past_metas: true,
                r.quote_as_a_graph(
                return (computed && read(self, &there, most).is_some())
                return found;
                return Some(next);
                return Some(next);
                self.between_spines(depth, it, &x, &y)
                self.first_of(depth, fields, true)
                self.force(v).v
                self.m.force(v)
                Some(false) => last = Some(next.clone()),
                Some(next) => it = next,
                Some(next) if !next.past_metas => return false,
                Some(true) => return Some(next),
                Some(under.at(
                Some(under.at(self.m.pi_cod(ty, x), [a, b].map(|f| self.m.app(f, x))))
                true => {
                {
                || !sides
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
                },
                };
            (!(Machine::is_literal(a) && Machine::is_literal(b))).then_some(())?;
            (c == d && its).then_some(())?;
            (depth + it.bound[0]) as usize,
            (r.steps() <= until && both.iter().all(outside)).then(|| both.iter().all(short))
            (View::Rigid(d, lv, _), View::Rigid(e, lw, _)) => d == e && lv.levels() == lw.levels(),
            (View::Var(k), View::Var(l)) => k == l,
            )
            ..it
            ..it.clone()
            ..self.clone()
            .all(|&it| matches!(self.m.view(it), View::Ext(1, ..))))
            .below(
            .chain(&way)
            .collect()
            .filter_map(head)
            .flat_map(|it| it.sides)
            .is_some()
            .iter()
            .iter()
            _ => false,
            _ => false,
            _ => None,
            _ if a.stuck() && b.stuck() => {
            asked,
            asked: true,
            bound,
            ends.reverse();
            false => sure && *k == last || self.differ(depth, it),
            for (k, both) in x.frames.iter().zip(&y.frames).enumerate() {
            found = (apart > 1).then_some(at).or(found);
            head.is_some_and(|it| matches!(self.m.view(it), View::Var(METAS..)))
            if !it.sides.iter().all(|v| v.stuck()) {
            if !matches!(heads[0], Some((d, true)) if heads[0] == heads[1] && natives.contains(&d))
            if !plain
            if eta {
            if it.asked {
            if let found @ Some(_) = self.first_of(depth, all, false) {
            in_the_cube,
            it = next.at(self.m.force(next.ty), sides);
            it = next;
            it.sides[0],
            it.sides[1],
            it.ty,
            let ((c, xs), (d, ys)) = self.m.as_con(a).zip(self.m.as_con(b))?;
            let (at, ty, info) = (self.m.con_ref(c).at, it.ty, self.m.con_of(c).3);
            let (sides, heads) = (it.sides, it.sides.map(|v| self.m.force(v)));
            let [a, b] = it.sides;
            let [a, b] = types.map(|it| self.m.on_a_face(it, end));
            let [found, ty] = types.map(|it| self.m.family(it, end));
            let [x, y] = it.sides.map(|v| self.spine(v));
            let all = match both {
            let both = (it.sides).map(|v| {
            let dom = r.m.force(dom);
            let dom = r.m.pi_dom(pi);
            let end = self.m.run_of(&[end]);
            let field = |k| {
            let fields = Vec::from_iter((0..xs.len()).map(field));
            let head = self.spine(v).head;
            let head = v.stuck().then(|| self.spine(v).head);
            let heads = [&x, &y].map(|it| self.rigid(it.head));
            let its =
            let k = (xs.iter().zip(ys.iter())).position(|(x, y)| [x, y] == next.sides)?;
            let mut apart = 0;
            let next = match it.ty != Val::NONE && heads.iter().all(|v| v.stuck()) {
            let next = self.first_of(depth, fields, true)?;
            let outside = |&t: &_| !crate::elab::names_a_variable(r.ts, t, under);
            let plain = info.recs[k].as_ref().is_some_and(|it| it.doms == 0);
            let short = |&t: &_| crate::elab::termmap::size_at_most(r.ts, t, most).is_some();
            let sides = next.sides.map(|v| self.force(v).v);
            let Some(next) = next.filter(|it| !it.in_the_cube) else {
            let under = it.bound[0];
            let until = r.steps() + 64 * SHORT as u64;
            let v = Some(self.m.force(v)).filter(|v| v.stuck())?;
            match read(self, &next, most) {
            match self.below(depth, &it) {
            next = self.below(depth, &it);
            None,
            Pair {
            past_metas,
            past_metas: it.past_metas && !it.asked,
            r.m.kind_of(dom) == Some(Kind::ProofSort)
            return Some((way.pop()?, parted, [true, false]));
            return Some((way.swap_remove(at), parted, [false; 2]));
            return true;
            return true;
            self.in_head_form(&mut it);
            self.in_head_form(&mut it);
            self.m.conv_ty(depth as usize, found, ty).then_some(())?;
            self.rigid(head).map(|it| it.0)
            self.step();
            sides,
            sides,
            Some((end, [a?, b?]))
            Some(self.way_to_the_refusal(depth, Pair::new(ty, sides))).filter(|it| !it.is_empty())
            true => !self.ends_at_a_metavariable(depth, it),
            ty,
            ty,
            v = match self.m.kind(v) {
            View::Data(..) => self.between_constructors(depth, it.clone()),
            View::Ext(..) => {
            View::Nothing => match (self.m.view(a), self.m.view(b)) {
            View::Pi(..) => {
            View::Pi(..) if over_a_proof(self, ty) => None,
            View::Pi(..) | View::Ext(..) => true,
            View::RecTy(..) | View::Record(..) => !it.sides.iter().all(|&v| self.force(v).glued),
            View::RecTy(..) | View::Record(..) => {
            View::Sub(of, ..) => Some(it.at(of, [a, b].map(|v| self.m.out_s(v)))),
            View::Type(_) => Some(it.at(Val::NONE, [a, b])),
            way = self.way_to_the_refusal(depth, Pair::new(Val::NONE, types));
            way.push(it);
            {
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
            } else {
            });
            },
            },
            };
            };
            };
            };
            };
        !self.m.conv(
        &mut self,
        &mut self,
        (0..).zip(xs.iter().zip(ys.iter())).map_while(one).collect()
        (most, computed): (usize, bool),
        (one_head && x.frames.len() == y.frames.len()).then_some(())?;
        (read(self, &first, most) != Some(true)).then_some(())?;
        (types
        )
        );
        .then_some(())?;
        // (parts differ, and each of them ends so)
        [first]
        all
        all.reverse();
        depth: u32,
        depth: u32,
        ends.into_iter().find_map(|(end, sides)| {
        false
        first: Pair,
        for (at, it) in way.iter().enumerate().rev().skip(1) {
        for (k, both) in x.frames.iter().zip(&y.frames).enumerate() {
        found
        if !self.differ(depth, it) {
        if ends[0].1[0] == ends[1].1[0] {
        if let Some(at) = self.within(64 * SHORT as u64, around).flatten() {
        if self
        if waits.is_some() {
        if way.is_empty() {
        it.bound = [it.bound[0] + 1, self.bound.len() as u32];
        it.in_the_cube |= x.tag() != Tag::Var;
        it.sides = it.sides.map(|v| {
        it.sides.into_iter().any(open)
        it.ty = self.m.force(it.ty);
        let (bound, in_the_cube, past_metas, asked) = Default::default();
        let (it, _) = all.into_iter().zip(1..).find(differs)?;
        let (mut it, mut last) = (
        let (mut way, mut next) = (Vec::new(), self.differ(depth, &first).then_some(first));
        let (ty, [a, b], mut under) = (it.ty, it.sides, it.clone());
        let all = (0..self.m.binds(ext)).map(|_| self.bind(depth, it, Name(0), Val::INTERVAL));
        let all = Vec::from_iter(all);
        let around = |r: &mut Self| r.arithmetic_around(depth, natives, &way);
        let at = |after: u32| Some(self.bound[after.checked_sub(1)? as usize]);
        let binder = |r: &Self, pi: Val| r.m.terms.binder(r.m.text_in(pi));
        let differs = |(it, k): &(Pair, usize)| match it.past_metas {
        let eta = match self.m.view(it.ty) {
        let for_good = !may_open && !last.sides.iter().any(|&v| self.m.force(v).stuck());
        let head = |v| {
        let inside_out = std::iter::successors(at(it.bound[1]), |it| at(it.2));
        let last = all.len();
        let last = way.pop()?;
        let may_open = all.any(|v| v.stuck() && self.spine(v).head.tag() != Tag::Var);
        let mut all = Vec::from_iter(inside_out.map(|it| (it.0, it.1)));
        let mut all = way.iter().flat_map(|it| [it.ty, it.sides[0], it.sides[1]]);
        let mut at = |end| {
        let mut ends = [at(Val::ZERO)?, at(Val::ONE)?];
        let mut found = None;
        let mut it = Pair {
        let mut way = self.way_at_an_end(depth, types).unwrap_or_default();
        let one = |(k, (x, y))| Some(it.at(self.type_at(&At::Arg(holder, k))?, [x, y]));
        let one_head = match (self.m.view(x.head), self.m.view(y.head)) {
        let open = |v: Val| {
        let over_a_proof = |r: &mut Self, pi| {
        let parted = way.last()?.sides;
        let read = |r: &mut Self, it: &Pair, most| {
        let ty = self.m.force(ty);
        let types = types.map(|it| self.m.force(it));
        let wait = |it: &Pair| it.sides.iter().all(|&v| self.waits_to_eliminate(v));
        let waits = way.iter().position(wait);
        let way = self.way_to_the_refusal(depth, first.clone());
        let x = self.m.variable(depth + it.bound[0], ty).1;
        loop {
        loop {
        loop {
        match self.m.view(ty) {
        natives: &[DefId],
        None
        Pair {
        Pair {
        self.bound.push((name, ty, it.bound[1]));
        self.m.meter.probe();
        self.m.run_of(&all)
        self.step();
        Some((last, parted, [false, for_good]))
        Some(Pair {
        types: [Val; 2],
        way
        way.truncate(waits.map_or(way.len(), |at| at + 1));
        while let Some(mut it) = next {
        while v.stuck() {
        x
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
        })
        })
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<(Pair, [Val; 2], [bool; 2])> {
    ) -> Option<Pair> {
    /// `a + b + 0` against `a + b` is no matter of `a + b` against `a`.
    /// `most`: the nodes of a short side. `computed`: the last is the one at which they part, with a long side in head form.
    /// `NONE`: two types
    /// A recursive field that is a constructor on both sides is no judgment of its own.
    /// An elimination that waits, or a value stuck on one. Two such are compared by code that no author wrote.
    /// how many variables were bound on the way, and the place after the last of them in `Reader::bound`
    /// Of a long judgment that does not hold, the first short one on the way to a difference at no metavariable, or else the last, of those that name nothing that was bound on the way.
    /// Of the calls of native operations right around the last judgment, the outermost pair that differs in more than one argument. It is told whole:
    /// one of them is of the cube, or a face was assumed
    /// only whether there is another difference is asked
    /// stuck but on a variable, and its sides on nothing. Two types of paths are asked of their ends, of a `refl` the second end first. `natives`: the native operations.
    /// The axioms and sealed constants that head the sides on the way.
    /// The first that does not hold. `sure`: one does not, so the last is not asked.
    /// The judgment at which two types differ, as it is shown, and the two sides at which they part; whether it is the outermost pair of eliminations that wait, with the refusal beneath them; and whether nothing on the way is
    /// The judgments from `first` down, with their sides in head form; none, if it holds.
    /// The variables that were bound on the way to it, with their types.
    /// what differs at a metavariable alone is passed over
    asked: bool,
    bound: [u32; 2],
    fn arguments(&mut self, it: &Pair, holder: Val, xs: Run<'h>, ys: Run<'h>) -> Vec<Pair> {
    fn arithmetic_around(&mut self, depth: u32, natives: &[DefId], way: &[Pair]) -> Option<usize> {
    fn at(&self, ty: Val, sides: [Val; 2]) -> Pair {
    fn below(&mut self, depth: u32, it: &Pair) -> Option<Pair> {
    fn between_constructors(&mut self, depth: u32, mut it: Pair) -> Option<Pair> {
    fn between_spines(&mut self, depth: u32, it: &Pair, x: &Spine, y: &Spine) -> Option<Pair> {
    fn bind(&mut self, depth: u32, it: &mut Pair, name: Name, ty: Val) -> Val {
    fn differ(&mut self, depth: u32, it: &Pair) -> bool {
    fn dimensions(&mut self, depth: u32, it: &mut Pair, ext: Val) -> Run<'h> {
    fn ends_at_a_metavariable(&mut self, depth: u32, it: &Pair) -> bool {
    fn first_of(&mut self, depth: u32, all: Vec<Pair>, sure: bool) -> Option<Pair> {
    fn in_head_form(&mut self, it: &mut Pair) {
    fn way_at_an_end(&mut self, depth: u32, types: [Val; 2]) -> Option<Vec<Pair>> {
    past_metas: bool,
    pub(crate) fn a_short_part(
    pub(crate) fn assumed_where_they_differ(&mut self, depth: u32, first: Pair) -> Vec<DefId> {
    pub(crate) fn bound_on_the_way(&self, it: &Pair) -> Vec<(Name, Val)> {
    pub(crate) fn new(ty: Val, sides: [Val; 2]) -> Pair {
    pub(crate) fn refused_at(
    pub(crate) fn waits_to_eliminate(&mut self, mut v: Val) -> bool {
    pub(crate) fn way_to_the_refusal(&mut self, depth: u32, first: Pair) -> Vec<Pair> {
    pub(crate) in_the_cube: bool,
    pub(crate) sides: [Val; 2],
    pub(crate) ty: Val,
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
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The way to the judgment at which conversion answers "different". Each judgment that does not hold comes down
//! to others, in order, of which the first that does not hold is the next.
/// The most nodes of a side that is short.
impl Pair {
impl<'h> Reader<'_, 'h> {
pub(crate) const SHORT: usize = 200;
pub(crate) struct Pair {
use antt_terms::syntax::DefId;
use antt_values::{FIELDS, Kind, Machine, Name, Run, Tag, Val, View};
use super::read::{At, Frame, METAS, Q, Reader, Spine, Unfolding};
}
}
}
