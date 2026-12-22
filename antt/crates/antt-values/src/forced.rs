





















                            (terms.node(r), terms.node(s))
                        && let (Node::Var(x), Node::Zero | Node::One) =
                        .collect()
                        .flatten()
                        .into_iter()
                        .map(|&k| k as usize)
                        let read = self.shows_read(family);
                        self.rigid(walk, u, &under.more(n, Some(x)), read);
                        walk.applied.add(place);
                    .for_each(|&a| _ = self.rigid(walk, a, under, false));
                    .for_each(|&x| _ = self.rigid(walk, x, under, false));
                    .iter()
                    both.next()
                    if (handed || !args.is_empty()) && !walk.places.has(place) {
                    if let Node::Eq(r, s) = terms.node(face)
                    let (ty, levels) = (self.type_text(d), self.inst_levels(inner.levels, ls));
                    let beyond = (inner.places.down(args.len())).and(&BitSet::first(more as usize));
                    let dropped = self.dropped_by(other, held);
                    let place = (walk.params - 1 - (x - under.0)) as usize;
                    let read = self.shows_read(ty);
                    let read = |it: &(&Tm, usize)| !dropped.has(it.1);
                    return true;
                    self.rigid(walk, field, &under.more(k, None), true);
                    self.rigid(walk, field, under, read);
                    self.rigid_along(walk, ty, (args, Some(&inner)), under);
                    self.rigid_levels(walk, terms.levels(levels));
                    walk.left.remove((x - under.0) as usize);
                    walk.places = walk.places.or(&beyond.up(walk.params as usize));
                    walk.places.add(place);
                    walk.unmet.remove(p as usize);
                    work.extend(args.iter().zip(0..).filter(read).map(|it| (*it.0, under)));
                    {
                    }
                    }
                (Node::App(..), Some((other, _))) => {
                (Node::Var(x), _) => left.remove((x - under) as usize),
                [0; 2].map(|_| {
                _ => (false, None),
                _ => self.mk_tuple(found.map(Val::nat)),
                _ => unreachable!(),
                _ => work.extend(self.terms.kids(t).map(|(kid, more)| (kid, under + more))),
                applied: BitSet::NONE,
                args.iter()
                continue;
                DROPPED => Val::nat(found[0]),
                fields
                for &[face, u] in faces {
                for (&field, &ty) in fields.iter().zip(types) {
                for (&field, k) in fields.iter().zip(0..) {
                former: self.shows_read(ty),
                if all.is_some_and(|all| all.len() == args.len()) {
                if let Some((p, _)) = self.terms.atom(l) {
                if read || inner.former {
                let all = args.iter().map(generic).collect::<Option<BitSet>>();
                let con = self.con_ref(c);
                let generic = |&a| Some(terms.var(a).filter(|&y| under.generic(y))? as usize);
                let inner = self.forced_of(d, walk.held, args.len() + more as usize);
                let mut both = self.terms.list(List(list as u32)).split(|&k| k == u32::MAX);
                let ty = self.data(d).info().sorts[sort as usize].former_ty;
                let ty = self.record(r).derived.get().expect("installed").former_ty;
                let types = &self.data(con.data).info().cons[con.at as usize].fields;
                levels,
                node => return matches!(node, Node::Type(_)),
                Node::App(f, _) => f,
                Node::Data(d, ..) => return !self.is_empty(d.0),
                Node::Lam(_, body) => rest = body,
                Node::Lam(Binder::Proof(_), _) if k >= args => return Forced::default(),
                Node::Pi(a, b) if !matches!(self.terms.node(a), Node::PrfSort(_)) => b,
                places: BitSet::first(args),
                return Forced::default();
                return inner.former;
                return self.rigid(walk, body, &under.more(1, None), read);
                self.rigid(&mut walk, dom, &Under::default(), true);
                self.rigid(walk, a, under, read);
                self.rigid(walk, a, under, true);
                self.rigid(walk, b, &under.more(1, None), true);
                self.rigid(walk, family, &under.more(n, None), true);
                self.rigid_along(walk, ty, (args, None), under);
                self.rigid_along(walk, ty, (args, None), under);
                self.rigid_levels(walk, terms.levels(ls));
                self.rigid_levels(walk, terms.levels(ls));
                Some(Node::Pi(dom, cod)) => (self.shows_read(dom), Some(cod)),
                walk.begins(k as u32);
                walk.handed = of.is_some_and(|it| it.applied.has(k));
                walk.levels.push(l);
                | Node::Con(..)
                | Node::Ext(..)
                | Node::Pi(..)
                | Node::Rec(..)
                | Node::Record(..)
                | Node::RecTy(..)
                | Node::Type(_)
                }
                }
                }
                }
                }
                }
                }
                })
            && !self.of_items.is_given_up()
            (it.places.as_word(), it.applied.as_word())
            (read, ty) = match ty.map(|t| self.terms.node(t)) {
            (ty, k) = (cod, k + 1);
            ..Forced::default()
            .collect()
            .map(|it| it.0 as usize)
            _ => [0, 1].map(|k| self.part(known, k).0 >> 1),
            _ => self.forced_anew(d, held, (what - WALKS) as u32),
            _ => {}
            _ if !args.is_empty() => {}
            applied,
            applied,
            applied: BitSet::NONE,
            doms.push((dom, cod));
            DROPPED => [known.0 >> 1, 0],
            DROPPED => self.dropped_anew(d, held),
            former,
            former: rest & 1 == 1,
            handed: false,
            held,
            if !self.names_among_from(t, under, &left, 0) || !seen.insert((t, under)) {
            if of.is_none_or(|it| it.places.has(k)) {
            if self.lacks_its_body(d) {
            if self.terms.level_scope(l) > 0 && !walk.levels.contains(&l) {
            if walk.places.has(k) {
            into.push((named.iter()).fold(named.clone(), |all, i| all.or(&into[from + i])));
            it.1.add(level as usize);
            known
            left: BitSet::first(params as usize),
            let (count, ty) = (self.levels_of(d), self.type_text(d));
            let (head, args) = self.terms.applied(t);
            let beyond = BitSet::first(more as usize).up(walk.params as usize);
            let find = |m: &mut Self, held| m.walk(what, d, held);
            let found = of_item(self, |m| m, (what, d, held), find).unwrap_or_default();
            let known = match what {
            let levels = self.out().identity(count);
            let named = self.places_in(dom, k);
            let read;
            levels: Levels((rest >> 1) as u32),
            levels: self.levels(&walk.levels),
            levels: Vec::new(),
            match (self.terms.node(t), self.terms.def(head)) {
            match self.terms.node(rest) {
            more,
            node,
            Node::Con(c, fields) => {
            Node::Data(..)
            Node::Data(d, sort, ls) => {
            Node::Def(d, ls) => {
            Node::Ext(n, family, faces) => {
            Node::Lam(Binder::Term | Binder::Dim, body) => {
            Node::Let(_, _, body) => return self.rigid(walk, body, &under.more(1, Some(0)), read),
            Node::Pi(a, b) if !matches!(terms.node(a), Node::PrfSort(_)) => {
            Node::Rec(_, fields) => {
            Node::Record(r, ls) => {
            Node::RecTy(_, fields) => {
            Node::The(_, x) => return self.rigid(walk, x, under, read),
            Node::Type(l) => self.rigid_levels(walk, &[l]),
            Node::Var(x) if under.generic(x) && read => {
            Node::Var(x) if x >= under.0 => {
            None => [places, rest >> 33].map(BitSet::word),
            params,
            places,
            places: BitSet::NONE,
            places: left.iter().map(|x| params as usize - 1 - x).collect(),
            places: walk.places,
            return [places, applied << 33 | rest];
            return false;
            return Forced {
            return Forced::default();
            return Forced::default();
            return former;
            seen: Set::default(),
            self.conv.forced.put(key[0], key[1], known);
            self.deeper();
            self.meter.walk((k / 64 * named.len() / 8) as u64);
            self.rigid(&mut walk, end, &Under::default(), true);
            Some(list) => {
            std::mem::take(&mut walk.handed),
            std::mem::take(&mut walk.more),
            ty = cod;
            ty = match self.terms.node(ty) {
            unmet: BitSet::first(self.levels_of(d) as usize),
            walk.begins(params + more);
            walk.places = walk.places.or(&beyond);
            || !walk.seen.insert((t, under.clone(), read))
            || !walk.unmet.is_empty() && terms.flags(t) & term::LEVEL != 0;
            || more > 0 && !constant && !matches!(node, Node::Def(..))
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
        &mut self,
        (args, of): (&[Tm], Option<&Forced>),
        (lone.filter(|it| it.0 < FIRST_BLANK))
        (self.left, self.params) = ((0..params as usize).filter(left).collect(), params);
        );
        );
        // (short of a proof, the calls are compared under its face alone)
        // and equal calls too
        // equal arguments have equal types
        [LISTED + u64::from(both.0), rest]
        for &l in ls {
        for (k, &(dom, _)) in doms.iter().enumerate().rev() {
        for (k, &a) in args.iter().enumerate() {
        for k in 0..params as usize * usize::from(args < params as usize) {
        Forced {
        Forced {
        Forced {
        former
        if !new && more == 0
        if constant && more > 0 {
        if let (Some(places @ ..LISTED), Some(applied @ ..0x4000_0000)) =
        if let Some(&(_, end)) = doms.get(((params + more) as usize).wrapping_sub(1)) {
        if let Some(level) = opaque.and_then(|x| it.0.checked_sub(x + 1)) {
        if row.op != 0 {
        if self.of_items.is_given_up() {
        into.extend((k..n).map(BitSet::first));
        it
        let (from, mut k) = (into.len(), 0);
        let (head, ref args) = terms.applied(t);
        let (more, handed) = (
        let (mut ty, mut doms) = (self.type_text(d), Vec::new());
        let (mut work, mut seen) = (vec![(inner, 0)], Set::default());
        let (params, inner) = body.map_or((0, Tm(0)), |body| self.terms.lams(body));
        let (params, inner) = self.terms.lams(body);
        let (params, mut rest) = (self.terms.lams(body).0, body);
        let [places, applied] = match places.checked_sub(LISTED) {
        let [places, rest] = match what {
        let applied = walk.applied.clone();
        let body = self.open_body(row, held).filter(|_| row.op == 0);
        let both = (it.places.iter().chain([u32::MAX as usize])).chain(it.applied.iter());
        let both = self.out().list(&Vec::from_iter(both.map(|k| k as u32)));
        let constant = matches!(node, Node::Data(..) | Node::Record(..));
        let former = matches!(
        let former = self.rigid(&mut walk, inner, &Under::default(), true);
        let it = match what {
        let key = [u64::from(d.0) << 31 | what & 0x7fff_ffff, held.0.into()].map(Val::nat);
        let known = self.conv.forced.get(key[0], key[1]).unwrap_or_else(|| {
        let left = |&x: &usize| !self.places.has(params as usize - 1 - x);
        let lone = (self.terms.levels(ls).iter()).filter_map(|&l| self.terms.atom(l));
        let mut it = Under(self.0 + n, self.1.clone());
        let mut left = BitSet::first(params as usize);
        let mut ty = Some(ty);
        let mut walk = Walk {
        let new = self.names_among_from(t, under.0, &walk.left, 0)
        let node = terms.node(head);
        let rest = u64::from(it.levels.0) << 1 | u64::from(it.former);
        let row = self.def_row(d);
        let row = self.shaped(d, held);
        let row = self.shaped(d, held);
        let Some(body) = self.open_body(row, held) else {
        let Some(body) = self.open_body(row, held) else {
        let terms = self.terms;
        loop {
        match node {
        self.deeper();
        self.meter.probe();
        self.seen.clear();
        self.variables_below(t, k).turned(k)
        self.walked(DROPPED, d, held).places
        self.walked(WALKS + (args as u64).saturating_sub(params.into()), d, held)
        ty: Tm,
        under: &Under,
        walk: &mut Walk,
        while let (true, Node::Pi(dom, cod)) = (k < n, self.terms.node(ty)) {
        while let Node::Pi(dom, cod) = self.terms.node(ty) {
        while let Some((t, under)) = work.pop().filter(|_| !left.is_empty())
        x < self.0 && !self.1.has((self.0 - 1 - x) as usize)
        {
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
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
        };
        };
        };
    ) {
    /// `opaque`: an index under them all.
    /// A text under so many of the parameters is next.
    /// and those on which they rest. All, where the text does not show that domain. They go behind what the list holds.
    /// Arguments along the text of a function type: all, or those that the head forces.
    /// arguments beyond those that the body binds
    /// Does the text of a type show that its elements are told apart?
    /// For each of the first `n` domains of a written function type, the earlier places on which it may rest: those that it names,
    /// Notes what `t` holds rigidly. `read`: elements of its type are told apart. Yes: `t` shows that itself.
    /// Of a definition at so many arguments, where these symbols hold.
    /// Of the innermost `k` variables those that the text names, the outermost first.
    /// over the definition's level parameters
    /// The answer to a question from `WALKS` on (kept.rs): the places; those that are held applied, the levels and `former`.
    /// The arguments at which its body does not look, however deep it hands them on.
    /// the body shows its form, so that the call's type need not be looked at
    /// the level parameters that have not been found by themselves
    /// The level parameters that stand by themselves among these levels.
    /// the parameters not yet in `places`, by index
    /// the text goes to a place that is held applied
    /// those that the body holds applied, where they are first met
    applied: BitSet,
    fn begins(&mut self, params: u32) {
    fn dropped_anew(&mut self, d: DefId, held: Held) -> Forced {
    fn forced_anew(&mut self, d: DefId, held: Held, more: u32) -> Forced {
    fn generic(&self, x: u32) -> bool {
    fn more(&self, n: u32, opaque: Option<u32>) -> Under {
    fn rigid(&mut self, walk: &mut Walk, t: Tm, under: &Under, read: bool) -> bool {
    fn rigid_along(
    fn rigid_levels(&self, walk: &mut Walk, ls: &[Level]) {
    fn walked(&mut self, what: u64, d: DefId, held: Held) -> Forced {
    handed: bool,
    held: Held,
    left: BitSet,
    levels: Vec<Level>,
    more: u32,
    params: u32,
    places: BitSet,
    pub applied: BitSet,
    pub fn forced_of(&mut self, d: DefId, held: Held, args: usize) -> Forced {
    pub fn lone_parameters(&self, ls: Levels) -> BitSet {
    pub fn places_in(&mut self, t: Tm, k: usize) -> BitSet {
    pub fn places_named(&mut self, mut ty: Tm, n: usize, into: &mut Vec<BitSet>) {
    pub fn shows_read(&mut self, mut ty: Tm) -> bool {
    pub former: bool,
    pub levels: Levels,
    pub places: BitSet,
    pub(crate) fn dropped_by(&mut self, d: DefId, held: Held) -> BitSet {
    pub(crate) fn walk(&mut self, what: u64, d: DefId, held: Held) -> [u64; 2] {
    seen: Set<(Tm, Under, bool)>,
    unmet: BitSet,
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
#[derive(Clone, Default)]
#[derive(Clone, Default, PartialEq, Eq, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The places at which two calls of one definition are equal if the calls are: where its body holds a parameter rigidly.
/// Marks an answer whose sets are too wide for its words, and stand in a list.
/// The binders between the parameters and the place, and those of them that are no generic variables, the outermost first.
/// The question of `dropped_by`; below it, those of `forced_of`.
const DROPPED: u64 = u64::MAX;
const LISTED: u64 = 1 << 62;
impl Under {
impl Walk {
impl<'h> Machine<'h> {
pub struct Forced {
struct Under(u32, BitSet);
struct Walk {
use crate::bitset::BitSet;
use crate::globals::DefId;
use crate::hash::Set;
use crate::held::Held;
use crate::kept::{WALKS, of_item};
use crate::level::FIRST_BLANK;
use crate::machine::Machine;
use crate::term::{self, Binder, Level, Levels, List, Node, Tm};
use crate::value::Val;
}
}
}
}
}
