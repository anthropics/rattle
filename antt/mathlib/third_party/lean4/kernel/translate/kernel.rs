// Copyright (c) 2013-14 Microsoft Corporation. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Author: Leonardo de Moura
// Copyright (c) 2018 Microsoft Corporation. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Author: Leonardo de Moura
// Copyright (c) 2018 Microsoft Corporation. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Author: Leonardo de Moura
//
// Quotient types.
// Copyright (c) 2015 Microsoft Corporation. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
//
// Author: Leonardo de Moura
// Modified by Anthropic, 2026-12-13

//! Lean's inference, reduction and conversion. The translator replays here each comparison that antt will meet, and gets a trace: what antt
//! must unfold, and the steps that it can't take. The operations on ℕ and Quot.rec compute as in the base, the hand-written AnTT library.
//! Unlike in Lean, proofs are never compared, theorems unfold and proofs reduce only in the major premise of a recursor into data,
//! and the recursor of a structure always reduces, by the fields.
use crate::big::Big;
use crate::env::*;
use crate::term::N::*;
use crate::term::*;
use crate::util::*;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::sync::OnceLock;

/// A trace: a set of atoms, interned, so that equal sets are equal numbers. 0 is the empty set.
/// The first atoms are the Hard kinds, then comes UNBEARABLE, and each further one is the unfolding of a Const node.
pub type T = u32;
/// A step that Lean takes by computation and antt doesn't. All other steps are soft.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hard {
    /// A recursor on a proof, other than Acc.rec.
    K,
    Acc,
    /// An operation on numerals that is too long in unary.
    BigNat,
    /// Lean's body of a constant that the base defines in another way, or a definition against its twin.
    Other,
}
const HARDS: [Hard; 4] = [Hard::K, Hard::Acc, Hard::BigNat, Hard::Other];
/// The atom of a BigNat step that passes BEARABLE_COST.
const UNBEARABLE: u32 = 4;
/// The atom of a soft operation on numerals that costs enough to try twins for it.
const DEAR: u32 = 5;
/// An operation other than Nat.mod that costs antt more steps than this leaves the atom DEAR.
const DEAR_COST: f64 = 40.0;
/// A trace as lists.
#[derive(Default)]
pub struct Needs { pub unfold: Vec<E>, pub hard: Vec<Hard> }

/// A node of a Patricia tree over atom / 64. A leaf has bit 0 and a mask of its atoms in bits. A branch has its two sides in bits.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct SetNode { bits: u64, prefix: u32, bit: u32 }
/// The flags of a set: bit k for Hard kind k, and whether it unfolds a shut definition (see is_open).
const HARD: u8 = 15;
const SHUT: u8 = 16;
/// 1 << DEAR, so that a leaf's bits give this flag directly.
const HAS_DEAR: u8 = 32;
struct Sets {
    nodes: Vec<SetNode>, flags: Vec<u8>, table: Map<SetNode, T>, unions: Vec<(T, T, T)>, atoms: Vec<E>, atom_of: Map<E, T>,
    /// By leaf prefix: the atoms that unfold a shut definition.
    shut: Vec<u64>,
}
impl Default for Sets {
    fn default() -> Sets {
        Sets { nodes: vec![SetNode::default()], flags: vec![0], table: Map::default(), unions: vec![(0, 0, 0); 1 << 15],
            atoms: vec![0; DEAR as usize + 1], atom_of: Map::default(), shut: vec![0] }
    }
}
impl Sets {
    fn mk(&mut self, n: SetNode, flags: u8) -> T {
        let k = self.nodes.len() as T;
        let t = *self.table.entry(n).or_insert(k);
        if t == k { self.nodes.push(n); self.flags.push(flags) }
        t
    }
    fn leaf(&mut self, prefix: u32, bits: u64) -> T {
        let hard = if prefix == 0 { bits as u8 & (HARD | HAS_DEAR) } else { 0 };
        let shut = if bits & self.shut[prefix as usize] != 0 { SHUT } else { 0 };
        self.mk(SetNode { bits, prefix, bit: 0 }, hard | shut)
    }
    fn branch(&mut self, prefix: u32, bit: u32, l: T, r: T) -> T {
        let flags = self.flags[l as usize] | self.flags[r as usize];
        self.mk(SetNode { bits: (l as u64) << 32 | r as u64, prefix, bit }, flags)
    }
    fn atom(&mut self, a: u32) -> T { self.leaf(a >> 6, 1 << (a & 63)) }
    fn unfold(&mut self, c: E, open: bool) -> T {
        if let Some(&t) = self.atom_of.get(&c) { return t }
        let a = self.atoms.len();
        self.atoms.push(c);
        if a & 63 == 0 { self.shut.push(0) }
        self.shut[a >> 6] |= (!open as u64) << (a & 63);
        let t = self.atom(a as u32);
        self.atom_of.insert(c, t);
        t
    }
    #[inline]
    fn union(&mut self, s: T, t: T) -> T {
        if s == t || t == 0 { return s }
        if s == 0 { return t }
        let (s, t) = if s < t { (s, t) } else { (t, s) };
        let h = ((s as u64 * 0x9e37_79b9 + t as u64).wrapping_mul(0xf135_7aea_2e62_a9c5) >> 49) as usize;
        let m = self.unions[h];
        if m.0 == s && m.1 == t { return m.2 }
        let r = self.merge(s, t);
        self.unions[h] = (s, t, r);
        r
    }
    fn merge(&mut self, s: T, t: T) -> T {
        let (a, b) = (self.nodes[s as usize], self.nodes[t as usize]);
        let mask = |k: u32, m: u32| (k | (m - 1)) & !m;
        let sides = |n: SetNode| ((n.bits >> 32) as T, n.bits as T);
        if a.bit == b.bit && a.prefix == b.prefix {
            if a.bit == 0 {
                let u = a.bits | b.bits;
                return if u == a.bits { s } else if u == b.bits { t } else { self.leaf(a.prefix, u) };
            }
            let ((l, r), (l2, r2)) = (sides(a), sides(b));
            let (x, y) = (self.union(l, l2), self.union(r, r2));
            return if (x, y) == (l, r) { s } else if (x, y) == (l2, r2) { t } else { self.branch(a.prefix, a.bit, x, y) };
        }
        let (s, t, a, b) = if a.bit >= b.bit { (s, t, a, b) } else { (t, s, b, a) };
        if a.bit > b.bit && mask(b.prefix, a.bit) == a.prefix {
            let (l, r) = sides(a);
            let (x, y) = if b.prefix & a.bit == 0 { (self.union(l, t), r) } else { (l, self.union(r, t)) };
            return if (x, y) == (l, r) { s } else { self.branch(a.prefix, a.bit, x, y) };
        }
        let m = 1 << (31 - (a.prefix ^ b.prefix).leading_zeros());
        if a.prefix & m == 0 { self.branch(mask(a.prefix, m), m, s, t) } else { self.branch(mask(a.prefix, m), m, t, s) }
    }
    fn each_shut(&self, t: T, f: &mut impl FnMut(E)) {
        if self.flags[t as usize] & SHUT == 0 { return }
        let n = self.nodes[t as usize];
        if n.bit == 0 {
            let mut b = n.bits & self.shut[n.prefix as usize];
            while b != 0 { f(self.atoms[(n.prefix << 6 | b.trailing_zeros()) as usize]); b &= b - 1 }
        } else { self.each_shut((n.bits >> 32) as T, f); self.each_shut(n.bits as T, f) }
    }
    fn each(&self, t: T, f: &mut impl FnMut(u32)) {
        if t == 0 { return }
        let n = self.nodes[t as usize];
        if n.bit == 0 {
            let mut b = n.bits;
            while b != 0 { f(n.prefix << 6 | b.trailing_zeros()); b &= b - 1 }
        } else { self.each((n.bits >> 32) as T, f); self.each(n.bits as T, f) }
    }
}

/// A cache by term or by name. The default value means that there is no entry, so a term e is stored as e + 1.
#[derive(Default)]
struct Dense<X>(Vec<X>);
impl<X: Copy + Default> Dense<X> {
    #[inline] fn get(&self, e: u32) -> X { match self.0.get(e as usize) { Some(&x) => x, None => X::default() } }
    #[inline] fn set(&mut self, e: u32, x: X) {
        if e as usize >= self.0.len() { self.0.resize(e as usize * 5 / 4 + 1024, X::default()) }
        self.0[e as usize] = x
    }
}
/// The memo of one walk over a term. Only the slots of the present generation are live, so start clears nothing.
#[derive(Default)]
pub(crate) struct Memo { slots: Vec<(u64, u32, E)>, generation: u32, mask: usize, used: usize }
impl Memo {
    fn start(&mut self) {
        if self.slots.is_empty() || self.generation > u32::MAX - 64 { self.slots = vec![(0, 0, 0); 256]; self.generation = 0 }
        self.generation += 1; self.mask = 255; self.used = 0
    }
    #[inline] fn slot(&self, k: u64) -> usize {
        let mut i = (k.wrapping_mul(0xf135_7aea_2e62_a9c5) >> 32) as usize & self.mask;
        loop { let s = &self.slots[i]; if s.1 != self.generation || s.0 == k { return i } i = (i + 1) & self.mask }
    }
    #[inline] pub(crate) fn get(&self, k: u64) -> Option<E> { let s = &self.slots[self.slot(k)]; (s.1 == self.generation).then_some(s.2) }
    #[inline] pub(crate) fn set(&mut self, k: u64, r: E) {
        let i = self.slot(k);
        self.slots[i] = (k, self.generation, r);
        self.used += 1;
        if self.used * 2 > self.mask { self.grow() }
    }
    #[cold] fn grow(&mut self) {
        let old: Vec<_> = self.slots[..=self.mask].iter().filter(|s| s.1 == self.generation).copied().collect();
        self.generation += 1;
        self.mask = self.mask * 4 + 3;
        if self.slots.len() <= self.mask { self.slots.resize(self.mask + 1, (0, 0, 0)) }
        for s in old { let i = self.slot(s.0); self.slots[i] = (s.0, self.generation, s.2) }
    }
}
/// A list of terms, on the stack if they are few.
pub struct Args { n: usize, a: [E; 16], v: Vec<E> }
impl Args {
    #[inline] pub fn new() -> Args { Args { n: 0, a: [0; 16], v: Vec::new() } }
    #[inline] fn zeros(n: usize) -> Args { Args { n, a: [0; 16], v: if n > 16 { vec![0; n] } else { Vec::new() } } }
    #[inline] pub fn push(&mut self, x: E) {
        if self.n < 16 { self.a[self.n] = x } else { if self.n == 16 { self.v.extend_from_slice(&self.a) } self.v.push(x) }
        self.n += 1
    }
    pub fn truncate(&mut self, n: usize) {
        if n >= self.n { return }
        if self.n > 16 { if n <= 16 { self.a.copy_from_slice(&self.v[..16]); self.v.clear() } else { self.v.truncate(n) } }
        self.n = n
    }
    pub fn extend(&mut self, xs: &[E]) { for &x in xs { self.push(x) } }
}
impl std::ops::Deref for Args { type Target = [E]; #[inline] fn deref(&self) -> &[E] { if self.n <= 16 { &self.a[..self.n] } else { &self.v } } }
impl std::ops::DerefMut for Args { #[inline] fn deref_mut(&mut self) -> &mut [E] { if self.n <= 16 { &mut self.a[..self.n] } else { &mut self.v } } }

/// The kind of a constant. Quot is for those that reduce on Quot.mk: Quot.lift, Quot.ind, and Quot.rec, which the base makes primitive.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CK { None, Other, Def, Thm, Ind, Ctor, Rec, Quot }
/// The operations on ℕ that have rules of their own. by_clauses and native read the order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd)]
pub(crate) enum Op {
    None,
    // The base defines these by clauses.
    Add, Sub, Mul, Pow, Shl, Shr, Beq, Ble,
    // These are native in antt: they compute on numerals and are stuck elsewhere. The N forms are the twins (twin.rs) of the ones above.
    Div, AddN, SubN, MulN, PowN, ShlN, ShrN, BeqN, BleN, ModCore,
    // antt runs Lean's body.
    Mod,
}
impl Op {
    #[inline] pub(crate) fn by_clauses(self) -> bool { Op::Add <= self && self <= Op::Ble }
    #[inline] fn native(self) -> bool { Op::Div <= self && self <= Op::ModCore }
}
/// What the kernel asks of a constant at each step.
#[derive(Clone, Copy)]
pub(crate) struct CI {
    pub kind: CK, pub op: Op,
    /// Ind, Ctor and Rec: the type is a structure with η. Quot: Lean has a body.
    pub eta: bool,
    /// Ind, Ctor and Rec: large elimination.
    pub large: bool,
    /// Def: open by Lean's marks, or an operation that the base defines.
    pub marked: bool,
    /// Def: the higher unfolds first. Ctor: parameters << 16 | fields. Quot: the place of the major premise.
    pub n: u32,
}
impl CI {
    #[inline] fn ctor_params(self) -> usize { (self.n >> 16) as usize }
    #[inline] fn ctor_fields(self) -> usize { (self.n & 0xffff) as usize }
}
/// A name that the dump lacks is u32::MAX.
pub(crate) struct Known {
    ci: Vec<CI>, nat: Name, string: Name, pub zero: Name, pub succ: Name, tt: Name, ff: Name, of_list: Name, quot_mk: Name, pub acc: Name,
    eager: Name, add: Name, mul: Name, div: Name, pred: Name, eq: Name,
}
static KNOWN: OnceLock<Known> = OnceLock::new();
#[inline] pub(crate) fn known() -> &'static Known { KNOWN.get_or_init(make_known) }
#[inline] pub(crate) fn ci(c: Name) -> CI { known().ci[c as usize] }
/// The definitions that the first pass found to be open. A Cx caches what it reads here, so it sees set_open only if it is made after that.
static OPENED: std::sync::LazyLock<Vec<AtomicBool>> = std::sync::LazyLock::new(|| env().decls.iter().map(|_| AtomicBool::new(false)).collect());
pub fn set_open(cs: impl IntoIterator<Item = Name>) { for c in cs { OPENED[c as usize].store(true, Relaxed) } }
/// An open definition unfolds everywhere in antt. A shut one unfolds only in a declaration that names it on its unfolding line.
#[inline] pub(crate) fn is_open(c: Name) -> bool { ci(c).marked || OPENED[c as usize].load(Relaxed) }
pub fn open_by_mark(c: Name) -> bool { decl(c).open_by_mark() }
#[cold]
fn make_known() -> Known {
    let env = env();
    let structure_like = |c: Name| matches!(env.decls[c as usize].as_ref().map(|d| &d.kind), Some(Kind::Ind(i)) if i.structure_like());
    let large = |c: Name| find(&format!("{}.rec", show(c))).is_some_and(|r| decl(r).levels.len() > decl(c).levels.len());
    let mut ci: Vec<CI> = env.decls.iter().map(|d| {
        let mut r = CI { kind: CK::Other, op: Op::None, eta: false, large: false, marked: false, n: 0 };
        let mut of = |i: Name| { r.large = large(i); r.eta = r.large && structure_like(i) };
        match d.as_ref().map(|d| (d.name, &d.kind)) {
            None => r.kind = CK::None,
            Some((c, Kind::Def(_, h))) => { r.kind = CK::Def; r.marked = open_by_mark(c); r.n = match h { Hint::Opaque => 0, Hint::Regular(n) => n + 1, Hint::Abbrev => u32::MAX } }
            Some((_, Kind::Thm(_))) => r.kind = CK::Thm,
            Some((c, Kind::Ind(_))) => { of(c); r.kind = CK::Ind }
            Some((_, &Kind::Ctor { ind, params, fields })) => { of(ind); r.kind = CK::Ctor; r.n = (params << 16 | fields) as u32 }
            Some((c, Kind::Rec(x))) => { of(x.ind); r.large = decl(c).levels.len() > decl(x.all[0]).levels.len(); r.kind = CK::Rec }
            _ => {}
        }
        r
    }).collect();
    for (s, op) in [("add", Op::Add), ("sub", Op::Sub), ("mul", Op::Mul), ("div", Op::Div), ("mod", Op::Mod), ("modCore", Op::ModCore), ("beq", Op::Beq), ("ble", Op::Ble),
        ("shiftLeft", Op::Shl), ("shiftRight", Op::Shr), ("pow", Op::Pow)] {
        if let Some(c) = find(&format!("Nat.{s}")) { ci[c as usize].op = op; ci[c as usize].marked |= op != Op::Mod }
    }
    for (s, op) in crate::twin::OPS.iter().zip([Op::AddN, Op::SubN, Op::MulN, Op::PowN, Op::ShlN, Op::ShrN, Op::BeqN, Op::BleN]) {
        if let Some(&(t, _)) = find(s).and_then(|c| env.twin.get(&c)) { (ci[t as usize].op, ci[t as usize].marked) = (op, true) }
    }
    for (s, n, eta) in [("Quot.lift", 5, false), ("Quot.ind", 4, false), ("Quot.rec", 5, true)] {
        if let Some(c) = find(s) { ci[c as usize] = CI { kind: CK::Quot, op: Op::None, eta, large: false, marked: true, n } }
    }
    let f = |s| find(s).unwrap_or(u32::MAX);
    Known { ci, nat: f("Nat"), string: f("String"), zero: f("Nat.zero"), succ: f("Nat.succ"), tt: f("Bool.true"), ff: f("Bool.false"),
        of_list: f("String.ofList"), quot_mk: f("Quot.mk"), acc: f("Acc"), eager: f("eagerReduce"),
        add: f("Nat.add"), mul: f("Nat.mul"), div: f("Nat.div"), pred: f("Nat.pred"), eq: f("Eq") }
}
/// An operation on numerals that costs antt more steps than this is hard.
const SOFT_COST: f64 = 3e3;
/// The most steps for one operation, and the largest numeral, that antt can bear in unary.
const BEARABLE_COST: f64 = 1e6;
/// About the number of steps that antt takes.
fn nat_cost(op: Op, a: &Big, b: &Big) -> f64 {
    let (x, y) = (a.approx(), b.approx());
    match op {
        Op::Add | Op::Sub | Op::Shr => y,
        Op::Mul => (x + 1.0) * y,
        Op::Beq | Op::Ble | Op::Mod => x.min(y) / 10.0,
        Op::Pow => x.powf(y) + y,
        Op::Shl => x * 2f64.powf(y) + y,
        _ => 0.0,
    }
}

/// A bit of the mode: theorems unfold and proofs reduce.
const PROOFS: u8 = 1;
/// A bit of the mode: hard steps are not taken.
pub(crate) const SOFT: u8 = 2;
/// A bit of the mode, set only with SOFT: of the shut definitions, only those in narrow.allow unfold.
const NARROW: u8 = 4;
/// Neither a term nor a trace. Each use says what it stands for.
const NO: u32 = u32::MAX;
/// The state of the mode NARROW. The caches hold for one value of allow.
#[derive(Default)]
struct Narrow { allow: Vec<Name>, fits: Map<T, bool>, by_mode: Map<(u8, E), (E, T)>, no: Set<(E, E)>, args_no: Set<(E, E)> }

/// The kernel's state in a Cx.
#[derive(Default)]
pub struct Caches {
    /// What the successful steps so far have needed. A failed attempt leaves it as it was.
    pub trail: Vec<T>,
    pub steps: u64,
    /// The value of steps past which tick fails; 0 for no limit.
    pub limit: u64,
    /// Operations on numerals are tried on terms with locals too.
    pub eager: bool,
    pub(crate) mode: u8,
    /// defeq tries to do without each shut definition.
    pub minimize: bool,
    /// Operations above DEAR_COST count as hard.
    pub low: bool,
    sets: Sets,
    pub(crate) memos: Vec<Memo>,
    infer: Dense<E>,
    /// In mode 0: whc with cheap projections, whc, whnf.
    whnf: [Dense<(E, T)>; 3],
    /// The same three in the other modes, and nat_val's numerals in all modes.
    by_mode: Map<(u8, E), (E, T)>,
    /// The trace of a conversion, or NO if it fails.
    eq: Map<(E, E), T>,
    soft_no: Set<(E, E)>,
    narrow: Narrow,
    minimized: Set<(E, E)>,
    /// Applications of one constant whose arguments don't convert in that mode.
    args_no: Set<(u8, E, E)>,
    checked: Dense<(E, T)>,
    proof: Dense<Class>,
    const_class: Dense<Class>,
    field_class: Map<(Name, u32), Class>,
    values: Map<E, (E, T)>,
    types: Map<(Name, Ls), E>,
    rules: Map<(E, Name), E>,
    level_eq: Map<(L, L), bool>,
    mod_trace: [T; 3],
    pub(crate) twins: crate::twin::Memo,
    pub(crate) spell: crate::spell::State,
}
/// Whether a term is a proof.
#[derive(Clone, Copy, PartialEq, Default)]
enum Class { #[default] Unknown, Data, Proof, ByLevels }
enum Step { Equal, Unequal, Moved, Stuck }

/// The trail, the mode and the limits. A traced method pushes on the trail what its steps need.
impl Cx {
    /// Before a declaration: an empty trail, no steps yet, this limit.
    pub fn begin(&mut self, limit: u64) {
        let k = &mut self.k;
        k.trail.clear(); k.steps = 0; k.limit = limit; k.mode = 0; k.eager = false
    }
    #[inline] pub fn mark(&self) -> usize { self.k.trail.len() }
    /// Takes what was pushed since the mark off the trail, as one trace.
    #[inline] pub fn take(&mut self, mark: usize) -> T {
        let k = &mut self.k;
        let mut t = 0;
        while k.trail.len() > mark { let s = k.trail.pop().unwrap(); t = k.sets.union(t, s) }
        t
    }
    #[inline] pub fn push(&mut self, t: T) { if t != 0 { self.k.trail.push(t) } }
    #[inline] pub(crate) fn drop_to(&mut self, mark: usize) { self.k.trail.truncate(mark) }
    /// As take, and leaves the trace on the trail.
    #[inline] pub(crate) fn squash(&mut self, mark: usize) -> T { let t = self.take(mark); self.push(t); t }
    /// The trace of one unfolding of a Const node.
    fn unfold_trace(&mut self, c: E) -> T { let Const(d, _) = self.n(c) else { unreachable!() }; self.k.sets.unfold(c, is_open(d)) }
    fn hard(&mut self, h: Hard) { let t = self.k.sets.atom(h as u32); self.push(t) }
    fn unbearable(&mut self) { let t = self.k.sets.atom(UNBEARABLE); self.push(t) }
    #[inline] pub fn is_hard(&self, t: T) -> bool { self.hard_kinds(t) != 0 }
    pub fn is_dear(&self, t: T) -> bool { self.k.sets.flags[t as usize] & HAS_DEAR != 0 }
    /// Bit k for Hard kind k.
    #[inline] pub fn hard_kinds(&self, t: T) -> u8 { let f = self.k.sets.flags[t as usize]; f & HARD | if self.k.low && f & HAS_DEAR != 0 { 1 << Hard::BigNat as u8 } else { 0 } }
    /// t without its hard steps, if all of them are operations on numerals that antt can bear in unary.
    pub fn bearable(&mut self, t: T) -> Option<T> {
        if self.hard_kinds(t) != 1 << Hard::BigNat as u8 { return None }
        let mut atoms = vec![];
        self.k.sets.each(t, &mut |a| atoms.push(a));
        if atoms.contains(&UNBEARABLE) { return None }
        Some(atoms.into_iter().filter(|&a| a > DEAR).fold(0, |r, a| { let a = self.k.sets.atom(a); self.k.sets.union(r, a) }))
    }
    /// The shut definitions that t unfolds, sorted.
    fn shut_names(&self, t: T) -> Vec<Name> {
        let mut r = vec![];
        self.k.sets.each_shut(t, &mut |e| if let Const(c, _) = self.n(e) { r.push(c) });
        r.sort_unstable(); r.dedup();
        r
    }
    /// Whether a path with this trace may be taken in the present mode.
    #[inline] fn fits(&mut self, t: T) -> bool {
        let (flags, mode) = (self.k.sets.flags[t as usize], self.k.mode);
        if flags == 0 || mode & SOFT == 0 { return true }
        if self.hard_kinds(t) != 0 { return false }
        if mode & NARROW == 0 { return true }
        if let Some(&r) = self.k.narrow.fits.get(&t) { return r }
        let r = self.shut_names(t).iter().all(|&c| self.allowed(c));
        self.k.narrow.fits.insert(t, r);
        r
    }
    #[inline] fn allowed(&self, c: Name) -> bool { self.k.narrow.allow.contains(&c) }
    pub fn needs(&self, t: T) -> Needs {
        let mut r = Needs::default();
        self.k.sets.each(t, &mut |a| if a < UNBEARABLE { r.hard.push(HARDS[a as usize]) } else if a > DEAR { r.unfold.push(self.k.sets.atoms[a as usize]) });
        r
    }
    /// Runs f and drops its trace.
    pub fn quiet<R>(&mut self, f: impl FnOnce(&mut Cx) -> R) -> R { let m = self.mark(); let r = f(self); self.k.trail.truncate(m); r }
    #[inline] pub(crate) fn in_mode<R>(&mut self, mode: u8, f: impl FnOnce(&mut Cx) -> R) -> R {
        let old = std::mem::replace(&mut self.k.mode, mode);
        let r = f(self);
        self.k.mode = old;
        r
    }
    /// Counts a step. At the limit it fails with an empty message, which tells this failure from a timeout.
    #[inline] pub(crate) fn tick(&mut self) {
        self.k.steps += 1;
        if self.k.steps & 63 == 0 { deep() }
        if self.k.steps > self.k.limit && self.k.limit != 0 { std::panic::resume_unwind(Box::new(Fail { kind: "steps", msg: String::new() })) }
    }
    /// f with at most so many more steps; None if it runs out of them or of time. If the present limit is nearer, the failure unwinds instead.
    pub(crate) fn bounded<R>(&mut self, steps: u64, f: impl FnOnce(&mut Cx) -> R) -> Option<R> {
        let (limit, mode, eager, mark) = (self.k.limit, self.k.mode, self.k.eager, self.mark());
        let mine = self.k.steps + steps;
        if limit != 0 && limit <= mine { return Some(f(self)) }
        self.k.limit = mine;
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| f(self)));
        self.k.limit = limit;
        match r {
            Ok(r) => Some(r),
            Err(p) if p.downcast_ref::<Fail>().is_some_and(|f| f.kind == "steps") => { self.k.mode = mode; self.k.eager = eager; self.drop_to(mark); None }
            Err(p) => std::panic::resume_unwind(p),
        }
    }
}

/// Terms.
impl Cx {
    /// As spine, with no allocation for few arguments.
    #[inline] pub(crate) fn args(&self, e: E) -> (E, Args) {
        let (mut n, mut h) = (0, e);
        while let App(f, _) = self.n(h) { n += 1; h = f }
        let mut xs = Args::zeros(n);
        let (s, mut h) = (&mut *xs, e);
        while let App(f, x) = self.n(h) { n -= 1; s[n] = x; h = f }
        (h, xs)
    }
    /// The head and the number of arguments.
    #[inline] pub(crate) fn head_n(&self, mut e: E) -> (E, usize) { let mut n = 0; while let App(f, _) = self.n(e) { n += 1; e = f } (e, n) }
    pub(crate) fn memo(&mut self) -> Memo { let mut m = self.k.memos.pop().unwrap_or_default(); m.start(); m }
    /// As inst, for xs with no loose indices.
    pub fn kinst(&mut self, e: E, xs: &[E]) -> E {
        if xs.is_empty() || self.loose(e) == 0 { return e }
        if let Var(k) = self.n(e) { if (k as usize) < xs.len() { return xs[xs.len() - 1 - k as usize] } }
        let lams = xs.iter().any(|&x| matches!(self.n(x), Lam(..)));
        let mut m = self.memo();
        let r = self.kinst_at(e, xs, 0, lams, &mut m);
        self.k.memos.push(m);
        r
    }
    fn kinst_at(&mut self, e: E, xs: &[E], d: u32, lams: bool, m: &mut Memo) -> E {
        let node = self.nodes[e as usize];
        if node.loose <= d { return e }
        if let Var(k) = node.n {
            let k = (k - d) as usize;
            return if k < xs.len() { xs[xs.len() - 1 - k] } else { self.mk(Var(k as u32 + d - xs.len() as u32)) };
        }
        let key = (e as u64) << 32 | d as u64;
        if let Some(r) = m.get(key) { return r }
        let r = match node.n {
            App(f, a) if !lams => { let f = self.kinst_at(f, xs, d, lams, m); let a = self.kinst_at(a, xs, d, lams, m); self.mk(App(f, a)) }
            App(..) => {
                let (mut ys, mut h) = (Args::new(), e);
                while let (App(f, a), true) = (self.n(h), self.loose(h) > d) { ys.push(a); h = f }
                ys.reverse();
                for i in 0..ys.len() { ys[i] = self.kinst_at(ys[i], xs, d, lams, m) }
                let g = self.kinst_at(h, xs, d, lams, m);
                if g != h && matches!(self.n(h), Var(_)) && matches!(self.n(g), Lam(..)) {
                    if ys.iter().any(|&y| self.loose(y) > 0) { self.beta(g, &ys) } else { self.kbeta(g, &ys) }
                } else { self.apps(g, &ys) }
            }
            n => { let n = n.map(|x, k| self.kinst_at(x, xs, d + k, lams, m)); self.remk(e, n) }
        };
        m.set(key, r);
        r
    }
    /// As beta, for terms with no loose indices.
    pub fn kbeta(&mut self, mut f: E, mut xs: &[E]) -> E {
        loop {
            let (mut b, mut k) = (f, 0);
            while let (Lam(_, r), true) = (self.n(b), k < xs.len()) { b = r; k += 1 }
            if k == 0 { return self.apps(f, xs) }
            f = self.kinst(b, &xs[..k]);
            xs = &xs[k..];
        }
    }
    /// As abstr, for the n locals at the levels from base on, which are above all others in e.
    fn kabstr(&mut self, e: E, base: u32, n: u32) -> E {
        fn go(c: &mut Cx, e: E, base: u32, n: u32, d: u32, m: &mut Memo) -> E {
            let node = c.nodes[e as usize];
            if node.level < base { return e }
            if let Local(l, ..) | LetLocal(l, ..) = node.n { return c.mk(Var(d + n - 1 - (l - base))) }
            let key = (e as u64) << 32 | d as u64;
            if let Some(r) = m.get(key) { return r }
            let x = node.n.map(|x, k| go(c, x, base, n, d + k, m));
            let r = c.remk(e, x);
            m.set(key, r);
            r
        }
        if self.level(e) < base { return e }
        let mut m = self.memo();
        let r = go(self, e, base, n, 0, &mut m);
        self.k.memos.push(m);
        r
    }
    fn const0(&mut self, c: Name) -> E { self.konst(c, &[]) }
    /// A string literal as String.ofList of its characters.
    pub(crate) fn str_ctor(&mut self, s: u32) -> E {
        let z = self.lzero();
        let ch = self.call("Char", &[], &[]);
        let (cons, of_nat) = (self.call("List.cons", &[z], &[ch]), self.call("Char.ofNat", &[], &[]));
        let mut r = self.call("List.nil", &[z], &[ch]);
        for c in self.strs[s as usize].clone().chars().rev() {
            let n = self.nat(Big::of(c as u32));
            let c = self.app(of_nat, n);
            r = self.apps(cons, &[c, r])
        }
        let f = self.const0(known().of_list);
        self.app(f, r)
    }
}

/// Universe levels.
impl Cx {
    pub fn level_eq(&mut self, a: L, b: L) -> bool {
        if a == b { return true }
        let key = (a.min(b), a.max(b));
        if let Some(&r) = self.k.level_eq.get(&key) { return r }
        let r = self.level_eq_at(a, b, &mut vec![]);
        self.k.level_eq.insert(key, r);
        r
    }
    /// l + k as a maximum of terms parameter + number, with NO for no parameter. cases has the parameters that are known to be zero (false)
    /// or not zero (true). Err: a parameter to split on first.
    fn level_terms(&self, l: L, k: u32, cases: &[(Name, bool)], out: &mut Vec<(Name, u32)>) -> Result<(), Name> {
        match self.ln(l) {
            LN::Zero => out.push((NO, k)),
            LN::Succ(a) => self.level_terms(a, k + 1, cases, out)?,
            LN::Param(p) => out.push(if cases.contains(&(p, false)) { (NO, k) } else { (p, k) }),
            LN::Max(a, b) => { self.level_terms(a, k, cases, out)?; self.level_terms(b, k, cases, out)? }
            LN::IMax(a, b) => {
                let mut t = vec![];
                self.level_terms(b, 0, cases, &mut t)?;
                if t.iter().any(|&(p, j)| j > 0 || cases.contains(&(p, true))) {
                    out.extend(t.iter().map(|&(p, j)| (p, j + k)));
                    self.level_terms(a, k, cases, out)?
                } else if let Some(&(p, _)) = t.iter().find(|x| x.0 != NO) { return Err(p) } else { out.push((NO, k)) }
            }
        }
        Ok(())
    }
    fn level_eq_at(&self, a: L, b: L, cases: &mut Vec<(Name, bool)>) -> bool {
        let (mut x, mut y) = (vec![], vec![]);
        if let Err(p) = self.level_terms(a, 0, cases, &mut x).and_then(|_| self.level_terms(b, 0, cases, &mut y)) {
            return [false, true].iter().all(|&v| { cases.push((p, v)); let r = self.level_eq_at(a, b, cases); cases.pop(); r });
        }
        let le = |x: &[(Name, u32)], y: &[(Name, u32)]| x.iter().all(|&(p, i)| y.iter().any(|&(q, j)|
            if p == NO { i <= j + cases.contains(&(q, true)) as u32 } else { p == q && i <= j }));
        le(&x, &y) && le(&y, &x)
    }
    pub(crate) fn levels_eq(&mut self, a: Ls, b: Ls) -> bool {
        if a == b { return true }
        let n = self.lss[a as usize].len();
        n == self.lss[b as usize].len() && (0..n).all(|i| { let (x, y) = (self.lss[a as usize][i], self.lss[b as usize][i]); self.level_eq(x, y) })
    }
}

/// Constants, as the translation has them: twin.rs, decast.rs and the repairs of paths.rs act here, so all passes see the same terms.
impl Cx {
    pub fn const_type(&mut self, c: Name, ls: Ls) -> E {
        if let Some(&t) = self.k.types.get(&(c, ls)) { return t }
        if std::mem::take(&mut self.k.low) { let r = attempt(|| self.const_type(c, ls)); self.k.low = true; return r.unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f))) }
        let (d, l) = (decl(c), self.ls(ls));
        if d.levels.len() != l.len() { crate::fail!("levels", "{} has the wrong number of universe levels", show(c)) }
        if let Some(&o) = env().twinned.get(&c) {
            let t = if let Kind::Thm(_) = d.kind { self.twin_eq(o, ls, true) } else { self.const_type(o, ls) };
            self.k.types.insert((c, ls), t);
            return t;
        }
        let mut t = self.import(d.ty, &d.levels, &l);
        t = self.respell_type(c, t);
        t = self.refold(c, d.ty, t, "statement: Quot.rec folded");
        if let Kind::Thm(_) = d.kind { t = self.decast(c, ls, None, d.ty, t) }
        if crate::paths::repaired(c) { t = self.repair(t, None) }
        self.k.types.insert((c, ls), t);
        t
    }
    /// None if c is not a definition, a theorem or an opaque constant.
    pub fn const_value(&mut self, c: Name, ls: Ls) -> Option<E> {
        let (Kind::Def(..) | Kind::Thm(_) | Kind::Opaque(_)) = decl(c).kind else { return None };
        let f = self.mk(Const(c, ls));
        Some(self.value(f).0)
    }
    /// The value of the Const node f, and the trace of its unfolding.
    pub(crate) fn value(&mut self, f: E) -> (E, T) {
        if let Some(&r) = self.k.values.get(&f) { return r }
        if std::mem::take(&mut self.k.low) { let r = attempt(|| self.value(f)); self.k.low = true; return r.unwrap_or_else(|f| std::panic::resume_unwind(Box::new(f))) }
        let Const(c, ls) = self.n(f) else { unreachable!() };
        let (d, l) = (decl(c), self.ls(ls));
        let (Kind::Def(v, _) | Kind::Thm(v) | Kind::Opaque(v)) = d.kind else { unreachable!() };
        if let Some(&o) = env().twinned.get(&c) {
            let w = if let Kind::Thm(_) = d.kind { self.twin_eq(o, ls, false) } else { self.twin_value(o, ls) };
            let r = (w, self.unfold_trace(f));
            self.k.values.insert(f, r);
            return r;
        }
        let mut w = self.import(v, &d.levels, &l);
        // decast reads a matcher as Lean wrote it.
        if !d.matcher { w = self.respell(c, w) }
        w = self.refold(c, v, w, "body: Quot.rec folded");
        if let Kind::Def(..) = d.kind { let t = self.const_type(c, ls); w = self.decast(c, ls, Some(t), v, w) }
        if d.matcher { w = self.respell(c, w) }
        if let (Kind::Def(..), true) = (&d.kind, crate::paths::repaired(c)) { let t = self.const_type(c, ls); w = self.repair(w, Some(t)) }
        if let Kind::Def(..) = d.kind { w = self.cases_in_place(c, w); w = self.checks_natively(c, ls, w) }
        let r = (w, self.unfold_trace(f));
        self.k.values.insert(f, r);
        r
    }
}

/// Types.
impl Cx {
    /// The type, with no checks and no trace.
    pub fn infer(&mut self, e: E) -> E {
        match self.n(e) {
            Local(_, t, _) | LetLocal(_, t, _) => return t,
            Var(_) => crate::fail!("loose", "a bound variable outside its binder"),
            _ => {}
        }
        let r = self.k.infer.get(e);
        if r != 0 { return r - 1 }
        let m = self.mark();
        let r = self.in_mode(0, |c| c.infer_new(e));
        self.drop_to(m);
        self.k.infer.set(e, r + 1);
        r
    }
    fn infer_new(&mut self, e: E) -> E {
        self.tick();
        match self.n(e) {
            Sort(l) => { let l = self.lsucc(l); self.mk(Sort(l)) }
            Nat(_) => self.const0(known().nat),
            Str(_) => self.const0(known().string),
            Const(c, ls) => self.const_type(c, ls),
            App(..) => {
                let (f, xs) = self.args(e);
                let (mut t, mut j) = (self.infer(f), 0);
                for i in 0..xs.len() {
                    if let Pi(_, b) = self.n(t) { t = b } else { t = self.kinst(t, &xs[j..i]); t = self.ensure_pi(t).1; j = i }
                }
                self.kinst(t, &xs[j..])
            }
            Lam(..) => {
                let (base, mut xs, mut lams, mut b) = (self.level(e) + 1, Args::new(), Args::new(), e);
                while let Lam(a, r) = self.n(b) {
                    let a = self.kinst(a, &xs);
                    let x = self.local(base + xs.len() as u32, a, 0);
                    xs.push(x); lams.push(b); b = r
                }
                let b = self.kinst(b, &xs);
                let t = self.infer(b);
                self.close_pis(t, base, &lams)
            }
            Pi(..) => {
                let (base, mut xs, mut us, mut b) = (self.level(e) + 1, Args::new(), Args::new(), e);
                while let Pi(a, r) = self.n(b) {
                    let a = self.kinst(a, &xs);
                    let u = self.sort_of(a);
                    let x = self.local(base + xs.len() as u32, a, 0);
                    xs.push(x); us.push(u); b = r
                }
                let b = self.kinst(b, &xs);
                let mut l = self.sort_of(b);
                for &u in us.iter().rev() { l = self.ijoin(u, l) }
                self.mk(Sort(l))
            }
            Let(..) => { let b = self.zeta(e); self.infer(b) }
            Proj(_, i, x) => { let t = self.infer(x); let t = self.whnf(t); self.field_type(t, i, x) }
            _ => unreachable!(),
        }
    }
    /// The type of the λs lams, whose body has the type t over locals from the level base on.
    fn close_pis(&mut self, t: E, base: u32, lams: &[E]) -> E {
        let t = self.head_beta(t);
        let mut t = self.kabstr(t, base, lams.len() as u32);
        for &l in lams.iter().rev() { let Lam(a, _) = self.n(l) else { unreachable!() }; t = self.remk(l, Pi(a, t)) }
        t
    }
    /// e with the values of its leading lets put in.
    pub(crate) fn zeta(&mut self, mut e: E) -> E {
        let mut xs = Args::new();
        while let Let(_, v, b) = self.n(e) { let v = self.kinst(v, &xs); xs.push(v); e = b }
        self.kinst(e, &xs)
    }
    /// t as a Π: t itself if it is one, else by whnf. Traced.
    pub fn ensure_pi(&mut self, t: E) -> (E, E) {
        if let Pi(a, b) = self.n(t) { return (a, b) }
        let w = self.whnf(t);
        if let Pi(a, b) = self.n(w) { (a, b) } else { crate::fail!("function", "{} isn't a function type", self.show(w, 4)) }
    }
    /// The level l of a term that reduces to Sort l. Traced.
    pub fn ensure_sort(&mut self, s: E) -> L {
        if let Sort(l) = self.n(s) { return l }
        let w = self.whnf(s);
        if let Sort(l) = self.n(w) { l } else { crate::fail!("sort", "{} isn't a sort", self.show(w, 4)) }
    }
    /// The level l with t : Sort l. No trace.
    pub fn sort_of(&mut self, t: E) -> L {
        let s = self.infer(t);
        if let Sort(l) = self.n(s) { return l }
        let m = self.mark();
        let l = self.in_mode(0, |c| c.ensure_sort(s));
        self.drop_to(m);
        l
    }
    /// t : Prop. No trace.
    pub fn is_prop(&mut self, t: E) -> bool { let l = self.sort_of(t); self.is_zero(l) }
    /// A function is a proof exactly if its values are, so the head decides.
    pub fn is_proof(&mut self, e: E) -> bool {
        let h = self.head(e);
        match self.n(h) {
            Sort(_) | Pi(..) | Nat(_) | Str(_) => return false,
            Const(c, _) => { let r = self.const_class(c); if r != Class::ByLevels { return r == Class::Proof } }
            _ => {}
        }
        let r = self.k.proof.get(h);
        if r != Class::Unknown { return r == Class::Proof }
        let r = match self.n(h) {
            Lam(..) | Let(..) => {
                let mut b = h;
                loop { match self.n(b) { Lam(_, r) | Let(_, _, r) | App(r, _) => b = r, _ => break } }
                if self.loose(b) == 0 { self.is_proof(b) } else if let Sort(_) | Pi(..) = self.n(b) { false } else if let Let(..) = self.n(h) {
                    let b = self.zeta(h);
                    self.is_proof(b)
                } else {
                    let (base, mut xs, mut b) = (self.level(h) + 1, Args::new(), h);
                    while let Lam(a, r) = self.n(b) {
                        let a = self.kinst(a, &xs);
                        let x = self.local(base + xs.len() as u32, a, 0);
                        xs.push(x); b = r
                    }
                    while let App(f, _) = self.n(b) { b = f }
                    let b = self.kinst(b, &xs);
                    self.is_proof(b)
                }
            }
            Proj(s, i, x) => match self.field_class(s, i) { Class::Data => false, Class::Proof => true, _ => self.is_proof(x) || { let t = self.infer(h); self.is_prop(t) } },
            _ => { let t = self.infer(h); self.is_prop(t) }
        };
        self.k.proof.set(h, if r { Class::Proof } else { Class::Data });
        r
    }
    pub(crate) fn own_params(&mut self, c: Name) -> Ls { let ls: Vec<L> = decl(c).levels.iter().map(|&p| self.lmk(LN::Param(p))).collect(); self.levels(&ls) }
    /// The class of a term whose type is in Sort l.
    fn level_class(&self, l: L) -> Class { if self.is_zero(l) { Class::Proof } else if self.never_zero(l) { Class::Data } else { Class::ByLevels } }
    #[inline] fn const_class(&mut self, c: Name) -> Class {
        let mut r = self.k.const_class.get(c);
        if r == Class::Unknown { r = self.new_const_class(c); self.k.const_class.set(c, r) }
        r
    }
    fn new_const_class(&mut self, c: Name) -> Class {
        match ci(c).kind { CK::Thm => return Class::Proof, CK::Ind => return Class::Data, _ => {} }
        let ls = self.own_params(c);
        let t = self.const_type(c, ls);
        let mut b = t;
        while let Pi(_, r) = self.n(b) { b = r }
        if let Sort(_) = self.n(b) { return Class::Data }
