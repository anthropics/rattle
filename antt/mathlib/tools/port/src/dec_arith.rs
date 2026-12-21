// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The decompiler's rules for arithmetic: what ring, linarith, norm_num and their like leave, as calls of antt's solvers. The solvers in base/solve predict what these accept.
use crate::big::Big;
use crate::env::*;
use crate::level;
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::LazyLock;

#[derive(Default)]
pub struct Memo { fam: Map<E, u32>, size: Map<E, u32>, failed: Set<(E, E)>, trust: bool, hope: bool, classes: Vec<(E, E)>, denied: Vec<E>, named: Vec<E>, opaque: bool, strict: u32, busy: bool, spent: u64, most: Option<usize>, pub base: u32, entered: bool, steps: u32, types: Vec<E>, written: bool, left: u32, shut: Map<E, bool>,
    /// The operations that reify is to read, and those that the proof's line opens.
    read: Set<Name>, opened: Set<Name> }
const RING: u32 = 1; const LIN: u32 = 2; const NUM: u32 = 4; const FIELD: u32 = 8; const OMEGA: u32 = 16; const GRIND: u32 = 32; const ABEL: u32 = 64;
/// The family of each name, by the tactic whose lemma it is.
static FAMILY: LazyLock<Vec<u32>> = LazyLock::new(|| env().names.iter().map(|s| {
    let s = if s.starts_with("_private.") { s.find(".0.").map_or(&s[..], |k| &s[k + 3..]) } else { s };
    [(RING, "Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination Mathlib.Tactic.Polyrith Mathlib.Tactic.Algebra Lean.Data.AC Nat.Linear Nat.Internal.Linear"),
     (LIN, "Mathlib.Tactic.Linarith Linarith. CancelDenoms Mathlib.Tactic.CancelDenoms"), (NUM, "Mathlib.Meta.NormNum Mathlib.Meta.Positivity"), (FIELD, "Mathlib.Tactic.FieldSimp"),
     (OMEGA, "Lean.Omega Int.Linear Int.Internal.Linear"), (GRIND, "Lean.Grind Nat.ToInt"), (ABEL, "Mathlib.Tactic.Abel Mathlib.Tactic.Module")]
        .iter().find(|f| f.1.split(' ').any(|p| s.starts_with(p))).map_or(0, |f| f.0)
}).collect());
/// The modules on which the solver in the module `name` rests: they cannot call it.
fn below(name: &str) -> Vec<bool> {
    let ms = &env().modules;
    let mut r = vec![false; ms.len()];
    let Some(m) = ms.iter().position(|m| m.name == name) else { return vec![true; ms.len()] };
    let mut todo = vec![m as u32];
    while let Some(m) = todo.pop() { if !std::mem::replace(&mut r[m as usize], true) { todo.extend(&ms[m as usize].imports) } }
    // nor can those that stand before the last one that it names
    let ours = |m: usize| ms[m].name.starts_with("Tr");
    let named = (0..ms.len()).filter(|&m| r[m] && ours(m)).flat_map(|m| &ms[m].decls).flat_map(|&c| { let d = decl(c); let mut v = env().constants(d.ty); if let Kind::Thm(x) | Kind::Def(x, _) = d.kind { v.extend(env().constants(x)) } v });
    let last = named.filter_map(|c| env().decls[c as usize].as_ref()).map(|d| d.module as usize).filter(|&m| !ours(m)).max().unwrap_or(0);
    if logs("arith") { eprintln!("{name} stands after {}", ms[last].name) }
    for m in 0..=last { r[m] |= !ours(m) }
    r
}
static BELOW: LazyLock<[Vec<bool>; 7]> = LazyLock::new(|| [below("TrRing"), below("TrLin"), below("TrField"), below("TrOmega"), below("TrAbel"), below("TrLogic"), below("TrInt")]);
fn after(t: &Tr, ms: &str) -> bool { let here = decl(level::item_const(t.l.item).0).module as usize; !env().modules[here].name.starts_with("Tr") && ms.split(' ').all(|m| env().modules.iter().position(|x| x.name == m).is_some_and(|i| i < here)) }
fn may(t: &Tr, k: usize) -> bool {
    static LAST: LazyLock<usize> = LazyLock::new(|| "Field.Defs CharZero.Defs Module.Defs Order.Ring.Defs".split(' ').map(|m| env().modules.iter().position(|x| x.name == format!("Mathlib.Algebra.{m}")).unwrap_or(usize::MAX)).max().unwrap());
    let here = decl(level::item_const(t.l.item).0).module as usize;
    if [0, 1, 2, 4].contains(&k) { here > *LAST && !env().modules[here].name.starts_with("Tr") } else { !BELOW[k][here] }
}
fn log(t: &mut Tr, what: &str) { if logs("arith") { eprintln!("arith\t{}\t{what}", show(level::item_const(t.l.item).0)) } }

/// A theorem that a tactic has made of a part of its proof.
fn aux(c: Name) -> bool { let s = show(c).rsplit('.').next().unwrap(); matches!(decl(c).kind, Kind::Thm(_)) && (s.starts_with("_proof_") || s.starts_with("_abel_")) }
/// Its families and its weight.
fn inner(c: Name) -> (u32, u32) {
    static SEEN: LazyLock<std::sync::RwLock<Map<Name, (u32, u32)>>> = LazyLock::new(Default::default);
    if let Some(&r) = SEEN.read().unwrap().get(&c) { return r }
    let Kind::Thm(v) = decl(c).kind else { unreachable!() };
    let r = env().constants(v).into_iter().fold((0, 1), |(f, w), k| if env().decls[k as usize].is_none() { (f, w) } else if aux(k) { let r = inner(k); (f | r.0, w + r.1) }
        else { (f | FAMILY[k as usize], w + matches!(decl(k).kind, Kind::Thm(_)) as u32) });
    SEEN.write().unwrap().insert(c, r);
    r
}
/// e with such a theorem at its head opened.
fn opened(t: &mut Tr, e: E) -> E {
    let (h, xs) = t.cx.spine(e);
    let Const(c, ls) = t.cx.n(h) else { return e };
    if !aux(c) { return e }
    let (Kind::Thm(v), ls) = (&decl(c).kind, t.cx.ls(ls)) else { unreachable!() };
    let v = t.cx.import(*v, &decl(c).levels, &ls);
    t.cx.beta(v, &xs)
}
/// The families of solvers' lemmas that e names.
fn fam(t: &mut Tr, e: E) -> u32 {
    if let Some(&f) = t.l.dec.arith.fam.get(&e) { return f }
    deep();
    let f = match t.cx.n(e) {
        Const(c, _) => if aux(c) { inner(c).0 } else { FAMILY[c as usize] },
        Local(..) | LetLocal(..) => 0,
        n => { let mut xs = vec![]; n.map(|x, _| { xs.push(x); x }); xs.into_iter().fold(0, |f, x| f | fam(t, x)) }
    };
    t.l.dec.arith.fam.insert(e, f);
    f
}
/// The number of lemmas applied in a proof, up to a thousand: about what its text would come to.
fn weight(t: &mut Tr, e: E) -> u32 {
    if let Some(&f) = t.l.dec.arith.size.get(&e) { return f }
    deep();
    let f = match t.cx.n(e) {
        Const(c, _) => if aux(c) { inner(c).1 } else { matches!(decl(c).kind, Kind::Thm(_)) as u32 },
        Local(..) | LetLocal(..) => 0,
        n => { let mut xs = vec![]; n.map(|x, _| { xs.push(x); x }); xs.into_iter().fold(0, |f, x| f + weight(t, x)).min(1000) }
    };
    t.l.dec.arith.size.insert(e, f);
    f
}
fn parts(t: &Tr, e: E) -> Option<(&'static str, Vec<E>)> { let (h, xs) = t.cx.spine(e); if let Const(c, _) = t.cx.n(h) { Some((show(c), xs)) } else { None } }
fn con2(t: &mut Tr, name: &str, f: impl FnOnce(&mut Tr) -> Vec<E>) -> E { let xs = f(t); con(t, name, &xs) }
fn lit(t: &mut Tr, n: u32) -> E { t.cx.nat(Big::of(n)) }
fn con(t: &mut Tr, name: &str, xs: &[E]) -> E { t.cx.call(name, &[], xs) }
/// What the searches for one of grind's proofs may take, in the kernel's steps.
const FUEL: u64 = 12_000_000;
fn sound(t: &mut Tr, e: E) -> bool { t.cx.quiet(|c| attempt(|| c.bounded(100_000, |c| c.check(e)).is_some()).unwrap_or(false)) }
/// Equal once some shut instances unfold, which the proof's line then names.
fn agree(t: &mut Tr, a: E, b: E, steps: u64) -> bool {
    let m = t.cx.mark();
    let r = t.cx.bounded(steps, |c| c.in_mode(crate::kernel::SOFT, |c| c.defeq(a, b))) == Some(true);
    let tr = t.cx.take(m);
    let r = r && !t.cx.is_hard(tr) && t.cx.shut_names(tr).iter().all(|&c| decl(c).instance || show(c).rsplit('.').next().unwrap().starts_with("inst") || show(c).contains(".to"));
    if r { t.cx.push(tr) }
    r
}
/// Equal by what unfolds everywhere.
fn alike(t: &mut Tr, a: E, b: E, steps: u64) -> bool {
    if a == b { return true }
    if t.l.dec.arith.spent > FUEL { return false }
    let was = t.cx.k.steps;
    let r = t.cx.openly(steps, |c| c.deq(a, b)) == Some(true) || ["LE.le", "LT.lt"].iter().any(|f| t.cx.is(a, f) && t.cx.is(b, f)) && agree(t, a, b, steps);
    t.l.dec.arith.spent += 20 + t.cx.k.steps - was;
    r
}

/// The structures that are known on a type.
#[derive(Default, Clone)]
struct Known { u: L, semiring: Option<E>, ring: Option<E>, semifield: Option<E>, field: Option<E>, char0: Option<E>, order: Option<E>, strict: Option<E>, mul_group: Option<E>, mul_monoid: Option<E>, lattice: Option<E>, sup: Option<E>, inf: Option<E>, partial: Option<E>, pre: Option<E>, group: Option<E>, monoid: Option<E>, modules: Vec<(E, E)> }
fn fixed(name: &str) -> &'static [&'static str] {
    match name {
        "Real" => &["Real.instField", "Real.commRing", "Real.linearOrder", "Real.instIsStrictOrderedRing"],
        "Rat" => &["Rat.instField", "Rat.commRing", "Rat.linearOrder", "Rat.instIsStrictOrderedRing", "Rat.instCharZero"],
        "Complex" => &["Complex.instField", "Complex.commRing", "Complex.instCharZero"],
        "Int" => &["Int.instCommRing", "Int.instLinearOrder", "Int.instIsStrictOrderedRing"],
        "Nat" => &["Nat.instCommSemiring"],
        "NNReal" => &["NNReal.instSemifield", "NNReal.instCommSemiring"],
        _ => &[],
    }
}
fn known(t: &mut Tr, a: E, within: &[E]) -> Known {
    let mut k = Known::default();
    let here = decl(level::item_const(t.l.item).0).module;
    let mut found: Vec<E> = vec![];
    // an abbreviation has the instances of what it stands for
    let bare = match t.cx.n(t.cx.head(a)) { Const(c, ls) if decl(c).red == Red::Reducible => { let xs = t.cx.spine(a).1; t.cx.quiet(|x| x.const_value(c, ls)).map_or(a, |v| t.cx.beta(v, &xs)) } _ => a };
    if let Const(c, _) = t.cx.n(a) { for n in fixed(show(c)) { if let Some(i) = find(n).filter(|&i| decl(i).module < here) { found.push(t.cx.konst(i, &[])) } } }
    let (mut todo, mut seen, mut left) = (within.iter().rev().copied().collect::<Vec<E>>(), Set::default(), 30_000);
    while let (Some(e), true) = (todo.pop(), left > 0) {
        if !seen.insert(e) { continue }
        left -= 1;
        match t.cx.n(e) {
            App(..) => {
                let (h, xs) = t.cx.spine(e);
                if let Const(c, _) = t.cx.n(h) {
                    if xs.contains(&a) || xs.contains(&bare) || xs.first().is_some_and(|&x| t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(a)) { for (b, &x) in env().binders(decl(c).ty).iter().zip(&xs) { if b.1 == Bi::Inst && t.cx.loose(x) == 0 && !found.contains(&x) { found.push(x) } } }
                } else { todo.push(h) }
                todo.extend(xs)
            }
            Local(_, ty, _) | LetLocal(_, ty, _) => todo.push(ty),
            n => { n.map(|x, _| { todo.push(x); x }); }
        }
    }
    for x in found {
        let ty = t.cx.quiet(|c| c.infer(x));
        let (h, xs) = t.cx.spine(ty);
        let Const(c, ls) = t.cx.n(h) else { continue };
        if show(c) == "Module" && xs[1] == a && !k.modules.iter().any(|m| m.0 == xs[0]) { k.modules.push((xs[0], x)) }
        if xs.first() != Some(&a) && xs.first() != Some(&bare) && !xs.first().is_some_and(|&x| t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(a) && alike(t, x, a, 2000)) { continue }
        let slot = match show(c) { "CommSemiring" => &mut k.semiring, "CommRing" => &mut k.ring, "Semifield" => &mut k.semifield, "Field" => &mut k.field,
            "CharZero" => &mut k.char0, "LinearOrder" => &mut k.order, "IsStrictOrderedRing" => &mut k.strict,
            "CommGroup" => &mut k.mul_group, "CommMonoid" => &mut k.mul_monoid, "Lattice" => &mut k.lattice, "SemilatticeSup" => &mut k.sup, "SemilatticeInf" => &mut k.inf, "PartialOrder" => &mut k.partial, "Preorder" => &mut k.pre, "AddCommGroup" => &mut k.group, "AddCommMonoid" => &mut k.monoid, _ => continue };
        if slot.is_none() { *slot = Some(x); k.u = t.cx.ls(ls)[0] }
    }
    if let (None, Some(f)) = (k.ring, k.field) { k.ring = Some(t.cx.call("Field.toCommRing", &[k.u], &[a, f])) }
    let partial = k.order.map(|o| t.cx.call("LinearOrder.toPartialOrder", &[k.u], &[a, o])).or(k.partial);
    if let (None, Some(f), Some(o), Some(s), true) = (k.char0, k.field, partial, k.strict, find("Solver.char_zero").is_some()) {
        let d = decl(named("Solver.char_zero"));
        let Kind::Thm(v) = d.kind else { unreachable!() };
        let v = t.cx.import(v, &d.levels, &[k.u]);
        k.char0 = Some(t.cx.beta(v, &[a, f, o, s]))
    }
    k
}

/// Reads terms of the type a as expressions. weak: as antt's reify reads them.
struct Reader { decimal: bool, unclear: bool, heads: Vec<E>, vecs: Option<(E, L, Vec<E>)>, a: E, weak: bool, ring: bool, field: bool, atoms: Vec<E>, exps: Vec<E>, ops: u32, inverse: bool }
fn place(t: &mut Tr, list: &mut Vec<E>, e: E) -> E {
    let at = list.iter().position(|&x| x == e).or_else(|| {
        let (h, n) = (t.cx.head(e), t.cx.spine(e).1.len());
        (0..list.len()).find(|&i| { let x = list[i]; t.cx.head_const(x).is_some() && t.cx.head_const(x) == t.cx.head_const(h) && t.cx.spine(x).1.len() == n && alike(t, x, e, 12_000) })
    }).unwrap_or_else(|| { list.push(e); list.len() - 1 });
    lit(t, at as u32)
}
/// Without a redex at the head: a λ applied, or a field of a written structure.
fn plainer(t: &mut Tr, e: E) -> E {
    let e = t.cx.head_beta(e);
    let (h, xs) = t.cx.spine(e);
    let (i, x, rest) = match t.cx.n(h) { Const(c, _) => match decl(c).proj { Some(p) if !p.class && xs.len() > p.params => (p.index, xs[p.params], &xs[p.params + 1..]), _ => return e }, Proj(_, i, x) => (i as usize, x, &xs[..]), _ => return e };
    let x = plainer(t, x);
    let (k, ys) = t.cx.spine(x);
    let Const(k, _) = t.cx.n(k) else { return e };
    let Kind::Ctor { params, fields, .. } = decl(k).kind else { return e };
    if ys.len() != params + fields { return e }
    let r = t.cx.apps(ys[params + i], rest);
    plainer(t, r)
}
fn numeral(t: &Tr, e: E) -> Option<E> {
    if let Nat(_) = t.cx.n(e) { return Some(e) }
    match parts(t, e)? { ("OfNat.ofNat", xs) if xs.len() == 3 && matches!(t.cx.n(xs[1]), Nat(_)) => Some(xs[1]), _ => None }
}
impl Reader {
    fn exp(&mut self, t: &mut Tr, e: E) -> E {
        let e = plainer(t, e);
        if let Some(n) = numeral(t, e) { return con(t, "Solver.Exp.lit", &[n]) }
        if t.cx.level(e) == 0 && t.cx.is(e, "HSub.hSub") { if let Some(n) = t.cx.openly(5000, |c| c.whnf(e)).filter(|&n| matches!(t.cx.n(n), Nat(_))) { return con(t, "Solver.Exp.lit", &[n]) } }
        if let Some((f, xs)) = parts(t, e) {
            let nat = |t: &Tr, k: usize| xs[..k].iter().all(|&x| t.cx.is(x, "Nat"));
            match (f, xs.len()) {
                ("Nat.succ", 1) => { let a = self.exp(t, xs[0]); return con(t, "Solver.Exp.succ", &[a]) }
                ("Nat.zero", 0) => { let z = lit(t, 0); return con(t, "Solver.Exp.lit", &[z]) }
                ("HAdd.hAdd", 6) if nat(t, 3) => {
                    let k = numeral(t, xs[5]).and_then(|n| if let Nat(i) = t.cx.n(n) { t.cx.nats[i as usize].small() } else { None });
                    if let Some(k) = k.filter(|&k| k <= if self.weak { 30 } else { 1 }) { let a = self.exp(t, xs[4]); return (0..k).fold(a, |a, _| con(t, "Solver.Exp.succ", &[a])) }
                    if !self.weak { let (a, b) = (self.exp(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Exp.add", &[a, b]) }
                }
                ("HMul.hMul", 6) if nat(t, 3) && !self.weak => { let (a, b) = (self.exp(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Exp.mul", &[a, b]) }
                ("HPow.hPow", 6) if nat(t, 3) && !self.weak => { let (a, b) = (self.exp(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Exp.pow", &[a, b]) }
                ("Nat.cast", 3) if nat(t, 1) => return self.exp(t, xs[2]),
                _ => {}
            }
        }
        let i = place(t, &mut self.exps, e);
        con(t, "Solver.Exp.nvar", &[i])
    }
    fn term(&mut self, t: &mut Tr, e: E) -> E {
        deep();
        let (e, a) = (plainer(t, e), self.a);
        if let Some((f, xs)) = parts(t, e) {
            let twin = xs.first().copied().filter(|&x| x != a && xs.len() >= 3 && t.cx.head_const(x).is_some() && alike(t, x, a, 300)).unwrap_or(a);
            let same = |k: usize| xs[..k].iter().all(|&x| x == a || x == twin);
            let two = match (f, xs.len()) {
                ("HAdd.hAdd", 6) if same(3) => "Solver.Expr.add", ("HMul.hMul", 6) if same(3) => "Solver.Expr.mul",
                ("HSMul.hSMul", 6) if same(3) && !t.cx.is(a, "Nat") && !t.cx.is(a, "Int") => "Solver.Expr.mul",
                ("HSub.hSub", 6) if same(3) && self.ring => "Solver.Expr.sub", ("HDiv.hDiv", 6) if same(3) && self.field => "Solver.Expr.div", _ => "",
            };
            if !two.is_empty() { self.note(t, e, 2); self.ops += 1; self.inverse |= two.ends_with("div"); let (x, y) = (self.term(t, xs[4]), self.term(t, xs[5]));
                // in ℚ, n • x and a / b both unfold to products
                self.unclear |= self.weak && t.cx.is(a, "Rat") && (two.ends_with("div") || t.cx.is(y, "Solver.Expr.inv")) && ["nat", "one", "zero"].iter().any(|k| t.cx.is(x, &format!("Solver.Expr.{k}")));
                return con(t, two, &[x, y]) }
            match (f, xs.len()) {
                ("Neg.neg", 3) if same(1) && self.ring => { self.note(t, e, 1); self.ops += 1; let x = self.term(t, xs[2]); return con(t, "Solver.Expr.neg", &[x]) }
                ("Inv.inv", 3) if same(1) && self.field => { self.note(t, e, 1); self.ops += 1; self.inverse = true; let x = self.term(t, xs[2]); return con(t, "Solver.Expr.inv", &[x]) }
                ("HPow.hPow", 6) if same(1) && t.cx.is(xs[1], "Nat") => { self.note(t, e, 2); self.ops += 1; let (x, n) = (self.term(t, xs[4]), self.exp(t, xs[5])); return con(t, "Solver.Expr.pow", &[x, n]) }
                ("HSMul.hSMul", 6) if xs[1] == a && t.cx.is(xs[0], "Nat") => { self.note(t, e, 2); self.ops += 1; let (n, x) = (self.exp(t, xs[4]), self.term(t, xs[5])); return con(t, "Solver.Expr.nsmul", &[n, x]) }
                ("OfNat.ofNat", 3) if same(1) && matches!(t.cx.n(xs[1]), Nat(_)) => {
                    if t.cx.is(xs[2], "Zero.toOfNat0") { return con(t, "Solver.Expr.zero", &[]) }
                    if t.cx.is(xs[2], "One.toOfNat1") { return con(t, "Solver.Expr.one", &[]) }
                    let n = con(t, "Solver.Exp.lit", &[xs[1]]);
                    return con(t, "Solver.Expr.nat", &[n])
                }
                ("OfScientific.ofScientific", 5) if same(1) && self.weak && self.field && after(t, "Mathlib.Algebra.Field.Rat Mathlib.Data.Rat.Cast.Defs") => if let (Some(m), Some(k)) = (numeral(t, xs[2]), numeral(t, xs[4])) {
                    (self.decimal, self.inverse, self.ops) = (true, true, self.ops + 1);
                    let ten = lit(t, 10);
                    let [m, ten, k] = [m, ten, k].map(|n| con(t, "Solver.Exp.lit", &[n]));
                    let [m, ten] = [m, ten].map(|n| con(t, "Solver.Expr.nat", &[n]));
                    let p = con(t, "Solver.Expr.pow", &[ten, k]);
                    return con(t, if t.cx.is(xs[3], "Bool.true") { "Solver.Expr.div" } else { "Solver.Expr.mul" }, &[m, p])
                },
                ("Zero.zero", 2) if same(1) => return con(t, "Solver.Expr.zero", &[]),
                ("One.one", 2) if same(1) => return con(t, "Solver.Expr.one", &[]),
                ("Nat.cast", 3) if same(1) => { let n = self.exp(t, xs[2]); return con(t, "Solver.Expr.nat", &[n]) }
                ("Int.ofNat", 1) if t.cx.is(a, "Int") => { let n = self.exp(t, xs[0]); return con(t, "Solver.Expr.nat", &[n]) }
                ("Nat.succ", 1) if t.cx.is(a, "Nat") => { let (x, o) = (self.term(t, xs[0]), con(t, "Solver.Expr.one", &[])); return con(t, "Solver.Expr.add", &[x, o]) }
                _ => {}
            }
        }
        if let Nat(_) = t.cx.n(e) { let n = con(t, "Solver.Exp.lit", &[e]); return con(t, "Solver.Expr.nat", &[n]) }
        let i = place(t, &mut self.atoms, e);
        con(t, "Solver.Expr.var", &[i])
    }
    /// A statement as a Fact.
    fn fact(&mut self, t: &mut Tr, p: E) -> Option<E> {
        let p = t.view(p);
        let (f, xs) = parts(t, p)?;
        let (c, n) = match (f, xs.len()) {
            ("LE.le", 4) => ("Solver.Fact.le", 2), ("LT.lt", 4) => ("Solver.Fact.lt", 2), ("Eq", 3) => ("Solver.Fact.eq", 1),
            ("And" | "TrBase.Times", 2) => { let (x, y) = (self.fact(t, xs[0])?, self.fact(t, xs[1])?); return Some(con(t, if f == "And" { "Solver.Fact.and" } else { "Solver.Fact.times" }, &[x, y])) }
            ("False", 0) => return Some(con(t, "Solver.Fact.no", &[])),
            ("True", 0) => return Some(con(t, "Solver.Fact.yes", &[])),
            _ => return None,
        };
        if xs[0] != self.a { return None }
        if n == 2 { self.note(t, p, 2) }
        let (x, y) = (self.term(t, xs[n]), self.term(t, xs[n + 1]));
        Some(con(t, c, &[x, y]))
    }
}
impl Reader {
    /// A term of a group or a module. whole: the scalars are numbers.
    fn vec(&mut self, t: &mut Tr, e: E, group: bool, whole: bool) -> E {
        deep();
        let (e, v) = (plainer(t, e), self.vecs.as_ref().unwrap().0);
        if let Some((f, xs)) = parts(t, e) {
            let same = |k: usize| xs[..k].iter().all(|&x| x == v);
            match (f, xs.len()) {
                ("HAdd.hAdd", 6) if same(3) => { self.note(t, e, 2); self.ops += 1; let (x, y) = (self.vec(t, xs[4], group, whole), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.add", &[x, y]) }
                ("HSub.hSub", 6) if same(3) && group => { self.note(t, e, 2); self.ops += 1; let (x, y) = (self.vec(t, xs[4], group, whole), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.sub", &[x, y]) }
                ("Neg.neg", 3) if same(1) && group => { self.note(t, e, 1); self.ops += 1; let x = self.vec(t, xs[2], group, whole); return con(t, "Solver.Vec.neg", &[x]) }
                ("OfNat.ofNat", 3) if same(1) && t.cx.is(xs[2], "Zero.toOfNat0") => return con(t, "Solver.Vec.zero", &[]),
                ("HSMul.hSMul", 6) if xs[1] == v && xs[0] == self.a && !whole => { self.note(t, e, 2); let (c, x) = (self.term(t, xs[4]), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.smul", &[c, x]) }
                ("HSMul.hSMul", 6) if xs[1] == v && t.cx.is(xs[0], "Nat") => { self.note(t, e, 2); let (c, x) = (self.exp(t, xs[4]), self.vec(t, xs[5], group, whole)); return con(t, "Solver.Vec.nsmul", &[c, x]) }
                _ => {}
            }
        }
        let i = place(t, &mut self.vecs.as_mut().unwrap().2, e);
        con(t, "Solver.Vec.vec", &[i])
    }
    /// A term of a commutative monoid or group that is written with products.
    fn prod(&mut self, t: &mut Tr, e: E, group: bool) -> E {
        deep();
        let (e, v) = (plainer(t, e), self.vecs.as_ref().unwrap().0);
        if let Some((f, xs)) = parts(t, e) {
            let same = |k: usize| xs[..k].iter().all(|&x| x == v);
            match (f, xs.len()) {
                ("HMul.hMul", 6) if same(3) => { self.note(t, e, 2); let (x, y) = (self.prod(t, xs[4], group), self.prod(t, xs[5], group)); return con(t, "Solver.Vec.add", &[x, y]) }
                ("HDiv.hDiv", 6) if same(3) && group => { self.note(t, e, 2); let (x, y) = (self.prod(t, xs[4], group), self.prod(t, xs[5], group)); return con(t, "Solver.Vec.sub", &[x, y]) }
                ("Inv.inv", 3) if same(1) && group => { self.note(t, e, 1); let x = self.prod(t, xs[2], group); return con(t, "Solver.Vec.neg", &[x]) }
                ("OfNat.ofNat", 3) if same(1) && t.cx.is(xs[2], "One.toOfNat1") => return con(t, "Solver.Vec.zero", &[]),
                ("HPow.hPow", 6) if same(1) && t.cx.is(xs[1], "Nat") => { self.note(t, e, 2); let (c, x) = (self.exp(t, xs[5]), self.prod(t, xs[4], group)); return con(t, "Solver.Vec.nsmul", &[c, x]) }
                ("HPow.hPow", 6) if same(1) && t.cx.is(xs[1], "Int") && group => { self.note(t, e, 2); let (c, x) = (self.term(t, xs[5]), self.prod(t, xs[4], group)); return con(t, "Solver.Vec.smul", &[c, x]) }
                _ => {}
            }
        }
        let i = place(t, &mut self.vecs.as_mut().unwrap().2, e);
        con(t, "Solver.Vec.vec", &[i])
    }
    /// A statement as a Claim.
    fn claim(&mut self, t: &mut Tr, p: E) -> Option<E> {
        let p = t.view(p);
        let (f, xs) = parts(t, p)?;
        match (f, xs.len()) {
            ("Eq", 3) if xs[0] == self.a => { let (x, y) = (self.term(t, xs[1]), self.term(t, xs[2])); Some(con(t, "Solver.Claim.eq", &[x, y])) }
            ("Eq", 3) if matches!(t.cx.n(xs[0]), Sort(_)) => { let (x, y) = (self.claim(t, xs[1])?, self.claim(t, xs[2])?); Some(con(t, "Solver.Claim.same", &[x, y])) }
            ("Not", 1) => { let ("Eq", ys) = parts(t, xs[0])? else { return None }; if ys[0] != self.a { return None } let (x, y) = (self.term(t, ys[1]), self.term(t, ys[2])); Some(con(t, "Solver.Claim.ne", &[x, y])) }
            ("And", 2) => { let (x, y) = (self.claim(t, xs[0])?, self.claim(t, xs[1])?); Some(con(t, "Solver.Claim.and", &[x, y])) }
            ("True", 0) => Some(con(t, "Solver.Claim.yes", &[])),
            _ => None,
        }
    }
}
fn int(t: &mut Tr, z: E) -> Option<E> {
    if let Some(n) = numeral(t, z) { return Some(con(t, "Int.ofNat", &[n])) }
    match parts(t, z)? {
        ("Neg.neg", xs) if xs.len() == 3 => { let Nat(i) = t.cx.n(numeral(t, xs[2])?) else { return None }; let p = t.cx.nats[i as usize].pred()?; let p = t.cx.nat(p); Some(con(t, "Int.negSucc", &[p])) }
        ("Int.ofNat" | "Int.negSucc", xs) if xs.len() == 1 && numeral(t, xs[0]).is_some() => Some(z),
        _ => None,
    }
}
fn list(t: &mut Tr, u: L, a: E, xs: &[E]) -> E { let nil = t.cx.call("List.nil", &[u], &[a]); xs.iter().rev().fold(nil, |l, &x| t.cx.call("List.cons", &[u], &[a, x, l])) }
fn shut(t: &mut Tr, f: E) -> bool {
    fn ok(t: &mut Tr, w: E, xs: &[E], fuel: u32, heads: &mut Vec<Name>) -> bool {
        if t.cx.level(w) < t.cx.level(xs[0]) || xs.contains(&w) { return true }
        let Some(w) = t.cx.openly(20_000, |c| c.whnf(w)) else { return false };
        if xs.contains(&w) { return true }
        let (h, ys) = t.cx.spine(w);
        fuel > 0 && match t.cx.n(h) {
            Const(c, _) => { let d = decl(c); heads.push(c); matches!(d.kind, Kind::Def(..) | Kind::Opaque(_) | Kind::Axiom | Kind::Ind(_)) && !d.matcher && !d.aux_rec && !(show(c).starts_with("Nat.") && crate::base::is_base(c)) }
            Proj(..) | Local(..) => t.cx.level(h) < t.cx.level(xs[0]),
            _ => false,
        } && ys.iter().all(|&y| ok(t, y, xs, fuel - 1, heads))
    }
    if let Some(&r) = t.l.dec.arith.shut.get(&f) { return r }
    let ty = t.cx.quiet(|c| c.infer(f));
    let l = t.cx.above(&[f, ty]);
    let (xs, _) = t.cx.open_pis(ty, l, 2);
    let w = t.cx.apps(f, &xs);
    let mut heads = vec![];
    let r = ok(t, w, &xs, 3, &mut heads) && !heads.iter().any(|c| t.l.dec.arith.opened.contains(c));
    if r { t.l.dec.arith.read.extend(heads) }
    t.l.dec.arith.shut.insert(f, r);
    r
}
impl Reader {
    fn note(&mut self, t: &mut Tr, e: E, k: usize) { if self.weak { let mut f = e; for _ in 0..k { let App(g, _) = t.cx.n(f) else { return }; f = g } if !self.heads.contains(&f) { self.heads.push(f) } } }
}

/// head is a solver's theorem at the arguments before its `Reified`, which is to take l to s and r to s2. The call, if the test passes.
fn call(t: &mut Tr, head: E, rd: &Reader, u: L, (l, r): (E, E), (s, s2): (E, E), test: bool) -> Option<(A, Sh, E)> {
    if rd.unclear || !rd.heads.iter().all(|&f| shut(t, f)) { return None }
    let ty = t.cx.quiet(|c| c.infer(head));
    let Pi(q, rest) = t.cx.n(ty) else { return None };
    let Pi(eq, _) = t.cx.n(rest) else { return None };
    let run = t.cx.spine(q).1[4];
    let (f, xs) = t.cx.spine(t.cx.spine(eq).1[1]);
    let goal = t.cx.apps(f, &[xs[0], l, r]);
    if test && t.l.dec.arith.spent > FUEL { return None }
    let was = t.cx.k.steps;
    let w = t.cx.quiet(|c| c.bounded(if test { 3_000_000 } else { 20_000_000 }, |c| c.whnf(goal)));
    t.l.dec.arith.spent += 2000 + t.cx.k.steps - was;
    let Some(w) = w else { log(t, "long"); return None };
    if !t.cx.is(w, "Bool.true") && !std::mem::take(&mut t.l.dec.arith.trust) { return None }
    let (nat, z) = (con(t, "Nat", &[]), t.cx.lzero());
    let (mut env, mut exps) = (list(t, u, rd.a, &rd.atoms), list(t, z, nat, &rd.exps));
    if let Some((v, w, xs)) = &rd.vecs {
        let (a, b) = (t.cx.call("List", &[u], &[rd.a]), t.cx.call("List", &[z], &[nat]));
        exps = t.cx.call("Prod.mk", &[u, z], &[a, b, env, exps]);
        env = list(t, *w, *v, xs)
    }
    for (x, y) in [(l, s), (r, s2)] { let v = t.cx.apps(run, &[env, exps, x]); if !rd.decimal && v != y && t.cx.openly(400_000, |c| c.deq(v, y)) != Some(true) && !(matches!(t.cx.n(rd.a), Sort(_)) && agree(t, v, y, 100_000)) { let s = parts(t, head).map_or("", |x| x.0); log(t, &format!("misread\t{s}")); return None } }
    if test { return Some((NONE, EL, 0)) }
    if logs("arith") {
        let mut f = parts(t, head).unwrap().0.to_string();
        for (k, w) in [("Solver.Exp.nvar", " ℕ-atom"), ("Solver.Expr.nsmul", " nsmul"), ("Solver.Exp.add", " exp-add"), ("Solver.Exp.mul", " exp-mul"), ("Solver.Fact.times", " product")] { if mentions(t, &[l, r], |s| s == k) { f.push_str(w) } }
        if !rd.weak { f.push_str(" written at "); let a = rd.vecs.as_ref().map_or(rd.a, |v| v.0); f.push_str(parts(t, a).map_or(if let Pi(..) = t.cx.n(a) { "a function type" } else { "a variable" }, |x| x.0)) }
        log(t, &format!("kind\t{f}"))
    }
    library(t, head, rd)
}
/// For the log: what the statement and the tree have in them that the solvers may not read.
fn why(t: &mut Tr, what: &str, p: E, e: E, k: &Known) {
    if !logs("arith") { return }
    let mut s = String::from(if k.field.is_some() { "field" } else if k.semifield.is_some() { "semifield" } else if k.ring.is_some() { "ring" } else if k.semiring.is_some() { "semiring" } else { "none" });
    if k.char0.is_none() { s.push_str(" any-char") }
    for (w, n) in [("ZPow.toPow", " zpow"), ("Int.cast", " int-cast"), ("Rat.cast", " rat-cast"), ("HSMul.hSMul", " smul"), ("Nat.rawCast", " raw"), ("OfScientific.ofScientific", " decimal"), ("Algebra.algebraMap", " algebraMap"), ("instSubNat", " nat-sub")] { if mentions(t, &[p], |x| x == w) { s.push_str(n) } }
    for (w, n) in [("Mathlib.Tactic.Ring.Common.atom_pf'", " +atoms"), ("Mathlib.Tactic.Ring.Common.smul_congr", " +smul"), ("Mathlib.Tactic.Ring.intCast_add", " +intCast"), ("Mathlib.Tactic.Ring.of_lift", " +lift"), ("Mathlib.Tactic.FieldSimp.NF.zpow_eq_eval", " +zpow"), ("Mathlib.Tactic.Module.NF.eval_algebraMap", " +tower")] { if mentions(t, &[e], |x| x == w) { s.push_str(n) } }
    if t.l.dec.arith.spent > FUEL { s.push_str(" out-of-fuel") }
    log(t, &format!("{what}\t{s}"))
}
fn reader(a: E, weak: bool, ring: bool, field: bool) -> Reader { Reader { decimal: false, unclear: false, heads: vec![], vecs: None, a, weak, ring, field, atoms: vec![], exps: vec![], ops: 0, inverse: false } }

/// a = b by normal forms.
fn ring(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let ("Eq", xs) = parts(t, p)? else { return None };
    if xs.len() != 3 || !may(t, 0) { return None }
    const OPS: [&str; 11] = ["HAdd.hAdd", "HMul.hMul", "HSub.hSub", "HDiv.hDiv", "Neg.neg", "Inv.inv", "HPow.hPow", "HSMul.hSMul", "OfNat.ofNat", "Nat.cast", "Int.cast"];
    if !xs[1..].iter().any(|&x| parts(t, x).is_some_and(|f| OPS.contains(&f.0))) { return None }
    let by = fam(t, e) & (RING | NUM | FIELD | LIN | ABEL | GRIND | OMEGA) != 0;
    if weight(t, e) < if by { 2 } else { 4 } || t.l.dec.arith.failed.contains(&(xs[1], xs[2])) { return None }
    let o = opened(t, e);
    let (a, k) = (xs[0], known(t, xs[0], &[p, o]));
    if t.cx.is(a, "Nat") { if let Some(r) = natural(t, p, &xs) { return Some(r) } }
    for weak in [true, false] {
        let (field, ring) = (k.field.is_some() || k.semifield.is_some() && k.ring.is_none(), k.ring.is_some());
        let mut rd = reader(a, weak, ring, field);
        let (l, r) = (rd.term(t, xs[1]), rd.term(t, xs[2]));
        if rd.ops == 0 { break }
        let (name, ys): (&str, Vec<E>) = match (rd.inverse, k.field, k.semifield, k.ring, k.semiring, k.char0) {
            (true, Some(f), _, _, _, Some(c)) => ("by_field", vec![f, c]), (true, Some(f), ..) => ("by_field'", vec![f]),
            (true, None, Some(f), _, _, Some(c)) => ("by_semifield", vec![f, c]), (true, None, Some(f), ..) => ("by_semifield'", vec![f]),
            (_, _, _, Some(r), ..) => ("by_ring", vec![r]), (_, _, _, _, Some(s), _) => ("by_semiring", vec![s]),
            (_, _, Some(f), ..) => ("by_semifield'", vec![f]),
            _ => break,
        };
        let Some(key) = t.site(p, if weak { "ring" } else { "ring-sealed" }) else { continue };
        let head = t.cx.call(name, &[k.u], &[&[a], &ys[..], &xs[1..]].concat());
        if let Some((x, s, q)) = call(t, head, &rd, k.u, (l, r), (xs[1], xs[2]), false) { log(t, if weak { "ring" } else { "ring-sealed" }); return Some((t.mark(key, x), s, q)) }
    }
    if may(t, 2) && fam(t, e) & RING != 0 && fam(t, p) == 0 {
        let facts = rewrites(t, o, a);
        if !facts.is_empty() { if let Some(r) = settle(t, p, a, &k, &facts, p) { return Some(r) } }
    }
    if parts(t, e).is_some_and(|f| f.0 == "Mathlib.Tactic.Ring.of_eq") { why(t, "ring-failed", p, e, &k) }
    t.l.dec.arith.failed.insert((xs[1], xs[2]));
    None
}

/// What a certificate of linarith rests on.
#[derive(Clone, PartialEq)]
enum Leaf { One(E), Times(Box<Leaf>, Box<Leaf>) }
fn comparison(t: &mut Tr, p: E) -> Option<E> { let p = t.view(p); match parts(t, p)? { ("LE.le" | "LT.lt", xs) if xs.len() == 4 => Some(xs[0]), ("Eq", xs) if xs.len() == 3 => Some(xs[0]), _ => None } }
fn leaves(t: &mut Tr, e: E, casts: bool, out: &mut Vec<Leaf>) {
    deep();
    let e = t.cx.head_beta(e);
    if let Some((f, xs)) = parts(t, e) {
        let (n, f) = (xs.len(), f.strip_prefix("Mathlib.Tactic.Linarith.").unwrap_or(f));
        let ours = parts(t, e).unwrap().0.len() > f.len();
        match f {
            "eq_of_eq_of_eq" | "le_of_eq_of_le" | "lt_of_eq_of_lt" | "le_of_le_of_eq" | "lt_of_lt_of_eq" | "add_nonpos" | "add_lt_of_le_of_neg" | "add_lt_of_neg_of_le" | "add_neg" if ours => {
                leaves(t, xs[n - 2], casts, out); return leaves(t, xs[n - 1], casts, out)
            }
            "mul_neg" | "mul_nonpos" | "mul_eq" if ours => return leaves(t, xs[n - 2], casts, out),
            "sub_nonpos_of_le" | "sub_neg_of_lt" if ours => {
                // a fact that says so only once it is unfolded is stated
                let (q, App(g, x)) = (t.cx.quiet(|c| c.infer(xs[n - 1])), t.cx.n(e)) else { unreachable!() };
                let q = t.cx.head_beta(q);
                if comparison(t, q).is_none() { let ty = t.cx.quiet(|c| c.infer(g)); if let Pi(d, _) = t.cx.n(ty) { let z = t.cx.lzero(); let y = Leaf::One(t.cx.call("id", &[z], &[d, x])); if !out.contains(&y) { out.push(y) } return } }
                return leaves(t, xs[n - 1], casts, out)
            }
            "zero_lt_one" if ours => return,
            "sub_eq_zero_of_eq" | "neg_neg_of_pos" | "neg_nonpos_of_nonneg" | "le_of_lt" | "LT.lt.le" | "Eq.symm" | "id" | "Eq.le" | "Eq.ge" | "le_of_eq" | "ge_of_eq" => return leaves(t, xs[n - 1], casts, out),
            "Iff.mpr" if n == 4 && t.cx.is(xs[2], "neg_eq_zero") => return leaves(t, xs[3], casts, out),
            "Eq.mp" | "Eq.mpr" if n == 4 && casts => { let (a, b) = (comparison(t, xs[0]), comparison(t, xs[1])); if a.is_some() && a == b { return leaves(t, xs[3], casts, out) } }
            "mul_pos_of_neg_of_neg" | "mul_nonneg_of_nonpos_of_nonpos" | "zero_mul_eq" | "mul_zero_eq" => {
                let (mut a, mut b) = (vec![], vec![]);
                leaves(t, xs[n - 2], casts, &mut a); leaves(t, xs[n - 1], casts, &mut b);
                if a.len() == 1 && b.len() == 1 { let l = Leaf::Times(Box::new(a.remove(0)), Box::new(b.remove(0))); if !out.contains(&l) { out.push(l) } return }
            }
            _ => {}
        }
    }
    if !out.contains(&Leaf::One(e)) { out.push(Leaf::One(e)) }
}
/// The certificate under lt_irrefl.
fn certificate(t: &mut Tr, e: E) -> Option<E> {
    let e = t.cx.head_beta(e);
    match parts(t, e)? {
        ("Mathlib.Tactic.Linarith.lt_irrefl", xs) if xs.len() == 4 => match parts(t, xs[3])? { ("Eq.mp", ys) if ys.len() == 4 => Some(ys[3]), _ => None },
        ("id" | "False.elim", xs) if xs.len() == 2 => certificate(t, xs[1]),
        _ => None,
    }
}
fn joined(t: &mut Tr, l: &Leaf) -> (E, E) {
    match l {
        Leaf::One(e) => (*e, { let p = t.cx.quiet(|c| c.infer(*e)); t.cx.head_beta(p) }),
        Leaf::Times(a, b) => { let ((x, p), (y, q)) = (joined(t, a), joined(t, b)); (con(t, "TrBase.times", &[p, q, x, y]), con(t, "TrBase.Times", &[p, q])) }
    }
}
fn names_local(t: &Tr, l: &Leaf, x: E) -> bool {
    match l {
        Leaf::Times(a, b) => names_local(t, a, x) || names_local(t, b, x),
        Leaf::One(e) => { let (mut todo, mut seen) = (vec![*e], Set::default());
            while let Some(e) = todo.pop() { if e == x { return true } if t.cx.level(e) >= t.cx.level(x) && seen.insert(e) { t.cx.n(e).map(|y, _| { todo.push(y); y }); } }
            false }
    }
}
/// The goal g from the facts ls, over the type a.
fn linear(t: &mut Tr, site: E, a: E, ls: &[Leaf], g: E, within: &[E]) -> Option<(A, Sh, E)> {
    let k = known(t, a, within);
    let (order, strict) = (k.order?, k.strict?);
    let (name, inst) = match (k.field, k.ring) { (Some(f), _) => ("linarith", f), (_, Some(r)) => ("linarith_ring", r), _ => return None };
    let attempt = |t: &mut Tr, ls: &[Leaf], weak: bool, test: bool| -> Option<(A, Sh, E)> {
        let hs: Vec<(E, E)> = ls.iter().map(|l| joined(t, l)).collect();
        let all = hs.iter().rev().copied().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
        let mut rd = reader(a, weak, true, k.field.is_some());
        let h = all.map_or_else(|| con(t, "True", &[]), |x| x.1);
        let (l, r) = (rd.fact(t, h)?, rd.fact(t, g)?);
        let head = match all { Some((x, _)) => t.cx.call(name, &[k.u], &[a, inst, order, strict, h, g, x]),
            None => t.cx.call(if k.field.is_some() { "by_numbers" } else { "by_numbers_ring" }, &[k.u], &[a, inst, order, strict, g]) };
        call(t, head, &rd, k.u, (l, r), (h, g), test)
    };
    for weak in [true, false] {
        let Some(key) = t.site(site, if weak { "linarith" } else { "linarith-sealed" }) else { continue };
        let mut ls = ls.to_vec();
        if attempt(t, &ls, weak, true).is_none() {
            let n = if ls.len() <= 12 { ls.len() } else { 0 };
            let mut sets: Vec<u32> = (0..1u32 << n).filter(|s| s.count_ones() <= 3 || s.count_ones() as usize == n - 1).collect();
            sets.sort_by_key(|s| s.count_ones());
            let some = |s: u32| ls.iter().enumerate().filter(|x| s >> x.0 & 1 == 1).map(|x| x.1.clone()).collect::<Vec<_>>();
            let Some(s) = sets.into_iter().find(|&s| n > 0 && attempt(t, &some(s), weak, true).is_some()) else { continue };
            ls = some(s);
        }
        let (x, s, p) = attempt(t, &ls, weak, false)?;
        log(t, if weak { "linarith" } else { "linarith-sealed" });
        return Some((t.mark(key, x), s, p))
    }
    None
}
fn linarith(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if fam(t, e) & LIN == 0 || !may(t, 1) { return None }
    let (f, xs) = parts(t, e)?;
    let sides: &[E] = match (f, xs.len()) {
        ("le_of_not_gt" | "lt_of_not_ge", 5) => &xs[4..], ("Mathlib.Tactic.Linarith.eq_of_not_lt_of_not_gt", 6) => &xs[4..],
        ("Mathlib.Tactic.Linarith.lt_irrefl", 4) => &[], _ => return None };
    let a = xs[0];
    let g = if sides.is_empty() { con(t, "False", &[]) } else { let q = t.cx.quiet(|c| c.infer(e)); if comparison(t, p) == Some(a) { p } else { q } };
    for casts in [true, false] {
        let (mut ls, mut goals) = (vec![], vec![]);
        if sides.is_empty() { let c = certificate(t, e)?; leaves(t, c, casts, &mut ls) }
        for &side in sides {
            let side = match parts(t, side) { Some(("Not.intro" | "id", ys)) if ys.len() == 2 => ys[1], _ => side };
            let Lam(d, b) = t.cx.n(side) else { return None };
            let x = t.fresh(side, d, proof_tag(EL), &[e, p]);
            let b = t.cx.inst(b, &[x]);
            let c = certificate(t, b)?;
            let mut mine = vec![];
            leaves(t, c, casts, &mut mine);
            mine.retain(|l| *l != Leaf::One(x));
            goals.push(x);
            for l in mine { if !ls.contains(&l) { ls.push(l) } }
        }
        if casts && may(t, 3) {
            // facts on ℕ that were cast to ℤ
            let (mut facts, mut ok) = (vec![], true);
            for l in &ls { if let Leaf::One(x) = *l {
                if t.cx.is(x, "Mathlib.Tactic.Linarith.natCast_nonneg") { continue }
                let mut x = x;
                while let Some(y) = match parts(t, x) { Some(("Eq.mp" | "Iff.mpr" | "Iff.mp", ys)) if ys.len() == 4 => Some(ys[3]), Some(("lt_of_not_ge" | "le_of_not_gt", ys)) if ys.len() == 5 => Some(ys[4]), _ => None } { x = y }
                let q = t.cx.quiet(|c| c.infer(x));
                let q = t.cx.head_beta(q);
                let r = match parts(t, q) { Some(("Not", ys)) if ys.len() == 1 => ys[0], _ => q };
                if comparison(t, r).is_some_and(|a| t.cx.is(a, "Nat")) { if !goals.contains(&x) { facts.push((x, q)) } } else { ok = false; break }
            } else { ok = false; break } }
            if ok && (!facts.is_empty() || t.cx.is(a, "Nat")) && (t.cx.is(a, "Nat") || t.cx.is(g, "False")) {
                if let Some(key) = t.site(e, "omega") { let (r, s) = (tactic_call(t, "omega", g, &facts, &[], None, true), t.shape_of(g, Style::Native, false)); log(t, "omega-linarith"); return Some((t.mark(key, r), s, g)) }
            }
        }
        if ls.iter().any(|l| goals.iter().any(|&x| names_local(t, l, x))) { if casts { log(t, "linarith-goal-used") } return None }
        if let Some(r) = linear(t, e, a, &ls, g, &[g, e]) { return Some(r) }
        if !sides.is_empty() { let q = t.cx.quiet(|c| c.infer(e)); if q != g { if let Some(r) = linear(t, e, a, &ls, q, &[q, e]) { return Some(r) } } }
    }
    let s = t.cx.show(g, 5);
    log(t, &format!("linarith-failed\t{s}"));
    None
}
/// An order between numbers, or one that follows from no fact.
fn numbers(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    let q = t.view(p);
    if parts(t, e).is_some_and(|f| f.0.starts_with("Mathlib.Meta.NormNum.")) && may(t, 3) && weight(t, e) >= 3 {
        let r = match parts(t, q) { Some(("Not", ys)) if ys.len() == 1 => ys[0], _ => q };
        if comparison(t, r).is_some_and(|a| t.cx.is(a, "Nat") || t.cx.is(a, "Int")) && !mentions(t, &[r], |s| s == "HPow.hPow" || s.starts_with("Nat.") && s != "Nat.cast" || s.starts_with("Mathlib.")) {
            let key = t.site(q, "omega")?;
            let (x, s) = (tactic_call(t, "omega", p, &[], &[], None, true), t.shape_of(p, Style::Native, false));
            log(t, "omega-numbers");
            return Some((t.mark(key, x), s, p))
        }
    }
    let ("LE.le" | "LT.lt", xs) = parts(t, q)? else { return None };
    if xs.len() != 4 || fam(t, e) & (NUM | RING) == 0 || !may(t, 1) || weight(t, e) < 3 || t.l.dec.arith.failed.contains(&(q, q)) { return None }
    let r = linear(t, q, xs[0], &[], p, &[p, e]).or_else(|| numerals(t, e, q));
    if r.is_none() { t.l.dec.arith.failed.insert((q, q)); }
    r
}
thread_local! { static IN_DATA: std::cell::Cell<u32> = const { std::cell::Cell::new(0) } }
/// A proof inside data is compared with others, and a solver's is dear to compute: it keeps its lemma.
pub struct InData;
impl InData { #[inline] pub fn enter() -> InData { IN_DATA.set(IN_DATA.get() + 1); InData } }
impl Drop for InData { #[inline] fn drop(&mut self) { IN_DATA.set(IN_DATA.get() - 1) } }
fn any(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    deep();
    if let Some(r) = compared(t, e, p) { return Some(r) }
    if IN_DATA.get() > t.l.dec.arith.base { return None }
    // each outermost try has the fuel anew, and a full stack ends it alone
    if std::mem::replace(&mut t.l.dec.arith.busy, true) { return rules(t, e, p) }
    (t.l.dec.arith.spent, t.l.dec.arith.strict, t.l.dec.arith.most) = (0, 0, None);
    t.l.dec.arith.denied.clear();
    t.l.dec.arith.classes.clear();
    let r = attempt(|| rules(t, e, p));
    t.l.dec.arith.busy = false;
    match r { Ok(r) => r, Err(f) if f.kind == "deep" || f.kind == "hard-data" && fam(t, e) & GRIND != 0 => crate::fail!("arith", "deep"), Err(f) => std::panic::resume_unwind(Box::new(f)) }
}
/// An order between two small numerals of ℕ that a solver has proved: a test that computes, which may stand in data.
fn compared(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if t.cx.level(p) > 0 || matches!(t.cx.n(e), Local(..) | Lam(..)) { return None }
    let q = t.view(p);
    let (f @ ("LE.le" | "LT.lt"), xs) = parts(t, q)? else { return None };
    if xs.len() != 4 || !t.cx.is(xs[0], "Nat") || fam(t, e) & (OMEGA | GRIND | NUM | LIN) == 0 || decl(level::item_const(t.l.item).0).module == decl(find("Nat.le_of_ble_eq_true")?).module { return None }
    let small = |t: &mut Tr, x: E| t.cx.openly(2000, |c| c.whnf(x)).is_some_and(|n| matches!(t.cx.n(n), Nat(i) if t.cx.nats[i as usize].small().is_some_and(|n| n < 300)) || t.cx.is(n, "Nat.zero"));
    if !small(t, xs[2]) || !small(t, xs[3]) { return None }
    let key = t.site(q, "compared")?;
    let a = if f == "LT.lt" { con(t, "Nat.succ", &[xs[2]]) } else { xs[2] };
    let (one, bool, yes) = ({ let z = t.cx.lzero(); t.cx.lsucc(z) }, con(t, "Bool", &[]), con(t, "Bool.true", &[]));
    let refl = t.cx.call("Eq.refl", &[one], &[bool, yes]);
    let x = con(t, "Nat.le_of_ble_eq_true", &[a, xs[3], refl]);
    let (x, s, p) = t.infer(x);
    Some((t.mark(key, x), s, p))
}
fn rules(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if find("by_ring").is_none() || matches!(t.cx.n(e), Local(..)) || parts(t, e).is_some_and(|f| f.0.starts_with("TrBase.")) { return None }
    ring(t, e, p).or_else(|| abel(t, e, p)).or_else(|| products(t, e, p)).or_else(|| combination(t, e, p)).or_else(|| linarith(t, e, p)).or_else(|| numbers(t, e, p)).or_else(|| field(t, e, p)).or_else(|| cancel(t, e)).or_else(|| auto(t, e, p)).or_else(|| normalized(t, e, p)).or_else(|| plain(t, e, p))
}
fn left(t: &mut Tr, e: E) {
    let Some(c) = t.cx.head_const(e) else { return };
    let f = if aux(c) { inner(c).0 & (OMEGA | GRIND | ABEL) } else { FAMILY[c as usize] };
    if f != 0 && t.l.dec.arith.left & f == 0 && matches!(decl(c).kind, Kind::Thm(_)) { t.l.dec.arith.left |= f; log(t, &format!("left\t{}", if aux(c) { format!("aux {f}") } else { show(c).into() })) }
}
pub fn check(t: &mut Tr, e: E, p: E, s: Sh) -> Option<A> { let Some((x, s1, p1)) = any(t, e, p) else { left(t, e); return None }; Some(t.coerce(x, s1, p1, s, p)) }
pub fn infer(t: &mut Tr, e: E) -> Option<(A, Sh, E)> {
    if !matches!(t.cx.n(e), App(..)) || weight(t, e) < 2 { return None }
    let p = t.cx.quiet(|c| c.infer(e));
    let p = t.cx.head_beta(p);
    let Some((x, s, p)) = any(t, e, p) else { left(t, e); return None };
    let u = t.form_ty(s, p);
    Some((t.l.o.mk(AN::Ann(u, x)), s, p))
}

/// The proofs of a ≠ 0 that field_simp's lemmas take.
fn units(t: &mut Tr, e: E, a: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || fam(t, e) & FIELD == 0 { continue }
        let App(..) = t.cx.n(e) else { t.cx.n(e).map(|x, _| { todo.push(x); x }); continue };
        let (h, xs) = t.cx.spine(e);
        let ours = matches!(t.cx.n(h), Const(c, _) if FAMILY[c as usize] == FIELD);
        for x in xs {
            if ours && t.cx.loose(x) == 0 && !r.contains(&x) && !t.cx.is(x, "one_ne_zero") && t.cx.is_proof(x) {
                let p = t.cx.quiet(|c| c.infer(x));
                if fam(t, p) & FIELD != 0 { todo.push(x); continue }
                let p = t.view(p);
                if let Some(("Not", ys)) = parts(t, p) { if matches!(parts(t, ys[0]), Some(("Eq", zs)) if zs[0] == a) { r.push(x) } }
            }
            todo.push(x)
        }
    }
    r
}
/// The equations by which ring_nf and field_simp have rewritten their atoms.
fn rewrites(t: &mut Tr, e: E, a: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], vec![e], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || fam(t, e) & (RING | FIELD) == 0 { continue }
        let x = match parts(t, e) {
            Some(("Mathlib.Tactic.Ring.Common.atom_pf'", xs)) if xs.len() > 4 => Some(xs[4]),
            Some(("Eq.trans", xs)) if xs.len() == 6 && t.cx.is(xs[5], "Mathlib.Tactic.FieldSimp.NF.atom_eq_eval") => Some(xs[4]),
            _ => None,
        };
        if let Some(x) = x.filter(|&x| t.cx.loose(x) == 0) {
            let q = t.cx.quiet(|c| c.infer(x));
            if matches!(parts(t, q), Some(("Eq", ys)) if ys[0] == a && ys[1] != ys[2]) && !r.contains(&x) { r.push(x) }
            continue
        }
        t.cx.n(e).map(|y, _| { todo.push(y); y });
    }
    r
}
fn settle(t: &mut Tr, site: E, a: E, k: &Known, facts: &[E], g: E) -> Option<(A, Sh, E)> {
    let f = k.field.or(k.ring)?;
    let attempt = |t: &mut Tr, facts: &[E], weak: bool, test: bool| -> Option<(A, Sh, E)> {
        let hs: Vec<(E, E)> = facts.iter().map(|&x| joined(t, &Leaf::One(x))).collect();
        let all = hs.iter().rev().copied().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
        let yes = con(t, "True", &[]);
        let (x, h) = all.unwrap_or_else(|| (con(t, "True.intro", &[]), yes));
        let mut rd = reader(a, weak, true, k.field.is_some());
        let (l, r) = (rd.claim(t, h)?, rd.claim(t, g)?);
        let head = match k.char0 { _ if k.field.is_none() => t.cx.call("ring_using", &[k.u], &[a, f, h, g, x]),
            Some(c) if h == yes => t.cx.call("field_norm", &[k.u], &[a, f, c, g]), Some(c) => t.cx.call("field_simp₀", &[k.u], &[a, f, c, h, g, x]),
            None => t.cx.call("field_simp'", &[k.u], &[a, f, h, g, x]) };
        call(t, head, &rd, k.u, (l, r), (h, g), test)
    };
    for weak in [true, false] {
        let Some(key) = t.site(site, if weak { "field" } else { "field-sealed" }) else { continue };
        if attempt(t, facts, weak, true).is_none() { continue }
        let mut fs = facts.to_vec();
        for i in (0..if fs.len() <= 14 { fs.len() } else { 0 }).rev() { let x = fs.remove(i); if attempt(t, &fs, weak, true).is_none() { fs.insert(i, x) } }
        let (x, s, p) = attempt(t, &fs, weak, false)?;
        log(t, if weak { "field" } else { "field-sealed" });
        return Some((t.mark(key, x), s, p))
    }
    // what Lean's field_simp did, antt's may do, though base/solve doesn't predict it
    if std::mem::take(&mut t.l.dec.arith.hope) { for weak in [true, false] {
        let Some(key) = t.site(site, if weak { "field-try" } else { "field-try-sealed" }) else { continue };
        t.l.dec.arith.trust = true;
        let r = attempt(t, facts, weak, false);
        t.l.dec.arith.trust = false;
        if let Some((x, s, p)) = r { log(t, "field-try"); return Some((t.mark(key, x), s, p)) }
    } }
    None
}
fn field(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if fam(t, e) & (FIELD | NUM) == 0 || !may(t, 2) || t.l.dec.arith.failed.contains(&(e, p)) { return None }
    let q = t.view(p);
    let (f, xs) = parts(t, q)?;
    let a = match (f, xs.len()) {
        ("Eq", 3) if matches!(t.cx.n(xs[0]), Sort(_)) => { if !t.cx.is(e, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") { return None } t.cx.spine(xs[1]).1[0] }
        ("Eq", 3) if fam(t, e) & FIELD != 0 => xs[0],
        ("Not", 1) if t.cx.is(xs[0], "Eq") && parts(t, e).is_some_and(|f| f.0.starts_with("Mathlib.Meta.")) => t.cx.spine(xs[0]).1[0],
        _ => return None,
    };
    if fam(t, p) & FIELD != 0 { return None }
    let k = known(t, a, &[p, e]);
    let mut facts = units(t, e, a);
    if let (None, Some(f)) = (k.field, k.semifield) { if let Some(r) = crossing(t, e, p, a, f, &k) { return Some(r) } }
    let mut r = settle(t, e, a, &k, &facts, p);
    let more = if r.is_none() { rewrites(t, e, a) } else { vec![] };
    if !more.is_empty() {
        r = settle(t, e, a, &k, &[&facts[..], &more].concat(), p);
        // nothing was canceled: a side was rewritten
        if let (None, &[x], true) = (&r, &more[..], matches!(t.cx.n(xs[0]), Sort(_))) {
            let ((h, us), vs, q) = (t.cx.spine(xs[1]), t.cx.spine(xs[2]).1, t.cx.quiet(|c| c.infer(x)));
            let ws = t.cx.spine(q).1;
            if let Some(i) = (1..3).find(|&i| us[i] == ws[1] && vs[i] == ws[2] && us[3 - i] == vs[3 - i]) {
                let z = t.cx.above(&[p]);
                let z = t.cx.local(z, a, DATA);
                let m = t.cx.apps(h, &if i == 1 { [a, z, us[2]] } else { [a, us[1], z] });
                let (m, u, one) = (t.cx.bind(Lam, &[z], m), t.cx.sort_of(a), t.cx.sort_of(xs[0]));
                let g = t.cx.call("congrArg", &[u, one], &[a, xs[0], ws[1], ws[2], m, x]);
                r = Some(t.infer(g))
            }
        }
    }
    if let (true, Some(("Eq.mpr" | "Eq.mp", ys))) = (r.is_none(), parts(t, e)) {
        let head = match parts(t, ys[2]) { Some(("id", zs)) if zs.len() == 2 => zs[1], _ => ys[2] };
        if ys.len() == 4 && t.cx.is(head, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") { facts = units(t, head, a); facts.extend(rewrites(t, head, a)); facts.push(ys[3]); r = settle(t, e, a, &k, &facts, p) }
    }
    if r.is_none() && k.field.is_some() && t.cx.is(e, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") {
        let facts = [units(t, e, a), rewrites(t, e, a)].concat();
        t.l.dec.arith.hope = true;
        r = settle(t, p, a, &k, &facts, p);
        t.l.dec.arith.hope = false
    }
    if r.is_none() { t.l.dec.arith.failed.insert((e, p)); if t.cx.is(e, "Mathlib.Tactic.FieldSimp.eq_eq_cancel_eq") { why(t, "field-failed", p, e, &k) } }
    r
}

const RULES: [(&str, &str, &str); 3] = [
    ("fin_arith", "", "fin_le_out fin_le_in fin_lt_out fin_lt_in fin_not_le_out fin_not_lt_out fin_eq_out fin_eq_in fin_ne_out fin_le_out' fin_lt_out' fin_not_le_out' fin_not_lt_out' fin_eq_out' fin_ne_out'"),
    ("nat_arith", "Nat-add_native Nat-mul_rule Nat-sub_native Nat-pow_native", "le_out le_in lt_out lt_in not_le_out not_lt_out mod_is pred_is min_is max_is dvd_out dvd_in not_dvd_out le_out' le_in' lt_out' lt_in' not_le_out' not_lt_out' eq_out' eq_in' ne_out' ne_in' not_le_in' not_lt_in' dvd_out' not_dvd_out'"),
    ("int_arith", "", "int_le_out int_le_in int_lt_out int_lt_in int_not_le_out int_not_lt_out int_eq_out int_eq_in int_ne_out add_is sub_is neg_is nat_mul_is mul_nat_is neg_mul_is mul_neg_is mul_is toNat_is natAbs_is int_min_is int_max_is emod_is ediv_is int_dvd_out int_dvd_in int_not_dvd_out int_le_out' int_le_in' int_lt_out' int_lt_in' int_not_le_out' int_not_lt_out' int_eq_out' int_eq_in' int_ne_out' int_dvd_out' int_not_dvd_out' up_ofNat down_ofNat up_negSucc down_negSucc"),
];
/// The slot of a ruleset.
pub fn ruleset(t: &mut Tr, item: level::ItemId) -> Option<Slot> {
    let c = level::item_const(item).0;
    let r = RULES.iter().find(|r| r.0 == show(c))?;
    let mut list: Vec<String> = r.1.split_whitespace().map(String::from).collect();
    if r.0 == "int_arith" { list.push(t.name(named("nat_arith"), "main")) }
    for x in r.2.split(' ') { if let Some(c) = find(&format!("Arith.{x}")) { list.push(t.name(c, "main")) } }
    let (name, result) = (t.name(item, "main"), t.l.o.univ("0"));
    Some(Slot { name, lean: show(c).into(), kind: "ruleset", levels: vec![], binders: vec![], result, body: Body::Hole, abbrev: false, instance: false, unfolding: list, mutual: 1 })
}
fn mentions(t: &Tr, es: &[E], f: impl Fn(&str) -> bool) -> bool {
    let (mut todo, mut seen) = (es.to_vec(), Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        match t.cx.n(e) { Const(c, _) => if f(show(c)) { return true }, n => { n.map(|x, _| { todo.push(x); x }); } }
    }
    false
}
/// The statement has more in it than omega takes apart.
fn branches(t: &mut Tr, s: Sh) -> bool {
    match t.shape(s) { Shape::Or(..) | Shape::Iff(..) | Shape::Ex(_) => true, Shape::And(a, b) => branches(t, a) || branches(t, b),
        Shape::Not(a) => matches!(t.shape(a), Shape::And(..) | Shape::Not(_)) || branches(t, a), Shape::Pi(d, c) => d.is_none_or(|d| branches(t, d)) || branches(t, c), _ => false }
}
/// The same for a goal, which omega enters.
fn forks(t: &mut Tr, s: Sh) -> bool {
    match t.shape(s) { Shape::Iff(a, b) => branches(t, a) || branches(t, b), Shape::And(a, b) => forks(t, a) || forks(t, b), Shape::Not(a) => branches(t, a),
        Shape::Pi(d, c) => d.is_some_and(|d| branches(t, d)) || forks(t, c), _ => branches(t, s) }
}
/// Some part of the goal speaks of numbers.
fn readable(t: &mut Tr, p: E) -> bool {
    let p = t.view(p);
    if let Pi(..) = t.cx.n(p) { return true }
    match parts(t, p) {
        Some(("And" | "Or" | "Iff" | "Not", xs)) => xs.iter().any(|&x| readable(t, x)),
        Some(("False" | "True" | "Exists", _)) => true,
        Some(("LE.le" | "LT.lt" | "Eq" | "Dvd.dvd", xs)) => ["Nat", "Int", "Fin"].iter().any(|n| t.cx.is(xs[0], n)),
        _ => false,
    }
}
fn orders_fin(t: &Tr, p: E) -> bool {
    let (mut todo, mut seen) = (vec![p], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if matches!(parts(t, e), Some(("LE.le" | "LT.lt" | "Eq" | "Ne" | "GE.ge" | "GT.gt", xs)) if !xs.is_empty() && t.cx.is(xs[0], "Fin")) { return true }
        if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    false
}
/// A disjunction as a sum.
fn summed(t: &mut Tr, y: A, s: Sh, q: E) -> Option<A> {
    let Shape::Or(a, b) = t.shape(s) else { return None };
    let xs = t.cx.spine(q).1;
    let mut ps = vec![(a, xs[0]), (b, xs[1])];
    if let Shape::Or(c, d) = t.shape(b) { let ys = t.cx.spine(xs[1]).1; ps.pop(); ps.extend([(c, ys[0]), (d, ys[1])]) }
    let l = ps.iter().map(|&(s, p)| t.form_lev(s, p)).collect::<Vec<_>>().join(", ");
    let mut args = vec![];
    for (i, &(s, p)) in ps.iter().enumerate() { args.push((["{A", "{B", "{C"][i], t.form_ty(s, p))) }
    for (i, &(s, p)) in ps.iter().enumerate() { args.push((["⦃a", "⦃b", "⦃c"][i], crate::dec_elim::mere(t, s, p)?)) }
    let f = t.at(if ps.len() == 2 { "sides" } else { "sides₃" }, &l, &args);
    Some(t.l.o.app(f, y))
}
const GLUE: &str = " Eq.trans Eq.symm Eq.mp Eq.mpr Eq.refl rfl congrArg congr congrFun congrFun' eq_true eq_false of_eq_true of_eq_false id eq_self funext propext implies_congr forall_congr eq_of_heq heq_of_eq HEq.trans HEq.symm HEq.refl HEq.rfl Iff.mp Iff.mpr Iff.intro And.intro And.left And.right Or.inl Or.inr Or.elim Exists.intro False.elim absurd Classical.byContradiction Classical.em Classical.choose_spec not_false True.intro eq_false' eq_false_of_decide eq_true_of_decide ite_congr dite_congr ite_cond_eq_true ite_cond_eq_false dite_cond_eq_true dite_cond_eq_false not_true_eq_false not_false_eq_true and_true true_and and_false false_and or_true true_or or_false false_or and_self or_self iff_self iff_true true_iff iff_false false_iff forall_const implies_true forall_true_iff imp_false Classical.not_not not_not not_and not_or not_exists not_forall Classical.not_forall Classical.not_imp exists_prop and_imp forall_eq exists_eq_left ne_eq eq_comm Bool.false_eq_true eq_iff_iff Iff.of_eq iff_of_eq congrArg₂ congr_arg congr_arg₂ have_congr' have_body_congr' noConfusion_of_Nat Subsingleton.elim lcProof Nat.not_le Nat.not_lt Int.not_le Int.not_lt ge_iff_le gt_iff_lt Decidable.byContradiction Decidable.em exists_and_left exists_and_right ";
/// A law of logic, or of linear arithmetic on ℕ and ℤ: the tactics know it.
fn idle_law(c: Name) -> bool {
    let m = &env().modules[decl(c).module as usize].name;
    const LINEAR: &str = " Nat Int Eq Ne Not Iff And Or True False LE.le LT.lt GE.ge GT.gt HAdd.hAdd HSub.hSub Neg.neg OfNat.ofNat Nat.cast Nat.succ Nat.pred Nat.zero Min.min Max.max Int.toNat Int.natAbs Int.ofNat Int.negSucc Nat.add Nat.sub Nat.le Nat.lt ";
    ["Init.SimpLemmas", "Init.PropLemmas", "Init.ByCases", "Init.Classical", "Init.Grind", "Init.Omega", "Mathlib.Tactic.Push", "Mathlib.Tactic.Simp"].iter().any(|p| m.starts_with(p))
        || show(c).starts_with("Int.Nonneg.") || m == "Init.Core" && decl(c).levels.is_empty() || ["Eq.substr", "Eq.subst", "forall_exists_index", "of_decide_eq_true", "le_of_le_of_eq", "le_of_eq_of_le", "lt_of_lt_of_eq", "lt_of_eq_of_lt"].contains(&show(c))
        || m.starts_with("Init.") && decl(c).levels.is_empty() && env().constants(decl(c).ty).iter().all(|&k| decl(k).instance || LINEAR.contains(&format!(" {} ", show(k))))
}
/// h at xs. A premise that the proof finds for itself is a known fact, or stays a premise.
fn instance(t: &mut Tr, h: E, xs: &[E], known: &[(E, E)]) -> Option<E> {
    let (mut e, mut open, mut last) = (h, vec![], None);
    for &x in xs {
        if t.cx.loose(x) == 0 && fam(t, x) == 0 { e = t.cx.app(e, x); last = None; continue }
        let ty = t.cx.quiet(|c| c.infer(e));
        let Pi(a, b) = t.cx.n(ty) else { return None };
        if let Some(&k) = known.iter().chain(&t.l.dec.arith.classes).find(|k| k.1 == a) { e = t.cx.app(e, k.0); last = None; continue }
        if t.cx.loose(b) > 0 || !t.cx.is_prop(a) { return None }
        let y = t.fresh(ty, a, DATA, &[&[e][..], &open].concat());
        last = last.or(Some((e, open.len())));
        open.push(y);
        e = t.cx.app(e, y)
    }
    if let Const(c, _) = t.cx.n(h) { if env().binders(decl(c).ty).iter().skip(xs.len()).any(|b| b.1 != Bi::Explicit) { return None } }
    if let Some((f, n)) = last { if !matches!(t.cx.n(h), Const(c, _) if env().binders(decl(c).ty).iter().skip(t.cx.spine(f).1.len()).any(|b| b.1 != Bi::Explicit)) { e = f; open.truncate(n) } }
    Some(t.cx.bind(Lam, &open, e))
}
/// The lemmas that a proof by grind applies: whole where they name no variable of the proof.
fn lemmas(t: &mut Tr, e: E, witnesses: &[E], known: &[(E, E)]) -> Vec<Result<E, E>> {
    let (mut r, mut next, mut seen) = (vec![], vec![(e, 0u32)], Set::default());
    while let Some((e, taken)) = next.pop() {
        if !seen.insert(e) { continue }
        struct Todo<'a>(&'a mut Vec<(E, u32)>, u32);
        impl Todo<'_> { fn push(&mut self, e: E) { self.0.push((e, self.1)) } fn extend(&mut self, es: Vec<E>) { for e in es { self.push(e) } } }
        let mut todo = Todo(&mut next, taken);
        let (h, xs) = t.cx.spine(e);
        if let Const(c, _) = t.cx.n(h) {
            let s = show(c);
            if aux(c) { let o = opened(t, e); todo.push(o); continue }
            let last = s.rsplit('.').next().unwrap();
            // a structure that the proof takes apart has its fields
            if let Some((i, ind)) = s.strip_suffix(".casesOn").and_then(find).and_then(|i| if let Kind::Ind(d) = &decl(i).kind { Some((i, d)) } else { None }).filter(|x| x.1.structure_like()) {
                if let (Some(&x), Some(&m), Kind::Ctor { fields, .. }) = (xs.get(ind.params + 1), xs.get(ind.params + 2), &decl(ind.ctors[0]).kind) { if t.cx.loose(x) == 0 && !t.cx.is_proof(x) {
                    let (mut b, mut ys) = (m, vec![]);
                    while let (Lam(_, r), true) = (t.cx.n(b), ys.len() < *fields) { ys.push(t.cx.mk(Proj(i, ys.len() as u32, x))); b = r }
                    let b = t.cx.inst(b, &ys);
                    todo.push(b);
                    continue
                } }
            }
            if last.starts_with("_simp_") { if let Kind::Thm(v) = decl(c).kind { let ls = if let Const(_, ls) = t.cx.n(h) { t.cx.ls(ls) } else { vec![] }; let v = t.cx.import(v, &decl(c).levels, &ls); let o = t.cx.beta(v, &xs); todo.push(o); continue } }
            if matches!(decl(c).kind, Kind::Thm(_)) && FAMILY[c as usize] == 0 && !decl(c).instance && !GLUE.contains(&format!(" {s} ")) && !s.starts_with("Lean.") && !last.starts_with("congr_simp") && !last.starts_with("hcongr") && !idle_law(c) {
                let x = instance(t, h, &xs, known).ok_or(h);
                if !r.contains(&x) { r.push(x) }
                if x == Ok(e) { continue }
            }
            todo.extend(xs)
        } else if matches!(t.cx.n(h), Local(_, _, tag) if tag > 1) && !xs.is_empty() {
            if let Some(x) = instance(t, h, &xs, known) { if !r.contains(&Ok(x)) { r.push(Ok(x)) } }
            todo.extend(xs)
        } else if let Some((b, k)) = if let Lam(d, b) = t.cx.n(e) { (0..witnesses.len()).find(|&k| taken >> k & 1 == 0 && t.cx.local_type(witnesses[k]) == d).map(|k| (b, k)) } else { None } {
            let b = t.cx.inst(b, &[witnesses[k]]); todo.1 |= 1 << k; todo.push(b)
        } else if xs.is_empty() { if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); } } else { todo.push(h); todo.extend(xs) }
    }
    r
}
/// What omega or grind has proved, by antt's tactics of these names.
fn auto(t: &mut Tr, e: E, p: E) -> Option<(A, Sh, E)> {
    if fam(t, e) & (OMEGA | GRIND) == 0 { return None }
    let (f, xs) = parts(t, e)?;
    let (mut body, mut bound) = (e, None);
    match (f, xs.len()) {
        ("Decidable.byContradiction", 3) | ("Classical.byContradiction", 2) => {
            let side = *xs.last().unwrap();
            let Lam(d, b) = t.cx.n(side) else { return None };
            let x = t.fresh(side, d, proof_tag(EL), &[e, p]);
            (body, bound) = (t.cx.inst(b, &[x]), Some(x))
        }
        _ => {}
    }
    let (h, mut args) = t.cx.spine(body);
    let Const(mut c, _) = t.cx.n(h) else { return None };
    // the tactic's own theorem, met from inside: once, at its outermost term
    let own = level::item_const(t.l.item).0;
    let of_data = |c: Name| { let s = show(c).rsplit_once('.').map_or("", |x| x.0); find(s).or_else(|| find(s.split_once(".0.")?.1)).is_some_and(|d| !matches!(decl(d).kind, Kind::Thm(_))) };
    let within = !aux(c) && aux(own) && !std::mem::replace(&mut t.l.dec.arith.entered, true);
    // a theorem's own call is tried where it stands: here only what can be foreseen
    if within && !of_data(own) { t.l.dec.arith.strict = 1 }
    if within {
        (c, body, bound, args) = (own, e, None, vec![]);
        let (mut todo, mut seen) = (vec![e], Set::default());
        while let Some(x) = todo.pop() {
            if t.cx.level(x) == 0 || !seen.insert(x) { continue }
            match t.cx.n(x) { Local(_, _, tag) => if tag > 1 { args.push(x) }, n => { n.map(|y, _| { todo.push(y); y }); } }
        }
        args.sort();
    } else if !aux(c) {
        // omega's term as it stands, with no theorem of its own
        let Some(h) = bound.filter(|_| f == "Decidable.byContradiction" && fam(t, body) & (OMEGA | GRIND) == OMEGA && mentions(t, &[body], |s| s == "Lean.Omega.Constraint.not_sat'_of_isImpossible")) else { return None };
        let (mut facts, mut todo, mut seen) = (vec![], vec![body], Set::default());
        while let Some(x) = todo.pop() {
            if t.cx.level(x) == 0 || !seen.insert(x) { continue }
            match t.cx.n(x) { Local(_, ty, tag) => if tag > 1 && x != h && t.cx.is_prop(ty) { let q = t.cx.head_beta(ty); facts.push((x, q)) }, n => { n.map(|y, _| { todo.push(y); y }); } }
        }
        facts.sort();
        facts.retain(|f| readable(t, f.1));
        let g = if readable(t, p) { p } else { xs[0] };
        return if may(t, 3) && (may(t, 6) || !mentions(t, &[g], |s| s == "Int")) { counted(t, e, &facts, g, None, 99) } else { None }
    }
    let said = t.cx.quiet(|c| c.infer(e));
    let said = t.cx.head_beta(said);
    let p = if !readable(t, p) && readable(t, said) { said } else { p };
    let (ty, by) = (t.cx.quiet(|c| c.infer(body)), inner(c).0);
    let omega = t.cx.is(ty, "False") && by & GRIND == 0;
    let proof = opened(t, body);
    let proof = if omega { proof } else { unnest(t, proof, &mut Map::default()) };
    if !omega {
        let mut b = proof;
        while let Lam(_, r) = t.cx.n(b) { b = r }
        if by & GRIND == 0 || !parts(t, b).is_some_and(|f| f.0 == "Classical.byContradiction" || f.0.starts_with("Lean.Grind.") || f.0 == "id" || f.0 == "Eq.mp") { return None }
    }
    let mut facts: Vec<(E, E)> = vec![];
    for &a in &args { if Some(a) != bound && t.cx.is_proof(a) { let q = t.cx.quiet(|c| c.infer(a)); let q = t.cx.head_beta(q); if t.cx.head_const(q).is_some_and(|c| decl(c).class) { t.l.dec.arith.classes.push((a, q)) } else { facts.push((a, q)) } } }
    let all: Vec<E> = facts.iter().map(|f| f.1).chain([p]).collect();
    let numbers = omega || by & OMEGA != 0 || counts(t, &all);
    if numbers && !may(t, 3) { return None }
    t.l.dec.arith.steps = 0;
    if !omega { for (x, q) in std::mem::take(&mut facts) { if t.cx.is(q, "And") && t.cx.spine(q).1.iter().any(|&y| matches!(t.cx.n(y), Pi(..))) { conjuncts(t, x, q, &mut facts) } else { facts.push((x, q)) } } }
    if !omega { return ground(t, e, proof, p, facts, bound, numbers, vec![]) }
    let s = t.shape_of(p, Style::Native, false);
    let shapes: Vec<Sh> = facts.iter().map(|f| t.shape_of(f.1, Style::Native, false)).collect();
    let numeric = readable(t, p);
    let ors = |t: &mut Tr, s: Sh| -> u32 { let (mut s, mut n) = (s, 1); while let Shape::Or(a, b) = t.shape(s) { if branches(t, a) { return 9 } s = b; n += 1 } if branches(t, s) { 9 } else { n } };
    let cases = if numeric { ors(t, s) } else { 1 };
    let simple = (cases == 1 || !forks(t, s)) && shapes.iter().all(|&s| ors(t, s) <= 3);
    if !simple || t.site(e, "omega").is_none() {
        let ls: Vec<Result<E, E>> = lemmas(t, proof, &[], &[]).into_iter().filter(|l| matches!(l, Ok(x) if parts(t, *x).is_some_and(|f| f.0.starts_with("Fin.")))).collect();
        if let Some(r) = by_cases(t, e, "omega", p, &facts, &ls, bound, true) { return Some(r) }
    }
    let (key, tactic) = match if simple { t.site(e, "omega") } else { None } { Some(k) => (k, "omega"), None => (t.site(e, "omega-grind")?, "grind") };
    let ls: Vec<Result<E, E>> = lemmas(t, proof, &[], &[]).into_iter().filter(|l| matches!(l, Ok(x) if parts(t, *x).is_some_and(|f| f.0.starts_with("Fin.")))).collect();
    let mut r = tactic_call(t, tactic, p, &facts, &ls, bound, true);
    if !numeric { let l = t.form_lev(s, p); r = t.l.o.call("absurd", &l, &[r]) }
    log(t, if tactic == "omega" { "omega" } else { "omega-grind" });
    Some((t.mark(key, r), s, p))
}
/// The facts and the goal's denial are taken apart into cases of atoms, and the tactic refutes each.
fn by_cases(t: &mut Tr, site: E, tactic: &str, p: E, facts: &[(E, E)], ls: &[Result<E, E>], bound: Option<E>, numbers: bool) -> Option<(A, Sh, E)> {
    let general = |t: &mut Tr, q: E| !t.l.dec.arith.opaque && matches!(t.cx.n(q), Pi(a, b) if t.cx.loose(b) > 0 || !t.cx.is_prop(a)) || t.cx.is(q, "Eq") && (!t.l.dec.arith.opaque || readable(t, q)) && matches!(formula(t, &mut vec![], q), Fm::Atom(_));
    let (open, ground): (Vec<(E, E)>, Vec<(E, E)>) = facts.iter().filter(|f| bound.is_none_or(|b| !names_local(t, &Leaf::One(f.0), b))).copied().collect::<Vec<_>>().into_iter().partition(|f| general(t, f.1));
    let mut atoms = vec![];
    if ground.iter().map(|f| f.1).chain([p]).fold(true, |a, q| matches!(formula(t, &mut atoms, q), Fm::Atom(_) | Fm::No) && a) && (tactic == "omega" || tactic == "grind" && t.site(site, "grind").is_some()) || atoms.len() > 24 { return None }
    let rule = match tactic { "omega" => "omega-cases", "grind" => "grind-cases", _ => "congruence" };
    let key = t.site(site, rule)?;
    let all = ground.iter().copied().rev().reduce(|(y, q), (x, p)| (con(t, "TrBase.both", &[p, q, x, y]), con(t, "And", &[p, q])));
    let whole = ground.iter().fold(p, |a, f| con(t, "And", &[f.1, a]));
    t.l.dec.arith.types = if tactic == "omega" { vec![] } else { atoms.iter().filter_map(|&a| match parts(t, a) { Some(("Eq", xs)) => Some(xs[0]), _ => None }).collect() };
    let r = tactic_call(t, if tactic == "omega" { "omega" } else { "grind!" }, whole, &open, ls, bound, numbers);
    let (g, atom) = (t.val(p), t.l.o.global("atomₛ", ""));
    let q = t.l.o.raw("creify $g", &[atom]);
    let f = match all { Some((x, h)) => { let (c, x) = (t.val(h), t.check(x, h, EL)); let f = t.at("by_cases_on", "", &[("{H", c), ("{G", g)]); t.l.o.app(f, x) } None => t.at("by_denial", "", &[("{G", g)]) };
    let r = t.l.o.apps(f, &[q, r]);
    log(t, rule);
    Some((t.mark(key, r), EL, p))
}
fn tactic_call(t: &mut Tr, tactic: &str, p: E, facts: &[(E, E)], ls: &[Result<E, E>], bound: Option<E>, numbers: bool) -> A {
    let (mut entries, none): (Vec<A>, _) = (vec![], t.cx.levels(&[]));
    let all: Vec<E> = facts.iter().map(|f| f.1).chain([p]).chain(ls.iter().flatten().copied()).collect();
    if numbers { let n = named(if may(t, 6) && mentions(t, &all, |s| s == "Int") { "int_arith" } else { "nat_arith" }); let u = level::resolve(&mut t.cx, n, none); entries.push(t.global(&u, "main")) }
    if numbers && all.iter().any(|&q| orders_fin(t, q)) { let u = level::resolve(&mut t.cx, named("fin_arith"), none); entries.push(t.global(&u, "main")) }
    if tactic.starts_with("grind") { entries.push(t.l.o.global(if tactic == "grind" { "connectives" } else { "atoms" }, "")) }
    for a in std::mem::take(&mut t.l.dec.arith.types) { let ys = [t.l.o.global("out_eq", ""), t.ty(a), t.code(a)]; let y = t.l.o.raw("i$g {A = $,} ⦃c = $⦄", &ys); if !entries.contains(&y) { entries.push(y) } }
    let tactic = tactic.trim_end_matches('!');
    for &l in ls { match l {
        Ok(x) => if bound.is_none_or(|b| !names_local(t, &Leaf::One(x), b)) { let x = t.infer(x).0; entries.push(x) },
        Err(h) => { let Const(c, ls) = t.cx.n(h) else { unreachable!() }; let u = t.use_sig(c, ls).0; let g = t.global(&u, "main"); if !entries.contains(&g) { entries.push(g) } }
    } }
    for &(x, q) in facts {
        let mut s = t.shape_of(q, Style::Native, false);
        // a listed denial would count as a rule
        if let (Shape::Not(_), "omega") = (t.shape(s), tactic) { let v = t.view(q); let r = t.cx.spine(v).1[0]; if !matches!(parts(t, r), Some(("Eq", ys)) if t.cx.is(ys[0], "Nat")) { s = EL } }
        let y = t.check(x, q, s);
        let y = if tactic == "omega" { summed(t, y, s, q).unwrap_or(y) } else { y };
        let y = if tactic == "omega" && nested(t, q) { let y = if t.l.o.inferable(y) { y } else { let u = t.form_ty(s, q); t.l.o.mk(AN::Ann(u, y)) }; let g = t.l.o.global("nat_ops", ""); t.l.o.raw("isimp $g at $", &[g, y]) } else { y };
        let y = if t.l.o.inferable(y) { y } else { let u = t.form_ty(s, q); t.l.o.mk(AN::Ann(u, y)) };
        if !entries.contains(&y) { entries.push(y) }
    }
    let holes: Vec<&str> = entries.iter().map(|&x| if matches!(t.l.o.n(x), AN::Global(..)) { "$g" } else { "$," }).collect();
    let text = if holes == ["$g"] { format!("c{tactic} only $g") } else { format!("c{tactic} only ({})", holes.join(", ")) };
    let r = t.l.o.raw(&text, &entries);
    if tactic == "omega" && nested(t, p) { let g = t.l.o.global("nat_ops", ""); t.l.o.raw("csimp $g $", &[g, r]) } else { r }
}
/// A product on ℕ with a sum or a product in a factor: omega multiplies out the native operations alone.
fn nested(t: &Tr, p: E) -> bool {
    let (mut todo, mut seen) = (vec![p], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        let Some((f, xs)) = parts(t, e) else { continue };
        if f == "HMul.hMul" && xs.len() == 6 && t.cx.is(xs[0], "Nat") && xs[4..].iter().all(|&x| numeral(t, x).is_none()) && xs[4..].iter().any(|&x| t.cx.is(x, "HMul.hMul") || t.cx.is(x, "HAdd.hAdd")) { return true }
        if ["HMul.hMul", "HAdd.hAdd", "HSub.hSub", "LE.le", "LT.lt", "Eq", "Not", "And", "Or", "Iff", "GE.ge", "GT.gt", "Ne"].contains(&f) { todo.extend(xs) }
    }
    false
}
/// Without grind's marks on proofs and decisions inside terms.
fn unnest(t: &mut Tr, e: E, seen: &mut Map<E, E>) -> E {
    if fam(t, e) & GRIND == 0 || matches!(t.cx.n(e), Local(..)) { return e }
    if let Some(&r) = seen.get(&e) { return r }
    deep();
    let r = match parts(t, e) {
        Some(("Lean.Grind.nestedProof" | "Lean.Grind.nestedDecidable", xs)) if xs.len() == 2 => unnest(t, xs[1], seen),
        _ => { let n = t.cx.n(e); let mut xs = vec![]; n.map(|x, _| { xs.push(x); x }); let ys: Vec<E> = xs.iter().map(|&x| unnest(t, x, seen)).collect(); let mut k = 0; let m = n.map(|_, _| { k += 1; ys[k - 1] }); t.cx.remk(e, m) }
    };
    seen.insert(e, r);
    r
}
fn replaced(t: &mut Tr, e: E, x: E, y: E, seen: &mut Map<E, E>) -> E {
    if e == x { return y }
    if t.cx.level(e) < t.cx.level(x) || matches!(t.cx.n(e), Local(..)) { return e }
    if let Some(&r) = seen.get(&e) { return r }
    deep();
    let n = t.cx.n(e); let mut xs = vec![]; n.map(|x, _| { xs.push(x); x });
    let ys: Vec<E> = xs.iter().map(|&z| replaced(t, z, x, y, seen)).collect();
    let mut k = 0; let m = n.map(|_, _| { k += 1; ys[k - 1] });
    let r = t.cx.remk(e, m);
    seen.insert(e, r);
    r
}
/// What the equations among the atoms say of the other atoms.
fn by_equations(t: &mut Tr, atoms: &[E]) -> Vec<E> {
    let mut r = vec![];
    for &q in atoms {
        let Some(("Eq", xs)) = parts(t, q) else { continue };
        let Const(_, ls) = t.cx.n(t.cx.head(q)) else { continue };
        let ls = t.cx.ls(ls);
        if alike(t, xs[1], xs[2], 1000) { let (x, z) = (t.cx.call("Eq.refl", &ls, &xs[..2]), t.cx.lzero()); r.push(if xs[1] == xs[2] { x } else { t.cx.call("id", &[z], &[q, x]) }); continue }
        let h = t.cx.head(q);
        let back = t.cx.apps(h, &[xs[0], xs[2], xs[1]]);
        if q < back && atoms.contains(&back) { r.push(t.cx.call("eq_comm", &ls, &xs)) }
        for &a in atoms { for (x, y, flip) in [(xs[1], xs[2], false), (xs[2], xs[1], true)] {
            let b = replaced(t, a, x, y, &mut Map::default());
            if a == q || a == back || b == a { continue }
            if !(atoms.contains(&b) || matches!(parts(t, b), Some(("Eq", zs)) if zs[1] == zs[2]) || atoms.iter().any(|&c| c != a && t.cx.head_const(c) == t.cx.head_const(b) && alike(t, c, b, 600))) { continue }
            let l = t.cx.above(&[a, q]);
            let z = t.cx.local(l, xs[0], 0);
            // the motive takes x to a and y to b; the other way round it is read off b
            let m = if flip { let (c, d) = (replaced(t, a, x, z, &mut Map::default()), ()); let _ = d; c } else { replaced(t, a, x, z, &mut Map::default()) };
            let m = t.cx.bind(Lam, &[z], m);
            if !sound(t, m) { continue }
            let e = t.cx.call("leibniz", &ls, &[xs[0], m, xs[1], xs[2]]);
            if !r.contains(&e) { r.push(e) }
        } }
    }
    r
}
/// An application of a lemma of extensionality that proves p, without its last argument.
fn extensional(t: &mut Tr, proof: E, p: E, witnesses: &[E]) -> Option<E> {
    let witnesses = witnesses.get(1..).unwrap_or(&[]);
    let (mut todo, mut seen) = (vec![proof], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if let Lam(d, b) = t.cx.n(e) { if let Some(&w) = witnesses.iter().find(|&&w| t.cx.local_type(w) == d) { let b = t.cx.inst(b, &[w]); todo.push(b); continue } }
        if let Some((f, xs)) = parts(t, e) {
            let last = f.rsplit('.').next().unwrap();
            if last == "ext" || last == "funext" || last == "ext'" {
                let h = t.cx.head(e);
                let Const(c, _) = t.cx.n(h) else { unreachable!() };
                let k = env().binders(decl(c).ty).iter().take_while(|b| b.1 != Bi::Explicit).count();
                if xs.len() >= k && xs[..k].iter().all(|&x| t.cx.loose(x) == 0) {
                    let g = t.cx.apps(h, &xs[..k]);
                    let ty = t.cx.quiet(|c| c.infer(g));
                    if let Pi(d, r) = t.cx.n(ty) { if t.cx.loose(r) == 0 && matches!(t.cx.n(d), Pi(..)) && t.cx.is(r, "Eq") && alike(t, r, p, 20_000) { return Some(g) } }
                }
            }
        }
        if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    None
}
/// p is a definition that the proof unfolds, and that quantifies.
fn unfolded(t: &mut Tr, proof: E, p: E) -> Option<E> {
    deep();
    let (h, xs) = t.cx.spine(p);
    let Const(c, ls) = t.cx.n(h) else { return None };
    if !matches!(decl(c).kind, Kind::Def(..)) || decl(c).proj.is_some() || ["Not", "Ne"].contains(&show(c)) { return None }
    let (a, b) = (format!("{}.eq_1", show(c)), format!("{}.eq_def", show(c)));
    if !marked(decl(c)) && show(c) != "Function.Injective" && !mentions(t, &[proof], |s| s == a || s == b) { return None }
    let v = t.cx.quiet(|x| x.const_value(c, ls))?;
    let q = t.cx.beta(v, &xs);
    if matches!(t.cx.n(q), Pi(_, r) if t.cx.loose(r) > 0) { Some(q) } else { unfolded(t, proof, q) }
}
/// To prove p, a variable is introduced.
fn binds(t: &mut Tr, proof: E, p: E, w: &[E]) -> bool {
    deep();
    match (t.cx.n(p), parts(t, p)) {
        (Pi(_, r), _) => t.cx.loose(r) > 0 || binds(t, proof, r, w),
        (_, Some(("And" | "Iff", xs))) => xs.iter().any(|&x| binds(t, proof, x, w)),
        (_, Some(("Eq", _))) => extensional(t, proof, p, w).is_some(),
        _ => unfolded(t, proof, p).is_some(),
    }
}
fn counts(t: &Tr, es: &[E]) -> bool {
    let (mut todo, mut seen) = (es.to_vec(), Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) { continue }
        if matches!(parts(t, e), Some(("LE.le" | "LT.lt" | "GE.ge" | "GT.gt" | "HAdd.hAdd" | "HSub.hSub" | "HMul.hMul", xs)) if !xs.is_empty() && ["Nat", "Int", "Fin"].iter().any(|n| t.cx.is(xs[0], n))) { return true }
        if !matches!(t.cx.n(e), Local(..)) { t.cx.n(e).map(|x, _| { todo.push(x); x }); }
    }
    false
}
/// The laws by which grind has sorted the arguments of an operation.
fn operations(t: &mut Tr, proof: E) -> Vec<E> {
    let (mut r, mut todo, mut seen) = (vec![], vec![proof], Set::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(e) || fam(t, e) & GRIND == 0 { continue }
        if let Some((f, xs)) = parts(t, e) { if f.starts_with("Lean.Grind.AC.") { for x in xs { if t.cx.loose(x) == 0 && fam(t, x) == 0 {
            let q = t.cx.quiet(|c| c.infer(x));
            let law = match parts(t, q) { Some(("Std.Associative", _)) => "Std.Associative.assoc", Some(("Std.Commutative", _)) => "Std.Commutative.comm", Some(("Std.IdempotentOp", _)) => "Std.IdempotentOp.idempotent", _ => continue };
            let (h, ys) = t.cx.spine(q);
            let Const(_, us) = t.cx.n(h) else { continue };
            let us = t.cx.ls(us);
            let y = t.cx.call(law, &us, &[ys[0], ys[1], x]);
            if !r.contains(&y) { r.push(y) }
        } } } }
        t.cx.n(e).map(|x, _| { todo.push(x); x });
    }
    r
}
/// The sides differ in one place, and there a solver proves them equal.
fn inside(t: &mut Tr, proof: E, p: E, facts: &[(E, E)]) -> Option<(A, Sh, E)> {
    let ("Eq", xs) = parts(t, p)? else { return None };
    let (mut a, mut b) = (xs[1], xs[2]);
    loop {
        let ((f, us), (g, vs)) = (t.cx.spine(a), t.cx.spine(b));
        let differ: Vec<usize> = (0..us.len().min(vs.len())).filter(|&i| us[i] != vs[i]).collect();
        if f != g || us.len() != vs.len() || differ.len() != 1 { return None }
        (a, b) = (us[differ[0]], vs[differ[0]]);
        let ty = t.cx.quiet(|c| c.infer(a));
        let u = t.cx.sort_of(ty);
        if t.cx.is_zero(u) { return None }
        let q = t.cx.call("Eq", &[u], &[ty, a, b]);
        let with = |t: &mut Tr| { let (k, mut rd) = (known(t, ty, &[q, proof]), reader(ty, false, true, true)); let fs: Vec<E> = facts.iter().filter(|f| rd.claim(t, f.1).is_some()).map(|f| f.0).collect(); if fs.is_empty() || fs.len() > 8 || !may(t, 2) { None } else { settle(t, q, ty, &k, &fs, q) } };
        let Some((x, s1, q1)) = ring(t, proof, q).or_else(|| abel(t, proof, q)).or_else(|| with(t)) else { continue };
        let path = t.sh(Shape::Path);
        let x = t.coerce(x, s1, q1, path, q);
        let l = t.cx.above(&[p]);
        let z = t.cx.local(l, ty, DATA);
        let m = replaced(t, xs[1], a, z, &mut Map::default());
        let m = t.cx.bind(Lam, &[z], m);
        if t.cx.beta(m, &[b]) != xs[2] || !sound(t, m) { return None }
        let v = t.cx.sort_of(xs[0]);
        let g = t.cx.call("congrArg", &[u, v], &[ty, xs[0], a, b, m]);
        let (f, sh, _) = t.infer(g);
        let Shape::Pi(_, c) = t.shape(sh) else { return None };
        return Some((t.l.o.app(f, x), c, p))
    }
}
/// A statement of existence, at terms that are at hand.
fn witnessed(t: &mut Tr, site: E, facts: &[(E, E)], within: &[E], p: E, left: &mut u32, bare: &[E]) -> Option<(A, Sh, E)> {
    *left = left.checked_sub(1)?;
    let part = |t: &mut Tr, g: E, x: (A, Sh, E)| { let (f, sh, ty) = t.infer(g); let (Shape::Pi(Some(d), c), Pi(dom, r)) = (t.shape(sh), t.cx.n(ty)) else { return None }; let x = t.coerce(x.0, x.1, x.2, d, dom); Some((t.l.o.app(f, x), c, r)) };
    match parts(t, p) {
        Some(("Exists", xs)) => {
            let Const(_, us) = t.cx.n(t.cx.head(p)) else { unreachable!() };
            let us = t.cx.ls(us);
            for w in terms_of(t, within, xs[0]) {
                let q = t.cx.beta(xs[1], &[w]);
                if let Some(x) = witnessed(t, site, facts, within, q, left, bare) { let g = t.cx.call("Exists.intro", &us, &[xs[0], xs[1], w]); return part(t, g, x) }
            }
            None
        }
        Some(("And", xs)) if mentions(t, &xs, |s| s == "Exists") => {
            let (x, y) = (witnessed(t, site, facts, within, xs[0], left, bare)?, witnessed(t, site, facts, within, xs[1], left, bare)?);
            let s = t.shape_of(p, Style::Native, false);
            let Shape::And(a, b) = t.shape(s) else { return None };
            let r = [t.coerce(x.0, x.1, x.2, a, xs[0]), t.coerce(y.0, y.1, y.2, b, xs[1])];
            Some((t.l.o.tuple(&r), s, p))
        }
        _ => {
            if let Some(f) = facts.iter().find(|f| f.1 == p) { let s = t.shape_of(p, Style::Native, false); return Some((t.check(f.0, p, s), s, p)) }
            let mut full = facts.to_vec();
            if !bare.is_empty() { saturate(t, &mut full, bare, p, &[]); }
            let facts = &full[..];
            tautology(t, p, facts, p, true).or_else(|| { let fs = congruent(t, facts, p)?; by_cases(t, p, "few", p, &fs, &[], None, false) })
        }
    }
}
/// x says that f is injective: that, at the arguments which f has in the statements.
fn injections(t: &mut Tr, x: E, f: E, es: &[E]) -> Vec<E> {
    let (mut at, mut todo, mut seen) = (vec![], es.to_vec(), Set::default());
