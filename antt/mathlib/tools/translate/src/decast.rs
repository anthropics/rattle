


                        cx.new_minor(cs, &[fields, ws].concat(), &at, b, level)
                        let at: Vec<E> = at.iter().map(|&a| cx.subst(a, &[f], &[v])).collect();
                        let b = cx.subst(b, &[f], &[v]);
                        let h = self.decast_term(h, st);
                        let xs: Vec<E> = xs.iter().map(|&x| self.decast_term(x, st)).collect();
                        self.apps(h, &xs)
                    *p = c.beta(v, &zs)
                    for &g in fields { let t = self.local_type(g); if self.mentions(t, &[f]) { return None } }
                    if !fields.contains(&f) { return None }
                    if let Some(r) = self.drop_idle(h, &xs).or_else(|| self.direct_cases(h, &xs, st)) { self.decast_term(r, st) } else {
                    if zs.len() == 6 { r = c.call("Quot.rec", &ls, &zs) }
                    let (a, level) = (self.decast_term(a, st), self.next_level(st));
                    let (Const(_, ls), rec) = (c.n(h), named("Quot.rec")) else { unreachable!() };
                    let (h, mut zs) = c.spine(ys[4]);
                    let (h, xs) = self.spine(e);
                    let (h, zs) = c.spine(*p);
                    let b = self.abstr(b, &[x]);
                    let b = self.decast_term(b, st);
                    let b = self.kinst(b, &[x]);
                    let Const(k, ls) = c.n(h) else { unreachable!() };
                    let f = self.whnf(at[j]);
                    let ls: Vec<L> = decl(rec).levels.iter().map(|u| c.lss[ls as usize][decl(coherent).levels.iter().position(|v| v == u).unwrap()]).collect();
                    let m = self.bind(Lam, &[f], m);
                    let m = self.kbeta(cs.motive, at);
                    let v = c.const_value(k, ls).unwrap();
                    let v = if let Let(_, v, _) = self.n(e) { self.decast_term(v, st) } else { 0 };
                    let x = if let Let(..) = self.n(e) { self.let_local(level, a, v, 0) } else { self.local(level, a, 0) };
                    return self.cases_on((*ty, *ls, ps), m, f, level, |cx, _, ws, v, level| {
                    self.remk(e, match self.n(e) { Lam(..) => Lam(a, b), Pi(..) => Pi(a, b), _ => Let(a, v, b) })
                    st.ctx.pop();
                    st.ctx.push(x);
                    zs.push(xs[4]);
                    }
                    });
                // Lean may have moved the proof into a theorem of its own.
                _ => e,
                _ => {}
                App(..) => {
                break;
                e = self.unfold(e, h)
                e = self.whc(e, false);
                Err(f) if f.kind == "steps" => std::panic::resume_unwind(Box::new(f)),
                if !(ci(d).kind == CK::Def && (is_no_confusion(d) || decl(d).aux_rec || casts().contains_key(&d))) { return Some(e) }
                if attempt(|| self.check_against(p, v)).is_err() { r = w; CHANGED.lock().unwrap().push((c, "statement")) }
                if ci(d).kind == CK::Rec { return None }
                if l == l2 && ys.len() == 6 && c.is(l, "Quot.lift") && ys[5] == xs[4] && c.head_const(ys[4]) == Some(coherent) {
                if let Some(&r) = st.has_cast.get(&e) { return r }
                if let Some(p) = ys.get_mut(4).filter(|p| c.head_const(**p).is_some_and(|k| k != coherent && matches!(decl(k).kind, Kind::Thm(_)))) {
                Lam(a, b) | Pi(a, b) | Let(a, _, b) => {
                let (l, l2) = (*c.spine(xs[1]).1.last().unwrap(), *c.spine(xs[3]).1.last().unwrap());
                let Const(d, _) = self.n(h) else { return Some(e) };
                let h = self.head(e);
                let l = self.ls(ls);
                let mut r = false;
                let mut ys = c.spine(l).1;
                let p = self.import(*p, &decl(c).levels, &l);
                None => {
                Ok(true) => { r = w; CHANGED.lock().unwrap().push((c, if st.did_cases { "body: case analysis" } else { "body: idle cast" })); break }
                Proj(s, i, x) => { let x = self.decast_term(x, st); self.mk(Proj(s, i, x)) }
                r
                self.n(e).map(|x, _| { r = r || self.has_cast(x, st); x });
                Some((d, _, _, ws)) if d == *c => { from.extend(zs); to.extend(ws) }
                Some(_) => return Some(self.call("PUnit.unit", &[cs.level], &[])),
                st.has_cast.insert(e, r);
                }
                }
                }
                }
                }
            // A statement changes only if the proof fails the check against it, as it does where the statement repeats a changed body.
            // The new body may fail the check, because the proofs inside it may speak of the old one.
            _ => false,
            App(..) | Lam(..) | Pi(..) | Let(..) | Proj(..) => {
            b = r
            Const(c, _) => casts().contains_key(&c) || is_no_confusion(c),
            e = self.kinst(r, &[refl])
            for _ in ps { let Pi(_, r) = self.n(t) else { return None }; t = r }
            forms.push(Index::Ctor(c, j, ls, ps, zs))
            if !(self.is(t, "Eq") && a.len() == 3 || self.is(t, "HEq") && a.len() == 4) || !(0..n).any(|i| a[1] == args[i] && a[a.len() - 1] == own[i]) { return None }
            if let (None, Kind::Thm(p)) = (ty, &decl(c).kind) {
            if let LetLocal(_, _, v) = self.n(y) { let v = self.lets[v as usize].0; if self.mentions(v, &all) || self.mentions(t, &all) { return None } }
            if let Local(..) = self.n(a) { forms.push(Index::Var); vars.push(a); continue }
            if let Some(&r) = seen.get(&e) { return r }
            if self.mentions(a, vars) || !plain && j + 1 < n && self.level(a) >= base { return None }
            if self.mentions(t, &all) { dependent.push(y); all.push(y) }
            if vars.contains(&y) { continue }
            if w == v || ty.is_none() && !st.did_cases { break }
            if xs.len() == 6 && c.is(r, "Eq.rec") && c.is(xs[1], "PSigma.fst") && c.is(xs[3], "PSigma.snd") {
            let (_, a) = self.spine(t);
            let (_, at) = self.spine(at);
            let (_, xs) = c.spine(r);
            let (c, ls, ps, zs) = self.as_ctor(a)?;
            let (fields, at) = self.open_pis(a, base + 1, usize::MAX);
            let (mut from, mut to) = (with(from, &cs.args[j..]), with(to, &[x]));
            let (q, a) = self.spine(d);
            let (ws, _) = self.open_pis(t, level, usize::MAX);
            let a = self.kinst(a, &own);
            let a = self.kinst(a, &ys);
            let b = f(self, c, &ws, v, level + ws.len() as u32)?;
            let b = self.kbeta(minor, &fields);
            let b = self.new_minor(&cs, &fields, &at, b, base + 1 + fields.len() as u32)?;
            let Const(_, l) = self.n(q) else { return None };
            let ds = self.copies(&cs.used, &mut from, &mut to, level + 1);
            let g = self.bind(Pi, &ds, g);
            let g = self.replace(cs.goal, &from, &to);
            let h = self.mk(Const(c, ls));
            let Index::Ctor(c, ty, ls, ps, zs) = &cs.forms[j] else { from.push(cs.args[j]); to.push(at[j]); continue };
            let Kind::Ctor { ind: j, .. } = decl(c).kind else { return None };
            let Kind::Ind(Ind { indices: 0, .. }) = &decl(j).kind else { return None };
            let l = self.ls(l);
            let Lam(a, r) = self.n(b) else { return None };
            let mut e = self.apps(h, xs);
            let mut r = c.remk(e, n);
            let mut st = Walk { cases, ..Walk::default() };
            let mut t = self.const_type(c, ls);
            let n = c.n(e).map(|x, _| go(c, x, coherent, seen));
            let none = self.levels(&[]);
            let ok = attempt(|| { self.check_against(w, ty.unwrap()); let t = self.take(old.0); !self.is_hard(t) });
            let Pi(a, r) = self.n(t) else { return None };
            let Pi(d, r) = self.n(e) else { return None };
            let refl = self.call(if a.len() == 3 { "Eq.refl" } else { "HEq.refl" }, &l, &a[..2]);
            let t = self.kbeta(cs.family, vals);
            let t = self.kinst(t, ps);
            let t = self.local_type(d);
            let t = self.local_type(eqs[j]);
            let t = self.local_type(y);
            let t = self.replace(t, xs, ys);
            let unit = cx.call("PUnit", &[cs.level], &[]);
            let v = self.apps(h, ps);
            let v = self.apps(v, &ws);
            let w = self.decast_term(v, &mut st);
            let x = self.local(level, t, 0);
            let y = self.local(level + k as u32, t, 0);
            loop {
            match ok {
            match self.as_ctor(at[j]) {
            match self.n(e) {
            out.push(self.bind(Lam, &fields, b));
            out.push(self.bind(Lam, &ws, b))
            own.push(self.local(base + j as u32, a, 0));
            r
            refls.push(refl);
            return Some(match self.nats[i as usize].pred() { None => (known().zero, none, vec![], vec![]), Some(q) => (known().succ, none, vec![], vec![self.nat(q)]) });
            return Some(self.bind(Lam, &[x], g));
            seen.insert(e, r);
            self.k.mode = 0; self.k.eager = false;
            Some(over(cx, &[v], Lam, unit))
            t = r
            vars.extend(&zs);
            xs.push(d); ys.push(y);
            y
            ys.push(minor);
            }
            }
            }
            }
            }
            }
            }
        (k.eager, k.mode, k.minimize) = (old.1, old.2, old.3);
        (xs.len() == params + fields).then(|| (c, ls, xs[..params].to_vec(), xs[params..].iter().map(|&z| { let w = self.whnf(z); if let Local(..) = self.n(w) { w } else { z } }).collect()))
        (xs.len() >= n && self.bounded(100_000, |c| c.in_mode(SOFT, |c| c.deq(xs[a], xs[b]))) == Some(true)).then(|| self.kbeta(xs[x], &xs[n..]))
        // The locals whose types depend on the variables that are taken apart, and then those of them that are used.
        // The types of the minor premises are read with a local for the motive, so that they show its arguments.
        cs.motive = motive;
        ds.iter().enumerate().map(|(k, &d)| {
        fn go(c: &mut Cx, e: E, coherent: Name, seen: &mut Map<E, E>) -> E {
        for &a in args {
        for &c in &ind(j).ctors {
        for &minor in minors {
        for &x in args { let Pi(_, r) = self.n(t) else { return None }; t = r; ys.push(x) }
        for &x in vars { let t = self.local_type(x); if self.mentions(t, &dependent) { return None } }
        for &y in dependent.iter().rev() { if users.clone().iter().any(|&u| self.mentions(u, &[y])) { used.insert(0, y); users.push(self.local_type(y)) } }
        for _ in 0..n {
        for _ in 0..p { let Pi(_, r) = self.n(t) else { return None }; t = r }
        for cases in [true, false] {
        for j in 0..n {
        for j in 0..n {
        for j in 0..n {
        for y in st.ctx.clone() {
        if !env().names_any(raw, |k| casts().contains_key(&k)) || casts().contains_key(&c) || is_no_confusion(c) || KEEP.iter().any(|k| show(c).ends_with(k)) { return v }
        if !env().names_any(raw, |k| k == indep) || show(c).starts_with("Quot.") { return e }
        if !matches!(forms[n - 1], Index::Var) || !(0..vars.len()).all(|j| matches!(self.n(vars[j]), Local(..)) && !vars[..j].contains(&vars[j])) { return None }
        if !self.has_cast(e, st) { return e }
        if !st.cases || !decl(c).aux_rec { return None }
        if eqs.len() != n || self.level(goal) >= base { return None }
        if is_no_confusion(c) {
        if j == n - 1 {
        if let Nat(i) = self.n(w) {
        if let Some(&r) = st.done.get(&e) { return r }
        if n == 1 || xs.len() < p + 1 + 2 * n + k || decl(c).levels.len() == decl(i).levels.len() { return None }
        if r != e { CHANGED.lock().unwrap().push((c, what)) }
        if xs[..p].iter().any(|&x| self.mentions(x, vars)) { return None }
        k.trail.truncate(old.0);
        let &(a, b, x, n) = casts().get(&c)?;
        let (args, minors, base) = (&xs[p + 1..p + 1 + n], &xs[p + 1 + n..p + 1 + n + k], self.next_level(st));
        let (b, mut e, mut refls) = (self.replace(b, &from, &to), self.replace(e, &from, &to), vec![]);
        let (eqs, goal) = self.open_pis(b, base + n as u32, n);
        let (h, xs) = self.spine(w);
        let (j, n) = (vals.len(), cs.own.len());
        let (mut dependent, mut all) = (vec![], vars.to_vec());
        let (mut forms, mut vars) = (vec![], vec![]);
        let (mut from, mut to, n) = (vec![], vec![], at.len());
        let (mut own, mut b) = (vec![], xs[p]);
        let (mut used, mut users) = (vec![], minors.to_vec());
        let (p, n, k) = (ind.params, ind.indices + 1, ind.ctors.len());
        let (xs, ys): (Vec<E>, Vec<E>) = p.into_iter().unzip();
        let a = self.kinst(a, &ys);
        let b = self.kbeta(b, &refls);
        let b = self.kinst(b, &own);
        let Const(c, _) = self.n(h) else { return None };
        let Const(c, ls) = self.n(h) else { return None };
        let Const(c, ls) = self.n(h) else { return None };
        let ds = self.copies(&cs.used, &mut from, &mut to, level);
        let e = self.kbeta(cs.old_motive, at);
        let family = self.bind(Lam, &own[..n - 1], family);
        let family = self.local_type(own[n - 1]);
        let g = self.bind(Pi, &used, goal);
        let g = self.kbeta(g, &own[n - 1..]);
        let g = self.new_motive(&cs, &[], &[], &[], base + n as u32)?;
        let h = self.konst(c, &levels);
        let h = self.konst(find(&format!("{}.casesOn", show(j)))?, &levels);
        let i = find(show(c).strip_suffix(".casesOn")?)?;
        let Index::Ctor(c, ty, ls, ps, zs) = &cs.forms[j] else { return self.new_motive(cs, &with(vals, &cs.own[j..=j]), &with(from, &cs.args[j..=j]), &with(to, &cs.own[j..=j]), level) };
        let k = &mut self.k;
        let k = &mut self.k;
        let Kind::Ctor { params, fields, .. } = decl(c).kind else { return None };
        let Kind::Ind(ind) = &decl(i).kind else { return None };
        let m = over(self, &[cs.own[j]], Pi, s);
        let m = self.bind(Lam, &cs.own[j..=j], m);
        let motive = self.bind(Lam, &own, g);
        let mut cs = Cases { forms, args: args.to_vec(), own: own.clone(), family, goal, used: used.clone(), level: levels[0], old_motive: xs[p], motive: 0 };
        let mut levels = self.ls(ls);
        let mut levels = vec![self.sort_of(result)];
        let mut out = ps.to_vec();
        let mut out = xs[..p].to_vec();
        let mut p: Vec<(E, E)> = xs.iter().copied().zip(ys.iter().copied()).collect();
        let mut r = v;
        let mut t = self.const_type(c, ls);
        let mut ys = xs[..p].to_vec();
        let old = (k.trail.len(), std::mem::take(&mut k.eager), std::mem::take(&mut k.mode), std::mem::take(&mut k.minimize));
        let over = |c: &mut Cx, v: &[E], make: fn(E, E) -> N, b: E| { let t = c.kbeta(cs.family, &with(&with(vals, v), &cs.own[j + v.len()..n - 1])); c.mk(make(t, b)) };
        let Pi(a, r) = self.n(t) else { return None };
        let plain = forms.iter().all(|x| matches!(x, Index::Var));
        let r = go(self, e, coherent, &mut Map::default());
        let r = if self.is_proof(e) { e } else {
        let result = self.kbeta(m, &[x]);
        let s = self.mk(Sort(cs.level));
        let Some((coherent, indep)) = *NAMES.get_or_init(|| find("Quot.indepCoherent").zip(find("Quot.indep"))) else { return e };
        let vars = &vars[..];
        let w = self.whnf(e);
        let with = |xs: &[E], ys: &[E]| [xs, ys].concat();
        levels.extend(self.ls(ls));
        levels[0] = self.sort_of(g);
        match self.n(e) {
        out.extend(&used);
        out.extend(&xs[p + 1 + 2 * n + k..]);
        out.extend([m, x]);
        out.extend(args);
        out.push(motive);
        p.sort_by_key(|p| self.level(p.0));
        r
        r
        r
        self.cases_on((*ty, *ls, ps), m, cs.own[j], level, |cx, d, ws, v, level| if d == *c { cx.new_motive(cs, &with(vals, &[v]), &with(from, zs), &with(to, ws), level) } else {
        self.subst(e, &xs, &ys)
        Some(self.apps(h, &out))
        Some(self.apps(h, &out))
        Some(self.bind(Lam, &ds, b))
        st.did_cases = true;
        st.done.insert(e, r);
        static NAMES: OnceLock<Option<(Name, Name)>> = OnceLock::new();
        t = r;
        users.push(goal);
        ys.push(self.local(base, a, 0));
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
        }).collect()
        };
    ("cast", 0, 1, 3, 4), ("Eq.mp", 0, 1, 3, 4), ("Eq.mpr", 0, 1, 3, 4)];
    /// Copies of the locals ds from this level on, with ys for xs in their types; both lists grow.
    /// e with Quot.rec, which the base makes primitive, where e has Lean's body of it written out.
    /// e with ys for the locals xs, in any order.
    /// J.casesOn on x into the motive m, with a branch made for each constructor from its fields and its application.
    /// The constructor, levels, parameters and fields of what e reduces to.
    /// The indices and the major premise: their forms, the terms, and locals for the motive's binders.
    /// The locals in scope.
    /// The locals that move into the motive, because their types name the variables that are taken apart.
    /// The new goal as a function of the major premise, where the first indices are vals, with the terms `to` for the locals `from`.
    /// The new minor premise from the old one b, at the fields of its constructor. `at` has the constructor's indices and its application.
    /// the new motive takes that index apart, and is PUnit in the other cases.
    /// The new motive's universe level.
    /// The type of the major premise, as a function of the indices.
    /// Turns `I.casesOn (fun is' x' => is = is' → x ≍ x' → G) is x minors rfl rfl` into `I.casesOn (fun is x => ∀ ys, G) is x minors' ys`,
    /// v is the value of the definition c of type ty, or, with no ty, the statement of the theorem c. raw is v in the dump.
    /// What h at xs reduces to, if h is a cast whose ends convert by soft steps, or a noConfusion that computes.
    /// where x is a variable and ys are the locals that depend on is or x. Where an index is a constructor on variables,
    /// Whether case analyses may be rewritten, and whether one was.
    C.get_or_init(|| CASTS.iter().filter_map(|&(s, a, b, x, n)| Some((find(s)?, (a, b, x, n)))).collect())
    cases: bool, did_cases: bool,
    ctx: Vec<E>,
    family: E,
    fn as_ctor(&mut self, e: E) -> Option<(Name, Ls, Vec<E>, Vec<E>)> {
    fn cases_on(&mut self, (j, ls, ps): (Name, Ls, &[E]), m: E, x: E, level: u32, mut f: impl FnMut(&mut Cx, Name, &[E], E, u32) -> Option<E>) -> Option<E> {
    fn copies(&mut self, ds: &[E], xs: &mut Vec<E>, ys: &mut Vec<E>, level: u32) -> Vec<E> {
    fn decast_term(&mut self, e: E, st: &mut Walk) -> E {
    fn direct_cases(&mut self, h: E, xs: &[E], st: &mut Walk) -> Option<E> {
    fn drop_idle(&mut self, h: E, xs: &[E]) -> Option<E> {
    fn has_cast(&self, e: E, st: &mut Walk) -> bool {
    fn mentions(&mut self, e: E, xs: &[E]) -> bool { let mut s = xs.to_vec(); s.sort_by_key(|&x| self.level(x)); self.abstr(e, &s) != e }
    fn new_minor(&mut self, cs: &Cases, fields: &[E], at: &[E], b: E, level: u32) -> Option<E> {
    fn new_motive(&mut self, cs: &Cases, vals: &[E], from: &[E], to: &[E], level: u32) -> Option<E> {
    fn next_level(&self, st: &Walk) -> u32 { st.ctx.last().map_or(0, |&x| self.level(x)) + 1 }
    fn replace(&mut self, e: E, xs: &[E], ys: &[E]) -> E {
    forms: Vec<Index>, args: Vec<E>, own: Vec<E>,
    goal: E,
    has_cast: Map<E, bool>, done: Map<E, E>,
    let mut v = CHANGED.lock().unwrap().clone();
    level: L,
    old_motive: E, motive: E,
    pub(crate) fn decast(&mut self, c: Name, ls: Ls, ty: Option<E>, raw: Raw, v: E) -> E {
    pub(crate) fn refold(&mut self, c: Name, raw: Raw, e: E, what: &'static str) -> E {
    static C: OnceLock<Map<Name, (usize, usize, usize, usize)>> = OnceLock::new();
    used: Vec<E>,
    v.iter().map(|&(c, what)| format!("{}\t{}\t{what}\n", show(c), env().modules[decl(c).module as usize].name)).collect()
    v.sort(); v.dedup();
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and folds the body of Quot.rec. Applied to constructors, a new body computes as the old one does.
//! Lean computes a cast along any proof of `a = a` (its rule K), and antt only between equal closed values. This file rewrites bodies so that
//! The kernel calls this when it first reads a constant's type or value.
//! they compute without that: it drops a cast whose two ends convert, makes a case analysis through equations on an indexed family direct,
/// A case analysis that direct_cases rewrites.
/// An index, or the major premise, at a case analysis: a variable, or a constructor on variables (with its type, levels, parameters and fields).
/// The declarations changed so far, a line each: name, module, what.
/// The places of the two ends and of the term that is cast, and the number of arguments.
/// The state of one walk over a term.
/// These stay as they are, because a proof in Mathlib repeats their bodies.
const CASTS: [(&str, usize, usize, usize, usize); 7] = [("Eq.rec", 1, 4, 3, 6), ("Eq.ndrec", 1, 4, 3, 6), ("Eq.recOn", 1, 3, 5, 6), ("Eq.casesOn", 1, 3, 5, 6),
const KEEP: [&str; 2] = ["SimpleGraph.Walk.drop.match_1", "SimpleGraph.ConnectedComponent.walk_toSimpleGraph._unary"];
enum Index { Var, Ctor(Name, Name, Ls, Vec<E>, Vec<E>) }
fn casts() -> &'static Map<Name, (usize, usize, usize, usize)> {
fn is_no_confusion(c: Name) -> bool { decl(c).no_confusion || show(c).ends_with(".noConfusion") }
impl Cx {
pub fn changed() -> String {
pub fn note(c: Name, what: &'static str) { CHANGED.lock().unwrap().push((c, what)) }
static CHANGED: std::sync::Mutex<Vec<(Name, &str)>> = std::sync::Mutex::new(vec![]);
struct Cases {
struct Walk {
use crate::env::*;
use crate::kernel::*;
use crate::term::*;
use crate::term::N::*;
use crate::util::*;
use std::sync::OnceLock;
}
}
}
}
}
