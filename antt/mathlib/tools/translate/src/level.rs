
















                            if item_zeros(self.cx, k, u.zeros).1 { r.push(u.item) }
                            let u = resolve(self.cx, k, l);
                        for (k, l) in self.cx.uses(*v, &decl(c).levels, &l).0 {
                        let (l, mut r) = (self.cx.ls(l), vec![]);
                        r
                        }
                    if matches!(self.cx.n(t), Sort(l) if self.cx.is_zero(l)) { self.forced = true; return false }
                    let [a, b] = [g, i].map(|l| {
                    let ls = self.cx.levels(&li[1..]);
                    let mut t = self.cx.const_type(r.ind, ls);
                    return !self.forced;
                    self.forced = !b.iter().all(|x| a.contains(x));
                    while let Pi(_, b) = self.cx.n(t) { t = b }
                    });
                (x.0 | y.0, y.1 | if sure { x.1 } else { 0 })
                // A predicate's recursor into data isn't translated as an induction, so the one into Prop is a copy.
                have |= deciding(&cx, ps, l);
                if !self.cx.is_prop(t2) && !(self.same(t, t2) && self.same(v, v2)) { return false }
                if !self.same(a, a2) { return false }
                if b & !have != 0 { later.push((c, i, b)) }
                if li.len() > decl(r.ind).levels.len() && lg[0] != li[0] && !ind(r.ind).structure_like() {
                if p >> k & 1 == 1 && (p == 1 << k || serves(cx, c, p & !(1 << k), p) != Serves::Yes) { must |= 1 << k }
                if proof {
                if self.block.contains(&c) { return true }
                if self.turns(g, i) || !self.same(a, a2) { return false }
                let ((f, xs), (h, ys)) = (self.cx.spine(g), self.cx.spine(i));
                let (b, b2) = (self.cx.inst(b, &[x]), self.cx.inst(b2, &[y]));
                let (b, b2) = self.under(g, i, (a, b), (a2, b2));
                let (b, b2) = self.under(g, i, (a, b), (a2, b2));
                let (lg, li) = (self.cx.ls(g), self.cx.ls(i));
                let (u, v) = (resolve(self.cx, c, l), resolve(self.cx, c, k));
                let (v, w) = (self.cx.beta(v, &xs), self.cx.beta(w, &ys));
                let (v, w) = (self.cx.const_value(c, g).unwrap(), self.cx.const_value(c, i).unwrap());
                let (x, y) = (go(cx, ps, a, under), go(cx, ps, b, under));
                let (x, y) = (self.cx.let_local(l, t, v, 0), self.cx.let_local(l, t2, v2, 0));
                let b = bare(&cx, ps, l);
                let l = self.cx.above(&[g, i]);
                let n = aux_arity(self.cx, c);
                let Some((xs, ys, proof)) = self.signature(c, g, i, n) else { return false };
                let sure = matches!(cx.ln(l), LN::Max(..)) || cx.never_zero(b);
                return self.same(b, b2);
                self.block = block(c);
                self.block.clone().iter().all(|&m| self.signature(m, g, i, d.params).is_some())
                self.same(b, b2)
                self.same(b, b2)
                self.same(v, w)
                self.signature(c, g, i, usize::MAX).is_some()
                u.item == v.item && u.alevels == v.alevels
                xs.len() == ys.len() && self.same(f, h) && xs.iter().zip(&ys).all(|(&x, &y)| self.same(x, y))
                }
                }
            (App(..), App(..)) => {
            (Const(c, l), Const(_, k)) => {
            (g, i) = self.under(g, i, (a, b), (a2, b2));
            (if good { must } else { p }, generic == Serves::Forced)
            (Lam(a, b), Lam(a2, b2)) => {
            (Let(t, v, b), Let(t2, v2, b2)) => {
            (Local(..), Local(..)) | (LetLocal(..), LetLocal(..)) => return true,
            (Pi(a, b), Pi(a2, b2)) => {
            (Proj(_, _, x), Proj(_, _, y)) => self.same(x, y),
            (Sort(l), Sort(k)) => return norm(self.cx, l) == norm(self.cx, k),
            _ => false,
            _ => if let Some(t) = structure_of(c) { return item_zeros(cx, t, p) }
            _ => { let n = aux_arity(self.cx, c); self.signature(c, g, i, n).is_some() }
            _ => {}
            best = best.min(xs.len());
            for (i, &l) in cx.lss[ls as usize].iter().enumerate() {
            for k in 0..d.levels.len() {
            if !(if k < outer { self.outer(a, b) } else { self.same(a, b) }) { return None }
            if !self.same(a, a2) { return false }
            if block.contains(&c) { continue }
            if k == 0 { u } else if many { format!("({u} + {k})") } else { format!("{u} + {k}") }
            Kind::Ctor { ind, .. } => return item_zeros(cx, *ind, p),
            Kind::Def(v, _) => {
            Kind::Ind(d) => {
            Kind::Ind(i) if i.all[0] != c => return item_zeros(cx, i.all[0], p),
            Kind::Rec(r) => {
            let (a, b) = (self.cx.local_type(xs[k]), self.cx.local_type(ys[k]));
            let good = must != p && must != 0 && (must.count_ones() + 1 == p.count_ones() || serves(cx, c, must, p) == Serves::Yes);
            let h = scan(d.ty, &d.levels, structure_of(c).map_or(0, sort_params), &[]);
            let mut must = 0;
            let u = level_name(u);
            let xs = cx.spine(e).1;
            LN::IMax(_, b) if !cx.never_zero(b) => crate::fail!("undecided", "can't tell whether the level {} is zero", cx.show_level(l)),
            LN::IMax(_, b) if cx.is_zero(b) => (0, 0),
            LN::IMax(_, b) if cx.is_zero(b) => r.k = r.k.max(k),
            LN::Max(a, b) | LN::IMax(a, b) => {
            LN::Max(a, b) | LN::IMax(a, b) => { go(cx, a, k, r); go(cx, b, k, r) }
            LN::Param(u) => if under { (0, bit(ps, u)) } else { (bit(ps, u), 0) },
            LN::Param(u) => match r.ps.iter_mut().find(|p| p.0 == u) { Some(p) => p.1 = p.1.max(k), None => r.ps.push((u, k)) },
            LN::Succ(a) => go(cx, a, k + 1, r),
            LN::Succ(a) => go(cx, ps, a, true),
            LN::Zero => (0, 0),
            LN::Zero => r.k = r.k.max(k),
            scan(*v, &d.levels, h, &[c])
            todo.extend(xs);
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
        (self.cx.inst(b, &[x]), self.cx.inst(b2, &[y]))
        // A recursor into any Sort has one more parameter than its type, and that one comes first.
        for (c, ls) in cs {
        for k in 0..xs.len() {
        for l in ss { have |= bare(&cx, ps, l) }
        if !(if self.turns(a, a2) { self.turned(a, a2) } else { self.same(a, a2) }) { return false }
        if !matches!(self.cx.n(t), Sort(_)) { return if self.turns(g, i) { self.turned(g, i) } else { self.same(g, i) } }
        if !seen.insert(e) { continue }
        if !self.same(r, s) { return None }
        if cx.head_const(e) == Some(c) {
        if cx.is_zero(l) { p |= 1 << k } else if !cx.never_zero(l) { crate::fail!("undecided", "can't tell whether the level {} given to {} is zero", cx.show_level(l), show(c)) }
        if g == i { return true }
        if g == i || !self.seen.insert((g, i)) { return true }
        if generic == Serves::Yes { (0, false) } else {
        if good { Serves::Yes } else if w.forced { Serves::Forced } else { Serves::No }
        if s >> k & 1 == 0 { continue }
        if self.cx.is_proof(i) { return true }
        if self.k > 0 || parts.is_empty() { parts.push(self.k.to_string()) }
        if w.len() < 5 || w[2] != "main" { continue }
        if zeros >> k & 1 == 0 && s >> k & 1 == 1 { cx.lsucc(l) } else { l }
        Kind::Axiom | Kind::Quot => scan(d.ty, &d.levels, 0, &[]),
        Kind::Ctor { ind, .. } => sort_params(*ind),
        Kind::Def(v, _) | Kind::Opaque(v) | Kind::Thm(v) => {
        Kind::Ind(_) => { let b = block(c); b.iter().fold(0, |h, &m| scan(decl(m).ty, &decl(m).levels, h, &b)) }
        Kind::Ind(i) if i.all[0] != c => sort_params(i.all[0]),
        Kind::Rec(r) => { let s = d.levels.len() - decl(r.all[0]).levels.len(); sort_params(r.all[0]) << s | s as Mask }
        l == k || k == Norm::default() && l == Norm { k: 1, ps: vec![] }
        let ((xs, r), (ys, s)) = (self.cx.open_pis(t, 1, usize::MAX), self.cx.open_pis(u, 1, usize::MAX));
        let (b, b2) = self.under(g, i, (a, b), (a2, b2));
        let (cs, ss) = cx.uses(e, ps, &ls);
        let (l, k) = (norm(self.cx, l), norm(self.cx, k));
        let (mut g, mut i) = (g, i);
        let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(i)) else { return self.same(g, i) };
        let (Sort(l), Sort(k)) = (self.cx.n(g), self.cx.n(i)) else { return false };
        let (t, u) = (self.cx.const_type(c, g), self.cx.const_type(c, i));
        let (x, y) = (self.cx.local(l, a, 0), self.cx.local(l, a2, 0));
        let generic = serves(cx, c, 0, p);
        let good = if base_rows(c).contains(&q) { w.signature(c, g, i, usize::MAX).is_some() } else { w.constant(c, g, i) };
        let l = if (zeros | ones) >> k & 1 == 1 { cx.lzero() } else { cx.lmk(LN::Param(u)) };
        let l = self.cx.above(&[g, i]);
        let ls: Vec<L> = ps.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let many = self.ps.len() > 1 || self.k > 0;
        let mut cx = Cx::default();
        let mut parts: Vec<String> = self.ps.iter().map(|&(u, k)| {
        let mut t = g;
        let mut w = Walk { cx: &mut *cx, seen: Set::default(), block: vec![], forced: false };
        let proof = self.cx.is_prop(s);
        let Some(c) = find(w[0]) else { continue };
        let w: Vec<&str> = l.split('\t').collect();
        let z = if w[1] == "generic" { 0 } else { w[1].chars().enumerate().fold(0, |z, (k, x)| z | ((x == '0') as Mask) << k) };
        LN::IMax(a, b) => if cx.is_zero(b) { 0 } else { deciding(cx, ps, a) | if cx.never_zero(b) { deciding(cx, ps, b) } else { bare(cx, ps, b) } },
        LN::Max(a, b) => deciding(cx, ps, a) | deciding(cx, ps, b),
        LN::Succ(a) => deciding(cx, ps, a),
        LN::Zero | LN::Param(_) => 0,
        m.entry(c).or_default().push(z);
        match &d.kind {
        match &decl(c).kind {
        match (self.cx.n(g), self.cx.n(i)) {
        match (self.cx.n(g), self.cx.n(i)) {
        match cx.ln(l) {
        match cx.ln(l) {
        parts.join(" ⊔ ")
        self.turned(b, b2)
        Some((xs, ys, proof))
        while let (Pi(a, b), Pi(a2, b2)) = (self.cx.n(g), self.cx.n(i)) {
        while let Pi(_, b) = self.cx.n(t) { t = b }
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
        } else { cx.n(e).map(|x, _| { todo.push(x); x }); }
        }).collect();
    (c, (0..decl(c).levels.len()).map(|k| z >> k & 1 == 1).collect())
    (decl(ind).levels == d.levels).then_some(ind)
    *table.write().unwrap().entry((c, p)).or_insert(r)
    // The parameters under no successor, and those under one in a part of a max or imax that is never dropped.
    /// A type of data for the item, and a proposition at the use.
    /// As same, for a type that turns into a proposition. Its Π stay AnTT's Π, with El at the end.
    /// As same, for the type of a parameter, where a Sort or a type of data may turn into Prop.
    /// Compares the type of c, whose first `outer` binders are parameters. Gives the locals, and whether c is a proof at the use.
    /// The item has a successor where the use has a zero. There it is taken at AnTT's level 0, with El p for the type.
    /// The item's level arguments in AnTT.
    /// The sort parameters that are zero at the use.
    /// Whether the translation of g converts with that of i, given El p for each type parameter that is a proposition p at the use.
    a & !b | deciding(cx, ps, l)
    a.ps.iter().all(|p| b.ps.iter().any(|q| q.0 == p.0 && q.1 >= p.1)) && a.k <= b.ps.iter().map(|q| q.1).fold(b.k.max(1), u32::max)
    all.iter().copied().chain(all.iter().flat_map(|&t| ind(t).ctors.iter().copied())).collect()
    best
    cell.store(r | KNOWN, Relaxed);
    cx.begin(0);
    cx.k.trail.truncate(m);
    cx.side = true;
    decl(c).levels.iter().enumerate().filter(|p| z >> p.0 & 1 == 0).map(|p| level_name(*p.1)).collect()
    decl(c).levels.iter().enumerate().map(|(k, &u)| {
    fn constant(&mut self, c: Name, g: Ls, i: Ls) -> bool {
    fn go(cx: &Cx, l: L, k: u32, r: &mut Norm) {
    fn go(cx: &Cx, ps: &[Name], l: L, under: bool) -> (Mask, Mask) {
    fn outer(&mut self, g: E, i: E) -> bool {
    fn same(&mut self, g: E, i: E) -> bool {
    fn signature(&mut self, c: Name, g: Ls, i: Ls, outer: usize) -> Option<(Vec<E>, Vec<E>, bool)> {
    fn text(&self) -> String {
    fn turned(&mut self, g: E, i: E) -> bool {
    fn turns(&mut self, g: E, i: E) -> bool { self.cx.is_prop(i) && !self.cx.is_prop(g) }
    fn under(&mut self, g: E, i: E, (a, b): (E, E), (a2, b2): (E, E)) -> (E, E) {
    for (c, i, b) in later { if b & !have != 0 && sort_params(c) >> i & 1 == 1 { have |= b } }
    for (k, &l) in ls.iter().enumerate() {
    for l in std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e}")).lines().skip(1) {
    for p in &mut n.ps { p.1 -= 1 }
    for v in m.values_mut() { v.sort_by_key(|z| (std::cmp::Reverse(z.count_ones()), *z)) }
    format!("{}@{}", show(c), us.join(","))
    format!("ℓ{head}_{:x}", h & 0xffffff)
    g.0.insert(i, (c, zeros));
    g.1.insert((c, zeros), i);
    go(cx, l, 0, &mut r);
    have
    i
    if !(s.starts_with("_proof_") || s.starts_with("proof_")) { return usize::MAX }
    if !cx.side { return aside(|cx| item_zeros(cx, c, p)) }
    if d.levels.is_empty() { return 0 }
    if d.levels.len() > 62 { crate::fail!("level", "{} has more than 62 level parameters", show(c)) }
    if have == all { return have }
    if k & KNOWN != 0 { return k & !KNOWN }
    if let Some(&i) = COPIES.read().unwrap().1.get(&(c, zeros)) { return i }
    if let Some(&r) = table.read().unwrap().get(&(c, p)) { return r }
    if ls.is_empty() { return Use { item: c, zeros: 0, uniform: false, alevels: String::new() } }
    if n.ps.iter().any(|p| p.1 == 0) { crate::fail!("undecided", "can't subtract 1 from the level {} because a parameter in it may be zero", cx.show_level(l)) }
    if p == 0 { return (0, false) }
    if q == p { return Serves::Yes }
    if r.ps.iter().any(|p| p.1 >= r.k) { r.k = 0 }
    if rows.is_empty() {
    if s.chars().all(good) { return format!("ℓ{s}") }
    if z == 0 { return show(c).into() }
    if zeros == 0 { return c }
    let (a, b) = (norm(cx, a), norm(cx, b));
    let (a, b) = go(cx, ps, l, false);
    let (c, z) = item_mask(i);
    let (c, z) = item_mask(i);
    let (c, z) = item_mask(i);
    let (g, i) = (cx.levels(&g), cx.levels(&i));
    let (g, i) = (levels_at(cx, c, q, p & !q), levels_at(cx, c, p, 0));
    let (mut seen, mut best) = (Set::default(), usize::MAX);
    let _ = BASE.set(m);
    let all = &ind(c).all;
    let all = (1 << ps.len()) - 1;
    let cell = &SORT_PARAMS.get_or_init(|| env().names.iter().map(|_| Default::default()).collect())[c as usize];
    let d = decl(c);
    let d = decl(c);
    let d = decl(c);
    let good = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || ('₀'..='₉').contains(&c);
    let h = s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    let head: String = s.chars().take_while(|&c| good(c)).collect();
    let k = cell.load(Relaxed);
    let Kind::Ctor { ind, .. } = decl(d.proj?.ctor).kind else { return None };
    let ls = cx.levels(&ls);
    let ls = cx.ls(ls);
    let ls: Vec<L> = decl(parent).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
    let m = cx.mark();
    let mut cx = SIDE.take().filter(|c| c.nodes.len() < 4_000_000).unwrap_or_default();
    let mut g = COPIES.write().unwrap();
    let mut i = (((c as u64) << 32 ^ zeros).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 34) as ItemId | 1 << 30;
    let mut later = vec![];
    let mut m: Map<Name, Vec<Mask>> = Map::default();
    let mut n = norm(cx, l);
    let mut p = 0;
    let mut r = Norm::default();
    let mut todo = vec![cx.const_type(parent, ls)];
    let public = || parent.strip_prefix("_private.").and_then(|p| p.split_once(".0.")).and_then(|p| find(p.1));
    let q = item_zeros(cx, c, p).0;
    let r = attempt(|| {
    let r = f(&mut cx);
    let r = if let Some(&z) = rows.iter().find(|&&z| z & !p == 0 && serves(cx, c, z, p) == Serves::Yes) { (z, false) } else {
    let r = match &d.kind {
    let rows = base_rows(c);
    let s = show(u);
    let s = sort_params(c);
    let s = sort_params(c);
    let Some((parent, s)) = show(c).rsplit_once('.') else { return usize::MAX };
    let Some(parent) = find(parent).or_else(public) else { return usize::MAX };
    let table = &ZEROS[(c as usize + p as usize) % 64];
    let text: Vec<String> = ls.iter().enumerate().filter(|x| q >> x.0 & 1 == 0).map(|(k, &l)| if s >> k & 1 == 1 { alevel(cx, l) } else { value(cx, l) }).collect();
    let us: Vec<&str> = decl(c).levels.iter().enumerate().filter(|p| z >> p.0 & 1 == 1).map(|p| show(*p.1)).collect();
    match cx.ln(l) {
    n.k = n.k.saturating_sub(1);
    n.text()
    pub alevels: String,
    pub item: ItemId,
    pub uniform: bool,
    r
    r
    r
    r.ps.sort_by_key(|p| show(p.0));
    r.unwrap_or_else(|f| { eprintln!("  couldn't test whether a more general translation of {} serves a use at Prop, so it counts as no ({}: {})", show(c), f.kind, f.msg); Serves::No })
    SIDE.set(Some(cx));
    thread_local!(static SIDE: std::cell::Cell<Option<Box<Cx>>> = Default::default());
    todo.extend(cx.const_value(parent, ls));
    Use { item: item(c, q), zeros: p, uniform: p != q, alevels: text.join(", ") }
    while g.0.get(&i).is_some_and(|&x| x != (c, zeros)) { i += 1 }
    while let Some(e) = todo.pop() {
    zeros: Mask,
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
    }).collect()
    });
    };
    };
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq)]
#[derive(PartialEq, Default)]
// Copyright 2026 Anthropic PBC
// Items
// Levels as text
// Sort parameters: the level parameters where the translation depends on whether they are zero, as in Sort u.
// SPDX-License-Identifier: Apache-2.0
// Uniformity: whether an item with a successor serves a use that has a zero there.
//! This file picks the item for each use of a constant, and writes AnTT's levels as text. The later steps work on items.
//! Universe levels. Lean's Sort u may be Prop, and the translation must know whether it is. So what is translated is an item: a constant,
//! with each such parameter either zero or a successor. The generic item has no zeros, and an item with zeros is a copy.
/// A copy's number is a hash of it, so it doesn't depend on which thread asks first, unless two hashes collide.
/// A generic item has its constant's name as its number; copies are numbered above all names.
/// A level in normal form: the greatest of the number k and of each parameter plus its number.
/// A level parameter's name in AnTT. It begins with ℓ, which keeps it apart from the names of variables (see Names::param).
/// A set of level parameters of one constant, by position.
/// AnTT's level for Sort a is at most that for Sort b. Neither is Prop.
/// AnTT's level for Sort l, as text: l - 1 if l is never zero, and 0 for Prop, since El p is in Type 0.
/// Compares one term at two lists of levels: g has the item's, with 1 where only the use has a zero, and i has the use's.
/// doesn't depend on which thread computes them.
/// for other constants this is usize::MAX.
/// Forced is a no because the constant is a predicate's recursor into data, or a proof by definition that uses such a copy only at Prop.
/// How a constant at given levels is translated.
/// How many binders of c's type are parameters. An auxiliary proof has as many as the fewest arguments that its parent gives it;
/// Levels for c's parameters: 0 for those in zeros, 1 for those in ones, u + 1 for any other sort parameter u, and u for the rest.
/// Most zeros first.
/// No sort parameter of c may be zero at these levels.
/// Reads base/NAMES.tsv. It must be called before any use is resolved.
/// Runs f on the thread's second Cx. Results that all threads share are computed there, so that the state of the first
/// The constant and its zeros.
/// The constant's name; a copy adds the parameters that are zero, as in c@u,v.
/// The constant, and for each level parameter whether it is zero.
/// The items that the base has by hand, as the zeros of each.
/// The Lean levels at which an item is translated.
/// The names of the item's AnTT level parameters.
/// The parameters that must be known as zero or not before l - 1 can be written.
/// The parameters that tell whether an imax in l is zero or a max.
/// The set have, with the sort parameters that e shows added. Uses of the constants in block are skipped.
/// The structure of a projection function, if the two have the same level parameters.
/// The text of l.
/// The types that are declared together with the type c, and their constructors.
/// The zeros of the item for a use with the zeros p, which are a subset of p; and whether a copy is forced.
/// Whether the item of c with the zeros q serves a use with the zeros p.
const KNOWN: u64 = 1 << 63;
enum Serves { Yes, No, Forced }
fn aside<R>(f: impl FnOnce(&mut Cx) -> R) -> R {
fn bare(cx: &Cx, ps: &[Name], l: L) -> Mask {
fn base_rows(c: Name) -> &'static [Mask] { BASE.get().and_then(|m| m.get(&c)).map_or(&[], |v| &v[..]) }
fn bit(ps: &[Name], u: Name) -> Mask { ps.iter().position(|&p| p == u).map_or(0, |i| 1 << i) }
fn deciding(cx: &Cx, ps: &[Name], l: L) -> Mask {
fn item_zeros(cx: &mut Cx, c: Name, p: Mask) -> (Mask, bool) {
fn level_name(u: Name) -> String {
fn levels_at(cx: &mut Cx, c: Name, zeros: Mask, ones: Mask) -> Vec<L> {
fn norm(cx: &Cx, l: L) -> Norm {
fn scan(e: Raw, ps: &[Name], mut have: Mask, block: &[Name]) -> Mask {
fn serves(cx: &mut Cx, c: Name, q: Mask, p: Mask) -> Serves {
fn sort_params(c: Name) -> Mask {
fn structure_of(c: Name) -> Option<Name> {
impl Norm {
impl Walk<'_> {
pub fn alevel(cx: &Cx, l: L) -> String {
pub fn aux_arity(cx: &mut Cx, c: Name) -> usize {
pub fn block(c: Name) -> Vec<Name> {
pub fn fits(cx: &Cx, a: L, b: L) -> bool {
pub fn item(c: Name, zeros: Mask) -> ItemId {
pub fn item_const(i: ItemId) -> (Name, Vec<bool>) {
pub fn item_mask(i: ItemId) -> (Name, Mask) { if i as usize >= env().names.len() { COPIES.read().unwrap().0[&i] } else { (i, 0) } }
pub fn level_params(i: ItemId) -> Vec<String> {
pub fn load_base(path: &str) {
pub fn no_zeros(cx: &Cx, c: Name, ls: Ls) -> bool { let s = sort_params(c); cx.lss[ls as usize].iter().enumerate().all(|(k, &l)| s >> k & 1 == 0 || cx.never_zero(l)) }
pub fn own_levels(cx: &mut Cx, i: ItemId) -> Vec<L> { let (c, z) = item_mask(i); levels_at(cx, c, z, 0) }
pub fn resolve(cx: &mut Cx, c: Name, ls: Ls) -> Use {
pub fn show_item(i: ItemId) -> String {
pub fn value(cx: &Cx, l: L) -> String { norm(cx, l).text() }
pub struct Use {
pub type ItemId = u32;
pub type Mask = u64;
static BASE: OnceLock<Map<Name, Vec<Mask>>> = OnceLock::new();
static COPIES: LazyLock<RwLock<(Map<ItemId, (Name, Mask)>, Map<(Name, Mask), ItemId>)>> = LazyLock::new(Default::default);
static SORT_PARAMS: OnceLock<Vec<AtomicU64>> = OnceLock::new();
static ZEROS: LazyLock<Vec<RwLock<Map<(Name, Mask), (Mask, bool)>>>> = LazyLock::new(|| (0..64).map(|_| Default::default()).collect());
struct Norm { k: u32, ps: Vec<(Name, u32)> }
struct Walk<'a> { cx: &'a mut Cx, seen: Set<(E, E)>, block: Vec<Name>, forced: bool }
use crate::env::*;
use crate::term::{N::*, *};
use crate::util::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{LazyLock, OnceLock, RwLock};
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
}
}
}
}
