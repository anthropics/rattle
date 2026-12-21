// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The readable side of records, data types and what Lean generates for them: instances beside a predicate's record, slots that are
//! kept only if named, and a second translation of definitions with matchers as elim and constructors of structures as literals.
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, *};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, RwLock};

/// The tag of a let-local that stands for a matcher's alternative.
pub const ALT: u32 = u32::MAX;
#[derive(Default)]
pub struct Memo {
    pub on: bool,
    /// The line of a shut definition may take in what its proofs need: what the last one needs, and all so far
    pub grow: bool, pub need: Vec<String>, pub grown: Vec<String>,
    pub hoists: Set<A>,
    /// Proofs whose forms the readable text puts where antt refuses them; NONE for one that is not of proof_at
    pub banned: Set<A>,
    fields: (Map<A, Vec<V>>, Vec<(V, A)>),
    /// The slot declares a type.
    pub field: bool,
    /// The part that is being made readable is a statement, an open body, or a body that can be opened; the laws that its literals hold
    pub seen: (bool, bool, bool), pub laws: Set<E>, calm: bool,
    /// What the body unfolds
    pub opened: Set<Name>,
    /// It has a line, which takes in what the second translation unfolds
    pub shut: bool, line: (String, Vec<String>),
    shared: Option<Set<Name>>,
    /// What a proof needs is unfolded where it stands
    pub here: bool,
    /// The locals of the item's telescope
    pub xs: Vec<E>,
    pub busy: Set<A>,
    /// Lean's lets stay
    pub lets: bool,
    /// The field that a proof fills
    pub label: Map<E, String>,
    pub me: Option<crate::clauses::Me>,
    /// The slot of the path to Lean's value, and the call outside it and in it
    pub both: Option<(String, Option<crate::clauses::Me>, Option<crate::clauses::Me>)>,
    pub steps: Option<Slot>,
    /// A structure's constructor: the labels, and how many arguments a whole use has.
    mks: Map<Sym, (Arc<Vec<String>>, usize)>,
    /// A value of a structure that takes two fields or more from another: which, and from what
    updates: Vec<(A, Arc<Vec<bool>>, A)>,
    /// A proof that stands in data: what it was made of
    pub proofs: Map<A, (E, E, Sh)>,
    /// The slot that is being made readable, its unfolding line, and whether such proofs are decompiled
    pub slot: (String, Vec<String>, bool, bool),
    /// A signature with its matchers as elim
    pub sigs: Map<String, (Vec<A>, A)>,
    /// The motives that an elim can go without
    plain: Set<V>,
}

// Constructors. One whose fields are all explicit has Lean's name; the definition that takes its parameters ends in -at.

type Modes = Arc<Vec<(Mode, String)>>;
static MODES: LazyLock<RwLock<Map<String, Modes>>> = LazyLock::new(Default::default);
pub fn modes(con: &str) -> Option<Modes> { MODES.read().unwrap().get(con).cloned() }
fn hidden(item: ItemId, s: &Sig) -> Option<Modes> {
    let Kind::Ctor { params, .. } = decl(level::item_mask(item).0).kind else { return None };
    (plain_con(item).is_some() && s.params[params..].iter().any(|p| p.mode != Mode::Explicit)).then(|| Arc::new(s.params[params..].iter().map(|p| (p.mode, p.name.clone())).collect()))
}
/// The type of the constructor with its braces.
pub fn braced(tr: &mut Tr, item: ItemId, t: A) -> A {
    if plain_con(item).is_none() { return t }
    let s = tr.sig(item);
    let Some(ms) = hidden(item, &s) else { return t };
    fn go(o: &mut Out, t: A, ms: &[(Mode, String)]) -> A {
        let (Some(m), AN::Pi(_, v, a, b)) = (ms.first(), o.n(t)) else { return t };
        if m.0 != Mode::Explicit { o.vars[v as usize].hint = o.sym(&m.1) }
        let b = go(o, b, &ms[1..]);
        o.mk(AN::Pi(m.0, v, a, b))
    }
    go(&mut tr.l.o, t, &ms)
}
/// A pattern, its parts divided by \u{2}, with braces around implicit fields; those that bind nothing go.
pub fn braces(t: &str) -> String {
    if let Some(inner) = t.strip_prefix('{').and_then(|t| t.strip_suffix('}')) {
        let (mut parts, mut depth, mut from) = (vec![], 0, 0);
        for (i, c) in inner.char_indices() { match c { '(' | '{' => depth += 1, ')' | '}' => depth -= 1, '\u{2}' if depth == 0 => { parts.push(&inner[from..i]); from = i + 1 } _ => {} } }
        parts.push(&inner[from..]);
        return format!("{{{}}}", parts.iter().map(|p| p.strip_suffix(';').map_or_else(|| braces(p), |p| braces(p) + ";")).collect::<Vec<_>>().join(" "));
    }
    let Some(inner) = t.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else { return t.replace('\u{2}', " ") };
    let (mut parts, mut depth, mut from) = (vec![], 0, 0);
    for (i, c) in inner.char_indices() { match c { '(' | '{' => depth += 1, ')' | '}' => depth -= 1, '\u{2}' if depth == 0 => { parts.push(&inner[from..i]); from = i + 1 } _ => {} } }
    parts.push(&inner[from..]);
    let ms = modes(parts[0]);
    let out: Vec<String> = parts.iter().enumerate().filter_map(|(i, p)| {
        let (p, end) = p.strip_suffix(',').map_or((*p, ""), |p| (p, ","));
        let p = braces(p) + end;
        match ms.as_ref().filter(|_| i > 0).and_then(|m| m.get(i - 1)) {
            Some((m, n)) if *m != Mode::Explicit => (p != "_").then(|| { let (l, r) = if *m == Mode::Inst { ("⦃", "⦄") } else { ("{", "}") }; if p == *n { format!("{l}{n}{r}") } else { format!("{l}{n} = {p}{r}") } }),
            _ => Some(p),
        }
    }).collect();
    if out.len() == 1 && ms.is_some() { out[0].clone() } else { format!("({})", out.join(" ")) }
}
fn plain_con(item: ItemId) -> Option<bool> {
    static KNOWN: LazyLock<RwLock<Map<ItemId, Option<bool>>>> = LazyLock::new(Default::default);
    let c = level::item_mask(item).0;
    let Kind::Ctor { ind, params, .. } = decl(c).kind else { return None };
    if let Some(&r) = KNOWN.read().unwrap().get(&item) { return r }
    let r = (|| {
        let Kind::Ind(i) = &decl(ind).kind else { return None };
        let hidden = env().binders(decl(c).ty)[params..].iter().any(|b| b.1 != Bi::Explicit);
        if i.structure_like() || hidden && i.all.len() > 1 { return None }
        let mut cx = Cx::default();
        let ls = level::own_levels(&mut cx, item);
        let ls = cx.levels(&ls);
        let mut t = cx.const_type(ind, ls);
        while let Pi(_, b) = cx.n(t) { t = b }
        let Sort(l) = cx.n(t) else { return None };
        if cx.is_zero(l) { return None }
        Some(hidden || params > 0 || !level::level_params(item).is_empty())
    })();
    KNOWN.write().unwrap().insert(item, r);
    r
}
static RAW: LazyLock<RwLock<(Map<String, String>, Set<String>)>> = LazyLock::new(Default::default);
/// The part whose name this part has.
pub fn part<'a>(item: ItemId, part: &'a str) -> &'a str {
    if !matches!(part, "main" | "con") { return part }
    match plain_con(item) { None => part, Some(true) if part == "main" => "at", _ => "main" }
}
/// Notes the constructor and the definition over it.
pub fn constructor(item: ItemId, s: &Sig) -> bool {
    if plain_con(item).is_none() { return false }
    let (main, con) = (crate::base::item_name(item, "main"), crate::base::item_name(item, "con"));
    if let Some(ms) = hidden(item, s) { MODES.write().unwrap().insert(con.clone(), ms); }
    let mut g = RAW.write().unwrap();
    g.1.insert(con.clone());
    if main == con { return true }
    g.0.insert(main, con);
    false
}
pub fn raw(wrapper: &str) -> Option<String> { if !wrapper.contains("-at") { return None } RAW.read().unwrap().0.get(wrapper).cloned() }
pub fn is_raw(s: &str) -> bool { RAW.read().unwrap().1.contains(s) }

// Parents that a record opens

struct Opens { at: Vec<bool>, labels: Set<String>, records: Set<Name> }
fn labels_of(s: Name) -> Option<Vec<String>> {
    let Kind::Ind(i) = &decl(s).kind else { return None };
    if !i.structure_like() || i.fields.is_none() || crate::base::made(s).is_some() { return None }
    if crate::base::is_base(s) { let r = crate::base::row(s, "fields")?; return (crate::base::row(s, "main")?.open == "data").then(|| r.antt.split(',').map(String::from).collect()) }
    Some(crate::names::fields(s))
}
fn opens(s: Name) -> Arc<Opens> {
    static KNOWN: LazyLock<RwLock<Map<Name, Arc<Opens>>>> = LazyLock::new(Default::default);
    if let Some(r) = KNOWN.read().unwrap().get(&s) { return r.clone() }
    let own = labels_of(s).unwrap_or_default();
    let mut r = Opens { at: vec![false; own.len()], labels: own.iter().cloned().collect(), records: [s].into_iter().collect() };
    if let (Kind::Ind(i), false) = (&decl(s).kind, crate::base::is_base(s) || own.is_empty()) {
        let mut cx = Cx::default();
        let ls: Vec<L> = decl(s).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
        let t = cx.import(decl(i.ctors[0]).ty, &decl(s).levels, &ls);
        let (xs, _) = cx.open_pis(t, 1, usize::MAX);
        for (k, f) in i.fields.as_ref().unwrap().iter().enumerate() {
            let Some(p) = xs.get(i.params + k).and_then(|&x| cx.head_const(cx.local_type(x))) else { continue };
            if show(*f).strip_prefix("to") != show(p).rsplit('.').next() || labels_of(p).is_none_or(|l| l.is_empty()) { continue }
            let below = opens(p);
            if !below.labels.is_disjoint(&r.labels) || !below.records.is_disjoint(&r.records) { continue }
            r.at[k] = true;
            r.labels.extend(below.labels.iter().cloned());
            r.records.extend(&below.records);
        }
    }
    let r = Arc::new(r);
    KNOWN.write().unwrap().insert(s, r.clone());
    r
}
/// Field i of the record is a parent to be opened.
pub fn opened(o: &Out, s: &Slot, i: usize, mut t: A) -> bool {
    let Some(c) = find(&s.lean).filter(|&c| matches!(decl(c).kind, Kind::Ind(_))) else { return false };
    if s.name != crate::base::item_name(c, "main") || !opens(c).at.get(i).is_some_and(|&b| b) { return false }
    loop { match o.n(t) { AN::App(f, _) | AN::Named(f, ..) | AN::Site(_, f) | AN::Inst(_, f) | AN::Mark(_, f) | AN::Let(_, _, _, f) | AN::Ann(_, f) | AN::Unfold(_, f) => t = f, AN::Global(g, _) => return o.text(g) != "El" && !o.text(g).ends_with(['⁰', 'ˢ']), _ => return false } }
}

/// The record opens its field.
pub fn passes_in(record: &str, label: &str) -> bool {
    if !label.contains("to_") { return false }
    let Some(c) = crate::names::names().constant(record).filter(|&c| crate::base::item_name(c, "main") == record) else { return false };
    labels_of(c).is_some_and(|ls| ls.iter().zip(&opens(c).at).any(|(l, &b)| b && l == label))
}
/// Every record with this label opens it.
pub fn passes(label: &str) -> bool {
    static ALL: LazyLock<Map<String, bool>> = LazyLock::new(|| {
        let mut m: Map<String, bool> = Map::default();
        for c in crate::items::all_constants() { if let Some(ls) = attempt(|| labels_of(c)).ok().flatten() { let o = opens(c); for (l, &b) in ls.into_iter().zip(&o.at) { *m.entry(l).or_insert(true) &= b } } }
        m
    });
    label.contains("to_") && ALL.get(label) == Some(&true)
}

// Instances beside a predicate's record

fn base_part(form: &str, part: &str) -> Option<String> {
    let op = form.strip_prefix('◌')?.strip_suffix('◌')?;
    matches!(op, "≤" | "<" | "∣" | "⊆ₗ" | "⊂ₗ").then(|| format!("{}_{part}", op.trim_end_matches('ₗ')))
}
/// The instance 'part' of the record of the predicate c at xs.
pub fn instance(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], part: &'static str) -> Option<A> {
    let p = tr.cx.mk(Const(c, ls));
    let p = tr.cx.apps(p, xs);
    let p = tr.unalias(p);
    let (h, xs) = tr.cx.spine(p);
    let (Const(c, ls), xs) = (tr.cx.n(h), &xs[..]) else { return None };
    let (u, sig) = tr.use_sig(c, ls);
    let (g, t) = (tr.global(&u, "form"), tr.cx.const_type(c, ls));
    let mut f = tr.telescope(g, t, &sig, &sig.takes, xs, false).0;
    let mut args = vec![];
    while let AN::App(h, x) | AN::Named(h, _, _, x) = tr.l.o.n(f) { args.push(x); f = h }
    args.reverse();
    let mut names = vec![];
    for (p, &k) in sig.params.iter().zip(&sig.takes) { names.push((p.mode, p.name.clone())); if k { names.push((Mode::Inst, p.code.clone())) } }
    if names.len() != args.len() { return None }
    let (head, base) = if let Some(r) = crate::base::row(u.item, "form") { let n = base_part(&r.antt, part)?; (tr.l.o.global(&n, &u.alevels), true) } else { (tr.global(&u, part), false) };
    let keep = !base || part == "coded";
    Some(names.iter().zip(args).fold(head, |f, ((m, n), x)| tr.l.o.named(f, if keep && *m == Mode::Inst { Mode::Inst } else { Mode::Implicit }, n, x)))
}
/// one: the record has the one field out.
pub fn form_slots(tr: &mut Tr, item: ItemId, bs: &[Binder], one: bool, lev: &str) -> Vec<Slot> {
    let name = |p: &str| crate::base::item_name(item, p);
    let levels = level::level_params(item);
    let all = |tr: &mut Tr, p: &str| { let f = tr.l.o.global(&name(p), &levels.join(", ")); tr.at_vars(f, bs) };
    let (form, code) = (all(tr, "form"), all(tr, "code"));
    let ways = (!one).then(|| [all(tr, "enc"), all(tr, "dec")]);
    if !one {
        let o = &mut tr.l.o;
        let (x, blank) = (o.new_var("x", 0), o.blank());
        let xv = o.var(x);
        let same = o.lams(&[x, blank, blank], xv);
        let [f, g] = ["prf", "Prf-out"].map(|f| { let f = o.global(f, lev); o.named(f, Mode::Implicit, "P", form) });
        let g = o.app(g, same);
        tr.l.rterms.insert(name("enc"), f);
        tr.l.rterms.insert(name("dec"), g);
    }
    let o = &mut tr.l.o;
    let (x, blank) = (o.new_var("x", 0), o.blank());
    let xv = o.var(x);
    let same = o.lams(&[x, blank, blank], xv);
    let by = |o: &mut Out, f: &str, a: A| { let f = o.global(f, lev); let f = o.named(f, Mode::Implicit, "P", form); o.app(f, a) };
    let refl = o.raw("c Id.refl", &[]);
    let refl = o.lams(&[blank, blank], refl);
    let ways = ways.unwrap_or_else(|| {
        let h = o.new_var("h", 0);
        let hx = o.var(h);
        let (out, l, x) = (o.proj(hx, "out"), o.sym("out"), o.list(&[hx]));
        let l = o.list(&[l]);
        let r = o.mk(AN::Record(l, x));
        [o.lam(h, out), o.lam(h, r)]
    });
    let ls = [o.sym("code"), o.sym("enc"), o.sym("dec")];
    let (ls, xs) = (o.list(&ls), o.list(&[code, ways[0], ways[1]]));
    let encodes = if !one { by(o, "by_prf", same) } else { o.mk(AN::Record(ls, xs)) };
    let binders: Vec<Binder> = bs.iter().map(|b| Binder { mode: if b.mode == Mode::Inst { Mode::Inst } else { Mode::Implicit }, ..b.clone() }).collect();
    let rows = [("encodes", o.call("Enc", lev, &[form]), encodes, true), ("mere", o.call("Mere", lev, &[form]), by(o, "mere", same), false), ("coded", o.call("Coded", lev, &[form]), by(o, "by_law", refl), true)];
    rows.into_iter().map(|(p, result, body, abbrev)| Slot { name: name(p), lean: show(level::item_const(item).0).into(), kind: if abbrev { "def" } else { "opaque" }, levels: levels.clone(), binders: binders.clone(),
        result, body: Body::Term(body), abbrev, instance: p != "coded", unfolding: vec![], mutual: 0 }).collect()
}

/// The codes that hlevel has to be told for these terms; an open synonym counts by what it stands for.
pub fn code_names(tr: &mut Tr, codes: &[A], named: &mut Vec<String>, fuel: u32) {
    let (mut seen, mut todo, mut more): (Set<A>, Vec<A>, Vec<String>) = (Set::default(), codes.iter().rev().copied().collect(), vec![]);
    let o = &tr.l.o;
    while let Some(a) = todo.pop() {
        if a == NONE || !seen.insert(a) { continue }
        if let AN::Global(g, _) = o.n(a) {
            let g = o.text(g);
            if g.trim_end_matches('\'').ends_with("coded") && !matches!(g, "Π_coded'" | "Σ_coded'" | "El-coded'" | "Prod-coded" | "U-coded" | "Ω-coded" | "ℕ_coded" | "Bool-coded") && !more.iter().any(|n| n == g) { more.push(g.into()) }
        }
        o.parts(o.n(a), |x| todo.push(x));
    }
    for g in more {
        let item = tr.l.used.iter().find(|u| u.1 == "coded" && crate::base::item_name(u.0, "coded") == g).map(|u| u.0);
        let open = item.filter(|&i| fuel > 0 && !crate::base::is_base(i) && matches!(decl(level::item_mask(i).0).kind, Kind::Def(..)) && tr.open.is_some_and(|o| o.contains(&i)));
        let below = open.and_then(|i| tr.apart(|t| {
            let ((c, ls), sig) = (t.own(i), t.sig(i));
            let ty = t.cx.const_type(c, ls);
            let (xs, _) = t.open_sig(ty, &sig);
            let v = t.cx.const_value(c, ls).unwrap();
            let b = t.cx.beta(v, &xs);
            let (code, mut r) = (t.code(b), vec![]);
            code_names(t, &[code], &mut r, fuel - 1);
            (r, t.l.used.clone())
        }).ok());
        match below { Some((r, used)) => { for n in r { if !named.contains(&n) { named.push(n) } } tr.l.used.extend(used.into_iter().filter(|u| u.1 == "coded")) } None => if !named.contains(&g) { named.push(g) } }
    }
}



// The second translation

fn sparse(c: Name) -> bool { show(c).rsplit('.').next().unwrap().starts_with("_sparseCasesOn") }
/// A matcher whose value is cases alone, down to its alternatives; with some: also cases with a default.
fn simple(c: Name, some: bool) -> bool {
    static KNOWN: LazyLock<RwLock<Map<(Name, bool), bool>>> = LazyLock::new(Default::default);
    if let Some(&r) = KNOWN.read().unwrap().get(&(c, some)) { return r }
    fn go(cx: &Cx, mut e: E, some: bool) -> bool {
        while let Lam(_, b) = cx.n(e) { e = b }
        let (h, xs) = cx.spine(e);
        let Const(k, _) = cx.n(h) else { return matches!(cx.n(h), Var(_)) };
        if env().casts.contains(&k) { return xs.last().is_some_and(|&x| go(cx, x, some)) }
        if matches!(show(k), "False.elim" | "absurd" | "Empty.elim" | "PEmpty.elim" | "False.casesOn" | "Empty.casesOn" | "PEmpty.casesOn") { return true }
        let n = env().binders(decl(k).ty).len();
        let Some(i) = show(k).strip_suffix(".casesOn").and_then(find).and_then(|t| if let Kind::Ind(i) = &decl(t).kind { Some(i) } else { None }) else {
            let from = env().binders(decl(k).ty).iter().position(|b| show(b.0) == "t");
            return some && sparse(k) && xs.len() >= n && from.is_some_and(|f| xs[f + 1..n].iter().all(|&x| go(cx, x, some)));
        };
        (some || i.indices == 0) && xs.len() >= n && xs[n - i.ctors.len()..n].iter().all(|&x| go(cx, x, some))
    }
    let mut cx = Cx::default();
    cx.begin(10_000_000);
    let ls: Vec<L> = decl(c).levels.iter().map(|&u| cx.lmk(LN::Param(u))).collect();
    let ls = cx.levels(&ls);
    let Kind::Def(..) = decl(c).kind else { return false };
    // the value after decast.rs has taken its casts out
    let v = attempt(|| cx.const_value(c, ls)).ok().flatten();
    let r = v.is_some_and(|v| go(&cx, v, some));
    KNOWN.write().unwrap().insert((c, some), r);
    r
}
/// A matcher with a default.
pub fn has_default(k: Name) -> bool { decl(k).matcher && !simple(k, false) && simple(k, true) && !matches!(decl(k).kind, Kind::Def(w, _) if env().constants(w).iter().any(|k| env().casts.contains(k))) }
fn lams(cx: &Cx, mut e: E) -> usize { let mut n = 0; while let Lam(_, b) = cx.n(e) { e = b; n += 1 } n }
fn by(tr: &mut Tr, e: E, want: Want) -> A { match want { Want::Val => tr.val(e), Want::Ty => tr.ty(e), Want::Code => tr.code(e) } }
/// An alternative at its arguments, which take its names.
pub fn alternative(tr: &mut Tr, h: E, xs: &[E], want: Want) -> A {
    let (e, whole) = (alternative_at(tr, h, xs), tr.cx.apps(h, xs));
    in_place(tr, e, whole, want)
}
/// e for the term that unfolds to it, at that term's type.
fn in_place(tr: &mut Tr, e: E, whole: E, want: Want) -> A { if want == Want::Val { let t = tr.cx.infer(whole); tr.data_arg(e, t) } else { by(tr, e, want) } }
pub fn alternative_at(tr: &mut Tr, h: E, xs: &[E]) -> E {
    let LetLocal(_, _, i) = tr.cx.n(h) else { unreachable!() };
    let v = tr.cx.lets[i as usize].0;
    let mut b = v;
    for &x in xs {
        let Lam(_, r) = tr.cx.n(b) else { break };
        if let (Local(..), Some(&(n, _)), false) = (tr.cx.n(x), tr.cx.binder.get(&b), tr.l.vars.contains_key(&(x, false))) { if !show(n).starts_with('_') && !show(n).contains("._@.") { tr.l.hints.insert(x, n); } }
        b = r;
    }
    tr.cx.beta(v, xs)
}
pub fn inline(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], want: Want) -> Option<A> {
    let d = decl(c);
    let second = tr.l.rec.on && !tr.l.in_proof;
    match &d.kind {
        Kind::Ctor { ind, params, fields, .. } => {
            let Kind::Ind(i) = &decl(*ind).kind else { return None };
            if !i.structure_like() || xs.len() != params + fields { return None }
            let (u, sig) = tr.use_sig(c, ls);
            let laws = matches!(sig.res, Res::Proof(s) if tr.shape(s) == Shape::Rec) && *fields > 1 && !u.uniform && sig.params.iter().skip(*params).all(|p| matches!(p.kind, PK::Proof(_))) && crate::base::all(*ind).is_empty();
            if sig.res != Res::Data && !laws || sig.params.len() != xs.len() { return None }
            let g = tr.global(&u, "main");
            let AN::Global(g, _) = tr.l.o.n(g) else { return None };
            if !tr.l.in_proof && i.fields.is_some() { for k in 0..*fields { if let PK::Proof(_) = sig.params[params + k].kind { if decl(*ind).class || *fields > 2 { tr.l.rec.laws.insert(xs[params + k]); } if !tr.l.rec.label.contains_key(&xs[params + k]) { tr.l.rec.label.insert(xs[params + k], crate::names::field(*ind, k)); } } } }
            if !tr.l.rec.mks.contains_key(&g) {
                let t = tr.use_sig(*ind, ls).0.item;
                if crate::base::is_base(t) && crate::base::row(t, "fields").is_none() || crate::base::made(t).is_some() { return None }
                let labels = (0..*fields).map(|k| crate::base::field_label(t, k)).collect();
                tr.l.rec.mks.insert(g, (Arc::new(labels), xs.len() + sig.takes.iter().filter(|&&k| k).count()));
            }
            None
        }
        Kind::Def(..) if second => {
            let e = unfold_cases(tr, c, ls, xs, false)?;
            guarded(tr, |tr| {
                if !d.matcher { let (h, zs) = tr.cx.spine(e); let Const(r, l) = tr.cx.n(h) else { return None }; let Kind::Rec(d) = &decl(r).kind else { return None }; recursor(tr, r, d, l, &zs, want) } else { Some(by(tr, e, want)) }
            })
        }
        Kind::Rec(r) if second => guarded(tr, |tr| recursor(tr, c, r, ls, xs, want)),
        _ => None,
    }
}
fn uncast(cx: &mut Cx, e: E, seen: &mut Map<E, E>) -> E {
    if let Some(&r) = seen.get(&e) { return r }
    let (h, xs) = cx.spine(e);
    let r = match cx.n(h) {
        Const(k, _) if env().casts.contains(&k) && xs.len() >= env().binders(decl(k).ty).len() => {
            let n = env().binders(decl(k).ty).len();
            let ys: Vec<E> = xs[n - 1..].iter().map(|&x| uncast(cx, x, seen)).collect();
            cx.apps(ys[0], &ys[1..])
        }
        _ => { let m = cx.n(e).map(|x, _| uncast(cx, x, seen)); cx.remk(e, m) }
    };
    seen.insert(e, r);
    r
}
/// r is the constructor c at xs.
pub fn made(tr: &mut Tr, c: Name, xs: &[E], r: A) {
    let Kind::Ctor { ind, params, fields, .. } = decl(c).kind else { return };
    if tr.l.in_proof || fields < 3 || xs.len() != params + fields { return }
    let from: Vec<Option<E>> = (0..fields).map(|k| {
        let (h, ys) = tr.cx.spine(xs[params + k]);
        match tr.cx.n(h) { Proj(s, j, x) if s == ind && j as usize == k && ys.is_empty() => Some(x), Const(p, _) if decl(p).proj.is_some_and(|p| p.ctor == c && p.index == k && ys.len() == p.params + 1) => ys.last().copied(), _ => None }
    }).collect();
    let count = |x: E| from.iter().filter(|y| **y == Some(x)).count();
    let Some(x) = from.iter().flatten().copied().max_by_key(|&x| count(x)).filter(|&x| count(x) > 1) else { return };
    let m = tr.cx.mark();
    let w = { let t = tr.cx.infer(x); tr.cx.whnf(t) };
    let (t, u) = (tr.cx.spine(w).1, &xs[..params]);
    let same = t.len() == params && t.iter().zip(u).all(|(&a, &b)| tr.soft(a, b));
    let needs = tr.cx.take(m);
    let same = same && !tr.is_hoisted(needs);
    if same { let v = tr.val(x); tr.l.rec.updates.push((r, Arc::new(from.iter().map(|y| *y == Some(x)).collect()), v)) }
}
/// A whole use of casesOn, recOn or a simple matcher, unfolded.
pub fn unfold_cases(tr: &mut Tr, c: Name, ls: Ls, xs: &[E], some: bool) -> Option<E> {
    let d = decl(c);
    let last = show(c).rsplit('.').next().unwrap();
    let cases = d.aux_rec && matches!(last, "casesOn" | "recOn") || some && sparse(c);
    let whole = if d.matcher { crate::wf::whole_cases(tr, c, ls) } else { None };
    if !(cases || d.matcher && simple(c, some) || whole.is_some()) || !crate::base::all(c).is_empty() { return None }
    let mut v = whole.or_else(|| tr.cx.const_value(c, ls))?;
    let n = lams(&tr.cx, v);
    if xs.len() < n { return None }
    // a match on a sealed type: under the line of a shut definition it needs no casts
    if let Kind::Def(raw, _) = d.kind { if !cases && env().constants(raw).iter().any(|k| env().casts.contains(k)) { if !tr.l.rec.shut || !tr.l.rec.on { return None } v = uncast(&mut tr.cx, v, &mut Map::default()) } }
    let mut ys = xs.to_vec();
    if !cases {
        // the alternatives are the last written parameters whose types end in the motive
        let t = tr.cx.const_type(c, ls);
        let (ps, r) = tr.cx.open_pis(t, 1, n);
        let (motive, top) = (tr.cx.head(r), tr.cx.above(xs));
        for k in 0..ps.len() {
            let (_, end) = { let t = tr.cx.local_type(ps[k]); tr.cx.open_pis(t, n as u32 + 1, usize::MAX) };
            if tr.cx.head(end) != motive || !matches!(tr.cx.n(xs[k]), Lam(..)) { continue }
            let t = tr.cx.local_type(ps[k]);
            let t = tr.cx.subst(t, &ps[..k], &xs[..k]);
            ys[k] = tr.cx.let_local(top, t, xs[k], ALT);
        }
    }
    Some(tr.cx.beta(v, &ys))
}
fn guarded(tr: &mut Tr, f: impl FnOnce(&mut Tr) -> Option<A>) -> Option<A> {
    let (m, mode) = (tr.cx.mark(), tr.cx.k.mode);
    let r = match attempt(|| f(tr)) {
        Ok(r) => r,
        Err(x) if matches!(x.kind, "deep" | "steps" | "too-large") => std::panic::resume_unwind(Box::new(x)),
        Err(_) => { (tr.l.in_proof, tr.cx.k.mode) = (false, mode); None }
    };
    // what the first translation left sealed stays so
    let r = r.filter(|_| { let t = tr.cx.squash(m); !tr.cx.shut_names(t).iter().any(|&c| sealed(c) && !tr.l.rec.opened.contains(&c) && (!tr.l.rec.shut || crate::pretty::flex(&crate::base::item_name(c, "main")))) });
    if r.is_none() { tr.cx.drop_to(m) }
    r
}
pub fn con_name(tr: &mut Tr, k: Name, item: ItemId) -> Option<String> {
    Some(match show(k) {
        "Nat.zero" => "zero".into(), "Nat.succ" => "suc".into(), "Bool.false" => "false".into(), "Bool.true" => "true".into(),
        "Int.ofNat" | "Int.negSucc" if env().shut_rec.is_some() => return None,
        "Int.ofNat" => "Int-of_nat".into(), "Int.negSucc" => "Int-neg_succ".into(),
        _ => { if crate::base::is_base(item) { return None } let n = tr.name(item, "con"); if tr.l.rec.on { crate::note::pattern(tr, &n).map_or(n, String::from) } else { n } }
    })
}
/// For each field of the constructor: does its type end in the constructor's type?
fn recursive(tr: &mut Tr, k: Name, ls: Ls) -> Vec<bool> {
    let Kind::Ctor { ind, params, .. } = decl(k).kind else { unreachable!() };
    let t = tr.cx.const_type(k, ls);
    let (xs, _) = tr.cx.open_pis(t, 1, usize::MAX);
    xs[params..].iter().map(|&x| {
        let mut t = tr.cx.local_type(x);
        for k in 1..4 { t = tr.cx.open_pis(t, 1000 * k, usize::MAX).1; if tr.cx.head_const(t) == Some(ind) { return true } t = tr.cx.quiet(|cx| cx.whnf(t)) }
        false
    }).collect()
}
/// Cases on a decision, as dite or ite.
fn conditional(tr: &mut Tr, d: &Rec, motive: E, minors: &[E], major: E, rest: &[E]) -> Option<E> {
    if show(d.ind) != "Bool" || matches!(show(level::item_mask(tr.l.item).0), "dite" | "ite") { return None }
    let (Proj(s, 0, x), Proj(_, 1, y)) = (tr.cx.n(major), tr.cx.n(*rest.first()?)) else { return None };
    let Lam(_, m) = tr.cx.n(motive) else { return None };
    let Pi(_, t) = tr.cx.n(m) else { return None };
    if show(s) != "Decidable" || x != y || tr.cx.loose(t) > 0 || decl(named("dite")).module > decl(level::item_mask(tr.l.item).0).module { return None }
    let w = tr.cx.quiet(|c| { let t = c.infer(x); c.whnf(t) });
    let App(_, p) = tr.cx.n(w) else { return None };
    let (l, no) = (tr.cx.sort_of(t), tr.cx.call("Not", &[], &[p]));
    let idle = |cx: &Cx, f: E| matches!(cx.n(f), Lam(_, b) if cx.loose(b) == 0);
    let e = if idle(&tr.cx, minors[0]) && idle(&tr.cx, minors[1]) {
        let [a, b] = [minors[1], minors[0]].map(|f| { let Lam(_, b) = tr.cx.n(f) else { unreachable!() }; b });
        tr.cx.call("ite", &[l], &[t, p, x, a, b])
    } else {
        let top = tr.cx.above(&[minors[0], minors[1], p]);
        let [a, b] = [(minors[1], p), (minors[0], no)].map(|(f, q)| {
            let h = tr.cx.local(top, q, DATA);
            let b = tr.cx.beta(f, &[h]);
            let r = tr.cx.bind(Lam, &[h], b);
            if let Some(&n) = env().ids.get("h") { tr.cx.binder.insert(r, (n, Bi::Explicit)); }
            r
        });
        tr.cx.call("dite", &[l], &[t, p, x, a, b])
    };
    Some(tr.cx.apps(e, &rest[1..]))
}
fn recursor(tr: &mut Tr, c: Name, d: &Rec, ls: Ls, xs: &[E], want: Want) -> Option<A> {
    if xs.len() <= d.major() || d.motives != 1 { return None }
    let Kind::Ind(i) = &decl(d.ind).kind else { return None };
    let (motive, minors, major, rest) = (xs[d.params], &xs[d.params + 1..][..d.minors], xs[d.major()], &xs[d.major() + 1..]);
    let mt = tr.cx.infer(major);
    let prop = tr.cx.is_prop(mt);
    let own = tr.cx.ls(ls);
    let tl = tr.cx.levels(&own[own.len() - decl(d.ind).levels.len()..]);
    if i.structure_like() {
        if crate::base::made(d.ind).is_some() && !crate::base::view(d.ind) { return None }
        let Kind::Ctor { fields, .. } = decl(i.ctors[0]).kind else { return None };
        if prop {
            let t = tr.cx.const_type(i.ctors[0], tl);
            let (ys, _) = tr.cx.open_pis(t, 1, usize::MAX);
            if !ys[d.params..].iter().all(|&y| { let t = tr.cx.local_type(y); tr.cx.is_prop(t) }) { return None }
        }
        let fs: Vec<E> = (0..fields).map(|k| tr.cx.mk(Proj(d.ind, k as u32, major))).collect();
        let (e, f) = (tr.cx.beta(minors[0], &[&fs[..], rest].concat()), tr.cx.mk(Const(c, ls)));
        let whole = tr.cx.apps(f, xs);
        return Some(in_place(tr, e, whole, want));
    }
    if prop || i.nested > 0 || i.all.len() > 1 { return None }
    if let Some(e) = conditional(tr, d, motive, minors, major, rest) { return Some(by(tr, e, want)) }
    let mut t = tr.cx.const_type(c, ls);
    let top = tr.cx.above(xs);
    let mut doms = vec![];
    for k in 0..=d.major() { let Pi(a, b) = tr.cx.n(t) else { return None }; doms.push(tr.cx.inst(a, &xs[..k])); t = b }
    let result = tr.cx.inst(t, &xs[..=d.major()]);
    let (ys, _) = crate::ind::open_tagged(tr, doms[d.params], usize::MAX, top, &mut |tr, _, a| tr.first_tag(a));
    if let Some(n) = { let mut b = motive; for _ in 1..ys.len() { if let Lam(_, r) = tr.cx.n(b) { b = r } } tr.cx.binder.get(&b).copied() } { if matches!(tr.cx.n(motive), Lam(..)) { tr.l.hints.insert(*ys.last().unwrap(), n.0); } }
    let goal = tr.cx.beta(motive, &ys);
    let constant = d.indices == 0 && tr.cx.level(goal) < top;
    let (m, vs) = (tr.ty(goal), ys.iter().map(|&y| tr.v(y, false)).collect::<Vec<V>>());
    let m = tr.l.o.lams(&vs, m);
    let mut cases = vec![];
    for (j, &k) in i.ctors.iter().enumerate() {
        let (u, s) = tr.use_sig(k, tl);
        let Kind::Ctor { fields: n, .. } = decl(k).kind else { return None };
        let name = con_name(tr, k, u.item)?;
        let ty = doms[d.params + 1 + j];
        // the hypotheses come behind the fields; a field is recursive if its type ends in the type
        let recs = recursive(tr, k, tl);
        let (zs, _) = crate::ind::open_tagged(tr, ty, n, top, &mut |_, f, _| if let PK::Proof(h) = s.params[d.params + f].kind { proof_tag(h) } else { DATA });
        let all = n + recs.iter().filter(|&&r| r).count();
        let tags: Vec<u32> = zs.iter().map(|&z| tr.cx.tag(z)).collect();
        let (zs, end) = crate::ind::open_tagged(tr, ty, all, top, &mut |_, f, _| tags.get(f).copied().unwrap_or(DATA));
        if zs.len() != all || matches!(tr.cx.n(end), Pi(..)) && tr.cx.head(end) == end && false { return None }
        let mut b = minors[j];
        for &z in &zs { let Lam(_, r) = tr.cx.n(b) else { break }; if let (Some(&(h, _)), false) = (tr.cx.binder.get(&b), tr.l.vars.contains_key(&(z, false))) { if !show(h).contains("._@.") { tr.l.hints.insert(z, h); } } b = r }
        let e = tr.cx.beta(minors[j], &zs);
        let body = tr.data_arg(e, end);
        let (mut vs, mut shape, mut h) = (vec![], String::new(), n);
        for f in 0..n {
            vs.push(tr.v(zs[f], false));
            if recs[f] { vs.push(tr.v(zs[h], false)); h += 1; shape.push_str("rh") } else { shape.push('x') }
        }
        let f = tr.l.o.global(&name, "");
        cases.push(tr.l.o.case(f, &shape, &vs, body));
    }
    let plain = |o: &Out, c: A| { let AN::Case(_, s, mut b) = o.n(c) else { unreachable!() }; let mut vs = vec![]; for _ in 0..o.text(s).len() { let AN::Lam(v, r) = o.n(b) else { unreachable!() }; vs.push(v); b = r } let free = o.variables(&[b]); (!o.text(s).contains('r') && !vs.iter().any(|v| free.contains(v))).then_some(b) };
    let bodies: Vec<Option<A>> = cases.iter().map(|&c| plain(&tr.l.o, c)).collect();
    if let Some(b) = bodies.iter().flatten().copied().max_by_key(|b| bodies.iter().filter(|x| **x == Some(*b)).count()).filter(|b| bodies.iter().filter(|x| **x == Some(*b)).count() > 1 && cases.len() > 2) {
        cases = cases.iter().zip(&bodies).filter(|x| *x.1 != Some(b)).map(|x| *x.0).collect();
        let any = tr.l.o.global("_", "");
        cases.push(tr.l.o.case(any, "", &[], b));
    }
    let mut x = tr.data_arg(major, doms[d.major()]);
    if !tr.l.o.inferable(x) || matches!(tr.l.o.n(x), AN::Global(g, _) if crate::names::is_ctor(tr.l.o.text(g))) { let u = tr.ty(doms[d.major()]); x = tr.l.o.mk(AN::Ann(u, x)) }
    if constant { let AN::Lam(v, _) = tr.l.o.n(m) else { unreachable!() }; tr.l.rec.plain.insert(v); }
    let r = tr.l.o.elim(x, &[m], &cases);
    let r = tr.first_apply(r, result, rest);
    Some(tr.unbundle(r, want))
}

/// Literals and bare elims where the type is known.
struct Tidy<'a> { o: &'a mut Out, m: &'a Memo, seen: Map<(A, bool), A>, update: bool, from: Map<A, (Arc<Vec<bool>>, A)> }
impl Tidy<'_> {
    fn list(&mut self, l: List, checked: bool) -> List { let xs: Vec<A> = self.o.lists[l as usize].clone().into_iter().map(|x| self.go(x, checked)).collect(); self.o.list(&xs) }
    fn go(&mut self, a: A, checked: bool) -> A {
        if a == NONE { return a }
        if let Some(&r) = self.seen.get(&(a, checked)) { return r }
        deep();
        let n = match self.o.n(a) {
            AN::App(..) | AN::Named(..) | AN::Global(..) => {
                let (mut h, mut xs) = (a, vec![]);
                loop { match self.o.n(h) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); h = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); h = f } _ => break } }
                xs.reverse();
                let r = 'r: {
                    if let AN::Global(g, l) = self.o.n(h) {
                        if let (true, Some((labels, n))) = (checked, self.m.mks.get(&g)) {
                            if *n == xs.len() {
                                let ys: Vec<A> = xs[n - labels.len()..].iter().map(|x| self.go(x.2, true)).collect();
                                if labels.first().is_some_and(|l| l == "0") { break 'r self.o.tuple(&ys) }
                                if let (true, Some((from, x))) = (self.update, self.from.get(&a).cloned()) {
                                    let (x, rest): (A, Vec<usize>) = (self.go(x, false), (0..ys.len()).filter(|&k| !from[k]).collect());
                                    if rest.is_empty() { break 'r x }
                                    let ls: Vec<Sym> = std::iter::once("\u{1}").chain(rest.iter().map(|&k| &labels[k][..])).map(|l| self.o.sym(l)).collect();
                                    let zs: Vec<A> = std::iter::once(x).chain(rest.iter().map(|&k| ys[k])).collect();
                                    let (ls, zs) = (self.o.list(&ls), self.o.list(&zs));
                                    break 'r self.o.mk(AN::Record(ls, zs));
                                }
                                let ls: Vec<Sym> = labels.iter().map(|l| self.o.sym(l)).collect();
                                let (ls, ys) = (self.o.list(&ls), self.o.list(&ys));
                                break 'r self.o.mk(AN::Record(ls, ys));
                            }
                        }
                        let to = match self.o.text(g) { "Π_coded'" => Some(("Π_coded", "α{ β{ a⦃ b⦃")), "Σ_coded'" => Some(("Σ_coded", "α{ β{ a⦃ b⦃")), "El-coded'" => Some(("El-coded", "p{")), _ => None };
                        if let Some((name, bs)) = to.filter(|t| t.1.split(' ').count() == xs.len()) {
                            let l = self.o.text(l).to_string();
