// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Notation: terms of out.rs are written by the rows of base/notation/TrNote.lean. A row is a Lean abbrev, whose translated body is the pattern.
use crate::big::Big;
use crate::env::*;
use crate::level::{self, ItemId};
use crate::out::*;
use crate::sig::*;
use crate::term::{N::*, E, LN};
use crate::tr::*;
use crate::util::*;
use std::sync::{Arc, LazyLock, OnceLock, RwLock};

type Fix = Option<(char, u16)>;
#[derive(Default)]
pub struct Row { lean: String, rule: bool, main: String, form: String, fix: [Fix; 2], home: [String; 2], also: bool, /** 1 to 4: the flags checked, cat, after and shown */ checked: u8, num: Option<String>, lit: Option<String>, head: Vec<String>, late: Option<String>, var: Option<String>, levels: bool, wrap: Vec<String>, pattern: bool, soft: bool, el: bool, pub never: bool, first: bool, novar: Option<String> }
static ROWS: OnceLock<Vec<Row>> = OnceLock::new();
static BY: OnceLock<Map<Name, usize>> = OnceLock::new();
static FIX: OnceLock<Map<String, (char, u16)>> = OnceLock::new();
fn rows() -> &'static [Row] { ROWS.get().map_or(&[], |r| &r[..]) }
pub fn row(c: Name) -> Option<&'static Row> { BY.get()?.get(&c).map(|&k| &rows()[k]) }
/// Reads the rows, and joins their constants to the dump where it has all that they name.
pub fn join(env: &mut Env, base: &str) {
    let (mut rs, mut fix) = (vec![], Map::default());
    let own = std::fs::read_to_string(format!("{base}/../src/Base/Notation.antt")).unwrap_or_default();
    let table = std::fs::read_to_string(format!("{base}/../NAMES.tsv")).unwrap_or_default();
    let text = std::fs::read_to_string(format!("{base}/TrNote.lean")).unwrap();
    for l in text.lines().skip_while(|l| !l.starts_with("end TrMeta")) {
        let rule = l.starts_with("rule ");
        if !rule && !l.starts_with("note ") { continue }
        let q: Vec<&str> = l.splitn(3, '"').collect();
        let w: Vec<&str> = q[1].split(' ').collect();
        let twin = |c: &str| table.lines().any(|l| l.strip_prefix(c).is_some_and(|l| l.starts_with("\tgeneric\ttwin")));
        if w.iter().any(|x| x.strip_prefix("twin=").is_some_and(|c| !twin(c)) || x.strip_prefix("alone=").is_some_and(twin)) { continue }
        let mut r = Row { lean: format!("{}.{}", if rule { "TrRw" } else { "TrNote" }, q[0][5..].trim()), rule, ..Default::default() };
        if !rule {
            let f = |s: &str| if s == "-" { None } else { Some((s.chars().next().unwrap(), s[1..].parse::<u16>().unwrap())) };
            let (a, b) = w[2].split_once('/').unwrap_or((w[2], w[2]));
            (r.main, r.form, r.fix) = (w[0].into(), if w[1] == "-" { "" } else { w[1] }.into(), [f(a), f(b)]);
            for (n, x) in [(&r.main, r.fix[0]), (&r.form, r.fix[1])] { if let Some(x) = x { fix.insert(n.clone(), x); } }
        }
        for x in &w[if rule { 0 } else { 3 }..] {
            if let Some(h) = x.strip_prefix('@') { let (a, b) = h.split_once('/').unwrap_or((h, h)); r.home = [a.into(), b.into()] }
            else if let Some(v) = x.strip_prefix("num=") { r.num = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("lit=") { r.lit = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("head=") { r.head = v.split(',').map(String::from).collect() }
            else if let Some(v) = x.strip_prefix("late=") { r.late = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("var=") { r.var = Some(v.into()) }
            else if let Some(v) = x.strip_prefix("wrap=") { r.wrap = v.split(',').map(String::from).collect() }
            else if *x == "levels" { r.levels = true }
            else if *x == "pattern" { r.pattern = true }
            else if *x == "soft" { r.soft = true }
            else if *x == "el" { r.el = true }
            else if *x == "never" { r.never = true }
            else if *x == "first" { r.first = true }
            else if let Some(v) = x.strip_prefix("novar=") { r.novar = Some(v.into()) }
            else if *x == "also" { r.also = true } else if *x == "checked" { r.checked = 1 } else if *x == "cat" { r.checked = 2 } else if *x == "after" { r.checked = 3 } else if *x == "shown" { r.checked = 4 }
        }
        rs.push(r);
    }
    let want: Vec<(&str, bool)> = rs.iter().map(|r| (&r.lean[..], !r.rule && !r.also && r.home[0].is_empty())).collect();
    env.join_notes(&format!("{base}/TrNote.dump"), &want);
    for (n, x) in [("◌≐◌", ('n', 4)), ("◌≭◌", ('n', 4)), ("◌⟺◌", ('n', 0)), ("◌≡◌", ('n', 4)), ("◌≢◌", ('n', 4)), ("¬◌", ('n', 3)), ("◌∨₁◌", ('r', 1)), ("◌⊎◌", ('r', 1)), ("◌↔◌", ('n', 0)), ("◌∙◌", ('r', 30))] { fix.insert(n.into(), x); }
    for o in ["≤", "<", "≥", ">", "∣", "⊆ₗ", "⊂ₗ"] { fix.insert(format!("◌{o}◌"), ('n', 50)); fix.insert(format!("◌{o}ᵖ◌"), ('n', 50)); }
    for l in own.lines() { if let Some((k, rest)) = l.split_once(' ').filter(|x| x.0.starts_with("infix")) { let mut w = rest.split(' '); let p = w.next().unwrap().parse().unwrap(); for x in w { fix.insert(x.into(), (k.chars().nth(5).unwrap_or('n'), p)); } } }
    let _ = BY.set(rs.iter().enumerate().filter_map(|(k, r)| Some((env.ids.get(&r.lean).copied().filter(|&c| env.decls[c as usize].is_some())?, k))).collect());
    let _ = FIX.set(fix);
    let _ = ROWS.set(rs);
}
pub fn fixity(s: &str) -> Fix { FIX.get()?.get(s).copied() }
/// The line that stands before the declaration of s.
pub fn fixity_line(s: &str) -> Option<String> { let (a, p) = fixity(s)?; Some(format!("{} {p} {s}\n", match a { 'l' => "infixl", 'r' => "infixr", _ => "infix" })) }
/// For names.rs: each name of the table, its constant, whether it is the constant's own, and its module if the base has it.
pub fn names() -> Vec<(&'static str, Option<Name>, bool, &'static str)> {
    let mut v = vec![("◌≐◌", None, false, "ml.Base.Logic"), ("◌≭◌", None, false, "ml.Base.Logic"), ("◌⟺◌", None, false, "ml.Base.Logic"), ("ℕ#", None, false, "ml.Base.Notation"), ("⟨◌⟩", None, false, "ml.Base.Codes"), ("⟦◌⟧", None, false, "ml.Base.Notation"), ("CoeFun", None, false, "ml.Base.Notation"), ("↥◌", None, false, "ml.Base.Notation"), ("CoeSort", None, false, "ml.Base.Notation"),
        ("∃", None, false, "ml.Base.Logic"), ("↥₁◌", None, false, "ml.Base.Notation"), ("CoeType", None, false, "ml.Base.Notation"), ("⇓", None, false, "ml.Base.Notation"), ("⇑", None, false, "ml.Base.Notation"), ("Unwrap", None, false, "ml.Base.Notation"), ("Wrap", None, false, "ml.Base.Notation")];
    for x in "∀₂ᵖ ∀₃ᵖ ∀₄ᵖ ∀₅ᵖ ∀₆ᵖ ∃₂ᵖ ∃₃ᵖ ∃₄ᵖ ∃₂ ∃₃ ∃₄".split(' ') { v.push((x, None, false, "ml.Base.Logic")) }
    if rows().is_empty() { return vec![] }
    for r in rows() { if r.rule { continue } let c = find(&r.lean).filter(|_| !r.also); v.push((&r.main, c, true, &r.home[0])); if !r.form.is_empty() { v.push((&r.form, c, false, &r.home[1])) } }
    v
}
pub fn name(item: ItemId, part: &str) -> Option<String> {
    let r = row(item)?;
    match part { "main" | "code" => Some(r.main.clone()), "form" => Some(r.form.clone()), _ => None }
}
pub fn is_pattern(name: &str) -> bool { crate::names::names().constant(name).and_then(row).is_some_and(|r| r.pattern) }
/// antt's own name for a constructor.
pub fn own(con: &str) -> Option<&'static str> { row(*RULES.get()?.cons.get(con)?).filter(|r| !r.home[0].is_empty()).map(|r| &r.main[..]) }
/// The notation for a constructor, where the item that is being written may use it.
pub fn pattern(tr: &mut Tr, con: &str) -> Option<&'static str> {
    let rs = RULES.get()?;
    let &c = rs.cons.get(con)?;
    if let Some(x) = own(con) { return Some(x) }
    if rs.pos[c as usize] >= rs.pos[level::item_mask(tr.l.item).0 as usize] { return None }
    tr.l.used.insert((c, "main"));
    Some(&row(c)?.main)
}
/// The slots of a row's constant.
pub fn slots(tr: &mut Tr, item: ItemId, row: &Row) -> Vec<Slot> {
    let (c, ls) = tr.own(item);
    let sig = tr.sig(item);
    let t = tr.cx.const_type(c, ls);
    let (xs, r) = tr.open_sig(t, &sig);
    let mut binders = tr.binders(&xs, &sig, &sig.takes, false);
    if let Some(k) = row.late.as_ref().and_then(|n| binders.iter().position(|b| b.name == *n)) {
        binders[k].mode = Mode::Implicit;
        let (x, at) = (tr.l.o.var(binders[k].var), binders.iter().position(|b| b.mode == Mode::Explicit).unwrap() + 1);
        let (ty, var) = (tr.l.o.raw("i$, [ 1 = 1 ↦ $ ]", &[binders[k].ty, x]), tr.l.o.new_var("by", 999));
        binders.insert(at, Binder { mode: Mode::Explicit, name: "by".into(), var, ty });
    }
    if row.home[0].is_empty() && !row.rule {
        let told = told(&tr.l.o, binders.iter().filter(|b| b.mode == Mode::Explicit).map(|b| b.ty).collect());
        for b in &mut binders { if b.mode == Mode::Inst && told.contains(&b.var) { b.mode = Mode::Implicit } }
    }
    let slot = |name: &str, result, body| Slot { name: name.into(), lean: show(c).into(), kind: "def", levels: level::level_params(item), binders: binders.clone(), result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 };
    if row.rule {
        let ys = tr.cx.spine(r).1;
        let (a, b) = if let Sort(_) = tr.cx.n(ys[0]) { (tr.ty(ys[1]), tr.ty(ys[2])) } else { (tr.val(ys[1]), tr.val(ys[2])) };
        return vec![slot("", a, b)];
    }
    let v = tr.cx.const_value(c, ls).unwrap();
    let b = tr.cx.beta(v, &xs);
    // the row's own type knows nothing of seal.rs
    let t = tr.cx.infer(b);
    let (mut todo, mut seen, mut r) = (vec![t], Set::default(), r);
    while let Some(e) = todo.pop() { if seen.insert(e) { if matches!(tr.cx.n(e), Const(k, _) if env().casts.contains(&k)) { r = t } tr.cx.n(e).map(|x, _| { todo.push(x); x }); } }
    let result = tr.result(r, sig.res);
    let body = if sig.res == Res::Former { tr.ty(b) } else { tr.data_arg(b, r) };
    let body = if row.pattern && RULES.get().is_some() {
        let k = tr.name(tr.cx.head_const(b).unwrap(), "con");
        let vs: Vec<A> = binders.iter().filter(|x| x.mode == Mode::Explicit).map(|x| tr.l.o.var(x.var)).collect();
        tr.l.o.call(&k, "", &vs)
    } else { body };
    let mut out = vec![slot(&row.main, result, body)];
    if sig.res == Res::Pred && !row.form.is_empty() {
        let s = tr.shape_of(b, Style::Native, false);
        let (l, f) = (tr.form_lev(s, b), tr.form_ty(s, b));
        let u = tr.l.o.univ(&l);
        out.push(slot(&row.form, u, f))
    }
    out
}

enum Pat { Var(usize), Bound(V), Global(String, Vec<String>), App(Box<Pat>, Box<Pat>), Named(Box<Pat>, Mode, String, Box<Pat>), Lam(V, String, Box<Pat>), Pi(V, String, Box<Pat>, Box<Pat>), Sigma(V, String, Box<Pat>, Box<Pat>),
    Proj(Box<Pat>, String), Univ(String), Nat(Big) }
impl Pat {
    fn count(&self, i: usize) -> usize {
        match self { Pat::Var(j) => (*j == i) as usize, Pat::App(a, b) | Pat::Named(a, _, _, b) | Pat::Pi(_, _, a, b) | Pat::Sigma(_, _, a, b) => a.count(i) + b.count(i), Pat::Lam(_, _, a) | Pat::Proj(a, _) => a.count(i), _ => 0 }
    }
    fn has(&self, v: V) -> bool {
        match self { Pat::Bound(w) => *w == v, Pat::App(a, b) | Pat::Named(a, _, _, b) | Pat::Pi(_, _, a, b) | Pat::Sigma(_, _, a, b) => a.has(v) || b.has(v), Pat::Lam(_, _, a) | Pat::Proj(a, _) => a.has(v), _ => false }
    }
    fn spine(&self) -> (&Pat, Vec<(Mode, &str, &Pat)>) {
        let (mut h, mut xs) = (self, vec![]);
        loop { match h { Pat::App(f, x) => { xs.push((Mode::Explicit, "", &**x)); h = f } Pat::Named(f, m, l, x) => { xs.push((*m, &l[..], &**x)); h = f } _ => break } }
        xs.reverse();
        (h, xs)
    }
}
fn pat(o: &Out, vars: &[V], a: A) -> Pat {
    let go = |a| Box::new(pat(o, vars, a));
    let hint = |v: V| o.text(o.vars[v as usize].hint).to_string();
    match o.n(a) {
        AN::Var(v) => vars.iter().position(|&w| w == v).map_or(Pat::Bound(v), Pat::Var),
        AN::Global(g, l) => Pat::Global(o.text(g).into(), o.text(l).split(", ").filter(|x| !x.is_empty()).map(String::from).collect()),
        AN::App(f, x) => Pat::App(go(f), go(x)),
        AN::Named(f, m, l, x) => Pat::Named(go(f), m, o.text(l).into(), go(x)),
        AN::Lam(v, b) => match *go(b) { Pat::App(f, x) if matches!(*x, Pat::Bound(w) if w == v) && !f.has(v) => *f, b => Pat::Lam(v, hint(v), Box::new(b)) },
        AN::Pi(_, v, t, b) => Pat::Pi(v, hint(v), go(t), go(b)),
        AN::Sigma(v, t, b) => Pat::Sigma(v, hint(v), go(t), go(b)),
        AN::Proj(x, l) => Pat::Proj(go(x), o.text(l).into()),
        AN::Univ(l) => Pat::Univ(o.text(l).into()),
        AN::Nat(k) => Pat::Nat(o.nats[k as usize].clone()),
        AN::Ann(_, e) => pat(o, vars, e),
        n => crate::fail!("note", "no pattern of {n:?}"),
    }
}
struct Rule { lhs: Pat, rhs: Pat, vars: Vec<String>, levels: Vec<String>, need: usize, num: Option<usize>, lit: Option<usize>, checked: u8, head: Option<(usize, Vec<String>)>,
    /** the constant with the slot, and its place */ item: Option<ItemId>, pos: u32, lenient: bool, var: Option<usize>, novar: Option<usize>, strict: bool, soft: bool, /** the structure of each variable */ kinds: Vec<Option<Name>>, /** an instance that must stand as it is */ must: String, /** the type at which the instance is looked up, and the cast */ at: String, cast: Option<bool>, /** a variable and its type */ wrap: Vec<(usize, Pat)> }
#[derive(Default)]
struct Rules { by: Map<String, Vec<Rule>>, /** for λs, by the head of the body */ lams: Map<String, Vec<Rule>>, /** for the λs beside an instance of ConcreteCategory */ family: Map<String, Vec<Rule>>, pos: Vec<u32>, ops: Set<String>, funlike: [String; 6], cons: Map<String, Name>, /** PProd is × */ pairs: bool, /** Lean's names for Prim's */ unit: [String; 2] }
static RULES: OnceLock<Rules> = OnceLock::new();
fn key(p: &Pat) -> Option<String> { match p.spine().0 { Pat::Global(g, _) => Some(g.clone()), Pat::Proj(_, l) => Some(format!(".{l}")), Pat::Lam(_, _, b) => Some(format!(".λ{}", key(b)?.trim_start_matches(".λ"))), _ => None } }
/// Makes the rules, and registers the slots.
pub fn init(open: &'static Set<ItemId>) {
    if RULES.get().is_some() { return }
    let mut rs = Rules { pos: vec![u32::MAX; env().names.len()], ..Default::default() };
    for (k, c) in crate::items::all_constants().into_iter().enumerate() { rs.pos[c as usize] = k as u32 }
    // the signatures that the rows need, on all threads
    let cs: Vec<Name> = rows().iter().filter_map(|r| find(&r.lean)).collect();
    parallel(crate::items::threads(), cs.len(), || { let mut t = Tr::new(); t.open = Some(open); t }, |t, k| { let _ = attempt(|| t.translate(cs[k], false)); });
    let mut tr = Tr::new();
    tr.open = Some(open);
    let own: Map<&str, Name> = names().into_iter().filter_map(|x| Some((x.0, x.1.filter(|_| x.3.is_empty())?))).collect();
    for row in rows() {
        let Some(c) = find(&row.lean).filter(|_| !row.never && (!row.pattern || row.home[0].is_empty())) else { continue };
        let r = attempt(|| {
            let d = tr.translate(c, false);
            if let Some(f) = d.fail { std::panic::panic_any(f) }
            let mut out = vec![];
            for s in &d.slots {
                let s = crate::inst::slot(&mut tr, s);
                if !row.rule && !row.also && row.home[0].is_empty() { crate::pretty::register(&tr.l.o, &s) }
                let Body::Term(b) = s.body else { unreachable!() };
                let (l, r) = if row.rule { (s.result, b) } else { 
                    let (f, mut bs) = (tr.l.o.global(&s.name, &if row.late.is_some() { String::new() } else { s.levels.join(", ") }), s.binders.clone());
                    if let Some(k) = row.late.as_ref().and_then(|n| bs.iter().position(|b| b.name == *n)) {
                        let x = bs.remove(k);
                        bs.iter_mut().find(|b| b.name == "by").unwrap().var = x.var;
                        let told = told(&tr.l.o, vec![x.ty]);
                        bs.retain(|b| b.mode != Mode::Implicit || !told.contains(&b.var));
                    }
                    (b, tr.at_vars(f, &bs))
                };
                let vars: Vec<V> = s.binders.iter().map(|b| b.var).collect();
                let (mut lhs, mut rhs) = (pat(&tr.l.o, &vars, l), pat(&tr.l.o, &vars, r));
                let at = |n: &str| s.binders.iter().position(|b| b.name.trim_end_matches('\'') == n);
                let (num, lit) = (row.num.as_ref().and_then(|n| at(n)), row.lit.as_ref().and_then(|n| at(n)));
                loop {
                    let (Pat::App(f, x), Pat::App(g, y)) = (&lhs, &rhs) else { break };
                    let (&Pat::Var(i), &Pat::Var(j)) = (&**x, &**y) else { break };
                    if i != j || f.count(i) + g.count(i) > 0 || num == Some(i) || lit == Some(i) || row.wrap.iter().chain(&row.var).any(|n| at(n) == Some(i)) { break }
                    let (Pat::App(f, _), Pat::App(g, _)) = (lhs, rhs) else { unreachable!() };
                    (lhs, rhs) = (*f, *g);
                }
                let left = rhs.spine().1.iter().filter(|x| x.0 == Mode::Explicit).count();
                let holes = s.name.matches('◌').count();
                let need = if row.home[0].is_empty() && (holes > 2 || left > 0 || row.fix[0].is_none()) { holes.saturating_sub(left) } else { 0 };
                let mut heads = vec![];
                fn globals<'a>(p: &'a Pat, r: &mut Vec<&'a str>) { let (h, xs) = p.spine(); if let Pat::Global(g, _) = h { r.push(g) } for x in xs { globals(x.2, r) } }
                globals(&rhs, &mut heads);
                let item = heads.iter().filter_map(|g| own.get(g).copied()).max_by_key(|&c| rs.pos[c as usize]);
                let lenient = !row.soft && lhs.spine().1.iter().any(|x| x.0 == Mode::Explicit && !matches!(x.2, Pat::Var(_) | Pat::Nat(_)));
                let kinds = vars.iter().map(|&v| { let x = tr.l.vars.iter().find(|(k, w)| **w == v && !k.1)?.0.0; let t = tr.cx.local_type(x); structure(&mut tr, t) }).collect();
                let head = row.head.first().map(|v| (at(v).unwrap(), row.head[1..].iter().filter_map(|n| find(n)).map(|c| crate::base::item_name(c, "main")).collect()));
                out.push(Rule { lhs, rhs, vars: s.binders.iter().map(|b| b.name.clone()).collect(), levels: s.levels.clone(), need, num, lit, checked: row.checked, head, item, pos: item.map_or(0, |c| rs.pos[c as usize]), lenient, var: row.var.as_ref().and_then(|n| at(n)), novar: row.novar.as_ref().and_then(|n| at(n)), strict: row.levels, soft: row.soft, kinds, must: String::new(), at: String::new(), cast: None,
                    wrap: row.wrap.iter().map(|n| { let k = at(n).unwrap(); (k, pat(&tr.l.o, &vars, s.binders[k].ty)) }).collect() });
            }
            out
        });
        match r {
            Ok(v) => for r in v { match key(&r.lhs) { Some(k) => match k.strip_prefix(".λ") { Some(k) => rs.lams.entry(k.into()).or_default().push(r), None => { let v = rs.by.entry(k).or_default(); v.insert(if row.first { 0 } else { v.len() }, r) } }, None => {} } },
            Err(f) => eprintln!("note {}: {} {}", row.lean, f.kind, f.msg),
        }
    }
    let concrete = find("CategoryTheory.ConcreteCategory");
    for c in crate::items::all_constants() {
        if cast(c).is_none() && !carrier(c) && !(decl(c).instance && concrete.is_some_and(|k| env().constants(decl(c).ty).contains(&k))) { continue }
        STASH.take(); FAMILY.take();
        let Ok(Some(r)) = attempt(|| {
            let d = tr.translate(c, false);
            for s in &d.slots { if s.lean.is_empty() { crate::pretty::register(&tr.l.o, s) } }
            for (lhs, rhs, vars) in FAMILY.take() {
                let (name, vs) = (crate::base::item_name(c, "main"), vars.iter().map(|v| v.0).collect::<Vec<V>>());
                let (g, bs) = (tr.own_global(c, "main"), d.slots.iter().find(|s| s.name == name)?.binders.clone());
                let (me, lhs) = (tr.at_vars(g, &bs), crate::inst::calls(&mut tr, lhs));
                let both = tr.l.o.call("", "", &[me, lhs]);
                rs.family.entry(name.clone()).or_default().push(Rule { lhs: pat(&tr.l.o, &vs, both), rhs: pat(&tr.l.o, &vs, rhs), vars: vars.into_iter().map(|v| v.1).collect(), levels: level::level_params(c), need: 0, num: None, lit: None, checked: 0, head: None,
                    item: Some(c), pos: rs.pos[c as usize], lenient: false, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: name, at: String::new(), cast: None, wrap: vec![] });
            }
            let mut out = vec![];
            for (lhs, rhs, vars) in STASH.take() {
                let (lhs, rhs, vs) = (crate::inst::calls(&mut tr, lhs), crate::inst::calls(&mut tr, rhs), vars.iter().map(|v| v.0).collect::<Vec<V>>());
                let (lhs, rhs) = (pat(&tr.l.o, &vs, lhs), pat(&tr.l.o, &vs, rhs));
                let class = matches!(rhs.spine().0, Pat::Global(g, _) if matches!(&g[..], "⇓" | "⇑" | "↥₁◌" | "⟦◌⟧"));
                let lenient = matches!(rhs, Pat::App(..)) || !class;
                let at = rhs.spine().1.first().filter(|_| class).and_then(|x| key(x.2)).unwrap_or_default();
                out.push(Rule { lhs, rhs, vars: vars.into_iter().map(|v| v.1).collect(), levels: level::level_params(c), need: !lenient as usize, num: None, lit: None, checked: 0, head: None,
                    item: Some(c), pos: rs.pos[c as usize], lenient, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: crate::base::item_name(c, "main"), at, cast: cast(c).map(|x| x.1), wrap: vec![] });
            }
            Some(out)
        }).inspect_err(|f| eprintln!("note {}: {} {}", show(c), f.kind, f.msg)) else { continue };
        for r in r { if let Some(k) = key(&r.lhs) { let v = rs.by.entry(k).or_default(); v.insert(if carrier(c) { v.len() } else { 0 }, r) } }
    }
    for c in crate::items::all_constants() {
        let Kind::Def(v, _) = decl(c).kind else { continue };
        if !env().binders(decl(c).ty).is_empty() || env().size(v) > 12 || !env().constants(v).iter().any(|&k| show(k) == "CategoryTheory.Bundled") { continue }
        let Ok(Some(r)) = attempt(|| {
            let d = tr.translate(c, false);
            let s = d.slots.iter().find(|s| s.name.ends_with("-coded"))?;
            let (Body::Term(b), g) = (&s.body, tr.l.o.global(&s.name, &s.levels.join(", "))) else { return None };
            Some(Rule { lhs: pat(&tr.l.o, &[], *b), rhs: pat(&tr.l.o, &[], g), vars: vec![], levels: s.levels.clone(), need: 0, num: None, lit: None, checked: 0, head: None,
                item: Some(c), pos: rs.pos[c as usize], lenient: false, var: None, novar: None, strict: false, soft: false, kinds: vec![], must: String::new(), at: "-".into(), cast: None, wrap: vec![] })
        }) else { continue };
        if let Some(k) = key(&r.lhs) { rs.by.entry(k).or_default().push(r) }
    }
    let name = |s: &str| find(s).map_or(String::new(), |c| crate::base::item_name(c, "main"));
    for s in ["HAdd.hAdd", "HMul.hMul", "HSub.hSub", "HDiv.hDiv", "Neg.neg", "Inv.inv", "OfNat.ofNat", "OfScientific.ofScientific"] { rs.ops.insert(name(s)); }
    rs.funlike = [name("DFunLike.coe"), name("SetLike.coe"), name("EquivLike.toFunLike"), name("Prod.mk"), name("Set.Elem"), name("Subtype")];
    for r in rows() { if let (true, Some(c)) = (r.pattern, find(&r.lean)) { if let Kind::Def(v, _) = decl(c).kind { for k in env().constants(v) { if let Kind::Ctor { .. } = decl(k).kind { rs.cons.insert(crate::base::item_name(k, "con"), c); } } } } }
    rs.pairs = find("PProd").is_some_and(|c| crate::base::twin(c).is_some());
    if find("PUnit").is_some_and(|c| crate::base::twin(c).is_some()) { rs.unit = [name("Unit"), name("Unit.unit")] }
    let _ = RULES.set(rs);
}

/// The names of the instances behind ⟦ ⟧ and ↥.
static COE: LazyLock<RwLock<Map<String, Arc<Vec<(Mode, String)>>>>> = LazyLock::new(Default::default);
fn spine(o: &Out, mut a: A) -> (A, Vec<(Mode, Sym, A)>) {
    let mut xs = vec![];
    loop { match o.n(a) { AN::App(f, x) => { xs.push((Mode::Explicit, 0, x)); a = f } AN::Named(f, m, l, x) => { xs.push((m, l, x)); a = f } _ => break } }
    xs.reverse();
    (a, xs)
}
fn put(o: &mut Out, f: A, xs: &[(Mode, Sym, A)]) -> A { xs.iter().fold(f, |f, x| o.mk(if x.0 == Mode::Explicit { AN::App(f, x.2) } else { AN::Named(f, x.0, x.1, x.2) })) }
/// The structure at the end of the type t.
fn structure(tr: &mut Tr, mut t: E) -> Option<Name> {
    for _ in 0..8 {
        while let Pi(_, b) = tr.cx.n(t) { t = b }
        let Const(c, ls) = tr.cx.n(tr.cx.head(t)) else { return None };
        if let Kind::Ind(_) = decl(c).kind { return Some(c) }
        t = tr.cx.const_value(c, ls)?;
        while let Lam(_, b) = tr.cx.n(t) { t = b }
    }
    None
}
/// The variables that a comparison with these types tells.
fn told(o: &Out, mut todo: Vec<A>) -> Set<V> {
    let mut r = Set::default();
    while let Some(a) = todo.pop() {
        let (h, xs) = spine(o, a);
        match o.n(h) {
            AN::Var(v) if xs.is_empty() => { r.insert(v); }
            AN::Global(g, _) if crate::names::names().constant(o.text(g)).is_some_and(|k| sealed(k) || matches!(decl(k).kind, Kind::Ind(_))) => todo.extend(xs.iter().map(|x| x.2)),
            _ => {}
        }
    }
    r
}
/// D.wrap or D.unwrap of seal.rs: the number of D's parameters, and which.
fn cast(c: Name) -> Option<(usize, bool)> {
    if !env().casts.contains(&c) { return None }
    let (d, w) = show(c).rsplit_once('.')?;
    matches!(w, "wrap" | "unwrap").then(|| Some((env().binders(decl(find(d)?).ty).len(), w == "unwrap")))?
}
/// The projection to the type of a bundled object.
pub fn typed(c: Name) -> bool {
    static ROWS: LazyLock<Set<Name>> = LazyLock::new(|| rows().iter().filter(|r| r.main.starts_with('↥')).filter_map(|r| find(&r.lean)).flat_map(|c| match decl(c).kind { Kind::Def(v, _) => env().constants(v), _ => vec![] }).filter(|&k| decl(k).proj.is_some() && env().former(decl(k).ty) == Some(true)).collect());
    carrier(c) || ROWS.contains(&c)
}
pub fn carrier(c: Name) -> bool { (decl(c).proj.is_some_and(|p| !p.class && p.params == 0) || env().bundled.contains(&c)) && env().binders(decl(c).ty).len() == 1 && decl(c).levels.len() == 1 && (show(c).ends_with(".carrier") || show(c).ends_with(".X")) && env().former(decl(c).ty) == Some(true) }
/// forget's level parameters, in the order of ConcreteCategory's
static FORGET: LazyLock<Vec<Name>> = LazyLock::new(|| {
    let (mut cx, k) = (crate::term::Cx::default(), named("CategoryTheory.ConcreteCategory"));
    let mut t = cx.import(decl(named("CategoryTheory.forget")).ty, &[], &[]);
    while let Pi(a, b) = cx.n(t) { if let Const(c, ls) = cx.n(cx.head(a)) { if c == k { return cx.ls(ls).iter().filter_map(|&l| if let LN::Param(u) = cx.ln(l) { Some(u) } else { None }).collect() } } t = b }
    vec![]
});
thread_local! { static FAMILY: std::cell::RefCell<Vec<(A, A, Vec<(V, String)>)>> = Default::default(); }
thread_local! { static STASH: std::cell::RefCell<Vec<(A, A, Vec<(V, String)>)>> = Default::default(); }
/// After an instance of FunLike, EquivLike or SetLike at a named type: the instances of CoeFun and CoeSort.
pub fn extra(tr: &mut Tr, item: ItemId, slots: &mut Vec<Slot>) {
    if rows().is_empty() || level::is_copy(item) || tr.open.is_none() { return }
    let elem = show(item) == "Set.Elem";
    let cast = cast(item);
    let carrier = carrier(item);
    if !decl(item).instance && !elem && !carrier && cast.is_none() { return }
    let Some(s) = if carrier || cast.is_some() { slots.first() } else { slots.last() }.filter(|s| s.abbrev || elem || carrier).cloned() else { return };
    let mut family = vec![];
    let Ok(more) = attempt(|| {
        let (c, ls) = tr.own(item);
        let (sig, t) = (tr.sig(item), tr.cx.const_type(c, ls));
        let (xs, r) = tr.open_sig(t, &sig);
        let mut out = vec![];
        let me = tr.cx.mk(Const(c, ls));
        // more: further binders; rule: the operator, and the term that it is written for
        let mut add = |tr: &mut Tr, end: &str, class: &str, n: usize, f: E, fields: &[(&str, A)], more: &[(E, &str)], rule: Option<(&str, A, Option<E>)>| {
            let (mut l, ty) = (tr.alev(f), tr.ty(f));
            if class == "CoeType" { l = if l == "1" { "0".into() } else { let Some(l) = l.strip_suffix(" + 1").filter(|l| !l.contains(' ')) else { return }; l.into() } }
            let mut bs = tr.binders(&xs[..n], &sig, &if elem { vec![false; n] } else { sig.takes.clone() }, true);
            for &(x, name) in more {
                let mut name = crate::names::names().param(name);
                while bs.iter().any(|b| b.name == name) { name.push('\'') }
                bs.push(Binder { mode: Mode::Implicit, name, var: tr.v(x, false), ty: tr.local_ty(x, false) });
            }
            for b in &mut bs { if b.mode == Mode::Explicit { b.mode = Mode::Implicit } }
            let labels: Vec<Sym> = fields.iter().map(|x| tr.l.o.sym(x.0)).collect();
            let (a, b) = (tr.l.o.list(&labels), tr.l.o.list(&fields.iter().map(|x| x.1).collect::<Vec<_>>()));
            let (result, body) = (tr.l.o.call(class, &l, &[ty]), tr.l.o.mk(AN::Record(a, b)));
            // what the type tells is not looked up
            let (mut told, mut said, mut todo) = (Set::default(), Set::default(), vec![(ty, true)]);
            while let Some((a, plain)) = todo.pop() {
                let (h, xs) = spine(&tr.l.o, a);
                match tr.l.o.n(h) {
                    AN::Var(v) if xs.is_empty() => { if plain { said.insert(v); } told.insert(v); }
                    AN::Global(g, _) => if let Some(k) = crate::names::names().constant(tr.l.o.text(g)).filter(|&k| sealed(k) || matches!(decl(k).kind, Kind::Ind(_))) { todo.extend(xs.iter().map(|x| (x.2, plain && !sealed(k)))) },
                    _ => {}
                }
            }
            for b in &mut bs { if told.contains(&b.var) && !said.contains(&b.var) { b.mode = Mode::Implicit } }
            let free = tr.l.o.variables(&[result, body]);
            if tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) { return }
            let name = format!("{}-{end}", crate::base::item_name(item, "main"));
            crate::names::names().part(&name, c);
            if let (Some((op, lhs, x)), None) = (rule, RULES.get()) {
                let (g, op) = (tr.l.o.global(&name, &s.levels.join(", ")), tr.l.o.global(op, &l));
                let (d, op) = (tr.at_vars(g, &bs), tr.l.o.named(op, Mode::Implicit, "F", ty));
                let mut rhs = tr.l.o.named(op, Mode::Inst, "d", d);
                let mut vars: Vec<(V, String)> = bs.iter().map(|b| (b.var, b.name.clone())).collect();
                if let Some(x) = x { let y = tr.var(x, false); rhs = tr.l.o.app(rhs, y); vars.push((tr.v(x, false), "x".into())) }
                vars.extend(tr.l.vars.iter().filter(|(k, v)| k.1 && !bs.iter().any(|b| b.var == **v)).map(|(_, v)| (*v, "c".to_string())));
                STASH.with_borrow_mut(|r| r.push((lhs, rhs, vars)));
            }
            out.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: true, unfolding: vec![], mutual: 0 });
        };
        if let Some((k, unwrap)) = cast {
            let (f, x) = (tr.cx.apps(me, &xs[..k]), tr.cx.apps(me, &xs[..=k]));
            let (from, to) = (tr.cx.local_type(xs[k]), tr.cx.infer(x));
            let (outer, inner) = if unwrap { (from, to) } else { (to, from) };
            let (a, b) = (tr.ty(inner), tr.val(f));
            add(tr, "cast", if unwrap { "Unwrap" } else { "Wrap" }, k, outer, &[("Inner", a), ("fn", b)], &[], Some((if unwrap { "⇓" } else { "⇑" }, b, None)));
            return out;
        }
        if carrier {
            let (k, e) = (xs.len() - 1, tr.cx.apps(me, &xs));
            let (f, b, v) = (tr.cx.local_type(xs[k]), tr.ty(e), tr.v(xs[k], false));
            let (g, lam) = (tr.own_global(item, "main"), tr.l.o.lam(v, b));
            let lhs = tr.at_vars(g, &s.binders[..s.binders.len() - 1]);
            add(tr, "type", "CoeType", k, f, &[("sort", lam)], &[], Some(("↥₁◌", lhs, None)));
            return out;
        }
        if elem {
            let (f, e) = (tr.cx.local_type(xs[1]), tr.cx.apps(me, &xs));
            let (b, v) = (tr.ty(e), tr.v(xs[1], false));
            let b = tr.l.o.lam(v, b);
            add(tr, "sort", "CoeSort", 1, f, &[("sort", b)], &[], None);
            return out;
        }
        let (h, ys) = tr.cx.spine(r);
        let Const(k, kl) = tr.cx.n(h) else { return out };
        let class = show(k);
        if class == "CategoryTheory.ConcreteCategory" && !matches!(tr.cx.n(tr.cx.head(ys[0])), Local(..)) {
            // C, its category, FC, CC, and the FunLike of FC X Y
            let (i, lv) = (tr.cx.apps(me, &xs), tr.cx.above(&[r, *xs.last().unwrap_or(&r)]));
            let (x, y) = (tr.cx.local(lv, ys[0], 0), tr.cx.local(lv + 1, ys[0], 0));
            let hom = tr.cx.mk(Const(named("CategoryTheory.ConcreteCategory.hom"), kl));
            let hom = tr.cx.apps(hom, &[&ys[..], &[i, x, y]].concat());
            let t = tr.cx.infer(hom);
            let Pi(dom, _) = tr.cx.n(t) else { return out };
            let f = tr.cx.local(lv + 2, dom, 0);
            let (fc, a, b, fl) = (tr.cx.beta(ys[2], &[x, y]), tr.cx.beta(ys[3], &[x]), tr.cx.beta(ys[3], &[y]), tr.cx.beta(ys[4], &[x, y]));
            let z = tr.cx.local(lv + 3, a, 0);
            let (arrow, fam, g) = (tr.cx.bind(Pi, &[z], b), tr.cx.bind(Lam, &[z], b), tr.cx.app(hom, f));
            let ls = [tr.cx.sort_of(fc), tr.cx.sort_of(a), tr.cx.sort_of(b)];
            let e = tr.cx.call("DFunLike.coe", &ls, &[fc, a, fam, fl, g]);
            // the families of codes and of FunLike that go with the instance
            let stem = tr.cx.head_const(ys[0]).map(|k| crate::base::item_name(k, "main")).filter(|k| crate::names::names().constant(&format!("{k}-hom_coded")).is_none_or(|o| o == c)).unwrap_or(s.name.clone());
            let (vx, vy, obj, flt) = (tr.v(x, false), tr.v(y, false), tr.ty(ys[0]), tr.cx.infer(fl));
            let coded = |tr: &mut Tr, t: E| { let (l, u) = (tr.alev(t), tr.ty(t)); (tr.l.o.call("Coded", &l, &[u]), tr.code(t)) };
            for (end, vs, (ty, body)) in [("hom_coded", &[vx, vy][..], coded(tr, fc)), ("carrier_coded", &[vx][..], coded(tr, a)), ("hom_fun_like", &[vx, vy][..], (tr.ty(flt), tr.val(fl)))] {
                let (name, result, body) = (format!("{stem}-{end}"), vs.iter().rev().fold(ty, |t, &v| tr.l.o.mk(AN::Pi(Mode::Explicit, v, obj, t))), tr.l.o.lams(vs, body));
                let mut bs = tr.binders(&xs, &sig, &sig.takes, true);
                for b in &mut bs { if b.mode == Mode::Explicit { b.mode = Mode::Implicit } }
                let free = tr.l.o.variables(&[result, body]);
                if tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) { continue }
                crate::names::names().part(&name, c);
                if RULES.get().is_none() { let g = tr.l.o.global(&name, &s.levels.join(", ")); let rhs = tr.at_vars(g, &bs); FAMILY.with_borrow_mut(|r| r.push((body, rhs, bs.iter().map(|b| (b.var, b.name.clone())).collect()))) }
                family.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
            }
            if let (Some(k), name) = (find("CategoryTheory.forget").filter(|&k| decl(k).module < decl(c).module), format!("{stem}-forget")) {
                let ls = tr.cx.ls(kl);
                let at: Vec<_> = decl(k).levels.iter().filter_map(|u| FORGET.iter().position(|p| p == u).map(|j| ls[j])).collect();
                if at.len() == decl(k).levels.len() && crate::names::names().constant(&name).is_none_or(|o| o == c) {
                    let e = tr.cx.konst(k, &at);
                    let e = tr.cx.apps(e, &[&ys[..], &[i]].concat());
                    let t = tr.cx.infer(e);
                    let (result, body, mut bs) = (tr.ty(t), tr.val(e), tr.binders(&xs, &sig, &sig.takes, false));
                    let free = tr.l.o.variables(&[result, body]);
                    if !tr.l.vars.iter().any(|(k, v)| k.1 && free.contains(v) && !bs.iter().any(|b| b.var == *v)) {
                        for b in &mut bs { if b.mode == Mode::Implicit && matches!(tr.l.o.n(b.ty), AN::Univ(_)) { b.mode = Mode::Explicit } }
                        crate::names::names().part(&name, c);
                        if RULES.get().is_none() { let g = tr.l.o.global(&name, &s.levels.join(", ")); let rhs = tr.at_vars(g, &bs); STASH.with_borrow_mut(|r| r.push((body, rhs, bs.iter().map(|b| (b.var, b.name.clone())).collect()))) }
                        family.push(Slot { name, lean: String::new(), kind: "def", levels: s.levels.clone(), binders: bs, result, body: Body::Term(body), abbrev: true, instance: false, unfolding: vec![], mutual: 0 });
                    }
                }
            }
            if tr.alev(arrow) != tr.alev(dom) { return out }
            let (a, b, v) = (tr.ty(arrow), tr.val(e), tr.v(f, false));
            let lam = tr.l.o.lam(v, b);
            add(tr, "coe", "CoeFun", xs.len(), dom, &[("Arrow", a), ("fn", lam)], &[(x, "X"), (y, "Y")], Some(("⟦◌⟧", b, Some(f))));
            return out;
        }
        if !matches!(class, "DFunLike" | "FunLike" | "EquivLike" | "SetLike") || tr.cx.head_const(ys[0]).is_none() { return out }
        let (i, kl, lv) = (tr.cx.apps(me, &xs), tr.cx.ls(kl), tr.cx.above(&[r, *xs.last().unwrap_or(&r)]));
        let n = xs.len();
        let x = tr.cx.local(lv + 1, ys[1], 0);
        let (arrow, f) = match class {
            "SetLike" => (tr.cx.call("Set", &kl[1..], &[ys[1]]), tr.cx.call("SetLike.coe", &kl, &[ys[0], ys[1], i])),
            "DFunLike" => { let b = tr.cx.beta(ys[2], &[x]); (tr.cx.bind(Pi, &[x], b), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], ys[2], i])) }
            "FunLike" => { let b = tr.cx.bind(Lam, &[x], ys[2]); (tr.cx.bind(Pi, &[x], ys[2]), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], b, i])) }
            _ => {
                let to = named("EquivLike.toFunLike");
                let (ps, mut t) = (decl(to).levels.clone(), tr.cx.import(decl(to).ty, &[], &[]));
                let mut ls = kl.clone();
                for &l in &kl { let Pi(a, b) = tr.cx.n(t) else { return out }; let Sort(u) = tr.cx.n(a) else { return out }; let LN::Param(u) = tr.cx.ln(u) else { return out }; ls[ps.iter().position(|&p| p == u).unwrap()] = l; t = b }
                let (i, b) = (tr.cx.call("EquivLike.toFunLike", &ls, &[ys[0], ys[1], ys[2], i]), tr.cx.bind(Lam, &[x], ys[2]));
                (tr.cx.bind(Pi, &[x], ys[2]), tr.cx.call("DFunLike.coe", &kl, &[ys[0], ys[1], b, i]))
            }
        };
        if tr.alev(arrow) != tr.alev(ys[0]) || tr.cx.is_prop(arrow) { return out }
        let (a, b) = (tr.ty(arrow), tr.val(f));
        add(tr, "coe", "CoeFun", n, ys[0], &[("Arrow", a), ("fn", b)], &[], None);
        if class == "SetLike" {
            let s = tr.cx.local(lv, ys[0], 0);
            let m = tr.cx.call("SetLike.instMembership", &kl, &[ys[0], ys[1], i]);
            let p = tr.cx.call("Membership.mem", &[kl[1], kl[0]], &[ys[1], ys[0], m, s, x]);
            let (p, up) = (tr.cx.bind(Lam, &[x], p), tr.cx.lsucc(kl[1]));
            let t = tr.cx.call("Subtype", &[up], &[ys[1], p]);
