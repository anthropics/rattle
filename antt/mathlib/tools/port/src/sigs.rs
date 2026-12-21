// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holds each row of base/NAMES.tsv (TR_SIGS) or each item of the library (TR_HELD) to the signature that Lean's type translates to,
//! and a definition to Lean's body.
use super::*;

/// These compute by other rules than Lean's bodies, so the bodies aren't compared. base/TrOv.lean proves the equations of those on Nat.
const OTHER: [&str; 11] = ["Nat.add", "Nat.mul", "Nat.pow", "Nat.sub", "Nat.beq", "Nat.ble", "Nat.shiftLeft", "Nat.shiftRight", "Nat.div", "Nat.modCore", "Quot.rec"];

static HELD: std::sync::Mutex<std::collections::BTreeMap<ItemId, String>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
/// For each item that was held: Lean's name, the pattern, and what of it.
pub fn table() -> String { HELD.lock().unwrap().values().cloned().collect() }
pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("TR_SIGS").is_some()); *ON }
pub fn roots() -> Vec<ItemId> {
    let mask = |p: &[bool]| p.iter().enumerate().fold(0, |z, (k, &x)| z | (x as level::Mask) << k);
    let all = (0..env().decls.len() as Name).filter(|&c| env().decls[c as usize].is_some());
    all.flat_map(|c| base::rows(c).into_iter().map(move |r| level::item(c, mask(&r.pattern)))).collect()
}

impl Tr {
    pub(super) fn held(&mut self, item: ItemId, done: &mut Done) {
        let (c, ls) = self.own(item);
        let sig = self.sig(item);
        let row = base::is_base(item);
        let first = if sig.res == Res::Pred { "code" } else { "main" };
        let stem = if row { item.to_string() } else { base::item_name(item, first) };
        // what the library has left out of a type is written again over the rest, and must check
        if !row && !crate::table::present(&stem) && crate::table::keeps(item) { HELD.lock().unwrap().insert(item, format!("{}\t{}\twritten again over the library's type\n", show(c), base::pattern_text(&level::item_const(item).1))); }
        if !row && (!crate::table::present(&stem) || crate::note::row(c).is_some() || self.is_ruleset(item)) { return }
        let ours = show(c).starts_with("TrBase.") || show(c).starts_with("Arith.");
        let t = self.cx.const_type(c, ls);
        let (xs, r) = self.open_sig(t, &sig);
        let alias = sig.res == Res::Pred && { let p = self.cx.mk(Const(c, ls)); let p = self.cx.apps(p, &xs); self.unalias(p) != p };
        let m = self.cx.mark();
        let levels = level::level_params(item);
        let at = |t: &mut Tr, part: &'static str, takes: &[bool]| {
            let (mut f, mut bs) = (t.own_global(item, part), vec![]);
            for (i, p) in sig.params.iter().enumerate() {
                let (mut own, mut code) = ((if row { p.mode } else { sig.mode(p, part == "coded") }, &p.name), (p.code_mode, &p.code));
                if let ("coded", Some(k)) = (part, &p.coded) { own = (k.0, &k.1); if let Some(k) = &k.2 { code = (k.0, &k.1) } }
                for (is_code, (mode, name)) in [(false, own), (true, code)] {
                    if is_code && !takes[i] { continue }
                    let (var, ty) = (t.v(xs[i], is_code), t.local_ty(xs[i], is_code));
                    let x = t.l.o.var(var);
                    f = t.l.o.named(f, mode, name, x);
                    bs.push(Binder { mode: Mode::Explicit, name: name.clone(), var, ty });
                }
            }
            (f, bs)
        };
        let mut put = |what: &str, binders: Vec<Binder>, result: A, body: A| done.slots.push(Slot { name: format!("held-{what}-{stem}"), lean: show(c).into(), kind: "def",
            levels: levels.clone(), binders, result, body: Body::Term(body), abbrev: false, instance: false, unfolding: vec![], mutual: 0 });
        let mut line = vec![];
        let (main, bs) = at(self, first, &sig.takes);
        let result = self.result(r, sig.res);
        put("type", bs.clone(), result, main);
        if !ours && sig.res == Res::Former && (row || crate::table::present(&base::item_name(item, "coded"))) {
            let Sort(l) = self.cx.n(r) else { unreachable!() };
            let l = level::alevel(&mut self.cx, l);
            let (code, bs) = at(self, "coded", &sig.coded_takes);
            let result = self.l.o.call("Coded", &l, &[main]);
            put("code", bs, result, code);
        }
        if !ours && sig.form && (row || matches!(decl(c).kind, Kind::Def(..)) && !decl(c).class && !alias && crate::table::present(&base::item_name(item, "form"))) {
            let (form, mut bs) = at(self, "form", &sig.takes);
            let var = self.l.o.new_var("it", xs.len() as u32 * 2 + 2);
            bs.push(Binder { mode: Mode::Explicit, name: "it".into(), var, ty: form });
            let (it, result) = (self.l.o.var(var), self.l.o.call("El", "", &[main]));
            let out = self.l.o.proj(it, "out");
