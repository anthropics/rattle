



                    bs.push(Binder { mode: Mode::Explicit, name: name.clone(), var, ty });
                    f = t.l.o.named(f, mode, name, x);
                    if is_code && !takes[i] { continue }
                    let (var, ty) = (t.v(xs[i], is_code), t.local_ty(xs[i], is_code));
                    let x = t.l.o.var(var);
                for (is_code, (mode, name)) in [(false, own), (true, code)] {
                if let ("coded", Some(k)) = (part, &p.coded) { own = (k.0, &k.1); if let Some(k) = &k.2 { code = (k.0, &k.1) } }
                let (mut own, mut code) = ((p.mode, &p.name), (p.code_mode, &p.code));
                }
            (f, bs)
            bs.push(Binder { mode: Mode::Explicit, name: "it".into(), var, ty: form });
            for (i, p) in sig.params.iter().enumerate() {
            let (code, bs) = at(self, "coded", &sig.coded_takes);
            let (form, mut bs) = at(self, "form", &sig.takes);
            let (it, result) = (self.l.o.var(var), self.l.o.call("El", "", &[main]));
            let (l, b) = (self.alev(r), self.body(c, ls, &xs, r, sig.res).0);
            let (mut f, mut bs) = (t.own_global(item, part), vec![]);
            let i = self.l.o.blank();
            let l = level::alevel(&self.cx, l);
            let out = self.l.o.proj(it, "out");
            let proof = self.l.o.lam(i, main);
            let result = self.l.o.call("Coded", &l, &[main]);
            let same = self.l.o.call("Path", &l, &[result, main, b]);
            let Sort(l) = self.cx.n(r) else { unreachable!() };
            let var = self.l.o.new_var("it", xs.len() as u32 * 2 + 2);
            levels: levels.clone(), binders, result, body: Body::Term(body), abbrev: false, unfolding: vec![], mutual: 0 });
            put("body", bs, same, proof);
            put("code", bs, result, code);
            put("form", bs, result, out);
            }
        // A part of the item applied to variables, and explicit binders for them.
        done.sig_needs = self.items_of(t);
        if matches!(decl(c).kind, Kind::Def(..)) && !matches!(sig.res, Res::Proof(_)) && !OTHER_BODY.contains(&show(c).trim_end_matches(".nat")) {
        if sig.form {
        if sig.res == Res::Former {
        let (c, ls) = self.own(item);
        let (main, bs) = at(self, "main", &sig.takes);
        let (xs, r) = self.open_sig(t, &sig);
        let at = |t: &mut Tr, part: &'static str, takes: &[bool]| {
        let levels = level::level_params(item);
        let m = self.cx.mark();
        let mut put = |what: &str, binders: Vec<Binder>, result: A, body: A| done.slots.push(Slot { name: format!("held-{what}-{item}"), lean: show(c).into(), kind: "def",
        let result = self.result(r, sig.res);
        let sig = self.sig(item);
        let t = self.cx.const_type(c, ls);
        let t = self.cx.take(m);
        put("type", bs.clone(), result, main);
        }
        }
        }
        };
    /// The declarations that check one item: its type, its code, the record of a predicate, and its body, as far as it has these.
    all.flat_map(|c| base::rows(c).into_iter().map(move |r| level::item(c, mask(&r.pattern)))).collect()
    let all = (0..env().decls.len() as Name).filter(|&c| env().decls[c as usize].is_some());
    let mask = |p: &[bool]| p.iter().enumerate().fold(0, |z, (k, &x)| z | (x as level::Mask) << k);
    pub(super) fn held(&mut self, item: ItemId, done: &mut Done) {
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! only if the hand-written constant has the type that Lean's type translates to, and, for a definition, converts with Lean's body.
//! The check of the base (`run.sh base`, which sets TR_SIGS). For each constant of base/NAMES.tsv it writes declarations that antt accepts
/// For those on Nat, base/TrOv.lean gives Lean's equations other proofs, which check against the base's definitions.
/// The base defines these by other terms than Lean does, so the bodies aren't compared.
/// The items of the base that the dump has.
const OTHER_BODY: [&str; 11] = ["Nat.add", "Nat.mul", "Nat.pow", "Nat.sub", "Nat.beq", "Nat.ble", "Nat.shiftLeft", "Nat.shiftRight", "Nat.div", "Nat.modCore", "Quot.rec"];
impl Tr {
pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("TR_SIGS").is_some()); *ON }
pub fn roots() -> Vec<ItemId> {
use super::*;
}
}
