// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The check of the base (`run.sh base`, which sets TR_SIGS). For each constant of base/NAMES.tsv it writes declarations that antt accepts
//! only if the hand-written constant has the type that Lean's type translates to, and, for a definition, converts with Lean's body.
use super::*;

/// The base defines these by other terms than Lean does, so the bodies aren't compared.
/// For those on Nat, base/TrOv.lean gives Lean's equations other proofs, which check against the base's definitions.
const OTHER_BODY: [&str; 11] = ["Nat.add", "Nat.mul", "Nat.pow", "Nat.sub", "Nat.beq", "Nat.ble", "Nat.shiftLeft", "Nat.shiftRight", "Nat.div", "Nat.modCore", "Quot.rec"];

pub fn on() -> bool { static ON: std::sync::LazyLock<bool> = std::sync::LazyLock::new(|| std::env::var_os("TR_SIGS").is_some()); *ON }
/// The items of the base that the dump has.
pub fn roots() -> Vec<ItemId> {
    let mask = |p: &[bool]| p.iter().enumerate().fold(0, |z, (k, &x)| z | (x as level::Mask) << k);
    let all = (0..env().decls.len() as Name).filter(|&c| env().decls[c as usize].is_some());
    all.flat_map(|c| base::rows(c).into_iter().map(move |r| level::item(c, mask(&r.pattern)))).collect()
}

impl Tr {
    /// The declarations that check one item: its type, its code, the record of a predicate, and its body, as far as it has these.
    pub(super) fn held(&mut self, item: ItemId, done: &mut Done) {
        let (c, ls) = self.own(item);
        let sig = self.sig(item);
        let t = self.cx.const_type(c, ls);
        let (xs, r) = self.open_sig(t, &sig);
        let m = self.cx.mark();
        let levels = level::level_params(item);
        // A part of the item applied to variables, and explicit binders for them.
        let at = |t: &mut Tr, part: &'static str, takes: &[bool]| {
            let (mut f, mut bs) = (t.own_global(item, part), vec![]);
            for (i, p) in sig.params.iter().enumerate() {
                let (mut own, mut code) = ((p.mode, &p.name), (p.code_mode, &p.code));
                if let ("coded", Some(k)) = (part, &p.coded) { own = (k.0, &k.1); if let Some(k) = &k.2 { code = (k.0, &k.1) } }
                for (is_code, (mode, name)) in [(false, own), (true, code)] {
                    if is_code && !takes[i] { continue }
                    let (var, ty) = (t.v(xs[i], is_code), t.local_ty(xs[i], is_code));
                    let x = t.l.o.var(var);
