// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Record packs of several units pooled and handed to another unit, where a unit is one entry of many
//! modules (`Entry::next_module`). In most tests the units' sets of modules differ. In every test but
//! the last a run from the pool ends as a run from nothing does. The last shows a known gap.

use super::*;

/// Reads `FILE_N`: `double` reads `add`'s type, `two` unfolds it.
const FILE_L: &str = "abbrev double : ℕ → ℕ
double n = add n n

abbrev two : Id ℕ (double (suc zero)) (suc (suc zero))
two = refl
";

/// Reads `FILE_B`: `same` reads `not`'s type, `same-tt` unfolds it.
const FILE_K: &str = "abbrev same : 𝔹 → 𝔹
same b = not (not b)

abbrev same-tt : Id 𝔹 (same tt) tt
same-tt = refl
";

/// Reads `FILE_N`, `FILE_B`, `FILE_L` and `FILE_K`.
const TAIL: &str = "abbrev tail-k : 𝔹
tail-k = same (not tt)

abbrev tail-l : ℕ
tail-l = double (suc zero)
";

/// One unit: its first module's name, its text, and where its other modules begin ([`in_modules`]).
type Unit = (
    &'static str,
    String,
    &'static [(&'static str, &'static str)],
);

/// Modules `Nat`, `Bool`, `K` and a tail of its own.
fn unit_with_k() -> Unit {
    let text =
        format!("{FILE_N}\n{FILE_B}\n{FILE_K}\nabbrev tail-a : ℕ\ntail-a = add (suc zero) zero\n");
    (
        "Nat",
        text,
        &[("𝔹", "Bool"), ("same", "K"), ("tail-a", "TailA")],
    )
}

/// Modules `Nat`, `L` and a tail of its own.
fn unit_with_l() -> Unit {
    let text = format!("{FILE_N}\n{FILE_L}\nabbrev tail-b : ℕ\ntail-b = double zero\n");
    ("Nat", text, &[("double", "L"), ("tail-b", "TailB")])
}

/// Modules `Nat`, `Bool`, `L`, `K` and `Tail`: those of both units above but their tails, each pair in
/// the order that the unit which has both gives it.
fn unit_with_both() -> Unit {
    let text = format!("{FILE_N}\n{FILE_B}\n{FILE_L}\n{FILE_K}\n{TAIL}");
    let at = &[
        ("𝔹", "Bool"),
        ("double", "L"),
        ("same", "K"),
        ("tail-k", "Tail"),
    ];
    ("Nat", text, at)
}

/// `unit` with `from` in its text turned into `to`.
fn edited((first, text, at): Unit, from: &str, to: &str) -> Unit {
    let edited = text.replace(from, to);
    assert_ne!(edited, text);
    (first, edited, at)
}

/// `unit` with another second clause of `add`, under which `two` still holds.
fn with_add_edited(unit: Unit) -> Unit {
    edited(
        unit,
        "add (suc m) n = suc (add m n)",
        "add (suc m) n = add m (suc n)",
    )
}

/// Run `unit` from the packs `earlier`. Asserts that its modules were begun and that every declaration
/// is admitted.
fn run((first, text, at): &Unit, earlier: &[&[u8]]) -> Finished {
    let fin = in_modules(at, || recorded(first, text, earlier));
    let begun: Vec<&str> = fin.records.iter().map(|r| r.module.as_str()).collect();
    let asked: Vec<&str> = std::iter::once(*first)
        .chain(at.iter().map(|(_, m)| *m))
        .collect();
    assert_eq!(begun, asked);
    let admitted = |d: &crate::session::DeclReport| d.status == Status::Admitted;
    assert!(fin.report.decls.iter().all(admitted));
    fin
}

/// The packs of the `units`' runs from nothing, in that order.
fn pool(units: &[&Unit]) -> Vec<Vec<u8>> {
    units.iter().flat_map(|u| packs(&run(u, &[]))).collect()
}

/// What `unit`'s run from `pool` installed. Asserts that the run ends as a run from nothing does: the
/// same reports, kernel items, exports and packs, with no record dropped.
fn installed_soundly(unit: &Unit, pool: &[Vec<u8>]) -> Vec<String> {
    let (warm, scratch) = (run(unit, &slices(pool)), run(unit, &[]));
    assert_eq!(report_lines(&warm), report_lines(&scratch));
    assert_eq!(kernel_items(&warm), kernel_items(&scratch));
    assert_eq!(exported(&warm), exported(&scratch));
    assert_eq!(packs(&warm), packs(&scratch));
    assert!(warm.records.iter().all(|r| r.dropped == 0));
    reused(&warm).into_iter().map(str::to_string).collect()
}

/// A unit installs from its own packs all that an edit has left as it was.
#[test]
fn a_unit_installs_from_its_own_packs_what_an_edit_left_alone() {
    let own = pool(&[&unit_with_both()]);
    let but = |gone: &[&str]| -> Vec<&str> {
        let all = "ℕ add 𝔹 not double two same same-tt tail-k tail-l".split(' ');
        all.filter(|name| !gone.contains(name)).collect()
    };
    assert_eq!(installed_soundly(&unit_with_both(), &own), but(&[]));
    let commented = edited(
        unit_with_both(),
        "abbrev double :",
        "-- a comment\nabbrev double :",
    );
    assert_eq!(installed_soundly(&commented, &own), but(&[]));
    // `add` is elaborated again in `Nat`, and `two`, which unfolds it, in `L`
    assert_eq!(
        installed_soundly(&with_add_edited(unit_with_both()), &own),
        but(&["add", "two"])
    );
    // `L`'s pack holds a record more than the text has groups, then one fewer
    let two = "abbrev two : Id ℕ (double (suc zero)) (suc (suc zero))\ntwo = refl\n";
    let shorter = edited(unit_with_both(), two, "");
    assert_eq!(installed_soundly(&shorter, &own), but(&["two"]));
    assert_eq!(
        installed_soundly(&unit_with_both(), &pool(&[&shorter])),
        but(&["two"])
    );
    // other units' packs come first: the same bytes come twice
    let library_first = [pool(&[&unit_with_k(), &unit_with_l()]), own].concat();
    assert_eq!(
        installed_soundly(&unit_with_both(), &library_first),
        but(&[])
