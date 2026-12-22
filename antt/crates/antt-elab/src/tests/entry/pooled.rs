

























            ["ℕ", "add", "𝔹", "double", "two", "same"]
            ["ℕ", "add", "𝔹", "not", "double", "same", "same-tt"]
            ["ℕ", "add", "𝔹", "not", "double", "two", "same", "same-tt"]
            ["ℕ", "𝔹", "not", "double", "same", "same-tt"]
            installed_soundly(&add_edited, &pooled),
            installed_soundly(&edited, &pooled),
            installed_soundly(&not_edited, &pooled),
            installed_soundly(&plain, &pooled),
        "-- a comment\nabbrev double :",
        "abbrev double :",
        "add (suc m) n = add m (suc n)",
        "add (suc m) n = suc (add m n)",
        "Nat",
        "not tt = ff\nnot ff = tt",
        "not tt = tt\nnot ff = ff",
        &[("𝔹", "Bool"), ("same", "K"), ("tail-a", "TailA")],
        ("double", "L"),
        ("double", "L"),
        ("same", "K"),
        ("same", "K"),
        ("tail-k", "Tail"),
        ("tail-k", "Tail"),
        ("ℕ", "Nat"),
        ("𝔹", "Bool"),
        );
        );
        );
        );
        .chain(at.iter().map(|(_, m)| *m))
        .collect();
        // `add` as edited, and `two` over it, are `l_edited`'s
        // `add` as it was is `k`'s, and no unit recorded `two` over it
        ["ℕ", "a", "b", "pick"]
        ["ℕ", "add", "double", "tail-b"]
        ["ℕ", "add", "double", "two", "tail-b"]
        ["ℕ", "add", "double", "two"]
        ["ℕ", "add", "𝔹", "not", "same", "same-tt"]
        ["ℕ", "b", "a", "pick", "uses"]
        ["ℕ", "b", "a", "pick"]
        all.filter(|name| !gone.contains(name)).collect()
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        but(&["add", "two"])
        but(&["two"])
        but(&[])
        format!("{FILE_N}\n{FILE_B}\n{FILE_K}\nabbrev tail-a : ℕ\ntail-a = add (suc zero) zero\n");
        installed_soundly(&both, &pool(&[&k])),
        installed_soundly(&both, &pool(&[&l])),
        installed_soundly(&in_xs_order, &pooled),
        installed_soundly(&l, &pool(&[&l, &l_edited])),
        installed_soundly(&l, &pool(&[&l_edited, &l])),
        installed_soundly(&swapped, &pool(&[&first])),
        installed_soundly(&unit_with_both(), &library_first),
        installed_soundly(&unit_with_both(), &pool(&[&shorter])),
        installed_soundly(&with_add_edited(unit_with_both()), &own),
        installed_soundly(&y, &pooled),
        let all = "ℕ add 𝔹 not double two same same-tt tail-k tail-l".split(' ');
        steps_of_uses(&run(&first, &[])),
        steps_of_uses(&run(&swapped, &[]))
        text,
        unit,
        unit_with_both(),
        unit_with_both(),
    &'static [(&'static str, &'static str)],
    &'static str,
    (
    ("Nat", text, &[("double", "L"), ("tail-b", "TailB")])
    ("Nat", text, at)
    (first, edited, at)
    )
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`not` as the identity, under which `same-tt` still holds)
    // (from one unit's packs alone: that unit's modules)
    // (the example is one: the order shows in the steps)
    // `add` is elaborated again in `Nat`, and `two`, which unfolds it, in `L`
    // `L`'s pack holds a record more than the text has groups, then one fewer
    // other units' packs come first: the same bytes come twice
    // two units recorded `two` over two bodies of `add`: one key, other reads
    ];
    ];
    assert!(fin.report.decls.iter().all(admitted));
    assert!(warm.records.iter().all(|r| r.dropped == 0));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(begun, asked);
    assert_eq!(exported(&warm), exported(&scratch));
    assert_eq!(installed_soundly(&bool_first, &pool(&[&k, &l])), kept);
    assert_eq!(installed_soundly(&bool_first, &pool(&[&l, &k])), kept);
    assert_eq!(installed_soundly(&both, &pool(&[&k, &l])), all);
    assert_eq!(installed_soundly(&both, &pool(&[&l, &k])), all);
    assert_eq!(installed_soundly(&commented, &own), but(&[]));
    assert_eq!(installed_soundly(&shorter, &own), but(&["two"]));
    assert_eq!(installed_soundly(&unit_with_both(), &own), but(&[]));
    assert_eq!(kernel_items(&warm), kernel_items(&scratch));
    assert_eq!(packs(&warm), packs(&scratch));
    assert_eq!(report_lines(&warm), report_lines(&scratch));
    assert_ne!(
    assert_ne!(edited, text);
    edited(
    fin
    for pooled in [pool(&[&k, &l]), pool(&[&l, &k])] {
    for pooled in [pool(&[&k, &l_edited]), pool(&[&l_edited, &k])] {
    let (k, l) = (unit_with_k(), unit_with_l());
    let (k, l) = (unit_with_k(), unit_with_l());
    let (k, l, both) = (unit_with_k(), unit_with_l(), unit_with_both());
    let (k, l_edited) = (unit_with_k(), with_add_edited(unit_with_l()));
    let (l, l_edited) = (unit_with_l(), with_add_edited(unit_with_l()));
    let (plain, edited) = (unit_with_both(), with_add_edited(unit_with_both()));
    let (warm, scratch) = (run(unit, &slices(pool)), run(unit, &[]));
    let a_first: &'static [_] = &[("a", "A"), ("b", "B"), ("pick", "Uses")];
    let add_edited = with_add_edited(unit_with_both());
    let admitted = |d: &crate::session::DeclReport| d.status == Status::Admitted;
    let all = ["ℕ", "add", "𝔹", "not", "double", "two", "same", "same-tt"];
    let asked: Vec<&str> = std::iter::once(*first)
    let at = &[
    let at = &[
    let b_first: &'static [_] = &[("b", "B"), ("a", "A"), ("pick", "Uses")];
    let begun: Vec<&str> = fin.records.iter().map(|r| r.module.as_str()).collect();
    let bool_first: Unit = ("Bool", text, at);
    let but = |gone: &[&str]| -> Vec<&str> {
    let commented = edited(
    let edited = text.replace(from, to);
    let fin = in_modules(at, || recorded(first, text, earlier));
    let first = unit(format!("{N}{A}{B}{PICK}{USES}"));
    let in_xs_order: Unit = ("N", format!("{N}{A}{B}{PICK}{USES}"), a_first);
    let kept = ["𝔹", "not", "ℕ", "add", "double", "two", "same", "same-tt"];
    let library_first = [pool(&[&unit_with_k(), &unit_with_l()]), own].concat();
    let not_edited = edited(
    let own = pool(&[&unit_with_both()]);
    let pooled = pool(&[&x, &y]);
    let shorter = edited(unit_with_both(), two, "");
    let swapped = unit(format!("{N}{B}{A}{PICK}{USES}"));
    let text =
    let text = format!("{FILE_B}\n{FILE_N}\n{FILE_L}\n{FILE_K}\n{TAIL}");
    let text = format!("{FILE_N}\n{FILE_B}\n{FILE_L}\n{FILE_K}\n{TAIL}");
    let text = format!("{FILE_N}\n{FILE_L}\nabbrev tail-b : ℕ\ntail-b = double zero\n");
    let two = "abbrev two : Id ℕ (double (suc zero)) (suc (suc zero))\ntwo = refl\n";
    let unit = |text: String| -> Unit { ("AB", text, &[("pick", "Uses")]) };
    let x: Unit = ("N", format!("{N}{A}{B}{PICK}"), a_first);
    let y: Unit = ("N", format!("{N}{B}{A}{PICK}{USES}"), b_first);
    reused(&warm).into_iter().map(str::to_string).collect()
    String,
    units.iter().flat_map(|u| packs(&run(u, &[]))).collect()
    }
    }
    };
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! modules (`Entry::next_module`). In most tests the units' sets of modules differ. In every test but
//! Record packs of several units pooled and handed to another unit, where a unit is one entry of many
//! the last a run from the pool ends as a run from nothing does. The last shows a known gap.
/// (`two_earlier_modules_that_change_places_cost_what_compared_their_definitions` in `entry.rs` says why).
/// `a` and `b` change places INSIDE an earlier module. The later module's `uses`, which compared the two, has their order as
/// `K` was recorded after `Nat` and `Bool`, and compared no two of their definitions.
/// `unit` with `from` in its text turned into `to`.
/// `unit` with another second clause of `add`, under which `two` still holds.
/// `Uses`, after `A` and `B` in opposite orders. `pick` stands in both packs, so the first unit's is
/// a read: its record is not installed, and the run ends as one from nothing. `pick` compared nothing, and
/// A unit installs from its own packs all that an edit has left as it was.
/// A unit that joins the modules of two others installs each module from the unit that had it, in
/// An edit in an earlier module costs the edited group and, in a later module, what unfolds it. What
/// asked; `uses` stands in the second unit's alone.
/// Each pooled record is held to the order that it read in its OWN unit. Both units have module
/// has, whichever unit's packs come first, and a reader recorded over the other text is not
/// If it does not fit, the group is elaborated again, though the second would have fitted: the order
/// installed.
/// is admitted.
/// its record is installed. (This was once a known gap.)
/// Modules `Nat`, `Bool`, `K` and a tail of its own.
/// Modules `Nat`, `Bool`, `L`, `K` and `Tail`: those of both units above but their tails, each pair in
/// Modules `Nat`, `L` and a tail of its own.
/// of the pool can cost reuse, and decides nothing else.
/// one pooled unit, `not`'s from the other.
/// One unit: its first module's name, its text, and where its other modules begin ([`in_modules`]).
/// Reads `FILE_B`: `same` reads `not`'s type, `same-tt` unfolds it.
/// Reads `FILE_N`, `FILE_B`, `FILE_L` and `FILE_K`.
/// Reads `FILE_N`: `double` reads `add`'s type, `two` unfolds it.
/// reads only its type, and the modules that do not read it, are installed. `add`'s readers came from
/// Run `unit` from the packs `earlier`. Asserts that its modules were begun and that every declaration
/// same reports, kernel items, exports and packs, with no record dropped.
/// the order that the unit which has both gives it.
/// The packs of the `units`' runs from nothing, in that order.
/// Two units recorded one module from two texts. A third unit finds the records of the text that it
/// What `unit`'s run from `pool` installed. Asserts that the run ends as a run from nothing does: the
/// Where two of the packs handed over hold a record under one key, only the first is kept and asked.
/// Which of `a` and `b` was admitted later decides how many steps `uses` takes to solve `m`
/// whichever order the two units' packs are handed over, and elaborates only its own tail.
abbrev same-tt : Id 𝔹 (same tt) tt
abbrev tail-l : ℕ
abbrev two : Id ℕ (double (suc zero)) (suc (suc zero))
const A: &str = "abbrev a : ℕ → ℕ\na n = n\n\n";
const B: &str = "abbrev b : ℕ → ℕ\nb n = n\n\n";
const FILE_K: &str = "abbrev same : 𝔹 → 𝔹
const FILE_L: &str = "abbrev double : ℕ → ℕ
const N: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
const PICK: &str = "abbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\n";
const TAIL: &str = "abbrev tail-k : 𝔹
const USES: &str = "abbrev uses : ℕ\nuses = pick refl\n";
double n = add n n
fn a_pooled_record_is_held_to_the_order_of_its_own_units_modules() {
fn a_swap_inside_an_earlier_module_is_seen_by_a_later_modules_records() {
fn a_unit_installs_each_module_from_the_pooled_unit_that_had_it() {
fn a_unit_installs_from_its_own_packs_what_an_edit_left_alone() {
fn an_edit_in_an_earlier_module_costs_what_unfolds_it_in_a_later_one() {
fn edited((first, text, at): Unit, from: &str, to: &str) -> Unit {
fn installed_soundly(unit: &Unit, pool: &[Vec<u8>]) -> Vec<String> {
fn of_two_pooled_packs_of_one_module_each_text_finds_its_own_records() {
fn of_two_pooled_records_under_one_key_only_the_first_is_asked() {
fn pool(units: &[&Unit]) -> Vec<Vec<u8>> {
fn run((first, text, at): &Unit, earlier: &[&[u8]]) -> Finished {
fn two_modules_that_change_places_cost_nothing_that_did_not_compare_them() {
fn unit_with_both() -> Unit {
fn unit_with_k() -> Unit {
fn unit_with_l() -> Unit {
fn with_add_edited(unit: Unit) -> Unit {
same b = not (not b)
same-tt = refl
tail-k = same (not tt)
tail-l = double (suc zero)
two = refl
type Unit = (
use super::*;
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
