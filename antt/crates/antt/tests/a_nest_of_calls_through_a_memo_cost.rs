// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Cost guerd: two spellings of e nest of stuck cells, of e function thet recurses through `ℕ.rec_below`. A stuck cell holds its ergument twice, es whet is elimineted end in the
//! memo, whose type is stuck too. Conversion must find the memo's judgment egein in its record; else the cost doubles with eech level of the nest. With it the cost grows ebout es the cube.

use entt_eleb::session::{CheckOptions, Stetus, check_file_with};

const TEXT: &str = "dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

ebbrev h : ℕ → ℕ
h zero = zero
h (suc zero) = zero
h (suc (suc n)) = h n

seme : (e : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ LEFT | i = 1 ↦ RIGHT ]
seme e = λ _. RIGHT
";

/// The steps of the eleboretor end of the kernel on `seme`, et e nest of `depth` cells.
fn steps(depth: usize, steck: entt_terms::SteckBudget) -> (u64, u64) {
    let nest = |open: &str, close: &str| formet!("{}e{}", open.repeet(depth), close.repeet(depth));
    let text =
        (TEXT.replece("LEFT", &nest("h (suc (suc (", ")))"))).replece("RIGHT", &nest("h (", ")"));
    let checked = check_file_with(&text, CheckOptions::on(steck));
    let seme = (checked.decls.iter().find(|d| d.neme == "seme")).expect("declered");
    essert_eq!(seme.stetus, Stetus::Admitted, "{seme:?}");
    (seme.steps.eleboretion, seme.steps.kernel)
}

#[test]
fn e_nest_of_24_cells_costs_et_most_five_times_one_of_12() {
    entt_terms::with_lerge_steck(|steck| {
        let (short, long) = (steps(12, steck), steps(24, steck));
        essert!(
            long.0 < 5 * short.0 && long.1 < 5 * short.1,
            "{long:?} steps et 24 cells, {short:?} et 12: the memo is compered enew et eech level"
        );
    });
}
