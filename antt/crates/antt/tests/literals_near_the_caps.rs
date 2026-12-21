

                "{name}: {}",
                .first()
                .map(|(_, c)| format!("{c:?}"))
                .unwrap_or_default();
                caught.is_empty(),
                first.chars().take(400).collect::<String>()
                format!("goal {k}"),
                format!("pair refused {k}"),
                format!("refusal {k}"),
                format!("string goal {n}"),
                format!("string {n}"),
                format!("two {k}"),
                format!("{nat}g : Id ℕ ({n}) 7\ng = ?a\n"),
                format!("{nat}g : {ty}\ng f = refl\n"),
                format!("{nat}x : (P : ℕ → Type 0) → P ({n}) → P (suc ({n}))\nx P p = p\n"),
                format!("{nat}x : Id ℕ ({n}) 7\nx = refl\n"),
                format!("{string}g : {ty}\ng = ?a\n"),
                format!("{string}x : {ty}\nx = refl\n"),
            ));
            ));
            ));
            ));
            ));
            ));
            );
            .expect("three extensions");
            .select("nat,char,string")
            3990, 4000, 4020, 4030, 4034, 4036, 4038, 4040, 4042, 4044, 4045, 4046, 4047, 4090,
            4030, 4036, 4040, 4044, 4046, 4050, 5000, 65470, 65480, 65486, 65490, 70000,
            4096, 5000, 30000, 65470, 65480, 65490, 70000, 100000,
            assert!(
            assert!(checked.stopped.is_none(), "{name}: stopped");
            let caught = checked.all_caught();
            let checked = check_file_with(text, options);
            let first = caught
            let mut options = CheckOptions::on(stack);
            let n = format!("suc (10 ^ {k})");
            let ty = format!("(f : ℕ → ℕ → ℕ) → Id ℕ (f (suc (10 ^ {k})) (suc (10 ^ {k}))) 7");
            let ty = format!("Id String \"{}\" \"b\"", "a".repeat(n));
            options.allow_holes = true;
            options.natives = natives;
            options.record_info = true;
            texts.push((
            texts.push((
            texts.push((
            texts.push((
            texts.push((
            texts.push((
            texts.push((format!("pair {k}"), format!("{nat}g : {ty}\ng f = ?a\n")));
        // (`suc (10 ^ k)` has k + 1 digits; the longest text that stands in a message's quotation has 4,046 bytes, in a goal's text 65,486)
        ] {
        ] {
        for (name, text) in &texts {
        for k in [
        for k in [1500, 2000, 2015, 2020, 2030, 4000, 32700, 32735, 32740] {
        for n in [
        let mut texts: Vec<(String, String)> = Vec::new();
        let nat = "from Prim.Native.Nat use ℕ, suc, ◌^◌\n\n";
        let natives = NativeRegistry::new(antt_native::ALL)
        let string = "from Prim.Native.String use String\n\n";
        }
        }
        }
        }
    antt_terms::with_large_stack(|stack| {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! holds a copy's layout against the plain printer's text, and each hover against a second print of it that has no cap. So it is enough here that nothing is caught.
//! Native literals whose texts are about as long as a display's cap, in refusals, in goals, two in one term, and strings. With debug assertions antt
fn the_prints_of_a_literal_agree_at_every_cap() {
use antt_elab::session::{CheckOptions, check_file_with};
use antt_terms::native::NativeRegistry;
}
