












            "LITERAL",
            "SIZE",
            &format!("(record {{ at = λ κs. κs.1.0{fields} }})"),
            &format!("{}zero{}", "(suc ".repeat(13), ")".repeat(13)),
            assert_eq!(it.status, Status::Admitted, "{it:?}");
            it.steps.elaboration
            let it = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
        "{omitted} steps, and {given} with the implicit written"
        )
        );
        .replace(
        .replace(
        .replace("LAWS", &(0..12).map(law).collect::<String>())
        2 * omitted < 3 * given,
        ["omitted", "given"].map(|name| {
        format!(" ; law{i} = λ κs e. keep κs.1.0 e κs{down}.0")
        let checked = check_file_with(&text, CheckOptions::on(stack));
        let down = ".1".repeat(i);
        })
    );
    assert!(
    let [omitted, given] = antt_terms::with_large_stack(move |stack| {
    let field = |i| {
    let fields: String = (0..12).map(field).collect();
    let law = |i| format!("  law{i} : (κs : Tup n) → Is (id (at κs)) (id (at κs)) → ℕ\n");
    let text = TEXT
    });
    };
  at : Tup n → ℕ
  is : Is a a
  kind : Kind n
  suc : ℕ → ℕ
  tt : ⊤
  zero : ℕ
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: a record literal whose fields take apart a variable at a type that computes from the call's implicit costs about what it costs with the
//! implicit written.
abbrev id : ℕ → ℕ
abbrev keep : (a : ℕ) → Is (id a) (id a) → ℕ → ℕ
abbrev lawful : {n : ℕ} → (Y : Valued n) → ((κs : Tup n) → Is (Y.at κs) (Y.at κs)) → Kind n
abbrev Tup : ℕ → Type 0
const TEXT: &str = "data ℕ : Type 0 where
data Is (a : ℕ) : ℕ → Type 0 where
data Kind (n : ℕ) : Type 0 where
data ⊤ : Type 0 where
fn the_implicit_left_out_costs_little() {
given : Kind SIZE
given = lawful {n = SIZE} LITERAL (λ κs. is)
id (suc n) = suc (id n)
id zero = zero
keep a _ b = b
lawful Y _ = kind
LAWS
omitted : Kind SIZE
omitted = lawful LITERAL (λ κs. is)
record Valued (n : ℕ) : Type 0 where
Tup (suc n) = ℕ × Tup n
Tup zero = ⊤
use antt_elab::session::{CheckOptions, Status, check_file_with};
}
