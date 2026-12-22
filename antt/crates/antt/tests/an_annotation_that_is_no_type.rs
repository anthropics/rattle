



                    wrong.push(format!("`{body}`: expected {expected}, got {said}"));
                format!("let x : A = the {sort} ({bound}) in a"),
                format!("let x : {sort} = {bound} in a"),
                if said != expected {
                let said = said_of(&body);
                }
            "{} in `{}`",
            ] {
            e.definition.as_deref().unwrap_or("no definition")
            e.kind.name(),
            for body in [
            hold(sort, written, "IllSorted in `bad`");
            }
         bad = λ A a (i : 𝕀) (α : 𝔽). λ [⊤]. {body}\n"
        "*",
        "0",
        "1",
        "\"*\"",
        "bad : (A : Type 0) (a : A) (i : 𝕀) (α : 𝔽) → [⊤] → A\n\
        "i = 0",
        "i",
        "α ∧ α",
        "α ∨ α",
        "α",
        "⊤",
        "⊥",
        ),
        Err(e) => format!(
        for bound in ways_in(sort, written) {
        for sort in ["𝕀", "𝔽", "[⊤]"] {
        format!("[⊤ ↦ {written}]"),
        format!("let y : A = a in {written}"),
        format!("the {sort} ({written})"),
        Ok(_) => String::from("admitted"),
        written.into(),
        }
        }
    );
    [
    ]
    ];
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    for written in all_written {
    hold("A", "a", "admitted");
    let all_written = [
    let mut hold = |sort: &str, written: &str, expected: &str| {
    let mut wrong = Vec::new();
    let src = format!(
    match antt_elab::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED).load(&src) {
    }
    }
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`docs/kernel/raw-terms.md`, section 3: the three stand as a Π's domain alone). One text for each
//! (`docs/kernel/theory.md`, row Δ2). Each text here writes one of the three there, and must be refused.
//! `DimensionLetBound`, `CofibrationLetBound`, `ProofVariableLetBound` and those beside them).
//! `let x : K = t in u` and `the K t` take a form for `K`, and 𝕀, 𝔽 and `[φ]` are none
//! sort is a fixture, which the reference checker reads too (`fixtures/reject/cubical/`:
//! The kernel's walk refuses the annotation, as `IllSorted`, whatever is bound there
/// `written` as it stands, and inside each form through which something can be bound at `sort`: a
/// and a proof of `⊤`, which as a variable is written `"*"`.
/// Every form that core text has for a dimension, a cofibration or a proof: each at each of the three
/// refusal and the definition in which it arose. In scope: `A : Type 0`, `a : A`, `i : 𝕀`, `α : 𝔽`,
/// sorts, by each of the four ways in, under a `let` and under a `the`. All 264 combinations are
/// split, a `the` and a `let`.
/// tried, since no document says that one stands for the others.
/// What the kernel says of the definition `bad` with this body: "admitted", or the kind of the
fn no_dimension_cofibration_or_proof_is_bound_or_ascribed() {
fn said_of(body: &str) -> String {
fn ways_in(sort: &str, written: &str) -> [String; 4] {
}
}
}
