// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `let x : K = t in u` and `the K t` take a form for `K`, and 𝕀, 𝔽 and `[φ]` are none
//! (`docs/kernel/theory.md`, row Δ2). Each text here writes one of the three there, and must be refused.
//!
//! The kernel's walk refuses the annotation, as `IllSorted`, whatever is bound there
//! (`docs/kernel/raw-terms.md`, section 3: the three stand as a Π's domain alone). One text for each
//! sort is a fixture, which the reference checker reads too (`fixtures/reject/cubical/`:
//! `DimensionLetBound`, `CofibrationLetBound`, `ProofVariableLetBound` and those beside them).

/// What the kernel says of the definition `bad` with this body: "admitted", or the kind of the
/// refusal and the definition in which it arose. In scope: `A : Type 0`, `a : A`, `i : 𝕀`, `α : 𝔽`,
/// and a proof of `⊤`, which as a variable is written `"*"`.
fn said_of(body: &str) -> String {
    let src = format!(
        "bad : (A : Type 0) (a : A) (i : 𝕀) (α : 𝔽) → [⊤] → A\n\
         bad = λ A a (i : 𝕀) (α : 𝔽). λ [⊤]. {body}\n"
    );
    match antt_elab::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED).load(&src) {
        Ok(_) => String::from("admitted"),
        Err(e) => format!(
            "{} in `{}`",
            e.kind.name(),
            e.definition.as_deref().unwrap_or("no definition")
        ),
    }
}

/// `written` as it stands, and inside each form through which something can be bound at `sort`: a
/// split, a `the` and a `let`.
fn ways_in(sort: &str, written: &str) -> [String; 4] {
    [
        written.into(),
        format!("[⊤ ↦ {written}]"),
        format!("the {sort} ({written})"),
        format!("let y : A = a in {written}"),
    ]
}

