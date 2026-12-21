// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Inside an attempt on two calls, a closed call that stands against a term stuck on a variable is not computed to its end; a call that names the variable is.

use antt_elab::session::{DeclReport, Status, check_file};

/// `big.lives` takes far more than `SHORT` steps to come to `nil`, and `dear` computes it before it looks at its argument.
const PRE: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\n\
    abbrev add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n\n\
    abbrev mul : ℕ → ℕ → ℕ\nmul zero n = zero\nmul (suc m) n = add n (mul m n)\n\n\
    abbrev app : L → L → L\napp nil ys = ys\napp (cons x xs) ys = cons x (app xs ys)\n\n\
    abbrev none : ℕ → L\nnone zero = nil\nnone (suc n) = app (none n) nil\n\n\
    record Row : Type 1 where\n  D : Type 0\n  lives : L\n\n\
    abbrev big : Row\nbig = record { D = ℕ; lives = none (mul 50 50) }\n\n\
    abbrev over : Row → Row\nover r = record { D = r.D; lives = app big.lives r.lives }\n\n\
    abbrev ref : L → Row → Row\nref κ r = record { D = r.D → r.D; lives = app κ r.lives }\n\n\
    abbrev wrap : Row → Row\nwrap r = record { D = r.D; lives = r.lives }\n\n\
    abbrev dear : L → L\ndear xs = app big.lives xs\n\n\
    abbrev ends : L → L\nends xs = app xs nil\n\nabbrev via : L → L\nvia xs = ends xs\n\n\
    axiom P : L → Type 0\n\n";

const SHORT: u64 = 2_000;

fn report(t: &str) -> DeclReport {
    let text = format!("{PRE}{t}");
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&text, stack);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        c.decls.into_iter().find(|d| d.name == "t").expect("t")
    })
}

/// `t`, admitted in few steps, by the kernel and (under a `let`, which keeps the comparison) by the elaborator.
fn short(binders: &str, from: &str, to: &str) {
    for body in ["x", "let y : TO = x in y"] {
        let names: Vec<&str> = (binders.split('(').skip(1))
            .map(|b| b.split(' ').next().expect("a name"))
            .collect();
        let (names, body) = (names.join(" "), body.replace("TO", to));
        let t = report(&format!(
            "t : {binders} → {from} → {to}\nt = λ {names} x. {body}\n"
        ));
        assert_eq!(t.status, Status::Admitted, "{from}: {:?}", t.errors);
        let steps = t.steps.elaboration + t.steps.kernel;
        assert!(steps < SHORT, "{from}, {body}: {:?}", t.steps);
    }
}

#[test]
fn a_field_that_the_projection_drops_is_not_computed() {
    for row in ["big", "(over big)"] {
        let at = |list| format!("(wrap (ref {list} {row})).D");
        short("(κ : L)", &at("κ"), &at("nil"));
        short("(κ : L)", &at("nil"), &at("κ"));
    }
}

/// The attempt on `dear` holds, so `dear` is not unfolded.
#[test]
fn a_call_that_names_the_variable_is_computed() {
    let stuck = "P (dear (app (app κ nil) nil))";
    short("(κ : L)", stuck, "P (dear (app (via κ) nil))");
    short(
        "(r : Row)",
        &stuck.replace('κ', "r.lives"),
        "P (dear (app (via r.lives) nil))",
    );
}
