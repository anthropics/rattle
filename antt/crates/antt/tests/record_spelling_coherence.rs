// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Property test: the evaluator respects decided equality of TYPES. Two types that conversion
//! accepts as one type, spelled differently, must give convertible results under hcom, its
//! filler, hcom between variable endpoints and coe, and a definition applied to the one type must
//! agree with the operation written at the other (the three links a ≡ b ≡ c with a ≡ c). This is
//! the requirement docs/soundness-ledger.md states beside I6's three lemmas ("the argument also
//! needs the EVALUATOR to respect decided equality of types"): without it a folded application
//! compared by its arguments is accepted where its unfolding is refused, and the decided equality
//! is neither transitive nor preserved by unfolding. Each operation's equation is asked twice, at
//! the one spelling of the type and at the other, so conversion is also directed by both (lemma L2
//! there).
//!
//! It covers, of a larger family of attacks on spellings, seven of its eleven
//! operations, three of its four respellings and four of its positions, plus a declared record's
//! parameter. A type X that sits in a
//! later field of a record is respelled as a term that mentions an EARLIER FIELD and drops it (a
//! β-redex, a definition applied, a projection from a record literal, and a let-bound constant
//! family applied — the family's let binds the field itself), inside records of two to four
//! fields, under a Π, in a path type, and as the parameter of a data type and of a declared
//! record. hcom at a record once chose plain hcom or com per field, by whether the field's type as
//! spelled mentions an earlier field (the per-field choice); the four respellings differ only in
//! what conversion must do to see one type (β, δ, a let, a projection). The controls respell X at
//! a context variable, at a Π-bound variable, or beneath a family that truly depends on the
//! earlier field: no per-field choice could differ there.
//! Not covered (worth adding next): the family's other four operations (coe along a moving line
//! between fixed and between variable endpoints, com written out as hcom of coe, hcom at a type
//! reached through a path's endpoint annotation); its other positions (a record nested in a
//! record, a respelling after or around a truly dependent field of the same record, a
//! two-dimensional extension type over a record, the positional A × B, V types and formal
//! composite types around a record); a declared record of two or more fields against the
//! structural type with the same fields; indexed families; higher inductive types with record
//! parameters; the surface language.
//!
//! Which questions can see a per-field choice: the five hcom questions and the links, and coe only
//! where the record sits in a path type (coe at a path type is com in the family; coe at a record
//! chooses nothing). The rest, and the controls, ask that nothing else is spelling-sensitive.
//! 352 questions, about half a second: no sampling.
//!
//! Everything goes through antt_text::Session — core-format text in, verdict out — so the test
//! depends on nothing of the kernel's representation. A pair's questions are loaded one after
//! another into one session, each its own block of definitions, so a refusal in one does not hide
//! the others.

/// Shared by every generated file.
const PRELUDE: &str = "data List (X : Type 0) : Type 0 where\n  nil : List X\n  cons : X → List X → List X\n\nrecord W (X : Type 0) : Type 0 where\n  un : X\n\nKst : (E : Type 0) (X : Type 0) → E → Type 0\nKst = λ E X _. X\n\ng : (T : Type 0) → T → T\ng = λ T x. hcom 0 1 T [] x\n\n";

/// How a type X is respelled as a term that mentions e : E and drops it.
#[derive(Clone, Copy, Debug)]
enum Noise {
    Redex,
    Definition,
    Let,
    Projection,
}

const NOISES: [Noise; 4] = [
    Noise::Redex,
    Noise::Definition,
    Noise::Let,
    Noise::Projection,
];

impl Noise {
    fn spell(self, x: &str, e: &str, e_ty: &str) -> String {
        match self {
            Noise::Redex => format!("((the ({e_ty} → Type 0) (λ _. {x})) {e})"),
            Noise::Definition => format!("(Kst {e_ty} {x} {e})"),
            Noise::Let => format!("(let f : {e_ty} → Type 0 = λ _. {x} in f {e})"),
            Noise::Projection => {
                format!("((the {{at : {e_ty}; ty : Type 0}} (record {{at = {e}; ty = {x}}})).ty)")
            }
        }
    }
}

/// How a subterm is respelled: the type X, the earlier thing e it mentions and drops, e's type.
type Respell = dyn Fn(&str, &str, &str) -> String;

/// A Kan operation: its name in a failure list, and its text at a type, an element and a tube
/// body at stage j.
type Operation = (&'static str, fn(&str, &str, &str) -> String);

/// A type with its respellable positions left open: render is given the respelling to apply at
/// each. cap is the element composed, written over a variable t of the schema's type (at the data
/// type the list 'cons h t', so that composition meets a constructor).
struct Schema {
    name: &'static str,
    /// binders shared by every definition, after (A B C : Type 0)
    extra_binders: &'static str,
    extra_lams: &'static str,
    extra_args: &'static str,
    render: fn(&Respell) -> String,
    cap: &'static str,
    /// a tube's body, j free, equal to cap at j = 0; None: p @ j for the bound path p from cap to cap
    tube: Option<&'static str>,
}

fn plain(x: &str, _e: &str, _e_ty: &str) -> String {
    x.to_string()
}

const SCHEMAS: [Schema; 11] = [
    Schema {
        name: "two fields",
        extra_binders: "",
        extra_lams: "",
        extra_args: "",
        render: |n| format!("{{x : A; y : {}}}", n("B", "x", "A")),
        cap: "t",
        tube: None,
    },
    Schema {
        name: "three fields, the third respelled at the first",
        extra_binders: "",
        extra_lams: "",
        extra_args: "",
        render: |n| format!("{{x : A; y : B; z : {}}}", n("C", "x", "A")),
        cap: "t",
        tube: None,
    },
    Schema {
        name: "three fields, a chain: the third depends on the respelled second",
        extra_binders: " (D : B → Type 0)",
        extra_lams: " D",
        extra_args: " D",
        render: |n| format!("{{x : A; y : {}; z : D y}}", n("B", "x", "A")),
        cap: "t",
        tube: None,
    },
    Schema {
        name: "four fields, two respelled",
        extra_binders: "",
        extra_lams: "",
        extra_args: "",
        render: |n| {
            format!(
                "{{x : A; y : B; z : {}; w : {}}}",
                n("C", "y", "B"),
                n("A", "z", "C")
            )
        },
        cap: "t",
        tube: None,
    },
    Schema {
        name: "control: respelled at a context variable",
        extra_binders: " (a0 : A)",
        extra_lams: " a0",
        extra_args: " a0",
        render: |n| format!("{{x : A; y : {}}}", n("B", "a0", "A")),
        cap: "t",
        tube: None,
    },
    Schema {
        name: "control: respelled at a Π-bound variable",
        extra_binders: "",
        extra_lams: "",
        extra_args: "",
        render: |n| format!("((c : C) → {{x : A; y : {}}})", n("B", "c", "C")),
        cap: "t",
        tube: None,
    },
    Schema {
        name: "control: a truly dependent family, respelled beneath it",
        extra_binders: " (D : A → Type 0)",
        extra_lams: " D",
        extra_args: " D",
        render: |n| format!("{{x : A; y : {}}}", n("(D x)", "x", "A")),
        cap: "t",
        tube: None,
    },
    Schema {
        name: "a record under a Π",
        extra_binders: "",
        extra_lams: "",
        extra_args: "",
        render: |n| format!("(C → {{x : A; y : {}}})", n("B", "x", "A")),
        cap: "t",
