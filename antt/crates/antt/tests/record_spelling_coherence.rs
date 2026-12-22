













                            "{} / {noise:?} / {what}: [{}] in {}",
                            e.definition.as_deref().unwrap_or("-")
                            e.kind.name(),
                            format!("{label}: {}\n--- file ---\n{header}{block}", e.message)
                            schema.name,
                        "{} / {noise:?} / the shared declarations: [{}] in {}",
                        );
                        e.definition.as_deref().unwrap_or("-")
                        e.kind.name(),
                        failed.push(label);
                        first.get_or_insert_with(|| {
                        format!("{label}: {}\n--- file ---\n{header}", e.message)
                        let label = format!(
                        schema.name,
                        });
                    );
                    // generated text is malformed; counted as one question, the pair's eight unasked
                    // the premise failed: the two types are not one type to conversion, or the
                    antt_elab::session::kernel::core_session(antt_terms::StackBudget::UNLIMITED);
                    continue;
                    failed.push(label);
                    first.get_or_insert_with(|| {
                    if let Err(e) = session.load(&block) {
                    let label = format!(
                    tried += 1;
                    tried += 1;
                    }
                    });
                "{{x : A; y : B; z : {}; w : {}}}",
                for (what, block) in blocks {
                format!("((the {{at : {e_ty}; ty : Type 0}} (record {{at = {e}; ty = {x}}})).ty)")
                if let Err(e) = session.load(&header) {
                let Generated { header, blocks } = render(schema, noise);
                let mut session =
                n("A", "z", "C")
                n("C", "y", "B"),
                }
                }
            "sameAtT2n{i} : {binders} → Path ({tt2}) (opA{i} {args}) (opB{i} {args})\nsameAtT2n{i} = {lams} ⟨_⟩ opA{i} {args}\n"
            "same{i} : {binders} → Path ({tt1}) (opA{i} {args}) (opB{i} {args})\nsame{i} = {lams} ⟨_⟩ opA{i} {args}\n\n"
            "{tried} questions over {} pairs of types",
            "{} of {tried} questions were refused; all must be accepted, because hcom and coe at two spellings of one type must agree (docs/soundness-ledger.md, I6):\n  {}\nthe first in full:\n{}",
            )
            failed.is_empty(),
            failed.join("\n  "),
            failed.len(),
            first.unwrap_or_default()
            for noise in NOISES {
            format!(
            Noise::Definition => format!("(Kst {e_ty} {x} {e})"),
            Noise::Let => format!("(let f : {e_ty} → Type 0 = λ _. {x} in f {e})"),
            Noise::Projection => {
            Noise::Redex => format!("((the ({e_ty} → Type 0) (λ _. {x})) {e})"),
            op(&format!("({tt1})"), el, &tube),
            op(&format!("({tt2})"), el, &tube),
            SCHEMAS.len() * NOISES.len()
            }
            }
        "coe along the constant line, between variable endpoints",
        "linkAB : {binders} → Path ({tt1}) (g ({tt1}) {el}) (g ({tt2}) {el})\nlinkAB = {lams} ⟨_⟩ g ({tt1}) {el}\n\n"
        "linkAC : {binders} → Path ({tt1}) (g ({tt1}) {el}) (atT2 {args})\nlinkAC = {lams} ⟨_⟩ atT2 {args}\n"
        "linkBC : {binders} → Path ({tt1}) (g ({tt2}) {el}) (atT2 {args})\nlinkBC = {lams} ⟨_⟩ atT2 {args}\n\n"
        "the three links through a shared definition".to_string(),
        &format!("tyEq : {ctx} → Path (Type 0) ({tt1}) ({tt2})\ntyEq = λ A B C{xl}. ⟨_⟩ {tt1}\n\n");
        );
        );
        );
        );
        );
        // the equation, with conversion directed by the one spelling and then by the other
        assert!(
        b += &format!(
        b += &format!(
        b += &format!("opB{i} : {binders} → {tt1}\nopB{i} = {lams} {o2}\n\n");
        blocks.push((what.to_string(), b));
        cap: "(cons h t)",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        cap: "t",
        eprintln!(
        extra_args: " a0",
        extra_args: " D",
        extra_args: " D",
        extra_args: " h q",
        extra_args: " u",
        extra_args: "",
        extra_args: "",
        extra_args: "",
        extra_args: "",
        extra_args: "",
        extra_args: "",
        extra_binders: " (a0 : A)",
        extra_binders: " (D : A → Type 0)",
        extra_binders: " (D : B → Type 0)",
        extra_binders: " (h : {x : A; y : B}) (q : Path {x : A; y : B} h h)",
        extra_binders: " (u : {x : A; y : B})",
        extra_binders: "",
        extra_binders: "",
        extra_binders: "",
        extra_binders: "",
        extra_binders: "",
        extra_binders: "",
        extra_lams: " a0",
        extra_lams: " D",
        extra_lams: " D",
        extra_lams: " h q",
        extra_lams: " u",
        extra_lams: "",
        extra_lams: "",
        extra_lams: "",
        extra_lams: "",
        extra_lams: "",
        extra_lams: "",
        for schema in &SCHEMAS {
        format!("coe 0 1 (z. {ty}) {el}")
        format!("hcom 0 1 {ty} [] {el}")
        format!("hcom 0 1 {ty} [k = 0 ↦ j. {tu} | k = 1 ↦ j. {el}] {el}")
        format!("hcom 0 1 {ty} [k = 0 ↦ j. {tu}] {el}")
        format!("hcom 0 s {ty} [k = 0 ↦ j. {tu} | k = 1 ↦ j. {el}] {el}")
        format!("hcom r s {ty} [] {el}")
        let (o1, o2) = (
        let mut b = format!("opA{i} : {binders} → {tt1}\nopA{i} = {lams} {o1}\n\n");
        let mut failed: Vec<String> = Vec::new();
        let mut first: Option<String> = None;
        let mut tried = 0;
        links,
        match self {
        name: "a data type's parameter, a constructor composed",
        name: "a declared record's parameter",
        name: "a path type over a record type",
        name: "a record under a Π",
        name: "control: a truly dependent family, respelled beneath it",
        name: "control: respelled at a context variable",
        name: "control: respelled at a Π-bound variable",
        name: "four fields, two respelled",
        name: "three fields, a chain: the third depends on the respelled second",
        name: "three fields, the third respelled at the first",
        name: "two fields",
        None => "p @ j".to_string(),
        render: |n| format!("((c : C) → {{x : A; y : {}}})", n("B", "c", "C")),
        render: |n| format!("(C → {{x : A; y : {}}})", n("B", "x", "A")),
        render: |n| format!("(List {{x : A; y : {}}})", n("B", "x", "A")),
        render: |n| format!("(Path {{x : A; y : {}}} u u)", n("B", "x", "A")),
        render: |n| format!("(W {{x : A; y : {}}})", n("B", "x", "A")),
        render: |n| format!("{{x : A; y : B; z : {}}}", n("C", "x", "A")),
        render: |n| format!("{{x : A; y : {}; z : D y}}", n("B", "x", "A")),
        render: |n| format!("{{x : A; y : {}}}", n("(D x)", "x", "A")),
        render: |n| format!("{{x : A; y : {}}}", n("B", "a0", "A")),
        render: |n| format!("{{x : A; y : {}}}", n("B", "x", "A")),
        render: |n| {
        Some(tu) => tu.to_string(),
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: None,
        tube: Some("(cons (q @ j) t)"),
        |ty, el, _| format!("coe r s (z. {ty}) {el}"),
        }
        }
        },
    (
    ("coe along the constant line", |ty, el, _| {
    ("hcom between variable endpoints", |ty, el, _| {
    ("hcom, no tube", |ty, el, _| {
    ("hcom, one tube", |ty, el, tu| {
    ("hcom, two tubes", |ty, el, tu| {
    ("the filler", |ty, el, tu| {
    ));
    ),
    );
    );
    );
    // and the first against the last
    // other (compared by their arguments), g at the other against the operation written there,
    // the three links through the shared definition g: g at the one type against g at the
    /// a tube's body, j free, equal to cap at j = 0; None: p @ j for the bound path p from cap to cap
    /// binders shared by every definition, after (A B C : Type 0)
    antt_terms::with_large_stack(|_| {
    blocks.push((
    blocks: Vec<(String, String)>,
    cap: &'static str,
    Definition,
    extra_args: &'static str,
    extra_binders: &'static str,
    extra_lams: &'static str,
    fn spell(self, x: &str, e: &str, e_ty: &str) -> String {
    for (i, (what, op)) in OPERATIONS.iter().enumerate() {
    Generated { header, blocks }
    header +=
    header += &format!("T1 : {ctx} → Type 0\nT1 = λ A B C{xl}. {t1}\n\n");
    header += &format!("T2 : {ctx} → Type 0\nT2 = λ A B C{xl}. {t2}\n\n");
    header: String,
    let (xl, xa) = (schema.extra_lams, schema.extra_args);
    let args = format!("A B C{xa} t p k r s");
    let at_t2 = OPERATIONS[0].1(&format!("({tt2})"), el, &tube);
    let binders = format!("{ctx} (t : {tt1}) (p : Path ({tt1}) {el} {el}) (k r s : 𝕀)");
    let ctx = format!("(A B C : Type 0){xb}");
    let el = schema.cap;
    let lams = format!("λ A B C{xl} t p (k r s : 𝕀).");
    let mut blocks = Vec::new();
    let mut header = String::from(PRELUDE);
    let mut links = format!("atT2 : {binders} → {tt1}\natT2 = {lams} {at_t2}\n\n");
    let t1 = (schema.render)(&plain);
    let t2 = (schema.render)(&move |x, e, e_ty| noise.spell(x, e, e_ty));
    let tt1 = format!("T1 A B C{xa}");
    let tt2 = format!("T2 A B C{xa}");
    let tube = match schema.tube {
    let xb = schema.extra_binders;
    Let,
    links += &format!(
    links += &format!(
    links += &format!(
    name: &'static str,
    Noise::Definition,
    Noise::Let,
    Noise::Projection,
    Noise::Redex,
    Projection,
    Redex,
    render: fn(&Respell) -> String,
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    Schema {
    tube: Option<&'static str>,
    x.to_string()
    }
    }
    }),
    }),
    }),
    }),
    }),
    }),
    });
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    };
#[derive(Clone, Copy, Debug)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! 352 questions, about half a second: no sampling.
//! a context variable, at a Π-bound variable, or beneath a family that truly depends on the
//! accepts as one type, spelled differently, must give convertible results under hcom, its
//! agree with the operation written at the other (the three links a ≡ b ≡ c with a ≡ c). This is
//! another into one session, each its own block of definitions, so a refusal in one does not hide
//! between fixed and between variable endpoints, com written out as hcom of coe, hcom at a type
//! chooses nothing). The rest, and the controls, ask that nothing else is spelling-sensitive.
//! compared by its arguments is accepted where its unfolding is refused, and the decided equality
//! composite types around a record); a declared record of two or more fields against the
//! depends on nothing of the kernel's representation. A pair's questions are loaded one after
//! earlier field: no per-field choice could differ there.
//! Everything goes through antt_text::Session — core-format text in, verdict out — so the test
//! family applied — the family's let binds the field itself), inside records of two to four
//! fields, under a Π, in a path type, and as the parameter of a data type and of a declared
//! filler, hcom between variable endpoints and coe, and a definition applied to the one type must
//! is neither transitive nor preserved by unfolding. Each operation's equation is asked twice, at
//! It covers, of a larger family of attacks on spellings, seven of its eleven
//! later field of a record is respelled as a term that mentions an EARLIER FIELD and drops it (a
//! needs the EVALUATOR to respect decided equality of types"): without it a folded application
//! Not covered (worth adding next): the family's other four operations (coe along a moving line
//! operations, three of its four respellings and four of its positions, plus a declared record's
//! parameter. A type X that sits in a
//! parameters; the surface language.
//! Property test: the evaluator respects decided equality of TYPES. Two types that conversion
//! reached through a path's endpoint annotation); its other positions (a record nested in a
//! record, a respelling after or around a truly dependent field of the same record, a
//! record. hcom at a record once chose plain hcom or com per field, by whether the field's type as
//! spelled mentions an earlier field (the per-field choice); the four respellings differ only in
//! structural type with the same fields; indexed families; higher inductive types with record
//! the one spelling of the type and at the other, so conversion is also directed by both (lemma L2
//! the others.
//! the requirement docs/soundness-ledger.md states beside I6's three lemmas ("the argument also
//! there).
//! two-dimensional extension type over a record, the positional A × B, V types and formal
//! what conversion must do to see one type (β, δ, a let, a projection). The controls respell X at
//! where the record sits in a path type (coe at a path type is com in the family; coe at a record
//! Which questions can see a per-field choice: the five hcom questions and the links, and coe only
//! β-redex, a definition applied, a projection from a record literal, and a let-bound constant
/// A generated configuration: the shared declarations, then one block of definitions per
/// A Kan operation: its name in a failure list, and its text at a type, an element and a tube
/// A type with its respellable positions left open: render is given the respelling to apply at
/// body at stage j.
/// each. cap is the element composed, written over a variable t of the schema's type (at the data
/// How a subterm is respelled: the type X, the earlier thing e it mentions and drops, e's type.
/// How a type X is respelled as a term that mentions e : E and drops it.
/// question.
/// Shared by every generated file.
/// The operations; dimensions k, r, s are in scope.
/// type the list 'cons h t', so that composition meets a constructor).
];
];
];
const NOISES: [Noise; 4] = [
const OPERATIONS: [Operation; 7] = [
const PRELUDE: &str = "data List (X : Type 0) : Type 0 where\n  nil : List X\n  cons : X → List X → List X\n\nrecord W (X : Type 0) : Type 0 where\n  un : X\n\nKst : (E : Type 0) (X : Type 0) → E → Type 0\nKst = λ E X _. X\n\ng : (T : Type 0) → T → T\ng = λ T x. hcom 0 1 T [] x\n\n";
const SCHEMAS: [Schema; 11] = [
enum Noise {
fn kan_operations_agree_at_two_spellings_of_one_type() {
fn plain(x: &str, _e: &str, _e_ty: &str) -> String {
fn render(schema: &Schema, noise: Noise) -> Generated {
impl Noise {
struct Generated {
struct Schema {
type Operation = (&'static str, fn(&str, &str, &str) -> String);
type Respell = dyn Fn(&str, &str, &str) -> String;
}
}
}
}
}
}
}
