
































                                cap: Line::Const,
                                s,
                                s2,
                                tubes: vec![(a, b, la), (c, d, lc)],
                            "{family}, re-admission: [{}] in {:?}: {}\n--- file ---\n{src}\n--- then ---\n{again}",
                            cap,
                            continue;
                            e.definition,
                            e.kind.name(),
                            e.message
                            out.push(Composite {
                            s,
                            s2,
                            tubes: vec![(a, b, la)],
                            });
                        "coe {r} {r2} (x. {h}) (m {j} {k})",
                        "coe {r} {r2} (x. {vj}) (m {r} {j} {k})",
                        "coe {r} {r2} (x. {vx}) (m {r} {j} {k})",
                        "gNf : {binders} → {ty}\ngNf = {nf}\n\ngSame : {binders} → Path ({ty}) (g e m j k) (gNf e m j k)\ngSame = λ e m (j k : 𝕀). ⟨_⟩ g e m j k\n"
                        "hcom {r} {r2} ({h}) [{a} = {b} ↦ y. {tube}] (m {r} {j} {k})",
                        "hcom {r} {r2} ({vj}) [{a} = {b} ↦ y. {tube}] (m {r} {j} {k})",
                        )),
                        .expect("g was admitted");
                        .normal_form("g", core_text::BY)
                        == FrontErrorKind::Kernel(antt_terms::ErrorKind::BoundaryMismatch) =>
                        at("j", face),
                        at("j", face),
                        at("k", face),
                        at("k", face),
                        at(psi.0, face),
                        at(psi.0, face),
                        at(psi.1, face),
                        at(psi.1, face),
                        Err(e) => tally.failures.push(format!(
                        for lc in [Line::Const, Line::Ua] {
                        h = h.render(face),
                        h = h.render(face),
                        if c == a {
                        j = at("j", face),
                        j = at("j", face),
                        j = at("j", face),
                        k = at("k", face)
                        k = at("k", face)
                        k = at("k", face)
                        Ok(_) => tally.readmitted += 1,
                        out.push(Composite {
                        r = at(r, face),
                        r = at(r, face),
                        r = at(r, face),
                        r = at(r, face),
                        r = at(r, face),
                        r2 = at(r2, face),
                        r2 = at(r2, face),
                        r2 = at(r2, face),
                        r2 = at(r2, face),
                        r2 = at(r2, face),
                        tube = under(a, b, format!("m y {j} {k}")),
                        tube = under(a, b, format!("m y {j} {k}")),
                        vj = v(at("j", face)),
                        vj = v(j),
                        vx = v("x"),
                        }
                        }
                        });
                    "{family}: [{}] in {:?}: {}\n--- file ---\n{src}",
                    && e.kind
                    )
                    )
                    )
                    )
                    )
                    );
                    );
                    );
                    e.definition,
                    e.kind.name(),
                    e.message
                    for &(c, d) in &eqs[i + 1..] {
                    for cap in [Line::Const, Line::UaAtX] {
                    format!(
                    format!(
                    format!(
                    format!(
                    format!(
                    h.render(&with_x)
                    let (a, b, j, k) = (
                    let (a, b, j, k) = (
                    let again = format!(
                    let mut with_x = face.to_vec();
                    let nf = session
                    match session.load(&again) {
                    with_x.push(("x", at(r2, face)));
                    }
                    }
                    }
                ));
                .any(|&(a, b, l)| a == "x" || b == "x" || l == Line::UaAtX)
                .filter(move |&b| b != a)
                .iter()
                .map(move |b| (a, b))
                .tubes
                Box::new(move |face| h.render(face)),
                Box::new(move |face| v(at("j", face))),
                Box::new(move |face| v(at("j", face))),
                Box::new(move |face| v(at(r2, face))),
                Box::new(move |face| {
                Box::new(move |face| {
                Box::new(move |face| {
                Box::new(move |face| {
                Box::new(move |face| {
                Box::new(move |face| {
                continue;
                fam.well_formed += 1;
                for la in LINES {
                format!("(m : (j k : 𝕀) → {})", h.render(&[("x", r)])),
                format!("(m : (x j k : 𝕀) → {})", v("j")),
                format!("(m : (x j k : 𝕀) → {})", v("x")),
                format!("(m : (y j k : 𝕀) → {})", h.render(&[])),
                format!("(m : (y j k : 𝕀) → {})", v("j")),
                format!("{a} = {b} ↦ z. {body}", body = under(a, b, line(l, face)))
                if e.definition.as_deref() == Some("g")
                if tally.well_formed() % readmit_every == 0 {
                let (a, b) = (at(a, face), at(b, face));
                out.push(Config::HComInComposite { h, r, r2, psi });
                tally.failures.push(format!(
                tally.skipped += 1;
                }
                }
                }),
                }),
                }),
                }),
                }),
                }),
            "coe across V",
            "coe along V",
            "coe at composite",
            "cohJ : {binders} → Sub ({t}) [j = 0 ∨ j = 1 ↦ [j = 0 ↦ {b0} | j = 1 ↦ {b1}]]\ncohJ = λ e m (j k : 𝕀). let v : {t} = g e m j k in in_s v\n\n",
            "cohJK : {binders} → Sub ({t}) [j = k ↦ {b}]\ncohJK = λ e m (j k : 𝕀). let v : {t} = g e m j k in in_s v\n",
            "cohK : {binders} → Sub ({t}) [k = 0 ∨ k = 1 ↦ [k = 0 ↦ {b0} | k = 1 ↦ {b1}]]\ncohK = λ e m (j k : 𝕀). let v : {t} = g e m j k in in_s v\n\n",
            "g : {binders} → {t}\ng = λ e m (j k : 𝕀). {b}\n\n",
            "hcom at V",
            "hcom in composite"
            "hcom {s} {s2} (Type 0) [{tubes}] ({cap})",
            "no well-formed configuration in family '{name}' ({} tried)",
            "the generator shrank: {} configurations",
            "{} configurations sampled, {} well-formed, {} normal forms re-admitted, {} ill-formed composite types skipped",
            "{} configurations, {} well-formed, {} normal forms re-admitted, {} ill-formed composite types skipped",
            ),
            ),
            ),
            ),
            ),
            .collect();
            .enumerate()
            .filter(|(i, c)| c.at_v() || i % 101 == 0)
            .iter()
            .iter()
            .map(|&(a, b, l)| {
            .map(|(_, c)| *c);
            .tubes
            // a test case — and is skipped
            // a tube disagreeing with the cap; the only way a generated configuration fails to be
            // the composite type itself is ill-formed — two tubes disagreeing where both hold, or
            b = body(&[("k", "j")])
            b = body(&[])
            b0 = body(&[("j", "0")]),
            b0 = body(&[("k", "0")]),
            b1 = body(&[("j", "1")])
            b1 = body(&[("k", "1")])
            binders,
            cap = line(self.cap, face),
            Config::CoeAcrossV { .. } => "coe across V",
            Config::CoeAcrossV { r, r2 } => (
            Config::CoeAlongV { .. } => "coe along V",
            Config::CoeAlongV { .. } | Config::CoeAcrossV { .. } | Config::HComAtV { .. }
            Config::CoeAlongV { r, r2 } => (
            Config::CoeAtComposite { .. } => "coe at composite",
            Config::CoeAtComposite { h, r, r2 } => (
            Config::HComAtV { .. } => "hcom at V",
            Config::HComAtV { r, r2, psi } => (
            Config::HComInComposite { .. } => "hcom in composite",
            Config::HComInComposite { h, r, r2, psi } => (
            configs.len()
            configs.len() > 50_000,
            DIMS.into_iter()
            Err(e)
            Err(e) => {
            fam.tried
            fam.well_formed > 0,
            for (i, &(a, b)) in eqs.iter().enumerate() {
            for psi in PSIS {
            if s == s2 {
            Ok(_) => {
            out.push(Config::CoeAtComposite { h, r, r2 });
            out.push(Config::HComAtV { r, r2, psi });
            s = at(self.s, face),
            s2 = at(self.s2, face),
            self,
            src: format!("{PRELUDE}{g}{coh_j}{coh_k}{coh_jk}"),
            tally.readmitted,
            tally.readmitted,
            tally.skipped
            tally.skipped
            tally.tried(),
            tally.tried(),
            tally.well_formed(),
            tally.well_formed(),
            tubes = tubes.join(" | "),
            ty: t,
            {
            || self
            || self.cap == Line::UaAtX
            || self.s2 == "x"
            }
            }
            }
            }
            }
            }
            })
        "a family of configurations was not run at all"
        "only {} of {} configurations were well-formed — the generator has drifted from the front end's syntax or the typing rules, and the test is close to vacuous",
        "V {d} {a} Bool {e}",
        "{} incoherent configuration(s), front-end error(s) or failed re-admission(s) among {} well-formed; first:\n{}",
        ("0", "1") | ("1", "0") => "[]".to_string(),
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
        .collect();
        .flat_map(|a| {
        .into_iter()
        4 * tally.well_formed() >= tally.tried(),
        [
        ],
        _ => body,
        a = under(d, "0", "Bool".to_string()),
        assert!(
        assert!(
        check(&tally);
        check(&tally);
        e = under(d, "0", "e".to_string())
        eprintln!(
        eprintln!(
        fam.tried += 1;
        families,
        for (r, r2) in ENDS {
        for (r, r2) in ENDS {
        for psi in PSIS {
        for s2 in DIMS {
        format!(
        Generated {
        h: &'c Composite,
        h: &'c Composite,
        let (decl_m, ty, body) = self.parts();
        let binders = format!("(e : Equiv {{0}} Bool Bool) {decl_m} (j k : 𝕀)");
        let coh_j = format!(
        let coh_jk = format!(
        let coh_k = format!(
        let comps = composites();
        let comps = composites();
        let configs = all_configs(&comps);
        let configs = all_configs(&comps);
        let fam = tally.families.entry(family).or_default();
        let family = cfg.family();
        let g = format!(
        let Generated { src, binders, ty } = cfg.render();
        let mut session = core_text::session(antt_terms::StackBudget::UNLIMITED);
        let sampled = configs
        let t = ty(&[]);
        let tally = run(configs.iter().copied(), 50);
        let tally = run(sampled, 7);
        let tubes: Vec<String> = self
        Line::Const => "Bool".to_string(),
        Line::Ua => "ua e @ z".to_string(),
        Line::UaAtX => format!("ua e @ {x}", x = at("x", face)),
        match *self {
        match self {
        match session.load(&src) {
        matches!(
        out.push(Config::CoeAcrossV { r, r2 });
        out.push(Config::CoeAlongV { r, r2 });
        psi: (&'static str, &'static str),
        psi: (&'static str, &'static str),
        r2: &'static str,
        r2: &'static str,
        r2: &'static str,
        r: &'static str,
        r: &'static str,
        r: &'static str,
        self.families.values().map(|f| f.tried).sum()
        self.families.values().map(|f| f.well_formed).sum()
        self.s == "x"
        tally.failures.is_empty(),
        tally.failures.len(),
        tally.failures[0]
        tally.tried()
        tally.well_formed(),
        tally.well_formed(),
        }
        }
        }
        }
        }
        }
        }
        }
        })
    ("0", "1"),
    ("0", "j"),
    ("1", "0"),
    ("1", "k"),
    ("j", "0"),
    ("j", "j"),
    ("j", "k"),
    ("k", "1"),
    ("k", "j"),
    ("k", "k"),
    )
    );
    );
    );
    /// '(e : …) (m : …) (j k : 𝕀)'
    /// 'coe r r2 (x. H x) (m j k)' along a line of composite types, m neutral
    /// 'hcom r r2 H [ψ ↦ y. m y j k] (m r j k)' IN a composite type (no line variable: the
    /// coe along 'x. V j Bool Bool e' — constant in x, the V dimension a free one
    /// coe along 'x. V x Bool Bool e'
    /// composite's own dimensions are j, k), tube and cap neutral
    /// configurations whose composite type was ill-formed (skipped, not test cases)
    /// evaluating anything.
    /// hcom at 'V j Bool Bool e' with a neutral tube on ψ
    /// incoherent faces, front-end errors and failed re-admissions, each with its file
    /// j = k — never g applied at the face, which a same-head comparison would accept without
    /// m's declared type, the type of 'g e m j k' under a face, and g's body under a face.
    /// the cap A: Bool, or the univalence line at the type line's variable (never Line::Ua —
    /// The file: 'g e m j k' states the operation; cohJ, cohK, cohJK put the generic value, let-bound, in
    /// the Sub type whose faces are the operation's body written at j = 0 ∨ j = 1, k = 0 ∨ k = 1,
    /// the type of 'g e m j k'
    /// there is no z at the cap)
    antt_terms::with_large_stack(|_| {
    antt_terms::with_large_stack(|_| {
    assert!(
    assert!(
    assert!(tally.readmitted > 0, "no normal form was re-admitted");
    assert_eq!(
    binders: String,
    cap: Line,
    CoeAcrossV { r: &'static str, r2: &'static str },
    CoeAlongV { r: &'static str, r2: &'static str },
    CoeAtComposite {
    Const,
    face.iter().find(|(v, _)| *v == d).map_or(d, |(_, r)| r)
    failures: Vec<String>,
    families: BTreeMap<&'static str, Family>,
    fn at_v(&self) -> bool {
    fn family(&self) -> &'static str {
    fn mentions_x(&self) -> bool {
    fn parts(&self) -> (String, Render<'_>, Render<'_>) {
    fn render(&self) -> Generated {
    fn render(&self, face: &Face<'_>) -> String {
    fn tried(&self) -> usize {
    fn well_formed(&self) -> usize {
    for (name, fam) in &tally.families {
    for (r, r2) in ENDS {
    for cfg in configs {
    for h in comps {
    for h in comps.iter().filter(|h| !h.mentions_x()) {
    for s in DIMS {
    format!(
    HComAtV {
    HComInComposite {
    let eqs: Vec<(&str, &str)> = ["x", "j", "k"]
    let families: Vec<&str> = tally.families.keys().copied().collect();
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut tally = Tally::default();
    match (a, b) {
    match l {
    out
    out
    readmitted: usize,
    s2: &'static str,
    s: &'static str,
    skipped: usize,
    src: String,
    tally
    tried: usize,
    tubes: Vec<(&'static str, &'static str, Line)>,
    ty: String,
    Ua,
    UaAtX,
    well_formed: usize,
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
    });
    });
    },
    },
    },
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Default, Debug)]
#[derive(Default, Debug)]
#[ignore]
#[path = "common/core_text.rs"]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! A generator produced tens of thousands of configurations
//! ABSTRACT equivalence e rather than a concrete one (the data is neutral either way, and a vin's
//! and cap, and the three rules at V (coe along, coe across, hcom);
//! and vins the rules build) must pass the rules' premises again. The default test runs every V
//! built at generic dimensions j, k and THEN restricted to a face (j = ε, k = ε, j = k) converts
//! coe at a composite does real work on its cap line too.
//! composite types applied to a neutral element, hcom inside a composite type with a neutral tube
//! configuration and a deterministic 1-in-101 stride of the composite families (about a thousand
//! configurations, seconds); the #[ignore]d one runs all of them (about a hundred thousand,
//! depends on the kernel's value representation. A configuration whose composite TYPE is
//! Every few well-formed results the normal form of 'g' is also written back as a definition at
//! Everything goes through antt_text::Session — source text in, verdict out — so nothing here
//! family, where coe at a composite meets a canonical box rather than a neutral, and its family
//! generic, and in_s compares the VARIABLE with each face's term under that face.
//! ill-formed (two tubes disagreeing where both hold, or a tube disagreeing with the cap) is
//! not ported (worth adding next): its box-valued element
//! of these Kan operations over NEUTRAL data and checked, for each well-formed one, that the value
//! operation, and is skipped; any other error — a front-end error anywhere, another kind in 'g',
//! or any error in a 'coh*' definition — fails the test.
//! printed annotation is then the variable e, an inferable term, so normal forms re-admit), and
//! property stays checked while the kernel's value layer changes. Ported: coe along a line of
//! Property test: face-restriction coherence of coe/hcom at V types and at formal composite
//! rejected by the kernel with BoundaryMismatch in 'g', the definition that merely states the
//! Restriction after building is the point, so the element is bound by a `let` where j and k are
//! several minutes: cargo test -p antt --test universe_coherence -- --ignored).
//! the composite's cap may itself be the univalence line at the type line's variable, so that
//! the same type and proved equal to 'g' by a reflexivity path: the kernel's own output (the boxes
//! types (hcom at a universe), generated through the text front door.
//! with the same term written at that face. This file keeps that generator as a test, so the
//! with V- and composite-typed caps. Two deliberate deviations: the univalence line is over an
/// (docs/kernel/cubical.md "Dead positions"). `body` could stay there too.
/// A dimension atom under a face substitution.
/// A face substitution: (variable, replacement) pairs.
/// A formal composite type 'hcom s s2 (Type 0) [a = b ↦ z. B | ...] A'.
/// A term renderer under a face substitution.
/// a thousand configurations.
/// A type line in z: the constant line Bool, the univalence line 'ua e @ z', or the univalence
/// A type line's body at binder z, under a face substitution.
/// covered for the composite families by the symmetric tube enumeration and the separate j- and
/// Dimension atoms a configuration draws from: x is the bound variable of a type line; j, k are
/// empty system where the substitution has made the face false. That is a dead position
/// Every composite-type shape: s ≠ s2 over all atoms (s = s2 is the cap type itself and
/// Every configuration (about a hundred thousand; several minutes).
/// Every configuration, in a fixed order; cheap to build, rendered on demand.
/// Every V configuration and a deterministic 1-in-101 stride of the composite families: about
/// exercises nothing); one tube — any variable = any other atom, along any of the three lines —
/// k-face checks, and for the V families, where V sits at j, in kind by the pairs listed.)
/// line frozen at the TYPE line's variable, 'ua e @ x' (constant in z, varying in x).
/// One configuration: which rule, at which type, between which dimensions.
/// One rendered file, with the binder telescope and result type of its 'g' kept apart for the
/// over either cap; or two tubes on different variables, the second along the constant or the
/// re-admission check.
/// result (normal forms are large, so this is rarer than the coherence check).
/// Run the configurations; re-admit the normal form of every 'readmit_every'-th well-formed
/// Shared by every generated file: booleans and the univalence line of an abstract equivalence.
/// The (r, r') pairs an operation runs between: the endpoints, an endpoint and a free dimension,
/// The faces a neutral hcom tube may sit on.
/// the free dimensions every definition abstracts over.
/// two free dimensions, and the diagonals r = r'. (The j ↔ k mirror images of the mixed pairs are
/// univalence line, over the constant cap.
/// What stands under the face `a = b`, both already under the face substitution: `body`, or the
];
const DIMS: [&str; 5] = ["0", "1", "x", "j", "k"];
const ENDS: [(&str, &str); 10] = [
const LINES: [Line; 3] = [Line::Const, Line::Ua, Line::UaAtX];
const PRELUDE: &str = "data Bool : Type 0 where\n  true  : Bool\n  false : Bool\n\nua : Equiv {0} Bool Bool → Path (Type 0) Bool Bool\nua = λ e. ⟨x⟩ V x Bool Bool e\n\n";
const PSIS: [(&str, &str); 5] = [("j", "0"), ("j", "1"), ("k", "0"), ("k", "1"), ("j", "k")];
enum Config<'c> {
enum Line {
fn all_configs(comps: &[Composite]) -> Vec<Config<'_>> {
fn at<'a>(d: &'a str, face: &Face<'a>) -> &'a str {
fn check(tally: &Tally) {
fn composites() -> Vec<Composite> {
fn face_restriction_coherence_exhaustive() {
fn face_restriction_coherence_sampled() {
fn line(l: Line, face: &Face<'_>) -> String {
fn run<'c>(configs: impl Iterator<Item = Config<'c>>, readmit_every: usize) -> Tally {
fn under(a: &str, b: &str, body: String) -> String {
fn v(d: &str) -> String {
impl Composite {
impl Config<'_> {
impl Tally {
mod core_text;
struct Composite {
struct Family {
struct Generated {
struct Tally {
type Face<'a> = [(&'static str, &'a str)];
type Render<'c> = Box<dyn Fn(&Face<'_>) -> String + 'c>;
use antt_text::FrontErrorKind;
use std::collections::BTreeMap;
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
}
}
}
