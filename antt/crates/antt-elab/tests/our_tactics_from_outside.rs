

















                        .into(),
                        .map_or(name, |it| it.1)
                    code,
                    name: (RENAMED.iter().find(|it| it.0 == name))
                .collect(),
                .map(|(name, code)| NamedTactic {
                built: None,
                identity: String::new(),
                keeps_its_imports: false,
                syntax: Vec::new(),
                })
            "assumption",
            "cap",
            "cc",
            "first_of",
            "grind",
            "grind_qf",
            "grw",
            "hlevel",
            "omega",
            "Ours.Tactics" => (forms::prim().into_iter())
            "Ours.Tactics" => Ok(PluginModule {
            "reify",
            "ruleset S = (+-zero)\n\nt : {GOAL}\nt f k = simp' S refl\n"
            "rw",
            "rw⁻¹",
            "search"
            "simp",
            .expect("each root is a library");
            .find_map(|d| d.errors.first())
            .map_or(String::new(), |e| e.message.finding())
            _ => Err(format!("no module {name}")),
            _ => Vec::new(),
            return e.message.finding();
            }),
        ""
        ""
        "antt's own tactics, compiled outside antt-elab".into()
        "Ours"
        "rw' +-zero refl",
        "rw⁻¹' (← +-zero) refl",
        "simp' +-zero refl",
        &self,
        &self,
        ("rw", "(+-zero zero) refl"),
        ("rw", "zero refl"),
        ("rw⁻¹", "zero refl"),
        ("simp", "zero"),
        (c.decls.iter().filter(|d| d.status != Status::Admitted))
        )),
        // (the plug-in's one module is an empty text, which it does not build)
        [
        ]
        _: &Bracket<'_>,
        _: &Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
        _: &mut Scope<'_, '_, '_>,
        assert!(!prims.is_empty());
        assert_eq!(said(&format!("t : {GOAL}\nt f k = {call}\n")), "", "{call}");
        assert_eq!(theirs, prims);
        if let Some(e) = &c.stopped {
        let c = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
        let plugins = Plugins::new(vec![Arc::new(Ours)]).expect("one plug-in");
        let prims = said(&format!("t : {GOAL}\nt f k = {tactic} {rest}\n"));
        let texts = Map::from_iter([("Ours.Tactics".to_string(), String::new())]);
        let theirs = said(&format!("t : {GOAL}\nt f k = {tactic}' {rest}\n"));
        match name {
        match name {
        names,
        said("t : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k\nt P k h = rw' +-zero at h\n"),
        said(&format!(
        Some(antt_elab::session::Child::among(["Ours.Tactics"], name))
        unreachable!("it exports no syntax")
        unreachable!("it exports no syntax")
        }
        }
        }
    ("cc", "simp"),
    ("first_of", "search"),
    ("rw", "turn"),
    ("rw⁻¹", "rw"),
    ("search", "first_of"),
    ("simp", "cc"),
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
    ) -> Result<String, antt_elab::plugin::Refusal> {
    );
    );
    );
    // a set is read by the plug-in's `simp`
    // and a refusal is worded as `Prim`'s is
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(said("t : ℕ → ℕ\nt n = first_of' (rw' zero, search')\n"), "");
    assert_eq!(said("t : ℕ → ℕ\nt n = search'\n"), "");
    const GOAL: &str = "(f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k";
    dead_code,
    fn build(
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
    fn describe(&self) -> String {
    fn format(
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
    for (tactic, rest) in [
    for call in [
    let entry = format!("{PRE}{decls}");
    let names: Vec<&str> = forms::prim().iter().map(|(name, _)| *name).collect();
    reason = "the elaborator's crate makes the findings that these files declare"
    unused_imports,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
  suc : ℕ → ℕ
  zero : ℕ
";
#[allow(
#[path = "../src/elab/forms/mod.rs"]
#[test]
#[test]
)]
+-zero (suc n) = ap suc (+-zero n)
+-zero zero = refl
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! antt's own tactics use nothing of `antt-elab` that a plug-in's tactic could not use. This test target is a
//! crate of its own, and it compiles the very files of `src/elab/forms/`: so rustc holds that they name only public items.
//! It then runs what it compiled, handed in by a plug-in as any plug-in's tactics are. (`antt-tactics/tests/calls.rs` holds the same of their code.)
/// Its module `Ours.Tactics` exports the tactics as this crate compiled them, some under other names than in `Prim`: nothing may go by a name.
/// The first error of `PRE` and `decls`; empty if all is admitted.
];
abbrev +-zero : (n : ℕ) → n + zero ≡ n
abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
ap f p = λ i. f (p i)
const PRE: &str = "\
const RENAMED: [(&str, &str); 6] = [
data ℕ : Type 0 where
fn said(decls: &str) -> String {
fn they_are_all_here() {
fn they_work_as_a_plugins_tactics() {
from Ours.Tactics use turn as rw', rw as rw⁻¹', cc as simp', first_of as search', search as first_of'
impl Plugin for Ours {
infix 4 ◌≡◌
infixl 6 ◌+◌
mod forms;
refl {a = a} = λ _. a
struct Ours;
suc m + n = suc (m + n)
use antt_elab::hash::Map;
use antt_elab::plugin::{Bracket, NamedTactic, Plugin, PluginModule, Plugins, Scope, WithPlugins};
use antt_elab::session::{CheckOptions, MemoryModules, Status, check_with};
use std::sync::Arc;
zero + n = n
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
