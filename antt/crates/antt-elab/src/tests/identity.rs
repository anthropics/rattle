// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a plug-in's code does stands in no text. For a module that antt takes from the cache it does not run the code that made the module, so
//! it cannot see that the code has changed: the plug-in says so, by [`PluginModule::identity`]. By that field's doc the identity vouches for
//! what [`Plugin::build`] makes of a use of the module's syntax, where [`Plugin::extent`] says that such a use ends, the groups that
//! [`Plugin::fill`] submits, and what a tactic of the module gives for a call ([`Plugin::tactics`]). A program that is linked anew has another
//! build id and finds the cache cold. In one that has fixed its own build id, nothing but the identity vouches for the four
//! (docs/packaging.md §4.3a).
//!
//! Here the modules of one tree rest on the four ([`WAYS`]). The syntax and the tactic are reached by a `use` line, under another name, by a
//! path, through a module that hands the name on, in a `where`, in a signature, from inside a use of syntax, from a text that another
//! module's filling has antt read, and from a module above that only opens what was made. Each of the four is changed by itself, and no
//! text with it ([`PARTS`]). Then the tree is checked COLD, over an empty cache folder, and WARM, over a copy of the folder from before the
//! change. The two must agree as in `tests/filled.rs`: in what is said of each module, in the kernel's items, and in the checked files that
//! they leave. Four more runs are held to the cold one:
//! - one that leaves unopened what it can: in what it says, and in the files that it leaves;
//! - one over what the warm run left: in what it says, and in which files it takes;
//! - one that finds the record packs from before the change and no checked file: as the warm one;
//! - one over what the warm run left with the change undone, which is held to the run from before the change.
//!
//! **That each module would show a stale file** is seen twice for each change. What a cold run says or holds of a module moves at
//! exactly the changes that the module is listed with. And a plug-in that changes what it does and keeps its identities is served what it made
//! before, in every module: so the identity is what holds each of them. (From the packs alone that is so only of the tactic: the
//! plug-in is asked again for all that it builds, and a record's key is of what was built.)
//!
//! # What it does not hold
//! - The handles under which a filling asks for its places, which the identity vouches for too: this plug-in asks for none, and states each line at one and the same.
//!   (`tests/filled.rs` plants other handles under an identity that does not say so, and sees them.)
//! - A change of the identity together with an edit; a check that holds a part ([`crate::carried`]); two plug-ins; more threads than one.
//! - [`Plugin::format`], on which no cached file rests.

use super::filled::{files, installed, kernel_items, said, taken};
use super::plugin::count;
use crate::build::Node;
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltModule, Filling, LexScope, NamedTactic, Opening, Plugin, PluginModule, Plugins,
    Refusal, Scope, WithPlugins,
};
use crate::session::entry::GuestScope;
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, check_modules,
};
use crate::span::Span;
use crate::tactic::{Mode, Place, Shape, Tactic};
use std::path::Path;
use std::sync::Arc;

/// What the plug-in's code does that no text says.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Does {
    /// [`Plugin::build`]: `⟦…⟧` is the sum of the digits in its body, times this (a body is read no further)
    scale: u32,
    /// [`Plugin::extent`]: a use ends at the first closer, and not at the one that pairs with its opener
    first_closer: bool,
    /// [`Plugin::fill`]: `Mv.Gen.made` is this number
    made: u32,
    /// the tactic: `either a b` gives `b`, and not `a`
    second: bool,
}

const AT_FIRST: Does = Does {
    scale: 1,
    first_closer: false,
    made: 1,
    second: false,
};

/// One of the four things that an identity vouches for.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Part {
    Build,
    Extent,
    Fill,
    Tactic,
}
use Part::{Build, Extent, Fill, Tactic as OfATactic};

/// Each of the four, with what the plug-in does once that one alone has changed.
const PARTS: [(Part, Does); 4] = [
    (
        Build,
        Does {
            scale: 2,
            ..AT_FIRST
        },
    ),
    (
        Extent,
        Does {
            first_closer: true,
            ..AT_FIRST
        },
    ),
    (
        Fill,
        Does {
            made: 2,
            ..AT_FIRST
        },
    ),
    (
        OfATactic,
        Does {
            second: true,
            ..AT_FIRST
        },
    ),
];

/// The plug-in. `says` is what its modules' identities state of what it does: the same, but in a control.
struct Moves {
    does: Does,
    says: Does,
}

/// `either a b`: one of the two, checked against the goal. The other it leaves.
struct Either {
    second: bool,
}

impl Tactic for Either {
    fn runs(&self) -> Option<crate::tactic::Runs> {
        crate::tactic::Runs::asking(&[])
    }
    fn answer(
        &self,
        tc: &mut crate::tactic::on_values::Tc<'_, '_>,
        given: crate::tactic::on_values::Given,
    ) -> crate::tactic::on_values::Res<crate::tactic::on_values::Made> {
        Ok(crate::tactic::on_values::Made::of(
            tc.rest(given.rests[self.second as usize], None),
        ))
    }
    fn shapes(&self) -> &'static [Shape] {
        &[Shape {
            places: &[Place::Term, Place::Term],
            mode: Mode::Check,
            shown: "a b",
        }]
    }
    fn summary(&self) -> &'static str {
        "`a`, or `b`"
    }
}

/// The text of `Mv.Gen`, for places alone.
const GEN: &str = "made";

/// The text of `Mv.Own`: the name of what it declares, and a term of antt's, which uses `Mv.Syn`'s syntax.
const OWN: &str = "own = { ⟦2⟧ }";

/// The text of `Mv.OwnCall`: the same, with a term that calls `Mv.Tac`'s tactic.
const OWN_CALL: &str = "own = { either zero (suc zero) }";

fn place(src: &str, what: &str) -> Span {
    let at = src.find(what).expect("in the text");
    Span::new(at, at + what.len())
}

impl Plugin for Moves {
    fn root(&self) -> &str {
        "Mv"
    }
    fn describe(&self) -> String {
        "this test".into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let all = [
            "Mv.Nat",
            "Mv.Syn",
            "Mv.Tac",
            "Mv.Gen",
            "Mv.Own",
            "Mv.OwnCall",
        ];
        Some(Child::among(all, name))
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |text: &str, imports: &[&str]| {
            Some(BuiltModule {
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                    text,
                    crate::span::Handle(0),
                )],
                imports: (imports.iter())
                    .map(|module| crate::plugin::BuiltImport {
                        module: module.to_string(),
                        at: crate::span::Handle(0).into(),
                    })
                    .collect(),
                uses: Vec::new(),
                ..BuiltModule::default()
            })
        };
        let Does {
            scale,
            first_closer,
            made,
            second,
        } = self.says;
        let none: &[&str] = &[];
        let (built, syntax, identity) = match name {
            "Mv.Nat" => (None, none, String::new()),
            "Mv.Syn" => (
                None,
                &["⟦◌⟧", "⌜◌⌝"][..],
                format!("scale {scale}, first closer {first_closer}"),
            ),
            "Mv.Tac" => (None, none, format!("second {second}")),
            "Mv.Gen" => (built(GEN, &["Mv.Nat"]), none, format!("made {made}")),
            // (what these two submit rests on the code of another module, and on none of their own that changes)
            "Mv.Own" => (built(OWN, &["Mv.Nat", "Mv.Syn"]), none, String::new()),
            "Mv.OwnCall" => (built(OWN_CALL, &["Mv.Nat", "Mv.Tac"]), none, String::new()),
            _ => return Err(format!("no module {name}")),
        };
        Ok(PluginModule {
            built,
            syntax: syntax.iter().map(|s| s.to_string()).collect(),
            identity,
            keeps_its_imports: false,
        })
    }
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        let either = || NamedTactic {
            name: "either".into(),
            code: std::sync::Arc::new(Either {
                second: self.does.second,
            }),
        };
        (name == "Mv.Tac").then(either).into_iter().collect()
    }
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        match self.does.first_closer {
            false => cx.pair(),
            true => (cx.text()[at.from..].find(at.close))
                .map(|n| at.from + n)
                .ok_or_else(|| Refusal::new(Span::new(at.from, at.from), "it is not closed")),
        }
    }
    fn build(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        // (`⌜…⌝` is the term of antt's in its body. `⟦made⟧` is `Mv.Gen.made`, which `Mv.Syn`'s text imports and the text in hand need not.)
        if at.export == "⌜◌⌝" {
            return cx.term(at.body);
        }
        if at.text() == "made" {
            let made = cx.export("Mv.Gen", &super::nm("made"))[0];
            return Ok(cx.group().global(made, at.whole));
        }
        let [zero, suc] = ["zero", "suc"].map(|name| cx.export("Mv.Nat", &super::nm(name))[0]);
        let digits: u32 = at.text().chars().filter_map(|c| c.to_digit(10)).sum();
        let n = digits * self.does.scale;
        Ok(count(cx.group(), (zero, suc), n, at.whole))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "nothing is formatted here"))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let nat = m.import("Mv.Nat").expect("stated").as_ref();
        let nat = std::sync::Arc::clone(nat.expect("loaded"));
        let id = |name: &str| nat.named(name)[0].global;
        let mut g = m.builder().group(&[], &[]);
        let (declares, body) = match name {
            "Mv.Gen" => {
                let at = place(GEN, "made");
                let made = count(&mut g, (id("zero"), id("suc")), self.does.made, at);
                (at, made)
            }
            _ => {
                let scope = GuestScope {
                    uses: super::leaves(match name {
                        "Mv.Own" => &["Mv.Syn.{syntax ⟦◌⟧}"],
                        _ => &["Mv.Nat.{zero, suc}", "Mv.Tac.{either}"],
                    }),
                    ..Default::default()
                };
                let text = m.written(0);
                let (from, to) = (place(text, "{ ").end, place(text, " }").start);
                let term = Span::new(from as usize, to as usize);
                let read = m.term(&mut names, &mut g, term, &scope)?;
                (place(text, "own"), read)
            }
        };
        let ty = g.global(id("ℕ"), declares);
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), declares);
        let name = names.name(&super::nm(declares.text(m.written(0))), declares)?;
        let out = m.submit(&names, &g.function(name, ty)?);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        Ok(())
    }
}

/// The texts of the plug-in's modules that it does not build.
const ITS_TEXTS: [(&str, &str); 3] = [
    (
        "Mv.Nat",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : ℕ → ℕ → Type 0\n◌≡◌ a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub refl : (a : ℕ) → a ≡ a\nrefl a = λ _. a\n",
    ),
    ("Mv.Syn", "use Mv.Nat\nuse Mv.Gen\n"),
    ("Mv.Tac", ""),
];

/// A module of the tree, its text (none, if the plug-in builds it), and the changes at which what a check from nothing says or holds of
/// it moves.
const WAYS: [(&str, &str, &[Part]); 24] = [
    // the syntax (which no module hands on: a `pub use` of it is refused)
    (
        "Direct",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = ⟦2⟧\n",
        &[Build],
    ),
    (
        "Renamed",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧ as ⟪◌⟫\n\nabbrev pub a : ℕ\na = ⟪2⟫\n",
        &[Build],
    ),
    (
        "InAWhere",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\n\nabbrev pub a : ℕ\na = go\n  where\n    go : ℕ\n    go = ⟦2⟧\n",
        &[Build],
    ),
    (
        "InASignature",
        "from Mv.Nat use ◌≡◌, refl\nfrom Mv.Syn use syntax ⟦◌⟧\n\npub p : ⟦2⟧ ≡ ⟦2⟧\np = refl ⟦2⟧\n",
        &[Build],
    ),
    // (it uses no syntax: it opens what was made of one)
    (
        "Above",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Direct use a\n\np : a ≡ suc (suc zero)\np = refl a\n",
        &[Build],
    ),
    // (a closer inside a body: once a use ends at the first closer, a closer is left over)
    (
        "Nested",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\n\nabbrev pub n : ℕ\nn = ⟦1 ⟦2⟧⟧\n",
        &[Build, Extent],
    ),
    // (above a module that a change breaks)
    (
        "AboveNested",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Nested use n\n\np : n ≡ suc (suc (suc zero))\np = refl n\n",
        &[Build, Extent],
    ),
    // (a use inside a use, which antt reads for the plug-in)
    (
        "InABody",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧, syntax ⌜◌⌝\n\nabbrev pub a : ℕ\na = ⌜ ⟦2⟧ ⌝\n",
        &[Build],
    ),
    ("Mv.Own", "", &[Build]),
    (
        "AboveOwn",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Own use own\n\np : own ≡ suc (suc zero)\np = refl own\n",
        &[Build],
    ),
    // the tactic
    (
        "Calls",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "CallsRenamed",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Tac use either as one-of\n\nabbrev pub c : ℕ\nc = one-of zero (suc zero)\n",
        &[OfATactic],
    ),
    ("HandsOn", "pub from Mv.Tac use either\n", &[]),
    (
        "CallsThrough",
        "from Mv.Nat use ℕ, zero, suc\nfrom HandsOn use either\n\nabbrev pub c : ℕ\nc = either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "CallsByAPath",
        "from Mv.Nat use ℕ, zero, suc\nuse Mv.Tac\n\nabbrev pub c : ℕ\nc = Tac.either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "CallsInAWhere",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = go\n  where\n    go : ℕ\n    go = either zero (suc zero)\n",
        &[OfATactic],
    ),
    (
        "AboveACall",
        "from Mv.Nat use ◌≡◌, refl, zero\nfrom Calls use c\n\np : c ≡ zero\np = refl c\n",
        &[OfATactic],
    ),
    (
        "CallsInASignature",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Tac use either\n\npub p : either zero (suc zero) ≡ zero\np = refl zero\n",
        &[OfATactic],
    ),
    (
        "CallsInABody",
        "from Mv.Nat use ℕ, zero, suc\nfrom Mv.Syn use syntax ⌜◌⌝\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = ⌜ either zero (suc zero) ⌝\n",
        &[OfATactic],
    ),
    ("Mv.OwnCall", "", &[OfATactic]),
    // both in one declaration
    (
        "Both",
        "from Mv.Nat use ℕ\nfrom Mv.Syn use syntax ⟦◌⟧\nfrom Mv.Tac use either\n\nabbrev pub c : ℕ\nc = either ⟦1⟧ ⟦2⟧\n",
        &[Build, OfATactic],
    ),
    // the filling
    ("Mv.Gen", "", &[Fill]),
    (
        "AboveGen",
        "from Mv.Nat use ◌≡◌, refl, zero, suc\nfrom Mv.Gen use made\n\np : made ≡ suc zero\np = refl made\n",
        &[Fill],
