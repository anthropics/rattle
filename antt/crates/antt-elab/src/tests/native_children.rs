// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The child modules of a native extension's module.

use crate::names::NameTable;
use crate::session::entry::{Entry, GuestScope, ImportLine};
use crate::session::{
    Cache, CheckOptions, Checked, MemoryModules, ModuleOrigin, NoModules, check_modules, check_with,
};
use crate::span::Span;
use antt_terms::StackBudget;
use antt_terms::native::{ExtensionRef, NativeExtension, NativeModule, NativeRegistry, NativeSet};

/// An extension that binds nothing.
#[derive(Debug)]
struct Ships(Option<NativeModule>, &'static [NativeModule]);

impl NativeExtension for Ships {
    fn name(&self) -> &'static str {
        "bit"
    }
    fn summary(&self) -> &'static str {
        "binds nothing"
    }
    fn module(&self) -> Option<NativeModule> {
        self.0
    }
    fn children(&self) -> &'static [NativeModule] {
        self.1
    }
}

const fn module(name: &'static str, source: &'static str) -> NativeModule {
    NativeModule { name, source }
}

const BIT: NativeModule = module(
    "Prim.Native.Bit",
    "pub data Bit : Type 0 where\n  off on : Bit\n\npub flip : Bit → Bit\nflip off = on\nflip on = off\n\nabbrev kept : Bit\nkept = on\n",
);
/// `flip` stands beside the definition of that name, unfolds it, and declares a name spelled like a constructor. `more` has no definition beside it. It names what is private
/// to the parent, and a child that comes before it.
const CHILDREN: [NativeModule; 2] = [
    module(
        "Prim.Native.Bit.flip",
        "from Prim.Native.Bit use Bit, on, flip\n\npub off : Id Bit (flip Bit.off) on\nunfolding flip\noff = refl\n",
    ),
    module(
        "Prim.Native.Bit.more",
        "use Prim.Native.Bit.flip\nfrom Prim.Native.Bit use Bit, off, flip, kept\n\npub again : Id Bit (flip off) kept\nagain = flip.off\n\nhidden : Bit\nhidden = off\n",
    ),
];

fn registry(parent: Option<NativeModule>, children: &[NativeModule]) -> NativeRegistry {
    let ships: ExtensionRef = Box::leak(Box::new(Ships(parent, children.to_vec().leak())));
    NativeRegistry::new(vec![ships].leak())
}

fn on() -> NativeSet {
    (registry(Some(BIT), &CHILDREN).select("bit")).expect("the one extension")
}

fn options(natives: NativeSet, stack: StackBudget) -> CheckOptions {
    CheckOptions {
        natives,
        allow_holes: true,
        ..CheckOptions::on(stack)
    }
}

fn checked(text: &str, natives: NativeSet) -> Checked {
    let text = text.to_string();
    super::with_large_stack(move |stack| {
        let mut none = MemoryModules(Default::default());
        check_with(&text, "L.Main", &mut none, options(natives, stack))
    })
}

/// What is said first of `text`: nothing, if it is all admitted.
fn said(text: &str, natives: NativeSet) -> String {
    let c = checked(text, natives);
    let refused = c.decls.iter().find_map(|d| d.errors.first());
    (c.stopped.as_ref().or(refused)).map_or(String::new(), |e| e.words().to_string())
}

const STATED: &str = "t : Id Bit (flip off) on\n";
const ITEMS: &str = "from Prim.Native.Bit use Bit, off, on, flip\n";

#[test]
fn a_child_is_named_as_a_module_below_its_parent_is() {
    for (lines, term) in [
        ("use Prim.Native.Bit.flip\n", "flip.off"),
        ("use Prim.Native.Bit.flip as f\n", "f.off"),
        ("from Prim.Native.Bit.flip use off as law\n", "law"),
        ("use Prim.Native.Bit as B\n", "B.flip.off"),
        ("", "Prim.Native.Bit.flip.off"),
        ("", "package.Prim.Native.Bit.more.again"),
    ] {
        for text in [
            format!("{lines}{ITEMS}\n{STATED}t = {term}\n"),
            format!("{ITEMS}{lines}\n{STATED}t = {term}\n"),
        ] {
            assert_eq!(said(&text, on()), "", "{text}");
        }
    }
}

#[test]
fn what_is_refused_of_a_child_says_what_to_write() {
    for (text, words) in [
        (
            format!("{ITEMS}\n{STATED}t = more.again\n"),
            "`more.again`: no module, record or data type `more` is in scope; the module `Prim.Native.Bit` has a module of that name: add `use Prim.Native.Bit.more`",
        ),
        (
            format!("use Prim.Native.Bit.more as M\n{ITEMS}\n{STATED}t = more.again\n"),
            "which is brought in as `M`: write `M.again`",
        ),
        (
            "from Prim.Native.Bit use more\n".to_string(),
            "Write `use Prim.Native.Bit.more`",
        ),
        (
            "from Prim.Native.Bit.more use hidden\n".to_string(),
            "it is private to `Prim.Native.Bit.more`",
        ),
        (
            format!("use Prim.Native.Bit.flip\n{ITEMS}\n{STATED}unfolding flip\nt = refl\n"),
            "`flip` cannot be unfolded here",
        ),
    ] {
        let said = said(&text, on());
        assert!(said.contains(words), "{text}\n{said}");
    }
    // (with the definition alone, the name is read as a projection from it)
    let c = checked(&format!("{ITEMS}\n{STATED}t = flip.off\n"), on());
    let notes = format!("{:?}", c.decls[0].notes);
    assert!(
        notes.contains("For the module `flip`, add `use Prim.Native.Bit.flip`"),
        "{notes}"
    );
    // (where the extension is off, a child is refused in the words that its parent gets)
    let off = NativeSet::none_of(registry(Some(BIT), &CHILDREN));
    for text in [
        "use Prim.Native.Bit.flip\n",
        "t : Type 0\nt = Prim.Native.Bit.flip.off\n",
    ] {
        let said = said(text, off);
        assert!(said.contains("which this run has not enabled"), "{said}");
    }
}

#[test]
fn a_goal_names_a_childs_item_by_the_shortest_path_that_reads_back() {
    for (line, written) in [
        ("use Prim.Native.Bit.flip\n", "flip.off"),
        ("use Prim.Native.Bit as B\n", "B.flip.off"),
        ("", "Prim.Native.Bit.flip.off"),
    ] {
        let text = |goal: &str, body: &str| {
            format!(
                "{line}{ITEMS}\nt : (P : Id Bit (flip off) on → Type 0) → P {goal} → P {goal}\nt P h = {body}\n"
            )
        };
        let c = checked(&text("Prim.Native.Bit.flip.off", "?"), on());
        let goal = c.decls[0].goals[0].goal.as_ref().expect("it has a type");
        assert_eq!(goal.glued, format!("P {written}"), "{line}");
        assert_eq!(said(&text(written, "h"), on()), "", "{line}");
    }
}

/// A module passes on a child and an item of a child. Both come back from its checked file, which no run without the extension takes.
#[test]
fn a_checked_file_passes_a_child_on() {
    let files = [
        (
            "L.Pass",
            "pub use Prim.Native.Bit.flip\npub from Prim.Native.Bit.more use again\n".to_string(),
        ),
        (
            "L.Top",
            format!(
                "use L.Pass\nfrom L.Pass use again\n{ITEMS}\n{STATED}t = Pass.flip.off\n\nu : Id Bit (flip off) on\nu = again\n"
            ),
        ),
    ];
    let dir = std::env::temp_dir().join(format!("antt-native-children-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let run = |natives, edit: &'static str| {
        let (dir, files) = (dir.clone(), files.clone());
        super::with_large_stack(move |stack| {
            let edited = |(name, text): (&str, String)| match name {
                "L.Top" => (name.to_string(), text + edit),
                _ => (name.to_string(), text),
            };
            let mut modules = MemoryModules(files.into_iter().map(edited).collect());
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                ..options(natives, stack)
            };
            let c = check_modules(&["L.Top".to_string()], &mut modules, opts).expect("opens");
            let cached = |m: &&crate::session::ModuleReport| {
                matches!(m.origin, ModuleOrigin::Artifact { .. })
            };
            let cached = c.modules.iter().filter(cached).map(|m| m.name.clone());
            (c.accepted(), cached.collect::<Vec<String>>())
        })
    };
    assert_eq!(run(on(), ""), (true, vec![]));
