





















                    "axiom \"Prim.Native.Bit.a.x\" : \"Prim.Native.Bit.Bit\"\n",
                    "Prim.Native.Bit.a.core",
                "L.Top" => (name.to_string(), text + edit),
                "Prim.Native.Bit.a",
                "pub one : Type 0\none = Type 0\n",
                "use L.Pass\nfrom L.Pass use again\n{ITEMS}\n{STATED}t = Pass.flip.off\n\nu : Id Bit (flip off) on\nu = again\n"
                "{line}{ITEMS}\nt : (P : Id Bit (flip off) on → Type 0) → P {goal} → P {goal}\nt P h = {body}\n"
                ("Pass", "abbrev pub S : Type 0\nS = Prim.Native.Bit.T\n"),
                ("Top", "v : Pass.S → ⊥\nv x = x\n"),
                ),
                ..options(natives, stack)
                ..options(natives, stack)
                ..options(natives, stack)
                .defs()
                .flatten()
                .globals
                .iter()
                .map(|d| d.name.to_string());
                _ => (name.to_string(), text),
                cache: Some(Cache { dir, threads: 0 }),
                cache: Some(Cache { dir, threads: 0 }),
                cache: Some(Cache { dir, threads: 0 }),
                keeps_records: if keeps { |_, _| true } else { |_, _| false },
                matches!(m.origin, ModuleOrigin::Artifact { .. })
                module(
                module("Prim.Native.Bit.a", ""),
            "`flip` cannot be unfolded here",
            "`more.again`: no module, record or data type `more` is in scope; the module `Prim.Native.Bit` has a module of that name: add `use Prim.Native.Bit.more`",
            "`Prim.Native.Bit.a`: `one`",
            "from Prim.Native.Bit use more\n".to_string(),
            "from Prim.Native.Bit.more use hidden\n".to_string(),
            "has a core text, and is no child",
            "has a record or a data type so named",
            "it is private to `Prim.Native.Bit.more`",
            "its core text has an axiom",
            "L.Pass",
            "L.Top",
            "pub use Prim.Native.Bit.flip\npub from Prim.Native.Bit.more use again\n".to_string(),
            "which is brought in as `M`: write `M.again`",
            "with no further dot",
            "with no further dot",
            "Write `use Prim.Native.Bit.more`",
            &[
            &[module(
            &[module("Prim.Native.Bit.a.b", text)],
            &[module("Prim.Native.Bit.a.core", "")],
            &[module("Prim.Native.Bit.Bit", text)],
            &[module("Prim.Native.Bits.a", text)],
            (c.accepted(), cached.collect::<Vec<String>>())
            (c.stopped.is_none() && c.globals.trust_report().on_trust.is_empty()).then_some(left)
            )
            ),
            )],
            ..GuestScope::default()
            ..options(on(), stack)
            ],
            ];
            assert_eq!(said(&text, on()), "", "{text}");
            c.expect("opens").accepted()
            cache,
            format!(
            format!(
            format!("use Prim.Native.Bit.flip\n{ITEMS}\n{STATED}unfolding flip\nt = refl\n"),
            format!("use Prim.Native.Bit.more as M\n{ITEMS}\n{STATED}t = more.again\n"),
            format!("{ITEMS}\n{STATED}t = more.again\n"),
            format!("{ITEMS}{lines}\n{STATED}t = {term}\n"),
            format!("{lines}{ITEMS}\n{STATED}t = {term}\n"),
            let at = FaultAt::Signature;
            let c = check_modules(&["L.Top".to_string()], &mut modules, opts).expect("opens");
            let c = check_modules(&["Top".to_string()], &mut modules, opts);
            let c = with_planted_fault(Fault { declaration, at }, check);
            let cached = c.modules.iter().filter(cached).map(|m| m.name.clone());
            let cached = |m: &&crate::session::ModuleReport| {
            let check = || check_with("", "L.Main", &mut NoModules, options);
            let edited = |(name, text): (&str, String)| match name {
            let left = (Vec::from_iter(names), c.table.left_behind(&c.globals));
            let mut modules = MemoryModules(files.into_iter().map(edited).collect());
            let mut modules = MemoryModules(texts.into_iter().collect());
            let names = c
            let options = CheckOptions {
            let opts = CheckOptions {
            let opts = CheckOptions {
            let texts = [
            let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
            Some(BIT),
            Some(BIT),
            Some(BIT),
            Some(BIT),
            Some(BIT),
            Some(BIT),
            uses: super::leaves(leaves),
            };
            };
            };
            };
            };
        "binds nothing"
        "bit"
        "from Prim.Native.Bit use Bit, on, flip\n\npub off : Id Bit (flip Bit.off) on\nunfolding flip\noff = refl\n",
        "Prim.Native.Bit.flip",
        "Prim.Native.Bit.more",
        "t : Type 0\nt = Prim.Native.Bit.flip.off\n",
        "use Prim.Native.Bit.flip\n",
        "use Prim.Native.Bit.flip\nfrom Prim.Native.Bit use Bit, off, flip, kept\n\npub again : Id Bit (flip off) kept\nagain = flip.off\n\nhidden : Bit\nhidden = off\n",
        "{notes}"
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("", "package.Prim.Native.Bit.more.again"),
        ("", "Prim.Native.Bit.flip.off"),
        ("", "Prim.Native.Bit.flip.off"),
        ("from Prim.Native.Bit.flip use off as law\n", "law"),
        ("use Prim.Native.Bit as B\n", "B.flip.off"),
        ("use Prim.Native.Bit as B\n", "B.flip.off"),
        ("use Prim.Native.Bit.flip as f\n", "f.off"),
        ("use Prim.Native.Bit.flip\n", "flip.off"),
        ("use Prim.Native.Bit.flip\n", "flip.off"),
        (check_with("", "L.Main", &mut NoModules, options).elaboration_from_cache()).join(" ")
        (None, &twice[..1], "ships no module"),
        (Some(BIT), &twice[..], "has a module so named already"),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ..CheckOptions::on(stack)
        .expect("a row");
        .position(|it| it == b"\"flip\"")
        .windows(6)
        ] {
        allow_holes: true,
        assert!(said.contains("which this run has not enabled"), "{said}");
        assert!(said.contains(words), "{said}");
        assert!(said.contains(words), "{text}\n{said}");
        assert!(std::fs::read(&file).expect("written anew") == whole);
        assert_eq!(goal.glued, format!("P {written}"), "{line}");
        assert_eq!(read(&lines, &both, "flip"), Ok(()));
        assert_eq!(read(&lines, &both, "flip.off"), Ok(()));
        assert_eq!(run(on(), true, false), elaborated);
        assert_eq!(said(&text(written, "h"), on()), "", "{line}");
        check_with(&text, "L.Main", &mut none, options(natives, stack))
        dir: dir.clone(),
        first : Two → Bit\nfirst (both a b) = a\n\n\
        for text in [
        inferred : Id Bit on (first (twice on))\nunfolding first\ninferred = let t = both on on in refl\n\n\
        let (dir, declaration) = (dir.clone(), if planted { "flip" } else { "" }.to_string());
        let (dir, files) = (dir.clone(), files.clone());
        let (dir, natives) = (dir.clone(), ships.select("bit").expect("the one"));
        let c = checked(&text("Prim.Native.Bit.flip.off", "?"), on());
        let goal = c.decls[0].goals[0].goal.as_ref().expect("it has a type");
        let mut builder = entry.builder();
        let mut entry = Entry::open("Host", lines, &mut NoModules, opts).expect("opens");
        let mut g = builder.group(&[], &[]);
        let mut names = NameTable::unbranded(src);
        let mut none = MemoryModules(Default::default());
        let natives = registry(parent, children).select("bit").expect("the one");
        let options = CheckOptions {
        let opts = options(on(), StackBudget::UNLIMITED);
        let read = entry.term(&mut names, &mut g, Span::new(0, src.len()), &scope);
        let said = said("", natives);
        let said = said(&text, on());
        let said = said(text, off);
        let scope = GuestScope {
        let ships = registry(Some(module("Prim.Native.Bit", shipped)), &[]);
        let text = |goal: &str, body: &str| {
        module("Prim.Native.Bit.two", "pub ruleset all = (twice)\n"),
        module("Prim.Native.Bit.two.core", core),
        natives,
        notes.contains("For the module `flip`, add `use Prim.Native.Bit.flip`"),
        read.map(|_| ()).map_err(|e| e.message.to_string())
        ruleset more = (all)\n";
        same : (a b c d : Bit) → Id Two (both a c) (both b d) → Id Bit a b\nsame a b c d refl = refl\n\n\
        self.0
        self.1
        std::fs::write(&file, [&wrong[..], sum].concat()).expect("damaged");
        super::with_large_stack(move |stack| {
        super::with_large_stack(move |stack| {
        super::with_large_stack(move |stack| {
        threads: 0,
        }
        })
        })
        })
        };
        };
        };
    "Prim.Native.Bit",
    "pub data Bit : Type 0 where\n  off on : Bit\n\npub flip : Bit → Bit\nflip off = on\nflip on = off\n\nabbrev kept : Bit\nkept = on\n",
    (c.stopped.as_ref().or(refused)).map_or(String::new(), |e| e.words().to_string())
    (registry(Some(BIT), &CHILDREN).select("bit")).expect("the one extension")
    ),
    ),
    );
    // (the children were made over another parent)
    // (where the extension is off, a child is refused in the words that its parent gets)
    // (with `planted`, a run that elaborates `flip` stops)
    // (with the definition alone, the name is read as a projection from it)
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    _ = std::fs::remove_dir_all(&dir);
    assert!(
    assert!(!accepted("abbrev pub T : Type 0\nT = Unit {0}\n"));
    assert!(accepted("abbrev pub T : Type 0\nT = ⊥\n"));
    assert!(elaborated.is_some() && !file.exists());
    assert!(entry.imports()[0].1.is_err());
    assert!(run(edited.expect("the one"), true, false).is_some());
    assert_eq!(keys(&anew), keys(&whole));
    assert_eq!(read(&alone, &both[1..], "flip.off"), Ok(()));
    assert_eq!(run(off, "\n-- edited\n"), (false, vec![]));
    assert_eq!(run(on(), ""), (true, vec![]));
    assert_eq!(run(on(), "\n-- edited\n"), (true, vec!["L.Pass".into()]));
    assert_eq!(run(on(), true, false), elaborated);
    assert_eq!(run(on(), true, true), elaborated, "loaded");
    assert_eq!(run(on(), true, true), None);
    assert_eq!(run(on(), true, true), None);
    assert_eq!(said(text, natives.expect("the one")), "");
    assert_eq!(told, "Prim.Derive Prim.Native.Bit");
    Cache, CheckOptions, Checked, MemoryModules, ModuleOrigin, NoModules, check_modules, check_with,
    CheckOptions {
    fn children(&self) -> &'static [NativeModule] {
    fn module(&self) -> Option<NativeModule> {
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    for (line, written) in [
    for (lines, term) in [
    for (parent, children, words) in [
    for (text, words) in [
    for lines in [vec![parent.clone()], vec![parent, child.clone()]] {
    for sum in [&whole[body.len()..], summed.as_bytes()] {
    for text in [
    let (parent, child) = (line("Prim.Native.Bit"), line("Prim.Native.Bit.flip"));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let accepted = |shipped: &'static str| {
    let alone = [child];
    let anew = std::fs::read(&file).expect("written anew");
    let at = body
    let body = &whole[..whole.len() - BuiltIn::sum(&[]).len()];
    let both = ["Prim.Native.Bit.{flip}", "Prim.Native.Bit.flip"];
    let c = checked(&format!("{ITEMS}\n{STATED}t = flip.off\n"), on());
    let c = checked(text, natives);
    let cache = Some(Cache {
    let children = [
    let core = r#"data "Prim.Native.Bit.two.Two" : Type 0 where
    let dir = std::env::temp_dir().join(format!("antt-built-in-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-children-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-lists-{}", std::process::id()));
    let edited = module(BIT.name, format!("{}\n", BIT.source).leak());
    let edited = registry(Some(edited), &CHILDREN).select("bit");
    let elaborated = run(on(), false, false);
    let entry = Entry::open("Host", &no_such, &mut NoModules, opts).expect("opens");
    let file = dir.join(BuiltIn::FILE);
    let files = [
    let keys = |of: &[u8]| of.windows(6).filter(|it| it == b"xxh64:").count();
    let line = |module: &str| ImportLine::new(module, Span::default());
    let mut wrong = body.to_vec();
    let natives = registry(Some(BIT), &children).select("bit");
    let no_such = [line("Prim.Native.Bit.less")];
    let notes = format!("{:?}", c.decls[0].notes);
    let off = NativeSet::none_of(registry(Some(BIT), &CHILDREN));
    let off = NativeSet::none_of(registry(Some(BIT), &CHILDREN));
    let opts = options(on(), StackBudget::UNLIMITED);
    let read = |lines: &[ImportLine], leaves: &[&str], src: &str| {
    let refused = c.decls.iter().find_map(|d| d.errors.first());
    let run = |natives, edit: &'static str| {
    let run = |natives: NativeSet, keeps: bool, planted: bool| {
    let ships: ExtensionRef = Box::leak(Box::new(Ships(parent, children.to_vec().leak())));
    let summed = BuiltIn::sum(&[&wrong]);
    let text = "from Prim.Native.Bit use Bit, on\nfrom Prim.Native.Bit.two use Two, both, twice, all\n\n\
    let text = "pub one : Type 1\none = Type 0\n";
    let text = text.to_string();
    let told = super::with_large_stack(move |stack| {
    let twice = [module("Prim.Native.Bit.a", text); 2];
    let whole = std::fs::read(&file).expect("written");
    module(
    module(
    NativeModule { name, source }
    NativeRegistry::new(vec![ships].leak())
    super::with_large_stack(move |stack| {
    use crate::artifact::BuiltIn;
    use crate::session::{Fault, FaultAt, with_planted_fault};
    wrong[at + 3] = b'o';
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
    })
    });
    });
    };
    };
    };
    };
  "Prim.Native.Bit.two.both" : "Prim.Native.Bit.Bit" → "Prim.Native.Bit.Bit" → "Prim.Native.Bit.two.Two"
"#;
"Prim.Native.Bit.two.twice" : "Prim.Native.Bit.Bit" → "Prim.Native.Bit.two.Two"
"Prim.Native.Bit.two.twice" = λ b. "Prim.Native.Bit.two.both" b b
#[derive(Debug)]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The child modules of a native extension's module.
/// `flip` stands beside the definition of that name, unfolds it, and declares a name spelled like a constructor. `more` has no definition beside it. It names what is private
/// A cache keeps the built-in modules. A load leaves what elaboration leaves, and a file that does not serve costs only its time.
/// A host may state a child by its whole name, alone or beside its parent.
/// A module passes on a child and an item of a child. Both come back from its checked file, which no run without the extension takes.
/// An extension that binds nothing.
/// to the parent, and a child that comes before it.
/// What a child's core text declares is the child's: it is named, applied, matched on and listed like what a text declares.
/// What is said first of `text`: nothing, if it is all admitted.
];
const BIT: NativeModule = module(
const CHILDREN: [NativeModule; 2] = [
const fn module(name: &'static str, source: &'static str) -> NativeModule {
const ITEMS: &str = "from Prim.Native.Bit use Bit, off, on, flip\n";
const STATED: &str = "t : Id Bit (flip off) on\n";
fn a_cache_keeps_the_built_in_modules() {
fn a_cached_file_goes_with_the_modules_that_extensions_ship() {
fn a_checked_file_passes_a_child_on() {
fn a_child_has_what_its_core_text_declares() {
fn a_child_is_named_as_a_module_below_its_parent_is() {
fn a_goal_names_a_childs_item_by_the_shortest_path_that_reads_back() {
fn a_host_names_a_child_as_data() {
fn a_session_does_not_start_on_a_child_that_cannot_be() {
fn checked(text: &str, natives: NativeSet) -> Checked {
fn on() -> NativeSet {
fn options(natives: NativeSet, stack: StackBudget) -> CheckOptions {
fn registry(parent: Option<NativeModule>, children: &[NativeModule]) -> NativeRegistry {
fn said(text: &str, natives: NativeSet) -> String {
fn what_is_refused_of_a_child_says_what_to_write() {
impl NativeExtension for Ships {
struct Ships(Option<NativeModule>, &'static [NativeModule]);
use antt_terms::native::{ExtensionRef, NativeExtension, NativeModule, NativeRegistry, NativeSet};
use antt_terms::StackBudget;
use crate::names::NameTable;
use crate::session::entry::{Entry, GuestScope, ImportLine};
use crate::session::{
use crate::span::Span;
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
};
