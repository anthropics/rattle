




















                          name: &str,
                          names: &mut NameTable<'_, 't>,
                          parts: &dyn Fn(&mut Filling<'_, 't>, &mut Group<'t>) -> (Node, Node)|
                        ("S.Extra.extra", None),
                        ("S.F.Tie", Some("tie")),
                        ("S.Nat.ℕ", None),
                        .display()
                        .expect("under it")
                        .strip_prefix(dir)
                        .to_string();
                        applied: Default::default(),
                        at: AT,
                        form: None,
                        path: path.to_string(),
                        public: false,
                        rename: rename.map(nm),
                        unfoldable: false,
                    &[
                    &["S.Nat", "S.F.Tie", "S.Extra"],
                    (d.name.clone(), d.status, errors)
                    (nat(m, g), g.global(one(m, "S.Extra", "extra"), AT))
                    (nat(m, g), g.global(returns, AT))
                    (nat(m, g), g.hole(None, None, AT))
                    ],
                    at: crate::span::Handle(1).into(),
                    found.insert(name, std::fs::read(&path).expect("readable"));
                    g.constructor_ref(vec![suc], AT),
                    g.constructor_ref(vec![zero], AT),
                    let errors: Vec<_> = d.errors.iter().map(|e| e.message.finding()).collect();
                    let name = path
                    module: module.to_string(),
                    super::stated_use(UseLine {
                    })
                "S.F" => Some(built(&["S.Nat"], &[])),
                "S.F.Offered" if late("Offered") => Some(built(
                "S.F.Proof" => Some(built(&["S.Nat", "S.F.Tie"], &[])),
                "S.Nat" | "S.Far" | "S.Extra" | "S.F.Tie" => None,
                "{} {:?} {stopped:?} {decls:?}",
                (nat(m, g), g.app(f, Argument::Explicit(a), AT))
                (nat(m, g), g.global(one(m, "S.F.Tie", "one"), AT))
                )),
                );
                ..opts
                ..opts
                .chain(self.late.borrow().iter().copied())
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .map(child)
                .map(|(path, rename)| {
                .map(|d| {
                .map(|module| BuiltImport {
                _ => return Err(format!("no module `{name}`")),
                allow_holes: true,
                define(&mut m, &mut names, "more", &|m, g| {
                define(&mut m, &mut names, "returns", &|m, g| {
                define(&mut m, &mut names, "spec", &|m, g| {
                false => {
                false if super::records_in(dir).contains(&path) => {}
                let (f, a) = (
                let (suc, zero) = (one(m, "S.Nat", "suc"), one(m, "S.Nat", "zero"));
                let returns = m.exports().named("returns")[0].global;
                m.name,
                record_info,
                std::mem::discriminant(&m.origin)
                true => todo.push(path),
                }
                })
                })
                })
                })
                })?;
                })?;
            "S" => ["Nat", "Far", "Extra", "F"].map(child).to_vec(),
            "S.F" => (["Tie", "Proof"].into_iter())
            "S.F" => define(&mut m, &mut names, "two", &|m, g| {
            "S.F.Offered" => {
            "S.F.Proof" => define(&mut m, &mut names, "p", &|m, g| {
            "S.Nat" | "S.Far" | "S.Extra" | "S.F.Tie" => return None,
            ("S.Extra", EXTRA),
            ("S.Extra.extra", true),
            ("S.F.Tie", TIE),
            ("S.F.Tie.one", false),
            ("S.Far", FAR),
            ("S.Nat", NAT),
            ("S.Nat.dbl", false),
            )
            ..BuiltModule::default()
            // (a text's children are its `mod` lines)
            _ => Ok(()),
            _ => Vec::new(),
            assert!(all.iter().any(|d| d == name), "{name}: {all:?}");
            assert!(all.iter().any(|d| d == name), "{name}: {all:?}");
            assert!(host.checked(&WIDER, over(dir, stack)).accepted());
            assert!(host.checked(&WIDER, over(dir, stack)).accepted());
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert_eq!(held.iter().any(|d| d == name), there, "{name}: {held:?}");
            assert_eq!(held.iter().any(|d| d == name), there, "{name}: {held:?}");
            built: match name {
            dir: dir.to_path_buf(),
            done.prints[0].1.text,
            format!(
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            identity: String::new(),
            imports: (imports.iter())
            keeps_its_imports: false,
            let (ty, body) = parts(m, &mut g);
            let _ = std::fs::remove_dir_all(dir);
            let _ = std::fs::remove_dir_all(dir);
            let decls: Vec<_> = (m.decls.iter())
            let mut g = b.group(&[], &[]);
            let name = names.given(&nm(name), BY, AT)?;
            let opts = CheckOptions {
            let opts = CheckOptions {
            let out = m.submit(names, &g.function(name, ty).expect("closes"));
            let path = entry.path();
            let stopped = m.stopped.as_ref().map(|e| e.message.finding());
            m.named(module, &nm(name))[0].global
            match path.is_dir() {
            name: name.to_string(),
            Ok(())
            print_modules(&names, &mut host.resolver(), opts).expect("it opens")
            print_modules(&names, &mut host.resolver(), opts).expect("it opens")
            printed(over(&lean, stack)),
            printed(over(&lean, stack)),
            printed(whole_over(&full, stack)),
            printed(whole_over(&full, stack)),
            public: false,
            stretches: Vec::new(),
            super::without_the_record(&cache.dir);
            syntax: Vec::new(),
            threads: 0,
            uses: (uses.iter())
            whole.expect("it opens").prints[0].1.text
            }
            }
            }),
            }),
            },
            };
            };
         -> Result<(), Refusal> {
        "S"
        &self,
        );
        );
        );
        *host.late.borrow_mut() = vec!["Offered"];
        ..CheckOptions::on(stack)
        ..over(dir, stack)
        .collect()
        .collect()
        .map(|d| d.name.to_string())
        .map(|m| {
        // `name : ℕ`, `name = body`
        ] {
        ];
        assert!(by_need.checked.first_attempt.is_none());
        assert!(by_need.checked.first_attempt.is_none());
        assert!(done.checked.first_attempt.is_some());
        assert!(files(&lean) == files(&full), "the two leave other files");
        assert!(files(&lean) == files(&full), "the two leave other files");
        assert!(host.checked(&WIDER, over(&dir, stack)).accepted());
        assert!(text.starts_with("mod Proof\nmod Tie\n"), "{text}");
        assert_eq!(
        assert_eq!(assumed, whole.checked.globals.trust_report().assumed);
        assert_eq!(assumed[built_in..], ["S.F.Offered.returns".into()]);
        assert_eq!(by_need.prints, whole.prints);
        assert_eq!(by_need.prints, whole.prints);
        assert_eq!(by_need.prints.len(), 1);
        assert_eq!(by_need.prints[0].1.text, OFFERED);
        assert_eq!(done.prints.len(), 1);
        assert_eq!(said(&by_need.checked), said(&whole.checked));
        assert_eq!(said(&by_need.checked), said(&whole.checked));
        BY.into()
        cache: Some(Cache {
        check_modules(&roots, &mut self.resolver(), opts).expect("it opens")
        crate::by_need::NOTHING_ENTERS_AHEAD.set(false);
        crate::by_need::NOTHING_ENTERS_AHEAD.set(true);
        Err(Refusal::new(at.whole, "it has no syntax"))
        Err(Refusal::new(at.whole, "it has no syntax"))
        for (name, there) in [
        for (name, there) in [("S.F.Tie.one", true), ("S.Nat.dbl", false)] {
        for dir in [&lean, &full] {
        for dir in [&lean, &full] {
        for dir in [lean, full] {
        for dir in [lean, full] {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
        host.late.borrow_mut().push("Nothing");
        if let Some(cache) = &opts.cache {
        let (by_need, whole) = (
        let (by_need, whole) = (
        let (held, all) = (definitions(&by_need.checked), definitions(&whole.checked));
        let (held, all) = (definitions(&by_need.checked), definitions(&whole.checked));
        let (host, dir) = (Offers::default(), fresh("texts-again"));
        let [lean, full] = ["holes-lean", "holes-full"].map(fresh);
        let [lean, full] = ["print-lean", "print-full"].map(fresh);
        let _ = std::fs::remove_dir_all(dir);
        let assumed = by_need.checked.globals.trust_report().assumed;
        let built = |imports: &[&str], uses: &[(&str, Option<&str>)]| BuiltModule {
        let built_in = crate::session::BUILT_IN_AXIOMS.len();
        let child = |name: &str| Child {
        let done = crate::session::print_texts(&names, &mut host.resolver(), over(&dir, stack));
        let done = done.expect("it opens");
        let done = print_modules(&names, &mut host.resolver(), CheckOptions::on(stack));
        let host = Offers::default();
        let host = Offers::default();
        let host = Offers::default();
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        let late = |child: &str| self.late.borrow().contains(&child);
        let mut b = m.builder();
        let mut define = |m: &mut Filling<'_, 't>,
        let names = ["S.F".to_string()];
        let names = ["S.F.Offered".to_string()];
        let names = ["S.F.Proof".to_string()];
        let names = ["S.F.Proof".to_string()];
        let nat = |m: &mut Filling<'_, 't>, g: &mut Group<'t>| g.global(one(m, "S.Nat", "ℕ"), AT);
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
        let plugins = Plugins::new(vec![Arc::new(self.clone())]).expect("one");
        let printed = |opts: CheckOptions| {
        let printed = |opts| {
        let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
        let text = &done.expect("it opens").prints[0].1.text;
        let texts = [
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let whole = print_modules(&names, &mut host.resolver(), whole_over(&dir, stack));
        match name {
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
        name: &str,
        Ok(PluginModule {
        session_wanted: false,
        session_wanted: true,
        Some(match name {
        std::env::temp_dir().join(format!("antt-prints-by-need-{name}-{}", std::process::id()));
        WithPlugins::new(inner, plugins).expect("each root is a library")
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
        })
        })
        }),
        };
        };
        };
        };
        };
        };
    (checked.globals.defs().iter().flatten())
    (checked.modules.iter().chain(&checked.opened_for_nothing))
    ) -> Result<(), Refusal> {
    /// A plain check of `roots`, without the record of what was judged (`crate::judged`).
    /// further children of `S.F`
    [false, true].into_iter().for_each(prints_what_is_asked_for);
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, check_modules, print_modules,
    CheckOptions {
    CheckOptions {
    dir
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
    fn checked(&self, roots: &[&str], opts: CheckOptions) -> LibraryChecked {
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn resolver(&self) -> WithPlugins<'static> {
    fn root(&self) -> &str {
    found
    late: Arc<RefCell<Vec<&'static str>>>,
    let (mut found, mut todo) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    let _ = std::fs::remove_dir_all(&dir);
    let dir =
    while let Some(folder) = todo.pop() {
    WithPlugins,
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
    });
    });
#[derive(Clone, Default)]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a session that prints ([`print_modules`]) loads of the modules beneath those that it prints.
/// [`over`], for a caller that wants the session: every module is loaded whole.
/// [`print_modules`] loads, of what it opens, what is asked for, with types or without: here for a module whose checked file holds, and which is filled all the same.
/// A cache directory of this test's own, empty.
/// A root of the check that the printed module does not reach.
/// And under `allow_holes`, where a host prints a module with holes in a session of its own: no cached file here states a hole, so none is loaded whole.
/// Every file under `dir`, by its path from there, with its bytes. All but the records of what was judged (`crate::judged`; [`super::records_in`]).
/// Only a printed module imports it. It names an item by a path that begins at `S.F`.
/// The definitions that the kernel holds, by name.
/// The plug-in of the root `S`. `S.Nat`, `S.Far`, `S.Extra` and `S.F.Tie` are texts. `S.F` is filled, and declares `two`; its child `S.F.Proof` is filled too.
/// What a check says, as far as two checks can be held together: of each module its name, where it came from, whether it stopped, and each declaration's status and errors.
/// Where a session that keeps the texts alone starts over, the text that comes back is the one that a whole load prints.
const AT: Span = Span { start: 0, end: 0 };
const BY: &str = "this test";
const EXTRA: &str = "from S.Nat use ℕ\n\nabbrev pub extra : ℕ\nextra = S.F.two\n";
const FAR: &str = "from S.Nat use ℕ, zero\n\nabbrev pub far : ℕ\nfar = zero\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pub add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n";
const OFFERED: &str = "from S.Nat use ℕ\nuse S.F.Tie as tie\nfrom S.Extra use extra\n\nabbrev pub returns : ℕ\nreturns = ?\n\nabbrev pub spec : ℕ\nspec = returns\n\nabbrev pub more : ℕ\nmore = extra\n";
const TIE: &str = "from S.Nat use ℕ, zero\n\nabbrev pub one : ℕ\none = zero\n";
const WIDER: [&str; 4] = ["S.F", "S.F.Proof", "S.Far", "S.Extra"];
fn a_given_child_that_is_no_module_has_no_line_in_the_print() {
fn a_session_that_only_prints_loads_what_is_asked_for() {
fn a_session_that_prints_under_allow_holes_loads_what_is_asked_for() {
fn after_a_start_over_the_last_text_counts() {
fn definitions(checked: &LibraryChecked) -> Vec<String> {
fn files(dir: &std::path::Path) -> BTreeMap<String, Vec<u8>> {
fn fresh(name: &str) -> std::path::PathBuf {
fn over(dir: &std::path::Path, stack: antt_terms::StackBudget) -> CheckOptions {
fn prints_what_is_asked_for(record_info: bool) {
fn said(checked: &LibraryChecked) -> Vec<String> {
fn whole_over(dir: &std::path::Path, stack: antt_terms::StackBudget) -> CheckOptions {
impl Offers {
impl Plugin for Offers {
struct Offers {
use crate::build::{Argument, Group, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
use crate::session::entry::UseLine;
use crate::session::{
use crate::span::Span;
use std::collections::BTreeMap;
use std::sync::Arc;
use super::cells::RefCell;
use super::nm;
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
};
