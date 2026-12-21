// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session that prints ([`print_modules`]) loads of the modules beneath those that it prints.

use super::cells::RefCell;
use super::nm;
use crate::build::{Argument, Group, Lhs, Node};
use crate::fmt::FmtScope;
use crate::hash::Map;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope,
    WithPlugins,
};
use crate::session::entry::UseLine;
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, check_modules, print_modules,
};
use crate::span::Span;
use std::collections::BTreeMap;
use std::sync::Arc;

const AT: Span = Span { start: 0, end: 0 };
const BY: &str = "this test";

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev pub add : ℕ → ℕ → ℕ\nadd zero n = n\nadd (suc m) n = suc (add m n)\n";
const TIE: &str = "from S.Nat use ℕ, zero\n\nabbrev pub one : ℕ\none = zero\n";
/// A root of the check that the printed module does not reach.
const FAR: &str = "from S.Nat use ℕ, zero\n\nabbrev pub far : ℕ\nfar = zero\n";
/// Only a printed module imports it. It names an item by a path that begins at `S.F`.
const EXTRA: &str = "from S.Nat use ℕ\n\nabbrev pub extra : ℕ\nextra = S.F.two\n";

/// The plug-in of the root `S`. `S.Nat`, `S.Far`, `S.Extra` and `S.F.Tie` are texts. `S.F` is filled, and declares `two`; its child `S.F.Proof` is filled too.
#[derive(Clone, Default)]
struct Offers {
    /// further children of `S.F`
    late: Arc<RefCell<Vec<&'static str>>>,
}

impl Plugin for Offers {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let child = |name: &str| Child {
            name: name.to_string(),
            public: false,
        };
        Some(match name {
            // (a text's children are its `mod` lines)
            "S.Nat" | "S.Far" | "S.Extra" | "S.F.Tie" => return None,
            "S" => ["Nat", "Far", "Extra", "F"].map(child).to_vec(),
            "S.F" => (["Tie", "Proof"].into_iter())
                .chain(self.late.borrow().iter().copied())
                .map(child)
                .collect(),
            _ => Vec::new(),
        })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let built = |imports: &[&str], uses: &[(&str, Option<&str>)]| BuiltModule {
            stretches: Vec::new(),
            uses: (uses.iter())
                .map(|(path, rename)| {
                    super::stated_use(UseLine {
                        applied: Default::default(),
                        path: path.to_string(),
                        rename: rename.map(nm),
                        public: false,
                        unfoldable: false,
                        at: AT,
                        form: None,
                    })
                })
                .collect(),
            imports: (imports.iter())
                .map(|module| BuiltImport {
                    module: module.to_string(),
                    at: crate::span::Handle(1).into(),
                })
                .collect(),
            ..BuiltModule::default()
        };
        let late = |child: &str| self.late.borrow().contains(&child);
        Ok(PluginModule {
            built: match name {
                "S.F" => Some(built(&["S.Nat"], &[])),
                "S.F.Proof" => Some(built(&["S.Nat", "S.F.Tie"], &[])),
                "S.F.Offered" if late("Offered") => Some(built(
                    &["S.Nat", "S.F.Tie", "S.Extra"],
                    &[
                        ("S.Nat.ℕ", None),
                        ("S.F.Tie", Some("tie")),
                        ("S.Extra.extra", None),
                    ],
                )),
                "S.Nat" | "S.Far" | "S.Extra" | "S.F.Tie" => None,
                _ => return Err(format!("no module `{name}`")),
            },
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Err(Refusal::new(at.whole, "it has no syntax"))
    }
    fn fill<'t>(
        &self,
        name: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let mut b = m.builder();
        let one = |m: &mut Filling<'_, 't>, module: &str, name: &str| {
            m.named(module, &nm(name))[0].global
        };
        // `name : ℕ`, `name = body`
        let mut define = |m: &mut Filling<'_, 't>,
                          names: &mut NameTable<'_, 't>,
                          name: &str,
                          parts: &dyn Fn(&mut Filling<'_, 't>, &mut Group<'t>) -> (Node, Node)|
         -> Result<(), Refusal> {
            let mut g = b.group(&[], &[]);
            let (ty, body) = parts(m, &mut g);
            g.clause(Lhs::Alias, body, Vec::new(), AT);
            let name = names.given(&nm(name), BY, AT)?;
            let out = m.submit(names, &g.function(name, ty).expect("closes"));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            Ok(())
        };
        let nat = |m: &mut Filling<'_, 't>, g: &mut Group<'t>| g.global(one(m, "S.Nat", "ℕ"), AT);
        match name {
            "S.F" => define(&mut m, &mut names, "two", &|m, g| {
                let (suc, zero) = (one(m, "S.Nat", "suc"), one(m, "S.Nat", "zero"));
                let (f, a) = (
                    g.constructor_ref(vec![suc], AT),
                    g.constructor_ref(vec![zero], AT),
                );
                (nat(m, g), g.app(f, Argument::Explicit(a), AT))
            }),
            "S.F.Proof" => define(&mut m, &mut names, "p", &|m, g| {
                (nat(m, g), g.global(one(m, "S.F.Tie", "one"), AT))
            }),
            "S.F.Offered" => {
                define(&mut m, &mut names, "returns", &|m, g| {
                    (nat(m, g), g.hole(None, None, AT))
                })?;
                let returns = m.exports().named("returns")[0].global;
                define(&mut m, &mut names, "spec", &|m, g| {
                    (nat(m, g), g.global(returns, AT))
                })?;
                define(&mut m, &mut names, "more", &|m, g| {
                    (nat(m, g), g.global(one(m, "S.Extra", "extra"), AT))
                })
            }
            _ => Ok(()),
        }
    }
}

impl Offers {
    fn resolver(&self) -> WithPlugins<'static> {
        let texts = [
            ("S.Nat", NAT),
            ("S.Far", FAR),
            ("S.Extra", EXTRA),
            ("S.F.Tie", TIE),
        ];
        let texts = texts.map(|(name, text)| (name.to_string(), text.to_string()));
        let plugins = Plugins::new(vec![Arc::new(self.clone())]).expect("one");
        let inner = Box::new(MemoryModules(Map::from_iter(texts)));
        WithPlugins::new(inner, plugins).expect("each root is a library")
    }

    /// A plain check of `roots`, without the record of what was judged (`crate::judged`).
    fn checked(&self, roots: &[&str], opts: CheckOptions) -> LibraryChecked {
        if let Some(cache) = &opts.cache {
            super::without_the_record(&cache.dir);
        }
        let roots: Vec<String> = roots.iter().map(|root| root.to_string()).collect();
        check_modules(&roots, &mut self.resolver(), opts).expect("it opens")
    }
}

const WIDER: [&str; 4] = ["S.F", "S.F.Proof", "S.Far", "S.Extra"];

/// A cache directory of this test's own, empty.
fn fresh(name: &str) -> std::path::PathBuf {
    let dir =
