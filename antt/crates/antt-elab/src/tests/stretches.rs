// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module that its plug-in builds states what its author wrote as stretches ([`Stretch`]): antt lays them out in a buffer of
//! its own, reads them at the author's columns, and reports in the plug-in's terms.

use crate::build::{Lhs, Node};
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
    Bracket, BuiltImport, BuiltModule, BuiltUse, Filling, Plugin, PluginModule, Plugins, Refusal,
    Scope, StatedAt, Stretch, WithPlugins,
};
use crate::session::entry::GuestScope;
use crate::session::{
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, ModuleOrigin, Placed, Status,
    check_modules,
};
use crate::span::{Handle, Span};
use std::sync::Arc;

const BY: &str = "this test";

/// A type, written in an author's first column.
const TYPE: &str = "(Type 0 → Type 0 → Type 0) → Type 0 → Type 0";
/// A term whose second line goes by layout. It stood eight columns in, so the first statement of its `do` block stood in column 21, and
/// there its second statement stands too.
const LAID: &str = "λ ◌>>◌ t. do t\n                     t";
/// A term that does not have the type.
const WRONG: &str = "Type  2";

/// `S.M` declares `x : ⟨stretch 0⟩`, `x = ⟨stretch 1⟩` and `y : ⟨stretch 0⟩`, `y = ⟨stretch 2⟩`, the names at tickets.
struct Stretches {
    /// the column that it states for the second stretch
    column: u32,
    /// an import that it states
    import: Option<&'static str>,
    /// where it says that the import stands, if an author wrote it: a stretch's number, and bytes of that stretch
    import_written: Option<(usize, std::ops::Range<u32>)>,
    /// `y` is left out, so that all of the module is admitted
    right: bool,
    /// what it states last, and builds nothing of, is two stretches and not one. The buffer is the same.
    split: bool,
    /// a `use` line that it states
    uses: Option<&'static str>,
    /// the column that it states for the third stretch, and the handle
    third: (u32, u32),
}

impl Default for Stretches {
    fn default() -> Stretches {
        Stretches {
            column: 8,
            import: None,
            import_written: None,
            right: false,
            split: false,
            uses: None,
            third: (3, 72),
        }
    }
}

impl Plugin for Stretches {
    fn root(&self) -> &str {
        "S"
    }
    fn describe(&self) -> String {
        BY.into()
    }
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let m = Child {
            name: "M".to_string(),
            public: true,
        };
        Some(if name == "S" { vec![m] } else { Vec::new() })
    }
    fn module(&self, name: &str) -> Result<PluginModule, String> {
        let laid = Stretch {
            bytes: LAID.into(),
            column: self.column,
            handle: Handle(71),
        };
        let wrong = Stretch {
            bytes: WRONG.into(),
            column: self.third.0,
            handle: Handle(self.third.1),
        };
        let last: &[&str] = if self.split { &["a", "b"] } else { &["a\nb"] };
        let last = last
            .iter()
            .map(|bytes| Stretch::at_the_margin(*bytes, Handle(73)));
        let built = BuiltModule {
            stretches: [Stretch::at_the_margin(TYPE, Handle(70)), laid, wrong]
                .into_iter()
                .chain(last)
                .collect(),
            imports: (self.import.iter())
                .map(|module| BuiltImport {
                    module: module.to_string(),
                    at: match self.import_written.clone() {
                        Some((stretch, bytes)) => StatedAt::Written { stretch, bytes },
                        None => Handle(60).into(),
                    },
                })
                .collect(),
            uses: (self.uses.iter())
                .map(|path| BuiltUse {
                    applied: Default::default(),
                    path: path.to_string(),
                    rename: None,
                    public: false,
                    unfoldable: false,
                    at: Handle(61).into(),
                    form: None,
                })
                .collect(),
            ..BuiltModule::default()
        };
        match name {
            "S.M" => Ok(PluginModule {
                built: Some(built),
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            }),
            _ => Err(format!("no module `{name}`")),
        }
    }
    fn build(&self, at: &Bracket<'_>, _: &mut Scope<'_, '_, '_>) -> Result<Node, Refusal> {
        Err(Refusal::new(at.body, "it exports no syntax"))
    }
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
        Ok(at.text().into())
    }
    /// What it built lies in a file that is named after its handle.
    fn place(
        &self,
        _: &str,
        _: Option<&std::path::Path>,
        at: &Placed,
    ) -> Option<(std::path::PathBuf, Span)> {
        match at {
            Placed::Host(handle) => Some((
                format!("/no/such/folder/{}.foreign", handle.0).into(),
                Span::new(0, 1),
            )),
            _ => None,
        }
    }
    fn fill<'t>(
        &self,
        _: &str,
        mut m: Filling<'_, 't>,
        mut names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        assert_eq!(
            [m.written(0), m.written(1), m.written(2)],
            [TYPE, LAID, WRONG]
        );
        for (name, body, handle) in [("x", 1, 80), ("y", 2, 81)] {
            if self.right && name == "y" {
                continue;
            }
            let at = names.place(Handle(handle));
            let mut g = m.builder().group(&[], &[]);
            let scope = GuestScope::default();
            let ty = m.term(&mut names, &mut g, m.stretch(0), &scope)?;
            let body = m.term(&mut names, &mut g, m.stretch(body), &scope)?;
            g.clause(Lhs::Alias, body, Vec::new(), at);
            let name = names.given(&super::nm(name), BY, at)?;
            m.submit(&names, &g.function(name, ty).expect("closes"));
        }
        Ok(())
    }
}

fn checked(
    plugin: Stretches,
    stack: antt_terms::StackBudget,
    cache: Option<std::path::PathBuf>,
) -> LibraryChecked {
    let plugins = Plugins::new(vec![Arc::new(plugin)]).expect("one");
    let inner = Box::new(MemoryModules(Default::default()));
    let mut resolve = WithPlugins::new(inner, plugins).expect("each root is a library");
    let opts = CheckOptions {
        cache: cache.map(|dir| Cache { dir, threads: 0 }),
        ..CheckOptions::on(stack)
    };
    check_modules(&["S.M".to_string()], &mut resolve, opts).expect("it opens")
}

/// Each stretch is read at the column that its author wrote it at, and what is refused in one is reported as bytes of that stretch, under the
/// plug-in's handle for it.
#[test]
fn a_stretch_is_read_at_its_authors_column_and_reported_by_its_handle() {
    antt_terms::with_large_stack(|stack| {
        let plugin = Stretches::default();
        let c = checked(plugin, stack, None);
        let m = c.module("S.M").expect("there");
        assert!(m.stopped.is_none(), "{:?}", m.stopped);
        let statuses: Vec<_> = m
            .decls
            .iter()
            .map(|d| (d.name.as_str(), d.status))
            .collect();
        assert_eq!(
            statuses,
            [("x", Status::Admitted), ("y", Status::Rejected)],
            "{:?}",
            m.decls
        );
        assert_eq!(m.path, None);
        // what the plug-in built, by its handle
        assert_eq!(m.placed(m.decls[0].span), Placed::Host(Handle(80)));
        // what the author wrote, by the stretch's handle and the stretch's own bytes
        let error = &m.decls[1].errors[0];
        let whole = Placed::Written {
            stretch: Handle(72),
            bytes: 0..WRONG.len() as u32,
        };
        assert_eq!(m.placed(error.span), whole, "{error:?}");
        // lines are counted from the stretch's first, and columns are the author's
        let lines = crate::span::LineMap::new(&m.src);
        let first = lines.line_col(&m.src, 0);
        let said = crate::report::place_json("S.M", m, &lines, error.span);
        assert_eq!(said["handle"], 72);
        assert_eq!(said["bytes"], serde_json::json!([0, WRONG.len()]));
        assert_eq!(said["start"], serde_json::json!([first.0, first.1 + 3]));
        assert_eq!(
            said["end"],
            serde_json::json!([first.0, first.1 + 3 + WRONG.len()])
        );
    });
}

/// At another column the same bytes are another text: the second line no longer stands under the block's first statement.
#[test]
fn the_column_that_is_stated_counts() {
    antt_terms::with_large_stack(|stack| {
        let plugin = Stretches {
            column: 20,
            ..Default::default()
        };
        let c = checked(plugin, stack, None);
        let m = c.module("S.M").expect("there");
        // (refused as it is read, or as it is checked)
        let error = (m.stopped.as_ref()).or_else(|| m.decls[0].errors.first());
        let error = error.expect("it is no term of the type any more");
        let Placed::Written { stretch, .. } = m.placed(error.span) else {
            panic!("{error:?}")
        };
        assert_eq!(stretch, Handle(71), "{error:?}");
    });
}

/// A stated import that is refused is reported at the handle that was stated with it, though the plug-in was never handed a table.
#[test]
fn a_stated_line_is_reported_at_its_handle() {
    antt_terms::with_large_stack(|stack| {
        let plugin = Stretches {
            import: Some("S.Nowhere"),
            ..Default::default()
        };
        let c = checked(plugin, stack, None);
        let m = c.module("S.M").expect("there");
        let stopped = m.stopped.as_ref().expect("the import is refused");
        assert_eq!(
            m.placed(stopped.span),
            Placed::Host(Handle(60)),
            "{stopped:?}"
        );
    });
