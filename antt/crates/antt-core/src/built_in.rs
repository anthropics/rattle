










            assert!(g.bind_native_op(ix, k, def).is_ok());
            continue;
            let def = g.lookup(op).expect("it is defined");
            panic!("no data type {}", scalar.sort());
            take(g, Step::Bound(ext.name(), Some(k), op))?;
        assert!(g.bind_native_literals(ix, sort).is_ok());
        for (k, op) in scalar.ops().iter().enumerate() {
        let Some(DataName::Sort(sort)) = g.lookup_data(scalar.sort()) else {
        let Some(scalar) = ext.scalar() else {
        Step::Bound(..) => Ok(()),
        Step::Text(it) => (Session::on_globals(g).load_on(it, pool, Schedule::Fifo)).map(drop),
        take(g, Step::Bound(ext.name(), None, scalar.sort()))?;
        texts_of(ext).try_for_each(|text| take(g, Step::Text(text)))?;
        }
        };
        };
    "-- Here antt-native's core texts are read. Last, what the elaborator derives for them.\n";
    ("char", include_str!("../built-in/char.core.antt")),
    ("nat", include_str!("../built-in/nat.core.antt")),
    ("string", include_str!("../built-in/string.core.antt")),
    ([first].into_iter().chain(shipped.map(|it| it.source))).chain([last])
    /// The session has bound the extension's literals, or its operation of that number, to the item of this name.
    /// The session is to take its items.
    Bound(&'static str, Option<usize>, &'static str),
    for (ix, ext) in g.natives().iter() {
    g: &mut Globals,
    imports-written not-had asked declarations limits natives walked paths unused warnings tactics handles holes axioms rests-on skipped refused notes reads items directory head interface digest body";
    let (first, last) = made.split_once(SHIPPED).unwrap_or((made, ""));
    let made = made.expect("it is built in").1;
    let made = MODULES.iter().find(|it| it.0 == ext.name());
    let shipped = (ext.children().iter()).filter(|it| it.name.ends_with(".core"));
    mut take: impl FnMut(&mut Globals, Step) -> Result<(), E>,
    Ok(())
    steps(g, |g, step| match step {
    take(g, Step::Text(PRIM))?;
    Text(&'static str),
    }
    })
) -> Result<(), E> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What this program has from the elaborator's side, as text: `Prim`, the extensions' modules, and the format of checked files. tests/with_elab holds each to its source.
/// `artifact::FORMAT` of antt-elab.
/// `Prim` and the enabled extensions' modules, and each extension bound to its module. Native code then computes in place of some of these
/// definitions, and `--allow-axioms` names their axioms, so no input may declare a name under `Prim`.
/// Has the kernel behind the session check them.
/// The core texts of the extension's modules, in their order.
/// The kinds of line in a checked file's head.
/// The line in such a text at which antt-native's core texts go in. With no such line they follow the text.
/// The module of each extension that has literals, with its child modules, but for what antt-native has as core text.
];
pub const FORMAT: u32 = 98;
pub const LINE_KEYS: &str = "antt-checked seal kernel module library source part content exports shows import saw stands written passes applies covers reaches unowned over-parts \
pub const MODULES: [(&str, &str); 3] = [
pub const PRIM: &str = include_str!("../built-in/prim.core.antt");
pub const SHIPPED: &str =
pub enum Step {
pub fn load(g: &mut Globals, pool: &Pool) -> Result<(), FrontError> {
pub fn steps<E>(
pub fn texts_of(ext: ExtensionRef) -> impl Iterator<Item = &'static str> {
use antt_terms::globals::DataName;
use antt_terms::Globals;
use antt_terms::native::ExtensionRef;
use antt_text::{FrontError, Pool, Schedule, Session};
}
}
}
}
