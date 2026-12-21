# libraries/shared-names: a name and a module share a spelling

A header may bring an item and a module under one spelling. Behind it the item's members come first, and a header is warned where a member covers a name of the module.
The warning is stated in the module's checked file. The oracles that go over every fixture library compare it between two ways of checking (`crates/antt/tests/common/seen.rs`), and this library is where they meet one.
`crates/antt/tests/unused_oracle.rs` takes a tree over a cache only if it has a leaf that nothing uses. `TheModuleIsIdle` has one, and there the warning comes and goes with the leaf. Every other leaf of these headers is used or passed on.

| module | warned of | what it shows |
