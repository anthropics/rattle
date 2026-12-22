





        "a test extension"
        self.0
    assert!(!last.contains("a") && !last.contains("b") && last.contains("c"));
    assert_eq!(last.names(), ["c"]);
    assert_ne!(last, registry.select("a,b,c").expect("known names"));
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    let last = registry.select("c").expect("a known name");
    let registry = NativeRegistry::new(&ALL);
    }
    }
#[derive(Debug)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A set of native extensions holds what was selected and nothing else.
//! second extension requires its first, so every set it can make is a prefix. This registry has
//! The shipped registry cannot show a slip here: its
//! three that are independent.
fn the_last_of_three_enabled_alone_is_listed_alone() {
impl NativeExtension for Named {
static A: Named = Named("a");
static ALL: [ExtensionRef; 3] = [&A, &B, &C];
static B: Named = Named("b");
static C: Named = Named("c");
struct Named(&'static str);
use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
}
}
