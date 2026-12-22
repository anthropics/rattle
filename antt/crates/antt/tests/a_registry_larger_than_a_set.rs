






            "a registry of {} extensions was made, and a set has {MAX_EXTENSIONS} places",
            MAX_EXTENSIONS + 1
        "a test extension"
        "refused, but the words do not name both its size and the places of a set: {words}"
        "the last of a full registry, selected alone"
        )
        [last.as_str()],
        extension
        let extension: ExtensionRef = Box::leak(Box::new(Named(name)));
        let name: &'static str = format!("e{k}").leak();
        names(MAX_EXTENSIONS + 1) && names(MAX_EXTENSIONS),
        NativeRegistry::new(extensions(MAX_EXTENSIONS + 1));
        panic!(
        self.0
        set.names(),
    );
    );
    all.collect::<Vec<_>>().leak()
    assert!(
    assert_eq!(
    fn name(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    let all = (0..n).map(|k| {
    let Err(refusal) = std::panic::catch_unwind(|| {
    let full = NativeRegistry::new(extensions(MAX_EXTENSIONS));
    let last = format!("e{}", MAX_EXTENSIONS - 1);
    let names = |n: usize| words.contains(&n.to_string());
    let set = full.select(&last).expect("a known name");
    let words = refusal.downcast_ref::<String>().expect("a message");
    }
    }
    }) else {
    });
    };
#[derive(Debug)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A set of native extensions has a fixed number of places, one for each extension of its registry, and
//! places is refused when it is made, as the documentation of its constructor says under "Panics". The
//! registry some name would have no place of its own. So a registry with more extensions than a set has
//! shipped registry is far below that number: only a host's own registry can ask.
//! what a session trusts is read off the set. In a larger
/// `n` extensions that require nothing: `e0`, `e1`, …
/// In a full registry the last extension has a place of its own. One extension more is refused.
fn a_full_registry_is_made_and_one_more_is_refused() {
fn extensions(n: usize) -> &'static [ExtensionRef] {
impl NativeExtension for Named {
struct Named(&'static str);
use antt_terms::native::{ExtensionRef, MAX_EXTENSIONS, NativeExtension, NativeRegistry};
}
}
}
