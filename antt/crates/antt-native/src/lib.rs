






        // otherwise, and this is where that should surface
        // unique, well-spelled names and satisfiable requirements — NativeRegistry::new panics
        assert!(r.select("list").is_err(), "list requires nat");
        assert_eq!(r.names(), ["nat", "list", "char", "string"]);
        assert_eq!(r.select("nat,list").unwrap().names(), ["nat", "list"]);
        let r = NativeRegistry::new(super::ALL);
    #[test]
    fn the_shipped_list_is_a_valid_registry() {
    use antt_terms::native::NativeRegistry;
    }
#![forbid(unsafe_code)]
#[cfg(test)]
// (Cargo's lint table says so too, for the whole workspace. A build that does not go through Cargo never reads that table,
// and Rattle's Bazel build compiles this crate: `docs/packaging.md` section 7.)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (`NativeRegistry::new`).
//! [`NativeExtension`](antt_terms::native::NativeExtension) trait, one module each, and the
//! Adding an extension is a module here whose `comes_with_antt` is true, an entry in [`ALL`], and a decision record; the
//! alone (name, requirement, the `--help` line), which binds no type and changes no verdict.
//! and `list`'s identity
//! antt's native extensions — the implementations of the kernel's
//! kernel crate takes no dependency for them and this one carries whatever they need.
//! list [`ALL`] the `antt` binary builds its registry from.
//! registry refuses a second extension of the same name when the binary starts
//! Such implementations may be compiled into `antt`, in a clearly separated module — this crate is that module: the
//! What an extension owes, and how to write one: `docs/native-extensions.md`.
//! What exists: `nat`, whole; `char` and `string`;
/// (`NativeRegistry::new(ALL)`).
/// Every extension this build offers, in the order `--help` lists them and a session's enabled
/// set iterates them — an immutable list of which a program builds its registry
mod tests {
pub const ALL: &[ExtensionRef] = &[&nat::Nat, &list::List, &char::Char, &string::Text];
pub mod char;
pub mod list;
pub mod nat;
pub mod string;
use antt_terms::native::ExtensionRef;
}
