// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session warns of in a native extension, in words and as data ([`native_warning_text`], [`native_warnings_json`];
//! docs/native-extensions.md, "The warning"). The warnings are written out here. That the walk makes them is held by
//! a test outside this crate.

use crate::report::{native_warning_text, native_warnings_json};
use crate::session::native_walk::{Met, NativeWarning};
use serde_json::json;

const BODY: &str = "Prim.Native.Nat.◌+◌.@unfolding";

/// A warning about `nat`'s sum.
fn of_the_sum(met: Met, through: &[&str]) -> NativeWarning {
    NativeWarning {
        extension: "nat",
        operation: "Prim.Native.Nat.◌+◌".into(),
        met,
        through: through.iter().map(|name| (*name).into()).collect(),
    }
}

/// One of each kind.
fn one_of_each() -> [NativeWarning; 5] {
    let name = |name: &str| name.into();
    [
        of_the_sum(
            Met::Assumed {
                name: name("Prim.Native.Nat.given"),
            },
            &[BODY],
        ),
        of_the_sum(
            Met::Abstract {
                name: name("Prim.Native.Nat.hidden"),
            },
            &[BODY, "Prim.Native.Nat.deep"],
        ),
        of_the_sum(Met::Symbol { name: name("υg") }, &[]),
        of_the_sum(
            Met::OpenedOutside {
                by: vec![name("Prim.Native.Nat.◌+◌"), name("Prim.Native.Nat.twice")],
            },
            &[],
        ),
        of_the_sum(Met::NotAbstract, &[]),
    ]
}

#[test]
fn each_kind_in_words() {
    let said = one_of_each().map(|w| native_warning_text(&w));
