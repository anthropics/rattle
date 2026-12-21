






                "by",
                "met",
                "met",
                by: vec![name("Prim.Native.Nat.◌+◌"), name("Prim.Native.Nat.twice")],
                entry(0, "Assumed", &[BODY]),
                entry(1, "Abstract", &[BODY, "Prim.Native.Nat.deep"]),
                entry(3, "OpenedOutside", &[]),
                json!("Prim.Native.Nat.given")
                json!("Prim.Native.Nat.hidden")
                json!(["Prim.Native.Nat.◌+◌", "Prim.Native.Nat.twice"])
                name: name("Prim.Native.Nat.given"),
                name: name("Prim.Native.Nat.hidden"),
            "extension": "nat",
            "kind": kind,
            "message": native_warning_text(&all[at]),
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: a text outside the extension's module can unfold the operation, by an `unfolding` line that names `Prim.Native.Nat.◌+◌`, `Prim.Native.Nat.twice`. By itself this breaks nothing. It means that, if the operation's definition ever gets stuck, equality fails to be transitive in users' files and not only in the extension's module (antt's docs/native-extensions.md, duty 8). Take `unfoldable` off, and export lemmas.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: it reaches `υg`, a proposition symbol that does not hold where the operation is unfolded. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Take the symbol out of the definition, or seal the operation under it too.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: through `Prim.Native.Nat.◌+◌.@unfolding` it reaches `Prim.Native.Nat.given`, which has no body: it is an axiom, or has holes. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Define `Prim.Native.Nat.given`, or write the operation without it.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: at literals antt takes the extension's answer and does not compare it with the operation's definition, which may get stuck there: through `Prim.Native.Nat.◌+◌.@unfolding`, `Prim.Native.Nat.deep` it reaches `Prim.Native.Nat.hidden`, which is abstract and which the operation does not unfold. Where the operation is unfolded, equality may then fail to be transitive, and a term may lose its type as it computes (antt's docs/native-extensions.md, duty 7). Mark `Prim.Native.Nat.hidden` `abbrev`, or name it on the operation's `unfolding` line, or write the operation without it.",
            "native extension `nat`, operation `Prim.Native.Nat.◌+◌`: the operation is not abstract, so it equals its definition in every file. By itself this breaks nothing. It means that, if the operation's definition ever gets stuck, equality fails to be transitive in users' files and not only in the extension's module (antt's docs/native-extensions.md, duty 8). Take `abbrev` off the operation, and export lemmas.",
            "operation": "Prim.Native.Nat.◌+◌",
            "through": through,
            &[],
            &[BODY, "Prim.Native.Nat.deep"],
            &[BODY],
            ),
            ),
            ),
            entry(4, "NotAbstract", &[]),
            Met::Abstract {
            Met::Assumed {
            Met::OpenedOutside {
            with(
            with(
            with(
            with(entry(2, "Symbol", &[]), "met", json!("υg")),
            },
            },
            },
        ),
        ),
        ),
        [
        ]
        ])
        entry
        entry[key] = value;
        extension: "nat",
        json!([
        json!({
        met,
        native_warnings_json(&all),
        of_the_sum(
        of_the_sum(
        of_the_sum(
        of_the_sum(Met::NotAbstract, &[]),
        of_the_sum(Met::Symbol { name: name("υg") }, &[]),
        operation: "Prim.Native.Nat.◌+◌".into(),
        said,
        through: through.iter().map(|name| (*name).into()).collect(),
        })
    );
    );
    [
    ]
    assert_eq!(
    assert_eq!(
    assert_eq!(native_warnings_json(&[]), json!([]));
    let all = one_of_each();
    let entry = |at: usize, kind: &str, through: &[&str]| {
    let name = |name: &str| name.into();
    let said = one_of_each().map(|w| native_warning_text(&w));
    let with = |mut entry: serde_json::Value, key: &str, value: serde_json::Value| {
    NativeWarning {
    }
    };
    };
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a test outside this crate.
//! docs/native-extensions.md, "The warning"). The warnings are written out here. That the walk makes them is held by
//! What a session warns of in a native extension, in words and as data ([`native_warning_text`], [`native_warnings_json`];
/// `met` is there for the three kinds in which the definition reaches something, `by` for the one that names who opens the operation.
/// A warning about `nat`'s sum.
/// One of each kind.
const BODY: &str = "Prim.Native.Nat.◌+◌.@unfolding";
fn each_kind_as_data() {
fn each_kind_in_words() {
fn of_the_sum(met: Met, through: &[&str]) -> NativeWarning {
fn one_of_each() -> [NativeWarning; 5] {
use crate::report::{native_warning_text, native_warnings_json};
use crate::session::native_walk::{Met, NativeWarning};
use serde_json::json;
}
}
}
}
