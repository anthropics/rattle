



                .all(|d| d.status == antt_elab::session::Status::Admitted),
                .decls
                .iter()
             3-binder group's {narrow_ty} times (once per binder again?): elab/mod.rs \
             `Elab::ty_of_group`"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev f : ({} : ℕ) → ℕ\nf {} = zero\n",
            "the shared type of a 1,500-binder group was recorded {wide_ty} times for hover, a \
            "{:?}",
            "{wide_all} hover records for a 1,500-binder group"
            ..antt_elab::session::CheckOptions::on(stack)
            .count();
            .filter(|i| i.span.start as usize == at)
            .info
            .iter()
            checked
            checked.decls
            names.join(" ")
            names.join(" "),
            record_info: true,
            wide_all < 8 * 1500,
            wide_ty, narrow_ty,
        (records, checked.info.len())
        );
        );
        );
        );
        // and the whole file's records stay proportional to its size, not to N²
        // the shared type's `ℕ`: the byte span of its one occurrence in the group
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(
        k /= 26;
        let (narrow_ty, _) = records_for(stack, 3);
        let (wide_ty, wide_all) = records_for(stack, 1500);
        let at = src.find(" : ℕ) → ℕ").expect("the group's type") + " : ".len();
        let checked = antt_elab::session::check_file_with(&src, opts);
        let names: Vec<String> = (0..n).map(|i| format!("v{}", word(i))).collect();
        let opts = antt_elab::session::CheckOptions {
        let records = checked
        let src = format!(
        s.insert(0, (b'a' + (k % 26) as u8) as char);
        };
    antt_terms::with_large_stack(|stack| {
    for _ in 0..3 {
    let mut k = i;
    let mut s = String::new();
    s
    {
    }
    }
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! 0.09 s). Now a repeat's elaboration records nothing: `A`'s nodes are
//! Cost guard: recording hover information (`antt info`, the editor) for a declaration with a
//! elaborations once also recorded `A`'s nodes for hover again, and every such record moved the
//! guard counts records rather than seconds: a fixed number per node of `A` (as many as a
//! live display scope's mask over the group off and back on — a pass over the group per binder,
//! quadratic in its width (release: 4,000 binders 3.9 s, 8,000 binders 14.9 s, `antt check`
//! recorded once, from the first binder, and the time is linear (8,000 binders 0.17 s). The
//! repeat, under the first binder's surface numbering); each of those
//! three-binder group's), however wide the group.
//! WIDE binder group `(x₁ … xₙ : A)`. The shared type `A` is elaborated once per binder (for a
/// (hover records at the group's shared type, hover records in all) for an `n`-binder group.
/// `i` in letters (`aaa`, `aab`, …): names that are not one another's suffixed forms.
fn a_binder_groups_shared_type_is_recorded_once_not_once_per_binder() {
fn records_for(stack: antt_terms::StackBudget, n: usize) -> (usize, usize) {
fn word(i: usize) -> String {
}
}
}
