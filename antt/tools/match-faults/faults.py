# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The faults that run.py plants in a copy of antt's compiler of matches, and the helper that switches them on.

Every edit is (file under the antt tree, the text that stands there, the text that is put for it).
The old text must stand in the file exactly once when its turn comes. There are no line numbers, which any change above would move.
All the edits are made at once. Each keeps the old behavior unless a fault's name is in the environment variable
ANTT_MATCH_FAULTS (names with commas between them), so one build serves every run.
README.md says how to add a fault and what to do when an old text no longer fits.
"""

SWITCH = "ANTT_MATCH_FAULTS"

# Added at the end of this file of the copy. The product has no such function and reads no such variable.
HELPER_FILE = "crates/antt-matches/src/lib.rs"
HELPER = """
/// Planted by tools/match-faults/run.py in a copy of the tree: is this planted fault switched on?
pub fn planted(fault: &str) -> bool {
    std::env::var("ANTT_MATCH_FAULTS").is_ok_and(|on| on.split(',').any(|f| f == fault))
}
"""

# (name, whether the compiled function is WRONG under it, what it is, where).
# Under a fault that leaves the function right, a refusal is a false alarm.
FAULTS = [
    (
        "m1t",
        True,
        "a constructor's two variable patterns are swapped, in the tree alone",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m1",
        True,
        "the same in the tree and in the oracle's walk, which sorts by the same function",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m1p",
        True,
        "the same one step earlier, where the tree, an indirect slot and the walk all come",
        "antt-matches: tree/cases.rs, spread",
    ),
    (
        "m2t",
        True,
        "a case takes the clauses of another constructor (both with no field), in the tree alone",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m2",
        True,
        "the same in the tree and in the walk",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m3",
        True,
        "a recursive call is served by the hypothesis of another recursive field",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m4",
        True,
        "a call two constructors down is served one constructor higher",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m5",
        True,
        "an argument before the one recursed on: the entry's own value, not what the call writes",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m5a",
        True,
        "the same at an argument after the one recursed on",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m6t",
        True,
        "a solved variable's slot gets another variable of its type, in the tree alone",
        "antt-matches: unify/solve.rs",
    ),
    (
        "m6",
        True,
        "the same in the tree and in the walk",
        "antt-matches: unify/solve.rs",
    ),
    (
        "m7",
        True,
        "in a block, a sibling's call is served by the other member's component",
        "antt-matches: rec/serve.rs",
    ),
    (
        "m8t",
        True,
        "a path constructor's two dimensions are swapped, in the tree alone",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m8",
        True,
        "the same in the tree and in the walk",
        "antt-matches: tree/cases.rs, sort",
    ),
    (
        "m9",
        True,
        "under a written motive a constructor with no field takes the case of another",
        "antt-matches: elim.rs, cases_of",
    ),
    (
        "m10",
        True,
        "a call may change what an enclosing hypothesis is about",
        "antt-matches: rec/serve.rs",
    ),
    (
        "mL",
        False,
        "what a split variable's slot holds has the constructor's two fields in the other order",
        "antt-matches: split.rs",
    ),
    (
        "s1",
        False,
        "the term of an elim expression with a nested pattern is ascribed its type, so that it has another shape",
        "antt-refiner: matches/drive.rs, form_at",
    ),
    (
        "k1",
        True,
        "of two copies that match a case, the later takes it",
        "antt-matches: tree/column.rs",
    ),
    (
        "g1a",
        True,
        "two names of one type stand for each other's slot, where the body is read alone",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g1b",
        True,
        "the same in what is kept for the check too",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g1c",
        True,
        "the same in the declaration's first copy of a catch-all alone",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g1d",
        True,
        "the same in its second alone",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g5",
        True,
        "in the cases that bind a name, of an elim expression in the declaration's second copy of a catch-all, the last two names from around it stand for each other",
        "antt-refiner: matches/drive.rs, at_a_leaf",
    ),
    (
        "g2",
        True,
        "a where function is applied to its spine with two entries of one type exchanged",
        "antt-refiner: lift.rs, where_head",
    ),
    (
        "g3",
        True,
        "two of a served call's arguments, of one type, are exchanged",
        "antt-refiner: matches/calls.rs, served",
    ),
    (
        "g4",
        True,
        "in a block of two functions each name means the other function",
        "antt-refiner: matches/calls.rs, being_compiled and calls_in",
    ),
]

R = "crates/antt-refiner/src/"

EDITS = [
    (
        "crates/antt-matches/src/tree/column.rs",
        r"""    let mut matched = false;
""",
        r"""    // FAULT k1
    if crate::planted("k1")
        && let [a, b, ..] = &alive[..]
        && [a, b].iter().all(|a| a.is_a_copy() && a.open.is_empty())
    {
        alive.swap(0, 1);
    }
    let mut matched = false;
""",
    ),
    # (m6 writes a slot's value from another module)
    (
        "crates/antt-matches/src/state.rs",
        "pub struct Carried<T: Types> {\n    value: T::V,",
        "pub struct Carried<T: Types> {\n    pub value: T::V,",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""    Ok(parts
""",
        r"""    let mut all: Vec<Pat<S::T>> = parts
""",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""        .collect())
""",
        r"""        .collect();
    // FAULT m1p: a constructor's two variable patterns are swapped, here, where the tree, 4.7 and the oracle's walk all come.
    if crate::planted("m1p")
        && all.len() == 2
        && all.iter().all(|p| matches!(p, Pat::Variable { .. }))
    {
        all.swap(0, 1);
    }
    Ok(all)
""",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""    let names_c =
        |pat: &Pat<S::T>| matches!(pat, Pat::Con { cons, .. } if cons.contains(&decl.con));
""",
        r"""    // The faults m1t, m2t, m8t are in the tree alone; m1, m2, m8 are the same in the tree and in the oracle's walk, which sorts by this function too.
    let in_the_tree = !st.nothing_leaves();
    // FAULT m2t, m2: at a constructor with no field the case takes the clauses of ANOTHER constructor with no field.
    let wrong_case = (crate::planted("m2t") && in_the_tree) || crate::planted("m2");
    let bare = decl.fields.is_empty() && decl.dims == 0;
    let names_c = |pat: &Pat<S::T>| match pat {
        Pat::Con {
            cons,
            explicit,
            named,
            ..
        } if wrong_case && bare && explicit.is_empty() && named.is_empty() => {
            !cons.contains(&decl.con)
        }
        Pat::Con { cons, .. } => cons.contains(&decl.con),
        _ => false,
    };
""",
    ),
    (
        "crates/antt-matches/src/tree/cases.rs",
        r"""            let written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
""",
        r"""            let mut written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
            // FAULT m1t, m1: a constructor's two variable patterns are swapped. FAULT m8t, m8: a path constructor's two dimensions.
            let two_names =
                written.len() == 2 && (written.iter()).all(|p| matches!(p, Pat::Variable { .. }));
            if ((crate::planted("m1t") && in_the_tree) || crate::planted("m1")) && two_names {
                written.swap(0, 1);
            }
            if ((crate::planted("m8t") && in_the_tree) || crate::planted("m8")) && decl.dims == 2 {
