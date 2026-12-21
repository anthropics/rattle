







                        args.swap(a, b);
                        break 'pairs;
                        break 'pairs;
                        given.args.swap(a, b);
                    && matches!(self.converts(None, a.val, b.val), Ok(true))
                    (out[i].value, out[i].own) = (out[j].value, out[j].own);
                    (out[j].value, out[j].own) = (value, own);
                    *value
                    false => tm,
                    if let (Some(s), Some(t)) = (ty(self, args[a]), ty(self, args[b])) && s == t {
                    if matches!(self.converts(None, given.args[a].ty.val, given.args[b].ty.val), Ok(true)) {
                    let (value, own) = (out[i].value, out[i].own);
                    present.held.read(s, trail)?.0
                    return out;
                    true => { let ty = self.quote(cx, goal.ty); self.mk(Node::The(ty, tm)) }
                    }
                    }
                .find(|p| matches!(p.part, Part::Hypothesis(k) if k != down.field))
                .or_else(|| row(record, Part::Hypothesis(down.field)))
                // FAULT m5a: the same at an argument AFTER the one that is recursed on.
                cx = self.el.rename(cx, a, at_b);
                cx = self.el.rename(cx, b, at_a);
                false => at == position,
                for b in (0..a).rev() {
                for b in a + 1..args.len() {
                if let (Some(a), Some(b)) = (out[i].ty, out[j].ty)
                if let Some(x) = x.filter(|x| all.iter().all(|it: &(_, _)| it.0 != *x)) { all.push((x, named)); }
                let fault = if present.part == Part::Reach { "m5" } else { "m5a" };
                let n = written.len();
                let value = if crate::planted(fault) {
                self.compiled_form(checked, tm);
                spine.push(s.quote(value)?);
                true => at != position,
                written.len() == 2 && (written.iter()).all(|p| matches!(p, Pat::Variable { .. }));
                written.swap(0, 1);
                written.swap(n - 2, n - 1);
                {
                }
                }
                }
                } else {
                };
                };
            !cons.contains(&decl.con)
            'pairs: for a in (0..given.args.len()).rev() {
            'pairs: for a in 0..args.len() {
            (record.telescope.iter())
            ..
            // FAULT m1t, m1: a constructor's two variable patterns are swapped. FAULT m8t, m8: a path constructor's two dimensions.
            cons,
            explicit,
            false => &entry.steps[..],
            false => { self.el.told.copies += 1; self.el.told.copies }
            for (x, named, _) in self.el.names_of(cx) {
            for j in i + 1..out.len() {
            if ((crate::planted("m1t") && in_the_tree) || crate::planted("m1")) && two_names {
            if ((crate::planted("m8t") && in_the_tree) || crate::planted("m8")) && decl.dims == 2 {
            if crate::planted("m3") && record.telescope.iter().all(|p| p.cube.is_none()) =>
            if let [(a, at_a), (b, at_b), ..] = all[..] {
            it.tm = self.m.out().app(f, &args);
            leaf.names = self.exchanged(&leaf.names);
            let (mut args, depth) = (args.to_vec(), it.cx.depth());
            let (nth, at, _) = declared.pick(cons)?;
            let bare = |k: usize| declared.cons[k].fields.is_empty() && declared.cons[k].dims == 0;
            let mut all = Vec::new();
            let nth = taken.then_some(nth)?;
            let several = (0..declared.cons.len()).filter(|k| bare(*k)).count() > 1;
            let taken = match crate::planted("m9") && several && bare(at) && bare(position) {
            let two_names =
            let ty = |el: &mut Self, a| { let x = el.m.terms.var(a)?; let ty = el.m.type_at(cx.k, depth - 1 - x); Some(el.quote(cx, ty)) };
            named,
            return members.iter().find(|it| it.decl != d).map(|it| it.level);
            return Ok(());
            return Ok(());
            return Ok(());
            return;
            st.label.row_mut(slot).held.value = z;
            true => &entry.steps[..entry.steps.len() - 1],
            true => self.el.ambient(cx).copy,
            }
            }
            }
            }
            }
            }
            }
            };
        "                self.compiled_form(checked, tm);\n",
        "            head == self.m.terms.var(self.spine(tm).0),\n",
        "        all.sort_by_key(function);\n",
        "        let (mut cx, lets) = self.with_names(cx, &leaf.names)?;\n",
        "        let (rows, mut equations) = (",
        "        let given = self.arguments(call, tm)?;\n        let applied",
        "        let there = self.m.outer(cx.k, it.cx.depth()).env;\n",
        "        members.iter().find(|it| it.decl == d).map(|it| it.level)\n",
        "    pub fn at_a_leaf(",
        "    pub fn holds_as_it_stands(&mut self, form: T, since: usize) {\n",
        "    pub fn read_again(&mut self, all: Vec<First>) -> Res {\n",
        """                let tm = match !self.looks.around().prefix.starts_with("Prim") && antt_matches::planted("s1") {
        """            std::env::var_os("ANTT_MATCH_NOBODY").is_some() || head == self.m.terms.var(self.spine(tm).0),\n""",
        """        if antt_matches::planted("g4") && members.len() == 2 && members.iter().any(|it| it.decl == d) {
        """        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
        """        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
        """        let mut given = self.arguments(call, tm)?;
        """        let mut it = it;
        """        let text = !self.el.looks.around().prefix.starts_with("Prim");
        """    fn exchanged(&mut self, names: &[LeafName<K>]) -> Vec<LeafName<K>> {
        """    pub fn holds_as_it_stands(&mut self, form: T, since: usize) {
        """    pub fn read_again(&mut self, all: Vec<First>) -> Res {
        """FunctionId(if antt_matches::planted("g4") && members.len() == 2 { 1 - f as u32 } else { f as u32 }));\n""",
        "a call may change what an enclosing hypothesis is about",
        "a call two constructors down is served one constructor higher",
        "a case takes the clauses of another constructor (both with no field), in the tree alone",
        "a constructor's two variable patterns are swapped, in the tree alone",
        "a path constructor's two dimensions are swapped, in the tree alone",
        "a recursive call is served by the hypothesis of another recursive field",
        "a solved variable's slot gets another variable of its type, in the tree alone",
        "a where function is applied to its spine with two entries of one type exchanged",
        "an argument before the one recursed on: the entry's own value, not what the call writes",
        "antt-matches: elim.rs, cases_of",
        "antt-matches: rec/serve.rs",
        "antt-matches: rec/serve.rs",
        "antt-matches: rec/serve.rs",
        "antt-matches: rec/serve.rs",
        "antt-matches: rec/serve.rs",
        "antt-matches: rec/serve.rs",
        "antt-matches: split.rs",
        "antt-matches: tree/cases.rs, sort",
        "antt-matches: tree/cases.rs, sort",
        "antt-matches: tree/cases.rs, sort",
        "antt-matches: tree/cases.rs, sort",
        "antt-matches: tree/cases.rs, sort",
        "antt-matches: tree/cases.rs, sort",
        "antt-matches: tree/cases.rs, spread",
        "antt-matches: tree/column.rs",
        "antt-matches: unify/solve.rs",
        "antt-matches: unify/solve.rs",
        "antt-refiner: lift.rs, where_head",
        "antt-refiner: matches/calls.rs, being_compiled and calls_in",
        "antt-refiner: matches/calls.rs, served",
        "antt-refiner: matches/drive.rs, at_a_leaf",
        "antt-refiner: matches/drive.rs, at_a_leaf",
        "antt-refiner: matches/drive.rs, at_a_leaf",
        "antt-refiner: matches/drive.rs, at_a_leaf",
        "antt-refiner: matches/drive.rs, at_a_leaf",
        "antt-refiner: matches/drive.rs, form_at",
        "crates/antt-matches/src/elim.rs",
        "crates/antt-matches/src/rec/serve.rs",
        "crates/antt-matches/src/rec/serve.rs",
        "crates/antt-matches/src/rec/serve.rs",
        "crates/antt-matches/src/rec/serve.rs",
        "crates/antt-matches/src/rec/serve.rs",
        "crates/antt-matches/src/split.rs",
        "crates/antt-matches/src/state.rs",
        "crates/antt-matches/src/tree/cases.rs",
        "crates/antt-matches/src/tree/cases.rs",
        "crates/antt-matches/src/tree/cases.rs",
        "crates/antt-matches/src/tree/cases.rs",
        "crates/antt-matches/src/tree/column.rs",
        "crates/antt-matches/src/unify/solve.rs",
        "crates/antt-matches/src/unify/solve.rs",
        "FunctionId(f as u32));\n",
        "g1a",
        "g1b",
        "g1c",
        "g1d",
        "g2",
        "g3",
        "g4",
        "g5",
        "in a block of two functions each name means the other function",
        "in a block, a sibling's call is served by the other member's component",
        "in the cases that bind a name, of an elim expression in the declaration's second copy of a catch-all, the last two names from around it stand for each other",
        "k1",
        "m1",
        "m10",
        "m1p",
        "m1t",
        "m2",
        "m2t",
        "m3",
        "m4",
        "m5",
        "m5a",
        "m6",
        "m6t",
        "m7",
        "m8",
        "m8t",
        "m9",
        "mL",
        "of two copies that match a case, the later takes it",
        "pub struct Carried<T: Types> {\n    pub value: T::V,",
        "pub struct Carried<T: Types> {\n    value: T::V,",
        "s1",
        "the same at an argument after the one recursed on",
        "the same in its second alone",
        "the same in the declaration's first copy of a catch-all alone",
        "the same in the tree and in the oracle's walk, which sorts by the same function",
        "the same in the tree and in the walk",
        "the same in the tree and in the walk",
        "the same in the tree and in the walk",
        "the same in what is kept for the check too",
        "the same one step earlier, where the tree, an indirect slot and the walk all come",
        "the term of an elim expression with a nested pattern is ascribed its type, so that it has another shape",
        "two names of one type stand for each other's slot, where the body is read alone",
        "two of a served call's arguments, of one type, are exchanged",
        "under a written motive a constructor with no field takes the case of another",
        "what a split variable's slot holds has the constructor's two fields in the other order",
        && [a, b].iter().all(|a| a.is_a_copy() && a.open.is_empty())
        && all.iter().all(|p| matches!(p, Pat::Variable { .. }))
        && all.len() == 2
        && let [a, b, ..] = &alive[..]
        (false, [down])
        // FAULT m3: the hypothesis of ANOTHER recursive field. (Not where the node's telescope has a cube: the prelude's own ∥∥₁_rec would fall, at a face.)
        _ => false,
        alive.swap(0, 1);
        all.sort_by_key(function);
        all.swap(0, 1);
        False,
        False,
        for (j, down) in entry.steps.iter().enumerate() {
        for (j, down) in steps.iter().enumerate() {
        for i in 0..out.len() {
        if antt_matches::planted("g2") && let Node::App(f, args) = self.m.node(it.tm) {
        if antt_matches::planted("g3") {
        if let (Some(slot), Some(z)) = (slot_of_w, last) {
        if planted("g1b") || planted("g1c") && copy == 1 || planted("g1d") && copy == 2 {
        if planted("g5") && copy == 2 && self.text.local && !leaf.names.is_empty() {
        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
        if std::env::var_os("ANTT_MATCH_NOBODY").is_some() {
        let (mut cx, lets) = self.with_names(cx, &stand)?;
        let (rows, mut equations) = (""",
        let applied""",
        let copy = match leaf.covers.is_empty() {
        let last = (st.delta.iter().rev()).find_map(|e| e.as_variable().map(|v| v.bound.value));
        let last = steps.len() - 1;
        let mut cx = self.el.with_ambient(cx, |it| it.copy = copy);
        let mut leaf = leaf;
        let mut out = names.to_vec();
        let planted = |fault| text && antt_matches::planted(fault);
        let stand = if planted("g1a") { self.exchanged(&leaf.names) } else { leaf.names.clone() };
        let steps = match crate::planted("m4") && entry.steps.len() > 1 {
        let there = self.m.outer(cx.k, it.cx.depth()).env;
        members.iter().find(|it| it.decl == d).map(|it| it.level)
        out
        Pat::Con {
        Pat::Con { cons, .. } => cons.contains(&decl.con),
        pr = s.proj_nth(pr, if crate::planted("m7") { j ^ 1 } else { j });
        R + "lift.rs",
        R + "matches/again.rs",
        R + "matches/calls.rs",
        R + "matches/calls.rs",
        R + "matches/calls.rs",
        R + "matches/calls.rs",
        R + "matches/clauses.rs",
        R + "matches/clauses.rs",
        R + "matches/clauses.rs",
        R + "matches/drive.rs",
        R + "matches/drive.rs",
        R + "matches/drive.rs",
        r"""                // FAULT m5: the entry's own present value, and not what the call has there.
        r"""                spine.push(s.quote(*value)?);
        r"""            // FAULT m9: under a written motive a constructor with no field takes the case of another with none.
        r"""            let mut written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
        r"""            let nth = declared.picks(position, cons)?;
        r"""            let written = spread(s, &st.label, decl, nth, explicit, named, *at)?;
        r"""        (true, [_, ..]) => row(record, Part::Below),
        r"""        (true, [_, ..]) => row(record, Part::Below),
        r"""        .collect())
        r"""        .collect();
        r"""        .collect();
        r"""        .collect();
        r"""        // FAULT m4: a call two constructors down or more is served one constructor higher.
        r"""        // FAULT m7: the other member's component.
        r"""        let last = entry.steps.len() - 1;
        r"""        pr = s.proj_nth(pr, j);
        r"""    // FAULT k1
        r"""    // FAULT m10: nothing is asked.
        r"""    // The faults m1t, m2t, m8t are in the tree alone; m1, m2, m8 are the same in the tree and in the oracle's walk, which sorts by this function too.
        r"""    let again = st.asked(again, s, carrying, &[], hand.at)?;
        r"""    let again = st.asked(again, s, carrying, &[], hand.at)?;
        r"""    let mut all: Vec<Pat<S::T>> = parts
        r"""    let mut matched = false;
        r"""    let names_c =
        r"""    let puts = vec![(w, other.witness()), (q, refl)];
        r"""    let puts = vec![(w, other.witness()), (q, refl)];
        r"""    let trail = &nodes.label.trail;
        r"""    Ok(parts
        return Ok(None);
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        True,
        with_dims.swap(0, 1);
        {
        |pat: &Pat<S::T>| matches!(pat, Pat::Con { cons, .. } if cons.contains(&decl.con));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } if wrong_case && bare && explicit.is_empty() && named.is_empty() => {
        };
        };
    # (both readings serve a call alike, and this assertion is their guard)
    # (m6 writes a slot's value from another module)
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    ),
    // FAULT m1p: a constructor's two variable patterns are swapped, here, where the tree, 4.7 and the oracle's walk all come.
    // FAULT m2t, m2: at a constructor with no field the case takes the clauses of ANOTHER constructor with no field.
    // FAULT m6t (in the tree alone), m6 (in the tree and in the oracle's walk): w's slot gets the LAST variable of Δ, and not a.
    // FAULT mL: what x's slot holds, and what is put for x, has c's two fields in the other order.
    if (crate::planted("m6t") && !st.nothing_leaves()) || crate::planted("m6") {
    if crate::planted("k1")
    if crate::planted("m10") {
    if crate::planted("m1p")
    if crate::planted("mL") && with_dims.len() == 2 && dims.is_empty() {
    let bare = decl.fields.is_empty() && decl.dims == 0;
    let in_the_tree = !st.nothing_leaves();
    let mut matched = false;
    let mut with_dims = with_dims;
    let names_c = |pat: &Pat<S::T>| match pat {
    let slot_of_w = st.label.slot_of(w);
    let then =""",
    let then =""",
    let trail = &nodes.label.trail;
    let whole = s.con(decl.con, &p.data.levels, &ps, &with_dims);
    let whole = s.con(decl.con, &p.data.levels, &ps, &with_dims);
    let wrong_case = (crate::planted("m2t") && in_the_tree) || crate::planted("m2");
    Ok(all)
    pub fn at_a_leaf(""",
    std::env::var("ANTT_MATCH_FAULTS").is_ok_and(|on| on.split(',').any(|f| f == fault))
    {
    {
    }
    }
    }
    }
    }
    }
    };
"""
"""
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
""",
"""The faults that run.py plants in a copy of antt's compiler of matches, and the helper that switches them on.
# (name, whether the compiled function is WRONG under it, what it is, where).
# Added at the end of this file of the copy. The product has no such function and reads no such variable.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Under a fault that leaves the function right, a refusal is a false alarm.
/// Planted by tools/match-faults/run.py in a copy of the tree: is this planted fault switched on?
]
]
All the edits are made at once. Each keeps the old behavior unless a fault's name is in the environment variable
ANTT_MATCH_FAULTS (names with commas between them), so one build serves every run.
EDITS = [
Every edit is (file under the antt tree, the text that stands there, the text that is put for it).
FAULTS = [
HELPER = """
HELPER_FILE = "crates/antt-matches/src/lib.rs"
pub fn planted(fault: &str) -> bool {
R = "crates/antt-refiner/src/"
README.md says how to add a fault and what to do when an old text no longer fits.
SWITCH = "ANTT_MATCH_FAULTS"
The old text must stand in the file exactly once when its turn comes. There are no line numbers, which any change above would move.
}
