






















                        _ => false,
                        None
                        operation = operation.or(Some(d));
                        Tm::App(..) => held(xs[0].0) && held(ys[0].0),
                        Tm::Con(..) | Tm::Pi(..) | Tm::Lam(..) | Tm::RecTy(_) | Tm::Rec(_) => true,
                        todo.extend(args.into_iter().rev().map(|arg| (arg, true)));
                    && !one_head
                    && calls
                    && let Some(pair) = computed(a, b, false)
                    && let Some(pair) = computed(a, b, firm)
                    && match ts.get(a) {
                    && matches!(ts.get(xs[0].0), Tm::Def(..))
                    && nothing_yet(&found)
                    && nothing_yet(&found)
                    && one.is_none()
                    && one.is_none()
                    (At::Under, _) | (_, 1..) => At::Under,
                    _ => At::Open,
                    _ => None,
                    _ => Some(head),
                    _ if faced => At::Under,
                    apart += 1;
                    continue;
                    continue;
                    folded.push_front((a, b));
                    for_good |= firm && clash(ts, a, b);
                    note(&mut found, &mut met, d);
                    Tm::Bind(_, body) => Some(body),
                    Tm::Def(d, _) if natives.contains(&d) && shut(d) => {
                    Tm::Elim(s, _) => scrutinee_at(globals, s).and_then(|at| args.get(at).copied()),
                    todo.push(pair);
                    todo.push(pair);
                    todo.push(Work::Calls(c, met, apart));
                    todo.push(Work::Folded(a, b, met, apart));
                    }
                    };
                (c.into_iter().chain(d)).for_each(|d| note(&mut found, &mut met, d));
                (c.into_iter().chain(d)).for_each(|d| note(&mut found, &mut met, d));
                .chain(args)
                .collect()
                .into_iter()
                .map(|part| (part, 0))
                // (not a call of a variable: its result may be of a type with one element, and then its arguments do not matter)
                // (nothing that a line can name so far: the call's value may be stuck on more than its text shows)
                // (pushed last first, so that they are walked in order)
                // (two calls are unlike if their heads are)
                At::Computed,
                break;
                break;
                continue;
                continue;
                continue;
                continue;
                firm,
                if !alike {
                if at == At::Open
                if at == At::Open
                if at == At::Open
                if let Some(c) = one {
                if met == met_before && apart > apart_before {
                if met == met_before && apart > apart_before {
                into.push(d);
                let (head, args) = spine(ts, t);
                let (xs, ys) = (parts(ts, a), parts(ts, b));
                let alike = of_one_kind(ts, a, b) && xs.len() == ys.len();
                let calls = matches!(ts.get(a), Tm::App(..));
                let faced = matches!(ts.get(a), Tm::Sys(..) | Tm::SubTy(..) | Tm::OutS(..));
                let firm = firm
                let held = |head: TmId| matches!(ts.get(head), Tm::DataTy(..) | Tm::RecordTy(..));
                let one_head = alike && (!calls || of_one_kind(ts, xs[0].0, ys[0].0));
                let pairs = xs.into_iter().zip(ys).rev();
                let within = |k: u32| match (at, k) {
                match ts.get(head) {
                match ts.get(line) {
                None
                None
                operation = operation.or(Some(d));
                return Some(what_a_line_names(globals, d, hold));
                Some(ts.arg(run, 2))
                todo.extend(pairs.map(|((x, k), (y, l))| Work::Pair(x, y, within(k.max(l)), firm)));
                todo.extend(ts.children(t).into_iter().rev().map(|field| (field, true)));
                todo.push((carried, false));
                todo.push((ts.arg(run, 3), false));
                x_term.unwrap_or(a),
                y_term.unwrap_or(b),
                {
                {
                {
                | Tm::CofType
                | Tm::IType
                | Tm::Pi(..)
                | Tm::RecordTy(..)
                | Tm::RecTy(_)
                | Tm::Type(_)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                };
            && !unfolds(globals, d, hold)
            && let (Tm::App(..), Tm::Elim(s, _)) = (ts.get(t), ts.get(head))
            && let Some(DefBody::Symbol(bound)) = globals.def(symbol).map(|def| &def.body)
            (c, d) if c != d => {
            (None, None) => return None,
            (None, None) => x.stuck_on.map(|d| Work::Stuck(Some(d), None)),
            (one, _) => {
            (x, y) => (x.unwrap_or(as_it_is(a)), y.unwrap_or(as_it_is(b))),
            (x_term, y_term) => Some(Work::Pair(
            )),
            *room = left;
            .fold(body, |f, x| ts.add(Tm::App(f, *x)))
            .iter()
            // (A coercion that stands in a normal form is stuck on its line of types or, at a data type, on the term that it carries. The line is
            // (a pair whose head forms are not to be had is passed over)
            // (an operation that is applied to nothing)
            // (an outer pair's parts are done after an inner pair's)
            // (neither can be walked: what both are stuck on, if anything. Else nothing is to be had, and the two are walked as they stand)
            // (these three compute once what they take apart is a value)
            // looked at first. So too a composition: its type, then its cap.)
            // neither waits, or both wait for one definition: they are walked on, part by part
            [head]
            _ => None,
            _ => return None,
            _ => {}
            _ if families.contains(&t) => families.extend(inside.iter().map(|part| part.0)),
            _ if x.stuck_on != y.stuck_on => Some(Work::Stuck(x.stuck_on, y.stuck_on)),
            break;
            break;
            break;
            continue;
            continue;
            continue;
            found.push(d);
            if !into.contains(&d) && (may || !natives.contains(&d) && !families.contains(&t)) {
            if may {
            inside.drain(..(1 + scrutinee_at(globals, s).unwrap_or(0)).min(inside.len()));
            inside.remove(0);
            let (head, args) = spine(ts, t);
            let into = if may { &mut found } else { &mut shut };
            let may = *may.entry(d).or_insert_with(|| may_unfold(d));
            let Some((a, b)) = nothing_yet(&found).then(|| folded.pop_front()).flatten() else {
            let Some(left) = room.checked_sub(1) else {
            return false;
            return false;
            return true;
            return true;
            return true;
            stuck_on: None,
            term: Some(term),
            Tm::App(..) => {
            Tm::Coe(_, _, line, carried) if through == Through::Kan => {
            Tm::CofAnd(a, b) => faces.extend([a, b]),
            Tm::CofSym(symbol) => found.push(symbol),
            Tm::CofTop => {}
            Tm::Con(..) if argument => {
            Tm::DataTy(..)
            Tm::Def(d, _) if shut(d) && !natives.contains(&d) => {
            Tm::Def(d, _) if shut(d) => {
            Tm::ExtApp(parts) => Some(ts.arg(parts, 0)),
            Tm::ExtBody(family, _) => _ = families.insert(family),
            Tm::HCom(run) if through == Through::Kan => {
            Tm::Proj(x, _) | Tm::OutS(x) => Some(x),
            Tm::TCoe(run) | Tm::Cap(run) if through == Through::Kan => Some(ts.arg(run, 3)),
            Tm::VProj(run) if through == Through::Kan => Some(ts.arg(run, 4)),
            todo.extend(computed(a, b, false));
            todo.extend(symbols_of(globals.terms(), *bound).unwrap_or_default());
            ts.get(t),
            waits_for(globals, &natives, &mut room, a, &hold, through),
            waits_for(globals, &natives, &mut room, b, &hold, through),
            Work::Calls(d, met_before, apart_before) => {
            Work::Folded(a, b, met_before, apart_before) => {
            Work::Pair(a, b, at, firm) => (a, b, at, firm),
            Work::Stuck(c, d) => {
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
            };
            };
        !natives.contains(d) && *may.borrow_mut().entry(*d).or_insert_with(|| may_unfold(*d))
        (body, binds) = (under, binds + 1);
        (globals.def(d)).is_some_and(|def| def.body == DefBody::Sealed)
        (Tm::CofSym(p), Tm::CofSym(q)) => p == q,
        (Tm::Con(c, _), Tm::Con(d, _)) => c != d,
        (Tm::Con(c, _), Tm::Con(d, _)) | (Tm::PathCon(c, _), Tm::PathCon(d, _)) => c == d,
        (Tm::DataTy(s, _), Tm::DataTy(t, _)) | (Tm::Elim(s, _), Tm::Elim(t, _)) => s == t,
        (Tm::Def(c, _), Tm::Def(d, _)) => c == d,
        (Tm::Lit(k), Tm::Lit(l)) => k != l,
        (Tm::Lit(k), Tm::Lit(l)) => k == l,
        (Tm::Meta(m), Tm::Meta(n)) => m == n,
        (Tm::Proj(_, f), Tm::Proj(_, g)) => f == g,
        (Tm::RecordTy(r, _), Tm::RecordTy(s, _)) => r == s,
        (Tm::Type(_), Tm::Type(_)) => false,
        (Tm::Type(l), Tm::Type(m)) => l == m,
        (Tm::Var(i), Tm::Var(j)) => i == j,
        (ts.get(body), binds < args.len())
        (ty, binders) = (cod, binders + 1);
        (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
        )
        ) {
        *met += 1;
        // (a `let`'s type is no part of what was searched: no search looks there)
        // (a side that was not computed stands as it is)
        // (a stuck eliminator's motive and cases are code, and no search looks there)
        // (A twin has no name of its own, takes other arguments than the `abbrev` whose body it holds, and that body is short: it is read through.)
        // (pushed last first, so that they are walked in order)
        /// and records stand above them, so that they are compared whatever unfolds in the two sides
        /// beneath a binder, or a face, which the context that head forms are computed in does not assume
        /// beneath no binder of the two that are compared
        /// many times, and so many pairs had been seen to differ for good
        /// so too, and they are head forms already
        /// the parts of these two calls of one definition have been walked; the counts before that, as for `Calls`
        /// the parts of two terms that wait for this definition have been walked; before that, a definition had been met so
        /// two terms, where they stand, and whether they stand FIRM: only constructors, the arguments of data and record types, `Π`, `λ`, record types
        /// what the values of two terms are stuck on
        _ => former(x) && former(y) && !of_one_kind(ts, x, y),
        _ => None,
        _ => ts.children_under(t),
        args.push(a);
        args.push(x);
        args[binds..]
        Calls(DefId, usize, usize),
        Computed,
        crate::elab::unfold::waits_for(globals.terms(), form.ty, &|s| hold.contains(&s), &name);
        false => found,
        Folded(TmId, TmId, usize, usize),
        found.retain(|d| !natives.contains(d));
        head = f;
        if !alike || xs.len() != ys.len() {
        if !found.contains(&d) {
        if !seen.insert(t) {
        if a == b {
        if all.insert(symbol)
        if argument {
        if let Some(&(head, _)) = inside.first()
        if let Some(d) = waits_for(globals, &natives, &mut room, t, &hold, Through::Calls) {
        if looked > PAIRS {
        if matches!(ts.get(t), Tm::Def(..) | Tm::Meta(_)) {
        if matches!(ts.get(t), Tm::Let(..)) {
        if matches!(ts.get(t), Tm::Meta(_)) {
        if seen.len() > PAIRS {
        let (a, b, at, firm) = match work {
        let (x, y) = match (head_form(a), head_form(b)) {
        let (xs, ys) = (ts.children(a), ts.children(b));
        let [a, b] = [a, b].map(|t| a_twins_call_unfolded(globals, t).unwrap_or(t));
        let alike = crate::elab::termmap::of_one_kind(ts, a, b) && binder(a) == binder(b);
        let as_it_is = |term| HeadForm {
        let body = termmap::at_levels(ts, s, body, &at);
        let body = termmap::instantiate(ts, s, body, &args[..binds]);
        let built_on = match ts.get(t) {
        let mut inside = parts(ts, t);
        let Some((a, b)) = todo.pop() else {
        let Some((t, argument)) = todo.pop() else {
        let Some(t) = todo.pop() else {
        let Some(work) = todo.pop() else {
        looked += 1;
        match (
        match (x.term, y.term) {
        match ts.get(face) {
        match ts.get(t) {
        matches!(
        Open,
        Pair(TmId, TmId, At, bool),
        return d;
        return false;
        return None;
        return None;
        Stuck(Option<DefId>, Option<DefId>),
        t = f;
        Tm::App(..) => {
        Tm::Ext(x, _) | Tm::ExtLam(x, _) | Tm::Bind(x, _) => Some(x),
        Tm::Let(x, ..) | Tm::Pi(x, ..) | Tm::Lam(x, _) | Tm::ILam(x, _) | Tm::CLam(x, _) => Some(x),
        todo.extend(built_on.map(|t| (t, false)));
        todo.extend(inside.into_iter().rev().map(|(part, _)| part));
        todo.extend(ts.children(t));
        todo.extend(ts.children_under(t).into_iter().map(|(part, _)| part));
        todo.extend(xs.into_iter().zip(ys));
        true => shut,
        Under,
        {
        {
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
        }
        }
        }
        }
        }
        };
        };
        };
        };
        };
        };
        };
        };
    #[derive(Clone, Copy, PartialEq)]
    (behind.first().and_then(|it| globals.lookup(it))).unwrap_or(d)
    (t, args)
    .ok()
    // (`may_unfold` is asked once of each definition: many parts of a goal wait for `◌+◌`)
    // (pairs of calls of one definition whose arguments differ for good with nothing between any, the outermost first)
    // (what is still to be looked at, the next one last; `true`: it is an argument of a native operation, or a field of one)
    // (what no line can name counts only where nothing else is found; `may_unfold` is asked once of each definition)
    // how many pairs differed for good, and how many times a definition was met (one that is in `found` already too)
    /// `tcoe`, `cap` and `vproj` to what they take apart. Asked only where [`Through::Calls`] finds nothing: a line of types often names a
    /// `vproj` are taken to wait for nothing, and are walked part by part.
    /// application, projection, a data type's eliminator, application to dimensions and `out_s`. A coercion, a composition, `tcoe`, `cap` and
    /// built up can be any size.)
    /// compared, with nothing above them that can unfold or compute. (`false` says nothing. And `true` does not say that no `unfolding` line cures
    /// definition that stands in by its signature)
    /// definition that the proof does not need unfolded.
    /// the abstract definition that its value is stuck on, if it is stuck on one (under `--allow-holes` also a
    /// the abstract definitions that stand between the two, in the order met and each once
    /// the declaration: under a line its elaboration may go another way, and come to compare other terms.)
    /// the head form read back, no definition unfolded; `None`: it is too large. (Read-back shares nothing, so what a long run has
    /// The two terms differ whatever unfolds in them: somewhere two different constructors, two different literals or two different type formers are
    /// those, and also a coercion to its line of types and then to the term that it carries, a composition to its type and then to its cap, and
    /// Where two terms stand.
    a: TmId,
    all
    args.reverse();
    args.reverse();
    assumed: &[DefId],
    assumed: &[DefId],
    assumed: &[DefId],
    b: TmId,
    Between { found, for_good }
    binders.checked_sub(1)
    Calls,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    crate::elab::twin::wrapper_name(&def.name)?;
    d: DefId,
    enum At {
    enum Work {
    false
    false
    false
    fn note(found: &mut Vec<DefId>, met: &mut usize, d: DefId) {
    for _ in 0..crate::elab::NATIVE_ARGUMENTS {
    for _ in 0..PAIRS {
    for _ in 0..PAIRS {
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    globals: &Globals,
    head_form: &mut dyn FnMut(TmId) -> Option<HeadForm>,
    hold: &Set<DefId>,
    hold: &Set<DefId>,
    if !nothing_yet(&found) {
    if matches!(ts.get(body), Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..)) {
    Kan,
    let ((x, _), (y, _)) = (spine(ts, a), spine(ts, b));
    let (mut apart, mut met) = (0usize, 0usize);
    let (mut body, mut binds) = (def.body.term()?, 0);
    let (mut found, mut faces) = (Vec::new(), vec![psi]);
    let (mut found, mut looked) = (Vec::new(), 0usize);
    let (mut found, mut shut, mut todo) = (Vec::new(), Vec::new(), vec![t]);
    let (mut head, mut args) = (t, Vec::new());
    let (mut seen, mut may) = (crate::hash::Set::new(), crate::hash::Map::new());
    let (mut todo, mut all) = (assumed.to_vec(), Set::default());
    let (mut todo, mut for_good) = (vec![Work::Pair(a, b, At::Open, true)], false);
    let (mut todo, mut operation) = (vec![(t, false)], None);
    let (mut ty, mut binders) = (decl.sorts.get(s.sort as usize)?.elim_ty, 0usize);
    let (natives, mut room) = (crate::elab::seen::native_ops(globals), ARGUMENTS);
    let (natives, mut room) = (crate::elab::seen::native_ops(globals), ARGUMENTS);
    let (ts, decl) = (globals.terms(), globals.data(s.data)?);
    let (ts, hold) = (globals.terms(), with_what_they_entail(globals, assumed));
    let (ts, hold) = (globals.terms(), with_what_they_entail(globals, assumed));
    let at: Vec<_> = (0..levels.len()).map(|i| ts.level_arg(levels, i)).collect();
    let behind =
    let binder = |t| match ts.get(t) {
    let def = globals.def(twin)?;
    let former = |t: TmId| {
    let may = std::cell::RefCell::new(crate::hash::Map::new());
    let mut args = Vec::new();
    let mut computed = |a: TmId, b: TmId, firm: bool| {
    let mut families = crate::hash::Set::new();
    let mut folded = std::collections::VecDeque::new();
    let mut todo = vec![(a, b)];
    let mut todo = vec![t];
    let mut todo = vec![t];
    let name = |symbol| Some(globals.def(symbol)?.name.clone());
    let nameable = |d: &DefId| {
    let nothing_yet = |found: &[DefId]| !found.iter().any(nameable);
    let shut = |d: DefId| {
    let Some(form) = (globals.def(d)).filter(|it| antt_text::names::names_a_form(&it.name)) else {
    let Some(Tm::SubTy(_, psi, _)) = globals.def(d).map(|def| ts.get(def.ty)) else {
    let Tm::Def(twin, levels) = ts.get(head) else {
    let ts = globals.terms();
    let ts = globals.terms();
    let ts = globals.terms();
    loop {
    match (ts.get(a), ts.get(b)) {
    match (ts.get(x), ts.get(y)) {
    match found.is_empty() && shut.len() <= crate::elab::TRIED_AT_MOST {
    match ts.get(t) {
    may_unfold: &dyn Fn(DefId) -> bool,
    may_unfold: &dyn Fn(DefId) -> bool,
    natives: &[DefId],
    operation
    pub for_good: bool,
    pub found: Vec<DefId>,
    pub stuck_on: Option<DefId>,
    pub term: Option<TmId>,
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
    reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
    reason = "read after the task, for what a refusal's report says: no verdict goes by it"
    reason = "read after the task, for words: what is stuck on the constant has read its type, which names the symbols; and a symbol enters a session with its definitions"
    room: &mut usize,
    Some(found)
    symbols_of(ts, psi).is_some_and(|all| all.iter().all(|symbol| hold.contains(symbol)))
    t: TmId,
    t: TmId,
    termmap::outside_a_task(globals.limits().stack, |s| {
    through: Through,
    through: Through,
    use crate::elab::termmap;
    while let (Tm::Lam(_, under) | Tm::ILam(_, under) | Tm::CLam(_, under), true) =
    while let Some(face) = faces.pop() {
    while let Some(symbol) = todo.pop() {
    while let Some(t) = todo.pop() {
    while let Some(t) = todo.pop() {
    while let Tm::App(f, a) = ts.get(t) {
    while let Tm::App(f, x) = ts.get(head) {
    while let Tm::Pi(_, _, cod) = ts.get(ty) {
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    })
    };
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Eq)]
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
#[expect(
) -> Between {
) -> DefId {
) -> Option<DefId> {
) -> Set<DefId> {
) -> Vec<DefId> {
)]
)]
)]
)]
)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//! ([`stuck_in`], `TaskCx::stuck_in_what_was_searched`).
//! (`TaskCx::say_what_the_sides_compute_to`). In a normal form a reference to an abstract definition stands only where
//! (`TaskCx::stand_between_the_head_forms`). Where two terms are not of one kind, or are calls with different heads, each is
//! `program` unfolds to, has a head form that is built on that definition's call, however long the normal form of another argument
//! A definition that the module at hand may not unfold also counts as nothing found, since no line of that module can name it. Each further way of
//! A native operation is abstract too, and stands in a normal form wherever an argument of its call is no literal. Nothing outside its
//! A refusal may also come of a search that found nothing: `rw`, `simp` or `grw` saw no instance in a goal. There is one term then. What is
//! are the two sides' normal forms, which the session computes after the task for the refusal's words
//! asked for is what its value is stuck on at its head, if the module may unfold that, and else what parts of its normal form wait for
//! call. So the report says "may wait on". And it can miss one that it did wait on. An abstract definition that does unfold at the
//! definition that the refusal did not wait on: a transparent one that stands folded on the other side may compute to the very
//! first computed to its HEAD form, and only so far: its arguments are not computed. `run 9 program`, stuck on a definition that
//! here. (For the two sides' own heads the session has it from their values: `crate::elab::NfSide::stuck_on`.)
//! looking is still tried ([`stand_between`]). Its call is not looked beneath.
//! metavariable. Then the two sides are walked as the refusal quotes them, definitions not unfolded. That can name a
//! module may unfold it, so to ask for it would end the search. Its call is taken to wait for what its arguments wait for ([`waits_for`]).
//! Often there is no pair of normal forms: one takes more steps than a display may, say, or a side holds a hole or a
//! read off the value itself, so it is known also where the head form is too large to be read back. Where nothing else finds anything, the
//! refusal may stand folded too. A term is not taken to wait for such a one ([`unfolds`]), and what its call computes to is not seen
//! that definition does not unfold, and whatever is built on its call by application, projection or elimination waits for it.
//! The comparison that failed answers yes or no: where it failed is not to be had. What is to be had
//! two are walked as they are shown computed, if both are, and then as far as they can be computed, a blank being a stuck head.
//! What a refusal asked for (spec §4.14): the abstract definitions that stand in the way of two terms' being equal.
//! What is named is tried (`session/words/unfolding_help.rs`), so a name too many costs a run.
//! Where there is no pair of normal forms and all that finds nothing, the two sides as quoted are walked once more
//! would take. Two calls of one definition whose arguments differ for good are computed so too. What a computed value is stuck on is
///
///
/// [`stand_between`]. At most [`PAIRS`] terms are looked at.
/// `assumed` with all that it entails. A symbol is declared with a bound, `Υ f ≤ ψ`, the symbols of `f`'s own `unfolding` line:
/// `assumed`: the proposition symbols that are assumed where the two stand ([`with_what_they_entail`], [`unfolds`]). `through`: what "waits for" follows.
/// `crate::elab::NF_GOAL_STEPS`, whole or in part, or what a refusal quotes; past this many the walk stops with what it has.)
/// `head_form`: a term over the context of `a` and `b` computed to head form ([`HeadForm`]), or `None` if that is not to be had. It is asked
/// `module _` block cites the block's `abbrev`s by their twins. Left folded, such a call would be held, argument by argument, against whatever call with as many
/// `room` arguments: what one refusal's walk has left of [`ARGUMENTS`].
/// `t` as a head and what it is applied to, in order.
/// `t`, the call of a twin at as many arguments as its body binds or more (`crate::elab::twin`), with the twin's body put in for it: a
/// `ψ` must all be among them.
/// a call is applied to may never be looked at once it unfolds. Where both sides wait for ONE abstract definition they are
/// A call of a native operation (`natives`: [`crate::elab::seen::native_ops`]) waits for what its arguments wait for, as its value does:
/// A term computed to head form.
/// applied to may never be looked at once it unfolds, and the next refusal is asked again. Beneath a part that waits for one that
/// arguments stands on the other side.
/// as `through` says. `hold`: as for [`unfolds`].
/// At which argument of the eliminator of `s` the term that is taken apart stands: the last binder of the eliminator's type.
/// can never be a literal, a variable for one, does not end the search: `compare n (f 1)` waits for `f`. With `f` unfolded the call is
/// definition and the other for none, or for another, what is waited for counts, and the walk goes no further there: what such
/// differ for good and nothing stands between any: `f zero` against `f (suc zero)`. (Two calls that are written alike are
/// equal, and ask for nothing.) Where the two differ for good, as two constructors do, nothing is asked for.
/// file) that were not found equal, in the order met and each once. The two are walked side by side as long as their nodes are of one kind. Where one side waits for an abstract
/// form a definition stands only where it does not unfold. False too where `t` has more than [`PAIRS`] nodes.
/// form could be read back. Otherwise the walk goes on with the two head forms, a term whose head form could not be read back
/// form too. A definition of which `may_unfold` says no counts as nothing found too, since no line can name it either. It is given all the same, so
/// found: what is found is tried, and the next refusal is asked again. A native operation counts as nothing found in all this, and
/// head and all that the head is applied to, so that what [`stand_between`] says of two calls it says of all their arguments together.
/// How far [`waits_for`] follows what a stuck term is built on.
/// How many arguments of native operations are looked at for one refusal ([`waits_for`]). (A walk comes to each call of a deep nest of
/// How many pairs of nodes [`stand_between`] looks at. (The two terms are normal forms made under
/// If there is none: those that may not be unfolded, but for native operations and what stands in the type of a path's ends, so that the report can name them. Not if they are more than [`crate::elab::TRIED_AT_MOST`].
/// is asked of two calls of one definition there that are not written alike, the outermost first: what they compute to may never
/// is given only if there is nothing else to give: so where one side waits for nothing but such an operation, the two are computed to head
/// look at the arguments in which they differ. What it gave is not computed again, and nothing is computed once something has been
/// may not be unfolded it does, since that call stays as it is whatever is unfolded. Of a stuck eliminator only what it takes apart, and
/// might show what was looked for. Beneath a part that waits for such a definition the walk does not look: what its call is
/// of two terms that are not of one kind, or are calls with different heads, and stand beneath no binder and no face of `a` and `b`. Where
/// out: a level may be undetermined. So are `V` and a composite, which can compute, and, for caution, an extension type and a cubical subtype.)
/// standing as it is. Where all that has found nothing, it
/// stands only beneath a part that waits: that can name one definition too many, which costs a name on a trial line. `assumed`: as for
/// still stuck, but it may have come to read as the other side does.) At most [`crate::elab::NATIVE_ARGUMENTS`] terms are looked at, and
/// stuck head. A level metavariable does not count: it is a level parameter there.)
/// such calls. It waits for the operation itself only if nothing is found. (A term costs nothing to look at, so here an argument that
/// term is made, and nothing is evaluated. `None`: `t` is no such call, or the stack ran out. A side that comes from a lemma of a
/// that the report can say what is shut.
/// The abstract definition that the normal form `t` waits for, if it waits for one: the head of the call that `t` is built on, followed as far
/// The abstract definitions that parts of `t` wait for and that `may_unfold`, in the order met and each once. `t`: the normal form of a type in
/// The abstract definitions that stand between `a` and `b`, two normal forms (or two terms as quoted, shown or computed in part: the head of this
/// the first that is found, going through the arguments in order, under constructors and under other
/// The proposition symbols in `psi`, a conjunction of symbols; `None` if it is anything else.
/// the two values are stuck on different things, what they are stuck on counts. So does what both are stuck on where neither head
/// them, and looks beneath each anew.)
/// walked on, part by part: `f (g a)` against `f b` asks for `g`. The definition itself counts only if some of their parts
/// What [`stand_between`] finds.
/// What `t` is made of, each part with the number of binders of `t` that it stands beneath. An application is taken apart whole, into its
/// What an `unfolding` line must name for `d` to unfold where the symbols `hold` ([`with_what_they_entail`]): `d`; or, for the constant of an `unfold … in`, the first definition that it waits for.
/// what its result is applied to, is looked at. Of a `let` the value and the body are looked at, so a part that a `let` binds is looked at even if it
/// where it holds, they hold.
/// Whether `a` and `b` are built by two different constructors, are two different literals, or are built by two different type formers. (Two universes are left
/// Whether `a` is `b`, node for node, the names of binders too. False where they have more than [`PAIRS`] nodes.
/// Whether a hole or a term metavariable stands anywhere in `t`, solved or not. (A later task knows nothing of it, and would take it for a
/// Whether the abstract definition `d` unfolds where the proposition symbols `hold`: its type is `A [ψ ↦ u]`, and the symbols of
/// Whether the nodes `a` and `b` are of one kind and name one thing, their [`parts`] apart.
/// Whether the normal form `t` mentions no definition, no metavariable and no hole. Nothing in such a term waits for an `unfolding` line: in a normal
/// which a search has found nothing, or that type as the search read it back. With one of them unfolded a part would compute further, and
const ARGUMENTS: usize = 1 << 18;
const PAIRS: usize = 1 << 16;
fn a_twins_call_unfolded(globals: &Globals, t: TmId) -> Option<TmId> {
fn clash(ts: &Terms, a: TmId, b: TmId) -> bool {
fn of_one_kind(ts: &Terms, a: TmId, b: TmId) -> bool {
fn parts(ts: &Terms, t: TmId) -> Vec<(TmId, u32)> {
fn scrutinee_at(globals: &Globals, s: SortRef) -> Option<usize> {
fn symbols_of(ts: &Terms, psi: TmId) -> Option<Vec<DefId>> {
fn unfolds(globals: &Globals, d: DefId, hold: &Set<DefId>) -> bool {
fn waits_for(
pub(in crate::session) enum Through {
pub(in crate::session) fn holds_a_metavariable(ts: &Terms, t: TmId) -> bool {
pub(in crate::session) fn nothing_waits_in(ts: &Terms, t: TmId) -> bool {
pub(in crate::session) fn spine(ts: &Terms, mut t: TmId) -> (TmId, Vec<TmId>) {
pub(in crate::session) fn stand_between(
pub(in crate::session) fn stuck_in(
pub(in crate::session) fn to_the_letter(ts: &Terms, a: TmId, b: TmId) -> bool {
pub(in crate::session) fn what_a_line_names(
pub(in crate::session) fn with_what_they_entail(
pub(in crate::session) struct Between {
pub(in crate::session) struct HeadForm {
use antt_terms::globals::{DefBody, Globals};
use antt_terms::syntax::{DefId, SortRef, Terms, Tm, TmId};
use crate::hash::Set;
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
}
}
}
}
}
}
