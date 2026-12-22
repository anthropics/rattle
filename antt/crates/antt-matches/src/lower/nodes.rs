


























                    let dims: Vec<Var<S>> = dims.iter().map(|i| i.0).collect();
                    s.ext(&dims, body, Vec::new())
                // (a cube in a reach has no face: 11.5, 2)
                let dom = s.quote_type(v.bound.ty)?;
                s.pi(v.bound.var, dom, ty)
                SegEntry::Cube(dims) => {
                SegEntry::Variable(copy) => pi_all(s, &[*copy], body)?,
                }
            body = match copy {
            entries: p.reach.iter().map(Entry::in_a_segment).collect(),
            Entry::Cube(c) => c.dims.iter().rev().fold(ty, |ty, dim| s.pi_dim(dim.0, ty)),
            Entry::Variable(v) => {
            let dims: Vec<_> = cube.dims.iter().map(|i| i.0).collect();
            s.ext_lam(&dims, body)
            to.push(s.under(e.value, &rho)?);
            }
            };
        // A block of functions declared together fills them in, once every member's motive is made (11.9.6).
        // After c's fields the method's type is an extension type (14.2).
        after: &p.frame.xi,
        args.push(s.proj(x, *f));
        at_y = s.proj_nth(at_y, j);
        at_y,
        binders.extend(hypotheses.clone().filter(|h| h.0 == k).map(|h| h.1));
        binders.push(field);
        e,
        false => s.renamed(case.kept.clone(), body),
        for copy in copies.entries.iter().rev() {
        for e in &p.indices {
        head,
        indices: &p.indices,
        kappa = s.lv_join(kappa, *level);
        let (ys, scrutinee) = indices_and_scrutinee(s, split)?;
        let (ys, scrutinee) = indices_and_scrutinee(s, split)?;
        let along: Vec<V<S>> = equations.iter().map(|q| q.value).collect();
        let at_them = crate::split::motive_at(s, &head.motive, &binders)?;
        let binders = ys.iter().map(|y| y.var).chain([scrutinee.var]);
        let binders: Vec<Bound<S::T>> = ys.into_iter().chain([scrutinee]).collect();
        let body = pi_all(s, &equations, body)?;
        let body = pi_over(s, puts, &after, p.frame.goal)?;
        let Copied { rho, copies } = s.copy(&reach)?;
        let equations = carry::equations(s, &family, &from, &to)?;
        let equations: Vec<Bound<S::T>> = equations.iter().map(|e| e.q).collect();
        let from: Vec<V<S>> = ys.iter().map(|y| y.value).collect();
        let hat = carry::carried(s, &family, scrutinee.value, &from, &to, &along)?;
        let mut body = body;
        let mut puts = rho.puts().to_vec();
        let mut to = Vec::with_capacity(p.indices.len());
        let reach = Segment {
        let x = s.var(p.x.var);
        levels: p.data.levels.clone(),
        methods,
        motive,
        motive_level: kappa,
        None => body,
        Ok(lam_all(s, binders, body))
        own.after,
        own.reach,
        p.rests_on.len(),
        pi_all(s, &binders, at_them)
        ps: quote_all(s, p.data.ps.iter().map(|param| param.value))?,
        puts.push((p.x.var, hat));
        reach: &p.reach,
        return Ok(body);
        return Ok(None);
        s,
        s.let_eliminator(n.e, n.ty, &n.head, n.methods, step)
        siblings: Vec::new(),
        Some(cube) => {
        sort: p.data.sort,
        true => body,
        ty = match entry {
        ty,
        y: p.x.var,
        |e: &Entry<T>| e.binds(p.x.var) || is_one_of(&p.reach, e) || is_one_of(&p.frame.xi, e);
        }
        }
        }
        };
        };
    (named.into_iter().rev()).fold(step, |step, n| {
    (step, given): (Tm<S>, &[(Sort<S>, Tm<S>)]),
    ))
    // 9.5: κ is κ₀ joined with the level of each type that is bound; an `Id T a b` has T's level.
    /// y.
    /// ē.
    /// Δ₂'s movable entries.
    /// Σ.
    after: &[Entry<S::T>],
    after: &[Entry<S::T>],
    apply, apply_over, args_of, lam_all, lam_over, level_over, pi_all, pi_over, quote_all,
    apply_over(s, f, args, after)
    args.extend((0..equations).map(|_| s.refl()));
    args.extend(quote_all(s, indices.iter().copied())?);
    args.extend(s.motives(head));
    args.extend(s.motives(head));
    args.extend(s.steps_beside(head, given));
    args.push(s.quote(scrutinee)?);
    args.push(s.var(own.y));
    args.push(s.var(p.x.var));
    args.push(step);
    Ask, At, Bound, Copied, Derived, ElimHead, Hint, Lv, SegEntry, Segment, Sem, Sort, Tm, Typed,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at_its_arguments(s, elimination, &p.reach, p.rests_on.len(), &after)
    b: Tm<S>,
    beneath: &[Entry<S::T>],
    beneath: &[Entry<S::T>],
    body: Tm<S>,
    body: Tm<S>,
    component: Option<usize>,
    copies: &[Entry<S::T>],
    delta: &[Entry<T>],
    delta[from..].iter().all(applied_to).then_some(from)
    equations: &[EquationAt<S::T>],
    equations: usize,
    f: Tm<S>,
    fields: impl Iterator<Item = Var<S>>,
    for (k, field) in fields.enumerate() {
    for entry in brought_in.iter().rev() {
    for f in &p.fields {
    for level in &p.index_levels {
    head: &ElimHead<S::T>,
    head: &ElimHead<S::T>,
    head: &ElimHead<S::T>,
    head: &ElimHead<S::T>,
    head: &ElimHead<S::T>,
    head: &ElimHead<S::T>,
    head: ElimHead<S::T>,
    hypotheses: impl Iterator<Item = (usize, Var<S>)> + Clone,
    if brought_in.is_empty() {
    if let Some(j) = component {
    indices: &[V<S>],
    lam_all(s, binders.into_iter(), body)
    lam_all(s, front.chain([r.scrutinee.var, r.below.var]), body)
    lam_over(s, copies, body)
    leaf: &LeafAt<S::T>,
    let (e, ty, applied) = named_at_the_root(s, split, &head, &[])?;
    let (e, ty, body) = named_at_the_root(s, split, head, beneath)?;
    let after = split.bound_again();
    let after = split.bound_again();
    let applied = at_the_spine(s, split, elimination);
    let applied_to =
    let args = args_of(s, &leaf.brought_in);
    let at = s.eval(&ty)?;
    let at: Vec<V<S>> = ys.iter().map(|y| y.value).collect();
    let below = s.derived(head.sort, Derived::Below, &below_levels::<S>(head), at)?;
    let body = beneath_the_front(s, &case.copies, &case.equations, &case.after, body);
    let body = beneath_the_front(s, &r.copies, &r.equations, &r.after, rest);
    let body = crate::tree::over_the_root(s, beneath, applied);
    let body = lam_all(s, equations.iter().map(|q| q.q.var), body);
    let body = lam_all(s, p.components.iter().map(|c| c.var), body);
    let body = lam_over(s, &p.rebound, rest);
    let body = lam_over(s, after, rest);
    let body = match &case.cube {
    let body = match case.kept.is_empty() {
    let components: Vec<V<S>> = p.components.iter().map(|c| c.value).collect();
    let derived = s.derived(head.sort, Derived::RecBelow, &below_levels::<S>(head), at)?;
    let e = Bound::fresh(s, at, Hint::Eliminator);
    let elim = s.elim(head, methods, indices, x);
    let elimination = apply(s, eliminator, args);
    let eliminator = s.var(e.var);
    let f = apply_over(s, f, Vec::new(), &reach[..plain_from]);
    let family = Family::new(&p.data, &p.index_levels, &p.rests_on);
    let family = Family::new(&p.data, &p.index_levels, &p.rests_on);
    let fields = case.fields.iter().map(|z| z.var);
    let from = delta.iter().position(applied_to)?;
    let front = r.index_variables.iter().map(|y| y.var);
    let head = s.ascribe(stated, body);
    let hypotheses = case.hypotheses.iter().map(|h| (h.0, h.1.var));
    let indices = quote_all(s, p.indices.iter().map(|e| e.value))?;
    let is_one_of = |entries: &[Entry<T>], e: &Entry<T>| entries.iter().any(|x| x.key() == e.key());
    let kappa = level_over(s, &p.reach, kappa);
    let motive = s.scope(|s| {
    let mut args = args_of(s, &reach[plain_from..]);
    let mut args = head.ps.clone();
    let mut args = head.ps.clone();
    let mut args = quote_all(s, own.indices.iter().map(|e| e.value))?;
    let mut args = quote_all(s, p.indices.iter().map(|e| e.value))?;
    let mut args = Vec::with_capacity(p.fields.len());
    let mut at_y = apply(s, b, args);
    let mut binders = Vec::new();
    let mut kappa = level_over(s, &after, p.frame.goal_level);
    let mut levels = head.levels.clone();
    let mut ty = s.quote_type(goal)?;
    let own = own.unwrap_or(&the_splits);
    let p = opening.parts();
    let p = split.parts();
    let p = split.parts();
    let p = split.parts();
    let p = split.parts();
    let p = split.parts();
    let p = split.parts();
    let p = split.parts();
    let plain_from = (reach.iter().rposition(|e| e.as_cube().is_some())).map_or(0, |k| k + 1);
    let r = rec.parts();
    let recursion = rec_below(s, head, (step, &[]), at)?;
    let Some(stated) = stated else {
    let stated = s.ascribe(ty, body);
    let the_splits = OwnArguments {
    let tuple = s.tuple(p.x.ty, &components);
    let ty = apply(s, below, args);
    let ty = family.at(s, &at);
    let ty = pi_all(s, &p.components, ty)?;
    let ty = pi_over(s, vec![(p.x.var, tuple)], &p.frame.xi, p.frame.goal)?;
    let ty = s.scope(|s| {
    let x = s.var(p.x.var);
    let ys = carry::index_variables(s, &family, &[], family.rests_on.len())?;
    levels
    levels.push(head.motive_level);
    member(s, &rec.parts().at, recursion, None, None)
    methods: Vec<Tm<S>>,
    methods: Vec<Tm<S>>,
    methods: Vec<Tm<S>>,
    named.replace(Some(Named {
    named: &RefCell<Option<Named<S::T>>>,
    Ok((e.var, ty, body))
    Ok((ys, Bound::fresh(s, ty, Hint::Like(p.x.var))))
    Ok(applied)
    Ok(apply(s, derived, args))
    Ok(apply(s, head, args))
    Ok(apply_over(s, stated, args, &p.frame.xi))
    Ok(at_its_arguments(
    Ok(at_the_spine(s, split, elim))
    Ok(ElimHead {
    Ok(over_the_fields(s, fields, hypotheses, body))
    Ok(s.let_eliminator(e, ty, head, methods, body))
    Ok(Some(ty))
    own: Option<&OwnArguments<'_, S::T>>,
    pub after: &'a [Entry<T>],
    pub indices: &'a [Typed<T::V>],
    pub reach: &'a [Entry<T>],
    pub y: T::Var,
    reach: &[Entry<S::T>],
    rec: &Rec<S::T>,
    rest: Tm<S>,
    s.eval(&ty)
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    scrutinee: V<S>,
    split: &Split<S::T>,
    split: &Split<S::T>,
    split: &Split<S::T>,
    split: &Split<S::T>,
    split: &Split<S::T>,
    split: &Split<S::T>,
    split: &Split<T>,
    stated: Option<Tm<S>>,
    step: Tm<S>,
    Types, V, Var,
    }
    }
    }
    }
    }
    }
    })
    })
    }));
    })?;
    })?;
    };
    };
    };
    };
) -> Ask<(Var<S>, Tm<S>, Tm<S>)> {
) -> Ask<(Vec<Bound<S::T>>, Bound<S::T>)> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<Tm<S>> {
) -> Ask<V<S>> {
) -> Option<usize> {
) -> Tm<S> {
) -> Tm<S> {
) -> Tm<S> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! leaf (9.7). The order of binders and arguments is 9.4's table.
//! The terms of the nodes: a split and an `ind` node (5.1, 11.6), an opening (8.1), a `rec` node (11.7), a
///
///
/// 11.7's step bind first.
/// 11.7's step: `λ ȳ y' H. λ Σ° q̄ Δ₂. rest`.
/// 11.7's term: `X.rec_below {ℓ̄ κ} ps P step ē y Σ refl̄ Δ₂`. `head` is what [`motive`] gave for the node's [`Split`];
/// 11.9.6). `component` is j; none where there is no tuple. `own`: none where the arguments are the split's own.
/// 8.1's term, at a node of the tree and in the equations (8.2): a β-redex at a stated type,
/// 9.7's term: the body's. Where 3.8's rider brought a Δᵍ in (15.4) it is `the (Π Δᵍ. G) e Δᵍ`, `stated` being
/// [`split`] at a function's root (9.4): `let e : (ȳ) (x' : X ps ȳ) → P ȳ x' = elim_X {ℓ̄ κ} ps P m̄ in λ Σ x Δ₂. e ē x Σ refl̄ Δ₂`, where
/// [`split`] of y' directly beneath a `rec` node's step: `e y' H Σ° Δ₂`. The eliminator is left in `named`, and [`named_above`] binds it above the step's λs. So it is one value for all the
/// `(b ē y).j Σ refl̄ Δ₂`: a recursion, or in a block an elimination, `b`, at a function's own arguments (11.7;
/// `beneath` is Σ, x and Δ₂ as the root's telescope has them ([`bound_beneath_the_eliminator`]). So the eliminator with its
/// `f Σ refl̄ Δ₂`; in one application as far as no cube stands between.
/// `step` beneath a `let` for each eliminator that it names ([`split_in_a_step`]).
/// `step` is [`step_of`]'s, or a name for it; `at` is the node's span.
/// `the (Π c̄. Π Ξ[⟨c̄⟩/x]. G[⟨c̄⟩/x]) (λ c̄ Ξ. rest) x.f₁ … x.fₙ Ξ`.
/// `X.Below {ℓ̄ κ} ps P̄ ȳ y'`, as a value: the type at which 11.7's H is bound. P̄ is `head`'s.
/// `X.rec_below {ℓ̄ κ} ps P̄ step̄`, with X's own step, and those that are given for the other sorts of its signature.
/// `{ℓ̄ κ}`: the levels of `X.Below` and `X.rec_below` at a motive. κ is the level of P's result, and is not
/// `λ ȳ x'. Π Σ°. (q̄ : ȳ ≃ ē[ρ]) → Π Δ₂[ρ, x̂/x]. G[ρ, x̂/x]`. Nothing before x, or before the reach, is
/// `λ Δc⁺. body`: the fields in order, each hypothesis straight after its field, whose position it comes with (9.4).
/// `λ Σ° q̄ Δ₂. rest`: what 11.7's step has beneath ȳ , y' , H; in a block of functions declared together, a
/// `Π Δᵍ. G` (15.4), "the type that was left", against which a leaf's body is checked: a variable of Δᵍ by a Π,
/// a dimension by the Π at 𝕀, which is a pretype and no line. None where Δᵍ is empty: the type is G.
/// A method: the λs of 9.4's second row round the case's term: Δc, each hypothesis straight after its
/// An elimination applied to what follows its scrutinee (9.4's third row): Σ, `refl` for each q, Δ₂.
/// application states its type, as 8.1's and 12.3's do. The application is the plain one, at a dimension too.
/// bound again in them (9.3), unless an entry after x STAYS (15.2): then there is no such position.
/// bound again; `ps` and `ē` are spelled and not abstracted. If X's declaration has no index there is no
/// field; c's dimensions; Σ°; q̄; Δ₂, less what is kept (5.4). **This is the order of the case's state** (5.2).
/// for a node and passes it on as `head` to [`split`], [`rec`] and [`below_type`].
/// is applied to: the reach's first, or x. The motive and the methods name nothing from there on, since all of it is
/// joined with X's own level (9.5, 11.7).
/// levels of the recursion.
/// member's component of it (11.9.6).
/// motive and methods is one value for all the calls of the function at one list of earlier arguments.
/// split's own are stated over p̄ and over binders that 11.9.4 made anew; a member's term stands outside those, over
/// the binders of its own root.
/// The elimination, applied (9.4's third row): `elim_X {ℓ̄ κ} ps P m̄ ē x Σ refl̄ Δ₂`.
/// The motive of a split or a recursion node, with its level (5.1, 9.3 to 9.5, 11.6). The caller makes it once
/// The same `Var`s may be bound in both the Π and the λ, because `Sem::pi` and `Sem::lam` each close over the
/// variable in their own term.
/// what [`left_type`] gave: e is most often a λ, which the kernel checks and does not infer, so the head of the
/// What the root's `let` binds, its type, and the body `λ Σ x Δ₂. e ē x Σ refl̄ Δ₂`.
/// Where the split is the root's node: the position in `delta`, the root's telescope, of the first entry that the elimination
/// ē, y, Σ and Δ₂ as a member of a block names them in its own term (11.9.6). In a block with a parameter column the
/// ȳ and no q̄, and x̂ is x'. Δ₂ is less what is kept (5.4).
/// ȳ over X's index telescope, and `x' : X ps ȳ`, fresh, in the scope in which this is called: what a motive and
fn at_its_arguments<S: Sem>(
fn at_the_spine<S: Sem>(s: &mut S, split: &Split<S::T>, elimination: Tm<S>) -> Tm<S> {
fn below_levels<S: Sem>(head: &ElimHead<S::T>) -> Vec<Lv<S>> {
pub fn below_type<S: Sem>(
pub fn beneath_the_front<S: Sem>(
pub fn bound_beneath_the_eliminator<T: Types>(
pub fn indices_and_scrutinee<S: Sem>(
pub fn leaf<S: Sem>(
pub fn left_type<S: Sem>(s: &mut S, goal: V<S>, brought_in: &[Entry<S::T>]) -> Ask<Option<Tm<S>>> {
pub fn member<S: Sem>(
pub fn method<S: Sem>(s: &mut S, case: &CaseStart<S::T>, body: Tm<S>) -> Ask<Tm<S>> {
pub fn motive<S: Sem>(s: &mut S, split: &Split<S::T>) -> Ask<ElimHead<S::T>> {
pub fn named_above<S: Sem>(s: &mut S, named: Vec<Named<S::T>>, step: Tm<S>) -> Tm<S> {
pub fn named_at_the_root<S: Sem>(
pub fn opening<S: Sem>(s: &mut S, opening: &Opening<S::T>, rest: Tm<S>) -> Ask<Tm<S>> {
pub fn over_the_fields<S: Sem>(
pub fn rec<S: Sem>(
pub fn rec_below<S: Sem>(
pub fn split<S: Sem>(
pub fn split_at_the_root<S: Sem>(
pub fn split_in_a_step<S: Sem>(
pub fn step_of<S: Sem>(s: &mut S, rec: &Rec<S::T>, rest: Tm<S>) -> Tm<S> {
pub struct OwnArguments<'a, T: Types> {
use crate::deriv::{CaseStart, LeafAt, Opening, Rec, Split};
use crate::sem::{
use crate::state::{Entry, EquationAt, Named};
use std::cell::RefCell;
use super::carry::{self, Family};
use super::{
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
}
}
};
};
