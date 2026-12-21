// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The local `elim` (section 12).
//!
//! An `elim` expression is a match that stands inside a term. It has three forms of text, and each has
//! one way of being compiled. **Γ⁺** is all that is in scope where the expression stands; it is
//! taken as the state's Γ, so nothing in it is solved, split or bound again. The implementation starts
//! the match from inside a body, and answers for the outer match's binders as for Γ.
//!
//! An absurd clause, whose whole body is `elim y [ ]` on a variable of its own Δ, is no local form: it
//! is a split of the function's own tree (4.8).
//!
//! **A named hypothesis** `(r → h)` (12.4) is two things. With a written motive h is the kernel's
//! hypothesis, an entry of the case's state: [`hypotheses`] gives a leaf its value. In the other two
//! forms h is *the function that the form defines, at the field*: a call, `λ w̄. self {_ …} (r w̄)`, which
//! the elaborator lists among the case's calls ([`crate::text::Call`]). The search makes the form's
//! split an `ind` node on its account (11.3). The name is served once, at the
//! case's leaf, whether or not the body uses it: see [`names_that_are_calls`].
//!
//! No test runs a path constructor's case under a written motive (14.2).

use std::rc::Rc;

use crate::deriv::CaseStart;
use crate::faces::{self, CaseCube};
use crate::judge::{self, AllStay, Elements, Formed, Head};
use crate::rec::descent::{Written, field_of_a_pattern};
use crate::sem::{
    Ask, Asked, At, Bound, Client, Clo, ConDecl, Declared, Dom, ElimHead, Hint, LeafName, Premise,
    Rule, Sem, Sort, SortOf, Tele, TeleOf, Tm, TypeHead, Typed, Types, V,
};
use crate::state::{Entry, Label, NodeKind, NodeRecord, Nodes, Part, Role, State, Variable};

use crate::text::{
    Call, CallArg, Clause, Form, Function, Named, Pat, PatPlace, PatVar, Plicity, Unserved,
};
use crate::tree::{self, Alive};
use crate::why::{
    CallAt, EntryKind, FailedOf, Fault, HeadKind, Invariant, Made, NoArgument, Why, WhyEntry,
    as_asked,
};
use crate::{lower, rec, split, statement};

/// Which of the three forms of text a local `elim` is (12.1 to 12.3).
pub enum LocalForm<V> {
    /// `elim e as P [ … ]` (12.1): the scrutinee, and the motive with its type, which the elaborator has
    /// checked to be `(ȳ : I[ps]) → X ps ȳ → Type κ`.
    Motive {
        /// e.
        scrutinee: Typed<V>,
        /// P.
        motive: Typed<V>,
        /// At a `mutual` family, where a motive is written for each type of the signature: the OTHER types'
        /// motives, in the signature's order, each checked as P is, at the same κ. Empty where one motive is
        /// written: at the other types nothing is then computed.
        others: Vec<Typed<V>>,
    },
    /// `elim [ … ]` (12.2), checked against the expected type, if there is one.
    Lambda {
        /// G.
        expected: Option<V>,
    },
    /// `elim e [ … ]` (12.3).
    NoMotive {
        /// e.
        scrutinee: Typed<V>,
        /// G.
        expected: Option<V>,
    },
}

/// A local `elim`. The elaborator calls it where the expression stands.
///
/// `cases` has the form's cases as clauses of one explicit pattern, the case's constructor pattern.
/// Its `ty` is read at no form: the type is the form's. Its `binders` are read at
/// [`LocalForm::Lambda`] alone: the implicit binders z̄ that the form itself opens, which are usually
/// none, and then the explicit one.
pub fn local<S: Sem>(s: &mut S, form: LocalForm<V<S>>, cases: &Function<S::T>) -> Made<S, Tm<S>> {
    tree::held_to_the_grammar(s, Form::LocalElim, cases)?;
    let motive_written = matches!(form, LocalForm::Motive { .. });
    names_stand_on_the_cases_own_fields(s, cases, motive_written)?;
    match form {
        LocalForm::Motive {
            scrutinee,
            motive,
            others,
        } => with_a_motive(s, scrutinee, motive, &others, cases),
        LocalForm::Lambda { expected } => lambda(s, expected, &cases.binders, cases, None),
        LocalForm::NoMotive {
            scrutinee,
            expected,
        } => no_motive(s, scrutinee, expected, cases),
    }
}

const LOCAL: Rule = Rule::LocalElim;

/// An answer, or the refusal that its stop makes. The form has no left-hand side of its own to tell.
fn asked<S: Sem, R>(
    answer: Ask<R>,
    s: &mut S,
    at: At<S>,
    premise: Premise,
    values: &[Typed<V<S>>],
) -> Result<R, FailedOf<S>> {
    Label::empty(Form::LocalElim).asked(answer, s, Asked::new(LOCAL, premise), values, at)
}

fn refused<S: Sem>(s: &mut S, at: At<S>, why: Why<S::T>) -> FailedOf<S> {
    Label::empty(Form::LocalElim).refused(s, why, at)
}

/// The head form of a type at which the form splits, or whose binder it opens (2.2): at none, `at_none` refuses.
fn formed<S: Sem>(
    s: &mut S,
    ty: V<S>,
    at: At<S>,
    at_none: impl FnOnce(&mut S) -> FailedOf<S>,
) -> Result<Formed<S::T>, FailedOf<S>> {
    let by = Asked::new(LOCAL, Premise::TypeHead);
    judge::formed(s, &Label::empty(Form::LocalElim), ty, by, at, at_none).map(|(head, _)| head)
}

/// antt's own fault: a type is not of the form that it was declared or checked to have, the motives are not
/// one for each type of the signature, a name has no call listed for it, or its field's slot has no type.
fn broken<S: Sem>(s: &mut S, at: At<S>) -> FailedOf<S> {
    let fault = Fault::StateBroken {
        invariant: Invariant::Telescope,
        state: Vec::new(),
    };
    refused(s, at, Why::Internal(fault))
}

// ---------------------------------------------------------------------------------------------
// 12.4: where a name may stand
// ---------------------------------------------------------------------------------------------

/// The first `(r → h)` in a pattern, at any depth, left to right: h, and its span. `(r → _)` is read as r. A loop: a
/// pattern nests as deep as the text does.
fn first_name<T: Types>(p: &Pat<T>) -> Option<(PatVar, T::At)> {
    let mut to_read = vec![p];
    while let Some(p) = to_read.pop() {
        match p {
            Pat::WithHypothesis {
                hypothesis: Some(named),
                at,
                ..
            } => return Some((*named, *at)),
            Pat::WithHypothesis {
                field,
                hypothesis: None,
                ..
            } => to_read.push(field),
            Pat::Con {
                explicit, named, ..
            } => to_read.extend(explicit.iter().chain(named.iter().map(|n| &n.pat)).rev()),
            Pat::Tuple { parts, .. } => to_read.extend(parts.iter().rev()),
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. } => {}
        }
    }
    None
}

/// 12.4, as far as the text alone says it: `(r → h)` stands on a field of the case's own constructor,
/// not of a nested one. Where no motive is written h is a call of the form's own function at r, so
/// there r is a variable or a blank: a constructor's pattern or a tuple under the name is refused like a nested one.
/// **`(r → _)` is read as r,** wherever in a case it stands: a name that nobody can use binds nothing. (In a function's
/// clause the form itself is refused, with a name or with a blank: 4.1, [`tree::held_to_the_grammar`].)
fn names_stand_on_the_cases_own_fields<S: Sem>(
    s: &mut S,
    cases: &Function<S::T>,
    motive_written: bool,
) -> Result<(), FailedOf<S>> {
    let nested = |s: &mut S, (named, at): (PatVar, At<S>), pattern: At<S>| {
        refused(s, at, Why::HypothesisOnANestedPattern { named, pattern })
    };
    for pattern in cases.clauses.iter().flat_map(|c| &c.explicit) {
        let Pat::Con {
            explicit, named, ..
        } = pattern
        else {
            // The case's own pattern is no constructor's: a name in it stands on no field.
            if let Some(found) = first_name(pattern) {
                return Err(nested(s, found, pattern.at()));
            }
            continue;
        };
        for field in explicit.iter().chain(named.iter().map(|n| &n.pat)) {
            let inner = match field {
                Pat::WithHypothesis {
                    field,
                    hypothesis: Some(named),
                    at,
                } if !motive_written
                    && !matches!(**field, Pat::Variable { .. } | Pat::Blank { .. }) =>
                {
                    let why = Why::HypothesisOnANestedPattern {
                        named: *named,
                        pattern: field.at(),
                    };
                    return Err(refused(s, *at, why));
                }
                Pat::WithHypothesis { field, .. } => &**field,
                other => other,
            };
            if let Some(found) = first_name(inner) {
                return Err(nested(s, found, inner.at()));
            }
        }
    }
    Ok(())
}

/// The fields of the constructor `decl` on which a case's pattern writes a name, each with the index of the field and the name.
/// Its dimensions count as its last fields (11.1).
fn named_fields<T: Types>(
    decl: &ConDecl<T>,
    nth: usize,
    explicit: &[Pat<T>],
    named: &[Named<T>],
) -> Vec<(usize, PatVar)> {
    (0..decl.fields.len() + decl.dims)
        .filter_map(
            |k| match field_of_a_pattern(decl, nth, explicit, named, k) {
                Some(Written::Pat(Pat::WithHypothesis {
                    hypothesis: Some(h),
                    ..
                })) => Some((k, *h)),
                _ => None,
            },
        )
        .collect()
}

/// A path constructor's dimension, as a refusal tells it.
fn a_dimension<T: Types>(var: T::Var) -> WhyEntry<T> {
    WhyEntry {
        var,
        slot: None,
        ty: None,
        kind: EntryKind::Cube,
    }
}

/// What a leaf hands the elaborator for the hypotheses that its case names (9.7, 12.4).
///
/// With a written motive h is the kernel's hypothesis, at its present value: there the case's fields are
/// the columns (12.5), and the first record is the form's own. In the other two forms a name stands on
/// a field of x's constructor, which is no column: it is a call, and has no row here.
pub fn hypotheses<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    one: &Alive<S::T>,
) -> Ask<Vec<LeafName<S::T>>> {
    let Some(form) = st.nodes.first() else {
        return Ok(Vec::new());
    };
    let mut names = Vec::new();
    for &(name, slot) in &one.hypotheses {
        let column = st.label.columns.iter().position(|column| *column == slot);
        let row = column.and_then(|k| {
            let row = (form.telescope.iter()).find(|row| row.part == Part::Hypothesis(k))?;
            Some((k, row))
        });
        let Some((k, row)) = row else {
            continue;
        };
        // Its binder as it is bound now: a later step may have bound the hypothesis again.
        let is_it = |v: &&Variable<S::T>| matches!(v.role, Role::Hypothesis { node, field } if node.0 == 0 && field == k);
        let own = st.delta.iter().filter_map(Entry::as_variable).find(is_it);
        let (value, ty) = row.held.read(s, &st.label.trail)?;
        names.push(LeafName {
            name,
            value,
            ty,
            own: own.map(|v| v.bound.var),
            hypothesis: true,
            catches: None,
        });
    }
    Ok(names)
}

// ---------------------------------------------------------------------------------------------
// 12.1: a written motive
// ---------------------------------------------------------------------------------------------

/// The name or blank that a case has in a constructor's place (12.5).
fn takes_the_rest<T: Types>(case: &Clause<T>) -> Option<&Pat<T>> {
    (case.explicit.first()).filter(|p| matches!(p, Pat::Variable { .. } | Pat::Blank { .. }))
}

/// The cases of one constructor, as the clauses of a function whose columns are its fields (12.5).
fn cases_of<T: Types>(
    cases: &Function<T>,
    declared: &Declared<T>,
    position: usize,
    ty: T::V,
) -> Function<T> {
    let decl = &declared.cons[position];
    let clauses = cases
        .clauses
        .iter()
        .filter_map(|case| {
            if let Some(at) = takes_the_rest(case).map(Pat::at) {
                let fields = decl.fields.iter().filter(|f| !f.implicit);
                let dims = (0..decl.dims).map(|_| Pat::Dimension { name: None, at });
                let explicit = fields.map(|_| Pat::blank(at)).chain(dims).collect();
                return Some(Clause {
                    explicit,
                    ..case.clone()
                });
            }
            let Some(Pat::Con {
                cons,
                explicit,
                named,
                ..
            }) = case.explicit.first()
            else {
                return None;
            };
            let nth = declared.picks(position, cons)?;
            Some(Clause {
                id: case.id,
                at: case.at,
                explicit: explicit.to_vec(),
                // A clause's name has one position, among the function's binders.
                named: named
                    .iter()
                    .map(|n| Named {
                        positions: vec![n.positions.get(nth).copied().flatten()],
                        name_at: n.name_at,
                        after: n.after,
                        passed_over: n.passed_over,
                        pat: n.pat.clone(),
                    })
                    .collect(),
                body: case.body,
                calls: case.calls.clone(),
            })
        })
        .collect();
    let plicity = |implicit| {
        if implicit {
            Plicity::Implicit
        } else {
            Plicity::Explicit
        }
    };
    // A path constructor's dimensions are written last among its explicit arguments (11.1).
    let binders: Vec<Plicity> = (decl.fields.iter().map(|f| plicity(f.implicit)))
        .chain(std::iter::repeat_n(Plicity::Explicit, decl.dims))
        .collect();
    Function {
        id: cases.id,
        at: cases.at,
        ty,
        explicit: binders.iter().filter(|b| **b == Plicity::Explicit).count(),
        binders,
        clauses,
    }
}

/// 12.1's and 12.3's premise has said no: T has no head form at a data type.
fn not_data<S: Sem>(s: &mut S, scrutinee: Typed<V<S>>, at: At<S>, head: HeadKind) -> FailedOf<S> {
    let why = Why::NotData {
        x: None,
        scrutinee,
        pattern: at,
        head,
    };
    refused(s, at, why)
}

/// 12.1: `elim e as P [ c p̄ ↦ … ] ⇒ P ē e  ↝  elim_X {ℓ̄, κ} ps P m̄ ē e`.
fn with_a_motive<S: Sem>(
    s: &mut S,
    scrutinee: Typed<V<S>>,
    motive: Typed<V<S>>,
    others: &[Typed<V<S>>],
    cases: &Function<S::T>,
) -> Made<S, Tm<S>> {
    let at = cases.at;

    // T ↓ X ps ē.
    let head = formed(s, scrutinee.ty, at, |s| {
        not_data(s, scrutinee, at, HeadKind::Stuck)
    })?;
    let kind = HeadKind::from(&head);
    let Formed::Data {
        sort,
        levels,
        ps,
        indices,
    } = head
    else {
        return Err(not_data(s, scrutinee, at, kind).into());
    };
    let declared = s.declared(sort, at);
    let declared = asked(declared, s, at, Premise::Declared, &[scrutinee])?;
    // "At a `mutual` family it takes one motive, or one for each type of the signature." With one, the cases are
    // X's alone, and the implementation pads the other types (`Unit {κ}`, and its one value). With one for each,
    // there is a case for each constructor of each type. The types that compute, in the signature's order:
    let mut computing: Vec<(Sort<S>, Rc<Declared<S::T>>)> = Vec::new();
    if others.is_empty() {
        computing.push((sort, declared.clone()));
    } else {
        if others.len() + 1 != declared.signature.len() {
            return Err(broken(s, at).into());
        }
        for &member in &declared.signature {
            let its = s.declared(member, at);
            computing.push((member, asked(its, s, at, Premise::Declared, &[scrutinee])?));
        }
    }
    let all_cons = || {
        computing
            .iter()
            .flat_map(|(_, declared)| declared.cons.iter())
    };

    // Every constructor has a case. None can be left out: the scrutinee's indices state no equation, so
    // none refutes a case.
    let mut has_a_case = vec![false; all_cons().count()];
    for case in &cases.clauses {
        let Some(pattern) = case.explicit.first() else {
            continue;
        };
        if takes_the_rest(case).is_some() {
            has_a_case.fill(true);
            continue;
        }
        let (candidates, explicit, named) = match pattern {
            Pat::Con {
                cons,
                explicit,
                named,
                ..
            } => (&cons[..], &explicit[..], &named[..]),
            Pat::WithHypothesis { .. }
            | Pat::Tuple { .. }
            | Pat::Variable { .. }
            | Pat::Blank { .. }
            | Pat::Dimension { .. } => (&[][..], &[][..], &[][..]),
        };
        let (mut before, mut picked) = (0, None::<(_, _, &ConDecl<S::T>)>);
        for (_, declared) in &computing {
            if let Some((nth, position, decl)) = declared.pick(candidates) {
                // No type says which of the two is meant.
                if let Some((_, _, first)) = picked {
                    let (candidates, place) = ([first.con, decl.con], pattern.at());
                    let why = Why::ConstructorOfTwoTypes { candidates, place };
                    return Err(refused(s, place, why).into());
                }
                picked = Some((nth, before + position, decl));
            }
            before += declared.cons.len();
        }
        let Some((nth, position, decl)) = picked else {
            let why = Why::WrongConstructor {
                candidates: candidates.to_vec(),
                place: pattern.at(),
                family: sort,
                ty: scrutinee.ty,
            };
            return Err(refused(s, pattern.at(), why).into());
        };
        // 4.6: the case's constructor is the form's own split, which no split of the tree holds to its
        // declaration.
        let label = Label::empty(Form::LocalElim);
        tree::spread(s, &label, decl, nth, explicit, named, pattern.at())?;
        has_a_case[position] = true;
    }
    let left_out: Vec<_> = (all_cons().zip(&has_a_case))
        .filter(|(_, has)| !**has)
        .map(|(decl, _)| decl.con)
        .collect();
    if !left_out.is_empty() {
        let why = Why::CaseLeftOut {
            family: sort,
            left_out,
        };
        return Err(refused(s, at, why).into());
    }

    // κ: the sort of P's result, read at fresh ȳ and x', so that it is there with no constructor too.
    let values: Vec<V<S>> = ps.iter().map(|p| p.value).collect();
    let result = s.scope(|s| -> Ask<SortOf<_>> {
        let tele = Tele {
            of: TeleOf::Indices {
                sort,
                levels: levels.clone(),
                ps: values.clone(),
            },
            len: indices.len(),
        };
        let (mut at_them, mut fresh) = (motive.value, Vec::new());
        for k in 0..tele.len {
            let ty = s.tele_type(&tele, &fresh)?;
            let y = Bound::fresh(s, ty, Hint::Index(sort, k));
            at_them = s.apply(at_them, y.value)?;
            fresh.push(y.value);
        }
        let ty = s.data_type(sort, &levels, &values, &fresh);
        let x = Bound::fresh(s, ty, Hint::Nothing);
        let result = s.apply(at_them, x.value)?;
        s.sort(result)
    });
    let SortOf::Kan(motive_level) = asked(result, s, at, Premise::GoalSort, &[motive])? else {
        let why = Why::GoalIsAPretype {
            goal: motive.ty,
            node: Asked::new(LOCAL, Premise::GoalSort),
        };
        return Err(refused(s, at, why).into());
    };

    let mut quoted = Vec::new();
    for p in &values {
        let p = s.quote(*p);
        quoted.push(asked(p, s, at, Premise::Emission, &[])?);
    }
    let written = s.quote(motive.value);
    let written = asked(written, s, at, Premise::Emission, &[motive])?;
    let mut siblings = Vec::new();
    let other_sorts = declared.signature.iter().filter(|member| **member != sort);
    for (member, other) in other_sorts.zip(others) {
        let term = s.quote(other.value);
        siblings.push((*member, asked(term, s, at, Premise::Emission, &[*other])?));
    }
    let head = ElimHead {
        sort,
        levels,
        motive_level,
        ps: quoted,
        motive: written,
        siblings,
    };

    // The methods, in the signature's declared order, each with the earlier ones in hand (9.4).
    let mut methods = Vec::new();
    let in_each: Vec<Alive<S::T>> = (cases.clauses.iter())
        .filter(|case| takes_the_rest(case).is_some())
        .map(|case| Alive::new(case.id))
        .collect();
    for (member, declared) in &computing {
        for position in 0..declared.cons.len() {
            let (of, so_far) = (
                (*member, &**declared, position),
                (&values[..], &methods[..]),
            );
            let method = s.scope(|s| method(s, (cases, &in_each), of, &head, so_far))?;
            methods.push(method);
        }
    }
    tree::every_clause_has_its_leaf(s, Form::LocalElim, cases, &in_each)?;
    let mut at_indices = Vec::new();
    for e in &indices {
        let e = s.quote(e.value);
        at_indices.push(asked(e, s, at, Premise::Emission, &[])?);
    }
    let e = s.quote(scrutinee.value);
    let e = asked(e, s, at, Premise::Emission, &[scrutinee])?;
    Ok(s.elim(&head, methods, at_indices, e))
}

/// The case of c under a written motive (12.1):
/// `Γ⁺ ; Δc with each hypothesis after its field ⊢ tree_c : P ū (c Δc)`. The method's type is read, one Π
/// at a time, and not built (14.2): so the hypotheses are the kernel's, and the goal is what is left.
/// `in_each`: the cases that write no constructor, which are alive in every method.
fn method<S: Sem>(
    s: &mut S,
    (cases, in_each): (&Function<S::T>, &[Alive<S::T>]),
    (member, declared, position): (Sort<S>, &Declared<S::T>, usize),
    head: &ElimHead<S::T>,
    (ps, earlier): (&[V<S>], &[Tm<S>]),
) -> Made<S, Tm<S>> {
    let (at, decl) = (cases.at, &declared.cons[position]);
    s.turns_to_the_cases_of(decl.con);
    let ty = s.method_type(decl.con, head, earlier);
    let method_type = asked(ty, s, at, Premise::Carrying, &[])?;
    let mut rest = method_type;
    let mut st = State::empty(Form::LocalElim, rest);
    let record = NodeRecord {
        kind: NodeKind::Split,
        at,
        telescope: Vec::new(),
        columns: Vec::new(),
    };
    let node = st.record_node(record);
    let mut next = |s: &mut S, hint| -> Made<S, (Bound<S::T>, SortOf<_>)> {
        let about = [Typed::a_type(rest)];
        let Formed::Pi {
            dom: Dom::Term(dom),
            cod,
        } = formed(s, rest, at, |s| broken(s, at))?
        else {
            return Err(broken(s, at).into());
        };
        let sort = s.sort(dom);
        let sort = asked(sort, s, at, Premise::EntrySort, &about)?;
        let bound = Bound::fresh(s, dom, hint);
        let codomain = s.inst(cod, bound.value);
        rest = asked(codomain, s, at, Premise::Carrying, &about)?;
        Ok((bound, sort))
    };
    let (mut fields, mut hypotheses) = (Vec::new(), Vec::new());
    for (k, field) in decl.fields.iter().enumerate() {
        let (bound, sort) = next(s, Hint::Field(decl.con, k))?;
        let entry = Entry::Variable(Variable {
            bound,
            sort,
            role: Role::Argument,
            place: Some(PatPlace::column(k)),
        });
        let rows = split::present(&st.label, &entry, Part::Field(k));
        st.node_mut(node).telescope.extend(rows);
        st.delta.push(entry);
        let slot =
            (st.label).add_whole(bound.value, Some(bound.ty), Some(bound.var), field.implicit);
        st.label.columns.push(slot);
        fields.push(bound);
        if field.recursive.is_some() {
            let (bound, sort) = next(s, Hint::Hypothesis(bound.var))?;
            let entry = Entry::Variable(Variable {
                bound,
                sort,
                role: Role::Hypothesis { node, field: k },
                place: None,
            });
            let rows = split::present(&st.label, &entry, Part::Hypothesis(k));
            st.node_mut(node).telescope.extend(rows);
            st.delta.push(entry);
            hypotheses.push((k, bound));
        }
    }
    // [c's cube] (14.2): what is left of the method's type is an extension type, whose faces are read and
    // not built. Nothing is bound after the cube, so its values stand applied as they are. A path
    // constructor's dimensions count as its last fields (11.1): here, as the last columns.
    let mut cube = None;
    if decl.dims > 0 {
        let hints = vec![Hint::Nothing; decl.dims];
        let CaseCube {
            cube: mut read,
            family,
        } = faces::case_cube(s, &st, decl, rest, &hints, LOCAL, at)?;
        for (j, dim) in read.dims.iter().enumerate() {
            read.places[j] = Some(PatPlace::column(decl.fields.len() + j));
            let slot = st.label.add_whole(dim.1, None, Some(dim.0), false);
            st.label.columns.push(slot);
        }
        st.delta.push(Entry::Cube(read.clone()));
        rest = family;
        cube = Some(read);
    }
    st.goal = rest;

    // 12.4: a name stands on a recursive field, of a sort that has a written motive. With ONE motive at a `mutual` family
    // nothing is computed at the other sorts: the kernel's hypothesis there is at `Unit`, which no writer can mean.
    let f = cases_of(cases, declared, position, rest);
    for clause in &f.clauses {
        for (k, named) in named_fields(decl, 0, &clause.explicit, &clause.named) {
            let field = || match (fields.get(k), &cube) {
                (None, Some(cube)) => a_dimension(cube.dims[k - fields.len()].0),
                _ => {
                    let entry = st.position(fields[k].var).map(|i| st.tell(&st.delta[i]));
                    entry.expect("the case's fields are live at its start")
                }
            };
            let why = match decl.fields.get(k).and_then(|field| field.recursive) {
                None => Why::HypothesisOfNoRecursiveField {
                    named,
                    field: field(),
                },
                Some(recursive)
                    if head.siblings.is_empty()
                        && declared.signature.get(recursive.member) != Some(&head.sort) =>
                {
                    Why::HypothesisWhereNoMotiveIsWritten {
                        named,
                        field: field(),
                    }
                }
                Some(_) => continue,
            };
            return Err(st.refused(s, why, clause.at).into());
        }
    }

    // 12.5: the tree is section 4's. A flat case is a leaf at once, and the term is the kernel's method.
    let mut alive = tree::at_the_root(&st, &f);
    let orders = tree::Orders::default();
    for a in &mut alive {
        let whole = in_each.iter().find(|whole| whole.clause == a.clause);
        (a.under_a_motive, a.case_of) = (Some(orders.clone()), Some((decl.con, whole.is_none())));
        let Some(whole) = whole else {
            continue;
        };
        // Its name stands for `c Δc`, at a slot that is no column.
        let values: Vec<V<S>> = fields.iter().map(|z| z.value).collect();
        let tele = s.con_tele(decl.con, &head.levels, ps);
        let tele = asked(tele, s, at, Premise::Carrying, &[])?;
        let targets = asked(s.con_target(&tele, &values), s, at, Premise::Carrying, &[])?;
        let dims = cube.iter().flat_map(|cube| cube.dims.iter().map(|i| i.1));
        let with_dims: Vec<V<S>> = values.iter().copied().chain(dims).collect();
        let value = s.con(decl.con, &head.levels, ps, &with_dims);
        let targets: Vec<V<S>> = targets.iter().map(|u| u.value).collect();
        let ty = s.data_type(member, &head.levels, ps, &targets);
        let slot = st.label.add_whole(value, Some(ty), None, false);
        a.counts_with(whole);
        a.is_copied_at(slot);
        if let Some(Pat::Variable { name, .. }) = takes_the_rest(tree::clause(cases, a.clause)) {
            a.names.push((*name, slot));
        }
    }
    let root: Vec<Alive<S::T>> = alive.iter().filter(|a| !a.is_a_copy()).cloned().collect();
    let began = cube.as_ref().map(|cube| (st.copied(s), cube));
    let body = tree::node(s, &f, st, alive, Unserved::default())?;
    tree::every_clause_has_its_leaf(s, Form::LocalElim, &f, &root)?;
    // 14.5: the case has at each face the value that the method's type demands there.
    let body = match began {
        Some((began, cube)) => faces::check(s, &began, cube, body, at)?,
        None => body,
    };
    let start = CaseStart {
        kept: Vec::new(),
        con: decl.con,
        fields,
        hypotheses,
        cube,
        copies: Vec::new(),
