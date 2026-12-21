












































































                    return Ok(true);
                declared,
                declared,
                earlier.push(s.fresh(ty, Hint::Component(*f)).1);
                fields,
                fields,
                if is_firm(s, ty, &head)? {
                indices,
                indices,
                is_firm(s, cod, &head)
                let (_, x) = s.fresh(*dom, Hint::Binder(*cod));
                let cod = s.inst(*cod, x)?;
                let head = type_head_or_none(s, cod)?.0;
                let head = type_head_or_none(s, ty)?.0;
                let ty = s.tele_type(tele, &earlier)?;
                levels,
                levels,
                ps,
                ps,
                return Ok(false);
                return Ok(Some((TypeOrValue::Type, differs, copies)));
                return Ok(Some((TypeOrValue::Value, differs, copies)));
                SegEntry::Cube(dims) => dims.first().map(|d| d.0),
                SegEntry::Variable(b) => Some(b.var),
                sort,
                sort,
                tele,
                tele,
                }
            a: found,
            asked_of,
            asked_of,
            at: Some(goal),
            b: demanded,
            before,
            before: w,
            by,
            by,
            cod,
            copies,
            copies,
            differs,
            differs,
            dom: Dom::Term(dom),
            entries: from.entries[k..].to_vec(),
            Err(no) => return Ok(Err((entry, no))),
            for f in fields {
            from,
            from: from.clone(),
            if let Err(differs) = converts(s, t.value, copy, t.ty)? {
            if let Err(differs) = types_convert(s, ty, copy)? {
            if s.sort(*dom)?.is_pretype() {
            last,
            last,
            let copy = s.under(t.value, &rho)?;
            let copy = s.under_type(ty, &rho)?;
            let mut earlier = Vec::new();
            None => Hanging::Other,
            Ok(false)
            Ok(false)
            Ok(yes) => yeses.push(yes),
            return Ok(Err(Fault::WitnessDiffers(differs)));
            return Ok(match &from.entries[k - 1] {
            s.scope(|s| {
            Some(neutral) => Hanging::Neutral(neutral),
            subject,
            Subject::Type(ty) => types_convert(s, witness, ty)?,
            Subject::Value(t) => converts(s, witness, t.value, t.ty)?,
            told,
            told,
            TypeHead::Data {
            TypeHead::Ext { dims } => Formed::Ext { dims },
            TypeHead::Former => Formed::Former,
            TypeHead::Pi { dom, cod } => Formed::Pi { dom, cod },
            TypeHead::Record {
            TypeHead::Stuck => return None,
            TypeHead::Subtype => Formed::Subtype,
            TypeHead::Universe => Formed::Universe,
            w,
            w,
            yeses: Vec::new(),
            }
            }
            }
            }
            } => Formed::Data {
            } => Formed::Record {
            })
            });
            },
            },
        "a value stands for its own witness in a statement alone (13.4, 8)"
        &self.from
        &self.from
        &self.of
        &self.yeses
        (self.a, self.b, self.at)
        (self.a, self.b, self.at)
        (self.a, self.b, self.at)
        (self.x, self.w)
        .expect("the variable in hand is live (3.4)");
        .position(in_hand)
        /// c.
        /// How many dimensions it binds.
        /// Its fields, in order.
        /// The codomain.
        /// The indices ē, each with its type.
        /// The parameters, each with its type.
        /// The path, outermost projection last.
        /// The variable.
        /// Their types, as a telescope.
        /// What it binds.
        /// Which declared record, with its parameters; none at a record type with no declaration.
        /// X.
        /// ā, each with its type.
        /// ℓ̄.
        _ => Elements::NotAsked(NotAsked { ty }),
        _ => None,
        _ => None,
        _ => return Ok(None),
        AllStay {
        asked_of,
        before: in_hand,
        before: st.delta[0].key(),
        before: w,
        before: x,
        by,
        cod: T::Clo,
        con: T::Con,
        copies,
        declared: Option<(T::Record, Vec<Typed<T::V>>)>,
        differs,
        dims: usize,
        dom: Dom<T>,
        Elements::MoreThanOne(more) => Ok(Err(more)),
        Elements::NotAsked(of) => one_element(s, of),
        Err(Differs { a, b, at })
        Err(Differs { a, b, at: None })
        Err(Differs { a, b, at: None })
        Err(MoreThanOne { ty })
        fields: Vec<T::Field>,
        fields: Vec<Typed<T::V>>,
        Firm { ty: self.ty }
        from: from.clone(),
        from: from.clone(),
        from: st.segment(&keys),
        from: st.segment(&rest),
        if !ty_is_free {
        if compare_with_the_copy(s, subject, &rest)?.is_none() {
        if let Err(differs) = w2 {
        if let Some(t) = value {
        indices: Vec<Typed<T::V>>,
        last,
        last_that_matters(s, subject, from)?
        let Copied { rho, copies } = s.copy(from)?;
        let NotBefore {
        let rest = Segment {
        let tell = |x: T::Var| st.position(x).map(|i| st.tell(&st.delta[i]));
        let w2 = match of.subject {
        levels: Vec<T::Lv>,
        match ask(s, Subject::Type(entry.ty), in_hand, by, from)? {
        None
        None => Err(at_none(s)),
        NotBeforeParts {
        of: T::Var,
        Ok(Converts { a, b, at })
        Ok(Converts { a, b, at: None })
        Ok(Converts { a, b, at: None })
        Ok(None)
        Ok(OneElement { ty })
        path: Vec<T::Field>,
        ps: Vec<Typed<T::V>>,
        return Ok(None);
        return Ok(Ok(LivesBefore {
        s.debug_check(subject, &Segment::empty())?;
        self
        self.before
        self.before
        self.subject
        self.t
        self.told = tell(self.w).map(|w| (w, self.last.and_then(tell)));
        self.ty
        self.ty
        self.ty
        self.witness
        Some(formed) => Ok((formed, elements)),
        Some(match head {
        sort: T::Sort,
        st.nothing_leaves(),
        subject,
        Subject::Type(ty) => ty,
        Subject::Value(t) => t.value,
        Subject::Value(t) if !s.surely_free_of(t.value, from, Key(())) => Some(t),
        tele: Tele<T>,
        told: None,
        TypeHead::Data { .. } => false,
        TypeHead::Data { .. } | TypeHead::Universe => Elements::MoreThanOne(MoreThanOne { ty }),
        TypeHead::Data { .. } | TypeHead::Universe => Ok(true),
        TypeHead::Pi {
        TypeHead::Pi { .. } | TypeHead::Ext { .. } | TypeHead::Subtype | TypeHead::Former => {
        TypeHead::Record { fields, tele, .. } => s.scope(|s| {
        TypeHead::Stuck => s.type_is_inert_plainly(ty, Key(())),
        TypeHead::Stuck if s.type_is_inert_plainly(ty, Key(()))? => false,
        TypeHead::Universe => true,
        ValueHead::Component { of, path } => Head::Component { of, path },
        ValueHead::Con { con, fields } => Head::Con { con, fields },
        ValueHead::Con { fields, .. } => Hanging::Con(fields),
        ValueHead::Other => match s.neutral_plainly(v, Key(()))? {
        ValueHead::PathCon { .. } => Hanging::Other,
        ValueHead::PathCon { .. } | ValueHead::Other => Head::Other,
        ValueHead::Variable(x) => Head::Variable(x),
        ValueHead::Variable(x) | ValueHead::Component { of: x, .. } => Hanging::Is(x),
        ValueHead::Variable(x) | ValueHead::Component { of: x, .. } => Some(x),
        w,
        Waited::Differs => Ok(Some(Differs {
        Waited::Owed => Ok(None),
        Waited::Stands => Err(stop),
        yeses,
        yeses: Vec::new(),
        yeses: Vec::new(),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self;
        } => {
        })
        })),
        }));
        }),
        },
        };
        };
    );
    // (18.2); the question to `seeking` is what brings that run about (19.4).
    // 6.4: each premise may be answered yes at once, of its own value.
    // It goes as deep as a type does.
    // The refusal is certain. What follows is for its words, and is sought in the second run alone
    /// `A ≡ A[ρ_w]`.
    /// `data X {ℓ̄} ps ē`.
    /// `Entry`, with a kind, which the implementation cannot tell from a binder). To be called where
    /// `ne x s̄` (2.3b).
    /// `None` at *none*.
    /// `t ≡ t[ρ_w] : A`.
    /// `Type ℓ`.
    /// A cubical subtype.
    /// A data type, which has no η, or a universe, which holds two types: more than one (2.6; 7.1: "never
    /// A path or extension type.
    /// A point constructor applied to fields.
    /// A point constructor applied: its fields ā, each with its type.
    /// A record type.
    /// A Π.
    /// a' (7.9, 17.1).
    /// Any other former.
    /// Any other head form, or none: [`one_element`] may be asked.
    /// Anything else: a head of Γ, an extension application, an unstable head, a composition, a path constructor applied.
    /// Anything else: a variable of Γ, a stuck call, **a path constructor applied** (2.3: `pathcon` "is asked
    /// at a data type or a universe").
    /// by 11.8 alone").
    /// call the field `first`.) A cube is named by its first dimension.
    /// Each of 2.3d's three forms is a yes of 2.3a's table.
    /// For `owned` (18.2).
    /// For a test that has binders and no state: they are a whole telescope.
    /// none if they were compared as types. For `owned` (18.2).
    /// of each (17.3).
    /// only: the subject lives before whatever follows it, and not before it. (Section 6 and 18.3
    /// that the refusal is made, so its own context lacks them: `owned` binds them anew to read it.
    /// The fresh copies over which the second of the two values stands. They have ended by the time
    /// The LAST entry that matters, which [`lives_before`] found in the second run, for the words
    /// the no is mapped to a refusal, at the state at which it was asked.
    /// the no was mapped to a refusal.
    /// The no with w, and the entry that was sought, told as entries of the state (18.3 has them as
    /// The rule that asked.
    /// The same, for whoever asks whether the no lasts (11.2a).
    /// The two values, and the type at which they convert; none if they convert as types.
    /// The two values, the text's side first (19.3), and the type at which they were compared;
    /// The type that has one element.
    /// The type.
    /// The type.
    /// The value and its copy, with their type.
    /// The variable in hand.
    /// The variable that it lives before.
    /// The yes for each variable that stays, in Δ's order: the witness's third client takes a clone
    /// The yes that it is the witness of.
    /// v IS a projection path on a live variable of Δ.
    /// v IS that live variable of Δ, or a projection path on it.
    /// v IS that live variable of Δ.
    /// w and `last` as entries of the state, with their kinds, if [`NotBefore::told`] was called where
    /// w.
    /// What is shut, at its type.
    /// What the copy takes.
    /// What the copy took: section 17's C.
    /// What was asked about.
    /// Whether the type or the value was asked.
    /// x, a type or a value at its type, and w.
    a: T::V,
    a: T::V,
    a: V<S>,
    a: V<S>,
    a: V<S>,
    AllStay {
    AllStay {
    ask(s, Subject::Type(ty), w, by, &under.from)
    ask(s, Subject::Value(t), w, by, &under.from)
    Ask, Asked, At, Bound, Client, Cof, Copied, Dom, ExtAt, Hint, Neutral, SegEntry, Segment, Sem,
    asked_of: TypeOrValue,
    assert!(
    at: &Firm<S::T>,
    at: &Firm<S::T>,
    at: &MoreThanOne<S::T>,
    at: &MoreThanOne<S::T>,
    at: At<S>,
    at: At<S>,
    at: Option<T::V>,
    at: Option<T::V>,
    at_none: impl FnOnce(&mut S) -> FailedOf<S>,
    at_none: impl FnOnce(&mut S) -> FailedOf<S>,
    b: T::V,
    b: T::V,
    b: V<S>,
    b: V<S>,
    b: V<S>,
    before,
    before,
    before: T::Var,
    before: T::Var,
    by: Asked,
    by: Asked,
    by: Asked,
    by: Asked,
    by: Asked,
    by: Asked,
    client: Client,
    Component {
    Con {
    Con(Vec<Typed<T::V>>),
    copies: Segment<T>,
    Data {
    demanded: V<S>,
    differs: Differs<T>,
    Ext {
    face: Cof<S>,
    fn firm(&self) -> Firm<T> {
    for entry in st.variables_that_stay_after(position) {
    for k in 1..=from.entries.len() {
    Former,
    found
    found: V<S>,
    from
    from
    from: &Segment<S::T>,
    from: &Segment<S::T>,
    from: &Segment<S::T>,
    from: &Segment<S::T>,
    from: &Segment<S::T>,
    from: &Segment<S::T>,
    from: Segment<T>,
    from: Segment<T>,
    goal: V<S>,
    handed_over(s, subject)?;
    handed_over(s, Subject::Type(a))?;
    handed_over(s, Subject::Type(b))?;
    handed_over(s, Subject::Type(ty))?;
    handed_over(s, Subject::Type(ty))?;
    handed_over(s, Subject::Type(ty))?;
    handed_over(s, Subject::Value(Typed { value: a, ty }))?;
    handed_over(s, Subject::Value(Typed { value: b, ty }))?;
    handed_over(s, Subject::Value(v))?;
    handed_over(s, Subject::Value(v))?;
    handed_over(s, Subject::Value(v))?;
    handed_over(s, Subject::Value(v))?;
    hints: &[Hint<S::T>],
    holds(s, Subject::Value(t), w, &under.from)
    if cfg!(debug_assertions) && s.checks_what_computes() {
    if cfg!(debug_assertions) {
    if ty_is_free && value.is_none() {
    in_hand: Var<S>,
    Is(T::Var),
    label.asked(answer, s, by, &[Typed { value: ty, ty }], at)?
    label: &Label<S::T>,
    last: Option<T::Var>,
    let (head, elements) = type_head_or_none(s, ty)?;
    let answer = compare_with_the_copy(s, subject, from)?;
    let answer = formed_unsettled(s, ty, at_none);
    let at = s.ext_at_plainly(ty, &values, Key(()))?;
    let at = Some(ty);
    let dims = s.fresh_dims(hints);
    let elements = match head {
    let found = s.scope(|s| {
    let head = s.type_head_plainly(ty, Key(()))?;
    let head = type_head_or_none(s, ty)?.0;
    let keys = st.delta.iter().map(Entry::key);
    let keys: Vec<T::Var> = st.delta[position..].iter().map(Entry::key).collect();
    let last = if s.seeking() {
    let mut yeses = Vec::new();
    let position = st
    let position = st.position(x).expect("the variable is live (3.4)");
    let rest: Vec<T::Var> = keys.filter(|x| !columns.contains(x)).collect();
    let Some((asked_of, differs, copies)) = answer else {
    let ty = of.ty;
    let ty = subject.ty();
    let ty_is_free = s.surely_free_of(ty, from, Key(()));
    let universe = match type_head_or_none(s, ty)?.0 {
    let v = Typed { value, ty: at.ty };
    let v = Typed { value, ty: at.ty };
    let v = Typed { value, ty: at.ty };
    let v = Typed { value, ty: at.ty };
    let value = match subject {
    let values: Vec<V<S>> = dims.iter().map(|dim| dim.1).collect();
    let witness = match of.subject {
    let witness = s.witness_plainly(of.subject, of.before, &of.from, client)?;
    let yes = compare_with_the_copy(s, subject, from)?.is_none();
    match head {
    match s.a_face_check_waits(face, found, demanded, goal, at) {
    match type_head_or_none(s, ty)?.1 {
    MoreThanOne(MoreThanOne<T>),
    Neutral(Neutral<T>),
    NotAsked(NotAsked<T>),
    of: LivesBefore<S::T>,
    of: LivesBefore<T>,
    of: NotAsked<S::T>,
    Ok(())
    Ok((dims, at))
    Ok((head, elements))
    Ok(compare_with_the_copy(s, Subject::Value(t), from)?.is_none())
    Ok(Err(NotBefore {
    Ok(if s.converts_plainly(a, b, ty)? {
    Ok(if s.dims_equal(a, b)? {
    Ok(if s.one_element_plainly(ty)? {
    Ok(if s.types_convert_plainly(a, b)? {
    Ok(is_firm(s, ty, &head)?.then_some((Firm { ty }, head)))
    Ok(match Formed::of(head) {
    Ok(match s.value_head_plainly(v, Key(()))? {
    Ok(match s.value_head_plainly(v, Key(()))? {
    Ok(match value_head_for_a_call(s, value, at)? {
    Ok(None)
    Ok(Ok(AllStay {
    Ok(Ok(Witnessed { of, witness }))
    Ok(Some(NoEta { ty, universe }))
    Ok(yes.then(|| LivesBefore {
    Other,
    Other,
    Pi {
    pub asked_of: TypeOrValue,
    pub by: Asked,
    pub copies: Segment<T>,
    pub differs: Differs<T>,
    pub fn before(&self) -> T::Var {
    pub fn before(&self) -> T::Var {
    pub fn from(&self) -> &Segment<T> {
    pub fn from(&self) -> &Segment<T> {
    pub fn into_parts(self) -> (T::V, T::V, Option<T::V>) {
    pub fn into_parts(self) -> NotBeforeParts<T> {
    pub fn of(&self) -> &LivesBefore<T> {
    pub fn of(&self) -> Typed<T::V> {
    pub fn of(head: TypeHead<T>) -> Option<Formed<T>> {
    pub fn parts(&self) -> (Subject<T::V>, T::Var) {
    pub fn parts(&self) -> (T::V, T::V, Option<T::V>) {
    pub fn parts(&self) -> (T::V, T::V, Option<T::V>) {
    pub fn subject(&self) -> Subject<T::V> {
    pub fn told(mut self, st: &State<T>) -> NotBefore<T> {
    pub fn ty(&self) -> T::V {
    pub fn ty(&self) -> T::V {
    pub fn ty(&self) -> T::V {
    pub fn witness(&self) -> T::V {
    pub fn yeses(&self) -> &[LivesBefore<T>] {
    pub last: Option<T::Var>,
    pub told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
    pub w: T::Var,
    pub(crate) fn of_all(before: T::Var, from: Segment<T>) -> AllStay<T> {
    Record {
    s.compares_with_a_copy(false);
    s.compares_with_a_copy(true);
    s.lives_before_answered(subject, w, from, answer.is_none())?;
    s.lives_before_answered(subject, w, from, yes)?;
    s.neutral_plainly(v, Key(()))
    s.probe_stack();
    s.value_head_plainly(v, Key(()))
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
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    st: &State<S::T>,
    stop: Stop,
    subject,
    Subject, Tele, TypeHead, Typed, Types, V, ValueHead, Var, Waited,
    subject: Subject<T::V>,
    subject: Subject<V<S>>,
    subject: Subject<V<S>>,
    subject: Subject<V<S>>,
    subject: Subject<V<S>>,
    Subtype,
    t: Typed<T::V>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    t: Typed<V<S>>,
    told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
    ty: T::V,
    ty: T::V,
    ty: T::V,
    ty: T::V,
    ty: T::V,
    ty: V<S>,
    ty: V<S>,
    ty: V<S>,
    ty: V<S>,
    ty: V<S>,
    Type,
    under: &AllStay<S::T>,
    under: &AllStay<S::T>,
    under: &AllStay<S::T>,
    Universe,
    universe: bool,
    Value,
    value: V<S>,
    value: V<S>,
    value: V<S>,
    value: V<S>,
    Variable(T::Var),
    w: T::Var,
    w: T::Var,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    witness: T::V,
    Witnessed { of, witness }
    x: Subject<T::V>,
    yeses,
    yeses: Vec<LivesBefore<T>>,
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
    }
    }
    }
    }
    }
    }
    }
    }
    } else {
    } else {
    } else {
    } else {
    } else {
    })
    })
    })
    })
    })
    })
    })
    })
    }))
    }))
    }))
    });
    },
    },
    },
    },
    },
    },
    };
    };
    };
    };
    };
    };
#[cfg(test)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
) -> Ask<(Vec<(Var<S>, V<S>)>, ExtAt<S::T>)> {
) -> Ask<bool> {
) -> Ask<Hanging<S::T>> {
) -> Ask<Option<(TypeOrValue, Differs<S::T>, Segment<S::T>)>> {
) -> Ask<Option<Differs<S::T>>> {
) -> Ask<Option<LivesBefore<S::T>>> {
) -> Ask<Option<LivesBefore<S::T>>> {
) -> Ask<Option<Neutral<S::T>>> {
) -> Ask<Option<Var<S>>> {
) -> Ask<Option<Var<S>>> {
) -> Ask<Result<(Formed<S::T>, Elements<S::T>), FailedOf<S>>> {
) -> Ask<Result<AllStay<S::T>, (Bound<S::T>, NotBefore<S::T>)>> {
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
) -> Ask<Result<LivesBefore<S::T>, NotBefore<S::T>>> {
) -> Ask<Result<OneElement<S::T>, MoreThanOne<S::T>>> {
) -> Ask<Result<Witnessed<S::T>, Fault<S::T>>> {
) -> Ask<ValueHead<S::T>> {
) -> Result<(Formed<S::T>, Elements<S::T>), FailedOf<S>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! [`depend`] is a child of this module, so that 6.3's "lives before w but for Σ°" can make a
//! [`LivesBefore`], and so is [`map`], which carries a refusal's [`Differs`] and [`NotBefore`] to other
//! A judgment's yes is a token that holds what was asked. A token's fields are private to this
//! A yes is a value (19.3); "lives before" (section 6).
//! code can call a plain operation, and gets nothing by it that a step's constructor takes.
//! constructor, which takes the tokens of its premises and takes its data out of them. So a step
//! every refusal that comes of a failed conversion takes one (18.2).
//! It is evidence in the small: no proof term, and the kernel never sees it. Nor does a token know
//! its state: one made at one state can be spent at a later one (19.9, 6).
//! module, so only a yes can make one; a step of a derivation ([`crate::deriv`]) has one
//! operations answer plainly (`converts_plainly` and its like); this module wraps them. Deciding
//! The implementation lies in another crate and cannot fill a private field, so the trait's own
//! those asked about. A conversion's no is a value too: [`Differs`] holds what was compared, and
//! types. No other module can make a token.
//! whose premise was not asked does not compile, and a step cannot be made at other values than
///
///
///
///
///
///
/// "A type A lives before w" (6.2): `A ≡ A[ρ_w]`.
/// "Lives before" said yes (6.2, or 6.3's "but for Σ°"): of this subject, relative to this
/// "lives before", and, since they go through the conversions, its copy under each ρ and a witness that was found. A breach is a stop with an internal fault
/// "Lives before", asked by a GUARD: in 7.4's search and in 11.5's reading of an index a no refuses
/// ("above one element") is met there by construction.
/// (2.6), or it is a data type or a universe. What [`value_head`] wants.
/// (`IllTypedToAJudgment`). [`State::check`] does the like for a state after each step; this sees what
/// (It asks head forms in order to know how many elements a type keeps, and neither splits, opens nor recurses at the
/// **2.2's rule:** the head form of a type that is asked in order to split, open or recurse there. A stop is
/// **2.3a: whether a type is firm,** asked by head forms alone; with the yes comes the type's head form. Every yes is kept
/// **2.3d: whether a type has no η at any instance.** The yes is kept by conversion and by σ, as [`firm`]'s is; the no only
/// **It is what "lives before" is asked under** ([`lives_before`], [`type_lives_before`], [`holds_before`]): the
/// **THE NAMED EXCEPTION to 2.2's rule:** the head form of a type, *none* among the answers. It is for the
/// 15.2's one premise: the type of every variable that stays after the variable in hand lives before
/// 15.2's premise said yes of EVERY variable that stays after the variable in hand, under the copy of this
/// 16.6 (b): `found ≡ demanded : goal`, the conversion of a face check (14.5), has stopped, and this is
/// 19.9, 2: **in a debug build every value that is handed to a judgment of this module is type-checked
/// 2.3, with its last line held by construction: "`var` and `comp` are asked only at a type with more than one
/// 2.3b's `ne x s̄`, asked of a value of which [`value_head`] has just said [`Head::Other`], at a type with more than one
/// 2.3c's third row alone: the live variable of Δ that v IS, or is a projection path on; none if it is neither. It is
/// 6.2's two premises, of a node's record, where no state is at hand: `from` is what the node binds again. For 11.8's choice among refusals alone.
/// 6.2's two premises, the type's first; if it says no, the second is not well typed and is not
/// [`depend::hangs_past`].
/// [`firm`]'s table, at a type whose head form is `head`.
/// [`formed`], for whoever may not settle a stop (11.8's last paragraph: a call that waits is served again at the
/// [`holds_before`], of a type too, and of a segment as it comes: for this module and [`depend`] alone.
/// [`NotAsked`]:** so it cannot be asked at a data type or a universe (7.1, on which 7.11 leans), nor of a
/// [`NotBefore`] and does not ask [`Sem::seeking`], which is for a refusal's sake alone (19.4).
/// [`Sem::ext_at_plainly`] want, and only this module can make. So 6.4's fast yes, whose `false` hangs on a spelling, is out of the deciding code's
/// [`value_head_for_hanging`] asks, and its yes is kept by conversion and by σ whatever the type (2.9). What an instance
/// [`value_head_for_hanging`] without the neutral's parts, for a type with η, where the reading wants no other answer.
/// [`value_head`], with 2.3b's `ne x s̄` among the answers: **for 2.3c's reading alone.** A search for this function's name
/// [`value_head`], with `pathcon` among the answers: **for 11.8 alone** (2.3). A search for this function's
/// [`whole_from`], of a whole final segment, which skips nothing. It can be cloned.
/// `a ≡ b : ty` (2.4). **The text's side comes first:** where a premise compares what the text gives
/// `A ≡ B type` (2.4).
/// `a ≡ b` holds: at `at`, or as types where there is none.
/// `hints.len()` is the `dims` of the type's head form. That is the one way to open such a type: at dimensions of
/// `t` is **shut** (2.3e): at no instance at which the type of each of its parts keeps more than one element does it answer
/// `ty` **has no η at any instance** (2.3d): its head form is a data type or a universe, or it has none and is an inert
/// `ty` has more than one element, as far as conversion can tell: two fresh variables of it do not convert
/// `ty` has one element (2.6).
/// `ty` is **firm** (2.3a): it has more than one element AT EVERY INSTANCE, as conversion counts. Made by [`firm`], and of
/// `var` or `comp` (Lemma S). Made by [`depend::shut`]. What Record wants of each side of an equation that it takes apart
/// `x` **hangs past** `w` (7.5 and 7.6 at a record type): the no of "x lives before w" holds at every instance (Lemma H; for
/// `Γ ; Δ ⊢ t : A lives before w` (6.2).
/// a [`NoEta`]. What [`value_head_for_hanging`] wants: so 2.3c's reading cannot skip its second row, and 2.3's last line
/// A conversion's no: it holds what was compared.
/// a part of a value at a type that is not firm: at every instance at which that type keeps more than one element). Made by
/// a reading.
/// A type's head form where it HAS one: [`TypeHead`] without `Stuck`. What [`formed`] gives.
/// A yes of "lives before" with its witness (17.1). Made by [`witness`] alone.
/// always has a well-typed copy (6.1), so no premise is wanted: nothing is skipped. It is the copy of a guard's
/// An extension type opened AT FRESH DIMENSIONS, which this function makes: one for each hint (14.1 (b), 14.2).
/// asked. `None` is a yes. The copies end with the question.
/// asks by [`formed`]. A search for this function's name gives the list of the exceptions.
/// Both questions in turn, for whoever has a type and wants nothing of its head form.
/// by conversion and by σ: a head form that is not *none* is (2.9), and so is "inert" (2.3b). A no is not kept, and only stops
/// by the sides (7.2b), and of the other side where Field or Binder passes on to it (7.5, 7.6).
/// code itself, which comes with no type, and a dimension, which has none.
/// conversion's, with no type; the text's side comes first here too.
/// copy's segment comes out of this token. A copy that skips what stays is a well-typed substitution only
/// does not compile. (At a type with one element all spellings convert, and "it IS the variable w" would be
/// element AT THE BASE, firm or not: **for 2.3e's parts alone** ([`depend`]'s `each_part`). The operation is the one that
/// element has not been asked. What [`one_element`] wants.
/// element". **The type comes out of the token,** so a value's head form at a type of which nobody has asked
/// first (15.2), and of that very segment, is what the token says.
/// first** ([`Sem::debug_check`]): the two sides with the type at a conversion; the two types; a type whose head
/// follows e, and not before e.
/// For a refusal's words: the entry e of `from` such that the subject does not convert with its copy
/// form is asked, and so the type at One element; a value whose head form is asked, at its type; the subject of
/// found against it; or the two differ whatever fills the hole, which is a conversion's no like any other,
/// from e on, and does with its copy from the next entry on. So the subject lives before whatever
/// gives the places that see a neutral's parts. **The type comes out of the token of "firm".**
/// has left out of it what stays and what its step leaves out; that 6.1's premise on what stays was asked
/// if this premise has said yes (6.1: "asked first"); so the order of the two questions is a type.
/// In the statement of a clause there is no witness (13.4, 8): nothing leaves Λ, so every name that a value can
/// it. It is asked before a rule's own premises (6.1, 7.0). `in_hand` is 15.2's table's: x, q, the
/// last line); and a type's head form is had only by a function that refuses at *none*, or by one whose name
/// leaf's end): the stop goes up as it came; **at *none* it refuses by itself** all the same.
/// leaves a refusal standing.
/// makes. So no arm for *none* can be written, and no rule can pass on at it.
/// name gives the places that see a path constructor as a head.
/// names: section 7's steps at an equation's type; the reading down of 11.5 and 6.3. Every other place
/// neutral (2.3b). Made by [`no_eta`]. What [`depend::hung_on`] wants of an equation's type.
/// nothing, and only lets the guard say no (section 6's head; 2.10). So this form makes no
/// one, in every build:** anywhere else a value as it stands can name what has left Δ (3.9, (ii)).
/// Only a final part of a segment is sure to have a well-typed copy (6.1), so an entry is never
/// places that ask a head form for another end than to split, open or recurse at the type, and that 2.2
/// reach (2.1, 6.5; [`depend::spelled_among`] decides nothing); so is the head form of a value at a type with one element, which hangs on one too (2.3's
/// replaced alone.
/// said of one and not of another: `g`, `h n` and `λ _. record {}` at `F n → ⊤`.)
/// said yes. None found is a stop. In a debug build the witness found is checked to convert with what the
/// says that it does not (2.2).
/// search (7.4), of 11.5's step 1 and 11.9.3's, and 6.3's wider one.
/// segment. Made by [`what_stays`], which walks Δ itself, so that the list cannot be too short; and by
/// settled, as by [`Label::asked`]; **at *none* it refuses by itself,** with the refusal that `at_none`
/// solved variable, p, e₀ or the first cube, by its key. The no names the entry that stays.
/// spell is bound there, and what a yes was said of stands for itself. **The state is asked that it is such a
/// stands between two states. What it does not see: a value that is handed to [`Sem::under`] by the deciding
/// that gives the type one element does to the part is 1.4's.
/// The copy that takes every entry from x on, including those that would stay. A whole final segment of a telescope
/// The copy that takes every entry of Δ but `columns`. It is well typed if their types hang on columns alone, which is the caller's to have asked (11.9.4).
/// The head form of `ty` has been asked, and is neither a data type nor a universe; whether it has one
/// The head form of an element (2.3) as sections 4, 6, 7 and 11.5 see it: [`ValueHead`] without `PathCon`.
/// The head form of an element as 2.3c's reading sees it.
/// The parts of a [`NotBefore`], for 18.2's `owned`.
/// the question about that very type.
/// The witness of a yes (17.2). It takes the token, so it cannot be asked before "lives before" has
/// Two dimensions are equal ([`Sem::dims_equal`]): 11.8, 3 at a dimension's column. The tokens are a
/// type whose head form nobody has asked.
/// type: so it asks by 2.2's named exception, and at *none* it goes by 2.3b.)
/// variable, under the copy of this segment.
/// What [`Sem::surely_free_of`], [`Sem::type_head_plainly`], [`Sem::value_head_plainly`] and
/// What a no of "lives before" carries (section 6, "What a 'no' carries"; 18.3).
/// what becomes of the stop ([`Sem::a_face_check_waits`]): it stands; or the check is owed, and nothing is
/// What is known of how many elements a type has, once its head form has been asked.
/// What ρ_w copies comes out of `under`: w, the equation in hand and Ξ, and nothing else (6.3). The caller
/// Whether 6.2's first premise or its second was asked.
/// Whether a type has one element (2.6): each answer is a token that holds the type. **It takes a
/// With the head form comes what it says of the type's elements: no token of a type can be had but from
/// with what is demanded of it, the text's is `a` (19.3).
/// with what was compared. Asked under the face, in the scope in which the conversion was asked.
/// yes was said of (W2); a no is antt's own fault (18.4, `WitnessDiffers`), which the caller puts into `Why::Internal`.
/// | *none* otherwise; an extension type, a subtype, another former | no |
/// | *none*, and the neutral is inert | yes |
/// | `ty` ⇓ | firm? |
/// | a data type, a universe | yes: no η, so two fresh variables never convert (2.6) |
/// | a record type | if some field's type is, under fresh earlier fields |
/// | Π from a Kan type | if the codomain is, under a fresh variable |
/// | Π from 𝕀, 𝔽, a proof or another pretype | no |
/// |---|---|
/// Γ's, or at an end, how many faces "can hold here" would be a question about Γ, which σ turns.
clone_struct!(AllStay {
clone_struct!(LivesBefore {
clone_struct!(MoreThanOne { ty });
clone_struct!(NotAsked { ty });
fn ask<S: Sem>(
fn compare_with_the_copy<S: Sem>(
fn handed_over<S: Sem>(s: &mut S, subject: Subject<V<S>>) -> Ask<()> {
fn holds<S: Sem>(
fn is_firm<S: Sem>(s: &mut S, ty: V<S>, head: &TypeHead<S::T>) -> Ask<bool> {
fn last_that_matters<S: Sem>(
fn neutral_of_a_part<S: Sem>(
impl<T: Types> AllStay<T> {
impl<T: Types> AllStay<T> {
impl<T: Types> Converts<T> {
impl<T: Types> Differs<T> {
impl<T: Types> Formed<T> {
impl<T: Types> HangsPast<T> {
impl<T: Types> LivesBefore<T> {
impl<T: Types> MoreThanOne<T> {
impl<T: Types> NoEta<T> {
impl<T: Types> NotBefore<T> {
impl<T: Types> OneElement<T> {
impl<T: Types> Shut<T> {
impl<T: Types> Witnessed<T> {
pub enum Elements<T: Types> {
pub enum Formed<T: Types> {
pub enum Hanging<T: Types> {
pub enum Head<T: Types> {
pub enum TypeOrValue {
pub fn a_face_check_stopped<S: Sem>(
pub fn all_but<T: Types>(st: &State<T>, columns: &[T::Var]) -> AllStay<T> {
pub fn as_it_stands<T: Types>(st: &State<T>, of: LivesBefore<T>) -> Witnessed<T> {
pub fn converts<S: Sem>(
pub fn converts_with_its_copy<S: Sem>(
pub fn dims_equal<S: Sem>(
pub fn elements<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Result<OneElement<S::T>, MoreThanOne<S::T>>> {
pub fn firm<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<(Firm<S::T>, TypeHead<S::T>)>> {
pub fn formed<S: Sem>(
pub fn formed_unsettled<S: Sem>(
pub fn holds_before<S: Sem>(
pub fn lives_before<S: Sem>(
pub fn no_eta<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<NoEta<S::T>>> {
pub fn one_element<S: Sem>(
pub fn opened<S: Sem>(
pub fn type_head_or_none<S: Sem>(s: &mut S, ty: V<S>) -> Ask<(TypeHead<S::T>, Elements<S::T>)> {
pub fn type_lives_before<S: Sem>(
pub fn types_convert<S: Sem>(
pub fn value_head<S: Sem>(s: &mut S, value: V<S>, at: &MoreThanOne<S::T>) -> Ask<Head<S::T>> {
pub fn value_head_for_a_call<S: Sem>(
pub fn value_head_for_hanging<S: Sem>(
pub fn variable_for_hanging<S: Sem>(
pub fn what_stays<S: Sem>(
pub fn whole_from<T: Types>(st: &State<T>, x: T::Var) -> AllStay<T> {
pub fn witness<S: Sem>(
pub mod depend;
pub mod map;
pub struct AllStay<T: Types> {
pub struct Converts<T: Types> {
pub struct Differs<T: Types> {
pub struct Firm<T: Types> {
pub struct HangsPast<T: Types> {
pub struct Key(());
pub struct LivesBefore<T: Types> {
pub struct MoreThanOne<T: Types> {
pub struct NoEta<T: Types> {
pub struct NotAsked<T: Types> {
pub struct NotBefore<T: Types> {
pub struct NotBeforeParts<T: Types> {
pub struct OneElement<T: Types> {
pub struct Shut<T: Types> {
pub struct Witnessed<T: Types> {
use crate::sem::{
use crate::state::{Entry, Label, State};
use crate::stop::Stop;
use crate::why::{FailedOf, Fault, WhyEntry};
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
});
});
};
