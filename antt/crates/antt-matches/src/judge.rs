// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A yes is a value (19.3); "lives before" (section 6).
//!
//! A judgment's yes is a token that holds what was asked. A token's fields are private to this
//! module, so only a yes can make one; a step of a derivation ([`crate::deriv`]) has one
//! constructor, which takes the tokens of its premises and takes its data out of them. So a step
//! whose premise was not asked does not compile, and a step cannot be made at other values than
//! those asked about. A conversion's no is a value too: [`Differs`] holds what was compared, and
//! every refusal that comes of a failed conversion takes one (18.2).
//!
//! The implementation lies in another crate and cannot fill a private field, so the trait's own
//! operations answer plainly (`converts_plainly` and its like); this module wraps them. Deciding
//! code can call a plain operation, and gets nothing by it that a step's constructor takes.
//!
//! It is evidence in the small: no proof term, and the kernel never sees it. Nor does a token know
//! its state: one made at one state can be spent at a later one (19.9, 6).
//!
//! [`depend`] is a child of this module, so that 6.3's "lives before w but for Σ°" can make a
//! [`LivesBefore`], and so is [`map`], which carries a refusal's [`Differs`] and [`NotBefore`] to other
//! types. No other module can make a token.

use crate::sem::{
    Ask, Asked, At, Bound, Client, Cof, Copied, Dom, ExtAt, Hint, Neutral, SegEntry, Segment, Sem,
    Subject, Tele, TypeHead, Typed, Types, V, ValueHead, Var, Waited,
};
use crate::state::{Entry, Label, State};
use crate::stop::Stop;
use crate::why::{FailedOf, Fault, WhyEntry};

pub mod depend;
pub mod map;

/// "Lives before" said yes (6.2, or 6.3's "but for Σ°"): of this subject, relative to this
/// variable, under the copy of this segment.
pub struct LivesBefore<T: Types> {
    subject: Subject<T::V>,
    before: T::Var,
    from: Segment<T>,
}

clone_struct!(LivesBefore {
    subject,
    before,
    from
});

/// 15.2's premise said yes of EVERY variable that stays after the variable in hand, under the copy of this
/// segment. Made by [`what_stays`], which walks Δ itself, so that the list cannot be too short; and by
/// [`whole_from`], of a whole final segment, which skips nothing. It can be cloned.
///
/// **It is what "lives before" is asked under** ([`lives_before`], [`type_lives_before`], [`holds_before`]): the
/// copy's segment comes out of this token. A copy that skips what stays is a well-typed substitution only
/// if this premise has said yes (6.1: "asked first"); so the order of the two questions is a type.
pub struct AllStay<T: Types> {
    before: T::Var,
    yeses: Vec<LivesBefore<T>>,
    from: Segment<T>,
}
clone_struct!(AllStay {
    before,
    yeses,
    from
});

/// What [`Sem::surely_free_of`], [`Sem::type_head_plainly`], [`Sem::value_head_plainly`] and
/// [`Sem::ext_at_plainly`] want, and only this module can make. So 6.4's fast yes, whose `false` hangs on a spelling, is out of the deciding code's
/// reach (2.1, 6.5; [`depend::spelled_among`] decides nothing); so is the head form of a value at a type with one element, which hangs on one too (2.3's
/// last line); and a type's head form is had only by a function that refuses at *none*, or by one whose name
/// says that it does not (2.2).
pub struct Key(());

/// `a ≡ b` holds: at `at`, or as types where there is none.
pub struct Converts<T: Types> {
    a: T::V,
    b: T::V,
    at: Option<T::V>,
}

/// A conversion's no: it holds what was compared.
pub struct Differs<T: Types> {
    a: T::V,
    b: T::V,
    at: Option<T::V>,
}

/// `ty` has one element (2.6).
pub struct OneElement<T: Types> {
    ty: T::V,
}

/// `ty` has more than one element, as far as conversion can tell: two fresh variables of it do not convert
/// (2.6), or it is a data type or a universe. What [`value_head`] wants.
pub struct MoreThanOne<T: Types> {
    ty: T::V,
}
clone_struct!(MoreThanOne { ty });

impl<T: Types> MoreThanOne<T> {
    /// The type.
    pub fn ty(&self) -> T::V {
        self.ty
    }
}

/// `ty` is **firm** (2.3a): it has more than one element AT EVERY INSTANCE, as conversion counts. Made by [`firm`], and of
/// a [`NoEta`]. What [`value_head_for_hanging`] wants: so 2.3c's reading cannot skip its second row, and 2.3's last line
/// ("above one element") is met there by construction.
pub struct Firm<T: Types> {
    ty: T::V,
}

/// `ty` **has no η at any instance** (2.3d): its head form is a data type or a universe, or it has none and is an inert
/// neutral (2.3b). Made by [`no_eta`]. What [`depend::hung_on`] wants of an equation's type.
pub struct NoEta<T: Types> {
    ty: T::V,
    universe: bool,
}

impl<T: Types> NoEta<T> {
    /// The type.
    pub fn ty(&self) -> T::V {
        self.ty
    }

    /// Each of 2.3d's three forms is a yes of 2.3a's table.
    fn firm(&self) -> Firm<T> {
        Firm { ty: self.ty }
    }
}

/// `t` is **shut** (2.3e): at no instance at which the type of each of its parts keeps more than one element does it answer
/// `var` or `comp` (Lemma S). Made by [`depend::shut`]. What Record wants of each side of an equation that it takes apart
/// by the sides (7.2b), and of the other side where Field or Binder passes on to it (7.5, 7.6).
pub struct Shut<T: Types> {
    t: Typed<T::V>,
}

impl<T: Types> Shut<T> {
    /// What is shut, at its type.
    pub fn of(&self) -> Typed<T::V> {
        self.t
    }
}

/// `x` **hangs past** `w` (7.5 and 7.6 at a record type): the no of "x lives before w" holds at every instance (Lemma H; for
/// a part of a value at a type that is not firm: at every instance at which that type keeps more than one element). Made by
/// [`depend::hangs_past`].
pub struct HangsPast<T: Types> {
    x: Subject<T::V>,
    w: T::Var,
}

impl<T: Types> HangsPast<T> {
    /// x, a type or a value at its type, and w.
    pub fn parts(&self) -> (Subject<T::V>, T::Var) {
        (self.x, self.w)
    }
}

/// The head form of `ty` has been asked, and is neither a data type nor a universe; whether it has one
/// element has not been asked. What [`one_element`] wants.
pub struct NotAsked<T: Types> {
    ty: T::V,
}
clone_struct!(NotAsked { ty });

/// A yes of "lives before" with its witness (17.1). Made by [`witness`] alone.
pub struct Witnessed<T: Types> {
    of: LivesBefore<T>,
    witness: T::V,
}

/// Whether 6.2's first premise or its second was asked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeOrValue {
    /// `A ≡ A[ρ_w]`.
    Type,
    /// `t ≡ t[ρ_w] : A`.
    Value,
}

/// What a no of "lives before" carries (section 6, "What a 'no' carries"; 18.3).
pub struct NotBefore<T: Types> {
    asked_of: TypeOrValue,
    differs: Differs<T>,
    w: T::Var,
    by: Asked,
    last: Option<T::Var>,
    copies: Segment<T>,
    told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
}

/// The parts of a [`NotBefore`], for 18.2's `owned`.
pub struct NotBeforeParts<T: Types> {
    /// Whether the type or the value was asked.
    pub asked_of: TypeOrValue,
    /// The value and its copy, with their type.
    pub differs: Differs<T>,
    /// w.
    pub w: T::Var,
    /// The rule that asked.
    pub by: Asked,
    /// The LAST entry that matters, which [`lives_before`] found in the second run, for the words
    /// only: the subject lives before whatever follows it, and not before it. (Section 6 and 18.3
    /// call the field `first`.) A cube is named by its first dimension.
    pub last: Option<T::Var>,
    /// w and `last` as entries of the state, with their kinds, if [`NotBefore::told`] was called where
    /// the no was mapped to a refusal.
    pub told: Option<(WhyEntry<T>, Option<WhyEntry<T>>)>,
    /// The fresh copies over which the second of the two values stands. They have ended by the time
    /// that the refusal is made, so its own context lacks them: `owned` binds them anew to read it.
    pub copies: Segment<T>,
}

impl<T: Types> LivesBefore<T> {
    /// What was asked about.
    pub fn subject(&self) -> Subject<T::V> {
        self.subject
    }

    /// The variable that it lives before.
    pub fn before(&self) -> T::Var {
        self.before
    }

    /// What the copy took: section 17's C.
    pub fn from(&self) -> &Segment<T> {
        &self.from
    }
}

impl<T: Types> AllStay<T> {
    /// The variable in hand.
    pub fn before(&self) -> T::Var {
        self.before
    }

    /// The yes for each variable that stays, in Δ's order: the witness's third client takes a clone
    /// of each (17.3).
    pub fn yeses(&self) -> &[LivesBefore<T>] {
        &self.yeses
    }

    /// What the copy takes.
    pub fn from(&self) -> &Segment<T> {
        &self.from
    }
}

#[cfg(test)]
impl<T: Types> AllStay<T> {
    /// For a test that has binders and no state: they are a whole telescope.
    pub(crate) fn of_all(before: T::Var, from: Segment<T>) -> AllStay<T> {
        AllStay {
            before,
            yeses: Vec::new(),
            from,
        }
    }
}

/// The copy that takes every entry from x on, including those that would stay. A whole final segment of a telescope
/// always has a well-typed copy (6.1), so no premise is wanted: nothing is skipped. It is the copy of a guard's
/// search (7.4), of 11.5's step 1 and 11.9.3's, and 6.3's wider one.
pub fn whole_from<T: Types>(st: &State<T>, x: T::Var) -> AllStay<T> {
    let position = st.position(x).expect("the variable is live (3.4)");
    let keys: Vec<T::Var> = st.delta[position..].iter().map(Entry::key).collect();
    AllStay {
        before: x,
        yeses: Vec::new(),
        from: st.segment(&keys),
    }
}

/// The copy that takes every entry of Δ but `columns`. It is well typed if their types hang on columns alone, which is the caller's to have asked (11.9.4).
pub fn all_but<T: Types>(st: &State<T>, columns: &[T::Var]) -> AllStay<T> {
    let keys = st.delta.iter().map(Entry::key);
    let rest: Vec<T::Var> = keys.filter(|x| !columns.contains(x)).collect();
    AllStay {
        before: st.delta[0].key(),
        yeses: Vec::new(),
        from: st.segment(&rest),
    }
}

impl<T: Types> Converts<T> {
    /// The two values, and the type at which they convert; none if they convert as types.
    pub fn parts(&self) -> (T::V, T::V, Option<T::V>) {
        (self.a, self.b, self.at)
    }
}

impl<T: Types> Differs<T> {
    /// The two values, the text's side first (19.3), and the type at which they were compared;
    /// none if they were compared as types. For `owned` (18.2).
    pub fn into_parts(self) -> (T::V, T::V, Option<T::V>) {
        (self.a, self.b, self.at)
    }

    /// The same, for whoever asks whether the no lasts (11.2a).
    pub fn parts(&self) -> (T::V, T::V, Option<T::V>) {
        (self.a, self.b, self.at)
    }
}

impl<T: Types> OneElement<T> {
    /// The type that has one element.
    pub fn ty(&self) -> T::V {
        self.ty
    }
}

impl<T: Types> Witnessed<T> {
    /// The yes that it is the witness of.
    pub fn of(&self) -> &LivesBefore<T> {
        &self.of
    }

    /// a' (7.9, 17.1).
    pub fn witness(&self) -> T::V {
        self.witness
    }
}

impl<T: Types> NotBefore<T> {
    /// The no with w, and the entry that was sought, told as entries of the state (18.3 has them as
    /// `Entry`, with a kind, which the implementation cannot tell from a binder). To be called where
    /// the no is mapped to a refusal, at the state at which it was asked.
    pub fn told(mut self, st: &State<T>) -> NotBefore<T> {
        let tell = |x: T::Var| st.position(x).map(|i| st.tell(&st.delta[i]));
        self.told = tell(self.w).map(|w| (w, self.last.and_then(tell)));
        self
    }

    /// For `owned` (18.2).
    pub fn into_parts(self) -> NotBeforeParts<T> {
        let NotBefore {
            asked_of,
            differs,
            w,
            by,
            last,
            copies,
            told,
        } = self;
        NotBeforeParts {
            asked_of,
            differs,
            w,
            by,
            last,
            copies,
            told,
        }
    }
}

/// 19.9, 2: **in a debug build every value that is handed to a judgment of this module is type-checked
/// first** ([`Sem::debug_check`]): the two sides with the type at a conversion; the two types; a type whose head
/// form is asked, and so the type at One element; a value whose head form is asked, at its type; the subject of
/// "lives before", and, since they go through the conversions, its copy under each ρ and a witness that was found. A breach is a stop with an internal fault
/// (`IllTypedToAJudgment`). [`State::check`] does the like for a state after each step; this sees what
/// stands between two states. What it does not see: a value that is handed to [`Sem::under`] by the deciding
/// code itself, which comes with no type, and a dimension, which has none.
fn handed_over<S: Sem>(s: &mut S, subject: Subject<V<S>>) -> Ask<()> {
    if cfg!(debug_assertions) {
        s.debug_check(subject, &Segment::empty())?;
    }
    Ok(())
}

/// `a ≡ b : ty` (2.4). **The text's side comes first:** where a premise compares what the text gives
/// with what is demanded of it, the text's is `a` (19.3).
pub fn converts<S: Sem>(
    s: &mut S,
    a: V<S>,
    b: V<S>,
    ty: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    handed_over(s, Subject::Type(ty))?;
    handed_over(s, Subject::Value(Typed { value: a, ty }))?;
    handed_over(s, Subject::Value(Typed { value: b, ty }))?;
    let at = Some(ty);
    Ok(if s.converts_plainly(a, b, ty)? {
        Ok(Converts { a, b, at })
    } else {
        Err(Differs { a, b, at })
    })
}

/// `A ≡ B type` (2.4).
pub fn types_convert<S: Sem>(
    s: &mut S,
    a: V<S>,
    b: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    handed_over(s, Subject::Type(a))?;
    handed_over(s, Subject::Type(b))?;
    Ok(if s.types_convert_plainly(a, b)? {
        Ok(Converts { a, b, at: None })
    } else {
        Err(Differs { a, b, at: None })
    })
}

/// Two dimensions are equal ([`Sem::dims_equal`]): 11.8, 3 at a dimension's column. The tokens are a
/// conversion's, with no type; the text's side comes first here too.
pub fn dims_equal<S: Sem>(
    s: &mut S,
    a: V<S>,
    b: V<S>,
) -> Ask<Result<Converts<S::T>, Differs<S::T>>> {
    Ok(if s.dims_equal(a, b)? {
        Ok(Converts { a, b, at: None })
    } else {
        Err(Differs { a, b, at: None })
    })
}

/// 16.6 (b): `found ≡ demanded : goal`, the conversion of a face check (14.5), has stopped, and this is
/// what becomes of the stop ([`Sem::a_face_check_waits`]): it stands; or the check is owed, and nothing is
/// found against it; or the two differ whatever fills the hole, which is a conversion's no like any other,
/// with what was compared. Asked under the face, in the scope in which the conversion was asked.
pub fn a_face_check_stopped<S: Sem>(
    s: &mut S,
    stop: Stop,
    face: Cof<S>,
    found: V<S>,
    demanded: V<S>,
    goal: V<S>,
    at: At<S>,
) -> Ask<Option<Differs<S::T>>> {
    match s.a_face_check_waits(face, found, demanded, goal, at) {
        Waited::Stands => Err(stop),
        Waited::Owed => Ok(None),
        Waited::Differs => Ok(Some(Differs {
            a: found,
            b: demanded,
            at: Some(goal),
        })),
    }
}

/// What is known of how many elements a type has, once its head form has been asked.
pub enum Elements<T: Types> {
    /// A data type, which has no η, or a universe, which holds two types: more than one (2.6; 7.1: "never
    /// at a data type or a universe").
    MoreThanOne(MoreThanOne<T>),
    /// Any other head form, or none: [`one_element`] may be asked.
    NotAsked(NotAsked<T>),
}

/// A type's head form where it HAS one: [`TypeHead`] without `Stuck`. What [`formed`] gives.
pub enum Formed<T: Types> {
    /// `data X {ℓ̄} ps ē`.
    Data {
        /// X.
        sort: T::Sort,
        /// ℓ̄.
        levels: Vec<T::Lv>,
        /// The parameters, each with its type.
        ps: Vec<Typed<T::V>>,
        /// The indices ē, each with its type.
        indices: Vec<Typed<T::V>>,
    },
    /// A record type.
    Record {
        /// Its fields, in order.
        fields: Vec<T::Field>,
        /// Their types, as a telescope.
        tele: Tele<T>,
        /// Which declared record, with its parameters; none at a record type with no declaration.
        declared: Option<(T::Record, Vec<Typed<T::V>>)>,
    },
    /// A Π.
    Pi {
        /// What it binds.
        dom: Dom<T>,
        /// The codomain.
        cod: T::Clo,
    },
    /// A path or extension type.
    Ext {
        /// How many dimensions it binds.
        dims: usize,
    },
    /// `Type ℓ`.
    Universe,
    /// A cubical subtype.
    Subtype,
    /// Any other former.
    Former,
}

impl<T: Types> Formed<T> {
    /// `None` at *none*.
    pub fn of(head: TypeHead<T>) -> Option<Formed<T>> {
        Some(match head {
            TypeHead::Data {
                sort,
                levels,
                ps,
                indices,
            } => Formed::Data {
                sort,
                levels,
                ps,
