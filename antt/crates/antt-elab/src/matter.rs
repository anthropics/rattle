// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt has to say, as data: a value of an enum, with typed fields and no sentence (how a place is
//! converted and what proves it: docs/elaborator/messages-as-data.md).
//!
//! A message has a ROOT, its [`Matter`]: what was found, made where it was found. The English is made of it at once, by the one function that makes it
//! ([`Worded::word`]), into the parts that every reader of a [`crate::message::Message`] goes by. So a place that is converted prints what it printed, and a reader that
//! wants the data asks [`crate::message::Message::matter`]. `None` there: the place that made the message is not converted yet.
//!
//! **A variant's home is WHAT WENT WRONG, not the source file that found it**: one module here for each kind of error, with that kind's enum of findings and ALL their words.
//! Whoever matches on an error's kind today refines that match, and nothing public hangs on where antt's code lies. THE ONE EXCEPTION is what a tactic's code finds
//! ([`Matter::ByATactic`]): a tactic may be a plug-in's, so its findings are declared in its own crate, and antt's own tactics declare theirs as a plug-in would.
//! There a public name does hang on the file that finds (`elab::forms::grw::Finding`). What a caller is promised of a variant is its CODE
//! ([`Matter::code`]), its fields' names and their types.
//!
//! **A variant is drawn from what antt KNEW, not from what the sentence prints.**
//!
//! NO `use` AT THE HEAD OF THIS FILE, and whole paths in its types: `evacuate.rs` holds by a look at the text that no type here can come to hold a term handle. The
//! files below declare their types through [`crate::shaped!`], where that look sees nothing. There each field's type must be a [`Datum`], and a test
//! (`tests::only_matter_rs_says_what_a_datum_is`) holds that none of those files says what is one, or names a `String` or a handle. Neither the look nor that test sees
//! what stands behind a `Box<dyn OfATactic>`: it is declared in a tactic's own crate, which should leave it to `shaped!` to say what a datum is. Nothing checks that: plug-ins are trusted.

/// Declares a type of data from ONE list. Six forms. The third is for the author of a tactic, in whatever crate, with the three after it for what its fields hold; the first two are for
/// antt's own homes.
///
/// `pub enum Finding in Kind { /// doc  Variant = "its-code" { field: Type, … }, … }`: a kind's findings. The code is a string of its own, so that renaming a variant leaves
/// the pin behind; lower case, with hyphens; unique over all homes; never renamed. A DOC COMMENT IS REQUIRED on the type and on each variant, in every form (the pattern takes `#[doc = …]` and no other attribute); on a
/// field it is free. No field of any form may be called `code`, `form`, `since`, `added` or `cut`: the report's JSON has those keys for itself (`report::matter_json`) ([`may_name_a_field`], asked as the type is compiled).
/// `pub enum Finding in KernelRejected { /// doc  Variant = "its-code" of KernelsKind { … }, … }`: the findings of the kind that holds one of the kernel's own kinds, `antt_terms::ErrorKind`: each
/// variant names which.
/// `pub enum Name of a tactic { /// doc  Variant = "its-code" in Kind, Class { field: Type, … }, … }`: what a tactic's code finds ([`OfATactic`]; how it is used:
/// [`crate::tactic`]'s head). `of a tactic` is written as it stands. After the code come a variant of [`KindOfATactics`] and one of [`Class`], both bare, with no `use`: a name that is
/// neither does not compile. A variant with no field has no braces. The macro derives `Clone`, `PartialEq`, `Eq` and `Debug`, which each field's type must have, marks the type
/// `#[non_exhaustive]`, and writes [`Shaped`], [`Found`], [`OfATactic`] and the table `VARIANTS`; the author writes [`Worded`]. The enum may have any name. It is at most
/// [`LARGEST_FINDING`] bytes, held as it is compiled: what is large goes into a `Box`. A plug-in's codes need be unique only among themselves. In the report the fields stand under a key of
/// their own, `"found"`; the five names above are refused all the same, so that there is one rule. Where the tactic gives its error sides
/// ([`crate::elab::error::ElabError::with_sides`]), a field called `expected` or `actual` is held to the side of that name in audited builds.
/// `pub enum Name { /// doc  Variant { … }, … }`: the forms of a clause. `pub struct Name { pub field: Type, … }`: a clause that has one form.
/// `pub struct Name(pub Type);`: another name for a datum. These three derive the same four traits and are `#[non_exhaustive]` too; a variant with no field has no braces; they want a
/// [`Worded`] only if a sentence says them by [`Wording::clause`]. One type to each call of the macro.
#[macro_export]
macro_rules! shaped {
    (@walk $name:ident; $($variant:ident $({ $($field:ident),+ })?),+) => {
        impl $crate::matter::Shaped for $name {
            fn variant(&self) -> &'static str {
                match self {
                    $($name::$variant { .. } => stringify!($variant),)+
                }
            }

            fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn $crate::matter::Datum)) {
                match self {
                    $($name::$variant $({ $($field),+ })? => {
                        $($(each(stringify!($field), $field);)+)?
                        let _ = &each;
                    })+
                }
            }
        }

        impl $crate::matter::Datum for $name {
            fn data(&self) -> $crate::matter::Data<'_> {
                $crate::matter::Data::Shaped(self)
            }

            fn of_part(part: &$crate::matter::Part, by: &mut dyn $crate::matter::Makes) -> ::std::option::Option<Self> {
                let (form, fields) = $crate::matter::form_of(part)?;
                let _ = (&fields, &by);
                $(if form == stringify!($variant) {
                    return ::std::option::Option::Some($name::$variant $({ $($field: $crate::matter::field(fields, stringify!($field), by)?),+ })?);
                })+
                ::std::option::Option::None
            }

            fn spell_the_imports<'s>(&mut self, scope: &dyn ::std::ops::Fn() -> &'s $crate::message::OwnScope) {
                match self {
                    $($name::$variant $({ $($field),+ })? => {
                        $($($crate::matter::Datum::spell_the_imports($field, scope);)+)?
                        let _ = scope;
                    })+
                }
            }
        }

        $crate::wire!(enum $name { $($variant $({ $($field),+ })?),+ });

        $($($(const _: () = assert!($crate::matter::may_name_a_field(stringify!($field)));)+)?)+
    };
    (
        $(#[doc = $doc:literal])+
        pub enum $name:ident in $kind:ident {
            $(
                $(#[doc = $vdoc:literal])+
                $variant:ident = $code:literal $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
            ),+ $(,)?
        }
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub enum $name {
            $(
                $(#[doc = $vdoc])+
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
            ),+
        }

        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);

        impl $crate::matter::Found for $name {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
                $crate::elab::error::ElabErrorKind::$kind
            }

            fn code(&self) -> &'static str {
                match self {
                    $($name::$variant { .. } => $code,)+
                }
            }
        }

        impl $name {
            /// Each variant: its code, its name, and its fields, each with its type as it is written.
            pub const VARIANTS: $crate::matter::Variants = &[
                $(($code, stringify!($variant), &[$($((stringify!($field), stringify!($ty))),+)?])),+
            ];
        }

        impl From<$name> for $crate::matter::Matter {
            fn from(finding: $name) -> $crate::matter::Matter {
                $crate::matter::Matter::$kind(Box::new(finding))
            }
        }

        // (a finding is built by value in the frame of the function that finds it, at the size of the LARGEST variant of its home)
        const _: () = assert!(std::mem::size_of::<$name>() <= $crate::matter::LARGEST_FINDING);
    };
    // (the kernel's kind of a variant of the arm below: the one that it names, or for `ItsOwn` the one that it holds)
    (@kernels $finding:ident, ItsOwn) => { $finding.kind_that_it_holds() };
    (@kernels $finding:ident, $kernels:ident) => { antt_terms::ErrorKind::$kernels };
    // the findings of a kind that holds one of the kernel's own kinds: each variant names which, after `of`. But for `kind`, word for word the arm above
    (
        $(#[doc = $doc:literal])+
        pub enum $name:ident in $kind:ident {
            $(
                $(#[doc = $vdoc:literal])+
                $variant:ident = $code:literal of $kernels:ident $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
            ),+ $(,)?
        }
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub enum $name {
            $(
                $(#[doc = $vdoc])+
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
            ),+
        }

        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);

        impl $crate::matter::Found for $name {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
                match self {
                    $($name::$variant { .. } => $crate::elab::error::ElabErrorKind::$kind($crate::shaped!(@kernels self, $kernels)),)+
                }
            }

            fn code(&self) -> &'static str {
                match self {
                    $($name::$variant { .. } => $code,)+
                }
            }
        }

        impl $name {
            /// Each variant: its code, its name, and its fields, each with its type as it is written.
            pub const VARIANTS: $crate::matter::Variants = &[
                $(($code, stringify!($variant), &[$($((stringify!($field), stringify!($ty))),+)?])),+
            ];
        }

        impl From<$name> for $crate::matter::Matter {
            fn from(finding: $name) -> $crate::matter::Matter {
                $crate::matter::Matter::$kind(Box::new(finding))
            }
        }

        // (a finding is built by value in the frame of the function that finds it, at the size of the LARGEST variant of its home)
        const _: () = assert!(std::mem::size_of::<$name>() <= $crate::matter::LARGEST_FINDING);
    };
    // what a tactic's code finds: each variant names, after its code, the kind of the error that is made of it and what sort of failure it is
    (
        $(#[doc = $doc:literal])+
        pub enum $name:ident of a tactic {
            $(
                $(#[doc = $vdoc:literal])+
                $variant:ident = $code:literal in $kind:ident, $class:ident $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
            ),+ $(,)?
        }
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub enum $name {
            $(
                $(#[doc = $vdoc])+
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
            ),+
        }

        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);

        impl $crate::matter::Found for $name {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
                match self {
                    $($name::$variant { .. } => $crate::matter::KindOfATactics::$kind.kind(),)+
                }
            }

            fn code(&self) -> &'static str {
                match self {
                    $($name::$variant { .. } => $code,)+
                }
            }
        }

        impl $crate::matter::OfATactic for $name {
            fn class(&self) -> $crate::matter::Class {
                match self {
                    $($name::$variant { .. } => $crate::matter::Class::$class,)+
                }
            }

            fn same_as(&self, other: &dyn $crate::matter::OfATactic) -> bool {
                (other as &dyn ::std::any::Any).downcast_ref::<$name>() == ::std::option::Option::Some(self)
            }

            fn boxed(&self) -> ::std::boxed::Box<dyn $crate::matter::OfATactic> {
                ::std::boxed::Box::new(::std::clone::Clone::clone(self))
            }

            fn put_named(&self, to: &mut $crate::wire::Out) -> ::std::option::Option<()> {
                let name = ::std::string::String::from(::std::any::type_name::<$name>());
                $crate::wire::Wire::put(&name, to)?;
                $crate::wire::Wire::put(self, to)
            }
        }

        impl $name {
            /// Each variant: its code, its name, and its fields, each with its type as it is written. (An author need not use it.)
            #[allow(dead_code)]
            pub const VARIANTS: $crate::matter::Variants = &[
                $(($code, stringify!($variant), &[$($((stringify!($field), stringify!($ty))),+)?])),+
            ];
        }

        $crate::drafted!($name; $($variant = $code in $kind, $class $({ $($field),+ })?),+);

        // (No `From<$name> for Matter`: [`$crate::tactic::At::found`] and its second form, `At::told_anew`, alone make an error of it.)

        // (a finding is built by value in the frame of the function that finds it, at the size of the LARGEST variant)
        const _: () = assert!(::std::mem::size_of::<$name>() <= $crate::matter::LARGEST_FINDING);
    };
    // a home in which nothing is converted yet: it stands, so that `Matter` has an arm for every kind from the first day
    (
        $(#[doc = $doc:literal])+
        pub enum $name:ident in $kind:ident {}
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub enum $name {}

        impl $crate::matter::Shaped for $name {
            fn variant(&self) -> &'static str {
                match *self {}
            }

            fn fields(&self, _: &mut dyn FnMut(&'static str, &dyn $crate::matter::Datum)) {
                match *self {}
            }
        }

        impl $crate::matter::Datum for $name {
            fn data(&self) -> $crate::matter::Data<'_> {
                match *self {}
            }
        }

        impl $crate::matter::Worded for $name {
            fn word(&self, _: &mut $crate::matter::Wording) {
                match *self {}
            }
        }

        impl $crate::matter::Found for $name {
            fn kind(&self) -> $crate::elab::error::ElabErrorKind {
                match *self {}
            }

            fn code(&self) -> &'static str {
                match *self {}
            }
        }

        impl $name {
            /// Each variant: none yet.
            pub const VARIANTS: $crate::matter::Variants = &[];
        }

        $crate::wire!(never $name);
    };
    (
        $(#[doc = $doc:literal])+
        pub enum $name:ident {
            $(
                $(#[doc = $vdoc:literal])+
                $variant:ident $({ $($(#[$fmeta:meta])* $field:ident : $ty:ty),+ $(,)? })?
            ),+ $(,)?
        }
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub enum $name {
            $(
                $(#[doc = $vdoc])+
                $variant $({ $($(#[$fmeta])* $field: $ty),+ })?
            ),+
        }

        $crate::shaped!(@walk $name; $($variant $({ $($field),+ })?),+);
        $crate::drafted!($name; $($variant $({ $($field),+ })?),+);
    };
    (
        $(#[doc = $doc:literal])+
        pub struct $name:ident {
            $($(#[$fmeta:meta])* pub $field:ident : $ty:ty),+ $(,)?
        }
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub struct $name {
            $($(#[$fmeta])* pub $field: $ty),+
        }

        impl $crate::matter::Shaped for $name {
            fn variant(&self) -> &'static str {
                stringify!($name)
            }

            fn has_forms(&self) -> bool {
                false
            }

            fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn $crate::matter::Datum)) {
                $(each(stringify!($field), &self.$field);)+
            }
        }

        $(const _: () = assert!($crate::matter::may_name_a_field(stringify!($field)));)+

        $crate::wire!(struct $name { $($field),+ });
        $crate::drafted!(struct $name { $($field),+ });

        impl $crate::matter::Datum for $name {
            fn data(&self) -> $crate::matter::Data<'_> {
                $crate::matter::Data::Shaped(self)
            }

            fn of_part(part: &$crate::matter::Part, by: &mut dyn $crate::matter::Makes) -> ::std::option::Option<Self> {
                let $crate::matter::Part::Row(fields) = part else {
                    return by.other(part);
                };
                ::std::option::Option::Some($name { $($field: $crate::matter::field(fields, stringify!($field), by)?),+ })
            }

            fn spell_the_imports<'s>(&mut self, scope: &dyn ::std::ops::Fn() -> &'s $crate::message::OwnScope) {
                $($crate::matter::Datum::spell_the_imports(&mut self.$field, scope);)+
            }
        }
    };
    (
        $(#[doc = $doc:literal])+
        pub struct $name:ident(pub $ty:ty);
    ) => {
        $(#[doc = $doc])+
        #[derive(Clone, PartialEq, Eq, Debug)]
        pub struct $name(pub $ty);

        $crate::wire!(struct $name(it));

        impl $crate::matter::Datum for $name {
            fn data(&self) -> $crate::matter::Data<'_> {
                $crate::matter::Datum::data(&self.0)
            }

            fn of_part(part: &$crate::matter::Part, by: &mut dyn $crate::matter::Makes) -> ::std::option::Option<Self> {
                $crate::matter::Datum::of_part(part, by).map($name).or_else(|| by.other(part))
            }

            fn spell_the_imports<'s>(&mut self, scope: &dyn ::std::ops::Fn() -> &'s $crate::message::OwnScope) {
                $crate::matter::Datum::spell_the_imports(&mut self.0, scope)
            }
        }
    };
}

/// A datum as a tactic hands it over.
pub type Part = antt_tree::call::Datum;

/// Makes data of parts, where the call stands. What it makes goes by the part alone.
pub trait Makes {
    fn made(&mut self, part: &Part, wanted: std::any::TypeId) -> Option<Box<dyn std::any::Any>>;
    /// A field could not be made.
    fn lacks(&mut self, field: &'static str);
    /// The spelling by which the author of the call could name there the declaration whose kernel name is `name`. `None` if it is neither
    /// declared in the module at hand nor given a spelling by a `use` line, or if a variable or a `where`-bound function hides each such spelling.
    fn can_write(&self, name: &str) -> Option<String>;
}

impl dyn Makes + '_ {
    pub fn other<T: 'static>(&mut self, part: &Part) -> Option<T> {
        let it = self.made(part, std::any::TypeId::of::<T>())?;
        it.downcast().ok().map(|it| *it)
    }
}

#[doc(hidden)]
pub fn form_of(part: &Part) -> Option<(&str, &[(String, Part)])> {
    match part {
        Part::Word(form) => Some((form, &[])),
        Part::Form(form, fields) => Some((form, fields)),
        _ => None,
    }
}

#[doc(hidden)]
pub fn field<T: Datum>(
    fields: &[(String, Part)],
    name: &'static str,
    by: &mut dyn Makes,
) -> Option<T> {
    let part = fields
        .iter()
        .find(|it| it.0 == name)
        .map_or(&Part::Absent, |it| &it.1);
    let it = T::of_part(part, by);
    if it.is_none() {
        by.lacks(name);
    }
    it
}

/// The finding of this code, if `variants` have it.
pub fn of_code<T: Datum>(
    variants: Variants,
    code: &str,
    fields: &[(String, Part)],
    by: &mut dyn Makes,
) -> Option<T> {
    let form = variants.iter().find(|it| it.0 == code)?.1;
    T::of_part(&Part::Form(form.into(), fields.to_vec()), by)
}

/// Whether a field of a type that [`crate::shaped!`] declares may have this name. (Public for the macro's sake, which another crate expands.)
#[doc(hidden)]
pub const fn may_name_a_field(name: &str) -> bool {
    const fn same(one: &[u8], other: &[u8]) -> bool {
        if one.len() != other.len() {
            return false;
        }
        let mut k = 0;
        while k < one.len() {
            if one[k] != other[k] {
                return false;
            }
            k += 1;
        }
        true
    }
    !same(name.as_bytes(), b"code")
        && !same(name.as_bytes(), b"form")
        && !same(name.as_bytes(), b"since")
        && !same(name.as_bytes(), b"added")
        && !same(name.as_bytes(), b"cut")
}

/// Declares, from ONE list of the kinds and their homes: [`Matter`], the table of all homes, and the way from a matter to its finding. (The `mod` lines of the homes that have a file
/// stand written out below it: the gate's look for orphan modules goes by the text.)
macro_rules! homes {
    ($($kind:ident => $home:ident),+ $(,)?) => {
        /// What the matter is: one arm for each kind of error, with that kind's findings. NOT YET CLOSED: variants arrive while antt's messages are converted, so a match wants a
        /// `_` arm; on the day that the work is done the attribute goes, in one notice.
        #[derive(PartialEq, Eq, Debug)]
        #[non_exhaustive]
        pub enum Matter {
            $($kind(Box<$home::Finding>),)+
            /// What a tactic's own code found, of whatever kind: the one arm that is no kind's.
            ByATactic(Box<ByATactic>),
        }

        // (Not derived: a derived `clone` is compiled again in every codegen unit that clones an error, 150 KB each time.)
        impl Clone for Matter {
            #[inline(never)]
            fn clone(&self) -> Matter {
                match self {
                    $(Matter::$kind(finding) => Matter::$kind(finding.clone()),)+
                    Matter::ByATactic(by) => Matter::ByATactic(by.clone()),
                }
            }
        }

        impl Matter {
            /// Every home's table of variants.
            pub const HOMES: &'static [Variants] = &[$($home::Finding::VARIANTS),+];

            fn found(&self) -> &dyn Found {
                match self {
                    $(Matter::$kind(finding) => &**finding,)+
                    Matter::ByATactic(by) => by.finding(),
                }
            }

            /// [`Datum::spell_the_imports`] of the finding.
            pub(crate) fn spell_the_imports<'s>(&mut self, scope: &dyn Fn() -> &'s crate::message::OwnScope) {
                match self {
                    $(Matter::$kind(finding) => finding.spell_the_imports(scope),)+
                    Matter::ByATactic(by) => by.found.spell_the_imports(scope),
                }
            }
        }

        crate::wire!(enum Matter { ByATactic(by), $($kind(finding)),+ });

        // (each home is a kind's, and every kind has one: a match with no `_` arm)
        const _: fn(&crate::elab::error::ElabErrorKind) = |kind| match kind {
            $(crate::elab::error::ElabErrorKind::$kind { .. } => {})+
        };
    };
}

// (Every kind of `ElabErrorKind`, in its order: the compiler holds it, by the match that `homes!` writes. `KernelRejected`'s kind holds the kernel's own: in its home each variant names
// which, by a form of `shaped!` of its own.)
homes! {
    Parse => parse,
    Layout => layout,
    ResourceLimit => resource_limit,
    NoModule => no_module,
    Scope => scope,
    ImplicitRequired => implicit_required,
    ImplicitNotDetermined => implicit_not_determined,
    CannotInfer => cannot_infer,
    ExpectedFunctionType => expected_function_type,
    ExpectedRecord => expected_record,
    ExpectedType => expected_type,
    ConstructorOfWrongType => constructor_of_wrong_type,
    TypeMismatch => type_mismatch,
    BoundaryMismatch => boundary_mismatch,
    LevelTooLarge => level_too_large,
    NumeralTooLarge => numeral_too_large,
    NotStrictlyPositive => not_strictly_positive,
    NotASignature => not_a_signature,
    NestedRecursion => nested_recursion,
    KernelRejected => kernel_rejected,
    DependsOnUnadmitted => depends_on_unadmitted,
    NotYetSupported => not_yet_supported,
    Unsupported => unsupported,
    NotExactSplit => not_exact_split,
    OverlappingClauses => overlapping_clauses,
    MissingCases => missing_cases,
    NotStructural => not_structural,
    ConstructorArity => constructor_arity,
    ExpectedDataType => expected_data_type,
    UnreachableClause => unreachable_clause,
    IndexEquationNotSolved => index_equation_not_solved,
    ClauseNotConfirmed => clause_not_confirmed,
    ScrutineeInCase => scrutinee_in_case,
    RewriteNoOccurrence => rewrite_no_occurrence,
    RewriteMotiveIllTyped => rewrite_motive_ill_typed,
    RewriteUndetermined => rewrite_undetermined,
    RewriteNeedsPath => rewrite_needs_path,
    RewriteIntoPretype => rewrite_into_pretype,
    TacticRefused => tactic_refused,
    NoProofFound => no_proof_found,
    Internal => internal,
}

pub mod any_tactic;
pub mod at_a_limit;
pub mod boundary_mismatch;
pub mod cannot_infer;
pub mod clause_not_confirmed;
pub mod clauses;
pub mod constructor_arity;
pub mod constructor_of_wrong_type;
pub mod depends_on_unadmitted;
pub mod expected_data_type;
pub mod expected_function_type;
pub mod expected_record;
pub mod expected_type;
pub mod implicit_not_determined;
pub mod implicit_required;
pub mod index_equation_not_solved;
pub mod internal;
pub mod kernel_rejected;
pub mod layout;
pub mod level_too_large;
pub mod matches;
mod matches_words;
pub mod missing_cases;
pub mod names;
pub mod nested_recursion;
pub mod no_module;
pub mod not_a_signature;
pub mod not_exact_split;
pub mod not_strictly_positive;
pub mod not_structural;
pub mod not_yet_supported;
pub mod numeral_too_large;
pub mod overlapping_clauses;
pub mod parse;
pub mod reason;
pub mod resource_limit;
pub mod rewrite_needs_path;
pub mod rewrite_no_occurrence;
pub mod scope;
pub mod scrutinee_in_case;
pub mod type_mismatch;
pub mod unreachable_clause;
pub mod unsupported;

/// The homes in which nothing is converted yet, each an empty enum `Finding` in a module of its own here. Whoever converts a kind's first place takes its line out, writes
/// `matter/<home>.rs`, and adds the `pub mod` line above: the public path stays.
macro_rules! stubs {
    ($($kind:ident => $home:ident),+ $(,)?) => {
        $(
            pub mod $home {
                shaped! {
                /// What is found. Nothing of this kind is converted yet.
                pub enum Finding in $kind {}
                }
            }
        )+
    };
}

stubs! {
    RewriteMotiveIllTyped => rewrite_motive_ill_typed,
    RewriteUndetermined => rewrite_undetermined,
    RewriteIntoPretype => rewrite_into_pretype,
    TacticRefused => tactic_refused,
    NoProofFound => no_proof_found,
}

#[cfg(test)]
mod tests;

/// [`crate::shaped!`]'s table of a home's variants: code, name, fields with their types as written.
pub type Variants = &'static [(
    &'static str,
    &'static str,
    &'static [(&'static str, &'static str)],
)];

/// No home's enum of findings is larger, in bytes: what is large goes into a `Box`. (The largest today is `NestedRecursion`'s, 120 bytes.)
pub const LARGEST_FINDING: usize = 128;

shaped! {
/// What was done to a message after it was made of its matter, as data: each is done again by [`Added::apply`], so that the audit can hold the message to it. Most add a clause; one
/// strengthens a hint; one takes hints back, which the matter still holds: whoever reads a matter reads these with it. A change that has no
/// variant here marks the message instead ([`crate::message::Message::since`]).
pub enum Added {
    /// The clause in front on where the refusal's two sides first differ as antt prints them: a mismatch's two types ([`crate::elab::error::ElabError::with_sides`]), or two values, two indices,
    /// or the two sides of a comparison that waited ([`crate::elab::error::ElabError::beginning_with_where_they_differ`]). It brings no new datum: it is made of the two alone, which are the
    /// finding's own. It speaks of antt's own print, so a front end that prints terms its own way leaves it out.
    WhereTheSidesDiffer {
        compared: Compared,
        one: Side,
        other: Side,
    },
    /// [`Added::WhereTheSidesDiffer`] of two VALUES, what a case gives at a face and what is required there: "as printed, the two values differ only where one has … (found) … and the other has …
    /// (required)" ([`begin_with_where_the_values_differ`]).
    WhereTheValuesDiffer {
        found: ShownTerm,
        required: ShownTerm,
    },
    /// [`Added::WhereTheSidesDiffer`] of two types that the message's cap has cut: the clause is made of the two printed further, where those show more than the two as they are quoted
    /// ([`crate::elab::error::ElabError::with_sides_that_part_further_on`]).
    WhereTheSidesDifferFurtherOn {
        expected: ShownTerm,
        actual: ShownTerm,
        /// `expected`, printed further than the message quotes it
        expected_further: ShownTerm,
        /// `actual`, likewise
        actual_further: ShownTerm,
    },
    /// The clause in front on what the two sides compute to, which the session makes after the task (`report::the_one_pair`, `report::the_two_whole`). Its two terms are new
    /// data: the refusal's own are the sides as they are quoted. It is noted only where the clause is those terms' own print; where it is made of their texts, cut or with calls
    /// shown, the message stays marked.
    WhatTheyCompute {
        compared: Compared,
        one: Computed,
        other: Computed,
        told: Told,
    },
    /// A trial run of the declaration with these definitions added to its `unfolding` line was refused no more. So each hint of the matter that advises to unfold all of them, and
    /// perhaps others, is borne out ([`reason::Clause::DoNotUnfold`], [`reason::Clause::WaitsOn`], [`reason::Clause::AbbreviationWithALine`], in any finding that holds a reason): it is no longer a hint that may not bear, and
    /// leads the message's lines. Printed as one string the message reads as before: only the order of its lines changes.
    ATrialBoreTheHintOut {
        /// What the run added to the line, in the order in which it was asked for. Each is spelled as the declaration's own line can write it, where antt knows such a name, else by
        /// its whole name (`report::Asked::written_as`). In a host's group it is the name as declared, and nothing has tested whether the host's text can write that.
        unfolded: Vec<NamedItem>,
    },
    /// The sentence in front of a declaration's first refusal, where such a run was refused no more and the refusal's own advice names no `unfolding` line.
    TheLineOfATrialThatPassed {
        /// the names on the run's line, as the file can write them
        line: Vec<NamedItem>,
    },
    /// The matter's hints on definitions that do not unfold, or that a type waits on, were taken out of the words again: all of them, or only the one on native operations, as `why` says.
    HintsOnUnfoldingDropped { why: WhyDropped },
    /// The aside on a refusal in the body of a case of an `elim x [ … ]`, where `x` is a variable, no motive is written, and the type that the body is checked against names `x`: with no motive
    /// that type stays as it is in every case ([`the_goal_names_what_is_matched_on`]).
    TheGoalNamesWhatIsMatchedOn {
        /// the variable, as the `elim` writes it
        matched: NamedItem,
    },
    /// The aside on a mismatch in the motive of an `elim … as`, where the motive is a λ that binds no more names than the scrutinee's type has indices, and holds no `elim` ([`a_motive_binds_the_indices_first`]).
    AMotiveBindsTheIndicesFirst {
        /// how many indices that type has
        indices: usize,
    },
    /// The aside on a refusal in a clause, or in a case of an `elim`, that stands for several cases ([`in_the_case`]).
    InOneOfTheCasesCovered {
        /// the case in which it was refused
        case: Box<crate::matter::matches::Skeleton>,
        /// it shows a part under a name that no text gave it
        unnamed_parts: bool,
    },
    /// The remark after a refusal of a tactic's run whose place is a set's name in a list of the call. It is about a member, whose name stands in no text: so the remark says what the
    /// set stands for there (`Elab::with_what_its_set_stands_for`).
    WhatTheSetStandsFor {
        set: Quoted,
        /// its first members, each as it is written where it is declared
        members: Vec<Quoted>,
        /// it has more members than those
        and_more: bool,
    },
    /// The line after a tactic's refusal that quotes a long type, or a long part of one, in which it has found nothing: that type computed, as a hole's goal is shown. The
    /// session makes it after the task, where it is much shorter than the type as stated and the quote has not given way to the same text. The line is antt's own print: a front end that prints terms its own way makes it from `computed`.
    WhatWasSearchedComputesTo { computed: ShownTerm },
    /// The advice after two types that differ in an instance argument which was looked up, and can be left to the types.
    AnInstanceWasLookedUp { binder: NamedItem, head: NamedItem },
    /// The advice at a pattern that is a bare name and does not fit its place: the name is a constructor's, and a variable may have been meant.
    TheNameIsAConstructor { name: NamedItem },
    /// The advice at an end of a path constructor's type `x ≡ y`, which may itself be a path: it is a λ, a definition, or a constructor without its dimensions.
    APathOfPathsIsASquare { declared: NamedItem },
    /// The advice, before any other, on a name that is not in scope: the `use` lines that would bring it ([`crate::session::tell_where_names_are`]).
    ALibraryHasTheName {
        /// as the file is to write it once a line is added
        name: NamedItem,
        /// the text spells it otherwise
        respelled: bool,
        /// a `use` line asks another module for it
        on_a_line: bool,
        /// the likeliest first
        lines: Vec<crate::message::Import>,
    },
    /// Of a refusal's two sides, one of them long, each that is much shorter when computed is shown so, as a hole's goal is, and a remark says so. A blank in it stays a blank. The clause in front on where
    /// the two differ as printed is made anew, of the two as they are now shown. The matter holds them as they were stated.
    LongSidesAreShownComputed {
        compared: Compared,
        /// the first side, as it is now shown
        one: Side,
        other: Side,
        /// those of the two that gave way, and the refusal's other long terms that did
        terms: Vec<ShownComputed>,
    },
    /// The clause in front on a side, computed, where [`Added::LongSidesAreShownComputed`] does not serve, as where the two would read alike. The clause is antt's own print.
    WhatALongSideComputesTo { is: SideIs, computed: ShownTerm },
    /// Long terms of a refusal are shown computed, as a hole's goal is, and a line says so. The matter holds them as they were stated.
    LongTermsAreShownComputed { terms: Vec<ShownComputed> },
    /// A clause after what was found, for each short term that the refusal quotes and that reads otherwise when computed, as a hole's goal is. The clauses are antt's own print.
    WhatShortTermsComputeTo { terms: Vec<ShownComputed> },
    /// A line after what was found: the `use` lines with which the terms read back as they are shown.
    NamesAsWithTheseLines { lines: Vec<crate::message::Import> },
    /// The clause after a refusal of a tactic or of the compiler of matches, on what its terms show and the text cannot name there: variables, or the constant of an `unfold … in`.
    WhatTheTextCannotName { said: crate::matter::reason::Reason },
    /// The hint after a mismatch or a tactic's refusal in a signature, on the definitions that it may wait on and that no other hint names.
    WhatASignatureMayWaitOn { said: crate::matter::reason::Reason },
    /// The sentence in front of a tactic's refusal, on the definitions that stand by their signatures under `--allow-holes` and whose bodies the declaration's check has asked for. Also in
    /// front of a mismatch whose sides are stuck on a definition that was refused.
    TheCallCouldNotComputeWith {
        definitions: Vec<NamedItem>,
        /// the body of one of them was refused; else they have holes
        refused: bool,
    },
    /// The sentence in front of a tactic's refusal, on an entry of its list that has a blank of which some fields are decided and others not.
    AnEntryLeavesFieldsOpen { entry: Quoted },
    /// The line under a refusal of a tactic that goes by the hypotheses, where the text around the call binds an explicit argument as `_`.
    AnArgumentIsBoundAsABlank,
    /// The line under a refusal of `grind`, on hypotheses of which its first search took no instance. It is no advice: such a hypothesis is often idle.
    HypothesesHadNoInstance { hypotheses: Vec<Quoted> },
    /// A line under the refusal of a `first_of`, on another of its calls, which stopped at a bound of its own: at this count, if it is one of `grind`'s (`too_deep`: at the depth of a case split).
    AnotherCallGaveUp { called: NamedItem, count: Option<crate::elab::forms::grind::told::Count>, too_deep: bool },
    /// The line under a call's refusal on definitions in its terms and types that an `unfolding` line would open.
    SealedHere { definitions: Vec<NamedItem> },
    /// The line under a refusal of `search` whose last search, which takes a function apart, was wanted and not made: others read the term, or the goal may hold data.
    AGuessWasHeldBack,
    /// The line under a refusal of a call whose `steps n` is below the default, where a last try was due.
    LastTriesWereLeftOut,
    /// The sentence in front of a call's refusal, on a blank or level that was left out outside the call and is still open: no tactic chooses it.
    WhatNoTacticChooses {
        what: NotYet,
        /// it may not bear on the refusal, and stands behind it
        behind: bool,
        /// none in a text that a host built
        at: Option<crate::message::Place>,
        /// none if the refusal's own advice has it
        edit: Option<NotYet>,
    },
    /// A note in brackets after a syntax error (`Parser::err_in` and its like).
    NotedByTheParser { note: crate::matter::parse::Note },
    /// A likely cause, which the scope checker puts after what the operator parser has found: where it has a sequence resolved (`Scoper::resolve_seq`), and where it comes back from a λ, `let` or
    /// `do` that ends one (`scope::noting_how_far_a_tail_reaches`).
    NotedByTheScopeChecker { note: crate::matter::scope::Note },
    /// The advice behind the refusal of a dotted name that may be meant for a module's whole path, where a line wants one kind of thing: a definition after `unfolding` or `unfold … in`, a record
    /// or a value on an `open` line (`Scoper::or_what_is_in_the_way`).
    OfAWholePath { path: Box<crate::matter::scope::WholePath> },
}
}

shaped! {
/// A term as a refusal's matter holds it, and as it reads computed ([`Added::LongTermsAreShownComputed`], [`Added::WhatShortTermsComputeTo`]).
pub struct ShownComputed {
    pub stated: ShownTerm,
    pub computed: ShownTerm,
}
}

shaped! {
/// Why hints on what does not unfold are taken out of a message.
pub enum WhyDropped {
    /// Computed as far as they go, the refusal's two sides mention no definition and no metavariable of a term (a level may be undetermined), and neither is stuck: nothing in them
    /// is left for an `unfolding` line to open.
    NothingWaits,
    /// Conversion found the two sides different at a pair that no `unfolding` line can change.
    NoLineCanHelp,
    /// The refusal waits on native operations alone, and the note under it says what to do about those.
    TheNoteSaysWhatToDo,
    /// Nothing, not even a native operation, was found to stand between the two sides, and neither side failed to compute (a side with a hole counts as it stands). Only the hint on native operations is taken out.
    NothingStandsBetween,
    /// A trial run with more unfolded got past the refusal. Only the hint on native operations is taken out.
    ATrialPassed,
}
}

shaped! {
/// What the two sides are that a refusal holds against each other.
pub enum Compared {
    /// two types
    Types,
    /// two indices of a data type
    Indices,
    /// two values of one type
    Values,
    /// the two sides of a comparison as the solver recorded them, be they types or values
    Sides,
}
}

shaped! {
/// Which of a refusal's two sides one is.
pub enum SideIs {
    /// what the place asks for
    Expected,
    /// what the text has
    Found,
    /// what a type requires on a face
    Required,
    /// the index that a constructor's target has
    OfTheConstructor,
    /// the index that the expected type has
    OfTheExpectedType,
    /// the tube, the face or the part at the error's place, of what is written under `former`
    ThisPartOf { former: crate::matter::clauses::Former },
    /// an earlier tube, face or part of the same
    EarlierPartOf { former: crate::matter::clauses::Former },
    /// the cap of a composition
    TheCap,
    /// what a recursive call's own index is (the matches specification, 11.8)
    OfTheCall,
    /// what the induction hypothesis has there
    OfTheHypothesis,
    /// a parameter of the type on which one function of a `mutual` block recurses (11.9)
    OfOneMember,
    /// the same parameter at another function of the block
    OfAnotherMember,
    /// a clause's left-hand side (13.7)
    LeftHandSide,
    /// its right-hand side
    RightHandSide,
    /// the left side of a comparison as the solver recorded it, which may be either of the two that the text compares
    Left,
    /// the right side of a comparison as the solver recorded it
    Right,
}
}

shaped! {
/// One side of a refusal, as the refusal quotes it.
pub struct Side {
    pub is: SideIs,
    /// the side, as the refusal's sentence shows it
    pub term: ShownTerm,
}
}

shaped! {
/// One side of a refusal, as the clause on what the two compute to tells it.
pub struct Computed {
    pub is: SideIs,
    /// what is told of it: see [`Told`]
    pub term: ShownTerm,
    /// The side was computed. Not so one that holds a hole or something undetermined, be it only a level: it is told as the refusal quotes it.
    pub computed: bool,
}
}

shaped! {
/// How much of the two computed sides is told.
pub enum Told {
    /// The two normal forms differ in one pair of parts alone, and the two terms are that pair. `places`: at how many places the sides have it.
    TheOnePair { places: usize },
    /// each term is its side's normal form, whole, or the side as it is quoted ([`Computed::computed`])
    Whole,
    /// as `Whole`, and the sentence shows these very terms ([`Added::LongSidesAreShownComputed`]), so the clause is left to the plain reading
    ByTheSentence,
}
}

impl Computed {
    pub(crate) fn of(is: SideIs, term: ShownTerm, computed: bool) -> Computed {
        Computed { is, term, computed }
    }
}

impl Compared {
    /// As the sentences have it: "the two types".
    pub(crate) fn words(&self) -> &'static str {
        match self {
            Compared::Types => "types",
            Compared::Indices => "indices",
            Compared::Values => "values",
            Compared::Sides => "sides",
        }
    }
}

fn show_computed(message: &mut crate::message::Message, terms: &[ShownComputed]) {
    for term in terms {
        message.show_instead(&term.stated.part(), &term.computed.part());
    }
}

/// The clause of [`Added::WhatALongSideComputesTo`].
pub(crate) fn a_long_side(is: &str, computed: &ShownTerm) -> String {
    let part = computed.part();
    let text = crate::message::antt_syntax::part(&part);
    format!("{} `{text}` ({is})", crate::report::AS_A_GOAL)
}

impl SideIs {
    /// As the sentences have it, in brackets after the side.
    pub(crate) fn words(&self) -> &'static str {
        use clauses::Former;
        match self {
            SideIs::Expected => "expected",
            SideIs::Found => "found",
            SideIs::Required => "required",
            SideIs::OfTheConstructor => "the constructor's",
            SideIs::OfTheExpectedType => "the expected type's",
            // (written out: `words` returns `&'static str`, and "this " before `Former::part`'s word would be built at run time)
            SideIs::ThisPartOf { former } => match former {
                Former::Hcom | Former::Com => "this tube",
                Former::System | Former::Subtype | Former::ExtensionType => "this face",
                Former::PartialElement => "this part",
            },
            SideIs::EarlierPartOf { former } => match former {
                Former::Hcom | Former::Com => "the earlier tube",
                Former::System | Former::Subtype | Former::ExtensionType => "the earlier face",
                Former::PartialElement => "the earlier part",
            },
            SideIs::TheCap => "the cap",
            SideIs::OfTheCall => "the call's",
            SideIs::OfTheHypothesis => "the hypothesis's",
            SideIs::OfOneMember => "one member's",
            SideIs::OfAnotherMember => "another member's",
            SideIs::LeftHandSide => "the left-hand side",
            SideIs::RightHandSide => "the right-hand side",
            SideIs::Left => "left",
            SideIs::Right => "right",
        }
    }
}

/// Puts [`crate::report::where_they_differ`]'s clause on two values, what was found first and then what is required, before what `message` found, if it has any. It is made of the two alone, so it
/// can be made again ([`Added::WhereTheValuesDiffer`]). (`ElabError::with_sides` says the same of a mismatch's two TYPES, the expected one first.)
pub(crate) fn begin_with_where_the_values_differ(
    message: &mut crate::message::Message,
    found: &crate::message::Part,
    required: &crate::message::Part,
) {
    let clause = |found: &str, required: &str| {
        crate::report::where_they_differ(
            Compared::Values.words(),
            (SideIs::Found.words(), found),
            (SideIs::Required.words(), required),
        )
    };
    // (as the sentence shows them, and as they read plainly)
    let spelled = |part| crate::message::antt_syntax::part(part).into_owned();
    let shown = clause(&spelled(found), &spelled(required));
    let plain = clause(&found.print().into_text(), &required.print().into_text());
    message.begin_as_printed(shown, plain);
}

/// The aside of [`Added::TheGoalNamesWhatIsMatchedOn`]; `x`: the variable as it is written. (Both remedies are followed, and the text then admitted, in
/// `tests::matches_words_of_texts::a_mismatch_in_a_case_whose_goal_names_what_is_matched_on_says_so`.)
pub(crate) fn the_goal_names_what_is_matched_on(x: &str) -> String {
    format!(
        "(The type that is expected here names `{x}`, which this `elim {x} [ … ]` matches on. With no motive that type stays as it is in every case: `{x}` is not replaced by the case's constructor. Write the motive, `elim {x} as (λ k. …) [ … ]`, or match on `{x}` by clauses.)"
    )
}

/// The aside of [`Added::AMotiveBindsTheIndicesFirst`].
pub(crate) fn a_motive_binds_the_indices_first(indices: usize) -> String {
    let (has, names) = match indices {
        1 => ("1 index".to_string(), "i".to_string()),
        n => {
            let names: Vec<String> = (1..=n).map(|k| format!("i{k}")).collect();
            (format!("{n} indices"), names.join(" "))
        }
    };
    format!(
        "(The type of what this `elim` matches on has {has}. A motive binds the indices first, then the value: `as (λ {names} x. …)`.)"
    )
}

/// The aside of [`Added::InOneOfTheCasesCovered`].
pub(crate) fn in_the_case(case: &matches::Skeleton, unnamed_parts: bool) -> String {
    let mut to = Wording::default();
    to.words("(A name or `_` on the left covers several cases, and this text is checked in each. This is the case `")
        .clause(case);
    to.words(match unnamed_parts {
        true => "`; to name its parts, write it as a case of its own.)",
        false => "`.)",
    });
    crate::message::antt_syntax::parts(&to.done().0)
}

impl Added {
    /// [`Added::WhatASignatureMayWaitOn`] of definitions that the module may unfold.
    pub(crate) fn what_a_signature_may_wait_on(named: Vec<NamedItem>) -> Added {
        let shut = |named| reason::Shut {
            named,
            block: Vec::new(),
        };
        let said = reason::Reason(vec![reason::Clause::DoNotUnfold {
            may_be_unfolded: named.iter().cloned().map(shut).collect(),
            a_trial_unfolds: named,
            in_a_body: false,
            native: Vec::new(),
            laws: None,
            barred: Vec::new(),
        }]);
        Added::WhatASignatureMayWaitOn { said }
    }

    /// Does it to `message`: the audit's replay.
    pub(crate) fn apply(&self, message: &mut crate::message::Message) {
        match self {
            Added::WhereTheSidesDiffer {
                compared,
                one,
                other,
            } => {
                let _ = crate::elab::error::begin_with_where_the_sides_differ(
                    message,
                    compared,
                    [(&one.is, &one.term.part()), (&other.is, &other.term.part())],
                );
            }
            Added::WhereTheValuesDiffer { found, required } => {
                begin_with_where_the_values_differ(message, &found.part(), &required.part());
            }
            Added::WhereTheSidesDifferFurtherOn {
                expected,
                actual,
                expected_further,
                actual_further,
            } => {
                let _ = crate::elab::error::begin_with_where_the_sides_differ_further_on(
                    message,
                    [&expected.part(), &actual.part()],
                    [&expected_further.part(), &actual_further.part()],
                );
            }
            Added::WhatTheyCompute {
                compared,
                one,
                other,
                told,
            } => {
                let (x, y) = (one.term.part(), other.term.part());
                let sides = ((one.is.words(), &x), (other.is.words(), &y));
                let said = match told {
                    Told::TheOnePair { places } => {
                        crate::report::the_one_pair(compared.words(), sides.0, sides.1, *places)
                    }
                    Told::Whole | Told::ByTheSentence => {
                        crate::report::the_two_whole(compared.words(), sides.0, sides.1)
                    }
                };
                // (after the clause on where the two differ as printed, if the message begins with one, even one since emptied; else in front)
                let first = message.begins_as_printed();
                let first = first.as_deref().unwrap_or_default();
                if let Told::ByTheSentence = told {
                    let plain: Vec<_> = said.as_slice().iter().map(|part| part.plain()).collect();
                    let plain = crate::message::antt_syntax::parts(&plain);
                    return message.add_to_the_plain_reading(first, &plain);
                }
                message.add_computed(first, said);
            }
            Added::ATrialBoreTheHintOut { unfolded } => {
                let unfolded: Vec<&str> = unfolded.iter().filter_map(NamedItem::whole).collect();
                message.a_trial_bore_the_hint_out(&unfolded);
            }
            Added::TheLineOfATrialThatPassed { line } => {
                let line = Wording::in_one_string(|to| {
                    to.words("write the line `unfolding ")
                        .list(line, " ", |to, it| _ = to.name(it))
                        .words("` under the signature, as its one such line: a trial run with it got past this refusal; ");
                });
                message.prepend(crate::message::Part::ToDo(line));
            }
            Added::WhatNoTacticChooses { what, behind, at, edit } => {
                let said = |it: &NotYet| crate::message::antt_syntax::parts(it.parts.as_slice());
                let place = |it: &crate::message::Place| crate::message::antt_syntax::part(&(*it).into()).into_owned();
                let at = at.as_ref().map_or(String::new(), |it| format!(" at {}", place(it)));
                let edit = edit.as_ref().map_or(String::new(), |it| format!(": {}", said(it)));
                let line = format!("write {}{at}, which no tactic chooses{edit}", said(what));
                match behind {
                    true => message.add_aside(&format!("(this may not bear on the refusal: {line})")),
                    false => message.prepend(crate::message::Part::ToDo(line + "; ")),
                }
            }
            Added::HintsOnUnfoldingDropped {
                why: WhyDropped::NothingStandsBetween | WhyDropped::ATrialPassed,
            } => message.drop_the_hint_on_native_operations(),
            Added::HintsOnUnfoldingDropped { .. } => message.drop_the_hints_on_unfolding(),
            Added::TheGoalNamesWhatIsMatchedOn { matched } => {
                message.add_aside(&the_goal_names_what_is_matched_on(matched.spelled()));
            }
            Added::AMotiveBindsTheIndicesFirst { indices } => {
                message.add_aside(&a_motive_binds_the_indices_first(*indices));
            }
            Added::InOneOfTheCasesCovered {
                case,
                unnamed_parts,
            } => message.add_aside(&in_the_case(case, *unnamed_parts)),
            Added::WhatTheSetStandsFor {
                set,
                members,
                and_more,
            } => {
                let text = |quoted: &Quoted| quoted.text().unwrap_or("…").to_string();
                let members = members.iter().map(text).collect();
                message.append(crate::elab::what_the_set_stands_for(
                    &text(set),
                    members,
                    *and_more,
                ));
            }
            Added::WhatWasSearchedComputesTo { computed } => {
                let part = computed.part();
                let text = crate::message::antt_syntax::part(&part);
                message.add_a_line(format!(
                    "\ncomputed, the type that was searched reads `{text}`"
                ));
            }
            Added::AnInstanceWasLookedUp { binder, head } => message.advise(format!(
                "`⦃{0}⦄` of `{1}` was looked up: to take what the types say, write `⦃{0} = _⦄`",
                binder.spelled(),
                head.spelled()
            )),
            Added::TheNameIsAConstructor { name } => message.advise(format!(
                "`{}` is a constructor, so a variable wants another name",
                name.spelled()
            )),
            Added::APathOfPathsIsASquare { declared } => message.advise_perhaps(format!(
                "if the two ends are paths `p` and `q` from `a` to `b`, this constructor is a square: write its extension type, `(k i : 𝕀) → {} … [ k = 0 ↦ p i | k = 1 ↦ q i | i = 0 ↦ a | i = 1 ↦ b ]`, with each face written out, and the point itself for `refl`",
                declared.spelled()
            )),
            Added::ALibraryHasTheName {
                name,
                respelled,
                on_a_line,
                lines,
            } => {
                let mut to = Wording::default();
                to.words("if you mean a library's `").name(name);
                to.words(match (on_a_line, respelled) {
                    (true, _) => "`, take the name off this line and add ",
                    (_, true) => "`, write that and add ",
                    _ => "`, add ",
                });
                for (k, line) in lines.iter().enumerate() {
                    let before = match (k, lines.len() - k) {
                        (0, _) => "`",
                        (_, 1) => " or `",
                        _ => ", `",
                    };
                    to.words(before).import(line).words("`");
                }
                message.advise_first(to.done().0);
            }
            Added::WhatALongSideComputesTo { is, computed } => {
                message.lead_with(a_long_side(is.words(), computed));
            }
            Added::LongSidesAreShownComputed {
                compared,
                one,
                other,
                terms,
            } => {
                let [x, y] = [one, other]
                    .map(|side| crate::message::antt_syntax::part(&side.term.part()).into_owned());
                message.begin_otherwise_as_printed(crate::report::where_they_differ(
                    compared.words(),
                    (one.is.words(), &x),
                    (other.is.words(), &y),
                ));
                let gave_way = |side: &&Side| terms.iter().any(|it| it.computed == side.term);
                let sides: Vec<_> = [one, other].into_iter().filter(gave_way).collect();
                let which = match sides[..] {
                    _ if sides.len() < terms.len() => "long terms are".to_string(),
                    [side] => format!("one side ({}) is", side.is.words()),
                    _ => format!("both {} are", compared.words()),
                };
                show_computed(message, terms);
                message.add_a_remark(format!(" — {which} shown computed, as a hole's goal is"));
            }
            Added::LongTermsAreShownComputed { terms } => {
                show_computed(message, terms);
                let line = "\nlong terms are shown computed here, as a hole's goal is";
                message.add_a_line(line.to_string());
            }
            Added::WhatShortTermsComputeTo { terms } => {
                for ShownComputed { stated, computed } in terms {
                    let [stated, computed] = [stated, computed]
                        .map(|term| crate::message::antt_syntax::part(&term.part()).into_owned());
                    if stated == computed {
                        continue;
                    }
                    let line = format!(" — computed, `{stated}` reads `{computed}`");
                    message.append(crate::message::Part::AsPrinted(line.clone()));
                    message.reads_plainly(line, String::new());
                }
            }
            Added::NamesAsWithTheseLines { lines } => {
                message.add_a_line(format!("\n({})", crate::report::to_paste(lines)));
            }
            Added::WhatTheTextCannotName { said } | Added::WhatASignatureMayWaitOn { said } => {
                let mut to = Wording::default();
                to.clause(said);
                for part in to.done().0 {
                    message.append(part);
                }
            }
            Added::TheCallCouldNotComputeWith {
                definitions,
                refused,
            } => {
                let line = Wording::in_one_string(|to| {
                    let (named, more) = definitions.split_at(definitions.len().min(3));
                    to.list(named, ", ", |to, it| _ = to.words("`").name(it).words("`"));
                    if !more.is_empty() {
                        to.words(" and ").number(more.len() as u64).words(" more");
                    }
                    to.words(match definitions.len() {
                        1 if *refused => " stands by its signature alone, since it was refused or left something undetermined, and does not compute: this refusal may go when that is mended; ",
                        _ if *refused => " stand by their signatures alone, since they have holes, were refused or left something undetermined, and do not compute: this refusal may go when that is mended; ",
                        1 => " stands by its signature alone, since it or its `mutual` block has holes, and does not compute: this refusal may go when they are filled; ",
                        _ => " stand by their signatures alone, since they or their `mutual` blocks have holes, and do not compute: this refusal may go when they are filled; ",
                    });
                });
                message.prepend(crate::message::Part::ToDo(line.clone()));
                // (the cache does not record whether a body has a hole or was refused, so a note that quotes the refusal leaves this out)
                message.reads_plainly(line, String::new());
            }
            Added::AnEntryLeavesFieldsOpen { entry } => {
                message.prepend(crate::message::Part::ToDo(format!(
                    "write out the record or tuple left blank in `{}`: some of its fields stay open, so the entry is a lemma about all their values, not one fact; ",
                    entry.text().unwrap_or("…")
                )));
            }
            Added::AnArgumentIsBoundAsABlank => message.add_a_line(
                "\nthis tactic doesn't see an argument bound as `_`. If it's a hypothesis that the goal needs, name it".into(),
            ),
            Added::HypothesesHadNoInstance { hypotheses } => {
                message.add_a_line(Wording::in_one_string(|to| {
                    to.words("\nthe first search took no instance of ")
                        .list(hypotheses, ", ", |to, it| _ = to.words("`").quoted(it).words("`"))
                        .words(" (if the goal needs one, list it with its arguments)");
                }));
            }
            Added::AnotherCallGaveUp { called, count, too_deep } => {
                message.add_a_line(Wording::in_one_string(|to| {
                    to.words("\nalso tried: `").name(called).words("` stopped at ");
                    match count {
                        Some(it) => it.word(to.words("its own limit of "), (called, *too_deep), None),
                        None => to.words("a limit of its own; call it alone to see which"),
                    };
                }));
            }
            Added::SealedHere { definitions } => {
                message.add_a_line(Wording::in_one_string(|to| {
                    to.words("\nthese don't unfold here, and an `unfolding` line may name them: ")
                        .list(definitions, ", ", |to, it| _ = to.words("`").name(it).words("`"));
                }));
            }
            Added::AGuessWasHeldBack => message.add_a_line(
                "\n`search` did not guess a function here, since others read this term or the goal may hold data: if the proof needs one, state the law as a lemma of its own, or apply it by hand".into(),
            ),
            Added::LastTriesWereLeftOut => message.add_a_line(
                "\nthis call's `steps n` is below the default, so it left out its last tries: take `steps` off to have them made".into(),
            ),
            Added::NotedByTheParser { note } => message.append(crate::parse::note_in_words(note)),
            Added::NotedByTheScopeChecker { note } => {
                message.append(Wording::in_one_string(|to| note.word(to)));
            }
            Added::OfAWholePath { path } => message.advise(Wording::said_by(&**path)),
        }
    }
}

/// What can be said in words: an enum of findings, or a clause of one.
pub trait Worded {
    /// Says it. Pure and repeatable: it reads its own fields and nothing else, so that an audit can say it again and hold the result to what was printed.
    fn word(&self, to: &mut Wording);
}

/// A type that [`crate::shaped!`] declares with fields.
pub trait Shaped {
    /// The variant's name in Rust; of a struct, the type's. A finding's may change: what is promised of it is [`Found::code`]. A clause's form is shown by the report, hyphened, as
    /// `"form"` (`report::matter_json`): so to rename one changes the report, and wants a notice. It is pinned when the enums are closed, and not before.
    fn variant(&self) -> &'static str;
    /// Whether the type is an enum, which has forms, be it one so far: not so a struct, of which the report writes no `"form"`.
    fn has_forms(&self) -> bool {
        true
    }
    /// each field of the variant, by its name, in the order in which they are declared
    fn fields(&self, each: &mut dyn FnMut(&'static str, &dyn Datum));
}

/// A kind's enum of findings.
pub trait Found: Worded + Shaped {
    /// The kind of an error that is made of it: its home. (An error's kind is a field of its own, which later code may set otherwise:
    /// [`crate::elab::error::ElabError::reclassed`].)
    fn kind(&self) -> crate::elab::error::ElabErrorKind;
    /// The variant's name for a caller and for tools: unique over all homes and over what antt's own tactics find, and never renamed. (A plug-in's tactic: its author sees to that among the
    /// plug-in's own codes. Nothing holds them apart from another plug-in's.)
    fn code(&self) -> &'static str;
}

/// What a tactic's code finds: a value of an enum that the tactic's crate declares by [`crate::shaped!`]'s form `pub enum Name of a tactic { … }`, which writes all of this; its author writes
/// [`Worded`] alone. antt's own tactics declare theirs so too, as each is converted.
pub trait OfATactic:
    Found
    + Datum
    + std::any::Any
    + std::fmt::Debug
    + Send
    + Sync
    + std::panic::UnwindSafe
    + std::panic::RefUnwindSafe
{
    /// What sort of failure it is.
    fn class(&self) -> Class;
    /// Of one type, and equal.
    fn same_as(&self, other: &dyn OfATactic) -> bool;
    fn boxed(&self) -> Box<dyn OfATactic>;
    /// The name of its type and then itself, for a refusal that is kept (`crate::wire`).
    #[doc(hidden)]
    fn put_named(&self, _to: &mut crate::wire::Out) -> Option<()> {
        None
    }
}

/// What sort of failure a tactic's is, whichever tactic's: what a caller can act on without knowing the tactic. It promises nothing of the finding's fields.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum Class {
    /// It searched, and there is no proof, instance or occurrence.
    NothingFound,
    /// It stopped at a bound: that is no finding that there is no proof. (The error is a refusal all the same: [`crate::elab::error::ElabError::at_a_limit`], which speaks of the run's limits, is
    /// false of it.)
    BoundMet,
    /// An entry of its list, or the equation that it was given, cannot be used.
    EntryUnusable,
    /// The call, or the goal that it stands at, is not of the form that the tactic takes.
    CallIllFormed,
    /// Something that it goes by is not determined yet. Told by [`crate::tactic::At::told_anew`], which holds the elaborator's refusal and keeps the unknown that it names, so that the call can
    /// wait.
    NotDeterminedYet,
    /// It built a term, and the kernel refuses that.
    KernelRefusedWhatWasBuilt,
    /// What it would have to do is not supported yet.
    NotYetSupported,
    /// The tactic gave words alone (`No::in_words`), so nothing says what sort of failure it is. An author should not state this of a finding; nothing stops one.
    NotSaid,
}

impl Class {
    /// as the report writes it
    pub fn name(self) -> &'static str {
        match self {
            Class::NothingFound => "nothing-found",
            Class::BoundMet => "bound-met",
            Class::EntryUnusable => "entry-unusable",
            Class::CallIllFormed => "call-ill-formed",
            Class::NotDeterminedYet => "not-determined-yet",
            Class::KernelRefusedWhatWasBuilt => "kernel-refused-what-was-built",
            Class::NotYetSupported => "not-yet-supported",
            Class::NotSaid => "not-said",
        }
    }
}

/// The kinds of error that a tactic's finding may be of. What says that a limit was met, that the kernel refused or that another declaration failed is the elaborator's alone to say: such a
/// kind is no variant here, so a finding that names one does not compile. A new tactic wants the first two alone: the others are the kinds under which antt's own tactics have refused since
/// before there were classes, and no error's kind is to move.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum KindOfATactics {
    /// if no other fits
    TacticRefused,
    /// it searched, and found nothing
    NoProofFound,
    /// what was to be rewritten has no instance of the equation's side
    RewriteNoOccurrence,
    /// the kernel refuses what a rewriting built
    RewriteMotiveIllTyped,
    /// something that a rewriting goes by is not determined yet
    RewriteUndetermined,
    /// what a rewriting was given, or its goal, is no path
    RewriteNeedsPath,
    /// what was to be rewritten is a pretype
    RewriteIntoPretype,
    /// what it would have to do is not supported yet
    NotYetSupported,
    /// a term is not of the type that the tactic needs it to have
    TypeMismatch,
    /// nothing supplies a type that the tactic needs
    CannotInfer,
}

impl KindOfATactics {
    pub const fn kind(self) -> crate::elab::error::ElabErrorKind {
        use crate::elab::error::ElabErrorKind as Kind;
        match self {
            KindOfATactics::TacticRefused => Kind::TacticRefused,
            KindOfATactics::NoProofFound => Kind::NoProofFound,
            KindOfATactics::RewriteNoOccurrence => Kind::RewriteNoOccurrence,
            KindOfATactics::RewriteMotiveIllTyped => Kind::RewriteMotiveIllTyped,
            KindOfATactics::RewriteUndetermined => Kind::RewriteUndetermined,
            KindOfATactics::RewriteNeedsPath => Kind::RewriteNeedsPath,
            KindOfATactics::RewriteIntoPretype => Kind::RewriteIntoPretype,
            KindOfATactics::NotYetSupported => Kind::NotYetSupported,
            KindOfATactics::TypeMismatch => Kind::TypeMismatch,
            KindOfATactics::CannotInfer => Kind::CannotInfer,
        }
    }
}

// (antt carries errors between threads and across `catch_unwind`: a `Box<dyn OfATactic>` has these four only because the trait asks them of every tactic's enum)
const _: () = {
    const fn carried<T: Send + Sync + std::panic::UnwindSafe + std::panic::RefUnwindSafe>() {}
    carried::<Matter>();
    carried::<crate::message::Message>();
    carried::<crate::elab::error::ElabError>();
};

/// What a tactic's own code found, with whose call it was ([`Matter::ByATactic`]).
///
/// ONE ROAD LEADS HERE FROM ANOTHER CRATE, [`crate::tactic::At::found`], with its second form [`crate::tactic::At::told_anew`]: this type has no public maker, and a tactic's enum does not turn into a [`Matter`]:
///
/// ```compile_fail,E0277
/// antt_elab::shaped! {
/// /// What it finds.
/// pub enum Failure of a tactic {
///     /// Nothing.
///     Nothing = "nothing" in TacticRefused, NothingFound,
/// }
/// }
/// impl antt_elab::matter::Worded for Failure {
///     fn word(&self, to: &mut antt_elab::matter::Wording) {
///         to.words("nothing");
///     }
/// }
/// let _ = antt_elab::elab::error::ElabError::of(antt_elab::span::Span::default(), Failure::Nothing);
/// ```
#[derive(Debug)]
pub struct ByATactic {
    tactic: Option<NamedItem>,
    found: Box<dyn OfATactic>,
}

impl ByATactic {
    /// FOR [`Matter::of_a_tactic`] ALONE. Whose call it was is not known to the code that finds: the elaborator says it ([`ByATactic::in_the_call_of`]).
    fn of(finding: impl OfATactic) -> ByATactic {
        ByATactic {
            tactic: None,
            found: Box::new(finding),
        }
    }

    /// Says whose call it was, unless that is said already: an inner call's finding stays the inner call's.
    pub(crate) fn in_the_call_of(&mut self, tactic: impl FnOnce() -> NamedItem) {
        self.tactic.get_or_insert_with(tactic);
    }

    /// The tactic that was called, by the name that the module which exports it has for it. It has no whole name: what elaboration may read of a row does not say which module declared it.
    /// `None` where no run said whose call it was: the finding was told anew inside its own run ([`crate::elab::error::ElabError::told_anew`]), or was made outside a run. A finding that is told
    /// anew after its run keeps its name.
    pub fn tactic(&self) -> Option<&NamedItem> {
        self.tactic.as_ref()
    }

    pub fn class(&self) -> Class {
        self.found.class()
    }

    /// What was found, for whoever does not know its type: its code, its kind, its fields by name ([`Shaped::fields`]).
    pub fn finding(&self) -> &dyn OfATactic {
        &*self.found
    }

    /// What was found, as the enum of the code that found it. `None`: it is of another type. (antt's tactics share code: what `rw` fails on may be of `simp`'s file.)
    pub fn as_a<T: OfATactic>(&self) -> Option<&T> {
        (&*self.found as &dyn std::any::Any).downcast_ref()
    }
}

impl Clone for ByATactic {
    fn clone(&self) -> ByATactic {
        ByATactic {
            tactic: self.tactic.clone(),
            found: self.found.boxed(),
        }
    }
}

impl PartialEq for ByATactic {
    fn eq(&self, other: &ByATactic) -> bool {
        self.tactic == other.tactic && self.found.same_as(&*other.found)
    }
}

impl Eq for ByATactic {}

/// What antt's own tactics find is read back. A plug-in's enum is not known here.
impl crate::wire::Wire for ByATactic {
    fn put(&self, to: &mut crate::wire::Out) -> Option<()> {
        self.tactic.put(to)?;
        self.found.put_named(to)
    }

    fn take(from: &mut crate::wire::In<'_>) -> Option<ByATactic> {
        let tactic = crate::wire::Wire::take(from)?;
        let name: Box<str> = crate::wire::Wire::take(from)?;
        macro_rules! one_of {
            ($($finding:ty),+) => {$(
                if *name == *std::any::type_name::<$finding>() {
                    let found = Box::new(<$finding as crate::wire::Wire>::take(from)?);
                    return Some(ByATactic { tactic, found });
                }
            )+};
        }
        one_of!(
            any_tactic::Finding,
            crate::elab::forms::Finding,
            crate::elab::forms::cc::Finding,
            crate::elab::forms::grind::told::Finding,
            crate::elab::forms::grw::Finding,
            crate::elab::forms::omega::Finding,
            crate::elab::forms::rw::Finding,
            crate::elab::forms::simp::Finding
        );
        None
    }
}

/// What a field of a variant may be: none holds a handle into a session, and none is a plain string. This file and [`crate::shaped!`] alone are to say what is one. It is an ordinary
/// public trait, so the compiler does not hold that: a test over the files under `matter/` does (`tests::only_matter_rs_says_what_a_datum_is`), which a determined hand can get
/// round, and which does not look outside that folder.
pub trait Datum {
    /// Of what a tactic hands over.
    fn of_part(_part: &Part, _by: &mut dyn Makes) -> Option<Self>
    where
        Self: Sized,
    {
        None
    }

    fn data(&self) -> Data<'_>;

    /// FOR [`crate::message::Message::spell_the_imports`] ALONE, which says why a line is spelled late. Spells each `use` line, and each refusal of a path, that the datum holds at whatever
    /// depth, for the text whose own scope is `scope`. [`crate::shaped!`] writes it for the types that it declares, field by field, so that no field is forgotten. The body that is provided is
    /// for a datum that can hold neither.
    #[doc(hidden)]
    fn spell_the_imports<'s>(&mut self, _scope: &dyn Fn() -> &'s crate::message::OwnScope) {}
}

/// A field, for code that walks any variant: the report's JSON, the audit of an error, a count.
#[non_exhaustive]
pub enum Data<'a> {
    Name(&'a NamedItem),
    /// a part of an operator's name
    NamePart(&'a NamePart),
    Quoted(&'a Quoted),
    Term(&'a ShownTerm),
    Number(u64),
    /// a whole number that may be negative, or wider than 64 bits: a value in a tactic's arithmetic
    Signed(i128),
    Flag(bool),
    /// a place in the text, or a host's ticket, that the words do not print
    Span(crate::span::Span),
    /// a place that the words print, with its line and column
    Place(crate::message::Place),
    /// a line that the message advises to add to the file
    Import(&'a crate::message::Import),
    /// why a module cannot be had
    ImportRefused(&'a crate::message::ImportRefused),
    /// a module that bars a path of the text, and why the file cannot have it
    NotHad(&'a crate::message::NotHad),
    Level(&'a ShownLevel),
    /// a metavariable's name as the message shows it
    Meta(&'a MetaName),
    Limit(crate::elab::error::Limit),
    /// the kind of a refusal of the kernel's
    KernelsKind(antt_terms::ErrorKind),
    /// a limit that a task met, with its figures
    LimitMet(crate::elab::error::LimitMet),
    /// a piece of syntax, as a declaration in Rust spells it
    Declared(DeclaredSyntax),
    /// a file's path, as the run saw it
    Path(&'a FilePath),
    /// a syntax that a file's header imports
    Syntax(&'a ImportedSyntax),
    /// the token at which a stretch of antt text inside a plug-in's syntax is to end
    EndingToken(&'a EndingToken),
    /// a sentence that a tactic gave in words alone
    WordsOfATactic(&'a WordsOfATactic),
    /// nothing there
    Absent,
    /// a clause that is not converted yet
    NotYet(&'a NotYet),
    /// another message, whole
    Held(&'a HeldMessage),
    Many(Vec<&'a dyn Datum>),
    Shaped(&'a dyn Shaped),
}

/// Another message, whole, which a finding holds: a refusal that is told anew, as antt's own fault ([`crate::elab::error::ElabError::told_anew`]) or as a tactic's failure
/// ([`crate::tactic::At::told_anew`]), with words around it; or a refusal that another refusal quotes ([`crate::elab::error::ElabError::held`]). It has its words as they stood, with
/// its advice and all else that a message holds, and its own matter, entries and marks, where it had any ([`crate::message::Message::matter`]).
///
/// TWO LEVELS AND NO MORE: a message whose own matter holds a message in its turn is held with its words alone ([`HeldMessage::of`]). So a matter's depth is bounded, however often a refusal is told anew.
/// That rests on the field's being private, so that the one maker fills it (`tools/recursion-audit/allowed.txt` leans on it):
///
/// ```compile_fail,E0603
/// let kind = antt_elab::elab::error::ElabErrorKind::Internal;
/// let _ = antt_elab::matter::HeldMessage(Box::new((kind, antt_elab::message::Message::default())));
/// ```
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct HeldMessage(Box<(crate::elab::error::ElabErrorKind, crate::message::Message)>);

impl HeldMessage {
    /// The one maker: of an error's kind and its message. [`crate::elab::error::ElabError::told_anew`] and [`crate::elab::error::ElabError::held`] make an error's message a finding's field by it; so does
    /// `names.rs`, of a refusal of a name that is no error yet.
    pub(crate) fn of(
        kind: crate::elab::error::ElabErrorKind,
        mut message: crate::message::Message,
    ) -> HeldMessage {
        /// Whether a message is held somewhere in `datum`. (With fuel, as every walk over the declared types has; where it runs out the answer is yes: the message then loses its matter, and
        /// the depth stays bounded.)
