// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A second reading of descent. antt compiles a function's clauses to eliminators, so whatever it
//! admits is total, and each written clause is checked to hold of it. Neither shows that
//! the clauses DETERMINE the function: of `f zero = zero`, `f (suc n) = f (suc (suc n))` every clause
//! holds for more than one function. They determine it if they cover, which
//! `coverage_second_reading` reads, and if the recursive calls descend, which is the clause compiler's
//! word alone (`crates/antt-matches/src/rec.rs`). This test reads descent a second time, from the parsed
//! and scoped source and the data declarations, with code that shares nothing with the compiler. It
//! is still not the kernel's word: the two readings would have to fail alike.
//!
//! THE PROPERTY. There is a well-founded order on argument vectors in which every recursive call
//! written in a clause, of the function or of one declared with it, is smaller than the clause's
//! left-hand side, for all values of the clause's variables at which that side is well typed. (The
//! clauses have nothing to determine at others.)
//!
//! THE READING is size-change termination (Lee, Jones and Ben-Amram, "The size-change principle for
//! program termination", POPL 2001) with finer program points and variables than the paper's.
//! - A *point* is a clause. A clause whose whole body is `elim [ … ]` matches the next argument, so each
//!   of its cases is a point with one more pattern, and a hypothesis that a case names, `c (x → h)`, is
//!   a call at `x` that keeps the arguments before it (at an indexed data type one of those may be the
//!   index, and the call counts as not read) and says nothing of those after. A `λ {x}.` at the head
//!   of a body stands for the pattern `{x}`.
//! - A *place* of a point is a position in its patterns: an argument, or a field or component beneath
//!   one. Places are the variables of the graphs. Which argument a pattern or a call's argument
//!   stands at is read as antt reads it: the k-th written without braces, or the implicit of that name
//!   after k of those. Where the written signature does not settle that (two such implicits), and at a
//!   `_` after a `[φ]`, nothing is laid against anything ([`descent::Slot`]).
//! - The *size* of a value `c v̄` is the successor of the least upper bound of the sizes of those `vᵢ`
//!   that *count*: the fields whose type is, or is a function type ending in, a data type of `c`'s own
//!   declaration. A function's size is the least upper bound of its values' sizes, a formal
//!   composition's the successor of that of its cap's and tubes', and a formal coercion's the successor
//!   of that of what it coerces. A native literal abbreviates a closed constructor term, is convertible with
//!   it and is matched as it is: it has that term's size. Anything
//!   else has size 0. Sizes are ordinals, since a data type's values are well-founded trees.
//! - A match on an indexed data type makes things equal. Every place has a *declared type*: an
//!   argument's stands in the written signature, a field's in its constructor's declaration, a
//!   component's in the `×` type; its variables stand for the patterns at the earlier places, and a data
//!   type's parameters for what the type around gives them. Where the declared type is visibly a data type
//!   applied, and the pattern is a constructor of it that is no path constructor, each index of the
//!   constructor's declared result equals the index that the declared type has there. These are the
//!   point's *index equations* ([`descent::indices`]). A side of one is read as far as it is visibly a
//!   place, a constructor that is no path constructor on all its explicit fields (which of several of one
//!   name: by the data type declared there), or a tuple. An argument or field for which no pattern is
//!   written is a *hidden* value. So is a variable that the function's signature takes from outside (a
//!   parameter of a `mod _` block, a variable of the clause around a `where` block): one hidden value
//!   for each such variable. So is anything else that stands in a side (a definition applied, a numeral, a
//!   λ, a variable applied, a type, a path constructor, a dimension, an implicit field that a constructor
//!   there leaves out; and, inside a data declaration, a parameter of the `mod _` block that the
//!   declaration stands in, which each use from outside gives anew), EACH OCCURRENCE A HIDDEN VALUE OF ITS
//!   OWN. Nothing is evaluated but a declared type that is a definition of one clause whose patterns are
//!   all variables, applied to what the clause takes: it is replaced by its body (up to eight such, one inside
//!   another).
//! - *An implicit argument that a call leaves out,* or an argument for which it writes `_`, is read off the written types, where they show it. The function called declares some
//!   other argument that the call writes at a data type applied, `D … n …`, with the blank argument's bare name `n` among `D`'s explicit
//!   arguments (nothing is unfolded). And the term written there visibly has the type `D … t …`: it is a constructor that is no path
//!   constructor, on all its explicit fields, whose declared result is that; or a function of the same text, on all its explicit arguments,
//!   whose written signature ends so; or a variable that a pattern of the point binds, whose argument or field is declared so; each
//!   read with its fields or arguments set to the terms that are written. Then the call's argument at `n` is `t`, if all of `t` is read ([`descent::Walk::left_out`]). WHY: antt admits a function
//!   only if the kernel types the term that it makes of the call, however antt came by the blank argument. In that term the written
//!   argument stands at `D … v …`, where `v` is what stands at `n`, and has the type `D … t …`. So the two types are convertible, which
//!   two applications of one data type are only argument by argument. So `v` and `t` are convertible, and have one size.
//! - The point's patterns are *refined* by what follows from its equations by symmetry, transitivity, and
//!   the injectivity of such constructors and of tuples. EQUAL: places found equal hold one value. BELOW:
//!   where a value is found equal to a constructor form, the form's fields that count are smaller than
//!   it, as a pattern's are. ALIKE: of two values found equal to forms of one constructor, the first is at
//!   most as large as the second if it is so at every field that counts. Where the equations ask a
//!   constructor to be another, or a value to hold itself or be smaller than itself, no value matches, and
//!   nothing is made of any of them: the point is read as it is written. (No value enters such a point, so
//!   any verdict on it is sound. Read as written, a call in it that does not descend makes the function RED
//!   if antt admits it.)
//!   A name may stand for constructors of several data types, and which is meant is not always read, in a
//!   form or in a call's term. Such a name is read only if all of them have as many explicit fields, of which
//!   the same count, and an implicit field that two of them have counts in both or in neither (`fields_of`
//!   in descent.rs); of an implicit field that counts and that only some of them have, nothing is said unless
//!   both sides show it. A size goes by the fields that count, so BELOW, ALIKE and "the pattern's own
//!   constructor" below hold whichever is meant.
//!   Nothing is taken from the equations of another point, not even of the point called; from an `elim`
//!   expression that has a scrutinee; or, in a `where` block, from the clause around it.
//! - For each call and each point of the function called there is a *graph*, unless a constructor in
//!   the call's arguments stands against another in the point's patterns. It has an arc from a place
//!   of the caller to a place of the point called, marked ≤ or <, where the text shows that the value
//!   at the second is at most as large as, or smaller than, the value at the first: the same
//!   variable; a variable bound beneath the place through fields that count, by the patterns or by
//!   the cases of an `elim` expression; such a field applied; the pattern's own constructor with ≤ at
//!   every field that counts; a part, reached through fields that count, of any of these. The patterns
//!   meant are the caller's as refined.
//! - The graphs are closed under composition. The calls descend if every composite from a point to
//!   itself that equals its own square has an arc < from some place to the same place.
//!
//! WHY IT IS SOUND. Suppose calls could follow one another for ever. Each step enters a point with
//! values that match its patterns, and makes a call that enters the next; the graph of that call and
//! point exists, because values that match do not clash, and each of its arcs holds of the sizes at
//! the two steps. By the paper's theorem on the closure (Ramsey's theorem, applied to the composites)
//! the test above gives a thread of arcs through the steps with infinitely many marked <: an infinite
//! descent of ordinals. So "is reached by calls from" is the order wanted. Nothing rests on which fields are
//! said to count, or on the order in which the compiler splits; leaving out the fields that
//! do not count only lets more arcs be marked ≤. Whole arguments as variables, or functions as
//! points, justify less than antt admits: strikes.rs has the programs.
//!
//! THE REFINEMENT RESTS ON TYPES, and nothing else here does. (Types in a context that is consistent: under
//! a face that is false all terms are equal, and there is nothing to determine.) A chain of calls that starts at well-typed
//! arguments stays at such: a clause's body is elaborated at the signature, in the clause's context, and
//! that it is well typed is the type checker's word and the kernel's, not the clause compiler's. Let a step
//! enter a point whose pattern at some place is the constructor `c`. The value there is `c v̄`. Its type is
//! the declared type at the values of the earlier places, `D p̄ ī`. By inversion of typing it is also
//! `D p̄ j̄`, where `j̄` are the declared indices at `v̄`. So the two types are judgmentally equal (through the
//! definitions unfolded, without which the pattern would not be well typed), and since `D` is a type
//! former, so are `ī` and `j̄`. Judgmental equality is an equivalence. Two equal constructor forms have equal fields,
//! unless one may compute, as only a path constructor's may. Equal tuples have equal components. So whatever is derived
//! holds judgmentally of the values at every entry, and a hidden value, which stands for some value, only
//! loses equations. Lastly, VALUES THAT ARE JUDGMENTALLY EQUAL HAVE ONE SIZE: a size is read off a value's weak head
//! normal form and then off its fields', a literal's off the constructor form that a match takes it for. (ARGUED:
//! no arc is read off a numeral. It is no pattern, is not read in a call, and is a hidden value in an equation. So
//! a literal needs only a size that obeys the laws used here, and its term's does.) The reading leaned on that before in one way: a variable of the
//! caller's patterns is written in a call, the point called meets what it evaluates to, and "the same
//! variable" is marked ≤. It leans on it newly for two places of ONE point, which no evaluation
//! joins, only the typing above. BELOW and ALIKE then hold by the definition of size. The rows of a graph at places
//! found equal are the same, so composition and the test are as they were, and an arc < from a place to one
//! found equal to it comes with an arc < from that one to itself: the equations of the point called are not needed.
//!
//! WHAT IT SAYS. GREEN: the calls descend. Where the test on the graphs fails it is made again without
//! the calls that were not read whole (an argument holds a definition applied, a numeral, a blank, a
//! path constructor applied, …). Leaving a call out only takes graphs away. So if the test still fails,
//! the way round that it found is made of calls read whole, and the function is RED if antt admits it.
//! If it now passes, the failure rested on a call of which antt, which evaluates, may know more, and
//! the function is counted UNDECIDED under the reason, never guessed. A call is left out in the same way if
//! it is made from a point whose index equations are not read whole: a side holds a term that is not read, or
//! a variable of the clause around a `where` block; the point has more than 128 values (places, hidden values, the
//! forms and tuples in the sides; those found equal counted once), when it is also read as it is written;
//! the declared type is not read where a constructor of an indexed data type is matched, or it is not read which
//! constructor is meant; an equation is passed over, because it sets a form against one whose constructor is not
//! read, a path constructor's form or a tuple, or sets tuples of unequal length against each other.
//! There antt may know of more that is equal. What the text leaves open counts
//! as read, and stands for any value at all: a variable bound by a λ, an argument left out, the open
//! hole of a section, a hypothesis's name; and so do an argument that is a function, applied, and, in a
//! function of a `where` block, a variable of the clause that the block belongs to. (Such a function
//! sees neither that clause's function nor those declared with it, so its recursion is all its own.)
//! One argument left out is NOT read: an implicit one that the written types do not show as above and that the clause entered matches on,
//! if type checking may still decide it. That is: the written type of an argument that the call writes, or the type of the call itself, names it
//! (the result type, and the type of an explicit argument that the call does not write).
//! antt works such a one out by type checking the call.
//! antt itself is asked only about the functions that would be RED.
//!
//! WHAT IT TAKES FROM antt's CHECK OF DATA DECLARATIONS. That a data type's indices all stand in the written
//! telescope of its declaration, and that its parameters are the same in every constructor's result: "an
//! indexed data type" and "its parameters" above are read off the text so. Of a declaration that is
//! otherwise this reading may say "descends" where nothing does. antt refused the two that were tried
//! (`data D : Pred`, where `Pred` abbreviates `ℕ → Type 0`: ExpectedType; a parameter that a constructor's
//! field gives anew: NotASignature); that it refuses every such declaration is not shown here.
//!
//! WHAT IT DOES NOT SEE. Conversion: an argument kept or made smaller only up to evaluation is
//! undecided, and so is what a match makes equal only up to evaluation. Calls in a signature. A hypothesis named in a clause's pattern, `(x → h)`, which antt
//! refuses: undecided. At a higher inductive type a value is a weak head normal form: a path
//! constructor at an end of its dimension is none, it computes to its face, so a clause for it is
//! entered at other dimensions only. For the same reason a path constructor applied in a call is never
//! read as a constructor. Of formal compositions, and of the formal coercions that an indexed data type has
//! besides, the clauses say nothing and the eliminator decides, so
//! what descent gives there is uniqueness up to a path. And it justifies less than ends: a size is a
//! height and no count, so a rotation of a tree is not justified.
//!
//! HOW THE TEST IS TESTED. strikes.rs and red_team.rs: small programs that must be found to loop, beside
//! programs that must not; made_equal.rs: the same for the index equations, each program that descends read
//! again without them, when it must loop. Mutants: in every function that descends, each call's arguments are
//! altered ([`descent::Group::mutants`]) and the function read again; the counts are printed. A search
//! ([`descent::search`]): for every group of functions that descends, mutants too, small arguments are
//! tried for a way by calls back to themselves; one found fails the test. (Its values are untyped: it enters a
//! point only with values of which the point's index equations can hold, which it decides by code of its own.) Two looks from another side that no
//! call was passed over ([`descent::Group::overlooked`], [`spelled_in_its_bodies`]). The mutants and the search
//! are for the repository's own trees. On a directory named in the environment the reading alone is run: on
//! one file the search had not ended after twelve minutes. So there a wrong "descends"
//! is caught by nothing but the two looks for a call passed over.
//!
//! The trees: the repository's `lib`, `bench`, `port/*`, `fixtures/surface/{accept,reject}`, and every
//! directory named in the environment variable `ANTT_DESCENT_TREES` (colon-separated). To ask about
//! files of one's own: `ANTT_DESCENT_EACH=dir:dir` reads those directories ALONE and prints the verdict on
//! each function on a line that begins `EACH`, and such a line for whatever it does not read. With `ANTT_DESCENT_LIST` set, the mutants of the repository's
//! trees that still descend are listed. Every count is printed per tree in words, and once more as JSON on
//! the line that begins `DESCENT-JSON`.
//!
//! `read.rs` and the declarations of `decide.rs` are `coverage_second_reading`'s: antt's parser and scope
//! checker driven by names alone, and the table of data declarations. `descent.rs` decides.

#[allow(dead_code)]
#[path = "../coverage_second_reading/decide.rs"]
mod decide;
mod descent;
mod made_equal;
#[allow(dead_code)]
#[path = "../coverage_second_reading/read.rs"]
mod read;
mod red_team;
mod strikes;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

use antt_elab::project::{ModuleRef, PROJECT_FILE, Project};
use antt_elab::session::{self, CheckOptions, ProjectModules, Status};
use antt_elab::span::Span;

use descent::search::Found;
use descent::{FunctionId, MutantKind, Verdict, Why, groups};
use read::{Module, Reader};

/// How many functions of the repository's own trees are undecided, by reason, in the order of [`Why`].
/// A reason that no function has is left out.
const UNDECIDED: &[(Why, usize)] = &[
    (Why::NamesAHypothesis, 2),
    (Why::Conversion, 13),
    (Why::Blank, 11),
    // (fixtures in which only typing the call decides what it leaves out)
    (Why::ImplicitLeftOut, 36),
    (Why::PathConstructor, 16),
    (Why::OtherTerm, 6),
    (Why::ImplicitNotToldApart, 1),
    (Why::FieldsLeftOut, 1),
];

/// The declarations of the repository's own trees that are not read, each as its text and its name, in byte order. No text
/// is left unread as a whole. (A fragment that is no module of a library, as a port's overrides are, is not handed to this
/// reading: antt checks none.) The declarations: those of the reject
/// fixtures that the scope checker refuses (each member of a `mutual` block counts).
///
/// A list and not a count: two changes that each raise one number merge without a conflict into a number that is wrong.
const NOT_READ: &[&str] = &[
    "axioms/AnAxiomInAMutualBlock.antt: f",
    "axioms/AnAxiomInAMutualBlock.antt: g",
    "axioms/AnAxiomTakesNoClauses.antt: f",
    "clauses/HelperNamedLikeAFunctionOfItsMutualBlock.antt: sF",
    "clauses/HelperNamedLikeAFunctionOfItsMutualBlock.antt: sT",
    "clauses/NumeralInPattern.antt: f",
    "clauses/SignatureNameNotInScope.antt: keep",
    "clauses/WhereHelperOfAnotherMember.antt: ge",
    "clauses/WhereHelperOfAnotherMember.antt: gf",
    "clauses/WhereLaterHelperNotInScope.antt: f",
    "clauses/WhereOuterNotInScope.antt: loop",
    "core/ANamePartAfterALambdaIsItsBodys.antt: wrong",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: above_a_declaration",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: above_an_open",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: in_a_case",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: in_a_clause",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: own",
    "core/APartBesideAPatternAbbrevOrATakenName.antt: signed",
    "core/APreludeNameAboveTheFilesOwn.antt: bad",
    "core/ASigmaBindersOperatorHasNoFixityInItsBody.antt: bad",
    "core/AWordThatIsADefinitionAndAPartOfAnOperator.antt: bad",
    "core/AWordThatIsAVariableAndAPartOfALaterOperator.antt: bad",
    "core/AxiomNotImported.antt: em",
    "core/DoNeedsTheNameItStandsFor.antt: wrong",
    "core/DoNestedActionNeedsTheNameItStandsFor.antt: wrong",
    "core/DoNestedActionOutsideADo.antt: wrong",
    "core/DoNestedActionUnderABinder.antt: wrong",
    "core/DoSemicolonEndsALambda.antt: wrong",
    "core/EscapedPartOfAnOperatorBound.antt: bad",
    "core/NameWithAPartThatIsNoName.antt: and◌elim◌left",
    "core/NotInScope.antt: oops",
    "core/SimpSetInAMutualBlock.antt: S",
    "core/SimpSetInAMutualBlock.antt: even",
    "core/SimpSetInAMutualBlock.antt: odd",
    "core/UnderscoresInADeclarationMakeNoOperator.antt: _+_",
    "core/UnderscoresInAPrefixUseNameNoOperator.antt: bad",
    "core/UnderscoresInASectionNameNoOperator.antt: bad",
    "cubical/DeadComponentNamesNothingInScope.antt: dead",
    "opaque/ABlockThatUnfoldsItsOwnMember.antt: fE",
    "opaque/ABlockThatUnfoldsItsOwnMember.antt: fO",
    "opaque/ABundleIsNoTerm.antt: x",
    "opaque/AMarkOnAMemberOfAMutualBlock.antt: bE",
    "opaque/AMarkOnAMemberOfAMutualBlock.antt: bO",
    "opaque/AMarkOnAMutualBlockOfData.antt: P",
    "opaque/AMarkOnAMutualBlockOfData.antt: Q",
    "opaque/APublicBundleShowsWhatItOpens.antt: k",
    "opaque/AnUnfoldableAbbreviationBlockWithNoLine.antt: gE",
    "opaque/AnUnfoldableAbbreviationBlockWithNoLine.antt: gO",
    "opaque/AnUnfoldingLineUnderAMembersSignature.antt: dE",
    "opaque/AnUnfoldingLineUnderAMembersSignature.antt: dO",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: above_an_open",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: in_its_block",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: in_its_clause",
    "opaque/UnfoldOfANameThatIsTakenHere.antt: in_its_signature",
    "records/AWordThatIsALabelAndAPartOfAnOperator.antt: bad",
    "records/AnOpenedFieldBringsNames.antt: by_the_rings_fixities",
    "records/AnnotatedPatternNamesItsOwnPart.antt: f",
    "records/ElimOnTt.antt: el",
    "records/FieldNamedLikeModuleParameter.antt: Magma",
    "records/LabelTwiceInARecordType.antt: a",
    "records/OpenClash.antt: ◌∙◌",
    "records/OpenHidesNothing.antt: M",
    "records/RecordPatternHoldsAConstructor.antt: f",
    "records/RecordPatternNamesAFieldTwice.antt: f",
    "signatures/ModuleParameterRebound.antt: thrice",
];

/// How many functions of the reject fixtures loop by this reading and are not admitted by antt either.
/// In the other trees of the repository, which other gates hold admitted whole, there is to be none.
const REFUSED_TOO: usize = 20;

/// At least so many functions are read in the repository's trees, and at least so many descend in each tree listed: set
/// just under the figures, so that no part of a tree drops out of sight unseen.
const READ_AT_LEAST: usize = 27_400;
const DESCEND_AT_LEAST: &[(&str, usize)] = &[
    ("lib", 770),
    ("bench", 43),
    ("fixtures/surface/accept", 405),
    ("port/cubical", 155),
    ("port/seplogic", 28),
    ("port/collections", 16),
];

/// A function in which the reading finds a way round with nothing smaller: RED if antt admits it.
pub struct Candidate {
    pub place: String,
    pub path: Option<PathBuf>,
    /// where the name of the declaration stands under which antt reports the function
    pub owner: Span,
    pub way: String,
}

/// What was read in one tree.
#[derive(Default)]
pub struct Tally {
    pub read: usize,
    pub no_calls: usize,
    pub descends: usize,
    /// per reason: how many, and the first one's place
    pub undecided: BTreeMap<Why, (usize, String)>,
    pub loops: Vec<Candidate>,
    /// of `loops`, those that antt admits
    pub red: Vec<String>,
    /// … those that it does not, each with what it says of the declaration instead
    pub refused_by_antt_too: Vec<String>,
    /// … and those of whose declaration it gave no report: the test fails
    pub no_report: Vec<String>,
    /// texts that the parser or the scope checker stopped on, and declarations that the scope
    /// checker refused: nothing of them is read
    pub stopped: Vec<String>,
    pub unscoped: Vec<String>,
    pub panicked: Vec<String>,
    /// How sharp the reading is on this tree's own code: of every function that descends, each
    /// mutant ([`descent::Group::mutants`]) was read: per kind, how many then loop, are undecided,
    /// still descend.
    pub mutants: BTreeMap<MutantKind, [usize; 3]>,
    /// Of the groups of functions and the mutants that descend: how many were searched for a
    /// counterexample among small values ([`descent::search`]), in how many of those the search left
    /// something out, and the counterexamples.
    pub searched: usize,
    pub searched_in_part: usize,
    pub refuted: Vec<String>,
    /// of the mutants that loop, those in which the search finds a way round as well
    pub loops_seen: usize,
    /// the mutants that still descend
    pub still_descend: Vec<String>,
    /// functions in which a recursive call seems to have been passed over
    /// ([`descent::Group::overlooked`], [`spelled_in_its_bodies`])
    pub overlooked: Vec<String>,
    /// under `ANTT_DESCENT_EACH`: the verdict on each function, a line each
    pub each: Vec<String>,
}

impl Tally {
    fn add(&mut self, other: Tally) {
        self.read += other.read;
        self.no_calls += other.no_calls;
        self.descends += other.descends;
        // (the example is the least, so that it does not depend on which job ended first)
        for (why, (n, example)) in other.undecided {
            let mine = self.undecided.entry(why).or_insert((0, example.clone()));
            mine.0 += n;
            mine.1 = example.min(std::mem::take(&mut mine.1));
        }
        self.loops.extend(other.loops);
        self.red.extend(other.red);
        self.refused_by_antt_too.extend(other.refused_by_antt_too);
        self.no_report.extend(other.no_report);
        self.stopped.extend(other.stopped);
        self.unscoped.extend(other.unscoped);
        self.panicked.extend(other.panicked);
        for (kind, counts) in other.mutants {
            let mine = self.mutants.entry(kind).or_default();
            (0..3).for_each(|k| mine[k] += counts[k]);
        }
        self.searched += other.searched;
        self.searched_in_part += other.searched_in_part;
        self.refuted.extend(other.refuted);
        self.loops_seen += other.loops_seen;
        self.still_descend.extend(other.still_descend);
        self.overlooked.extend(other.overlooked);
        self.each.extend(other.each);
    }

    /// `probed`: as for [`read_text`].
    fn lines(&self, tree: &str, probed: bool) -> String {
        let undecided: usize = self.undecided.values().map(|(n, _)| n).sum();
        let mut lines = format!(
            "DESCENT {tree}: {} function(s) by clauses: {} without a recursive call, {} descend, {undecided} undecided, {} RED ({} more that antt refuses too); not read: {} text(s), {} declaration(s)",
            self.read,
            self.no_calls,
            self.descends,
            self.red.len(),
            self.refused_by_antt_too.len(),
            self.stopped.len(),
            self.unscoped.len(),
        );
        for (why, (n, example)) in &self.undecided {
            lines.push_str(&format!(
                "\n      undecided {n}: {} (e.g. {example})",
                why.words()
            ));
        }
        for (kind, [loops, undecided, descends]) in &self.mutants {
            lines.push_str(&format!(
                "\n      mutants, {}: {loops} loop, {undecided} undecided, {descends} still descend",
                kind.words()
            ));
        }
        lines.push_str(&match probed {
            true => format!(
                "\n      searched for a counterexample: {} (in part: {}), found: {}; of the mutants that loop it sees {}",
                self.searched,
                self.searched_in_part,
                self.refuted.len(),
                self.loops_seen
            ),
            false => "\n      NOT searched for a counterexample, no mutants: a directory named in ANTT_DESCENT_TREES or ANTT_DESCENT_EACH".to_string(),
        });
        for first in [&self.stopped, &self.unscoped]
            .into_iter()
            .filter_map(|v| v.first())
        {
            lines.push_str(&format!("\n      not read, e.g. {first}"));
        }
        lines
    }

    fn json(&self, probed: bool) -> serde_json::Value {
        let undecided: serde_json::Map<String, serde_json::Value> = (self.undecided.iter())
            .map(|(why, (n, _))| (format!("{why:?}"), (*n).into()))
            .collect();
        let mutants: serde_json::Map<String, serde_json::Value> = (self.mutants.iter())
            .map(|(kind, counts)| (format!("{kind:?}"), counts.to_vec().into()))
            .collect();
        serde_json::json!({
            "read": self.read,
            "no_calls": self.no_calls,
            "descends": self.descends,
            "undecided": undecided,
            "red": self.red.len(),
            "refused_by_antt_too": self.refused_by_antt_too.len(),
            "texts_not_read": self.stopped.len(),
            "declarations_not_read": self.unscoped.len(),
            "probed": probed,
            "mutants_loop_undecided_descend": mutants,
            "searched": self.searched,
            "searched_in_part": self.searched_in_part,
            "counterexamples": self.refuted.len(),
            "looping_mutants_the_search_sees": self.loops_seen,
        })
    }
}

/// Read every function of one text. `probed`: the reading is itself tested on it, by the search and the mutants.
pub fn read_text(
    tally: &mut Tally,
    reader: &Reader,
    shown: &str,
    path: Option<&Path>,
    module: &Module,
    each: bool,
    probed: bool,
) {
    if let Some(why) = &module.stopped {
        tally.stopped.push(format!("{shown}: {why}"));
        if each {
            tally.each.push(format!(
                "EACH {shown}: the rest of the text: not read: {why}"
            ));
        }
    }
    for (name, _, why) in &module.unscoped {
        tally.unscoped.push(format!("{shown}: {name} ({why})"));
        if each {
            tally
                .each
                .push(format!("EACH {shown}: {name}: not read: {why}"));
        }
    }
    let mut mutants: BTreeMap<MutantKind, [usize; 3]> = BTreeMap::new();
    let (mut loops_seen, mut still) = (0, Vec::new());
    for group in groups(&reader.prog, &module.functions) {
        for f in &group.overlooked {
            let name = f.of(&module.functions).spelled();
            tally.overlooked.push(format!(
                "{shown}: {name}: a call that the walk did not come by"
            ));
        }
        let verdicts = group.decide(&module.functions, &group.calls);
        // where all of a group descends, no small arguments may lead back to themselves
        let first = group.functions[0].of(&module.functions).spelled();
        let mut search =
            |verdicts: &BTreeMap<FunctionId, Verdict>, calls: &[descent::Call], what: &str| {
                let fine = |v: &Verdict| matches!(v, Verdict::Descends | Verdict::NoCalls);
                if !probed
                    || !verdicts.values().all(fine)
                    || !verdicts.values().any(|v| *v == Verdict::Descends)
                {
                    return;
