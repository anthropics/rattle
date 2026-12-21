// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a name is not made, or not minted at a place (`crate::names`): what [`crate::names::NotAName`] and [`crate::names::NameRefused`] hold. It is no kind's home: where such a refusal becomes an
//! error it is the datum of [`super::scope::Finding::NameRefused`]. Most of these are told to the author of a front end, who handed antt a string or a place; the sentences say so.

use super::parse::Token;
use super::{HeldMessage, Quoted, Worded, Wording};
use crate::token::Rw;

shaped! {
/// Why a string is no name, or why a name is not minted at a place.
pub enum WhyNoName {
    /// The anchor of a name that stands in no text is no place of the table's.
    AnchorIsNoPlace {
        /// the name, in its canonical spelling
        name: Quoted,
        anchor: GivenAsAnAnchor,
        fault: FaultOfAnAnchor,
    },
    /// An atom of an operator that is made of pieces is read, by itself, as something else than a name.
    AtomOfAnOperatorIsNoName {
        atom: Quoted,
        /// what the pieces spell
        operator: Quoted,
        read_alone_as: ReadAlone,
    },
    /// The string is held to be a canonical spelling. As an operator's it would hold an atom that is read, by itself, as something else than a name.
    CanonicalSpellingWouldHoldNoName {
        spelling: Quoted,
        atom: Quoted,
        read_alone_as: ReadAlone,
    },
    /// The string is empty.
    Empty,
    /// The string is a name as a text writes it, escaped, where the name itself was to be handed over.
    HandedOverEscaped { text: Quoted },
    /// The characters that were handed over as one atom hold a `«`, a `»` or a `◌`.
    HoldsAMarkOfTheEscape { characters: Quoted },
    /// In a word that is to bind an operator's name, holes and parts do not alternate.
    HolesAndPartsDoNotAlternate { name: Quoted },
    /// A name was made at this place before, and it was another.
    MadeOtherwiseBefore { before: Quoted, now: Quoted },
    /// antt reads more than one word in the string.
    MoreThanOneWord { text: Quoted },
    /// The string is held to be a canonical spelling, and what its pieces would make is no name.
    NoCanonicalSpelling {
        spelling: Quoted,
        /// The refusal of what the pieces would make: a message whose matter is `name-refused` in its turn; or its words alone, where that refusal holds the lexer's ([`HeldMessage`] goes two levels deep
        /// and no more). (Held as a message, and not as a `WhyNoName`, so that the type does not hold itself.)
        why: HeldMessage,
    },
    /// antt's lexer refuses the string.
    NotLexed {
        text: Quoted,
        /// The lexer's refusal. In words alone where it names a place: that is a place of the string that was handed over, which nobody is to look up in a module's text.
        refused: HeldMessage,
    },
    /// antt reads nothing in the string but space or a comment.
    NothingButSpaceOrAComment { text: Quoted },
    /// The place lies outside the use of syntax that the plug-in was called for.
    OutsideTheUseInHand {
        start: u32,
        end: u32,
        /// where the use begins
        use_start: u32,
        /// where it ends
        use_end: u32,
    },
    /// A part of a word that is to bind an operator's name is read, by itself, as something else than a name.
    PartIsNoName {
        name: Quoted,
        part: Quoted,
        read_alone_as: ReadAlone,
    },
    /// The pieces that were handed over do not alternate between holes and atoms, or have none of the one or of the other.
    PiecesDoNotAlternate {
        /// what the pieces spell
        spelled: Quoted,
    },
    /// The text at the place that was given for a name is not the name's characters.
    PlaceHoldsOtherText {
        /// the name, in its canonical spelling
        name: Quoted,
        there: Quoted,
    },
    /// The place that was given for a name is no piece of the text.
    PlaceIsNoPieceOfTheText {
        /// the name, in its canonical spelling
        name: Quoted,
        start: u32,
        end: u32,
    },
    /// antt reads the string as one token that is no name.
    ReadAs { text: Quoted, token: Token },
    /// antt reads the string as one reserved word: one that no escape makes a name of (`deriving`), or any, with space or a comment around it.
    ReservedWord { text: Quoted, word: Rw },
    /// There is a space or a comment around the name.
    SpaceOrACommentAround { text: Quoted },
    /// The string is `_`.
    Underscore,
    /// The string is a name only as an atom's characters: a text writes that name otherwise.
    WrittenOtherwiseInAText {
        text: Quoted,
        /// how a text writes the atom of these characters
        written: Quoted,
    },
}
}

shaped! {
/// What a word is read as where it stands by itself, if not as a name.
pub enum ReadAlone {
    /// A hole: it begins with `?`.
    Hole,
    /// A numeral that is ill made.
    MalformedNumeral,
    /// A numeral.
    Numeral,
    /// A reserved word.
    ReservedWord { word: Rw },
    /// The start of a comment: it begins with `--`.
    StartOfAComment,
}
}

shaped! {
/// What was given as the anchor of a name that stands in no text. (In numbers, and not as a place: it is refused because it is none, so nobody is to look it up in the text.)
pub enum GivenAsAnAnchor {
    /// A range of the text, in bytes.
    Bytes { start: u32, end: u32 },
    /// A ticket, by its number.
    Ticket { number: u32 },
}
}

shaped! {
/// What is wrong with the anchor of a name that stands in no text.
pub enum FaultOfAnAnchor {
    /// It is a range that does not start and end between characters.
    NotBetweenCharacters,
    /// It is a ticket, and the table has given out no such one.
    NoTicketOfTheTable,
    /// It is a range that lies outside the text.
    OutsideTheText {
        /// so many bytes the text has
        bytes: usize,
    },
}
}

fn ticked(to: &mut Wording, text: &Quoted) {
    to.words("`").quoted(text).words("`");
}

impl Worded for ReadAlone {
    fn word(&self, to: &mut Wording) {
        to.words(match self {
            ReadAlone::Hole => "a hole",
            ReadAlone::MalformedNumeral => "a malformed numeral",
            ReadAlone::Numeral => "a numeral",
            ReadAlone::StartOfAComment => "the start of a comment",
            ReadAlone::ReservedWord { word } => match word {
                Rw::Do => "a reserved word (it opens a `do` block)",
                Rw::Unfold => "a reserved word (it opens the form `unfold f in e`)",
                Rw::Ruleset => "a reserved word (it declares a named list of lemmas)",
                Rw::Package => "a reserved word (it stands only before a module's whole path, `package.lib.M.x`, and there it stands for the libraries themselves)",
                _ => "a reserved word",
            },
        });
    }
}

impl Worded for WhyNoName {
    fn word(&self, to: &mut Wording) {
        match self {
