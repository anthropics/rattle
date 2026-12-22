








                            .number(*bytes as u64)
                            .words(" bytes");
                        .number(u64::from(*end)),
                        .number(u64::from(*start))
                        .words(", bytes ")
                        .words("..")
                        to.words(", does not start and end between characters");
                        to.words(", is none that the table has given out");
                        to.words(", lies outside the source text of ")
                        to.words(", ticket ").number(u64::from(*number))
                        to.words(", which is built in and needs no import")
                    " is not a usable name: in an operator name holes `◌` and name parts alternate",
                    .clause(&ReadAlone::ReservedWord { word: *word });
                    .clause(read_alone_as)
                    .clause(read_alone_as)
                    .clause(token);
                    .number(u64::from(*end))
                    .number(u64::from(*end))
                    .number(u64::from(*start))
                    .number(u64::from(*start))
                    .number(u64::from(*use_end))
                    .number(u64::from(*use_start))
                    .what_it_found(why);
                    .words(" lie outside the use of syntax that the plug-in was called for, bytes ")
                    .words(", and a plug-in reads and names nothing there");
                    .words(", is not a piece of the source text that starts and ends between characters (a bug in the front end)");
                    .words("..")
                    .words("..")
                    .words("..")
                    .words("; choose another atom");
                    .words("; in a name `◌` marks an argument place and each part between those places must itself be a name: rename it");
                    _ => to.words(", which is ").clause(read_alone_as),
                    FaultOfAnAnchor::NotBetweenCharacters => {
                    FaultOfAnAnchor::NoTicketOfTheTable => {
                    FaultOfAnAnchor::OutsideTheText { bytes } => {
                    GivenAsAnAnchor::Bytes { start, end } => to
                    GivenAsAnAnchor::Ticket { number } => {
                    ReadAlone::ReservedWord { word } if !word.is_wordlike() => {
                    }
                    }
                    }
                    }
                    }
                );
                _ => "a reserved word",
                anchor,
                atom,
                atom,
                end,
                fault,
                match anchor {
                match fault {
                match read_alone_as {
                name,
                name,
                operator,
                part,
                read_alone_as,
                read_alone_as,
                read_alone_as,
                Rw::Do => "a reserved word (it opens a `do` block)",
                Rw::Package => "a reserved word (it stands only before a module's whole path, `package.lib.M.x`, and there it stands for the libraries themselves)",
                Rw::Ruleset => "a reserved word (it declares a named list of lemmas)",
                Rw::Unfold => "a reserved word (it opens the form `unfold f in e`)",
                spelling,
                start,
                ticked(to, atom);
                ticked(to, atom);
                ticked(to, before);
                ticked(to, characters);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, name);
                ticked(to, now);
                ticked(to, operator);
                ticked(to, part);
                ticked(to, spelled);
                ticked(to, spelling);
                ticked(to, spelling);
                ticked(to, text);
                ticked(to, text);
                ticked(to, text);
                ticked(to, text);
                ticked(to, text);
                ticked(to, text);
                ticked(to, text);
                ticked(to, text);
                ticked(to, there);
                ticked(to, written);
                to.words(
                to.words(" before, and now as ");
                to.words(" cannot be a name in antt: antt reads it as ")
                to.words(" cannot be a name in antt: it is ")
                to.words(" cannot be an atom of the operator ");
                to.words(" has the part ");
                to.words(" holds a `«`, a `»` or a `◌`: an atom is handed over as its characters, and no atom holds one of those");
                to.words(" is a name as antt's text writes it, escaped: hand over the name itself, without the `«` and `»`");
                to.words(" is no name's canonical spelling: ")
                to.words(" is no name: it would hold ");
                to.words(" is not a name as antt's text writes one: there it is written ");
                to.words(" is not a name in antt: ").what_it_found(refused);
                to.words(" is not a name in antt: antt reads nothing there but space or a comment (`--` begins one)");
                to.words(" is not exactly one name in antt: antt reads more than one word there");
                to.words(" is not exactly one name in antt: there is a space or a comment around the name");
                to.words(" reads ");
                to.words(", bytes ")
                to.words(", which is ")
                to.words(": a bug in the front end");
                to.words(": a name's place must hold the name's characters, with or without `«` and `»` around an atom (a bug in the front end)");
                to.words(": in a name that is made of pieces, holes and atoms alternate, with at least one of each; a name with no hole is one atom (`Name::atom`)");
                to.words(": it is ")
                to.words(": one place has one name");
                to.words("; for the atom of these characters, `Name::atom`");
                to.words("`_` is not a name in antt: it marks a binder that has no name");
                to.words("a name cannot be empty");
                to.words("bytes ")
                to.words("the anchor of the name ");
                to.words("the name ");
                to.words("the name at this place was made as ");
                to.words("the pieces spell ");
                to.words("the place given for ");
                to.words("the source text at the place given for ");
                use_end,
                use_start,
                }
                };
                };
            ReadAlone::Hole => "a hole",
            ReadAlone::MalformedNumeral => "a malformed numeral",
            ReadAlone::Numeral => "a numeral",
            ReadAlone::ReservedWord { word } => match word {
            ReadAlone::StartOfAComment => "the start of a comment",
            WhyNoName::AnchorIsNoPlace {
            WhyNoName::AtomOfAnOperatorIsNoName {
            WhyNoName::CanonicalSpellingWouldHoldNoName {
            WhyNoName::Empty => {
            WhyNoName::HandedOverEscaped { text } => {
            WhyNoName::HoldsAMarkOfTheEscape { characters } => {
            WhyNoName::HolesAndPartsDoNotAlternate { name } => {
            WhyNoName::MadeOtherwiseBefore { before, now } => {
            WhyNoName::MoreThanOneWord { text } => {
            WhyNoName::NoCanonicalSpelling { spelling, why } => {
            WhyNoName::NothingButSpaceOrAComment { text } => {
            WhyNoName::NotLexed { text, refused } => {
            WhyNoName::OutsideTheUseInHand {
            WhyNoName::PartIsNoName {
            WhyNoName::PiecesDoNotAlternate { spelled } => {
            WhyNoName::PlaceHoldsOtherText { name, there } => {
            WhyNoName::PlaceIsNoPieceOfTheText { name, start, end } => {
            WhyNoName::ReadAs { text, token } => {
            WhyNoName::ReservedWord { text, word } => {
            WhyNoName::SpaceOrACommentAround { text } => {
            WhyNoName::Underscore => {
            WhyNoName::WrittenOtherwiseInAText { text, written } => {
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
            } => {
            } => {
            } => {
            } => {
            } => {
            },
        /// and no more). (Held as a message, and not as a `WhyNoName`, so that the type does not hold itself.)
        /// how a text writes the atom of these characters
        /// so many bytes the text has
        /// The lexer's refusal. In words alone where it names a place: that is a place of the string that was handed over, which nobody is to look up in a module's text.
        /// the name, in its canonical spelling
        /// the name, in its canonical spelling
        /// the name, in its canonical spelling
        /// The refusal of what the pieces would make: a message whose matter is `name-refused` in its turn; or its words alone, where that refusal holds the lexer's ([`HeldMessage`] goes two levels deep
        /// what the pieces spell
        /// what the pieces spell
        /// where it ends
        /// where the use begins
        anchor: GivenAsAnAnchor,
        atom: Quoted,
        atom: Quoted,
        bytes: usize,
        end: u32,
        end: u32,
        fault: FaultOfAnAnchor,
        match self {
        name: Quoted,
        name: Quoted,
        name: Quoted,
        name: Quoted,
        operator: Quoted,
        part: Quoted,
        read_alone_as: ReadAlone,
        read_alone_as: ReadAlone,
        read_alone_as: ReadAlone,
        refused: HeldMessage,
        spelled: Quoted,
        spelling: Quoted,
        spelling: Quoted,
        start: u32,
        start: u32,
        text: Quoted,
        text: Quoted,
        there: Quoted,
        to.words(match self {
        use_end: u32,
        use_start: u32,
        why: HeldMessage,
        written: Quoted,
        }
        });
    /// A hole: it begins with `?`.
    /// A name was made at this place before, and it was another.
    /// A numeral that is ill made.
    /// A numeral.
    /// A part of a word that is to bind an operator's name is read, by itself, as something else than a name.
    /// A range of the text, in bytes.
    /// A reserved word.
    /// A ticket, by its number.
    /// An atom of an operator that is made of pieces is read, by itself, as something else than a name.
    /// antt reads more than one word in the string.
    /// antt reads nothing in the string but space or a comment.
    /// antt reads the string as one reserved word: one that no escape makes a name of (`deriving`), or any, with space or a comment around it.
    /// antt reads the string as one token that is no name.
    /// antt's lexer refuses the string.
    /// In a word that is to bind an operator's name, holes and parts do not alternate.
    /// It is a range that does not start and end between characters.
    /// It is a range that lies outside the text.
    /// It is a ticket, and the table has given out no such one.
    /// The anchor of a name that stands in no text is no place of the table's.
    /// The characters that were handed over as one atom hold a `«`, a `»` or a `◌`.
    /// The pieces that were handed over do not alternate between holes and atoms, or have none of the one or of the other.
    /// The place lies outside the use of syntax that the plug-in was called for.
    /// The place that was given for a name is no piece of the text.
    /// The start of a comment: it begins with `--`.
    /// The string is `_`.
    /// The string is a name as a text writes it, escaped, where the name itself was to be handed over.
    /// The string is a name only as an atom's characters: a text writes that name otherwise.
    /// The string is empty.
    /// The string is held to be a canonical spelling, and what its pieces would make is no name.
    /// The string is held to be a canonical spelling. As an operator's it would hold an atom that is read, by itself, as something else than a name.
    /// The text at the place that was given for a name is not the name's characters.
    /// There is a space or a comment around the name.
    AnchorIsNoPlace {
    AtomOfAnOperatorIsNoName {
    Bytes { start: u32, end: u32 },
    CanonicalSpellingWouldHoldNoName {
    Empty,
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    HandedOverEscaped { text: Quoted },
    HoldsAMarkOfTheEscape { characters: Quoted },
    Hole,
    HolesAndPartsDoNotAlternate { name: Quoted },
    MadeOtherwiseBefore { before: Quoted, now: Quoted },
    MalformedNumeral,
    MoreThanOneWord { text: Quoted },
    NoCanonicalSpelling {
    NotBetweenCharacters,
    NothingButSpaceOrAComment { text: Quoted },
    NoTicketOfTheTable,
    NotLexed {
    Numeral,
    OutsideTheText {
    OutsideTheUseInHand {
    PartIsNoName {
    PiecesDoNotAlternate {
    PlaceHoldsOtherText {
    PlaceIsNoPieceOfTheText {
    ReadAs { text: Quoted, token: Token },
    ReservedWord { text: Quoted, word: Rw },
    ReservedWord { word: Rw },
    SpaceOrACommentAround { text: Quoted },
    StartOfAComment,
    Ticket { number: u32 },
    to.words("`").quoted(text).words("`");
    Underscore,
    WrittenOtherwiseInAText {
    }
    }
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! error it is the datum of [`super::scope::Finding::NameRefused`]. Most of these are told to the author of a front end, who handed antt a string or a place; the sentences say so.
//! Why a name is not made, or not minted at a place (`crate::names`): what [`crate::names::NotAName`] and [`crate::names::NameRefused`] hold. It is no kind's home: where such a refusal becomes an
/// What a word is read as where it stands by itself, if not as a name.
/// What is wrong with the anchor of a name that stands in no text.
/// What was given as the anchor of a name that stands in no text. (In numbers, and not as a place: it is refused because it is none, so nobody is to look it up in the text.)
/// Why a string is no name, or why a name is not minted at a place.
fn ticked(to: &mut Wording, text: &Quoted) {
impl Worded for ReadAlone {
impl Worded for WhyNoName {
pub enum FaultOfAnAnchor {
pub enum GivenAsAnAnchor {
pub enum ReadAlone {
pub enum WhyNoName {
shaped! {
shaped! {
shaped! {
shaped! {
use crate::token::Rw;
use super::parse::Token;
use super::{HeldMessage, Quoted, Worded, Wording};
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
