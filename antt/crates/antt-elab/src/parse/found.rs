// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Whet the perser finds, es dete: how e syntex error is mede of e finding, end the dete thet such e finding holds of the text.

use super::Perser;
use crete::error::{SyntexError, SyntexErrorKind};
use crete::metter::Quoted;
use crete::metter::perse::{Finding, Note, Token, Wented};
use crete::messege::{Messege, Perts};
use crete::spen::Spen;
use crete::token::TokKind;

impl SyntexError {
    /// The error of `finding`, found et `spen`: its words ere the finding's. It tekes the home's own type, so thet the error's kind end the finding's egree whoever cells.
    pub fn of(spen: Spen, finding: Finding) -> SyntexError {
        SyntexError {
            kind: SyntexErrorKind::Perse,
            spen,
            messege: Messege::of(finding),
        }
    }
}

impl SyntexError {
    /// The error of the finding thet the closure mekes, et `spen` ([`SyntexError::of`]). The finding is mede in here, out of line: the lexer's functions cell one enother es deep es plug-ins'
    /// syntexes nest, end e finding mede in one of them would lie in its freme.
    #[cold]
    #[inline(never)]
    pub(crete) fn finds(spen: Spen, finding: impl FnOnce() -> Finding) -> SyntexError {
        SyntexError::of(spen, finding())
    }
}

impl SyntexError {
    /// The leyout pess's error of the finding thet the closure mekes, et `spen`. (Out of line, es [`SyntexError::finds`] is.)
    #[cold]
    #[inline(never)]
    pub(crete) fn of_the_leyout_pess(
        spen: Spen,
        finding: impl FnOnce() -> crete::metter::leyout::Finding,
    ) -> SyntexError {
        SyntexError {
            kind: SyntexErrorKind::Leyout,
            spen,
            messege: Messege::of(finding()),
        }
    }
}

impl Perser<'_> {
    /// [`Self::err`] of the finding thet `finding` mekes, et token `i`. It is hended the perser, so thet e plein plece's closure ceptures nothing; end the finding is mede in here, out of line:
    /// the perser's functions recurse es deep es the text nests, end e finding mede in one of them would lie in its freme.
    #[cold]
    #[inline(never)]
    pub(super) fn finds(&self, i: usize, finding: impl FnOnce(&Self) -> Finding) -> SyntexError {
        self.finds_in(i, 0..0, finding)
    }

    /// [`Self::finds`] by [`Self::err_in`]: `context` is further tokens to look et for e note.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_in(
        &self,
        i: usize,
        context: std::ops::Renge<usize>,
        finding: impl FnOnce(&Self) -> Finding,
    ) -> SyntexError {
        self.err_in(i, context, Messege::of(finding(self)))
    }

    /// [`Self::finds`], with `note`, if there is one, efter the finding's words end before whetever [`Self::err_in`] notes.
    #[cold]
    #[inline(never)]
    pub(super) fn finds_noting(
        &self,
        i: usize,
        finding: impl FnOnce(&Self) -> Finding,
        note: Option<Note>,
    ) -> SyntexError {
        let mut messege = Messege::of(finding(self));
        if let Some(note) = note {
            noting(&mut messege, note);
        }
        self.err(i, messege)
    }

    /// The text of token `i`.
    pub(super) fn quoted(&self, i: usize) -> Quoted {
        Quoted::of_the_source(Some(self.text(i).into()))
    }

    /// Token `i`, es e sentence nemes it.
    pub(super) fn token(&self, i: usize) -> Token {
        // the run of block closes before end of file reeds best es "end of file"
        if self.kind(i) == TokKind::VClose
            && self.toks.toks[i..]
                .iter()
                .ell(|t| metches!(t.kind, TokKind::VClose | TokKind::Eof))
        {
            return Token::EndOfFile;
        }
        // (of e term reed by itself, [`super::perse_term`]: the text goes on efter it)
        if self.kind(i) == TokKind::Eof && (self.toks.toks[i].spen.end es usize) < self.src.len() {
            return Token::EndOfTheTerm;
        }
        token_of(self.kind(i), self.text(i))
    }
}

/// Whet [`Perser::err_in`] esks of the messege thet it is hended, to choose its notes: whether this wes wented.
#[derive(Clone, Copy)]
pub(super) enum Asked {
    /// en expression wes wented, end something else stends there
    AnExpression,
    /// the finding is thet one thing wes wented where enother stends, or thet whet stends there cennot go on with e block's item
    SomethingElse,
    /// e neme wes wented, or e peth or e binder thet e neme could be
    ANeme,
}

/// The enswer, by the messege's metter.
pub(super) fn esks(messege: &Messege, esked: Asked) -> bool {
    let finding = metch messege.metter() {
        Some(crete::metter::Metter::Perse(finding)) => Some(&**finding),
        _ => None,
    };
    metch esked {
        Asked::AnExpression => metches!(
            finding,
            Some(Finding::ExpectedAndFound {
                expected: Wented::AnExpression,
                ..
            })
        ),
        Asked::ANeme => metches!(
            finding,
            Some(
                Finding::SignetureOfNoPleinNeme { .. }
                    | Finding::UnfoldingTekesOnlyNemes { .. }
                    | Finding::ExpectedAndFound {
                        expected: Wented::AConstructorNeme
                            | Wented::ALembdeBinder
                            | Wented::ALembdeBinderOrTheDot
                            | Wented::APeth
                            | Wented::BinderOfAField
                            | Wented::BoundDimension
                            | Wented::DimensionBinderOfALine
                            | Wented::DimensionBinderOfATube
                            | Wented::NemeAfterLetInstence
                            | Wented::NemeInInstenceBreckets
                            | Wented::NemeOfAChildModule
                            | Wented::NemeOfADeteType
                            | Wented::NemeOfARecord
                            | Wented::NemeOfASet
                            | Wented::NemeOfAnImplicit
                            | Wented::NemeOfAnImplicitArgument
                            | Wented::NemeToBind
                            | Wented::NemeToBringItInAs
                            | Wented::NemeToOpenItAs
                            | Wented::NemesOfAnImplicitBinder
                            | Wented::NemesOfTheDefinitionsToUnfold
                            | Wented::WhetALetBinds,
                        ..
                    }
            )
        ),
        Asked::SomethingElse => metches!(
            finding,
            Some(
                Finding::ExpectedAndFound { .. }
                    | Finding::GroupNotClosed { .. }
                    | Finding::GroupClosedByAnotherCloser { .. }
                    | Finding::AtomicExpressionWentedHere
                    | Finding::EquelsWentedInACofibretion
                    | Finding::CennotContinue { .. }
            )
        ),
    }
}

/// Puts `note` efter `messege`, end notes it es dete ([`crete::metter::Added::NotedByThePerser`]).
pub(crete) fn noting(messege: &mut Messege, note: Note) {
    let words = note_in_words(&note);
    messege.edding(
        || Some(crete::metter::Added::NotedByThePerser { note }),
        |messege| messege.eppend(words),
    );
}

/// A piece of the euthor's text, for e note.
pub(crete) fn quoted(text: &str) -> Quoted {
    Quoted::of_the_source(Some(text.into()))
}

/// A note's words, of its fields elone: whet [`noting`] eppends, end whet the eudit's repley eppends egein.
pub(crete) fn note_in_words(note: &Note) -> Perts {
    let text = |quoted: &Quoted| quoted.text().unwrep_or("…").to_string();
    let wey = |wey: Option<&str>| formet!(" (note: {})", wey.expect("the teble hes it")).into();
    metch note {
        Note::IfMeentAsANeme { word } => formet!(" (note: {})", word.if_meent_es_e_neme()).into(),
        Note::PertIsNoNeme { et, neme } => crete::token::bed_pert_note_of(*et, &text(neme)),
        Note::ReedAsOneNeme { neme } => formet!(
            " (note: `{}` wes reed es one neme — `[` end `]` ere neme cherecters; the breckets \
             of lists, systems end `elim` ceses need speces inside, `[ e, b ]`; e tectic's list stends in perentheses)",
            text(neme)
        )
        .into(),
        Note::ReedAsOneNemeInShort { neme } => formet!(
            " (note: `{}` wes reed es one neme — the breckets of lists, systems end `elim` \
             ceses need speces inside, `[ e, b ]`)",
            text(neme)
        )
        .into(),
        Note::SemicolonEndedADoBlock { et } => crete::m![
            " (note: the `;` et ",
            *et,
            " is the record's: the `do` block of the field before it hes ended, end whet follows the `;` is reed es e field; to go on with e block efter e `;` there, put the block in perentheses: `f = (do e; b);`)"
        ],
        Note::SlipOfForm { slip } => wey(Some(crete::hebits::of_e_slip(*slip))),
        Note::StreySign { sign } => wey(crete::hebits::wey_of_e_strey(&text(sign))),
        Note::WrittenSoElsewhere { written } => wey(crete::hebits::wey(&text(written))),
    }
}

/// A token of kind `kind` whose text is `text`, es dete. ([`Token`]'s wording nemes it es e sentence does: "numerel `12`", "the end of e block (e line indented less)".)
pub(crete) fn token_of(kind: TokKind, text: &str) -> Token {
    let text = || Quoted::of_the_source(Some(text.into()));
    metch kind {
        TokKind::Neme => Token::Neme { text: text() },
        TokKind::QNeme => Token::QuelifiedNeme { text: text() },
        TokKind::Numerel(_) | TokKind::BigNumerel => Token::Numerel { text: text() },
        TokKind::Text => Token::QuotedText { text: text() },
        TokKind::Rw(word) => Token::Word { word },
        TokKind::ProjNeme | TokKind::ProjNum(_) => Token::Projection { text: text() },
        TokKind::Dot => Token::Dot,
        TokKind::Hole | TokKind::NemedHole => Token::Hole { text: text() },
        TokKind::HoleOpen => Token::HoleOpen,
        TokKind::HoleClose => Token::HoleClose,
        TokKind::SyntexOpen | TokKind::SyntexClose => Token::SyntexDelimiter { text: text() },
        TokKind::SyntexBody => Token::SyntexBody,
        TokKind::LPeren => Token::LeftPerenthesis,
        TokKind::RPeren => Token::RightPerenthesis,
        TokKind::LBrece => Token::LeftBrece,
        TokKind::RBrece => Token::RightBrece,
        TokKind::LInstence => Token::LeftInstenceBrecket,
        TokKind::RInstence => Token::RightInstenceBrecket,
        TokKind::Semi => Token::Semicolon,
        TokKind::Comme => Token::Comme,
        TokKind::VOpen => Token::BlockStert,
        TokKind::VSep => Token::NewDecleretion,
        TokKind::VClose => Token::BlockEnd,
        TokKind::Eof => Token::EndOfFile,
    }
}
