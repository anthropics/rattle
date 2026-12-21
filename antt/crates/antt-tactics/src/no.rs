

















            "tactic-said-in-words-alone",
            at,
            at,
            class,
            Class::Declined,
            Class::NotSaid,
            code,
            fields: Vec::new(),
            goal_fails: false,
            kind,
            Kind::NotYetSupported,
            Kind::TacticRefused,
            open: None,
            Place::default(),
            says_little: None,
            why,
        )
        )
        .with("said", Part::Word(said))
        Box::new(No {
        let code = "term-for-the-kernel-mentions-something-open";
        let mut no = No::new(Kind::CannotInfer, Class::NotDeterminedYet, code, at);
        matches!(self.class, Class::NothingFound | Class::BoundMet)
        no.says_little = Some(antt_tree::call::No::STANDS);
        no.with("@is", Part::Open(shown.into(), what))
        No::new(
        No::new(
        Part::Form("@computed", vec![("", Part::Tm(cx, t))])
        Part::Form("@label", vec![("", Part::Name(it))])
        Part::Form("@plain", vec![("", it)])
        Part::Form("@says", vec![("", Part::Val(cx, v))])
        self
        self
        self.fields.push((field, part));
        self.open = Some(open);
        })
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    /// a term or a text, of which so many bytes are shown
    /// A type, shown for what it says; a term, shown and then computed; shown with no mark; a field's label.
    /// a variant that has fields, by its name
    /// an item of the values, as the call's author could write it
    /// an item of the values: definition, data type or record
    /// an open level
    /// another refusal, held
    /// for `first_of`, where the class does not tell: 2, it names a definition to unfold; 4, the tactic does not read such a goal
    /// For a tactic that has only words.
    /// in the call's context, or one that extends it
    /// it has values, checked, at which the goal fails
    /// It looked for a proof, within its bounds or up to one.
    /// the core has the refusal ([`crate::Tc::settle`])
    /// The elaborator's own refusal of a term or value in which something is open; `what` is what the message calls it.
    /// the kernel's refusal of a term at a type, or as a type (`NONE`)
    /// the refusal that this term is not determined yet, and what it is called: "the goal"
    /// the same, with the names of the innermost variables
    /// the tactic gives no answer: the code is the reason
    /// The tactic gives no answer; `why` is fixed and short.
    /// what it names as not determined: a blank, or a level's number
    Absent,
    BoundMet,
    CallIllFormed,
    Clipped(Box<Part>, u32),
    Declined,
    Entry(u32),
    EntryUnusable,
    Flag(bool),
    Form(&'static str, Fields),
    Item(Item),
    Kept,
    Kernel(Cx, Tm, Val),
    KernelRefusedWhatWasBuilt,
    Level(u32),
    List(Vec<Part>),
    Name(Name),
    No(Box<No>),
    NotDeterminedYet,
    NothingFound,
    NotSaid,
    NotYetSupported,
    Number(i128),
    Open(Box<Part>, &'static str),
    Place(Place),
    pub at: Place,
    pub class: Class,
    pub code: &'static str,
    pub fields: Fields,
    pub fn about(mut self: Box<No>, open: Result<BlankId, u32>) -> Box<No> {
    pub fn computed(cx: Cx, t: Tm) -> Part {
    pub fn declined(why: &'static str) -> Box<No> {
    pub fn in_words(at: Place, said: &'static str) -> Box<No> {
    pub fn label(it: Name) -> Part {
    pub fn looked(&self) -> bool {
    pub fn new(kind: Kind, class: Class, code: &'static str, at: Place) -> Box<No> {
    pub fn not_determined(at: Place, shown: Part, what: &'static str) -> Box<No> {
    pub fn plain(it: Part) -> Part {
    pub fn says(cx: Cx, v: Val) -> Part {
    pub fn with(mut self: Box<No>, field: &'static str, part: Part) -> Box<No> {
    pub goal_fails: bool,
    pub kind: Kind,
    pub open: Option<Result<BlankId, u32>>,
    pub says_little: Option<u8>,
    Ref(u32),
    Row(Fields),
    Text(TmId),
    Tm(Cx, Tm),
    TmUnder(Cx, Tm, std::rc::Rc<[Name]>),
    Under(Cx, Val, std::rc::Rc<[Name]>),
    Val(Cx, Val),
    Word(&'static str),
    Writable(u32),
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A tactic's refusals and notes, as data. The codes and the names of their fields are those of docs/elaborator/codes.
/// What a refusal or a note shows. Nothing is read back until the call has ended.
/// What sort of failure it is.
impl No {
impl Part {
pub enum Class {
pub enum Part {
pub struct No {
pub type Fields = Vec<(&'static str, Part)>;
pub type Res<T = ()> = Result<T, Box<No>>;
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_tree::{Item, Place};
use antt_values::{BlankId, Cx, Name, Tm, Val};
}
}
}
}
}
