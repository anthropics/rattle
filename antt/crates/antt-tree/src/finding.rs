








































































                    $(Matter::$kind(_it) => super::kind_of!($kind, _it),)*
                    $(Matter::$kind(it) => it.code(),)*
                    $(Matter::$kind(it) => it.each(f),)*
                    _ => {}
                    Finding::new(at, self)
                    match self { $($kind::$variant $({ $($field),* })? => { $($($field.each(_f);)*)? })* }
                    match self { $($kind::$variant { .. } => $code,)* }
                    Matter::$kind(it)
                    Matter::ByATactic { .. } => "by-a-tactic",
                    Matter::ByATactic { kind, .. } | Matter::OfAMatch { kind, .. } => *kind,
                    Matter::BySession(_) => "by-the-session",
                    Matter::BySession(_) => Kind::Scope,
                    Matter::Declined(_) => "declined",
                    Matter::Declined(_) => Kind::NotYetSupported,
                    Matter::OfAMatch { code, .. } => code,
                    Matter::OfAMatch { whole, .. } => whole.each(f),
                #[cold]
                $(self.$field.each(f);)*
                $each
                _ => false,
                arguments: it.arguments,
                B::BoundaryConditionFailedAfterWaiting { .. } => true,
                B::DiffersFromTheBoundaryOfItsExtensionType { waited, .. }
                blanks: it.blanks,
                call: f(call),
                copy_of: it.copy_of,
                decl,
                decl,
                decl,
                fields,
                fields: fields.into_iter().map(f).collect(),
                fn each(&self, _f: &mut dyn FnMut(super::Held)) {
                fn from(it: $kind) -> Matter {
                gone: it.gone,
                let $it = self;
                match self {
                match self {
                match self {
                match self { $($name::$variant $({ $($field),* })? => { $($($field.each(_f);)*)? })* }
                named: it.named,
                now: it.now.into_iter().map(|it| it.map(&mut f)).collect(),
                own: it.own,
                pub fn at(self, at: Place) -> Finding {
                pub fn code(&self) -> &'static str {
                self.iter().for_each(|it| it.each(f))
                ty,
                ty: f(ty),
                unnamed: it.unnamed,
                value,
                value: f(value),
                | B::DiffersFromTheFacesOfItsSubtype { waited, .. }
                | B::PartsDisagree { waited, .. }
                | B::TextDiffersBetweenAlternatives { waited, .. }
                | B::TubeDoesNotStartAtTheCap { waited, .. } => *waited,
                }
                }
                }
                }
                }
                }
                }
            #[derive(Clone, Debug, PartialEq, Eq)]
            $($kind($kind),)*
            /// a refusal of the match compiler's
            /// the run ends with no verdict on the text
            /// the scope pass's refusal of this number ([`crate::syntax::Tm::Refused`]); whoever words it has its own kind
            /// what a tactic's own code found, by its number in `Made::nos`
            _ => false,
            ahead: Vec::new(),
            also: Vec::new(),
            asides: Vec::new(),
            at,
            atoms: Vec::new(),
            blank_of_a_call: None,
            blanks,
            bodies_read: Vec::new(),
            BoundaryMismatch,
            ByATactic { kind: Kind, answer: u32 },
            BySession(u32),
            CannotInfer,
            ClauseNotConfirmed,
            ConstructorArity,
            ConstructorOfWrongType,
            decided: Vec::new(),
            Declined(&'static str),
            DependsOnUnadmitted,
            determined: Vec::new(),
            ExpectedDataType,
            ExpectedFunctionType,
            ExpectedRecord,
            ExpectedType,
            fits: Vec::new(),
            fn each(&self, $f: &mut dyn FnMut(Held)) {
            fn each(&self, _: &mut dyn FnMut(Held)) {}
            fn each(&self, _: &mut dyn FnMut(super::Held)) {}
            fn each(&self, _f: &mut dyn FnMut(super::Held)) {
            fn each(&self, f: &mut dyn FnMut(Held)) {
            fn each(&self, f: &mut dyn FnMut(super::Held)) {
            fn each(&self, f: &mut dyn FnMut(super::Held)) {
            function: self.function,
            hypotheses: self.hypotheses,
            impl $kind {
            impl From<$kind> for Matter {
            impl super::Holds for $kind {
            ImplicitNotDetermined,
            ImplicitRequired,
            IndexEquationNotSolved,
            Internal,
            K::AnnotationMismatch,
            K::CofibrationNotEntailed,
            K::DuplicateDefinition,
            K::ExpectedCofibration,
            K::ExpectedComposite,
            K::ExpectedDimension,
            K::ExpectedFunction,
            K::ExpectedPath,
            K::ExpectedVType,
            K::ExtBoundaryScope,
            K::FieldMismatch,
            K::IllSorted,
            K::IndexMismatch,
            K::InvalidLiteral,
            K::InvalidRecordType,
            K::InvalidSeal,
            K::InvalidSignature,
            K::LevelArity,
            K::LevelScope,
            K::MetaInKernel,
            K::NotKan,
            K::UnboundVariable,
            K::UnknownData,
            K::UnknownDefinition,
            K::UnknownField,
            kind => format!("{kind:?}"),
            Kind::KernelRejected(kind) => format!("{kind:?}"),
            Layout,
            let further = std::mem::take(&mut it.0.also);
            level_blanks,
            level_lists: Vec::new(),
            levels,
            LevelTooLarge,
            looked_up: Vec::new(),
            Mark::Argument(name) => Mark::Argument(name),
            Mark::Calls(it) => Mark::Calls(it.map(f)),
            Mark::Form => Mark::Form,
            Mark::Function { level, decl } => Mark::Function { level, decl },
            Mark::Guest(node) => Mark::Guest(node),
            Mark::Header(k) => Mark::Header(k),
            Mark::Helper { decl, call } => Mark::Helper {
            Mark::Leaf(it) => Mark::Leaf(Box::new(Leaf {
            Mark::Opened {
            Mark::PassedOver(level, at) => Mark::PassedOver(level, at),
            Mark::SectionsPlace(level) => Mark::SectionsPlace(level),
            matter,
            Matter::BoundaryMismatch(it) => match it {
            Matter::TypeMismatch(TypeMismatch::ComparisonFailedAfterWaiting { .. }) => true,
            MissingCases,
            names,
            narrowed: Vec::new(),
            NestedRecursion,
            NoModule,
            NoProofFound,
            NotASignature,
            NotExactSplit,
            NotStrictlyPositive,
            NotStructural,
            NotYetSupported,
            NumeralTooLarge,
            of_holes: Vec::new(),
            OfAMatch { kind: Kind, code: &'static str, whole: Option<super::of_match::Whole> },
            open: None,
            OverlappingClauses,
            pairs: pairs.collect(),
            Parse,
            pub enum $kind { $($(#[$doc])* $variant $({ $($field: $ty),* })?,)* }
            pub fn code(&self) -> &'static str {
            pub fn kind(&self) -> Kind {
            refined_levels: Vec::new(),
            ResourceLimit,
            RewriteIntoPretype,
            RewriteMotiveIllTyped,
            RewriteNeedsPath,
            RewriteNoOccurrence,
            RewriteUndetermined,
            Scope,
            ScrutineeInCase,
            self.0.also.extend([it].into_iter().chain(further));
            served: Vec::new(),
            shown,
            solved_levels: Vec::new(),
            steps,
            TacticRefused,
            text: None,
            TypeMismatch,
            UnreachableClause,
            Unsupported,
            waiting: Vec::new(),
            waits_on: Vec::new(),
            within: Vec::new(),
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
            } => Mark::Opened {
            })),
            },
            },
            },
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        #[derive(Clone, Debug, PartialEq, Eq)]
        #[derive(Clone, Debug, PartialEq, Eq)]
        #[derive(Clone, Debug, PartialEq, Eq)]
        $(
        $(#[$doc])*
        $(#[$doc])*
        $(#[$doc])*
        $(impl Holds for $plain {
        $(impl Holds for $ty {
        $(impl<T: Holds> Holds for $box<T> {
        &self.0
        (**self).each(f)
        (own.into_iter().chain(kernels.map(KernelRejected))).find(|it| it.name() == name)
        )*
        /// a `⦃x⦄` that the text does not write
        /// the type is the term that the text wrote
        /// What was found.
        ];
        ];
        all
        all.insert(0, self);
        applied: bool,
        binder: Thing,
        BlankOrigin::Called { tactic: a } | BlankOrigin::TypeOfBinder { binder: a } => a.each(f),
        BlankOrigin::Hole | BlankOrigin::Written | BlankOrigin::StandIn => {}
        BlankOrigin::Implicit { head: a, binder: b, .. }
        BlankOrigin::Pruned { from, on_behalf } => { from.each(f); on_behalf.each(f) }
        BlankOrigin::Refined { from, part: b } | BlankOrigin::Component { from, field: b } => { from.each(f); b.each(f) }
        by_result: bool,
        Calls {
        con: Thing,
        decl: DeclId,
        fields: Vec<T>,
        Finding(Box::new(Found {
        Finding::new(at, Matter::Declined(why))
        for mut it in others {
        from: Blank,
        head: Thing,
        impl Matter {
        impl super::Holds for $name {
        impl super::Holds for $name {
        impl super::Holds for $name {
        impl super::Holds for Matter {
        inserted: bool,
        Internal::Invariant { what }.at(at)
        Kind::$kind
        Kind::KernelRejected($it.kernel_kind())
        let (blanks, level_blanks, names) = (Vec::new(), Vec::new(), Vec::new());
        let (steps, shown, levels) = (Vec::new(), Vec::new(), Vec::new());
        let kernels = [
        let matter = matter.into();
        let mut all = std::mem::take(&mut self.0.also);
        let own = [
        let pairs = self.pairs.into_iter().map(|(it, n)| (it.map(&mut f), n));
        LevelOrigin::Argument { head: a, param: b } => { a.each(f); b.each(f) }
        LevelOrigin::StatedByCon { con, of, param } => { con.each(f); of.each(f); param.each(f) }
        LevelOrigin::UniverseOf(b) => b.each(f),
        LevelOrigin::Written | LevelOrigin::OfAMotive | LevelOrigin::OfAForm(_) => {}
        match &self.matter {
        match self {
        match self {
        matches!(self.matter, Matter::Declined(_))
        name: Sym,
        on_behalf: Option<Blank>,
        part: Thing,
        pub enum $name { $($(#[$vdoc])* $variant $({ $($field: $ty),* })?,)* }
        pub enum $name { $($(#[$vdoc])* $variant,)* }
        pub enum Matter {
        pub struct $name { $($(#[$fdoc])* pub $field: $ty,)* }
        self
        self
        self
        self
        self
        self
        self
        self
        self
        self.0.asides.push(it);
        self.0.at = at;
        self.0.blank_of_a_call = of;
        self.0.decided = blanks;
        self.0.each(f);
        self.0.open = Some(open);
        self.0.text = self.0.text.or(text);
        self.0.waits_on = items;
        self.0.within.push(call);
        self.1.each(f)
        self.matter.code()
        self.matter.kind()
        stated: bool,
        super::shapes! { $($rest)* }
        super::shapes! { $($rest)* }
        super::shapes! { $($rest)* }
        Told {
        ty: T,
        ty: T,
        use BoundaryMismatch as B;
        use {KernelKind as K, Kind::*};
        value: Option<T>,
        value: T,
        var: Option<Var>,
        | BlankOrigin::Field { con: a, field: b }
        | BlankOrigin::StatedByCon { con: a, part: b, .. } => { a.each(f); b.each(f) }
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
        }))
        })*
        })*
        })*
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    ($(#[$doc:meta])* copy enum $name:ident { $($(#[$vdoc:meta])* $variant:ident,)* } $($rest:tt)*) => {
    ($(#[$doc:meta])* enum $name:ident { $($(#[$vdoc:meta])* $variant:ident $({ $($field:ident : $ty:ty),* })?,)* } $($rest:tt)*) => {
    ($(#[$doc:meta])* struct $name:ident { $($(#[$fdoc:meta])* $field:ident : $ty:ty,)* } $($rest:tt)*) => {
    ($($kind:ident { $($(#[$doc:meta])* $variant:ident = $code:literal $({ $($field:ident : $ty:ty),* })?,)* })*) => {
    ($kind:ident, $it:ident) => {
    () => {};
    (KernelRejected, $it:ident) => {
    (nothing: $($plain:ty),*; within: $($box:ident),*; $($ty:ty, $it:ident, $f:ident => $each:expr;)*) => {
    /// `?`, `?name` or `{! e !}`
    /// `_`
    /// `_` in a level
    /// a binder that has no name
    /// a constructor of a data type of the group
    /// a count has no number left
    /// a declared record's field, by its row, as this projection takes it
    /// a definition's body is needed, and has not been given yet
    /// a definition, data type, constructor, record, projection or tactic outside the group
    /// a field of `from`, which was split
    /// a function of a `where` block is in scope from here on, as this term: a definition, or an ascription, at variables and proofs
    /// a guess for each blank that is open, if with them nothing is left open
    /// a label or level parameter of the group's text
    /// a level parameter of the data type `of`, in the type that a constructor states for itself
    /// a name as the text writes it at this place
    /// a numbered component, `.3`
    /// a parameter or index of the type that a constructor states for itself; `applied`: as it is applied, not for its whole type
    /// a parameter, index or component of the type to which `from` was refined
    /// a path constructor that the expected type's binders expand
    /// a written `{x …}`, or with `true` `⦃x …⦄`
    /// a written blank that is still open, whose type and context were not handed over, because many blanks stand as types
    /// an `open` line of a `where` block: the value, its type, and the projection for each name
    /// an omitted implicit field
    /// an omitted implicit or instance argument; `by_result`: only the result type determines it
    /// an omitted level argument
    /// and the term for which it stands, if that is built
    /// blanks stood in them, which are shown as they are solved by now
    /// by their numbers
    /// by their numbers, each with whether it is open
    /// each blank that was pruned, with the blank whose scope forced it; none for an intersection
    /// Each handle in it.
    /// each level blank that was made for the data type by which this blank was solved
    /// each omitted `⦃binder⦄` of a head that was filled: what with, where, the head and the binder
    /// each term with its context, and how many more binders, which have no names, it stands under
    /// each with the context before it
    /// for display alone
    /// further refusals of the same declaration: other wrong fields or components, comparisons that waited and failed
    /// how many of the last entries there are lets, for which a term that names the blank gives nothing
    /// how the implicit places of the `where` functions are determined
    /// hypotheses.
    /// It and the further ones.
    /// It came out of this text, unless it names one further in.
    /// it comes of a tactic's choice, which may not decide what it waits for
    /// it holds something against a boundary
    /// it is open, and the text owes it
    /// its type, in the context where it was made; none if it is solved, not shown, and no part of it is open
    /// number, from 1), and what is forced there may be another thing at an instance. So none of the calls' blanks is read.
    /// of a boundary: those of `on` that only the demanded side names
    /// of a comparison that waited: the written blanks for which it did
    /// of a stand-in, what its check waits for
    /// of an `elim` with no subject, the binders of the signature from there on; none for an explicit one
    /// of binders that are gone and still named: the variable, and what it is now
    /// of each head for one of whose omitted level arguments a blank was made, all of those
    /// of one of a task's tables
    /// of one that is solved, and stands in a refusal's terms for its solution
    /// of the cases and clauses out of which it came, the innermost first
    /// of the kernel's refusal of dropped text: something was open where that was read
    /// of the work on the types of a data declaration, which is done once for all tasks; no option raises it
    /// of those binders: each that is a dimension or, with the mark, a cofibration, the outermost as 0
    /// of values
    /// one clause of a cofibration, or symbols, is assumed
    /// One more entry; with a value, a `let`. `name`: what the kernel's binder is called. `var`: the written binder, if there is one.
    /// the `_` of a pattern at this place passes over the entry, which may be among the next
    /// the `let`s that name a hypothesis
    /// the abstract definitions that the refused comparison or head form was stuck on
    /// the binder of an implicit argument, `{x}`
    /// the binder of an instance argument, `⦃x⦄`
    /// the binders that the match has left behind
    /// the blank or level that the refusal names as still open: a check that may wait is parked on it
    /// the calls, innermost first, through whose arguments it came out
    /// the catch-all of which this is a copy
    /// the comparisons that still wait, in the order of posting
    /// the constructor is short of so many fields, and so a function whose parameters name no binder; its λ would fit
    /// the definitions whose bodies were read, by their ids on the wire
    /// the entry stands for the open place of a section
    /// the entry stands for this function of the group while its clauses are read
    /// the innermost text that was being read
    /// The kernel was not asked: the limit was met as the part was written.
    /// The kind of that name; where the kernel has one of the same name, the elaborator's own.
    /// the level of the match's first own binder, and of the first `let` of a name
    /// the levels of that context which it does not read, rising
    /// The levels of the hypotheses that no pattern names. `Some(Some(x))`: it is of the field `x`; `Some(None)`: it is the record of
    /// The name in a report: a refusal of the kernel's goes by the kernel's kind.
    /// the names of a clause or case have just been bound
    /// the recursive call and the column for whose blank it is refused: the blanks are then read (matches §11.2a)
    /// The recursive call at this place leaves out this argument of the function (`Thing::None`: it writes `_` at the argument of that
    /// The run ends with no verdict on the text. `why` is fixed and short, and nothing goes by it.
    /// the signature's name for the argument that is bound next
    /// the stand-in for the term at the blank's place, whose check waits
    /// the stand-in that is let through when it has held
    /// the store of terms of `antt-terms`
    /// the symbols that are assumed next are those of an `unfold … in`
    /// the system gives no more
    /// the term of a tactic's call
    /// the text at whose check it was solved
    /// the text has come into the term of this node, which was read for a host
    /// the text is read in each case that a catch-all covers, and this is one
    /// the text is the type of a parameter of the block of this number
    /// the text of the comparison that had been put off and was being run again
    /// the text whose rule asked for it
    /// the type expected of that text and its own, if they were being compared
    /// the type of an unannotated binder, or of a `let` or `where` binding
    /// the type of the case names the subject of its `elim`, which has no motive
    /// the types are those of this parameter of a block, which the name takes
    /// the universe in which a written motive lands
    /// the universe of a form that stands as a type: "system", "`elim`", "composition"
    /// the universe of this blank or hole, which stands for a type
    /// the written variable has no entry here
    /// the written variable is that entry
    /// the written variable is the subject of an `elim` around, which its cases may not name
    /// the written variable stands for a term, with no entry of its own
    /// two calls that the comparison had gone on to compute, the expected side first, and the steps that it took
    /// what a tactic was deciding, by its number in `Made::remarks`
    /// what is left of `from` after pruning; `on_behalf`: the blank whose scope forced it, none for an intersection
    /// what text in the place of a hole may decide, each with that hole
    /// what the hypotheses give
    /// what the signature calls the function's arguments, each with the variable that it is here; none in a case of an `elim`
    /// what those that are not open have come to
    /// what was served for a recursive call, and the call as it is written
    /// where a `_` passes over a binder
    /// whether a comparison of that check has failed
    /// Whether it is a comparison that waited and then failed.
    /// work beside evaluation, as `antt-terms` counts it
    AnnotationMismatch,
    Arena,
    Argument { head: Thing, param: Thing },
    Argument(Sym),
    Aside, it, f => if let Aside::InACopy(it) = it { it.each(f) };
    Assume { face: T },
    Bare(Sym),
    Bind {
    Blank(Blank),
    Blank, it, f => f(Held::Meta(Meta::Blank(*it)));
    BlankIsNotFixed(Place, Thing, Thing, u32),
    BlankOrigin, it, f => match it {
    Blocked, it, f => if let Blocked::UnderFace(face) = it { face.each(f) };
    Body,
    BoundaryMismatch,
    BoundaryMismatch,
    Bytes,
    Called { tactic: Thing },
    Calls(Calls<T>),
    CannotInfer,
    CannotInfer,
    ClauseNotConfirmed,
    ClausesBody,
    CofibrationNotEntailed,
    Component { from: Blank, field: Thing },
    ConstructorArity,
    ConstructorArity,
    ConstructorOfWrongType,
    Decl(DeclId),
    DependsOnUnadmitted,
    DuplicateDefinition,
    ExpectedCofibration,
    ExpectedComposite,
    ExpectedDataType,
    ExpectedDataType,
    ExpectedDimension,
    ExpectedFunction,
    ExpectedFunctionType,
    ExpectedPath,
    ExpectedRecord,
    ExpectedRecord,
    ExpectedType,
    ExpectedType,
    ExpectedVType,
    ExtBoundaryScope,
    Field { con: Thing, field: Thing },
    Field(Item, TmId),
    FieldMismatch,
    Finding, it, f => { it.matter.each(f); it.open.each(f); it.within.each(f); it.decided.each(f); it.asides.each(f); it.also.each(f) };
    FlexFlex,
    fn default() -> Self {
    fn deref(&self) -> &Found {
    fn each(&self, f: &mut dyn FnMut(Held)) {
    fn each(&self, f: &mut dyn FnMut(Held)) {
    fn each(&self, f: &mut dyn FnMut(Held));
    ForAll,
    Form,
    Function { level: u32, decl: DeclId },
    GoalNamesTheSubject(Var),
    Guest(TmId),
    Header(u32),
    Helper { decl: DeclId, call: T },
    Hole,
    Hole,
    Ids,
    IllSorted,
    Implicit {
    Implicit(Sym),
    ImplicitNotDetermined,
    ImplicitRequired,
    InACopy(of_match::Whole),
    IndexEquationNotSolved,
    IndexMismatch,
    Instance(Sym),
    Internal,
    Internal,
    InvalidLiteral,
    InvalidRecordType,
    InvalidSeal,
    InvalidSignature,
    Item(Item),
    ItsLambdaFits(Thing, u32),
    KernelRejected(KernelKind),
    Label(Name, bool),
    LambdasBody,
    Layout,
    Leaf(Box<Leaf<T>>),
    Level(ShownLevel),
    Level(u32),
    LevelArity,
    LevelNonUnitary,
    LevelOrigin, it, f => match it {
    LevelScope,
    LevelTooLarge,
    LevelTooLarge,
    Mark(Mark<T>),
    Memory,
    Meta(Meta),
    Meta, it, f => f(Held::Meta(*it));
    MetaInKernel,
    MissingCases,
    NestedRecursion,
    NoEntry { var: Var },
    NoModule,
    None,
    NonLinear,
    NoProofFound,
    NotAPattern,
    NotASignature,
    NotExactSplit,
    nothing: u32, u64, bool, &'static str, str, Place, Said, Limit, Meets, KernelKind;
    NotInvertible,
    NotKan,
    NotStrictlyPositive,
    NotStructural,
    NotYetSupported,
    NotYetSupported,
    NumeralTooLarge,
    Occurs,
    OccursUnread,
    OfABlocksParameter(Var),
    OfAForm(&'static str),
    OfAMotive,
    Opened {
    OutOfReach { var: Var },
    OverlappingClauses,
    OwnCon(DeclId, u32),
    Parse,
    PassedOver(u32, Place),
    PathConstructorExpanded,
    Position(u32),
    Pruned {
    PruningTypeIllFormed,
    pub again: Option<Place>,
    pub ahead: Vec<(TmId, Vec<Option<Thing>>)>,
    pub also: Vec<Finding>,
    pub arguments: Option<Vec<(Sym, Option<u32>)>>,
    pub asides: Vec<Aside>,
    pub at: Option<Place>,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub atoms: Vec<(Shown, u32, bool)>,
    pub behind: Option<Shown>,
    pub blank_of_a_call: Option<(crate::syntax::TmId, u32)>,
    pub blanks: Vec<(u32, Place)>,
    pub blanks: Vec<BlankTold>,
    pub bodies_read: Vec<u32>,
    pub by: Option<Place>,
    pub chosen: bool,
    pub comparing: Option<(Shown, Shown)>,
    pub computing: Option<(Shown, Shown, u64)>,
    pub const NOTHING: Said = Said(u32::MAX);
    pub copy_of: Option<Place>,
    pub dead: Vec<u32>,
    pub decided: Vec<Blank>,
    pub demanded: Vec<Meta>,
    pub determined: Vec<(DeclId, Vec<Option<crate::rows::How>>)>,
    pub doing: Option<u32>,
    pub failed: bool,
    pub fits: Vec<(Blank, Shown)>,
    pub fn about(mut self, open: Meta) -> Finding {
    pub fn and_also(mut self, others: impl IntoIterator<Item = Finding>) -> Finding {
    pub fn aside(mut self, it: Aside) -> Finding {
    pub fn code(&self) -> &'static str {
    pub fn decided_by(mut self, blanks: Vec<Blank>) -> Finding {
    pub fn declined(at: Place, why: &'static str) -> Finding {
    pub fn each_alone(mut self) -> Vec<Finding> {
    pub fn for_a_blank(mut self, of: Option<(crate::syntax::TmId, u32)>) -> Finding {
    pub fn in_text(mut self, text: Option<crate::syntax::TmId>) -> Finding {
    pub fn internal(at: Place, what: &'static str) -> Finding {
    pub fn is_declined(&self) -> bool {
    pub fn is_late(&self) -> bool {
    pub fn kind(&self) -> Kind {
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> Calls<U> {
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> Mark<U> {
    pub fn moved_to(mut self, at: Place) -> Finding {
    pub fn name(self) -> String {
    pub fn named(name: &str) -> Option<Kind> {
    pub fn new(at: Place, matter: impl Into<Matter>) -> Finding {
    pub fn waiting_on(mut self, items: Vec<Item>) -> Finding {
    pub fn within(mut self, call: InACall) -> Finding {
    pub function: u32,
    pub gone: Vec<u32>,
    pub guards: Option<Blank>,
    pub hypotheses: Vec<u32>,
    pub lets: u32,
    pub level_blanks: Vec<(Place, LevelOrigin, bool)>,
    pub level_lists: Vec<(Place, Vec<L>)>,
    pub levels: Vec<L>,
    pub looked_up: Vec<(Shown, Place, [Thing; 2])>,
    pub matter: Matter,
    pub named: Vec<u32>,
    pub names: Vec<(Sym, Box<str>)>,
    pub narrowed: Vec<(Blank, Option<Blank>)>,
    pub now: Vec<[T; 2]>,
    pub of_a_boundary: bool,
    pub of_holes: Vec<(Meta, Blank)>,
    pub on: Vec<Meta>,
    pub one_of_many: bool,
    pub open: Meta,
    pub open: Option<Meta>,
    pub origin: BlankOrigin,
    pub owed: bool,
    pub own: [u32; 2],
    pub pairs: Vec<([T; 2], u32)>,
    pub refined_levels: Vec<(u32, Blank)>,
    pub served: Vec<[Shown; 2]>,
    pub shown: Vec<(T, Context, u32)>,
    pub sides: SidesThatWaited,
    pub solution: Option<Shown>,
    pub solved_at: Option<Place>,
    pub solved_levels: Vec<(u32, L)>,
    pub steps: u64,
    pub steps: Vec<(Context, Step<T>)>,
    pub text: Option<crate::syntax::TmId>,
    pub ty: Option<Shown>,
    pub unnamed: Vec<(u32, Option<Option<Sym>>)>,
    pub waiting: Vec<Waiting>,
    pub waits_for: Option<Meta>,
    pub waits_on: Vec<Item>,
    pub why: Blocked,
    pub with_blanks: bool,
    pub within: Vec<InACall>,
    Refined { from: Blank, part: Thing },
    Rename { var: Var, level: u32 },
    ResourceLimit,
    ResourceLimit,
    RewriteIntoPretype,
    RewriteMotiveIllTyped,
    RewriteNeedsPath,
    RewriteNoOccurrence,
    RewriteUndetermined,
    Rows,
    Scope,
    Scope,
    ScopeUnread,
    ScrutineeInCase,
    Section,
    SectionsPlace(u32),
    Shown(Shown),
    Shown, it, f => f(Held::Shown(*it));
    ShownLevel, it, f => f(Held::Level(*it));
    Solved { var: Var, term: T, ty: T },
    Stack,
    StandIn,
    StatedByCon {
    StatedByCon { con: Thing, of: Thing, param: Thing },
    Steps,
    Stopped, it, f => { it.comparing.each(f); it.computing.map(|it| (it.0, it.1)).each(f) };
    StuckElimination,
    Sym(Sym),
    TacticRefused,
    TermWaits,
    Text(Name),
    Thing, it, f => if let Thing::Bare(n) | Thing::Implicit(n) | Thing::Instance(n) = *it { f(Held::Sym(n)) };
    Toil,
    type Target = Found;
    TypeMismatch,
    TypeMismatch,
    TypeNotKnown,
    TypeOfBinder { binder: Thing },
    UnboundVariable,
    UnderFace(Shown),
    UnfoldedSince,
    UniverseOf(Blank),
    UnknownData,
    UnknownDefinition,
    UnknownField,
    UnreachableClause,
    Unsolved, it, f => it.open.each(f);
    Unsupported,
    Var(Var),
    Waiting, it, f => { it.sides.each(f); it.why.each(f); it.on.each(f); it.guards.each(f) };
    WasKept(Place),
    within: Option, Vec;
    Written(Place),
    Written,
    Written,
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
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `TypeMismatch::OfATerm { .. }.at(place)` makes a [`Finding`]. A term, a level and a blank are handles into the [`Told`] of the group,
//! filled when the refusal is made final, so that a refusal that is caught or dropped reads nothing back.
//! Refusals as data: a kind, a place and parts. The host makes the words.
/// A blank of the task, by its number; [`Told::blanks`] says what it stands for.
/// A blank or a level blank.
/// A comparison that still waits at the horizon.
/// A context in which terms are shown: the number of its last step in [`Told::steps`]; none for the empty one.
/// A handle that a finding holds.
/// A level that a finding shows: a number in [`Told::levels`].
/// A name of the core's own table: a binder, label or level parameter of an item outside the group; [`Told::names`] spells it.
/// A term, type, face or dimension that a finding shows: a number in [`Told::shown`].
/// Each hypothesis at any arguments, with the call whose value it is: two terms, each under so many λs.
/// How a context comes from the one before it. The terms of a step are over the context before it. A level counts the `Bind`s from the
/// One refusal. One word wide, so that it widens no frame.
/// outermost.
/// The kind of a refusal of the kernel's.
/// The kind of a refusal, as a report and a fixture's header name it.
/// What a blank stands for.
/// What a finding names.
/// What a level blank stands for.
/// What a task ran out of.
/// What is still open at the horizon. A declaration with one is `Unsolved`, at the first one's place.
/// What is told of entries so that goals and refusals read as the text does.
/// What meets the boundary of an extension type.
/// What the handles of a group's findings, goals and open blanks stand for. `T`: a term as the group hands it back; `L`: a level.
/// What the kernel said of a part that it refused: the number of its answer.
/// Where a task stood when a limit stopped it.
/// Why a comparison still waits at the horizon (spec 5.3, 5.7).
/// Why the unifier answered "different", where that is more than two rigid heads apart.
holds! {
impl Finding {
impl Kind {
impl Said {
impl std::ops::Deref for Finding {
impl<A: Holds, B: Holds> Holds for (A, B) {
impl<T, L> Default for Told<T, L> {
impl<T: Holds + ?Sized> Holds for Box<T> {
impl<T> Calls<T> {
impl<T> Mark<T> {
macro_rules! holds {
macro_rules! kind_of {
macro_rules! matters {
macro_rules! shapes {
pub enum Aside {
pub enum BlankOrigin {
pub enum Blocked {
pub enum Held {
pub enum KernelKind {
pub enum Kind {
pub enum LevelOrigin {
pub enum Limit {
pub enum Mark<T> {
pub enum Meets {
pub enum Meta {
pub enum Step<T> {
pub enum Thing {
pub mod matter;
pub mod of_match;
pub mod parts;
pub struct Blank(pub u32);
pub struct BlankTold {
pub struct Calls<T> {
pub struct Finding(Box<Found>);
pub struct Found {
pub struct Leaf<T> {
pub struct Said(pub u32);
pub struct Shown(pub u32);
pub struct ShownLevel(pub u32);
pub struct Stopped {
pub struct Sym(pub u32);
pub struct Told<T, L> {
pub struct Unsolved {
pub struct Waiting {
pub trait Holds {
pub type Context = Option<u32>;
pub type Why = Option<Box<Solvers>>;
pub use crate::Place;
pub use matter::*;
use crate::Item;
use crate::syntax::{DeclId, Name, TmId, Var};
use parts::{InACall, SidesThatWaited, Solvers};
use {kind_of, matters, shapes};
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
