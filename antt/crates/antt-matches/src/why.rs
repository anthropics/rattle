







































































                asked: None,
                asked: Some(by),
                asked: Some(by),
                call,
                call: *call,
                declared: Some(_), ..
                declared: Some(_), ..
                Fault::DerivedLacks { .. } => "Internal.DerivedLacks",
                Fault::IllTypedToAJudgment { .. } => "Internal.IllTypedToAJudgment",
                Fault::KernelRefused { .. } => "Internal.KernelRefused",
                Fault::LeafDiffers { .. } => "Internal.LeafDiffers",
                Fault::NothingStopped => "Internal.NothingStopped",
                Fault::NoWitness { .. } => "Internal.NoWitness",
                Fault::StateBroken { .. } => "Internal.StateBroken",
                Fault::WalkAndTreeDiffer { .. } => "Internal.WalkAndTreeDiffer",
                Fault::WitnessDiffers(_) => "Internal.WitnessDiffers",
                Fault::WitnessNames { .. } => "Internal.WitnessNames",
                one_element,
                one_element: *one_element,
                place,
                place: place.clone(),
                refusal,
                refusal,
                state,
                state,
                StuckAt::ASideMayBecomeAVariable { .. } => "Stuck.ASideMayBecomeAVariable",
                StuckAt::BinderCrossing { .. } => "Stuck.BinderCrossing",
                StuckAt::BinderType { .. } => "Stuck.BinderType",
                StuckAt::CrossesACube { .. } => "Stuck.CrossesACube",
                StuckAt::Field { .. } => "Stuck.Field",
                StuckAt::LeftOut { .. } => "Stuck.LeftOut",
                StuckAt::NoStep { .. } => "Stuck.NoStep",
                StuckAt::Stays { .. } => "Stuck.Stays",
                value,
            (why, label, at, here),
            at: call.at,
            Fault::IllTypedToAJudgment { value, asked: None } => Fault::IllTypedToAJudgment {
            Fault::KernelRefused {
            Formed::Data { .. } => HeadKind::Data,
            Formed::Ext { .. } => HeadKind::Ext,
            Formed::Former => HeadKind::Former,
            Formed::Pi { .. } => HeadKind::Pi,
            Formed::Record {
            Formed::Record { declared: None, .. } => HeadKind::Record,
            Formed::Subtype => HeadKind::Subtype,
            Formed::Universe => HeadKind::Universe,
            Head::Component { .. } => ValueKind::Component,
            Head::Con { .. } => ValueKind::Con,
            Head::Other => ValueKind::Other,
            Head::Variable(_) => ValueKind::Variable,
            HypothesisOf::Below => HypothesisOf::Below,
            HypothesisOf::Field(place) => HypothesisOf::Field(place.clone()),
            id: call.id,
            if matches!(&stuck.at, StuckAt::CrossesACube { to_move, .. } if to_move.is_empty()))
            None,
            None,
            of: call.of,
            other => other,
            ReachStart::Block => ReachStart::Block,
            ReachStart::Call {
            ReachStart::Index(place) => ReachStart::Index(place.clone()),
            TypeHead::Data { .. } => HeadKind::Data,
            TypeHead::Ext { .. } => HeadKind::Ext,
            TypeHead::Former => HeadKind::Former,
            TypeHead::Pi { .. } => HeadKind::Pi,
            TypeHead::Record {
            TypeHead::Record { declared: None, .. } => HeadKind::Record,
            TypeHead::Stuck => HeadKind::Stuck,
            TypeHead::Subtype => HeadKind::Subtype,
            TypeHead::Universe => HeadKind::Universe,
            ValueHead::Component { .. } => ValueKind::Component,
            ValueHead::Con { .. } => ValueKind::Con,
            ValueHead::Other => ValueKind::Other,
            ValueHead::PathCon { .. } => ValueKind::PathCon,
            ValueHead::Variable(_) => ValueKind::Variable,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Why::ArgumentOfACallAtNoRecord { .. } => "ArgumentOfACallAtNoRecord",
            Why::Arity { .. } => "Arity",
            Why::CallDiffers { .. } => "CallDiffers",
            Why::CallHasNoHead { .. } => "CallHasNoHead",
            Why::CallsEquationFails { .. } => "CallsEquationFails",
            Why::CaseLeftOut { .. } => "CaseLeftOut",
            Why::ClauseNotConfirmed { .. } => "ClauseNotConfirmed",
            Why::ConstructorArity { .. } => "ConstructorArity",
            Why::ConstructorOfTwoTypes { .. } => "ConstructorOfTwoTypes",
            Why::CoversNothing { .. } => "CoversNothing",
            Why::ExpectedRecord { .. } => "ExpectedRecord",
            Why::FaceNotMet { .. } => "FaceNotMet",
            Why::FieldNamedAgain { .. } => "FieldNamedAgain",
            Why::GoalHasNoArgument { .. } => "GoalHasNoArgument",
            Why::GoalIsAPretype { .. } => "GoalIsAPretype",
            Why::GoalIsNoFunction { .. } => "GoalIsNoFunction",
            Why::HypothesisBlank { .. } => "HypothesisBlank",
            Why::HypothesisOfNoRecursiveField { .. } => "HypothesisOfNoRecursiveField",
            Why::HypothesisOnANestedPattern { .. } => "HypothesisOnANestedPattern",
            Why::HypothesisWhereNoMotiveIsWritten { .. } => "HypothesisWhereNoMotiveIsWritten",
            Why::Inaccessible { .. } => "Inaccessible",
            Why::IndexLeaf { .. } => "IndexLeaf",
            Why::Internal(fault) => match fault {
            Why::LabelsDoNotFit { .. } => "LabelsDoNotFit",
            Why::Limit { .. } => "Limit",
            Why::MissingCase { .. } => "MissingCase",
            Why::MutualBlock { .. } => "MutualBlock",
            Why::NamedOutOfOrder { .. } => "NamedOutOfOrder",
            Why::NoBelow { .. } => "NoBelow",
            Why::NoChoiceServes { .. } => "NoChoiceServes",
            Why::NoExpectedType => "NoExpectedType",
            Why::NonLinear { .. } => "NonLinear",
            Why::NoRecursionVariable { .. } => "NoRecursionVariable",
            Why::NoSuchField { .. } => "NoSuchField",
            Why::NotData { .. } => "NotData",
            Why::NotDesigned { .. } => "NotDesigned",
            Why::NotExactSplit { .. } => "NotExactSplit",
            Why::NotStructural { .. } => "NotStructural",
            Why::Overlap { .. } => "Overlap",
            Why::ParametersInTheReach { .. } => "ParametersInTheReach",
            Why::PatternAtAPretype { .. } => "PatternAtAPretype",
            Why::ReachNotMovable { .. } => "ReachNotMovable",
            Why::RefusedOutside => "RefusedOutside",
            Why::RestsOn { .. } => "RestsOn",
            Why::Scope { .. } => "Scope",
            Why::SplitInsideACube { .. } => "SplitInsideACube",
            Why::StaysOver { .. } => "StaysOver",
            Why::Stuck(stuck) => match stuck.at {
            Why::TooFewDimensions { .. } => "TooFewDimensions",
            Why::TupleArity { .. } => "TupleArity",
            Why::Unreachable { .. } => "Unreachable",
            Why::WaitsOn { .. } => "WaitsOn",
            Why::WrongConstructor { .. } => "WrongConstructor",
            } => Fault::KernelRefused {
            } => HeadKind::DeclaredRecord,
            } => HeadKind::DeclaredRecord,
            } => ReachStart::Call {
            },
            },
            },
            },
            },
        &self.0.2
        &self.0.3
        &self.0.4
        )))
        /// [`crate::stop::finish`] fills it in.
        /// [`Near::TheSidesAreOne`], where the other side is w itself.
        /// [`Near::TheSidesAreOne`], where the scrutinee's side is the field itself (`m ≗ m` at a bare
        /// `Δc⁺ , ī`.
        /// A candidate at each of the first two types that have one.
        /// A live variable that no part of the side rules out; where more than one is left, the first in Δ's order.
        /// a with T; a type stands as its own type.
        /// after c's next explicit field.
        /// At a face check (14.5), the face: the values are typed under it alone.
        /// c.
        /// c.
        /// c.
        /// c.
        /// e₀.
        /// e₀.
        /// For each variable of the root's Δ and each field on the path, what the call does there. Of a call in another clause than the
        /// For how many of its dimensions each writes a pattern.
        /// G, which is a Π.
        /// G.
        /// G.
        /// h.
        /// h.
        /// h.
        /// How deep.
        /// How many dimensions c has: a pattern writes one for each, after the fields'.
        /// How many explicit fields c has.
        /// How many explicit patterns each has.
        /// How many it has.
        /// How many the pattern writes.
        /// In section 13, the stage at work.
        /// In some member it is of no kind at all.
        /// it has, and the type that is left after them, which is no function type.
        /// It is a node above that keeps it (11.8, 6).
        /// It is a record's pattern, and no tuple.
        /// It, and they.
        /// It.
        /// Its head form.
        /// Its head form.
        /// Its head form.
        /// Its kind.
        /// Its names, each with the type of its slot, and whether another clause has a constructor there.
        /// Its right side, the body's: `E[σ̂]`.
        /// leaf's: for each column at which that clause writes a constructor. In a block's refusal (11.9.2, 3): at which some clause of the caller does.
        /// place): "no refusal says 'declare a before a'".
        /// r, with its type.
        /// run of a refused declaration ([`crate::sem::Sem::seeking`]), false in the first; no decision of the match depends on it.
        /// rⱼ first, being the text's (19.3); then `pⱼ[θ]`.
        /// Sought in the second run (18.2).
        /// T's fields.
        /// T's head form.
        /// T: the type that the form gives what it matches on, with the blanks in it.
        /// That variable.
        /// The block's functions.
        /// The body's value first, being the text's (19.3), then the face's.
        /// The call, or the named hypothesis.
        /// The call.
        /// The call.
        /// The call.
        /// The call.
        /// The call.
        /// The call.
        /// The calls, in the text's order. The refusal stands at the first.
        /// The candidates that scope checking found for the pattern's name: none is X's.
        /// The candidates that were passed over.
        /// The clause.
        /// The clause.
        /// The clause.
        /// The clauses that are alive and have neither: a tuple pattern.
        /// The clauses with a constructor there.
        /// The clauses with a variable there.
        /// The clauses.
        /// The clauses.
        /// The client.
        /// The column and the path so far.
        /// The column j; or a place inside it, at which the call has a blank.
        /// The columns at which some clause of it writes a constructor, each with what bars it. None: no clause writes one.
        /// The columns of Σ at which the call repeats: what to write out.
        /// The constructor that the path wants.
        /// The constructors with no case.
        /// The declaration.
        /// The declaration.
        /// The entry at a pretype, or the cube.
        /// The entry of C that heads it; none where the walk ended at a form that it does not enter.
        /// The entry that is left out.
        /// The entry that stays.
        /// The entry that stays.
        /// The entry.
        /// The entry; none at [`Undesigned::Proof`], where no binder is made.
        /// The equation's position.
        /// The extension type: what is left of the declared type after the binders before it.
        /// The face.
        /// The field's position among c's declared fields.
        /// The field.
        /// The field.
        /// The first clause's leftmost open column: a tuple stands there beside a constructor.
        /// The first member whose goal stands in another than the first member's.
        /// The first member.
        /// The first part of the side that an instance can change, at its type; none if every part names `could_be`.
        /// The index and the path to the leaf.
        /// The index in `clauses` from which each covers all that it writes: none of those is a copy, and no clause above them is still open, which could make one a copy.
        /// The kernel's refusal, whole.
        /// The label at the case.
        /// The label at the case.
        /// The label, or the pattern if no label is at fault.
        /// The leaf.
        /// The member.
        /// The metavariable.
        /// The name's span.
        /// The name's span.
        /// The name's span.
        /// The name, as the call that the text lists for it.
        /// The name, in the second case.
        /// The name; none where the text has a blank for it.
        /// The no, of the type or of the value.
        /// The no.
        /// The no.
        /// The no.
        /// The no.
        /// The no; the step is its `by`.
        /// The no; which rule asked is its `by`.
        /// The node that asked.
        /// The opened binder's column: the first whose blank is still open.
        /// The part `v : D` at which the walk ended; a type, a dimension or a cofibration stands as its own
        /// The pattern at whose place it descends.
        /// The pattern's arity.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The pattern.
        /// The place.
        /// The position, from 0.
        /// The record's.
        /// The refuting equation, where one refuted the case.
        /// The rule and premise that was being asked.
        /// The rule and premise that was being asked.
        /// The rule and premise that was being asked.
        /// The rule that was asking; filled in like [`Fault::KernelRefused`]'s.
        /// The rule that was at work. The implementation does not know it, and leaves `None`;
        /// The scrutinee with T.
        /// The side: the target's is asked first.
        /// The slot's value and type.
        /// The slot's value and type.
        /// The slot's value and type.
        /// The slot's value and type.
        /// The slots' values by which 4.7's row 4 dropped it.
        /// The statement's left side, `f p̄σ`.
        /// The step that refuted it.
        /// The two sides.
        /// The two.
        /// The type at which the two are stated to be one.
        /// The type that is matched on, `X p̄ ū` or what computes to it. For the refusal's words alone: the pattern is refused from the type's head (18.7).
        /// The type.
        /// The value that is come to, and its type.
        /// The value there.
        /// The value.
        /// The values asked about.
        /// The variable.
        /// The witness.
        /// Their recursion variables.
        /// type.
        /// u's.
        /// v's.
        /// w.
        /// What could be moved: the indexed argument first (14.4's remedies). Empty at the case's own cube.
        /// What head form T has.
        /// What head form T has.
        /// What head form the type has.
        /// What is left.
        /// What is wrong.
        /// What it names.
        /// What stands where that binder is wanted.
        /// What the cube came from.
        /// What the cube came from.
        /// What the tree says.
        /// What was wanted of it.
        /// What was wanted.
        /// Where it is the type of what the call has at a place: that place. Then `position` is not told.
        /// Where it occurs.
        /// Where the clauses agree and the declared type is too short: how many explicit binders
        /// Where.
        /// Whether a clause of another member calls it.
        /// Whether a clause of the member calls a function of the block.
        /// Whether every clause writes a constructor there: then another such column stands before it.
        /// Whether it is a case of an absurd split.
        /// Whether the call names a [`crate::text::CallArg::Local`].
        /// Whether the call writes a blank there.
        /// Whether the type of the entry at that place has one element: then what the call writes there converts
        /// Whether z's field comes EARLIER in c's type than the patterns before the name reach; otherwise it comes
        /// Which face, of which cube.
        /// Which it is.
        /// Which parameter, from 0.
        /// Which premise.
        /// Which.
        /// Which.
        /// Why the reach starts at e₀: the call and the place, or the index and the path to its leaf.
        /// Why the reach starts there.
        /// Why the type has none.
        /// Why X has none.
        /// with the entry, and to write the variable is the remedy. For the words alone: sought in the second
        /// X.
        /// X.
        /// X.
        /// x.
        /// x; at an indirect slot, nothing.
        /// x; at an indirect slot, nothing.
        /// x; nothing where the scrutinee is no variable of Δ (12.1, 13.3).
        /// y.
        /// y.
        /// y.
        /// Δ at the case's end.
        /// Δ there, as far as whoever made the fault had it.
        /// Δ.
        /// Λ.
        above: bool,
        absurd: bool,
        asked: Asked,
        asked: Asked,
        asked: Asked,
        asked: Option<Asked>,
        asked: Option<Asked>,
        at: FaceAt<T>,
        barred: Vec<Barred<T>>,
        before: T::Var,
        blank: bool,
        bound_by_a_local_elim: bool,
        call: CallAt<T>,
        call: CallAt<T>,
        call: CallAt<T>,
        call: CallAt<T>,
        call: CallAt<T>,
        call: CallAt<T>,
        call: CallAt<T>,
        call: CallAt<T>,
        CallAt {
        called: bool,
        calls: bool,
        calls: Vec<Pulls<T>>,
        candidates: [T::Con; 2],
        candidates: Vec<T::Con>,
        cannot_be_shared: bool,
        case: Box<Label<T>>,
        case: Box<Label<T>>,
        clause: ClauseAt<T>,
        clause: ClauseAt<T>,
        clause: ClauseAt<T>,
        clause: ClauseAt<T>,
        clauses: Vec<ClauseAt<T>>,
        clauses: Vec<ClauseAt<T>>,
        clauses: Vec<ClauseAt<T>>,
        client: Client,
        closed_by: ClosedBy,
        closed_by: ClosedBy,
        column: u32,
        column: u32,
        columns: Vec<Column<T>>,
        constructor: T::Con,
        constructor: T::Con,
        constructor: T::Con,
        constructor: T::Con,
        could_be: WhyEntry<T>,
        counts: Vec<u32>,
        cube: CubeOrigin<T>,
        cube: CubeOrigin<T>,
        declared: Option<(u32, T::V)>,
        depth: u32,
        differs: Differs<T>,
        differs: Differs<T>,
        differs: Differs<T>,
        differs: Differs<T>,
        differs: FunctionId,
        dimensions: u32,
        dimensions: u32,
        dropped_by: Vec<Typed<T::V>>,
        Ended::Refused(failed)
        Ended::Stopped(stop)
        entries: Vec<WhyEntry<T>>,
        entry: Option<WhyEntry<T>>,
        entry: WhyEntry<T>,
        entry: WhyEntry<T>,
        entry: WhyEntry<T>,
        entry: WhyEntry<T>,
        entry: WhyEntry<T>,
        Err(Ended::Refused(failed)) => Ok(Err(failed)),
        Err(Ended::Stopped(stop)) => Err(stop),
        face: T::Cof,
        Failed(Box::new((
        family: T::Sort,
        family: T::Sort,
        family: T::Sort,
        family: T::Sort,
        field: Typed<T::V>,
        field: usize,
        field: WhyEntry<T>,
        field: WhyEntry<T>,
        fields: u32,
        fields: Vec<T::Field>,
        first: FunctionId,
        first_of_the_reach: WhyEntry<T>,
        first_of_the_reach: WhyEntry<T>,
        found: u32,
        found: u32,
        goal: T::V,
        goal: T::V,
        goal: T::V,
        head: HeadKind,
        head: HeadKind,
        head: HeadKind,
        head: HeadKind,
        head: HeadKind,
        head: HeadKind,
        headed_by: Option<T::Var>,
        in_every_clause: bool,
        invariant: Invariant,
        kind: FaceKind<T>,
        labeled: bool,
        lacks: NoArgument<T>,
        leaf: Typed<T::V>,
        left: T::V,
        left: T::V,
        left_out: Vec<T::Con>,
        limit: T::Limit,
        match head {
        match head {
        match head {
        match head {
        match self {
        match self {
        match self {
        match self {
        matches!(&self.0.0.0, Why::Stuck(stuck)
        matches!(self.0.0.0, Why::MissingCase { .. })
        member: FunctionId,
        members: Vec<FunctionId>,
        meta: T::Meta,
        misfit: Misfit<T>,
        name: Option<PatVar>,
        name: T::At,
        name: T::At,
        name: T::At,
        named: Option<PatVar>,
        named: PatVar,
        named: PatVar,
        named: PatVar,
        names: T::Var,
        names: Vec<(PatVar, T::V, bool)>,
        near: Option<Near>,
        near: Option<Near>,
        near: Option<Near>,
        node: Asked,
        not_before: Box<NotBefore<T>>,
        not_before: Box<NotBefore<T>>,
        not_before: Box<NotBefore<T>>,
        not_before: Box<NotBefore<T>>,
        not_before: Box<NotBefore<T>>,
        not_before: Box<NotBefore<T>>,
        not_before: Box<NotBefore<T>>,
        Ok(r) => Ok(Ok(r)),
        one_element: bool,
        over: Vec<WhyEntry<T>>,
        parameter: u32,
        part: Option<Typed<T::V>>,
        part: Typed<T::V>,
        passed: Vec<Passed<T>>,
        path: PatPlace<T>,
        path: TargetPlace<T>,
        pattern: T::At,
        pattern: T::At,
        pattern: T::At,
        pattern: T::At,
        pattern: T::At,
        pattern: T::At,
        pattern: T::At,
        pattern: T::At,
        place: PatPlace<T>,
        place: PatPlace<T>,
        place: T::At,
        place: T::At,
        place: T::At,
        place: T::At,
        place: T::At,
        place: T::At,
        place: T::At,
        places: Vec<T::At>,
        position: u32,
        position: u32,
        refusal: T::Kernel,
        refuted_by: Option<Box<Equation<T>>>,
        rest: T::V,
        right: T::V,
        scrutinee: Typed<T::V>,
        scrutinee_head: ValueKind,
        self
        self
        self
        self
        self
        self.0.0
        self.0.1 = Some(live);
        self.0.1.as_deref()
        self.0.2 = places;
        self.0.3 = hypotheses;
        self.0.4 = equations;
        self.0.5 = Some(nodes);
        self.0.5.as_ref()
        side: Side,
        slot: Typed<T::V>,
        slot: Typed<T::V>,
        slot: Typed<T::V>,
        slot: Typed<T::V>,
        sort: T::Sort,
        stage: Option<Stage>,
        starts_there_for: ReachStart<T>,
        starts_there_for: ReachStart<T>,
        state: Vec<WhyEntry<T>>,
        state: Vec<WhyEntry<T>>,
        state: Vec<WhyEntry<T>>,
        step: Option<Asked>,
        target_head: ValueKind,
        to_move: Vec<WhyEntry<T>>,
        to_write_out: Vec<u32>,
        too_late: bool,
        tree_refutes: bool,
        ty: T::V,
        ty: T::V,
        ty: T::V,
        ty_head: HeadKind,
        type_at: Option<PatPlace<T>>,
        under: Option<T::Cof>,
        value: Typed<T::V>,
        value: Typed<T::V>,
        value: Typed<T::V>,
        value: Typed<T::V>,
        values: Vec<Typed<T::V>>,
        variable: PatVar,
        variable: WhyEntry<T>,
        variables: Vec<WhyEntry<T>>,
        wanted: Derived<T>,
        wanted: Derived<T>,
        wanted: T::Con,
        wanted: T::V,
        wanted: u32,
        what: Undesigned,
        which: MutualWhy<T>,
        whole_from: usize,
        with_a_constructor: Vec<ClauseAt<T>>,
        with_a_tuple: Vec<ClauseAt<T>>,
        with_a_variable: Vec<ClauseAt<T>>,
        witness: Typed<T::V>,
        writes: u32,
        x: Option<WhyEntry<T>>,
        x: Option<WhyEntry<T>>,
        x: Option<WhyEntry<T>>,
        x: WhyEntry<T>,
        y: WhyEntry<T>,
        y: WhyEntry<T>,
        y: WhyEntry<T>,
        }
        }
        }
        }
        }
        }
        }
        }
        }
    (Why<T>, Label<T>, <T as Types>::At, H),
    // ---- no premise said no
    // ---- section 11: recursion
    // ---- section 12: the local elim
    // ---- section 4: the tree
    // ---- section 7: the equations
    // ---- sections 13 and 14: the statement of a clause; faces
    // ---- sections 5, 8, 14, 15: a split, an opening
    /// "Lives before" said yes and the walk found nothing (17.2).
    /// "no":** this crate has not compared the two sides. The KERNEL does, once the function is admitted, and by then
    /// (18.6).
    /// (21.2.72b). For the advice.
    /// (7.10). Known in the first run.
    /// ([`crate::state::State::equations`]). No text names one. Where a refusal's terms are stuck on one, `owned` can say what
    /// ([`crate::state::State::places`]). By it `owned` says which argument of the function a variable is, or of
    /// (i) Γ , Δ is a well-typed telescope and G a type over it.
    /// (ii) No value in the state names a variable that has left Δ.
    /// (iii) Every slot's value has its slot's type.
    /// (iv) Δ's order is the order in which the emitted term binds. No check makes this one: it is a
    /// (Made by elim.rs, `the_blanks`.)
    /// 11.3, 6; 12.6: no call is left at a leaf. 11.9.2, 3: no call of a block descends nowhere.
    /// 11.4: depth one at a type with no `Below`.
    /// 11.5, 1: `ps` lives before the reach's first entry e₀.
    /// 11.5, 2; 14.8: every entry of Σ can be bound again.
    /// 11.5, the indices, 5: an index leaf is fixed or a variable.
    /// 11.8, 2: going down a call's argument along the path at which the call descends, at a step `.k` the value's type has a
    /// 11.8, 2: the head form along a path.
    /// 11.8, 3: `rⱼ ≡ pⱼ[θ]` at an entry left in place.
    /// 11.8, 4: a call is to be served at a recursion node whose Δᵍ holds an entry that STAYS (a variable
    /// 11.8, 5; 12.4: a `refl` of the call; the type of an argument.
    /// 11.9.2, 3: a member has no column that could be its recursion variable, whatever the block's calls do.
    /// 11.9.2, 3: a smallest set of the block's calls that no choice of recursion variables serves.
    /// 11.9: sorts of one signature; parameters that convert; at most one member on a sort with a path constructor.
    /// 12.1: under a written motive there is a case for each constructor.
    /// 12.1: with a motive for each type of a signature, a case's name stands for a constructor of one of them.
    /// 12.2, 12.3: the form has an expected type. The form's span is the refusal's.
    /// 12.2: after its implicit binders, G binds a term at a data type.
    /// 12.2: G's head form is a Π over a data type.
    /// 12.4, under ONE written motive at a `mutual` family: the field is of ANOTHER sort of the signature, for which no
    /// 12.4: `(r → h)` stands on a field of the case's own constructor.
    /// 12.4: a blank is decided. `(r → h)` is the call `λ w̄. self {_ …} (r w̄)`, with a blank at every binder
    /// 12.4: on a recursive field.
    /// 13.7: the clause holds. Whether it is the text's fault or antt's is 13.9's. **It holds no token of a
    /// 14.4 (a): every face of every cube before x is a neighbor's.
    /// 14.5: the tree has at a face the value that is demanded there.
    /// 15.2, asked at any step: the type of what stays lives before the variable in hand.
    /// 15.5 (a): at an entry at a pretype a clause writes a variable or a blank.
    /// 3.8, 14.1 (b): the clauses write patterns for all the dimensions of an extension type in the declared type, or for none.
    /// 3.8, 15.6: a proof that would come into Δ; 11.8, 4.
    /// 4.1, 3.8: the clauses have one number of patterns, and the declared type has that many
    /// 4.1: a clause names no hypothesis.
    /// 4.1: a variable occurs once on a left-hand side.
    /// 4.4: a clause takes the one case in which later clauses are alive.
    /// 4.5: some column qualifies.
    /// 4.6: `{z = p}` names an implicit field of c that no earlier pattern of this constructor pattern has taken.
    /// 4.6: `{z = p}` names an implicit field of c.
    /// 4.6: `{z = p}` stands where the type's order has z: after the explicit patterns that come before z's field in c's
    /// 4.6: a pattern writes as many explicit arguments as c has explicit fields and dimensions.
    /// 4.6; 13.3, 3: the pattern's constructor is one of X's (18.7).
    /// 4.7, row 7; 12.5: a constructor pattern's slot holds a live variable or a value with a head
    /// 4.8; 12.2: a case that no clause reaches is refuted by its own equations; at an absurd
    /// 4.9: a clause went to several cases, and came to a leaf in none.
    /// 4.9: a written clause's case is not refuted, and 4.7 has not dropped the clause from every
    /// 5.1, 8.1, 11.5, 14.6, all by 15.2: the type of an entry that stays lives before the variable
    /// 5.1; 12.1; 13.3, 3: T has head form `X ps ē`.
    /// 5.1; 15.4: G is a Kan type.
    /// 6.3, asked at 7.5 and 7.6: the type of each entry that the step leaves out lives before w.
    /// 7.1 to 7.7: no step's guard said yes.
    /// 7.2b: T is a record type, no side is a candidate, and a side is not shut (2.3e): at an instance it could be a live
    /// 7.5, 7.6, 8.2; 14.4 (b): no cube with a face stands between the equation in hand and the
    /// 7.5, case 2: T lives before f; u lives before f, or does but for Σ°.
    /// 7.6, 3: T lives before w.
    /// 7.6, 4: the other side lives before w: a *crossing*.
    /// 7.8: an equation is stuck.
    /// 8.1; 4.7, row 2; 13.3, 4: a record's pattern names each field of T once, or with `..` at most once, where it may.
    /// 8.1; 4.7, row 2; 13.3, 4: of the pattern's arity.
    /// 8.1; 4.7, row 2; 13.3, 4: T's head form is a record type.
    /// [`Sem::first_stop`] was asked when nothing had stopped (19.7).
    /// `h_z` of an `ind` node (11.6): of the field z, with the pattern place at which z stood, if at one. What stands there now,
    /// `rec` node ([`crate::state::State::hypotheses`]). A clause names none: its author writes the recursive call. Where a
    /// A `rec` node (11.7).
    /// A call as a refusal tells it.
    /// A call that counts does not repeat at this place: it WRITES something other than the entry's own variable
    /// A cofibration's.
    /// A component of one.
    /// A conversion at the leaf fails, or one name has two values (13.8, 1 and 2).
    /// A cube.
    /// A cubical subtype.
    /// A cycle at no live variable of Δ (7.4).
    /// A data type.
    /// A debug build's type check of a value handed to a judgment fails (19.9, 2).
    /// A declared record.
    /// A derived definition that the declaration's shape promises is not there, and was not refused
    /// A dimension's binder.
    /// A field has no part, and no `..` stands for it.
    /// A head constructor on each side, at a type with path constructors (14.7).
    /// A head constructor on each side, at an indexed family (7.3).
    /// A hypothesis, or a `Below` argument.
    /// A judgment still waits on a metavariable when the waiting ends (2.11, 16.5): refused.
    /// A judgment stopped, and the stop is on its way to a [`crate::stop::finish`].
    /// A label is written twice.
    /// A limit was met (18.5): could not tell.
    /// A live variable of Δ.
    /// A local `elim` (12.2, 12.3).
    /// A path constructor.
    /// A path or extension type.
    /// A point constructor.
    /// A proof `[φ]` among the binders that the match would bring into Δ (3.8): refused at the root, whether
    /// A proof's.
    /// A record type with no declaration: a × type.
    /// A split's case (5.2).
    /// A term's binder, at a type that is no data type.
    /// A universe.
    /// A variable.
    /// A Π.
    /// An equation.
    /// An index's leaf names the entry: the index, and the path to the leaf.
    /// An invariant of 3.9 fails (debug builds).
    /// an opening in the equations made (8.2) has no slot in the label, and is found by this list alone.
    /// An opening in the equations, with the component's path (8.2).
    /// and is told only if the kernel says no ([`crate::sem::Sem::to_confirm`]).
    /// Another former.
    /// antt's own failure (18.4).
    /// Anything else.
    /// at a pretype; a dimension that 15.3's rider keeps). `f r̄` is a function of all of Δᵍ, and the
    /// author's `z` is not shown as `z'`. For the words only.
    /// binders.
    /// can be stuck on their order, where the tuple pattern for such a variable, or its parts as arguments, would go by fields
    /// case.
    /// clause, every case is. The clause skeleton is the refusal's label.
    /// constructor.
    /// context may hold more than `Γ ; Δ`: a binder that has left Δ, or the old binder of an entry that
    /// Each entry that stays is shared.
    /// For `owned` (18.2); it gives back the implementation's own types.
    /// For the words only: nothing in this crate reads it.
    /// H, the `Below` argument of a `rec` node (11.7): the record of the hypotheses at every smaller part.
    /// hypothesis is not: it was stated with that entry left where it stood. Told at the call's span, with
    /// In a block of functions the reach is all of Δ₁ (11.9).
    /// in hand. Within the equations the same premise is [`StuckAt::Stays`].
    /// It descends.
    /// It is not the node's split variable, and its type has no `Below`.
    /// It repeats.
    /// it was solved; they are live no more. A whole solution leaves the constructor's fields where they stand, and a later equation
    /// Its binder; a cube's first dimension. `owned` has its name from this.
    /// Its slot, if the text can name it.
    /// Its type has no `Below`, and it is not the leftmost column at which every clause of the member writes a constructor.
    /// Its type has no head form at a data type.
    /// Its type's head form is no data type's.
    /// Its type; a cube has none.
    /// made from a Rust name (18.3, rule C, 1).
    /// Made where the premise fails.
    /// motive is written: its motive is the constant `Unit`, so there is no hypothesis to name.
    /// name follows after a dot. It is no code: a code is written out at the owned variant, and is never
    /// Neither.
    /// No binder: what is left of the type after the implicit binders, and its head form.
    /// No clause of the member writes a constructor there.
    /// None: stuck.
    /// Of which function of the block: its columns are that function's, and not the caller's.
    /// only: nothing in this crate reads it.
    /// or not its face can hold, and whether or not the tree has a split. No binder is made, so there is no entry.
    /// property of the emitting code.
    /// record type with a field k for its head form.
    /// refusal is its own and lies with the implementation: `owned` gives that one back.
    /// refusal's terms show one, `owned` says what it is, and does not advise to name it. For the words only: nothing in
    /// refused declaration alone, where the match is refused already ([`crate::split::split`]): for the words only.
    /// some candidate of the pattern's name.
    /// T's head form is a record type with a field: a variable there is solved whole, so its parts, declared as arguments of
    /// T, the two sides by name, the place, the index position that it descends from.
    /// that the form opens (12.2), and the field's type is to decide each, by forced solutions only.
    /// The call.
    /// The callee's column, from 0.
    /// The caller's column.
    /// The candidate.
    /// The case's constructor; none at a `rec` node's equation, where no case is in hand (11.7).
    /// The column.
    /// The elaborator refused something outside this crate, a clause's body say (9.7, 13.6). The
    /// the entry.
    /// The face.
    /// The fault with the rule that was asking, where it has a place for one that is still empty.
    /// The field takes implicit arguments, and its part is no blank.
    /// The kernel refuses a lowered match anywhere but at a face, an overlap or 13.7's check.
    /// The kind of the face (14.1).
    /// The match is refused.
    /// The member in whose clause it stands.
    /// The members' goals stand in one universe.
    /// The parameter at this position is read alike in every member.
    /// The pattern ends in `..`, and names a field that cannot be named here.
    /// The place.
    /// The recursion variables' sorts are of one signature.
    /// the refusal's label says.
    /// The refusal, with the nodes above the state at which it was made. By them `owned` shows a hypothesis as the call whose value it is (20.7a). For the words
    /// The refusal, with the pattern place of each live binder that stands at one
    /// The refusal, with those of the live binders that are a hypothesis of an `ind` node or the `Below` argument of a
    /// The refusal, with those of the live binders that are the proof of an index equation (3.6), each with its type
    /// The refusal, with Δ's binders as they stood ([`crate::state::State::live`]). An implementation's
    /// The run rests on a declaration whose derived definitions were refused (18.6): skipped.
    /// the scope of Λ's binders has ended; so the refusal is made beforehand, where its values can be read back,
    /// The sides convert (7.10).
    /// The span of the split, or of the node.
    /// The statement of a clause (13.4).
    /// The statement's walk and the tree disagree on whether a case is refuted (13.5).
    /// The step and the premise that said no.
    /// The two sides are one variable, or one component of one: deletion, which is not taken
    /// The type has no such field.
    /// The variables at record types that EARLIER equations of this run have solved whole, in that order, each as it stood when
    /// The variant's name in this crate, for a test's line or a log; at [`Why::Stuck`] and [`Why::Internal`], the inner arm's
    /// Their level arguments are the same.
    /// their own, could go where it cannot. For the advice.
    /// Their parameters convert. With the first member whose parameter is another than the first member's.
    /// there (11.2 reads a call's text).
    /// These fields of the declared record cannot be named here, and no `..` leaves them out.
    /// they come to with it put to `refl`, and does not advise to name it. For the words only: nothing in this crate reads it.
    /// this crate reads it.
    /// type, and before the next. A rule of the surface, read off the text and the declaration alone.
    /// variable that the step solves or opens.
    /// variable, or a component of one, which Binder would solve whole.
    /// w or f, if one was chosen.
    /// W1 fails on what the walk wrote (every build).
    /// W2 fails (debug builds): a' and a at T.
    /// was bound again, under the same name. With this list `owned` prints in `Γ ; Δ` alone, so that the
    /// What [`Failed::among`] was given; none where the refusal was made with no state in hand.
    /// What [`Failed::beneath`] was given; none where the refusal was made with no state in hand.
    /// What [`Failed::placed`] was given; empty where the refusal was made with no state in hand.
    /// What [`Failed::with_equations`] was given; empty where the refusal was made with no state in hand.
    /// What [`Failed::with_hypotheses`] was given; empty where the refusal was made with no state in hand.
    /// What bars it, if anything does.
    /// What bars it.
    /// What bars that one.
    /// What kind of entry it is.
    /// What the call does there.
    /// What the cube came from.
    /// Where it descends there: another call that does neither there. Sought in the second run.
    /// Where it descends. "A proper part" is read at the column's data type where that is in hand, and else at the data type of
    /// Where the equation arose.
    /// Where.
    /// Where.
    /// Whether it is 14.4 (b)'s wall, at the cube of the case that put the equation: there nothing is named to be moved.
    /// Whether it is 4.8's missing case, be it a case of an absurd split that is not refuted. Asked in the second run of a
    /// Whether it is a copy, and which rule bound it again.
    /// which argument's pattern it is a part, and finds the name that the text gives it. A component that
    /// Which.
    /// Which.
    /// Why.
    ACycleAtNoLiveVariable,
    ArgumentOfACallAtNoRecord {
    Arity {
    ASideMayBecomeAVariable {
    Ask, Asked, Client, ClosedBy, Derived, FaceKind, Sem, Side, Stage, TypeHead, Typed, Types,
    AtNoDataType {
    Below,
    BinderCrossing {
    BinderType {
    Block,
    BroughtInThatStays,
    Call {
    CallDiffers {
    CallHasNoHead {
    CallsEquationFails {
    CaseLeftOut {
    ClauseNotConfirmed {
    Cofibration,
    Component,
    Con,
    ConstructorArity {
    ConstructorOfTwoTypes {
    CoversNothing {
    CrossesACube {
    Cube,
    Data,
    DeclaredRecord,
    DerivedLacks {
    Descends,
    Dimension,
    Equation,
    ExpectedRecord {
    Ext,
    FaceNotMet {
    Field {
    Field(Option<PatPlace<T>>),
    FieldNamedAgain {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn from(failed: Failed<T, H>) -> Self {
    fn from(head: &Formed<T>) -> HeadKind {
    fn from(head: &Head<T>) -> ValueKind {
    fn from(head: &TypeHead<T>) -> HeadKind {
    fn from(head: &ValueHead<T>) -> ValueKind {
    fn from(stop: Stop) -> Self {
    Former,
    GoalHasNoArgument {
    GoalIsAPretype {
    GoalIsNoFunction {
    HeadsAtAnIndexedFamily,
    HeadsAtPathConstructors,
    Hidden(T::Record, Vec<T::Field>),
    Hypothesis,
    HypothesisBlank {
    HypothesisOfNoRecursiveField {
    HypothesisOnANestedPattern {
    HypothesisWhereNoMotiveIsWritten {
    IllTypedToAJudgment {
    Inaccessible {
    Index(TargetPlace<T>),
    IndexLeaf {
    Internal(Fault<T>),
    KernelRefused {
    LabelsDoNotFit {
    LeafDiffers {
    LeftOut {
    LeftOut(T::Field),
    LevelArguments,
    Limit {
    LocalElim,
    match made {
    MissingCase {
    MutualBlock {
    NamedOutOfOrder {
    NamesAHiddenOne(T::Record, T::Field),
    NamesWhatHasLeft,
    Neither,
    NoBelow {
    NoBelow {
    NoBelow(ClosedBy),
    NoChoiceServes {
    NoConstructor,
    NoDataType,
    NoExpectedType,
    NoHeadForm,
    None {
    NonLinear {
    NoRecursionVariable {
    NoStep {
    NoSuchField {
    NoSuchField(FieldLabel<T>),
    NotData {
    NotDesigned {
    NotExactSplit {
    NothingStopped,
    NotStructural {
    NoWitness {
    Opening(Vec<T::Field>),
    Option<Nodes<T>>,
    Option<Vec<<T as Types>::Var>>,
    Order,
    Other,
    Overlap {
    ParameterKinds {
    Parameters(Differs<T>, FunctionId),
    ParametersInTheReach {
    PathCon,
    PatternAtAPretype {
    Pi,
    Proof,
    Proof,
    pub arose: Arose<T>,
    pub at: StuckAt<T>,
    pub at: T::At,
    pub at: T::At,
    pub at_a_record: bool,
    pub bar: Bar,
    pub barred_by: Option<CallAt<T>>,
    pub call: CallAt<T>,
    pub caller: FunctionId,
    pub candidate: WhyEntry<T>,
    pub chosen: Option<WhyEntry<T>>,
    pub constructor: Option<T::Con>,
    pub copy_of: Option<Asked>,
    pub cube: CubeOrigin<T>,
    pub descends: Vec<Across<T>>,
    pub does: Descent,
    pub equation: Equation<T>,
    pub face: T::Cof,
    pub fn among(mut self, live: Vec<T::Var>) -> Failed<T, H> {
    pub fn asked_by(self, by: Asked) -> Fault<T> {
    pub fn beneath(mut self, nodes: Nodes<T>) -> Failed<T, H> {
    pub fn equations(&self) -> &[(T::Var, T::V)] {
    pub fn hypotheses(&self) -> &[Hypothesis<T>] {
    pub fn into_parts(self) -> (Why<T>, Label<T>, T::At, H) {
    pub fn is_a_missing_case(&self) -> bool {
    pub fn live(&self) -> Option<&[T::Var]> {
    pub fn name(&self) -> &'static str {
    pub fn new(why: Why<T>, label: Label<T>, at: T::At, here: H) -> Failed<T, H> {
    pub fn nodes(&self) -> Option<&Nodes<T>> {
    pub fn of(call: &Call<T>) -> CallAt<T> {
    pub fn placed(mut self, places: Vec<Placed<T>>) -> Failed<T, H> {
    pub fn places(&self) -> &[Placed<T>] {
    pub fn with_equations(mut self, equations: Vec<(T::Var, T::V)>) -> Failed<T, H> {
    pub fn with_hypotheses(mut self, hypotheses: Vec<Hypothesis<T>>) -> Failed<T, H> {
    pub from: PatPlace<T>,
    pub from_barred: Option<Bar>,
    pub id: CallId,
    pub id: ClauseId,
    pub kind: EntryKind,
    pub kind: FaceKind<T>,
    pub of: FunctionId,
    pub place: PatPlace<T>,
    pub place: PatPlace<T>,
    pub slot: Option<Slot>,
    pub solved_whole: Vec<WhyEntry<T>>,
    pub split: T::At,
    pub to: u32,
    pub to_barred: Option<Bar>,
    pub ty: Option<T::V>,
    pub var: T::Var,
    pub why: PassedWhy,
    pub(crate) fn is_at_the_cases_own_cube(&self) -> bool {
    ReachNotMovable {
    RecNode,
    Record,
    Refused(Failed<T, H>),
    RefusedOutside,
    Repeats,
    RestsOn {
    Scope {
    Signature,
    Slots,
    Split,
    SplitInsideACube {
    StateBroken {
    Statement,
    Stays {
    Stays(WhyEntry<T>),
    StaysOver {
    Stopped(Stop),
    Stuck(Box<Stuck<T>>),
    Stuck,
    Subtype,
    TakesImplicits(T::Field),
    Telescope,
    TheSidesAreOne,
    TheSidesConvert,
    TooFewDimensions {
    TupleArity {
    Twice(FieldLabel<T>),
    Universe,
    Universes {
    Unreachable {
    ValueHead,
    Variable,
    Variable,
    Vec<(<T as Types>::Var, <T as Types>::V)>,
    Vec<Hypothesis<T>>,
    Vec<Placed<T>>,
    WaitsOn {
    WalkAndTreeDiffer {
    WitnessDiffers(Differs<T>),
    WitnessNames {
    WrongConstructor {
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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
);
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 18.3: the enum
// 18.4: what is an internal error
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The structs of data that the variants share (18.3, "How the fields are written")
//!
//!
//! **One variant for each premise that can fail** (18.3). A variant is drawn from what was in hand,
//! a `Place` a span, a `Compared` a [`Differs`], a `Skeleton` a [`Label`].
//! A match ends in one of four ways (18.1): admitted, refused, could not tell, internal; and no code
//! an exhaustive `match` on [`Why`] and on the enums nested in it.
//! and small enums. It holds no `String`, and nothing here formats a sentence. The second stage, the
//! has its twin: a `Term` is a value, a `Valued` a [`Typed`], a `Name` a declared thing or a binder,
//! made where the premise fails, whose fields are values with their types, declared things, spans
//! not from what its sentence will print. Where 18.3's tables have an owned type, the variant here
//! owned finding with its code and its words, is made outside this crate by one function, `owned`,
//! Refusals as data (section 18): [`Why`], [`Failed`], and the small enums that ride on them.
//! turns one into another. A refusal is made in two stages (18.2). The first is here: a [`Failed`],
///
/// 14.5: at which face of a cube, or of a copy, the body does not meet what is demanded. (14.9's overlap of two
/// [`Made`] in the form of 19.8's signatures, for the functions that the elaborator calls.
/// `NotStructural`'s row for a variable of the root's Δ, or a field on the path (18.3).
/// `Result<R, Ended>` says what 19.8's `Ask<Result<R, Failed>>` says, and lets `?` pass either on.
/// A [`Failed`] at an implementation's types.
/// A call of a block, with every pair of columns between which it descends (11.9.2, 3).
/// A call, by its number and its span.
/// A clause, by its number and its span.
/// A column at which some clause of a member writes a constructor, with what bars it (11.9.2, 3).
/// A live binder that is a hypothesis, with what it is one of ([`Failed::with_hypotheses`]).
/// A live binder with the pattern place at which it stands (11.1).
/// A pair of columns between which a call of a block descends (11.9.1).
/// A recursion candidate that was passed over, with its reason (11.3, 3).
/// A stuck equation (7.8; 18.3, section 7): the fields that every arm has, and the arm.
/// An entry of the state, as a refusal tells it (18.2's `Entry`).
/// antt's own failures (18.4): each shown by one text, and none told as the text's fault.
/// clone of the context where it failed. It is boxed. `H` is the implementation's [`Sem::Here`].
/// How a part of a match ends, if not with what it was to make: with a stop that nobody has yet
/// in the patterns ([`Failed::placed`]), which of them are hypotheses ([`Failed::with_hypotheses`]), which the proofs of
/// index equations ([`Failed::with_equations`]), and the nodes above ([`Failed::beneath`]).
/// the ends at which no premise said no.
/// The first stage of a refusal (18.2): why, the label `f p̄` as it stood, the span of text, and a
/// The head form of a type, as a refusal tells it.
/// The head form of a value, as a refusal tells it (`NoStep`'s two sides).
/// The invariants of 3.9.
/// The kind of an entry (18.2).
/// The step and the premise at which an equation is stuck (18.3). Each arm has a code of its own.
/// turned into a refusal (19.7), or with a refusal.
/// visits is the elaborator's to check: a visit under a disjunction is no work of this crate's.)
/// What 15.6 has not designed.
/// What a [`Failed`] holds: 18.2's four, the live binders ([`Failed::among`]), where they stand
/// What a call does at a place (11.2).
/// What a function type has where 12.2 wants a term's binder at a data type ([`Why::GoalHasNoArgument`]).
/// What a hypothesis is one of.
/// What every rule's function gives back: what it was to make, or how the match ended.
/// What is near a stuck equation: for the words only (18.3).
/// Where an equation arose (18.3, section 7's `arose`).
/// Which premise of 11.9 failed.
/// Why a column of a member of a block cannot be its recursion variable, whatever the block's calls do (11.9.2, 1).
/// Why a match was not admitted: one variant for each premise that can fail (18.3), and five for
/// Why a record's pattern does not fit a record type (8.1), in the order of asking.
/// Why a recursion candidate was passed over (11.3, 3).
/// Why the reach starts where it does (11.5).
copy_type!(CallAt);
copy_type!(ClauseAt);
copy_type!(WhyEntry);
impl<T: Types, H> Failed<T, H> {
impl<T: Types, H> From<Failed<T, H>> for Ended<T, H> {
impl<T: Types, H> From<Stop> for Ended<T, H> {
impl<T: Types> CallAt<T> {
impl<T: Types> Clone for HypothesisOf<T> {
impl<T: Types> Clone for ReachStart<T> {
impl<T: Types> Fault<T> {
impl<T: Types> From<&Formed<T>> for HeadKind {
impl<T: Types> From<&Head<T>> for ValueKind {
impl<T: Types> From<&TypeHead<T>> for HeadKind {
impl<T: Types> From<&ValueHead<T>> for ValueKind {
impl<T: Types> Why<T> {
pub enum Arose<T: Types> {
pub enum Bar {
pub enum Descent {
pub enum Ended<T: Types, H> {
pub enum EntryKind {
pub enum Fault<T: Types> {
pub enum HeadKind {
pub enum HypothesisOf<T: Types> {
pub enum Invariant {
pub enum Misfit<T: Types> {
pub enum MutualWhy<T: Types> {
pub enum Near {
pub enum NoArgument<T: Types> {
pub enum PassedWhy {
pub enum ReachStart<T: Types> {
pub enum StuckAt<T: Types> {
pub enum Undesigned {
pub enum ValueKind {
pub enum Why<T: Types> {
pub fn as_asked<T: Types, H, R>(made: Result<R, Ended<T, H>>) -> Ask<Result<R, Failed<T, H>>> {
pub struct Across<T: Types> {
pub struct Barred<T: Types> {
pub struct CallAt<T: Types> {
pub struct ClauseAt<T: Types> {
pub struct Column<T: Types> {
pub struct FaceAt<T: Types> {
pub struct Failed<T: Types, H>(Box<Whole<T, H>>);
pub struct Passed<T: Types> {
pub struct Pulls<T: Types> {
pub struct Stuck<T: Types> {
pub struct WhyEntry<T: Types> {
pub type FailedOf<S> = Failed<<S as Sem>::T, <S as Sem>::Here>;
pub type Hypothesis<T> = (<T as Types>::Var, HypothesisOf<T>);
pub type Made<S, R> = Result<R, Ended<<S as Sem>::T, <S as Sem>::Here>>;
pub type Placed<T> = (<T as Types>::Var, PatPlace<T>);
type Whole<T, H> = (
use crate::judge::{Differs, Formed, Head, NotBefore};
use crate::sem::{
use crate::state::{CubeOrigin, Equation, Label, Nodes, Slot, TargetPlace};
use crate::stop::Stop;
use crate::text::{Call, CallId, ClauseId, FieldLabel, FunctionId, PatPlace, PatVar};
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
};
