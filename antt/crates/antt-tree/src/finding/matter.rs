



                KernelKind::CofibrationNotEntailed
                KernelKind::CofibrationNotEntailed
                KernelKind::CofibrationNotEntailed
                KernelKind::CofibrationNotEntailed
                KernelKind::ResourceLimit
            KernelRejected::DeadFaceOfAnExtensionType { .. } => KernelKind::ExtBoundaryScope,
            KernelRejected::DerivedDefinitionAtTooLargeALevel { .. } => KernelKind::LevelTooLarge,
            KernelRejected::DerivedDefinitionMetALimit { .. } => KernelKind::ResourceLimit,
            KernelRejected::ElaborationMetALimit { .. } => KernelKind::ResourceLimit,
            KernelRejected::EmptySystemAtAPartialType { .. } => KernelKind::CofibrationNotEntailed,
            KernelRejected::EmptySystemWhereOneMustBeDefined { .. } => {
            KernelRejected::FaceMentionsACofibrationVariable { .. } => KernelKind::ExtBoundaryScope,
            KernelRejected::FaceMentionsAnOuterDimension { .. } => KernelKind::ExtBoundaryScope,
            KernelRejected::FacesDoNotCoverAPartialType { .. } => {
            KernelRejected::FacesDoNotCoverBranchesOfAPartialType { .. } => {
            KernelRejected::FacesDoNotCoverTheContext { .. } => KernelKind::CofibrationNotEntailed,
            KernelRejected::FacesDoNotCoverWhereOneMustBeDefined { .. } => {
            KernelRejected::HcomInAPretype { .. } => KernelKind::NotKan,
            KernelRejected::PreparingTheDerivedDefinitionsMetALimit { .. } => {
            KernelRejected::RefusedByTheKernel { refused, .. } => refused.kind,
            KernelRejected::VinAtAnotherDimension { .. } => KernelKind::ExpectedVType,
            KernelRejected::VprojAtAnotherDimension { .. } => KernelKind::TypeMismatch,
            }
            }
            }
            }
            }
        /// `(i : 𝕀) → A → …`, `(i : 𝕀) → (j : 𝕀) → X`.
        /// `.f` projects from a `×` type.
        /// `.f` projects from a declared record that has no such field.
        /// `.f` projects from something that is of no record type.
        /// `.f` projects from something whose type is not determined yet.
        /// `.k` projects from a `×` type of `k` components or fewer.
        /// `.k` projects from something that is of no `×` type and no record type.
        /// `.k` projects from something whose type is not determined yet.
        /// `[ ]` stands where a type is read.
        /// `_` stands where a dimension is read.
        /// `_` stands where a dimension, a cofibration or a proof is wanted.
        /// `_` stands where a type is synthesized.
        /// `builds`: the data type at fresh blanks.
        /// `call`: the name with all that it is applied to.
        /// `call`: the whole application; `expected`: as at `AtNoDataType`.
        /// `discrete_by_fields` of a sort is named, which reaches a recursive field that is a function.
        /// `expected`: the run of implicit places ahead; `applied`: the term so far and its type (none for a point constructor).
        /// `expected`: the whole type, before any binder is peeled.
        /// `face`: the branch where they differ; `earlier`: the earlier part's branch; both as formulas of the context outside the faces.
        /// `field`: its number among the fields, from 0; of a path constructor, among those that the text does not give.
        /// `forced_to`: what the types have decided for it, if they have.
        /// `head`: the name that has a skeleton, else `Thing::None`; `left`: the explicit arguments from this one on.
        /// `in_s` or `out_s` is written.
        /// `NoConfusion`, `no_confusion`, `diag`, `set_by_fields`, `discrete_by_fields`, a congruence or a tail helper of an indexed
        /// `of`: the extension type; `face`, `family`: as elaborated, under its dimensions.
        /// `open` that defines nothing, which no text reaches.
        /// `record r { … }` gives a field whole, and by another label a field inside it.
        /// `record r { … }` keeps a field of `r` whose type names a field that is given anew, and there the field's type is another.
        /// `record { … }` is checked against a type that is no record type.
        /// `record { … }` is checked against a type that is not determined yet.
        /// `start`: the dimension `r`; all is shown outside the tube's binder.
        /// `target`: the data type at the parameters and the constructor's own indices.
        /// `through`: the stand-in that the term shows, if `open` is what that waits for.
        /// `ty`, `got`, `want`: on the face, under the cube's dimensions and no further binder. `unwritten`: how many of the innermost
        /// `ty`: none for two types.
        /// `updated`: in an update, the value that is updated.
        /// `{x = e}` gives an implicit argument that the expected type shows as another term.
        /// `←` stands before a term that is no entry of a list.
        /// `𝕀`, `𝔽` or `[φ]` stands where a term's type is synthesized.
        /// A `coe` stands in a face at a position whose type has indices.
        /// A `com` stands in a face.
        /// A `data` declaration of a `mutual` block declares another list of level parameters than the first.
        /// A `data` declaration of a `mutual` block ends in another universe than the first.
        /// A `data` declaration of a `mutual` block has another number of parameters than the first.
        /// A `data` declaration of a `mutual` block makes other parameters implicit, or under other names, than the first.
        /// A `data` declaration of a `mutual` block mentions a function of the block, and that function leads back to the declaration
        /// A `data` declaration of a `mutual` block mentions functions of the block, and none of them leads back to it.
        /// A `let` binds a dimension, a cofibration or a proof.
        /// A `mutual` block holds `data` declarations and definitions, and its `data` declarations mention none of its functions.
        /// A `tcoe` stands in a face.
        /// A `use` line gives a module another number of explicit arguments than its `module` line binds.
        /// A `vin` is checked against a type that is no V type.
        /// A `vin` is checked against a type that is not determined yet.
        /// A `vin` is written at another dimension than the V type that it is checked against has.
        /// A `vproj` is written at another dimension than the V type of what it projects from has.
        /// A bare hole stands where a type is synthesized.
        /// A binder at an extension type is a pattern.
        /// A binder at an extension type is an implicit one, `{x}`.
        /// A binder at an extension type is annotated with something other than `𝕀`.
        /// A binder of a recursive field's type, `(ȳ : B̄) → X ē`, is not explicit.
        /// A binder of a λ is annotated with the proofs of a cofibration.
        /// A blank stands in a written level at a place where antt infers none.
        /// A call of a tactic in a type gives another term in another case of its clause.
        /// A call that is only ever checked stands where nothing supplies a type, and could have taken fewer of the items after it.
        /// A call that is only ever checked stands where nothing supplies a type, and could have taken more of the items after it, and no
        /// A call that is only ever checked stands where nothing supplies a type, and has as many arguments as the tactic's one way of
        /// A call that is only ever checked stands where nothing supplies a type, and has no argument.
        /// A call that is only ever checked stands where nothing supplies a type; it gives an option, which ends it, and has fewer
        /// A call whose shape is checked against a type, and the tactic answered with a term and a type of its own.
        /// A call whose shape states its own type, and the tactic answered with a term alone.
        /// A check that waited has been made, and the term that it gave occurs in its own type.
        /// A clause has a pattern where its function's signature is no function type.
        /// A clause writes patterns for some of the dimensions of an extension type in its function's signature, and not for all.
        /// A coercion stands in a face at a position whose type has no indices.
        /// A cofibration stands where a term's type is synthesized.
        /// A comparison had to wait for a metavariable, and turned out false once that was solved, or when it was run again at the end of
        /// A comparison that a boundary rests on had to wait for a blank, and failed once that was solved.
        /// A component of `×`, or a field's type in `record { … }`, lies in no universe.
        /// A constructor is checked against a data type that does not declare it.
        /// A constructor is checked against something that is no data type.
        /// A constructor is given `{x = …}` where its next field is explicit, or after its last field.
        /// A constructor is used whose data type was not admitted.
        /// A constructor is η-expanded over the expected type's binders, and one of them has another type than the place that it fills.
        /// A constructor of a data type with no parameters, levels or indices is checked against a type headed by a metavariable, which
        /// A constructor of one data type is checked against a type headed by a metavariable, which cannot be that data type.
        /// A constructor that cannot state its own type stands where none is expected: several data types declare it, or its data type has
        /// A constructor that does not state its own type here is checked against a type that is not determined yet.
        /// A constructor that is checked against its data type is written with arguments beyond its last field, the first of them not
        /// A constructor that several data types declare is checked against a type that is not determined yet.
        /// A constructor that states its own type is written with more explicit arguments than it has explicit fields.
        /// A constructor's dimension has no name.
        /// A constructor's dimensions stand in two telescopes.
        /// A constructor's section leaves more places open than the type that it is checked against binds arguments before its data type.
        /// A constructor's target has another index than the expected type, at the first position where the two differ or cannot be told
        /// A constructor's type ends in a definition applied, which is no path-type definition as `◌≡◌` and `Path` are.
        /// A constructor's type ends in a path-type definition applied to more than it takes.
        /// A constructor's type ends in a path-type definition that lacks an explicit argument.
        /// A constructor's type ends in a path-type definition that takes its family in another universe than the declaration's.
        /// A constructor's type ends in a path-type definition whose endpoints are implicit arguments, and leaves one out.
        /// A constructor's type ends in a path-type definition whose family or endpoints are parameters of the `module _` block that it
        /// A constructor's type ends in a path-type definition whose level argument is written, and is another level than the
        /// A constructor's type ends in a section of an operator, `(x ≡◌)`.
        /// A constructor's type ends in an application of a name that was not admitted, so that antt cannot tell whether it spells a path
        /// A constructor's type ends in an item applied that antt does not take for a definition.
        /// A constructor's type ends in another type of the `mutual` block than the one that it is declared under.
        /// A declared signature is one of the binder sorts.
        /// A definition heads a pattern, and its call computes to no pattern over its arguments, or the pattern gives it other arguments.
        /// A definition is marked `unfoldable`, is not abstract, and unfolds nothing itself.
        /// A definition that antt derives for a `data` declaration met a limit, as it was built or as the kernel checked it.
        /// A derived definition of a data type is named, and the type's derived definitions were refused when it was declared.
        /// A derived definition of a data type that was not admitted is named.
        /// A derived definition of a sort is named, and the sort's signature is of a shape for which nothing is derived.
        /// A dimension is applied to an argument.
        /// A dimension variable stands where a term's type is synthesized.
        /// A face is headed by a constructor of an admitted data type.
        /// A face is headed by a definition.
        /// A face is none of the forms of the grammar of faces, and none of those that have a finding of their own.
        /// A face of an extension type mentions a cofibration variable.
        /// A face of an extension type mentions a dimension that is bound outside the type.
        /// A face of an extension type, over its own dimensions alone, can never hold.
        /// A field is named that is private to its record's module and the modules below it.
        /// A field tail helper of a constructor is named at a position that has none.
        /// A field's type ends in `written`, which holds a type being declared and is headed by nothing that a type can be headed by.
        /// A field's type ends in `written`, which holds a type being declared and is headed by something else that a type can be headed
        /// A field's type mentions a recursive field, or a sort, of the declaration that is being checked.
        /// A form that states no type of its own stands where none is known.
        /// A front end's `open` names a record that was not admitted.
        /// A function of a `mutual` block declares another list of level parameters than the first.
        /// A function type's codomain is one of the binder sorts.
        /// A head's declared type has an implicit argument at a position where, after the arguments before it, the head's type is no
        /// A hole stands for a face.
        /// A hypothesis or a listed term by which the call goes is not determined yet. `goal`: any closed type, if it has none.
        /// A level that the text leaves to antt comes out at `least` or more, which is above `most`, the kernel's bound.
        /// A limit was met while a declaration was elaborated. antt could not tell whether the text is right.
        /// A limit was met while it was decided which fields depend on which. `asked`: the constructor, the later field and the earlier one.
        /// A member of the group being elaborated is named where that is no structural call, and no target of a constructor's field.
        /// A name comes by an import whose arguments a host's `let` lists, and these are too few, or their check waits.
        /// A name is given another number of level arguments than it has level parameters of its own.
        /// A name is used that was not admitted; or, of a section of a constructor, its data type was not.
        /// A name stands in a cofibration, and is no variable that the kernel's context has there.
        /// A name stands where a dimension is read, and is no variable that the kernel's context has there.
        /// A name that catches the cases which the clauses above leave is spelled as a constructor of such a case's type, which is hidden
        /// A numeral is checked against a data type shaped like the natural numbers, and is too large to write out.
        /// A numeral is checked against a native extension's type, and the extension does not read it.
        /// A numeral is checked against a type that gives numerals no meaning.
        /// A numeral is checked against a type that is not determined yet.
        /// A parameter of a `data` declaration of a `mutual` block has another type than the first declaration's at that position.
        /// A parameter of a `data` or `record` declaration has no name.
        /// A parameter of a target `X p̄ ē` is written as something other than the declaration's own variable at that position.
        /// A parameter that a block of declarations shares (in antt's text, of `module _`) has no name.
        /// A parameter that a block of declarations shares (in antt's text, of `module _`) is the proofs of a cofibration.
        /// A parameter that the declarations of a `module _` block share lies in no universe, and a `data` or `record` declaration stands
        /// A partial element is used where the context does not entail the cofibration that it is defined on.
        /// A path constructor is a path in something other than the type that it is declared under.
        /// A path constructor is written `x ≡ y`, with its family left implicit, and the type that it is declared under has indices.
        /// A path constructor is η-expanded over the expected type's binders, and has run out of arguments and dimensions before they have.
        /// A path constructor stands short of its fields or dimensions where no type is expected, and has no function type to state.
        /// A path constructor, applied to what is written and to the expected type's binders, has another type than is expected.
        /// A pattern `{x = p}` names an implicit that an earlier pattern has named, and there is no further one of that name for it to
        /// A pattern names a constructor of the group of declarations that is being declared.
        /// A pattern, a projection or an `open` names a field that a record type with no name has not.
        /// A point constructor is checked against a type that ends, beneath dimensions, in a type not determined yet.
        /// A point constructor is checked against an extension type into its data type, or into an open type: then `own` is its type.
        /// A point constructor is given fewer arguments than it has fields, and the expected type's binders do not make up for them.
        /// A point constructor's type does not end in the type that it is declared under.
        /// A point constructor, with the variables that the expected type's binders give it, does not take all of those binders.
        /// A quoted text is checked against a type that gives it no meaning.
        /// A quoted text is checked against a type that is not determined yet.
        /// A record has a field named like a field of a record that it opens, directly or through others.
        /// A record opens a field whose type is no declared record.
        /// A record value at a declared record gives a field that the record has not.
        /// A record value at a declared record lacks fields.
        /// A record value at a record type with no name gives a field that is none of the type's.
        /// A record value at a record type with no name lacks a field.
        /// A record value gives one field twice.
        /// A record value is made of a declared record, and the file may not name some of the record's fields.
        /// A record's pattern binds a name to a field that takes implicit arguments.
        /// A record's pattern binds at a type that is no record type.
        /// A record's pattern binds at a type that is not determined yet.
        /// A record's pattern leaves out a field of the type.
        /// A record's pattern names one field twice.
        /// A record's pattern takes apart a value of a declared record, and the file may not name some of the record's fields.
        /// A recursive call stands in a case of an `elim` that names a hypothesis, on a variable that is bound outside the function.
        /// A recursive call writes level arguments other than the function's own level parameters, in their order.
        /// A section has fewer operand places left than the extension type that its operator has come to has dimensions.
        /// A section has fewer places left open than the extension type that it is checked against has dimensions.
        /// A section leaves a place open where its operator takes a dimension, and the type that it is checked against binds something
        /// A section leaves a place open where its operator's type takes no argument, or is not determined yet.
        /// A section leaves a place open, and the type that it is checked against binds another type for the place than the operator
        /// A section leaves more places open than the type that it is checked against binds arguments.
        /// A section of a constructor stands where no type is expected, and the constructor has no function form to state one by.
        /// A tactic's name stands by itself where a term is read.
        /// A target `X p̄ ē` has other arguments than the declaration gives `X`.
        /// A target `X p̄ ē` is given level arguments.
        /// A term has another type than the one that is expected where it stands.
        /// A term names a `where`-bound function that was not elaborated, for an earlier error in its block.
        /// A term stands where a type is read, and its own type is a metavariable: whether it is a type is not determined yet.
        /// A term stands where a type is read, and its own type is no universe.
        /// A term that is checked into a cubical subtype, `A [φ ↦ u]`, differs from `u` on a face.
        /// A term whose check waited mentions a variable that was left behind where it began to wait.
        /// A text at `[φ ∨ ψ] → A`, which is elaborated once under each alternative, comes out differently under two of them where both
        /// A text that holds a tactic's call (else an `unfold … in`) leaves `open` open, so that it would be read more than once.
        /// A tube of a composition does not start at the cap.
        /// A tuple has another number of components than its type.
        /// A tuple is checked against a declared record.
        /// A tuple is checked against a record type with no name whose fields have labels.
        /// A tuple is checked against a type that is no `×` type and no record type.
        /// A tuple is checked against a type that is not determined yet.
        /// A tuple pattern binds at a declared record.
        /// A tuple pattern binds at a record type with no name whose fields have labels.
        /// A tuple pattern binds at a type that is no `×` type and no record type.
        /// A tuple pattern binds at a type that is not determined yet, and something may still decide it.
        /// A tuple pattern has another number of components than the `×` type that it binds at.
        /// A tuple pattern or a record's pattern binds where the function's domain is a binder sort.
        /// A tuple that is no pair is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`.
        /// A type being declared stands to the left of an arrow inside a field's type.
        /// A type expression that is a pretype stands where a term's type is synthesized.
        /// A type that is read once under each of several faces comes out differently, and the readings disagree where two faces meet.
        /// A variable stands in a cofibration, and its type is not `𝔽`.
        /// A variable stands in a cofibration, and its type is not determined yet.
        /// A variable stands where a dimension is read, and its type is not `𝕀`.
        /// A variable stands where a dimension is read, and its type is not determined yet.
        /// A written level has a blank under `⊔`, and the level that is needed where it stands has come out below what is written beside
        /// A written level, or a part of one, comes out above `most`, the kernel's bound for written levels.
        /// A λ is checked against a type that is not determined yet.
        /// A λ stands in a face where no infinitary field of an earlier constructor is.
        /// A λ, with those directly nested in its body, binds fewer dimensions than the extension type that it is checked against has.
        /// After a constructor's dimensions stands a cubical subtype in brackets, `(i : 𝕀) → (X … [ … ])`, where the target and the
        /// After a constructor's dimensions stands no boundary.
        /// among them, whose parameter it becomes.
        /// An `elim … as` has several motives, and they are not as many as the types that are declared together with the type of what it
        /// An `hcom` is checked against a pretype.
        /// An `hcom` or an `fcoe` in a face is applied to arguments.
        /// An `open` line of a `where` block lists an operator whose record was not found ahead of the text below, or was another.
        /// An `open` line opens a name, or a projection of one, whose instance argument is left out.
        /// An `open` line opens a value that is of no record type, or of another than a front end says.
        /// An `unfold … in` is made a constant of its own, and its type, what it mentions of its context or what follows `in` is not
        /// An `unfold … in` stands where none can be lifted: in the parameters of a `module _` block, or in the value of a front end's
        /// An `unfold … in` uses the result of a recursive call.
        /// An `unfolding` line, or an `unfold … in`, names a definition of another module that is not marked `unfoldable`.
        /// An `unfolding` line, or an `unfold … in`, names a definition that was not admitted.
        /// An `unfolding` line, or an `unfold … in`, names what is no definition.
        /// An argument `{x = e}` is given where what is applied takes no implicit argument of that name at that point.
        /// An argument of a definition that is marked `instance`, which its result type does not determine.
        /// An argument of a printed blank, as in `?0 k (i ∨ j)`, has to be typed, and is a dimension, a cofibration or a proof.
        /// An argument, a pattern or a λ's binder names an implicit argument in `{ }` whose binder has `⦃ ⦄`, or the other way round.
        /// An element of an extension type is applied to fewer dimensions than the type has.
        /// An entry of `first_of` is no call of a tactic that has lists alone.
        /// An implicit argument or field that has no name, so that no use can write it, and that the types around it do not determine.
        /// An implicit argument or field that is never inferred, whatever stands after it.
        /// An implicit argument that is left out is a dimension, a cofibration or a proof.
        /// An implicit argument that is left out stands behind a face that the context does not entail.
        /// An implicit binder `{x : A}` stands in a function type that is no leading part of a declared signature.
        /// An implicit binder `{x}` of a λ stands where no implicit position of the signature is open: antt has bound it already, or the
        /// An implicit binder `{y}` of a λ stands at a run of the signature's implicit positions, and names none of them, nor any further
        /// An instance argument is left out, and the look-up does not fill it.
        /// An internal check of antt's failed while a declaration was elaborated, and its task stopped there.
        /// An invariant of the elaborator's own does not hold. (A report has words alone for it, and no code.)
        /// antt reads the text of an `unfold … in` more than once in one task, and cannot make the constants of the readings agree.
        /// argument's binder.
        /// arguments than the longest way of calling the tactic without a word.
        /// arguments.
        /// At one of a λ's binders the type that it is checked against is no function type (at a named binder, no extension type either).
        /// being called without a word.
        /// binders there no text writes.
        /// boundary stand bare.
        /// by.
        /// cannot be that data type.
        /// declaration's.
        /// derived definitions stand a level above the type.
        /// determined.
        /// each explicit field and then one for each dimension.
        /// else for the place.
        /// expected.
        /// face has been read.
        /// family is named.
        /// fewer: so it is not given too many.
        /// function type.
        /// hold.
        /// In a clause, a pattern `{x = p}` stands where a dimension of an extension type in the function's signature is bound.
        /// In a clause, a pattern `{x = p}` stands where the function's signature has no implicit of that name.
        /// In a constructor's boundary a recursive field of the constructor stands inside an external argument.
        /// In a constructor's type a binder at or after the first dimension is not explicit.
        /// In a constructor's type a dimension is followed by a field, `(i : 𝕀) (x : A) → …`, or by anything else in an arrow of its own,
        /// In a face of a constructor's boundary an earlier constructor of the declaration has another number of arguments than one for
        /// In a face, a recursive field of the constructor is given an argument by a name, or level arguments.
        /// In a face, an earlier constructor is given an argument by a name, or level arguments, where an explicit field's argument is
        /// In a face, an earlier path constructor is given a recursive field of the constructor where one of its dimensions is expected.
        /// In a face, an earlier path constructor is given one of its dimensions by a name, or as level arguments.
        /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, a composition stands under fewer λ binders than
        /// In a face, at an infinitary field `(ȳ : B̄) → X ē` of an earlier constructor, the λs bind more names than the field has
        /// In a face, at an infinitary field of an earlier constructor, a binder of the λ is no plain name.
        /// In a pair that is checked against a composite type, `hcom r s A [ φ ↦ z. B ]`, the cap is not a side coerced back along the
        /// In a pair that is checked against a composite type, two sides differ where both their faces hold.
        /// Level arguments `{ℓ}` stand after another argument.
        /// Level arguments are written after something that takes none.
        /// matched on.
        /// matches on.
        /// named.
        /// on.
        /// parameters, levels or indices.
        /// shares with the declaration.
        /// signature has none there.
        /// Something in the body of a `where`-bound function is not determined by the `where` block itself.
        /// Something in the term that an `open` line of a `where` block opens is not determined by that term, which is read once, where
        /// Something is applied to an argument, and its type is no function type and no extension type.
        /// Something is applied to an argument, and its type is not determined yet.
        /// Something that is no cofibration stands as the argument of a function from `𝔽`.
        /// Something that is no dimension stands where one is read.
        /// take.
        /// takes there.
        /// The `B` of a V type `V r A B e` lies in no universe.
        /// The base `A` of a cubical subtype `A [φ ↦ u]` is one of the binder sorts.
        /// the blank.
        /// The call stands where others read its term, and its goal or context is not determined yet.
        /// the declaration.
        /// The domain of a function type is the proofs of a cofibration, and its binder has a name.
        /// The empty system stands at a partial type `[ψ] → A` whose ψ does not hold already.
        /// The empty system stands at a partial type `[ψ] → A` whose ψ holds already.
        /// The equivalence that a `vproj` is given is not the one in the V type of what it projects from.
        /// The faces of a system at a partial type `[ψ] → A` do not cover some of the several branches of ψ.
        /// The faces of a system at a partial type `[ψ] → A` do not cover ψ, which has one branch.
        /// The faces of a system at a partial type `[ψ] → A` whose ψ holds already do not cover the context.
        /// The faces of a system that stands as a term or as a type do not cover the context.
        /// The family `A` of an extension type `(ī : 𝕀) → A [ … ]` lies in no universe.
        /// the field has arguments.
        /// The kernel is to be asked about a term in the middle of a declaration, and the term mentions something that is not determined
        /// The kernel refuses a definition that antt derives for a `data` declaration, and not for a limit.
        /// The kernel refuses a definition that antt derives for a `data` declaration, because it stands at too large a universe level: the
        /// The kernel refuses a term or a declaration, or meets a limit while it checks one.
        /// The line of a `coe` is a line of types that lie in no universe.
        /// The line of a `com` is a line of types that lie in no universe.
        /// The line of a `com`, at the dimension where the `com` ends, is another type than the one that is expected.
        /// The line of a `tcoe` is not determined yet.
        /// The line of a `tcoe` is not written as the data type of what the `tcoe` moves, applied to its parameters alone.
        /// The line of an `fcoe` in a face is headed by something other than a type being declared.
        /// The line of an `fcoe` in a face lies in another type of the `mutual` block than its position.
        /// The line of an `fcoe` is a data type that has no indices.
        /// The line of an `fcoe` is no data type.
        /// The line of an `fcoe` is not determined yet.
        /// the line stands.
        /// The members of a set stand where a term is read.
        /// The motive of an `elim … as` is a name, a projection or an application, and its type is not that of a motive for what is
        /// The motive of an `elim … as`, at what is matched on, gives another type than the one that is expected of the `elim`.
        /// The name of a `ruleset` stands where a term is read.
        /// The parameters of the data type vary along the line of an `fcoe`.
        /// The result type of a definition that is marked `instance` is one of its arguments or is computed from one. The place is that
        /// The same of a `mutual` block of functions.
        /// The second component of a `vin` is not its type's equivalence applied to the first.
        /// The type of a `where`-bound function mentions something that is not determined where the type stands.
        /// The type of a constructor's field that is not recursive lies in no universe.
        /// The type of a field of a `record` declaration lies in no universe.
        /// The type of a parameter of a `data` or `record` declaration lies in no universe.
        /// The type of a parameter or an index of a `data` declaration mentions a type of the same `mutual` block.
        /// The type of an `axiom` is a pretype.
        /// The type of an argument of a recursive field, a `B` of `(ȳ : B̄) → X ē`, lies in no universe.
        /// The type of an index of a `data` declaration lies in no universe.
        /// The type of what `cap` was given is an open unknown.
        /// The type of what a `tcoe` moves is not determined yet.
        /// The type of what a `vproj` projects from is not determined yet.
        /// The type of what an `elim … as` matches on is not determined yet.
        /// The type written on a binder of a λ is another than the function's domain at that binder.
        /// The value of an `open` line in a `where` block is of one record in one branch of a disjunction, and of another in another.
        /// The variable is written in an argument of a recursive call, and one of the `elim`'s cases names its induction hypothesis.
        /// The variable is written in the case.
        /// there or not imported.
        /// through what it mentions.
        /// Two parts of one former, two tubes or two faces, differ where both hold.
        /// Two records behind what a record opens have a field of one name.
        /// type's tube.
        /// type.
        /// What `cap` was given is no element of a composite type.
        /// What a `tcoe` moves has another type than the one at which the line begins.
        /// What a `tcoe` moves is an element of a data type that has no indices.
        /// What a `tcoe` moves is an element of no data type.
        /// What a `vproj` projects from is an element of no V type.
        /// What a record opens leads to one record twice.
        /// What a tactic has chosen for a blank is another than what the checks that waited have found. (Words alone, and no code.)
        /// What an `elim … as` matches on is an element of no data type.
        /// What an `open` line of a record's body brings was not found ahead of the fields below it, or was another record's.
        /// What antt has inferred in an `unfold … in` names a variable that neither its text nor its type needs.
        /// What follows the `in` of an `unfold … in` that is read as a type is in no universe.
        /// What is checked against an extension (path) type differs, on a face, from what the type requires there.
        /// What other modules see of a `pub` declaration, as it was elaborated, names something that they cannot unfold, and that is private or opened by a form. `through`: the definition in whose body it stands. `by_a_form`: an `unfold … in` opens it; `in_a_block`: with the rest of its `mutual` block.
        /// What stands after the colon of a `data` declaration does not end in `Type ℓ`.
        /// What stands after the colon of a `record` declaration is not `Type ℓ`.
        /// Whether a face of a type agrees with the earlier faces where they overlap rests on a comparison that still waits when the last
        /// Whether what a `tcoe` moves has the type at which the line begins is not determined yet.
        /// yet.
        /// yet.
        AgreementOfFacesWaits = "agreement-of-faces-waits" { waits_for: Option<Blank> },
        AnnotationAgainstTheDomain = "annotation-against-the-domain" { expected: Shown, actual: Shown, reason: Why },
        AppliedAtAnOpenType = "applied-at-an-open-type" { undetermined: Blank },
        AppliedAtNoFunctionType = "applied-at-no-function-type" { actual: Shown, head: Thing, left: u32 },
        ArgumentOfAnInstance = "argument-of-an-instance-not-determined-by-its-result" { instance: Thing },
        ArgumentOfAPrintedBlank = "argument-of-a-printed-blank" { blank: Place, argument_is: BinderSort },
        ArgumentOfARecursiveFieldInNoUniverse = "argument-of-a-recursive-field-in-no-universe" { argument: Option<Thing>, argument_is: Sortless, ty: Shown },
        ArgumentsOfAnImportAreNotThere = "arguments-of-an-import-are-not-there",
        ArgumentThatIsNeverInferred = "implicit-argument-that-is-never-inferred" { of: Thing, it_is: NeverInferred },
        AtNoDataType = "constructor-at-no-data-type" { expected: Shown },
        BackOutsideAList = "back-outside-a-list",
        BareConstructorAtOtherParameters = "bare-constructor-at-other-parameters" { constructor: Thing, expected: Shown, reason: Why },
        BareHoleWhereNoTypeIsKnown = "bare-hole-where-no-type-is-known",
        BaseOfASubtype = "base-of-a-subtype" { base_is: BinderSort },
        BeyondTheBoundForWrittenLevels = "level-beyond-the-bound-for-written-levels" { most: u64 },
        BinderAnnotatedAsAProof = "binder-annotated-as-a-proof",
        BinderOfAnInfinitaryFieldIsNoName = "binder-of-an-infinitary-field-is-no-name" { nth_binder: u32 },
        BinderOfARecursiveFieldNotExplicit = "binder-of-a-recursive-field-not-explicit" { binder: Option<Thing>, written: NotExplicit },
        BinderSortAsATerm = "binder-sort-as-a-term" { written: BinderSort },
        BlankForABinderSort = "blank-for-a-binder-sort" { wanted: BinderSort },
        BlankForADimension = "blank-for-a-dimension",
        BlankWhereNoTypeIsKnown = "blank-where-no-type-is-known",
        BOfAVTypeInNoUniverse = "b-of-a-v-type-in-no-universe" { b_is: Sortless, ty: Shown },
        BoundaryConditionFailedAfterWaiting = "boundary-condition-failed-after-waiting" { pair: Box<PairThatWaited>, reason: Why },
        BoundaryInParentheses = "boundary-in-parentheses" { dimensions: Vec<Thing> },
        CallInATypeGivesTwoTerms = "call-in-a-type-gives-two-terms" { tactic: Thing },
        CallStandsAtTheScrutinee = "call-stands-at-the-scrutinee" { case: Box<Case> },
        CapOfAPairAtACompositeType = "cap-of-a-pair-at-a-composite-type" { face: Shown, ty: Shown, want: Shown, got: Shown, reason: Why },
        CapOfWhatHasAnUnknownType = "cap-of-what-has-an-unknown-type" { undetermined: Blank },
        CapOfWhatIsOfNoCompositeType = "cap-of-what-is-of-no-composite-type" { its_type: Shown },
        CatchAllNamedLikeAConstructor = "catch-all-named-like-a-constructor" { variable: Thing, constructor: Thing },
        ChosenByATactic = "chosen-by-a-tactic" { expected: Shown, actual: Shown, reason: Why },
        ClauseBindsTooFewDimensions = "clause-binds-too-few-dimensions" { writes: u32, arity: u32, expected: Shown },
        CodomainOfAFunctionType = "codomain-of-a-function-type" { codomain_is: BinderSort },
        CoeAlongAnotherType = "coe-in-a-face-along-another-type" { position: Thing },
        CoeInAFace = "coe-in-a-face",
        CoeLeavesItsSort = "coe-in-a-face-leaves-its-sort" { position: Thing, line_in: Thing },
        CoeWithoutIndices = "coe-in-a-face-without-indices" { position: Thing },
        CofibrationAsATerm = "cofibration-as-a-term",
        CofibrationExpected = "cofibration-expected" { a_variable: bool },
        CofibrationParameterOfABlock = "cofibration-parameter-of-a-block" { written_so: bool },
        CofibrationVariableExpected = "cofibration-variable-expected" { actual: Shown },
        CofibrationVariableOfAnOpenType = "cofibration-variable-of-an-open-type" { waits_on: Blank },
        ComInAFace = "com-in-a-face" { position: Thing, indices: u32 },
        ComLandsElsewhere = "com-lands-elsewhere" { actual: Shown, expected: Shown, reason: Why },
        ComparisonFailedAfterWaiting = "comparison-failed-after-waiting" { pair: Box<PairThatWaited>, reason: Why },
        ComponentInNoUniverse = "component-in-no-universe" { labeled: bool, component_is: Sortless, ty: Shown },
        CompositionAppliedInAFace = "composition-applied-in-a-face" { coercion: bool, arguments: u32 },
        CompositionShortOfTheArgumentsOfAField = "composition-short-of-the-arguments-of-a-field" { constructor: Thing, nth_field: u32, arguments: u32, bound: u32 },
        ConstructorAtAnOpenType = "constructor-at-an-open-type" { expected: Shown, undetermined: Blank },
        ConstructorBuildsAnotherType = "constructor-builds-another-type" { constructor: Thing, builds: Shown, expected: Shown, reason: Why },
        ConstructorDoesNotFitTheBinders = "constructor-does-not-fit-the-binders" { constructor: Thing, expected: Shown },
        ConstructorGivenTooFewArguments = "constructor-given-too-few-arguments" { constructor: Thing, expected: Shown },
        ConstructorNeedsItsType = "constructor-needs-its-type" { call: Place },
        ConstructorOfAnotherTypeInAFace = "constructor-of-another-type-in-a-face" { head: Place },
        ConstructorUsedAsAFunction = "constructor-used-as-a-function" { constructor: Thing, field: u32, wants: Shown, binds: Shown },
        CubeAppliedToTooFewDimensions = "cube-applied-to-too-few-dimensions" { given: u32, arity: u32, actual: Shown },
        DataTypeOfAConstructorNotAdmitted = "data-type-of-a-constructor-not-admitted" { call: Place },
        DeadFaceOfAnExtensionType = "dead-face-of-an-extension-type" { face: Shown },
        DeclaredImplicitAtNoFunctionType = "declared-implicit-at-no-function-type" { head: Thing, implicit: Thing, actual: Shown },
        DefinitionInAFace = "definition-in-a-face" { definition: Thing },
        DefinitionIsNoPattern = "definition-is-no-pattern" { definition: Thing, why: NoPattern },
        DerivedDefinitionAtTooLargeALevel = "derived-definition-at-too-large-a-level" { definition: Thing, sentence: Said },
        DerivedDefinitionMetALimit = "derived-definition-met-a-limit" { definition: Thing, limit: Option<Limit>, sentence: Said },
        DerivedDefinitionRejectedByTheKernel = "derived-definition-rejected-by-the-kernel" { definition: Thing, sentence: Said },
        DerivedDefinitionsOfWhatWasNotAdmitted = "derived-definitions-of-what-was-not-admitted" { sort: Thing },
        DerivedDefinitionsWereRefused = "derived-definitions-were-refused" { sort: Thing },
        DiffersFromTheBoundaryOfItsExtensionType = "differs-from-the-boundary-of-its-extension-type" { unwritten: u32, face: Shown, what: Meets, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        DiffersFromTheFacesOfItsSubtype = "differs-from-the-faces-of-its-subtype" { face: Shown, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        DimensionAppliedToAnArgument = "dimension-applied-to-an-argument",
        DimensionArgumentInAFaceNotPlain = "dimension-argument-in-a-face-not-plain" { constructor: Thing },
        DimensionBinderAnnotatedOtherwise = "dimension-binder-annotated-otherwise",
        DimensionBoundByAnImplicitPattern = "dimension-bound-by-an-implicit-pattern" { arity: u32, written: Thing },
        DimensionExpected = "dimension-expected" { found: NoDimension },
        DimensionNotExplicit = "dimension-not-explicit" { binder: Option<Thing>, written: NotExplicit, is_a_dimension: bool },
        DimensionNotNamed = "dimension-not-named" { dimension_at: Place },
        DimensionsInSeveralTelescopes = "dimensions-in-several-telescopes" { outer: Vec<Thing>, inner: Vec<Thing> },
        DimensionsWithoutABoundary = "dimensions-without-a-boundary" { dimensions: Vec<Thing> },
        DimensionWhereATermIsRead = "dimension-where-a-term-is-read",
        DoesNotEndInItsType = "constructor-does-not-end-in-its-type" { declared: Thing, mentions_a_declared_type: bool },
        ElaborationMetALimit = "elaboration-met-a-limit" { met: Limit, stopped: Box<Stopped> },
        ElaborationStoppedOnAnInternalCheck = "elaboration-stopped-on-an-internal-check" { what: &'static str, at: Option<Place> },
        ElimWithAMotiveOnAnOpenType = "elim-with-a-motive-on-an-open-type" { undetermined: Blank },
        ElimWithAMotiveOnNoDataType = "elim-with-a-motive-on-no-data-type" { actual: Shown },
        EmptySystemAsAType = "empty-system-as-a-type",
        EmptySystemAtAPartialType = "empty-system-at-a-partial-type" { needed: Shown },
        EmptySystemWhereOneMustBeDefined = "empty-system-where-one-must-be-defined" { needed: Shown },
        EndpointsOfAPathTypeLeftImplicit = "endpoints-of-a-path-type-left-implicit" { path_type: Thing },
        EndsInADefinition = "constructor-ends-in-a-definition" { definition: Thing, declared: Thing, why: NoPathType },
        EndsInAnotherItem = "constructor-ends-in-another-item" { head: Thing, declared: Thing },
        EndsInASection = "constructor-ends-in-a-section" { operator: Thing, declared: Thing },
        EndsInASibling = "constructor-ends-in-a-sibling" { declared_under: Thing, ends_in: Thing },
        EquivalenceOfAVprojIsAnother = "equivalence-of-a-vproj-is-another" { ty: Shown, given: Shown, of_the_type: Shown, reason: Why },
        ExpectedTypeBindsMoreThanTheConstructorTakes = "expected-type-binds-more-than-the-constructor-takes" { constructor: Thing, has: Shown, remaining: u32, reaching: Shown },
        FaceMentionsACofibrationVariable = "face-mentions-a-cofibration-variable" { of: Place, face: Shown, family: Shown },
        FaceMentionsAnOuterDimension = "face-mentions-an-outer-dimension" { of: Place, face: Shown, family: Shown },
        FacesDoNotCoverAPartialType = "faces-do-not-cover-a-partial-type" { needed: Shown },
        FacesDoNotCoverBranchesOfAPartialType = "faces-do-not-cover-branches-of-a-partial-type" { needed: Shown, bare: Vec<Shown> },
        FacesDoNotCoverTheContext = "faces-do-not-cover-the-context" { together: Shown },
        FacesDoNotCoverWhereOneMustBeDefined = "faces-do-not-cover-where-one-must-be-defined" { needed: Shown },
        FamilyLeftImplicit = "family-of-a-path-constructor-left-implicit" { declared: Thing, indices: u32 },
        FamilyOfAnExtensionTypeInNoUniverse = "family-of-an-extension-type-in-no-universe" { family_is: Sortless, ty: Shown },
        FamilyOfAPathTypeInAnotherUniverse = "family-of-a-path-type-in-another-universe" { path_type: Thing, takes_it_in: ShownLevel, declared: Thing, is_in: ShownLevel },
        FcoeAtADataTypeWithoutIndices = "fcoe-at-a-data-type-without-indices" { data_type: Thing },
        FcoeVariesTheParameters = "fcoe-varies-the-parameters" { data_type: Thing, actual: Shown, dimension: Thing, expected: Shown, reason: Why },
        FieldAfterADimension = "field-after-a-dimension" { dimension: Option<Thing>, dimension_at: Place },
        FieldGivenTwice = "field-given-twice" { field: Thing },
        FieldGivenWholeAndInPart = "field-given-whole-and-in-part" { field: Thing, part: Thing },
        FieldNameAtAProduct = "field-name-at-a-product" { field: Thing, of: Shown },
        FieldNamedLikeAnOpenedOne = "field-named-like-an-opened-one" { field: Thing, record: Thing },
        FieldOfAConstructorInNoUniverse = "field-of-a-constructor-in-no-universe" { field: Option<Thing>, field_is: Sortless, ty: Option<Shown> },
        FieldOfARecordInNoUniverse = "field-of-a-record-in-no-universe" { field: Thing, field_is: Sortless, ty: Shown },
        FieldTwiceInAPattern = "field-twice-in-a-pattern" { field: Thing },
        HasNoField = "has-no-field" { of: Shown, label: Thing, named_by: FieldNamedBy },
        HcomInAPretype = "hcom-in-a-pretype" { expected: Shown },
        HiddenInWhatIsShown = "hidden-name-in-what-other-modules-see" { declared: Thing, hidden: Thing, through: Option<Thing>, in_the_signature: bool, by_a_form: bool, in_a_block: bool, may_go_on_the_line: bool },
        HoleInAFace = "hole-in-a-face",
        ImplicitArgumentOfABinderSort = "implicit-argument-of-a-binder-sort" { binder: Thing, head: Thing, is: BinderSort },
        ImplicitBehindAFaceThatDoesNotHold = "implicit-behind-a-face-that-does-not-hold" { implicit: Thing, face: Shown },
        ImplicitBinderAnswersNothing = "implicit-binder-answers-nothing" { written: Thing },
        ImplicitBinderAtAnExtensionType = "implicit-binder-at-an-extension-type" { written: Thing },
        ImplicitBinderInsideAType = "implicit-binder-inside-a-type" { binder: Option<Thing> },
        ImplicitNamedAgain = "implicit-named-again" { implicit: Thing, of: Thing, before_the_next_explicit: bool },
        InAFace = "arguments-of-a-constructor-in-a-face" { constructor: Thing, fields: u32, dimensions: u32, given: u32 },
        IndexInNoUniverse = "index-in-no-universe" { index: Option<Thing>, index_is: Sortless, ty: Option<Shown> },
        IndexOfAConstructor = "index-of-a-constructor" { constructor: Thing, target: Shown, expected: Shown, reason: Why },
        InductionInduction = "induction-induction" { member: Thing },
        InductionRecursion = "induction-recursion" { data: Thing, function: Thing, through: Vec<Thing>, closed_by: Option<Box<ClosedByAConstructor>> },
        InferredBeyondTheBound = "inferred-level-beyond-the-bound" { least: u64, most: u64 },
        InfinitaryFieldBindsTooMany = "infinitary-field-binds-too-many" { constructor: Thing, nth_field: u32, arguments: u32, bound: u32 },
        InOtherBrackets = "in-other-brackets" { binder: Thing, binds: bool },
        InsideAnotherType = "nested-recursion" { written: Place },
        InSOrOutSWritten = "ins-or-outs-written" { ins: bool },
        InstanceEndsInAnArgument = "instance-ends-in-an-argument" { instance: Thing },
        InstanceIsNotFilled = "instance-is-not-filled" { binder: Thing, head: Thing, wanted: Shown, why: Box<NotFilled>, forced_to: Option<Shown> },
        InstanceOfAnOpenedName = "instance-of-an-opened-name" { binder: Thing, head: Thing },
        IntervalVariableExpected = "interval-variable-expected" { actual: Shown },
        IntervalVariableOfAnOpenType = "interval-variable-of-an-open-type" { waits_on: Blank },
        Invariant = "internal-invariant" { what: &'static str },
        KeptFieldHasAnotherType = "kept-field-has-another-type" { field: Thing, names: Thing, expected: Shown, actual: Shown, reason: Why, in_part: bool },
        LambdaAtAnOpenType = "lambda-at-an-open-type" { undetermined: Blank },
        LambdaAtNoFunctionType = "lambda-at-no-function-type" { at: AtBinder, bound_already: u32, expected: Shown },
        LambdaBindsTooFewDimensions = "lambda-binds-too-few-dimensions" { binds: u32, arity: u32, expected: Shown },
        LambdaInAFace = "lambda-in-a-face",
        LeftOfAnArrow = "left-of-an-arrow",
        LetBindsABinderSort = "let-binds-a-binder-sort" { binds: BinderSort, annotated: bool },
        LevelArgumentOfAPathTypeIsAnother = "level-argument-of-a-path-type-is-another" { path_type: Thing, declared: Thing, is_in: ShownLevel, given: ShownLevel },
        LevelArgumentsNotAfterTheName = "level-arguments-not-after-the-name",
        LevelLeftBlank = "level-left-blank",
        LineOfACoeInNoUniverse = "line-of-a-coe-in-no-universe" { line_is: Sortless, ty: Shown },
        LineOfAComInNoUniverse = "line-of-a-com-in-no-universe" { line_is: Sortless, ty: Shown },
        LineOfAnFcoeIsNoDataType = "line-of-an-fcoe-is-no-data-type" { line: Shown },
        LineOfAnFcoeIsOpen = "line-of-an-fcoe-is-open" { undetermined: Blank },
        LineOfATcoeIsAnother = "line-of-a-tcoe-is-another" { data_type: Thing, line: Shown },
        LineOfATcoeIsOpen = "line-of-a-tcoe-is-open" { data_type: Thing, undetermined: Blank },
        MarkedUnfoldableAndUnfoldsAlready = "marked-unfoldable-and-unfolds-already" { definition: Thing },
        match self {
        MentionsAnArgumentNotShared = "mentions-an-argument-not-shared" { argument: Thing },
        MissingField = "missing-field" { field: Thing, of: Shown },
        MissingFieldsOfARecord = "missing-fields-of-a-record" { record: Thing, fields: Vec<Thing> },
        MotiveGivesAnotherType = "motive-gives-another-type" { expected: Shown, actual: Shown, reason: Why },
        MotiveHasAnotherType = "motive-has-another-type" { expected: Shown, actual: Shown, reason: Why },
        MotivesAreNotOneForEachType = "motives-are-not-one-for-each-type" { written: u32, data_type: Thing },
        MutualBlockMarkedUnfoldableAndUnfoldsAlready = "mutual-block-marked-unfoldable-and-unfolds-already",
        MutualBlockOfDataAndDefinitions = "mutual-block-of-data-and-definitions" { first_function: Thing },
        MutualBlockOnlyNeedsSplitting = "mutual-block-only-needs-splitting" { data: Thing, functions: Vec<Thing>, before: Vec<Thing> },
        MutualDataDifferInImplicitParameters = "mutual-data-differ-in-implicit-parameters" { declared: Thing, first: Thing, nth: u32 },
        MutualDataDifferInLevelParameters = "mutual-data-differ-in-level-parameters" { declared: Thing, levels: Vec<Thing>, first: Thing, first_levels: Vec<Thing> },
        MutualDataDifferInTheNumberOfParameters = "mutual-data-differ-in-the-number-of-parameters" { declared: Thing, takes: u32, first: Thing, first_takes: u32 },
        MutualDataDifferInTheTypeOfAParameter = "mutual-data-differ-in-the-type-of-a-parameter" { declared: Thing, first: Thing, nth: u32, expected: Shown, actual: Shown },
        MutualDataInDifferentUniverses = "mutual-data-in-different-universes" { declared: Thing, ends_in: ShownLevel, first: Thing, first_ends_in: ShownLevel },
        MutualFunctionsDifferInLevelParameters = "mutual-functions-differ-in-level-parameters" { declared: Thing, levels: Vec<Thing>, first: Thing, first_levels: Vec<Thing> },
        NamedImplicitAlreadyDetermined = "named-implicit-already-determined" { given: Thing, written: Shown, known: Shown },
        NamedOrLevelArgumentInAFace = "named-or-level-argument-in-a-face" { constructor: Thing, nth_field: u32, named: Option<Thing> },
        NameOfASetAsATerm = "name-of-a-set-as-a-term",
        NamesNoImplicitField = "names-no-implicit-field" { written: Thing, constructor: Thing },
        NamesNoImplicitOfTheSignature = "names-no-implicit-of-the-signature" { written: Thing, here: Vec<Thing> },
        NoCallWithListsAlone = "first-of-no-call-with-lists-alone",
        NoConfusionNotDerivedForAnIndexedFamily = "no-confusion-not-derived-for-an-indexed-family" { sort: Thing },
        NoDecisionOverAFunctionField = "no-decision-over-a-function-field" { sort: Thing },
        NoImplicitArgumentOfThatName = "no-implicit-argument-of-that-name" { given: Thing, expected: Vec<Thing>, applied: Option<(Shown, Shown)> },
        NotACofibrationVariable = "not-a-cofibration-variable",
        NotAdmitted = "not-admitted" { item: Thing },
        NotAField = "not-a-field" { label: Thing, of: Shown },
        NotAFieldOfTheRecord = "not-a-field-of-the-record" { label: Thing, expected: Shown, updated: Option<Shown> },
        NotAFieldsForm = "field-not-of-the-form" { written: Place },
        NoTailHelperAtThePosition = "no-tail-helper-at-the-position" { constructor: Thing, position: u32 },
        NotALiteralOfTheExtension = "not-a-literal-of-the-extension" { expected: Shown },
        NotAnIntervalVariable = "not-an-interval-variable",
        NotAType = "not-a-type" { term: Shown, actual: Shown },
        NotDeterminedByTheOpenedValue = "not-determined-by-the-opened-value" { open: Meta },
        NotDeterminedByTheWhereBlock = "not-determined-by-the-where-block" { function: Thing, open: Meta },
        NothingIsDerivedForTheSort = "nothing-is-derived-for-the-sort" { sort: Thing },
        NotInTheGrammarOfFaces = "not-in-the-grammar-of-faces",
        NoTypeIsKnownHere = "no-type-is-known-here" { of: CheckedOnly },
        NumeralAtAnOpenType = "numeral-at-an-open-type" { expected: Shown, undetermined: Blank },
        NumeralHasNoMeaning = "numeral-has-no-meaning" { expected: Shown },
        OfAnotherDataType = "constructor-of-another-data-type" { call: Place, expected: Shown },
        OfAPathConstructorApplication = "type-of-a-path-constructor-application" { expected: Shown, actual: Shown, reason: Why },
        OfATerm = "type-of-a-term" { expected: Shown, actual: Shown, reason: Why },
        OpenAtNoRecord = "open-at-no-record" { opens: Option<Thing>, actual: Shown },
        OpenedFieldOfNoDeclaredRecord = "opened-field-of-no-declared-record" { actual: Shown },
        OpenedRecordNotAdmitted = "opened-record-not-admitted" { record: Thing },
        OpenOfTwoRecords = "open-of-two-records",
        OpenPlaceOfASectionTakesNoArgument = "open-place-of-a-section-takes-no-argument" { of: Operator, at: Shown },
        OperandsOfASectionShortOfACube = "operands-of-a-section-short-of-a-cube" { of: Operator, left: u32, arity: u32, actual: Shown },
        ParameterInNoUniverse = "parameter-in-no-universe" { parameter: Option<Thing>, parameter_is: Sortless, ty: Option<Shown> },
        ParameterOfABlockInNoUniverse = "parameter-of-a-block-in-no-universe" { parameter: Option<Thing>, parameter_is: Sortless, ty: Option<Shown> },
        ParameterOfABlockWithoutAName = "parameter-of-a-block-without-a-name",
        ParameterOfATargetNotUniform = "parameter-of-a-target-not-uniform" { nth: u32 },
        ParameterWithoutAName = "parameter-without-a-name",
        PartialElementOffItsFace = "partial-element-off-its-face" { defined_on: Shown },
        PartsDisagree = "parts-disagree" { former: Former, face: Shown, earlier: Shown, ty: Option<Shown>, got: Shown, want: Shown, reason: Why, waited: bool },
        PathConstructorShortOfItsDimensions = "path-constructor-short-of-its-dimensions",
        PathInAnotherType = "path-constructor-in-another-type" { declared: Thing, mentions_a_declared_type: bool },
        PathTypeGivenTooFewArguments = "path-type-given-too-few-arguments" { path_type: Thing, nth: u32 },
        PathTypeGivenTooManyArguments = "path-type-given-too-many-arguments" { path_type: Thing },
        PathTypeOverTheParametersOfABlock = "path-type-over-the-parameters-of-a-block" { path_type: Thing },
        PatternAtABinderSort = "pattern-at-a-binder-sort" { domain_is: BinderSort },
        PatternAtAnExtensionType = "pattern-at-an-extension-type",
        PatternAtNoFunctionType = "pattern-at-no-function-type" { pattern: Option<Thing>, expected: Shown },
        PatternBindsAFieldWithImplicits = "pattern-binds-a-field-with-implicits" { field: Thing },
        PatternNamesNoImplicit = "pattern-names-no-implicit" { written: Thing, of: Thing, nth: u32, here: Vec<Thing> },
        PatternOfARecordAtAnOpenType = "pattern-of-a-record-at-an-open-type" { undetermined: Blank },
        PatternOfARecordAtNoRecord = "pattern-of-a-record-at-no-record" { expected: Shown },
        PatternOfARecordLeavesOutAField = "pattern-of-a-record-leaves-out-a-field" { of: Shown, field: Thing },
        PatternOfARecordWithPrivateFields = "pattern-of-a-record-with-private-fields" { record: Thing },
        PatternOnAConstructorBeingDeclared = "pattern-on-a-constructor-being-declared",
        PlaceOfASectionAgainstItsBinder = "place-of-a-section-against-its-binder" { of: Operator, wants: Shown, binds: Shown },
        PlainConstructorBuildsAnotherType = "plain-constructor-builds-another-type" { expected: Shown, actual: Shown, reason: Why },
        PointConstructorAtAPath = "point-constructor-at-a-path" { constructor: Thing, expected: Shown, own: Option<Shown> },
        PointConstructorAtATypeEndingInAPath = "point-constructor-at-a-type-ending-in-a-path" { expected: Shown, binders: u32 },
        PositionAtAnOpenType = "position-at-an-open-type" { asked: u32, undetermined: Blank },
        PositionAtNoProduct = "position-at-no-product" { asked: u32, actual: Shown },
        PreparingTheDerivedDefinitionsMetALimit = "preparing-the-derived-definitions-met-a-limit" { data: u32, limit: Limit, asked: Option<(u32, (u32, u32))> },
        PretypeAsATerm = "pretype-as-a-term" { ty: Shown },
        PrivateField = "private-field" { field: Thing, record: Thing },
        ProductHasFewerComponents = "product-has-fewer-components" { asked: u32, of: Shown },
        ProjectionAtAnOpenType = "projection-at-an-open-type" { field: Thing, undetermined: Blank },
        ProjectionAtNoRecord = "projection-at-no-record" { field: Thing, actual: Shown },
        ProofOfACofibrationNamed = "proof-of-a-cofibration-named" { name: Thing, domain: Place },
        QuotedTextAtAnOpenType = "quoted-text-at-an-open-type" { expected: Shown, undetermined: Blank },
        QuotedTextHasNoMeaning = "quoted-text-has-no-meaning" { expected: Shown },
        ReadAgainWhileOpen = "read-again-while-something-is-open" { tactic: Option<Thing>, open: Meta, again: ReadAgain },
        RecordHasNoField = "record-has-no-field" { field: Thing, term: Shown, ty: Shown },
        RecordOfAnOpenedFieldIsNotTold = "record-of-an-opened-field-is-not-told",
        RecordOfAnOpenIsNotTold = "record-of-an-open-is-not-told" { operator: Thing },
        RecordOpenedTwice = "record-opened-twice" { record: Thing },
        RecordValueAtAnOpenType = "record-value-at-an-open-type" { undetermined: Blank },
        RecordValueAtNoRecordType = "record-value-at-no-record-type" { expected: Shown },
        RecordValueWithPrivateFields = "record-value-with-private-fields" { record: Thing },
        RecursiveCallAtOtherLevels = "recursive-call-at-other-levels" { function: Thing },
        RecursiveFieldInAFaceAppliedOtherwise = "recursive-field-in-a-face-applied-otherwise" { field: Thing },
        RecursiveFieldInAnExternalArgument = "recursive-field-in-an-external-argument",
        RecursiveFieldWhereADimensionIsExpected = "recursive-field-where-a-dimension-is-expected" { constructor: Thing, field: Thing },
        RefersToItsOwnDeclarationGroup = "refers-to-its-own-declaration-group" { member: Thing },
        RefusedByTheKernel = "refused-by-the-kernel" { refused: Box<Refused> },
        RulesetAsATerm = "ruleset-as-a-term" { ruleset: Thing },
        ScrutineeInARecursiveCall = "scrutinee-in-a-recursive-call" { case: Box<Case> },
        ScrutineeUsedInACase = "scrutinee-used-in-a-case" { case: Box<Case> },
        SecondComponentOfAVin = "second-component-of-a-vin" { face: Shown, ty: Shown, want: Shown, got: Shown, reason: Why },
        SectionAtACubeOfMoreDimensions = "section-at-a-cube-of-more-dimensions" { open: u32, arity: u32, expected: Shown },
        SectionLeavesMoreOpenThanIsBound = "section-leaves-more-open-than-is-bound" { open: u32, expected: Shown, binds: u32 },
        SectionOfAConstructorStatesNoType = "section-of-a-constructor-states-no-type",
        SectionOfMorePlacesThanAreBound = "section-of-more-places-than-are-bound" { open: u32, bound: u32, expected: Shown },
        SectionTakesADimension = "section-takes-a-dimension" { of: Operator, at: Shown, binds: Shown },
        SharedConstructorAtAnOpenType = "shared-constructor-at-an-open-type" { call: Place, expected: Shown, undetermined: Blank },
        SidesOfAPairAtACompositeTypeDisagree = "sides-of-a-pair-at-a-composite-type-disagree" { face: Shown, earlier: Shown, ty: Shown, got: Shown, want: Shown, reason: Why },
        SignatureIsABinderSort = "signature-is-a-binder-sort" { signature_is: BinderSort },
        TacticAsATerm = "tactic-as-a-term" { tactic: Thing },
        TacticAtItsFullArityHasNoGoal = "tactic-at-its-full-arity-has-no-goal",
        TacticCallEndedByAnOptionHasNoGoal = "tactic-call-ended-by-an-option-has-no-goal",
        TacticGaveATypeWhereItIsChecked = "tactic-gave-a-type-where-it-is-checked" { tactic: Thing },
        TacticGaveNoTypeWhereItStatesOne = "tactic-gave-no-type-where-it-states-one" { tactic: Thing },
        TacticThatCouldTakeFewerHasNoGoal = "tactic-that-could-take-fewer-has-no-goal",
        TacticThatCouldTakeMoreHasNoGoal = "tactic-that-could-take-more-has-no-goal",
        TacticWithNoArgumentHasNoGoal = "tactic-with-no-argument-has-no-goal",
        TakesNoLevelArguments = "takes-no-level-arguments" { after: Unleveled },
        TargetNotAsDeclared = "target-not-as-declared" { sort: Thing, indices: u32, fault: TargetsFault },
        TargetTakesNoLevels = "target-takes-no-levels" { sort: Thing },
        TcoeAtADataTypeWithoutIndices = "tcoe-at-a-data-type-without-indices" { data_type: Thing },
        TcoeBeginsElsewhere = "tcoe-begins-elsewhere" { actual: Shown, expected: Shown, reason: Why },
        TcoeInAFace = "tcoe-in-a-face",
        TcoeMayBeginElsewhere = "tcoe-may-begin-elsewhere" { actual: Shown, expected: Shown },
        TcoeOfAnOpenType = "tcoe-of-an-open-type" { undetermined: Blank },
        TcoeOfNoDataType = "tcoe-of-no-data-type" { actual: Shown },
        TermForTheKernelMentionsSomethingOpen = "term-for-the-kernel-mentions-something-open" { what: ForTheKernel, open: Meta, through: Option<Blank> },
        TextDiffersBetweenAlternatives = "text-differs-between-alternatives" { face: Shown, earlier: Shown, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        TooManyArgumentsForAConstructor = "too-many-arguments-for-a-constructor",
        TooManyArgumentsForThisConstructor = "too-many-arguments-for-this-constructor" { constructor: Thing, call: Place },
        TubeDoesNotStartAtTheCap = "tube-does-not-start-at-the-cap" { former: Former, face: Shown, start: Shown, ty: Shown, got: Shown, want: Shown, reason: Why, waited: bool },
        TupleAtACompositeType = "tuple-at-a-composite-type" { components: u32 },
        TupleAtADeclaredRecord = "tuple-at-a-declared-record" { expected: Shown },
        TupleAtALabeledRecord = "tuple-at-a-labeled-record" { expected: Shown },
        TupleAtAnOpenType = "tuple-at-an-open-type" { undetermined: Blank },
        TupleAtNoProduct = "tuple-at-no-product" { expected: Shown },
        TupleOfAnotherLength = "tuple-of-another-length" { written: u32, wanted: u32, expected: Shown },
        TuplePatternAtADeclaredRecord = "tuple-pattern-at-a-declared-record" { record: Thing },
        TuplePatternAtALabeledRecord = "tuple-pattern-at-a-labeled-record" { expected: Shown },
        TuplePatternAtAnOpenType = "tuple-pattern-at-an-open-type" { undetermined: Blank },
        TuplePatternAtNoProduct = "tuple-pattern-at-no-product" { expected: Shown },
        TuplePatternOfAnotherLength = "tuple-pattern-of-another-length" { written: u32, expected: Shown, wanted: u32 },
        TwoOpenedFieldsNamedAlike = "two-opened-fields-named-alike" { field: Thing, first: Thing, record: Thing },
        TypeDependsOnTheTermItself = "type-depends-on-the-term-itself",
        TypeDiffersUnderTheFaces = "type-differs-under-the-faces" { one: Shown, other: Shown },
        TypeOfAConstructorEndsInIt = "type-of-a-constructor-ends-in-what-was-not-admitted" { item: Thing },
        TypeOfADataDeclarationEndsOtherwise = "type-of-a-data-declaration-ends-otherwise",
        TypeOfAFieldMentionsTheDeclaration = "type-of-a-field-mentions-the-declaration",
        TypeOfAnAxiomIsAPretype = "type-of-an-axiom-is-a-pretype" { axiom: Thing, as_written: bool },
        TypeOfARecordDeclarationIsNoUniverse = "type-of-a-record-declaration-is-no-universe",
        TypeOfAWhereFunctionMentionsSomethingOpen = "type-of-a-where-function-mentions-something-open" { function: Thing, outer: Thing, mentions: Meta },
        UnfoldingOfIt = "unfolding-of-what-was-not-admitted" { item: Thing },
        UnfoldingOfNoDefinition = "unfolding-of-no-definition" { item: Thing },
        UnfoldingOfWhatDoesNotUnfoldHere = "unfolding-of-what-does-not-unfold-here" { definition: Thing },
        UnfoldInMentionsSomethingOpen = "unfold-in-mentions-something-open" { mentions: Meta },
        UnfoldInOfNoType = "unfold-in-of-no-type" { sort: Option<BinderSort> },
        UnfoldInOutsideADefinition = "unfold-in-outside-a-definition",
        UnfoldInReadMoreThanOnce = "unfold-in-read-more-than-once",
        UnfoldInTakesAnIdleVariable = "unfold-in-takes-an-idle-variable" { variable: Thing },
        UnfoldInUsesARecursiveCall = "unfold-in-uses-a-recursive-call",
        VinAtAnOpenType = "vin-at-an-open-type" { undetermined: Blank },
        VinAtAnotherDimension = "vin-at-another-dimension" { written: Shown, of_the_type: Shown },
        VinAtNoVType = "vin-at-no-v-type" { expected: Shown },
        VprojAtAnotherDimension = "vproj-at-another-dimension" { written: Shown, of_the_type: Shown },
        VprojOfAnOpenType = "vproj-of-an-open-type" { undetermined: Blank },
        VprojOfNoVType = "vproj-of-no-v-type" { actual: Shown },
        WaitsForWhatItGoesBy = "tactic-waits-for-what-it-goes-by" { tactic: Thing, open: Meta, goal: Shown },
        WaitsWhereItsTermIsRead = "tactic-waits-where-its-term-is-read" { tactic: Thing, open: Meta, goal: Shown },
        WhereFunctionWasNotElaborated = "where-function-was-not-elaborated" { function: Thing },
        WhetherItIsAType = "whether-it-is-a-type" { term: Shown, sort: Blank },
        WithNoName = "implicit-argument-with-no-name-not-determined" { of: Thing },
        WrittenLevelAboveWhatIsNeeded = "written-level-above-what-is-needed" { at_least: ShownLevel, needed: ShownLevel },
        WrittenOutInConstructors = "numeral-too-large" { at: Shown },
        WrongNumberOfArgumentsForAModule = "wrong-number-of-arguments-for-a-module" { takes: u32, given: u32 },
        WrongNumberOfLevelArguments = "wrong-number-of-level-arguments" { of: Thing, takes: u32, given: u32 },
        }
    /// The kernel's kind, under which the refusal is told.
    Blank, Finding, KernelKind, Kind, Limit, Meets, Meta, Place, Said, Shown, ShownLevel, Stopped,
    BoundaryMismatch {
    CannotInfer {
    ConstructorArity {
    ConstructorOfWrongType {
    DependsOnUnadmitted {
    ExpectedDataType {
    ExpectedFunctionType {
    ExpectedRecord {
    ExpectedType {
    ImplicitNotDetermined {
    ImplicitRequired {
    Internal {
    KernelRejected {
    LevelTooLarge {
    NestedRecursion {
    NotASignature {
    NotStrictlyPositive {
    NotStructural {
    NotYetSupported {
    NumeralTooLarge {
    pub fn kernel_kind(&self) -> KernelKind {
    RewriteNeedsPath {
    RewriteUndetermined {
    Scope {
    ScrutineeInCase {
    TacticRefused {
    Thing, Why,
    TypeMismatch {
    Unsupported {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Every finding by its kind, with its code and what the wording needs of it. `docs/elaborator/codes/` has the codes, with the fields
//! that a report shows: those are worked out from these, the text and the rows.
impl KernelRejected {
super::matters! {
use super::parts::*;
use super::{
}
}
};
