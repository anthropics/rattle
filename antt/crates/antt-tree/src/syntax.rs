




































































                $(self.$items.clear();)*
                $(self.$items.truncate(to.$items as usize);)*
                $(self.$nodes.clear();)*
                $(self.$nodes.truncate(to.$nodes as usize);)*
                $id(NonZeroU32::new(u32::try_from(ix + 1).expect("a handle")).expect("above zero"))
                &mut tree.arrays.$items
                &self.arrays.$items[list.start as usize..][..list.len as usize]
                &self.arrays.$nodes[id.ix()]
                Lengths { $($nodes: self.$nodes.len() as u32,)* $($items: self.$items.len() as u32,)* }
                NonZeroU32::new(u32::take(r)?).map($id)
                self.0.get() as usize - 1
                self.0.get().put(w)
            $($items: u32,)*
            $($items: Vec<$item>,)*
            $($nodes: u32,)*
            $($nodes: Vec<$node>,)*
            (self.start.wrapping_sub(from), self.end.wrapping_sub(from)).key(w)
            .push(u32::try_from(self.text.len()).expect("a short text"));
            .truncate(self.name_ends.last().map_or(0, |it| *it as usize));
            ahead,
            App(..) | Proj(..) | ProjN(..) | Var(_) | Global(..) | FromOutside(_)
            arrays: Bytes::take(r)?,
            arrays: self.arrays.lengths(),
            blocks,
            blocks: self.blocks,
            Con(_) | OwnCon(..) | Sibling(_) | Where(_) | Derived { .. }
            field,
            fn array(tree: &mut Tree) -> &mut Vec<$item> {
            fn clear(&mut self) {
            fn index(&self, id: $id) -> &$node {
            fn index(&self, list: List<$item>) -> &[$item] {
            fn lengths(&self) -> Lengths {
            fn put(&self, w: &mut Vec<u8>) {
            fn take(r: &mut &[u8]) -> Option<$id> {
            fn truncate(&mut self, to: &Lengths) {
            instances,
            instances: self.instances,
            len,
            len: end - start as u32,
            len: n as u32,
            len: self.arrays.of_blocks.len() as u32,
            len: self.len - n as u32,
            name,
            name_ends: Bytes::take(r)?,
            names: self.names(),
            of: PhantomData,
            of: PhantomData,
            of: PhantomData,
            of: PhantomData,
            of: PhantomData,
            opened,
            pat_places: Bytes::take(r)?,
            pub fn ix(self) -> usize {
            pub fn new(ix: usize) -> $id {
            public,
            self,
            self,
            self.arrays.tms[t.ix()],
            self.pat_places.key(w);
            self.tm_marks[t.ix()],
            self.tm_places.key(w);
            self.tm_places[t.ix()],
            star,
            start,
            start: 0,
            start: self.start + n as u32,
            start: self.start,
            start: start as u32,
            text: Bytes::take(r)?,
            tm_marks: Bytes::take(r)?,
            tm_places: Bytes::take(r)?,
            tree.arrays.of_field_lines.len(),
            tree.arrays.of_opened.len(),
            type Output = $node;
            type Output = [$item];
            under,
            w.cited.push(*self);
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
        #[derive(Clone, Debug, Default)]
        #[derive(Copy, Clone, Debug, Default)]
        #[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
        $(#[$doc])*
        $(impl Index<$id> for Tree {
        $(impl Index<List<$item>> for Tree {
        &mut self.arrays.calls[c.ix()]
        &mut self.arrays.decls[d.ix()]
        &mut self.arrays.pats[p.ix()]
        &mut self.arrays.vars[x.ix()]
        &mut T::array(self)[list.start as usize..][..list.len as usize]
        &self.text[from as usize..self.name_ends[n.ix()] as usize]
        (
        ((self.under, self.field, self.name), self.ahead).key(w)
        (Label, PatId), of_labeled_pats;
        (Label, TmId), of_labeled_tms;
        (lengths == (ahead.len(), stars.len())).then_some(())?;
        (self.blocks, self.instances) = (List::EMPTY, None);
        (self.blocks, self.instances) = (to.blocks, to.instances);
        (self.blocks, self.instances).key(w);
        (self.blocks, self.instances).put(w);
        (self.public, self.opened).put(w)
        (self.public, self.opened, self.star).key(w)
        (self.start, self.end).put(w)
        (self.start, self.len).put(w)
        (self.under, self.field, self.name).put(w)
        (tree.arrays.of_field_lines.iter_mut().zip(stars)).for_each(|(it, told)| it.star = told);
        (tree.arrays.of_opened.iter_mut().zip(ahead)).for_each(|(it, told)| it.ahead = told);
        (u32, LevelId), of_bounds;
        (u32, u64), of_options;
        )
        ) = (tm, at, marks);
        ) || matches!(
        );
        *self
        /// empty: `value` lists the parameters of a `module` line or the arguments of a `use` line
        /// of a record type that has the fields
        /// the record that a host says it is of
        /// the value is admitted under the declaration's name, at the type that it synthesizes, and unfolds everywhere
        Arg, of_args;
        ArgPat, of_arg_pats;
        array.extend(items);
        assert!(k < list.len());
        assert!(n <= self.len());
        assert!(n <= self.len());
        Binder, of_binders;
        Block, of_blocks;
        body: TmId,
        body: TmId,
        Built {
        bytes_struct!(Arrays { $($nodes,)* $($items,)* });
        CallId => Call, calls;
        CallId::new(self.arrays.calls.len() - 1)
        cap: TmId,
        cap: TmId,
        Case, of_cases;
        cases: List<Case>,
        Clause, of_clauses;
        clauses: List<Clause>,
        CofId => Cof, cofs;
        CofId::new(self.arrays.cofs.len() - 1)
        Con, of_cons;
        con: Item,
        cons: List<Con>,
        contents: Option<TmId>,
        DeclId => Decl, decls;
        DeclId, of_decls;
        DeclId::new(0)
        DeclId::new(self.arrays.decls.len() - 1)
        defines: bool,
        dim: Var,
        dim: Var,
        Face, of_faces;
        Field, of_fields;
        field: u32,
        FieldLine, of_field_lines;
        fields: List<Field>,
        from_outside: bool,
        if let Some(from) = w.from {
        if number as usize == w.cited.len() {
        if w.from.is_some() {
        impl $id {
        impl Arrays {
        impl Arrays {
        impl Bytes for $id {
        impl Listed for $item {
        InScope, of_in_scope;
        Item, of_items;
        kind: Coercion,
        Label, of_labels;
        LamBinder, of_lam_binders;
        len: 0,
        let ((public, opened), star) = (Bytes::take(r)?, None);
        let ((under, field, name), ahead) = (Bytes::take(r)?, None);
        let (ahead, stars): (Vec<_>, Vec<_>) = Bytes::take(r)?;
        let (blocks, instances) = Bytes::take(r)?;
        let (start, end) = Bytes::take(r)?;
        let (start, len) = Bytes::take(r)?;
        let array = T::array(self);
        let end = u32::try_from(array.len()).expect("a short list");
        let from = n.ix().checked_sub(1).map_or(0, |k| self.name_ends[k]);
        let lengths = (
        let mut tree = Tree {
        let number = *w.numbers.entry(*self).or_insert(w.cited.len() as u32);
        let start = array.len();
        LevelId => Level, levels;
        LevelId, of_levels;
        LevelId::new(self.arrays.levels.len() - 1)
        line: TmId,
        line: TmId,
        lines: List<FieldLine>,
        List {
        List {
        List {
        List::EMPTY
        matches!(
        motives: List<TmId>,
        name: Option<Name>,
        Name::new(self.name_ends.len() - 1)
        Named, of_named;
        names: List<Opened>,
        number.key(w)
        of: PhantomData,
        Opened, of_opened;
        Option<LevelId>, of_passed_levels;
        Option<TmId>, of_places;
        params: List<Binder>,
        params: List<Binder>,
        parts: List<(Label, PatId)>,
        passes: Passes,
        pat: PatId,
        PatId => Pat, pats;
        PatId, of_pats;
        PatId::new(self.arrays.pats.len() - 1)
        pub struct $id(NonZeroU32);
        r: TmId,
        r: TmId,
        r: TmId,
        record: Option<Item>,
        rest: bool,
        s: TmId,
        s: TmId,
        s: TmId,
        self.0 & bit != 0
        self.0.put(w)
        self.add_list(std::iter::repeat_n(first, len))
        self.arrays.calls.len()
        self.arrays.calls.push(call);
        self.arrays.clear();
        self.arrays.cofs.push(cof);
        self.arrays.decls.len()
        self.arrays.decls.push(decl);
        self.arrays.key(w);
        self.arrays.levels.push(level);
        self.arrays.of_blocks.push(block);
        self.arrays.of_named.iter().map(|it| it.item)
        self.arrays.pats.len()
        self.arrays.pats.push(pat);
        self.arrays.put(w);
        self.arrays.tms.len()
        self.arrays.tms.push(tm);
        self.arrays.truncate(&to.arrays);
        self.arrays.vars.len()
        self.arrays.vars.push(var);
        self.blocks = List {
        self.len == 0
        self.len as usize
        self.name_ends
        self.name_ends.clear();
        self.name_ends.key(w);
        self.name_ends.len()
        self.name_ends.put(w);
        self.name_ends.truncate(to.names);
        self.pat_places.clear();
        self.pat_places.push(at);
        self.pat_places.put(w);
        self.pat_places.truncate(self.pats());
        self.pat_places[p.ix()]
        self.text
        self.text.clear();
        self.text.key(w);
        self.text.push_str(name);
        self.text.put(w);
        self.tm_marks.clear();
        self.tm_marks.key(w);
        self.tm_marks.push(marks);
        self.tm_marks.put(w);
        self.tm_marks.truncate(self.tms());
        self.tm_marks[t.ix()]
        self.tm_places.clear();
        self.tm_places.push(at);
        self.tm_places.put(w);
        self.tm_places.truncate(self.tms());
        self.tm_places[t.ix()]
        self.vars.len().max(1)
        Some(FieldLine {
        Some(List {
        Some(Opened {
        Some(Place { start, end })
        Some(tree)
        sort: Item,
        start: 0,
        Step, of_steps;
        struct Arrays {
        struct Lengths {
        subject: Option<TmId>,
        T::array(self)[list.start as usize + k] = it;
        TmId => Tm, tms;
        TmId, of_tms;
        TmId::new(self.arrays.tms.len() - 1)
        Tube, of_tubes;
        tubes: List<Tube>,
        tubes: List<Tube>,
        ty: Option<TmId>,
        ty: TmId,
        ty: TmId,
        ty: TmId,
        u32::take(r).map(Item)
        use Tm::*;
        val: TmId,
        value: TmId,
        Var => VarInfo, vars;
        Var, of_vars;
        var: Var,
        Var::new(self.arrays.vars.len() - 1)
        Vec::from_iter(self.arrays.of_field_lines.iter().map(|it| it.star)).put(w);
        Vec::from_iter(self.arrays.of_opened.iter().map(|it| it.ahead)).put(w);
        which: Derived,
        write!(f, "[{}+{}]", self.start, self.len)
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
        })
        })
        })
        })*
        })*
        };
        };
    ($($(#[$doc:meta])* $id:ident),* $(,)?) => {$(
    (nodes { $($id:ident => $node:ty, $nodes:ident;)* } lists { $($item:ty, $items:ident;)* }) => {
    )*};
    /// `(a : A) × B × …`: flat, two components or more; `(B × C)` in brackets stays nested
    /// `(x y : A)`; `A` is in the scope of none of them
    /// `(x → h)`: a recursive field and its hypothesis
    /// `(ī : 𝕀) → A [ φ ↦ u | … ]`: the extension type
    /// `(φ)` where a term stands
    /// `0` (false) or `1`: an end of the interval or the number, by what is expected
    /// `?`, `?name`, or the probe `{! e !}` (s4 §4.7)
    /// `[φ]` as a domain: the type is a [`Tm::Prf`]
    /// `[φ]` as a type
    /// `_`
    /// `_`: a binder that nothing can use
    /// `_`: left to inference
    /// `_`; a printed blank `?0` too, which may be applied and projected (s4 §4.7)
    /// `A [ φ ↦ u | … ]` elsewhere: the cubical subtype
    /// `ap_c`, for this constructor
    /// `coe r s (i. A) a`, `fcoe`, `tcoe`; `dim` is bound in `line`
    /// `dim` is bound in `line`
    /// `discrete_by_fields`
    /// `e.f`, and the use of a field that an `open` line brought; the type of `e` says what `f` is (s4 §4.5)
    /// `e.k`; the place is the label's
    /// `elim e as m̄ [ c p̄ ↦ b | … ]`; with no subject it is a function (s4 §4.10)
    /// `fcoe`: between the indices of a data type
    /// `h ≥ ℓ`: the parameter's number and its bound, in rising order
    /// `lines`: one for each field
    /// `None`: no instance is in scope, and the group marks and binds none
    /// `open t use {…}` (s4 §4.12)
    /// `record r { f = e; … }`; a label may be a path, `f.0.g`, with its numbers in plain decimal
    /// `record { f : A; g as x : B f }`: a record type with no name; each field's variable is bound in the later types
    /// `record { x = p; y = q }`; `rest`: it ends in `..` and may leave fields out
    /// `ruleset S = L`: nothing for the kernel (s4 §4.13)
    /// `set_by_fields`
    /// `tail_c_d`
    /// `tcoe`: along the parameters of an indexed data type; the line is a family
    /// `ty` (indices, then a universe) and the constructors are in the scope of `params`
    /// `unfold ḡ in e` (s4 §4.15)
    /// `unfolding K = (f, g)`, which declares its symbol alone
    /// `x` or `_`
    /// `Y.no_confusion` and the like (s6-derived-definitions). `from_outside`: as [`Tm::FromOutside`]; the steps are the data type's
    /// `{x = e}` or `⦃x = e⦄`
    /// `{x}`, `{x = p}`, or in `⦃ ⦄`
    /// `{x}`, `{x = y}`, or either in `⦃ ⦄`
    /// `{ℓ, …}`
    /// `λ` with all the binders written after it; a λ written again in the body is another node
    /// `← e`: an entry of a tactic's list
    /// `∀ i. φ`
    /// `⦃x : A⦄`
    /// `𝔽`
    /// `𝕀`
    /// a `let` that lists the arguments for a module ([`Step::Let`])
    /// a blank that is written as antt prints one, `?0`: only such a blank may be applied or projected (s4 §4.7)
    /// a bound variable: of terms, of the interval or of cofibrations
    /// a call of a tactic
    /// a cofibration as written
    /// a constructor of a data type of the group
    /// A constructor pattern's is its head's.
    /// a constructor that is written as from outside its blocks, as [`Tm::FromOutside`] is
    /// a constructor's name: every constructor so named in scope; the expected type picks (s4 §4.5)
    /// A declaration is added before its terms, which name it, and is completed after them.
    /// a declaration of this tree
    /// a definition marked `pattern`: the pattern is what its call computes to
    /// A definition, data type, record, field's projection function, tactic or set. An item of a `module _` block around this place is
    /// a function of a `where` block around this place: it is lifted over the clause's variables and applied to them (s4 §4.12)
    /// A head with all its arguments, at least one; the head is no `App`. An operator with every place filled is one: its operands come
    /// a host gave it: text can name it by its spelling
    /// a host generated it: no text names it, and `name` is a hint
    /// A list of `len` copies of `first`, to be written by [`Tree::set`].
    /// a member of a set ([`Tm::Brought`])
    /// a member of the group that is not admitted yet: the function in its own clauses, an enclosing one, one of its `mutual` block, a
    /// A name for each: the admitted ones, then ALL the group's `where`-bound ones, of which those count that are in scope at the look-up.
    /// A name, an application or a projection.
    /// a pattern
    /// a projection that is the use of an opened field
    /// a quoted text in its one spelling, quotes included
    /// a set's name in a tactic's list, with the members that stand in its place, each perhaps under [`Tm::Back`]
    /// A signature and its clauses (s4 §4.9, matches). In a `where` block, one under a generated name whose type is `_` is the value of
    /// a signature with no clause
    /// a string of this tree; whoever builds the tree gives equal strings one handle
    /// a system by itself: a partial element
    /// A telescope as written, and its codomain. A domain may be `𝕀`, `𝔽` or `[φ]`.
    /// a term
    /// a tuple's or a record's pattern of variables, `_` and such patterns, perhaps with its type
    /// a universe level as written
    /// a variable that a host gives as a dimension
    /// a written binder (see the head of this file)
    /// All but the first `n`.
    /// always a number: its decimal digits, with no leading zero
    /// an `open` line.
    /// an application or a section that is written as an operator
    /// an earlier constructor of a data type of the group, by its number among that type's constructors (s4 §4.9)
    /// an item of a block around this place, written by its module's whole path: it takes the blocks' levels and parameters as arguments
    /// an operator with a place left open, `(x ∷◌)`: a λ over the open places, left to right (s2 §2.4, s4 §4.4)
    /// antt named a `⦃x⦄` that a pattern passes over, so that a look-up finds it (s4 §4.11a): no text names it
    /// around
    /// as many steps or fewer that come to the same; the core computes by these
    /// bound in `⦃ ⦄` or by `let instance`: a candidate for look-ups in its scope (s4 §4.11a)
    /// data type in its constructors (s4 §4.9, §4.12; matches §11)
    /// Drops what was added since.
    /// Empty again; the room stays.
    /// every constructor of that name in scope
    /// everywhere else
    /// first.
    /// For whoever completes a tree before the core reads it.
    /// Functions and `open` lines, in the scope of the patterns' variables; each is seen by the later ones and by the body (s4 §4.12).
    /// how many level parameters it declares
    /// How many positions of a telescope it is.
    /// How many terms, variables, declarations and names it has, for tables beside it.
    /// how many variables are in scope
    /// how many variables are in scope where it begins: the blocks' parameters, and for a `where`-bound one the variables of the clauses
    /// in the parameters of each block, outermost first
    /// it equals its body only where a declaration unfolds it; false for an `abbrev`
    /// its number in the module; `u32::MAX` for the `module` line
    /// its own line's names, then those of the blocks' lines: unfolded in the body, not in the type
    /// its place shows other text: antt, a plug-in or a set made it
    /// levels and terms: a variable, whose value applies this definition to them
    /// levels and terms: the definition that lists them
    /// list.
    /// meant at the block's own variables (s4 §4.12). The steps are what its `use` line passes.
    /// No text writes it: if the pattern's constructor is `con`, the variable names its instance field number `field`, which the text
    /// not marked `pub`
    /// Of a `*`: its place, and the first field that this module sees of the record that an earlier run found ([`Opened::ahead`]).
    /// of data types, by a host's word (s6 §6.7)
    /// one for each argument, left to right; `None` for `f = e`
    /// one for each line on the way, the nearest first
    /// one for each place of the shape that is no word; at a list's place a tuple is the list
    /// One more block, inside those that it has.
    /// outermost first; their parameters are the first variables of every declaration
    /// over the level parameters in scope; `None`: nothing was given for it
    /// passes over; else the variable is bound to nothing and unused. It stands where the field would be written, and is no argument (s4
    /// text that antt read for a host
    /// text that the scope pass refused: to elaborate it is to refuse with that refusal, whose number among the group's this is (s4 §4.7)
    /// that finds another refuses.
    /// the `open` line under the field: whether it is `pub`, and its list, which is empty for `*`
    /// The caller gives each string once.
    /// The declared name. Of a `mutual` block its first member's; of an `open` line the name that it defines, or else the first of its
    /// the fields of the groups that it stands in, outermost first
    /// The first `n`.
    /// the group declares something `pub`
    /// The group itself: the first declaration.
    /// the k-th of the declaration's [`Decl::levels`]
    /// the level parameters in scope: those of the blocks around first
    /// The marks of a function's signature. A `mutual` block has them for all its members, but for `instance`.
    /// The pattern is a variable, a tuple's or a record's (s4 §4.2); `let instance x` is told by the variable.
    /// the place of the application up to this argument
    /// the set that the tactic names for itself
    /// The text below was parsed on the word of an earlier run (`Ask::UpToTheOpen`) that the name is this field, with this fixity. A run
    /// What its `unfolding` lines and `unfold … in` name.
    /// what the module at hand is given
    /// which of the tactic's options, and its number
    /// which of the tactic's shapes the call was read by
    /// §4.11a).
    0 Function { ty, clauses }, 1 Data { params, ty, cons }, 2 Record { params, ty, fields, lines }, 3 Mutual(a), 4 Open { record, value, names, defines },
    0 Var(a), 1 Global(a, b), 2 FromOutside(a), 3 Con(a), 4 Sibling(a), 5 OwnCon(a, b), 6 Where(a), 7 Derived { sort, which, from_outside, passes },
    17 Ext(a, b, c), 18 Sub(a, b), 19 Times(a), 20 RecTy(a), 21 Let { pat, ty, val, body }, 22 Unfold(a, b), 23 Tuple(a), 24 RecordLit(a),
    25 RecordUpdate(a, b), 26 Type(a), 27 I, 28 F, 29 Prf(a), 30 End(a), 31 Numeral(a), 32 Text(a), 33 Cof(a), 34 Sys(a),
    35 Coe { kind, r, s, dim, line, body }, 36 Hcom { r, s, cap, tubes }, 37 Com { r, s, dim, line, cap, tubes }, 38 V(a), 39 Vin(a), 40 Vproj(a),
    41 InS(a), 42 OutS(a), 43 Call(a), 44 Back(a), 45 Brought(a, b), 46 Elim { subject, motives, cases }
    5 Ruleset(a)
    8 Hole { name, contents }, 9 Blank, 10 Refused(a), 11 App(a, b), 12 Section(a, b), 13 Proj(a, b), 14 ProjN(a, b, c), 15 Lam(a, b), 16 Pi(a, b),
    above_blocks,
    And(CofId, CofId),
    Ap(Item),
    App(TmId, List<Arg>),
    args,
    arrays: Arrays,
    arrays: Lengths,
    at,
    at,
    axiom,
    Back(TmId),
    Below,
    BelowTy,
    Blank,
    Blank,
    Blank,
    Blank,
    blocks: List<Block>,
    body
    bounds,
    Brought(TmId, List<TmId>),
    bundle,
    Call(CallId),
    CallId,
    Coe {
    Coe,
    Cof(CofId),
    Cof,
    CofId,
    Com {
    Con(List<Item>),
    Con(List<Item>),
    Con(PatHead, List<ArgPat>),
    Data {
    DeclId,
    Def(Item),
    Derived {
    derives_nothing
    Diag,
    Discrete,
    Elim {
    End(bool),
    Eq(Dim, Dim),
    Explicit(PatId),
    Explicit(TmId),
    Explicit,
    Ext(List<Var>, TmId, List<Face>),
    F,
    fn array(tree: &mut Tree) -> &mut Vec<Self>;
    fn clone(&self) -> List<T> {
    fn default() -> List<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn key(&self, w: &mut Keyed) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn put(&self, w: &mut Vec<u8>) {
    fn take(r: &mut &[u8]) -> Option<FieldLine> {
    fn take(r: &mut &[u8]) -> Option<Item> {
    fn take(r: &mut &[u8]) -> Option<List<T>> {
    fn take(r: &mut &[u8]) -> Option<Opened> {
    fn take(r: &mut &[u8]) -> Option<Place> {
    fn take(r: &mut &[u8]) -> Option<Tree> {
    Forall(Var, CofId),
    Formal,
    FromOutside(Item),
    Function {
    Generated,
    Given,
    Global(Item, Passes),
    Hcom {
    here,
    Hole {
    Hyp(Var, Var),
    I,
    Implicit(ArgLabel, Var),
    Implicit,
    InS(TmId),
    Inserted,
    instance
    Instance,
    instance,
    instances: Option<Instances>,
    IsSet,
    kind,
    Lam(List<LamBinder>, TmId),
    len: u32,
    Let {
    Let(TmId, Item),
    LevelId,
    Levels(List<LevelId>),
    Levels(List<Option<LevelId>>),
    levels,
    lists {
    Max(LevelId, LevelId),
    Mutual(List<DeclId>),
    Name,
    name,
    name,
    name_at,
    name_ends: Vec<u32>,
    Named(ArgLabel, PatId),
    Named(ArgLabel, TmId),
    names,
    names: usize,
    NoConfusion,
    NoConfusionFn,
    nodes {
    not_admitted
    Num(u32),
    Numeral(Name),
    of: PhantomData<fn() -> T>,
    One,
    opaque,
    Open {
    options,
    Or(CofId, CofId),
    origin,
    origin,
    OutS(TmId),
    Own(DeclId, u32),
    own,
    OwnCon(DeclId, u32),
    Param(u32),
    PassedOver {
    pat_places: Vec<Place>,
    PatId,
    pats,
    Pattern(PatId, Option<TmId>),
    pattern,
    Pi(List<Binder>, TmId),
    Plus(LevelId, u64),
    Prf(CofId),
    private,
    Proj(TmId, Label),
    ProjN(TmId, u32, Place),
    pub above_blocks: List<InScope>,
    pub ahead: Option<(Option<Item>, Option<crate::rows::Fixity>)>,
    pub args: List<TmId>,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub at: Place,
    pub axiom: bool,
    pub blocks: List<Block>,
    pub body: TmId,
    pub body: TmId,
    pub body: TmId,
    pub body: TmId,
    pub bounds: List<(u32, LevelId)>,
    pub bundle: bool,
    pub cof: CofId,
    pub cof: CofId,
    pub const ARGUMENTS: u8 = Marks::OPENED;
    pub const BROUGHT: u8 = 2;
    pub const DIMENSION: u8 = 64;
    pub const EMPTY: List<T> = List {
    pub const GUEST: u8 = 16;
    pub const OPENED: u8 = 8;
    pub const OPERATOR: u8 = 4;
    pub const PRINTED: u8 = 32;
    pub const UNWRITTEN: u8 = 1;
    pub const WHOLE_PATH: u8 = 128;
    pub derives_nothing: bool,
    pub dim: Var,
    pub end: u32,
    pub fewest: List<Step>,
    pub field: Label,
    pub fn add_block(&mut self, block: Block) {
    pub fn add_call(&mut self, call: Call) -> CallId {
    pub fn add_cof(&mut self, cof: Cof) -> CofId {
    pub fn add_decl(&mut self, decl: Decl) -> DeclId {
    pub fn add_level(&mut self, level: Level) -> LevelId {
    pub fn add_list<T: Listed>(&mut self, items: impl IntoIterator<Item = T>) -> List<T> {
    pub fn add_name(&mut self, name: &str) -> Name {
    pub fn add_pat(&mut self, pat: Pat, at: Place) -> PatId {
    pub fn add_room<T: Listed + Copy>(&mut self, len: usize, first: T) -> List<T> {
    pub fn add_tm(&mut self, tm: Tm, at: Place, marks: Marks) -> TmId {
    pub fn add_var(&mut self, var: VarInfo) -> Var {
    pub fn at(&self, t: TmId) -> Place {
    pub fn back_to(&mut self, to: &Built) {
    pub fn built(&self) -> Built {
    pub fn call_mut(&mut self, c: CallId) -> &mut Call {
    pub fn calls(&self) -> usize {
    pub fn clear(&mut self) {
    pub fn decl_mut(&mut self, d: DeclId) -> &mut Decl {
    pub fn decls(&self) -> usize {
    pub fn has(self, bit: u8) -> bool {
    pub fn is_empty(self) -> bool {
    pub fn is_spine(&self) -> bool {
    pub fn len(self) -> usize {
    pub fn list_mut<T: Listed>(&mut self, list: List<T>) -> &mut [T] {
    pub fn marks(&self, t: TmId) -> Marks {
    pub fn name(&self, n: Name) -> &str {
    pub fn names(&self) -> usize {
    pub fn pat_at(&self, p: PatId) -> Place {
    pub fn pat_mut(&mut self, p: PatId) -> &mut Pat {
    pub fn pats(&self) -> usize {
    pub fn positions(&self) -> usize {
    pub fn root(&self) -> DeclId {
    pub fn set<T: Listed>(&mut self, list: List<T>, k: usize, it: T) {
    pub fn set_tm(&mut self, t: TmId, tm: Tm, at: Place, marks: Marks) {
    pub fn skip(self, n: usize) -> List<T> {
    pub fn take(self, n: usize) -> List<T> {
    pub fn tms(&self) -> usize {
    pub fn unfolded(&self) -> impl Iterator<Item = Item> {
    pub fn var_mut(&mut self, x: Var) -> &mut VarInfo {
    pub fn vars(&self) -> usize {
    pub here: InScope,
    pub id: u32,
    pub instance: bool,
    pub instance: bool,
    pub instance: bool,
    pub instances: Option<Instances>,
    pub item: Item,
    pub kind: ArgKind,
    pub kind: BinderKind,
    pub kind: DeclKind,
    pub label: Label,
    pub label: Label,
    pub levels: List<Label>,
    pub levels: u32,
    pub name: Label,
    pub name: Label,
    pub name: Label,
    pub name: Name,
    pub name: Name,
    pub name_at: Place,
    pub names: List<TmId>,
    pub not_admitted: List<TmId>,
    pub opaque: bool,
    pub opened: Option<(bool, List<Opened>)>,
    pub options: List<(u32, u64)>,
    pub origin: Origin,
    pub origin: Origin,
    pub own: Option<TmId>,
    pub params: List<Binder>,
    pub pat: PatId,
    pub pats: Option<List<ArgPat>>,
    pub pattern: bool,
    pub private: bool,
    pub public: bool,
    pub public: bool,
    pub sealing: Sealing,
    pub shape: u32,
    pub slot: u32,
    pub slots: u32,
    pub slots: u32,
    pub star: Option<(Place, Option<Item>)>,
    pub start: u32,
    pub steps: List<Step>,
    pub tactic: Item,
    pub ty: TmId,
    pub ty: TmId,
    pub ty: TmId,
    pub under: List<Label>,
    pub unfoldable: bool,
    pub unfolding: List<Named>,
    pub upto: Place,
    pub var: Var,
    pub vars: List<Var>,
    pub wheres: List<DeclId>,
    public
    RecBelow,
    Record {
    Record {
    RecordLit(List<(Label, TmId)>),
    RecordUpdate(TmId, List<(Label, TmId)>),
    RecTy(List<Field>),
    Refused(u32),
    Ruleset(TmId),
    Same,
    sealing,
    Section(TmId, List<Option<TmId>>),
    shape,
    Sibling(DeclId),
    slot,
    slots
    slots
    start: u32,
    Sub(TmId, List<Face>),
    Sys(List<Face>),
    tactic,
    Tail(Item, u32),
    Terms(Item),
    Text(Name),
    text: String,
    Times(List<Binder>),
    tm_marks: Vec<Marks>,
    tm_places: Vec<Place>,
    TmId,
    Total,
    Tuple(List<PatId>),
    Tuple(List<TmId>),
    Type(LevelId),
    Typed(List<Var>, TmId),
    Unfold(List<Named>, TmId),
    unfoldable,
    unfolding,
    V([TmId; 4]),
    Var(Var),
    Var(Var),
    Var(Var),
    Var(Var),
    Var(Var),
    Var,
    Vin([TmId; 3]),
    Vproj([TmId; 3]),
    Where(DeclId),
    wheres,
    Written,
    Zero,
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
    };
    };
#[derive(Clone, Debug, Default)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug)]
#[derive(Copy, Clone, Debug, Default)]
#[derive(Copy, Clone, Debug, Default)]
#[derive(Copy, Clone, Debug, Default)]
#[derive(Copy, Clone, Debug, Default)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! `tree[id]` gives a node (Copy), `tree[list]` a slice. Pages: docs/elaborator/s2 to s6, and matches/.
//! domain of `A → B`, `_` in a pattern, a binder that the core inserts) takes no slot.
//! is bound, so the written variables of a context are an array by slot: bind them in the order of their slots. What binds no `Var` (the
//! NODES. A term or a pattern is a part of one other at most, so a walk meets it once. Nothing is said by the order of their numbers.
//! One [`Tree`] holds the whole group, its `where` blocks and `mutual` members included. Nodes stand in flat arrays and are read by handle:
//! The tree of one declaration group, as the core reads it: names are resolved, operators are parsed, nothing is typed.
//! VARIABLES. Each binder that a text writes is a [`Var`], and a use is that `Var`. Its `slot` is the number of `Var`s in scope where it
/// `(x y : A)`: one position for each variable, and `A` is in the scope of none of them. With no variable it is ONE position that nothing
/// `c p̄ ↦ b` (a [`Pat::Con`]), or `x ↦ b` and `_ ↦ b` for the constructors that are left
/// `f` or `f as h` in an `open` line's list
/// `{x …}` or `⦃x …⦄`: it is for the implicit binder of that name in those brackets (s4 §4.11)
/// `φ ↦ j. u`; `dim` is bound in `body`
/// `φ ↦ u`; the place is the cofibration's
/// A `module _` block, or the `module` line's, around the group (s4 §4.12). Items share the parameters of the blocks that they have in
/// A constructor; those that were declared together share their type's node.
/// A field of a record type: its label (a name or a numeral), the variable that stands for it in the later fields' types, its type.
/// A name as written, with its place: a field, a label, a declaration's own name, a level parameter.
/// A run of `T`s in the tree's array of them.
/// An item outside the group: the number of its row in the session's table, which the looks take.
/// an item with the place of its name
/// common.
/// How far a tree was built.
/// names: the domain of `A → B`, a component of `×`, `[φ]` (s4 §4.3).
/// s2 §2.3, matches §8. Variables are bound left to right as written.
/// s4 §4.14
/// s4 §4.2, §4.11
/// s4 §4.4
/// s4 §4.8
/// tells. A host may give many nodes one place.
/// The definitions marked `instance` at one place (s4 §4.11a).
/// What `use` lines pass to an item for the parameters of its `module` line (s4 §4.12). Most names pass nothing.
/// What a tree keeps lists of.
/// What is known of a term beside its form.
/// Where a name comes from.
/// Where a thing stands: bytes of the module's text, or a host's ticket. The core hands it back, and compares places only to choose what it
bytes_enum!(ArgKind { 0 Explicit(a), 1 Named(a, b), 2 Levels(a) });
bytes_enum!(ArgPat { 0 Explicit(a), 1 Named(a, b), 2 PassedOver { con, field, var } });
bytes_enum!(BinderKind { 0 Explicit, 1 Implicit, 2 Instance, 3 Cof });
bytes_enum!(Coercion { 0 Coe, 1 Formal, 2 Total });
bytes_enum!(Cof { 0 Eq(a, b), 1 And(a, b), 2 Or(a, b), 3 Forall(a, b), 4 Var(a) });
bytes_enum!(DeclKind {
bytes_enum!(Derived { 0 NoConfusion, 1 NoConfusionFn, 2 Diag, 3 BelowTy, 4 Below, 5 RecBelow, 6 IsSet, 7 Discrete, 8 Ap(a), 9 Tail(a, b) });
bytes_enum!(Dim { 0 Zero, 1 One, 2 Var(a) });
bytes_enum!(LamBinder { 0 Var(a), 1 Implicit(a, b), 2 Typed(a, b), 3 Pattern(a, b) });
bytes_enum!(Level { 0 Num(a), 1 Param(a), 2 Plus(a, b), 3 Max(a, b), 4 Blank });
bytes_enum!(Origin { 0 Written, 1 Blank, 2 Given, 3 Generated, 4 Inserted });
bytes_enum!(Pat { 0 Var(a), 1 Blank, 2 Hyp(a, b), 3 Tuple(a), 4 Record { parts, rest }, 5 Con(a, b) });
bytes_enum!(PatHead { 0 Con(a), 1 Own(a, b), 2 Def(a) });
bytes_enum!(Step { 0 Levels(a), 1 Terms(a), 2 Same, 3 Let(a, b) });
bytes_enum!(Tm {
bytes_struct!(Arg { kind, upto });
bytes_struct!(ArgLabel { label, instance });
bytes_struct!(Binder { kind, vars, ty });
bytes_struct!(Block { id, params, levels });
bytes_struct!(Call {
bytes_struct!(Case { pat, body });
bytes_struct!(Clause {
bytes_struct!(Con { name, ty });
bytes_struct!(Decl {
bytes_struct!(Face { cof, at, body });
bytes_struct!(Field { label, var, ty });
bytes_struct!(InScope {
bytes_struct!(Instances {
bytes_struct!(Label { name, at });
bytes_struct!(Marks(a));
bytes_struct!(Named { item, at });
bytes_struct!(Passes { steps, fewest });
bytes_struct!(Sealing {
bytes_struct!(Tube { cof, at, dim, body });
bytes_struct!(VarInfo {
handles! {
impl Binder {
impl Bytes for FieldLine {
impl Bytes for Item {
impl Bytes for Opened {
impl Bytes for Place {
impl Bytes for Tree {
impl Marks {
impl Tm {
impl Tree {
impl<T> Bytes for List<T> {
impl<T> Clone for List<T> {
impl<T> Copy for List<T> {}
impl<T> Default for List<T> {
impl<T> List<T> {
impl<T> std::fmt::Debug for List<T> {
macro_rules! handles {
macro_rules! tree {
pub enum ArgKind {
pub enum ArgPat {
pub enum BinderKind {
pub enum Coercion {
pub enum Cof {
pub enum DeclKind {
pub enum Derived {
pub enum Dim {
pub enum LamBinder {
pub enum Level {
pub enum Origin {
pub enum Pat {
pub enum PatHead {
pub enum Step {
pub enum Tm {
pub struct Arg {
pub struct ArgLabel {
pub struct Binder {
pub struct Block {
pub struct Built {
pub struct Call {
pub struct Case {
pub struct Clause {
pub struct Con {
pub struct Decl {
pub struct Face {
pub struct Field {
pub struct FieldLine {
pub struct InScope {
pub struct Instances {
pub struct Item(pub u32);
pub struct Label {
pub struct List<T> {
pub struct Marks(pub u8);
pub struct Named {
pub struct Opened {
pub struct Passes {
pub struct Place {
pub struct Sealing {
pub struct Tree {
pub struct Tube {
pub struct VarInfo {
pub trait Listed: Sized {
tree! {
use crate::bytes::{Bytes, Keyed, bytes_enum, bytes_struct};
use std::marker::PhantomData;
use std::num::NonZeroU32;
use std::ops::Index;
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
});
});
});
});
});
});
});
});
});
