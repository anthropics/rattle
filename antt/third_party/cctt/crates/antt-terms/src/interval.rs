


















































                            Next::Formula(a),
                            Next::Formula(b),
                            Next::Join(matches!(f, CofF::And(..))),
                        "And("
                        "Or("
                        // not settled: the connective holds just when its right operand does
                        ]),
                        _ => done.push(atom(f)),
                        break;
                        ca.extend(cb);
                        cb.push_front(c);
                        CofF::And(a, b) | CofF::Or(a, b) => work.extend([
                        Next::Formula(a),
                        Next::Formula(b),
                        Next::Text(")"),
                        Next::Text(", "),
                        out.push_back(x.conj(y));
                        phi = right;
                        return no_set(ca);
                    && let Some(earlier) = self.in_hand.replace(std::mem::replace(f, hole.clone()))
                    (_, atom) if !atom.is_connective() => break y.clone(),
                    (atom, _) if !atom.is_connective() => break x.clone(),
                    (CofF::And(p, q) | CofF::Or(p, q), _) if levels < 4 => (x, y) = (p, q),
                    // `ca` then `cb`, moving the shorter list: a chain of n disjuncts then costs n
                    // moves whichever side it grows on, not a copy of the rest at every link
                    ]);
                    _ => break Rc::new(CofF::Top),
                    ca[0].conj_in_place(&cb[0], &mut has);
                    continue;
                    continue;
                    done.push(join(and, a, b));
                    enter(f);
                    for c in ca.into_iter().rev() {
                    for y in &cb {
                    if ca.len() >= cb.len() {
                    let a = done.pop().expect("the left operand's result");
                    let b = done.pop().expect("the right operand's result");
                    match f {
                    None => return holds,
                    out.write_str(if matches!(f, CofF::And(..)) {
                    pair = (a, c);
                    pending.push((matches!(phi, CofF::And(..)), b));
                    phi = a;
                    return (ca, has);
                    return no_set(cb);
                    self.later.push(earlier);
                    Some((and, right)) if and == holds => {
                    Some(_) => {}
                    work.extend([
                    work.push((b, d));
                    }
                    }
                    }
                    }
                    }
                    } else {
                    })?;
                && let CofF::And(a, b) | CofF::Or(a, b) = &mut f
                (*work.borrow_mut())((ca.len() as u64).saturating_mul(cb.len() as u64));
                (CofF::And(a, b), CofF::And(c, d)) | (CofF::Or(a, b), CofF::Or(c, d)) => {
                (CofF::Eq(i, j), CofF::Eq(k, l)) if i == k && j == l => {}
                (CofF::Top, CofF::Top) | (CofF::Bot, CofF::Bot) => {}
                (CofF::Var(v), CofF::Var(w)) if v == w => {}
                (f, g) if std::ptr::eq(f, g) => {}
                *r = to;
                // (below some sixteen variables a set costs more than it saves)
                // orient: the larger variable's class joins the smaller's
                _ => return false,
                c.eqs.push(*atom);
                c.vars.push(*v);
                CofF::And(..) | CofF::Or(..) => unreachable!("not an atom"),
                CofF::And(a, b) | CofF::Or(a, b) => {
                CofF::Bot => false,
                CofF::Bot => no_set(VecDeque::new()),
                CofF::Eq(i, j) => no_set(Clause::default().with_eq(*i, *j).into_iter().collect()),
                CofF::Eq(i, j) => self.rep(*i) == self.rep(*j),
                CofF::Top => no_set([Clause::default()].into()),
                CofF::Top => true,
                CofF::Var(v) => no_set([Clause::default().with_var(*v)].into()),
                CofF::Var(v) => self.var_holds(*v),
                for x in &ca {
                if !and {
                if (ca.len(), cb.len()) == (1, 1) && ca[0].vars.len() >= cb[0].vars.len().max(16) {
                if f.is_connective()
                let (lo, hi) = if x < y { (x, y) } else { (y, x) };
                let mut out = VecDeque::new();
                levels += 1;
                match (&**x, &**y) {
                match pending.pop() {
                Next::Formula(CofF::Bot) => out.write_str("Bot")?,
                Next::Formula(CofF::Eq(i, j)) => write!(out, "Eq({i:?}, {j:?})")?,
                Next::Formula(CofF::Top) => out.write_str("Top")?,
                Next::Formula(CofF::Var(v)) => write!(out, "Var({v:?})")?,
                Next::Formula(f @ (CofF::And(a, b) | CofF::Or(a, b))) => {
                Next::Formula(f) => {
                Next::Join(and) => {
                Next::Text(s) => out.write_str(s)?,
                no_set(out)
                None => return true,
                out.take(a, &hole);
                out.take(b, &hole);
                return Holds::No;
                self.entails_levels(a, levels - 1) && self.entails_levels(b, levels - 1)
                self.entails_levels(a, levels - 1) || self.entails_levels(b, levels - 1)
                self.eqs.push(*atom);
                self.solve(hi, I::var(lo));
                self.true_vars.insert(at, *v);
                self.vars.push(*v);
                Some(next) => pair = next,
                {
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
            !matches!(v, CofVar::Bound(l) if l >= self.nvars),
            "cofibration variable {v:?} not in scope"
            "interval variable {i} not in scope of {self:?}"
            && (CofF::frees(a, b) || CofF::frees(b, a))
            && cl.vars.iter().all(|&v| self.var_holds(v))
            (a, b) => CofF::And(Rc::new(a), Rc::new(b)),
            (a, b) => CofF::Or(Rc::new(a), Rc::new(b)),
            (a, CofF::Bot) => a,
            (a, CofF::Top) => a,
            (CofF::Bot, _) | (_, CofF::Bot) => CofF::Bot,
            (CofF::Bot, b) => b,
            (CofF::Top, _) | (_, CofF::Top) => CofF::Top,
            (CofF::Top, b) => b,
            (None, None) => return Some(false),
            (None, Some(y)) => self.solve(y, i),
            (Some(x), None) => self.solve(x, j),
            (Some(x), Some(y)) => {
            ..Cof::default()
            // (`f` is dropped here holding atoms only)
            // (One with another owner only has its count lowered. If its other owners all come up
            // a false conjunct settles its conjunction, a true disjunct its disjunction, and that
            // answer then counts as the left operand's answer for the enclosing connective
            // here too, the last of them to come up frees it.)
            /// a level deeper, if that owner is freed here first. An atom stays: freeing it goes no
            /// deeper.
            /// left in place because it has another owner now would be freed by its node's drop,
            /// Takes the operand `f` out of its node if it is a connective, WHATEVER its count. One
            CofF::And(..) | CofF::Or(..) if levels == 0 => self.entails_by_loop(phi),
            CofF::And(a, b) => {
            CofF::Bot => false,
            CofF::Eq(i, j) => self.rep(*i) == self.rep(*j),
            CofF::Or(a, b) => {
            CofF::take_apart(a, b);
            CofF::Top => true,
            CofF::Var(v) => self.var_holds(*v),
            dom: dom.0,
            enter(self);
            eqs: InlineBuf::new((I::ZERO, I::ZERO)),
            Err(_) => i,
            fn take(&mut self, f: &mut Rc<CofF>, hole: &Rc<CofF>) {
            Formula(&'a CofF),
            Formula(&'a CofF),
            has.extend(self.vars.iter());
            if !self.eqs.contains(atom) {
            if !self.eqs.contains(atom) {
            if !self.vars.contains(v) {
            if *r == from {
            if has.insert(*v) {
            if let Err(at) = self.true_vars.binary_search(v) {
            if let Some(mut f) = Rc::into_inner(f)
            if theta.assume_eq(i, j) == Some(false) {
            in_hand: Option<Rc<CofF>>,
            Join(bool),
            l < self.dom,
            later: Vec<Rc<CofF>>,
            let (mut x, mut y) = (&*a, &*b);
            let holds = match phi {
            let mut levels = 0;
            loop {
            loop {
            match next {
            match next {
            match pair {
            match work.pop() {
            None => write!(f, "{}", self.0),
            Ok(at) => self.reps[at],
            return atom(self);
            return Holds::Yes;
            return i;
            return None;
            return self.fold_by_loop(enter, atom, join);
            return Some(self);
            return Some(true);
            self.eqs.push(atom);
            self.true_vars.dedup();
            self.true_vars.extend(vars);
            self.true_vars.sort();
            self.vars.push(v);
            Some(l) => write!(f, "i{l}"),
            Text(&'static str),
            vars: InlineBuf::new(CofVar::Bound(0)),
            {
            |_| (*work.borrow_mut())(1),
            |and, (mut ca, mut has), (mut cb, _)| {
            |f| match f {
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
            };
        #[derive(Default)]
        &self,
        &self,
        &self,
        &self.eqs
        &self.vars
        (c, CofVar::Bound(self.nvars))
        );
        );
        );
        // (`v` was a representative, so it has no entry yet)
        // (the set is `conj_in_place`'s `has`: empty unless that built the one clause)
        // a formula to compute, or a connective whose operands' results are the top two of `done`
        // A placeholder left wherever a connective is taken out: an atom found near the top, of
        // Both closures call `work`, so they share it through a `RefCell`.
        // operand, which is looked at only if the left one has not settled it.
        // The connectives being decided, innermost last: whether it is a conjunction, and its right
        // the pairs still to compare after the one in hand, the leftmost last
        // which each use only raises the reference count, or failing that a new one.
        /// is not allocated until some node gives up two. No node of a chain does.
        /// The connectives taken out and not yet looked at: one in hand, the rest on a list, which
        assert!(
        assert!(
        assert!(self.moved.get(at) != Some(&v));
        assert!(to.as_var().is_none_or(|w| w < v && self.rep(to) == to));
        atom: &mut impl FnMut(&CofF) -> T,
        atom: &mut impl FnMut(&CofF) -> T,
        c
        c.nvars = crate::store::table::next_id(c.nvars as usize + 1);
        cl.eqs.iter().all(|&(i, j)| self.rep(i) == self.rep(j))
        Clause {
        clauses.into()
        Cof {
        CofF::Eq(i, j)
        done.pop().expect("the formula's result")
        enter(self);
        enter: &mut impl FnMut(&CofF),
        enter: &mut impl FnMut(&CofF),
        enum Next<'a> {
        enum Next<'a> {
        f.is_connective() && Rc::strong_count(f) == if Rc::ptr_eq(f, other) { 2 } else { 1 }
        for &(i, j) in cl.eqs.iter() {
        for atom in other.eqs.iter() {
        for atom in other.eqs.iter() {
        for r in self.reps.iter_mut() {
        for v in other.vars.iter() {
        for v in other.vars.iter() {
        Holds::Under(theta)
        I(crate::store::table::next_id(l as usize + 2))
        if !self.eqs.contains(&atom) {
        if !self.vars.contains(&v) {
        if and { CofF::and(a, b) } else { CofF::or(a, b) }
        if has.is_empty() {
        if i == j {
        if i == j {
        if i.is_endpoint() && j.is_endpoint() {
        if let [v] = vars {
        if let CofF::And(a, b) | CofF::Or(a, b) = self
        if levels == 0 {
        if self.0 >= 2 { Some(self.0 - 2) } else { None }
        if self.entails_clause(cl) {
        if self.moved.is_empty() {
        ILvl(self.dom)
        impl Out {
        join(matches!(self, CofF::And(..)), a, b)
        join: &mut impl FnMut(bool, T, T) -> T,
        join: &mut impl FnMut(bool, T, T) -> T,
        let (clauses, _) = self.fold(
        let (CofF::And(a, b) | CofF::Or(a, b)) = self else {
        let (i, j) = (self.rep(i), self.rep(j));
        let a = a.fold_levels(levels - 1, enter, atom, join);
        let at = self.moved.partition_point(|&w| w < v);
        let atom = if i <= j { (i, j) } else { (j, i) };
        let b = b.fold_levels(levels - 1, enter, atom, join);
        let from = I::var(v);
        let hole = {
        let mut c = self.clone();
        let mut c = self.clone();
        let mut done: Vec<T> = Vec::new();
        let mut out = Out::default();
        let mut pair = (self, other);
        let mut pending: Vec<(bool, &CofF)> = Vec::new();
        let mut phi = phi;
        let mut theta = self.clone();
        let mut work = vec![Next::Formula(self)];
        let mut work = vec![Next::Formula(self)];
        let mut work: Vec<(&CofF, &CofF)> = Vec::new();
        let no_set = |clauses: VecDeque<Clause>| (clauses, VarSet::default());
        let Some(l) = i.as_var() else { return i };
        let work = std::cell::RefCell::new(work);
        levels: u32,
        loop {
        loop {
        match (a, b) {
        match (a, b) {
        match (i.as_var(), j.as_var()) {
        match phi {
        match self.as_var() {
        match self.moved.binary_search(&l) {
        matches!(self, CofF::And(..) | CofF::Or(..))
        mut atom: impl FnMut(&CofF) -> T,
        mut enter: impl FnMut(&CofF),
        mut join: impl FnMut(bool, T, T) -> T,
        None
        Ok(())
        out.take(a, &hole);
        out.take(b, &hole);
        self
        self.0 < 2
        self.assert_in_scope(v);
        self.dnf_counting(&mut |_| {})
        self.entails_levels(phi, SHALLOW)
        self.fold_levels(SHALLOW, &mut enter, &mut atom, &mut join)
        self.moved.insert(at, v);
        self.reps.insert(at, to);
        self.true_vars.binary_search(&v).is_ok()
        Some(self)
        struct Out {
        theta.assume_vars(&cl.vars);
        use std::collections::VecDeque;
        vars.iter().for_each(|v| self.assert_in_scope(*v));
        while let Some(f) = out.in_hand.take().or_else(|| out.later.pop()) {
        while let Some(next) = work.pop() {
        while let Some(next) = work.pop() {
        {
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
        } else if !vars.is_empty() {
        };
        };
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)] // (kept out of its callers' frames, which recurse: `stack.rs`)
    #[inline]
    #[inline]
    ) -> T {
    ) -> T {
    ) -> T {
    /// ([`SHALLOW`]). The calls come in the order a plain recursion would make them: `enter` on a
    /// (`docs/kernel/sealed.md`): a variable that no binder binds, in scope everywhere, which
    /// (A symbol is in scope everywhere.)
    /// [`Clause::conj`] without the copy. `has` is empty or is the set of `self`'s variables, and is that
    /// [`Cof::entails`] with its work on the heap.
    /// [`Cof::entails`]: a recursion for the first `levels` levels, the loop for what is below them.
    /// [`CofF::and`] or [`CofF::or`]: the `join` of a [`CofF::fold`] that rebuilds a formula.
    /// [`CofF::dnf`], reporting its work to `work` BEFORE doing it: one unit per node visited and,
    /// [`CofF::fold`] with its work on the heap. Out of line, so that its lists are in no caller's
    /// [`CofF::fold`]: a recursion for the first `levels` levels, the loop for what is below them.
    /// `cubical.md`). Linear in `φ`; never builds the normal form.
    /// `join` for a connective's (`true`: a conjunction) from its operands'.
    /// `other` is looked for among `self`'s alone, since `other` holds none twice, and it is pushed as it
    /// `Some(l)` if this is the variable of level `l`.
    /// `α`, by de Bruijn level among the cofibration binders in scope.
    /// `Υ d`, the proposition symbol that the entry `d` of the table declares
    /// Add an equation; `None` if it is `0 = 1` syntactically. Reflexive equations are dropped.
    /// as "some disjunct is entailed" (Kado's test; equivalent to "some clause of the normal form
    /// As the derived form prints it on one line, `And(Eq(I(2), I(0)), Top)`, also under `{:#?}`.
    /// Assume `i = j` in place: `Some(true)` if it already held (nothing changed), `Some(false)`
    /// Assume the cofibration variables `vars` in place.
    /// at a conjunction, the size of the product of its operands' clause lists before that
    /// Both clauses' atoms: `self`'s, then those of `other` that `self` lacks, in order. An atom of
    /// build a conjunction of n atoms by it takes on the order of n² however it is nested.
    /// built (pruned contradictions included), not for a syntactic bound.
    /// Cofibration variables in scope.
    /// compiler would write recurses once per level of nesting.
    /// Computes a result for this formula bottom-up, in stack that does not grow with its nesting
    /// Decide `θ ⊢ φ` by cases on `φ`, testing atoms against the branch and a disjunction
    /// Disjunctive normal form: a list of conjunctive clauses whose disjunction is equivalent to
    /// duplicate (the invariant `with_eq` maintains).
    /// Entailed by the branch.
    /// equation is inconsistent with the branch extended by the atoms before it, else the
    /// exponential normal form where it starts to be one, and pays only for the clauses really
    /// extended branch (built by one copy, strengthened in place atom by atom).
    /// formula that shares operands is compared with itself as the tree it unfolds to.)
    /// frame.
    /// go a level deeper. It would if nothing but that node owns `f`, which `φ ∧ φ` can hold twice.
    /// Go under a cofibration-variable binder; returns the branch and the new variable.
    /// if it is inconsistent with the branch (nothing changed), `None` if the branch was
    /// Inconsistent with the branch.
    /// Interval variables in scope.
    /// is entailed", and complete by the disjunction property of consistent conjunctions,
    /// Neither: the branch extended by it is this consistent, strictly stronger branch.
    /// no caller's frame.
    /// node before anything below it, `atom` for the result of a node that is not a connective,
    /// node freed as a result, leaving atoms in their places. Out of line, so that its locals are in
    /// nothing is ever substituted for. It is true where a hypothesis says so and nowhere else.
    /// of [`Cof::clause`], decided without building any extended branch.
    /// product is formed — so a caller that charges the units to a step budget stops an
    /// Redirect the class of representative variable `v` to `to` (an endpoint or a smaller
    /// representative variable), keeping the least-representative invariant.
    /// representative, and that loop touches no variable.)
    /// set afterward: with it a chain of n variables that grows on the right is built in linear time.
    /// stands, since it is stored as [`Clause::with_eq`] stores one ([`Clause::eqs`]'s invariant). So to
    /// strengthened.
    /// Takes the connectives out of the operands `a` and `b` of a node being dropped, and out of every
    /// Test or assume a conjunctive clause: `Yes` if every atom already holds, `No` if some
    /// The cofibration variables assumed true, none twice.
    /// The connectives this formula is the last owner of are taken apart by a loop. The drop the
    /// The equations, each oriented with the smaller dimension first, no reflexive atom, no
    /// the formula. Purely syntactic (no theory); trivially true atoms are dropped and clauses
    /// The interval variable of de Bruijn level `l`.
    /// The representative of `i`'s class (cctt `appNCof`).
    /// The same formula, node for node. (One node is the same as itself: without that test a
    /// The true theory over `dom` interval variables and no cofibration variables.
    /// The variables that are not their own representative, in increasing order.
    /// Their representatives, in the same order. (Two vectors: assuming an equation goes over every
    /// This clause with the cofibration variable `v` conjoined.
    /// Those assumed true, sorted.
    /// Whether dropping a node whose operands are `f` and `other` would free `f`, a connective, and so
    /// Whether this branch already entails every atom of a conjunctive clause — the `Yes` case
    /// with a trivially false atom are dropped.
    And(Rc<CofF>, Rc<CofF>),
    Bot,
    Bound(u32),
    dom: u32,
    Eq(I, I),
    eqs: InlineBuf<(I, I), INLINE_EQS>,
    fn assert_in_scope(&self, v: CofVar) {
    fn assume_eq(&mut self, i: I, j: I) -> Option<bool> {
    fn assume_vars(&mut self, vars: &[CofVar]) {
    fn conj_in_place(&mut self, other: &Clause, has: &mut VarSet) {
    fn default() -> Clause {
    fn drop(&mut self) {
    fn entails_by_loop(&self, phi: &CofF) -> bool {
    fn entails_levels(&self, phi: &CofF, levels: u32) -> bool {
    fn eq(&self, other: &CofF) -> bool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fold_by_loop<T>(
    fn fold_levels<T>(
    fn frees(f: &Rc<CofF>, other: &Rc<CofF>) -> bool {
    fn is_connective(&self) -> bool {
    fn solve(&mut self, v: u32, to: I) {
    fn take_apart(a: &mut Rc<CofF>, b: &mut Rc<CofF>) {
    moved: Vec<u32>,
    No,
    nvars: u32,
    Or(Rc<CofF>, Rc<CofF>),
    pub const ONE: I = I(1);
    pub const ZERO: I = I(0);
    pub fn and(a: CofF, b: CofF) -> CofF {
    pub fn as_var(self) -> Option<u32> {
    pub fn bind_cof_var(&self) -> (Cof, CofVar) {
    pub fn clause(&self, cl: &Clause) -> Holds {
    pub fn connect(and: bool, a: CofF, b: CofF) -> CofF {
    pub fn dnf(&self) -> Vec<Clause> {
    pub fn dom(&self) -> ILvl {
    pub fn entails(&self, phi: &CofF) -> bool {
    pub fn eq(i: I, j: I) -> CofF {
    pub fn eqs(&self) -> &[(I, I)] {
    pub fn fold<T>(
    pub fn is_endpoint(self) -> bool {
    pub fn or(a: CofF, b: CofF) -> CofF {
    pub fn rep(&self, i: I) -> I {
    pub fn top(dom: ILvl) -> Cof {
    pub fn var(l: u32) -> I {
    pub fn var_holds(&self, v: CofVar) -> bool {
    pub fn vars(&self) -> &[CofVar] {
    pub fn with_eq(mut self, i: I, j: I) -> Option<Clause> {
    pub fn with_var(mut self, v: CofVar) -> Clause {
    pub(crate) fn conj(&self, other: &Clause) -> Clause {
    pub(crate) fn dnf_counting(&self, work: &mut dyn FnMut(u64)) -> Vec<Clause> {
    pub(crate) fn entails_clause(&self, cl: &Clause) -> bool {
    reps: Vec<I>,
    Symbol(DefId),
    Top,
    true_vars: Vec<CofVar>,
    Under(Cof),
    Var(CofVar),
    vars: InlineBuf<CofVar, INLINE_VARS>,
    Yes,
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
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug, Default)]
#[must_use]
#[must_use]
// Modified by Anthropic, 2026-12-15
//! "Entailment and the shape of the context").
//! conjunction of assumptions ([`Cof`]), which entails a formula if it entails one of its clauses (`docs/kernel/cubical.md`,
//! Dimensions ([`I`]), cofibrations as formulas ([`CofF`]) and as clauses of their normal form ([`Clause`]), and a consistent
///
///
///
///
/// (`cubical.md`: `r = s | φ ∧ ψ | φ ∨ ψ | ⊥ | ⊤ | α | Υ c`).
/// (`moved`). Going under a binder then costs what has been ASSUMED and not what is in scope
/// (a table with an entry per variable, copied at every binder, made a type with
/// `Υ a ∧ Υ b`, holds a vector.
/// A cofibration formula over the interval variables and cofibration variables in scope
/// A cofibration variable.
/// A conjunction of atoms: equations and cofibration variables. The unit of splitting: a
/// A dimension term. `I(0)` is the endpoint 0, `I(1)` the endpoint 1, `I(n+2)` the interval
/// A formula is nested as deeply as its source wrote it, and flat source (text with no nesting of
/// Cofibration variables and interval variables live in separate level spaces, and a cofibration
/// Cofibration variables likewise: one fits in those 24 bytes. A clause with two, such as the face
/// copying the usual clause (one equation, no variable) allocates nothing; a longer clause holds a
/// either way (`InlineBuf`).
/// endpoint) and of cofibration variables assumed true. `dom()` is the number of interval
/// Equations a [`Clause`] holds in itself: one is all that fits in the 24 bytes a vector takes.
/// every interval variable in scope to the least representative of its class — a variable or an
/// formulas are a few levels deep, and a recursion reads them without allocating a work list. This
/// How many levels of a formula a pass reads by plain recursion before it turns to its loop. Real
/// hypothesis `φ` is assumed clause by clause.
/// its own: `stack.rs`) writes a chain `φ₁ ∧ φ₂ ∧ …` of any length. So nothing here recurses on
/// many frames are a few kilobytes, far inside the margin the stack probes keep (`stack.rs`).
/// n interval binders cost n² in time and memory that no limit saw). The form is canonical,
/// Nearly every variable is its own representative, so only the others are written down
/// of its own, and so have dropping, comparing and printing a formula.
/// so the derived equality is that of the theory.
/// that nesting past a fixed number of levels: every pass goes through [`CofF::fold`] or has a loop
/// The ambient branch `θ`: one **consistent** conjunction of equations (as a union-find mapping
/// The atoms are stored in the clause itself, up to one equation and one variable, so making or
/// The number of interval variables in scope (the size of `Ψ`).
/// The result of testing an equation or a clause against the branch.
/// variable is independent of every interval variable.
/// variable of level `n`.
/// variables in scope; fresh variables are taken there.
/// vector. Equality and `Debug` are those of the two slices, because the same atoms can be stored
const INLINE_EQS: usize = 1;
const INLINE_VARS: usize = 1;
impl Clause {
impl Cof {
impl CofF {
impl CofF {
impl Default for Clause {
impl Drop for CofF {
impl Eq for CofF {}
impl I {
impl PartialEq for CofF {
impl std::fmt::Debug for CofF {
impl std::fmt::Display for I {
pub enum CofF {
pub enum CofVar {
pub enum Holds {
pub struct Clause {
pub struct Cof {
pub struct I(u32);
pub struct ILvl(pub u32);
pub(crate) const SHALLOW: u32 = 32;
type VarSet = HashSet<CofVar, FixedState>;
use crate::inline_buf::InlineBuf;
use crate::store::FixedState;
use crate::syntax::DefId;
use std::collections::HashSet;
use std::rc::Rc;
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
