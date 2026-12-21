// Modified by Anthropic, 2026-12-15

//! Dimensions ([`I`]), cofibrations as formulas ([`CofF`]) and as clauses of their normal form ([`Clause`]), and a consistent
//! conjunction of assumptions ([`Cof`]), which entails a formula if it entails one of its clauses (`docs/kernel/cubical.md`,
//! "Entailment and the shape of the context").

use crate::inline_buf::InlineBuf;
use crate::store::FixedState;
use crate::syntax::DefId;
use std::collections::HashSet;
use std::rc::Rc;

/// A dimension term. `I(0)` is the endpoint 0, `I(1)` the endpoint 1, `I(n+2)` the interval
/// variable of level `n`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct I(u32);

impl I {
    pub const ZERO: I = I(0);
    pub const ONE: I = I(1);

    /// The interval variable of de Bruijn level `l`.
    pub fn var(l: u32) -> I {
        I(crate::store::table::next_id(l as usize + 2))
    }

    /// `Some(l)` if this is the variable of level `l`.
    pub fn as_var(self) -> Option<u32> {
        if self.0 >= 2 { Some(self.0 - 2) } else { None }
    }

    pub fn is_endpoint(self) -> bool {
        self.0 < 2
    }
}

impl std::fmt::Display for I {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.as_var() {
            None => write!(f, "{}", self.0),
            Some(l) => write!(f, "i{l}"),
        }
    }
}

/// The number of interval variables in scope (the size of `Ψ`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ILvl(pub u32);

/// A cofibration variable.
///
/// Cofibration variables and interval variables live in separate level spaces, and a cofibration
/// variable is independent of every interval variable.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CofVar {
    /// `α`, by de Bruijn level among the cofibration binders in scope.
    Bound(u32),
    /// `Υ d`, the proposition symbol that the entry `d` of the table declares
    /// (`docs/kernel/sealed.md`): a variable that no binder binds, in scope everywhere, which
    /// nothing is ever substituted for. It is true where a hypothesis says so and nowhere else.
    Symbol(DefId),
}

/// A cofibration formula over the interval variables and cofibration variables in scope
/// (`cubical.md`: `r = s | φ ∧ ψ | φ ∨ ψ | ⊥ | ⊤ | α | Υ c`).
///
/// A formula is nested as deeply as its source wrote it, and flat source (text with no nesting of
/// its own: `stack.rs`) writes a chain `φ₁ ∧ φ₂ ∧ …` of any length. So nothing here recurses on
/// that nesting past a fixed number of levels: every pass goes through [`CofF::fold`] or has a loop
/// of its own, and so have dropping, comparing and printing a formula.
#[derive(Clone)]
pub enum CofF {
    Top,
    Bot,
    Eq(I, I),
    Var(CofVar),
    And(Rc<CofF>, Rc<CofF>),
    Or(Rc<CofF>, Rc<CofF>),
}

/// How many levels of a formula a pass reads by plain recursion before it turns to its loop. Real
/// formulas are a few levels deep, and a recursion reads them without allocating a work list. This
/// many frames are a few kilobytes, far inside the margin the stack probes keep (`stack.rs`).
pub(crate) const SHALLOW: u32 = 32;

impl Drop for CofF {
    /// The connectives this formula is the last owner of are taken apart by a loop. The drop the
    /// compiler would write recurses once per level of nesting.
    fn drop(&mut self) {
        if let CofF::And(a, b) | CofF::Or(a, b) = self
            && (CofF::frees(a, b) || CofF::frees(b, a))
        {
            CofF::take_apart(a, b);
        }
    }
}

impl CofF {
    fn is_connective(&self) -> bool {
        matches!(self, CofF::And(..) | CofF::Or(..))
    }

    /// Whether dropping a node whose operands are `f` and `other` would free `f`, a connective, and so
    /// go a level deeper. It would if nothing but that node owns `f`, which `φ ∧ φ` can hold twice.
    fn frees(f: &Rc<CofF>, other: &Rc<CofF>) -> bool {
        f.is_connective() && Rc::strong_count(f) == if Rc::ptr_eq(f, other) { 2 } else { 1 }
    }

    /// Takes the connectives out of the operands `a` and `b` of a node being dropped, and out of every
    /// node freed as a result, leaving atoms in their places. Out of line, so that its locals are in
    /// no caller's frame.
    #[inline(never)]
    fn take_apart(a: &mut Rc<CofF>, b: &mut Rc<CofF>) {
        // A placeholder left wherever a connective is taken out: an atom found near the top, of
        // which each use only raises the reference count, or failing that a new one.
        let hole = {
            let (mut x, mut y) = (&*a, &*b);
            let mut levels = 0;
            loop {
                match (&**x, &**y) {
                    (atom, _) if !atom.is_connective() => break x.clone(),
                    (_, atom) if !atom.is_connective() => break y.clone(),
                    (CofF::And(p, q) | CofF::Or(p, q), _) if levels < 4 => (x, y) = (p, q),
                    _ => break Rc::new(CofF::Top),
                }
                levels += 1;
            }
        };
        /// The connectives taken out and not yet looked at: one in hand, the rest on a list, which
        /// is not allocated until some node gives up two. No node of a chain does.
        #[derive(Default)]
        struct Out {
            in_hand: Option<Rc<CofF>>,
            later: Vec<Rc<CofF>>,
        }
        impl Out {
            /// Takes the operand `f` out of its node if it is a connective, WHATEVER its count. One
            /// left in place because it has another owner now would be freed by its node's drop,
            /// a level deeper, if that owner is freed here first. An atom stays: freeing it goes no
            /// deeper.
            fn take(&mut self, f: &mut Rc<CofF>, hole: &Rc<CofF>) {
                if f.is_connective()
                    && let Some(earlier) = self.in_hand.replace(std::mem::replace(f, hole.clone()))
                {
                    self.later.push(earlier);
                }
            }
        }
        let mut out = Out::default();
        out.take(a, &hole);
        out.take(b, &hole);
        while let Some(f) = out.in_hand.take().or_else(|| out.later.pop()) {
            // (One with another owner only has its count lowered. If its other owners all come up
            // here too, the last of them to come up frees it.)
            if let Some(mut f) = Rc::into_inner(f)
                && let CofF::And(a, b) | CofF::Or(a, b) = &mut f
            {
                out.take(a, &hole);
                out.take(b, &hole);
            }
            // (`f` is dropped here holding atoms only)
        }
    }
}

impl PartialEq for CofF {
    /// The same formula, node for node. (One node is the same as itself: without that test a
    /// formula that shares operands is compared with itself as the tree it unfolds to.)
    fn eq(&self, other: &CofF) -> bool {
        // the pairs still to compare after the one in hand, the leftmost last
        let mut work: Vec<(&CofF, &CofF)> = Vec::new();
        let mut pair = (self, other);
        loop {
            match pair {
                (f, g) if std::ptr::eq(f, g) => {}
                (CofF::Top, CofF::Top) | (CofF::Bot, CofF::Bot) => {}
                (CofF::Eq(i, j), CofF::Eq(k, l)) if i == k && j == l => {}
                (CofF::Var(v), CofF::Var(w)) if v == w => {}
                (CofF::And(a, b), CofF::And(c, d)) | (CofF::Or(a, b), CofF::Or(c, d)) => {
                    work.push((b, d));
                    pair = (a, c);
                    continue;
                }
                _ => return false,
            }
            match work.pop() {
                Some(next) => pair = next,
                None => return true,
            }
        }
    }
}

impl Eq for CofF {}

impl std::fmt::Debug for CofF {
    /// As the derived form prints it on one line, `And(Eq(I(2), I(0)), Top)`, also under `{:#?}`.
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        enum Next<'a> {
            Formula(&'a CofF),
            Text(&'static str),
        }
        let mut work = vec![Next::Formula(self)];
        while let Some(next) = work.pop() {
            match next {
                Next::Text(s) => out.write_str(s)?,
                Next::Formula(CofF::Top) => out.write_str("Top")?,
                Next::Formula(CofF::Bot) => out.write_str("Bot")?,
                Next::Formula(CofF::Eq(i, j)) => write!(out, "Eq({i:?}, {j:?})")?,
                Next::Formula(CofF::Var(v)) => write!(out, "Var({v:?})")?,
                Next::Formula(f @ (CofF::And(a, b) | CofF::Or(a, b))) => {
                    out.write_str(if matches!(f, CofF::And(..)) {
                        "And("
                    } else {
                        "Or("
                    })?;
                    work.extend([
                        Next::Text(")"),
                        Next::Formula(b),
                        Next::Text(", "),
                        Next::Formula(a),
                    ]);
                }
            }
        }
        Ok(())
    }
}

impl CofF {
    pub fn eq(i: I, j: I) -> CofF {
        CofF::Eq(i, j)
    }
    pub fn and(a: CofF, b: CofF) -> CofF {
        match (a, b) {
            (CofF::Top, b) => b,
            (a, CofF::Top) => a,
            (CofF::Bot, _) | (_, CofF::Bot) => CofF::Bot,
            (a, b) => CofF::And(Rc::new(a), Rc::new(b)),
        }
    }
    pub fn or(a: CofF, b: CofF) -> CofF {
        match (a, b) {
            (CofF::Bot, b) => b,
            (a, CofF::Bot) => a,
            (CofF::Top, _) | (_, CofF::Top) => CofF::Top,
            (a, b) => CofF::Or(Rc::new(a), Rc::new(b)),
        }
    }
    /// Computes a result for this formula bottom-up, in stack that does not grow with its nesting
    /// ([`SHALLOW`]). The calls come in the order a plain recursion would make them: `enter` on a
    /// node before anything below it, `atom` for the result of a node that is not a connective,
    /// `join` for a connective's (`true`: a conjunction) from its operands'.
    pub fn fold<T>(
        &self,
        mut enter: impl FnMut(&CofF),
        mut atom: impl FnMut(&CofF) -> T,
        mut join: impl FnMut(bool, T, T) -> T,
    ) -> T {
        self.fold_levels(SHALLOW, &mut enter, &mut atom, &mut join)
    }

    /// [`CofF::fold`]: a recursion for the first `levels` levels, the loop for what is below them.
    fn fold_levels<T>(
        &self,
        levels: u32,
        enter: &mut impl FnMut(&CofF),
        atom: &mut impl FnMut(&CofF) -> T,
        join: &mut impl FnMut(bool, T, T) -> T,
    ) -> T {
        let (CofF::And(a, b) | CofF::Or(a, b)) = self else {
            enter(self);
            return atom(self);
        };
        if levels == 0 {
            return self.fold_by_loop(enter, atom, join);
        }
        enter(self);
        let a = a.fold_levels(levels - 1, enter, atom, join);
        let b = b.fold_levels(levels - 1, enter, atom, join);
        join(matches!(self, CofF::And(..)), a, b)
    }

    /// [`CofF::fold`] with its work on the heap. Out of line, so that its lists are in no caller's
    /// frame.
    #[inline(never)]
    fn fold_by_loop<T>(
        &self,
        enter: &mut impl FnMut(&CofF),
        atom: &mut impl FnMut(&CofF) -> T,
        join: &mut impl FnMut(bool, T, T) -> T,
    ) -> T {
        // a formula to compute, or a connective whose operands' results are the top two of `done`
        enum Next<'a> {
            Formula(&'a CofF),
            Join(bool),
        }
        let mut work = vec![Next::Formula(self)];
        let mut done: Vec<T> = Vec::new();
        while let Some(next) = work.pop() {
            match next {
                Next::Formula(f) => {
                    enter(f);
                    match f {
                        CofF::And(a, b) | CofF::Or(a, b) => work.extend([
                            Next::Join(matches!(f, CofF::And(..))),
                            Next::Formula(b),
                            Next::Formula(a),
                        ]),
                        _ => done.push(atom(f)),
                    }
                }
                Next::Join(and) => {
                    let b = done.pop().expect("the right operand's result");
                    let a = done.pop().expect("the left operand's result");
                    done.push(join(and, a, b));
                }
            }
        }
        done.pop().expect("the formula's result")
    }

    /// [`CofF::and`] or [`CofF::or`]: the `join` of a [`CofF::fold`] that rebuilds a formula.
    pub fn connect(and: bool, a: CofF, b: CofF) -> CofF {
        if and { CofF::and(a, b) } else { CofF::or(a, b) }
    }

    /// Disjunctive normal form: a list of conjunctive clauses whose disjunction is equivalent to
    /// the formula. Purely syntactic (no theory); trivially true atoms are dropped and clauses
    /// with a trivially false atom are dropped.
    pub fn dnf(&self) -> Vec<Clause> {
        self.dnf_counting(&mut |_| {})
    }

    /// [`CofF::dnf`], reporting its work to `work` BEFORE doing it: one unit per node visited and,
    /// at a conjunction, the size of the product of its operands' clause lists before that
    /// product is formed — so a caller that charges the units to a step budget stops an
    /// exponential normal form where it starts to be one, and pays only for the clauses really
    /// built (pruned contradictions included), not for a syntactic bound.
    #[inline(never)] // (kept out of its callers' frames, which recurse: `stack.rs`)
    pub(crate) fn dnf_counting(&self, work: &mut dyn FnMut(u64)) -> Vec<Clause> {
        use std::collections::VecDeque;
        // Both closures call `work`, so they share it through a `RefCell`.
        let work = std::cell::RefCell::new(work);
        // (the set is `conj_in_place`'s `has`: empty unless that built the one clause)
        let no_set = |clauses: VecDeque<Clause>| (clauses, VarSet::default());
        let (clauses, _) = self.fold(
            |_| (*work.borrow_mut())(1),
            |f| match f {
                CofF::Top => no_set([Clause::default()].into()),
                CofF::Bot => no_set(VecDeque::new()),
                CofF::Eq(i, j) => no_set(Clause::default().with_eq(*i, *j).into_iter().collect()),
                CofF::Var(v) => no_set([Clause::default().with_var(*v)].into()),
                CofF::And(..) | CofF::Or(..) => unreachable!("not an atom"),
            },
            |and, (mut ca, mut has), (mut cb, _)| {
                if !and {
                    // `ca` then `cb`, moving the shorter list: a chain of n disjuncts then costs n
