// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lowering: a text that a task runs often becomes code for run.rs, a block when it is first reached.
//!
//! - Code computes the head form that eval.rs gives for the same text and values. It is the task's own, and is made for
//!   one list of levels and one set of symbols, so closed values stand in it as constants.
//! - A block runs in a frame of slots. It writes each slot once, and never one below the depth at which it began.
//! - A variable is made when a path first needs it. What is known of it (`Bind`) holds on that path alone.
//! - There is no join: what follows a case is lowered again in each branch, within `COPIES`, `FUEL` and `ENOUGH`. Past
//!   these a text becomes a thunk or an application, which has an entry of its own or is left to eval.rs.
//! - A body is opened and a constant is forced only where the code is sure to do so next.

mod lazy;

use crate::globals::{ConId, Data, DataId, DefId};
use crate::limit::Grown;
use crate::limit::{Limit, limit};
use crate::machine::{Exact, Machine};
use crate::native::{COMPARE, DIV as DIV_, LOG2, MOD as MOD_};
use crate::reads::Read;
use crate::shape::{APPLIES, is_closure};
use crate::term::{DIM, Labels, Name, Node, SYM as READS, Tm};
use crate::value::*;

macro_rules! instructions { ($($(#[$doc:meta])* $i:ident),*) => {
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)] enum I { _Zero, $($i),* }
    $($(#[$doc])* pub const $i: u64 = I::$i as u64;)*
} }
// The first word: the instruction, `LAST` at bit 8, a slot `to` from bit 16, an operand or a count from bit 32. A target is
// one word.
instructions!(
    /// slot 0: so many words lie past the room of a record, a function and its arguments
    APPLY,
    /// the same of cases, a constructor's value and further arguments
    CHOOSE,
    /// x: the result
    GIVE,
    /// to, x: its head form. With `LAST` in `to` it is the result
    FORCE,
    /// to, n; entry, and where the call is counted; the frame: the same of a definition
    CALL,
    /// to, n; the same; target if the scrutinee is no constructor, or all ones: then as `ENTER`; the frame (cases,
    /// scrutinee, arguments)
    RECUR,
    /// to, n; two spare words; the frame (function, arguments)
    ENTER,
    /// to, x; first constructor and their number; targets, one more for what is none. The value (of `suc` its field) goes to `to`
    CASE,
    /// x; target unless x is a literal
    NUMERAL,
    /// x; target unless x is seen to end
    ENDS,
    /// x; the same, and unless its constructor recurs; target, for which it gives way from then on; text of the cases, how many arguments, and how often
    /// it has waited for a body to be read; levels and symbols
    RECURS,
    /// x; cases and how many arguments; targets: by the argument that is forced first as their values tell, then for none
    HELD,
    /// target
    JUMP,
    /// as `NATIVE`, then three targets
    ORDER,
    /// to, n; header; tag and flags; parts
    MAKE,
    /// to, x; constructor
    SUC,
    /// to, n; definition; levels and symbols; arguments: the call, folded
    FOLD,
    /// to, x; label; labels and place as last seen
    PROJ,
    /// the same of what may wait
    PICK,
    /// to, field; cases and sort
    HYP,
    /// to, n; sort and the scrutinee of the recursion that takes it; cases, field, arguments: force.rs `try_unroll`
    UNROLL,
    /// to, constructor's value; cases and field number
    HYP_OF,
    /// to, n; text and how; levels and symbols; values of its variables: by eval.rs
    TREE,
    /// plus the operation. to, x; y, how, and how many words on it goes on; target unless both are literals; reference
    NATIVE
);

/// How `NATIVE` goes: of a long numeral the quotient is the call, folded; or, with two words in all, it answers only at
/// numerals of one word, and else goes on at the `FOLD` that follows.
pub const QUOTIENT: u64 = 1;
pub const SOON: u64 = 2;

/// Above two bits: the place of a constant (0), a slot (1), or a slot under the number of a part of its object (3).
pub type X = u32;
pub const LAST: u64 = 1 << 23;
/// The code that every task begins with: nothing, then four words on slot 0.
pub const FIXED: [u64; 5] = [0, FORCE | 1 << 8 | 1 << 32, GIVE | 1 << 32, APPLY, CHOOSE];
/// How `TREE` goes: `eval`, `later`, or a thunk if the operand of the number above these is a closure.
pub const EVAL: u64 = 0;
pub const LATER: u64 = 1;
pub const MOST_SLOTS: u32 = 4096;
/// From so many on, texts become thunks.
const MANY_SLOTS: u32 = 320;
/// Of arguments and fields; of constructors; of captured values.
const MOST: usize = 256;
const MOST_CASES: usize = 1 << 10;
const MOST_PARTS: usize = (1 << 18) - 1;
/// Nodes and arguments that are lowered on a path from an entry; nothing is put in place in the last third. A unit
/// takes one slot at most, so that with arguments and hypotheses a frame stays within `MOST_SLOTS`.
const FUEL: u32 = 2000;
const PLAIN: u32 = FUEL / 3;
/// Words that all paths from an entry may take, and a sixteenth of what a task may take beside one for each unit of
/// work. From then on nothing is put in place or copied, so that a text is lowered once.
const ENOUGH: usize = 1 << 18;
/// How often what follows a case is copied on one path.
const COPIES: u32 = 6;
/// How often eval.rs runs a text before it gets an entry, in a warm task and before. What code calls gets one at once.
const FEW: u64 = if cfg!(antt_lower_at_once) { 0 } else { 2 };
const MANY: u64 = 16;

/// An entry is [how its calls were remembered (run.rs); aux, flag and kind of their keys; the argument that a closure
/// forces first, plus one, or first constructor and their number; targets]. The first two words stand before it once
/// more, for cases that are not called by a hypothesis.
#[derive(Clone, Copy, PartialEq)]
pub enum Entry {
    Thunk,
    Closure,
    Cases,
    Body,
}

/// A variable, by its place in `binds`. Number 0 is one that no text reads.
type B = u32;
/// Variables: a place in `lists`, and how many.
#[derive(Clone, Copy)]
struct Bs(u32, u32);
const NO: Bs = Bs(0, 0);

/// `depth` variables in `links`, then the free variables of `root`, which are neighbors from `first` on.
#[derive(Clone, Copy)]
struct Scope {
    link: u32,
    depth: u32,
    root: Tm,
    first: B,
    lv: Lenv,
}

/// What an operand holds.
#[derive(Clone, Copy, PartialEq)]
enum Is {
    /// any value
    Lazy,
    /// a numeral, or a folded division of two, which the remainder alone takes as it is
    Quotient,
    Head,
    Literal,
}

/// What is known of a variable.
#[derive(Clone, Copy)]
enum Bind {
    /// where it is, and where it was before it was forced: objects hold that word, as those made earlier do
    At(X, Is, X),
    Const(Val),
    /// not yet made
    Term(Tm, Scope),
    Con(ConId, Bs),
    Rec(Labels, Bs),
    /// the hypothesis of field k of `whole`
    Hyp {
        cases: Cases,
        whole: B,
        con: ConId,
        field: B,
        k: u32,
        /// where it is, once it is made; else 0
        made: X,
    },
}

/// The closure, its text, and its levels and symbols.
#[derive(Clone, Copy)]
struct Cases(B, Tm, Lenv);

/// What is done with a head form. In `konts` each has the number of the next; number 0 is `Done`.
#[derive(Clone, Copy)]
enum Kont {
    /// it is the frame's result
    Done,
    /// it is the value of this variable
    Set(B),
    Apply(Bs),
    Proj(Name),
    /// it is the scrutinee: text, indices, further arguments
    Case(Tm, Scope, Bs, Bs),
    /// it is the field of this hypothesis, which has these arguments
    Recur(B, Bs),
    /// it is the argument of this number, which the call forces first
    Before(Call, u32),
    /// it is the first of the operation's arguments, or the second, after this one
    First(DefId, Lenv, Bs),
    Second(DefId, Lenv, B),
}

#[derive(Clone, Copy)]
enum Call {
    Def(DefId, Lenv, Bs),
    /// scrutinee, arguments, and the application to make if it is no constructor
    Cases(Cases, B, Bs, (B, Bs)),
}

/// With what a block begins.
#[derive(Clone, Copy)]
enum Todo {
    /// text or definition, and how many arguments
    Entry(Entry, u32, Lenv, u32),
    Go(Tm, Scope, Bs),
    /// of these cases, with the key of the call
    Method(Tm, Scope, Bs),
    Bind(B, Bs),
    Enter(B, Bs),
    Fold(DefId, Lenv, Bs),
    Call(Call),
    Branch(B, Tm, Scope, Bs, Bs),
    Order(DefId),
    Def(DefId, Lenv, Bs),
    /// a method that recurs is about to run, and the scrutinee has been seen to end
    Ends(Call),
    Held(Call),
}

/// A place on a path.
#[derive(Clone, Copy)]
struct Block {
    todo: Todo,
    kont: u32,
    /// the last step in `sets`
    sets: u32,
    /// the entry, in `roots`
    root: u32,
    /// the first free slot
    depth: u32,
    copies: u32,
    fuel: u32,
}

pub struct Lowered {
    /// how often asked for, up to `MANY`; above that the place of the entry, or 0 for none
    entries: Exact<2>,
    /// what shape.rs found, plus one
    strict: Exact<2>,
    binds: Grown<Bind>,
    /// a variable, the link below, one farther below (as in a skew binary number), how many there are
    links: Grown<[u32; 4]>,
    lists: Grown<B>,
    konts: Grown<(Kont, u32)>,
    /// what was learned on a path: variable, new, old, the step before, how many before
    sets: Grown<(B, Bind, Bind, u32, u32)>,
    /// by entry: the step at which `binds` stands, and how many words its lowering has taken
    roots: Grown<(u32, usize)>,
    blocks: Grown<Block>,
    /// the words of these and of code that have been charged
    counted: usize,
}

impl Lowered {
    pub fn new() -> Lowered {
        let none = Bind::Const(Val::NONE);
        Lowered {
            entries: Exact::new(),
            strict: Exact::new(),
            binds: Grown(vec![none]),
            links: Grown(vec![[0; 4]]),
            lists: Grown(vec![]),
            konts: Grown(vec![(Kont::Done, 0)]),
            sets: Grown(vec![(0, none, none, 0, 0)]),
            roots: Grown(vec![]),
            blocks: Grown(vec![]),
            counted: 0,
        }
    }

    fn words(&self) -> usize {
        let small = 5 * self.binds.len() + 2 * self.links.len() + self.lists.len() / 2;
        small + 8 * self.konts.len() + 12 * self.sets.len() + 10 * self.blocks.len()
    }

    pub fn reset(&mut self) {
        if !(self.entries.is_empty() && self.strict.is_empty() && self.blocks.is_empty()) {
            *self = Lowered::new();
        }
    }
}

impl<'h> Machine<'h> {
    fn entry_key(what: Entry, id: u32, lv: Lenv, n: usize) -> [u64; 2] {
        [
            lv.word().0,
            u64::from(id) << 16 | (n.min(MOST + 1) as u64) << 2 | what as u64,
        ]
    }

    /// The entry, once it has been asked for a few times; else 0.
    #[inline(always)]
    pub(crate) fn hot(&mut self, what: Entry, id: u32, lv: Lenv, n: usize) -> usize {
        if !self.warm(32) {
            return 0;
        }
        let key = Self::entry_key(what, id, lv, n);
        match self.lowered.entries.get(key) {
            asked @ ..=MANY if asked < if self.warm(1) { FEW } else { MANY } => {
                self.lowered.entries.put(key, asked + 1);
                0
            }
            ..=MANY => self.entry(what, id, lv, n),
            known => (known - MANY - 1) as usize,
        }
    }

    /// 0: the text is left to eval.rs.
    #[cold]
    fn entry(&mut self, what: Entry, id: u32, lv: Lenv, n: usize) -> usize {
        let key = Self::entry_key(what, id, lv, n);
        if let Some(known) = self.lowered.entries.get(key).checked_sub(MANY + 1) {
            return known as usize;
        }
        let t = Tm(id);
        let fits = what == Entry::Body || self.free(t, false).nth(MOST_PARTS - 1).is_none();
        let (more, targets) = match what {
            Entry::Thunk => (
                0,
                usize::from(!self.terms.closed(t) && runs(self.terms.node(t))),
            ),
            Entry::Body => (0, 1),
            Entry::Closure => {
                let (lams, inner) = self.terms.lams(t);
                let forced = match lams as usize == n {
                    true => self.forced_by_body(inner, lv.held()),
                    false => 0,
                };
                let first = lams.saturating_sub(forced.trailing_zeros());
                (
                    u64::from(first * u32::from(forced != 0)),
                    usize::from(n >= lams as usize),
                )
            }
            Entry::Cases => {
                let data = self.data_decl(self.owner(t));
                let cons = data.cons.len();
                (
                    u64::from(data.first_con.0) | (cons as u64) << 32,
                    cons * usize::from(is_small(data)),
                )
            }
        };
        if !fits || targets == 0 || n > MOST {
            self.lowered.entries.put(key, MANY + 1);
            return 0;
        }
        let head = match what {
            Entry::Body => self.def_row(DefId(id)).sym() | Kind::Call as u64,
            _ => Kind::Memo as u64,
        };
        self.lowered.blocks.push(Block {
            todo: Todo::Entry(what, id, lv, n as u32),
            kont: 0,
            sets: 0,
            root: 0,
            depth: 0,
            copies: 0,
            fuel: FUEL,
        });
        let number = self.lowered.blocks.len() as u64 - 1;
        let head = u64::from(id) << 32 | head;
        let at = self.put_code(&[0, head, 0, head, more]) + 2;
        self.put_code(&vec![number; targets]);
        self.lowered.entries.put(key, MANY + 1 + at as u64);
        at
    }

    fn data_of(&self, cases: Tm) -> &'h Data {
        self.g.data(self.owner(cases))
    }

    pub(crate) fn owner(&self, cases: Tm) -> DataId {
        let (e, _) = self.terms.app(cases).expect("cases");
        let Node::Elim(d, ..) = self.terms.node(e) else {
            unreachable!()
        };
        d
    }

    /// Lowers part k of the block that the target at `at` names. The target is then the code's place, over whether
    /// the call is remembered.
    #[cold]
    #[inline(never)]
    pub(crate) fn lower(&mut self, at: usize, k: u32) {
        // (a lowering that was cut short has left what it took)
        self.count_lowered();
        let number = self.text.at(at).get() as u32 as usize;
        let block = self.lowered.blocks[number];
        let mut it = Lowering {
            m: self,
            out: Grown(vec![]),
            at: block,
            sure: true,
            remembered: true,
            plain: 0,
        };
        it.block(k, number);
        let (root, out, remembered) = (it.at.root as usize, it.out, it.remembered);
        let code = self.put_code(&out);
        (self.text.at(at)).set((code as u64) << 32 | u64::from(remembered));
        self.lowered.roots[root].1 += self.count_lowered();
    }

    /// Charges what lowering has taken since the last time; no trial pays for it.
    fn count_lowered(&mut self) -> usize {
        let held = self.lowered.words() + self.put_code(&[]);
        // (places in these lists have 32 bits)
        if held >> 30 != 0 {
            limit(Limit::Full)
        }
        let words = held - std::mem::replace(&mut self.lowered.counted, held);
        self.charge(words);
        self.meter.owe(words as u64 / 8);
        words
    }

    fn has_enough(&self) -> bool {
        self.lowered.counted as u64 > 16 * ENOUGH as u64 + self.meter.spent()
    }

    /// May a method use a hypothesis? Of a wide declaration it is not looked into.
    fn may_recur(&self, cases: Tm) -> bool {
        let (data, (_, shared)) = (self.data_of(cases), self.terms.app(cases).expect("cases"));
        let methods = &shared[data.params.len() + data.sorts.len()..];
        !is_small(data)
            || (data.info().cons.iter().zip(methods)).any(|(con, &method)| {
                let (lams, inner) = self.terms.lams(method);
                let (mut left, mask) = (Some(lams), self.terms.mask(inner));
                con.recs.iter().any(|rec| {
                    left = left.and_then(|n| n.checked_sub(1 + u32::from(rec.is_some())));
                    rec.is_some() && left.is_none_or(|n| mask >> n.min(63) & 1 == 1)
                })
            })
    }

    /// The text has no more than so many nodes that would be lowered in its place. A closed part that is no closure is a constant.
    /// What it finds outlasts the task, so it makes no row and notes no read.
    pub(crate) fn fits(&self, t: Tm, room: &mut u32) -> bool {
        self.meter.probe();
        let Some(less) = room.checked_sub(1) else {
            return false;
        };
        *room = less;
        match self.terms.node(t) {
            Node::Lam(_, x) | Node::The(_, x) | Node::Proj(x, _) => self.fits(x, room),
            _ if self.terms.closed(t) && !is_closure(self.terms, t) => true,
            Node::Let(_, x, body) => self.fits(x, room) && self.fits(body, room),
            Node::App(e, args) if let Node::Elim(d, .., n, _) = self.terms.node(e) => {
                let methods = args.len().saturating_sub(self.g.data(d).cons.len());
                args.len() < n as usize
                    || self.may_recur(t)
                    || args[methods..].iter().all(|&a| self.fits(a, room))
            }
            Node::App(f, args) => self.fits(f, room) && args.iter().all(|&a| self.fits(a, room)),
            Node::Con(_, xs) | Node::Rec(_, xs) => xs.iter().all(|&a| self.fits(a, room)),
            _ => true,
        }
    }

    /// Is anything applied in it? Of a long text it is not looked into.
    fn applies(&self, t: Tm) -> bool {
        self.meter.probe();
        self.terms.weight(t) > 24
            || self.terms.app(t).is_some()
            || self.terms.kids(t).any(|(kid, _)| self.applies(kid))
    }

    fn cases_key(t: Tm, lv: Lenv, further: usize) -> [u64; 2] {
        [
            u64::from(t.0) << 1,
            u64::from(lv.held().0) | (further as u64) << 32,
        ]
    }

    /// `forced_by_cases`, once a task, and again when a body has been read that might tell more; whether there is
    /// such a body. A method that recurs is about to run, and the scrutinee has been seen to end.
    pub(crate) fn strict_in_cases(&mut self, t: Tm, lv: Lenv, further: usize) -> (u32, bool) {
        let key = Self::cases_key(t, lv, further);
        let mut known = self.lowered.strict.get(key);
        let unread = ((known >> 32) as u32).checked_sub(1);
        if known == 0 || unread.is_some_and(|d| self.reads.has(Read::Body, d)) {
            let found = self.forced_by_cases(t, lv.held(), further, Val::NONE);
            let unread = self
                .shapes
                .unread
                .filter(|_| found == 0)
                .map_or(0, |d| d.0 + 1);
            known = u64::from(unread) << 32 | (u64::from(found) + 1);
            self.lowered.strict.put(key, known);
        }
        (known as u32 - 1, known >> 32 != 0)
    }

    /// The head form, if it is at hand.
    #[inline(always)]
    pub(crate) fn at_hand(&mut self, v: Val) -> Option<Val> {
        Some(self.furthest(v)).filter(|it| !it.waits())
    }

    /// The last on the way through cells that are filled. A long way is work.
    #[inline(always)]
    pub(crate) fn furthest(&mut self, mut v: Val) -> Val {
        let mut links = 0;
        while v.waits() && self.cell(v) != Val::NONE {
            (v, links) = (self.cell(v), links + 1);
        }
        if links >= 16 {
            self.meter.tick(links / 16);
        }
        v
    }
}

fn is_small(data: &Data) -> bool {
    data.cons.len() <= MOST_CASES && data.cons.iter().all(|c| c.fields.len() <= MOST)
}

fn runs(node: Node) -> bool {
    use Node::*;
    matches!(
        node,
        App(..) | Let(..) | The(..) | Proj(..) | Con(..) | Rec(..)
    )
}

fn at(x: X, is: Is) -> Bind {
    Bind::At(x, is, x)
}

fn slot(s: u32) -> X {
    s << 2 | 1
}

fn field(s: u32, k: u32) -> X {
    assert!(k as usize <= MOST_PARTS);
    (k * 4 * MOST_SLOTS) | (s << 2) | 3
}

struct Lowering<'a, 'h> {
    m: &'a mut Machine<'h>,
    out: Grown<u64>,
    at: Block,
    /// what is lowered next will run, since nothing in this block so far can be stuck
    sure: bool,
    /// the call that this block begins is looked for, and remembered
    remembered: bool,
    /// 0, or past the bounds the first variable of this block: older texts are not lowered again
    plain: B,
}

impl<'h> Lowering<'_, 'h> {
    /// Puts `binds` as they are on this path.
    fn stand(&mut self) {
        let it = &mut self.m.lowered;
        let root = &mut it.roots[self.at.root as usize].0;
        let (mut a, mut b, mut again) = (*root, self.at.sets, vec![]);
        while a != b {
            let (x, y) = (it.sets[a as usize], it.sets[b as usize]);
            if x.4 >= y.4 {
                it.binds[x.0 as usize] = x.2;
                a = x.3;
            } else {
                again.push((y.0, y.1));
                b = y.3;
            }
        }
        (again.into_iter().rev()).for_each(|(var, bind)| it.binds[var as usize] = bind);
        *root = self.at.sets;
    }

    fn get(&self, b: B) -> Bind {
        assert!(b != 0 && self.m.lowered.roots[self.at.root as usize].0 == self.at.sets);
        self.m.lowered.binds[b as usize]
    }

    fn set(&mut self, b: B, bind: Bind) {
        let old = self.get(b);
        let it = &mut self.m.lowered;
        it.binds[b as usize] = bind;
        let before = self.at.sets;
        it.sets
            .push((b, bind, old, before, it.sets[before as usize].4 + 1));
        self.at.sets = it.sets.len() as u32 - 1;
        it.roots[self.at.root as usize].0 = self.at.sets;
    }

    fn fresh(&mut self, bind: Bind) -> B {
        self.m.lowered.binds.push(bind);
        self.m.lowered.binds.len() as B - 1
    }

    fn bind(&mut self, scope: Scope, b: B) -> Scope {
        let links = &mut self.m.lowered.links;
        let [_, _, far, depth] = links[scope.link as usize];
        let [_, _, farther, between] = links[far as usize];
        let even = depth - between == between - links[farther as usize][3];
        let far = if even { farther } else { scope.link };
        links.push([b, scope.link, far, depth + 1]);
        Scope {
            link: self.m.lowered.links.len() as u32 - 1,
            depth: scope.depth + 1,
            ..scope
        }
    }

    fn var(&mut self, scope: Scope, x: u32) -> B {
        let Some(x) = x.checked_sub(scope.depth) else {
            let (links, depth) = (&self.m.lowered.links, scope.depth - x);
            let mut at = links[scope.link as usize];
            while at[3] > depth {
                let far = links[at[2] as usize];
                at = if far[3] >= depth {
                    far
                } else {
                    links[at[1] as usize]
                };
            }
            return at[0];
        };
        scope.first + self.m.place(scope.root, x)
    }

    /// The scope of a closure's text, whose k-th free variable is known so.
    fn captured(&mut self, root: Tm, lv: Lenv, known: impl Fn(u32) -> Bind) -> Scope {
        let first = self.m.lowered.binds.len() as B;
        let n = self.m.free(root, false).count() as u32;
        self.m.lowered.binds.extend((0..n).map(known));
        Scope {
            link: 0,
            depth: 0,
            root,
            first,
            lv,
        }
    }

    fn list(&mut self, all: impl IntoIterator<Item = B>) -> Bs {
        let at = self.m.lowered.lists.len();
        self.m.lowered.lists.extend(all);
        Bs(at as u32, (self.m.lowered.lists.len() - at) as u32)
    }

    fn listed(&self, Bs(at, n): Bs) -> Vec<B> {
        self.m.lowered.lists[at as usize..][..n as usize].to_vec()
    }

    fn of_term(&mut self, t: Tm, scope: Scope) -> B {
        match self.m.terms.var(t) {
            Some(x) => self.var(scope, x),
            None => self.fresh(Bind::Term(t, scope)),
        }
    }

    fn of_terms(&mut self, ts: &[Tm], scope: Scope) -> Vec<B> {
        self.at.fuel = self.at.fuel.saturating_sub(ts.len() as u32);
        ts.iter().map(|&t| self.of_term(t, scope)).collect()
    }

    fn constants(&mut self, values: Run) -> Vec<B> {
        self.at.fuel = self.at.fuel.saturating_sub(values.len() as u32);
        values.iter().map(|v| self.fresh(Bind::Const(v))).collect()
    }

    fn slots(&mut self, n: u32) -> Vec<B> {
        let from = self.take(n);
        (from..from + n)
            .map(|s| self.fresh(at(slot(s), Is::Lazy)))
            .collect()
    }

    fn take(&mut self, n: u32) -> u32 {
        self.at.depth += n;
        if self.at.depth >= MOST_SLOTS {
            limit(Limit::Rows)
        }
        self.at.depth - n
    }

    /// (No one reads a variable after the frame's result.)
    fn then(&mut self, k: Kont, kont: u32) -> u32 {
        if let (Kont::Apply(Bs(_, 0)), _) | (Kont::Set(_), 0) = (k, kont) {
            return kont;
        }
        self.m.lowered.konts.push((k, kont));
        self.m.lowered.konts.len() as u32 - 1
    }

    fn then_apply(&mut self, args: Vec<B>, kont: u32) -> u32 {
        let all = self.list(args);
        self.then(Kont::Apply(all), kont)
    }

    /// A target that goes on from here, beside another.
    fn later(&mut self, todo: Todo, kont: u32) -> u64 {
        self.m.lowered.blocks.push(Block {
            todo,
            kont,
            copies: self.at.copies + u32::from(kont != 0),
            ..self.at
        });
        self.m.lowered.blocks.len() as u64 - 1
    }

    /// The same, where no more is copied for it.
    fn alone(&mut self, todo: Todo, kont: u32) -> u64 {
        let number = self.later(todo, kont);
        self.m.lowered.blocks[number as usize].copies = self.at.copies;
        number
    }

    fn emit(&mut self, i: u64, to: u64, a: u32, words: &[u64], xs: &[X]) {
        // (operands that are laid out on the stack fit into the room above a frame)
        assert!(xs.len() < MOST_SLOTS as usize || matches!(i, MAKE | TREE));
        self.out
            .push(i | to >> 23 << 8 | (to % LAST) << 16 | u64::from(a) << 32);
        self.out.extend(words);
        let pair = |p: &[X]| u64::from(p[0]) | u64::from(p[p.len() - 1]) << 32;
        self.out.extend(xs.chunks(2).map(pair));
    }

    /// An instruction that fills a new slot.
    fn make(&mut self, i: u64, a: u32, words: &[u64], xs: &[X]) -> X {
        let to = self.take(1);
        self.emit(i, to.into(), a, words, xs);
        slot(to)
    }

    /// The same of one that computes a head form; goes on with it unless it is the result.
