// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The machine as the core meets it: items as bytes of the wire (docs/kernel/wire.md), values, blanks, limits.

use antt_judge::Kernel;
use antt_values::{
    At, Binder, Cx, Late, Lenv, Levels, Limit, Limits, Machine, Name, Node, Session, Source,
    Stopped, Tm, Val, Worker, Writer,
};
use std::cell::RefCell;

const NAT: u8 = 7;
const DOUBLE: u8 = 9;
const OWED: u8 = 11;
const EMPTY: Cx = Cx::empty(Lenv::NONE);
const NO_LIMIT: Limits = Limits {
    steps: u64::MAX,
    bytes: 1 << 30,
    floor: 0,
};

/// data ℕ where zero : ℕ; suc : ℕ → ℕ
fn naturals() -> Vec<u8> {
    let one_sort = [2, NAT, 0, 0, 0, 0, 0, 1, 0];
    let zero = [0, 0, 0, 0, 0];
    let suc = [1, 1, 1, b'n', 0, 0, 0, 0, 0, 0, 0];
    [&one_sort[..], &[2], &zero, &suc].concat()
}

/// double : ℕ → ℕ = λ n. elim ℕ (λ _. ℕ) zero (λ _ h. suc (suc h)) n
fn double() -> Vec<u8> {
    let nodes: [&[u8]; 15] = [
        &[11, NAT, 0, 0],
        &[5, 0, 1, b'x', 1, 1],
        &[13, NAT, 0, 1, 0, 0, 0],
        &[6, 0, 3],
        &[7, 2, 1],
        &[12, NAT, 0, 0],
        &[7, 2, 1],
        &[0, 0],
        &[12, NAT, 1, 1, 1],
        &[12, NAT, 1, 1, 1],
        &[6, 0, 1],
        &[6, 0, 1],
        &[7, 6, 1],
        &[7, 1, 6],
        &[6, 0, 1],
    ];
    [
        &[1, DOUBLE, 15],
        &nodes.concat()[..],
        &[0, DOUBLE, 0, 1, 14],
    ]
    .concat()
}

/// owed : ℕ, with no body yet
fn owed() -> Vec<u8> {
    vec![1, OWED, 1, 11, NAT, 0, 0, 0, OWED, 4, 0]
}

/// The three items, and which of them were asked for.
struct Items {
    all: [(u8, Vec<u8>); 3],
    gift: Option<Vec<u8>>,
    bound: Vec<Vec<u8>>,
    asked: RefCell<Vec<u8>>,
}

impl Items {
    fn new() -> Items {
        Items {
            all: [(NAT, naturals()), (DOUBLE, double()), (OWED, owed())],
            gift: None,
            bound: Vec::new(),
            asked: RefCell::default(),
        }
    }
}

impl Source for Items {
    fn has_holes(&self, _: u32) -> bool {
        false
    }

    fn item(&self, _: u8, id: u32) -> &[u8] {
        let it = self.all.iter().find(|it| u32::from(it.0) == id);
        self.asked.borrow_mut().push(id as u8);
        &it.expect("an item").1
    }

    fn late(&self, _: u32) -> Late<'_> {
        self.gift.as_deref().map_or(Late::NotYet, Late::Given)
    }

    fn bindings(&self, from: usize) -> Vec<Vec<u8>> {
        self.bound[from..].to_vec()
    }
}

fn task<T>(limits: Limits, work: impl for<'h> FnOnce(&mut Machine<'h>) -> T) -> T {
    Worker::new(&Session::new()).task(&Items::new(), limits, work)
}

fn nat_type(m: &mut Machine) -> Tm {
    let d = m.data_id(NAT.into());
    m.reference(Node::Data(d, 0, Levels::NONE))
}

fn def(m: &mut Machine, id: u8) -> Tm {
    let d = m.def_id(id.into());
    m.reference(Node::Def(d, Levels::NONE))
}

fn suc(m: &mut Machine, t: Tm) -> Tm {
    let c = m.con_id(NAT.into(), 1);
    m.out().mk(Node::Con(c, &[t]))
}

fn nat(m: &mut Machine, n: usize) -> Tm {
    let c = m.con_id(NAT.into(), 0);
    let zero = m.out().mk(Node::Con(c, &[]));
    (0..n).fold(zero, |t, _| suc(m, t))
}

/// double (… (double t))
fn doubled(m: &mut Machine, times: usize, t: Tm) -> Tm {
    let f = def(m, DOUBLE);
    (0..times).fold(t, |t, _| m.out().app(f, &[t]))
}

fn lam(m: &mut Machine, body: Tm) -> Tm {
    m.out().lam(Name(0), Binder::Term, body)
}

fn function_type(m: &mut Machine) -> Tm {
    let n = nat_type(m);
    m.out().pi(Name(0), n, n)
}

fn equal(m: &mut Machine, cx: Cx, ty: Tm, a: Tm, b: Tm) -> bool {
    let [ty, a, b] = [ty, a, b].map(|t| m.eval_in(cx.env, t));
    let there = m.conv(cx.depth as usize, ty, a, b);
    assert_eq!(there, m.conv(cx.depth as usize, ty, b, a));
    there
}

/// The class of the kernel's answer: 0 yes, 1 they differ, 2 no.
fn judged(kernel: &Kernel, part: &[u8]) -> u8 {
    let (limits, mut answer) = ([0x80, 0x80, 0x40, 0x80, 0x80, 0x40], Vec::new());
    let frame = [&limits, part].concat();
    assert!(kernel.connect().exchange(&frame, 0, &mut answer));
    answer[0]
}

#[test]
fn no_width_is_seen_in_dimensions_or_arguments() {
    task(NO_LIMIT, |m| {
        let all = Vec::from_iter((0..5000).map(|_| m.fresh_variable(3, Val::INTERVAL).1));
        let atoms = std::collections::BTreeSet::from_iter(all.iter().filter_map(|it| it.atom()));
        assert!(atoms.len() == all.len() && atoms.iter().all(|&x| m.level_of_atom(x) == 3));
        let [f, x] = [0, 1].map(|k| m.out().var(k));
        let long = (0..200).fold(f, |f, _| m.out().app(f, &[x]));
        assert!(matches!(m.terms.applied(long), (head, args) if head == f && args.len() == 200));
    });
}

#[test]
fn an_item_is_loaded_when_it_is_needed_and_once_a_session() {
    let (session, items) = (Session::new(), Items::new());
    let named = |m: &mut Machine| _ = def(m, DOUBLE);
    Worker::new(&session).task(&items, NO_LIMIT, named);
    assert_eq!(items.asked.take(), []);
    for asked in [&[DOUBLE, NAT][..], &[]] {
        let mut reads = Vec::new();
        Worker::new(&session).task(&items, NO_LIMIT, |m| {
            let (ty, two, four) = (nat_type(m), nat(m, 2), nat(m, 4));
            let call = doubled(m, 1, two);
            assert!(equal(m, EMPTY, ty, call, four));
            m.reads_so_far(|what, id| reads.push((what, id as u8)));
        });
        let mut loaded = items.asked.take();
        loaded.sort_unstable_by(|a, b| b.cmp(a));
        assert_eq!(loaded, asked);
        // the body of the definition, and the interface of the data type
        assert!(reads.contains(&(1, DOUBLE)) && reads.contains(&(4, NAT)));
    }
}

#[test]
fn conversion_computes_and_tells_apart() {
    task(NO_LIMIT, |m| {
        let (ty, function) = (nat_type(m), function_type(m));
        let (three, twelve, thirteen) = (nat(m, 3), nat(m, 12), nat(m, 13));
        let call = doubled(m, 2, three);
        assert!(equal(m, EMPTY, ty, call, twelve));
        assert!(!equal(m, EMPTY, ty, call, thirteen));

        let of_f = m.eval_in(EMPTY.env, function);
        let (cx, _) = m.assume(EMPTY, of_f);
        let [inner, outer] = [0, 1].map(|x| m.out().var(x));
        let applied = m.out().app(outer, &[inner]);
        let expanded = lam(m, applied);
        assert!(equal(m, cx, function, expanded, inner));
        let [a, b, c] = [call, twelve, thirteen].map(|t| m.out().app(inner, &[t]));
        assert!(equal(m, cx, ty, a, b));
        assert!(!equal(m, cx, ty, a, c));
    });
}

#[test]
fn a_long_numeral_or_text_is_kept_whole() {
    task(NO_LIMIT, |m| {
        let digits = vec![7; (1 << 22) + 5];
        let [long, again, short] =
            [&digits[..], &digits, &digits[..5]].map(|it| m.out().mk(Node::Big(it)));
        assert!(long == again && long != short);
        assert!(matches!(m.node(long), Node::Big(it) if it == digits));
        let v = m.eval_in(EMPTY.env, long);
        let v = m.force(v);
        assert_eq!(m.quote(EMPTY, v), long);

        let text = vec![b'a'; 30_000_000];
        let name = m.out().name(&text);
        assert!(m.terms.bytes(name) == text && m.out().name(&text) == name);

        let more = vec![7; 1 << 23];
        let said = m.catch(|m| _ = m.out().mk(Node::Big(&more)));
        assert_eq!(said, Err(Stopped::Limit(Limit::Rows)));
        let many = vec![long; 1 << 22];
        let said = m.catch(|m| _ = m.out().mk(Node::Rec(antt_values::Labels(0), &many)));
        assert_eq!(said, Err(Stopped::Limit(Limit::Rows)));
    });
}

#[test]
fn an_open_call_is_read_back_folded() {
    task(NO_LIMIT, |m| {
        let ty = nat_type(m);
        let ty = m.eval_in(EMPTY.env, ty);
        let (cx, _) = m.assume(EMPTY, ty);
        let x = m.out().var(0);
        let call = doubled(m, 2, x);
        let v = m.eval_in(cx.env, call);
        let read = m.quote(cx, v);
        assert_eq!(m.show(read, 99), "(@ d9 (@ d9 #0))");
    });
}

#[test]
#[cfg(any(debug_assertions, antt_audit_read_back))]
fn a_misplaced_variable_is_not_held() {
    use antt_values::hold::Held::{Finished, Read};
    task(NO_LIMIT, |m| {
        let ty = nat_type(m);
        let ty = m.eval_in(EMPTY.env, ty);
        let (cx, _) = m.assume(EMPTY, ty);
        let (cx, _) = m.assume(cx, ty);
        let [right, wrong] = [0, 1].map(|x| m.out().var(x)).map(|x| doubled(m, 1, x));
        let v = m.eval_in(cx.env, right);
        for (t, held) in [(right, Some(0)), (wrong, None)] {
            assert_eq!(m.are_held(vec![Read(cx, t, [v, ty])]), held);
            let [new, old] = [t, right].map(|t| lam(m, t));
            let (outer, function) = (m.outer(cx, 1), function_type(m));
            let function = m.eval_in(EMPTY.env, function);
            m.is_of_type(new, outer, Ok(function));
            assert_eq!(m.are_held(vec![Finished(outer, new, old)]), held);
        }
    });
}

#[test]
fn a_long_record_type_is_held_in_one_pass() {
    use antt_values::hold::Held::Finished;
    let steps = 100_000;
    task(Limits { steps, ..NO_LIMIT }, |m| {
        let names = Vec::from_iter((0..2000).map(|k| m.name(&k.to_string())));
        let labels = m.out().labels(&names);
        let (nat, lowest) = (nat_type(m), m.level_nat(0));
        let universe = m.out().mk(Node::Type(lowest));
        let stated = m.out().mk(Node::The(universe, nat));
        let [new, old] = [nat, stated].map(|it| m.out().mk(Node::RecTy(labels, &[it; 2000])));
        assert_eq!(m.are_held(vec![Finished(EMPTY, new, old)]), Some(0));
    });
}

#[test]
#[cfg(antt_audit_read_back)]
#[should_panic(expected = "audit: a reading is not what it was read from")]
fn the_audit_tells_a_wrong_reading() {
    task(NO_LIMIT, |m| {
        let ty = nat_type(m);
        let ty = m.eval_in(EMPTY.env, ty);
        let (cx, x) = m.assume(EMPTY, ty);
        let (cx, y) = m.assume(cx, ty);
        m.audit("a reading", cx.depth, ty, |_| [x, y], &[]);
    });
}

#[test]
fn a_term_is_checked_against_its_type() {
    task(NO_LIMIT, |m| {
        let (ty, function, f) = (nat_type(m), function_type(m), def(m, DOUBLE));
        let [ty, function] = [ty, function].map(|t| m.eval_in(EMPTY.env, t));
        assert!(m.check_in(EMPTY, f, function).is_ok());
        assert!(m.check_in(EMPTY, f, ty).is_err());
    });
}

#[test]
fn conversion_solves_no_blank() {
    task(NO_LIMIT, |m| {
        let (ty, two) = (nat_type(m), nat(m, 2));
        let [ty, two] = [ty, two].map(|t| m.eval_in(EMPTY.env, t));
        let (id, blank) = m.new_blank(EMPTY, ty, 0);
        assert!(m.conv(0, ty, blank, blank));
        assert!(!m.conv(0, ty, blank, two));
        assert!(m.is_wanted(id));
        assert_eq!(m.first_open(blank), Some(Ok(id)));
    });
}

#[test]
fn a_solution_holds_at_every_place_of_its_blank() {
    task(NO_LIMIT, |m| {
        let ty = nat_type(m);
        let of_x = m.eval_in(EMPTY.env, ty);
        let (cx, _) = m.assume(EMPTY, of_x);
        let (id, _) = m.new_blank(cx, of_x, 0);
        let node = m.blank_node(id, cx);
        let (function, two, six) = (lam(m, node), nat(m, 2), nat(m, 6));
        let of = function_type(m);
        let typed = m.out().mk(Node::The(of, function));
        let at_two = m.out().app(typed, &[two]);
        let call = doubled(m, 1, at_two);
        let stuck = m.eval_in(EMPTY.env, call);
        let stuck = m.force(stuck);
        assert_eq!(m.blocker(stuck), Some(id));
