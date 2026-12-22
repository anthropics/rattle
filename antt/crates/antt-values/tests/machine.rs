





















































                (m.show(body, 1000), m.rank_of(d), reads, m.cost())
                assert!(!text || m.body_text(d, Held::NONE).is_some());
                assert!(equal(m, EMPTY, ty, call, twice));
                assert!(m.unfolds(d, Held::NONE));
                ends.map_or(Ok(Some(())), |it| Err(Stopped::Limit(it)))
                found,
                let (d, mut reads) = (m.def_id(NEW.into()), Vec::new());
                let (d, mut reads) = (m.def_id(NEW.into()), Vec::new());
                let (ty, call, twice) = (nat_type(m), def(m, NEW), nat(m, 2 * size));
                let body = m.body_text(d, Held::NONE).expect("a body");
                m.catch(|m| m.within(1000, |m| _ = m.data_id(NAT.into())))
                m.reads_so_far(|what, id| reads.push((what, id as u8)));
                m.reads_so_far(|what, id| reads.push((what, id)));
                reads.contains(&(4, NAT))
                reads.sort_unstable();
                unreachable!()
                w.judge(m, &[], &[], 0, &[ty, all]);
                Writer::default().term(m, all);
            (0..=1 << 20).fold(EMPTY, |cx, _| m.assume(cx, ty).0).depth
            (met, m.cost().1 >> 22)
            (NEW, part)
            (NEW, part)
            );
            // (questions, and nodes for a tactic, are dropped before the next are written)
            [&digits[..], &digits, &digits[..5]].map(|it| m.out().mk(Node::Big(it)));
            [8, 100_000].map(|n| (0..n).fold(ty, |t, _| m.out().pi(Name(0), t, ty)));
            all: [(NAT, naturals()), (DOUBLE, double()), (OWED, owed())],
            antt_values::view::for_a_reader(m, |m| m, ask)
            asked: RefCell::default(),
            assert!(equal(m, EMPTY, ty, call, four));
            assert_eq!(
            assert_eq!(is_kept, holds);
            assert_eq!(m.are_held(vec![Finished(outer, new, old)]), held);
            assert_eq!(m.are_held(vec![Read(cx, t, [v, ty])]), held);
            bound: Vec::new(),
            gift: None,
            let (outer, function) = (m.outer(cx, 1), function_type(m));
            let (ty, n) = (def(m, DOUBLE), nat(m, size));
            let (ty, n) = (nat_type(m), nat(m, size));
            let (ty, two, four) = (nat_type(m), nat(m, 2), nat(m, 4));
            let (ty, zero) = (nat_type(m), nat(m, 0));
            let [new, old] = [t, right].map(|t| lam(m, t));
            let [r, s] = [Node::Zero, Node::One].map(|it| m.out().mk(it));
            let [ty, body] = m.terms_from(&put[2..], &[1, 14]).expect("terms")[..] else {
            let all = (0..1 << 8).fold(zero, one);
            let ask = |m: &mut Machine| long_question(m, times).unwrap_or_else(|it| it.go_on());
            let body = doubled(m, 1, n);
            let call = doubled(m, 1, two);
            let found = Worker::new(session).task(&items, limits, |m| {
            let function = m.eval_in(EMPTY.env, function);
            let is_kept = m.definition_is_kept(DOUBLE.into(), Some(stated), Some(body));
            let limits = Limits { steps, ..NO_LIMIT };
            let line = m.out().app(ty, &[zero; 1 << 13]);
            let met = m.catch(|m| (0..8).for_each(|_| write(m))).err();
            let mut w = Writer::default();
            let mut write = |m: &mut Machine| {
            let one = |x, _| m.out().mk(Node::TCoe([r, s, line, x], &[]));
            let part = Writer::default().def(m, NEW.into(), &[], 20, 0, ty, Some(body));
            let part = Writer::default().def(m, NEW.into(), &[], 20, 0, ty, Some(n));
            let stated = (0, DOUBLE.into(), 0, ty);
            let ty = m.eval_in(EMPTY.env, ty);
            let ty = nat_type(m);
            m.admit(NEW.into(), 0, 20, ty, Body::Defined(body));
            m.is_of_type(new, outer, Ok(function));
            m.reads_so_far(|what, id| reads.push((what, id as u8)));
            w.def(m, 20, &[], 20, 0, function, Some(body)),
            w.def(m, 21, &[], 21, 0, ty, Some(body)),
            w.judge(m, &[], &[], 2, &[call, five, ty]),
            w.judge(m, &[], &[], 2, &[call, four, ty]),
            Worker::new(&session).task(&items, NO_LIMIT, |m| {
            Worker::new(session).task(items, NO_LIMIT, |m| {
            })
            })
            });
            };
            };
        &[0, 0],
        &[0, DOUBLE, 0, 1, 14],
        &[1, DOUBLE, 15],
        &[11, NAT, 0, 0],
        &[12, NAT, 0, 0],
        &[12, NAT, 1, 1, 1],
        &[12, NAT, 1, 1, 1],
        &[13, NAT, 0, 1, 0, 0, 0],
        &[5, 0, 1, b'x', 1, 1],
        &[6, 0, 1],
        &[6, 0, 1],
        &[6, 0, 1],
        &[6, 0, 3],
        &[7, 1, 6],
        &[7, 2, 1],
        &[7, 2, 1],
        &[7, 6, 1],
        &it.expect("an item").1
        &nodes.concat()[..],
        ..NO_LIMIT
        ..NO_LIMIT
        ..NO_LIMIT
        ..NO_LIMIT
        // (on trust, at a type that does not name ℕ)
        // the body of the definition, and the interface of the data type
        [
        [&head[..], &count, &external, &recursive, &[0, 0, 0, 0]].concat()
        [0; 2]
        [naturals(), double()].map(|it| judged(&kernel, &it)),
        ]
        assert!(!equal(m, cx, ty, a, c));
        assert!(!equal(m, EMPTY, ty, a, b));
        assert!(!equal(m, EMPTY, ty, call, thirteen));
        assert!(!m.conv(0, ty, blank, two));
        assert!(!m.conv(1, ty, above, three));
        assert!(atoms.len() == all.len() && atoms.iter().all(|&x| m.level_of_atom(x) == 3));
        assert!(equal(m, cx, function, expanded, inner));
        assert!(equal(m, cx, ty, a, b));
        assert!(equal(m, EMPTY, ty, call, eight));
        assert!(equal(m, EMPTY, ty, call, six));
        assert!(equal(m, EMPTY, ty, call, twelve));
        assert!(long == again && long != short);
        assert!(m.check_in(EMPTY, f, function).is_ok());
        assert!(m.check_in(EMPTY, f, ty).is_err());
        assert!(m.conv(0, of_x, stuck, six_value));
        assert!(m.conv(0, ty, blank, blank));
        assert!(m.conv(1, ty, above, three));
        assert!(m.is_wanted(id));
        assert!(m.terms.bytes(name) == text && m.out().name(&text) == name);
        assert!(matches!(m.node(long), Node::Big(it) if it == digits));
        assert!(matches!(m.terms.applied(long), (head, args) if head == f && args.len() == 200));
        assert!(reads.contains(&(1, DOUBLE)) && reads.contains(&(4, NAT)));
        assert_eq!((m.felt(), m.felt()), (Some(Limit::Ids), None));
        assert_eq!(ask(m, 16), Err(Limit::Steps));
        assert_eq!(ask(m, 3), Err(Limit::Steps));
        assert_eq!(ask(m, 3), Ok(false));
        assert_eq!(asked.map(reads_the_sort), asked);
        assert_eq!(loaded, asked);
        assert_eq!(long_question(m, 2), Ok(false));
        assert_eq!(long_question(m, 4), Ok(false));
        assert_eq!(m.are_held(vec![Finished(EMPTY, new, old)]), Some(0));
        assert_eq!(m.blocker(stuck), Some(id));
        assert_eq!(m.catch(deep), Err(Stopped::Limit(Limit::Ids)));
        assert_eq!(m.first_open(blank), Some(Ok(id)));
        assert_eq!(m.first_open(v), Some(Ok(first)));
        assert_eq!(m.meter.left(), left);
        assert_eq!(m.open_blanks(), [0, 0]);
        assert_eq!(m.peek(wide), two);
        assert_eq!(m.quote(EMPTY, v), long);
        assert_eq!(m.show(finished, 99), "(λ_ (c7.1 #0))");
        assert_eq!(m.show(read, 99), "(@ d9 (@ d9 #0))");
        assert_eq!(m.show(t, 99), "(c7.1 #0)");
        assert_eq!(m.show(t, 99), m.show(wanted, 99));
        assert_eq!(m.within(100, |m| equal(m, EMPTY, ty, a, b)), None);
        assert_eq!(said, Err(Stopped::Limit(Limit::Rows)));
        assert_eq!(said, Err(Stopped::Limit(Limit::Rows)));
        assert_eq!(said, Err(Stopped::Limit(met)));
        assert_eq!(said, Ok(false));
        assert_eq!(said.err(), Some(Stopped::Broke));
        assert_eq!(sort(deep), Err(Stopped::Limit(Limit::Stack)));
        assert_eq!(sort(shallow), Ok(true));
        assert_eq!(t, m.blank_node(id, outer));
        assert_eq!(used(&admitted, &items), used(&Session::new(), &items));
        assert_ne!(std::mem::replace(&mut kept[at], to), to);
        bytes: 1 << 16,
        false
        floor: (&raw const here).addr() - (1 << 19),
        for (t, held) in [(right, Some(0)), (wrong, None)] {
        for steps in [10, u64::MAX] {
        Items {
        items.all[0] = (NAT, wide(n));
        items.all[1] = (DOUBLE, kept);
        items.all[2] = task(NO_LIMIT, |m| {
        items.all[2] = Worker::new(&admitted).task(&items, NO_LIMIT, |m| {
        items.bound.push(vec![6, 3, b'n', b'a', b't', NAT]);
        let (admitted, mut items) = (Session::new(), Items::new());
        let (body, mut w) = (lam(m, body), Writer::default());
        let (cx, _) = m.assume(cx, ty);
        let (cx, _) = m.assume(EMPTY, of_f);
        let (cx, _) = m.assume(EMPTY, of_x);
        let (cx, _) = m.assume(EMPTY, ty);
        let (cx, _) = m.assume(EMPTY, ty);
        let (cx, x) = m.assume(EMPTY, ty);
        let (cx, x) = m.assume(EMPTY, ty);
        let (cx, y) = m.assume(cx, ty);
        let (external, recursive) = ([0, 0, 0].repeat(n), [1, 0, 0, 0, 0].repeat(n));
        let (first, inner) = m.new_blank(cx, ty, 0);
        let (function, two, six) = (lam(m, node), nat(m, 2), nat(m, 6));
        let (id, _) = m.new_blank(cx, of_x, 0);
        let (id, blank) = m.new_blank(EMPTY, ty, 0);
        let (id, wide) = m.new_blank(inner, function, 0);
        let (id, wide) = m.new_blank(inner, ty, 0);
        let (inner, _) = m.assume(outer, ty);
        let (mut items, session) = (Items::new(), &Session::new());
        let (nat, lowest) = (nat_type(m), m.level_nat(0));
        let (one, four, five) = (nat(m, 1), nat(m, 4), nat(m, 5));
        let (outer, _) = m.assume(EMPTY, ty);
        let (second, _) = m.new_blank(cx, ty, 0);
        let (session, mut items) = (Session::new(), Items::new());
        let (t, head, at) = (m.quote(outer, applied), m.blank_node(id, outer), nat(m, 2));
        let (three, twelve, thirteen) = (nat(m, 3), nat(m, 12), nat(m, 13));
        let (ty, f, two, eight) = (nat_type(m), def(m, 20), nat(m, 2), nat(m, 8));
        let (ty, function) = (nat_type(m), function_type(m));
        let (ty, function, f) = (nat_type(m), function_type(m), def(m, DOUBLE));
        let (ty, function, x) = (nat_type(m), function_type(m), m.out().var(0));
        let (ty, it, zero) = (nat_type(m), def(m, OWED), nat(m, 0));
        let (ty, one) = (nat_type(m), nat(m, 1));
        let (ty, two) = (nat_type(m), nat(m, 2));
        let (ty, two) = (nat_type(m), nat(m, 2));
        let [a, b, c] = [call, twelve, thirteen].map(|t| m.out().app(inner, &[t]));
        let [above, three] = [wide, two].map(|it| m.con_value(c, &[it]));
        let [f, x] = [0, 1].map(|k| m.out().var(k));
        let [inner, outer] = [0, 1].map(|x| m.out().var(x));
        let [long, again, short] =
        let [new, old] = [nat, stated].map(|it| m.out().mk(Node::RecTy(labels, &[it; 2000])));
        let [right, wrong] = [0, 1].map(|x| m.out().var(x)).map(|x| doubled(m, 1, x));
        let [shallow, deep] =
        let [ty, function] = [ty, function].map(|t| m.eval_in(EMPTY.env, t));
        let [ty, two] = [ty, two].map(|t| m.eval_in(EMPTY.env, t));
        let [ty, two] = [ty, two].map(|t| m.eval_in(EMPTY.env, t));
        let a = doubled(m, 12, one);
        let all = Vec::from_iter((0..5000).map(|_| m.fresh_variable(3, Val::INTERVAL).1));
        let applied = m.app(wide, two);
        let applied = m.out().app(outer, &[inner]);
        let ask = |m: &mut Machine, times| {
        let asked = [false, true, false];
        let at_two = m.out().app(typed, &[two]);
        let atoms = std::collections::BTreeSet::from_iter(all.iter().filter_map(|it| it.atom()));
        let b = suc(m, a);
        let body = doubled(m, 2, x);
        let c = m.con_id(NAT.into(), 1);
        let c = m.con_id(NAT.into(), 1);
        let call = doubled(m, 1, at_two);
        let call = doubled(m, 2, one);
        let call = doubled(m, 2, three);
        let call = doubled(m, 2, x);
        let call = m.out().app(f, &[two]);
        let count = [(2 * n) as u8 | 128, (n >> 6) as u8 | 128, (n >> 13) as u8];
        let deep = |m: &mut Machine| {
        let digits = vec![7; (1 << 22) + 5];
        let expanded = lam(m, applied);
        let finished = m.zonk(EMPTY, function);
        let function = function_type(m);
        let function = m.eval_in(EMPTY.env, function);
        let head = [2, NAT, 1, 4, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1];
        let it = self.all.iter().find(|it| u32::from(it.0) == id);
        let labels = m.out().labels(&names);
        let left = m.meter.left();
        let long = (0..200).fold(f, |f, _| m.out().app(f, &[x]));
        let many = vec![long; 1 << 22];
        let more = vec![7; 1 << 23];
        let mut items = Items::new();
        let mut kept = put.clone();
        let mut loaded = items.asked.take();
        let mut reads = Vec::new();
        let mut sort = |t| m.catch(|m| m.sort_in(EMPTY, t).is_ok());
        let name = m.out().name(&text);
        let names = Vec::from_iter((0..2000).map(|k| m.name(&k.to_string())));
        let node = m.blank_node(id, cx);
        let of = function_type(m);
        let of_f = m.eval_in(EMPTY.env, function);
        let of_x = m.eval_in(EMPTY.env, ty);
        let read = m.quote(cx, v);
        let reads_the_sort = |text: bool| {
        let said = m.catch(|m| _ = m.out().mk(Node::Big(&more)));
        let said = m.catch(|m| _ = m.out().mk(Node::Rec(antt_values::Labels(0), &many)));
        let said = m.catch(|m| m.app(zero, Val::STAR));
        let said = worker.task(&items, limits, |m| long_question(m, 16));
        let said = worker.task(&items, limits, |m| long_question(m, 3));
        let six_value = m.eval_in(EMPTY.env, six);
        let stated = m.out().mk(Node::The(universe, nat));
        let stuck = m.eval_in(EMPTY.env, call);
        let stuck = m.force(stuck);
        let t = m.finished_term(second).tm;
        let t = m.quote(outer, wide);
        let text = vec![b'a'; 30_000_000];
        let tm = suc(m, x);
        let ty = m.eval_in(EMPTY.env, ty);
        let ty = m.eval_in(EMPTY.env, ty);
        let ty = m.eval_in(EMPTY.env, ty);
        let ty = m.eval_in(EMPTY.env, ty);
        let ty = nat_type(m);
        let ty = nat_type(m);
        let ty = nat_type(m);
        let ty = nat_type(m);
        let ty = nat_type(m);
        let ty = nat_type(m);
        let typed = m.out().mk(Node::The(of, function));
        let universe = m.out().mk(Node::Type(lowest));
        let used = |session: &Session, items: &Items| {
        let v = m.con_value(c, &[inner]);
        let v = m.eval_in(cx.env, call);
        let v = m.eval_in(cx.env, right);
        let v = m.eval_in(EMPTY.env, long);
        let v = m.force(v);
        let wanted = m.out().app(head, &[at]);
        let x = m.out().var(0);
        let x = m.out().var(0);
        let zero = m.eval_in(EMPTY.env, zero);
        let zero = nat(m, 0);
        loaded.sort_unstable_by(|a, b| b.cmp(a));
        m.audit("a reading", cx.depth, ty, |_| [x, y], &[]);
        m.catch(|m| equal(m, EMPTY, ty, it, zero))
        m.give_up_blank(id);
        m.give_up_blank(id);
        m.install(&right).expect("an item");
        m.prune_from(id, 1);
        m.prune_from(id, 1);
        m.solve(first, x, None);
        m.solve(second, v, None);
        m.solve_by(id, At { tm, cx });
        m.take_up_blank(id, two);
        self.asked.borrow_mut().push(id as u8);
        self.bound[from..].to_vec()
        self.gift.as_deref().map_or(Late::NotYet, Late::Given)
        steps: 1000,
        steps: 1000,
        task(Limits { bytes, ..NO_LIMIT }, |m| {
        task(NO_LIMIT, |m| assert!(m.install(&whole[..len]).is_err()));
        turned.push((kept, false));
        Worker::new(&session).task(&items, NO_LIMIT, |m| {
        Worker::new(&Session::new()).task(&items, NO_LIMIT, |m| {
        }
        }
        }
        })
        });
        });
        });
        });
        };
        };
        };
        };
    (0..n).fold(zero, |t, _| suc(m, t))
    (0..times).fold(t, |t, _| m.out().app(f, &[t]))
    );
    .concat()
    // (another constructor, variable, argument, and rank)
    // (it stops where the limit is passed, also on the way down)
    // data D where c : Type 0 → … → D → … → D, with so many fields of each kind
    [
    [&one_sort[..], &[2], &zero, &suc].concat()
    ]
    ];
    all: [(u8, Vec<u8>); 3],
    answer[0]
    asked: RefCell<Vec<u8>>,
    assert!(kernel.connect().exchange(&frame, 0, &mut answer));
    assert!(matches!(written(1 << 25), (None, 2..=4)));
    assert_eq!(
    assert_eq!(items.asked.take(), []);
    assert_eq!(said, [0, 2, 0, 1]);
    assert_eq!(said, Err(Stopped::Limit(Limit::Body)));
    assert_eq!(there, m.conv(cx.depth as usize, ty, b, a));
    assert_eq!(worker.task(&items, NO_LIMIT, ask), Ok(true));
    assert_eq!(written(1 << 21), (Some(Stopped::Limit(Limit::Bytes)), 1));
    At, Binder, Cx, Late, Lenv, Levels, Limit, Limits, Machine, Name, Node, Session, Source,
    bound: Vec<Vec<u8>>,
    bytes: 1 << 30,
    const NEW: u8 = 13;
    const NEW: u8 = 13;
    floor: 0,
    fn bindings(&self, from: usize) -> Vec<Vec<u8>> {
    fn has_holes(&self, _: u32) -> bool {
    fn item(&self, _: u8, id: u32) -> &[u8] {
    fn late(&self, _: u32) -> Late<'_> {
    fn new() -> Items {
    for (at, to) in [(28, 1), (37, 0), (34, 1), (56, 8), (61, 8)] {
    for (kept, holds) in [(put.clone(), true)].into_iter().chain(turned) {
    for (limits, met) in [(steps, Limit::Steps), (bytes, Limit::Bytes)] {
    for (n, ends) in [(100, None), (20_000, Some(Limit::ForAll))] {
    for asked in [&[DOUBLE, NAT][..], &[]] {
    for len in 0..whole.len() {
    for size in [2, 40] {
    for size in [2, 40] {
    gift: Option<Vec<u8>>,
    items.gift = Some(vec![20, OWED, 1, 12, NAT, 0, 0, 0]);
    let (limits, mut answer) = ([0x80, 0x80, 0x40, 0x80, 0x80, 0x40], Vec::new());
    let (mut worker, items) = (Worker::new(&Session::new()), Items::new());
    let (put, mut turned) = (double(), Vec::new());
    let (session, items) = (Session::new(), Items::new());
    let (session, mut items) = (Session::new(), Items::new());
    let (ty, one) = (nat_type(m), nat(m, 1));
    let [right, wrong, same, apart] = task(NO_LIMIT, |m| {
    let [ty, a, b] = [ty, a, b].map(|t| m.eval_in(cx.env, t));
    let a = doubled(m, times, one);
    let ask = |m: &mut Machine| {
    let b = suc(m, a);
    let bytes = Limits {
    let c = m.con_id(NAT.into(), 0);
    let c = m.con_id(NAT.into(), 1);
    let d = m.data_id(NAT.into());
    let d = m.def_id(id.into());
    let f = def(m, DOUBLE);
    let frame = [&limits, part].concat();
    let here = 0u8;
    let kernel = Kernel::open();
    let limits = Limits {
    let limits = Limits {
    let mut worker = Worker::new(&session);
    let n = nat_type(m);
    let named = |m: &mut Machine| _ = def(m, DOUBLE);
    let nodes: [&[u8]; 15] = [
    let one_sort = [2, NAT, 0, 0, 0, 0, 0, 1, 0];
    let said = [&right, &wrong, &same, &apart].map(|it| judged(&kernel, it));
    let said = worker.task(&items, NO_LIMIT, ask);
    let steps = 100_000;
    let steps = Limits {
    let suc = [1, 1, 1, b'n', 0, 0, 0, 0, 0, 0, 0];
    let there = m.conv(cx.depth as usize, ty, a, b);
    let whole = double();
    let wide = |n: usize| {
    let written = |bytes| {
    let zero = [0, 0, 0, 0, 0];
    let zero = m.out().mk(Node::Con(c, &[]));
    m.catch(|m| equal(m, EMPTY, ty, a, b))
    m.out().lam(Name(0), Binder::Term, body)
    m.out().mk(Node::Con(c, &[t]))
    m.out().pi(Name(0), n, n)
    m.reference(Node::Data(d, 0, Levels::NONE))
    m.reference(Node::Def(d, Levels::NONE))
    steps: u64::MAX,
    Stopped, Tm, Val, Worker, Writer,
    task(Limits { steps, ..NO_LIMIT }, |m| {
    task(limits, |m| {
    task(limits, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    task(NO_LIMIT, |m| {
    there
    use antt_values::Held;
    use antt_values::hold::Held::Finished;
    use antt_values::hold::Held::{Finished, Read};
    use antt_values::{Held, globals::Body};
    vec![1, OWED, 1, 11, NAT, 0, 0, 0, OWED, 4, 0]
    Worker::new(&session).task(&items, NO_LIMIT, named);
    Worker::new(&Session::new()).task(&Items::new(), limits, work)
    Worker::new(&Session::new()).task(&Items::new(), NO_LIMIT, |m| {
    }
    }
    }
    }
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
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    };
    };
    };
    };
    };
    };
    };
#[cfg(antt_audit_read_back)]
#[cfg(any(debug_assertions, antt_audit_read_back))]
#[should_panic(expected = "audit: a reading is not what it was read from")]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The machine as the core meets it: items as bytes of the wire (docs/kernel/wire.md), values, blanks, limits.
/// data ℕ where zero : ℕ; suc : ℕ → ℕ
/// double (… (double t))
/// double : ℕ → ℕ = λ n. elim ℕ (λ _. ℕ) zero (λ _ h. suc (suc h)) n
/// owed : ℕ, with no body yet
/// The class of the kernel's answer: 0 yes, 1 they differ, 2 no.
/// The three items, and which of them were asked for.
/// Whether 2 ^ times is one more than itself, by computing it.
const DOUBLE: u8 = 9;
const EMPTY: Cx = Cx::empty(Lenv::NONE);
const NAT: u8 = 7;
const NO_LIMIT: Limits = Limits {
const OWED: u8 = 11;
fn a_blank_that_was_given_up_has_lost_what_was_pruned() {
fn a_body_that_is_owed_is_a_limit_until_it_is_given() {
fn a_definition_that_is_admitted_is_as_it_would_be_loaded() {
fn a_long_numeral_or_text_is_kept_whole() {
fn a_long_record_type_is_held_in_one_pass() {
fn a_misplaced_variable_is_not_held() {
fn a_solution_given_as_a_value_is_read_back() {
fn a_solution_holds_at_every_place_of_its_blank() {
fn a_term_is_checked_against_its_type() {
fn an_ill_typed_value_breaks_no_further_than_the_catch() {
fn an_item_is_loaded_when_it_is_needed_and_once_a_session() {
fn an_open_call_is_read_back_folded() {
fn bytes_that_are_cut_short_are_no_item() {
fn conversion_computes_and_tells_apart() {
fn conversion_solves_no_blank() {
fn def(m: &mut Machine, id: u8) -> Tm {
fn double() -> Vec<u8> {
fn doubled(m: &mut Machine, times: usize, t: Tm) -> Tm {
fn equal(m: &mut Machine, cx: Cx, ty: Tm, a: Tm, b: Tm) -> bool {
fn function_type(m: &mut Machine) -> Tm {
fn judged(kernel: &Kernel, part: &[u8]) -> u8 {
fn lam(m: &mut Machine, body: Tm) -> Tm {
fn long_question(m: &mut Machine, times: usize) -> Result<bool, Stopped> {
fn nat(m: &mut Machine, n: usize) -> Tm {
fn nat_type(m: &mut Machine) -> Tm {
fn naturals() -> Vec<u8> {
fn no_width_is_seen_in_dimensions_or_arguments() {
fn owed() -> Vec<u8> {
fn steps_and_bytes_unwind_as_limits_and_the_worker_goes_on() {
fn suc(m: &mut Machine, t: Tm) -> Tm {
fn task<T>(limits: Limits, work: impl for<'h> FnOnce(&mut Machine<'h>) -> T) -> T {
fn the_audit_tells_a_wrong_reading() {
fn the_depth_of_a_context_has_a_limit() {
fn the_floor_of_the_stack_unwinds_as_a_limit() {
fn what_a_body_mentions_is_read_with_its_text_alone() {
fn what_is_kept_otherwise_than_it_was_put_is_seen() {
fn what_is_made_for_all_tasks_has_a_limit_of_its_own() {
fn what_is_written_for_each_of_many_terms_is_held() {
fn what_the_writer_writes_the_kernel_judges() {
fn work_for_a_reader_stops_alone_and_once() {
fn work_within_an_allowance_fails_alone() {
impl Items {
impl Source for Items {
struct Items {
use antt_judge::Kernel;
use antt_values::{
use std::cell::RefCell;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
