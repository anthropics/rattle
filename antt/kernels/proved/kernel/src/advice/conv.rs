




























































                        return like;
                    &mut it.way.calls
                    &mut it.way.tries
                    if !like || takes_nothing(g, kid(a, 0)) {
                    let like = alike(ad, g, kid(a, 0), kid(b, 0));
                    }
                (it.aside, it.rounds) = (ad.until, it.rounds + u8::from(short));
                (Phase::Forced, BY_WHNF)
                (Phase::Steps, BY_STEP)
                (x, y)
                *left = left.saturating_sub(1);
                .any(|k| may_need_type(kid(a, k), kid(b, k), depth - 1))
                ad.conv.soft = true;
                ad.spent + 3 * (ad.spent - it.chain.began)
                at_rest(ad, it, g, a, b)
                begin_trial(ad, (2 * ATTEMPT) << (3 * it.rounds.min(12)));
                by_type(it, a, b)
                if former(kid(a, 0)) == CASES {
                it.chain.look = u64::MAX;
                let left = if recurs(ad, g, a) {
                MOVE_NONE
                return MOVE_NONE;
                u64::MAX
                waiting(ad, it, g, a, b)
                }
                } else {
                };
            && (usize::from(tag(a) == REC)..len(a))
            && ad.spent - it.work > ATTEMPT / 2
            && it.chain.look == u64::MAX
            && matches!(it.phase, Phase::Forced | Phase::Steps | Phase::Heads)
            && tag(under_frames(ad, g, rests).0) == FVAR
            && top(other) == 0
            (it.chain.layers, it.chain.wait) = (it.chain.layers + 1, 0);
            (None, None) => return tag(a) != FVAR,
            (None, None) if tag(a) == APP => (kid(a, 0), kid(b, 0)),
            (Some(x), Some(y)) if former(kid(a, 0)) == former(kid(b, 0)) => {
            (Some(x), Some(y)) if tag(a) != APP => (x, y),
            ..=ELIM
            ..it.way
            .conv
            .map(move |k| aux(kid(kid(v, 0), k)))
            .recall(hash([word(a), word(b), word(cx), word(ty)]), flex)
            .replace(key, if flex { self.epoch } else { self.task });
            _ => return false,
            ad.conv.refuse(it.key, true);
            ad.conv.rest = ad.spent + 33 * ATTEMPT;
            ad.conv.trials = (ad.spent.saturating_add(work), work.saturating_mul(2));
            ad.conv.trials.1 = ad.conv.trials.1.max(TRIAL << (2 * it.chain.layers.min(20)));
            ad.conv.wary = true;
            began: work,
            begin_trial(ad, WARY);
            door::rank(ad, id),
            exact,
            flex: true,
            if !short {
            if it.rounds == 0 && !it.resumed {
            if it.way.tries == 0 || !it.way.exact && ad.conv.judged - it.judged > AT_ONCE {
            if short || !it.resumed && it.rounds == 0 && ad.conv.soft && ad.spent >= ad.conv.rest {
            is_none(crate::globals::find(g, APP, id)),
            it.chain.look = if short {
            it.chain.look = u64::MAX;
            it.chain.wait = 2 * it.chain.layers + 3;
            it.phase = Phase::Last;
            it.phase = Phase::Last;
            it.way.tries -= 1;
            layers: 0,
            let (phase, how) = if it.how == [BY_STEP; 2] {
            let work = worth(ad, it.chain.layers);
            look: work + GLANCE,
            return !is_neutral(a) && !is_neutral(b);
            return at_rest(ad, it, g, a, b);
            return aux(kid(text(a), 0)) == aux(kid(text(b), 0));
            return by_type(it, a, b);
            return compute(ad, it, phase, [how; 2], u64::MAX);
            return compute(ad, it, Phase::Heads, [BY_WHNF; 2], worth(ad, 0));
            return false;
            return false;
            return if it.waits == [false; 2] {
            return if matches!(tag(crate::data::head(a)), DATA | RECORD) && it.way.flex {
            return MOVE_ETA;
            return MOVE_LINKS;
            return MOVE_NONE;
            return MOVE_UNIT;
            self.met = Default::default();
            store::cell(memo, MEMO_WHNF, crate::cof::narrow(cx, marks(v)), v)
            tick(ad, common_start(a, b) / 16);
            tries: TRIES,
            v
            wait: 0,
            }
            }
            }
            }
            }
            }
            } else {
            } else {
            } else {
            } else {
            };
            };
            };
        && ad.spent >= ad.conv.trials.0
        && layers >= it.chain.wait
        (
        (4 * TRIAL) << (2 * layers)
        (a, b) = match (below(g, a), below(g, b)) {
        (ad.conv.epoch, ad.conv.wary) = (ad.conv.epoch + 1, true);
        (ad.conv.trials, ad.conv.wary) = ((0, 0), false);
        (ad.until, it.aside, it.resumed) = (it.until, it.until, it.rounds == 0);
        (if tag(v) == STR { aux(v) as usize } else { 0 }..len(kid(v, 0)))
        (None, None) if !is_frame(g, a) && is_frame(g, b) => [BY_NOTHING, BY_STEP],
        (None, None) if is_frame(g, a) && !is_frame(g, b) => [BY_STEP, BY_NOTHING],
        (self.soft, self.rest, self.trials) = (false, 0, (0, 0));
        (self.task, self.wary) = (self.epoch + 1, false);
        (Some(d), e) if e.is_none_or(|e| ranks_above(ad, g, e, d)) => [BY_NOTHING, BY_DESCENT],
        )
        ..BASE
        ..BASE
        .conv
        .entry(hash([word(a), word(b), 0, 0]))
        .max(ad.conv.trials.1)
        .met
        .or_insert(word(whole));
        .saturating_mul(u64::from(1 + layers).pow(2))
        // (a record that is computed keeps its sharing, which its projections lose)
        // (doubling would leave as much again behind)
        // other attempts refuse the pair at which this one stood, until one is made again
        // the unfoldings have had their turn
        0
        _ = ad.conv.goals.try_reserve(1 << 20);
        _ => [BY_DESCENT, BY_NOTHING],
        _ if first == second => [BY_STEP; 2],
        _ if short && ad.spent > it.chain.look => it.phase = Phase::Glance,
        above.chain
        ad.conv.refuse(hash([word(a), word(b), word(cx), 1]), flex);
        ad.conv.refuse(key, flex);
        ad.conv.rest = 0;
        ad.conv.soft = false;
        ad.conv.top().last = k + 1 == len(a);
        ad.spent += 1;
        ad.spent += 1;
        APP => matches!(tag(kid(text(v), 0)), FVAR | DEF..=DATA),
        aside: until,
        began: 0,
        begin_trial(ad, ad.spent - it.chain.began);
        begin_trial(ad, ATTEMPT << (4 * it.rounds.min(10)));
        below: way,
        BY_NOTHING
        Chain {
        chain,
        elim |= tag(v) == PROJ || tag(v) == APP && former(kid(v, 0)) == CASES;
        former(v),
        FVAR | APP | CASES | PROJ | OUTS | EAPP | COE | HCOM | VPROJ | CAP | LCOE | TCOE | DEF
        if !ad.conv.wary {
        if !alike(ad, g, a, b) {
        if !is_neutral(a) || !is_neutral(b) {
        if !self.met.is_empty() {
        if (written(a) || written(b)) && it.phase == Phase::Last && ad.spent >= ad.conv.trials.0 {
        if former(a) == CASES && former(b) == CASES {
        if it.links >= LONG && are_links(a, b) {
        if it.resumed {
        if it.way.flex
        if it.way.flex
        if matches!(tag(a), BIG | STR) && tag(a) == tag(b) {
        if tag(a) != tag(b) || aux(a) != aux(b) && tag(a) != EAPP || len(a) != len(b) {
        if waits {
        it.below = PLAIN;
        it.below = Way {
        it.chain.look = u64::MAX;
        it.how[side]
        it.phase = Phase::Glance;
        it.phase = Phase::Last;
        it.phase = Phase::Stuck;
        judged: ad.conv.judged,
        k => matches!(k, FVAR | NAT | BIG | CHAR | STR | PI | UNIV..=DATA),
        key,
        layers > most.into()
        layers: 0,
        let (rests, other) = if it.waits[0] { (b, a) } else { (a, b) };
        let p = u128::from(h ^ w) * 0x9E37_79B9_7F4A_7C15;
        let Some(when) = self.noes.get(key) else {
        let tried = flex && when == self.epoch;
        let written = |v: T| tag(v) == REC && !(1..len(v)).any(|k| former(kid(v, k)) == PROJ);
        links,
        LONG.min(above.links + u16::from(above.last))
        look: 0,
        MOVE_ATOMS
        MOVE_ETA
        MOVE_FIELDS
        MOVE_HEADS
        MOVE_SPINES
        p as u64 ^ (p >> 64) as u64
        Phase::Attempt => {
        Phase::Attempt if it.way.flex => {
        Phase::Before => {
        Phase::Glance => {
        Phase::Heads if short => {
        Phase::Heads | Phase::Forced => return at_rest(ad, it, g, a, b),
        Phase::Last | Phase::Moved => return MOVE_NONE,
        Phase::Steps => {
        Phase::Steps if short => {
        Phase::Stuck => {
        Phase::Stuck if short => {
        Phase::Unit => {
        resumed: ad.conv.soft,
        return at_rest(ad, it, g, a, b);
        return attempt(ad, it, false);
        return attempt(ad, it, it.resumed);
        return compute(ad, it, Phase::Forced, [BY_WHNF; 2], u64::MAX);
        return compute(ad, it, Phase::Forced, [BY_WHNF; 2], u64::MAX);
        return compute(ad, it, Phase::Heads, [BY_WHNF; 2], worth(ad, layers));
        return false;
        return false;
        return false;
        return false;
        return false;
        return false;
        return MOVE_ETA;
        return MOVE_NONE;
        return MOVE_NONE;
        return MOVE_UNIT;
        return MOVE_UNIT;
        return None;
        self.epoch += 2;
        self.goals.clear();
        self.goals.last_mut().expect("a goal")
        self.goals.shrink_to(1 << 10);
        self.noes
        self.noes.clear();
        self.soft |= tried;
        tried || when == self.task
        tries, calls, flex, ..
        u64::MAX
        until,
        until,
        v = on;
        wait: 0,
        waits: [p, q],
        way,
        way.tries + way.calls <= 2 * TRIES - attempts
        work,
        {
        {
        || (if recurs(ad, g, a) { calls } else { tries }) > 0
        || ad
        || len(a) == len(b)
        || tag(v) == APP && matches!(tag(kid(v, 0)), DEF..=ELIM)
        || tries.min(calls) > 0
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if looks_first(ad, it, a, b) {
        } else {
        };
        };
        };
    !fields
    !is_neutral(under_frames(ad, g, v).0)
    !is_none(store::get(memo, MEMO_EQUAL, cx, a, b, ty))
    !is_none(ty) && silent(a) && silent(b)
    !same(a, b) && !spared(a) && !spared(b) && fields_need_type(a, b, depth)
    !same(a, b) && is_neutral(a) && is_neutral(b) && !takes_nothing(g, cases)
    !tick(ad, 1) && callee(v).is_none_or(|d| floor == 0 || ranks_above(ad, g, d, floor))
    #[inline(always)]
    #[inline(always)]
    (ad.until, ad.conv.soft) = (it.until, it.resumed);
    (ad.until, it.below) = (it.aside, it.way);
    (at < len(v)).then(|| kid(v, at))
    (it.links, it.last) = (it.links + 1, true);
    (it.phase, it.below, it.glanced) = (Phase::Before, PLAIN, true);
    (it.phase, it.how) = (phase, how);
    (it.phase, it.waits) = (Phase::Last, [false; 2]);
    (tag(f) == DEF).then(|| aux(f))
    (v, elim)
    )
    // a long descent takes turns with the head forms
    /// fields that were met applied: the application, or 0 once they have been tried as functions
    /// hashes of what was refused, with `task` if for good and else with `epoch`
    /// how many last fields in a row lead here, and whether the premise in hand is one more
    /// how many more nodes twins.rs may look at
    /// how often they were unfolded side by side, and from when on their head forms are tried again
    /// in this attempt a pair was refused that was not unfolded; the work before which that is not acted on again
    /// inside an attempt; one in which two calls that are refused are unfolded where they stand
    /// see `looks_first`
    /// the attempt has been made again in vain; it spent its allowance so many times
    /// the definition at which a descent stops
    /// the same for two recursions on constructors
    /// the trial that it stands in, and the one that its unfoldings stand in
    /// the work at which the type is next looked at
    /// the work before which no trial of head forms begins, and the least that the next may take
    a: T,
    ad.conv.goals.pop();
    ad.conv.goals.pop();
    ad.conv.goals.pop();
    ad.conv.goals.push(BASE);
    ad.conv.goals.push(Goal {
    ad.conv.goals.push(it);
    ad.conv.goals.push(it);
    ad.conv.judged += 1;
    ad.conv.patience -= 1;
    ad.conv.patience = 256;
    ad.conv.patience == 0
    ad.spent += u64::from(ad.conv.patience % 4 == 0);
    ad.until = ad.until.min(it.chain.look);
    ad.until = it.aside;
    ad.until = until;
    ad: &mut Advice,
    alike: bool,
    alike: false,
    aside: 0,
    aside: u64,
    Attempt,
    b: T,
    Before,
    began: u64,
    begin_trial(ad, GLANCE);
    begin_trial(ad, TRIAL);
    begin_trial(ad, work);
    below(g, v).is_some()
    below: PLAIN,
    below: Way,
    calls: TRIES,
    calls: u8,
    chain: Chain {
    chain: Chain,
    compute(ad, it, Phase::Steps, how, work)
    crate::decl::nc(d) == 0 && crate::decl::is_plain(d)
    cx: T,
    d != e && rank(d) > rank(e)
    end_trial(ad, outer) && !same(a, b) && are_links(a, b)
    epoch: u64,
    exact: bool,
    exact: false,
    flex || tag(crate::data::head(a)) == PROJ
    flex: bool,
    flex: false,
    floor: 0,
    floor: u32,
    fn recall(&mut self, key: u64, flex: bool) -> bool {
    fn refuse(&mut self, key: u64, flex: bool) {
    fn top(&mut self) -> &mut Goal {
    Forced,
    former(a) >= BINDERS
    g: &G,
    Glance,
    glanced: bool,
    glanced: false,
    goals: Vec<Goal>,
    Heads,
    how: [BY_NOTHING; 2],
    how: [u8; 2],
    if !cut(ad) {
    if !is_neutral(a) || !is_neutral(b) {
    if !is_none(form) && same(form, known(b, it.waits[1])) {
    if !it.way.flex {
    if !matches!(tag(v), APP | PROJ | OUTS | EAPP | VPROJ | CAP)
    if (long && (elim || other) && !soon || closed || dear)
    if *first == word(whole) || std::mem::take(first) == 0 {
    if ad.conv.goals.is_empty() {
    if ad.conv.goals.len() == 1 << 13 {
    if ad.conv.wary && it.way.flex && looks_first(ad, it, a, b) {
    if ad.spent > it.until {
    if cut(ad) {
    if cut(ad) || same(a, x) && same(b, y) {
    if due || same(a, b) || tick(ad, 2) || answered(ad, memo, way.flex, cx, ty, a, b) {
    if expands(a) && !it.waits[0] && is_neutral(b) || expands(b) && !it.waits[1] && is_neutral(a) {
    if field { MOVE_UNIT } else { MOVE_ETA }
    if is_neutral(a) && is_neutral(b) && may_attempt(ad, way, g, a) && alike(ad, g, a, b) {
    if it.alike && may_attempt(ad, it.way, g, a) {
    if it.glanced || it.chain.look == u64::MAX || !is_neutral(a) || !is_neutral(b) {
    if it.waits != [true; 2] {
    if it.waits == [false; 2] {
    if it.waits[side] {
    if matches!(tag(a), I0..=HELD) || tag(a) == FVAR && matches!(tag(kid(a, 0)), DIMT | COFT) {
    if tag(a) != PROJ || tag(b) != PROJ || !ad.conv.top().below.flex || cut(ad) {
    if tag(a) == CON {
    if tick(ad, 2) || ad.conv.recall(it.key, it.way.flex) {
    if yes && resumed {
    is_data(a) && is_data(b) && (tag(a) == CON || tag(b) == CON)
    it.alike = is_neutral(a) && is_neutral(b) && alike(ad, g, a, b);
    it.below = it.way;
    it.chain.layers += u32::from(first == second);
    it.floor = if how[0] == BY_DESCENT { second } else { first }.unwrap_or(0) as u32;
    it.phase = if field { Phase::Unit } else { Phase::Last };
    it.phase = Phase::Attempt;
    it.phase = Phase::Moved;
    items(a).zip(items(b)).take_while(|(x, y)| x == y).count() as u64
    judged: 0,
    judged: u64,
    judged: u64,
    keeps_type(a, a, b) && !same(a, b) && fields_need_type(a, b, 2)
    key: 0,
    key: u64,
    Last,
    last: bool,
    last: false,
    layers: u32,
    let ((x, elim), (y, other)) = (under_frames(ad, g, a), under_frames(ad, g, b));
    let (first, second, way, alike) = (callee(x), callee(y), it.way, it.alike);
    let (open, layers) = (top(a) | top(b) != 0, it.chain.layers);
    let (until, work, key, flex, resumed) = (it.until, it.work, it.key, it.way.flex, it.resumed);
    let (way, due) = (it.below, it.links >= LONG + STRIDE);
    let (way, key) = (above.below, hash([word(a), word(b), word(cx), word(ty)]));
    let (work, until) = (ad.spent, ad.until);
    let [attempts, most] = SIDE_BY_SIDE[usize::from(open)];
    let above = ad.conv.top();
    let at = principal_at(g, v);
    let chain = if above.phase == Phase::Moved {
    let closed = first.or(second).is_none() && !alike && !open;
    let cx = crate::cof::narrow(cx, marks(ty) | marks(a) | marks(b));
    let d = crate::globals::find(g, DATA, aux(kid(text(cases), 0)) / PAIR);
    let dear = it.phase == Phase::Steps || layers > 1 << 10;
    let f = crate::data::head(v);
    let field = tag(a) == PROJ && tag(b) == PROJ;
    let fields = depth > 0 && matches!(tag(a), CON | REC) && tag(a) == tag(b);
    let first = ad
    let flex = ad.conv.top().below.flex;
    let flex = ad.conv.top().below.flex;
    let floor = ad.conv.top().floor.into();
    let form = known(a, it.waits[0]);
    let how = match (first, second) {
    let it = ad.conv.goals.pop().expect("a goal");
    let it = ad.conv.top();
    let it = ad.conv.top();
    let it = ad.conv.top();
    let it = ad.conv.top();
    let items = |v: T| {
    let known = |v, waits| {
    let links = if above.last || above.phase == Phase::Moved {
    let long = if alike {
    let mut elim = false;
    let mut it = *ad.conv.top();
    let mut it = Goal {
    let mut rank = |id| {
    let named = tag(a) == PROJ && tag(b) == PROJ || alike && first.is_some();
    let outer = ad.conv.top().aside;
    let short = cut(ad);
    let silent = |v| expands(v) || matches!(tag(v), CON | CON1 | UNCON | ELIM1);
    let soon = open && named && way.flex && way.tries > 0 && layers <= TRIES.into();
    let spared = |v| match former(v) {
    let ty = if keeps_type(ty, a, b) { ty } else { none() };
    let until = begin_trial(ad, ATTEMPT / 4);
    let Way {
    let what = first(ad, &mut it, memo, g, cx, a, b);
    let what = following(ad, &mut it, g, a, b);
    let work = if first == second || way.flex || layers >= 16 {
    let worth = ad.spent - work >= 8;
    links: 0,
    links: u16,
    look: u64,
    match it.phase {
    matches!(
    matches!(former(v), LAM | LAMP | ELAM | REC | TUPLE | INS | VIN | BOX)
    matches!(tag(v), CON | NAT | BIG | CHAR | STR)
    memo: &Memo,
    met: std::collections::HashMap<u64, u64>,
    MOVE_COMPUTE
    MOVE_SPINES
    Moved,
    noes: Jotter<u64>,
    p: bool,
    patience: u32,
    phase: Phase,
    phase: Phase::Last,
    pub fn begin_task(&mut self) {
    q: bool,
    rest: u64,
    resumed: bool,
    resumed: false,
    rounds: 0,
    rounds: u8,
    soft: bool,
    Steps,
    Stuck,
    task: u64,
    tick(ad, 1) || ad.conv.recall(hash([word(a), word(b), word(cx), 1]), flex)
    TRIAL
    trials: (u64, u64),
    tries: TRIES,
    tries: u8,
    true
    true
    true
    true
    true
    ty: T,
    unfold(ad, it, g, a, b)
    unfold(ad, it, g, a, b)
    Unit,
    until: 0,
    until: u64,
    wait: u32,
    waiting(ad, it, g, a, b)
    waits: [bool; 2],
    waits: [false; 2],
    wary: bool,
    way: PLAIN,
    way: Way,
    what
    what
    while !same(a, b) {
    while let Some(on) = below(g, v) {
    words.iter().fold(0, |h, w| {
    work: 0,
    work: u64,
    worth
    {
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
    } = way;
    } else if !yes && worth && !cut(ad) {
    } else if ad.spent >= it.chain.look {
    } else if expands(a) || expands(b) {
    } else if is_data(a) && is_data(b) || tag(a) == REC && tag(b) == REC {
    } else if is_neutral(a) && is_neutral(b) {
    } else {
    } else {
    } else {
    } else {
    } else {
    } else {
    })
    });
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
    };
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Default)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Default)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
#[inline(never)]
#[inline(never)]
) -> u8 {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! attempt, whose no is never the answer); else the later definition is unfolded.
//! The strategy of conversion, after antt-judge's conv.rs. Two calls of one definition are first compared by their arguments (an
/// After so many attempts that failed, or layers unfolded side by side, head forms are tried: of closed sides, and of open ones.
/// After so many last fields in a row, a chain of constructors is gone down in a loop.
/// An operation comes last, since it forces its arguments.
/// Attempts on a path beneath one that failed.
/// different points of their strides.
/// How far `native::equal` reads two long literals.
/// Inside an attempt, two calls whose arguments are refused within so many judgments are unfolded where they stand.
/// Neither side tells its type, and a rule may ask for it.
/// Of two kids that have not been opened.
/// Once congruence has been dear, the type of two neutrals is looked at before it.
/// One head under the same kinds of frame. The head may be what an eliminator is about to take apart.
/// One side at least waits, and congruence has not decided.
/// The CASES takes apart an empty type, so any two of its scrutinees are equal by η.
/// The first move. `p`, `q`: the sides wait.
/// The loop hands one pair in so many to the other moves and the memo, and only that one takes room on the stack.
/// The move after one that failed.
/// The next premise is kid `k` of `a`.
/// The work after which an attempt first gives the unfoldings a turn.
/// The work after which congruence on stuck sides counts as dear.
/// The work after which the type of two neutrals is first asked whether it has one element.
/// The work that a first trial of head forms may take.
/// Two constructors, of which at most one is a literal.
/// Two scrutinees.
/// What a judgment hands to its premises.
/// What an elimination stands on. A constant with its arguments is none.
/// What it hands to its own sides, computed.
/// What the frames stand on, and whether an eliminator or a projection is among them.
/// Whether `eq_opened` remembers a yes or a no for the pair. The loop asks at each link, since chains that share a tail reach it at
/// Whether a yes is worth remembering.
/// Whether it goes on with them.
/// Whether the loop tries the head forms of two last fields; if so, `end_link` follows.
/// Whether to compare the heads of the application as functions; `compared` follows.
/// Whether to go on with `x` and `y` in place of `a` and `b`.
/// η on stuck sides. Of a field it is first asked whether its type has one element, which is remembered by the type.
const AT_ONCE: u64 = 64;
const ATTEMPT: u64 = 1 << 18;
const BASE: Goal = Goal {
const GLANCE: u64 = 1 << 12;
const LONG: u16 = 1 << 10;
const PLAIN: Way = Way {
const SIDE_BY_SIDE: [[u8; 2]; 2] = [[2, 4], [16, 16]];
const STRIDE: u16 = 1 << 8;
const TRIAL: u64 = 1 << 14;
const TRIES: u8 = 64;
const WARY: u64 = 1 << 15;
enum Phase {
fn alike(ad: &mut Advice, g: &G, mut a: T, mut b: T) -> bool {
fn answered(ad: &mut Advice, memo: &Memo, flex: bool, cx: T, ty: T, a: T, b: T) -> bool {
fn are_links(a: T, b: T) -> bool {
fn at_rest(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
fn attempt(ad: &mut Advice, it: &mut Goal, exact: bool) -> u8 {
fn below(g: &G, v: T) -> Option<T> {
fn by_type(it: &mut Goal, a: T, b: T) -> u8 {
fn callee(v: T) -> Option<u64> {
fn common_start(a: T, b: T) -> u64 {
fn compute(ad: &mut Advice, it: &mut Goal, phase: Phase, how: [u8; 2], work: u64) -> u8 {
fn expands(v: T) -> bool {
fn fields_need_type(a: T, b: T, depth: u8) -> bool {
fn first(ad: &mut Advice, it: &mut Goal, memo: &Memo, g: &G, cx: T, a: T, b: T) -> u8 {
fn following(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
fn hash(words: [u64; 4]) -> u64 {
fn is_data(v: T) -> bool {
fn looks_first(ad: &mut Advice, it: &mut Goal, a: T, b: T) -> bool {
fn may_attempt(ad: &mut Advice, way: Way, g: &G, a: T) -> bool {
fn may_need_type(a: T, b: T, depth: u8) -> bool {
fn ranks_above(ad: &mut Advice, g: &G, d: u64, e: u64) -> bool {
fn recurs(ad: &mut Advice, g: &G, v: T) -> bool {
fn takes_nothing(g: &G, cases: T) -> bool {
fn under_frames(ad: &mut Advice, g: &G, mut v: T) -> (T, bool) {
fn unfold(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
fn waiting(ad: &mut Advice, it: &mut Goal, g: &G, a: T, b: T) -> u8 {
fn worth(ad: &Advice, layers: u32) -> u64 {
impl State {
pub fn apart(ad: &mut Advice, cx: T, a: T, b: T) -> bool {
pub fn at_kid(ad: &mut Advice, a: T, k: usize) {
pub fn begin(
pub fn begin_link(ad: &mut Advice, memo: &Memo, g: &G, cx: T, ty: T, a: T, b: T) -> bool {
pub fn by_spines(g: &G, cases: T, a: T, b: T) -> bool {
pub fn compared(ad: &mut Advice) {
pub fn descends(ad: &mut Advice, g: &G, v: T) -> bool {
pub fn end(ad: &mut Advice, yes: bool) -> bool {
pub fn end_link(ad: &mut Advice, a: T, b: T) -> bool {
pub fn enter(ad: &mut Advice) {
pub fn found_apart(ad: &mut Advice, cx: T, a: T, b: T) {
pub fn how_far(ad: &mut Advice, side: usize) -> u8 {
pub fn is_frame(g: &G, v: T) -> bool {
pub fn is_neutral(v: T) -> bool {
pub fn keeps_type(ty: T, a: T, b: T) -> bool {
pub fn leave(ad: &mut Advice) {
pub fn may_be_twins(ad: &mut Advice, a: T) -> bool {
pub fn met_again(ad: &mut Advice, whole: T, a: T, b: T) -> bool {
pub fn moved(ad: &mut Advice, a: T, b: T, x: T, y: T) -> bool {
pub fn needs_type(a: T, b: T) -> bool {
pub fn next(ad: &mut Advice, g: &G, _cx: T, a: T, b: T) -> u8 {
pub fn tired(ad: &mut Advice) -> bool {
pub struct State {
struct Chain {
struct Goal {
struct Way {
use crate::eval::principal_at;
use store::{Memo, word};
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
