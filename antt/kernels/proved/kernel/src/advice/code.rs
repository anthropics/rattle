









































































                        return self.shared(x).unwrap_or(DO_CALL);
                    DO_FIELD
                    if !is_atom(x) && !self.is_successor(x) {
                    return DO_SWITCH;
                    return self.call(t, true);
                    return self.down(t, self.at);
                    self.down(t, 0)
                    self.ways.push(0);
                    x = kid(x, 0);
                    }
                .0
                0
                0
                0
                _ => return 0,
                _ if kind != TURN_ARGUMENT => return turn(TURN_ARGUMENT, at),
                a.code.sites.len() as u64,
                a.code.sites.push(Site::default()),
                BIG | STR => 1,
                CHAR => 0,
                CON => (aux(s[at]) % PAIR) as usize,
                false => None,
                if !is_ready(on) {
                let mut x = kid(t, k);
                let on = kid(t, self.at);
                let sure = matches!(self.ways[depth..], [k] if on == 1 && self.a.eval.carries(self.g, h, text(h), len(t) - 2, k - 1, &mut 512));
                NAT => usize::from(aux(s[at]) > 0),
                return 0;
                return DO_COPY;
                return DO_OPERATE;
                return if is_ready(kid(t, 0)) {
                return kind;
                return self.demand(x);
                return Some(kind);
                self.a.code.block().carried = 1 + u64::from(sure);
                self.any(t, &mut |p, k, x| (k > 0 && !is_atom(x)).then(|| p.value(x)))
                self.at = at;
                self.ways.push(k);
                true => p.among(x, wanted, seen),
                true if wanted(x) => Some(p.value(x)),
                turn(TURN_ARGUMENT, at - 1)
                turn(TURN_CALL, k)
                turn(TURN_CALL, n)
                turn(TURN_CALL, n)
                turn(TURN_ENTER, 0)
                turn(TURN_SELECT, 0)
                while self.is_successor(x) && !is_ready(kid(x, 0)) {
                {
                || !deep && is_small(a, g, cx, body, &mut { SMALL })
                || more
                || top(f) != 0
                }
                }
                } else if !stuck && is_recursion(self.g, h) && !(whole && recurs && tag(on) == FVAR)
                } else if !stuck && tag(on) == FVAR {
                } else {
                };
            &mut Words::default(),
            &mut |p, _, x| match p.is_live(x) && seen.insert(word(x)) {
            &|x| tag(x) != PROJ && !is_built(x) && (tired || outside.contains(&word(x))),
            (
            (fixed(t)..len(t)).for_each(|k| self.reach(kid(t, k), all));
            (it.remembered, it.dear, it.vain) = (true, it.dear || dear, (it.vain + 1).min(VAIN));
            )
            *self = State::default();
            .by_text
            .entry(key)
            .or_insert_with(|| (self.sites.len(), self.sites.push(Site::default())).0)
            .unwrap_or(self.last(DO_TAIL, DO_CALL))
            _ => return self.node(t),
            _ if is_atom(t) => return self.last(DO_RETURN, DO_FORCE),
            APP => {}
            GUESS << if it.met == it.next { 2 * it.lost } else { 0 }
            if !more && constant(k) {
            if constant(n) {
            if let Some(at) = (1..len(t)).find(|&k| top(kid(t, k)) == 0) {
            if let Some(k) = (1..len(t)).find(|&k| !is_ready(kid(t, k))) {
            if let Some(kind) =
            if let Some(kind) = f(self, k, kid(t, k)) {
            if self.at < len(t) {
            if top(s[at]) != 0 || !recurs_at(g, text(f), con) {
            it.made += 1;
            it.vain = (it.vain - GAIN as i32).max(-1024);
            let (h, depth, on) = (kid(t, 0), self.ways.len(), self.at);
            let (k, more) = eval::takes(text(f), n);
            let at = if kind == TURN_ARGUMENT { last / 8 } else { n };
            let Block { stuck, recurs, .. } = *self.a.code.block();
            let body = (0..k).fold(text(f), |t, _| kid(t, len(t) - 1));
            let con = match tag(s[at]) {
            let enters = std::mem::take(&mut a.code.block().enters);
            let Some(at) = n.checked_sub(1 + rule::indices(g, text(f))) else {
            None => DO_THUNK,
            None if (fixed(t)..len(t)).all(|k| is_atom(kid(t, k))) => DO_MAKE,
            None if self.is_successor(t) => DO_COUNT,
            PI | EXT | RECTY | TUPLETY | SUB | UNIV | DATA | RECORD
            PROJ => {
            return 0;
            return None;
            return self.call(t, false);
            return self.down(t, 0);
            self.at = 1 + rule::indices(self.g, text(h));
            self.node(t)
            self.reach(self.state, &mut outside);
            self.shared(t).unwrap_or(DO_THUNK)
            self.walked += outside.len();
            self.ways.pop();
            self.ways.push(k);
            Some(kind) => kind,
            t,
            t,
            tag(t),
            {
            {
            || (PRF..=COR).contains(&tag(t))
            || awaits_arguments(self.g, t)
            || former(r) == LAM);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if at > 0 && (at == n || is_ready(s[at])) {
            } else if constant(n) {
            } else if enters
            } else if len(t) == 3 {
            } else {
            } else {
            } else {
            },
            };
            };
        !is_atom(t) && !is_idle(self.a, self.g, self.cx, t)
        && !(tag(f) == PROJ && same(was, f))
        && !eval::in_place(text(kid(t, len(t) - decl::nc(d) + at)), c)
        && (0..decl::nc(rule::declaration(g, text(f)))).any(|at| recurs_at(g, text(f), at))
        && (is_closure(f) || tag(f) == LAM && top(f) == 0)
        && (len(f) == 2 && is_recursion(g, kid(f, 0)) || len(f) <= native::arity(g, kid(f, 0)))
        && (matches!(tag(r), NAT | CON | REC | BIG | TUPLE | CHAR | STR | FVAR)
        && (top(f) == 0 || first_turn(f) != 0)
        && eager
        && kind != TURN_ARGUMENT
        && kind != TURN_CALL
        && s.iter().fold(marks(f), |all, &v| all | marks(v)) == 0
        && tag(f) == APP
        )
        )
        );
        *self
        ..
        ..
        ..Block::default()
        ..Block::default()
        .blocks
        .filter(|it| !same(it.0, it.1))
        .fuel
        .is_none_or(|it| it.site != aux(row) as usize || std::mem::replace(&mut it.passed, true))
        .iter()
        .iter()
        .last_mut()
        .map(|it| top(it.0))
        .min()
        .rposition(|it| same(it.0, t))
        .saturating_sub(matches!(last as u8, TURN_ENTER | TURN_SELECT).into());
        .unwrap_or(rules.len())
        .unwrap_or(u64::MAX)
        // each case would get its own copy of all that waits for it
        _ => 0,
        _ => 0,
        _ => 0,
        _ => true,
        _ => {
        _ if n == 0 => 0,
        a,
        a.code.sites[site].size > LARGE,
        APP | PROJ => TURN_OPEN.into(),
        at: 0,
        carried,
        CASES => {
        CLO | WCLO | THE if !eval::inert(v) => TURN_ENTER.into(),
        cut(a) || fuel == 0 || steps > LONG && !stuck && !rests,
        cx,
        DEF if native::arity(g, f) == n => {
        DO_APPLY => {
        DO_COPY => eval::inert(kid(part, at)),
        DO_MAKE => is_built(part),
        DO_SWITCH => (site as u64) << 16 | steps.min(0xffff),
        DO_TAIL
        DO_THUNK => (a.code.site(part, 0) as u64) << 2 | carried,
        DO_THUNK => false,
        enters: matches!(head, LAM | LAMP),
        false if !needed && note & 3 != 0 && it.lost < 6 => {
        false if needed && (note & 3 != 0 || it.met < it.made.saturating_pow(3) / 64) => BET,
        false if note & 2 != 0 && regs.iter().all(|&v| top(v) == 0) => u64::MAX,
        for k in fixed(t)..if self.is_open(t) { len(t) } else { 0 } {
        former(kid(t, 0))
        found
        fuel,
        g,
        if !is_atom(t) && all.insert(word(t)) && self.is_live(t) {
        if !self.is_live(t) || (fixed(t)..len(t)).all(|k| is_atom(kid(t, k))) {
        if !self.sites.is_empty() {
        if !tired {
        if former(h) == CASES {
        if found {
        if is_built(t) && self.is_live(t)
        if kept {
        if recursion {
        if self.ways.is_empty() { last } else { other }
        is_plain(tag(t)) || is_closure(t) && !self.a.code.unshaped.contains(&word(kid(t, 0)))
        it.lost = (it.lost + 1).min(20);
        it.next = it.met + (1 << (2 * it.lost));
        kept
        kind = p.shared(kid(state, p.ways[0])).unwrap_or(DO_CALL);
        kind as usize + 8 * n
        LAM | LAMP => {
        let (h, whole) = (kid(t, 0), self.ways.is_empty());
        let found = looks && store::is_made(h, tag(t), aux(t), kids);
        let it = &mut a.code.sites[note as usize >> 2];
        let it = &mut self.sites[site as usize];
        let it = &mut self.sites[site as usize];
        let kept = dear || it.vain < VAIN || mix(0, now) % SAMPLE == 0;
        let key = mix(mix(word(kid(f, 1)), word(kid(f, 0))), args as u64);
        let looks = it.remembered && (it.vain < VAIN || it.dear && !last || mix(1, now) % 16 == 0);
        let mut outside = Words::from_iter([word(t)]);
        let row = globals::find(self.g, NAT, EXT_NAT);
        let tired = self.walked > 400;
        match self.parts(t) {
        match tag(t) {
        matches!(kind, DO_THUNK | DO_COPY),
        None
        p.demand(state)
        p.ways.truncate(1);
        recurs: head == CASES,
        rests,
        return 0;
        return false;
        return false;
        return matches!(
        return true;
        return turn(TURN_HEAD, 0);
        return turn(TURN_OPEN, 0);
        self.among(
        self.among(t, &|x| !is_function(x), &mut Words::default())
        self.any(
        self.any(t, &mut |p, _, x| (!is_atom(x)).then(|| p.value(x)))
        self.blocks.last_mut().expect("a block")
        self.demand(kid(t, k))
        self.entries = 0;
        self.parts(t).unwrap_or(self.last(DO_JUMP, DO_APPLY))
        self.ways.push(k);
        site,
        site,
        site,
        site: (note >> 16) as usize,
        stack(self.a);
        stack(self.a);
        stack(self.a);
        stack(self.a);
        state,
        steps + u64::from(kind != DO_FORCE),
        steps,
        steps,
        steps: note & 0xffff,
        stuck,
        stuck,
        t = kid(t, 0);
        t = kid(t, 0);
        tag(t)
        tag(t) == CON && !is_none(row) && aux(t) == aux(row) * PAIR + 1
        ty = kid(ty, usize::from(tag(ty) == PI));
        walked: 0,
        ways,
        ways: Vec::new(),
        {
        || a.code.effort > a.spent
        || a.code.unshaped.contains(&word(t))
        || fixed(f) != 2
        || len(f) + args == 2
        || len(f) + args > 256
        || top(t) != 0
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if !is_atom(h) {
        } else if is_function(h) {
        } else if native::arity(self.g, h) == len(t) - 1 {
        } else {
    !cut(a)
    !it.rests
    !matches!(tag(t), BVAR | CASES | BINDERS..) && !closed(t)
    #[inline(always)]
    #[inline(always)]
    (0..decl::nf(c)).any(|j| aux(decl::field(c, j)) != 0)
    (it.cold, it.forced) = (it.cold + 1, it.forced + 1);
    (it.fuel, it.turns) = (400, 0);
    (it.ways, it.steps, it.rests) = (
    );
    );
    *left = left.saturating_sub(u64::from(tag(t) != LAM));
    *left > 0 && (0..len(t)).all(|k| is_small(a, g, cx, kid(t, k), left))
    /// `rewrite` goes into it.
    /// as a call: some were remembered, a dear one too; how many more than paid off
    /// as a thunk: how often it was met, made and forced; the bets lost, and the meeting before which there is no other
    /// Before `t` is outlined, the work that it shares with the rest of the state becomes thunks.
    /// how often it was entered with no code, and how many instructions it has
    /// see `enters`
    /// the bets under way, which ask for no body that is still to come
    /// The callee's text keeps the functions, types and constants that it is given, but for what changes from turn to turn.
    /// the cases at which it begins have no constructor
    /// The first answer for a kid.
    /// The head form of `t` is needed.
    /// the instructions on the way to here, and since the last: the reductions left, and the turns taken
    /// the last instruction made nothing known
    /// the least `top` of what a rule changes
    /// the next makes an argument of a recursion (1), which every case needs (2)
    /// the next λ is entered whatever its size; a recursion that is the whole state is taken apart in place
    /// the nodes gone through in search of sharing; past a bound, all counts as shared
    /// the turns taken in making code
    /// the work that remembered calls stand for
    /// Whether to remember a call that may be worth it.
    a.code
    a.code.bets += 1;
    a.code.bets -= 1;
    a.code.block().carried = 0;
    a.code.block().ways.len() > 1
    a.code.block().ways.pop().unwrap_or(0)
    a.code.blocks.pop();
    a.code.blocks.push(Block {
    a.code.blocks.push(Block {
    a.code.covered += if worth { cost } else { 0 };
    a.code.effort += 1;
    a.code.entries += u64::from(eager);
    a.code.entries > WARM
    a.code.floor = rules
    a.code.seen.clear()
    a.code.sites[aux(row) as usize].forced += 1;
    a.code.sites[site].size += 1;
    a.code.unshaped.insert(word(t));
    a.spent.wrapping_sub(a.code.covered)
    a: &'a mut Advice,
    args > 0 || matches!(tag(t), APP | PROJ | LET | THE | CON | REC)
    at: usize,
    begin_trial(a, work).max(1)
    blocks: Vec<Block>,
    by_text: HashMap<u64, usize, BuildHasherDefault<Spread>>,
    carried: u64,
    cold: u64,
    covered: u64,
    cut(a) || a.code.recalls(h, site, t, kids, true, a.spent) || a.code.keeps(site, false, a.spent)
    cx: T,
    dear: bool,
    effort: u64,
    enters: bool,
    entries: u64,
    floor: u64,
    fn among(&mut self, t: T, wanted: &dyn Fn(T) -> bool, seen: &mut Words) -> Option<u8> {
    fn any(&mut self, t: T, f: &mut dyn FnMut(&mut Self, usize, T) -> Option<u8>) -> Option<u8> {
    fn block(&mut self) -> &mut Block {
    fn call(&mut self, t: T, recursion: bool) -> u8 {
    fn demand(&mut self, t: T) -> u8 {
    fn down(&mut self, t: T, k: usize) -> u8 {
    fn is_live(&mut self, t: T) -> bool {
    fn is_open(&self, t: T) -> bool {
    fn is_successor(&self, t: T) -> bool {
    fn keeps(&mut self, site: u64, dear: bool, now: u64) -> bool {
    fn last(&self, last: u8, other: u8) -> u8 {
    fn node(&mut self, t: T) -> u8 {
    fn parts(&mut self, t: T) -> Option<u8> {
    fn reach(&mut self, t: T, all: &mut Words) {
    fn recalls(&mut self, h: &Heap, site: u64, t: T, kids: &[T], last: bool, now: u64) -> bool {
    fn shared(&mut self, t: T) -> Option<u8> {
    fn site(&mut self, f: T, args: usize) -> usize {
    fn value(&mut self, t: T) -> u8 {
    forced.into()
    forced: u64,
    former(f) == CASES
    fuel: u32,
    g: &'a G,
    held.iter().position(|&it| same(it, t)).unwrap_or(0)
    if !won && !cut(a) {
    if closed(t) || tag(t) == BVAR || is_idle(a, g, cx, t) {
    if it.cold % HOT != 0
    if it.fuel == 0 || cut(a) {
    if kind != TURN_HEAD
    if kind == DO_SWITCH && large && !p.ways.is_empty() {
    if n > 0
    if tag(t) != APP || len(t) != 2 || !is_recursion(g, kid(t, 0)) {
    if tag(t) != DEF {
    it.fuel = it
    it.met += 1;
    it.stuck &= kind != DO_APPLY;
    it.turns += 1;
    kids.iter().enumerate().all(|(k, &it)| same(it, kid(t, k)))
    kind
    let (kind, n, turn) = ((last % 8) as u8, s.len(), |kind: u8, n: usize| {
    let (large, over) = (
    let (site, mut t) = (a.code.site(f, args), kid(f, 0));
    let (site, t) = (a.code.site(f, args), kid(f, 0));
    let Block {
    let Block {
    let c = decl::con(d, at);
    let cases = text(kid(t, 0));
    let constant = |k: usize| top(f) == 0 && s[n - k..].iter().all(|&v| top(v) == 0);
    let cost = begin_call(a).wrapping_sub(began);
    let d = rule::declaration(g, t);
    let deep = it.turns > 400;
    let entry = globals::find(g, DEF, aux(t));
    let head = if tag(t) == APP {
    let it = &mut a.code.sites[note as usize >> 2];
    let it = &mut a.code.sites[site];
    let it = a.code.block();
    let it = a.code.block();
    let it = a.code.block();
    let motive = text(kid(cases, 1 + decl::np(rule::declaration(g, cases))));
    let mut kind = if over && matches!(former(state), APP | PROJ) && top(state) != 0 {
    let mut p = Plan {
    let mut ty = kid(entry, 0);
    let needed = it.made >= 16 && 4 * it.forced >= 3 * it.made;
    let note = aux(kid(switch, 2));
    let p = u128::from(h ^ w) * 0x9E37_79B9_7F4A_7C15;
    let ways = [p.at].into_iter().chain(p.ways.into_iter().rev()).collect();
    let won = end_trial(a, outer)
    let work = match it.met < it.next {
    let worth = cost >= CHEAP && !cut(a) && a.code.keeps(site, cost >= DEAR, a.spent);
    lost: u32,
    made: u64,
    match former(f) {
    match kind {
    match kind {
    match tag(v) {
    matches!(former(t), LAM | LAMP | CASES)
    matches!(kind, DO_CALL | DO_THUNK | DO_TAIL)
    matches!(tag(t), CON | REC | TUPLE) || is_function(t)
    met: u64,
    next: u64,
    p as u64 ^ (p >> 64) as u64
    passed: bool,
    pub bets: u32,
    pub fn begin_task(&mut self) {
    recurs: bool,
    remembered: bool,
    rests: bool,
    rules
    seen: Words,
    site as u64
    site: usize,
    sites: Vec<Site>,
    size: u64,
    stack(a);
    state: T,
    steps: u64,
    stuck: bool,
    tag(motive) == LAM && tag(kid(motive, 0)) == PI
    tag(ty) == UNIV || native::binding(g, t) == 0 && door::is_shut(a, cx, entry)
    tick(a, 1) || a.code.recalls(h, site, t, kids, false, a.spent)
    tick(a, registers as u64 / 4 + 1);
    top(t) != 0 && a.code.seen.insert(word(t))
    top(t) < a.code.floor
    top(t) == 0 || tag(t) == FVAR
    top(t) == 0 || tag(t) == FVAR && aux(kid(t, 0)) == 1
    turns: u32,
    unshaped: Words,
    vain: i32,
    walked: usize,
    ways: Vec<usize>,
    ways: Vec<usize>,
    while is_closure(t) {
    while is_closure(t) || matches!(tag(t), LAM | APP) {
    while matches!(tag(ty), PI | SUB) {
    won
    worth
    {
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
    }
    }
    } = *a.code.block();
    } = *a.code.block();
    } else {
    } else {
    });
    });
    });
    };
    };
    };
    };
#[derive(Default)]
#[derive(Default)]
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
// Copyright 2026 Anthropic PBC
// Entries.
// Instructions.
// Runs.
// SPDX-License-Identifier: Apache-2.0
// States.
// Turns.
//! What gets code, what is put in place in it, and which calls are remembered.
/// A block that is being made.
/// A body of fewer nodes is put in place of its call.
/// A call of less work is never remembered.
/// A hypothesis that is a function. It is made as eval.rs makes it, which then joins it with its arguments in one call.
/// A task makes code once it has entered so many texts for their head forms.
/// A thunk is forced at once, as a trial, if most of its like were forced later (ever fewer are still left, to tell);
/// A type, or a call of what is sealed: likely never to be forced, and cheap if it is.
/// After so many calls of a text were remembered in vain, only the dear ones are, and a sample.
/// After the turn `last` has taken the head from `was` to `f`. 0 is none.
/// an argument of a recursion also if that is cheap, so that no chain grows in it. The answer is for `end_bet`, or 0.
/// Each function answers with the kind of the next instruction, and leaves the way to its part.
/// Not if this is the state of the block that is being made, which has come to be a constant.
/// One of this much always is.
/// So many calls are worth remembering for one that is found again.
/// So many entries make a text worth it.
/// The call is the node `t` with these kids.
/// The instruction's result is a head form.
/// The instructions on one way through an entry.
/// The method for this constructor may go on to a hypothesis.
/// The same with no sign that the value is needed.
/// The work that a bet may take.
/// The work that no remembered call stands for.
/// Those of a whole entry, past which cases are kept from multiplying.
/// What a task has seen of a text.
/// Where that fails, one in so many still is.
/// Whether a call in the last place is made as a node.
/// Whether the block is worth keeping.
/// Whether the head form stands for the thunk.
/// Whether the text has no more nodes that do something than are left.
/// Whether to remember it.
const BET: u64 = 1024;
const CHEAP: u64 = 12;
const DEAR: u64 = 160;
const GAIN: u64 = 2;
const GUESS: u64 = 48;
const HOT: u64 = 16;
const LARGE: u64 = 1000;
const LONG: u64 = 200;
const SAMPLE: u64 = 128;
const SMALL: u64 = 40;
const VAIN: i32 = 32;
const WARM: u64 = 1 << 15;
fn awaits_arguments(g: &G, t: T) -> bool {
fn is_atom(t: T) -> bool {
fn is_built(t: T) -> bool {
fn is_function(t: T) -> bool {
fn is_idle(a: &mut Advice, g: &G, cx: T, mut t: T) -> bool {
fn is_ready(t: T) -> bool {
fn is_recursion(g: &G, f: T) -> bool {
fn is_small(a: &mut Advice, g: &G, cx: T, t: T, left: &mut u64) -> bool {
fn mix(h: u64, w: u64) -> u64 {
fn recurs_at(g: &G, t: T, at: usize) -> bool {
impl Plan<'_> {
impl State {
pub fn begin_bet(a: &mut Advice, note: u64, regs: &Vec<T>) -> u64 {
pub fn begin_branch(a: &mut Advice, switch: T, stuck: bool) {
pub fn begin_call(a: &mut Advice) -> u64 {
pub fn begin_entry(a: &mut Advice, f: T, args: usize) -> u64 {
pub fn begin_rewrite(a: &mut Advice, rules: &Vec<(T, T)>) {
pub fn begin_walk(a: &mut Advice) {
pub fn end_bet(a: &mut Advice, note: u64, outer: u64, r: T) -> bool {
pub fn end_block(a: &mut Advice) -> bool {
pub fn end_call(a: &mut Advice, site: u64, began: u64) -> bool {
pub fn enters(a: &mut Advice, row: T) -> bool {
pub fn first_turn(v: T) -> usize {
pub fn forces(kind: u8, part: T, at: usize) -> bool {
pub fn found_unshaped(a: &mut Advice, t: T) {
pub fn goes_down(a: &mut Advice) -> bool {
pub fn is_hot(a: &mut Advice, f: T, args: usize) -> bool {
pub fn is_new(a: &mut Advice, t: T) -> bool {
pub fn is_outlined(kind: u8) -> bool {
pub fn is_remembered(a: &mut Advice, h: &Heap, site: u64, t: T, kids: &Vec<T>) -> bool {
pub fn is_untouched(a: &Advice, t: T) -> bool {
pub fn is_warm(a: &mut Advice, eager: bool, f: T, s: &Vec<T>) -> bool {
pub fn layered(t: T) -> bool {
pub fn may_move(a: &mut Advice) -> bool {
pub fn next_turn(a: &mut Advice, g: &G, cx: T, last: usize, was: T, f: T, s: &Vec<T>) -> usize {
pub fn note(forced: bool) -> u64 {
pub fn noted(a: &mut Advice, kind: u8, part: T) -> u64 {
pub fn pauses(a: &mut Advice, h: &Heap, site: u64, t: T, kids: &Vec<T>) -> bool {
pub fn place_of(held: &Vec<T>, t: T) -> usize {
pub fn plan(a: &mut Advice, g: &G, cx: T, state: T) -> u8 {
pub fn ran(a: &mut Advice, registers: usize) {
pub fn rule_for(rules: &Vec<(T, T)>, t: T) -> usize {
pub fn unchanged(t: T, kids: &Vec<T>) -> bool {
pub fn way(a: &mut Advice) -> usize {
pub struct State {
struct Block {
struct Plan<'a> {
struct Site {
type Words = HashSet<u64, BuildHasherDefault<Spread>>;
use crate::rewrite::{fixed, is_plain};
use crate::{decl, globals, iota as rule, native};
use std::collections::HashSet;
use store::{Heap, word};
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
