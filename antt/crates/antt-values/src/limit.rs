






































































                (self.left + n, self.work + n, self.forgiven + n);
                assert_eq!(account(steps, beside), account(1 << 30, beside));
                let before = m.apart();
                m = m.beside(steps);
                m.back(before);
                m.tick(1000);
                self.beside = self.charged / 5 * 2;
                self.charged += n;
                self.run_out(0)
            (self.left, self.work) = (self.left - taken, self.work - taken);
            (self.left, self.work, self.forgiven) =
            (self.slack, self.narrowed.0) = (past, self.narrowed.0 + 1);
            (self.slack, self.tolled) = (self.slack - free, self.tolled + free + taken);
            (self.slack, self.tolled) = (u64::MAX, 0);
            ..Meter::default()
            ..self.beside(FOR_ALL)
            ..self.beside_with(FOR_ALL + more)
            .div_ceil(A_STEP)
            .saturating_sub(less)
            .unwrap_or_else(|it| std::panic::resume_unwind(it))
            0
            [allowed, tried, m.spent()]
            apart(&mut m);
            apart(&mut m);
            before: nearest.then_some(before),
            due,
            due: WEIGH,
            false => self.charge(n.saturating_mul(A_STEP)),
            false => {
            floor.saturating_add(MARGIN)
            floor: self.floor,
            for steps in [u64::MAX / A_STEP - 1, u64::MAX / A_STEP + 1, u64::MAX] {
            for_all: true,
            if beside {
            if free + taken < n {
            inside.min(slack)
            kept,
            left: work - self.spent(),
            let allowance = m.narrow(100);
            let allowed = m.left();
            let apart = |m: &mut Meter| {
            let aside = m.set_aside(100);
            let free = n.min(self.slack);
            let mut m = Meter::default();
            let n = (self.walked / 5 * 3).min(u64::MAX - self.work);
            let taken = (n - free).min(self.left);
            let tried = m.left();
            limit(Limit::Nesting)
            limit(Limit::Stack)
            limit(self.kind())
            limit,
            Limit::ForAll
            Limit::Steps
            m.begin(steps, 0);
            m.take_back(aside);
            m.walk(1000);
            m.widen(allowance);
            nested: (0, u32::MAX),
            None => self.run_out(n),
            return false;
            self.due = done + WEIGH;
            self.forgive();
            self.left.saturating_sub(work),
            self.most = self.most.max(self.own());
            self.narrowed.1
            self.narrowed.1 += taken;
            self.run_out(0)
            self.walked %= 5;
            self.walked = 0;
            Some(left) => self.left = left,
            true => self.beside += n.saturating_mul(A_STEP),
            true => self.tick(n),
            whole: work,
            work,
            work.saturating_sub(self.left),
            }
            }
            }
            }
            };
        (self.aside, self.nested.0)
        (self.beside, self.charged) = (0, 0);
        (self.counted()).saturating_sub(self.whole.saturating_sub(self.limit))
        (self.forgiven, self.walked, self.most) = (0, 0, 0);
        (self.largest.0 / A_STEP > steps.min(MOST / A_STEP)).then_some(self.largest.1)
        (self.left, self.apart) = (self.work - spent, self.work);
        (self.left, self.aside) = (self.left + (self.aside - aside), aside);
        (self.left, self.aside) = (self.left + aside, self.aside - aside);
        (self.left, self.aside) = (self.left - more, self.aside + more);
        (self.left, self.aside) = (self.work - spent - aside, aside);
        (self.left, self.aside, self.unspent, self.apart) = (self.work, 0, 0, 0);
        (self.left, self.work) = (self.left + it.kept + back, self.work + it.kept + back);
        (self.left, self.work) = (self.left - kept, self.work - kept);
        (self.narrowed, self.due, self.rent) = ((0, 0), WEIGH, 0);
        (self.nested, self.largest) = ((0, u32::MAX), (0, 0));
        (self.slack, self.narrowed.1) = (slack.saturating_sub(back), self.narrowed.1 - back);
        (self.slack, self.tolled) = (u64::MAX, 0);
        (self.spent() + self.beside)
        (self.trials, self.reader_met) = (0, None);
        (self.unspent, self.unpaid) = (std::mem::take(&mut self.left), asked);
        (self.whole, self.limit) = (self.work, self.work);
        (self.work, self.all_counts) = (steps.saturating_mul(A_STEP).min(MOST), false);
        (self.work, self.whole) = (spent.saturating_add(limit), before[3].saturating_add(limit));
        );
        *it.downcast()
        // (with no limit nothing is forgiven: walks of items are priced so)
        Allowance {
        assert_eq!(beside.spent(), 7);
        assert_eq!(caught(|| beside.tick(1)), Err(Limit::Steps));
        assert_eq!(caught(|| charged.look()), Err(Limit::ForAll));
        assert_eq!(caught(|| for_all.tick(1)), Err(Limit::ForAll));
        assert_eq!(m.own_steps(), 1000 / A_STEP);
        before
        beside.tick(10 * A_STEP + 3);
        charged.charge(3 * FOR_ALL);
        due
        for beside in [false, true] {
        for_all.tick(FOR_ALL);
        if due {
        if nearest {
        if self.aside != 0 {
        if self.for_all {
        if self.is_past_the_limit() {
        if self.limit == MOST && self.narrowed.0 == 0 {
        if self.narrowed.0 == 0 {
        if self.narrowed.0 > 0 {
        if self.nested.0 > self.nested.1 {
        if self.walked >= 320 {
        if stack_address() < self.floor {
        it.kept > 0 || inside > 0
        let (kept, past) = (
        let account = |steps: u64, beside: bool| {
        let back = if self.narrowed.0 == 0 {
        let before = [self.left, self.aside, self.whole, self.counted()];
        let before = [self.slack, self.narrowed.1, self.tolled];
        let done = self.spent() + self.beside;
        let due = done >= self.due;
        let due = u64::MAX;
        let inside = self.narrowed.1 - taken;
        let less = self.forgiven + (3 * self.walked).div_ceil(5);
        let limit = limit.min(MOST);
        let more = part.map_or(0, |bytes| FOR_ALL + 64 * bytes as u64);
        let more = self.left.saturating_sub(work);
        let most = (self.nested.1).min(self.nested.0.saturating_add(more.saturating_mul(3)));
        let mut beside = task.beside(3);
        let mut charged = task.for_all(None);
        let mut for_all = task.for_all(None);
        let mut m = Meter::default();
        let mut task = Meter::default();
        let nearest = work != u64::MAX && (kept > 0 || self.narrowed.0 == 0 || past < self.slack);
        let slack = slack.saturating_sub(self.tolled - tolled - inside);
        let Some([slack, taken, tolled]) = it.before else {
        let spent = self.spent();
        let spent = self.spent();
        let work = self.spent().saturating_add(limit);
        limit(Limit::Bytes)
        limit(self.kind())
        m.begin(u64::MAX, 0);
        m.walk(1000);
        match self.all_counts {
        match self.all_counts {
        match self.left.checked_sub(n) {
        Meter {
        Meter {
        Meter {
        more
        self.apart();
        self.apart_with(self.limit)
        self.aside = 0;
        self.aside == 0 && (self.narrowed.0 == 0 || self.slack > 0 || self.work == self.apart)
        self.aside == 0 && self.narrowed.0 <= allowances
        self.beside
        self.beside_with(self.limit.saturating_add(more))
        self.counted() > self.whole
        self.floor = if floor == 0 {
        self.floor.saturating_sub(MARGIN)
        self.largest = self.largest.max((asked, self.steps()));
        self.left
        self.look();
        self.most = self.most.max(self.own());
        self.most = self.most.max(self.own().min(self.limit));
        self.narrowed.0
        self.narrowed.0 -= 1;
        self.nested.0 + 3 * more <= self.nested.1
        self.nested.0 += 3;
        self.nested.0 -= 3;
        self.nested.0 = nested;
        self.nested.0 = self.nested.0.wrapping_add_signed(-given);
        self.nested.1 = most.saturating_mul(3);
        self.own().div_ceil(A_STEP)
        self.own().max(self.most).div_ceil(A_STEP)
        self.rent += n;
        self.reset();
        self.spent() + self.beside + self.rent - self.forgiven
        self.steps().saturating_sub(self.unspent / A_STEP)
        self.tick(n);
        self.tick(n.saturating_mul(A_STEP));
        self.tolled
        self.trials += 1;
        self.trials -= 1;
        self.walked += if self.all_counts { 0 } else { n };
        self.whole = whole.saturating_add(self.counted().saturating_sub(done));
        self.work - self.left - self.aside
        self.work = spent.saturating_add(left + aside);
        stack_address().saturating_sub(self.floor) >= bytes
        std::mem::replace(&mut self.due, due)
        std::mem::replace(&mut self.nested.1, most) / 3
        task.begin(10, 0);
        task.tick(7);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if self.narrowed.0 == 0 && self.trials == 0 {
        } else {
        } else {
        } else {
        };
        };
        };
        };
    #[cold]
    #[cold]
    #[cold]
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
    #[test]
    #[test]
    // (address: of the stack, for its floor)
    /// `floor`: the lowest address of the stack that may be used; 0 if there is none.
    /// `work` as the last piece of work apart began
    /// A bound on how deep computations nest, which is met at the same place in every build.
    /// A numeral or a text would be too wide to be held. A trial has failed, at the price of its allowance.
    /// A price for depth: it shortens the allowances that are running, and does not count toward the limit.
    /// After work that was cut short: trials that began since the mark are over.
    /// all tolls since the outermost allowance began
    /// allowance is running.
    /// As `begin` was told it.
    /// Asked by every function that recurses.
    /// Begins a trial of so much work, and gives what is set aside for it: 0 if no more than that is left anyway.
    /// by how much the nearest allowance is larger than `left`: tolls are taken from this first
    /// Charges for memory that is held. How much is free turns on the limit, so only the limit goes by this.
    /// Ends the allowance. If the work ran out: whether it met this allowance, and neither one around it nor the limit.
    /// from so much of it on the tables are weighed again
    /// Gives the count at which it was due.
    /// how many allowances are running, and the tolls that were taken from `left`, which go back when the last one ends
    /// how many trials are running
    /// It is looked at by `Machine::deeper`.
    /// its limit is `FOR_ALL`, which is no limit of steps
    /// no limit of the wire: `Meter::for_all`
    /// no limit of the wire: `Meter::nests_at_most`
    /// No more than so much deeper from here, until the bound that comes back is set again.
    /// No more than so much work and tolls until `widen`.
    /// No trial is running, and no more allowances than these.
    /// of which two fifths count, since a step of evaluation is told as more than one
    /// One that watches the same stack, goes on from the same time, counts for no task, and has this task's limit and so much more.
    /// So many bytes of stack are left.
    /// So many in the wire's unit, toward the limit and toward no allowance.
    /// So many in the wire's unit.
    /// such work since then
    /// That account is made now.
    /// the largest charge that did, and the steps before it
    /// the limit that work for a reader has met
    /// the most that has counted toward the limit before that, or in work that was done apart
    /// the price of memory that is held, which counts toward the limit alone
    /// The same again, of the next such piece of work.
    /// The same in the wire's unit.
    /// The same with a limit of its own. `part`: the bytes of a declaration that is taken in, which has more room, as in the kernel.
    /// The same with another limit.
    /// The same, by which nothing is weighed.
    /// The steps before one charge of more than so many steps, if there was one.
    /// The steps before the charge that met the limit.
    /// three times the computations that are under way, one inside the other, and as may be
    /// Toward the limit of the work in hand.
    /// What `toll` has taken from the allowances that are running.
    /// What follows has the limit to itself, until `back`.
    /// What is left goes by the limit, and by no trial or allowance.
    /// What the argument of an operation opens counts two thirds: so many thirds are given, and taken back.
    /// What was left is spent, so that no trial fails for nothing.
    /// what was left when a charge last asked for more, and that charge
    /// Whether so many more computations may nest.
    /// Without what was done apart.
    /// Work beside evaluation (rules, terms, contexts), which counts toward the limit and toward no allowance; all that may be done.
    /// work beside evaluation counts toward allowances too
    /// Work that is no evaluation and counts toward allowances. Toward the limit it counts as work beside does, from when no
    /// work that is not to be spent until a trial ends
    /// work that turned out to be no evaluation, as far as it was counted as such
    apart: u64,
    aside: u64,
    before: Option<[u64; 3]>,
    beside: u64,
    Body = 4,
    Bytes = 0,
    charged: u64,
    done.map_err(|it| {
    due: u64,
    floor: usize,
    fn beside_with(&self, limit: u64) -> Meter {
    fn counted(&self) -> u64 {
    fn kind(&self) -> Limit {
    fn own(&self) -> u64 {
    fn run_out(&mut self, asked: u64) -> ! {
    fn work_apart_is_counted_alike_under_the_largest_limits() {
    fn work_for_no_task_has_a_limit() {
    for_all: bool,
    ForAll = 9,
    forgiven: u64,
    Ids = 6,
    if ok { Ok(()) } else { Err(No(kind)) }
    kept: u64,
    largest: (u64, u64),
    left: u64,
    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(work));
    let x = 0u8;
    limit: u64,
    Memory = 7,
    most: u64,
    narrowed: (u32, u64),
    nested: (u32, u32),
    Nesting = 8,
    place.try_into().unwrap_or_else(|_| limit(Limit::Rows))
    pub all_counts: bool,
    pub fn allowances(&self) -> u32 {
    pub fn anew(&mut self) {
    pub fn apart(&mut self) -> [u64; 4] {
    pub fn back(&mut self, [left, aside, whole, done]: [u64; 4]) {
    pub fn back_to(&mut self, (aside, nested): (u64, u32)) {
    pub fn before_a_charge_over(&self, steps: u64) -> Option<u64> {
    pub fn begin(&mut self, steps: u64, floor: usize) {
    pub fn beside(&self, more: u64) -> Meter {
    pub fn charge(&mut self, n: u64) {
    pub fn enters(&mut self) {
    pub fn floor(&self) -> usize {
    pub fn forgive(&mut self) {
    pub fn is_past_the_limit(&self) -> bool {
    pub fn leaves(&mut self) {
    pub fn left(&self) -> u64 {
    pub fn look(&self) {
    pub fn mark(&self) -> (u64, u32) {
    pub fn may_nest(&self, more: u32) -> bool {
    pub fn narrow(&mut self, work: u64) -> Allowance {
    pub fn nests_at_most(&mut self, most: u32) {
    pub fn probe(&self) {
    pub fn reset(&mut self) {
    pub fn set_aside(&mut self, work: u64) -> u64 {
    pub fn spent(&self) -> u64 {
    pub fn steps(&self) -> u64 {
    pub fn steps_before_the_stop(&self) -> u64 {
    pub fn take_back(&mut self, aside: u64) {
    pub fn tick(&mut self, n: u64) {
    pub fn tick_steps(&mut self, n: u64) {
    pub fn tolls(&self) -> u64 {
    pub fn too_wide(&mut self) -> ! {
    pub fn walk(&mut self, n: u64) {
    pub fn widen(&mut self, it: Allowance) -> bool {
    pub fn work_beside(&self) -> u64 {
    pub(crate) fn apart_with(&mut self, limit: u64) -> [u64; 4] {
    pub(crate) fn for_all(&self, part: Option<usize>) -> Meter {
    pub(crate) fn for_nothing(&self) -> Meter {
    pub(crate) fn has_only_the_limit(&self) -> bool {
    pub(crate) fn has_room(&self, bytes: usize) -> bool {
    pub(crate) fn is_due(&mut self) -> bool {
    pub(crate) fn nests_no_more_than(&mut self, more: u32) -> u32 {
    pub(crate) fn own_steps(&self) -> u64 {
    pub(crate) fn ran_out_under(&self, allowances: u32) -> bool {
    pub(crate) fn rent(&mut self, n: u64) {
    pub(crate) fn steps_beside(&mut self, n: u64) {
    pub(crate) fn steps_with_the_rent(&self) -> u64 {
    pub(crate) fn thirds(&mut self, given: i32) {
    pub(crate) fn toll(&mut self, n: u64) {
    pub(crate) fn weighs_at(&mut self, due: u64) -> u64 {
    pub(crate) reader_met: Option<Limit>,
    pub(crate) unpaid: u64,
    rent: u64,
    Rows = 5,
    slack: u64,
    Stack = 1,
    std::panic::resume_unwind(Box::new(kind))
    std::ptr::from_ref(&x).addr()
    Steps = 2,
    tolled: u64,
    trials: u32,
    unspent: u64,
    use super::*;
    walked: u64,
    whole: u64,
    work: u64,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[inline(always)]
#[inline(never)]
#[inline]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! How work ends short of its result: a refusal is a value, a limit unwinds to whoever catches it.
/// A place in a list, which is kept in 32 bits.
/// A refusal, with its kind for people.
/// Counts a task's work and watches the thread's stack.
/// For what no machine catches: its making, and the start of its task.
/// No limit is larger, in units of work. The account has to hold more: work apart, given back or forgiven is added, and shares are told in hundredths.
/// So many units of work are one step of the wire.
/// The stack that is left unused above the floor, for what runs between two probes.
/// The work between two weighings of the tables.
/// The work that may go into what is made once for all tasks. It is the same for each, since any may come first.
/// What `narrow` has kept back; and, if this allowance is the tightest that runs, the slack and the tolls as they were.
/// What unwinds when a limit is met; in the order of the wire.
/// Yes if `ok`, else the refusal `kind`.
const FOR_ALL: u64 = 1 << 24;
const MARGIN: usize = 1 << 18;
const MOST: u64 = 1 << 56;
const WEIGH: u64 = 1 << 16;
impl Meter {
mod tests {
pub enum Limit {
pub fn caught<T>(work: impl FnOnce() -> T) -> Result<T, Limit> {
pub fn limit(kind: Limit) -> ! {
pub fn narrow(place: usize) -> u32 {
pub fn stack_address() -> usize {
pub fn want(ok: bool, kind: &'static str) -> Res {
pub struct Allowance {
pub struct Meter {
pub struct No(pub &'static str);
pub type Res<T = ()> = Result<T, No>;
pub(crate) const A_STEP: u64 = 5;
}
}
}
}
}
}
}
}
}
}
