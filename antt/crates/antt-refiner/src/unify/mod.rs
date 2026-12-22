












































                    && !names(c, spine.id))
                    && spine.next(c).is_none()
                    cases::invert(c, j, now[k], [now[1 - k], j.met[1 - k]], left)
                && let Some(Said::Again(a, b)) =
                && s.next(c).is_none()
                && solve::repeats(c, s, j.cx.depth)
                Answer::Differs
                c.premise(j.cx, Val::NONE, a, b);
                el.m.conv(pair.depth as usize, ty, a, b)
                it => it == AtMostOne,
                let [ty, a, b] = sides(pair).map(|v| el.m.subst(v, s));
                let fixed = el.m.cof_eq(Val::dim(l), el.m.at_level(cx.env, l));
                One => stage < Stage::Last && c.only_element(depth, ty).is_none(),
                return Said::Again(j.a, j.b);
                return Said::Is(true);
                self.site().clone(),
                self.unifier.whole.expect("a comparison"),
                self.unifier.why = why;
                solve::out(c, j, spine, j.met[1 - k], free)
                there = el.m.cof_and(there, fixed);
                || c.host.role(spine.id) == Role::Hole
            && !(cases && eliminated(c, now[1 - k]))
            && (c.open_in(now[k]) == Open::Nothing
            && bare(y)
            && let Some(said) = solve::both_out(c, j, [x, y])
            (&one[..], &other[..])
            (now.iter()).for_each(|&v| c.every_open(v, &mut Default::default(), &mut open));
            (one, other) = ([l], [m]);
            (self.unifier.calls).push((Pair { depth, a, b, ..of }, site));
            (terms.levels(ls), terms.levels(ms))
            (terms.levels(ls), terms.levels(ms))
            );
            .copied()
            .into_iter()
            .last()
            .map(|it| (it.0, it.1.cx.k, it.1.face)),
            .unwrap_or(self.head)
            // (a premise has solved or pruned something, so the sides are to be looked at anew)
            // (the part that tells it may tell more)
            _ => continue,
            _ => None,
            _ if c.moves() != before => return Said::Again(j.met[0], j.met[1]),
            _ if spines[1 - k].as_ref().is_some_and(|s| s.id == spine.id) => continue,
            a,
            a: it.a,
            applied,
            b,
            b: it.b,
            c.every_open(now[k], &mut Default::default(), &mut open);
            c.host.audit_what_is_left(j.cx.depth, [ty, j.a, j.b]);
            c.host.differ_at_small_cost(j.cx.depth, [ty, j.a, j.b])
            c.note(conv::On::Blank(x.id));
            Compared::Differs(why) => {
            Compared::Held => Answer::Holds,
            Compared::Waits => Answer::Waits,
            continue;
            continue;
            continue;
            conv::On::Blank(b) => self.m.solution(b).is_none(),
            depth: cx.depth(),
            depth: it.depth,
            el.m.clauses(there).all(|s| {
            false => Blocked::NotInvertible,
            false => self.park_soon(Problem::Pair(pair)),
            first.unwrap_or(if r.atom().is_none() { r } else { Val::dim(l) }),
            for &l in &dims {
            frames,
            frames.push(v);
            head: v,
            id,
            if c.as_they_stand(j) {
            if let Some(k) = (0..2).find(open).filter(|_| left > 0 && !c.is_cut())
            if role[0] == Some(Role::Free) && solve::intersect(c, j) {
            it => self.m.is_open(it),
            let (depth, ty) = (c.row(b).cx.depth, c.row(b).ty);
            let (now, on) = ([j.a, j.b], [j.a, j.b].map(|v| c.blocker(v)));
            let (of, site) = (
            let found = solve::invert(c, spine, j.cx.depth, stage);
            let left = until.saturating_sub(c.meter.spent());
            let mut open = Vec::new();
            let mut there = el.m.cof_and(known, face);
            let open = |k: &usize| wanted.is_some() && [on[*k], on[1 - k]] == [wanted, None];
            let pair = el.unifier.wholes[part.more as usize - 1];
            let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
            let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
            let ty = c.type_of_pair(j);
            let ty = c.type_of_pair(j)?;
            let wanted = c.host.unifier.looked.filter(|&b| c.is_wanted(b));
            let z = m.fresh_for(m.part(v, 2));
            m.app(m.part(v, 2), Val::dim(z))
            match c.is_read(depth, ty) {
            more: 0,
            more: whole(self),
            None => Blocked::UnderFace(self.show(self.site().cx, Val::TOP)),
            None if free => solve::solve(c, j, spine, [j.met[1 - k], now[1 - k]]),
            open.contains(&Ok(hole))
            return (c.is_read(j.cx.depth, ty) == conv::Reads::One).then_some(Said::Is(true));
            return None;
            return Said::Waits(word(Blocked::FlexFlex));
            return said;
            return Some(Said::Again(j.met[0], j.met[1]));
            return true;
            Role::Hole => Some(Blocked::Hole),
            Role::StandIn => Some(Blocked::TermWaits),
            role[1 - k] == Some(Role::Free)
            self.unifier.failed = Some(no);
            Some(&why) => why,
            Some(false)
            Some(Kind::OutS) if spine.frames.len() == spine.applied + 1 => {
            stage < Stage::Last && found.is_err_and(|why| why == word(Blocked::NotAPattern))
            Tried::Refused(why) => refused = refused.or(Some(why)),
            Tried::Said(said) => return said,
            Tried::Waits(why) => waits = waits.or(Some(why)),
            true => Blocked::StuckElimination,
            true => El::park(self, Problem::Pair(pair), &all, why),
            ty,
            ty.is_some_and(|ty| matches!(c.is_read(j.cx.depth, ty), One | AtMostOne))
            ty: it.ty.some(),
            v = m.part(v, 0);
            Val::dim(l),
            view => matches!(view, View::Kan(_) | View::OutS(_) | View::Cube(_)),
            View::Rigid(d, ..) => c.is_op(d),
            waits = waits.or(Some(word(Blocked::FlexFlex)));
            whole(self);
            {
            }
            }
            }
            }
            }
            }
            }
            })
        && x.id == y.id
        (el.m.blocker(v)).is_some_and(|b| el.hangs_on_a_hole(On::Blank(b)))
        (Node::Data(d, s, ls), Node::Data(e, r, ms)) if (d, s) == (e, r) => {
        (Node::Record(d, ls), Node::Record(e, ms)) if d == e => {
        (Node::Type(l), Node::Type(m)) => {
        (t, u) = (x, y);
        );
        .each_ref()
        .filter(|_| on.contains(&None))?;
        .flatten()
        .for_each(|&b| c.note(conv::On::Blank(b)));
        .iter()
        .map(|s| s.as_ref().map(|s| c.host.role(s.id)));
        .position(Option::is_some)
        // (against a hole no field is solved, but in an entry)
        // (against the same field of another value, what is read later may solve it whole)
        // (another blank that repeats a variable has no head to give, and what is read later may say more)
        // (at a type with one element the pair would hold, and tell nothing)
        // (beside a hole it matters only whether it comes to that hole)
        // (one that was given up wakes nothing)
        // (the yes passed over a blank at a type with one element: if that is not given the element, it may take the other side)
        // (what names no blank comes to no blank; its head form is wanted only to be held against what the other is stuck in)
        // (what other text has asked says nothing of these dimensions)
        // (where it stands at a term, its fields would stand there too, so that it helps other pairs at most)
        [Some(x), Some(y)] => usize::from(y.id > x.id),
        _ => 0,
        _ => false,
        _ => return false,
        _ => return true,
        answer = Answer::Differs;
        Answer::Differs => Compared::Differs(why),
        Answer::Holds => Compared::Held,
        Answer::Waits => Compared::Waits,
        as_it_was_asked(el, it)
        at_blank(c, j)
        c.host.unifier.why = Some(Box::new(why));
        c.host.unifier.why = why;
        c.host.wording && {
        c.within_its_own(A_LOOK, |m| m.stuck_parts(whole, &mut found));
        conv::On::Blank(b) => On::Blank(b),
        conv::On::Level(p) => On::Level(p),
        el.pending(g)
        el.unifier.opens.1.push(el.unifier.opens.0);
        el.unifier.wholes.push(*whole);
        Err(None) => Asked::No,
        Err(Some(on)) => Asked::Waits(waits_on(on)),
        false => Answer::Differs,
        FlexFlex,
        for j in found {
        found.unwrap_or_else(|no| {
        frames.reverse();
        Hole,
        if !j.cx.late && spines[1 - k].as_ref().is_some_and(|s| headless(c, s)) {
        if bare(x)
        if c.passed() != passed && (stage < Stage::Last || c.has_met_an_empty_type()) {
        if cfg!(antt_audit_comparisons) && !c.host.wording {
        if due && record::split(c.host, spine) {
        if let Node::PrfSort(_) = terms.node(dom) {
        if let Some(spine) = &spines[1 - k]
        if self.tree.decls() > 0 && !self.is_in_a_try() && self.unifier.met.insert([a, b]) {
        if x.frames.len() + y.frames.len() == 0 {
        it
        j.cx.late && now.iter().any(|v| v.tag() == Tag::Rec) && spines.iter().flatten().any(free);
        Kind::Rigid | Kind::StuckTCoe => return true,
        Kind::StuckCoe => {
        Kind::StuckHCom => m.part(v, 2),
        known = el.m.cof_and(known, equation);
        l == m || el.levels(l, m) != Answer::Differs
        let (it, site) = (from_its_start(self, self.unifier.whole?), self.site());
        let (l, m) = (el.m.level_in(lv, l), el.m.level_in(lw, m));
        let (last, shown) = (*spine.frames.last().expect("a field"), c.a_few_steps(other));
        let (mut found, why) = (Vec::new(), c.host.unifier.why.take());
        let [one, other] = [pair.a, pair.b].map(|v| (v.tag(), el.m.head_call(v).0));
        let a_hole = on.iter().flatten().any(a_hole);
        let a_hole = |&b: &_| c.host.role(b) == Role::Hole && !c.host.ends_before(spine.id, b);
        let alike = shown.waits() || field(c, other) || field(c, shown);
        let all = Vec::from_iter(on.iter().map(|&it| waits_on(it)).filter(new));
        let applied = frames.iter().take_while(applies).count();
        let applies = |&&f: &&Val| matches!(m.kind(f), Kind::App | Kind::ExtApp);
        let at_a_term = |c: &mut C| {
        let bare = |s: &Spine| s.next(c) == Some(Kind::OutS) && s.frames.len() == s.applied + 1;
        let bare = |s: &Spine| s.next(c).is_none() && !c.host.ends_before(spine.id, s.id);
        let by_role = role.iter().flatten().find_map(|role| match role {
        let depth = self.site().cx.depth();
        let due = (j.cx.late || !alike || one(c)) && !a_hole && !at_a_term(c);
        let equation = el.m.cof_eq(
        let field = |c: &C, v: Val| c.is_frame(v) && c.header(v) == c.header(last);
        let first = met.iter().find(|it| it.0 == r).map(|it| Val::dim(it.1));
        let found = self.judged((site.cx, site.face, Some(site.at)), it, share);
        let free = matches!(role[k], Some(Role::Free | Role::Instance)) && !hole;
        let goes = j.cx.late || c.within(A_LOOK, |m| m.force(now[k])).is_some();
        let headless = |c: &mut C, s: &Spine| {
        let hole = role[1 - k] == Some(Role::Hole) && spines[1 - k].as_ref().is_some_and(bare);
        let it = self.unifier.whole.map(|it| from_its_start(self, it));
        let kan = |v| match c.view(v) {
        let mut frames = Vec::new();
        let mut open = Vec::new();
        let mut seen = antt_values::Set::default();
        let names = |c: &mut C, hole: BlankId| {
        let new = |it: &On| on.len() < 2 || seen.insert(*it);
        let one = |c: &mut C| {
        let pair = Pair {
        let r = el.m.at_level(at, l);
        let Some(spine) = &spines[k] else {
        let Some(spine) = spine.as_ref().filter(|s| s.next(c) == Some(Kind::Proj)) else {
        let stuck = match now.into_iter().any(kan) {
        let takes = |b| {
        let tried = match spine.next(c) {
        let unsolved = |it| match it {
        let until = c.meter.spent() + A_LOOK;
        let v = el.m.force(v);
        let View::Blank(id, _) = m.view(v) else {
        let why = match REASONS.get(it.why as usize) {
        LevelNonUnitary,
        LevelOrigin::UniverseOf(b) => el.role(BlankId(b.0)) == Role::Hole,
        match on.iter().all(|&it| unsolved(it)) {
        match self.levels_equal(l, m) {
        match tried {
        matches!(self, Problem::Pair(_))
        met.push((r, l));
        None => el.m.a_comparison(sides(pair)),
        NonLinear,
        NotAPattern,
        NotInvertible,
        Occurs,
        OccursUnread,
        Ok(()) => Asked::Yes,
        one != other || one.0 != Tag::Pi && one.1.is_none()
        Pair {
        Problem::Pair(_) if !el.m.is_made_from(cx, term.cx) => false,
        Problem::Pair(pair) => compare(el, pair, el.may_leave_again()),
        Problem::Pair(part) => {
        Problem::Sort(_) => true,
        Problem::Sort(b) => Ok(solve::owed_universe(el, b)),
        PruningTypeIllFormed,
        return (!open.into_iter().flatten().any(takes)).then_some(Said::Is(true));
        return Err(failed);
        return goes.then_some(Said::GoesOn);
        return None;
        return one_universe(el, depth, [a, b]);
        return Said::Is(false);
        return Said::Is(false);
        return Some(Said::Eta);
        return Some(Said::GoesOn);
        return Some(Said::GoesOn);
        return Some(Said::Is(false));
        return true;
        return true;
        return true;
        return true;
        Said::Waits(waits.unwrap_or(word(by_role.unwrap_or(stuck))))
        Scope,
        ScopeUnread,
        self.frames.get(self.applied).map(|&f| m.kind(f))
        self.frames[..self.applied]
        self.is_of_an_entry(b)
        self.m
        self.m
        self.stage() == Stage::Last
        self.tree.decls() > 0 && it.is_some_and(|it| it.depth == depth && self.nothing_open_in(it))
        self.unifier.failed = self.run_woken().err();
        self.unifier.failed.is_none()
        Some(k) => el.unifier.opens.1[k as usize],
        Some(Spine {
        StuckElimination,
        TermWaits,
        true => Conv::new(el).unify((pair.depth, opens), sides(pair), stage, leave),
        TypeNotKnown,
        UnfoldedSince,
        waits = Some(word(Blocked::FlexFlex));
        while v.stale() && m.is_frame(v) {
        whole.more = el.unifier.wholes.len() as u32;
        {
        {
        |l, m| open(l) && !open(m) && (el.m.terms.atom(l)).is_some_and(|it| !of_a_hole(it.0));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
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
        };
        };
        };
        };
    !(el.wording && el.m.within(4096, differ) == Some(true)) && el.levels(l, m) != Answer::Differs
    #[inline(always)]
    #[inline(always)]
    (el.unifier.opens.0, el.unifier.looked) = (around, looked);
    (known != Val::TOP && pending.into_iter().all(holds)).then(|| el.m.value_in_place_of(v, term))
    );
    // (a blank there takes what stands against it)
    // (a hole for a type may be filled with one that takes implicit arguments first)
    // (a signature whose level hangs on a hole keeps its body back)
    // (for words the universes of two types with other heads are asked last, so that types that differ decide no level)
    // (for words, two types that differ at sight decide nothing)
    /// another comparison, which was run meanwhile, has failed
    /// by the number of a comparison, what its dear questions at a horizon have taken
    /// calls of one definition that have met while an argument may have been an open blank
    /// cases whose head forms the rule for cases did not reach within its allowance
    /// how many jobs there were when a call or a check last had its last word
    /// how many of them, from the first, are applications
    /// in the audit build: where a pair that was left to the kernel differs, or else could not be compared
    /// it, or a part of it, has been parked
    /// of a field's blank: its record's blank, and its label
    /// pairs that the rule for cases did not decide, with the blanks that stopped it
    /// The blank under its applications.
    /// the blanks that were split
    /// the comparison in hand as its rule made it, and those of which parts wait
    /// The first frame that is no application.
    /// the first level that is free
    /// the innermost first
    /// the number of the binders that the one in hand opens, and those of the others
    /// the stuck sides against which it has met its bound in the run that decides
    /// the types of the comparison in hand were last looked at for this blank
    /// the unifier's own; 0 at first
    /// the universe of this blank's solution is owed
    /// what the kernel has said of long comparisons; only a run that decides asks
    /// whether `the_way_back` and `what_stood_beside` have solved a blank
    /// why the comparison in hand differs
    [
    [pair.ty.unwrap_or(Val::NONE), pair.a, pair.b]
    ]
    applied: usize,
    c: &mut C,
    cases.then(|| cases::invert(c, j, now[k], [now[1 - k], j.met[1 - k]], u64::MAX))?
    clippy::disallowed_methods,
    dear: Set<Tm>,
    Differs(Why),
    dims.retain(|&l| el.m.entry_at(own, l) == Entry::Dim);
    el.unifier.whole = whole;
    el.unifier.wholes[part.more as usize - 1]
    failed: Option<Finding>,
    field_of: Map<BlankId, (BlankId, Name)>,
    fn applied(&self) -> Val {
    fn blank(c: &mut Conv<'_, 'h, Self>, j: Judgment) -> Said {
    fn calls_have_met(&mut self, depth: u32, [a, b]: [Val; 2]) {
    fn catch_up(&mut self) -> bool {
    fn is_last(&self) -> bool {
    fn judges(&mut self, share: &mut Option<u64>) -> Option<bool> {
    fn keeps(c: &mut Conv<'_, 'h, Self>, j: Judgment) -> bool {
    fn levels(&mut self, l: Level, m: Level) -> Answer {
    fn machine(&self) -> &Machine<'h> {
    fn machine_mut(&mut self) -> &mut Machine<'h> {
    fn may_judge(&mut self) -> bool {
    fn next(&self, m: &Machine) -> Option<Kind> {
    fn of(m: &Machine, mut v: Val) -> Option<Spine> {
    fn park(&mut self, it: conv::Pair, on: &[conv::On]) {
    fn types_first(c: &mut Conv<'_, 'h, Self>, whole: Judgment) {
    fn would_be_chosen(&self, b: BlankId) -> bool {
    for &l in dims.iter().rev() {
    for (spine, other) in spines.iter().zip([now[1], now[0]]) {
    for k in [younger, 1 - younger] {
    frames: Vec<Val>,
    gave: [bool; 2],
    head: Val,
    Held,
    id: BlankId,
    if !decides(l, m) && !decides(m, l) {
    if c.as_they_stand(j) {
    if c.come_to_nothing(now) {
    if c.is_cut() {
    if el.m.open_blanks()[1] == 0 || !a.meta() && !b.meta() || universes {
    if el.m.open_blanks()[1] == 0 || a.tag() != Tag::Pi || b.tag() != Tag::Pi {
    if el.sketch && (hole(el, a) || hole(el, b)) && el.ambient(el.site().cx).declared_type {
    if eta && (splits || cases && now.iter().any(|&v| eliminated(c, v))) {
    if it.more == 0 {
    if j.types() && !one_universe(c.host, j.cx.depth, now) {
    if last && answer != Answer::Differs && !levels_first(el, pair) {
    if let (None, Some(why)) = (waits, refused) {
    if let [Some(x), Some(y)] = &spines
    if let Some(failed) = el.unifier.failed.take() {
    if let Some(k) = now.iter().position(|v| v.waits()) {
    if stays_stuck(c, now[k]) && now[1 - k].stuck() && c.alike(j.a, j.b) {
    if whole.more == 0 {
    in_vain: Map<(Val, Val, [u32; 2]), Vec<conv::On>>,
    j: Judgment,
    let (ls, ms) = match (terms.node(terms.head_of(t)), terms.node(terms.head_of(u))) {
    let (mut met, mut known) = (Vec::<(Val, u32)>::new(), Val::TOP);
    let (mut waits, mut refused) = (None, None);
    let (now, spines) = ([j.a, j.b], [j.a, j.b].map(|v| Spine::of(c, v)));
    let (now, stage) = ([j.a, j.b], c.host.stage());
    let (one, other);
    let (outer, stage) = (el.unifier.why.take(), el.stage() as u32);
    let (terms, [lv, lw]) = (el.m.terms, [a, b].map(|v| el.m.scope_of(v).lv));
    let (tm, cx, own) = (el.behind(g)?, el.origin(g).cx.k, el.m.row(g).cx);
    let [a, b] = [a, b].map(|v| el.m.open(v));
    let [mut t, mut u] = [a, b].map(|v| el.m.text_in(v));
    let [Sort::Kan(l), Sort::Kan(m)] = [a, b].map(|v| el.m.sort_of(depth, v)) else {
    let around = std::mem::replace(&mut el.unifier.opens.0, opens);
    let at = match m.kind(v) {
    let before = c.moves();
    let cases = (stage >= Stage::Invert || !c.host.is_trying()) && on.contains(&None) && !in_a_look;
    let decides =
    let differ = |m: &mut Machine| Conv::new(m).ask(depth, [Val::NONE, a, b]) == Err(None);
    let eliminated = |c: &C, v: Val| cases::under_cases(c, v).is_some();
    let eta = matches!(ty, Some(Kind::Pi | Kind::Ext | Kind::RecTy | Kind::Record));
    let free = |s: &Spine| c.host.role(s.id) == Role::Free;
    let holds = |(problem, cx, face): (_, antt_values::Cx, _)| match problem {
    let hole = |el: &mut El, v| {
    let in_a_look = !j.cx.late && stage > Stage::Walk;
    let k = on
    let last = el.wording && pair.ty.is_none() && {
    let looked = std::mem::take(&mut el.unifier.looked);
    let mut answer = match pair.ty.is_some() || last || levels_first(el, pair) {
    let mut dims = Vec::from_iter(el.m.cube_levels(own));
    let of_a_hole = |p| match el.level_origin(p).1 {
    let on = now.map(|v| c.blocker(v));
    let open = |l| el.m.terms.has_blank(l);
    let opens = match pair.more.checked_sub(1) {
    let passed = c.passed();
    let pending = Vec::from_iter(
    let role = spines
    let said = not_solved(c, j, &spines, on);
    let splits =
    let term = antt_values::At { tm, cx };
    let ty = c.type_of_pair(j).and_then(|ty| c.kind_of(ty));
    let universes = a.as_universe().and(b.as_universe()).is_some();
    let View::Blank(g, at) = el.m.view(v) else {
    let whole = el.unifier.whole.as_mut().expect("a comparison");
    let whole = el.unifier.whole.replace(pair);
    let why = std::mem::replace(&mut el.unifier.why, outer);
    let younger = match &spines {
    looked: Option<BlankId>,
    ls.iter().zip(ms).all(|(&l, &m)| {
    m.force(at).tag() == Tag::Data
    match Conv::new(el.m).ask(pair.depth, sides(pair)) {
    match on {
    match problem {
    No,
    Ok(match answer {
    on.iter()
    on: [Option<BlankId>; 2],
    opens: (u32, Vec<u32>),
    paid_in_vain: Map<u32, u64>,
    Pair(Pair),
    pub a: Val,
    pub at_the_bound: Set<Tm>,
    pub b: Val,
    pub calls: Vec<(Pair, crate::wait::Site)>,
    pub depth: u32,
    pub fn at(cx: Cx, ty: Option<Val>, a: Val, b: Val) -> Pair {
    pub fn guards(&self) -> bool {
    pub judged: Map<Vec<u8>, antt_tree::made::Answer>,
    pub left_apart: Vec<(Option<antt_tree::Place>, bool)>,
    pub met: Set<[Val; 2]>,
    pub more: u32,
    pub spoke: u32,
    pub ty: Option<Val>,
    pub whole: Option<Pair>,
    reason = "bindings are in the key of the session"
    REASONS.iter().position(|&it| it == why).expect("a reason") as u8
    said.unwrap_or_else(|| {
    Sort(BlankId),
    spines: &[Option<Spine>; 2],
    split: Vec<BlankId>,
    use Blocked::*;
    use conv::Reads::{AtMostOne, One};
    Waits(crate::wait::On),
    Waits,
    while let (Node::Pi(dom, x), Node::Pi(_, y)) = (terms.node(t), terms.node(u)) {
    whole.more
    wholes: Vec<Pair>,
    why: Why,
    Yes,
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
    }
    }
    }
    }
    }
    }
    }
    } else {
    })
    })
    })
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
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Default)]
#[expect(
) -> Option<Said> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The unifier is conversion with this handler at blanks (s5 §5.3, §5.9).
/// `a ≡ b` at `ty`, or as types. Faces and symbols are already put into all three.
/// `one_universe`; or, of two function types, that they end in equal universes or declared types, behind the binders that both write.
/// A parked problem, at `el.stage()`.
/// An `Err` is the failure of another comparison, which was run meanwhile.
/// An elimination with no frame on it that gives a constructor if it computes.
/// An open blank under frames.
/// As they stand: nothing is solved or parked.
/// Equal types lie in one universe; that is asked where it decides a blank.
/// In the order of the words that a pair carries; the first two are conversion's.
/// No side is solved as the pair stands.
/// On a face, the value of the term behind a bare stand-in, if its comparisons hold there.
/// Solves what is forced and parks what must wait. `leave`: parts with nothing open may be left to the kernel.
/// The comparison as its rule asked it.
/// The comparison of which this one is a part.
/// The number of the comparison in hand, from 1.
/// The work that a head form may take before a horizon.
/// What a question that solves nothing comes to.
const A_LOOK: u64 = 1 << 14;
const REASONS: [Blocked; 15] = {
const UNDER_FACE: u8 = REASONS.len() as u8;
fn at_blank(c: &mut C, j: Judgment) -> Said {
fn levels_first(el: &mut El, Pair { depth, a, b, .. }: Pair) -> bool {
fn not_solved(
fn one_universe(el: &mut El, depth: u32, [a, b]: [Val; 2]) -> bool {
fn sides(pair: Pair) -> [Val; 3] {
fn stays_stuck(m: &mut Machine, v: Val) -> bool {
fn waits_on(on: conv::On) -> On {
fn whole(el: &mut El) -> u32 {
fn word(why: Blocked) -> u8 {
impl Pair {
impl Problem {
impl Spine {
impl<'h> Host<'h> for El<'_, 'h> {
mod cases;
mod guess;
mod record;
mod scan;
mod solve;
pub enum Asked {
pub enum Compared {
pub enum Problem {
pub fn as_it_was_asked(el: &El, part: Pair) -> Pair {
pub fn ask(el: &mut El, pair: Pair) -> Asked {
pub fn compare(el: &mut El, pair: Pair, leave: bool) -> Res<Compared> {
pub fn from_its_start(el: &El, it: Pair) -> Pair {
pub fn resume(el: &mut El, problem: Problem) -> Res<Compared> {
pub fn through_face(el: &mut El, v: Val) -> Option<Val> {
pub struct Pair {
pub struct State {
pub use guess::{Guess, arguments_of_calls, as_it_stood, guessed};
pub use record::{contract, contract_to_tell, give_laws, give_unit, give_units, refine_to_product};
pub use solve::prune;
struct Spine {
type C<'c, 'a, 'h> = Conv<'c, 'h, El<'a, 'h>>;
use antt_tree::finding::{Blocked, LevelOrigin, Why};
use antt_tree::Finding;
use antt_values::conv::{self, Answer, Conv, Host, Judgment, Said};
use antt_values::hash::{Map, Set};
use antt_values::view::Sort;
use antt_values::{BlankId, Entry, Kind, Level, Machine, Name, Node, Open, Tag, Tm, Val, View};
use crate::wait::{On, Role, Stage};
use crate::{Cx, El, Res};
use solve::Tried;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
