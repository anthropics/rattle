











































                            && self.m.open_in(ty) == Open::Nothing
                            && self.may_be_data(cx, ty))
                        self.open_as_read(met.cx, self.m.type_at(own, l), &mut work);
                        self.open_as_read(met.cx, v, &mut found)
                        work.extend(all.into_iter().filter(|&it| seen.insert(it)))
                        || self.can_only_refuse(b)
                    && !self.hangs_on_a_hole(on)
                    && !self.made_by(met, b)
                    && (!barred
                    && matches!(text, Some(Text::Call(_)))
                    && self.comes_from_outside(it, &named, on).is_none()
                    (self.waits_for(b)).is_some_and(|all| !all.is_empty() && all.iter().all(left))
                    _ => return false,
                    if let Entry::Var | Entry::Let = self.m.entry_at(own, l) {
                    if let Some(v) = self.m.solution(b) {
                    let l = self.m.level_param(p);
                    let mut open = Vec::new();
                    let values = [p.a, p.b].into_iter().chain(p.ty);
                    None => return Some(on),
                    On::Blank(b) => self.made_in(it.entry, b),
                    On::Level(p) => p - FIRST_BLANK >= it.from.levels,
                    return Some(on);
                    self.its_last_word(b, Ending::Text)?;
                    self.open_in_value(v, &mut open);
                    self.open_of_level(l, &mut found)
                    solved.extend(names(open).then_some(On::Blank(b)));
                    Some(all) => work.extend(all),
                    Some(all) if !all.is_empty() => {
                    values.for_each(|v| self.open_as_read(met.cx, v, &mut all));
                    || may_hold_data(el.m, met.cx.k, ty)
                    }
                    }
                    }
                && !(met.about()).is_some_and(|ty| is_plainly_a_statement(self.m, met.cx.k, ty))
                && !self.hangs_on_a_hole(on)
                && (blank.is_some() || met.about().is_some_and(|ty| data(self, ty)))
                && self.lacks_side_conditions_alone(met)
                && self.open_among(met.cx, Some(&named), true).is_none();
                (both.into_iter()).for_each(|v| self.open_in_value(v, &mut found));
                (Entry::Let, ty, _) if !values => self.open_in_value(ty, &mut typed),
                (Role::Instance, false) => work.extend(self.waits_for(b).into_iter().flatten()),
                (Role::StandIn, true) => work.push(On::Blank(b)),
                .filter(open)
                .map(BlankId)
                .map(On::Blank),
                // (the last term may tell what it waits for)
                _ => false,
                _ => return false,
                _ => used[l as usize] = true,
                _ => {}
                _ if !(self.sketch || self.tasks.past_a_no) => return false,
                _ if !self.made_in(it.entry, b) => {}
                _ if self.is_older(it.from, on) => return Some(on),
                _ if self.still_open(on) => found.push(on),
                at = self.tasks.entries[at as usize - 1].0;
                both.for_each(|v| self.open_in_value(v, &mut found));
                continue;
                continue;
                Err(levels) => levels.map(|l| self.open_of_level(l, &mut all))[0],
                for l in self.parts_from(own, k).unwrap_or(k.depth)..own.depth {
                found.extend(self.a_look_up_waits(it, &named));
                found.extend(self.open_in_reading(met, it, &named));
                if let Some(v) = self.m.solution(b) {
                if stands && self.comes_from_outside(it, &named, On::Blank(b)).is_some() {
                if waits
                kept.extend(gone.iter().filter(its));
                let (cx, ty) = (self.origin(b).cx, self.m.row(b).ty);
                let (own, ty) = (self.m.row(b).cx, self.m.row(b).ty);
                let b = BlankId(next);
                let both = [self.m.type_at(k, l), self.m.value_at(k, l)];
                let both = [ty].into_iter().chain(value.then(|| self.m.peek(v)));
                let its = |&&on: &&On| match on {
                let stands = self.role(b) == Role::StandIn && self.is_open(b);
                let stands = stands && !(tells && self.can_only_refuse(b));
                let stands = stands && self.made_in(it.entry, b);
                let text = self.origin(b).text.map(|t| self.tree[t]);
                let waits = self.will_be_filled(b) && self.behind(b).is_none();
                named.entry(on).or_insert(by);
                next += 1;
                None => trying && !self.m.level_is_frozen(p),
                Ok(Problem::Pair(p)) => {
                Ok(Problem::Sort(_)) => {}
                On::Blank(b) => match self.waits_for(b) {
                On::Blank(b) => {
                On::Blank(b) if !self.made_in(it.entry, b) => return Some(on),
                On::Blank(b) if self.role(b) == Role::Hole => {}
                On::Blank(b) if self.role(b) == Role::StandIn => match self.waits_for(b) {
                On::Blank(b) if self.role(b) == Role::StandIn => {
                On::Level(_) => {}
                On::Level(p) => {
                return blank.or(open);
                return found;
                return open;
                return open;
                return Some(by);
                return Some(open);
                return Some(open);
                rounds && !is_plainly_a_statement(el.m, met.cx.k, ty)
                self.all_open(read.tm, &mut found);
                self.open_as_read(met.cx, it.ty, &mut found);
                self.open_as_read(met.cx, read.ty, &mut found);
                self.open_as_read(met.cx, ty, &mut work);
                self.open_in_value(it.ty, &mut found);
                self.open_in_value(self.m.row(b).ty, &mut work);
                self.still_open(on)
                self.tasks.served[k].0 = Val::DEAD;
                Some(it) => (it.2..it.3).contains(&(p - FIRST_BLANK)),
                work.extend(self.waits_for(b).unwrap_or_default());
                work.extend(self.waits_for(b).unwrap_or_default());
                {
                || may_hold_data(self.m, met.cx.k, it.ty) && !self.no_value_turns_on(met.cx, it.ty)
                || self.may_be_data(met.cx, it.ty)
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
            && !(met.tactic(self).matches || self.sketch || self.is_dropped(met.cx))
            && !(self.nothing_open() || self.sketch || self.is_dropped(met.cx))
            && (!it.passes_over || about.is_some_and(|ty| data(self, ty)))
            && it.form == Form::Task
            && self.passes_over_nothing(met)
            && self.text_waits_for(met).is_none()
            && texts.any(|it| self.made_in(it.entry, b))
            (blanks..now.blanks)
            (matches!(kind, Entry::Var | Entry::Let) && asked(l)).then_some(())?;
            (self.open_in_reading(met, it, &named)).or_else(|| self.a_look_up_waits(it, &named))
            (self.tasks.obligations).extend(gone.iter().filter(|on| kept.contains(on)));
            .entries()
            .filter(|&l| named[l as usize])
            .filter(|&on| !self.hangs_on_a_hole(on))
            .find_map(|(k, all)| Some((k, all.iter().find_map(|on| named.get(on).copied())?)))
            .find_map(|on| self.comes_from_outside(it, named, on))
            .map(|it| it.from.blanks)
            .map(|l| (l, true));
            .min()
            .or_else(|| lists.then(|| self.an_open_candidate(met.cx))?)
            .or_else(|| self.text_waits_for(met))
            .or_else(|| self.variables_wait_for(met))
            .or_else(|| self.waited_for(typed, true))
            .unwrap_or(u32::MAX);
            // (a last word may leave a new term waiting)
            // (a path between types, or between what holds types, carries values)
            // (and the terms that wait for nothing else)
            // (one that does not go by the hypotheses has to ask for them; one that sees all need not, and so proves statements alone)
            // (what is open because a call is barred is passed over by none)
            _ => end.stuck(),
            all.copied().filter(move |b| b.0 >= from)
            all.get_mut(&at).into_iter().for_each(|it| it.push(b));
            all.iter().any(|on| is_gone.contains(on))
            at = self.tasks.entries[at as usize - 1].0;
            el.all_open(t, &mut open);
            entry = outer;
            false => is_plainly_data(el.m, met.cx.k, ty),
            for b in made_in(it) {
            for on in holding.swap_remove(k) {
            for read in met.args.iter().flat_map(Arg::readings) {
            found.extend((all.into_iter()).map(|it| it.map_or_else(On::Level, On::Blank)));
            found.extend(self.text_waits_for(met));
            found.retain(|&on| self.is_older(met.begun, on));
            gone.extend(all.filter(own));
            gone.extend(bound.into_iter().map(On::Level));
            holding.push(all);
            if !(uses && self.ends_in_a_path(met.cx, it.ty)) {
            if !alone {
            if !seen.insert(on) {
            if !seen.insert(on) || self.hangs_on_a_hole(on) || !self.still_open(on) {
            if in_a_term(self, self.tasks.served[k].1) {
            if let (Entry::Var | Entry::Let, ty, v) = entries[l as usize] {
            if let (On::Blank(b), true) = (on, new) {
            if let (On::Blank(b), true) = (on, seen.insert(on)) {
            if let Arg::Subject(it) = it {
            if let Entry::Var | Entry::Let = self.m.entry_at(k, l) {
            if let found @ Some(_) = self.comes_from_outside(it, named, on) {
            if let On::Blank(b) = on
            if let open @ Some(_) = self.a_call_in_sight(met, true)
            if let open @ Some(_) = self.a_term_in_a_type(met) {
            if let open @ Some(_) = self.waited_for(all, true)
            if let Some(&by) = named.get(&on) {
            if let Some(open) = self.of_the_text_around(met, found) {
            if let View::Ext(..) = self.m.view(end) {
            if made_in(it).any(|b| comes(b) && stays(b)) {
            let (all, from) = (made.get(&it.entry).into_iter().flatten(), it.from.blanks);
            let (kind, ty, v) = entries[l as usize];
            let (v, mut found) = (self.m.peek(v), Vec::new());
            let all = (met.entries()).filter_map(|it| self.open_in_reading(met, it, &named));
            let all = blanks.chain(levels.map(|k| On::Level(FIRST_BLANK + k)));
            let all = self.belonging_to_holes(met.begun);
            let all = Vec::from_iter(all);
            let alone = sees_all.is_none_or(|it| is_plainly_a_statement(self.m, met.cx.k, it.ty))
            let blank = self.waited_for(all.clone(), false).filter(|_| rounds);
            let blanks = made_in(it).map(On::Blank);
            let bound = self.seen(met, it, &named).own.levels;
            let comes = |b| self.is_open(b) && self.will_be_filled(b);
            let data = |el: &mut Self, ty| {
            let end = self.under_its_arguments(met.cx, it.ty);
            let left = |on: &On| theirs.contains(on) || self.hangs_on_a_hole(*on);
            let levels = (it.from.levels..it.to.levels).chain(since.levels..now.levels);
            let mut all = Vec::new();
            let mut at = self.standing(self.origin(b).cx).entry;
            let mut found = Vec::new();
            let mut next = it.from.blanks;
            let mut open = Vec::new();
            let mut seen = Set::from_iter(variables.map(|v| v.0));
            let named = self.named_outside(met);
            let named = self.variables_named(met);
            let new = kept.insert(on);
            let open = self.open_among(met.cx, None, true);
            let own = |&on: &On| {
            let sees_all = met.goal.filter(|_| met.tactic(self).sees_all);
            let stays = |b| !may_go.contains(&On::Blank(b)) || kept.contains(&On::Blank(b));
            let theirs = Set::from_iter(all.iter().map(|it| it.0));
            let tm = self.m.zonk(k, it.tm);
            let ty = self.m.quote(k, ty);
            let values = self.m.entries_from(cx.k.env.list, 0).into_iter();
            let variables = values.filter(|v| v.meta() && v.tag() == Tag::Var);
            let waits = |on: &&On| match **on {
            match (self.role(b), self.is_open(b)) {
            match entries[l as usize] {
            match on {
            match on {
            match on {
            match what {
            matches!(on, On::Blank(b) if self.role(b) == Role::StandIn && !self.made_by(met, b))
            met.entries().any(|it| el.read_in(it.entry, cx))
            names(open)
            On::Blank(_) => !self.hangs_on_a_hole(on),
            On::Blank(b) => entry != 0 && self.made_in(entry, b) || trying && !self.m.is_frozen(b),
            On::Blank(b) => self.is_open(b),
            On::Level(_) => levels,
            On::Level(p) => match row(entry) {
            On::Level(p) => self.m.level_is_open(p),
            return (it.asks_for_its_goal || !last_term).then_some(open);
            return all;
            return Door::NoTerm(open);
            return false;
            return named;
            return named;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(());
            return Ok(());
            return open.filter(|&on| !self.hangs_on_a_hole(on));
            return self.open_among(met.cx, None, true);
            return Some(open);
            return Some(open);
            self.all_open(it.tm, &mut found);
            self.ends_in_a_path(met.cx, it.ty)
            self.m.every_open(v, &mut seen, &mut all);
            self.m.meter.walk(cx.depth().into());
            self.name_levels(tm, k.depth, &mut named);
            self.name_levels(ty, k.depth, &mut named);
            self.open_in_value(it.ty, &mut found);
            self.open_in_value(ty, &mut found);
            self.open_in_value(v, &mut found);
            self.owed_over_its_own(met, it, &named)?;
            self.role(b) == Role::Instance && !self.is_open(b) && self.made_in(it.entry, b)
            self.tasks.closed = (now.blanks, now.levels);
            self.waited_for(found, levels)
            staying.extend(all.iter().map(|it| it.0));
            staying.extend(gone.iter().filter(waits));
            staying.extend(new.then_some(on));
            true => el.may_be_data(met.cx, ty),
            View::Ext(1, ..) => holds_types(self.m, cx.k, ty, &mut 64),
            View::Rigid(..) => false,
            while at > 0 && !all.contains_key(&at) {
            while next < self.mark().blanks {
            {
            {
            {
            |l: u32| these.is_none_or(|it| it[l as usize]) && functions.iter().all(|it| it.1 != l);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
        !(met.goes_by_hypotheses(self) || self.goal_is_open(met))
        !(self.sketch || it.chooses_nothing || self.is_dropped(met.cx))
        !self.tasks.standing.is_empty() && self.in_an_entry(self.origin(b).cx)
        &mut self,
        &mut self,
        (0..cx.depth()).rev().find_map(|l| {
        (all.flat_map(|b| self.waits_for(b).unwrap_or_default()))
        (functions.iter()).for_each(|it| used[it.1 as usize] = false);
        (goal.filter(|_| !asks)).inspect(|it| self.open_as_read(cx, it.ty, &mut found));
        (met.begun.blanks..met.read.blanks).contains(&b.0)
        (met.goal).inspect(|goal| self.open_as_read(met.cx, goal.ty, &mut found));
        (met.goal).inspect(|goal| self.open_as_read(met.cx, goal.ty, &mut found));
        (met.goal).inspect(|it| self.open_in_value(it.ty, &mut found));
        (mut kept, for_good): (Vec<On>, bool),
        (self.goes_by(met).into_iter().chain(looked_up)).for_each(|l| used[l as usize] = true);
        (self.open_among(met.cx, Some(&used), true))
        (self.waited_for(found, true))
        (self.waited_for(found, true)).or_else(|| self.open_among(cx, None, true))
        );
        // (a term that will still come may name all that its entry has made)
        // (and what waits out of sight: behind another term, or a look-up whose argument types have given)
        // (and with them what names them)
        // (it judges what is open from outside, and asks for the hypotheses if it needs them)
        // (it uses each equation or refuses, and its last term may tell what is open in them)
        // (its last term may tell the goal, if the tactic does not ask for that)
        // (nor does any other, past the term of a call that waits)
        // (of what proves a side condition the type is all that counts)
        // (once the calls have been told of, no entry is left)
        // (one that does not match would pass an entry over; if it rewrites in rounds, at any goal)
        // (such a tactic uses an entry that is an equation or refuses, or `bars_a_term` has looked at it)
        all
        all
        all.extend(
        all.extend(levels.filter(|&p| self.m.level_is_open(p)).map(On::Level));
        around.retain(|_| asked || values || met.tactic(self).sees_all);
        at == entry
        call: CallId,
        counts || holds_data(self.m, cx.k, ty)
        cx: Cx,
        entry > 0 && !self.made_in(entry, hole)
        for &on in &met.outer {
        for (l, value) in named.chain(around.into_iter().map(|l| (l, values))) {
        for (what, mut all) in waiting {
        for b in (from..self.mark().blanks).map(BlankId) {
        for b in (it.from.blanks..it.to.blanks).map(BlankId) {
        for it in &met.args {
        for it in met.args.iter().flat_map(Arg::readings) {
        for it in met.args.iter().flat_map(Arg::readings) {
        for it in met.args.iter().flat_map(Arg::readings) {
        for it in met.args.iter().flat_map(Arg::readings) {
        for it in met.entries().filter(|it| it.may_be_open()) {
        for it in met.entries().filter(|it| it.may_be_open()) {
        for it in met.entries().filter(|it| it.may_be_open()) {
        for it in read {
        for k in met.served.start..self.tasks.served.len() {
        for l in (0..k.depth).rev().filter(|&l| used[l as usize]) {
        for l in self.goes_by(met) {
        for ty in read.iter().map(|it| it.ty).chain(met.goal.map(|it| it.ty)) {
        found
        found.extend(self.an_entry_of_no_known_form(met));
        found.into_iter().any(|on| !self.hangs_on_a_hole(on))
        found.into_iter().find(|&on| match on {
        found.retain(|&on| match on {
        found.retain(|&on| {
        goal: Option<Goal>,
        gone.retain(|on| !kept.contains(on));
        if !(it.matches && last_term) {
        if !(met.args.iter().flat_map(Arg::readings)).any(|it| it.may_be_open()) {
        if !it.by_hypotheses {
        if (met.tactic(self).asks_for_its_goal || met.tactic(self).passes_over)
        if for_good {
        if gone.is_empty() {
        if here.entry == 0 && !here.reserve {
        if here.entry == 0 && !here.reserve || self.nothing_open() {
        if let Some(open @ On::Blank(_)) = self.text_waits_for(met) {
        if let Some(open) = self.bars_a_term(met) {
        if let Some(open) = self.call_waits_for(met)
        if met.holds_a_call(self) {
        if met.tactic(self).by_hypotheses {
        if met.tactic(self).passes_over
        if named.is_empty() {
        if read || self.passes_over_nothing(met) {
        if self.goal_is_open(met) {
        if self.m.open_in(v) != Open::Nothing {
        if self.nothing_open() {
        if self.nothing_open() {
        if self.nothing_open() {
        if self.nothing_open() || !self.others_read(cx, call) {
        if self.nothing_open() || self.sketch || dropped || met.tactic(self).by_hypotheses {
        if self.others_read(met.cx, met.call) {
        if self.sketch {
        if self.tasks.standing.is_empty() {
        kept.extend(staying.iter().copied());
        let (asks, mut found) = (self.tactic_of(call)?.asks_for_its_goal, Vec::new());
        let (blanks, levels) = self.tasks.closed;
        let (here, k, mut found) = (self.standing(met.cx), met.cx.k, Vec::new());
        let (k, mut found) = (met.cx.k, Vec::new());
        let (k, mut named) = (met.cx.k, vec![false; met.cx.depth() as usize]);
        let (k, mut work, mut seen) = (met.cx.k, Vec::new(), Set::default());
        let (mut around, entries) = (self.goes_by(met), self.m.all_entries(k));
        let (mut named, names) = (named, |all: Vec<On>| {
        let (mut used, functions) = (self.variables_named(met), self.functions_around(met.cx));
        let (mut used, mut typed) = (self.variables_named(met), Vec::new());
        let (mut work, mut kept, mut staying) = (kept, Set::default(), Vec::new());
        let (mut work, mut seen) = (self.sees_of(met, !barred), Set::default());
        let (mut work, mut seen) = (vec![on], Set::default());
        let (mut work, mut seen) = (vec![on], Set::default());
        let (named, all) = (self.named_outside(met), met.args.iter());
        let (named, mut found) = (self.named_outside(met), Vec::new());
        let (named, now, mut gone) = (self.named_outside(met), self.mark(), Vec::new());
        let (named, values) = (self.variables_named(met), met.goes_by_hypotheses(self));
        let (now, mut all) = (self.mark(), Vec::new());
        let (open, it) = (self.call_waits_for(met)?, met.tactic(self));
        let about = met.about();
        let all = (it.from.blanks..it.to.blanks).map(BlankId).filter(decided);
        let asked =
        let counts = match self.m.view(end) {
        let data = |el: &mut Self, ty: Val| match it.by_hypotheses {
        let decided = |&b: &BlankId| {
        let dropped = self.is_dropped(met.cx);
        let end = self.under_its_arguments(cx, ty);
        let entries = self.m.all_entries(cx.k);
        let entries = self.m.all_entries(met.cx.k);
        let entry = self.standing(self.origin(b).cx).entry;
        let entry = self.standing(self.origin(b).cx).entry;
        let found = all.flat_map(Arg::readings).filter_map(|it| {
        let found = found.collect();
        let found = guards.filter_map(|b| self.comes_from_outside(it, named, On::Blank(b)));
        let from = met
        let functions = self.functions_around(cx);
        let guards = (it.from.blanks..it.to.blanks).map(BlankId);
        let guards = guards.filter(|&b| self.is_open(b) && self.behind(b).is_some());
        let here = self.standing(met.cx);
        let in_a_term = |el: &mut Self, t| {
        let is_gone = Set::from_iter(gone.iter().copied());
        let it = met.tactic(self);
        let last_term = met.args.iter().any(|it| matches!(it, Arg::Rest)) && !it.by_hypotheses;
        let levels = (levels..now.levels).map(|k| FIRST_BLANK + k);
        let lists = met.listed().next().is_some();
        let looked_up = Vec::from_iter(self.candidate_levels(met.cx));
        let made = self.made_by_each(met);
        let made_in = |it: &Reading| {
        let may_go = Set::from_iter(gone.iter().copied());
        let mut all = Map::from_iter(met.entries().map(|it| (it.entry, Vec::new())));
        let mut all = self.waits_for(b).into_iter().flatten();
        let mut at = self.standing(cx).entry;
        let mut entry = self.standing(met.cx).entry;
        let mut found = Vec::new();
        let mut found = Vec::new();
        let mut found = Vec::new();
        let mut found = Vec::new();
        let mut found = Vec::new();
        let mut holding = Vec::new();
        let mut named = Named::default();
        let mut solved = Vec::new();
        let mut texts = met.args.iter().flat_map(Arg::readings);
        let named = (0..k.depth)
        let named = self.named_outside(met);
        let open = self.variables_wait_for(met)?;
        let open = |&b: &BlankId| self.is_open(b) && self.role(b) != Role::Hole;
        let outside = |on| matches!(on, On::Blank(it) if !self.made_in(entry, it));
        let read = (met.goal).is_none_or(|it| {
        let read = Vec::from_iter(met.args.iter().flat_map(Arg::readings));
        let rounds = met.goal.is_some() && met.tactic(self).asks_for_its_goal;
        let row = |entry: u32| self.tasks.entries.get((entry as usize).wrapping_sub(1));
        let t = self.m.zonk(k, it.tm);
        let tells = met.tactic(self).matches && met.args.iter().any(|it| matches!(it, Arg::Rest));
        let trying = self.is_trying();
        let unseen = (self.bars_the_hypotheses(met)).or_else(|| self.bars_side_conditions(met));
        let uses = met.tactic(self).asks_for_its_goal || met.tactic(self).by_hypotheses;
        let values = met.goes_by_hypotheses(self) || met.tactic(self).sees_all;
        let waiting = self.still_waiting(met.begun).into_iter();
        let waiting = Vec::from_iter(waiting.map(|it| (it.0, it.3)));
        match on {
        met: &Met,
        named
        named
        named.extend(found.drain(..).map(|on| (on, on)));
        named.extend(staying.into_iter().map(|on| (on, on)));
        None
        None
        None
        Ok(())
        Ok(())
        self.a_call_in_sight(met, false)
        self.all_open(t, &mut work);
        self.bars_the_hypotheses(met)
        self.behind(b).is_some() && all.any(|on| self.hangs_on_a_hole(on) && outside(on))
        self.forms_go_with(&gone, &|el, cx| {
        self.give_up(&[gone, solved].concat());
        self.m.meter.walk(self.tasks.obligations.len() as u64);
        self.of_the_text_around(met, found)
        self.open_as_read(met.cx, it.ty, &mut work);
        self.owe_calls(&gone);
        self.owe_forms(&|el, cx| met.entries().any(|it| el.read_in(it.entry, cx)))?;
        self.read_in(entry, self.origin(b).cx)
        self.sees_of(met, true)
        self.waited_for(found, false)
        self.waited_for(found, false).is_some()
        self.waited_for(found, false).is_some()
        self.waited_for(found, true)
        self.waited_for(found, true)
        self.waited_for(found.collect(), false).is_some()
        since: Mark,
        staying.extend(&self.tasks.obligations);
        true
        unseen.map_or(Door::Open, Door::NoHypotheses)
        while at > entry {
        while let Some(&(outer @ 1.., ..)) = row(entry) {
        while let Some((k, by)) = (holding.iter().enumerate())
        while let Some(on) = work.pop() {
        while let Some(on) = work.pop() {
        while let Some(on) = work.pop() {
        while let Some(on) = work.pop() {
        while let Some(on) = work.pop() {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    ) -> Option<On> {
    ) -> Res {
    /// `asked`: with the variables for which it has to ask.
    /// `for_good`: what is kept outlives the calls around too.
    /// A blank from outside is open in an entry that is an equation.
    /// A blank is open in the type of what it rewrites, at the head of an entry's, or, if it goes by the hypotheses, in its text.
    /// A call that may pass over nothing gives a term only if all that it goes by is closed. So does any call in an entry or a try,
    /// A comparison in the entry waits for a blank outside the call.
    /// A hole, or what stands for a term that waits for holes alone.
    /// A term of the call has made the blank while it was read, and not what that has woken elsewhere.
    /// All that is open in its goal, its text and the variables by which it goes.
    /// All that is open, but holes.
    /// but for the cases that are named here.
    /// It rewrites, and nothing is open in its goal and text: it waits for variables alone.
    /// Its term is kept, in a group with no hole, and may be another if the call sees more.
    /// Nor does such a call, or one that rewrites a path or what may hold data (but in a proof), or states a type, seek a side condition while a hypothesis is open.
    /// take the hole, which is told nothing by it.
    /// The blank is of an entry of a call and is gone when the call is made, while the hole stands outside that entry: so the blank may
    /// The blanks so far, by the entry of this call in which each was made.
    /// The blanks that something outside an entry names: they are not the entry's own (s4 §4.13).
    /// The first of these for which a call waits.
    /// The first of these that the entry or the try has made in which the call stands.
    /// The levels of the variables that its goal and its text name.
    /// The task has ended: what the entries' reading has left open is gone, but what is named outside or by the answer, or hangs on a hole.
    /// The term behind it waits, among others, for a hole outside its entry.
    /// There a call goes by what is known past blanks and levels from outside that text alone.
    /// What a call waits for before its text is read.
    /// What a look-up waits for from outside, whose argument the types have decided.
    /// What a reading names that is open, and what the types of its own blanks name.
    /// What a task may not do, for what is open.
    /// What is open in the types and values of the variables that the call uses, and is waited for.
    /// What is open in the types and values of these variables, or of any but those of the functions in hand.
    /// What is open in the value as it is written, where a variable of the context shows nothing of its type.
    /// What stands for the term of a call that waits outside this one; `barred`: at data, where it can only be refused so far.
    /// What stands, in the type of an entry or subject that is no equation, for a term that waits outside the call: no comparison of the task
    /// What the call waits for (s4 §4.13).
    /// What the open `on`, which the entry names, waits for from outside the entry. None: it is the entry's own, or a hole's.
    /// What waits in the call's text for something outside it has its last word before the call.
    /// Whether the text of this entry, or of an entry inside it, made the blank.
    /// would wait for it.
    fn a_call_in_sight(&mut self, met: &Met, barred: bool) -> Option<On> {
    fn a_look_up_waits(&self, it: &Reading, named: &Named) -> Option<On> {
    fn a_term_in_a_type(&mut self, met: &Met) -> Option<On> {
    fn bars_a_term(&mut self, met: &Met) -> Option<On> {
    fn bars_side_conditions(&mut self, met: &Met) -> Option<On> {
    fn bars_the_hypotheses(&mut self, met: &Met) -> Option<On> {
    fn made_by_each(&self, met: &Met) -> Map<u32, Vec<BlankId>> {
    fn may_be_data(&mut self, cx: Cx, ty: Val) -> bool {
    fn of_the_text_around(&self, met: &Met, mut found: Vec<On>) -> Option<On> {
    fn open_among(&mut self, cx: Cx, these: Option<&[bool]>, levels: bool) -> Option<On> {
    fn open_in_reading(&mut self, met: &Met, it: &Reading, named: &Named) -> Option<On> {
    fn sees_of(&mut self, met: &Met, asked: bool) -> Vec<On> {
    fn variables_named(&mut self, met: &Met) -> Vec<bool> {
    fn waited_for(&self, found: Vec<On>, levels: bool) -> Option<On> {
    holds_data, holds_types, is_plainly_a_statement, is_plainly_data, may_hold_data,
    NoHypotheses(On),
    NoTerm(On),
    Open,
    pub fn ends_before(&self, b: BlankId, hole: BlankId) -> bool {
    pub fn hangs_on_a_hole(&self, on: On) -> bool {
    pub fn is_of_an_entry(&self, b: BlankId) -> bool {
    pub(crate) fn open_now(&mut self) -> Vec<On> {
    pub(super) fn call_waits_for(&mut self, met: &Met) -> Option<On> {
    pub(super) fn cannot_work_on_its_text(&mut self, met: &Met) -> bool {
    pub(super) fn comes_from_outside(&self, it: &Reading, named: &Named, on: On) -> Option<On> {
    pub(super) fn door(&mut self, met: &Met) -> Door {
    pub(super) fn goal_is_open(&mut self, met: &Met) -> bool {
    pub(super) fn has_an_open_equation(&mut self, met: &Met) -> bool {
    pub(super) fn holds_up_its_text(
    pub(super) fn lacks_side_conditions_alone(&mut self, met: &Met) -> bool {
    pub(super) fn last_words_inside(&mut self, met: &Met) -> Res {
    pub(super) fn made_by(&self, met: &Met, b: BlankId) -> bool {
    pub(super) fn made_in(&self, entry: u32, b: BlankId) -> bool {
    pub(super) fn meets_what_is_open(&mut self, it: &Reading, named: &Named) -> bool {
    pub(super) fn named_outside(&mut self, met: &Met) -> Named {
    pub(super) fn open_as_read(&mut self, cx: Cx, v: Val, found: &mut Vec<On>) {
    pub(super) fn own_are_gone(
    pub(super) fn passes_over_nothing(&mut self, met: &Met) -> bool {
    pub(super) fn read_in(&self, entry: u32, cx: Cx) -> bool {
    pub(super) fn sees(&mut self, met: &Met) -> Vec<On> {
    pub(super) fn still_open(&self, on: On) -> bool {
    pub(super) fn text_waits_for(&mut self, met: &Met) -> Option<On> {
    pub(super) fn variables_wait_for(&mut self, met: &Met) -> Option<On> {
    pub(super) fn waits_for_a_hole_too(&self, b: BlankId) -> bool {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is open in a call's sight: an entry's own blanks, and those from outside, for which it waits.
/// What text outside the entries names of the blanks that their reading made, each with what must be solved before that changes.
impl El<'_, '_> {
pub enum Door {
pub type Named = Map<On, On>;
use antt_tree::call::Form;
use antt_tree::syntax::{CallId, Tm as Text};
use antt_values::{BlankId, Entry, FIRST_BLANK, Map, Open, Set, Tag, Val, View};
use crate::unify::Problem;
use crate::wait::{Ending, Mark, On, Role};
use crate::{Cx, El, Goal, Res};
use super::plain::{
use super::{Arg, Met, Reading};
}
}
};
