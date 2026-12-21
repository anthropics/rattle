// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A call of a tactic: its options and the list that it takes.

use super::*;

/// The items of a sequence read so far.
pub(super) struct ReadSoFar {
    pub(super) items: Vec<SeqItem>,
    /// [`fixity::closing_parts`] of the sequence, or of the Σ body being read; computed once. `None`: that reading lacked a fixity
    pub(super) closing: std::cell::OnceCell<Option<Box<[u32]>>>,
    /// What `closing` said of a part before a tactic's name that could take the next item: where the part begins, whether it closes a bracket, and the name's place. The resolved sequence must agree
    pub(super) taken: std::cell::RefCell<Vec<(u32, Option<bool>, Span)>>,
}

impl ReadSoFar {
    pub(super) fn with_room(items: usize) -> ReadSoFar {
        ReadSoFar {
            items: Vec::with_capacity(items),
            closing: Default::default(),
            taken: Default::default(),
        }
    }
}

impl<'a, 't> Scoper<'a, 't> {
    /// A call of a tactic (spec §4.13): its name, written `written`, stands at `head`, and takes the next items of its
    /// sequence, `rest`, by the first of the tactic's shapes that fits ([`crate::tactic::ill_shaped`] says how), place by place. Each
    /// place takes one item, an atom, as the arguments of `coe` are atoms, and what ends the sequence (`rw L λ x. e`) is its last item.
    /// As an argument ([`Self::is_an_argument`]) the name takes nothing.
    /// Never inlined, as [`Self::item_qname`] is not.
    #[inline(never)]
    pub(super) fn tactic_call(
        &mut self,
        tactic: TacticAt,
        written: &str,
        head: Span,
        before: (Option<&ReadSoFar>, usize),
        rest: &mut std::slice::Iter<'a, Item>,
    ) -> SResult<SeqItem> {
        use crate::tactic::{Former, Place, Shape};
        self.calls_read += 1;
        if self.pattern_mode {
            return self.err(head, Plain::NotAPattern);
        }
        self.probe(head)?;
        match Former::of(tactic.shapes) {
            Some(Former::And) => return Ok(SeqItem::Joins(true, head)),
            Some(Former::Or) => return Ok(SeqItem::Joins(false, head)),
            Some(Former::Forall) => return self.no_face_here("∀", head),
            _ => {}
        }
        let mut nothing = [].iter();
        let at_stake = self.could_take(&tactic, rest.as_slice()).then_some(head);
        let rest = match self.is_an_argument(before, rest.as_slice(), at_stake)? {
            // (Where a `*` may lend names, what stands before may be an operator's part. The items after the name are then read by themselves, so that none is left unread.)
            true if let Some(why) = self.names_may_be_lent.clone() => {
                // (the check reads the set's path, so a reading ahead has to)
                _ = self.its_own_set(&tactic, head);
                let unknown = grp!(self).refused(why);
                return Ok(self.operand(unknown, head));
            }
            true => {
                self.among_arguments(&tactic, written, head, rest.as_slice())?;
                &mut nothing
            }
            false => rest,
        };
        let mut words = 0;
        let after = rest.as_slice();
        // The shapes that fit what has been read so far, each with its number, in their order. One is always left, by what
        // held of the shapes when the tactic's row was entered ([`crate::tactic::ill_shaped`], which says how a call is read).
        let mut fitting: Vec<(usize, &Shape)> = tactic.shapes.iter().enumerate().collect();
        let mut args = Vec::new();
        let shape = loop {
            let (k, ahead) = (args.len() + words, rest.as_slice());
            // A word is known once the places before it have been read: by its spelling, bare, and by there being an item
            // for each place of its shape that is still to come. What else is so spelled has no say.
            let is_here = |(_, s): &(usize, &Shape)| match s.places.get(k) {
                Some(Place::Word(w)) => {
                    matches!(ahead.get(..s.places.len() - k), Some([Item::Name(t), then @ ..])
                        if !self.toks.is_escaped(*t) && self.text(*t) == *w && !then.iter().any(|it| self.ends_a_call(it)))
                }
                _ => false,
            };
            match fitting.iter().any(is_here) {
                true => fitting.retain(is_here),
                false => fitting.retain(|(_, s)| !matches!(s.places.get(k), Some(Place::Word(_)))),
            }
            // (of the shapes left, those that go on agree on this place, and at most one ends here)
            let ends_here = (fitting.iter().find(|(_, s)| s.places.len() == k)).map(|(n, _)| *n);
            // (where a shape can end and an option stands, the places end: `search depth 7` has no list)
            if let Some(number) = ends_here
                && self.option_ahead(tactic.options, ahead).is_some()
            {
                break number;
            }
            let goes_on = fitting.iter().find_map(|(_, s)| s.places.get(k));
            let a_word = matches!(goes_on, Some(Place::Word(_)));
            let taken = (ahead.first()).filter(|it| a_word || !self.ends_a_call(it));
            let (Some(place), Some(it)) = (goes_on, taken) else {
                match ends_here {
                    Some(number) => break number,
                    None => {
                        let wants = Self::tactic_wants(written, tactic.shapes, args.len());
                        return self.err(head, wants);
                    }
                }
            };
            rest.next();
            fitting.retain(|(_, s)| s.places.len() > k);
            let next = (it, rest.as_slice().first());
            self.note_an_options_word(&tactic, written, next, ends_here.is_some());
            match place {
                Place::Word(_) => {
                    let to = LeadsTo {
                        site: tactic.site,
                        item: Some(tactic.row),
                    };
                    self.record(self.item_span(it), to, ResKind::Tactic);
                    words += 1;
                }
                Place::Term => args.push(self.tactic_atom(it, rest)?),
                Place::List => args.push(self.tactic_list(it, rest)?),
            }
        };
        // The options: a word and a numeral each, in any order ([`crate::tactic::Opt`]).
        let mut options: Vec<(usize, u64)> = Vec::new();
        // (not one that a bare call before it has too: that is refused as a name)
        while let Some((which, digits)) = self.option_ahead(tactic.options, rest.as_slice())
            && (self.a_word_left_behind.as_ref())
                .is_none_or(|it| it.0 != self.item_span(&rest.as_slice()[0]))
        {
            let (word, numeral) = (rest.next().expect("ahead"), rest.next().expect("ahead"));
            let spelled = tactic.options[which].word;
            // (the word could go on from the call: as a part of an operator, or as an argument of a call that states its type)
            if self.ops_at(before.1).is_part(spelled)
                || tactic.shapes[shape].mode == crate::tactic::Mode::Synth
                    && (self.lookup_local(spelled).is_some()
                        || self.is_refused_here(spelled)
                        || self.lookup_pending(spelled).is_some()
                        || self.lookup_frames(spelled).is_some())
            {
                return self.finds_cold(self.item_span(word), |_| {
                    crate::matter::scope::Finding::OptionOrArgument {
                        tactic: Self::tactic_as_called(written),
                        option: Self::word_of_a_tactic(spelled),
                    }
                });
            }
            if options.iter().any(|(earlier, _)| *earlier == which) {
                return self.finds_cold(self.item_span(word), |_| {
                    crate::matter::scope::Finding::OptionOfATacticTwice {
                        tactic: Self::tactic_as_called(written),
                        option: Self::word_of_a_tactic(spelled),
                    }
                });
            }
            let Ok(n) = digits.parse() else {
                return self.finds_cold(self.item_span(numeral), |_| {
                    crate::matter::scope::Finding::NumberOfAnOptionTooLarge {
                        option: Self::word_of_a_tactic(spelled),
                        most: u64::MAX,
                    }
                });
            };
            let to = LeadsTo {
                site: tactic.site,
                item: Some(tactic.row),
            };
            self.record(self.item_span(word), to, ResKind::Tactic);
            options.push((which, n));
        }
        if let [next, after @ ..] = rest.as_slice() {
            self.note_an_options_word(&tactic, written, (next, after.first()), true);
        }
        // (the call reaches to the last item taken)
        let span = match after.len() - rest.as_slice().len() {
            0 => head,
            taken => head.join(self.item_span(&after[taken - 1])),
        };
        let (g, all) = (grp!(self), "one for each place of its shape");
        let n = match Former::of(tactic.shapes) {
            Some(Former::V) => g.v(args.try_into().expect(all), span),
            Some(Former::Vin) => g.vin(args.try_into().expect(all), span),
            Some(Former::Vproj) => g.vproj(args.try_into().expect(all), span),
            Some(Former::InS) => g.in_s(args.pop().expect(all), span),
            Some(Former::OutS) => g.out_s(args.pop().expect(all), span),
            Some(Former::And | Former::Or | Former::Forall) => unreachable!("read above"),
            None => g.tactic_with(tactic.row, shape, head, args, options, span),
        };
        let n = self.with_its_own_set(n, &tactic, head);
        Ok(self.operand(n, span))
    }

    /// `call`, with [`Self::its_own_set`].
    pub(super) fn with_its_own_set(&mut self, call: Node, tactic: &TacticAt, at: Span) -> Node {
        match self.its_own_set(tactic, at) {
            Some(set) => grp!(self).with_its_own_set(call, set, at),
            None => call,
        }
    }

    /// The set that `tactic` names ([`crate::tactic::Tactic::its_own_set`]), read as a whole path at `at`, or, in a term that a front end hands over, taken from an import that the front end states, if there is one. It is not read in the set's own library.
    fn its_own_set(&mut self, tactic: &TacticAt, at: Span) -> Option<GlobalId> {
        use antt_text::show::first_name;
        let (module, name) = tactic.set?.rsplit_once('.')?;
        let here = self.module_name.as_deref().map(first_name);
        if here == Some(first_name(module)) {
            return None;
        }
        let whole = format!("{module}.{name}");
        let asked = crate::session::tree::asked_to_write(&self.mounts, &whole);
        self.asked_outside.borrow_mut().extend(asked);
        let (names, rooted) = (&*self.mounts.written(&whole).into_owned(), true);
        let stated = (self.available.get(module)).filter(|_| self.mentioned.is_none());
        let stated = stated.and_then(|it| Some((std::sync::Arc::clone(it.as_ref().ok()?), name)));
        let found = stated.or_else(|| self.module_path_read(Dotted { names, rooted }, at));
        // (another library may be mounted at that path)
        let covered = !self.mounts.readings(names).any(|it| it == whole);
        let found = found.filter(|_| !covered);
        let rows = (found.as_ref()).map(|(table, rest)| self.asked.named(table, rest));
        let Some([row]) = rows.as_deref() else {
            self.lacks_its_own_set(module, names, covered);
            return None;
        };
        self.notes_the_home_of(row.global, at);
        Some(row.global)
    }

    /// A call goes on without a set of `module`, whose path this text writes `written`; `covered`: that leads into another library. That stops the module, unless the call stands in a probe, or in a term
    /// whose front end states nothing of the set's library, or, if `module` is built in, does not state that.
    #[cold]
    fn lacks_its_own_set(&self, module: &str, written: &str, covered: bool) {
        let from = match crate::session::is_builtin_module(module) {
            true => module,
            false => antt_text::show::first_name(module),
        };
        let stated = |path: &String, _: &Loaded| ModuleExports::seen_whole_from(from, path);
        let wanted = covered
            || self.mentioned.is_some()
            || self.held(from).is_some()
            || self.available.any(stated);
        // (a stop that is noted already is kept)
        if !wanted || self.in_a_probe || self.asked.went_on_in_vain() {
            return;
        }
        let above =
            |path| std::iter::successors(Some(path), |it: &&str| Some(it.rsplit_once('.')?.0));
        match (above(module).chain(above(written))).find_map(|it| self.available.get(it)) {
            Some(Err(why)) => self.asked.cannot_use(module, why),
            _ => {
                let set = crate::names::shown(&written);
                let why = format!(
                    "a tactic called here needs the set `{set}`, which cannot be named from here"
                );
                self.asked.cannot_use(module, &WhyNot::whole(why))
            }
        }
    }

    /// Notes `it`, an item that a call of `tactic` takes for a place or that follows the call, if it is a bare option's word: `tactic`'s own with no numeral in `after`
    /// ([`Self::a_word_with_no_numeral`]), or another tactic's with a numeral in `after`, if the call `may_end` before it ([`Self::anothers_option`]).
    fn note_an_options_word(
        &mut self,
        tactic: &TacticAt,
        written: &str,
        (it, after): (&Item, Option<&Item>),
        may_end: bool,
    ) {
        let Item::Name(name) = it else { return };
        if self.toks.is_escaped(*name) {
            return;
        }
        let (at, word) = (self.span(*name), self.text(*name));
        let own = tactic.options.iter().find(|o| o.word == word);
        match (own, matches!(after, Some(Item::Numeral(_)))) {
            (Some(o), false) => self.a_word_with_no_numeral = Some((at, written.into(), o.word)),
            (None, true)
                if may_end
                    && crate::tactic::Former::of(tactic.shapes).is_none()
                    && crate::elab::forms::is_an_options_word(word) =>
            {
                self.anothers_option = Some((at, written.into(), tactic.options));
            }
            _ => {}
        }
    }

    /// The option that stands at the head of `ahead`, if one does: one of `options`' words, written bare, and then a numeral. Which option it is, and the numeral's
    /// digits. It goes by the spelling alone; the caller refuses a word that has another meaning there.
    fn option_ahead(
        &self,
        options: &'static [crate::tactic::Opt],
        ahead: &[Item],
    ) -> Option<(usize, String)> {
        let [Item::Name(word), Item::Numeral(numeral), ..] = ahead else {
            return None;
        };
