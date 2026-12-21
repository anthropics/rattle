

















                (found_by(&module, &*resolve) == found).then_some(())?;
                *open = None;
                // (a file may have changed since the caller's resolver read it)
                asks: asked,
                built_in: Default::default(),
                check_and_hold((&path, &src), &module, &mut *resolve, asked, Some(more)).transpose()
                it.unwrap_or_else(|it| std::panic::resume_unwind(it))?
                let (module, mut resolve) = resolver_under(&path, said, how, noted).ok()?;
                let asked = (opts, (None, kept), gather);
                let how = (stack, &crate::interface::Taken::Mounted);
                let opts = CheckOptions { limits, ..opts };
                made: answers.clone(),
                may: false.into(),
                nodes: None.into(),
                opts: Default::default(),
                watches,
            #[cfg(test)]
            (it.globals).set_limits(it.globals.limits().with_stack(limits.stack));
            *open = None;
            _ = answers.send(Made::Over(over));
            asks: Some(asks),
            it
            it.asks.as_ref()?.send(ask()).ok()?;
            let check = || {
            let limits = opts.limits.with_stack(stack);
            let more = More {
            let new = open.insert(self.opens(of, ask())?);
            let over = std::panic::catch_unwind(std::panic::AssertUnwindSafe(check));
            let stack = bytes.map_or(like, antt_terms::StackBudget::at_thread_entry);
            looked,
            made,
            Made::Apart(it) => Ok(it),
            Made::Over(it) => {
            new.made.recv().ok()
            of,
            open: RefCell::default(),
            opened: Cell::default(),
            Some(it.made.recv().ok()?).filter(|it| matches!(it, Made::Apart(_)))
            thread: Some(thread.spawn(session).ok()?),
            watches,
            }
            };
            };
        !(self.has_handed_over() && errors.any(|it| shared(it.limit)))
        #[cfg(test)]
        &'a self,
        &self,
        (module, resolve): (&str, &mut Resolve<'_>),
        (module, told): (&str, &OfTheNamed),
        (open.iter()).for_each(|it| looked.absorb(&it.looked));
        (path, src): (&Path, &str),
        (said, looked): (&Located, &Looked),
        ..all.clone()
        .then(|| [key_prefix_under(opts, false), rest].concat())
        // [`of_the_text`]
        // `Surface` and `fillings` set these alike
        // in the key's prefix
        _ = self.thread.take().map(|it| it.join());
        all: &CheckOptions,
        allow_holes: _,
        allow_holes: its.allow_holes,
        asked: &Asked,
        axioms,
        by_statement,
        cache: Some(cache),
        cache_below,
        carry: None,
        computed_types: _,
        computed_types: its.computed_types,
        folds: _,
        for_a_report: false,
        heads: _,
        Held {
        implicits_shown: _,
        implicits_shown: its.implicits_shown,
        interfaces: crate::interface::Taken::Mounted,
        item_encoder: _,
        keeps_files: _,
        keeps_records: _,
        keeps_records: its.keeps_records,
        kernel: _,
        let ((asks, asked), (answers, made)) = (channel(), channel());
        let ((path, said, found, _), noted) = (of.clone(), looked.clone());
        let (found, under) = (found_by(module, resolve), loads_by(&asked.0)?);
        let (limits, plugins) = (asked.0.limits, resolve.plugins());
        let (looked, watches) = (Looked::noted(), self.watches);
        let (src, (opts, kept, gather)) = ask;
        let (src, (opts, kept, gather)) = serves.then(|| self.asks.recv().ok())??;
        let again = open.as_ref().filter(|it| it.of == of).and_then(|it| {
        let ask = || (Arc::<str>::from(src), asked.clone());
        let bytes = like.is_limited().then(|| like.bytes());
        let first = self.nodes.get().unwrap_or(nodes);
        let like = opts.limits.stack;
        let made = again.or_else(|| {
        let made = match made {
        let made = of_the_root(made, module).for_the_editor(&told.text.borrow(), seen);
        let mut errors = (own.decls.iter().flat_map(|it| &it.errors)).chain(&own.stopped);
        let mut open = self.open.borrow_mut();
        let nodes = made.globals.terms().final_lengths()[0];
        let of = (path.to_path_buf(), said.clone(), found, under);
        let seen = told.for_the_editor.take()?;
        let serves = nodes <= 2 * first && made.all_caught().is_empty();
        let session = move || {
        let shared = |it| matches!(it, Some(Ids | Arena | Memory | Stack));
        let thread = std::thread::Builder::new().name("antt-session".into());
        let thread = thread.stack_size(bytes.unwrap_or(antt_terms::STACK_BYTES));
        limits: _,
        lists_tactics: _,
        made: LibraryChecked,
        natives: _,
        no_advice: false,
        normal_form_of: _,
        normal_form_of: its.normal_form_of,
        parse_module(src, token::Guests::new(&plugins, limits.stack)).ok()?;
        parts_of_the_goal: _,
        passes,
        places: None,
        progress: None,
        record_info: true,
        return None;
        self.asks = None;
        self.made.send(Made::Apart(made)).ok()?;
        self.nodes.get().is_some()
        self.nodes.set(Some(first));
        self.opened.update(|it| it + 1);
        session_wanted: false,
        shows_goals: _,
        Some((src, self.opts.push(of_the_text(all, opts))))
        Some(made.map(|mut it| {
        Some(Open {
        told.gather.set(gather);
        told.kept.set(kept);
        told.text.replace(Arc::clone(&src));
        types_within: _,
        types_within: its.types_within,
        use Limit::{Arena, Ids, Memory, Stack};
        whole_types: _,
        whole_types: its.whole_types,
        }
        })
        }))
        });
        })?;
        };
        };
    #[cfg(test)]
    (room && cache_below.is_empty() && passes.is_empty())
    ) -> Option<(Arc<str>, &'a CheckOptions)> {
    ) -> Option<Result<Checked, SessionRefused>> {
    // (under a limit the arena and the thread's stack would take the room of other sessions)
    /// `false`: a new session may have the room that `own` lacked.
    /// `watches`: files may change between two checks, so all that the session has read is read again before each.
    /// As a check by need of `src`, with the resolver that `said` gives. `looked` is told where the session looked for files. `None`: the caller is to open a session itself.
    /// Hands `made` over, and waits for the next text. `None`: there is none, a check of antt's failed, or what the texts have left behind outweighs what they share.
    /// how many nodes the arena had when the first text was handed over
    /// how many sessions it has opened
    /// The session is over. Its answer counts for its first text alone.
    /// whether files may change between two texts
    /// whether this attempt makes the text apart
    Apart(Checked),
    asks: Option<Sender<Ask>>,
    asks: Receiver<Ask>,
    CheckOptions {
    else {
    fn drop(&mut self) {
    fn opens(&self, of: Of, ask: Ask) -> Option<Open> {
    format!("{module} {interfaces:?} {:?}", plugins.absent())
    let CheckOptions {
    let interfaces = crate::interface::sums(plugins.interfaces().iter());
    let plugins = resolve.plugins();
    let rest = format!("{cache:?} {axioms:?} {by_statement}").into_bytes();
    let room = antt_text::pool::limit_on_stacks().is_none();
    looked: Looked,
    made: Receiver<Made>,
    made: Sender<Made>,
    nodes: Cell<Option<usize>>,
    of: Of,
    open: RefCell<Option<Open>>,
    opts: crate::appended::Appended<CheckOptions>,
    Over(std::thread::Result<Option<Result<Checked, SessionRefused>>>),
    pub built_in: RefCell<Map<Site, String>>,
    pub fn new(watches: bool) -> Held {
    pub may: Cell<bool>,
    pub watches: bool,
    pub(crate) fn check(
    pub(crate) opened: Cell<usize>,
    pub(super) fn had_room(&self, own: &ModuleReport) -> bool {
    pub(super) fn has_handed_over(&self) -> bool {
    pub(super) fn next<'a>(
    thread: Option<std::thread::JoinHandle<()>>,
    watches: bool,
    }
    }
    }
    }
    }
    }
    }
    }
    } = opts
    };
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! ([`Globals::hand_apart`]) and a part of the table that is never set aside, so no text sees another. The session waits on a thread of its own.
//! One session for many texts of one module. What the module imports is judged and loaded once. Each text is made APART, with a hand of the kernel whose items never settle
/// All the other options, if a session under them can be held.
/// For the checks of one text after another by an editor or `antt info` ([`crate::ide::Surface::holding`], [`crate::fillings::answer_in`]). It holds the session of the last one, with its memory, and checks as a new session would.
/// The file, what its project file says, [`found_by`] and [`loads_by`].
/// The options, whether the editor keeps the session, and what the text gathers.
/// The session thread's end of the two channels.
/// The session's options, with what `its` asks of the named text alone.
/// What a resolver has found as it was made: the module's name, the interfaces' sums, and what they stand for.
enum Made {
fn found_by(module: &str, resolve: &Resolve<'_>) -> String {
fn loads_by(opts: &CheckOptions) -> Option<Vec<u8>> {
impl Drop for Open {
impl Held {
impl More {
pub struct Held {
pub(super) fn of_the_text(all: &CheckOptions, its: CheckOptions) -> CheckOptions {
pub(super) struct More {
struct Open {
type Ask = (Arc<str>, Asked);
type Asked = (CheckOptions, bool, Gather);
type Of = (PathBuf, Located, String, Vec<u8>);
use crate::project::Looked;
use std::cell::{Cell, RefCell};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::mpsc::{Receiver, Sender, channel};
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
