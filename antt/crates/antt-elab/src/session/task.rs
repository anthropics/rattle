
















                break (turn, walked, Some(its));
                let (walked, its) = it.ask(|r| Ask::Walk(all, r)).await;
            (made, Some(written))
            _ => None,
            asks,
            awaits: None,
            Begun::Again => {}
            Begun::OnceTheyAreFiled => filed = true,
            Begun::Over => return,
            Begun::ToRead(text) => read = Some(it.ask(|r| Ask::Read(text, r)).await),
            Begun::ToWalk(turn, all) => {
            Begun::Walked(turn, walked) => break (turn, walked, None),
            let (made, written) = it.ask(|r| Ask::Write(file, r)).await;
            reply.set(Some(()));
            rest: Box::pin(module(Asks(Rc::clone(&asks)))),
            Some(Awaits::Modules(until, _)) => Some(until),
            task.awaits = Some(Awaits::Modules(until, reply));
            }
        ask
        assert_eq!(stands.is_pending(), ask.is_some(), "resumed with no reply");
        Box<Turn>,
        Box<Walked>,
        if let Some(Ask::Wait(until, reply)) = task.goes_on() {
        if let Some(Awaits::Modules(_, reply)) = self.awaits.take() {
        it.ask(|r| Ask::Wait(Until::Imports { filed }, r)).await;
        let ask = self.asks.take();
        let asks = Reply::default();
        let mut task = Task {
        let reply = Reply::default();
        let stands = (self.rest.as_mut()).poll(&mut Context::from_waker(Waker::noop()));
        Lined::ToWrite(file) => {
        Lined::Written(made, written) => (made, written),
        match it.ask(|r| Ask::Begin(read.take(), r)).await {
        match self.awaits {
        Option<Box<Tables>>,
        Reply<Box<Closing>>,
        self.0.set(Some(what(Rc::clone(&reply))));
        std::future::poll_fn(|_| reply.take().map_or(Poll::Pending, Poll::Ready)).await
        task
        }
        }
        }
        }
        }
        };
    ),
    /// `None`: it gets no file
    /// All of that is filed.
    /// All that it imports or names by a path is made. `filed`: and has its file and its report.
    /// it needs other modules than was known, or another file, or its turn
    /// It stands at its first wait.
    /// on the loop's own thread
    /// the file was taken, or the module stopped
    /// What it asks next. `None`: it has ended. If it waited for modules, the caller says that they have come.
    Again,
    asks: Reply<Ask>,
    async fn ask<T>(&self, what: impl FnOnce(Reply<T>) -> Ask) -> T {
    Begin(Option<Box<Reading>>, Reply<Begun>),
    Box<Closing>,
    Close(
    File(Box<Closing>, Option<Encoded>, Reply<()>),
    File(Reply<Written>),
    Files,
    Imports { filed: bool },
    it.ask(|r| Ask::File(made, written, r)).await;
    it.ask(|r| Ask::Wait(Until::Files, r)).await;
    let (made, written) = match it.ask(|r| Ask::Lines(made, r)).await {
    let (mut filed, mut read) = (false, None);
    let (turn, walked, its) = loop {
    let made = it.ask(|r| Ask::Close(turn, walked, its, r)).await;
    Lines(Box<Closing>, Reply<Lined>),
    Modules(Until, Reply<()>),
    OnceTheyAreFiled,
    Option<(std::path::PathBuf, Option<std::path::PathBuf>)>,
    Over,
    pub awaits: Option<Awaits>,
    pub(super) fn goes_on(&mut self) -> Option<Ask> {
    pub(super) fn new() -> Task {
    pub(super) fn waits_until(&self) -> Option<Until> {
    Read(Box<ToRead>, Reply<Box<Reading>>),
    Reading(Reply<Box<Reading>>),
    rest: std::pin::Pin<Box<dyn Future<Output = ()>>>,
    ToRead(Box<ToRead>),
    ToWalk(Box<Turn>, Box<ToMake>),
    ToWrite(Box<File>),
    ToWrite,
    Wait(Until, Reply<()>),
    Walk(Box<ToMake>, Reply<(Box<Walked>, Box<Tables>)>),
    Walk(Reply<(Box<Walked>, Box<Tables>)>),
    Walked(Box<Turn>, Box<Walked>),
    Write(Box<File>, Reply<Written>),
    Written(Box<Closing>, Option<Encoded>),
    }
    }
    }
    }
    };
    };
#[derive(Clone, Copy)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A module's task: what is done for one module, in order, and what it waits for. The checking loop ([`super::elaborate_graph`]) resumes a task when that has come, and
//! does the steps that need the import graph or the cache. The rest runs on the pool. A task that waits holds no thread.
/// [`super::walks::Pool::write`]
/// What a task that has stopped is to be given.
/// What comes of judging the cached file, and of going by the names of the text.
async fn module(it: Asks) {
impl Asks {
impl Task {
pub(super) enum Ask {
pub(super) enum Awaits {
pub(super) enum Begun {
pub(super) enum Lined {
pub(super) enum Until {
pub(super) struct Task {
pub(super) type Encoded = Result<crate::artifact::Written, crate::artifact::NotWritten>;
pub(super) type Reply<T> = Rc<Cell<Option<T>>>;
struct Asks(Reply<Ask>);
type File = (
use std::cell::Cell;
use std::rc::Rc;
use std::task::{Context, Poll, Waker};
use super::walks::{Closing, Reading, Tables, ToMake, ToRead, ToWrite, Turn, Walked, Written};
}
}
}
}
}
}
}
}
}
