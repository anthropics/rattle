// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A module's task: what is done for one module, in order, and what it waits for. The checking loop ([`super::elaborate_graph`]) resumes a task when that has come, and
//! does the steps that need the import graph or the cache. The rest runs on the pool. A task that waits holds no thread.

use super::walks::{Closing, Reading, Tables, ToMake, ToRead, ToWrite, Turn, Walked, Written};
use std::cell::Cell;
use std::rc::Rc;
use std::task::{Context, Poll, Waker};

async fn module(it: Asks) {
    let (mut filed, mut read) = (false, None);
    let (turn, walked, its) = loop {
        it.ask(|r| Ask::Wait(Until::Imports { filed }, r)).await;
        match it.ask(|r| Ask::Begin(read.take(), r)).await {
            Begun::Over => return,
            Begun::Again => {}
            Begun::OnceTheyAreFiled => filed = true,
            Begun::ToRead(text) => read = Some(it.ask(|r| Ask::Read(text, r)).await),
            Begun::ToWalk(turn, all) => {
                let (walked, its) = it.ask(|r| Ask::Walk(all, r)).await;
                break (turn, walked, Some(its));
            }
            Begun::Walked(turn, walked) => break (turn, walked, None),
        }
    };
    let made = it.ask(|r| Ask::Close(turn, walked, its, r)).await;
    it.ask(|r| Ask::Wait(Until::Files, r)).await;
    let (made, written) = match it.ask(|r| Ask::Lines(made, r)).await {
        Lined::ToWrite(file) => {
            let (made, written) = it.ask(|r| Ask::Write(file, r)).await;
            (made, Some(written))
        }
        Lined::Written(made, written) => (made, written),
    };
    it.ask(|r| Ask::File(made, written, r)).await;
}

#[derive(Clone, Copy)]
pub(super) enum Until {
    /// All that it imports or names by a path is made. `filed`: and has its file and its report.
    Imports { filed: bool },
    /// All of that is filed.
    Files,
}

/// What comes of judging the cached file, and of going by the names of the text.
pub(super) enum Begun {
    /// the file was taken, or the module stopped
    Over,
    /// it needs other modules than was known, or another file, or its turn
    Again,
    OnceTheyAreFiled,
    ToRead(Box<ToRead>),
    ToWalk(Box<Turn>, Box<ToMake>),
    /// on the loop's own thread
    Walked(Box<Turn>, Box<Walked>),
}

pub(super) type Encoded = Result<crate::artifact::Written, crate::artifact::NotWritten>;

/// [`super::walks::Pool::write`]
type File = (
    Box<Closing>,
    ToWrite,
    Option<(std::path::PathBuf, Option<std::path::PathBuf>)>,
);

pub(super) enum Lined {
    ToWrite(Box<File>),
    /// `None`: it gets no file
    Written(Box<Closing>, Option<Encoded>),
}

