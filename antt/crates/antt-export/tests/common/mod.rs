






            .unwrap_or_else(|e| panic!("{}: an accept fixture is refused: {e}", p.display()));
        (p.display().to_string(), s)
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        let text = std::fs::read_to_string(&p).expect("readable");
        s.load(&text)
    antt_export::file::write_under::<antt_elab::session::kernel::Decides>(g, &HEADER)
    build: "a build",
    fixtures::accepted().into_iter().map(|p| {
    loaded().map(|(path, s)| (path, s.into_globals()))
    made_by: "a test",
    })
#![allow(dead_code)] // (each test file uses its part)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the tests share: the accept fixtures' sessions, one at a time, and a reader of the file.
/// address space, and a run under `ulimit -v` has not room for hundreds.
/// Each accept fixture's path and session, one at a time: each session reserves some 27 GiB of
/// Each accept fixture's path and what its session holds.
/// The file of a session that the judge has checked.
mod fixtures;
pub const HEADER: antt_export::file::Header<'static> = antt_export::file::Header {
pub fn loaded() -> impl Iterator<Item = (String, antt_text::Session)> {
pub fn sessions() -> impl Iterator<Item = (String, Globals)> {
pub fn written(g: &Globals) -> Vec<u8> {
pub mod reader;
use antt_elab::session::kernel::core_session;
use antt_terms::Globals;
}
}
}
};
