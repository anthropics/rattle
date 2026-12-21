






        f.write_str("SessionId(..)")
        SessionId(std::ptr::from_ref(&self.0.0).addr())
        SessionToken(std::sync::Arc::new(TokenByte(0)))
        std::sync::Arc::strong_count(&self.0)
    #[cfg(test)]
    /// A new session's token.
    /// How many shares of the token there are, this one among them.
    /// The identity it stands for: the address of the byte, not of the handle on it, so it survives moves of the `Globals`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    pub(crate) fn id(&self) -> SessionId {
    pub(crate) fn new() -> SessionToken {
    pub(crate) fn shares(&self) -> usize {
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq, Eq, Default)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Debug)]
#[repr(align(128))]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What names a session, and a place in a context.
/// (`Globals::begin_checking` and a load's doors refuse such an item).
/// (a prepared item, a load's `Checking`, a `Judged`): while any share lives the byte is not freed, so no
/// A de Bruijn level: `Lvl(0)` is the outermost variable of the context.
/// A share of a session's identity token: the heap byte whose address is its [`SessionId`].
/// checked), and nothing else should live on a line that many threads write.
/// Identifies one [`crate::Globals`]: the address of a heap byte the session holds a share of for
/// its whole life ([`SessionToken`]; its prepared items, a load's `Checking` and each `Judged` hold
/// later session can be handed the same address. That is what lets a front door tell another
/// print it: by itself it holds no share, so once its session is gone it may equal a later
/// records the session it was opened for and `View::ev_in` checks it. It is not public, and `Debug` does not
/// session's prepared item from its own even after that other session is gone
/// session's, and a caller who kept one would take that session for the old one.
/// the other shares), so distinct among live sessions with no counter ([`SessionToken::id`]). A store
/// The session holds one, and so does everything made FOR it that can outlive it
/// The token's byte, alone on its cache lines: the share count that `Arc` keeps beside it is
/// written by every thread that checks an item (an item gives its share back where it is
impl SessionToken {
impl std::fmt::Debug for SessionId {
pub struct Lvl(pub u32);
pub(crate) struct SessionId(usize);
pub(crate) struct SessionToken(std::sync::Arc<TokenByte>);
struct TokenByte(u8);
}
}
