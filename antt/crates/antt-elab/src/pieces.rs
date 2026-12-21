// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Long lists that begin alike. A host can state the same few hundred imports for thousands of modules, and a check keeps lists over those imports for each.

use std::hash::BuildHasher;
use std::sync::Arc;

/// A list in pieces of `N`, which other lists may hold too ([`Pieces::cut`]), and what is left over.
pub(crate) struct InPieces<T, const N: usize> {
    whole: Box<[Arc<[T; N]>]>,
    rest: Box<[T]>,
}

impl<T, const N: usize> Default for InPieces<T, N> {
    fn default() -> Self {
        Vec::new().into()
    }
}

/// It shares nothing.
impl<T, const N: usize> From<Vec<T>> for InPieces<T, N> {
    fn from(mut rest: Vec<T>) -> Self {
        crate::hash::fit(&mut rest);
        let (whole, rest) = (Box::default(), rest.into());
        InPieces { whole, rest }
    }
}

impl<T, const N: usize> InPieces<T, N> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
        (self.whole.iter().flat_map(|piece| piece.iter())).chain(&self.rest)
    }

    pub(crate) fn get(&self, at: usize) -> Option<&T> {
        match self.whole.get(at / N) {
            Some(piece) => Some(&piece[at % N]),
            None => self.rest.get(at - self.whole.len() * N),
        }
    }

    /// The entries that nothing else holds (no other list, and no [`Pieces`]), for whoever frees a chain of such lists by a loop.
    pub(crate) fn into_its_own(self) -> impl Iterator<Item = T> {
        let alone = self.whole.into_iter().filter_map(Arc::into_inner);
        alone.flatten().chain(self.rest)
    }
}

/// The pieces cut so far, by a hash of their entries' marks. A piece kept here stays alive, so the addresses in its marks stay its own.
pub(crate) struct Pieces<T, const N: usize>(crate::hash::Map<u64, Arc<[T; N]>>);

impl<T, const N: usize> Default for Pieces<T, N> {
    fn default() -> Self {
        Pieces(Default::default())
