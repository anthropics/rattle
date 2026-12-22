












                    its
                    let its = Arc::new(its);
                    self.0.insert(hash, Arc::clone(&its));
                _ => {
                Some(kept) if kept.each_ref().map(&mark) == marks => Arc::clone(kept),
                }
            let hash = antt_terms::store::FixedState::default().hash_one(&marks);
            let its: [T; N] = std::array::from_fn(|_| list.next().expect("they were counted"));
            let list = at.iter().map(|&at| Arc::clone(&all[at])).collect();
            let marks = its.each_ref().map(&mark);
            match self.0.get(&hash) {
            None => self.rest.get(at - self.whole.len() * N),
            pieces.cut(list, Arc::as_ptr)
            Some(piece) => Some(&piece[at % N]),
            }
        &mut self,
        (self.whole.iter().flat_map(|piece| piece.iter())).chain(&self.rest)
        // (a block of its own size: `collect` would keep the list's)
        alone.flatten().chain(self.rest)
        assert!((0..9).all(|at| b.get(at) == b.iter().nth(at)));
        assert!(a.into_its_own().map(|it| *it).eq([3, 4, 5, 6]));
        assert!(Arc::ptr_eq(&a.whole[0], &b.whole[0]) && !Arc::ptr_eq(&a.whole[1], &b.whole[1]));
        assert!(b.iter().map(|it| **it).eq([0, 1, 2, 3, 4, 7, 8, 6]));
        crate::hash::fit(&mut rest);
        drop(pieces);
        InPieces { whole, rest }
        InPieces { whole, rest }
        let (a, b) = (cut(&[0, 1, 2, 3, 4, 5, 6]), cut(&[0, 1, 2, 3, 4, 7, 8, 6]));
        let (pieces, mut list) = (list.len() / N, list.into_iter());
        let (whole, rest) = (Box::default(), rest.into());
        let all = Vec::from_iter((0..9).map(Arc::new));
        let alone = self.whole.into_iter().filter_map(Arc::into_inner);
        let mut cut = |at: &[usize]| {
        let mut pieces = Pieces::<Arc<u32>, 3>::default();
        let mut rest = Vec::with_capacity(list.len());
        let piece = |_| {
        let rest = rest.into();
        let whole = (0..pieces).map(piece).collect();
        list: Vec<T>,
        mark: impl Fn(&T) -> M,
        match self.whole.get(at / N) {
        Pieces(Default::default())
        rest.extend(list);
        Vec::new().into()
        }
        };
        };
    #[test]
    ) -> InPieces<T, N> {
    /// `list` in pieces, sharing each that was cut before. Entries with equal marks must be interchangeable, and an entry must keep alive the addresses in its mark.
    /// The entries that nothing else holds (no other list, and no [`Pieces`]), for whoever frees a chain of such lists by a loop.
    fn default() -> Self {
    fn default() -> Self {
    fn from(mut rest: Vec<T>) -> Self {
    fn lists_that_begin_alike_share_their_pieces_and_read_as_they_were_given() {
    pub(crate) fn cut<M: std::hash::Hash + Eq>(
    pub(crate) fn get(&self, at: usize) -> Option<&T> {
    pub(crate) fn into_its_own(self) -> impl Iterator<Item = T> {
    pub(crate) fn iter(&self) -> impl Iterator<Item = &T> {
    rest: Box<[T]>,
    use super::*;
    whole: Box<[Arc<[T; N]>]>,
    }
    }
    }
    }
    }
    }
    }
    }
#[cfg(test)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Long lists that begin alike. A host can state the same few hundred imports for thousands of modules, and a check keeps lists over those imports for each.
/// A list in pieces of `N`, which other lists may hold too ([`Pieces::cut`]), and what is left over.
/// It shares nothing.
/// The pieces cut so far, by a hash of their entries' marks. A piece kept here stays alive, so the addresses in its marks stay its own.
impl<T, const N: usize> Default for InPieces<T, N> {
impl<T, const N: usize> Default for Pieces<T, N> {
impl<T, const N: usize> From<Vec<T>> for InPieces<T, N> {
impl<T, const N: usize> InPieces<T, N> {
impl<T, const N: usize> Pieces<T, N> {
mod tests {
pub(crate) struct InPieces<T, const N: usize> {
pub(crate) struct Pieces<T, const N: usize>(crate::hash::Map<u64, Arc<[T; N]>>);
use std::hash::BuildHasher;
use std::sync::Arc;
}
}
}
}
}
}
}
