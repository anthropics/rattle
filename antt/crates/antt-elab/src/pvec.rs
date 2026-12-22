




















                    *last = Rc::new(copy);
                    copy.extend_from_slice(last);
                    copy.push(x);
                    let mut copy = Vec::with_capacity(room);
                    let room = (last.len() + 1).next_power_of_two().min(CHUNK);
                // shared: one copy, with room to grow but never past a chunk
                None => {
                Some(own) => own.push(x),
                }
            (0..200).collect::<Vec<_>>()
            .collect()
            .map(|(x, y)| Rc::ptr_eq(x, y))
            _ => self.chunks.push(Rc::new(vec![x])),
            b.iter().copied().collect::<Vec<_>>(),
            chunks: Vec::new(),
            grown.push(x);
            len: 0,
            Some(last) if last.len() < CHUNK => match Rc::get_mut(last) {
            v.push(x);
            },
        (a.chunks.iter().zip(&b.chunks))
        );
        // one built whole, one grown from a clone of a shorter one
        a.push(200);
        a.set(3, 0);
        a.set(70, 7);
        assert!(e.is_empty() && e.get(0).is_none() && e.iter().next().is_none());
        assert!(i < self.len, "an index within the vector");
        assert_eq!(
        assert_eq!((a[0], a[199], a.get(200)), (0, 199, None));
        assert_eq!((a[70], a[200]), (7, 200));
        assert_eq!((b.chunks.len(), b[64]), (2, 9));
        assert_eq!((b[70], b.len()), (70, 200));
        assert_eq!((full.get(127), full.get(128)), (Some(&127), None));
        assert_eq!(a.chunks.len(), 1);
        assert_eq!(a.len(), 200);
        assert_eq!(format!("{:?}", (0..3).collect::<PVec<u8>>()), "[0, 1, 2]");
        assert_eq!(shared(&a, &b), [true, false, true, false]);
        assert_eq!(shared(&a, &b), [true; 4]);
        assert_eq!(shared(&a, &b), [true]);
        assert_eq!(whole, grown);
        b.push(9);
        f.debug_list().entries(self.iter()).finish()
        for x in 100..130 {
        for x in it {
        let a: PVec<u8> = (0..64).collect();
        let b = a.clone();
        let e: PVec<u8> = PVec::new();
        let full: PVec<u8> = (0..128).collect();
        let mut a: PVec<u32> = (0..200).collect();
        let mut a: PVec<u8> = (0..3).collect();
        let mut b = a.clone();
        let mut grown: PVec<u32> = (0..100).collect::<PVec<u32>>().clone();
        let mut v = PVec::new();
        let whole: PVec<u32> = (0..130).collect();
        match self.chunks.last_mut() {
        PVec {
        Rc::make_mut(&mut self.chunks[i / CHUNK])[i % CHUNK] = x;
        self.chunks.get(i / CHUNK)?.get(i % CHUNK)
        self.chunks.iter().flat_map(|c| c.iter())
        self.get(i).expect("an index within the vector")
        self.len
        self.len += 1;
        self.len == 0
        Self::default()
        v
        }
        }
        }
        }
    #[should_panic(expected = "an index within the vector")]
    #[test]
    #[test]
    #[test]
    #[test]
    ///
    /// # Panics
    /// Append `x`; its index is the length before.
    /// chunks of exactly `CHUNK` entries, except the last, which has between 1 and `CHUNK`
    /// If `i` is not below the length.
    /// Overwrite entry `i`.
    chunks: Vec<Rc<Vec<T>>>,
    fn a_clone_shares_its_chunks_and_a_write_copies_one() {
    fn a_full_last_chunk_starts_a_new_one_and_stays_shared() {
    fn default() -> Self {
    fn equality_is_of_the_entries_and_the_empty_vector_is_empty() {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn from_iter<I: IntoIterator<Item = T>>(it: I) -> Self {
    fn index(&self, i: usize) -> &T {
    fn shared<T>(a: &PVec<T>, b: &PVec<T>) -> Vec<bool> {
    fn writing_past_the_end_panics() {
    len: usize,
    pub fn get(&self, i: usize) -> Option<&T> {
    pub fn is_empty(&self) -> bool {
    pub fn iter(&self) -> impl Iterator<Item = &T> + '_ {
    pub fn len(&self) -> usize {
    pub fn new() -> Self {
    pub fn push(&mut self, x: T) {
    pub fn set(&mut self, i: usize, x: T) {
    type Output = T;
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
    }
    }
    }
    }
    }
    }
#[cfg(test)]
#[derive(Clone, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A persistent vector. A clone copies a short spine (one pointer per `CHUNK` entries) and
//! shares the chunks; a `push` or `set` after a clone copies at most one chunk. It only grows:
//! there is no removal, so equal contents always have equal chunks (the derived `==` relies on it).
/// A vector of `T` whose clones share storage (see the module comment).
/// Entries per chunk.
const CHUNK: usize = 64;
impl<T: Clone> FromIterator<T> for PVec<T> {
impl<T: Clone> PVec<T> {
impl<T: std::fmt::Debug> std::fmt::Debug for PVec<T> {
impl<T> Default for PVec<T> {
impl<T> PVec<T> {
impl<T> std::ops::Index<usize> for PVec<T> {
mod tests {
pub struct PVec<T> {
use std::rc::Rc;
}
}
}
}
}
}
}
}
