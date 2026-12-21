












                *len += 1;
                *self = InlineBuf::Spilled(spill);
                buf[*len as usize] = x;
                let mut spill = Vec::with_capacity(2 * N);
                spill.extend_from_slice(&buf[..*len as usize]);
                spill.push(x);
            // full (len == N): move to the heap once, with room for as many again
            _ => self.push_on_the_heap(x),
            assert_eq!(b.len(), i + 1);
            b.push(i.to_string());
            buf: std::array::from_fn(|_| fill.clone()),
            buf: std::array::from_fn(|_| x.clone()),
            InlineBuf::<u8, 3>::with_capacity(3, 0),
            InlineBuf::<u8, 3>::with_capacity(4, 0),
            InlineBuf::Inline { len, buf } => &buf[..*len as usize],
            InlineBuf::Inline { len, buf } => &mut buf[..*len as usize],
            InlineBuf::Inline { len, buf } => {
            InlineBuf::Inline { len, buf } if (*len as usize) < N => {
            InlineBuf::Inline { len: 0, .. }
            InlineBuf::new(fill)
            InlineBuf::Spilled(_)
            InlineBuf::Spilled(spill) => spill,
            InlineBuf::Spilled(spill) => spill,
            InlineBuf::Spilled(spill) => spill.push(x),
            InlineBuf::Spilled(Vec::with_capacity(n))
            len: 0,
            len: 1,
            }
            }
        (**self).fmt(f)
        (**self).hash(h);
        ));
        ));
        **self == **other
        assert!(b.is_empty());
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(b, InlineBuf::Spilled(_)));
        assert_eq!(&*b, &["0", "1", "2", "3", "4"]);
        assert_eq!(&*one, &[7]);
        const { assert!(N > 0) };
        for i in 0..5 {
        if n <= N {
        InlineBuf::Inline {
        InlineBuf::Inline {
        let mut b = InlineBuf::<String, 2>::new(String::new());
        let one = InlineBuf::<u8, 3>::with_first(7);
        match self {
        match self {
        match self {
        match self {
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
    #[inline(always)]
    #[inline(never)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[test]
    /// capacity (for a sequence whose final length is known before it is built).
    /// Empty, with room for `n` elements: inline if they fit, else one heap vector of that
    /// Empty. `fill` only initializes the inline slots and is never read back.
    /// The one-element sequence `[x]` (`x` also fills the unused slots).
    fn deref(&self) -> &[T] {
    fn deref_mut(&mut self) -> &mut [T] {
    fn eq(&self, other: &Self) -> bool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
    fn push_on_the_heap(&mut self, x: T) {
    fn spills_in_order_and_reads_as_a_slice() {
    Inline { len: u32, buf: [T; N] },
    pub(crate) fn new(fill: T) -> Self {
    pub(crate) fn push(&mut self, x: T) {
    pub(crate) fn with_capacity(n: usize, fill: T) -> Self {
    pub(crate) fn with_first(x: T) -> Self {
    Spilled(Vec<T>),
    type Target = [T];
    use super::InlineBuf;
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
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A short sequence held inline while short ([`InlineBuf`]).
/// `Copy` element types a clone is the copy).
/// a caller-supplied value of `T`, of which only the first `len` slots are ever read (for the
/// A short sequence built in one step and read as a slice: up to `N` elements live in the buffer
/// fewer may sit in a spilled vector): readers go through the slice, and so do equality,
/// hashing and `Debug`. No `unsafe`: the inline array is pre-filled with clones of
/// itself (on the caller's frame, or in the value that owns it), and only a longer sequence
/// touches the heap. Which of the two variants holds a sequence is not canonical (one of `N` or
impl<T, const N: usize> InlineBuf<T, N> {}
impl<T, const N: usize> std::ops::Deref for InlineBuf<T, N> {
impl<T, const N: usize> std::ops::DerefMut for InlineBuf<T, N> {
impl<T: Clone, const N: usize> InlineBuf<T, N> {
impl<T: Eq, const N: usize> Eq for InlineBuf<T, N> {}
impl<T: PartialEq, const N: usize> PartialEq for InlineBuf<T, N> {
impl<T: std::fmt::Debug, const N: usize> std::fmt::Debug for InlineBuf<T, N> {
impl<T: std::hash::Hash, const N: usize> std::hash::Hash for InlineBuf<T, N> {
mod tests {
pub(crate) enum InlineBuf<T, const N: usize> {
}
}
}
}
}
}
}
}
