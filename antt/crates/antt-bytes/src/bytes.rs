






                Ok(u64::from(b))
                return Err(format!("an integer too long at byte {}", self.pos));
                return Ok(v);
                self.pos += 1;
            .map_err(|_| format!("a string that is not UTF-8 before byte {}", self.pos))
            _ => self.long_uint(),
            if b & 0x80 == 0 {
            if shift >= 64 {
            let b = self.take(1)?[0];
            out.push(b);
            return Err(format!("cut short at byte {}", self.pos));
            return;
            shift += 7;
            Some(&b) if b < 0x80 => {
            v |= u64::from(b & 0x7f) << shift;
            }
            }
            }
        *list = fitted;
        fitted.append(list);
        h.copy_from_slice(self.take(32)?);
        if self.bytes.len() - self.pos < n {
        if v == 0 {
        let b = (v & 0x7f) as u8;
        let b = self.bytes()?;
        let mut fitted = Vec::with_capacity(list.len());
        let mut h = [0u8; 32];
        let mut shift = 0;
        let mut v: u64 = 0;
        let n = self.uint()? as usize;
        let s = &self.bytes[self.pos..self.pos + n];
        loop {
        match self.bytes.get(self.pos) {
        Ok(h)
        Ok(s)
        out.push(b | 0x80);
        self.pos += n;
        self.take(n)
        std::str::from_utf8(b)
        v >>= 7;
        }
        }
        }
        }
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    fn long_uint(&mut self) -> Result<u64, String> {
    if list.len() < list.capacity() {
    loop {
    out.extend_from_slice(b);
    pub bytes: &'a [u8],
    pub fn bytes(&mut self) -> Result<&'a [u8], String> {
    pub fn hash(&mut self) -> Result<[u8; 32], String> {
    pub fn str(&mut self) -> Result<&'a str, String> {
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
    pub fn uint(&mut self) -> Result<u64, String> {
    pub pos: usize,
    put_bytes(out, s.as_bytes());
    put_uint(out, b.len() as u64);
    }
    }
    }
    }
    }
    }
    }
    }
#[inline]
#[inline]
#[inline]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Numbers, texts and runs of bytes, as the sections of a checked file have them.
/// A cursor over a binary body (the pack's; the artifact's reads blob borrows it).
/// as it is unless it shrinks to less than half.
/// Moves `list` to a block of its own size, for lists of which a check keeps very many. `shrink_to_fit` is not enough: mimalloc leaves a block
impl<'a> Reader<'a> {
pub fn fit<T>(list: &mut Vec<T>) {
pub fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
pub fn put_str(out: &mut Vec<u8>, s: &str) {
pub fn put_uint(out: &mut Vec<u8>, mut v: u64) {
pub struct Reader<'a> {
}
}
}
}
}
}
