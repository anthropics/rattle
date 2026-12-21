// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The interface of kernels, and the bytes that cross it (`docs/kernel/wire.md`).

pub trait Kernel: Send + Sync {
    fn connect(&self) -> Box<dyn Door>;
}

pub trait Door: Send {
    /// `false`: the bytes are no frame.
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool;
}

/// What a part is.
pub mod part {
    /// an item that the kernel has built in, by its name there
    pub const BUILT_IN: u8 = 0;
    /// plus the item's table
    pub const DEF: u8 = 1;
    /// a body for a definition that has none yet
    pub const GIVE: u8 = 4;
    pub const JUDGE: u8 = 5;
    pub const LITERALS: u8 = 6;
    pub const OPERATION: u8 = 7;
    pub const NO_BODY: u8 = 8;
    /// check a term against the type of a definition, and keep nothing
    pub const FITS: u8 = 9;
    /// added to `DEF` and `GIVE`
    pub const ON_TRUST: u8 = 16;
}

#[inline]
pub fn put(out: &mut Vec<u8>, n: impl Into<u128>) {
    let mut n = n.into();
    while n >= 0x80 {
        out.push(n as u8 | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

/// The bytes of a frame that are still to be read. `None`: they are not what was to come.
pub struct Bytes<'a>(pub &'a [u8]);

impl<'a> Bytes<'a> {
    #[inline]
    pub fn byte(&mut self) -> Option<u8> {
        let (first, rest) = self.0.split_first()?;
        self.0 = rest;
        Some(*first)
    }

    #[inline]
    pub fn small(&mut self) -> Option<u32> {
        match *self.0 {
            [b, ref rest @ ..] if b < 0x80 => {
                self.0 = rest;
                Some(b.into())
            }
            _ => self.number(),
        }
    }

    pub fn number<T: TryFrom<u128>>(&mut self) -> Option<T> {
        let mut n = 0u128;
        for shift in (0..128).step_by(7) {
            let b = self.byte()?;
            n |= u128::from(b & 0x7f).checked_shl(shift)?;
            if b < 0x80 {
                return T::try_from(n).ok();
            }
        }
        None
    }

