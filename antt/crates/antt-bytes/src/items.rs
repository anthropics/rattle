// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The layout of a checked file's items.
//!
//! LAYOUT (all integers unsigned LEB128; a string is its byte length then UTF-8):
//!
//! ```text
//! magic "ATB2"
//! strings:  n, then n strings            -- every name, once: binders, fields, level parameters, the
//!                                        --   items' own names and the names external references use
//! levels:   n, then n levels             -- constant, k, (parameter, offset)×k  (Level::summands)
//! refs:     n, then n references         -- tag, then: external def/sort/record: name (string index);
//!                                        --   external constructor: sort name, constructor name;
//!                                        --   local def/record: item index; local sort/constructor:
//!                                        --   item index, sort/constructor index
//! items:    n, then n items              -- tag (0 def, 1 data, 2 record), then per kind (below)
//! ```
//!
//! A definition: name, k level names, T, N node records, root `ty`, root `body`. The first T records are
//! those that `ty` reaches, so the type can be read alone (a statement). A data declaration:
//! N node records, then its `DataSig` field by field (terms as node indices). A record: N node
//! records, then its `RecordSig`. A node record is one tag byte naming the `Tm` variant ([`tag`],
//! an explicit table — not Rust's discriminant; with [`tag::OWN`] set or not) and its operands in declaration order: a child
//! term as the back-distance `Δ = this − child ≥ 1`; a de Bruijn index, sort/constructor index or
//! count as itself; a name as a string index; a `Type`'s level as a level index; a definition, sort,
//! constructor or record as a reference index; a run (`Args`, `Fields`, `LevelArgs`) as its length
//! then its entries; a native literal as its extension's name (a string index), then its payload's
//! length and bytes. Metavariables are never written (the encoder refuses an item holding one,
//! as the text writer does) and their tag does not exist.

use crate::bytes::put_uint;

/// The body's first four bytes.
pub const MAGIC: &[u8; 4] = b"ATB2";

/// The tag of each term form. Explicit, so that reordering `Tm`'s variants changes nothing on disk;
/// a new variant does not compile until the encoder handles it, and does not round-trip until
/// the decoder does (the tests hold every fixture's items to encode∘decode = identity).
#[allow(missing_docs)]
pub mod tag {
    pub const VAR: u8 = 0;
    pub const DEF: u8 = 1;
    pub const LET: u8 = 2;
    pub const THE: u8 = 3;
    pub const TYPE: u8 = 4;
    pub const PI: u8 = 5;
    pub const LAM: u8 = 6;
    pub const APP: u8 = 7;
    pub const RECTY: u8 = 8;
    pub const REC: u8 = 9;
    pub const PROJ: u8 = 10;
    pub const DATATY: u8 = 11;
    pub const CON: u8 = 12;
    pub const ELIM: u8 = 13;
    pub const PATHCON: u8 = 14;
    pub const RECORDTY: u8 = 15;
    pub const ITYPE: u8 = 16;
    pub const I0: u8 = 17;
    pub const I1: u8 = 18;
    pub const COFTYPE: u8 = 19;
    pub const COFEQ: u8 = 20;
    pub const COFAND: u8 = 21;
    pub const COFOR: u8 = 22;
    pub const COFTOP: u8 = 23;
    pub const COFBOT: u8 = 24;
    pub const PRFTYPE: u8 = 25;
    pub const PRF: u8 = 26;
    pub const BIND: u8 = 27;
    pub const ILAM: u8 = 28;
    pub const CLAM: u8 = 29;
    pub const LAMP: u8 = 30;
    pub const EXT: u8 = 31;
    pub const EXTBODY: u8 = 32;
    pub const EXTLAM: u8 = 33;
    pub const EXTAPP: u8 = 34;
    pub const SUBTY: u8 = 35;
    pub const INS: u8 = 36;
    pub const OUTS: u8 = 37;
    pub const SYS: u8 = 38;
    pub const COE: u8 = 39;
    pub const FCOE: u8 = 40;
    pub const TCOE: u8 = 41;
    pub const HCOM: u8 = 42;
    pub const V: u8 = 43;
    pub const VIN: u8 = 44;
    pub const VPROJ: u8 = 45;
    pub const BOX: u8 = 46;
    pub const CAP: u8 = 47;
    pub const LIT: u8 = 48;
    pub const COFSYM: u8 = 49;
    pub const SPEC: u8 = 50;
    /// Set in the tag of a record whose node no other item may share: every node of a data or record declaration; of a definition, a root, what stands directly
    /// under a binder, and a field's type in a record type, since prints and tactics tell closures apart by the node that they hold. It is also set above such a node,
    /// which spares the reader a look that would find nothing.
    pub const OWN: u8 = 0x80;
}

/// Reference tags.
pub mod rtag {
    pub const EXT_DEF: u8 = 0;
    pub const EXT_SORT: u8 = 1;
    pub const EXT_CON: u8 = 2;
    pub const EXT_RECORD: u8 = 3;
    pub const LOCAL_DEF: u8 = 4;
    pub const LOCAL_SORT: u8 = 5;
    pub const LOCAL_CON: u8 = 6;
    pub const LOCAL_RECORD: u8 = 7;
}

/// Item tags.
pub mod itag {
    pub const DEF: u8 = 0;
    pub const DATA: u8 = 1;
    pub const RECORD: u8 = 2;
    /// a definition with no body
    pub const ASSUMED: u8 = 3;
    /// a sealed constant
    pub const SEALED: u8 = 4;
    /// a proposition symbol
    pub const SYMBOL: u8 = 5;
    /// a definition whose body was left out
    pub const STATED: u8 = 6;
    pub const FIELD_EXT: u8 = 0;
    pub const FIELD_REC: u8 = 1;
}

/// A decoding error: what is wrong and at which byte of the body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError {
    pub offset: usize,
    pub message: String,
    /// nothing was found wrong with the bytes: the listing met a limit of its own, the stack or the size of a listing
    pub at_a_limit: bool,
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} (at byte {} of the body)", self.message, self.offset)
    }
}

pub struct Reader<'a> {
    pub bytes: &'a [u8],
    pub pos: usize,
}

impl<'a> Reader<'a> {
    /// Bytes not yet read: an upper bound for any count of things still to come, each of which
    /// takes at least a byte — checked before a count is trusted to size an allocation.
    #[inline]
    pub fn left(&self) -> usize {
        self.bytes.len() - self.pos
    }
    pub fn err(&self, message: impl Into<String>) -> DecodeError {
        DecodeError {
            offset: self.pos,
            message: message.into(),
            at_a_limit: false,
        }
    }
    #[inline]
    pub fn u8(&mut self) -> Result<u8, DecodeError> {
        let b = *self
            .bytes
            .get(self.pos)
            .ok_or_else(|| self.err("the body ends early"))?;
        self.pos += 1;
        Ok(b)
    }
    #[inline]
    pub fn uint(&mut self) -> Result<u64, DecodeError> {
        let mut v: u64 = 0;
        let mut shift = 0;
        loop {
            let b = self.u8()?;
            if shift >= 64 || (shift == 63 && b > 1) {
                return Err(self.err("an integer longer than 64 bits"));
            }
            v |= u64::from(b & 0x7f) << shift;
            if b & 0x80 == 0 {
                return Ok(v);
            }
            shift += 7;
        }
    }
    #[inline]
    pub fn u32(&mut self) -> Result<u32, DecodeError> {
        let v = self.uint()?;
        u32::try_from(v).map_err(|_| self.err(format!("{v} does not fit 32 bits")))
    }
    /// A count or index below `bound` (`what` names it in the error).
    #[inline]
    pub fn index(&mut self, bound: usize, what: &str) -> Result<usize, DecodeError> {
        let v = self.uint()? as usize;
        if v < bound {
            Ok(v)
        } else {
            Err(self.err(format!("{what} {v} out of range (there are {bound})")))
        }
    }
    #[inline]
    pub fn str(&mut self) -> Result<&'a str, DecodeError> {
        let n = self.uint()? as usize;
        let end = self
            .pos
            .checked_add(n)
            .filter(|&e| e <= self.bytes.len())
            .ok_or_else(|| self.err("a string runs past the end of the body"))?;
        let s = std::str::from_utf8(&self.bytes[self.pos..end])
            .map_err(|_| self.err("a string that is not UTF-8"))?;
        self.pos = end;
        Ok(s)
    }
    #[inline]
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], DecodeError> {
        let end = (self.pos.checked_add(n))
            .filter(|&e| e <= self.bytes.len())
            .ok_or_else(|| self.err("a literal's payload runs past the end of the body"))?;
        let b = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(b)
    }
