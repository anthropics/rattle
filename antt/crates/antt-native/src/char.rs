// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `char`: Unicode scalar values, by Rust's `char`. It binds `Char` of its module [`MODULE`], a
//! checked data type `char : (n : ℕ) → IsScalar n → Char`, whose closed constructor terms are then literals. It
//! computes `len_utf8` natively at a literal.
//!
//! **The payload** is the character's UTF-8, one to four bytes. It is canonical if it is valid UTF-8 of exactly
//! one character, so a surrogate and a number past 10FFFF have no payload: "Unicode scalar values are also the
//! exact set of values that may be encoded in UTF-8" (Rust's `char`). That set has to be the module's
//! `IsScalar`: the kernel asserts it of every literal that is opened.

use crate::nat::{encode_u64, small};
use antt_terms::native::{Field, NativeExtension, NativeModule, Peeled, Produced, ScalarLiterals};

/// The `char` extension.
#[derive(Debug)]
pub struct Char;

/// The module's name, as a file imports it.
pub const MODULE_NAME: &str = "Prim.Native.Char";
/// The module's text, every definition checked by the kernel like a user's.
pub const MODULE: &str = include_str!("../modules/Char.antt");
/// The kernel name of the data type the literals inhabit.
pub const SORT: &str = "Prim.Native.Char.Char";
/// `char`'s fields: the number, and the proof that it is a scalar value.
const SHAPE: [&[Field]; 1] = [&[Field::Of("nat"), Field::Proof]];
/// The module's definitions that compute natively at literals.
pub const OPS: [&str; 1] = ["Prim.Native.Char.len_utf8"];

/// The character of a canonical payload.
pub(crate) fn decode(bytes: &[u8]) -> char {
    let mut chars = std::str::from_utf8(bytes).unwrap_or("").chars();
    match (chars.next(), chars.next()) {
        (Some(c), None) => c,
        _ => panic!("char: a payload that is not the UTF-8 of one character"),
    }
}

pub(crate) fn encode(c: char) -> Vec<u8> {
    c.encode_utf8(&mut [0; 4]).as_bytes().to_vec()
}

impl NativeExtension for Char {
    fn name(&self) -> &'static str {
        "char"
    }
    fn comes_with_antt(&self) -> bool {
        true
    }
    fn requires(&self) -> &'static [&'static str] {
        &["nat"]
    }
    fn summary(&self) -> &'static str {
        "characters (Rust's char): `from Prim.Native.Char use Char` brings its Char, a Unicode scalar value, whose closed terms are literals, with len_utf8 computed by Rust at a literal and stuck on anything else (trusted: Rust's char agrees with the checked module)"
    }
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
        Some(self)
    }
    fn module(&self) -> Option<NativeModule> {
        Some(NativeModule {
            name: MODULE_NAME,
            source: MODULE,
        })
    }
}

impl ScalarLiterals for Char {
    fn sort(&self) -> &'static str {
        SORT
    }
    fn shape(&self) -> &'static [&'static [Field]] {
        &SHAPE
    }
    /// U+0000.
    fn witness(&self) -> Vec<u8> {
        encode('\0')
    }
    /// `c ↦ (char, [c's number])`.
    fn peel(&self, bytes: &[u8]) -> Peeled {
        Peeled {
            con: 0,
            fields: vec![encode_u64(u64::from(u32::from(decode(bytes))))],
