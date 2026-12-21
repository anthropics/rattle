// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kinds of node. Most are the formers of the proof's terms, with the same kids in the same order; the others are
//! short for a term. The proof, which is not published, says what each denotes. "id, k" is the aux `id * PAIR + k`.

pub const NONE: u8 = 0;
/// aux: de Bruijn index
pub const BVAR: u8 = 1;
/// aux: name; [type]
pub const FVAR: u8 = 2;
/// aux: the number of a level parameter
pub const PARAM: u8 = 3;
/// aux: a numeral
pub const NAT: u8 = 4;
/// aux: the indices that it holds, as bits; [text, levels or none, values…]
pub const CLO: u8 = 5;
/// aux 0: [text, levels or none, the values of 0, 1, …]; aux 1: [text, levels or none, LIST of indices, their values…]
pub const WCLO: u8 = 6;
/// no term: any kids, and any aux
pub const LIST: u8 = 7;
/// aux: a constant; [PARAM, NAT offset, …]: the greatest of them
pub const LEVEL: u8 = 8;
pub const SORT: u8 = 9;
pub const PRE: u8 = 10;
pub const DIMT: u8 = 11;
pub const COFT: u8 = 12;
pub const PRF: u8 = 13;
pub const I0: u8 = 14;
pub const I1: u8 = 15;
pub const TOP: u8 = 16;
pub const BOT: u8 = 17;
pub const CEQ: u8 = 18;
pub const CAND: u8 = 19;
pub const COR: u8 = 20;
/// aux: a symbol. It denotes ⊤
pub const SYM: u8 = 21;
/// aux: advice's name for a set of symbols. It denotes ⊤
pub const HELD: u8 = 22;
pub const STAR: u8 = 23;
/// [function, arguments…]
pub const APP: u8 = 24;
/// the same, of an ELIM at its parameters, motives and methods
pub const CASES: u8 = 25;
/// [type, term]
pub const THE: u8 = 26;
pub const NIL: u8 = 27;
pub const CONS: u8 = 28;
/// [entries…]: the record with the labels 0, 1, …
pub const TUPLE: u8 = 29;
/// aux: label
pub const PROJ: u8 = 30;
pub const SUB: u8 = 31;
pub const INS: u8 = 32;
pub const OUTS: u8 = 33;
pub const EAPP: u8 = 34;
pub const ABORT: u8 = 35;
pub const SPLIT: u8 = 36;
pub const COE: u8 = 37;
pub const HCOM: u8 = 38;
pub const VTY: u8 = 39;
pub const VIN: u8 = 40;
pub const VPROJ: u8 = 41;
pub const FCOM: u8 = 42;
pub const BOX: u8 = 43;
pub const CAP: u8 = 44;
/// id, constructor; [fields…]
pub const CON: u8 = 45;
/// id, constructor; [the tuple of fields]
pub const CON1: u8 = 46;
pub const UNCON: u8 = 47;
pub const FHCOM: u8 = 48;
pub const LCOE: u8 = 49;
/// aux: a scalar value
pub const CHAR: u8 = 50;
/// aux: length; [telescope]: the record type with the labels 0, 1, …
pub const TUPLETY: u8 = 51;
/// no term: where conversion finds a type
pub const HOW: u8 = 52;

/// From here on kid 0 is a LIST of NAT, which is never evaluated.
pub const STATIC: u8 = 64;
/// [labels, telescope]
pub const RECTY: u8 = 64;
/// [labels, fields…]
pub const REC: u8 = 65;
/// [digits of 48 bits, the lowest first, in fours]
pub const BIG: u8 = 66;
/// aux: how many are left out at the front; [scalar values]
pub const STR: u8 = 67;

/// From here on kid 0 is a LIST of LEVEL.
pub const LEVELED: u8 = 80;
pub const UNIV: u8 = 80;
/// aux: id
pub const DEF: u8 = 81;
/// aux: id
pub const RECORD: u8 = 82;
/// id, sort
pub const DATA: u8 = 83;
/// id, constructor
pub const PATHCON: u8 = 84;
/// id, sort; the last level is the motives'
pub const ELIM: u8 = 85;
/// id, sort; [levels, p, δ]
pub const DATA1: u8 = 86;
/// id, constructor; [levels, p, x, list of dimensions]
pub const PCON1: u8 = 87;
/// id, sort; [levels as of ELIM, E, δ, t]
pub const ELIM1: u8 = 88;
/// id, sort; [levels, p, r, s, D, t]
pub const FCOE: u8 = 89;
/// id, sort; [levels, r, s, P, δ, t]
pub const TCOE: u8 = 90;

/// From here on the last kid is under one more variable.
pub const BINDERS: u8 = 96;
pub const PI: u8 = 96;
/// aux: the tag of its domain if that is DIMT or COFT, else 0
pub const LAM: u8 = 97;
/// [φ, body]
pub const LAMP: u8 = 98;
/// [type, term, body]
pub const LET: u8 = 99;
pub const ELAM: u8 = 100;
/// aux: how many dimensions follow; [A, φ, u], each under the variable
pub const EXT: u8 = 127;

/// Kinds of memo row. The proof says what each claims.
pub const MEMO_WHNF: u8 = 0;
pub const MEMO_OPEN: u8 = 1;
