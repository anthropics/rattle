// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the tests of the kernel's public API share: short ways to write terms and declarations, and
//! to say in a failure which sentence of a document is at stake.
// (each file that has this module uses a part of it)
#![allow(dead_code)]

pub use antt_text::{digest, hash, print, words};

use antt_terms::Globals;
use antt_terms::data::{ConSig, DataSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, Ix, LevelArgs, SortRef, Terms, Tm, TmId};

pub fn var(ts: &Terms, i: u32) -> TmId {
    ts.add(Tm::Var(Ix(i)))
}

/// `Type l`.
pub fn universe(ts: &Terms, l: Level) -> TmId {
    ts.add(Tm::Type(ts.level(l)))
}

pub fn zero() -> Level {
    Level::constant(0)
}

/// The first level parameter of the declaration being written.
pub fn alpha() -> Level {
    Level::param(LevelParam(0), 0)
}

pub fn levels(ts: &Terms, ls: &[Level]) -> LevelArgs {
    let ids: Vec<_> = ls.iter().map(|l| ts.level(l.clone())).collect();
    ts.level_args(&ids)
}

pub fn apps(ts: &Terms, f: TmId, xs: &[TmId]) -> TmId {
    xs.iter().fold(f, |f, &x| ts.add(Tm::App(f, x)))
}

/// `X {ls} xs`, for the first sort `X` of `data`.
pub fn sort(ts: &Terms, data: DataId, ls: &[Level], xs: &[TmId]) -> TmId {
    let former = ts.add(Tm::DataTy(SortRef { data, sort: 0 }, levels(ts, ls)));
    apps(ts, former, xs)
}

/// `c xs`: the form of a point constructor.
pub fn point(ts: &Terms, data: DataId, con: u32, xs: &[TmId]) -> TmId {
    ts.add(Tm::Con(ConRef { data, con }, ts.args(xs)))
}

/// `i = end`, for the variable of index `i` and the endpoint `end`.
pub fn at_end(ts: &Terms, i: u32, end: Tm) -> TmId {
    ts.add(Tm::CofEq(var(ts, i), ts.add(end)))
}

/// A constructor of sort #0 with no field, index or dimension.
pub fn constant(name: &str) -> ConSig {
    ConSig {
        name: name.into(),
        fields: vec![],
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    }
}

/// `data … : Type 0` with the sorts `sorts` and the constructors `cons`.
pub fn data(sorts: Vec<SortSig>, cons: Vec<ConSig>) -> DataSig {
    DataSig {
        level_names: vec![],
        level: zero(),
        params: vec![],
        sorts,
        cons,
    }
}

/// `data name : Type 0` with the constructors `cons`.
pub fn plain(name: &str, cons: Vec<ConSig>) -> DataSig {
    let sort = SortSig {
        name: name.into(),
        indices: vec![],
    };
    data(vec![sort], cons)
}

/// `record name : Type 0` with no field.
pub fn empty_record(name: &str) -> RecordSig {
    RecordSig {
        name: name.into(),
        level_names: vec![],
        level: zero(),
        params: vec![],
        fields: vec![],
    }
}

/// `data Two : Type 0 = a | b`.
pub fn two(g: &mut Globals) -> DataId {
    g.add_data(&plain("Two", vec![constant("a"), constant("b")]))
        .expect("Two")
}
