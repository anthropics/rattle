// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A printed type, read again where it was printed, to find which of its implicit arguments have to be written (s7 §7.2).

use crate::solver::NoCalls;
use crate::wait::{Ends, On};
use crate::{Called, Cx, El, Res};
use antt_tree::finding::ImplicitRequired::InstanceIsNotFilled;
use antt_tree::finding::{BlankOrigin, Kind, Matter, Thing};
use antt_tree::looks::Looks;
use antt_tree::made::{Ask, Mode};
use antt_tree::syntax::{DeclKind, Var};
use antt_tree::{Place, Tree};
use antt_values::hash::Set;
use antt_values::{BlankId, Machine, Name, Node, Tm};

/// Where the text is read. The tree's first variables are the entries, in order, and the text is the type of its root.
pub struct There {
    /// the type and the value of each, over those before it
    pub entries: Vec<(Tm, Option<Tm>)>,
    /// each is assumed after so many entries
    pub faces: Vec<(Tm, u32)>,
    pub symbols: Vec<u32>,
    /// how many entries are the blocks' parameters
    pub params: u32,
    /// the entries that an `elim` around takes apart
    pub matched: Vec<u32>,
    /// what was printed
    pub printed: Tm,
}

pub enum Reread {
    /// whether it is the type that was printed
    Read(bool),
    /// `true`: the reading ended at a refusal
    Open(Vec<LeftOut>, bool),
    Untold,
}

/// An implicit argument that the text leaves out.
pub struct LeftOut {
    /// the application
    pub at: Place,
    pub name: String,
    /// the open blanks in what was found for it, and whether it is more than one of them
    pub open: Vec<u32>,
    pub within: bool,
    /// the definition at the head of an instance that was found in its place
    pub found: Option<u32>,
}

pub fn reread(m: &mut Machine, tree: &Tree, looks: &dyn Looks, there: &There) -> Reread {
    let mode = Mode {
        ask: Ask::Whole,
        allow_holes: false,
        hovers: true,
        asked: Default::default(),
        advice: true,
        probe: None,
        steps: u64::MAX,
        bytes: 0,
        floor: 0,
    };
    let mut el = El::new(m, tree, looks, &NoCalls, &mode, Default::default());
    (el.wording, el.sketch) = (true, true);
    looks.passes(antt_tree::looks::Door::Reread);
    el.begin_group();
    el.set_block_parameters((0..there.params as usize).map(Var::new).collect());
    let Some(cx) = el.rebuilt(there) else {
        return Reread::Untold;
    };
    el.looked.not_filled = Some(Vec::new());
    let read = el.read_again_in(cx);
    let mut lacks = el.looked.not_filled.take().unwrap_or_default();
    if let Err(no) = &read
        && let Matter::ImplicitRequired(InstanceIsNotFilled { binder, .. }) = no.matter
    {
        lacks.push((no.at, binder));
    }
    let named = |(at, it)| match it {
        Thing::Instance(name) => Some((at, Name(name.0), None)),
        _ => None,
    };
    match read {
        _ if !lacks.is_empty() => {
            Reread::Open(el.wanted(lacks.into_iter().filter_map(named)), false)
        }
        Ok(Some(read)) => {
            let [a, b] = [read, there.printed].map(|t| el.eval(cx, t));
            let same = el.m.conv_ty(cx.depth() as usize, a, b);
            let others = (!same).then(|| el.found_otherwise(read, there.printed));
            match others.filter(|it| !it.is_empty()) {
                Some(others) => Reread::Open(others, false),
                None => Reread::Read(same),
            }
        }
        Ok(None) => Reread::Open(el.left_out(), false),
        Err(no) if no.is_declined() || no.kind() == Kind::DependsOnUnadmitted => Reread::Untold,
        Err(no) => {
            assert!(no.kind() != Kind::Internal, "{}", no.code());
            Reread::Open(el.left_out(), true)
        }
    }
}

impl El<'_, '_> {
    fn rebuilt(&mut self, there: &There) -> Option<Cx> {
        let symbols = Vec::from_iter(there.symbols.iter().map(|&p| self.m.symbol_id(p)));
        let (empty, mut faces) = (self.empty_cx(), there.faces.iter().peekable());
        let mut cx = self.unfolding(empty, &symbols);
        for l in 0.. {
