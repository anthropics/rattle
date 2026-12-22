










                    None => todo.push(c),
                    Some(tree) => bytes.count(*tree),
                13
                14
                continue;
                let (f, a) = ts.field(fs, k);
                out.bytes(&lit.bytes);
                out.str(&ts.name_str(f));
                out.str(names.ext_name(lit.ext));
                todo.extend([Todo::Node(a), Todo::Name(f)]);
                Todo::Name(f) => bytes.str(&ts.name_str(f)),
                Todo::Node(c) => match trees.get(&c) {
                },
            continue;
            continue;
            for k in (0..fs.len()).rev() {
            let (sort, con) = names.con_key(c);
            let (sort, con) = names.con_key(c);
            let kids = ts.children(t);
            let next = records.len();
            levels(ts, ls, out);
            levels(ts, ls, out);
            levels(ts, ls, out);
            levels(ts, ls, out);
            match next {
            out.binder(x);
            out.count(args.len());
            out.count(fs.len());
            out.count(kids.len());
            out.str(&con);
            out.str(&con);
            out.str(&names.def_name(d));
            out.str(&names.def_name(d));
            out.str(&names.record_name(r));
            out.str(&names.sort_name(s));
            out.str(&sort);
            out.str(&sort);
            out.u32(i.0);
            out.u32(m.0);
            out.u32(ordinal);
            out.u8(0);
            out.u8(1);
            out.u8(11);
            out.u8(12);
            out.u8(15);
            out.u8(16);
            out.u8(17);
            out.u8(2);
            out.u8(3);
            out.u8(4);
            out.u8(5);
            out.u8(52);
            out.u8(53);
            out.u8(6);
            out.u8(7);
            out.u8(8);
            out.u8(cubical_tag(&cubical));
            out.u8(if matches!(form, Tm::DataTy(..)) {
            out.u8(if matches!(form, Tm::RecTy(_)) { 9 } else { 10 });
            self.u32(p.0);
            self.u64(*n);
            then(&[a, b]);
            then(&[a, d, u]);
            then(&[a, u]);
            then(&[b]);
            then(&[f, u]);
            then(&kids);
            then(&ts.arg_vec(args));
            todo.extend([Todo::Name(f), Todo::Node(u)]);
            todo.pop();
            Todo::Name(f) => {
            Todo::Node(t) => t,
            trees.insert(t, *records.entry(bytes).or_insert(next));
            ts.with_level(l, |l| out.level(l));
            ts.with_lit(l, |lit| {
            u32::try_from(n).expect("fewer than 2³²: the kernel's ids and runs are 32 bits wide"),
            }
            }
            }
            } else {
            });
            });
        );
        // its record, with a number in the place of each child's stream, once every child has one
        cubical => {
        for (p, n) in params {
        for next in after.drain(..) {
        form @ (Tm::DataTy(s, ls) | Tm::Elim(s, ls)) => {
        form @ (Tm::RecTy(fs) | Tm::Rec(fs)) => {
        if let Some(&ordinal) = met.get(&trees[&t]) {
        if let Tm::Let(x, ..)
        if todo.len() == before {
        if trees.contains_key(&t) {
        let (constant, params) = l.summands();
        let (mut bytes, before) = (Vec::new(), todo.len());
        let ordinal = u32::try_from(met.len()).expect("fewer than 2³² nodes");
        let t = match next {
        met.insert(trees[&t], ordinal);
        plain => unreachable!("{plain:?} has a record of its own"),
        record(ts, names, t, &mut bytes, &mut after);
        record(ts, names, t, out, &mut todo);
        self.bytes(s.as_bytes());
        self.count(params.len());
        self.extend_from_slice(&x.to_le_bytes());
        self.extend_from_slice(&x.to_le_bytes());
        self.extend_from_slice(b);
        self.push(x);
        self.u32(
        self.u64(b.len() as u64);
        self.u64(constant);
        Tm::App(f, u) => {
        Tm::Bind(..) => 31,
        Tm::Box(_) => 47,
        Tm::Cap(_) => 48,
        Tm::CLam(..) => 33,
        Tm::Coe(..) => 42,
        Tm::CofAnd(..) => 25,
        Tm::CofBot => 28,
        Tm::CofEq(..) => 24,
        Tm::CofOr(..) => 26,
        Tm::CofSym(d) => {
        Tm::CofTop => 27,
        Tm::CofType => 23,
        Tm::Con(c, args) => {
        Tm::Def(d, ls) => {
        Tm::Ext(..) => 35,
        Tm::ExtApp(..) => 37,
        Tm::ExtBody(..) => 51,
        Tm::ExtLam(..) => 36,
        Tm::FCoe(..) => 49,
        Tm::HCom(_) => 43,
        Tm::I0 => 21,
        Tm::I1 => 22,
        Tm::ILam(..) => 32,
        Tm::InS(_) => 39,
        Tm::IType => 20,
        Tm::Lam(_, b) => {
        Tm::LamP(..) => 34,
        Tm::Let(_, a, d, u) => {
        Tm::Lit(l) => {
        Tm::Meta(m) => {
        Tm::OutS(..) => 40,
        Tm::PathCon(c, ls) => {
        Tm::Pi(_, a, b) => {
        Tm::Prf => 30,
        Tm::PrfType(_) => 29,
        Tm::Proj(u, f) => {
        Tm::RecordTy(r, ls) => {
        Tm::Spec(_) => 54,
        Tm::SubTy(..) => 38,
        Tm::Sys(_) => 41,
        Tm::TCoe(_) => 50,
        Tm::The(a, u) => {
        Tm::Type(l) => {
        Tm::V(..) => 44,
        Tm::Var(i) => {
        Tm::VIn(..) => 45,
        Tm::VProj(..) => 46,
        ts.with_level(ts.level_arg_id(ls, k), |l| out.level(l));
        {
        | Tm::Bind(x, _)
        | Tm::CLam(x, _)
        | Tm::Ext(x, _)
        | Tm::ExtLam(x, _) = ts.get(t)
        | Tm::ILam(x, _)
        | Tm::Lam(x, _)
        | Tm::Pi(x, ..)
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
        }
        }
        }
        }
        }
        }
        }
        }
        };
    // (a list of what is left and no recursion: a term is as deep as its source nests)
    // pushed last first, so that they are written first first
    /// A record that binds a variable of this name comes next. No stream holds the name.
    /// How many of something follow.
    fn binder(&mut self, _name: Name) {}
    fn bytes(&mut self, b: &[u8]) {
    fn bytes(&mut self, b: &[u8]);
    fn count(&mut self, n: usize) {
    fn level(&mut self, l: &Level) {
    fn str(&mut self, s: &str) {
    fn u32(&mut self, x: u32) {
    fn u32(&mut self, x: u32);
    fn u64(&mut self, x: u64) {
    fn u64(&mut self, x: u64);
    fn u8(&mut self, x: u8) {
    fn u8(&mut self, x: u8);
    for k in 0..ls.len() {
    let (mut todo, mut after) = (vec![root], Vec::new());
    let (mut trees, mut records) = (HashMap::new(), HashMap::<Vec<u8>, usize>::new());
    let mut met: HashMap<usize, u32> = HashMap::new();
    let mut then = |kids: &[TmId]| todo.extend(kids.iter().rev().map(|&k| Todo::Node(k)));
    let mut todo = vec![Todo::Node(root)];
    let trees = trees_under(ts, names, root);
    match t {
    match ts.get(t) {
    Name(Name),
    Node(TmId),
    out.count(ls.len());
    out.u8(END);
    trees
    while let Some(&t) = todo.last() {
    while let Some(next) = todo.pop() {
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt_text::digest::hash_term` feeds to SHA-256, less the closing byte. Written from that
//! `tests/digests.rs` holds it to that module's digests.
//! description and not from that module's encoder, which is private and writes into the hash.
//! The stream of one term (`docs/export-format.md`, sections 1 and 2): the bytes that
/// A number for each node under `root`, the same for two nodes exactly if they are one tree.
/// Append the record of `t`, and push what follows it in its stream.
/// Append the stream of the term at `root`, and [`END`]. A node that is the same tree as one written before under this root is
/// Closes one root's stream inside a message.
/// The primitives: fixed width, little-endian; what varies in length has a `u64` length before it.
/// The tag of a cubical form: after it come the number of its direct children and their streams.
/// What is still to be written: a node's stream, or a name that stands between or after streams.
/// written as tag 0 and that one's ordinal.
enum Todo {
fn cubical_tag(t: &Tm) -> u8 {
fn levels(ts: &Terms, ls: LevelArgs, out: &mut impl Bytes) {
fn record(ts: &Terms, names: &dyn RefNames, t: TmId, out: &mut impl Bytes, todo: &mut Vec<Todo>) {
fn trees_under(ts: &Terms, names: &dyn RefNames, root: TmId) -> HashMap<TmId, usize> {
impl Bytes for Vec<u8> {
pub const END: u8 = 255;
pub fn root(ts: &Terms, names: &dyn RefNames, root: TmId, out: &mut impl Bytes) {
pub trait Bytes {
use antt_terms::level::Level;
use antt_terms::syntax::{LevelArgs, Name, Terms, Tm, TmId};
use antt_text::digest::RefNames;
use std::collections::HashMap;
}
}
}
}
}
}
}
}
