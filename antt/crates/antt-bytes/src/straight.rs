// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items of a checked file ([`crate::items`]) as parts of the wire ([`crate::wire`]), byte to byte.

use crate::items::{MAGIC, itag, rtag, tag::*};
use crate::wire::{Bytes, put};
use std::collections::BTreeMap;
use std::ops::Range;

/// What a walk over an item meets. Names, levels, references and nodes come by their numbers in the file.
enum Met<'a> {
    Tag(u8),
    Number(u128),
    /// how far back it stands
    Child(u32),
    Binder(u32),
    Label(u32),
    Level(u32),
    /// with the tag of its node
    Reference(u8, u32),
    /// the name of its extension
    Literal(u32, &'a [u8]),
    Term(u32),
    Text(u32),
    Universe(u32),
    Declares(u32, Declared),
}
use Met::*;

trait Meets {
    fn met(&mut self, it: Met) -> Option<()>;
}

/// Reads a count, tells it to `m`, and calls `one` so many times.
#[inline(always)]
fn list<M: Meets>(
    b: &mut Bytes,
    m: &mut M,
    mut one: impl FnMut(&mut Bytes, &mut M) -> Option<()>,
) -> Option<()> {
    let n = b.small()?;
    m.met(Number(n.into()))?;
    (0..n).try_for_each(|_| one(b, m))
}

#[inline(always)]
fn node<M: Meets>(b: &mut Bytes, m: &mut M) -> Option<()> {
    let tag = b.byte()? & !OWN;
    m.met(Tag(tag))?;
    let child = |b: &mut Bytes, m: &mut M| m.met(Child(b.small()?));
    let field = |b: &mut Bytes, m: &mut M| m.met(Label(b.small()?)).and(child(b, m));
    let children = match tag {
        APP | THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
        VAR => return m.met(Number(b.small()?.into())),
        TYPE => return m.met(Level(b.small()?)),
        COFSYM => return m.met(Reference(tag, b.small()?)),
        DEF | DATATY | ELIM | PATHCON | RECORDTY => {
            m.met(Reference(tag, b.small()?))?;
            return list(b, m, |b, m| m.met(Level(b.small()?)));
        }
        CON => return m.met(Reference(tag, b.small()?)).and(list(b, m, child)),
        RECTY | REC => return list(b, m, field),
        PROJ => return child(b, m).and(m.met(Label(b.small()?))),
        LIT => return m.met(Literal(b.small()?, b.bytes()?)),
        LET | PI | LAM | BIND | ILAM | CLAM | EXT | EXTLAM => {
            m.met(Binder(b.small()?))?;
            1 + u8::from(tag == PI) + 2 * u8::from(tag == LET)
        }
        ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => 0,
        PRFTYPE | INS | OUTS => 1,
        SUBTY => 3,
        COE | FCOE | V => 4,
        EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => return list(b, m, child),
        _ => return None,
    };
    (0..children).try_for_each(|_| child(b, m))
}

/// What follows the nodes of a data or record declaration.
fn signature<M: Meets>(b: &mut Bytes, m: &mut M, kind: u8) -> Option<()> {
    let term = |b: &mut Bytes, m: &mut M| m.met(Term(b.small()?));
    let text = |b: &mut Bytes, m: &mut M| m.met(Text(b.small()?));
    let tele = |b: &mut Bytes, m: &mut M| list(b, m, |b, m| text(b, m).and(term(b, m)));
    if kind == itag::RECORD {
        m.met(Declares(b.small()?, Declared::Item))?;
    }
    list(b, m, text)?;
    m.met(Universe(b.small()?))?;
    tele(b, m)?;
    if kind == itag::RECORD {
        return tele(b, m);
    }
    let (mut sorts, mut cons) = (0.., 0..);
    list(b, m, |b, m| {
        m.met(Declares(b.small()?, Declared::Sort(sorts.next()?)))?;
        tele(b, m)
    })?;
    list(b, m, |b, m| {
        let name = b.small()?;
        list(b, m, |b, m| {
            let kind = b.byte().filter(|it| *it <= itag::FIELD_REC)?;
            m.met(Tag(kind)).and(text(b, m))?;
            if kind == itag::FIELD_EXT {
                return term(b, m);
            }
            tele(b, m)?;
            m.met(Number(b.small()?.into()))?;
            list(b, m, term)
        })?;
        let sort = b.small()?;
        m.met(Declares(name, Declared::Con(sort, cons.next()?)))?;
        m.met(Number(sort.into()))?;
        list(b, m, term).and(list(b, m, text))?;
        let faces = b.small()?;
        m.met(Number(2 * u128::from(faces)))?;
        (0..faces).try_for_each(|_| term(b, m).and(term(b, m)))
    })
}

#[derive(Clone, Copy, PartialEq)]
pub enum Declared {
    /// a definition or a record
    Item,
    Sort(u32),
    /// its sort, and its place among the declaration's constructors
    Con(u32, u32),
}

pub struct Item {
    pub kind: u8,
    /// its first node is a symbol, as in a type `[Υ s] → A`
    pub supposes: bool,
    /// where its level names begin, and its nodes, at their count
    levels: usize,
    nodes: usize,
    /// of a definition: the nodes of its type and of its body or bound
    roots: [u32; 2],
    /// in [`File::named`] and [`File::names`]
    pub named: Range<usize>,
    pub names: Range<usize>,
}

pub struct File<'a> {
    bytes: &'a [u8],
    pub strings: Vec<&'a str>,
    levels: Vec<&'a [u8]>,
    /// tag and operands
    pub refs: Vec<(u8, u32, u32)>,
    pub items: Vec<Item>,
    /// The references that the items' nodes hold, once an item. From the number of references on: the strings that name extensions of literals.
    pub named: Vec<u32>,
    /// what they declare; the first is the item's name
    pub names: Vec<(&'a str, Declared)>,
}

/// The file so far, and for each entry that [`File::named`] may hold the last item that named it, plus one.
struct Skim<'a>(File<'a>, Vec<u32>);

impl Meets for Skim<'_> {
    #[inline(always)]
    fn met(&mut self, it: Met) -> Option<()> {
        let (refs, file) = (self.0.refs.len(), &mut self.0);
        let named = match it {
            Reference(_, it) => Some(it as usize).filter(|it| *it < refs)?,
            Literal(extension, _) => refs + extension as usize,
            Declares(name, what) => {
                (file.names).push((file.strings.get(name as usize)?, what));
                return Some(());
            }
            _ => return Some(()),
        };
        let item = file.items.len() as u32 + 1;
        if std::mem::replace(self.1.get_mut(named)?, item) != item {
            file.named.push(named as u32);
        }
        Some(())
    }
}

/// An item by its table and id on the wire, with a place in it.
pub type Target = (u8, u32, u32);

/// What a door has been told.
#[derive(Default)]
pub struct Told<'a> {
    /// names and levels, with their places
    lists: [BTreeMap<&'a [u8], u32>; 2],
    /// those of the file in hand, for a kernel: their places plus one
    near: [Vec<u32>; 2],
    file: usize,
    /// of the item in hand: where each node begins, where its children begin among all, and these
    begins: Vec<(usize, usize)>,
    children: Vec<u32>,
    /// the nodes that are sent, and each node's place among them plus one
    order: Vec<u32>,
    places: Vec<u32>,
    /// what the parts with names of variables have named, as in [`File::named`]
    pub named: Vec<u32>,
}

/// The children of the node of this number, or the nodes that a signature names.
struct Below<'t>(&'t mut Vec<u32>, u32);

impl Meets for Below<'_> {
    #[inline(always)]
    fn met(&mut self, it: Met) -> Option<()> {
        match it {
            Child(back) => self.0.push(self.1.checked_sub(back).filter(|_| back > 0)?),
            Term(it) => self.0.push(it),
            _ => {}
        }
        Some(())
    }
}

/// `ALL`: every node is written, in the file's order.
struct Writes<'a, 'w, const ALL: bool> {
    file: &'w File<'a>,
    targets: &'w [Target],
    told: &'w mut Told<'a>,
    out: &'w mut Vec<u8>,
    here: u32,
    nameless: bool,
}

impl<const ALL: bool> Meets for Writes<'_, '_, ALL> {
    #[inline(always)]
    fn met(&mut self, it: Met) -> Option<()> {
        let (file, told, out) = (self.file, &mut *self.told, &mut *self.out);
        let text = |out: &mut Vec<u8>, it: &[u8]| {
            put(out, it.len() as u64);
            out.extend(it);
        };
        match it {
            Tag(tag) => out.push(tag),
            Number(n) => put(out, n),
            Child(it) | Term(it) if ALL => put(out, it),
            Child(back) => {
                let place = |k: u32| told.places[k as usize];
                put(out, place(self.here) - place(self.here - back));
            }
            Term(it) => put(out, told.places[it as usize] - 1),
            Binder(at) if self.nameless && !told.lists[0].is_empty() => {
                out.push(file.strings.get(at as usize).map(|_| 0)?)
            }
            Binder(at) | Label(at) | Level(at) => {
                let of = usize::from(matches!(it, Level(_)));
                let (all, unknown) = (&mut told.lists[of], &mut 0);
                let near = told.near[of].get_mut(at as usize).unwrap_or(unknown);
                let written = || match of {
                    0 => Some(file.strings.get(at as usize)?.as_bytes()),
                    _ => file.levels.get(at as usize).copied(),
                };
                let next = all.len() as u32;
                if *near == 0 {
                    *near = *all.entry(written()?).or_insert(next) + 1;
                }
                put(out, *near - 1);
                match of {
                    _ if all.len() as u32 == next => {}
                    0 => text(out, written()?),
                    _ => out.extend(written()?),
