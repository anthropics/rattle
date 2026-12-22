
























                    *near = *all.entry(written()?).or_insert(next) + 1;
                    0 => Some(file.strings.get(at as usize)?.as_bytes()),
                    0 => text(out, written()?),
                    _ => file.levels.get(at as usize).copied(),
                    _ => out.extend(written()?),
                    _ => rtag::EXT_RECORD,
                    _ if all.len() as u32 == next => {}
                    CON | PATHCON => rtag::EXT_CON,
                    DATATY | ELIM => rtag::EXT_SORT,
                    DEF | COFSYM => rtag::EXT_DEF,
                    put(out, place);
                    roots[1] = b.small()?;
                (file.names).push((file.strings.get(name as usize)?, what));
                (kind != itag::SYMBOL || roots[0] == 0 && first & !OWN == COFTYPE).then_some(())?;
                (kind == asked).then_some(())?;
                (None, roots)
                (roots[0].max(roots[1]) < count && roots[0] + 1 == of_the_type).then_some(())?;
                (self.bytes[at] & !OWN == SUBTY).then_some(())?;
                (Some((0, 1)), vec![told.children[children]])
                count
                file: self,
                here,
                if *near == 0 {
                if matches!(kind, itag::DEF | itag::SYMBOL) {
                if matches!(kind, rtag::EXT_SORT | rtag::EXT_CON) {
                kind,
                let (all, unknown) = (&mut told.lists[of], &mut 0);
                let (at, children) = told.begins[ty as usize];
                let (b, mut roots) = (&mut Bytes(&self.bytes[it.levels..]), Vec::new());
                let (kind, id, place) = *self.targets.get(it as usize)?;
                let asked = match tag {
                let its = told.begins[k as usize].1..told.begins[k as usize + 1].1;
                let named = file.refs.len() as u32 + extension;
                let near = told.near[of].get_mut(at as usize).unwrap_or(unknown);
                let next = all.len() as u32;
                let of = usize::from(matches!(it, Level(_)));
                let place = |k: u32| told.places[k as usize];
                let written = || match of {
                levels = at(b);
                levels = at(b);
                levels,
                list(b, &mut m, |b, _| b.small().map(drop))?;
                m.met(Declares(b.small()?, Declared::Item))?;
                match of {
                named,
                nameless,
                names,
                near.clear();
                near.resize(len, 0);
                nodes,
                of_the_type = b.small()?;
                out,
                out.push(file.strings.get(at as usize).map(|_| 0)?)
                put(out, *near - 1);
                put(out, id);
                put(out, place(self.here) - place(self.here - back));
                return Some(());
                return term(b, m);
                roots = [b.small()?; 2];
                roots,
                signature(b, &mut Below(&mut roots, 0), it.kind)?;
                signature(b, &mut m, kind)?;
                supposes: first & !OWN == COFSYM,
                targets,
                text(out, file.strings.get(extension as usize)?.as_bytes());
                text(out, payload);
                told,
                told.named.extend((!self.nameless).then_some(it));
                told.named.extend((!self.nameless).then_some(named));
                told.order.push(k);
                told.places[k as usize] = told.order.len() as u32;
                ty + 1
                work.extend(told.children[its].iter().map(|&it| (it, false)));
                work.push((k, true));
                }
                }
                }
                }
                };
                };
            (!names.is_empty()).then_some(())?;
            (0..count).try_for_each(|_| node(b, &mut m))?;
            (0..count).try_for_each(|_| node(b, m))?;
            (0..number().and(number())?).try_for_each(|_| number().and(number()).map(drop))?;
            (_, itag::DATA | itag::RECORD) => {
            (m.0.items).push(Item {
            (Sends::Body, _) => (None, vec![body]),
            (Sends::Statement, _) => (Some((0, 1)), vec![ty]),
            (Sends::Statement, itag::SEALED) => {
            (Sends::Type(rank, kind), _) => (Some((rank, kind)), vec![ty]),
            (Sends::Whole(rank), itag::DEF) => (Some((rank, 0)), vec![ty, body]),
            (Sends::Whole(rank), kind) => (Some((rank, kind - 2)), vec![body]),
            // (of a sealed `A [ψ ↦ u]`: `A`)
            1 + u8::from(tag == PI) + 2 * u8::from(tag == LET)
            _ => return Some(()),
            _ => {}
            b.small()?;
            Binder(at) if self.nameless && !told.lists[0].is_empty() => {
            Binder(at) | Label(at) | Level(at) => {
            bytes,
            Child(back) => self.0.push(self.1.checked_sub(back).filter(|_| back > 0)?),
            Child(back) => {
            Child(it) | Term(it) if ALL => put(out, it),
            Declares(..) => {}
            Declares(name, what) => {
            file.named.push(named as u32);
            file: self,
            for (near, len) in told.near.iter_mut().zip(lens) {
            from.get(..again.len()).filter(|it| *it == again)
            here,
            if below_it_done {
            if is_def {
            if is_def {
            if kind == itag::FIELD_EXT {
            items,
            let (from, mut again) = (b.0, Vec::new());
            let (mut levels, mut of_the_type, mut roots) = (0, 0, [0; 2]);
            let (named, names) = (m.0.named.len(), m.0.names.len());
            let (named, names) = (named..m.0.named.len(), names..m.0.names.len());
            let (nodes, count, first) = (at(b), b.small()?, *b.0.first()?);
            let (tag, first) = (b.byte().filter(|it| *it <= rtag::LOCAL_RECORD)?, b.small()?);
            let at = m.told.begins[m.here as usize].0;
            let at = self.bytes.len() - b.0.len();
            let b = &mut Bytes(&self.bytes[it.nodes..]);
            let below = told.children[it[0].1..it[1].1].iter();
            let count = b.small()?;
            let count = if let Sends::Type(..) = sends {
            let is_def = !matches!(kind, itag::DATA | itag::RECORD);
            let kind = b.byte().filter(|it| *it < itag::STATED)?;
            let kind = b.byte().filter(|it| *it <= itag::FIELD_REC)?;
            let lens = [self.strings.len(), self.levels.len()];
            let m = &mut Writes::<true> {
            let mut number = || b.number::<u64>().inspect(|&it| put(&mut again, it));
            let two = matches!(tag, rtag::EXT_CON | rtag::LOCAL_SORT | rtag::LOCAL_CON);
            levels,
            list(b, m, term)
            list(b, m, |b, m| m.met(Text(b.small()?)))?;
            Literal(extension, _) => refs + extension as usize,
            Literal(extension, payload) => {
            m.here = m.told.order[at];
            m.met(Binder(b.small()?))?;
            m.met(Number(b.small()?.into()))?;
            m.met(Number(count.into()))?;
            m.met(Number(rank)).and(m.met(Tag(kind)))?;
            m.met(Reference(tag, b.small()?))?;
            m.met(Tag(kind)).and(text(b, m))?;
            named,
            nameless,
            names,
            node(&mut Bytes(&self.bytes[at..]), m)?;
            node(b, &mut Below(&mut told.children, k))?;
            Number(n) => put(out, n),
            out,
            out.extend(it);
            put(out, it.len() as u64);
            Reference(_, it) => Some(it as usize).filter(|it| *it < refs)?,
            Reference(tag, it) => {
            refs,
            return list(b, m, |b, m| m.met(Level(b.small()?)));
            return self.ends(it, head, &roots, m);
            return signature(b, m, it.kind);
            self.lay_out(it, told)?;
            sizes.push(below.fold(1, |n, &it| n.saturating_add(sizes[it as usize])));
            Some((tag, first, if two { b.small()? } else { 0 }))
            strings,
            Tag(tag) => out.push(tag),
            targets,
            tele(b, m)?;
            Term(it) => put(out, told.places[it as usize] - 1),
            Term(it) => self.0.push(it),
            Text(it) => text(out, file.strings.get(it as usize)?.as_bytes()),
            told,
            told.begins.push((at, told.children.len()));
            Universe(it) => out.extend(*file.levels.get(it as usize)?),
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
            } else if *told.places.get(k as usize)? == 0 {
            } else {
            } else {
            });
            };
            };
        &self,
        &self,
        (0..b.small()?).map(|_| name(b)).collect()
        (0..faces).try_for_each(|_| term(b, m).and(term(b, m)))
        (file, k): (usize, usize),
        (told, nameless): (&mut Told<'a>, bool),
        // (it is passed on as it stands, so each number must be written in the one way that all read alike)
        // each node after its children, the last first
        _ => return None,
        APP | THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
        b.0.is_empty().then_some(m.0)
        COE | FCOE | V => 4,
        COFSYM => return m.met(Reference(tag, b.small()?)),
        CON => return m.met(Reference(tag, b.small()?)).and(list(b, m, child)),
        DEF | DATATY | ELIM | PATHCON | RECORDTY => {
        EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => return list(b, m, child),
        for _ in 0..b.small()? {
        for at in 0..m.told.order.len() {
        for it in told.begins.windows(2) {
        for k in 0..b.small()? {
        head: Option<(u128, u8)>,
        if !all {
        if all {
        if let Some((rank, kind)) = head {
        if matches!(it.kind, itag::DATA | itag::RECORD) {
        if nameless && std::mem::replace(&mut told.file, file + 1) != file + 1 {
        if self.items[k].kind == itag::RECORD {
        if std::mem::replace(self.1.get_mut(named)?, item) != item {
        it: &Item,
        ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => 0,
        let (file, told, out) = (self.file, &mut *self.told, &mut *self.out);
        let (head, roots) = match (sends, it.kind) {
        let (it, here) = (&self.items[k], 0);
        let (items, named, names) = Default::default();
        let (mut m, at) = (Skim(file, met), |b: &Bytes| bytes.len() - b.0.len());
        let (refs, file) = (self.0.refs.len(), &mut self.0);
        let [ty, body] = it.roots;
        let [ty, body] = self.items[k].roots.map(|it| sizes[it as usize]);
        let all = nameless && matches!(sends, Sends::Whole(_) | Sends::Type(..));
        let b = &mut Bytes(&self.bytes[it.levels..]);
        let b = &mut Bytes(&self.bytes[it.nodes..]);
        let b = &mut Bytes(&self.bytes[self.items[k].levels..]);
        let b = &mut Bytes(bytes.strip_prefix(MAGIC)?);
        let end = self.bytes.len() - b.0.len();
        let faces = b.small()?;
        let file = File {
        let item = file.items.len() as u32 + 1;
        let level = |b: &mut Bytes<'a>| {
        let levels = (0..b.small()?).map(|_| level(b)).collect::<Option<_>>()?;
        let m = &mut Writes::<false> {
        let met = vec![0; refs.len() + strings.len()];
        let mut sizes = Vec::<u64>::new();
        let mut work = Vec::from_iter(roots.iter().map(|&it| (it, false)));
        let name = b.small()?;
        let name = |b: &mut Bytes| self.strings.get(b.small()? as usize).copied();
        let named = match it {
        let reference = |b: &mut Bytes| {
        let refs = (0..b.small()?).map(|_| reference(b));
        let refs = refs.collect::<Option<Vec<_>>>()?;
        let sort = b.small()?;
        let strings = (0..b.small()?).map(|_| str::from_utf8(b.bytes()?).ok());
        let strings = strings.collect::<Option<Vec<_>>>()?;
        let text = |out: &mut Vec<u8>, it: &[u8]| {
        LET | PI | LAM | BIND | ILAM | CLAM | EXT | EXTLAM => {
        list(b, m, term).and(list(b, m, text))?;
        list(b, m, |b, m| {
        LIT => return m.met(Literal(b.small()?, b.bytes()?)),
        m.met(Declares(b.small()?, Declared::Item))?;
        m.met(Declares(b.small()?, Declared::Sort(sorts.next()?)))?;
        m.met(Declares(name, Declared::Con(sort, cons.next()?)))?;
        m.met(Number(2 * u128::from(faces)))?;
        m.met(Number(sort.into()))?;
        m: &mut M,
        match it {
        match it {
        out: &mut Vec<u8>,
        PRFTYPE | INS | OUTS => 1,
        PROJ => return child(b, m).and(m.met(Label(b.small()?))),
        put(m.out, m.told.order.len() as u64);
        RECTY | REC => return list(b, m, field),
        return tele(b, m);
        roots.iter().try_for_each(|&it| m.met(Term(it)))
        roots: &[u32],
        self.ends(it, head, &roots, m)
        self.lay_out(&self.items[k], told)?;
        sends: Sends,
        Some(())
        Some(())
        Some(())
        Some(())
        Some(ty.saturating_add(body))
        SUBTY => 3,
        targets: &[Target],
        tele(b, m)
        told.begins.clear();
        told.begins.push((end, told.children.len()));
        told.children.clear();
        told.order.clear();
        told.places.clear();
        told.places.resize(told.begins.len() - 1, 0);
        TYPE => return m.met(Level(b.small()?)),
        VAR => return m.met(Number(b.small()?.into())),
        while let Some((k, below_it_done)) = work.pop() {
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
        })?;
        };
        };
        };
        };
        };
        };
        };
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    (0..children).try_for_each(|_| child(b, m))
    (0..n).try_for_each(|_| one(b, m))
    ) -> Option<()> {
    ) -> Option<()> {
    /// `None`: these are not the items of a whole file.
    /// a definition or a record
    /// all of it, with its rank
    /// Finds where the nodes begin, and their children.
    /// how far back it stands
    /// How many nodes the type and the body of definition `k` have when they are written out.
    /// in [`File::named`] and [`File::names`]
    /// its first node is a symbol, as in a type `[Υ s] → A`
    /// its sort, and its place among the declaration's constructors
    /// its type, as a definition of this kind
    /// names and levels, with their places
    /// of a definition: the nodes of its type and of its body or bound
    /// of the item in hand: where each node begins, where its children begin among all, and these
    /// tag and operands
    /// the name of its extension
    /// the nodes that are sent, and each node's place among them plus one
    /// The references that the items' nodes hold, once an item. From the number of references on: the strings that name extensions of literals.
    /// the type of a reference to it, as an axiom
    /// those of the file in hand, for a kernel: their places plus one
    /// What follows the nodes. `head`: of a definition, its rank and kind.
    /// what the parts with names of variables have named, as in [`File::named`]
    /// what they declare; the first is the item's name
    /// where its level names begin, and its nodes, at their count
    /// With the names of variables it is what the session's writer makes of the same item.
    /// with the tag of its node
    /// Writes item `k` after its tag and id. `told` serves one door, and `file` tells this file from the others.
    b: &mut Bytes,
    begins: Vec<(usize, usize)>,
    Binder(u32),
    Body,
    bytes: &'a [u8],
    Child(u32),
    children: Vec<u32>,
    Con(u32, u32),
    Declares(u32, Declared),
    file: &'w File<'a>,
    file: usize,
    fn ends<M: Meets>(
    fn lay_out(&self, it: &Item, told: &mut Told) -> Option<()> {
    fn met(&mut self, it: Met) -> Option<()> {
    fn met(&mut self, it: Met) -> Option<()> {
    fn met(&mut self, it: Met) -> Option<()> {
    fn met(&mut self, it: Met) -> Option<()>;
    here: u32,
    if kind == itag::RECORD {
    if kind == itag::RECORD {
    Item,
    Label(u32),
    let (mut sorts, mut cons) = (0.., 0..);
    let child = |b: &mut Bytes, m: &mut M| m.met(Child(b.small()?));
    let children = match tag {
    let field = |b: &mut Bytes, m: &mut M| m.met(Label(b.small()?)).and(child(b, m));
    let n = b.small()?;
    let tag = b.byte()? & !OWN;
    let tele = |b: &mut Bytes, m: &mut M| list(b, m, |b, m| text(b, m).and(term(b, m)));
    let term = |b: &mut Bytes, m: &mut M| m.met(Term(b.small()?));
    let text = |b: &mut Bytes, m: &mut M| m.met(Text(b.small()?));
    Level(u32),
    levels: usize,
    levels: Vec<&'a [u8]>,
    list(b, m, text)?;
    list(b, m, |b, m| {
    list(b, m, |b, m| {
    lists: [BTreeMap<&'a [u8], u32>; 2],
    Literal(u32, &'a [u8]),
    m.met(Number(n.into()))?;
    m.met(Tag(tag))?;
    m.met(Universe(b.small()?))?;
    m: &mut M,
    mut one: impl FnMut(&mut Bytes, &mut M) -> Option<()>,
    nameless: bool,
    near: [Vec<u32>; 2],
    nodes: usize,
    Number(u128),
    order: Vec<u32>,
    out: &'w mut Vec<u8>,
    places: Vec<u32>,
    pub fn as_a_tree(&self, k: usize, told: &mut Told) -> Option<u64> {
    pub fn level_names(&self, k: usize) -> Option<Vec<&'a str>> {
    pub fn read(bytes: &'a [u8]) -> Option<File<'a>> {
    pub fn write(
    pub items: Vec<Item>,
    pub kind: u8,
    pub named: Range<usize>,
    pub named: Vec<u32>,
    pub named: Vec<u32>,
    pub names: Range<usize>,
    pub names: Vec<(&'a str, Declared)>,
    pub refs: Vec<(u8, u32, u32)>,
    pub strings: Vec<&'a str>,
    pub supposes: bool,
    Reference(u8, u32),
    roots: [u32; 2],
    Sort(u32),
    Statement,
    Tag(u8),
    targets: &'w [Target],
    tele(b, m)?;
    Term(u32),
    Text(u32),
    told: &'w mut Told<'a>,
    Type(u128, u8),
    Universe(u32),
    Whole(u128),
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
    })
    })?;
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[inline(always)]
#[inline(always)]
) -> Option<()> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The items of a checked file ([`crate::items`]) as parts of the wire ([`crate::wire`]), byte to byte.
/// `ALL`: every node is written, in the file's order.
/// An item by its table and id on the wire, with a place in it.
/// Reads a count, tells it to `m`, and calls `one` so many times.
/// The children of the node of this number, or the nodes that a signature names.
/// The file so far, and for each entry that [`File::named`] may hold the last item that named it, plus one.
/// What a door has been told.
/// What a walk over an item meets. Names, levels, references and nodes come by their numbers in the file.
/// What follows the nodes of a data or record declaration.
/// What is sent of a definition.
enum Met<'a> {
fn list<M: Meets>(
fn node<M: Meets>(b: &mut Bytes, m: &mut M) -> Option<()> {
fn signature<M: Meets>(b: &mut Bytes, m: &mut M, kind: u8) -> Option<()> {
impl Meets for Below<'_> {
impl Meets for Skim<'_> {
impl<'a> File<'a> {
impl<const ALL: bool> Meets for Writes<'_, '_, ALL> {
pub enum Declared {
pub enum Sends {
pub struct File<'a> {
pub struct Item {
pub struct Told<'a> {
pub type Target = (u8, u32, u32);
struct Below<'t>(&'t mut Vec<u32>, u32);
struct Skim<'a>(File<'a>, Vec<u32>);
struct Writes<'a, 'w, const ALL: bool> {
trait Meets {
use crate::items::{MAGIC, itag, rtag, tag::*};
use crate::wire::{Bytes, put};
use Met::*;
use std::collections::BTreeMap;
use std::ops::Range;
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
