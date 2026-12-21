



























                    hash: r.hash,
                    kind: r.kind,
                    name: copy(r.name),
                "{} stray byte(s) after the reads",
                0 => None,
                blob.len() - c.pos
                hash,
                hash: r.hash,
                ix => Some(named(ix - 1)?),
                kind,
                kind: r.kind,
                name,
                name: self.names[r.name],
                owner,
                owner: r.owner.map(&mut copy),
                owner: r.owner.map(|at| self.names[at]),
                read: Read {
                ReadKind::of_tag(tag).ok_or_else(|| format!("unknown read kind tag {tag}"))?;
                },
            (read, r.owner)
            ));
            .collect()
            .count();
            .filter(|(_, (read, owner))| wanted(*read, *owner))
            .iter()
            .map(|(r, _)| OwnedRead {
            .take_while(|it| ***it != *r.read.name)
            0 => Some(ReadKind::Scope),
            1 => Some(ReadKind::Iface),
            10 => Some(ReadKind::Named),
            11 => Some(ReadKind::HeaderBrings),
            12 => Some(ReadKind::RestsOn),
            13 => Some(ReadKind::Instances),
            14 => Some(ReadKind::BeginsAPath),
            15 => Some(ReadKind::Entails),
            2 => Some(ReadKind::Body),
            5 => Some(ReadKind::ConShared),
            6 => Some(ReadKind::NameTaken),
            7 => Some(ReadKind::ModuleNamed),
            8 => Some(ReadKind::Standing),
            9 => Some(ReadKind::Brought),
            _ => None,
            bytes: blob,
            false => Err(format!("read name index {ix} of {}", names.len())),
            hash: self.read.hash,
            kind: self.read.kind,
            Led::ByAnItem => "i",
            Led::ByName => "n",
            let hash = Digest(c.hash()?);
            let kind =
            let name = named(c.uint()? as usize)?;
            let owner = match c.uint()? as usize {
            let read = ReadRef {
            let tag = c.take(1)?[0];
            name: &self.read.name,
            names.push(c.str()?);
            owner: self.owner.as_deref(),
            pos: 0,
            ReadKind::BeginsAPath => "begins-a-path",
            ReadKind::BeginsAPath => 14,
            ReadKind::Body => "body",
            ReadKind::Body => 2,
            ReadKind::Brought => "brought",
            ReadKind::Brought => 9,
            ReadKind::ConShared => "con-shared",
            ReadKind::ConShared => 5,
            ReadKind::Entails => "entails",
            ReadKind::Entails => 15,
            ReadKind::HeaderBrings => "header-brings",
            ReadKind::HeaderBrings => 11,
            ReadKind::Iface => "interface",
            ReadKind::Iface => 1,
            ReadKind::Instances => "instances",
            ReadKind::Instances => 13,
            ReadKind::ModuleNamed => "module-named",
            ReadKind::ModuleNamed => 7,
            ReadKind::Named => "named",
            ReadKind::Named => 10,
            ReadKind::NameTaken => "name-taken",
            ReadKind::NameTaken => 6,
            ReadKind::RestsOn => "rests-on",
            ReadKind::RestsOn => 12,
            ReadKind::Scope => "scope",
            ReadKind::Scope => 0,
            ReadKind::Standing => "standing",
            ReadKind::Standing => 8,
            reads.push(ReadIn {
            return Err("no ARD2 magic".into());
            return Err(format!(
            true => Ok(ix),
            |at: usize| Arc::clone(copies[at].get_or_insert_with(|| self.names[at].into()));
            })
            });
            };
            };
        &self,
        (&*a.read.name, a.read.kind.tag()).cmp(&(&*b.read.name, b.read.kind.tag()))
        (self.reads.iter().zip(self.with_owners_places()))
        16 + table.iter().map(|n| n.len() + 2).sum::<usize>() + reads.len() * 38,
        at += table[at..]
        for _ in 0..n_names {
        for _ in 0..n_reads {
        format!("{} {} {} {how}", self.module, self.at.start, self.at.end)
        if c.pos != blob.len() {
        if c.take(4)? != b"ARD2" {
        let how = match self.by {
        let mut c = crate::bytes::Reader {
        let mut copies: Vec<Option<Arc<str>>> = vec![None; self.names.len()];
        let mut copy =
        let mut names: Vec<&'b str> = Vec::with_capacity(n_names.min(1 << 16));
        let mut reads = Vec::with_capacity(n_reads.min(1 << 16));
        let n_names = c.uint()? as usize;
        let n_reads = c.uint()? as usize;
        let named = |ix: usize| match ix < names.len() {
        match self {
        match self {
        match t {
        mut wanted: impl FnMut(ReadRef<'b>, Option<usize>) -> bool,
        Ok(ReadsIn { names, reads })
        out.extend_from_slice(&r.read.hash.0);
        out.push(r.read.kind.tag());
        put_str(&mut out, name);
        put_uint(&mut out, at as u64);
        put_uint(&mut out, r.owner.as_deref().map_or(0, |o| index[o] + 1));
        ReadRef {
        self.names.len()
        self.owned_if(|_, _| true)
        self.reads.is_empty()
        self.reads.iter().map(|r| {
        self.reads.len()
        self.reads.retain(|r| r.owner.is_some());
        self.with_owners_places().map(|(r, _)| r)
        }
        }
        }
        }
        }
        }
        }
        }
        })
        };
        };
        };
    #[inline]
    #[inline]
    ) -> Vec<OwnedRead> {
    );
    // (the reads' names are in order by now, and the owners are few)
    /// ([`NAME_TAKEN`]). A record has one. A cached file has one for each group and each other module of which the group
    /// (`antt_elab::incr::key::rhash`): kind, whether the kernel admitted it and with which type,
    /// (`antt_elab::session::hash_of_axioms`), and is [`NAME_FREE`] where there is none. It holds the file's list of what the module rests on.
    /// (`antt_terms::globals::Def::unfold_rank`), and of two of one rank the one admitted later. (The ranks of one
    /// (`antt_text::digest::DigestsOf::entailed_hash`). Only a declaration group's record holds such reads; a module's cached file has them one by one. Since format 23.
    /// (antt-terms print.rs `con_name`)
    /// (tags 3 and 4 are reserved and never written; there is no read per
    /// [`ReadsIn::owned`], of those that are `wanted`, which is handed what [`ReadsIn::with_owners_places`] gives.
    /// `Err` names what is malformed.
    /// `name` is made by `antt_elab::elab::OfTheHeader::read_of`. The hash is the answer ([`NAME_TAKEN`], [`NAME_FREE`]). Only a
    /// `Nat.add`); the hash says whether one did ([`NAME_TAKEN`], [`NAME_FREE`]). Since format 4.
    /// `pub use`.
    /// A kernel item of the module mentions `name`, an item of another module. The hash is of the axioms that this item is or rests on
    /// A look-up went through the definitions marked `instance` that are in scope. The hash is of their names, in their order. `name`: the number of the `module _` block in whose parameters it was made, or empty. Only a
    /// A name led into the module itself: a `use` line names it, or a path goes through it or ends in it, through any alias or `pub use`. (A
    /// a term printed into the group's REPORT (a note, a goal) mentions
    /// about an owner can be kept by its place.
    /// admission. The read holds while they still stand in that order. The hash says nothing
    /// all the texts that stand for it, in their order, and of whether it can be used in operator form,
    /// another reason: the name `lib.A.B` tells of them.)
    /// as its items carry it (the rule that no binder prints as a module's name: `Nat` beside
    /// asked again when the table has grown. Only a module's cached file holds such reads (format 32). A declaration group's record
    /// begun in one entry have one rank.) `name`: the definitions
    /// constructor CANDIDATE, since candidate sets are folded into the group's key)
    /// conversion chose which of two definitions to unfold: the one of greater rank
    /// declaration group's record holds such a read: for a module's cached file the list follows from its own text and what it asked of the tables ([`ReadKind::Named`]). Since format 19.
    /// declaration group's record holds such reads. A module's cached file holds none: what its header brings follows from its own
    /// declaration group's record holds such reads. A module's cached file needs none: the answer follows from its own text and what it asked of the
    /// declaration group's record holds such reads; a module's cached file has them on a line of its head. Since format 20.
    /// Drops the reads that have no owner.
    /// How many names the table has: every place that [`ReadsIn::with_owners_places`] gives is less.
    /// How many reads there are.
    /// its name's place in the table
    /// its owner's place in the table
    /// kernel name — what decides whether the printer writes it bare or by its sort, `X.c`
    /// leads from the file to the item's module, the hash is one of that hash and the second answer. Only a
    /// level parameters, the implicit-argument skeleton (names, determinedness), a data
    /// line, a step of a dotted name), or the display, of the own name of an item that a report prints. `name`: the view and the
    /// looked at two or more definitions. (In the list of what a module SHOWS, `antt_elab::artifact::shows`, an entry
    /// module that a path only passes by its `mod` line, as `lib` and `lib.A` in `lib.A.B.x`, is not listed unless the file holds its table for
    /// module's definitions differ in their low 64 bits alone, which rise in the order of admission. The definitions of all the modules
    /// needs none: its key covers what its names resolved to, and a file is scope-checked afresh before its records are looked at.
    /// No name led into the module, but it declares an item that a `use` leaf brings or that a path ends in: another module passes the item on by
    /// of this kind has one definition's name, and for a hash its place among the module's definitions.)
    /// Only a module's cached file holds such reads (format 52): a declaration group's record keeps no such list.
    /// own fixity is not covered: it belongs to the declaring group and reaches importers
    /// prints as a global's exact name; the search for a free auxiliary name); the hash says
    /// something asked a view of another module's TABLE for a spelling: the scope check, of what the text writes (an item of a `use`
    /// something asked whether a kernel item named exactly `name` exists (the rule that no binder
    /// spelling (`antt_elab::artifact::named_read`); the module is the read's owner. The hash covers all that the view says of the
    /// spelling (`antt_elab::artifact::Spelled`), and is [`NAME_FREE`] where it says nothing: what was looked for and not found is
    /// tables of the modules that it imports ([`ReadKind::Named`]). Since format 12.
    /// text and what it asked of the tables of the modules that it imports ([`ReadKind::Named`]).
    /// the blob's table of names, the owners' among them
    /// the constructor `name` ("<first sort> <constructor>", as the recorder names constructors);
    /// the display asked how the file's header lets something be written (`antt_text::show::Home::ways`):
    /// the display asked whether a `use` line of the file's header brings `name`, as a name or as what the names behind a qualifier begin
    /// the display asked whether some kernel item's name begins `name.` — a module of that name,
    /// The display asked whether the project lets a path begin with `name`, a variable's: by a dependency or a mount. The hash says whether it does ([`NAME_TAKEN`], [`NAME_FREE`]). Only a
    /// the first name whose reading led to it, in the order in which antt reads the text; for [`Led::ByName`], the first that led into it
    /// the hash covers the set of OTHER data declarations that declare a constructor of the same
    /// The hash says what it was answered: by its own name and in no other way ([`NAME_TAKEN`]), whole ([`NAME_FREE`]), or else a hash of
    /// the item `name` of another module, an operator of the module's own, or any own item in a host's term, which a term printed into the group's REPORT mentions.
    /// The kernel read the interface of the symbol `name`, whose bound is long, and of each symbol that it entails. The read stands for those reads
    /// the kernel read the item's interface
    /// the kernel unfolded the item's body
    /// The kind's name in text (`antt print` of a pack or an artifact; cache-debug lines).
    /// the module's own whole name, whatever the text writes for it
    /// the name was resolved; the hash covers its interface record as the elaborator sees it
    /// The reads with their texts copied: each name of the table that a read has, once.
    /// The reads, in the blob's order, each with its owner's place in the table of names. Reads that have one place have one owner, so what is found out
    /// The reads, in the blob's order.
    /// through the export set.
    /// type's constructors, a record's fields, a record FIELD's fixity. An operator definition's
    /// whether a name led into the module, or it only declares an item that was named
    /// whether one did ([`NAME_TAKEN`], [`NAME_FREE`])
    /// whose ranks it looked at, with a space between, least first: by rank, and within one rank in the order of
    /// with its fixity if so, and of the path for its whole name if its library is mounted at one. Where the display would have written the whole name, and so went on to ask whether a path
    /// with, so as to keep that spelling from a binder which nobody named, whether or not what is printed mentions the item; or another question to the header.
    BeginsAPath,
    Body,
    Brought,
    ByAnItem,
    ByName,
    ConShared,
    Entails,
    for name in &table {
    for r in &reads {
    format!("{} {spelling}", if whole { "all" } else { "pub" })
    hash: Digest,
    HeaderBrings,
    Iface,
    Instances,
    kind: ReadKind,
    let index: BTreeMap<&str, u64> = owners.iter().map(|it| (*it, place(it))).collect();
    let mut at = 0;
    let mut out = Vec::with_capacity(
    let mut reads: Vec<&OwnedRead> = reads.iter().collect();
    let mut table: Vec<&str> = reads.iter().map(|r| &*r.read.name).collect();
    let owners: BTreeSet<&str> = reads.iter().filter_map(|r| r.owner.as_deref()).collect();
    let place = |name: &str| table.binary_search(&name).expect("it is in the table") as u64;
    ModuleNamed,
    name: usize,
    Named,
    names: Vec<&'b str>,
    NameTaken,
    out
    out.extend_from_slice(b"ARD2");
    owner: Option<usize>,
    pub at: Span,
    pub by: Led,
    pub fn by_ref(&self) -> ReadRef<'_> {
    pub fn decode(blob: &'b [u8]) -> Result<ReadsIn<'b>, String> {
    pub fn is_empty(&self) -> bool {
    pub fn iter(&self) -> impl Iterator<Item = ReadRef<'b>> + '_ {
    pub fn keep_the_owned(&mut self) {
    pub fn len(&self) -> usize {
    pub fn names(&self) -> usize {
    pub fn of_tag(t: u8) -> Option<ReadKind> {
    pub fn owned(&self) -> Vec<OwnedRead> {
    pub fn owned_if(
    pub fn tag(self) -> u8 {
    pub fn with_owners_places(&self) -> impl Iterator<Item = (ReadRef<'b>, Option<usize>)> + '_ {
    pub fn word(self) -> &'static str {
    pub fn words(&self) -> String {
    pub hash: Digest,
    pub hash: Digest,
    pub kind: ReadKind,
    pub kind: ReadKind,
    pub module: Arc<str>,
    pub name: &'a str,
    pub name: Arc<str>,
    pub owner: Option<&'a str>,
    pub owner: Option<Arc<str>>,
    pub read: Read,
    put_uint(&mut out, reads.len() as u64);
    put_uint(&mut out, table.len() as u64);
    reads.sort_by(|a, b| {
    reads: Vec<ReadIn>,
    RestsOn,
    Scope,
    Standing,
    table.dedup();
    table.dedup();
    table.extend(&owners);
    table.sort();
    use crate::bytes::{put_str, put_uint};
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
    });
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a check read of other modules, and what a module shows its readers: lists of one shape.
/// (name, kind), whatever order they come in, so the bytes are a function of the set.
/// A module that the reading of a text's names led to. The text's own module is none.
/// A read that a cached file lists, as an [`OwnedRead`] has it, with the texts borrowed.
/// A read that a cached file lists, with the module that owns what it names (format 26): `None` for a read that
/// A reads blob ([`encode_reads`]) taken apart where it lies: the names are pieces of the blob, and nothing of it is copied but the hashes. A run judges
/// counts as a module's name); or, in a file marked `--@ unowned`, for one that was found to be nobody's.
/// every kept file by its reads, and then lets go of them.
/// How the reading of names led to a module ([`Walked::by`]).
/// needs no owner, since no edit of another module can move it (the build's own items; a bare name found free; what
/// one more than an index into the names) — integers in the
/// One read of a [`ReadsIn`].
/// One read: what was read (a stable name), how, and the hash of what was seen.
/// packs' varint form ([`crate::bytes`]). The reads are written sorted by
/// tag byte as in the record packs, an index into the names, the 32-byte hash, and its owner: 0 for none, else
/// The hash of a [`ReadKind::Named`] read that found nothing in the table of a part which lacks rows: the module may have the name.
/// The name of a [`ReadKind::Named`] read: the view (`all` rows, or the `pub` ones) and the spelling. (A spelling holds no blank.)
/// The reads blob: `ARD2`, the distinct names (a count, each a length and its
/// The two hash values of the reads that hold a yes or a no, as [`ReadKind::NameTaken`].
/// UTF-8), among them the owners', then the reads (a count; each a kind
/// What kind of thing a group's elaboration read of a name. Variants are declared in tag order,
/// which is also the derived `Ord` the recorder sorts a group's reads by — do not reorder them.
impl OwnedRead {
impl ReadKind {
impl Walked {
impl<'b> ReadsIn<'b> {
pub const NAME_FREE: Digest = Digest([0; 32]);
pub const NAME_NOT_CARRIED: Digest = Digest([2; 32]);
pub const NAME_TAKEN: Digest = Digest([1; 32]);
pub enum Led {
pub enum ReadKind {
pub fn encode_reads(reads: &[OwnedRead]) -> Vec<u8> {
pub fn named_read(whole: bool, spelling: &str) -> String {
pub struct OwnedRead {
pub struct Read {
pub struct ReadRef<'a> {
pub struct ReadsIn<'b> {
pub struct Walked {
struct ReadIn {
use crate::hash::Digest;
use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;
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
