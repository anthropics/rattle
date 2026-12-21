// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a check read of other modules, and what a module shows its readers: lists of one shape.

use crate::hash::Digest;
use crate::span::Span;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

/// What kind of thing a group's elaboration read of a name. Variants are declared in tag order,
/// which is also the derived `Ord` the recorder sorts a group's reads by — do not reorder them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum ReadKind {
    /// the name was resolved; the hash covers its interface record as the elaborator sees it
    /// (`antt_elab::incr::key::rhash`): kind, whether the kernel admitted it and with which type,
    /// level parameters, the implicit-argument skeleton (names, determinedness), a data
    /// type's constructors, a record's fields, a record FIELD's fixity. An operator definition's
    /// own fixity is not covered: it belongs to the declaring group and reaches importers
    /// through the export set.
    Scope,
    /// the kernel read the item's interface
    Iface,
    /// the kernel unfolded the item's body
    Body,
    /// a term printed into the group's REPORT (a note, a goal) mentions
    /// the constructor `name` ("<first sort> <constructor>", as the recorder names constructors);
    /// the hash covers the set of OTHER data declarations that declare a constructor of the same
    /// kernel name — what decides whether the printer writes it bare or by its sort, `X.c`
    /// (antt-terms print.rs `con_name`)
    ConShared,
    /// something asked whether a kernel item named exactly `name` exists (the rule that no binder
    /// prints as a global's exact name; the search for a free auxiliary name); the hash says
    /// whether one did ([`NAME_TAKEN`], [`NAME_FREE`])
    NameTaken,
    /// the display asked whether some kernel item's name begins `name.` — a module of that name,
    /// as its items carry it (the rule that no binder prints as a module's name: `Nat` beside
    /// `Nat.add`); the hash says whether one did ([`NAME_TAKEN`], [`NAME_FREE`]). Since format 4.
    ModuleNamed,
    /// conversion chose which of two definitions to unfold: the one of greater rank
    /// (`antt_terms::globals::Def::unfold_rank`), and of two of one rank the one admitted later. (The ranks of one
    /// module's definitions differ in their low 64 bits alone, which rise in the order of admission. The definitions of all the modules
    /// begun in one entry have one rank.) `name`: the definitions
    /// whose ranks it looked at, with a space between, least first: by rank, and within one rank in the order of
    /// admission. The read holds while they still stand in that order. The hash says nothing
    /// ([`NAME_TAKEN`]). A record has one. A cached file has one for each group and each other module of which the group
    /// looked at two or more definitions. (In the list of what a module SHOWS, `antt_elab::artifact::shows`, an entry
    /// of this kind has one definition's name, and for a hash its place among the module's definitions.)
    Standing,
    /// the display asked how the file's header lets something be written (`antt_text::show::Home::ways`):
    /// the item `name` of another module, an operator of the module's own, or any own item in a host's term, which a term printed into the group's REPORT mentions.
    /// The hash says what it was answered: by its own name and in no other way ([`NAME_TAKEN`]), whole ([`NAME_FREE`]), or else a hash of
    /// all the texts that stand for it, in their order, and of whether it can be used in operator form,
    /// with its fixity if so, and of the path for its whole name if its library is mounted at one. Where the display would have written the whole name, and so went on to ask whether a path
    /// leads from the file to the item's module, the hash is one of that hash and the second answer. Only a
    /// declaration group's record holds such reads. A module's cached file holds none: what its header brings follows from its own
    /// text and what it asked of the tables of the modules that it imports ([`ReadKind::Named`]).
    Brought,
    /// the display asked whether a `use` line of the file's header brings `name`, as a name or as what the names behind a qualifier begin
    /// with, so as to keep that spelling from a binder which nobody named, whether or not what is printed mentions the item; or another question to the header.
    /// `name` is made by `antt_elab::elab::OfTheHeader::read_of`. The hash is the answer ([`NAME_TAKEN`], [`NAME_FREE`]). Only a
    /// declaration group's record holds such reads. A module's cached file needs none: the answer follows from its own text and what it asked of the
    /// tables of the modules that it imports ([`ReadKind::Named`]). Since format 12.
    HeaderBrings,
    /// something asked a view of another module's TABLE for a spelling: the scope check, of what the text writes (an item of a `use`
    /// line, a step of a dotted name), or the display, of the own name of an item that a report prints. `name`: the view and the
    /// spelling (`antt_elab::artifact::named_read`); the module is the read's owner. The hash covers all that the view says of the
    /// spelling (`antt_elab::artifact::Spelled`), and is [`NAME_FREE`] where it says nothing: what was looked for and not found is
    /// asked again when the table has grown. Only a module's cached file holds such reads (format 32). A declaration group's record
    /// needs none: its key covers what its names resolved to, and a file is scope-checked afresh before its records are looked at.
    Named,
    /// A kernel item of the module mentions `name`, an item of another module. The hash is of the axioms that this item is or rests on
    /// (`antt_elab::session::hash_of_axioms`), and is [`NAME_FREE`] where there is none. It holds the file's list of what the module rests on.
    /// Only a module's cached file holds such reads (format 52): a declaration group's record keeps no such list.
    RestsOn,
    /// A look-up went through the definitions marked `instance` that are in scope. The hash is of their names, in their order. `name`: the number of the `module _` block in whose parameters it was made, or empty. Only a
    /// declaration group's record holds such a read: for a module's cached file the list follows from its own text and what it asked of the tables ([`ReadKind::Named`]). Since format 19.
    Instances,
    /// The display asked whether the project lets a path begin with `name`, a variable's: by a dependency or a mount. The hash says whether it does ([`NAME_TAKEN`], [`NAME_FREE`]). Only a
    /// declaration group's record holds such reads; a module's cached file has them on a line of its head. Since format 20.
    BeginsAPath,
    /// The kernel read the interface of the symbol `name`, whose bound is long, and of each symbol that it entails. The read stands for those reads
    /// (`antt_text::digest::DigestsOf::entailed_hash`). Only a declaration group's record holds such reads; a module's cached file has them one by one. Since format 23.
    Entails,
}

/// The two hash values of the reads that hold a yes or a no, as [`ReadKind::NameTaken`].
pub const NAME_TAKEN: Digest = Digest([1; 32]);

pub const NAME_FREE: Digest = Digest([0; 32]);

/// The hash of a [`ReadKind::Named`] read that found nothing in the table of a part which lacks rows: the module may have the name.
pub const NAME_NOT_CARRIED: Digest = Digest([2; 32]);

impl ReadKind {
    /// The kind's name in text (`antt print` of a pack or an artifact; cache-debug lines).
    pub fn word(self) -> &'static str {
        match self {
            ReadKind::Scope => "scope",
            ReadKind::Iface => "interface",
            ReadKind::Body => "body",
            ReadKind::ConShared => "con-shared",
            ReadKind::NameTaken => "name-taken",
            ReadKind::ModuleNamed => "module-named",
            ReadKind::Standing => "standing",
            ReadKind::Brought => "brought",
            ReadKind::HeaderBrings => "header-brings",
            ReadKind::Named => "named",
            ReadKind::RestsOn => "rests-on",
            ReadKind::Instances => "instances",
            ReadKind::BeginsAPath => "begins-a-path",
            ReadKind::Entails => "entails",
        }
    }

    #[inline]
    pub fn tag(self) -> u8 {
        match self {
            ReadKind::Scope => 0,
            ReadKind::Iface => 1,
            ReadKind::Body => 2,
            ReadKind::ConShared => 5,
            ReadKind::NameTaken => 6,
            ReadKind::ModuleNamed => 7,
            ReadKind::Standing => 8,
            ReadKind::Brought => 9,
            ReadKind::Named => 10,
            ReadKind::HeaderBrings => 11,
            ReadKind::RestsOn => 12,
            ReadKind::Instances => 13,
            ReadKind::BeginsAPath => 14,
            ReadKind::Entails => 15,
        }
    }
    /// (tags 3 and 4 are reserved and never written; there is no read per
    /// constructor CANDIDATE, since candidate sets are folded into the group's key)
    #[inline]
    pub fn of_tag(t: u8) -> Option<ReadKind> {
        match t {
            0 => Some(ReadKind::Scope),
            1 => Some(ReadKind::Iface),
            2 => Some(ReadKind::Body),
            5 => Some(ReadKind::ConShared),
            6 => Some(ReadKind::NameTaken),
            7 => Some(ReadKind::ModuleNamed),
            8 => Some(ReadKind::Standing),
            9 => Some(ReadKind::Brought),
            10 => Some(ReadKind::Named),
            11 => Some(ReadKind::HeaderBrings),
            12 => Some(ReadKind::RestsOn),
            13 => Some(ReadKind::Instances),
            14 => Some(ReadKind::BeginsAPath),
            15 => Some(ReadKind::Entails),
            _ => None,
        }
    }
}

/// One read: what was read (a stable name), how, and the hash of what was seen.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Read {
    pub kind: ReadKind,
    pub name: Arc<str>,
    pub hash: Digest,
}

/// A read that a cached file lists, with the module that owns what it names (format 26): `None` for a read that
/// needs no owner, since no edit of another module can move it (the build's own items; a bare name found free; what
/// counts as a module's name); or, in a file marked `--@ unowned`, for one that was found to be nobody's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OwnedRead {
    pub read: Read,
    pub owner: Option<Arc<str>>,
}

/// The reads blob: `ARD2`, the distinct names (a count, each a length and its
/// UTF-8), among them the owners', then the reads (a count; each a kind
/// tag byte as in the record packs, an index into the names, the 32-byte hash, and its owner: 0 for none, else
/// one more than an index into the names) — integers in the
/// packs' varint form ([`crate::bytes`]). The reads are written sorted by
/// (name, kind), whatever order they come in, so the bytes are a function of the set.
pub fn encode_reads(reads: &[OwnedRead]) -> Vec<u8> {
    use crate::bytes::{put_str, put_uint};
    let mut reads: Vec<&OwnedRead> = reads.iter().collect();
    reads.sort_by(|a, b| {
        (&*a.read.name, a.read.kind.tag()).cmp(&(&*b.read.name, b.read.kind.tag()))
    });
    // (the reads' names are in order by now, and the owners are few)
    let owners: BTreeSet<&str> = reads.iter().filter_map(|r| r.owner.as_deref()).collect();
    let mut table: Vec<&str> = reads.iter().map(|r| &*r.read.name).collect();
    table.dedup();
    table.extend(&owners);
    table.sort();
    table.dedup();
    let place = |name: &str| table.binary_search(&name).expect("it is in the table") as u64;
    let index: BTreeMap<&str, u64> = owners.iter().map(|it| (*it, place(it))).collect();
    let mut out = Vec::with_capacity(
        16 + table.iter().map(|n| n.len() + 2).sum::<usize>() + reads.len() * 38,
    );
    out.extend_from_slice(b"ARD2");
    put_uint(&mut out, table.len() as u64);
    for name in &table {
        put_str(&mut out, name);
    }
