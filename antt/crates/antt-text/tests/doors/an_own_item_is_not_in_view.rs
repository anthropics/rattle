// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel checks an item (a definition, a data declaration or a record) with only the EARLIER
//! items in view: not its own names, and not a later item's.
//!
//! Nothing else keeps `data Bad = mk (f : Bad → Empty)` out. "There is no positivity check, because
//! there is nothing to check" (`docs/kernel/theory-data.md`, 17.2): asked about `Bad → Empty`, the
//! kernel finds no `Bad`. Each test names the rule that it holds: Δ1 (`docs/kernel/theory.md`,
//! section 8) for a definition, a row of Δ3a's S1 to S8 for a data declaration, Δ4a for a record.
//!
//! Only a caller in Rust can put these cases to the kernel. (An item's own names in a face are the
//! exception: see the last test.) The front end (`crates/antt-text`) resolves names, and refuses an
//! item's own name or a later one before the kernel is asked. So does its reader of binary files. A
//! caller in Rust writes ids, and can write the id that an item is about to get
//! (`Globals::next_data_id` announces it). These tests do that.
//!
//! Every case is submitted by every [`Road`]. Admission on trust is not among them. It types
//! nothing, and its scope pass has a data declaration's own names in view on purpose, so there
//! `data D = c (e : D)` with `e` external is admitted (`PreparedData::admit_trusted`).
//! `api_refusals.rs` asks it about a definition that names itself and about a later item.
//!
//! After every refusal the session holds what it held: the same items under the same ids, and the
//! same names. The refused item's id is spent, by every road ([`assert_ids_after_a_refusal`]). Then a
//! twin is admitted, in the same session, by the same road:
//! the same code writes it, naming an EARLIER item where the case named its own or a later one. So a
//! refusal is about whose name it is, and not about how the case is spelled.

use crate::common;
use crate::judged::judged;
use common::Words;

use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;

// ---- the roads ----

/// A way to have an item checked and installed: the doors called, in order.
#[derive(Clone, Copy, Debug)]
enum Road {
    /// `add_definition`, `add_assumed_definition`, `add_data`, `add_record`.
    OneShot,
    /// `prepare_…`, then a load that is checked in order ([`loaded`]).
    InOrder,
    /// `prepare_…`, `begin_checking`, a check of each item, `finish_checking`.
    Load(By),
}

/// Who checks the items of a load. The two part ways at a load's second item, which a worker meets
/// in the arena that it used for the first, emptied.
#[derive(Clone, Copy, Debug)]
enum By {
    /// A new worker for each item.
    Fresh,
    /// `Worker::check`, with one worker for the whole load.
    Worker,
}

const ROADS: [Road; 4] = [
    Road::OneShot,
    Road::InOrder,
    Road::Load(By::Fresh),
    Road::Load(By::Worker),
];

/// An item as a caller holds it before any call. None has a level parameter.
enum Item {
    Def {
        name: &'static str,
        ty: TmId,
        body: TmId,
    },
    /// `name : ty`, with no body. Its type is checked as a definition's is.
    Assumed {
        name: &'static str,
        ty: TmId,
    },
    Data(DataSig),
    Record(RecordSig),
}

impl Item {
    fn prepare(self, g: &mut Globals) -> PreparedItem {
        match self {
            Item::Def { name, ty, body } => {
                PreparedItem::Def(g.prepare_definition(name, &[], ty, body))
            }
            Item::Assumed { name, ty } => {
                PreparedItem::Def(g.prepare_assumed_definition(name, &[], ty))
            }
            Item::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
            Item::Record(sig) => PreparedItem::Record(g.prepare_record(&sig)),
        }
    }

    fn kind(&self) -> Kind {
        match self {
            Item::Def { .. } | Item::Assumed { .. } => Kind::Definition,
            Item::Data(_) => Kind::Data,
            Item::Record(_) => Kind::Record,
        }
    }

    fn add(self, g: &mut Globals) -> Result<(), Error> {
        match self {
            Item::Def { name, ty, body } => g.add_definition(name, &[], ty, body).map(drop),
            Item::Assumed { name, ty } => g.add_assumed_definition(name, &[], ty).map(drop),
            Item::Data(sig) => g.add_data(&sig).map(drop),
            Item::Record(sig) => g.add_record(&sig).map(drop),
        }
    }
}

/// The verdicts of a load of `items`, checked in the order `order` (positions in `items`) and
/// listed in that order, and how many items the load's end installed.
fn load<const N: usize>(
    g: &mut Globals,
    by: By,
    items: [PreparedItem; N],
    order: [usize; N],
) -> ([Result<(), Error>; N], usize) {
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let mut items = items.map(Some);
    let mut worker = checking.worker(StackBudget::UNLIMITED);
    let verdicts = order.map(|k| {
        let item = items[k].take().expect("each position once");
        match by {
            By::Fresh => checking.worker(StackBudget::UNLIMITED).check(item).verdict,
            By::Worker => worker.check(item).verdict,
        }
    });
    drop(worker);
    (verdicts, g.finish_checking(checking))
}

/// `item` alone, down `road`.
fn submit(g: &mut Globals, road: Road, item: Item) -> Result<(), Error> {
    match road {
        Road::OneShot => item.add(g),
        Road::InOrder => {
            let prepared = item.prepare(g);
            loaded(g, [prepared])
        }
        Road::Load(by) => {
            let prepared = item.prepare(g);
            let ([verdict], installed) = load(g, by, [prepared], [0]);
            assert_eq!(
                installed,
                usize::from(verdict.is_ok()),
                "a load of one item installs it exactly when it was admitted; {road:?}"
            );
            verdict
        }
    }
}

/// What these tests compare of a session before a case and after its refusal. (The twin that
/// follows asks more: an item left outstanding, or a load left open, would stop it.)
#[derive(PartialEq, Debug)]
struct Held {
    /// The id of every installed item.
    items: Vec<ItemRef>,
    /// Whether each name that a case gives an item is taken: `D`, `F`, `L`.
    names_taken: [bool; 3],
    /// How many constructors bear each name that a case gives a constructor.
    constructors: [usize; 10],
    load_in_flight: bool,
}

fn held(g: &Globals) -> Held {
    let constructors = ["c", "pt", "mk", "lp", "sq", "ap", "cm", "ln", "vl", "fc"];
    Held {
        items: g.item_refs().collect(),
        names_taken: ["D", "F", "L"].map(|name| g.name_taken(name)),
        constructors: constructors.map(|name| g.cons_named(name).len()),
        load_in_flight: g.load_in_flight(),
    }
}

/// Whose name a case writes.
#[derive(Clone, Copy, Debug)]
enum Whose {
    /// The item's own: the id that it is about to get.
    Own,
    /// That of an item installed before.
    Earlier,
}

impl Whose {
    fn of<T>(self, own: T, earlier: T) -> T {
        match self {
            Whose::Own => own,
            Whose::Earlier => earlier,
        }
    }
}

/// Asserts that `verdict` is a refusal of the kind `kind`.
fn assert_refused(verdict: Result<(), Error>, kind: ErrorKind, what: &str) {
    match verdict {
        Ok(()) => panic!("ADMITTED: {what}"),
        Err(e) => assert_eq!(e.kind, kind, "{what}: {}", e.words()),
    }
}

/// The ids that the next definition, data declaration and record get ([`KINDS`]' order), in a
/// session where nothing is prepared.
fn next_ids(g: &Globals) -> [ItemRef; 3] {
    KINDS.map(|kind| kind.next(g))
}

/// What a refusal does to the ids. `before` is [`next_ids`] before the case, and `prepared` the kind
/// of each item that the case submitted. By every road an id is issued once: each item that was
/// prepared and not installed, by the caller or inside a one-shot door, has spent its id, so the next
/// id of its kind lies past it.
fn assert_ids_after_a_refusal(g: &Globals, before: [ItemRef; 3], prepared: &[Kind], what: &str) {
    let mut expected = before;
    for &kind in prepared {
        let next = &mut expected[KINDS.iter().position(|&k| k == kind).expect("a kind")];
        *next = the_one_after(*next);
    }
    assert_eq!(next_ids(g), expected, "{what}: the ids issued next");
}

/// Asserts that the kernel finds nothing at `id`: `Z : Type 0 = id` is refused as a term that names
/// an id never issued is.
fn assert_names_nothing(g: &mut Globals, id: ItemRef, what: &str) {
    let kind = match id {
        ItemRef::Def(_) => Kind::Definition,
        ItemRef::Data(_) => Kind::Data,
        ItemRef::Record(_) => Kind::Record,
    };
    let z = Kind::Definition.holding(g.terms(), "Z", named(g.terms(), id));
    assert_refused(
        z.add(g),
        kind.unknown(),
        &format!("{what}: Z, which holds {id:?}"),
    );
}

/// By each road, in a session that `session` has filled: the item `D` that `write` makes with its
/// own name is refused with `kind`, and the session holds what it held. Then the twin is admitted.
/// It has another id than the case had, and that one names nothing.
fn its_own_name_is_refused<S>(
    what: &str,
    kind: ErrorKind,
    session: impl Fn(&mut Globals) -> S,
    write: impl Fn(&Globals, &S, Whose) -> Item,
) {
    for road in ROADS {
        let what = format!("{what}, by {road:?}");
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let s = session(&mut g);
        let (before, ids) = (held(&g), next_ids(&g));
        let item = write(&g, &s, Whose::Own);
        let of_kind = item.kind();
        let own = of_kind.next(&g);
        assert_refused(submit(&mut g, road, item), kind, &what);
        assert_eq!(held(&g), before, "{what}: refused, yet the session changed");
        assert_ids_after_a_refusal(&g, ids, &[of_kind], &what);
        let twin = write(&g, &s, Whose::Earlier);
        submit(&mut g, road, twin).unwrap_or_else(|e| panic!("{what}: the twin is refused: {e}"));
        assert!(
            g.name_taken("D"),
            "{what}: the twin was admitted, yet no D is installed"
        );
        assert_names_nothing(&mut g, own, &what);
    }
}

// ---- the three kinds of item, each holding one type ----

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Definition,
    Data,
    Record,
}

const KINDS: [Kind; 3] = [Kind::Definition, Kind::Data, Kind::Record];

impl Kind {
    /// The id that the next item of this kind gets, in a session where nothing is prepared.
    fn next(self, g: &Globals) -> ItemRef {
        let id = |items: usize| u32::try_from(items).expect("few items");
        match self {
            Kind::Definition => ItemRef::Def(DefId(id(g.defs().len()))),
            Kind::Data => ItemRef::Data(g.next_data_id()),
            Kind::Record => ItemRef::Record(RecordId(id(g.records().len()))),
        }
    }

    /// An item of this kind that is a type in `Type 0` and holds the closed type `held`:
    /// `name : Type 0 = held`, `data name : Type 0 = c (e : held)`, with `e` an EXTERNAL field, or
    /// `record name : Type 0 {f : held}`.
    fn holding(self, ts: &Terms, name: &'static str, held: TmId) -> Item {
        match self {
            Kind::Definition => Item::Def {
                name,
                ty: universe(ts, zero()),
                body: held,
            },
            Kind::Data => Item::Data(plain(name, vec![taking("c", held)])),
            Kind::Record => Item::Record(RecordSig {
                fields: vec![("f".into(), held)],
                ..empty_record(name)
            }),
        }
    }

    /// How the kernel refuses an id of this kind that names nothing in view. The scope pass answers
    /// first: an id is in view if it was issued before the item was prepared (`published::Bound`)
    /// and holds an item.
    fn unknown(self) -> ErrorKind {
        match self {
            Kind::Definition => ErrorKind::UnknownDefinition,
            Kind::Data | Kind::Record => ErrorKind::UnknownData,
        }
    }
}

/// The id after `item`'s, of the same kind.
fn the_one_after(item: ItemRef) -> ItemRef {
    match item {
        ItemRef::Def(d) => ItemRef::Def(DefId(d.0 + 1)),
        ItemRef::Data(x) => ItemRef::Data(DataId(x.0 + 1)),
        ItemRef::Record(r) => ItemRef::Record(RecordId(r.0 + 1)),
    }
}

/// `item` as a term: a definition, the first sort of a data declaration, or a record.
fn named(ts: &Terms, item: ItemRef) -> TmId {
    let none = levels(ts, &[]);
    ts.add(match item {
        ItemRef::Def(d) => Tm::Def(d, none),
        ItemRef::Data(data) => Tm::DataTy(SortRef { data, sort: 0 }, none),
        ItemRef::Record(r) => Tm::RecordTy(r, none),
    })
}

/// `name (e : ty)`: a constructor of sort #0 with one external field.
fn taking(name: &str, ty: TmId) -> ConSig {
    let e = FieldSig::Ext {
        name: "e".into(),
        ty,
    };
    ConSig {
        fields: vec![e],
        ..constant(name)
    }
}

/// `let _ : its_type = it in then`: a term that mentions `it` and is `then`. All three are closed.
/// With it a constant can be mentioned, well typed, wherever a term or a type stands.
fn mentioning(ts: &Terms, its_type: TmId, it: TmId, then: TmId) -> TmId {
    ts.add(Tm::Let(ts.name("_"), its_type, it, then))
}

/// `from → to`, both closed.
fn arrow(ts: &Terms, from: TmId, to: TmId) -> TmId {
    ts.add(Tm::Pi(ts.name("_"), from, to))
}

/// `Two`, as a type.
fn two_ty(ts: &Terms, two: DataId) -> TmId {
    sort(ts, two, &[], &[])
}

/// What every case here rests on: the id that it writes as the item's own is the id that the item
/// gets.
#[test]
fn the_next_id_is_the_id_given() {
    for kind in KINDS {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let two = two(&mut g);
        let next = kind.next(&g);
        let item = kind.holding(g.terms(), "D", two_ty(g.terms(), two));
        assert_eq!(
            item.prepare(&mut g).item(),
            next,
            "{kind:?}: the item got another id than these tests write as its own"
        );
    }
}

/// Δ1, S3 and Δ4a at their plainest: `D : Type 0 = D`, `data D = c (e : D)` with `e` external, and
/// `record D {f : D}`. The twin holds `E`, an earlier item of the same kind.
#[test]
fn an_item_does_not_hold_itself() {
    for kind in KINDS {
        its_own_name_is_refused(
            &format!("{kind:?}: an item that holds itself"),
            kind.unknown(),
            |g| {
                let two = two(g);
                let earlier = kind.next(g);
                let e = kind.holding(g.terms(), "E", two_ty(g.terms(), two));
                e.add(g).expect("E");
                earlier
            },
            |g, &earlier, whose| {
                let held = named(g.terms(), whose.of(kind.next(g), earlier));
                kind.holding(g.terms(), "D", held)
            },
        );
    }
}

// ---- a later item ----

/// By each road, after `Two`: the item `D`, of the kind `first`, that `write` makes with the name
/// of `L`, the item after it, is refused. `L` is a type in `Type 0`, of the kind `second`. In a
/// load `L` is checked FIRST, so that it is on the load's board when `D` is checked, and the load
/// then installs nothing, because it stops at the first item refused. The twin: the same two items
/// with `L` before `D`. The id that `D` had in the case names nothing afterward. Nor does the id that
/// `L` had, though in a load `L` was admitted. (By the one-shot doors there was no `L` in the case: the id
/// that `D` named had not been issued, and the twin's `L` gets it.)
fn a_later_name_is_refused(
    what: &str,
    (first, second): (Kind, Kind),
    write: impl Fn(&Globals, DataId, ItemRef) -> Item,
) {
    for road in ROADS {
        let what = format!("{what}, by {road:?}");
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let two = two(&mut g);
        let (before, ids) = (held(&g), next_ids(&g));
        let l = |g: &Globals| second.holding(g.terms(), "L", two_ty(g.terms(), two));
        let in_order = |g: &mut Globals, d_first: bool, named: ItemRef| {
            let mut prepare = |is_d: bool| match is_d {
                true => write(g, two, named).prepare(g),
                false => l(g).prepare(g),
            };
            let items = [prepare(d_first), prepare(!d_first)];
            let l_is = items[usize::from(d_first)].item();
            assert_eq!(l_is, named, "{what}: L got another id than D names");
            items
        };
        let twin_refused = |e: Error| panic!("{what}: the twin is refused: {e}");

        let (own, next) = (first.next(&g), second.next(&g));
        let later = if first == second {
            the_one_after(next)
        } else {
            next
        };
        let verdict = match road {
            // (there is no later item yet: the id names nothing at all)
            Road::OneShot => write(&g, two, later).add(&mut g),
            // (`L` is listed, and not checked when `D` is)
            Road::InOrder => {
                let items = in_order(&mut g, true, later);
                loaded(&mut g, items)
            }
            Road::Load(by) => {
                let items = in_order(&mut g, true, later);
                let ([of_l, of_d], installed) = load(&mut g, by, items, [1, 0]);
                of_l.unwrap_or_else(|e| panic!("{what}: L, which names only Two, is refused: {e}"));
                assert_eq!(
                    installed, 0,
                    "{what}: D stands first and is to be refused, so the load is to install nothing"
                );
                of_d
            }
        };
        assert_refused(verdict, second.unknown(), &what);
        assert_eq!(held(&g), before, "{what}: refused, yet the session changed");
        let prepared = match road {
            Road::OneShot => &[first][..],
            Road::InOrder | Road::Load(_) => &[first, second][..],
        };
        assert_ids_after_a_refusal(&g, ids, prepared, &what);

        let next = second.next(&g);
        match road {
            Road::OneShot => {
                l(&g).add(&mut g).unwrap_or_else(twin_refused);
                write(&g, two, next)
                    .add(&mut g)
                    .unwrap_or_else(twin_refused);
            }
            Road::InOrder => {
                let items = in_order(&mut g, false, next);
                loaded(&mut g, items).unwrap_or_else(twin_refused);
            }
            Road::Load(by) => {
                let items = in_order(&mut g, false, next);
                let (verdicts, installed) = load(&mut g, by, items, [0, 1]);
                for verdict in verdicts {
                    verdict.unwrap_or_else(twin_refused);
                }
                assert_eq!(
                    installed, 2,
                    "{what}: the twin: both items were admitted, so the load installs both"
                );
            }
        }
        assert_names_nothing(&mut g, own, &what);
        if !matches!(road, Road::OneShot) {
            assert_names_nothing(&mut g, later, &what);
        }
    }
}

/// "Each admitted over the earlier ones" (`theory.md`, section 8): `D` holds `L`, for each pair of
/// kinds. What is in view for an item is fixed when it is prepared (`published::Bound`), whatever
/// has been checked by then.
#[test]
fn an_item_does_not_hold_a_later_item() {
