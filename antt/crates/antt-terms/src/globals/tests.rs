// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the doors keep to themselves, with a stand-in behind them that says yes to everything.

use super::*;
use crate::behind::{Answer, Copies};
use crate::data::{ConSig, SortSig};
use crate::level::Level;
use crate::syntax::Tm;
use crate::trace::ReadKind;
use std::sync::{Mutex, OnceLock};

type Reads = Arc<Mutex<Vec<ItemRef>>>;

/// It says that it has read what the list holds.
#[derive(Debug, Default)]
struct SaysYes(Reads, OnceLock<Box<dyn std::any::Any + Send + Sync>>);

impl Copies for SaysYes {
    fn part(&self, _: Showing<'_>, _: (ItemRef, bool)) -> Vec<u8> {
        Vec::new()
    }
    fn gift(&self, _: Showing<'_>, _: DefId, _: TmId) -> Vec<u8> {
        Vec::new()
    }
    fn copy(&self) -> &OnceLock<Box<dyn std::any::Any + Send + Sync>> {
        &self.1
    }
    fn bindings(&self, _: usize) -> Vec<(ItemRef, Vec<u8>)> {
        Vec::new()
    }
}

impl Behind for SaysYes {
    fn ask(&self, _: Showing<'_>, _: Limits, _: Asked<'_>) -> Answer {
        let read = self.0.lock().expect("no holder panics");
        let reads = Vec::from_iter(read.iter().map(|&it| (it, ReadKind::Interface)));
        let (said, cost) = (Said::Yes, TaskCost::default());
        Answer { said, reads, cost }
    }
    fn trusts(&self, _: DataId, _: &DataSig) {}
    fn given(&self, _: Showing<'_>, _: DefId) {}
    fn binds(&self, _: Showing<'_>, _: &str, _: Option<usize>, _: ItemRef) -> bool {
        true
    }
}

fn reading(reads: Reads) -> Globals {
    let grant = TrustedAdmission::granted_by_the_user();
    Globals::on(StackBudget::UNLIMITED).before(grant, SaysYes(reads, OnceLock::new()))
}

fn globals() -> Globals {
    reading(Reads::default())
}

fn ty(g: &Globals, l: u32) -> TmId {
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
}

/// `thm : Type 1 = Type 0`, prepared honestly by `g`.
fn thm(g: &mut Globals) -> crate::globals::PreparedDef {
    let (t, b) = (ty(g, 1), ty(g, 0));
    g.prepare_definition("thm", &[], t, b)
}

fn unit_record() -> crate::record::RecordSig {
    crate::record::RecordSig {
        name: "Top".into(),
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        fields: vec![],
    }
}

/// `data Unit : Type 0 = tt`
fn unit_data() -> DataSig {
    let (name, indices) = ("Unit".into(), vec![]);
    let tt = ConSig {
        name: "tt".into(),
        fields: vec![],
        sort: 0,
        target_indices: vec![],
        dims: vec![],
        boundary: vec![],
    };
    DataSig {
        level_names: vec![],
        level: Level::constant(0),
        params: vec![],
        sorts: vec![SortSig { name, indices }],
        cons: vec![tt],
    }
}

type Maker = fn(&mut Globals) -> PreparedItem;

/// The seven kinds of prepared item, each made by `g`.
const ITEMS: [(&str, Maker); 7] = [
    ("a definition", |g| PreparedItem::Def(thm(g))),
    ("a definition with no body", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_assumed_definition("hyp", &[], t))
    }),
    ("a sealed constant", |g| {
        let (a, u, top) = (ty(g, 1), ty(g, 0), g.terms().add(Tm::CofTop));
        let t = g.terms().add(Tm::SubTy(a, top, u));
        PreparedItem::Def(g.prepare_sealed_definition("seal", &[], t))
    }),
    ("a proposition symbol", |g| {
        let top = g.terms().add(Tm::CofTop);
        PreparedItem::Def(g.prepare_symbol("sym", top))
    }),
    ("a definition whose body is withheld", |g| {
        let t = ty(g, 1);
        PreparedItem::Def(g.prepare_withheld_definition("later", &[], t, &[]))
    }),
    ("a data declaration", |g| {
        PreparedItem::Data(g.prepare_data(unit_data()))
    }),
    ("a record", |g| {
        PreparedItem::Record(g.prepare_record(&unit_record()))
    }),
];

/// A session's identity is the address of a heap byte, distinct among LIVE sessions only. A prepared
/// item and a load are owned values that can outlive their session. Each holds a share of that byte
/// for as long as it lives, so the allocator cannot hand the address to a later session meanwhile.
/// The shares are counted here. (A test that only opens later sessions and looks at their addresses
/// passes with no share held, whenever the allocator happens not to give the address out again.)
#[test]
fn what_is_made_for_a_session_holds_a_share_of_its_token_for_life() {
    for (kind, make) in ITEMS {
        let mut a = globals();
        let watch = a.token.clone();
        assert_eq!(watch.shares(), 2, "the session's and this test's");
        let item = make(&mut a);
        assert_eq!(watch.shares(), 3, "{kind} takes a share");
        let _ = (item.item(), item.names(), item.mentions());
        drop(a);
        assert_eq!(watch.shares(), 2, "{kind} keeps its share past its session");
        drop(item);
        assert_eq!(watch.shares(), 1, "{kind} gives it back when it goes");
    }
    // a `Judged` and each clone of it
    let a = globals();
    let watch = a.token.clone();
    let asked = crate::globals::Statement::Holds {
        ty: ty(&a, 1),
        tm: ty(&a, 0),
    };
    let judged = a.judge(&[], asked).expect("accepted").expect("a yes");
    assert_eq!(watch.shares(), 3, "a Judged takes a share");
    let second = judged.clone();
    drop((a, judged));
    assert_eq!(watch.shares(), 2, "a clone keeps one past its session");
    drop(second);
    assert_eq!(watch.shares(), 1, "and gives it back when it goes");
    // a term that a refusal shows
    let a = globals();
    let watch = a.token.clone();
    let shown = a.shown(ty(&a, 0), Vec::new(), Vec::new());
    assert_eq!(watch.shares(), 3, "a term shown takes a share");
    drop(a);
    assert_eq!(watch.shares(), 2, "and keeps it past its session");
    drop(shown);
