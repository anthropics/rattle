


















                    .admit_trusted(crate::trust::TrustedAdmission::granted_by_the_user(), item)
                    .expect("on trust"),
                    fresh().check(item).verdict.expect("thm : Type 1 = Type 0");
                "whose item was checked" => {
                "whose item was dropped" => drop(item),
                _ => fresh()
                }
            "a load {state} gives it back when it goes"
            "a load {state} holds a share, and the item's has been given back"
            "a load {state} keeps its share past its session"
            1,
            2,
            3,
            a.begin_checking(&[])
            assert_eq!(watch.shares(), 4, "the item's and the load's");
            false => drop(g.prepare_definition("A", &[], type0, body)),
            let _held = g.own.tables.naming(1, false);
            let fresh = || load.worker(crate::StackBudget::UNLIMITED);
            let item = PreparedItem::Def(thm(&mut a));
            let load = a.begin_checking(&[&item]);
            load
            match state {
            resume_unwind(Box::new(()))
            true => drop(g.add_definition("A", &[], type0, body)),
            watch.shares(),
            watch.shares(),
            watch.shares(),
            }
        "begun with nothing",
        "whose item was admitted on trust",
        "whose item was checked",
        "whose item was dropped",
        "{escaped}"
        &self.1
        (g.add_definition("open", &[], ty, tm)).expect("not poisoned yet");
        );
        );
        );
        *reads.lock().expect("no holder panics") = read.collect();
        // (a debug build asks this itself once the item is in, and panics at a no)
        // a node whose run is cut away under it and filled again, so that it names a later node
        Answer { said, reads, cost }
        assert!(catch_unwind(AssertUnwindSafe(unwinds)).is_err());
        assert!(g.def(a).expect("admitted").block.start > later.index());
        assert!(why.contains("half changed"), "{why}");
        assert!(words.contains("which is not an OLDER term"), "{words}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(a.0 as usize, next + 1, "one_shot = {one_shot}");
        assert_eq!(g.defs().len() - next, usize::from(one_shot));
        assert_eq!(held(within, type1), Ok(()), "{within:?}");
        assert_eq!(ts.args(&[older, later]), run);
        assert_eq!(watch.shares(), 1, "{kind} gives it back when it goes");
        assert_eq!(watch.shares(), 2, "the session's and this test's");
        assert_eq!(watch.shares(), 2, "{kind} keeps its share past its session");
        assert_eq!(watch.shares(), 3, "{kind} takes a share");
        boundary: vec![],
        cons: vec![tt],
        dims: vec![],
        drop(a);
        drop(a);
        drop(catch_unwind(AssertUnwindSafe(add)));
        drop(item);
        drop(load);
        escaped.contains("\"U\"") && escaped.contains("neither built in nor mentioned"),
        fields: vec![],
        fields: vec![],
        format!("{g:?}\n{item:?}\n{load:?}\n{task}")
        g.abandon_prepared();
        g.begin_group();
        g.trace_within_mentions(ItemRef::Def(own))
        let (a, u, top) = (ty(g, 1), ty(g, 0), g.terms().add(Tm::CofTop));
        let (body, later) = (ts.add(Tm::Sys(run)), ts.add(Tm::I1));
        let (said, cost) = (Said::Yes, TaskCost::default());
        let (ty, tm) = (ty(&g, 1), ty(&g, 0));
        let (type0, next) = (ty(&g, 0), g.defs().len());
        let (type1, type0) = (ty(&g, 1), ty(&g, 0));
        let _ = (item.item(), item.names(), item.mentions());
        let _ = load.board();
        let a = g.add_definition("A", &[], type1, type0).expect("yes");
        let add = || g.add_definition(&format!("X{}", own.0), &[], ty, of_m);
        let item = make(&mut a);
        let item = PreparedItem::Def(thm(&mut g));
        let load = g.begin_checking(&[&item]);
        let load = if state == "begun with nothing" {
        let mut a = globals();
        let mut a = globals();
        let mut g = globals();
        let mut g = globals();
        let older = ts.add(Tm::I0);
        let own = DefId(g.defs().len() as u32);
        let read = read.iter().map(|it| it.unwrap_or(ItemRef::Def(own)));
        let read = self.0.lock().expect("no holder panics");
        let reads = Vec::from_iter(read.iter().map(|&it| (it, ReadKind::Interface)));
        let refused = catch_unwind(AssertUnwindSafe(|| match one_shot {
        let refused = refused.expect_err("a node that names a later term was taken");
        let run = AssertUnwindSafe(|| door(&mut g, ty, tm));
        let run = ts.args(&[older, older]);
        let sort = ts.add(Tm::DataTy(SortRef { data: n, sort: 0 }, none));
        let t = g.terms().add(Tm::SubTy(a, top, u));
        let t = ty(g, 1);
        let t = ty(g, 1);
        let task = g.in_task(|_, st| format!("{:?}", st.task)).expect("a task");
        let top = g.terms().add(Tm::CofTop);
        let ts = g.terms();
        let ts = g.terms();
        let unwinds = || {
        let watch = a.token.clone();
        let watch = a.token.clone();
        let why = catch_unwind(run).expect_err("refused");
        let why = why.downcast_ref::<String>().expect("words");
        let words = refused.downcast_ref::<String>().expect("a message");
        level: Level::constant(0),
        level: Level::constant(0),
        level_names: vec![],
        level_names: vec![],
        name: "Top".into(),
        name: "tt".into(),
        params: vec![],
        params: vec![],
        PreparedItem::Data(g.prepare_data(unit_data()))
        PreparedItem::Def(g.prepare_assumed_definition("hyp", &[], t))
        PreparedItem::Def(g.prepare_sealed_definition("seal", &[], t))
        PreparedItem::Def(g.prepare_symbol("sym", top))
        PreparedItem::Def(g.prepare_withheld_definition("later", &[], t, &[]))
        PreparedItem::Record(g.prepare_record(&unit_record()))
        sort: 0,
        sorts: vec![SortSig { name, indices }],
        target_indices: vec![],
        tm: ty(&a, 0),
        true
        ts.add(Tm::App(sort, ts.add(Tm::RecordTy(r, none))))
        ts.cut_argument_runs_from(run);
        ty: ty(&a, 1),
        Vec::new()
        Vec::new()
        Vec::new()
        |g, _, _| _ = g.end_group(true),
        |g, ty, _| _ = g.add_assumed_definition("new", &[], ty),
        |g, ty, tm| _ = g.add_definition("new", &[], ty, tm),
        |g, ty, tm| _ = g.hand().add_definition("new", &[], ty, tm),
        |g, ty, tm| _ = g.judge(&[], Statement::Holds { ty, tm }),
        } else {
        }));
        };
        };
    ("a data declaration", |g| {
    ("a definition whose body is withheld", |g| {
    ("a definition with no body", |g| {
    ("a definition", |g| PreparedItem::Def(thm(g))),
    ("a proposition symbol", |g| {
    ("a record", |g| {
    ("a sealed constant", |g| {
    );
    // (`None`: the item itself)
    // a `Judged` and each clone of it
    // a term that a refusal shows
    // the same rule for data declarations and records
    ] {
    ];
    assert!(
    assert!(held(&[None], type1).is_err(), "it does not mention itself");
    assert!(held(&both[..1], type1).is_err() && held(&both[1..], type1).is_err());
    assert!(texts[0].contains("SessionId(..)"), "{}", texts[0]);
    assert!(unknown.contains("names no published item"), "{unknown}");
    assert_eq!(held(&both, of_both), Ok(()));
    assert_eq!(texts[0], texts[1]);
    assert_eq!(watch.shares(), 1, "and gives it back when it goes");
    assert_eq!(watch.shares(), 1, "and gives it back when it goes");
    assert_eq!(watch.shares(), 2, "a clone keeps one past its session");
    assert_eq!(watch.shares(), 2, "and keeps it past its session");
    assert_eq!(watch.shares(), 3, "a Judged takes a share");
    assert_eq!(watch.shares(), 3, "a term shown takes a share");
    crate::record::RecordSig {
    DataSig {
    drop((a, judged));
    drop(a);
    drop(second);
    drop(shown);
    fn ask(&self, _: Showing<'_>, _: Limits, _: Asked<'_>) -> Answer {
    fn bindings(&self, _: usize) -> Vec<(ItemRef, Vec<u8>)> {
    fn binds(&self, _: Showing<'_>, _: &str, _: Option<usize>, _: ItemRef) -> bool {
    fn copy(&self) -> &OnceLock<Box<dyn std::any::Any + Send + Sync>> {
    fn gift(&self, _: Showing<'_>, _: DefId, _: TmId) -> Vec<u8> {
    fn given(&self, _: Showing<'_>, _: DefId) {}
    fn part(&self, _: Showing<'_>, _: (ItemRef, bool)) -> Vec<u8> {
    fn trusts(&self, _: DataId, _: &DataSig) {}
    for (kind, make) in ITEMS {
    for door in doors {
    for one_shot in [false, true] {
    for state in [
    for within in [&[][..], &[m, t], &[t], &[fiber]] {
    g.prepare_definition("thm", &[], t, b)
    g.terms().add(Tm::Type(g.terms().level(Level::constant(l))))
    Globals::on(StackBudget::UNLIMITED).before(grant, SaysYes(reads, OnceLock::new()))
    let (m, fiber) = (m.expect("yes"), g.lookup("Prim.Fiber").expect("built in"));
    let (name, indices) = ("Unit".into(), vec![]);
    let (t, b) = (ty(g, 1), ty(g, 0));
    let (type1, type0) = (ty(&g, 1), ty(&g, 0));
    let [t, m, u, fiber, unknown] = [t, m, u, fiber, DefId(1000)].map(|d| Some(ItemRef::Def(d)));
    let [t, u] = ["T", "U"].map(|x| g.add_definition(x, &[], type1, type0).expect("yes"));
    let a = globals();
    let a = globals();
    let asked = crate::globals::Statement::Holds {
    let both = [Some(ItemRef::Data(n)), Some(ItemRef::Record(r))];
    let doors: [Door; 5] = [
    let escaped = held(&[m, u, t], type1).unwrap_err();
    let grant = TrustedAdmission::granted_by_the_user();
    let judged = a.judge(&[], asked).expect("accepted").expect("a yes");
    let m = g.add_definition("M", &[], type1, named(&g, t));
    let mut g = reading(reads.clone());
    let mut held = |read: &[Option<ItemRef>], ty| {
    let n = g.add_data(&unit_data()).expect("yes");
    let named = |g: &Globals, d| g.terms().add(Tm::Def(d, none));
    let none = g.terms().level_args(&[]);
    let of_both = {
    let of_m = named(&g, m);
    let r = g.add_record(&unit_record()).expect("yes");
    let reads = Reads::default();
    let second = judged.clone();
    let shown = a.shown(ty(&a, 0), Vec::new(), Vec::new());
    let texts = [globals(), globals()].map(|mut g| {
    let tt = ConSig {
    let unknown = held(&[m, unknown], type1).unwrap_err();
    let watch = a.token.clone();
    let watch = a.token.clone();
    reading(Reads::default())
    type Door = fn(&mut Globals, TmId, TmId);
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
    }),
    }),
    }),
    }),
    }),
    }),
    });
    };
    };
    };
    };
#[derive(Debug, Default)]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the doors keep to themselves, with a stand-in behind them that says yes to everything.
/// `data Unit : Type 0 = tt`
/// `Debug` prints of the session, an item, a load and a task's state is the same text.
/// `thm : Type 1 = Type 0`, prepared honestly by `g`.
/// `X` mentions `M`, and `M` mentions `T`. [`Globals::trace_within_mentions`] lets `X` read what is built in and what it mentions, directly
/// A session's address is not to be had from `Debug`: of two fresh sessions alive at once, what
/// A session's identity is the address of a heap byte, distinct among LIVE sessions only. A prepared
/// After a panic under the lock on names no door admits and nothing is judged, on any hand. What is open can still be dropped.
/// candidate's id; `prepare_definition` has kept its own, which `abandon_prepared` spends. Then the doors go on.
/// for as long as it lives, so the allocator cannot hand the address to a later session meanwhile.
/// It says that it has read what the list holds.
/// item and a load are owned values that can outlive their session. Each holds a share of that byte
/// or through what it mentions, whether or not it also read the items on the way. It refuses a read of anything else.
/// passes with no share held, whenever the allocator happens not to give the address out again.)
/// The seven kinds of prepared item, each made by `g`.
/// The shares are counted here. (A test that only opens later sessions and looks at their addresses
/// What a door's walk refuses, it refuses after the block is closed, and the block stays closed as dead nodes. The one-shot door has spent its
];
const ITEMS: [(&str, Maker); 7] = [
fn a_poisoned_session_admits_nothing() {
fn a_read_is_looked_for_through_everything_that_the_item_mentions() {
fn an_item_refused_by_its_doors_walk_leaves_its_block_closed() {
fn debug_text_does_not_tell_two_sessions_apart() {
fn globals() -> Globals {
fn reading(reads: Reads) -> Globals {
fn thm(g: &mut Globals) -> crate::globals::PreparedDef {
fn ty(g: &Globals, l: u32) -> TmId {
fn unit_data() -> DataSig {
fn unit_record() -> crate::record::RecordSig {
fn what_is_made_for_a_session_holds_a_share_of_its_token_for_life() {
impl Behind for SaysYes {
impl Copies for SaysYes {
struct SaysYes(Reads, OnceLock<Box<dyn std::any::Any + Send + Sync>>);
type Maker = fn(&mut Globals) -> PreparedItem;
type Reads = Arc<Mutex<Vec<ItemRef>>>;
use crate::behind::{Answer, Copies};
use crate::data::{ConSig, SortSig};
use crate::level::Level;
use crate::syntax::Tm;
use crate::trace::ReadKind;
use std::sync::{Mutex, OnceLock};
use super::*;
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
