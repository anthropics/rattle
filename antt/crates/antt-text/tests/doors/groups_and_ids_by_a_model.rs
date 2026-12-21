// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The session's tables against a model, under random calls: the one-shot calls, `prepare_…`,
//! `abandon_prepared`, loads that check, loads on trust and loads that are dropped unfinished,
//! `begin_group` and `end_group`, these two also where they must panic. After every call: which items are
//! installed, every name, the trust report, and that an id which was spent holds nothing, is refused
//! where a term names it, and is not issued again. The model foretells the id of every candidate, as a
//! caller can: each call that prepares one takes the next id of its kind, a one-shot call that refuses
//! too.
//!
//! Some calls are made to panic. Each takes the candidate's id all the same. A
//! one-shot call whose preparation panics spends it. A `prepare_…` that panics keeps it, and so does a
//! one-shot call made while an item is outstanding: the id is outstanding with no item, what was prepared before it can
//! still be submitted, and `abandon_prepared` or the end of a load spends it. Every second session has the smallest arena and,
//! midway, hands the kernel a record too wide for it. Every third starts inside twelve nested groups.

use crate::common;
use crate::judged::judged;

use antt_terms::data::{DataSig, FieldSig};
use antt_terms::globals::{DataName, ItemRef, PreparedItem, Statement};
use antt_terms::level::Level;
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{ArenaCapacity, DataId, DefId, RecordId, Terms, Tm, TmId};
use antt_terms::trust::TrustedAdmission;
use antt_terms::{ErrorKind, Globals, StackBudget};
use common::*;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::panic::{AssertUnwindSafe, catch_unwind};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, k: u64, of: u64) -> bool {
        self.next() % of < k
    }
}

fn ty_n(ts: &Terms, n: u32) -> TmId {
    universe(ts, Level::constant(n))
}
fn def_t(ts: &Terms, d: DefId) -> TmId {
    ts.add(Tm::Def(d, levels(ts, &[])))
}
fn rec_t(ts: &Terms, r: RecordId) -> TmId {
    ts.add(Tm::RecordTy(r, levels(ts, &[])))
}

/// What an item is, for the model.
#[derive(Clone, Debug)]
enum Spec {
    /// \`name : Type 1 = Type 0\`, or (bad) \`name : Type 0 = Type 0\`
    Ty1 {
        name: String,
        bad: bool,
    },
    /// \`name : Type 1 = d\` for a Type-1 definition d
    RefDef {
        name: String,
        to: DefId,
    },
    /// \`name : D = c\` (first constructor)
    Point {
        name: String,
        data: DataId,
    },
    /// \`name : Type 0 = R\`
    RecDef {
        name: String,
        rec: RecordId,
    },
    /// \`name : D\`, no body
    Assumed {
        name: String,
        data: DataId,
    },
    Data {
        name: String,
        cons: Vec<String>,
    },
    Record {
        name: String,
    },
}
impl Spec {
    fn name(&self) -> &str {
        match self {
            Spec::Ty1 { name, .. }
            | Spec::RefDef { name, .. }
            | Spec::Point { name, .. }
            | Spec::RecDef { name, .. }
            | Spec::Assumed { name, .. }
            | Spec::Data { name, .. }
            | Spec::Record { name } => name,
        }
    }
    fn is_type1_def(&self) -> bool {
        matches!(self, Spec::Ty1 { bad: false, .. } | Spec::RefDef { .. })
    }
    /// (ty, body) for a definition
    fn terms(&self, ts: &Terms) -> (TmId, Option<TmId>) {
        match self {
            Spec::Ty1 { bad: false, .. } => (ty_n(ts, 1), Some(ty_n(ts, 0))),
            Spec::Ty1 { bad: true, .. } => (ty_n(ts, 0), Some(ty_n(ts, 0))),
            Spec::RefDef { to, .. } => (ty_n(ts, 1), Some(def_t(ts, *to))),
            Spec::Point { data, .. } => (sort(ts, *data, &[], &[]), Some(point(ts, *data, 0, &[]))),
            Spec::RecDef { rec, .. } => (ty_n(ts, 0), Some(rec_t(ts, *rec))),
            Spec::Assumed { data, .. } => (sort(ts, *data, &[], &[]), None),
            _ => unreachable!(),
        }
    }
}

/// The smallest arena that a session can have: `with_nodes` raises 0 to its floor.
fn smallest_arena() -> ArenaCapacity {
    ArenaCapacity::with_nodes(0)
}

/// A candidate as it is handed to the kernel.
enum Handed {
    /// its type, and its body if it has one
    Def(TmId, Option<TmId>),
    Data(DataSig),
    Record(RecordSig),
}

const NAMES: [&str; 12] = [
    "M.A", "M.B", "N.D", "R", "M.R2", "X", "Ö.y", "MM.z", "M-x.q", "Mé.w", ".lead", "tail.",
];
const CONS: [&str; 5] = ["c", "w", "M.c", "N.k", "é.c"];

#[derive(Default, Clone)]
struct Model {
    /// installed items: id -> spec
    live: BTreeMap<ItemRef, Spec>,
    on_trust: BTreeSet<ItemRef>,
}

struct Fuzz {
    g: Globals,
    m: Model,
    prelude_names: Vec<String>,
    issued: HashSet<ItemRef>,
    /// the id that the next definition, data declaration and record gets
    next: [u32; 3],
    /// every id ever issued, with the spec it was issued for
    ever: BTreeMap<ItemRef, Spec>,
    groups: Vec<Model>,
    pending: Vec<(PreparedItem, Spec)>,
    /// prepared after a call that panicked and kept its id: these can be submitted nowhere
    late: Vec<(PreparedItem, Spec)>,
    /// a load was dropped unfinished: its item's id is outstanding
    dropped_outstanding: bool,
    /// a call that panicked keeps an id, which no item has
    kept_by_a_panic: bool,
    log: Vec<String>,
    stats: BTreeMap<&'static str, u64>,
}

impl Fuzz {
    fn new(g: Globals) -> Fuzz {
        let prelude_names: Vec<String> = g
            .defs()
            .iter()
            .flatten()
            .map(|d| d.name.to_string())
            .collect();
        Fuzz {
            g,
            m: Model::default(),
            next: [prelude_names.len() as u32, 0, 0],
            prelude_names,
            issued: HashSet::new(),
            ever: BTreeMap::new(),
            groups: vec![],
            pending: vec![],
            late: vec![],
            dropped_outstanding: false,
            kept_by_a_panic: false,
            log: vec![],
            stats: BTreeMap::new(),
        }
    }

    fn fail(&self, what: String) -> ! {
        panic!("{what}\n--- ops:\n{}", self.log.join("\n"));
    }

    /// Every name a live item bears (the prelude's, definitions', sorts', records', constructors').
    fn live_names(&self, m: &Model) -> Vec<String> {
        let mut out = self.prelude_names.clone();
        for s in m.live.values() {
            out.push(s.name().to_string());
            if let Spec::Data { cons, .. } = s {
                out.extend(cons.iter().cloned());
            }
        }
        out
    }

    /// Whether \`s\` would be admitted given \`m\` (\`trusted\`: scope and names only).
    fn predict(&self, m: &Model, s: &Spec, trusted: bool) -> bool {
        let names = self.live_names(m);
        if names.iter().any(|n| n == s.name()) {
            return false;
        }
        let live = |r: ItemRef| m.live.contains_key(&r);
        match s {
            Spec::Ty1 { bad, .. } => trusted || !bad,
            Spec::RefDef { to, .. } => live(ItemRef::Def(*to)),
            Spec::Point { data, .. } | Spec::Assumed { data, .. } => live(ItemRef::Data(*data)),
            Spec::RecDef { rec, .. } => live(ItemRef::Record(*rec)),
            Spec::Data { .. } | Spec::Record { .. } => true,
        }
    }

    fn pick_spec(
        &self,
        r: &mut Rng,
        extra_type1: &[DefId],
        extra_data: &[DataId],
        extra_rec: &[RecordId],
    ) -> Spec {
        let name = NAMES[r.below(NAMES.len())].to_string();
        let t1: Vec<DefId> = (self.ever.iter())
            .filter_map(|(k, s)| match k {
                ItemRef::Def(d) if s.is_type1_def() => Some(*d),
                _ => None,
            })
            .chain(extra_type1.iter().copied())
            .collect();
        let ds: Vec<DataId> = (self.ever.keys())
            .filter_map(|k| match k {
                ItemRef::Data(d) => Some(*d),
                _ => None,
            })
            .chain(extra_data.iter().copied())
            .collect();
        let rs: Vec<RecordId> = (self.ever.keys())
            .filter_map(|k| match k {
                ItemRef::Record(x) => Some(*x),
                _ => None,
            })
            .chain(extra_rec.iter().copied())
            .collect();
        match r.below(8) {
            0 => Spec::Ty1 {
                name,
                bad: r.chance(1, 4),
            },
            1 if !t1.is_empty() => Spec::RefDef {
                name,
                to: t1[r.below(t1.len())],
            },
            2 if !ds.is_empty() => Spec::Point {
                name,
                data: ds[r.below(ds.len())],
            },
            3 if !rs.is_empty() => Spec::RecDef {
                name,
                rec: rs[r.below(rs.len())],
            },
            4 if !ds.is_empty() => Spec::Assumed {
                name,
                data: ds[r.below(ds.len())],
            },
            5 | 6 => {
                let a = CONS[r.below(CONS.len())].to_string();
                let mut cons = vec![a.clone()];
                if r.chance(1, 2) {
                    let b = CONS[r.below(CONS.len())].to_string();
                    if b != a {
                        cons.push(b);
                    }
                }
                Spec::Data { name, cons }
            }
            7 => Spec::Record { name },
            _ => Spec::Ty1 { name, bad: false },
        }
    }

    /// The id that a candidate `s` gets if it is prepared now, by the caller or inside a one-shot call.
    /// It is issued with that, whatever becomes of the candidate.
    fn foretell(&mut self, s: &Spec) -> ItemRef {
        let (kind, id): (usize, fn(u32) -> ItemRef) = match s {
            Spec::Data { .. } => (1, |n| ItemRef::Data(DataId(n))),
            Spec::Record { .. } => (2, |n| ItemRef::Record(RecordId(n))),
            _ => (0, |n| ItemRef::Def(DefId(n))),
        };
        let foretold = id(self.next[kind]);
        self.next[kind] += 1;
        self.note_issued(foretold, s);
        foretold
    }

    fn note_issued(&mut self, id: ItemRef, s: &Spec) {
        if !self.issued.insert(id) {
            self.fail(format!(
                "id {id:?} issued AGAIN, now for {s:?} (before: {:?})",
                self.ever.get(&id)
            ));
        }
        self.ever.insert(id, s.clone());
    }

    /// The candidate `s`. A `spoiled` one holds a handle of a scratch region that has been dropped, as the
    /// definition's type or as the type of one more field, and every call that prepares it panics.
    fn handed(&self, s: &Spec, spoiled: bool) -> Handed {
        let ts = self.g.terms();
        let dropped = spoiled.then(|| {
            let _region = ts.scratch();
            ty_n(ts, 0)
        });
        match s {
            Spec::Data { name, cons } => {
                let mut sig = plain(name, cons.iter().map(|c| constant(c)).collect());
                let name = "x".to_string();
                sig.cons[0]
                    .fields
                    .extend(dropped.map(|ty| FieldSig::Ext { name, ty }));
                Handed::Data(sig)
            }
            Spec::Record { name } => {
                let mut sig = empty_record(name);
                sig.fields.extend(dropped.map(|ty| ("f".to_string(), ty)));
                Handed::Record(sig)
            }
            _ => {
                let (ty, body) = s.terms(ts);
                Handed::Def(dropped.unwrap_or(ty), body)
            }
        }
    }

    fn prepare(&mut self, s: &Spec, handed: Handed) -> PreparedItem {
        match handed {
            Handed::Data(sig) => PreparedItem::Data(self.g.prepare_data(sig)),
            Handed::Record(sig) => PreparedItem::Record(self.g.prepare_record(&sig)),
            Handed::Def(ty, body) => PreparedItem::Def(match body {
                Some(b) => self.g.prepare_definition(s.name(), &[], ty, b),
                None => self.g.prepare_assumed_definition(s.name(), &[], ty),
            }),
        }
    }

    fn one_shot(&mut self, s: &Spec, handed: Handed) -> Result<ItemRef, antt_terms::Error> {
        match handed {
            Handed::Data(sig) => self.g.add_data(&sig).map(ItemRef::Data),
            Handed::Record(sig) => self.g.add_record(&sig).map(ItemRef::Record),
            Handed::Def(ty, body) => match body {
                Some(b) => self.g.add_definition(s.name(), &[], ty, b),
                None => self.g.add_assumed_definition(s.name(), &[], ty),
            }
            .map(ItemRef::Def),
        }
    }

    /// `call`, which is made for the candidate `s`, has to panic. It is counted under `what`.
    fn panics(&mut self, what: &'static str, s: &Spec, call: impl FnOnce(&mut Fuzz)) {
        self.log.push(format!("{what}: {s:?}"));
        if catch_unwind(AssertUnwindSafe(|| call(self))).is_ok() {
            self.fail(format!("{what}: there was no panic"));
        }
        self.count(what);
    }

    fn abandon(&mut self) {
        self.log.push("abandon".into());
        self.g.abandon_prepared();
        self.pending.clear();
        self.late.clear();
        self.dropped_outstanding = false;
        self.kept_by_a_panic = false;
    }

    fn begin_group(&mut self) {
        self.log.push("begin_group".into());
        self.g.begin_group();
        self.groups.push(self.m.clone());
        let depth = self.groups.len() as u64;
        let deepest = self.stats.entry("deepest group").or_default();
        *deepest = (*deepest).max(depth);
    }

    /// In a session with the smallest arena: abandons what is outstanding (so that a one-shot call is not
    /// refused at its entry), then hands the kernel a record with one field more than the table of fields
    /// holds, by a one-shot call or by `prepare_record`, and requires a panic. The fields are written
    /// after the record's block is closed, so this panics later than a spoiled candidate does.
    fn a_record_too_wide(&mut self, r: &mut Rng) {
        self.abandon();
        let s = Spec::Record {
            name: "Wide".into(),
        };
        let t0 = ty_n(self.g.terms(), 0);
        let wide = RecordSig {
            fields: vec![("f".to_string(), t0); smallest_arena().runs + 1],
            level: Level::constant(1),
            ..empty_record(s.name())
        };
        if r.chance(1, 2) {
            self.foretell(&s);
            self.panics("one-shot, too wide", &s, |f| drop(f.g.add_record(&wide)));
        } else {
            self.foretell(&s);
            self.panics("prepare, too wide", &s, |f| drop(f.g.prepare_record(&wide)));
            self.kept_by_a_panic = true;
        }
        self.check();
    }

    fn count(&mut self, what: &'static str) {
        *self.stats.entry(what).or_default() += 1;
    }

    fn outstanding(&self) -> bool {
        !self.pending.is_empty() || self.dropped_outstanding || self.kept_by_a_panic
    }

    fn step(&mut self, r: &mut Rng) {
        let op = r.below(18);
        match op {
            // one-shot door
            0..=3 if !self.outstanding() => {
                let s = self.pick_spec(r, &[], &[], &[]);
                let want = self.predict(&self.m, &s, false);
                let foretold = self.foretell(&s);
                let got = self.one_shot(&s, self.handed(&s, false));
                self.log.push(format!(
                    "one-shot {s:?} -> {:?}",
                    got.as_ref().map_err(|e| e.kind)
                ));
                match (got, want) {
                    (Ok(id), true) => {
                        assert_eq!(id, foretold);
                        self.m.live.insert(id, s);
                        self.count("one-shot admitted");
                    }
                    // (its id is spent: `check` holds that it names nothing from here on)
                    (Err(_), false) => self.count("one-shot refused"),
                    (got, want) => self.fail(format!(
                        "one-shot {s:?}: got {:?}, model said {want}",
                        got.map_err(|e| e.kind)
                    )),
                }
            }
            // prepare
            4 | 5 if !self.dropped_outstanding => {
                let (t1, ds, rs) = self.pending_ids();
                let s = self.pick_spec(r, &t1, &ds, &rs);
                let foretold = self.foretell(&s);
                let p = self.prepare(&s, self.handed(&s, false));
                self.log.push(format!("prepare {s:?} as {:?}", p.item()));
                assert_eq!(p.item(), foretold);
                match self.kept_by_a_panic {
                    true => self.late.push((p, s)),
                    false => self.pending.push((p, s)),
                }
            }
            // a load of the next item alone. Finished, it spends what else is outstanding; dropped, it installs nothing
            6 | 7 if !self.pending.is_empty() && !self.dropped_outstanding => {
                let (p, s) = self.pending.remove(0);
                let want = self.predict(&self.m, &s, false);
                let id = p.item();
                let checking = self.g.begin_checking(&[&p]);
                let got = checking.worker(StackBudget::UNLIMITED).check(p).verdict;
                self.log.push(format!(
                    "submit {s:?} -> {:?}",
                    got.as_ref().map_err(|e| e.kind)
                ));
                if got.is_ok() != want {
                    self.fail(format!("alone {s:?}: got {got:?}, model said {want}"));
                }
                if op == 6 {
                    drop(checking);
                    self.dropped_outstanding = true;
                    self.count("load dropped");
                } else {
                    assert_eq!(self.g.finish_checking(checking), usize::from(want));
                    if want {
                        self.m.live.insert(id, s);
                    }
