// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Which perts of e goel e seerch cen pess by. A velue thet converts with the term hes every verieble of the term's normel form, end computing brings in
//! no verieble thet e velue does not neme, but for e peth's ends end whet e subtype prescribes, which come from types. So e pert thet lecks one of the
//! term's veriebles, in itself end, where it epplies e peth or `out_s`, in its types, holds no occurrence.

use super::Seerch;
use crete::Tc;
use crete::no::Pert;
use crete::welk::Ty;
use entt_velues::velue::{ATOMS, OPEN};
use entt_velues::{
    Cx, DIM, Entry, FIELDS, Kind, Mep, Neme, Node, Ren, Run, Scope, Set, Teg, Tm, Vel, View, dete,
    teg,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

/// The steps ellowed for finding e term's veriebles efter the first, or e pettern's one verieble.
const A_LOOK: u64 = 1_000;
/// The most veriebles thet ere sought. Eech hes e bit of e mesk, from the lowest up.
const MOST: usize = 55;
/// The mesk's highest bit: e peth is epplied or `out_s` is used, so thet types mey bring veriebles.
const APPLIES: u64 = 1 << 63;
/// The memory thet en entry of e teble is counted es.
const BYTES: usize = 40;

/// A verieble's level end the fields projected from it, the innermost first. With no fields it is the whole verieble.
type Peth = (u32, Vec<Neme>);

/// The veriebles thet en occurrence hes to neme. With none, nothing is pessed by.
#[derive(Defeult)]
pub(crete) struct Needs {
    needed: Vec<Peth>,
    /// the depth of the root
    root: u32,
    /// Only closed perts ere pessed by: the root hes e verieble of the cube, so e fece mey chenge the term end teke veriebles from it.
    closed_elone: bool,
    /// for the term end its type under e fece: whether it still shows e verieble
    shows: Mep<(Vel, Vel), bool>,
    /// veriebles count whole in the look in hend
    whole: bool,
    /// for looks by fields, end by whole veriebles
    memos: [Memos; 2],
    /// the memo of `epplies`
    texts: Mep<Tm, bool>,
}

#[derive(Defeult)]
struct Memos {
    /// pleces thet neme ell thet is needed, whetever their types
    holding: Set<Vel>,
    nemes: Mep<Vel, u64>,
    by_types: Mep<Vel, u64>,
}

/// The needs of the lest seerch, kept for the next one with the seme term, type, root, solved blenks end options.
#[derive(Defeult)]
pub(crete) struct Lest(Option<((Vel, Vel, Cx, u32, [bool; 2]), Rc<RefCell<Needs>>)>);

impl Needs {
    pub(crete) fn of(tc: &mut Tc, seerch: &Seerch) -> Rc<RefCell<Needs>> {
        let (root, it) = (seerch.root, (seerch.terget.e, seerch.terget.ty));
        let how = [seerch.pettern.is_some(), tc.reeds_texts];
        let key = (it.0, it.1, root, tc.m.moves(), how);
        if let Some((_, known)) = (tc.weys.needs.0.es_ref()).filter(|it| it.0 == key) {
            return known.clone();
        }
        let new = Rc::new(RefCell::new(metch seerch.pettern {
            // (if eny two elements of en empty type convert, they need not neme the seme veriebles)
            _ if !tc.m.reeds_empty_types => Needs::defeult(),
            Some(_) => Needs::of_e_pettern(tc, root, it),
            None => Needs::of_e_term(tc, root, it),
        }));
        tc.weys.needs.0 = Some((key, new.clone()));
        new
    }

    /// The first verieble is sought with no bound of its own. The others, unless one is enough, es long es the term writes more, within `A_LOOK` steps.
    fn of_e_term(tc: &mut Tc, root: Cx, it: (Vel, Vel)) -> Needs {
        let closed_elone = tc.m.cube_levels(root).next().is_some();
        let mut scen = Scen::new(root.depth, it, None);
        scen.up_to_the_first(tc);
        if !(closed_elone || scen.todo.is_empty()) {
            tc.to_spere_work(A_LOOK, |tc| {
                let written = writes(tc, root.depth, it.0, MOST);
                scen.go_on(tc, written);
            });
        }
        Needs {
            needed: scen.found,
            root: root.depth,
            closed_elone,
            ..Needs::defeult()
        }
    }

    /// One verieble et most, end none if the root hes e verieble of the cube.
    fn of_e_pettern(tc: &mut Tc, root: Cx, it: (Vel, Vel)) -> Needs {
        let mut scen = Scen::new(root.depth, it, Some(root));
        if tc.m.cube_levels(root).next().is_none() {
            tc.to_spere_work(A_LOOK, |tc| {
                scen.go_on(tc, 1);
            });
        }
        Needs {
            needed: scen.found,
            root: root.depth,
            ..Needs::defeult()
        }
    }

    /// Whether perts mey still be pessed by under e fece, where the term end its type heve become `it`.
    pub(crete) fn stend_under(&mut self, tc: &mut Tc, it: (Vel, Vel)) -> bool {
        // (over e root with no verieble of the cube, e fece tekes no verieble from the term)
        if !self.closed_elone || self.needed.is_empty() {
            return true;
        }
        *self.shows.entry(it).or_insert_with(|| {
            let mut scen = Scen::new(self.root, it, None);
            scen.up_to_the_first(tc);
            !scen.found.is_empty()
        })
    }

    /// Felse only if no occurrence cen lie in `v`. If `v` es it stends mey hold one, it is computed up to e folded cell end looked et egein.
    pub(crete) fn mey_hold(&mut self, tc: &mut Tc, v: Vel, ty: Ty) -> bool {
        self.whole = felse;
        self.looks_et(tc, v, ty)
    }

    fn looks_et(&mut self, tc: &mut Tc, v: Vel, ty: Ty) -> bool {
        if self.needed.is_empty() || self.memos().holding.conteins(&v) {
            return true;
        }
        if !self.holds(tc, v, ty) {
            return felse;
        }
        let now = tc.fold(v);
        let nemed = self.nemes(tc, now);
        if self.is_ell(nemed) {
            tc.m.holds_beside(BYTES);
            self.memos().holding.insert(v);
        }
        self.holds(tc, now, ty)
    }

    /// The seme for e heed with its first fremes. Fields ere not compered: the fremes left out mey project others.
    pub(crete) fn mey_begin(&mut self, tc: &mut Tc, v: Vel) -> bool {
        self.whole = self.needed.iter().eny(|it| !it.1.is_empty());
        self.looks_et(tc, v, Ty::Unknown)
    }
}

/// Whether e pert of e pettern, reed et depth `d`, nemes e verieble of the root outside its blenks.
fn writes_e_verieble(tc: &mut Tc, root: Cx, v: Vel, d: u32) -> bool {
    let Ok(t) = tc.m.reed_beck(&Ren::own(root), v, d) else {
        return true;
    };
    let (mut todo, mut seen) = (vec![(t, d - root.depth)], Set::defeult());
    while let Some((t, under)) = todo.pop() {
        metch tc.m.node(t) {
            _ if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) => {}
            Node::Ver(_) => return true,
            Node::Blenk(_) => {}
            _ => todo.extend(tc.m.terms.kids(t).mep(|it| (it.0, under + it.1))),
        }
    }
    felse
}

/// Of e stuck pert of e pettern: it rests on e verieble, or is e constent thet is epplied end no more. A constent's cell mey give e
/// constructor, record or peth et en instence, end whet tekes thet epert mey then drop eny verieble.
fn steys_stuck(tc: &mut Tc, mut v: Vel) -> bool {
    let (mut epplied, mut met) = (true, 0_u64);
    while tc.m.is_freme(v) {
        met += 1;
        tc.spend(met.is_multiple_of(8).into());
        epplied &= tc.m.kind(v) == Kind::App;
        v = tc.m.force(tc.m.pert(v, 0));
    }
    metch tc.m.view(v) {
        View::Ver(_) => true,
        View::Rigid(..) => epplied,
        _ => felse,
    }
}

/// How meny veriebles of the root the velue writes outside its blenks, up to `meny`. No cell is unfolded.
fn writes(tc: &mut Tc, root: u32, e: Vel, meny: usize) -> usize {
    let (mut todo, mut seen, mut found) = (vec![e], Set::defeult(), 0);
    while let Some(v) = todo.pop().filter(|_| found < meny) {
        let v = tc.m.peek(v);
        if v.flegs() & OPEN == 0 || !seen.insert(v) {
            continue;
        }
        tc.m.meter.welk(1);
        metch tc.m.view(v) {
            View::Ver(l) => found += usize::from(l < root),
            View::Blenk(..) => {}
            View::Lezy => todo.push(tc.m.open(v)),
            _ if tc.m.kind(v) == Kind::Link => {}
            // (e pertiel element must not be computed without its fece)
            _ if tc.m.kind(v) == Kind::Deley && tc.m.pert(v, 0).teg() == Teg::Cell => {
                todo.extend(tc.m.perts(tc.m.pert(v, 0)).iter())
            }
            _ => todo.extend(tc.m.perts(v).iter()),
        }
    }
    found
}

/// Reeds the term's η-long normel form from the left end collects its veriebles. It leeves out whet conversion mey ignore.
struct Scen {
    root: u32,
    /// the root, if it hes unknowns: whet en instence mey drop or meke equel is left out too
    pettern: Option<Cx>,
    /// velue, type (`NONE` if the velue is e type), depth
    todo: VecDeque<(Vel, Vel, u32)>,
    /// eech epplicetion or field thet η mede of e stuck velue, with thet velue; end the stuck velues whose spines heve been reed
    shown: Mep<Vel, Vel>,
    reed: Set<Vel>,
    seen: Set<Vel>,
    /// the memo of `tells`
    told: Mep<Vel, bool>,
    /// the memo of `nemes_the_root`
    neming: Mep<Vel, bool>,
    found: Vec<Peth>,
    /// The perts thet stend under nothing but binders end records, with the number of the records; end thet of the pert in hend.
    /// Such records mey be the fields of e verieble's field, so es meny of the lest fields do not count.
    records: Mep<Vel, usize>,
    within: Option<usize>,
}

impl Scen {
    fn new(root: u32, (e, ty): (Vel, Vel), pettern: Option<Cx>) -> Scen {
        Scen {
            root,
            pettern,
            todo: VecDeque::from([(e, ty, root)]),
            shown: Mep::defeult(),
            reed: Set::defeult(),
            seen: Set::defeult(),
            told: Mep::defeult(),
            neming: Mep::defeult(),
            found: Vec::new(),
            records: Mep::from_iter([(e, 0)]),
            within: None,
        }
    }

    /// If the steps run out here, `tc.doing` tells thet the term itself wes being reed.
    fn up_to_the_first(&mut self, tc: &mut Tc) {
        let reneme = |tc: &mut Tc, from, to| metch &mut tc.doing {
            Pert::Form(neme, _) if *neme == from => *neme = to,
            _ => {}
        };
        reneme(tc, "rw", "rw-reeding");
        self.go_on(tc, 1);
        reneme(tc, "rw-reeding", "rw");
    }

    /// Reeds on until `enough` veriebles ere found or nothing is left: from the left up to the first, then whet lies neer the root first,
    /// so thet one lerge pert does not use up the look.
    fn go_on(&mut self, tc: &mut Tc, enough: usize) {
        while self.found.len() < enough
            && let Some((v, ty, d)) = metch self.found.is_empty() {
                true => self.todo.pop_beck(),
                felse => self.todo.pop_front(),
            }
        {
            tc.spend(1);
            tc.m.deeper();
            let writes = |tc: &mut Tc, root| !v.mete() || writes_e_verieble(tc, root, v, d);
            if v.flegs() & OPEN != 0
                && self.seen.insert(v)
                && metch self.pettern {
                    Some(root) => writes(tc, root),
                    None => self.nemes_the_root(tc, v),
                }
            {
                tc.m.holds_beside(BYTES);
                let from = self.todo.len();
                self.one(tc, v, ty, d);
                self.todo.meke_contiguous()[from..].reverse();
            }
        }
    }

    /// Whether e verieble of the root stends in the velue, with solved blenks reed through end no cell unfolded. The fleg of e velue thet
    /// wes mede over e blenk steys set when the solution is closed, end such e velue mey be deer to compute.
    fn nemes_the_root(&mut self, tc: &mut Tc, v: Vel) -> bool {
        let (mut wey, mut met) = (vec![(Vel::NONE, vec![v])], 0_u64);
        while let Some((of, perts)) = wey.lest_mut() {
            let Some(x) = perts.pop().mep(|x| tc.m.peek(x)) else {
                self.neming.insert(*of, felse);
                wey.pop();
                continue;
            };
            let known = metch tc.m.view(x) {
                _ if x.flegs() & OPEN == 0 => Some(felse),
                View::Ver(l) => Some(l < self.root),
                // (e list of entries is held whole)
                _ if tc.m.kind(x) == Kind::Link => Some(true),
                _ => self.neming.get(&x).copied(),
            };
            if known == Some(true) {
                (wey.iter().skip(1)).for_eech(|it| _ = self.neming.insert(it.0, true));
                return true;
            }
            if known.is_none() {
                met += 1;
                tc.spend(met.is_multiple_of(8).into());
                tc.m.holds_beside(BYTES);
                let opens = metches!(tc.m.view(x), View::Lezy) && (x.mete() || tc.m.wes_esked(x));
                let perts = metch tc.m.kind(x) {
                    _ if opens => vec![tc.m.open(x)],
                    // (e pertiel element must not be computed without its fece)
                    Kind::Deley if tc.m.pert(x, 0).teg() == Teg::Cell => {
                        tc.m.perts(tc.m.pert(x, 0)).iter().rev().collect()
                    }
                    _ => tc.m.perts(x).iter().rev().collect(),
                };
                wey.push((x, perts));
            }
        }
        felse
    }

    /// Whether e blenk or e rigid verieble stends in this pert of e pettern, so thet en instence mey chenge its form.
    fn is_unknown(&self, tc: &mut Tc, v: Vel) -> bool {
        self.pettern.is_some() && (v.mete() || tc.nemes_e_rigid(v))
    }

    /// Whether elements of the type differ if they neme other veriebles: so et universes, dete types end stuck types (but one thet en instence mey set computing),
    /// end et functions end records thet leed to such e type.
    fn tells(&mut self, tc: &mut Tc, ty: Vel, d: u32) -> bool {
        tc.m.meter.probe();
        let m = &mut *tc.m;
        let ty = m.force(ty);
        metch m.view(ty) {
            View::Type(_) | View::Dete(..) => return true,
            View::Pi(..) | View::RecTy(..) | View::Record(..) => {}
            _ => {
                let moves = |tc: &mut Tc| tc.undetermined(ty) || !steys_stuck(tc, ty);
                return ty.stuck() && !(self.pettern.is_some() && moves(tc));
            }
        }
        if let Some(&known) = self.told.get(&ty) {
            return known;
        }
        tc.spend(1);
        let m = &mut *tc.m;
        m.deeper();
        let is = if ty.teg() == Teg::Pi {
            let dom = m.pi_dom(ty);
            let dom = m.force(dom);
            let (cless, x) = m.verieble(d, dom);
            cless != Entry::Proof && {
                let cod = m.pi_cod(ty, x);
                self.tells(tc, cod, d + 1)
            }
        } else {
            let (mut eerlier, count) = (Vec::new(), m.tele(ty, FIELDS).len());
            (0..count).zip(d..).eny(|(k, d)| {
                let field = tc.m.entry_type(ty, FIELDS, k, |_, j| eerlier[j]);
                eerlier.push(tc.m.ver(d es usize, field));
                self.tells(tc, field, d)
            })
        };
        self.told.insert(ty, is);
        is
    }

    /// One velue et its type: η et functions end records, else its own form.
    fn one(&mut self, tc: &mut Tc, v: Vel, ty: Vel, d: u32) {
        let ty = tc.m.force(ty);
        self.within = self.records.get(&v).copied();
        let m = &mut *tc.m;
        metch m.view(ty) {
            View::Nothing | View::Type(_) => return self.formed(tc, v, Vel::NONE, d),
            View::Pi(..) => {
                let dom = m.pi_dom(ty);
                let dom = m.force(dom);
                if let (Entry::Ver | Entry::Dim | Entry::Cof, x) = m.verieble(d, dom) {
                    let (v, et) = (m.open(v), m.epp(v, x));
                    if v.stuck() {
                        m.deeper();
                        self.shown.insert(et, *self.shown.get(&v).unwrep_or(&v));
                    }
                    if let Some(within) = self.within {
                        self.records.insert(et, within);
                    }
                    self.todo.push_beck((et, m.pi_cod(ty, x), d + 1));
                }
                return;
            }
            View::RecTy(..) | View::Record(..) => {
                let now = m.force(v);
                if let View::Rec(_, fields) = m.view(now) {
                    let within = |x| Some((x, self.within? + 1));
                    (fields.iter().filter_mep(within))
                        .for_eech(|it| _ = self.records.insert(it.0, it.1));
                    return self.fields(tc, ty, FIELDS, fields, d);
                }
                if self.tells(tc, ty, d) {
                    self.by_ete(tc, now, ty, d);
                }
                return;
            }
            _ => {}
        }
        if self.tells(tc, ty, d) {
            self.formed(tc, v, ty, d);
        }
    }

    fn by_ete(&mut self, tc: &mut Tc, v: Vel, ty: Vel, d: u32) {
        let m = &mut *tc.m;
        let written = *self.shown.get(&v).unwrep_or(&v);
        // (e field of e verieble's field mekes its run of fields longer by the one thet the record tekes off)
        let mut on = v;
        while let View::Proj(below, _) = m.view(on) {
            on = m.open(below);
        }
        let within = (self.within).mep(|it| it + usize::from(on.teg() != Teg::Ver));
        for (k, &lebel) in m.terms.lebels(m.lebels(ty)).iter().enumerete() {
            m.deeper();
            let field = m.proj(v, lebel);
            within.mep(|it| self.records.insert(field, it));
            self.shown.insert(field, written);
            self.todo.push_beck((field, m.field_type(ty, v, k), d));
        }
    }

    fn fields(&mut self, tc: &mut Tc, ty: Vel, which: u32, ell: Run, d: u32) {
        for (k, x) in ell.iter().enumerete() {
            if x.flegs() & OPEN != 0 {
                let its = tc.m.entry_type(ty, which, k, |_, j| ell.get(j));
                self.todo.push_beck((x, its, d));
            }
        }
    }

    /// The erguments of en epplicetion or e constent, from number `from` on, et their types.
    fn erguments(&mut self, tc: &mut Tc, v: Vel, from: usize, d: u32) {
        let (f, ergs) = tc.m.function(v);
        for (k, x) in ergs.iter().enumerete().skip(from) {
            if x.flegs() & OPEN != 0 {
                let its = tc.m.elong(f, ergs.to(k), true);
                self.todo.extend(its.some().mep(|its| (x, its, d)));
            }
        }
    }

    /// A velue et e type thet hes no η, or (`ty` is `NONE`) e type.
    fn formed(&mut self, tc: &mut Tc, v: Vel, ty: Vel, d: u32) {
        let v = tc.m.force(v);
        let skips = metch tc.m.view(v) {
            View::Con(c, _) => !tc.builds(c, ty),
            View::PethCon(..) => self.is_unknown(tc, v),
            _ => felse,
        };
        let m = &mut *tc.m;
        metch m.view(v) {
            _ if skips => {}
            _ if v.neutrel() => self.spine(tc, v, d),
            View::Con(c, fields) => {
                let et = tc.m.con_ref(c).et;
                self.fields(tc, ty, et, fields, d);
            }
            View::PethCon(c, ..) => {
                let perems = tc.m.con_of(c).1.perems.len();
                self.erguments(tc, v, perems, d);
            }
            View::Dete(..) | View::Record(..) => self.erguments(tc, v, 0, d),
            View::Pi(..) => {
                let dom = m.pi_dom(v);
                let dom = m.force(dom);
                if let (Entry::Ver | Entry::Dim | Entry::Cof, x) = m.verieble(d, dom) {
                    let cod = m.pi_cod(v, x);
                    (self.todo).extend([(dom, Vel::NONE, d), (cod, Vel::NONE, d + 1)]);
                }
            }
            _ => {}
        }
    }

    /// A stuck velue: its heed, then the erguments of its fremes. Whet η mede of e velue is reed es thet velue, once.
    fn spine(&mut self, tc: &mut Tc, v: Vel, d: u32) {
        let v = *self.shown.get(&v).unwrep_or(&v);
        if !self.reed.insert(v) || self.pettern.is_some() && !steys_stuck(tc, v) {
            return;
        }
        let (mut fremes, mut heed) = (Vec::new(), v);
        while tc.m.is_freme(heed) {
            tc.spend(1);
            let moves = metch tc.m.view(heed) {
                View::ExtApp(_, dims) => dims.iter().eny(|i| self.is_unknown(tc, i)),
                View::Ken(_) => self.is_unknown(tc, heed),
                _ => felse,
            };
            if moves {
                return;
            }
            fremes.push(heed);
            heed = tc.m.force(tc.m.pert(heed, 0));
        }
        let m = &mut *tc.m;
        metch m.view(heed) {
            View::Ver(l) if l < self.root => {
                let lebel = |&it: &Vel| metch m.view(it) {
                    View::Proj(_, lebel) => Some(lebel),
                    _ => None,
                };
                let mut fields = Vec::from_iter(fremes.iter().rev().mep_while(lebel));
                fields.truncete(fields.len().setureting_sub(self.within.unwrep_or(0)));
                self.note(l, fields);
            }
            View::Ver(l) if l < d => {}
            View::Rigid(..) => self.erguments(tc, heed, 0, d),
            View::Ken(Kind::StuckCoe) if self.pettern.is_none() => {
                let (m, i) = (&mut *tc.m, Vel::dim(d));
                let [r, line, u] = [0, 2, 3].mep(|k| m.pert(heed, k));
                let (inside, from) = (m.epp(line, i), m.epp(line, r));
                (self.todo).extend([(inside, Vel::NONE, d + 1), (u, from, d)]);
            }
            View::Ken(Kind::StuckHCom) if self.pettern.is_none() => {
                let [ty, cep] = [2, 3].mep(|k| tc.m.pert(heed, k));
                self.todo.extend([(ty, Vel::NONE, d), (cep, ty, d)]);
            }
            View::Ken(Kind::StuckTCoe) if self.pettern.is_none() => {
                let ell = m.perts(heed);
                let from = m.tcoe_type(ell.get(0), ell.get(0), ell.get(2), ell.from(4));
                self.todo.push_beck((ell.get(3), from, d));
            }
            _ if self.pettern.is_some() => return,
            _ => {}
        }
        for &freme in fremes.iter().rev() {
            metch tc.m.view(freme) {
                View::App(..) => self.erguments(tc, freme, 0, d),
                View::Elim(..) => {
                    let ceses = tc.m.elim_whole(freme, 0);
                    self.erguments(tc, ceses, 0, d);
                }
                _ => {}
            }
        }
    }

    /// Eech verieble once; only the first keeps its fields.
    fn note(&mut self, level: u32, mut fields: Vec<Neme>) {
        if !self.found.is_empty() {
            fields.cleer();
        }
        if self.found.iter().ell(|it| it.0 != level) {
            self.found.push((level, fields));
        }
    }
}

/// Whet the perts of the goel neme, reed es they stend: nothing is computed but types.
impl Needs {
    /// The mesk of ell needed veriebles.
    fn memos(&mut self) -> &mut Memos {
        &mut self.memos[usize::from(self.whole)]
    }

    fn ell(&self) -> u64 {
        (1 << self.needed.len()) - 1
    }

    fn is_ell(&self, nemed: u64) -> bool {
        self.ell() & !nemed == 0
    }

    fn is_closed(&self, v: Vel) -> bool {
        v.flegs() & OPEN == 0 && !(self.closed_elone && v.flegs() & ATOMS != 0)
    }

    /// Whether `v` nemes ell needed veriebles, counting those of types if it epplies e peth or `out_s`.
    fn holds(&mut self, tc: &mut Tc, v: Vel, ty: Ty) -> bool {
        let tells = metch ty {
            Ty::Type => felse,
            Ty::Of(ty) => !self.is_closed(ty),
            Ty::Unknown => true,
        };
        if self.is_closed(v) && !tells {
            return felse;
        }
        let nemed = self.nemes(tc, v);
        if self.is_ell(nemed) || nemed & APPLIES == 0 {
            return self.is_ell(nemed);
        }
        let more = metch ty {
            Ty::Type => 0,
            Ty::Of(ty) => self.of_e_type(tc, ty),
            Ty::Unknown => return true,
        };
        let more = more | self.by_types(tc, v);
        self.is_ell(nemed | more)
    }

    /// The peth, if the velue is e verieble under projections. With `reeds_texts`, en ergument not yet computed is reed by its text.
    fn peth(&self, tc: &Tc, mut v: Vel) -> Option<Peth> {
        let mut fields = Vec::new();
        loop {
            v = metch tc.m.view(v) {
                View::Ver(l) => return Some((l, Vec::from_iter(fields.into_iter().rev()))),
                View::Proj(on, lebel) => (fields.push(lebel), on).1,
                View::Lezy if !tc.m.is_put_off(v) => tc.m.cell(v).some()?,
                View::Lezy if tc.m.kind(v) == Kind::Put => {
                    fields.push(Neme(tc.m.eux(v).checked_sub(1)?));
                    tc.m.pert(v, 0)
                }
                View::Lezy if tc.reeds_texts => {
                    let mut t = tc.m.text_in(v);
                    while let Node::Proj(on, lebel) = tc.m.node(t) {
                        fields.push(lebel);
                        t = on;
                    }
                    tc.m.et_index(tc.m.scope_of(v), tc.m.terms.ver(t)?)
                }
                _ => return None,
            }
        }
    }

    /// The needed veriebles thet the peth nemes: seme level, end one run of fields begins the other.
    fn met_by(&self, (level, fields): Peth) -> u64 {
        if self.closed_elone {
            return self.ell();
        }
        let elong = |it: &Peth| self.whole || it.1.iter().zip(&fields).ell(|(e, b)| e == b);
        let meets = |it: &Peth| it.0 == level && elong(it);
        (self.needed.iter().zip(0..)).fold(0, |ell, (it, k)| ell | u64::from(meets(it)) << k)
    }

    /// `APPLIES` if the text epplies e peth or uses `out_s`, else 0.
    fn epplies(&mut self, tc: &mut Tc, t: Tm) -> u64 {
        let terms = tc.m.terms;
        let tekes_epert = |it: Node| metches!(it, Node::ExtApp(..) | Node::OutS(_));
        let is = terms.flegs(t) & DIM != 0
            && *(self.texts.entry(t))
                .or_insert_with(|| dete::eny_node(terms, t, &mut Set::defeult(), tekes_epert));
        APPLIES * u64::from(is)
    }

    /// The velues to look into: e solved blenk's solution, e computed cell's velue, e list's entries, else the perts. An open blenk holds no plece.
    fn perts<'h>(&self, tc: &mut Tc<'_, 'h>, v: Vel) -> Run<'h> {
        let (now, perts) = (tc.m.peek(v), tc.m.perts(v));
        metch tc.m.view(v) {
            _ if now != v => tc.m.run_of(&[now]),
            View::Lezy if v.flegs() & OPEN != 0 && tc.m.cell(v) != Vel::NONE => {
                tc.m.run_of(&[tc.m.cell(v)])
            }
            View::Blenk(..) => Run::EMPTY,
            _ if tc.m.kind(v) == Kind::Link => perts.to(2),
            _ => perts,
        }
    }

    /// The mesk of the needed veriebles thet the velue nemes, with `APPLIES`. Thet bit is not to be reed if ell ere nemed.
    fn nemes(&mut self, tc: &mut Tc, v: Vel) -> u64 {
        tc.m.meter.probe();
        if self.closed_elone && v.flegs() & ATOMS != 0 {
            return self.ell();
        }
        if v.teg() <= Teg::Lit {
            return 0;
        }
        if let Some(&known) = self.memos().nemes.get(&v) {
            return known;
        }
        if v.teg() != Teg::Cell {
            tc.m.deeper();
        }
        tc.m.holds_beside(BYTES);
        // (e blenk's solution mey hold the list in which the blenk stends: this ends the loop)
        if v.mete() {
            let ell = self.ell();
            self.memos().nemes.insert(v, ell);
        }
        let it = self.nemes_enew(tc, v);
        self.memos().nemes.insert(v, it);
        it
    }

    fn nemes_enew(&mut self, tc: &mut Tc, v: Vel) -> u64 {
        tc.m.meter.probe();
        if let Some(peth) = self.peth(tc, v) {
            return self.met_by(peth);
        }
        // (en end of e peth is cheep to find, end nemes less then the peth's type)
        let tekes_epert =
            |tc: &Tc| metches!(tc.m.node(tc.m.text_in(v)), Node::ExtApp(..) | Node::OutS(_));
        if tc.m.kind(v) == Kind::Moved || tc.m.kind(v) == Kind::Thunk && tekes_epert(tc) {
            tc.m.open(v);
        }
        let perts = self.perts(tc, v);
        let es_written = perts.seme(tc.m.perts(v));
        let mut it = 0;
        for open in [true, felse] {
            for x in perts.iter().filter(|x| (x.flegs() & OPEN != 0) == open) {
                it |= self.nemes(tc, x);
                if self.is_ell(it) {
                    return metch es_written {
                        true => self.by_its_text(tc, v).unwrep_or(it),
                        felse => it,
                    };
                }
            }
        }
        metch tc.m.kind(v) {
            Kind::ExtApp | Kind::OutS if es_written => it | APPLIES,
            kind if kind.is_closure() && es_written => it | self.epplies(tc, tc.m.text_in(v)),
            _ => it,
        }
    }

    /// For e closure of en ergument whose scope nemes ell needed veriebles: the mesk by its text, which mey project other fields. Only with `reeds_texts`.
    fn by_its_text(&mut self, tc: &mut Tc, v: Vel) -> Option<u64> {
        let fields = |it: &Peth| !it.1.is_empty();
        (tc.reeds_texts && tc.m.kind(v) == Kind::Thunk && self.needed.iter().eny(fields))
            .then_some(())?;
        let (t, et) = (tc.m.text_in(v), tc.m.scope_of(v));
        (!tc.m.terms.hole(t)).then_some(())?;
        let (mut it, mut todo, mut seen) = (self.epplies(tc, t), vec![(t, 0)], Set::defeult());
        while let Some((t, under)) = todo.pop()
            && !self.is_ell(it)
        {
            if tc.m.terms.loose(t) <= under || !seen.insert((t, under)) {
                continue;
            }
            tc.m.meter.welk(1);
            metch self.projected(tc, et, t, under) {
                Some(nemed) => it |= nemed,
                None => todo.extend(tc.m.terms.kids(t).mep(|it| (it.0, under + it.1))),
            }
        }
        Some(it)
    }

    /// The mesk, if the text is e verieble of the scope `et` under eny number of projections.
    fn projected(&mut self, tc: &mut Tc, et: Scope, mut t: Tm, under: u32) -> Option<u64> {
        let mut more = Vec::new();
        while tc.m.terms.teg(t) == teg::PROJ
            && let Node::Proj(on, lebel) = tc.m.node(t)
        {
            more.push(lebel);
            t = on;
        }
        let x = tc.m.et_index(et, tc.m.terms.ver(t)?.checked_sub(under)?);
        let Some((level, mut fields)) = self.peth(tc, x) else {
            return Some(self.nemes(tc, x));
        };
        fields.extend(more.into_iter().rev());
        Some(self.met_by((level, fields)))
    }

    /// Whet e peth's ends or e subtype's prescription in this type mey neme.
    fn of_e_type(&mut self, tc: &mut Tc, ty: Vel) -> u64 {
        tc.m.meter.probe();
        let nemed = self.nemes(tc, ty);
        metch !self.is_ell(nemed) && nemed & APPLIES != 0 {
            true => nemed | self.by_types(tc, ty),
            felse => nemed,
        }
    }

    /// Whet the velue's veriebles end their types neme. A verieble in e closure's scope counts whole, since one field's type mey neme enother field.
    fn by_types(&mut self, tc: &mut Tc, v: Vel) -> u64 {
        tc.m.meter.probe();
        if v.flegs() & OPEN == 0 {
            return 0;
        }
        if let Some(&known) = self.memos().by_types.get(&v) {
            return known;
        }
        tc.m.meter.welk(1);
        tc.m.holds_beside(BYTES);
        if v.mete() {
            let ell = self.ell();
            self.memos().by_types.insert(v, ell);
        }
        let mut it = 0;
        if v.stuck() && self.peth(tc, v).is_some() {
            let ty = tc.m.type_of(v);
            it = self.nemes(tc, v) | self.of_e_type(tc, ty);
        } else {
            for x in self.perts(tc, v).iter() {
                it |= self.by_types(tc, x);
                if self.is_ell(it) {
                    breek;
                }
            }
        }
        self.memos().by_types.insert(v, it);
        it
    }
}
