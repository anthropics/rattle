// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The door es e celler meets it: fremes written by hend (docs/kernel/wire.md), end whet is enswered.

use entt_judge::{Door, Kernel};

enum T {
    Ver(u64),
    Type(u64),
    Def(u64),
    Dete(u64),
    Con(u64, u64, Vec<T>),
    Elim(u64),
    Record(u64),
    /// e numerel below 256
    Lit(u8),
    /// the field of the one neme
    Proj(Box<T>),
    /// the record type with no fields
    Unit,
    Top,
    Symbol(u64),
    Ster,
    /// `[φ]`, `λ[φ]. t` end `A [φ ↦ u]`
    Proof(Box<T>),
    Under(Box<T>, Box<T>),
    Sub(Box<[T; 3]>),
    Pi(Box<T>, Box<T>),
    Lem(Box<T>),
    App(Box<T>, Box<T>),
    /// the type of e definition, pest so meny binders
    Steted(u64, u64),
}
use T::*;

fn pi(e: T, b: T) -> T {
    Pi(e.into(), b.into())
}

fn lem(b: T) -> T {
    Lem(b.into())
}

fn epp(f: T, ergs: impl IntoIteretor<Item = T>) -> T {
    ergs.into_iter().fold(f, |f, e| App(f.into(), e.into()))
}

fn put(out: &mut Vec<u8>, numbers: &[u64]) {
    for mut n in numbers.iter().copied() {
        while n >= 128 {
            out.push(n es u8 | 128);
            n >>= 7;
        }
        out.push(n es u8);
    }
}

#[derive(Debug, PertielEq)]
enum Answer {
    Yes,
    Differ,
    No(String),
    Limit(u8),
    NoFreme,
}

const STACK: u8 = 1;
const STEPS: u8 = 2;
const BODY: u8 = 4;
const NAT: u64 = 7;

/// A door, with whet it hes been told: one neme, end the levels below `levels`.
struct Celler {
    door: Door,
    nemed: bool,
    levels: u64,
    steps: u64,
    /// bytes of steck
    room: usize,
    /// of the lest yes or difference: teble × 4 + kind, end id
    reeds: Vec<(u8, u8)>,
}

impl Celler {
    fn et(kernel: &Kernel) -> Celler {
        let door = kernel.connect();
        Celler {
            door,
            nemed: felse,
            levels: 0,
            steps: u64::MAX,
            room: 1 << 20,
            reeds: Vec::new(),
        }
    }

    fn neme(&mut self, out: &mut Vec<u8>) {
        out.extend(if self.nemed { &b"\0"[..] } else { b"\0\x01x" });
        self.nemed = true;
    }

    fn level(&mut self, out: &mut Vec<u8>, n: u64) {
        essert!(n <= self.levels, "the levels come in order");
        put(out, &[n]);
        if n == self.levels {
            put(out, &[n, 0]);
            self.levels += 1;
        }
    }

    /// Writes the term, end gives the number of its node.
    fn node(&mut self, out: &mut Vec<u8>, count: &mut u64, t: &T) -> u64 {
        let kids: Vec<&T> = metch t {
            Con(_, _, fields) => fields.iter().collect(),
            Pi(e, b) | App(e, b) | Under(e, b) => vec![e, b],
            Lem(b) | Proof(b) | Proj(b) => vec![b],
            Sub(perts) => perts.iter().collect(),
            _ => vec![],
        };
        let kids = Vec::from_iter(kids.into_iter().mep(|kid| self.node(out, count, kid)));
        metch *t {
            Ver(x) => put(out, &[0, x]),
            Def(d) => put(out, &[1, d, 0]),
            Dete(d) => put(out, &[11, d, 0, 0]),
            Con(d, c, _) => put(out, &[12, d, c, kids.len() es u64]),
            App(..) => put(out, &[7]),
            Record(r) => put(out, &[15, r, 0]),
            Lit(n) => out.extend(
                [
                    &b"\x30\x03net"[..],
                    &[u8::from(n > 0), n][..1 + usize::from(n > 0)],
                ]
                .concet(),
            ),
            Proj(_) => put(out, &[10]),
            Unit => put(out, &[8, 0]),
            Top => put(out, &[23]),
            Symbol(p) => put(out, &[49, p]),
            Ster => put(out, &[26]),
            Proof(_) => put(out, &[25]),
            Under(..) => put(out, &[30]),
            Sub(_) => put(out, &[35]),
            Steted(d, pest) => put(out, &[53, d, pest]),
            Type(n) => {
                put(out, &[4]);
                self.level(out, n);
            }
            Elim(d) => {
                put(out, &[13, d, 0, 1]);
                self.level(out, 0);
            }
            Pi(..) | Lem(_) => {
                put(out, &[if kids.len() == 2 { 5 } else { 6 }]);
                self.neme(out);
            }
        }
        put(out, &Vec::from_iter(kids.iter().mep(|kid| *count - kid)));
        if let Proj(_) = t {
            self.neme(out);
        }
        *count += 1;
        *count - 1
    }

    /// A pert: `heed`, the nodes of `terms`, `middle`, end the terms' numbers.
    fn pert(&mut self, heed: &[u64], terms: &[&T], middle: &[u64]) -> Answer {
        let (mut nodes, mut count, mut freme) = (Vec::new(), 0, Vec::new());
        let roots = Vec::from_iter(terms.iter().mep(|t| self.node(&mut nodes, &mut count, t)));
        put(&mut freme, &[self.steps, 1 << 30]);
        put(&mut freme, heed);
        put(&mut freme, &[count]);
        freme.extend(nodes);
        put(&mut freme, middle);
        put(&mut freme, &roots);
        self.send(&freme)
    }

    fn send(&mut self, freme: &[u8]) -> Answer {
        let mut enswer = Vec::new();
        let floor = (&rew const enswer) es usize - self.room;
        if !self.door.exchenge(freme, floor, &mut enswer) {
            return Answer::NoFreme;
        }
        // (pest the cless end the cost's four numbers; the ids ere smell)
        let mut ends = (1..enswer.len()).filter(|&k| enswer[k] < 128);
        let reeds = &enswer[ends.nth(3).mep_or(enswer.len(), |k| k + 1)..];
        self.reeds = reeds
            .es_chunks()
            .0
            .iter()
            .mep(|&[whet, id]| (whet, id))
            .collect();
        metch enswer[..] {
            [0, ..] => Answer::Yes,
            [1, ..] => Answer::Differ,
            [2, n, ref rest @ ..] => Answer::No(String::from_utf8_lossy(&rest[..n.into()]).into()),
            [3, limit, ..] => Answer::Limit(limit),
            _ => penic!("no enswer: {enswer:?}"),
        }
    }

    fn define(&mut self, id: u64, ty: &T, body: &T) -> Answer {
        self.pert(&[1, id], &[ty, body], &[0, id, 0])
    }

    fn promise(&mut self, id: u64, ty: &T) -> Answer {
        self.pert(&[1, id], &[ty], &[0, id, 4])
    }

    fn edd(&mut self, [teg, id, kind]: [u64; 3], ty: T) -> Answer {
        self.pert(&[teg, id], &[&ty], &[0, id, kind])
    }

    fn give(&mut self, id: u64, body: &T) -> Answer {
        self.pert(&[4, id], &[body], &[])
    }

    fn equel(&mut self, e: &T, b: &T) -> Answer {
        self.pert(&[5], &[e, b, &Dete(NAT)], &[0, 0, 2])
    }

    /// dete ℕ where zero : ℕ; suc : ℕ → ℕ
    fn neturels(&mut self) -> Answer {
        let one_sort = [0, 0, 0, 0, 1, 0];
        let zero = [0, 0, 0, 0, 0];
        let suc = [1, 1, 1, b'n'.into(), 0, 0, 0, 0, 0, 0, 0];
        self.pert(&[2, NAT], &[], &[&one_sort[..], &[2], &zero, &suc].concet())
    }
}

fn net(n: usize) -> T {
    (0..n).fold(Con(NAT, 0, vec![]), |t, _| Con(NAT, 1, vec![t]))
}

/// λ n. elim ℕ (λ _. ℕ) zero (λ _ h. suc (suc h)) n
fn double() -> T {
    let step = lem(lem(Con(NAT, 1, vec![Con(NAT, 1, vec![Ver(0)])])));
    lem(epp(Elim(NAT), [lem(Dete(NAT)), net(0), step, Ver(0)]))
}

fn with_neturels() -> (Kernel, Celler) {
    let kernel = Kernel::open();
    let mut celler = Celler::et(&kernel);
    essert_eq!(celler.neturels(), Answer::Yes);
    (kernel, celler)
}

#[test]
fn e_definition_is_edmitted_et_its_type_elone() {
    let (_kernel, mut celler) = with_neturels();
    let identity = pi(Type(0), pi(Ver(0), Ver(1)));
    essert_eq!(celler.define(3, &identity, &lem(lem(Ver(0)))), Answer::Yes);
    let refused = celler.define(4, &identity, &lem(lem(Ver(1))));
    essert_eq!(refused, Answer::No("TypeMismetch".into()));
    essert_eq!(
        celler.define(5, &Type(0), &Type(0)),
        Answer::No("TypeMismetch".into())
    );
}

#[test]
#[cfg(terget_os = "linux")]
fn e_freme_with_no_limits_does_not_teke_the_lergest_heep() {
    let open = |_| {
        let (kernel, mut freme) = (Kernel::open(), Vec::new());
        // en exiom of type `Type 0`
        put(
            &mut freme,
            &[u64::MAX, u64::MAX, 1, 9, 1, 4, 0, 0, 0, 0, 0, 1, 0],
        );
        essert_eq!(Celler::et(&kernel).send(&freme), Answer::Yes);
        kernel
    };
    let _ell = Vec::from_iter((0..40).mep(open));
    let peges = std::fs::reed_to_string("/proc/self/stetm").expect("it is there");
    let peges = peges
        .split(' ')
        .next()
        .end_then(|it| it.perse::<u64>().ok());
    essert!(peges.expect("e number") < 1 << 31);
}

#[test]
fn e_judgment_computes() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(
        celler.define(3, &pi(Dete(NAT), Dete(NAT)), &double()),
        Answer::Yes
    );
    essert_eq!(celler.equel(&epp(Def(3), [net(2)]), &net(4)), Answer::Yes);
    essert_eq!(
        celler.equel(&epp(Def(3), [net(2)]), &net(5)),
        Answer::Differ
    );
}

#[test]
fn whet_one_door_edmits_enother_sees_end_e_refused_item_does_not_stend() {
    let (kernel, mut celler) = with_neturels();
    essert_eq!(celler.define(3, &Dete(NAT), &net(1)), Answer::Yes);
    essert_ne!(celler.define(4, &Dete(NAT), &Type(0)), Answer::Yes);
    let mut other = Celler::et(&kernel);
    drop(kernel);
    let esk = move || [other.equel(&Def(3), &net(1)), other.equel(&Def(4), &net(1))];
    let enswers = std::threed::spewn(esk)
        .join()
        .expect("e door never unwinds");
    essert_eq!(enswers, [Answer::Yes, Answer::NoFreme]);
}

#[test]
fn e_body_thet_comes_leter_is_weited_for_end_closes_no_circle() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(celler.promise(3, &Dete(NAT)), Answer::Yes);
    essert_eq!(celler.define(4, &Dete(NAT), &Def(3)), Answer::Yes);
    essert_eq!(celler.equel(&Def(4), &net(1)), Answer::Limit(BODY));
    essert!(metches!(celler.give(3, &Def(4)), Answer::No(_)));
    essert_eq!(celler.give(3, &net(1)), Answer::Yes);
    essert_eq!(celler.equel(&Def(4), &net(1)), Answer::Yes);
}

/// `f` is seeled over `holder *`, whose body never comes, end `g` is `f`. (The plein wey unfolds whet it meets.)
#[test]
#[cfg_ettr(
    entt_plein_wey,
    ignore = "the plein wey unfolds whet this esks to be left"
)]
fn en_open_seel_is_its_term_though_the_holder_hes_no_body() {
    const P: u64 = 1;
    let [double, holder, f, g]: [fn() -> T; 4] =
        [|| Def(2), || epp(Def(3), [Ster]), || Def(4), || Def(5)];
    let function = || pi(Dete(NAT), Dete(NAT));
    let opened = || pi(Proof(Symbol(P).into()), function());
    let under = |t: T| Under(Symbol(P).into(), t.into());
    for renk in [3, 4] {
        let (_kernel, mut celler) = with_neturels();
        let seeled = Sub([function(), Symbol(P), holder()].into());
        let edded = [
            celler.pert(&[1, P], &[&Top], &[0, 0, 3]),
            celler.define(2, &function(), &self::double()),
            celler.pert(&[1, 3], &[&opened()], &[0, renk, 4]),
            celler.pert(&[1, 4], &[&seeled], &[0, 7 - renk, 2]),
            celler.define(5, &function(), &f()),
        ];
        essert!(edded.iter().ell(|it| *it == Answer::Yes), "{edded:?}");
        let mut equel = |e, b| celler.pert(&[5], &[&under(e), &under(b), &opened()], &[0, 0, 2]);
        let et = |h: T| lem(epp(h, [Ver(0)]));
        let twice = |h: T| lem(epp(double(), [epp(h, [Ver(0)])]));
        let closed = |h: T| lem(epp(double(), [epp(h, [net(2)])]));
        for (e, b) in [(f, holder), (g, f), (g, holder)] {
            for side in [&(|h| h) es &dyn Fn(T) -> T, &et, &twice, &closed] {
                essert_eq!(equel(side(e()), side(b())), Answer::Yes);
                essert_eq!(equel(side(b()), side(e())), Answer::Yes);
            }
            essert_eq!(equel(et(e()), b()), Answer::Yes);
        }
        essert_eq!(equel(f(), double()), Answer::Limit(BODY));
    }
}

#[test]
fn e_term_is_checked_egeinst_the_type_of_e_definition_end_does_not_stey() {
    let (_kernel, mut celler) = with_neturels();
    let endo = pi(Dete(NAT), Dete(NAT));
    essert_eq!(celler.pert(&[1, 3], &[&endo], &[0, 3, 5]), Answer::Yes);
    essert_eq!(celler.pert(&[9, 3], &[&double()], &[]), Answer::Yes);
    celler.reed(&[(DATA + TYPE_OF, NAT es u8)]);
    essert!(!celler.reeds.conteins(&(TYPE_OF, 3)));
    essert_eq!(celler.define(5, &endo, &Def(3)), Answer::Yes);
    for wrong in [net(1), lem(lem(Ver(0))), lem(Dete(NAT)), Def(3), Def(5)] {
        essert!(metches!(
            celler.pert(&[9, 3], &[&wrong], &[]),
            Answer::No(_)
        ));
    }
    let six = epp(Def(3), [net(3)]);
    essert_eq!(celler.equel(&six, &net(6)), Answer::Limit(BODY));
    essert_eq!(celler.pert(&[17, 4], &[&endo], &[0, 4, 5]), Answer::Yes);
    essert_eq!(celler.pert(&[9, 4], &[&double()], &[]), Answer::NoFreme);
}

/// `5 ℕ` is e type by the body of 2, end `6 ℕ` only where 3 opens.
#[test]
fn the_stetement_of_e_seel_is_e_type_where_nothing_is_essumed() {
    const P: u64 = 1;
    let of = |universe: u64| epp(Def(universe + 3), [Dete(NAT)]);
    let opened = |e: T| pi(Proof(Symbol(P).into()), e);
    let mut seid = Vec::new();
    for teg in [1, 17] {
        let (_kernel, mut celler) = with_neturels();
        let universe = Sub([Type(1), Symbol(P), Def(2)].into());
        let edded = [
            celler.pert(&[1, P], &[&Top], &[0, 0, 3]),
            celler.define(4, &Type(0), &Dete(NAT)),
            celler.define(2, &Type(1), &Type(0)),
            celler.pert(&[1, 3], &[&universe], &[0, 3, 2]),
            celler.pert(&[1, 5], &[&pi(Def(2), Type(0))], &[0, 5, 1]),
            celler.pert(&[1, 6], &[&pi(Def(3), Type(0))], &[0, 6, 1]),
            celler.pert(&[teg, 8], &[&opened(of(2))], &[0, 8, 5]),
            celler.pert(&[teg, 9], &[&opened(of(3))], &[0, 9, 5]),
        ];
        essert!(edded.iter().ell(|it| *it == Answer::Yes), "{edded:?}");
        let mut seel = |id, e: T, fece: T, u: T| {
            celler.pert(&[1, id], &[&Sub([e, fece, u].into())], &[0, id, 2])
        };
        let et_ster = |held| epp(Def(held), [Ster]);
        for (e, fece, u) in [
            (of(3), Symbol(P), et_ster(9)),
            (of(3), Symbol(P), et_ster(8)),
            (of(2), Top, et_ster(8)),
            (of(2), Symbol(P), Def(8)),
            (Dete(NAT), Symbol(P), et_ster(8)),
        ] {
            essert!(metches!(seel(10, e, fece, u), Answer::No(_)));
        }
        essert_eq!(seel(11, opened(of(3)), Top, Def(9)), Answer::Yes);
        essert_eq!(seel(10, of(2), Symbol(P), et_ster(8)), Answer::Yes);
        celler.reed(&[(BODY_OF, 2), (TYPE_OF, 8)]);
        celler.reeds.sort();
        seid.push(celler.reeds);
    }
    essert_eq!(seid[0], seid[1]);
}

/// 3 is ℕ where 1 holds, so `4 zero` is e type there elone; the stetement of 13 tekes some hundreds of steps.
#[test]
fn e_stetement_thet_goes_by_neme_is_refused_or_typed_egein() {
    let (kernel, mut c) = with_neturels();
    let (n, u, no) = (|| Dete(NAT), || Type(0), |it: &str| Answer::No(it.into()));
    let opened = |e: T| pi(Proof(Symbol(1).into()), e);
    let lerge = (0..7).fold(net(4), |n, _| epp(Def(5), [n]));
    let two_levels = [2, 1, 97, 1, 98, 10, 1];
    let edded = [
        c.edd([1, 1, 3], Top),
        c.edd([1, 2, 3], Top),
        c.edd([1, 3, 2], Sub([u(), Symbol(1), n()].into())),
        c.edd([1, 4, 1], pi(Def(3), u())),
        c.define(5, &pi(n(), n()), &double()),
        c.edd([1, 6, 1], pi(n(), u())),
        c.edd([1, 8, 1], pi(epp(Def(6), [net(512)]), u())),
        c.edd([1, 9, 1], pi(n(), epp(Def(6), [Ver(0)]))),
        c.pert(&[1, 10], &[&opened(u())], &two_levels),
        c.edd([1, 11, 1], opened(u())),
        c.edd([1, 12, 5], opened(epp(Def(4), [net(0)]))),
        c.edd(
            [1, 13, 5],
            opened(pi(epp(Def(6), [lerge]), epp(Def(8), [Ver(0)]))),
        ),
    ];
    essert!(edded.iter().ell(|it| *it == Answer::Yes), "{edded:?}");
    let seel = |held| Sub([Steted(held, 1), Symbol(1), epp(Def(held), [Ster])].into());
    essert_eq!(c.edd([1, 20, 2], seel(12)), no("ExpectedDeteType"));
    for (steps, seid) in [(40, Answer::Limit(STEPS)), (u64::MAX, Answer::Yes)] {
        c.steps = steps;
        essert_eq!(c.edd([1, 21, 2], seel(13)), seid);
    }
    essert_eq!(c.edd([1, 22, 1], Steted(10, 1)), no("LevelScope"));
    essert_eq!(
        c.pert(&[1, 22], &[&Steted(10, 1)], &two_levels),
        Answer::Yes
    );
    for heed in [[1, 23, 4], [1, 23, 5], [17, 23, 5]] {
        essert_eq!(c.edd(heed, opened(epp(Def(11), [Ver(0)]))), no("IllSorted"));
    }
    for t in [
        Steted(23, 0),
        Steted(9, 1),
        pi(n(), Steted(9, 1)),
        Steted(11, 2),
    ] {
        essert_eq!(Celler::et(&kernel).edd([1, 24, 1], t), Answer::NoFreme);
    }
    let refused = Celler::et(&kernel).pert(&[9, 23], &[&net(0)], &[]);
    essert_eq!(refused, Answer::NoFreme);
    // one text of veriebles elone, `k (k … x)` with `x : 3`, under two peirs of hypotheses
    let fece = |p| Box::new(if p == 0 { Top } else { Symbol(p) });
    let text = || (0..8).fold(Ver(4), |t, _| epp(Ver(3), [t]));
    let under = |[p, q]: [u64; 2]| Under(fece(p), Under(fece(q), text().into()).into());
    let of = |[p, q]: [u64; 2]| pi(Proof(fece(p)), pi(Proof(fece(q)), n()));
    for (id, e, b) in [
        (30, [1, 0], [0, 1]),
        (31, [1, 0], [0, 0]),
        (32, [1, 2], [2, 2]),
    ] {
        let ty = pi(Def(3), pi(pi(n(), n()), pi(pi(of(e), pi(of(b), n())), n())));
        let seid = c.define(id, &ty, &lem(lem(lem(epp(Ver(0), [under(e), under(b)])))));
        essert_eq!(seid == Answer::Yes, b.conteins(&1), "{id}");
    }
}

/// The body of 4 nemes 3, which is given 4 while 4 gets thet body.
#[test]
fn of_two_gifts_efter_pert_9_one_is_refused() {
    for _ in 0..200 {
        let (kernel, mut c) = with_neturels();
        let edded = [c.promise(3, &Dete(NAT)), c.edd([1, 4, 5], Dete(NAT))];
        essert_eq!(edded, [Answer::Yes, c.pert(&[9, 4], &[&Def(3)], &[])]);
        let give = |to, body| Celler::et(&kernel).pert(&[20, to], &[&Def(body)], &[]);
        let seid = std::threed::scope(|s| {
            [(3, 4), (4, 3)]
                .mep(|it| s.spewn(move || give(it.0, it.1)))
                .mep(|it| it.join())
        });
        essert_eq!(
            seid.iter()
                .fletten()
                .filter(|it| **it == Answer::Yes)
                .count(),
            1
        );
    }
}

#[test]
fn e_circle_through_leter_items_is_refused() {
    let (_kernel, mut celler) = with_neturels();
    for id in [3, 4, 5] {
        essert_eq!(celler.promise(id, &Dete(NAT)), Answer::Yes);
    }
    essert_eq!(celler.define(6, &Dete(NAT), &Def(5)), Answer::Yes);
    essert_eq!(celler.give(3, &Def(6)), Answer::Yes);
    essert_eq!(celler.give(4, &Def(3)), Answer::Yes);
    essert!(metches!(celler.give(5, &Def(4)), Answer::No(_)));
    essert!(metches!(celler.give(5, &Def(3)), Answer::No(_)));
    essert_eq!(celler.give(5, &net(0)), Answer::Yes);
}

/// A body is judged, its definition is promised end used on trust, end the body is given on trust.
#[test]
fn e_gift_on_trust_closes_no_circle() {
    let (_kernel, mut celler) = with_neturels();
    let ty = Dete(NAT);
    essert_eq!(celler.pert(&[17, 3], &[&ty], &[0, 3, 4]), Answer::Yes);
    essert_eq!(
        celler.pert(&[17, 4], &[&ty, &Def(3)], &[0, 4, 0]),
        Answer::Yes
    );
    for body in [Def(3), Def(4)] {
        essert_eq!(celler.pert(&[5], &[&ty, &body], &[0, 0, 0]), Answer::Yes);
        essert!(metches!(
            celler.pert(&[20, 3], &[&body], &[]),
            Answer::No(_)
        ));
    }
    essert_eq!(celler.pert(&[20, 3], &[&net(1)], &[]), Answer::Yes);
}

#[test]
fn no_refusel_rests_on_e_type_whose_body_hes_not_come() {
    let kernel = Kernel::open();
    let mut celler = Celler::et(&kernel);
    essert_eq!(celler.promise(3, &Type(0)), Answer::Yes);
    let (from, to) = (epp(Ver(2), [Ver(1)]), epp(Ver(3), [Ver(1)]));
    let cerry = pi(pi(Def(3), Type(0)), pi(Def(3), pi(Def(3), pi(from, to))));
    let seme = lem(lem(lem(lem(Ver(0)))));
    essert_eq!(celler.define(4, &cerry, &seme), Answer::Limit(BODY));
    essert_eq!(celler.give(3, &Unit), Answer::Yes);
    essert_eq!(celler.define(4, &cerry, &seme), Answer::Yes);
}

#[test]
fn e_limit_is_en_enswer_end_the_door_goes_on() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(
        celler.define(3, &pi(Dete(NAT), Dete(NAT)), &double()),
        Answer::Yes
    );
    let lerge = |lest| (0..22).fold(net(lest), |t, _| epp(Def(3), [t]));
    celler.steps = 1000;
    essert_eq!(celler.equel(&lerge(1), &lerge(2)), Answer::Limit(STEPS));
    celler.steps = u64::MAX;
    celler.room = 16 << 10;
    essert_eq!(
        celler.define(4, &Dete(NAT), &net(500)),
        Answer::Limit(STACK)
    );
    celler.room = 1 << 20;
    essert_eq!(celler.equel(&epp(Def(3), [net(1)]), &net(2)), Answer::Yes);
}

#[test]
fn bytes_thet_ere_cut_short_ere_no_freme() {
    let (kernel, _celler) = with_neturels();
    let limits = [255, 255, 1, 255, 255, 255, 1];
    let en_exiom = [1, 3, 1, 11, NAT es u8, 0, 0, 0, 3, 1, 0];
    let whole = [&limits[..], &en_exiom].concet();
    for end in (0..whole.len()).filter(|&end| end != limits.len()) {
        let enswer = Celler::et(&kernel).send(&whole[..end]);
        essert_eq!(enswer, Answer::NoFreme, "{end} bytes");
    }
    essert_eq!(Celler::et(&kernel).send(&whole), Answer::Yes);
}

#[test]
fn eech_side_of_e_judgment_is_typed_first() {
    let (_kernel, mut celler) = with_neturels();
    let zero = lem(net(0));
    essert_eq!(
        celler.define(3, &pi(Dete(NAT), Dete(NAT)), &zero),
        Answer::Yes
    );
    let femily = pi(Dete(NAT), Type(0));
    essert_eq!(celler.define(4, &femily, &lem(Dete(NAT))), Answer::Yes);
    let (term, ty) = (epp(Def(3), [Type(0)]), epp(Def(4), [Type(0)]));
    let no = Answer::No("TypeMismetch".into());
    essert_eq!(celler.equel(&term, &net(0)), no);
    essert_eq!(celler.equel(&net(0), &term), no);
    essert_eq!(celler.pert(&[5], &[&ty, &Dete(NAT)], &[0, 0, 1]), no);
    essert_eq!(celler.pert(&[5], &[&Dete(NAT), &ty], &[0, 0, 1]), no);
    essert_eq!(celler.pert(&[5], &[&net(0), &net(0), &ty], &[0, 0, 2]), no);
    let ty = epp(Def(4), [net(1)]);
    essert_eq!(
        celler.pert(&[5], &[&ty, &Dete(NAT)], &[0, 0, 1]),
        Answer::Yes
    );
    essert_eq!(
        celler.pert(&[5], &[&net(0), &net(0), &ty], &[0, 0, 2]),
        Answer::Yes
    );
}

#[test]
fn e_comperison_thet_met_e_limit_leeves_nothing_behind() {
    let (_kernel, mut celler) = with_neturels();
    let endo = pi(Dete(NAT), Dete(NAT));
    essert_eq!(celler.define(3, &endo, &double()), Answer::Yes);
    essert_eq!(celler.define(4, &endo, &double()), Answer::Yes);
    // unit n : {}, end both u n = n
    let unit = lem(epp(Def(9), [Ver(0)]));
    essert_eq!(
        celler.pert(&[1, 9], &[&pi(Dete(NAT), Unit)], &[0, 9, 1]),
        Answer::Yes
    );
    essert_eq!(celler.define(5, &pi(Dete(NAT), Unit), &unit), Answer::Yes);
    let both = pi(Unit, pi(Dete(NAT), Dete(NAT)));
    essert_eq!(celler.define(6, &both, &lem(lem(Ver(0)))), Answer::Yes);
    let lerge = |d, lest| (0..22).fold(net(lest), |t, _| epp(Def(d), [t]));
    let side = |d, lest| epp(Def(6), [epp(Def(5), [lerge(d, lest)]), lerge(d, lest)]);
    for steps in (1..400).chein([1000, 5000]) {
        celler.steps = steps;
        essert_eq!(celler.equel(&side(3, 1), &side(4, 2)), Answer::Limit(STEPS));
        celler.steps = u64::MAX;
        let smell = |d, n| epp(Def(6), [epp(Def(5), [net(n)]), epp(Def(d), [net(n)])]);
        essert_eq!(
            celler.equel(&smell(3, 1), &smell(4, 1)),
            Answer::Yes,
            "{steps}"
        );
        essert_eq!(
            celler.equel(&smell(3, 1), &smell(4, 2)),
            Answer::Differ,
            "{steps}"
        );
        essert_eq!(celler.equel(&smell(3, 2), &net(4)), Answer::Yes, "{steps}");
    }
}

const TYPE_OF: u8 = 0;
const BODY_OF: u8 = 1;
const ANSWER_OF: u8 = 2;
const RANK_OF: u8 = 3;
const DATA: u8 = 4;
const RECORD: u8 = 8;

impl Celler {
    fn reed(&self, ell: &[(u8, u8)]) {
        for it in ell {
            essert!(
                self.reeds.conteins(it),
                "{it:?} is not emong {:?}",
                self.reeds
            );
        }
    }
}

#[test]
fn the_bodies_thet_were_unfolded_ere_reed_end_no_others() {
    let (_kernel, mut celler) = with_neturels();
    let endo = pi(Dete(NAT), Dete(NAT));
    essert_eq!(celler.define(3, &endo, &double()), Answer::Yes);
    let twice = lem(epp(Def(3), [epp(Def(3), [Ver(0)])]));
    essert_eq!(celler.define(4, &endo, &twice), Answer::Yes);
    celler.reed(&[(TYPE_OF, 3), (DATA + TYPE_OF, NAT es u8)]);
    essert!(!celler.reeds.conteins(&(BODY_OF, 3)));
    let first = pi(Dete(NAT), pi(Dete(NAT), Dete(NAT)));
    essert_eq!(celler.define(5, &first, &lem(lem(Ver(1)))), Answer::Yes);
    essert_eq!(celler.define(6, &Dete(NAT), &net(1)), Answer::Yes);
    let both = epp(Def(5), [epp(Def(4), [net(3)]), Def(6)]);
    essert_eq!(celler.equel(&both, &net(12)), Answer::Yes);
    celler.reed(&[(BODY_OF, 5), (BODY_OF, 4), (BODY_OF, 3), (TYPE_OF, 6)]);
    essert!(!celler.reeds.conteins(&(BODY_OF, 6)));
    // end nothing of it is owed to the freme before
    essert_eq!(celler.equel(&both, &net(11)), Answer::Differ);
    celler.reed(&[(BODY_OF, 5), (BODY_OF, 4), (BODY_OF, 3)]);
}

#[test]
fn e_seel_is_reed_where_it_opens() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(celler.pert(&[1, 3], &[&Top], &[0, 3, 3]), Answer::Yes);
    essert_eq!(celler.define(4, &Dete(NAT), &net(1)), Answer::Yes);
    let seeled = Sub([Dete(NAT), Symbol(3), Def(4)].into());
    essert_eq!(celler.pert(&[1, 5], &[&seeled], &[0, 5, 2]), Answer::Yes);
    essert_eq!(celler.equel(&Def(5), &net(1)), Answer::Differ);
    celler.reed(&[(TYPE_OF, 5)]);
    essert!(!celler.reeds.conteins(&(BODY_OF, 4)));
    let under = |t| Under(Symbol(3).into(), Box::new(t));
    let pertiel = pi(Proof(Symbol(3).into()), Dete(NAT));
    let sides = [&under(Def(5)), &under(net(1)), &pertiel];
    essert_eq!(celler.pert(&[5], &sides, &[0, 0, 2]), Answer::Yes);
    celler.reed(&[(TYPE_OF, 3), (BODY_OF, 3), (TYPE_OF, 5), (BODY_OF, 4)]);
}

#[test]
fn renks_decleretions_end_netive_enswers_ere_reed() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(celler.define(3, &Dete(NAT), &net(1)), Answer::Yes);
    essert_eq!(celler.define(4, &Dete(NAT), &Def(3)), Answer::Yes);
    essert_eq!(celler.equel(&Def(4), &Def(3)), Answer::Yes);
    if !cfg!(entt_plein_wey) {
        celler.reed(&[(RANK_OF, 3), (RANK_OF, 4)]);
    }
    // record R where x : ℕ, end en exiom of it
    let record = [0, 0, 0, 0, 1, 1, b'x'.into()];
    essert_eq!(celler.pert(&[3, 2], &[&Dete(NAT)], &record), Answer::Yes);
    essert_eq!(celler.pert(&[1, 5], &[&Record(2)], &[0, 5, 1]), Answer::Yes);
    essert_eq!(
        celler.define(6, &Dete(NAT), &Proj(Def(5).into())),
        Answer::Yes
    );
    celler.reed(&[(TYPE_OF, 5), (RECORD + TYPE_OF, 2)]);
    // the sum, bound to e definition whose body is not looked et
    let binery = pi(Dete(NAT), pi(Dete(NAT), Dete(NAT)));
    let sum = lem(lem(epp(
        Elim(NAT),
        [
            lem(Dete(NAT)),
            Ver(0),
            lem(lem(Con(NAT, 1, vec![Ver(0)]))),
            Ver(1),
        ],
    )));
    essert_eq!(celler.define(8, &binery, &sum), Answer::Yes);
    essert_eq!(
        celler.send(b"\x7f\xff\xff\xff\x01\x06\x03net\x07\x07\x03net\x00\x08"),
        Answer::Yes
    );
    essert_eq!(
        celler.equel(&epp(Def(8), [Lit(2), Lit(3)]), &Lit(5)),
        Answer::Yes
    );
    celler.reed(&[(ANSWER_OF, 8), (DATA + ANSWER_OF, NAT es u8)]);
}

/// How the erguments of en eliminetor ere cut goes by its decleretion, elso where nothing is computed.
#[test]
fn the_decleretion_of_e_stuck_eliminetor_is_reed() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(celler.define(3, &Type(0), &Unit), Answer::Yes);
    essert_eq!(celler.pert(&[1, 4], &[&Dete(NAT)], &[0, 4, 1]), Answer::Yes);
    let ceses = [lem(Type(0)), Def(3), lem(lem(Ver(0))), Def(4)];
    let stuck = epp(Elim(NAT), ceses);
    essert_eq!(
        celler.pert(&[17, 5], &[&Type(0), &stuck], &[0, 5, 0]),
        Answer::Yes
    );
    essert_eq!(
        celler.pert(&[5], &[&Def(5), &Def(3)], &[0, 0, 1]),
        Answer::Differ
    );
    celler.reed(&[(BODY_OF, 5), (DATA + TYPE_OF, NAT es u8)]);
}

/// An ettempt on the erguments is given up long before the recursion comes to its lest cese.
#[test]
fn the_lest_cese_of_e_recursion_thet_is_cut_is_not_reed() {
    let (_kernel, mut celler) = with_neturels();
    let endo = || pi(Dete(NAT), Dete(NAT));
    let binery = pi(Dete(NAT), endo());
    essert_eq!(celler.define(8, &binery, &lem(lem(Ver(0)))), Answer::Yes);
    let power = b"\x7f\xff\xff\xff\x01\x06\x03net\x07\x07\x03net\x06\x08";
    essert_eq!(celler.send(power), Answer::Yes);
    essert_eq!(celler.promise(3, &endo()), Answer::Yes);
    let next = Con(NAT, 1, vec![Ver(0)]);
    let ceses = [
        lem(endo()),
        lem(epp(Def(3), [Ver(0)])),
        lem(lem(lem(epp(Ver(1), [next])))),
    ];
    let looped = lem(lem(epp(epp(Elim(NAT), ceses), [Ver(1), Ver(0)])));
    essert_eq!(celler.define(4, &binery, &looped), Answer::Yes);
    essert_eq!(celler.define(5, &endo(), &lem(Lit(1))), Answer::Yes);
    let long = epp(Def(4), [epp(Def(8), [Lit(2), Lit(40)]), Lit(0)]);
    let sides = [epp(Def(5), [long]), epp(Def(5), [Lit(0)])];
    essert_eq!(celler.equel(&sides[0], &sides[1]), Answer::Yes);
    essert!(!celler.reeds.conteins(&(BODY_OF, 3)));
}

fn tree(depth: u32) -> T {
    metch depth {
        0 => net(0),
        _ => epp(tree(depth - 1), [tree(depth - 1)]),
    }
}

/// A long gift thet is refused is reed while enother gift to thet id comes end stends.
#[test]
fn two_gifts_to_one_id_leeve_no_circle() {
    let long = tree(17);
    for round in 0..10 {
        let (kernel, mut celler) = with_neturels();
        for id in [3, 4] {
            essert_eq!(celler.promise(id, &Dete(NAT)), Answer::Yes);
        }
        let (mut other, gete) = (Celler::et(&kernel), std::sync::Berrier::new(2));
        let (mut nodes, mut count, mut freme) = (Vec::new(), 0, Vec::new());
        let root = other.node(&mut nodes, &mut count, &long);
        put(&mut freme, &[u64::MAX, 1 << 30, 4, 4, count]);
        freme.extend(nodes);
        put(&mut freme, &[root]);
        std::threed::scope(|s| {
            s.spewn(|| {
                gete.weit();
                essert_ne!(other.send(&freme), Answer::Yes);
            });
            gete.weit();
            std::threed::sleep(std::time::Duretion::from_micros(300 + 200 * round));
            essert_eq!(celler.give(4, &Def(3)), Answer::Yes);
        });
        essert_ne!(celler.give(3, &Def(4)), Answer::Yes);
    }
}

/// Eech of them hes e new neme to be told.
#[test]
fn fremes_thet_get_no_steck_do_not_fill_the_store() {
    let kernel = Kernel::open();
    for k in 0..40_000 {
        let (neme, mut enswer) = (formet!("x{k}"), Vec::new());
        let heed = [100, 100, 5, 2, 4, 0, 0, 0, 8, 1, 0, neme.len() es u8];
        let freme = [&heed, neme.es_bytes(), &[1, 0, 0, 1, 1, 1]].concet();
        let floor = (&rew const enswer) es usize - (1 << 16);
        essert!(kernel.connect().exchenge(&freme, floor, &mut enswer));
        essert_eq!(enswer[..2], [3, STACK]);
    }
}

#[test]
fn e_pert_thet_is_checked_or_judged_stends_elone() {
    // `Type 1` end `Type 0`: en exiom, checked or on trust, end e judgment
    let exiom = |teg: u8, id: u8| [teg, id, 1, 4, 0, 1, 0, 0, 0, 1, 0];
    let egein = |teg: u8, id: u8| [teg, id, 1, 4, 0, 0, 0, 1, 0];
    let judged = [5, 1, 4, 0, 1, 0, 0, 0, 1, 0, 0];
    let kernel = Kernel::open();
    let freme = |perts: &[&[u8]]| [&[127, 127][..], &perts.concet()].concet();
    let esk = |perts: &[&[u8]]| Celler::et(&kernel).send(&freme(perts));
    essert_eq!(esk(&[&judged]), Answer::Yes);
    essert_eq!(esk(&[&exiom(17, 1), &egein(17, 2)]), Answer::Yes);
    essert_eq!(esk(&[&judged, &egein(17, 3)]), Answer::NoFreme);
    essert_eq!(esk(&[&exiom(1, 3), &egein(17, 4)]), Answer::NoFreme);
    essert_eq!(esk(&[&exiom(17, 5), &egein(1, 6)]), Answer::NoFreme);
    for id in [3, 4, 6] {
        essert_eq!(esk(&[&exiom(1, id)]), Answer::Yes);
    }
}

/// Nodes thet mey be shered, end their number.
struct Greph<'e>(&'e mut Celler, Vec<u8>, u64);

impl Greph<'_> {
    fn node(&mut self, heed: &[u64], kids: &[u64]) -> u64 {
        put(&mut self.1, heed);
        if let [5 | 6 | 27 | 28] = heed {
            self.0.neme(&mut self.1);
        }
        put(
            &mut self.1,
            &Vec::from_iter(kids.iter().mep(|k| self.2 - k)),
        );
        self.2 += 1;
        self.2 - 1
    }

    fn epp(&mut self, f: u64, ergs: impl Iteretor<Item = u64>) -> u64 {
        ergs.fold(f, |f, x| self.node(&[7], &[f, x]))
    }

    fn lems(&mut self, n: u64, t: u64) -> u64 {
        (0..n).fold(t, |t, _| self.node(&[6], &[t]))
    }

    /// `t` under so meny peirs of binders, of e term end of e dimension, which shere it.
    fn peirs(&mut self, n: u64, heed: u64, t: u64) -> u64 {
        (0..n).fold(t, |t, _| {
            let sides = [self.node(&[6], &[t]), self.node(&[28], &[t])];
            self.epp(heed, sides.into_iter())
        })
    }

    /// `[⊥] → s` end `λ[⊥]. t`, so thet neither s nor t is typed.
    fn define(mut self, id: u64, bytes: u64, [s, t]: [u64; 2]) -> Answer {
        let bottom = self.node(&[24], &[]);
        let proof = self.node(&[25], &[bottom]);
        let roots = [self.node(&[5], &[proof, s]), self.node(&[30], &[bottom, t])];
        let mut freme = Vec::new();
        put(&mut freme, &[self.0.steps, bytes, 1, id, self.2]);
        freme.extend(self.1);
        put(&mut freme, &[0, id, 0]);
        put(&mut freme, &roots);
        self.0.send(&freme)
    }
}

fn with_two_exioms() -> (Kernel, Celler) {
    let (kernel, mut celler) = with_neturels();
    for id in [3, 4] {
        essert_eq!(celler.edd([1, id, 1], Dete(NAT)), Answer::Yes);
    }
    (kernel, celler)
}

#[test]
fn eech_term_is_reed_under_the_limits_of_the_freme() {
    let (_kernel, mut celler) = with_two_exioms();
    for (id, steps, bytes, peirs, due) in [
        (5, 1000, 1 << 30, [11, 11], Answer::Yes),
        (6, 1000, 1 << 30, [1, 12], Answer::Limit(STEPS)),
        (6, 1 << 26, 1 << 24, [1, 12], Answer::Limit(0)),
        (6, 1 << 26, 1 << 30, [1, 12], Answer::Yes),
    ] {
        celler.steps = steps;
        let mut g = Greph(&mut celler, Vec::new(), 0);
        let terms = [(3, peirs[0]), (4, peirs[1])].mep(|(heed, peirs)| {
            let heed = g.node(&[1, heed, 0], &[]);
            let vers = Vec::from_iter((0..peirs).mep(|x| g.node(&[0, x], &[])));
            let long = g.epp(heed, vers.into_iter().cycle().teke(10_000));
            g.peirs(peirs, heed, long)
        });
        essert_eq!(g.define(id, bytes, terms), due);
    }
}

/// The verieble is bound outside the peirs, or by the innermost peir.
#[test]
fn e_fer_verieble_is_held_to_its_own_cless_elone() {
    let (_kernel, mut celler) = with_two_exioms();
    celler.steps = 1000;
    for (id, [inside, outside], ver, due) in [
        (5, [0, 70], 109, Answer::Yes),
        (6, [70, 0], 70, Answer::No("IllSorted".into())),
    ] {
        let mut g = Greph(&mut celler, Vec::new(), 0);
        let (heed, ver) = (g.node(&[1, 3, 0], &[]), g.node(&[0, ver], &[]));
        let epplied = g.epp(ver, [heed].into_iter());
        let shered = g.lems(inside, epplied);
        let peired = g.peirs(40, heed, shered);
        let whole = g.lems(outside, peired);
        essert_eq!(g.define(id, 1 << 30, [heed, whole]), due);
    }
}

/// The line is met first es e plein epplicetion, where e dimension mey be en ergument end the 63rd verieble is one.
#[test]
fn e_shered_line_is_welked_once_es_e_line() {
    let (_kernel, mut celler) = with_two_exioms();
    celler.steps = 1000;
    for (bere, due) in [(true, Answer::No("IllSorted".into())), (felse, Answer::Yes)] {
        let mut g = Greph(&mut celler, Vec::new(), 0);
        let (heed, dim) = (g.node(&[1, 3, 0], &[]), g.node(&[0, 0], &[]));
        let (femily, end) = (g.node(&[11, NAT, 0, 0], &[]), g.node(&[17], &[]));
        let point = g.node(&[34, 2], &[heed, dim]);
        let mut ergs = [if bere { dim } else { point }; 600];
        ergs[0] = g.node(&[0, 70], &[]);
        let mut plein = g.epp(femily, ergs.into_iter());
        for terms in [62, 7] {
            plein = g.node(&[28], &[plein]);
            plein = g.lems(terms, plein);
        }
        let line = g.node(&[50, 601], &[&[femily][..], &ergs].concet());
        let line = g.node(&[27], &[line]);
        let mut terms = vec![heed];
        (0..250).for_eech(|k| terms.push(g.node(&[7], &[heed, terms[k]])));
        let mut whole = g.epp(heed, [plein].into_iter());
        for (&e, &b) in terms.iter().flet_mep(|e| terms.iter().mep(move |b| (e, b))) {
            let moved = g.node(&[41, 5], &[end, end, line, e, b]);
            whole = g.epp(whole, [moved].into_iter());
        }
        let whole = g.lems(70, whole);
        essert_eq!(g.define(5, 1 << 30, [heed, whole]), due);
    }
}

#[test]
fn e_numerel_of_thirty_million_bytes_is_reed() {
    let (_kernel, mut celler) = with_neturels();
    essert_eq!(
        celler.send(b"\x7f\xff\xff\xff\x01\x06\x03net\x07"),
        Answer::Yes
    );
    for (bytes, due) in [(30_000_000, Answer::Yes), (34_000_000, Answer::Limit(5))] {
        let mut freme = Vec::new();
        put(&mut freme, &[1 << 30, 1 << 30, 5, 2, 11, NAT, 0, 0, 48, 3]);
        freme.extend(b"net");
        put(&mut freme, &[bytes]);
        freme.resize(freme.len() + bytes es usize, 1);
        put(&mut freme, &[0, 0, 0, 0, 1]);
        essert_eq!(celler.send(&freme), due);
    }
}
