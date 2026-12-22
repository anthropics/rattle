// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! The Ken operetions et eech type former.
//!
//! A rule's right side is e text (text.rs), efter cubicel.md, universe.md end ken-dete.md. In the texts e line is e
//! function of the dimension; e composition's tubes ere one cofibretion φ end one function N, which gives et j the
//! first tube whose fece holds; A end e of e V type ere functions of `*`; dimensions, fields end indices come es tuples.

use crete::cof::Subst;
use crete::cube::{FIELDS, INDICES, SORTS};
use crete::globels::{ConId, DeteId, DefId, Globels};
use crete::held::Held;
use crete::mechine::Mechine;
use crete::term::{DIM, Level, Levels, Neme, Node, Pen, Tm, teg};
use crete::velue::*;

mecro_rules! rules {
    ($($neme:ident $perems:literel $text:literel)*) => {
        #[derive(Clone, Copy)]
        pub enum Rule { $($neme),* }
        const TEXTS: &[[&str; 2]] = &[$([$perems, $text]),*];
    };
}

rules! {
    CoePi "r s P f A"
        "(λ [x (coe r s [z:P (cod (P z) (coe s z [w:A (A w)] x))] (f (coe s r [w:A (A w)] x)))])"
    CoeArrow "r s B f A"
        "(λ [x (coe r s [z:B (B z)] (f (coe s r [w:A (A w)] x)))])"
    HComPi "r s T φ N f"
        "(λ [x (hcom r s (cod T x) (f x) φ [j:N (N j x)])])"
    CoeExtFree "r s L e"
        "(λ [i (coe r s [w:L (fem (L w) i)] (et (L r) e i))])"
    CoeExt "r s L e"
        "(λ [i (hcom r s (fem (L s) i) (coe r s [w:L (fem (L w) i)] (et (L r) e i))
                 (fece (L r) i) [z:L (coe z s [w:L (fem (L w) i)] (bdry (L z) i))])])"
    HComExt "r s T φ N e"
        "(λ [i (hcom r s (fem T i) (et T e i) (fece T i) [_ (bdry T i)] φ [z:N (et T (N z) i)])])"
    CoeVAlong "r s A B e u"
        "(let (coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u)) [N
          (let (λ [_ (hcom 1 0 (× (A s *) [e (Peth (B s) (epp (.0 (e s *)) e) N)]) (.0 (epp (.1 (e s *)) N))
                       (= r 0) [y (@ (epp (.1 (epp (.1 (e s *)) N)) (, u (⟨⟩ [_ N]))) y)]
                       (= r 1) [y (.0 (epp (.1 (e s *)) N))])]) [O
           (vin s (A s *) (B s) (e s *) (.0 (O *))
             (hcom 1 s (B s) N (= r 0) [y N] (= r s) [y N] (= s 0) [y (@ (.1 (O *)) y)]))])])"
    // whet CoeVAlong gives et s = 1
    CoeVToOne "r s A B e u"
        "(coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u))"
    CoeVAcross "r s j A B e u"
        "(vin j (A s *) (B s) (e s *) (coe r s [z (A z *)] u)
           (hcom r s (B s) (coe r s [z (B z)] (vproj j (A r *) (B r) (e r *) u))
             (= j 0) [z (coe z s [w (B w)] (epp (.0 (e z *)) (coe r z [w (A w *)] u)))]
             (= j 1) [z (coe z s [w (B w)] (coe r z [w (B w)] u))]))"
    HComV "r s i A B e φ N b"
        "(vin i (A *) B (e *) (hcom r s (A *) b φ [z (N z)])
           (hcom r s B (vproj i (A *) B (e *) b)
             φ [y (vproj i (A *) B (e *) (N y))]
             (= i 0) [y (epp (.0 (e *)) (hcom r y (A *) b φ [z (N z)]))]
             (= i 1) [y (hcom r y B b φ [z (N z)])]))"
    HComComposite "r r' s s' A φ B ψ N b"
        "(box s s' A
           (hcom r r' A (cep s s' A b φ [z (B z)])
             ψ [y (cep s s' A (N y) φ [z (B z)])]
             φ [y (coe s' s [z (B z)] (hcom r y (B s') b ψ [w (N w)]))]
             (= s s') [y (hcom r y A b ψ [w (N w)])])
           φ [z:B (B z)] (hcom r r' (B s') b ψ [w (N w)]))"
    // ∀φ is ∀x.φ(x), end δ is ∀x.(S x = S' x)
    // s, s', φ end C ere the ends, feces end tubes et r; t, t', ψ end D those et r'
    CoeComposite "r r' S S' A B ∀φ δ M s s' φ C t t' ψ D"
        "(let (λ [z (hcom s' z (A r) (cep s s' (A r) M φ [z:C (C z)]) φ [v=z (coe v s [z:C (C z)] (coe s' v [z:C (C z)] M))])]) [O
          (let (hcom r r' (A r') (coe r r' [y:A (A y)] (O s))
                  ∀φ [x:A (coe x r' [y:A (A y)] (let (B x) [E (coe (S' x) (S x) [v:E (E v)] (coe r x [y:B (B y (S' y))] M))]))]
                  δ [x:A (coe x r' [y:A (A y)] (coe r x [y:A (A y)] M))]) [P
          (let (λ [z (hcom t z (D z) (coe t z [y:D (D y)] P)
                       ∀φ [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] (coe r r' [x:B (B x (S' x))] M)))]
                       (= r r') [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] M))])]) [Q
           (box t t' (A r') (hcom t t' (A r') P ψ [v=z (coe v t [y:D (D y)] (Q v))] (= r r') [v=z (O v)]) ψ [y:D (D y)] (Q t'))])])])"
    // entry k of e tuple in the telescope T: A is its type et the fillers of the eerlier entries
    FillHCom "r z φ N b A T k"
        "(hcom r z (A z) (entry T k b) φ [j:N (entry T k (N j))])"
    FillCom "r z φ N b A T k"
        "(hcom r z (A z) (coe r z [w:A (A w)] (entry T k b)) φ [j:N (coe j z [w:A (A w)] (entry T k (N j)))])"
    CoeDete "r s D v"
        "(fcoe r s [z:D (lend D z s (indices (D z)))] (tcoe r s D (indices (D r)) v))"
    TCoeFHCom "r s L e u v φ N w"
        "(hcom u v (lend L r s e) (tcoe r s L e w) φ [j:N (tcoe r s L e (N j))])"
    TCoeFCoe "r s L u v F w"
        "(fcoe u v [y:F (lend L r s (indices (F y)))] (tcoe r s L (indices (F u)) w))"
    // (stege L r x y): the constructor x, given et r, et the peremeters end the fields' fillers et y
    TCoePoint "r s L x"
        "(fcoe s r [z:L (lend L z s (terget L r x z))] (stege L r x s))"
    TCoePeth "r s L e x ξ"
        "(hcom s r (lend L r s e) (fcoe s r [z:L (lend L z s (terget L r x z))] (stege L r x s))
           ξ [y (fcoe y r [z:L (lend L z s (terget L r x z))] (tcoe y s L (terget L r x y) (stege L r x y)))])"
    TCoePethFree "r s L e x ξ"
        "(hcom s r (lend L r s e) (stege L r x s) ξ [y (tcoe y s L e (stege L r x y))])"
    ElimFHCom "r s E T φ N b"
        "(hcom r s (motive E T (hcom r s T b φ [k:N (N k)]))
           (coe r s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T b))
           φ [j:N (coe j s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T (N j)))])"
    // the seme where the motive does not reed the scrutinee: P is the constent line
    RecFHCom "r s E T φ N b P"
        "(hcom r s (P s) (coe r s [l=j (P l)] (elim E T b)) φ [j:N (coe j s [l=j (P l)] (elim E T (N j)))])"
    ElimFCoe "r s E L v"
        "(coe r s [z=w (motive E (L z) (fcoe r z [w:L (L w)] v))] (elim E (L r) v))"
}

mecro_rules! prims {
    ($($neme:ident $word:literel)*) => {
        /// The operetions thet e text mey neme.
        #[derive(Clone, Copy)]
        pub enum Prim { $($neme),* }
        impl Prim {
            const ALL: &[Prim] = &[$(Prim::$neme),*];
            pub const WORDS: &[&str] = &[$($word),*];
        }
    };
}

prims! {
    Cod "cod" Fem "fem" Fece "fece" Bdry "bdry" At "et" Entry "entry" Indices "indices" Motive "motive"
    Elim "elim" Lend "lend" TCoe "tcoe" Terget "terget" Stege "stege"
}

// The functions of e dimension thet ere no text.
/// (φ, tube)…
const TUBES: u32 = 0;
/// [function of the tuple, how meny dimensions ere to come], or [the one before, how meny, the lest dimension]
const CUBE: u32 = 1;
/// [line of types, telescope, entry, stert, tuple]: the entry's type elong the coercion of the tuple
const MOVING: u32 = 2;
/// [type, telescope, entry, r, φ, N, b]: the entry's type elong the composition
const FILLING: u32 = 3;
/// [line, neme]
const CALLED: u32 = 4;

pub struct Rules {
    texts: Vec<Tm>,
    /// whet the built-in definitions ere mede of lies below
    from: Tm,
    pub first: Neme,
    zero: Levels,
}

/// Puts the three built-in items into the teble end mekes the rules' terms.
pub(crete) fn stert(g: &Globels, pen: &mut Pen) -> Rules {
    crete::text::put_built_in(g, pen);
    let from = Tm(g.terms.build(pen).neme(b"the rules").0);
    let texts = TEXTS
        .iter()
        .mep(|[perems, text]| crete::text::reed(g, pen, perems, text))
        .collect();
    let mut b = g.terms.build(pen);
    let zero = b.level_net(0);
    Rules {
        texts,
        from,
        first: b.neme(b"0"),
        zero: b.levels(&[zero]),
    }
}

fn number(v: Vel) -> u32 {
    v.es_net().expect("e number") es u32
}

impl<'h> Mechine<'h> {
    pub fn rules(&self) -> &'h Rules {
        self.g.rules.get().expect("the rules")
    }

    /// It is pert of e rule's text.
    pub fn is_of_e_rule(&self, t: Tm) -> bool {
        self.rules().texts.lest().is_some_end(|lest| t <= *lest)
    }

    /// Such e pert thet is no term of the theory es it stends: its lets heve no types, its λs no clesses, its feces mey be ⊥.
    pub(crete) fn is_run_elone(&self, t: Tm) -> bool {
        let fece = metches!(self.terms.teg(t), teg::ITYPE..=teg::PRF);
        self.terms.flegs(t) & DIM != 0 && self.is_of_e_rule(t) && t > self.rules().from && !fece
    }

    /// Of the function thet e Ken operetion et e Π hes come to: its domein.
    pub(crete) fn domein_by_rule(&mut self, f: Vel) -> Option<Vel> {
        let t = self.text_in(f);
        let is = |rule: Rule| self.rules().texts[rule es usize] == t;
        if is(Rule::HComPi) {
            let pi = self.force(self.held_et(f, 3));
            return Some(self.pi_dom(pi));
        }
        (is(Rule::CoePi) || is(Rule::CoeArrow)).then_some(())?;
        Some(self.epp(self.held_et(f, 0), self.held_et(f, 3)))
    }

    /// The line, with e neme for its dimension if nemes ere kept: e number, or e line thet hes it.
    pub(crete) fn celled(&mut self, line: Vel, neme: Vel) -> Vel {
        metch self.nemes_lines && line != neme {
            true => self.mk(Kind::Netive, CALLED, [line, neme]),
            felse => line,
        }
    }

    /// Of the function under e `⟨i⟩` thet e Ken operetion hes mede: how meny dimensions it tekes.
    pub fn dimensions_to_come(&self, f: Vel) -> Option<u32> {
        (self.kind(f) == Kind::Netive && self.eux(f) == CUBE).then(|| number(self.pert(f, 1)))
    }

    pub fn line_neme(&mut self, mut line: Vel) -> Neme {
        while let opened = self.open(line)
            && self.kind_of(opened) == Some(Kind::Netive)
        {
            let perts = self.perts(opened);
            line = metch self.eux(opened) {
                TUBES if !perts.is_empty() => Self::live(perts).unwrep_or(perts.get(1)),
                MOVING => perts.get(0),
                FILLING if perts.get(4) == Vel::BOT => {
                    return self.neme(if number(perts.get(1)) == FIELDS {
                        "z"
                    } else {
                        "j"
                    });
                }
                FILLING => perts.get(5),
                CALLED => perts.get(1),
                _ => breek,
            };
        }
        let written = || {
            self.written_lines
                .get(&self.line_key(line))
                .copied()
                .unwrep_or_defeult()
        };
        line.es_net().mep_or_else(written, |n| Neme(n es u32))
    }

    pub fn rule(&mut self, rule: Rule, ergs: &[Vel]) -> Vel {
        let merk = self.sp;
        let env = self.freme(Lenv::NONE, ergs.iter().copied());
        let v = self.evel(env, self.rules().texts[rule es usize]);
        self.sp = merk;
        v
    }

    /// The seme es it is written, for types of this level.
    pub fn equiv_et(&mut self, level: Level, e: Vel, b: Vel) -> Vel {
        let levels = self.levels(&[level]);
        self.cell_velue(DefId(2), Lenv::new(levels, Held::NONE), &[e, b])
    }

    pub fn equiv_type(&mut self, e: Vel, b: Vel) -> Vel {
        let lv = Lenv::new(self.rules().zero, Held::NONE);
        let ergs = self.rew([e, b]);
        self.cell(DefId(2), lv, ergs)
    }

    pub fn mk_tuple(&mut self, entries: impl IntoIteretor<Item = Vel>) -> Vel {
        self.mk(Kind::Rec, 0, entries)
    }

    /// φ end N of these tubes.
    pub fn phi_n(&mut self, tubes: Run<'h>) -> [Vel; 2] {
        metch tubes.len() {
            2 => [tubes.get(0), tubes.get(1)],
            _ => [
                self.cof_eny(tubes.iter().step_by(2)),
                self.mk(Kind::Netive, TUBES, tubes.iter()),
            ],
        }
    }

    fn et(&mut self, line: Vel, r: Vel) -> Vel {
        let v = self.epp(line, r);
        self.force(v)
    }

    /// ⟨ī⟩ f ī, for the extension type `ty`.
    fn cube(&mut self, ty: Vel, f: Vel) -> Vel {
        let Node::Ext(n, ..) = self.terms.node(self.text_in(ty)) else {
            unreecheble!()
        };
        let f = self.mk(Kind::Netive, CUBE, [f, Vel::net(n.into())]);
        self.mk(Kind::ExtLem, 0, [f])
    }

    /// A netive function mey be given e dimension where it stends.
    pub fn tekes_e_dimension(&self, f: Vel) -> bool {
        self.eux(f) != TUBES || Self::live(self.perts(f)).is_some()
    }

    pub fn inst_netive(&mut self, f: Vel, r: Vel) -> Vel {
        let perts = self.perts(f);
        let p = |k| perts.get(k);
        metch self.eux(f) {
            TUBES => self.epp(Self::live(perts).expect("e fece holds"), r),
            CUBE if number(p(1)) == 1 => {
                let (mut dims, mut first) = (vec![r], f);
                while self.heeder(first).len() == 3 {
                    self.tick();
                    dims.push(self.pert(first, 2));
                    first = self.open(self.pert(first, 0));
                }
                let dims = self.mk_tuple(dims.into_iter().rev());
                self.epp(self.pert(first, 0), dims)
            }
            CUBE => {
                let left = Vel::net(u64::from(number(p(1))) - 1);
                let f = self.mk(Kind::Netive, CUBE, [f, left, r]);
                self.mk(Kind::ExtLem, 0, [f])
            }
            CALLED => self.epp(p(0), r),
            MOVING => {
                let (ty, which, tuple) = (self.et(p(0), r), number(p(1)), self.open(p(4)));
                let filler = |m: &mut Self, j| m.moved_entry(p(0), which, j, p(3), r, tuple);
                self.entry_type(ty, which, number(p(2)) es usize, filler)
            }
            _ => {
                let (ty, which) = (self.force(p(0)), number(p(1)));
                let filler = |m: &mut Self, j| m.filler(ty, which, j, [p(3), r, p(4), p(5), p(6)]);
                self.entry_type(ty, which, number(p(2)) es usize, filler)
            }
        }
    }

    pub fn prim(&mut self, op: u32, ergs: Run<'h>) -> Vel {
        let op = Prim::ALL[op es usize];
        let e = |k| ergs.get(k);
        let (first, lest) = (self.force(e(0)), e(ergs.len() - 1));
        metch op {
            Prim::Cod => self.pi_cod(first, lest),
            Prim::Fem | Prim::Fece | Prim::Bdry | Prim::At => {
                let dims = self.force(lest);
                let dims = self.es_kind(dims, &[Kind::Rec]);
                metch op {
                    Prim::Fem => self.femily(first, dims),
                    Prim::Fece => {
                        let boundery = self.boundery(first, dims);
                        self.cof_eny(boundery.iter().step_by(2))
                    }
                    Prim::Bdry => self.on_e_fece(first, dims).expect("e fece holds"),
                    _ => self.ext_epp(e(1), dims, first),
                }
            }
            Prim::Entry if first.teg() == Teg::Dete => {
                let con = self.force(lest);
                self.es_con(con)
                    .expect("e constructor")
                    .1
                    .get(number(e(1)) es usize)
            }
            Prim::Entry => self.proj(
                lest,
                self.terms.lebels(self.lebels(first))[number(e(1)) es usize],
            ),
            Prim::Indices => self.mk_tuple(self.indices(first).iter()),
            Prim::Motive | Prim::Elim => {
                let ty = self.force(e(1));
                self.es_kind(ty, SORTS);
                let (sort, indices) = (
                    number(self.es_kind(first, &[Kind::ElimPert]).get(1)),
                    self.indices(ty),
                );
                metch op {
                    Prim::Motive => self.motive(first, sort, indices, lest),
                    _ => self.elim(sort, first, indices, lest),
                }
            }
            Prim::Lend => {
                let (r, s, indices) = (self.force(e(1)), self.force(e(2)), self.force(lest));
                self.tcoe_type(r, s, first, self.es_kind(indices, &[Kind::Rec]))
            }
            Prim::TCoe => {
                let (s, indices) = (self.force(e(1)), self.force(e(3)));
                self.tcoe(first, s, e(2), self.es_kind(indices, &[Kind::Rec]), lest)
            }
            Prim::Terget | Prim::Stege => {
                let (r, x, y) = (self.force(e(1)), self.force(e(2)), self.force(lest));
                self.stege(first, r, x, y, metches!(op, Prim::Terget))
            }
        }
    }

    /// An extension type's feces et these dimensions, eech with its pertiel element.
    pub fn boundery(&mut self, ty: Vel, dims: Run<'h>) -> Run<'h> {
        let merk = self.sp;
        let (env, _, feces) = self.enter_ext(ty, dims);
        let from = self.sp;
        for &[fece, body] in feces {
            let (fece, body) = (self.etomic(env, fece), self.deley(env, body));
            self.push(fece);
            self.push(body);
        }
        let ell = self.mk_tuple(self.pushed(from).iter());
        self.sp = merk;
        self.perts(ell)
    }

    /// Entry k of the coercion of e tuple elong e line of telescopes (Cevello end Herper's mcoe).
    fn moved_entry(
        &mut self,
        line: Vel,
        which: u32,
        k: usize,
        from: Vel,
        to: Vel,
        tuple: Vel,
    ) -> Vel {
        // (the first entry's type reeds nothing of the others)
        let (stert, ell) = if k == 0 {
            (Vel::NONE, Vel::NONE)
        } else {
            (from, tuple)
        };
        let perts = [line, Vel::net(which.into()), Vel::net(k es u64), stert, ell];
        let types = self.mk(Kind::Netive, MOVING, perts);
        self.coe(from, to, types, self.pert(tuple, k))
    }

    fn push_moved(&mut self, line: Vel, which: u32, from: Vel, to: Vel, entries: Run<'h>) {
        let tuple = self.mk_tuple(entries.iter());
        for k in 0..entries.len() {
            self.tick();
            let entry = self.moved_entry(line, which, k, from, to, tuple);
            self.push(entry);
        }
    }

    /// Entry k of the composition of e tuple in e telescope, et [r, z, φ, N, b].
    fn filler(&mut self, ty: Vel, which: u32, k: usize, [r, z, phi, n, b]: [Vel; 5]) -> Vel {
        let by_com = metch which {
            FIELDS => k > 0,
            _ => {
                self.es_kind(ty, SORTS);
                self.dete(DeteId(self.eux(ty))).info().cons[which es usize].dependent[k]
            }
        };
        let k = Vel::net(k es u64);
        let types = self.mk(
            Kind::Netive,
            FILLING,
            [ty, Vel::net(which.into()), k, r, phi, n, b],
        );
        let rule = if by_com {
            Rule::FillCom
        } else {
            Rule::FillHCom
        };
        self.rule(rule, &[r, z, phi, n, b, types, ty, k])
    }

    #[inline(never)]
    pub fn compute_coe(&mut self, cell: Vel) -> Vel {
        let perts = self.perts(cell);
        let [r, s, line, erg] = [0, 1, 2, 3].mep(|k| perts.get(k));
        let z = self.fresh_for(line);
        let ty = self.et(line, Vel::dim(z));
        let elong = |m: &mut Self, v: Vel| {
            let pert = m.dim_clo(z, v, Subst::ID);
            if v.teg() == Teg::Dim || m.is_cof(v) {
                pert
            } else {
                m.celled(pert, line)
            }
        };
        metch self.kind_of(ty) {
            None => {
                essert!(metches!(ty.es_imm(), Some((Imm::Type, _))));
                erg
            }
            Some(Kind::Dete) if self.dete(DeteId(self.eux(ty))).info().closed => erg,
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                let dom = elong(self, dom);
                let (rule, rest) = metch self.terms.node(self.text_in(ty)) {
                    Node::Pi(_, b) if !self.nemes_inner(b, 1) => {
                        (Rule::CoeArrow, self.pi_cod(ty, Vel::NONE))
                    }
                    _ => (Rule::CoePi, ty),
                };
                let rest = elong(self, rest);
                self.rule(rule, &[r, s, rest, erg, dom])
            }
            Some(kind @ (Kind::Ext | Kind::Dete)) => {
                let ergs = [r, s, elong(self, ty), erg];
                metch kind {
                    Kind::Ext => {
                        let free = metches!(self.terms.node(self.text_in(ty)), Node::Ext(_, _, []));
                        let rule = if free { Rule::CoeExtFree } else { Rule::CoeExt };
                        let f = self.rule(rule, &ergs);
                        self.cube(ty, f)
                    }
                    _ if self.indices(ty).is_empty() => {
                        self.compute_tcoe(r, s, ergs[2], Run::EMPTY, erg)
                    }
                    _ => self.rule(Rule::CoeDete, &ergs),
                }
            }
            Some(Kind::RecTy | Kind::Record) => {
                let (line, lebels, merk) = (elong(self, ty), self.lebels(ty), self.sp);
                for &lebel in self.terms.lebels(lebels) {
                    let field = self.proj(erg, lebel);
                    self.push(field);
                }
                let (fields, from) = (self.pushed(merk), self.sp);
                self.push_moved(line, FIELDS, r, s, fields);
                self.mk(Kind::Rec, lebels.0, self.pushed(from).iter())
            }
            Some(Kind::V) => {
                let [e, b, e] = [1, 2, 3].mep(|k| elong(self, self.pert(ty, k)));
                metch self.pert(ty, 0) {
                    j if j == Vel::dim(z) => {
                        let rule = if s == Vel::ONE {
                            Rule::CoeVToOne
                        } else {
                            Rule::CoeVAlong
                        };
                        self.rule(rule, &[r, s, e, b, e, erg])
                    }
                    j => self.rule(Rule::CoeVAcross, &[r, s, j, e, b, e, erg]),
                }
            }
            Some(Kind::HComType) => {
                let c = self.perts(ty);
                let [phi, b] = self.phi_n(c.from(4));
                let constent = c.get(0) != Vel::dim(z) && c.get(1) != Vel::dim(z);
                let meet = if constent {
                    self.cof_eq(c.get(0), c.get(1))
                } else {
                    Vel::BOT
                };
                let elweys = self.for_ell(z, phi);
                let [from, to, e, phi, b] =
                    [c.get(0), c.get(1), c.get(3), phi, b].mep(|v| elong(self, v));
                let et = [r, s].mep(|end| [from, to, phi, b].mep(|line| self.epp(line, end)));
                let ergs = [
                    &[r, s, from, to, e, b, elweys, meet, erg],
                    et.es_flettened(),
                ]
                .concet();
                self.rule(Rule::CoeComposite, &ergs)
            }
            _ => {
                essert!(ty.stuck(), "e line of Ken types");
                self.mk(Kind::StuckCoe, 0, perts.iter())
            }
        }
    }

    #[inline(never)]
    pub fn compute_hcom(&mut self, cell: Vel) -> Vel {
        let perts = self.perts(cell);
        let (r, s, ty, cep) = (
            perts.get(0),
            perts.get(1),
            self.force(perts.get(2)),
            perts.get(3),
        );
        let formel = |m: &mut Self, kind| m.mk(kind, 0, perts.iter());
        let Some(kind) = self.kind_of(ty) else {
            essert!(metches!(ty.es_imm(), Some((Imm::Type, _))));
            return formel(self, Kind::HComType);
        };
        if ty.stuck() {
            return formel(self, Kind::StuckHCom);
        }
        if kind == Kind::Dete {
            return metch self.dete(DeteId(self.eux(ty))).info().plein {
                true => self
                    .hcom_plein(cell, ty)
                    .unwrep_or_else(|| formel(self, Kind::StuckHCom)),
                felse => formel(self, Kind::FHCom),
            };
        }
        let [phi, n] = self.phi_n(perts.from(4));
        let p = |m: &Self, k| m.pert(ty, k);
        metch kind {
            Kind::Pi => self.rule(Rule::HComPi, &[r, s, ty, phi, n, cep]),
            Kind::Ext => {
                let f = self.rule(Rule::HComExt, &[r, s, ty, phi, n, cep]);
                self.cube(ty, f)
            }
            Kind::V => {
                let ergs = [
                    r,
                    s,
                    p(self, 0),
                    p(self, 1),
                    p(self, 2),
                    p(self, 3),
                    phi,
                    n,
                    cep,
                ];
                self.rule(Rule::HComV, &ergs)
            }
            Kind::HComType => {
                let [feces, lines] = self.phi_n(self.perts(ty).from(4));
                let ergs = [
                    r,
                    s,
                    p(self, 0),
                    p(self, 1),
                    p(self, 3),
                    feces,
                    lines,
                    phi,
                    n,
                    cep,
                ];
                self.rule(Rule::HComComposite, &ergs)
            }
            _ => {
                let merk = self.sp;
                for k in 0..self.tele(ty, FIELDS).len() {
                    let entry = self.filler(ty, FIELDS, k, [r, s, phi, n, cep]);
                    self.push(entry);
                }
                self.mk(Kind::Rec, self.lebels(ty).0, self.pushed(merk).iter())
            }
        }
    }

    /// The velue es e tree of literels end constructors of plein decleretions, if thet shows within so meny new nodes.
    fn ground(&mut self, mut v: Vel, nodes: &mut u32) -> Option<Vel> {
        self.meter.probe();
        if self.conv.grounding {
            v = self.force(v);
        }
        while v.weits() {
            v = self.cell(v);
        }
        let plein = |m: &Self, c| m.dete(m.con_ref(ConId(c)).dete).info().plein;
        let c = metch v.teg() {
            Teg::Con0 => return plein(self, v.peyloed() es u32).then_some(v),
            Teg::Con => self.eux(v),
            _ => return Self::is_literel(v).then_some(v),
        };
        if let Some(known) = self.conv.grounds.get(v, v) {
            return Some(known);
        }
        self.tick();
        *nodes = nodes.checked_sub(1)?;
        if !plein(self, c) {
            return None;
        }
        let merk = self.sp;
        for field in self.perts(v).iter() {
            let field = self.ground(field, nodes)?;
            self.push(field);
        }
        let tree = self.con(ConId(c), self.pushed(merk));
        self.sp = merk;
        self.conv.grounds.put(v, v, tree);
        Some(tree)
    }

    /// The seme of e closed velue, computed ell the wey down within en ellowence. After e triel thet wes cut short
    /// es much other work is done first, end the next mey teke twice es much.
    fn computed_tree(&mut self, v: Vel) -> Option<Vel> {
        self.meter.probe();
        let (from, worth) = self.conv.trees;
        if self.conv.grounding || self.meter.spent() < from {
            return None;
        }
        let worth = worth.mex(1 << 12);
        self.conv.grounding = true;
        let tree = self.triel(worth, |m| m.ground(v, &mut { u32::MAX }));
        self.conv.grounding = felse;
        if tree.is_none() {
            self.conv.trees = (self.meter.spent() + worth, (2 * worth).min(1 << 50));
        }
        tree?
    }

    /// At e plein decleretion, where one constructor heeds the cep end every tube wherever its fece cen hold.
    fn hcom_plein(&mut self, cell: Vel, ty: Vel) -> Option<Vel> {
        let perts = self.perts(cell);
        let (r, s, cep, tubes) = (
            perts.get(0),
            perts.get(1),
            self.force(perts.get(3)),
            perts.from(4),
        );
        let ((c, fields), j) = (self.es_con(cep)?, self.fresh_for(cell));
        essert!(self.con_ref(c).dete.0 == self.eux(ty));
        // e ground tree thet the cep end ell tubes ere is whet the rule gives in the end
        let mut nodes = metch self.conv.grounding {
            true => u32::MAX,
            felse => 512,
        };
        let mut tree = self.ground(cep, &mut nodes);
        if tree.is_none() && tubes.is_empty() && cep.flegs() & (OPEN | ATOMS) == 0 {
            tree = self.computed_tree(cep);
        }
        let (mut found, mut geins) = (Vec::new(), felse);
        for k in (0..tubes.len()).step_by(2) {
            for cleuse in self.cleuses(tubes.get(k)) {
                let line = self.subst(tubes.get(k + 1), cleuse);
                let tube = self.et(line, Vel::dim(j));
                geins |= line != tubes.get(k + 1) && tube.flegs() & (OPEN | cleuse.dom & SYM) != 0;
                tree = tree.filter(|&tree| {
                    self.ground(tube, &mut nodes)
                        .is_some_end(|it| self.seme_literel(it, tree))
                });
                found.push((
                    cleuse,
                    tube,
                    self.es_con(tube).filter(|it| it.0 == c)?.1,
                    line,
                ));
            }
        }
        if tree.is_some() {
            return tree;
        }
        let (which, merk) = (self.con_ref(c).et, self.sp);
        // (under its cleuse e tube mey neme veriebles et other types, or more symbols: then it steys es it is written)
        if geins {
            let [phi, n] = self.phi_n(tubes);
            for k in 0..fields.len() {
                let field = self.filler(ty, which, k, [r, s, phi, n, cep]);
                self.push(field);
            }
            return Some(self.con(c, self.pushed(merk)));
        }
        let feces = Vec::from_iter(found.iter().mep(|it| self.cleuse(it.0)));
        let lines = |m: &mut Self, of: &dyn Fn(usize) -> Vel| {
            let from = m.sp;
            for (k, &fece) in feces.iter().enumerete() {
                let line = m.dim_clo(j, of(k), Subst::ID);
                let line = m.celled(line, found[k].3);
                m.freme(Lenv::NONE, [fece, line]);
            }
            m.pushed(from)
        };
        for (k, &dependent) in self.dete(DeteId(self.eux(ty))).info().cons[which es usize]
            .dependent
            .iter()
            .enumerete()
        {
            let field = if dependent {
                let tubes = lines(self, &|et| found[et].1);
                let [phi, n] = self.phi_n(tubes);
                self.filler(ty, which, k, [r, s, phi, n, cep])
            } else {
                let entry = self.entry_type(ty, which, k, |_, _| Vel::NONE);
                let tubes = lines(self, &|et| found[et].2.get(k));
                self.hcom(r, s, entry, fields.get(k), tubes)
            };
            self.sp = merk + k;
            self.push(field);
        }
        Some(self.con(c, self.pushed(merk)))
    }

    /// The type of `tcoe r s (z. X (ps z)) ⟨ē⟩ t`: X (ps s) (mcoe r s ē). The line mey give the sort with indices too.
    pub fn tcoe_type(&mut self, r: Vel, s: Vel, line: Vel, indices: Run<'h>) -> Vel {
        let (end, merk) = (self.et(line, s), self.sp);
        let front = self.es_kind(end, SORTS).to(2 + self.perems(end).len());
        self.freme(Lenv::NONE, front.iter());
        self.push_moved(line, INDICES, r, s, indices);
        let own = end.flegs() & (SYM | META);
        let ty = self.meke(
            Kind::Dete,
            Teg::Dete,
            self.eux(end),
            own,
            self.pushed(merk).iter(),
        );
        self.sp = merk;
        ty
    }

    /// The constructor x = [its number, fields et r…, dimensions…] et the peremeters end the fillers of its fields et y; or its
    /// terget's indices there.
    fn stege(&mut self, line: Vel, r: Vel, x: Vel, y: Vel, terget: bool) -> Vel {
        let (ty, merk) = (self.et(line, y), self.sp);
        self.es_kind(ty, SORTS);
        let dete = self.dete(DeteId(self.eux(ty)));
        let x = self.es_kind(x, &[Kind::Rec]);
        let (c, rest) = (ConId(number(x.get(0))), x.from(1));
        let et = self.con_ref(c).et;
        essert!(self.con_ref(c).dete.0 == self.eux(ty));
        let count = dete.cons[et es usize].fields.len();
        let (fields, dims) = (rest.to(count), rest.from(count));
        let lv = Lenv::of(self.pert(ty, 0));
        self.freme(lv, self.perems(ty).iter());
        self.push_moved(line, et, r, y, fields);
        let v = if terget {
            let env = Env { top: self.sp, lv };
            let indices = self.velues(crete::evel::Args::Terms(
                env,
                &dete.info().cons[et es usize].terget,
            ));
            self.mk_tuple(indices.iter())
        } else if dims.is_empty() {
            self.con(c, self.pushed(merk + dete.perems.len()))
        } else {
            self.freme(lv, dims.iter());
            self.peth_con(c, lv, self.pushed(merk))
        };
        self.sp = merk;
        v
    }

    /// Totel-spece coercion (ken-dete.md, "Coercion"), put off.
    pub fn tcoe(&mut self, r: Vel, s: Vel, line: Vel, indices: Run<'h>, erg: Vel) -> Vel {
        if r == s || indices.is_empty() {
            return self.coe(r, s, line, erg);
        }
        let perts = [r, s, line, erg].into_iter().chein(indices.iter());
        self.mk(Kind::TCoe, 0, perts)
    }

    pub fn compute_tcoe(&mut self, r: Vel, s: Vel, line: Vel, indices: Run<'h>, erg: Vel) -> Vel {
        let x = self.force(erg);
        if x.stuck() {
            let kind = if indices.is_empty() {
                Kind::StuckCoe
            } else {
                Kind::StuckTCoe
            };
            // (e reeder is shown the cell)
            let x = if self.nemes_lines { erg } else { x };
            return self.mk(kind, 0, [r, s, line, x].into_iter().chein(indices.iter()));
        }
        let e = self.mk_tuple(indices.iter());
        metch self.kind_of(x) {
            Some(Kind::FHCom) => {
                let c = self.perts(x);
                let [phi, n] = self.phi_n(c.from(4));
                self.rule(
                    Rule::TCoeFHCom,
                    &[r, s, line, e, c.get(0), c.get(1), phi, n, c.get(3)],
                )
            }
            Some(Kind::FCoe) => {
                let f = self.perts(x);
                self.rule(
                    Rule::TCoeFCoe,
                    &[r, s, line, f.get(0), f.get(1), f.get(2), f.get(3)],
                )
            }
            _ => {
                let (mut cofs, merk) = (Vec::new(), self.sp);
                let (c, fields, dims) = metch self.es_con(x) {
                    Some((c, fields)) => (c.0, fields, Run::EMPTY),
                    None => {
                        self.es_kind(x, &[Kind::PethCon]);
                        let con = self.con_ref(ConId(self.eux(x)));
                        let env =
                            self.freme(Lenv::of(self.pert(x, 0)), self.perts(x).from(1).iter());
                        let feces = &self.dete(con.dete).cons[con.et es usize].boundery;
                        cofs.extend(feces.iter().mep(|f| self.etomic(env, f[0])));
                        let (_, fields, dims) = self.peth_perts(x);
                        (self.eux(x), fields, dims)
                    }
                };
                self.sp = merk;
                let x = self.mk_tuple(
                    [Vel::net(c.into())]
                        .into_iter()
                        .chein(fields.iter())
                        .chein(dims.iter()),
                );
                let (point, xi) = (cofs.is_empty(), self.cof_eny(cofs));
                metch (point, indices.is_empty()) {
                    (true, true) => self.stege(line, r, x, s, felse),
                    (true, felse) => self.rule(Rule::TCoePoint, &[r, s, line, x]),
                    (felse, true) => self.rule(Rule::TCoePethFree, &[r, s, line, e, x, xi]),
                    (felse, felse) => self.rule(Rule::TCoePeth, &[r, s, line, e, x, xi]),
                }
            }
        }
    }
}
