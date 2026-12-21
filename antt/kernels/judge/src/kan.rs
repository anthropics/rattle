// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The Kan operations at each type former.
//!
//! A rule's right side is a text (text.rs), after cubical.md, universe.md and kan-data.md. In the texts a line is a
//! function of the dimension; a composition's tubes are one cofibration φ and one function N, which gives at j the
//! first tube whose face holds; A and e of a V type are functions of `*`; dimensions, fields and indices come as tuples.

use crate::cof::Subst;
use crate::cube::{FIELDS, INDICES, SORTS};
use crate::globals::{ConId, DataId, DefId, Globals};
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{Levels, Name, Node, Pen, Tm};
use crate::value::*;

macro_rules! rules {
    ($($name:ident $params:literal $text:literal)*) => {
        #[derive(Clone, Copy)]
        pub enum Rule { $($name),* }
        const TEXTS: &[[&str; 2]] = &[$([$params, $text]),*];
    };
}

rules! {
    CoePi "r s P f A"
        "(λ [x (coe r s [z (cod (P z) (coe s z [w (A w)] x))] (f (coe s r [w (A w)] x)))])"
    CoeArrow "r s B f A"
        "(λ [x (coe r s [z (B z)] (f (coe s r [w (A w)] x)))])"
    HComPi "r s T φ N f"
        "(λ [x (hcom r s (cod T x) (f x) φ [j (N j x)])])"
    CoeExtFree "r s L e"
        "(λ [i (coe r s [w (fam (L w) i)] (at (L r) e i))])"
    CoeExt "r s L e"
        "(λ [i (hcom r s (fam (L s) i) (coe r s [w (fam (L w) i)] (at (L r) e i))
                 (face (L r) i) [z (coe z s [w (fam (L w) i)] (bdry (L z) i))])])"
    HComExt "r s T φ N e"
        "(λ [i (hcom r s (fam T i) (at T e i) (face T i) [_ (bdry T i)] φ [z (at T (N z) i)])])"
    CoeVAlong "r s A B e u"
        "(let (coe r s [x (B x)] (vproj r (A r *) (B r) (e r *) u)) [N
          (let (λ [_ (hcom 1 0 (× (A s *) [a (Path (B s) (app (.0 (e s *)) a) N)]) (.0 (app (.1 (e s *)) N))
                       (= r 0) [y (@ (app (.1 (app (.1 (e s *)) N)) (, u (⟨⟩ [_ N]))) y)]
                       (= r 1) [_ (.0 (app (.1 (e s *)) N))])]) [O
           (vin s * * * (.0 (O *))
             (hcom 1 s (B s) N (= r 0) [_ N] (= r s) [_ N] (= s 0) [y (@ (.1 (O *)) y)]))])])"
    // what CoeVAlong gives at s = 1
    CoeVToOne "r s A B e u"
        "(coe r s [x (B x)] (vproj r (A r *) (B r) (e r *) u))"
    CoeVAcross "r s j A B e u"
        "(vin j * * * (coe r s [z (A z *)] u)
           (hcom r s (B s) (coe r s [w (B w)] (vproj j (A r *) (B r) (e r *) u))
             (= j 0) [z (coe z s [w (B w)] (app (.0 (e z *)) (coe r z [w (A w *)] u)))]
             (= j 1) [z (coe z s [w (B w)] (coe r z [w (B w)] u))]))"
    HComV "r s i A B e φ N b"
        "(vin i * * * (hcom r s (A *) b φ [j (N j)])
           (hcom r s B (vproj i (A *) B (e *) b)
             φ [j (vproj i (A *) B (e *) (N j))]
             (= i 0) [j (app (.0 (e *)) (hcom r j (A *) b φ [k (N k)]))]
             (= i 1) [j (hcom r j B b φ [k (N k)])]))"
    HComComposite "r r' s s' A φ B ψ N b"
        "(box s s' *
           (hcom r r' A (cap s s' A b φ [z (B z)])
             ψ [y (cap s s' A (N y) φ [z (B z)])]
             φ [w (coe s' s [z (B z)] (hcom r w (B s') b ψ [y (N y)]))]
             (= s s') [w (hcom r w A b ψ [y (N y)])])
           φ [_ *] (hcom r r' (B s') b ψ [y (N y)]))"
    // ∀φ is ∀x.φ(x), and δ is ∀x.(S x = S' x)
    // s, s', φ and C are the ends, faces and tubes at r; t, t', ψ and D those at r'
    CoeComposite "r r' S S' A B ∀φ δ M s s' φ C t t' ψ D"
        "(let (λ [z (hcom s' z (A r) (cap s s' (A r) M φ [z (C z)]) φ [v (coe v s [z (C z)] (coe s' v [z (C z)] M))])]) [O
          (let (hcom r r' (A r') (coe r r' [y (A y)] (O s))
                  ∀φ [x (coe x r' [y (A y)] (coe (S' x) (S x) [v (B x v)] (coe r x [y (B y (S' y))] M)))]
                  δ [x (coe x r' [y (A y)] (coe r x [y (A y)] M))]) [P
          (let (λ [z (hcom t z (D z) (coe t z [y (D y)] P)
                       ∀φ [v (coe v z [y (D y)] (coe t' v [y (D y)] (coe r r' [x (B x (S' x))] M)))]
                       (= r r') [v (coe v z [y (D y)] (coe t' v [y (D y)] M))])]) [Q
           (box t t' * (hcom t t' (A r') P ψ [v (coe v t [y (D y)] (Q v))] (= r r') [v (O v)]) ψ [_ *] (Q t'))])])])"
    // entry k of a tuple in the telescope T: A is its type at the fillers of the earlier entries
    FillHCom "r z φ N b A T k"
        "(hcom r z (A z) (entry T k b) φ [j (entry T k (N j))])"
    FillCom "r z φ N b A T k"
        "(hcom r z (A z) (coe r z [w (A w)] (entry T k b)) φ [j (coe j z [w (A w)] (entry T k (N j)))])"
    CoeData "r s D v"
        "(fcoe r s [z (land D z s (indices (D z)))] (tcoe r s D (indices (D r)) v))"
    TCoeFHCom "r s L e u v φ N w"
        "(hcom u v (land L r s e) (tcoe r s L e w) φ [j (tcoe r s L e (N j))])"
    TCoeFCoe "r s L u v F w"
        "(fcoe u v [y (land L r s (indices (F y)))] (tcoe r s L (indices (F u)) w))"
    // (stage L r x y): the constructor x, given at r, at the parameters and the fields' fillers at y
    TCoePoint "r s L x"
        "(fcoe s r [z (land L z s (target L r x z))] (stage L r x s))"
    TCoePath "r s L e x ξ"
        "(hcom s r (land L r s e) (fcoe s r [z (land L z s (target L r x z))] (stage L r x s))
           ξ [y (fcoe y r [z (land L z s (target L r x z))] (tcoe y s L (target L r x y) (stage L r x y)))])"
    TCoePathFree "r s L e x ξ"
        "(hcom s r (land L r s e) (stage L r x s) ξ [y (tcoe y s L e (stage L r x y))])"
    ElimFHCom "r s E T φ N b"
        "(hcom r s (motive E T (hcom r s T b φ [k (N k)]))
           (coe r s [l (motive E T (hcom r l T b φ [k (N k)]))] (elim E T b))
           φ [j (coe j s [l (motive E T (hcom r l T b φ [k (N k)]))] (elim E T (N j)))])"
    // the same where the motive does not read the scrutinee: P is the constant line
    RecFHCom "r s E T φ N b P"
        "(hcom r s (P s) (coe r s [l (P l)] (elim E T b)) φ [j (coe j s [l (P l)] (elim E T (N j)))])"
    ElimFCoe "r s E L v"
        "(coe r s [z (motive E (L z) (fcoe r z [w (L w)] v))] (elim E (L r) v))"
}

macro_rules! prims {
    ($($name:ident $word:literal)*) => {
        /// The operations that a text may name.
        #[derive(Clone, Copy)]
        pub enum Prim { $($name),* }
        impl Prim {
            const ALL: &[Prim] = &[$(Prim::$name),*];
            pub const WORDS: &[&str] = &[$($word),*];
        }
    };
}

prims! {
    Cod "cod" Fam "fam" Face "face" Bdry "bdry" At "at" Entry "entry" Indices "indices" Motive "motive"
    Elim "elim" Land "land" TCoe "tcoe" Target "target" Stage "stage"
}

// The functions of a dimension that are no text.
/// (φ, tube)…
const TUBES: u32 = 0;
/// [function of the tuple, how many dimensions are to come], or [the one before, how many, the last dimension]
const CUBE: u32 = 1;
/// [line of types, telescope, entry, start, tuple]: the entry's type along the coercion of the tuple
const MOVING: u32 = 2;
/// [type, telescope, entry, r, φ, N, b]: the entry's type along the composition
const FILLING: u32 = 3;

pub struct Rules {
    texts: Vec<Tm>,
    pub first: Name,
    zero: Levels,
}

/// Puts the three built-in items into the table and makes the rules' terms.
pub fn start(g: &Globals, pen: &mut Pen) -> Rules {
    crate::text::put_built_in(g, pen);
    let texts = TEXTS
        .iter()
        .map(|[params, text]| crate::text::read(g, pen, params, text))
        .collect();
    let mut b = g.terms.build(pen);
    let zero = b.level_nat(0);
    Rules {
        texts,
        first: b.name(b"0"),
        zero: b.levels(&[zero]),
    }
}

fn number(v: Val) -> u32 {
    v.as_nat().expect("a number") as u32
}

impl<'h> Machine<'h> {
    pub(crate) fn rules(&self) -> &'h Rules {
        self.g.rules.get().expect("the rules")
    }

    pub(crate) fn rule(&mut self, rule: Rule, args: &[Val]) -> Val {
        let mark = self.sp;
        let env = self.frame(Lenv::NONE, args.iter().copied());
        let v = self.eval(env, self.rules().texts[rule as usize]);
        self.sp = mark;
        v
    }

    pub fn equiv_type(&mut self, a: Val, b: Val) -> Val {
        let lv = Lenv::new(self.rules().zero, Held::NONE);
        let args = self.raw([a, b]);
        self.call(DefId(2), lv, args)
    }

    pub(crate) fn mk_tuple(&mut self, entries: impl IntoIterator<Item = Val>) -> Val {
        self.mk(Kind::Rec, 0, entries)
    }

    /// φ and N of these tubes.
    pub(crate) fn phi_n(&mut self, tubes: Run<'h>) -> [Val; 2] {
        match tubes.len() {
            2 => [tubes.get(0), tubes.get(1)],
            _ => [
                self.cof_any(tubes.iter().step_by(2)),
                self.mk(Kind::Native, TUBES, tubes.iter()),
            ],
        }
    }

    fn at(&mut self, line: Val, r: Val) -> Val {
        let v = self.app(line, r);
        self.force(v)
    }

    /// ⟨ī⟩ f ī, for the extension type `ty`.
    fn cube(&mut self, ty: Val, f: Val) -> Val {
        let Node::Ext(n, ..) = self.terms.node(Tm(self.aux(ty))) else {
            unreachable!()
        };
        let f = self.mk(Kind::Native, CUBE, [f, Val::nat(n.into())]);
        self.mk(Kind::ExtLam, 0, [f])
    }

    pub(crate) fn inst_native(&mut self, f: Val, r: Val) -> Val {
        let parts = self.parts(f);
        let p = |k| parts.get(k);
        match self.aux(f) {
            TUBES => {
                let tube = self.live(parts).expect("a face holds");
                self.app(tube, r)
            }
            CUBE if number(p(1)) == 1 => {
                let (mut dims, mut first) = (vec![r], f);
                while self.header(first).len() == 3 {
                    self.tick();
                    dims.push(self.part(first, 2));
                    first = self.open(self.part(first, 0));
                }
                let dims = self.mk_tuple(dims.into_iter().rev());
                self.app(self.part(first, 0), dims)
            }
            CUBE => {
                let left = Val::nat(u64::from(number(p(1))) - 1);
                let f = self.mk(Kind::Native, CUBE, [f, left, r]);
                self.mk(Kind::ExtLam, 0, [f])
            }
            MOVING => {
                let (ty, which, tuple) = (self.at(p(0), r), number(p(1)), self.open(p(4)));
                let filler = |m: &mut Self, j| m.moved_entry(p(0), which, j, p(3), r, tuple);
                self.entry_type(ty, which, number(p(2)) as usize, filler)
            }
            _ => {
                let (ty, which) = (self.force(p(0)), number(p(1)));
                let filler = |m: &mut Self, j| m.filler(ty, which, j, [p(3), r, p(4), p(5), p(6)]);
                self.entry_type(ty, which, number(p(2)) as usize, filler)
            }
        }
    }

    pub(crate) fn prim(&mut self, op: u32, args: Run<'h>) -> Val {
        let op = Prim::ALL[op as usize];
        let a = |k| args.get(k);
        let (first, last) = (self.force(a(0)), a(args.len() - 1));
        match op {
            Prim::Cod => self.pi_cod(first, last),
            Prim::Fam | Prim::Face | Prim::Bdry | Prim::At => {
                let dims = self.force(last);
                let dims = self.as_kind(dims, &[Kind::Rec]);
                match op {
                    Prim::Fam => self.family(first, dims),
                    Prim::Face => {
                        let boundary = self.boundary(first, dims);
                        self.cof_any(boundary.iter().step_by(2))
                    }
                    Prim::Bdry => self.on_a_face(first, dims).expect("a face holds"),
                    _ => self.ext_app(a(1), dims, first),
                }
            }
            Prim::Entry if first.tag() == Tag::Data => {
                let con = self.force(last);
                self.as_con(con)
                    .expect("a constructor")
                    .1
                    .get(number(a(1)) as usize)
            }
            Prim::Entry => self.proj(
                last,
                self.terms.labels(self.labels(first))[number(a(1)) as usize],
            ),
            Prim::Indices => self.mk_tuple(self.indices(first).iter()),
            Prim::Motive | Prim::Elim => {
                let ty = self.force(a(1));
                self.as_kind(ty, SORTS);
                let (sort, indices) = (
                    number(self.as_kind(first, &[Kind::ElimPart]).get(1)),
                    self.indices(ty),
                );
                match op {
                    Prim::Motive => self.motive(first, sort, indices, last),
                    _ => self.elim(sort, first, indices, last),
                }
            }
            Prim::Land => {
                let (r, s, indices) = (self.force(a(1)), self.force(a(2)), self.force(last));
                self.tcoe_type(r, s, first, self.as_kind(indices, &[Kind::Rec]))
            }
            Prim::TCoe => {
                let (s, indices) = (self.force(a(1)), self.force(a(3)));
                self.tcoe(first, s, a(2), self.as_kind(indices, &[Kind::Rec]), last)
            }
            Prim::Target | Prim::Stage => {
                let (r, x, y) = (self.force(a(1)), self.force(a(2)), self.force(last));
                self.stage(first, r, x, y, matches!(op, Prim::Target))
            }
        }
    }

    /// An extension type's faces at these dimensions, each with its partial element.
    pub(crate) fn boundary(&mut self, ty: Val, dims: Run<'h>) -> Run<'h> {
        let mark = self.sp;
        let (env, _, faces) = self.enter_ext(ty, dims);
        let from = self.sp;
        self.meter.many(faces.len());
        for &[face, body] in faces {
            let (face, body) = (self.cofibration(env, face), self.delay(env, body));
            self.push(face);
            self.push(body);
        }
        let all = self.mk_tuple(self.pushed(from).iter());
        self.sp = mark;
        self.parts(all)
    }

    /// Entry k of the coercion of a tuple along a line of telescopes (Cavallo and Harper's mcoe).
    fn moved_entry(
        &mut self,
        line: Val,
        which: u32,
        k: usize,
        from: Val,
        to: Val,
        tuple: Val,
    ) -> Val {
        // (the first entry's type reads nothing of the others)
        let (start, all) = if k == 0 {
            (Val::NONE, Val::NONE)
        } else {
            (from, tuple)
        };
        let parts = [line, Val::nat(which.into()), Val::nat(k as u64), start, all];
        let types = self.mk(Kind::Native, MOVING, parts);
        self.coe(from, to, types, self.part(tuple, k))
    }

    fn push_moved(&mut self, line: Val, which: u32, from: Val, to: Val, entries: Run<'h>) {
        let tuple = self.mk_tuple(entries.iter());
        for k in 0..entries.len() {
            self.tick();
            let entry = self.moved_entry(line, which, k, from, to, tuple);
            self.push(entry);
        }
    }

    /// Entry k of the composition of a tuple in a telescope, at [r, z, φ, N, b].
    fn filler(&mut self, ty: Val, which: u32, k: usize, [r, z, phi, n, b]: [Val; 5]) -> Val {
        let by_com = match which {
            FIELDS => k > 0,
            _ => {
                self.as_kind(ty, SORTS);
                self.data_decl(DataId(self.aux(ty))).info().cons[which as usize].dependent[k]
            }
        };
        let k = Val::nat(k as u64);
        let types = self.mk(
            Kind::Native,
            FILLING,
            [ty, Val::nat(which.into()), k, r, phi, n, b],
        );
        let rule = if by_com {
            Rule::FillCom
        } else {
            Rule::FillHCom
        };
        self.rule(rule, &[r, z, phi, n, b, types, ty, k])
    }

    #[inline(never)]
    pub(crate) fn compute_coe(&mut self, cell: Val) -> Val {
        let parts = self.parts(cell);
        let [r, s, line, arg] = [0, 1, 2, 3].map(|k| parts.get(k));
        let z = self.fresh_for(line);
        let ty = self.at(line, Val::dim(z));
        let along = |m: &mut Self, v| m.dim_clo(z, v, Subst::ID);
        match self.kind_of(ty) {
            None => {
                assert!(matches!(ty.as_imm(), Some((Imm::Type, _))));
                arg
            }
            Some(Kind::Data) if self.data_decl(DataId(self.aux(ty))).info().closed => arg,
            Some(Kind::Pi) => {
                let dom = self.pi_dom(ty);
                let dom = along(self, dom);
                let (rule, rest) = match self.terms.node(Tm(self.aux(ty))) {
                    Node::Pi(_, b) if self.terms.mask(b) & 1 == 0 && !cfg!(antt_plain_way) => {
                        (Rule::CoeArrow, self.pi_cod(ty, Val::NONE))
                    }
                    _ => (Rule::CoePi, ty),
                };
                let rest = along(self, rest);
                self.rule(rule, &[r, s, rest, arg, dom])
            }
            Some(kind @ (Kind::Ext | Kind::Data)) => {
                let args = [r, s, along(self, ty), arg];
                match kind {
