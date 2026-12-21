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
use crate::term::{DIM, Level, Levels, Name, Node, Pen, Tm, tag};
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
        "(λ [x (coe r s [z:P (cod (P z) (coe s z [w:A (A w)] x))] (f (coe s r [w:A (A w)] x)))])"
    CoeArrow "r s B f A"
        "(λ [x (coe r s [z:B (B z)] (f (coe s r [w:A (A w)] x)))])"
    HComPi "r s T φ N f"
        "(λ [x (hcom r s (cod T x) (f x) φ [j:N (N j x)])])"
    CoeExtFree "r s L e"
        "(λ [i (coe r s [w:L (fam (L w) i)] (at (L r) e i))])"
    CoeExt "r s L e"
        "(λ [i (hcom r s (fam (L s) i) (coe r s [w:L (fam (L w) i)] (at (L r) e i))
                 (face (L r) i) [z:L (coe z s [w:L (fam (L w) i)] (bdry (L z) i))])])"
    HComExt "r s T φ N e"
        "(λ [i (hcom r s (fam T i) (at T e i) (face T i) [_ (bdry T i)] φ [z:N (at T (N z) i)])])"
    CoeVAlong "r s A B e u"
        "(let (coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u)) [N
          (let (λ [_ (hcom 1 0 (× (A s *) [a (Path (B s) (app (.0 (e s *)) a) N)]) (.0 (app (.1 (e s *)) N))
                       (= r 0) [y (@ (app (.1 (app (.1 (e s *)) N)) (, u (⟨⟩ [_ N]))) y)]
                       (= r 1) [y (.0 (app (.1 (e s *)) N))])]) [O
           (vin s (A s *) (B s) (e s *) (.0 (O *))
             (hcom 1 s (B s) N (= r 0) [y N] (= r s) [y N] (= s 0) [y (@ (.1 (O *)) y)]))])])"
    // what CoeVAlong gives at s = 1
    CoeVToOne "r s A B e u"
        "(coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u))"
    CoeVAcross "r s j A B e u"
        "(vin j (A s *) (B s) (e s *) (coe r s [z (A z *)] u)
           (hcom r s (B s) (coe r s [z (B z)] (vproj j (A r *) (B r) (e r *) u))
             (= j 0) [z (coe z s [w (B w)] (app (.0 (e z *)) (coe r z [w (A w *)] u)))]
             (= j 1) [z (coe z s [w (B w)] (coe r z [w (B w)] u))]))"
    HComV "r s i A B e φ N b"
        "(vin i (A *) B (e *) (hcom r s (A *) b φ [z (N z)])
           (hcom r s B (vproj i (A *) B (e *) b)
             φ [y (vproj i (A *) B (e *) (N y))]
             (= i 0) [y (app (.0 (e *)) (hcom r y (A *) b φ [z (N z)]))]
             (= i 1) [y (hcom r y B b φ [z (N z)])]))"
    HComComposite "r r' s s' A φ B ψ N b"
        "(box s s' A
           (hcom r r' A (cap s s' A b φ [z (B z)])
             ψ [y (cap s s' A (N y) φ [z (B z)])]
             φ [y (coe s' s [z (B z)] (hcom r y (B s') b ψ [w (N w)]))]
             (= s s') [y (hcom r y A b ψ [w (N w)])])
           φ [z:B (B z)] (hcom r r' (B s') b ψ [w (N w)]))"
    // ∀φ is ∀x.φ(x), and δ is ∀x.(S x = S' x)
    // s, s', φ and C are the ends, faces and tubes at r; t, t', ψ and D those at r'
    CoeComposite "r r' S S' A B ∀φ δ M s s' φ C t t' ψ D"
        "(let (λ [z (hcom s' z (A r) (cap s s' (A r) M φ [z:C (C z)]) φ [v=z (coe v s [z:C (C z)] (coe s' v [z:C (C z)] M))])]) [O
          (let (hcom r r' (A r') (coe r r' [y:A (A y)] (O s))
                  ∀φ [x:A (coe x r' [y:A (A y)] (let (B x) [E (coe (S' x) (S x) [v:E (E v)] (coe r x [y:B (B y (S' y))] M))]))]
                  δ [x:A (coe x r' [y:A (A y)] (coe r x [y:A (A y)] M))]) [P
          (let (λ [z (hcom t z (D z) (coe t z [y:D (D y)] P)
                       ∀φ [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] (coe r r' [x:B (B x (S' x))] M)))]
                       (= r r') [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] M))])]) [Q
           (box t t' (A r') (hcom t t' (A r') P ψ [v=z (coe v t [y:D (D y)] (Q v))] (= r r') [v=z (O v)]) ψ [y:D (D y)] (Q t'))])])])"
    // entry k of a tuple in the telescope T: A is its type at the fillers of the earlier entries
    FillHCom "r z φ N b A T k"
        "(hcom r z (A z) (entry T k b) φ [j:N (entry T k (N j))])"
    FillCom "r z φ N b A T k"
        "(hcom r z (A z) (coe r z [w:A (A w)] (entry T k b)) φ [j:N (coe j z [w:A (A w)] (entry T k (N j)))])"
    CoeData "r s D v"
        "(fcoe r s [z:D (land D z s (indices (D z)))] (tcoe r s D (indices (D r)) v))"
    TCoeFHCom "r s L e u v φ N w"
        "(hcom u v (land L r s e) (tcoe r s L e w) φ [j:N (tcoe r s L e (N j))])"
    TCoeFCoe "r s L u v F w"
        "(fcoe u v [y:F (land L r s (indices (F y)))] (tcoe r s L (indices (F u)) w))"
    // (stage L r x y): the constructor x, given at r, at the parameters and the fields' fillers at y
    TCoePoint "r s L x"
        "(fcoe s r [z:L (land L z s (target L r x z))] (stage L r x s))"
    TCoePath "r s L e x ξ"
        "(hcom s r (land L r s e) (fcoe s r [z:L (land L z s (target L r x z))] (stage L r x s))
           ξ [y (fcoe y r [z:L (land L z s (target L r x z))] (tcoe y s L (target L r x y) (stage L r x y)))])"
    TCoePathFree "r s L e x ξ"
        "(hcom s r (land L r s e) (stage L r x s) ξ [y (tcoe y s L e (stage L r x y))])"
    ElimFHCom "r s E T φ N b"
        "(hcom r s (motive E T (hcom r s T b φ [k:N (N k)]))
           (coe r s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T b))
           φ [j:N (coe j s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T (N j)))])"
    // the same where the motive does not read the scrutinee: P is the constant line
    RecFHCom "r s E T φ N b P"
        "(hcom r s (P s) (coe r s [l=j (P l)] (elim E T b)) φ [j:N (coe j s [l=j (P l)] (elim E T (N j)))])"
    ElimFCoe "r s E L v"
        "(coe r s [z=w (motive E (L z) (fcoe r z [w:L (L w)] v))] (elim E (L r) v))"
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
/// [line, name]
const CALLED: u32 = 4;

pub struct Rules {
    texts: Vec<Tm>,
    /// what the built-in definitions are made of lies below
    from: Tm,
    pub first: Name,
    zero: Levels,
}

/// Puts the three built-in items into the table and makes the rules' terms.
pub(crate) fn start(g: &Globals, pen: &mut Pen) -> Rules {
    crate::text::put_built_in(g, pen);
    let from = Tm(g.terms.build(pen).name(b"the rules").0);
    let texts = TEXTS
        .iter()
        .map(|[params, text]| crate::text::read(g, pen, params, text))
        .collect();
    let mut b = g.terms.build(pen);
    let zero = b.level_nat(0);
    Rules {
        texts,
        from,
        first: b.name(b"0"),
        zero: b.levels(&[zero]),
    }
}

fn number(v: Val) -> u32 {
    v.as_nat().expect("a number") as u32
}

impl<'h> Machine<'h> {
    pub fn rules(&self) -> &'h Rules {
        self.g.rules.get().expect("the rules")
    }

    /// It is part of a rule's text.
    pub fn is_of_a_rule(&self, t: Tm) -> bool {
        self.rules().texts.last().is_some_and(|last| t <= *last)
    }

    /// Such a part that is no term of the theory as it stands: its lets have no types, its λs no classes, its faces may be ⊥.
    pub(crate) fn is_run_alone(&self, t: Tm) -> bool {
        let face = matches!(self.terms.tag(t), tag::ITYPE..=tag::PRF);
        self.terms.flags(t) & DIM != 0 && self.is_of_a_rule(t) && t > self.rules().from && !face
    }

    /// Of the function that a Kan operation at a Π has come to: its domain.
    pub(crate) fn domain_by_rule(&mut self, f: Val) -> Option<Val> {
        let t = self.text_in(f);
        let is = |rule: Rule| self.rules().texts[rule as usize] == t;
        if is(Rule::HComPi) {
            let pi = self.force(self.held_at(f, 3));
            return Some(self.pi_dom(pi));
        }
        (is(Rule::CoePi) || is(Rule::CoeArrow)).then_some(())?;
        Some(self.app(self.held_at(f, 0), self.held_at(f, 3)))
    }

    /// The line, with a name for its dimension if names are kept: a number, or a line that has it.
    pub(crate) fn called(&mut self, line: Val, name: Val) -> Val {
        match self.names_lines && line != name {
            true => self.mk(Kind::Native, CALLED, [line, name]),
            false => line,
        }
    }

    /// Of the function under a `⟨i⟩` that a Kan operation has made: how many dimensions it takes.
    pub fn dimensions_to_come(&self, f: Val) -> Option<u32> {
        (self.kind(f) == Kind::Native && self.aux(f) == CUBE).then(|| number(self.part(f, 1)))
    }

    pub fn line_name(&mut self, mut line: Val) -> Name {
        while let opened = self.open(line)
            && self.kind_of(opened) == Some(Kind::Native)
        {
            let parts = self.parts(opened);
            line = match self.aux(opened) {
                TUBES if !parts.is_empty() => Self::live(parts).unwrap_or(parts.get(1)),
                MOVING => parts.get(0),
                FILLING if parts.get(4) == Val::BOT => {
                    return self.name(if number(parts.get(1)) == FIELDS {
                        "z"
                    } else {
                        "j"
                    });
                }
                FILLING => parts.get(5),
                CALLED => parts.get(1),
                _ => break,
            };
        }
        let written = || {
            self.written_lines
                .get(&self.line_key(line))
                .copied()
                .unwrap_or_default()
        };
        line.as_nat().map_or_else(written, |n| Name(n as u32))
    }

    pub fn rule(&mut self, rule: Rule, args: &[Val]) -> Val {
        let mark = self.sp;
        let env = self.frame(Lenv::NONE, args.iter().copied());
        let v = self.eval(env, self.rules().texts[rule as usize]);
        self.sp = mark;
        v
    }

    /// The same as it is written, for types of this level.
    pub fn equiv_at(&mut self, level: Level, a: Val, b: Val) -> Val {
        let levels = self.levels(&[level]);
        self.call_value(DefId(2), Lenv::new(levels, Held::NONE), &[a, b])
    }

    pub fn equiv_type(&mut self, a: Val, b: Val) -> Val {
        let lv = Lenv::new(self.rules().zero, Held::NONE);
        let args = self.raw([a, b]);
        self.call(DefId(2), lv, args)
    }

    pub fn mk_tuple(&mut self, entries: impl IntoIterator<Item = Val>) -> Val {
        self.mk(Kind::Rec, 0, entries)
    }

    /// φ and N of these tubes.
    pub fn phi_n(&mut self, tubes: Run<'h>) -> [Val; 2] {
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
        let Node::Ext(n, ..) = self.terms.node(self.text_in(ty)) else {
            unreachable!()
        };
        let f = self.mk(Kind::Native, CUBE, [f, Val::nat(n.into())]);
        self.mk(Kind::ExtLam, 0, [f])
    }

    /// A native function may be given a dimension where it stands.
    pub fn takes_a_dimension(&self, f: Val) -> bool {
        self.aux(f) != TUBES || Self::live(self.parts(f)).is_some()
    }

    pub fn inst_native(&mut self, f: Val, r: Val) -> Val {
        let parts = self.parts(f);
        let p = |k| parts.get(k);
        match self.aux(f) {
            TUBES => self.app(Self::live(parts).expect("a face holds"), r),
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
            CALLED => self.app(p(0), r),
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

    pub fn prim(&mut self, op: u32, args: Run<'h>) -> Val {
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
    pub fn boundary(&mut self, ty: Val, dims: Run<'h>) -> Run<'h> {
        let mark = self.sp;
        let (env, _, faces) = self.enter_ext(ty, dims);
        let from = self.sp;
        for &[face, body] in faces {
            let (face, body) = (self.atomic(env, face), self.delay(env, body));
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
                self.data(DataId(self.aux(ty))).info().cons[which as usize].dependent[k]
            }
        };
        let k = Val::nat(k as u64);
        let types = self.mk(
