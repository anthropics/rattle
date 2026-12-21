







            b = self.lam(x, b);
            g.datas().iter().flatten().count(),
            g.datas().len() - held[1],
            g.defs().iter().flatten().count(),
            g.defs().len() - held[0],
            g.records().iter().flatten().count(),
            g.records().len() - held[2],
        (self.reads.iter()).any(|it| it.item() == item && it.kind == kind)
        [
        [
        ]
        ]
        b
        B { g: globals() }
        for x in xs.iter().rev() {
        let (g, held) = (&self.g, self.held());
        let args = self.t().level_args(&ls);
        let fs = self.t().fields(&fs);
        let fs: Vec<_> = fs.iter().map(|&(f, t)| (self.name(f), t)).collect();
        let g = &self.g;
        let l = self.t().level(l);
        let l = self.t().level(Level::constant(n));
        let ls: Vec<_> = levels.iter().map(|l| self.t().level(l.clone())).collect();
        let x = self.name(x);
        let x = self.name(x);
        self.g.terms()
        self.t().add(Tm::App(f, x))
        self.t().add(Tm::Def(d, args))
        self.t().add(Tm::Lam(x, b))
        self.t().add(Tm::Pi(x, a, b))
        self.t().add(Tm::RecTy(fs))
        self.t().add(Tm::Type(l))
        self.t().add(Tm::Type(l))
        self.t().add(Tm::Var(Ix(i)))
        self.t().name(s)
        xs.iter().fold(f, |f, &x| self.app(f, x))
        }
    /// How many definitions, data declarations and records the session holds.
    /// How many ids of each kind are spent: issued to a candidate that was refused, abandoned or
    /// withdrawn. Each keeps an empty row, and is not issued again.
    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
    fn contains(&self, item: ItemRef, kind: ReadKind) -> bool {
    fn contains(&self, item: ItemRef, kind: ReadKind) -> bool;
    judged(Globals::with_limits(LIMITS))
    pub fn app(&self, f: TmId, x: TmId) -> TmId {
    pub fn apps(&self, f: TmId, xs: &[TmId]) -> TmId {
    pub fn def(&self, d: DefId, levels: &[Level]) -> TmId {
    pub fn held(&self) -> [usize; 3] {
    pub fn lam(&self, x: &str, b: TmId) -> TmId {
    pub fn lams(&self, xs: &[&str], mut b: TmId) -> TmId {
    pub fn name(&self, s: &str) -> Name {
    pub fn new() -> B {
    pub fn pi(&self, x: &str, a: TmId, b: TmId) -> TmId {
    pub fn rec_ty(&self, fs: &[(&str, TmId)]) -> TmId {
    pub fn spent(&self) -> [usize; 3] {
    pub fn t(&self) -> &Terms {
    pub fn ty(&self, n: u32) -> TmId {
    pub fn ty_l(&self, l: Level) -> TmId {
    pub fn v(&self, i: u32) -> TmId {
    pub g: Globals,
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
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A builder of terms over a session.
impl B {
impl Reads for Trace {
pub const LIMITS: antt_terms::store::Limits =
pub fn globals() -> Globals {
pub struct B {
pub trait Reads {
pub use antt_terms::globals::Globals;
pub use antt_terms::level::Level;
pub use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
pub use crate::judged::{Decides, judged};
pub(crate) use crate::common::{self, Words};
use antt_terms::{globals::ItemRef, trace::ReadKind, trace::Trace};
}
}
}
}
}
