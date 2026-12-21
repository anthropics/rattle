// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Truncation-style higher inductive types. antt's schema has no recursive arguments of PATH
//! type, so a constructor of the set-truncation shape
//!     squash : (x y : D p̄) (p q : x ≡ y) → p ≡ q                        (Agda's 'isSet (D p̄)')
//! is generated as hub and spoke over the support module's circle Sp (port/cubical/src/Cubical/
//! Core/HubSpoke.antt, hand-written):
//!     hub   : (f : Sp → D p̄) → D p̄
//!     spoke : (s : Sp) (f : Sp → D p̄) (i : 𝕀) → D p̄ [ i = 0 ↦ hub f | i = 1 ↦ f s ]
//! and one of the groupoid-truncation shape, one pair of binders more,
//!     squash : (x y : D p̄) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s        (Agda's 'isGroupoid (D p̄)')
//! as the same two constructors over its sphere Sp², named hub₃/spoke₃ (HoTT Book §7.3: the
//! n-truncation's spokes range over Sⁿ⁺¹; the subscript is the h-level, as in the library's
//! ∥_∥₃/squash₃). The original name becomes a definition (squash = hub_spoke→IsSet (D p̄) hub spoke,
//! resp. hub_spoke→IsGroupoid (D p̄) hub₃ spoke₃), and a function whose Agda clauses matched
//! 'squash x y p q i j' ('… r s i j k') is emitted as one 'elim' whose hub and spoke cases come from
//! the support module's discharge lemmas for that level, applied to the "target is a family of
//! sets (groupoids)" evidence read off the Agda clause's body (decl.rs, trunc_elim).

use super::Emitter;
use super::cx::Cx;
use super::sig::Sig;
use super::term::{CORE_PATH, PATH_EQ};
use crate::antt::{self, Dim, EArg, Ex, LamB};
use crate::syntax::{Defn, QName, Term, Visibility};
use std::collections::HashSet;
use std::rc::Rc;

pub const HUBSPOKE_MODULE: &str = "Cubical.Core.HubSpoke";

/// The constructors this rewriting gives a truncation (Trunc::hub, Trunc::spoke).
pub const GENERATED_CONSTRUCTORS: [&str; 4] = ["hub", "spoke", "hub₃", "spoke₃"];

/// The names of the support module that this rewriting writes as text (Trunc::sphere and the
/// rest): binders and parameters keep off them and an import so spelled is written qualified
/// (emit_module's taboo), and beside one of the module's own names of that spelling they are
/// written qualified themselves (Emitter::hubspoke). A unit test below checks that every name
/// Trunc's methods return is in the list.
pub const SUPPORT_NAMES: [&str; 8] = [
    "Sp",
    "Sp²",
    "hub_spoke→IsSet",
    "hub_spoke→IsGroupoid",
    "set_hub",
    "gpd_hub",
    "set_spoke",
    "gpd_spoke",
];

/// Which truncation a squash-shaped constructor states, by the number of binder PAIRS before its
/// final path: (x y : T) (p q : x ≡ y) → p ≡ q makes T a set, one more pair (r s : p ≡ q) → r ≡ s a
/// groupoid. It decides the sphere the spokes range over and every name the generated declaration
/// and the support module use, so that the two levels can meet in one module (SetTruncation.
/// Properties imports ∥_∥₂'s hub/spoke and declares rec→Gpd's groupoid-truncated H): the names of
/// one level never shadow the other's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Trunc {
    Set,
    Groupoid,
}

impl Trunc {
    fn of_pairs(pairs: usize) -> Option<Trunc> {
        // one pair, (x y : T) → x ≡ y, is the propositional truncation: a recursive path
        // constructor between two point arguments, inside the schema as it stands when spelled
        // out (data_decl's ordinary path_target; written 'isProp T' by name it reaches antt as
        // written, like any constructor typed through a definition path_target does not open);
        // four or more (2-groupoids, ∥_∥₄) have no support module yet and are left as written,
        // for antt to refuse
        match pairs {
            2 => Some(Trunc::Set),
            3 => Some(Trunc::Groupoid),
            _ => None,
        }
    }
    /// the support module's sphere the spokes range over: the circle, the 2-sphere
    pub fn sphere(self) -> &'static str {
        match self {
            Trunc::Set => "Sp",
            Trunc::Groupoid => "Sp²",
        }
    }
    /// the generated constructors' names
    pub fn hub(self) -> &'static str {
        match self {
            Trunc::Set => "hub",
            Trunc::Groupoid => "hub₃",
        }
    }
    pub fn spoke(self) -> &'static str {
        match self {
            Trunc::Set => "spoke",
            Trunc::Groupoid => "spoke₃",
        }
    }
    /// the support lemma the original constructor is defined by: T is a set / a groupoid
    fn truncated(self) -> &'static str {
        match self {
            Trunc::Set => "hub_spoke→IsSet",
            Trunc::Groupoid => "hub_spoke→IsGroupoid",
        }
    }
    /// the hub and spoke methods of an eliminator into a family of sets / of groupoids
    fn dep_hub(self) -> &'static str {
        match self {
            Trunc::Set => "set_hub",
            Trunc::Groupoid => "gpd_hub",
        }
    }
    fn dep_spoke(self) -> &'static str {
        match self {
            Trunc::Set => "set_spoke",
            Trunc::Groupoid => "gpd_spoke",
        }
    }
}

impl Emitter<'_> {
    /// Is constructor 'c' (of a data type with 'pars' parameters) of a truncation shape, and which?
    /// The shape is read through definitions: the library states such constructors as 'isSet T' /
    /// 'isGroupoid T' as often as it spells them out, and isGroupoid, isSet, isProp, Path are all
    /// one-clause definitions over variable patterns, which unfold_once sees through (and nothing
    /// else: a head it cannot unfold syntactically ends the reading, and the constructor is left as
    /// written).
    pub fn squash_shape(&self, c: &QName, pars: usize) -> Option<Trunc> {
        let e = self.entry(c)?;
        // (an erased constructor is left as written, where its mark is a hole: decl.rs data_decl)
        if matches!(e.defn, Defn::DataCons { erased: true, .. }) {
            return None;
        }
        let (data, _) = self.ctors.get(c)?;
        // an unindexed type only: the hub of an indexed family would have to take its target's
        // indices from somewhere, and no truncated indexed family is in view — left as written
        if self.sig(data)?.binders.len() != pars {
            return None;
        }
        let mut ty: Term = (*e.ty).clone();
        for _ in 0..pars {
            match ty {
                Term::Pi(_, _, b) => ty = (*b).clone(),
                _ => return None,
            }
        }
        // 'D p̄' at exactly the declaration's parameters (Agda makes a constructor quantify them
        // first, in order), seen from under 'shift' further binders
        let is_d = |t: &Term, shift: usize| {
            matches!(t, Term::Def(f, args) if f == data && args.len() == pars
                && args.iter().enumerate().all(|(k, a)|
                    matches!(&*a.value, Term::Var(v, sp) if *v == pars - 1 - k + shift && sp.is_empty())))
        };
        // '_≡_ {ℓ} {A} a b' or 'Path {ℓ} A a b' with a, b the variables at de Bruijn indices a, b
        let is_path_of = |t: &Term, a: usize, b: usize| {
            matches!(t, Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() == 4
                && matches!(&*args[2].value, Term::Var(x, xs) if *x == a && xs.is_empty())
                && matches!(&*args[3].value, Term::Var(y, ys) if *y == b && ys.is_empty()))
        };
        // pairs of binders — (x y : D p̄), then (p q : x ≡ y), then (r s : p ≡ q) … — each after
        // the first typed by the path type between the previous pair's two variables, ending in
        // that path type for the last pair
        let mut pairs = 0;
        loop {
            ty = self.unfold_to_shape(ty, &is_path_of);
            match ty {
                Term::Pi(x, _, t1) => {
                    let Term::Pi(y, _, t2) = self.unfold_to_shape((*t1).clone(), &is_path_of)
                    else {
                        return None;
                    };
                    let ok = if pairs == 0 {
                        is_d(&x.value, 0) && is_d(&y.value, 1)
                    } else {
                        // under the previous pair (…, u, v) x's type sees u = 1, v = 0; y's, one
                        // binder later, u = 2, v = 1
                        is_path_of(&x.value, 1, 0) && is_path_of(&y.value, 2, 1)
                    };
                    if !ok {
                        return None;
                    }
                    pairs += 1;
                    ty = (*t2).clone();
                }
                ref t if pairs > 0 && is_path_of(t, 1, 0) => return Trunc::of_pairs(pairs),
                _ => return None,
            }
        }
    }

    /// δ-unfold the head of a type until it is a Π or a path type between two variables (the two
    /// shapes squash_shape reads), or cannot be unfolded: 'isGroupoid T' ↦ '(a b : T) → isSet
    /// (Path T a b)', 'isSet X' ↦ '(x y : X) → isProp (x ≡ y)', 'isProp X' ↦ '(x y : X) → x ≡ y'.
    /// A path type is tested BEFORE unfolding, since '_≡_' and 'Path' are themselves definitions
    /// (over PathP) that unfold_once would open.
    fn unfold_to_shape(
        &self,
        mut t: Term,
        is_path_of: &dyn Fn(&Term, usize, usize) -> bool,
    ) -> Term {
        // (bounded: the h-level definitions nest three deep; a cycle of definitions cannot come
        // out of Agda, but a bound costs nothing)
        for _ in 0..8 {
            match &t {
                Term::Def(f, args) if !is_path_of(&t, 1, 0) && !is_path_of(&t, 2, 1) => {
                    match self.unfold_once(f, args) {
                        Some(u) => t = u,
                        None => return t,
                    }
                }
                _ => return t,
            }
        }
        t
    }

    /// For a data type: its truncation constructor and the truncation's level, if any.
    pub fn squash_of(&self, data: &QName) -> Option<(QName, Trunc)> {
        let Some(Defn::Data { pars, cons }) = self.entry(data).map(|e| &e.defn) else {
            return None;
        };
        cons.iter()
            .find_map(|c| self.squash_shape(c, *pars).map(|lv| (c.clone(), lv)))
    }

    /// Does this constructor belong to a data type rewritten to hub/spoke?
    pub fn in_squashed_type(&self, c: &QName) -> bool {
        self.ctors
            .get(c)
            .is_some_and(|(d, _)| self.squash_of(d).is_some())
    }

    /// The recursive fields of constructor c (positions among its proper arguments, past the
    /// type's parameters), and whether each is infinitary — a FUNCTION into the type,
    /// 'hub : (f : S₊ n → ∥ A ∥ n) → ∥ A ∥ n'.
    pub fn recursive_fields(&self, c: &QName) -> Vec<(usize, bool)> {
        let Some((d, npars)) = self.ctors.get(c) else {
            return Vec::new();
        };
        let Some(sig) = self.sig(c) else {
            return Vec::new();
        };
        let mut out = Vec::new();
        for (j, b) in sig.binders.iter().enumerate().skip(*npars) {
            let mut t: &Term = &b.ty;
            let mut pis = 0;
            while let Term::Pi(_, _, body) = t {
                t = body;
                pis += 1;
            }
            if matches!(t, Term::Def(f, _) if f == d) {
                out.push((j - npars, pis > 0));
            }
        }
        out
    }

    /// Is c a constructor of a data type one of whose constructors has an infinitary field?
    pub fn in_infinitary_type(&self, c: &QName) -> bool {
        let Some((d, _)) = self.ctors.get(c) else {
            return false;
        };
        let Some(Defn::Data { cons, .. }) = self.entry(d).map(|e| &e.defn) else {
            return false;
        };
        cons.iter()
            .any(|k| self.recursive_fields(k).iter().any(|(_, inf)| *inf))
    }

    pub fn hubspoke(&self, name: &'static str) -> Ex {
        Ex::name(self.hubspoke_name(name))
    }

    /// A support name as it is written here: qualified where the module has a name of its own
    /// of that spelling, which antt would read instead.
    fn hubspoke_name(&self, name: &'static str) -> String {
        self.support2.borrow_mut().insert(name);
        if self.current_locals.borrow().contains(name) {
            self.qualified(HUBSPOKE_MODULE, name)
        } else {
            name.to_string()
        }
    }

    /// The two constructor lines that replace the squash constructor inside 'data D … where';
    /// 'target' is the printed 'D p̄'. Their three binders keep off the data type's parameter
    /// names ('avoid'), the words of 'target' and every spelling in 'taboo' (the set that no
    /// variable of the module may take).
    pub fn hub_spoke_ctor_lines(
        &self,
        target: &str,
        avoid: &[String],
        taboo: &HashSet<String>,
        lv: Trunc,
    ) -> String {
        self.fired("truncation");
        let sp = self.hubspoke_name(lv.sphere());
        let (hub, spoke) = (lv.hub(), lv.spoke());
        // binder names that no parameter of the data type uses (SetCoequalizer f g …), that are
        // no word of the target and that the module's taboo set does not hold
        let pick = |base: &str| {
            let mut n = base.to_string();
            while avoid.contains(&n)
                || taboo.contains(&n)
                || target
                    .split(|c: char| c.is_whitespace() || "(){}".contains(c))
                    .any(|t| t == n)
            {
                n.push('\'');
            }
            n
        };
        let (f, s, i) = (pick("f"), pick("s"), pick("i"));
        format!(
            "\n  {hub} : ({f} : {sp} → {target}) → {target}\n  {spoke} : ({s} : {sp}) → ({f} : {sp} → {target}) → ({i} : 𝕀) → {t} [ {i} = 0 ↦ {hub} {f} | {i} = 1 ↦ {f} {s} ]",
            t = if target.contains(' ') {
                format!("({target})")
            } else {
                target.to_string()
            }
        )
    }

    /// 'squash {ℓ…} : {params} → (x y : D p̄) → (p q : x ≡ y) → p ≡ q' (as the constructor's type
    /// was written — spelled out or 'isSet (D p̄)' / 'isGroupoid (D p̄)') as a definition over
    /// hub_spoke→IsSet / hub_spoke→IsGroupoid, emitted right after the data declaration of 'data'.
    pub fn squash_definition(
        &self,
        data: &QName,
        local: &str,
        sig: &Sig,
        pars: usize,
        lv: Trunc,
        cx: &mut Cx,
        m: &str,
    ) -> String {
        // Agda hides a constructor's parameters, and the original name used as a TERM
        // ('gtrunc x y', a Con, which carries no parameters) is printed without them (term.rs), so
        // the definition takes every parameter implicitly, whatever sig::compute decided for the
        // constructor's own type: stated through a definition ('isGroupoid (D p̄)') its syntactic
        // determinedness reading demotes them all, yet they ARE determined — by the (x y : D p̄)
        // pair squash_shape found through the definitions, which antt's check at the declaration
        // reaches by unfolding
        let mut sig = sig.clone();
        for b in sig.binders.iter_mut().take(pars) {
            if b.slot == super::sig::Slot::Explicit {
                b.slot = super::sig::Slot::Implicit;
            }
        }
        // Under --erasure Agda itself marks every parameter erased in a constructor's type, also
        // those that are printed as indices. (One that the source marks is a hole in the data type's
        // own head.)
        let agda_pars = match self.entry(data).map(|e| &e.defn) {
            Some(Defn::Data { pars, .. }) => *pars,
            _ => pars,
        };
        for b in sig.binders.iter_mut().take(agda_pars) {
            b.mark = None;
        }
        let sig = &sig;
        let head = self.signature_text_pub(local, sig, cx, m);
        // the left-hand side binds the parameters by name and nothing else
        let (_, _, mut names) = self.open_sig_pub(sig, pars, cx, m);
        let labels = super::decl::variables_beside_labels(sig, &mut names, cx);
        let mut lhs = vec![local.to_string()];
        for ((b, n), label) in sig.binders.iter().take(pars).zip(&names).zip(&labels) {
