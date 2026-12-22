































                        // binder later, u = 2, v = 1
                        // under the previous pair (…, u, v) x's type sees u = 1, v = 0; y's, one
                        is_d(&x.value, 0) && is_d(&y.value, 1)
                        is_path_of(&x.value, 1, 0) && is_path_of(&y.value, 2, 1)
                        None => return t,
                        return None;
                        return None;
                        Some(u) => t = u,
                        Visibility::Hidden
                        Visibility::Visible
                    "{name} is not in SUPPORT_NAMES"
                    .any(|t| t == n)
                    .filter(|a| a.info.visibility == Visibility::Visible)
                    .iter()
                    .nth(1)?;
                    .split(|c: char| c.is_whitespace() || "(){}".contains(c))
                    else {
                    if !ok {
                    let ok = if pairs == 0 {
                    let Term::Pi(y, _, t2) = self.unfold_to_shape((*t1).clone(), &is_path_of)
                    lhs.push(crate::antt::braced(&format!("{label} = {n}")))
                    lhs.push(n.clone())
                    match self.unfold_once(f, args) {
                    matches!(&*a.value, Term::Var(v, sp) if *v == pars - 1 - k + shift && sp.is_empty())))
                    omega: true,
                    pairs += 1;
                    relevant: true,
                    self.pattern_vars.borrow_mut().insert(n.clone());
                    self.pattern_vars.borrow_mut().insert(n.clone());
                    super::SUPPORT_NAMES.contains(&name),
                    ty = (*t2).clone();
                    visibility: if b.slot == super::sig::Slot::Explicit {
                    }
                    }
                    } else {
                    } else {
                    },
                    };
                    };
                "_".into(),
                && args.iter().enumerate().all(|(k, a)|
                && matches!(&*args[2].value, Term::Var(x, xs) if *x == a && xs.is_empty())
                && matches!(&*args[3].value, Term::Var(y, ys) if *y == b && ys.is_empty()))
                &dropped
                &Term::Var(10, vec![arg(Visibility::Visible, v(3))]),
                );
                .contains("spoke : (s' : Sp) → (f : Sp → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub f | i = 1 ↦ f s' ]")
                .starts_with("\n  hub₃ : (f' : Sp² → D f) → D f")
                // {ℓ}{ℓ'} n {A}{B} h …: h is the second visible argument
                1 + shift,
                _ => return None,
                _ => return None,
                _ => return t,
                _ => {}
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Hidden, Term::Unknown),
                arg(Visibility::Visible, Term::Unknown), // the literal 3
                arg(Visibility::Visible, v(10)),
                arg(Visibility::Visible, v(8)),
                assert!(
                b.slot = super::sig::Slot::Implicit;
                clean(&h.value).then(|| (*h.value).clone())
                EArg::Ex(d_ty),
                EArg::Ex(evid),
                EArg::Ex(f),
                EArg::Ex(f),
                EArg::Ex(fd),
                EArg::Ex(fd),
                EArg::Ex(hub_lambda(lv)),
                EArg::Ex(hub_lambda(lv)),
                EArg::Ex(hub_lambda(lv)),
                EArg::Ex(i),
                EArg::Ex(p),
                EArg::Ex(p),
                EArg::Ex(s),
                EArg::Ex(spoke_lambda(lv)),
                EArg::Ex(spoke_lambda(lv)),
                EArg::Ex(spoke_lambda(lv)),
                EArg::Ex(t),
                EArg::Ex(t),
                format!("({target})")
                info: crate::syntax::ArgInfo {
                let h = args
                n.push('\'');
                omega: true,
                out.push((j - npars, pis > 0));
                pis += 1;
                r#"(def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (unknown)) (arg hrw (unknown)) (arg vrw (var {a})) (arg vrw (var {b})))"#
                r#"(def ["Cubical.Foundations.Prelude.isGroupoid" 1406 15283807859016429579] (arg hrw (var 1)) (arg vrw (def ["T.E" 4 9])))"#
                r#"(def ["Cubical.Foundations.Prelude.isGroupoid" 1406 15283807859016429579] (arg hrw (var 1)) (arg vrw {D_A}))"#
                r#"(def ["Cubical.Foundations.Prelude.isProp" 1390 15283807859016429579] (arg hrw (var 1)) (arg vrw {D_A}))"#
                r#"(def ["Cubical.Foundations.Prelude.isSet" 1398 15283807859016429579] (arg hrw (var 1)) (arg vrw {D_A}))"#
                r#"(def ["T.D" 1 9] (arg hrw (var {})) (arg vrw (var {})))"#,
                Rc::new(Term::Var(*x + 1, vec![])),
                ref t if pairs > 0 && is_path_of(t, 1, 0) => return Trunc::of_pairs(pairs),
                relevant: true,
                shift
                super::sig::Slot::Explicit => {
                super::sig::Slot::Implicit => {
                t = body;
                target.to_string()
                Term::Def(f, args) if !is_path_of(&t, 1, 0) && !is_path_of(&t, 2, 1) => {
                Term::Pi(_, _, b) => ty = (*b).clone(),
                Term::Pi(x, _, t1) => {
                value: Rc::new(Term::Var(pars - 1 - k, vec![])),
                visibility: vis,
                Visibility::Visible,
                || taboo.contains(&n)
                || target
                }
                }
                }
                }
                },
            "\n  hub : (f : Cubical⋅Core⋅HubSpoke.Sp → D A) → D A\n  spoke : (s : Cubical⋅Core⋅HubSpoke.Sp) → (f : Cubical⋅Core⋅HubSpoke.Sp → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub f | i = 1 ↦ f s ]"
            "\n  hub : (f : Sp → D A) → D A\n  spoke : (s : Sp) → (f : Sp → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub f | i = 1 ↦ f s ]"
            "\n  hub₃ : (f : Sp² → D A) → D A\n  spoke₃ : (s : Sp²) → (f : Sp² → D A) → (i : 𝕀) → (D A) [ i = 0 ↦ hub₃ f | i = 1 ↦ f s ]"
            "\n  {hub} : ({f} : {sp} → {target}) → {target}\n  {spoke} : ({s} : {sp}) → ({f} : {sp} → {target}) → ({i} : 𝕀) → {t} [ {i} = 0 ↦ {hub} {f} | {i} = 1 ↦ {f} {s} ]",
            )
            )
            )),
            )),
            )),
            )),
            ),
            ),
            .any(|k| self.recursive_fields(k).iter().any(|(_, inf)| *inf))
            .collect();
            .enumerate()
            .find_map(|c| self.squash_shape(c, *pars).map(|lv| (c.clone(), lv)))
            .get(c)
            .is_some_and(|(d, _)| self.squash_of(d).is_some())
            .iter()
            .map(|(k, b)| crate::syntax::Arg {
            2 => Some(Trunc::Set),
            3 => Some(Trunc::Groupoid),
            [Ex::name("s"), Ex::name("f"), Ex::Dim(Dim::Var("i".into()))],
            ],
            ],
            ],
            ],
            _ => None,
            _ => None,
            _ => pars,
            b.mark = None;
            d_at(0),
            d_at(0),
            d_at(1),
            d_at(1),
            dep,
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &HashSet::new(), Trunc::Groupoid),
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &HashSet::new(), Trunc::Set),
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &HashSet::new(), Trunc::Set),
            em.hub_spoke_ctor_lines("D A", &["A".to_string()], &taboo, Trunc::Set)
            em.hub_spoke_ctor_lines("D f", &["f".to_string()], &HashSet::new(), Trunc::Groupoid)
            em.set_evidence(
            eq(0, 1)
            eq(1, 0)
            eq(1, 0)
            eq(1, 0),
            eq(1, 0),
            eq(1, 0),
            eq(1, 0),
            eq(1, 0),
            eq(2, 1),
            eq(2, 1),
            eq(2, 1),
            eq(2, 1),
            eq(2, 1),
            Ex::name(lv.spoke()),
            for name in [lv.sphere(), lv.truncated(), lv.dep_hub(), lv.dep_spoke()] {
            format!(
            format!(
            idx: 3,
            idx: 77,
            if b.slot == super::sig::Slot::Explicit {
            if matches!(t, Term::Def(f, _) if f == d) {
            info: ArgInfo {
            LamB::Plain("f".into()),
            LamB::Plain("i".into()),
            LamB::Plain("s".into()),
            let mut n = base.to_string();
            let mut pis = 0;
            let mut t: &Term = &b.ty;
            match &t {
            match b.slot {
            match ty {
            match ty {
            matches!(t, Term::Def(f, args) if (f.is(PATH_EQ) || f.is(CORE_PATH)) && args.len() == 4
            matches!(t, Term::Def(f, args) if f == data && args.len() == pars
            module_hash: 13958750333498793918,
            module_hash: 9,
            n
            name.to_string()
            None
            None
            r#"
            r#"(pi vrw "x" (def ["T.D" 1 9] (arg hrw (var 1)) (arg vrw (def ["T.E" 4 9]))) (pi vrw "y" (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (def ["T.E" 4 9]))) (pi vrw "p" {} (pi vrw "q" {} {}))))"#,
            r#"(pi vrw "x" {} (pi vrw "y" {} (pi vrw "p" {} (pi vrw "q" {} (pi vrw "r" {} (pi vrw "s" {} {}))))))"#,
            r#"(pi vrw "x" {} (pi vrw "y" {} (pi vrw "p" {} (pi vrw "q" {} (pi vrw "r" {} (pi vrw "s" {} {}))))))"#,
            return false;
            return false;
            return None;
            return None;
            return None;
            return Vec::new();
            return Vec::new();
            self.hubspoke(lv.dep_hub()),
            self.hubspoke(lv.dep_spoke()),
            self.hubspoke(lv.truncated()),
            self.qualified(HUBSPOKE_MODULE, name)
            shape(
            shape(&format!(
            shape(&format!(
            shape(&format!(
            Some(Defn::Data { pars, .. }) => *pars,
            Some(Term::Lam(Visibility::Visible, "_".into(), Rc::new(v(11))))
            Some(Trunc::Groupoid)
            Some(Trunc::Set)
            t = if target.contains(' ') {
            Term::Def(f, args) if f.is("Cubical.Foundations.HLevels.isOfHLevel→isOfHLevelDep") => {
            Term::Var(x, _) if !dropped.contains(x) => Some(Term::Lam(
            text: "Cubical.Foundations.HLevels.isOfHLevel→isOfHLevelDep".into(),
            text: "T.D.sq".into(),
            Trunc::Groupoid => "gpd_hub",
            Trunc::Groupoid => "gpd_spoke",
            Trunc::Groupoid => "hub_spoke→IsGroupoid",
            Trunc::Groupoid => "hub₃",
            Trunc::Groupoid => "spoke₃",
            Trunc::Groupoid => "Sp²",
            Trunc::Set => "hub",
            Trunc::Set => "hub_spoke→IsSet",
            Trunc::Set => "set_hub",
            Trunc::Set => "set_spoke",
            Trunc::Set => "Sp",
            Trunc::Set => "spoke",
            ty = self.unfold_to_shape(ty, &is_path_of);
            value: Rc::new(t),
            vec![
            vec![
            vec![
            vec![
            while avoid.contains(&n)
            while let Term::Pi(_, _, body) = t {
            {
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
            } else {
            })
            },
        &self,
        &self,
        &self,
        )
        )
        )
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        // '_≡_ {ℓ} {A} a b' or 'Path {ℓ} A a b' with a, b the variables at de Bruijn indices a, b
        // 'D p̄' at exactly the declaration's parameters (Agda makes a constructor quantify them
        // ('gtrunc x y', a Con, which carries no parameters) is printed without them (term.rs), so
        // (an erased constructor is left as written, where its mark is a hole: decl.rs data_decl)
        // (and for a spelling in the taboo set: a name part of an operator the module mentions, '_s_')
        // (binder names step aside for a parameter called f)
        // (bounded: the h-level definitions nest three deep; a cycle of definitions cannot come
        // Agda hides a constructor's parameters, and the original name used as a TERM
        // an unindexed type only: the hub of an indexed family would have to take its target's
        // argument — unless it mentioned the pattern's own variables
        // binder names that no parameter of the data type uses (SetCoequalizer f g …), that are
        // constructor between two point arguments, inside the schema as it stands when spelled
        // constructor the schema has as it stands; not rewritten
        // constructor's own type: stated through a definition ('isGroupoid (D p̄)') its syntactic
        // D p̄ under the parameters just opened (parameter k is the variable pars - 1 - k), with
        // determinedness reading demotes them all, yet they ARE determined — by the (x y : D p̄)
        // evidence 'λ _. Cgpd' (one binder further out)
        // first, in order), seen from under 'shift' further binders
        // for antt to refuse
        // four or more (2-groupoids, ∥_∥₄) have no support module yet and are left as written,
        // Helim.fun (gtrunc x y p q α β i j k) = isOfHLevel→isOfHLevelDep 3 Pgpd (fun x) … i j k:
        // Hrec.fun (gtrunc …) = Cgpd (fun x) … i j k: a variable head is constant-family
        // indices from somewhere, and no truncated indexed family is in view — left as written
        // isGroupoid of ANOTHER type is no truncation of D
        // its level arguments like any use of D in a term — built rather than read off the first
        // no word of the target and that the module's taboo set does not hold
        // one pair, (x y : T) → x ≡ y, is the propositional truncation: a recursive path
        // out (data_decl's ordinary path_target; written 'isProp T' by name it reaches antt as
        // out of Agda, but a bound costs nothing)
        // own head.)
        // pair squash_shape found through the definitions, which antt's check at the declaration
        // pairs of binders — (x y : D p̄), then (p q : x ≡ y), then (r s : p ≡ q) … — each after
        // proper binder, which a constructor typed 'isGroupoid (D p̄)' does not have
        // reaches by unfolding
        // sq : isGroupoid (D A) — three pairs of binders after unfolding: the groupoid truncation
        // sq : isProp (D A) — one pair: the propositional truncation, a recursive path
        // sq : isSet (D A) — two pairs: the set truncation, as before
        // squash₃ : (x y : D A) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s, as GroupoidTruncation.Base
        // that path type for the last pair
        // the definition takes every parameter implicitly, whatever sig::compute decided for the
        // the first typed by the path type between the previous pair's two variables, ending in
        // the left-hand side binds the parameters by name and nothing else
        // the support module's names each level asks for
        // those that are printed as indices. (One that the source marks is a hole in the data type's
        // under (Pgpd = 10, η* = 9, x … k = 8 … 0) the evidence is Pgpd, the second visible
        // Under --erasure Agda itself marks every parameter erased in a constructor's type, also
        // writes it (the hidden type arguments of _≡_ are not inspected; 'unknown' here)
        // written, like any constructor typed through a definition path_target does not open);
        // … nor is x y ranging over D at other arguments than the declaration's parameters
        // … the endpoints matter: (r s : p ≡ q) → s ≡ r is not the truncation
        ],
        assert!(
        assert!(
        assert!(em.support2.borrow().contains("Sp²") && em.support2.borrow().contains("Sp"));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(em.set_evidence(&body, &dropped), Some(v(10)));
        assert_eq!(em.set_evidence(&body, &tainted), None);
        assert_eq!(shape(&crossed), None);
        assert_eq!(shape(&other_args), None);
        assert_eq!(shape(&spelled), Some(Trunc::Groupoid));
        avoid: &[String],
        cons.iter()
        cons.iter()
        cx.pop(pars);
        cx: &mut Cx,
        data: &QName,
        em.current_locals.borrow_mut().insert("Sp".to_string());
        em.squash_shape(&sq(), 2)
        Ex::app(
        Ex::app(
        Ex::apply(
        Ex::apply(Ex::name(lv.hub()), [Ex::name("f")]),
        Ex::name(self.hubspoke_name(name))
        for ((b, n), label) in sig.binders.iter().take(pars).zip(&names).zip(&labels) {
        for (j, b) in sig.binders.iter().enumerate().skip(*npars) {
        for _ in 0..8 {
        for _ in 0..pars {
        for b in sig.binders.iter_mut().take(agda_pars) {
        for b in sig.binders.iter_mut().take(pars) {
        for lv in [Trunc::Set, Trunc::Groupoid] {
        format!(
        format!("{head}\n{} = {}", lhs.join(" "), antt::show(&body))
        if matches!(e.defn, Defn::DataCons { erased: true, .. }) {
        if self.current_locals.borrow().contains(name) {
        if self.sig(data)?.binders.len() != pars {
        is_path_of: &dyn Fn(&Term, usize, usize) -> bool,
        let (_, _, mut names) = self.open_sig_pub(sig, pars, cx, m);
        let (data, _) = self.ctors.get(c)?;
        let (f, s, i) = (pick("f"), pick("s"), pick("i"));
        let (hub, spoke) = (lv.hub(), lv.spoke());
        let agda_pars = match self.entry(data).map(|e| &e.defn) {
        let arg = |vis: Visibility, t: Term| Arg {
        let args: Vec<crate::syntax::Arg<Rc<Term>>> = sig.binders[..pars]
        let body = Ex::app(
        let body = Term::Def(
        let clean = |t: &Term| !dropped.iter().any(|x| t.mentions(*x));
        let crossed = format!(
        let d = format!(
        let d_at = |shift: usize| {
        let d_ty = self.term(&self.applied_to_params(data, sig, pars), cx, m);
        let dep = QName {
        let dropped: HashSet<usize> = (0..9).collect();
        let e = self.entry(c)?;
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let em = Emitter::new(&lib, &names, false);
        let eq = |a: usize, b: usize| {
        let head = self.signature_text_pub(local, sig, cx, m);
        let is_d = |t: &Term, shift: usize| {
        let is_path_of = |t: &Term, a: usize, b: usize| {
        let labels = super::decl::variables_beside_labels(sig, &mut names, cx);
        let lib = library(codomain);
        let lib = library(r#"(sort (set (var 1)))"#);
        let lib = library(r#"(sort (set (var 1)))"#);
        let lib = library(r#"(sort (set (var 1)))"#);
        let mut lhs = vec![local.to_string()];
        let mut out = Vec::new();
        let mut pairs = 0;
        let mut sig = sig.clone();
        let mut ty: Term = (*e.ty).clone();
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let names = Names::new(vec![]);
        let other_args = format!(
        let pick = |base: &str| {
        let sig = &sig;
        let Some((d, _)) = self.ctors.get(c) else {
        let Some((d, npars)) = self.ctors.get(c) else {
        let Some(Defn::Data { cons, .. }) = self.entry(d).map(|e| &e.defn) else {
        let Some(Defn::Data { pars, cons }) = self.entry(data).map(|e| &e.defn) else {
        let Some(sig) = self.sig(c) else {
        let sp = self.hubspoke_name(lv.sphere());
        let spelled = format!(
        let taboo: HashSet<String> = ["s".to_string()].into();
        let tainted: HashSet<usize> = (0..11).collect();
        let v = |k: usize| Term::Var(k, vec![]);
        Library::parse(&format!("{PRELUDE}{d}")).unwrap()
        local: &str,
        loop {
        lv: Trunc,
        lv: Trunc,
        m: &str,
        match body {
        match pairs {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        mut t: Term,
        out
        pars: usize,
        QName {
        self.ctors
        self.fired("truncation");
        self.support2.borrow_mut().insert(name);
        sig: &Sig,
        t
        taboo: &HashSet<String>,
        target: &str,
        Term::Def(data.clone(), args)
        use crate::syntax::{Arg, ArgInfo, Visibility};
        vec![
        vec![LamB::Plain("f".into())],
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
        }
        }
        }
        }
        } else {
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    "gpd_hub",
    "gpd_spoke",
    "hub_spoke→IsGroupoid",
    "hub_spoke→IsSet",
    "set_hub",
    "set_spoke",
    "Sp",
    "Sp²",
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    )
    )
    ) -> String {
    ) -> String {
    ) -> Term {
    // data D {ℓ} (A : Type ℓ) : Type ℓ with a point constructor and one more constructor 'sq'
    // isSet A = (x y : A) → isProp (x ≡ y), isProp A = (x y : A) → x ≡ y, Path A a b = PathP _ a b.
    // one-clause definitions over variable patterns, isGroupoid A = (a b : A) → isSet (Path A a b),
    // The h-level vocabulary as Agda dumps it from Cubical.Foundations.Prelude (cubical-0.9):
    // whose type past the two parameters is CODOMAIN (written under ℓ = var 1, A = var 0).
    /// 'D p̄' as an Agda term under D's 'pars' parameter binders (the first 'pars' of sig's).
    /// 'hub : (f : S₊ n → ∥ A ∥ n) → ∥ A ∥ n'.
    /// 'isGroupoid T' as often as it spells them out, and isGroupoid, isSet, isProp, Path are all
    /// 'squash {ℓ…} : {params} → (x y : D p̄) → (p q : x ≡ y) → p ≡ q' (as the constructor's type
    /// 'target' is the printed 'D p̄'. Their three binders keep off the data type's parameter
    /// (groupoids), as an Agda term in the clause's context: 'λ _. Bset' when the body is headed by
    /// (over PathP) that unfold_once would open.
    /// (Path T a b)', 'isSet X' ↦ '(x y : X) → isProp (x ≡ y)', 'isProp X' ↦ '(x y : X) → x ≡ y'.
    /// (t : T) → isOfHLevel n (P t), is convertible with the (t : T) → isSet (P t) / isGroupoid (P t)
    /// A path type is tested BEFORE unfolding, since '_≡_' and 'Path' are themselves definitions
    /// A support name as it is written here: qualified where the module has a name of its own
    /// a variable Bset (whose type is then isSet _ / isGroupoid _: the recursor into a constant
    /// Does this constructor belong to a data type rewritten to hub/spoke?
    /// else: a head it cannot unfold syntactically ends the reading, and the constructor is left as
    /// family), or the 'h' argument of isOfHLevel→isOfHLevelDep n h … (n = 2, 3; h's type,
    /// For a data type: its truncation constructor and the truncation's level, if any.
    /// From the body of a squash clause, the evidence that the target is a family of sets
    /// hub_spoke→IsSet / hub_spoke→IsGroupoid, emitted right after the data declaration of 'data'.
    /// Is c a constructor of a data type one of whose constructors has an infinitary field?
    /// Is constructor 'c' (of a data type with 'pars' parameters) of a truncation shape, and which?
    /// names ('avoid'), the words of 'target' and every spelling in 'taboo' (the set that no
    /// of that spelling, which antt would read instead.
    /// one-clause definitions over variable patterns, which unfold_once sees through (and nothing
    /// set_hub T hubλ spokeλ P f fᴰ  (gpd_hub … one level up)
    /// set_spoke T hubλ spokeλ P evid s f fᴰ i  (gpd_spoke … one level up)
    /// shapes squash_shape reads), or cannot be unfolded: 'isGroupoid T' ↦ '(a b : T) → isSet
    /// the generated constructors' names
    /// the hub and spoke methods of an eliminator into a family of sets / of groupoids
    /// The recursive fields of constructor c (positions among its proper arguments, past the
    /// The shape is read through definitions: the library states such constructors as 'isSet T' /
    /// the support lemma asks). None when the body has another shape or the evidence mentions a
    /// the support lemma the original constructor is defined by: T is a set / a groupoid
    /// the support module's sphere the spokes range over: the circle, the 2-sphere
    /// The two constructor lines that replace the squash constructor inside 'data D … where';
    /// type's parameters), and whether each is infinitary — a FUNCTION into the type,
    /// variable in 'dropped' (de Bruijn) — the squash pattern's own x y p q i j (r s k).
    /// variable of the module may take).
    /// was written — spelled out or 'isSet (D p̄)' / 'isGroupoid (D p̄)') as a definition over
    /// written).
    /// δ-unfold the head of a type until it is a Π or a path type between two variables (the two
    const D_A: &str = r#"(def ["T.D" 1 9] (arg hrw (var 1)) (arg vrw (var 0)))"#;
    const PRELUDE: &str = r#"
    Ex::lam(
    Ex::lam(
    fn a_constructor_typed_through_the_h_level_definitions_is_read_as_the_truncation_it_states() {
    fn beside_an_own_name_of_its_spelling_the_sphere_is_written_qualified() {
    fn dep_hub(self) -> &'static str {
    fn dep_spoke(self) -> &'static str {
    fn hubspoke_name(&self, name: &'static str) -> String {
    fn library(codomain: &str) -> Library {
    fn of_pairs(pairs: usize) -> Option<Trunc> {
    fn shape(codomain: &str) -> Option<Trunc> {
    fn sq() -> QName {
    fn the_family_of_groupoids_evidence_is_read_off_the_squash_clause_like_the_set_one() {
    fn the_groupoid_level_names_its_sphere_and_constructors_apart_from_the_set_level() {
    fn the_spelled_out_groupoid_truncation_is_read_like_the_defined_one() {
    fn the_support_names_list_holds_every_name_the_two_levels_write() {
    fn truncated(self) -> &'static str {
    fn unfold_to_shape(
    Groupoid,
    pub fn applied_to_params(&self, data: &QName, sig: &Sig, pars: usize) -> Term {
    pub fn dep_hub(&self, lv: Trunc, t: Ex, p: Ex, f: Ex, fd: Ex) -> Ex {
    pub fn dep_spoke(&self, lv: Trunc, t: Ex, p: Ex, evid: Ex, s: Ex, f: Ex, fd: Ex, i: Ex) -> Ex {
    pub fn hub(self) -> &'static str {
    pub fn hub_spoke_ctor_lines(
    pub fn hubspoke(&self, name: &'static str) -> Ex {
    pub fn in_infinitary_type(&self, c: &QName) -> bool {
    pub fn in_squashed_type(&self, c: &QName) -> bool {
    pub fn recursive_fields(&self, c: &QName) -> Vec<(usize, bool)> {
    pub fn set_evidence(&self, body: &Term, dropped: &HashSet<usize>) -> Option<Term> {
    pub fn sphere(self) -> &'static str {
    pub fn spoke(self) -> &'static str {
    pub fn squash_definition(
    pub fn squash_of(&self, data: &QName) -> Option<(QName, Trunc)> {
    pub fn squash_shape(&self, c: &QName, pars: usize) -> Option<Trunc> {
    Set,
    use crate::emit::Library;
    use crate::names::Names;
    use crate::syntax::{QName, Term};
    use std::collections::HashSet;
    use std::rc::Rc;
    use super::{Emitter, Trunc};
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
"#
"#;
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
(entry ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "A" (sort (set (var 0))) (pi vrw "_" (var 0) (pi vrw "_" (var 1) (sort (set (var 3)))))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0)))) (b "a" vrw (var 0)) (b "b" vrw (var 1))) (pats (arg hrw (pvar 3)) (arg vrw (pvar 2)) (arg vrw (pvar 1)) (arg vrw (pvar 0))) (def ["Agda.Primitive.Cubical.PathP" 110 17266683046914518736] (arg hrw (var 3)) (arg vrw (lam v "_" (var 3))) (arg vrw (var 1)) (arg vrw (var 0))))) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude.isGroupoid" 1406 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "_" (sort (set (var 0))) (sort (set (var 1)))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0))))) (pats (arg hrw (pvar 1)) (arg vrw (pvar 0))) (pi vrw "a" (var 0) (pi vrw "b" (var 1) (def ["Cubical.Foundations.Prelude.isSet" 1398 15283807859016429579] (arg hrw (var 3)) (arg vrw (def ["Cubical.Core.Primitives.Path" 16 13768523453856539829] (arg hrw (var 3)) (arg vrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0))))))))) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude.isProp" 1390 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "_" (sort (set (var 0))) (sort (set (var 1)))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0))))) (pats (arg hrw (pvar 1)) (arg vrw (pvar 0))) (pi vrw "x" (var 0) (pi vrw "y" (var 1) (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0))))))) (fixity non unrelated))
(entry ["Cubical.Foundations.Prelude.isSet" 1398 15283807859016429579] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "_" (sort (set (var 0))) (sort (set (var 1)))))) (function (clause (tel (b "ℓ" hrw (def ["Agda.Primitive.Level" 18 10880583612240331187])) (b "A" vrw (sort (set (var 0))))) (pats (arg hrw (pvar 1)) (arg vrw (pvar 0))) (pi vrw "x" (var 0) (pi vrw "y" (var 1) (def ["Cubical.Foundations.Prelude.isProp" 1390 15283807859016429579] (arg hrw (var 3)) (arg vrw (def ["Agda.Builtin.Cubical.Path._≡_" 12 15786302266282204606] (arg hrw (var 3)) (arg hrw (var 2)) (arg vrw (var 1)) (arg vrw (var 0))))))))) (fixity non unrelated))
(entry ["T.D" 1 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi vrw "A" (sort (set (var 0))) (sort (set (var 1)))))) (data 2 ["T.D.inc" 2 9] ["T.D.sq" 3 9]) (fixity non unrelated))
(entry ["T.D.inc" 2 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) (pi vrw "a" (var 0) (def ["T.D" 1 9] (arg hrw (var 2)) (arg vrw (var 1))))))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.D.sq" 3 9] (type (pi hrw "ℓ" (def ["Agda.Primitive.Level" 18 10880583612240331187]) (pi hrw "A" (sort (set (var 0))) {codomain}))) (data-cons ["T.D" 1 9] ω) (fixity non unrelated))
(entry ["T.E" 4 9] (type (sort (set (unknown)))) (axiom) (fixity non unrelated))
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!     hub   : (f : Sp → D p̄) → D p̄
//!     spoke : (s : Sp) (f : Sp → D p̄) (i : 𝕀) → D p̄ [ i = 0 ↦ hub f | i = 1 ↦ f s ]
//!     squash : (x y : D p̄) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s        (Agda's 'isGroupoid (D p̄)')
//!     squash : (x y : D p̄) (p q : x ≡ y) → p ≡ q                        (Agda's 'isSet (D p̄)')
//! 'squash x y p q i j' ('… r s i j k') is emitted as one 'elim' whose hub and spoke cases come from
//! and one of the groupoid-truncation shape, one pair of binders more,
//! as the same two constructors over its sphere Sp², named hub₃/spoke₃ (HoTT Book §7.3: the
//! Core/HubSpoke.antt, hand-written):
//! is generated as hub and spoke over the support module's circle Sp (port/cubical/src/Cubical/
//! n-truncation's spokes range over Sⁿ⁺¹; the subscript is the h-level, as in the library's
//! resp. hub_spoke→IsGroupoid (D p̄) hub₃ spoke₃), and a function whose Agda clauses matched
//! sets (groupoids)" evidence read off the Agda clause's body (decl.rs, trunc_elim).
//! the support module's discharge lemmas for that level, applied to the "target is a family of
//! Truncation-style higher inductive types. antt's schema has no recursive arguments of PATH
//! type, so a constructor of the set-truncation shape
//! ∥_∥₃/squash₃). The original name becomes a definition (squash = hub_spoke→IsSet (D p̄) hub spoke,
/// 'λ f. hub f': the constructor is handed to the support lemmas η-expanded (a constructor
/// (emit_module's taboo), and beside one of the module's own names of that spelling they are
/// and the support module use, so that the two levels can meet in one module (SetTruncation.
/// constant of a parametrized type is not a closed function term on its own)
/// final path: (x y : T) (p q : x ≡ y) → p ≡ q makes T a set, one more pair (r s : p ≡ q) → r ≡ s a
/// groupoid. It decides the sphere the spokes range over and every name the generated declaration
/// one level never shadow the other's.
/// Properties imports ∥_∥₂'s hub/spoke and declares rec→Gpd's groupoid-truncated H): the names of
/// rest): binders and parameters keep off them and an import so spelled is written qualified
/// The constructors this rewriting gives a truncation (Trunc::hub, Trunc::spoke).
/// The names of the support module that this rewriting writes as text (Trunc::sphere and the
/// Trunc's methods return is in the list.
/// Which truncation a squash-shaped constructor states, by the number of binder PAIRS before its
/// written qualified themselves (Emitter::hubspoke). A unit test below checks that every name
];
fn hub_lambda(lv: Trunc) -> Ex {
fn spoke_lambda(lv: Trunc) -> Ex {
impl Emitter<'_> {
impl Trunc {
mod tests {
pub const GENERATED_CONSTRUCTORS: [&str; 4] = ["hub", "spoke", "hub₃", "spoke₃"];
pub const HUBSPOKE_MODULE: &str = "Cubical.Core.HubSpoke";
pub const SUPPORT_NAMES: [&str; 8] = [
pub enum Trunc {
use crate::antt::{self, Dim, EArg, Ex, LamB};
use crate::syntax::{Defn, QName, Term, Visibility};
use std::collections::HashSet;
use std::rc::Rc;
use super::cx::Cx;
use super::Emitter;
use super::sig::Sig;
use super::term::{CORE_PATH, PATH_EQ};
}
}
}
}
}
}
