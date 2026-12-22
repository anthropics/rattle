










































































                            Draft::<ReadAs>::AName,
                            entry: quoted,
                            let mut names = Vec::new();
                            names.join("+")
                            Part::Item(item),
                            quoted,
                            refusal,
                            row.fields(&mut |name, _| names.push(name));
                            tc.def(d, &[]),
                        (
                        )
                        _ => "no struct".to_string(),
                        Data::Shaped(row) => {
                        Draft::<ReadAs>::ATerm,
                        it.term,
                        let no = Draft::<Failure>::EntryNotDetermined {
                        let refusal = Part::Open(Part::Tm(cx, it.term).into(), "this entry");
                        Part::Text(entry.text),
                        quoted,
                        return Err(no.at(entry.at).about(open));
                        tc.own_levels(it) == 0 && it.args.is_empty() && it.levels.is_empty()
                        }
                        };
                    ));
                    .advice()
                    .collect::<Vec<_>>()
                    .held(refusal);
                    .join(", "),
                    .map(|row| match row.data() {
                    .quoted(entry)
                    .term(goal)
                    .words("` yet: ")
                    .words("`");
                    .words("list a term, or the name of a definition with no level parameter");
                    candidates.extend(constant.map(|(d, item)| {
                    candidates.push((
                    if let Some(open) = tc.m.first_in_term(it.term) {
                    its_type,
                    let constant = plain.and_then(|it| Some((tc.definition(it)?.0, it.item)));
                    let it = tc.opened(it);
                    let plain = heads.first().filter(|it| {
                    read_as: read_as.part(),
                    tc.dropped(entry.text, it.term, it.ty);
                    written,
                    }
                    })
                    }));
                    });
                "about",
                "mutual\n  ev : ℕ → ℕ\n  ev zero = one\n  ev (suc n) = {call}\n\n  od : ℕ → ℕ\n  od n = {body}\n"
                "never",
                "tried",
                "what",
                "written+read_as+its_type, written+read_as+its_type".to_string()
                "{pre}t : (f : ℕ → ℕ) (b : Bool) → {goal}\nt f b = {call}\n"
                .about(Ok(open))),
                .at(tc.at)
                .part(),
                // (a row is a struct: its own fields by name, in their turn)
                _ => "something else".to_string(),
                all.push(it.term);
                assert_eq!(c.accepted(), accepted, "{body}: {}", said(&c));
                built: None,
                Data::Many(rows) => (rows.iter())
                Data::Term(term) => term.print().into_text(),
                Draft::<Tried> {
                identity: String::new(),
                its_type,
                its_type.or_else(to);
                its_type.which_it_is(to);
                keeps_its_imports: false,
                Kind::TacticRefused,
                let (labels, zero) = (tc.m.labels(head), tc.m.out().position(0));
                let body = around.replace('◌', &format!("{head} {arg}"));
                let c = check(&format!("f : ℕ → Bool → ℕ\nf n b = {body}\n"));
                let first = tc.mk(v::values::Node::Proj(term, zero));
                let head = tc.m.former(ty);
                let it = tc.opened(it);
                Made::of(tc.mk(v::values::Node::Rec(labels, &[first, first])))
                mode: Mode::Check,
                mode: Mode::Synth,
                named("assumption", Arc::new(Assumption)),
                named("bare", Arc::new(Last::Bare)),
                named("cut", Arc::new(Fits::Cut)),
                named("first", Arc::new(First)),
                named("fits", Arc::new(Fits::Plain)),
                named("function", Arc::new(Function)),
                named("leave", Arc::new(Leave)),
                named("like", Arc::new(Like)),
                named("never", Arc::new(Pick(false))),
                named("orelse", Arc::new(OrElse)),
                named("pick", Arc::new(Pick(true))),
                named("same", Arc::new(Same)),
                named("spelled", Arc::new(Fits::Spelled)),
                named("stated", Arc::new(Last::Stated)),
                named("then_assumption", Arc::new(Then(v::ours::assumption))),
                named("then_search", Arc::new(Then(v::ours::search))),
                named("twice", Arc::new(Last::Twice)),
                named("value", Arc::new(Value)),
                named("via", Arc::new(Via)),
                None => first(tc).and(tc.by_spelling(first)),
                Part::Word("`first` asks the kernel for the type of each entry in turn"),
                Part::Word("which entry of `first`'s list has the goal's type"),
                places: PLACES,
                places: PLACES,
                return Ok(Made::of(tm));
                shown: "a e",
                shown: "a e",
                Some(_) => None,
                syntax: Vec::new(),
                tc.at,
                tc.dropped(entry.text, it.term, it.ty);
                tc.hover("`first`: {it}", |_| vec![("it", Part::Tm(cx, tm))]);
                tc.note(at, "`first` took `{name}`", vec![("name", name)]);
                term: given.subjects[0].term,
                to.words("`").clause(whose);
                to.words("`first` cannot try `")
                to.words("`first`: no entry has the type `")
                to.words("`first`: no entry of the list can be tried")
                to.words("`function`: the type of this is not known yet");
                to.words("`function`: this has the type `").term(its_type);
                to.words("state it");
                ty: Some(ty),
                v::Class::NothingFound,
                v::Is::Name(heads) => {
                v::Is::Term(it) | v::Is::Where(it, _) => {
                whose: its_type.clone(),
                }
                }
                }
            !accepted,
            !c.accepted() && !said(&c).contains("internal"),
            !holed.accepted() && !said(&holed).contains("internal"),
            "(elim yes as (λ _. Id ℕ (orelse one ?) one → ℕ) [ true ↦ λ _. one | false ↦ λ _. one ]) refl",
            "(ℕ → Type 0) → ℕ",
            "`function`: the type of this is not known yet — it depends on ?0 (`_`); replace the `_` at 20:27 with the term it stands for, or state it".into(),
            "abbrev st : ⊥ → ℕ\nst e = ix (orelse (k Prim.assumption) (v one))",
            "f : P one → ℕ → ℕ\nf a b = ix (λ v. (λ (c : P one) (d : ℕ). the_n (like v)) a b)",
            "f : P one → ℕ → ℕ\nf a b = ix {n = one} (λ v. (λ (c : P one) (d : ℕ). the_n (like v)) a b)",
            "f : P one → ℕ\nf a = ix (λ v. let w : P one = via v in zero)",
            "f : ℕ → Bool → ℕ × ℕ → ℕ × Bool → {ty}\nf n b p q = {term}\n"
            "f : ℕ → ℕ\nf n = first_of (assumption, search (hl c))",
            "f : ℕ → ℕ\nf n = first_of (assumption, search (hl true))",
            "f : ℕ → ℕ\nf n = first_of (assumption, search (up c c))",
            "f : ℕ → ℕ\nf n = orelse (suc (search only (idl L))) n",
            "f {κ} : L {κ} → ℕ → ℕ\nf x n = first_of (assumption, search (up x c, hl c))",
            "first_of (assumption, cc only (by _ (orelse (first_of (hlevel, cc)) (suc true))))",
            "first_of (assumption, first (suc (never (suc true))))",
            "first_of (assumption, search only (by _ (orelse (hlevel only) (n n))))",
            "first_of (assumption, search only (by _ (orelse (hlevel only) ?)))",
            "first_of (assumption, search only (suc (orelse (two (search only yes) (suc n)) n)))",
            "first_of (assumption, search only (suc (orelse (two (search only yes) (suc true)) n)))",
            "first_of (first one, search only (first_of (never (suc true), cc)))",
            "first_of (pick (k (never (one)) (f B)), pick (f zero))",
            "first_of (pick (let q = one in (never (one), f B)), pick (let q = one in (zero, zero)))",
            "first_of (pick (λ x. let q : ℕ = never (one) in f B), pick (f))",
            "first_of (search only (by _ (orelse (hlevel only) ?)), assumption)",
            "first_of (search only (by cc, k (first_of (never (suc one), first one))), first one)",
            "first_of (search only (by cc, k (first_of (never (suc true), first one))), first one)",
            "first_of (search only (k (pick (k Prim.assumption))), first one)",
            "first_of (search only (k (pick (k Prim.assumption, suc true))), first one)",
            "first_of (search only (k (via (at Prim.assumption true))), first one)",
            "first_of (search only (k (via (k Prim.assumption))), first one)",
            "first_of (search only (k (via Prim.assumption)), first one)",
            "first_of (search only (suc (orelse (two (search only yes) (suc true)) n)), assumption)",
            "Host.Tactics" => Ok(PluginModule {
            "Host.Tactics" => vec![
            "let F = Id ℕ (orelse one ?) in let x : F one = refl in one",
            "let g = λ (x : Id ℕ (orelse one ?) one). one in g refl",
            "let m : ℕ = _ in let y : ℕ = orelse (two (search only yes) (via (k m n refl))) n in m",
            "let m : ℕ = _ in let y : ℕ = orelse (two (unfold one in one) (search only yes)) n in let e : Id ℕ m n = refl in y",
            "let T = Id ℕ (orelse one ?) one in let x : T = refl in one",
            "let T = Id ℕ one one in let x : T = refl in orelse one ?",
            "let y : Bool = _ in let r : ℕ = orelse (let s : ℕ = {row} in s) zero in let q : Id Bool y true = refl in r"
            "let y : Bool = _ in let r : ℕ = orelse ({row}) zero in let q : Id Bool y true = refl in r"
            "orelse (elim n [ zero ↦ search only yes | suc m ↦ m ]) n",
            "orelse (elim n [ zero ↦ search only yes | suc m ↦ true ]) n",
            "orelse (let a : Id ℕ n zero = search only yes in let b : ℕ = search in b) n",
            "orelse (let a : Id ℕ n zero = search only yes in let b : ℕ = search in suc true) n",
            "orelse (let y : Bool = _ in let r : ℕ = {row} in let q : Id Bool y true = refl in r) zero"
            "orelse (search only (k n zero (search only yes), suc n)) n",
            "orelse (search only (k n zero (search only yes), suc true)) n",
            "orelse (snd (snd (via one) (suc true)) (search only yes)) n",
            "orelse (suc (search only (k n zero (search only yes), suc n))) n",
            "orelse (suc (search only (k n zero (search only yes), suc true))) n",
            "orelse (two (let y : Type (_ ⊔ 1) = ℕ in n) (search only yes)) n",
            "orelse (two (search only yes) (orelse (two (search only yes) (suc true)) n)) n",
            "orelse (two (search only yes) (unfold one in true)) n",
            "orelse (two (unfold one in one) (search only yes)) n",
            "orelse (two (unfold one in true) (search only yes)) n",
            "orelse (two n (rw (kp n zero (search only yes), suc n) n)) n",
            "orelse (two n (rw (kp n zero (search only yes), suc true) n)) n",
            "orelse (two zero (search only (k n zero (search only yes), suc true))) n",
            "st : (e : ⊥) → Id ℕ (ix (orelse (k Prim.assumption) (v one))) zero\nst e = refl",
            "st : (e : ⊥) → Id ℕ (ix {n = zero} (orelse (k Prim.assumption) (v zero))) zero\nst e = refl",
            "st : Id ℕ (ix (orelse (k Prim.assumption) (v one))) one\nst = refl",
            "st : Id ℕ (ix {n = zero} (orelse (k Prim.assumption) (v zero))) zero\nst = refl",
            "write the `_` at 20:32, which no tactic chooses; `function`: this has the type `(x : ℕ) × ?0 f x` — here `?0` is the `_` written at 20:32".into(),
            "{ANY}x : (f : (A : Type 0) → A) → ℕ\nx f = let y = function {term} in zero\n"
            "{body}: {}",
            "{call}: {}",
            "{EMPTY}t : (F : ¬ ℕ → Type 0) (h k : ¬ ℕ) (x : F h) (g : ℕ → ℕ → ℕ) (a b : ℕ) → Path ℕ a b → Path ℕ (g a (of F k x one one)) (g b (of F k x one one))\nt F h k x g a b e = {body}\n"
            "{EMPTY}t : (F : ¬ ℕ → Type 0) (h k : ¬ ℕ) → F h → ℕ\nt F h k x = {tactic} (of F k x one one, suc one)\n"
            "{term}: {}",
            "{text}: {}",
            "{text}: {}",
            "{t}p : (x : ℕ) → Id ℕ (t x) zero\nunfolding t at\np x = refl\n"
            "λ F. let T = F (orelse one ?) in one",
            "ℕ × ℕ",
            "ℕ → ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            (
            (
            (
            ("goal", "ℕ → ℕ".to_string()),
            (_, Some(open)) => Err(Draft::<NoFunction>::OfAnUnknownType { its_type }
            (by.can_write("M.yes").as_deref(), by.can_write("N.yes")),
            (Some("one"), "ℕ".to_string())
            (Some("yes"), "Bool".to_string()),
            (Some("yes"), None)
            (v::values::View::Pi(..), _) => Ok(Made {
            )
            ));
            ));
            ),
            ),
            );
            );
            .at(tc.at)),
            .expect("each root is a library");
            1,
            1,
            [given.subjects[0].term, given.subjects[0].ty].map(|t| tc.m.eval_in(tc.cx.env, t));
            ],
            _ => &[Shape {
            _ => Err(Draft::<NoFunction>::OfAnotherType {
            _ => Err(format!("no module {name}")),
            _ => Vec::new(),
            assert_eq!(c.accepted(), accepted, "{call}: {}", said(&c));
            by,
            by,
            c.decls.last().map(|d| d.status),
            code,
            code,
            code,
            Failure::EntryNotDetermined { entry, refusal } => {
            Failure::NoEntryFits { goal, .. } => {
            Failure::NothingToTry => {
            Failure::VARIANTS,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            fields,
            fields,
            Fits::Cut => (tc.within(10, |tc| tc.by_spelling(endless))).or_else(|| first(tc)),
            Fits::Plain => first(tc),
            Fits::Spelled => match tc.within(0, first) {
            for (arg, accepted) in [("n", true), ("b", false)] {
            goal: Part::Val(cx, goal),
            if let v::Is::Term(it) = &entry.is {
            if tc.m.conv_ty(cx.depth as usize, ty, goal) {
            Last::Bare => Made::of(term),
            Last::Stated => &[Shape {
            Last::Stated => Made { term, ty: Some(ty) },
            Last::Twice => {
            leaves_unread,
            leaves_unread: true,
            let c = check(&format!(
            let call = call.replace('B', argument);
            let its_type = Part::Clipped(Part::Val(cx, ty).into(), 60);
            let quoted = Part::Clipped(Part::Text(entry.text).into(), 60);
            let text = format!(
            let ty = tc.infer(cx, tm).expect("it was read");
            let ty = tc.m.type_at(cx, l);
            match &entry.is {
            match datum.data() {
            matches,
            matches: true,
            mode: Mode::Check,
            mode: Mode::Check,
            mode: Mode::Check,
            mode: Mode::Check,
            mode: Mode::Synth,
            name,
            name: name.into(),
            NoFunction::OfAnotherType { its_type, whose } => {
            NoFunction::OfAnUnknownType { its_type } => {
            NoFunction::VARIANTS,
            None => Err(No::in_words(tc.at, "no variable has the goal's type")),
            places: &[],
            places: &[Place::List],
            places: &[Place::Term, Place::Term],
            places: &[Place::Term],
            places: &[Place::Term],
            reads,
            reads: Reads::Applied,
            return Err(Draft::<Failure>::NothingToTry.at(at));
            return Err(No::new(
            said(&c)
            said(&c)
            said(&c)
            said(&c)
            said(&c).contains("expected type"),
            said(&c).contains("not yet determined"),
            said(&check(&text))
            said(&holed)
            shown,
            shown,
            shown,
            shown,
            shown,
            shown: "",
            shown: "a b",
            shown: "e",
            shown: "e",
            shown: "L",
            Some("function-of-an-unknown-type"),
            Some("function-of-another-type"),
            Some(l) => Ok(Made::of(tc.var(cx, l))),
            Some(status),
            spared,
            subjects: &[],
            subjects: &[],
            tc.m.first_open(ty).is_none() && tc.m.conv_ty(cx.depth as usize, ty, tc.goal)
            tc.m.meter.tick(1);
            term: given.subjects[0].term,
            term: tc.m.quote_at(tc.cx, it, ty),
            tried.push(
            tried: Part::List(tried),
            true
            true
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            true,
            ty: Some(ty),
            ty: Some(ty),
            wrong.push(format!("{body}: {} {}", zero.accepted(), said(&alone)));
            wrong.push(format!("{call}: {}", said(&c)));
            |tc: &mut v::Tc| (all.iter()).position(|&t| tc.check(tc.cx, t, tc.goal).is_ok());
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
            },
            },
            }],
            }],
        ""
        "(value (let w : (i : 𝕀) → ℕ → ℕ = λ i _. zero in w)) 0",
        "(value (let w : (ℕ → ℕ) × ℕ = (λ _. zero, zero) in w)).0",
        "(value (let w : ℕ → ℕ = λ _. zero in w))",
        "(value (value (let w : (ℕ → ℕ) × ℕ = (λ _. zero, zero) in w)).0)",
        "`a`, or else `b`"
        "`assumption`: no variable has the goal's type"
        "`cc`, or else another"
        "`e`"
        "`e`, by way of an unknown"
        "`e`, or a part of it"
        "`e`, which must be a function"
        "`first` cannot try `idn _` yet: this entry is not yet determined — it mentions ? (`_`)"
        "`first`: no entry has the type `ℕ → ℕ`"
        "a plug-in whose tactics take the handle apart".into()
        "abbrev f : Bool → ℕ\nf n = let y : _ = orelse Prim.assumption zero in suc y",
        "ap : (A : Type 0) → Id (Type 0) A (ℕ → ℕ) → A → ℕ\nap A e g = zero\n\nf : ℕ\nf = let A : Type 0 = _ in via (ap A refl (λ x. x))",
        "at {ℓ} : (A : Type ℓ) → A → ℕ\nat A a = zero\n\nf : ℕ\nf = at _ (via (suc zero))",
        "at {ℓ} : Type ℓ → ℕ\nat A = zero\n\nf : ℕ\nf = at (pick (ℕ → ℕ))",
        "at {ℓ} : Type ℓ → ℕ\nat A = zero\n\nf : ℕ\nf = at (via ℕ)",
        "data D (n : ℕ) : Type 0 where\n  d : D n\n\ndn : (n : ℕ) → D n\ndn n = d\n\nf : D zero\nf = let n : ℕ = _ in via (dn n)",
        "f : (b : _) → Id ℕ (orelse Prim.assumption zero) zero → Id Bool b b → ℕ\nf b q e = zero",
        "f : Bool → ℕ\nf n = let g : _ → ℕ = λ x. orelse (suc Prim.assumption) zero in g n",
        "f : Bool → ℕ\nf n = let g : _ → ℕ = λ x. orelse Prim.assumption zero in g n",
        "f : ℕ → ℕ\nf n = let g : _ → ℕ = λ x. pick (suc x) in g n",
        "f : ℕ → ℕ\nf n = let g : _ → ℕ = λ x. via x in g n",
        "f : ℕ → ℕ\nf n = let m : ℕ = _ in let k : ℕ = suc m in via ((λ (q : Id ℕ m n). k) refl)",
        "f : ℕ → ℕ\nf n = let m : ℕ = _ in pick ((λ (q : Id ℕ m n). suc m) refl)",
        "f : ℕ → ℕ\nf n = let m : ℕ = _ in via ((λ (q : Id ℕ m n). m) refl)",
        "f : ℕ → ℕ\nf n = let y : ℕ = _ in let w : ℕ = via (suc y) in let q : Id ℕ y n = refl in w",
        "f : ℕ → ℕ\nf n = pick (let y : ℕ = _ in let q : Id ℕ y n = refl in y)",
        "f : ℕ → ℕ\nf n = via (let y : ℕ = _ in let q : Id ℕ y n = refl in y)",
        "g : ℕ → ℕ → ℕ\ng zero m = m\ng (suc n) m = (g n) (orelse m ELSE)".to_string(),
        "Host"
        "let h : P x = mkP in orelse (two (tell x refl) (Prim.assumption only h)) one",
        "let r : ℕ = first_of (search only (kz (search only yes) x refl), search only one) in let e : Id ℕ x zero = refl in r",
        "orelse ((λ (y : _). suc zero) true) zero".to_string(),
        "orelse (at (λ y. first_of (search only (l2 cc), Prim.assumption)) true) zero".into(),
        "orelse (let g : _ → ℕ = λ y. Prim.assumption in g true) zero".into(),
        "orelse (let g : _ → ℕ = λ y. search in g true) zero".into(),
        "orelse (two (tell x refl) (search only yes)) one",
        "the first entry of `L` that checks"
        "the first entry of `L` that has the goal's type"
        "the first entry of `L`"
        "the first entry of `L`"
        "the innermost variable that has the goal's type"
        "the innermost variable"
        "the value of `e`"
        "this entry is not yet determined — it mentions ? (`_`)"
        "{notes:?}"
        &[Shape {
        &[Shape {
        &[Shape {
        &[Shape {
        &[Shape {
        &self,
        &self,
        &self,
        &self,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("(ℕ → ℕ) → ℕ", "λ g. let k = g (orelse one ?) in k", spared),
        ("Bool", "bare n b", false),
        ("Bool", "bare n yes", false),
        ("Bool", "stated n b", false),
        ("cc", true),
        ("f : P one → ℕ → ℕ\nf a b = like p", true),
        ("f : ℕ → ℕ\nf n = first_of (never (hl c), assumption)", true),
        ("f : ℕ → ℕ\nf n = Prim.assumption (idl L)", true),
        ("f : ℕ → ℕ\nf n = search only (hl c)", false),
        ("first", "`first` took `of F k x one one`"),
        ("first_of (assumption, first (suc (never (suc ?))))", false),
        ("first_of (assumption, pick (suc ?))", false),
        ("first_of (assumption, pick (suc n))", true),
        ("first_of (assumption, pick (suc true))", false),
        ("first_of (cc, simp e)", true),
        ("first_of (first one, never (by cc))", true),
        ("first_of (never (at _), first one)", true),
        ("first_of (never (by cc), first one)", true),
        ("first_of (never (by cc, suc true), first one)", false),
        ("first_of (never (suc ?), assumption)", false),
        ("first_of (never (suc n), assumption)", true),
        ("first_of (never (suc true), assumption)", false),
        ("first_of (pick (at (by cc) true), first one)", false),
        ("first_of (pick (by cc), cc)", false),
        ("first_of (pick (by cc), first one)", true),
        ("first_of (pick (by cc, suc true), first one)", false),
        ("first_of (pick (suc ?), assumption)", Status::HasHoles),
        ("Host.Tactics.cut", "entry 0"),
        ("Host.Tactics.fits", "entry 0"),
        ("Host.Tactics.spelled", "entry 1"),
        ("let m : ℕ = via ? in via m", Status::HasHoles),
        ("orelse (by (search only one) (λ x. x)) n", true),
        ("orelse (let a : ℕ = search only yes in suc a) n", true),
        ("orelse (let a : ℕ = search only yes in suc true) n", true),
        ("orelse (rw (k n) (suc true)) n", false),
        ("orelse (snd (same (suc true)) (search only yes)) n", false),
        ("orelse (snd (suc (via one)) (search only yes)) n", true),
        ("orelse (snd (suc (via true)) (search only yes)) n", false),
        ("orelse (snd (via (suc true)) (search only yes)) n", false),
        ("orelse (snd (via true) (search only yes)) n", false),
        ("orelse (two (by _ n) (search only yes)) n", false),
        ("orelse (two (search only yes) (search only yes)) n", true),
        ("orelse (two (search only yes) (suc n)) n", true),
        ("orelse (two (search only yes) (suc true)) n", true),
        ("orelse (two (search only yes) (via (suc true))) n", true),
        ("orelse (two (search only yes) _) n", true),
        ("orelse (two (suc true) (search only yes)) n", false),
        ("pick (suc ?, suc n)", Status::HasHoles),
        ("pick (suc ?, suc true)", Status::Rejected),
        ("pick (suc n)", true),
        ("pick (suc n, suc ?)", false),
        ("pick (suc n, suc true)", false),
        ("Prim.assumption", false),
        ("simp e", true),
        ("suc (ix (orelse (w Prim.assumption) (v one)))", false),
        ("suc (via (via ?))", Status::HasHoles),
        ("Type 0", "Id ℕ (orelse one ?) one", shown),
        ("Type 0", "orelse ℕ ?", shown),
        ("via (suc (true ?))", Status::Rejected),
        ("via (suc ?)", Status::HasHoles),
        ("via ?", Status::HasHoles),
        ("ℕ × ℕ", "twice p (n, b)", false),
        ("ℕ × ℕ", "twice p (n, one)", true),
        ("ℕ × ℕ", "twice p q", false),
        ("ℕ → Type 0", "Id ℕ (orelse one ?)", shown),
        ("ℕ → Type 0", "λ n. Id ℕ (orelse one ?) n", shown),
        ("ℕ", "(stated p (n, b)).0", false),
        ("ℕ", "(stated p p).0", true),
        ("ℕ", "(stated p q).0", false),
        ("ℕ", "bare n n", true),
        ("ℕ", "first_of (leave (zero), leave (zero, suc ?))", shown),
        ("ℕ", "leave (zero, suc ?)", shown),
        ("ℕ", "leave (zero, suc true)", spared),
        ("ℕ", "let k = suc (orelse one ?) in k", spared),
        ("ℕ", "let x : Id ℕ (orelse one ?) one = refl in one", shown),
        ("ℕ", "orelse (leave (zero, one)) ?", spared),
        ("ℕ", "orelse (leave (zero, suc ?)) one", shown),
        ("ℕ", "orelse one ?", spared),
        ("ℕ", "stated n n", true),
        (by.tactic().map(|t| t.spelled()), by.class()),
        (Some("first"), Class::NotDeterminedYet)
        ))
        ))
        ));
        ));
        ));
        ));
        ));
        ));
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        )?))
        )?))
        .and_then(Matter::by_a_tactic)
        .and_then(Matter::by_a_tactic)
        .and_then(Matter::by_a_tactic)
        .at(at))
        .collect();
        .collect();
        .expect("a tactic's own finding");
        .expect("a tactic's own finding");
        .expect("a tactic's own finding");
        .expect("something is refused")
        .find_map(|d| d.errors.first())
        .find_map(|d| d.errors.first())
        .flat_map(|d| d.notes.iter().map(|n| n.1.as_str()))
        .map(|t| (t.written.text(), t.its_type.print().into_text()))
        .map_or(String::new(), |e| e.message.finding())
        // (it does not hold while it waits for what is open outside the call, and then the call gives no term)
        // (the plug-in's one module is an empty text, which it does not build)
        [
        [
        ]
        ]
        ];
        _ = tc.unify(Some(tc.goal), value, e);
        _: &Bracket<'_>,
        _: &Bracket<'_>,
        _: &mut antt_elab::fmt::FmtScope<'_>,
        _: &mut Scope<'_, '_, '_>,
        assert!(
        assert!(
        assert!(
        assert!(!check(&text("_")).accepted(), "{inner}");
        assert!(!said(&c).contains("internal"), "{call}: {}", said(&c));
        assert!(!said(&c).contains("internal"), "{text}: {}", said(&c));
        assert!(c("zero").accepted(), "{text}");
        assert!(c.accepted(), "{text}: {}", said(&c));
        assert!(check(&text("zero")).accepted(), "{inner}");
        assert!(cx.depth < first && first < second);
        assert!(tc.m.solution(blank).is_none());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((&*said(&c), notes(&c)[0]), ("", took));
        assert_eq!((c.accepted(), tells), (false, told), "{body}: {no}");
        assert_eq!(block("orelse one ?"), block("one"), "{call}");
        assert_eq!(c.accepted(), accepted, "{call}: {}", said(&c));
        assert_eq!(c.accepted(), accepted, "{call}: {}", said(&c));
        assert_eq!(c.accepted(), accepted, "{term}: {}", said(&c));
        assert_eq!(c.accepted(), accepted, "{text}: {}", said(&c));
        assert_eq!(c.accepted(), accepted, "{text}: {}", said(&c));
        assert_eq!(c.accepted(), accepted, "{text}: {}", said(&c));
        assert_eq!(f.status, status, "{call}: {}", said(&c));
        assert_eq!(said(&check(&text)), "", "{then}");
        Assumption.shapes()
        at: At,
        at: At,
        by: &mut dyn antt_elab::matter::Makes,
        by: &mut dyn antt_elab::matter::Makes,
        check_with(&entry, "M", &mut resolve, CheckOptions::on(stack))
        code: &str,
        code: &str,
        const PLACES: &[Place] = &[Place::Term, Place::Term];
        entry: Quoted,
        Err(Draft::<Failure>::NoEntryFits {
        false
        fields,
        fields.push((
        fields: &[(String, antt_elab::matter::Part)],
        fields: &[(String, antt_elab::matter::Part)],
        First.runs()
        First.shapes()
        First.shapes()
        First.shapes()
        for (argument, accepted) in [("b", false), ("one", true)] {
        for (tm, name, written, read_as) in candidates {
        for around in ["◌", "unfold one in ◌", "h\n  where\n    h : ℕ\n    h = ◌"] {
        for entry in given.list.iter().flatten() {
        for entry in given.list.iter().flatten() {
        format!(
        format!(
        format!(
        format!("at (λ y. orelse (let s : ℕ = {row} in s) zero) true"),
        format!("first_of (search only zero, search only (let y : {ty} = Prim.assumption in zero))")
        format!("orelse (at (λ y. {row}) true) zero"),
        format!("orelse (let g : _ → ℕ = λ y. {row} in g true) zero"),
        format!("orelse (let g : Bool → ℕ = λ y. {row} in g true) zero"),
        format!("orelse (orelse (let g : _ → ℕ = λ y. {row} in g true) zero) zero"),
        format!("t : ℕ\nt = orelse (suc ({})) ELSE", row("_")),
        format!("t : ℕ\nt = orelse (suc ({})) ELSE", row("Void")),
        format!("t : ℕ\nt = orelse ({}) ELSE", row("Void")),
        goal: ShownTerm,
        if !self.0 {
        if c.accepted() != accepted || said(&c).contains("internal") {
        if candidates.is_empty() {
        if zero.accepted() || !alone.accepted() {
        let (blank, unknown, value) = tc.blank(tc.goal, tc.at);
        let (cx, _) = (tc.cx, given);
        let (cx, goal, at) = (tc.cx, tc.goal, tc.at);
        let (cx, last) = (tc.cx, tc.cx.depth - 1);
        let (first, second) = (tc.rigid(tc.goal).0, tc.rigid(tc.goal).0);
        let (reads, matches, leaves_unread) = (antt_elab::tactic::Reads::OnDemand, false, true);
        let [it, ty] =
        let about = e.undetermined().is_some();
        let alone = check(&t);
        let block = |body: &str| {
        let by = e.message.matter().and_then(Matter::by_a_tactic);
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!(
        let c = check(&format!("abbrev f : {ty}\nf = {body}\n"));
        let c = check(&format!("f : ℕ → ℕ\nf n = {call}\n"));
        let c = check(&format!("f : ℕ → ℕ\nf n = {call}\n"));
        let c = check(&format!("{pre}f : ℕ → ℕ\nf n = {call}\n"));
        let c = check(&format!("{pre}x : ℕ\nx = {call}\n"));
        let c = check(&format!("{pre}{text}\n"));
        let c = check(&format!("{pre}{text}\n"));
        let c = check(&format!("{pre}{text}\n"));
        let c = check(&format!("{text}\n"));
        let c = check(&format!("{text}\n"));
        let c = |it| check(&format!("{pre}{}\n", text.replace("ELSE", it)));
        let code = by.map(|by| by.finding().code());
        let e = (c.decls.iter().flat_map(|d| &d.errors)).next()?;
        let e = tc.checked(given.rests[0], tc.goal)?;
        let e = tc.m.eval_in(tc.cx.env, e);
        let endless = |tc: &mut v::Tc| loop {
        let f = c.decls.last().expect("f");
        let first =
        let fits = |&l: &u32| {
        let found = match self {
        let head = tc.m.force(ty);
        let holed = c("?");
        let its_type = Part::Val(tc.cx, ty);
        let k = found.ok_or_else(|| No::in_words(tc.at, "no entry fits"))?;
        let mut all = Vec::new();
        let mut candidates = Vec::new();
        let mut resolve = WithPlugins::new(Box::new(MemoryModules(texts)), plugins)
        let mut tried = Vec::new();
        let named = |name: &str, code: Arc<dyn Tactic>| NamedTactic {
        let no = said(&c);
        let plugins = Plugins::new(vec![Arc::new(Host)]).expect("one plug-in");
        let says = [
        let t = format!("{pre}t : ℕ → ℕ\nt x = {body}\n\n");
        let tells = no.contains("are equal (also in the law fields of a record), which");
        let term = tc.rest(given.rests[0], Some(ty));
        let text = format!("t : (A : Type 0) → A → A\nt = Host.Tactics.{then}\n");
        let text = given.list.iter().flatten().next().expect("an entry").text;
        let text = |x| format!("{pre}t : ℕ → ℕ\nt n = orelse (let x : ℕ = {x} in {inner}) n\n");
        let texts = Map::from_iter([("Host.Tactics".to_string(), String::new())]);
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
        let ty = tc.m.type_at(cx, last - 1);
        let zero = check(&format!(
        match (0..cx.depth).rev().find(fits) {
        match (tc.m.view(head), tc.m.blocker(head)) {
        match name {
        match name {
        match self {
        match self {
        match self {
        notes[1].starts_with("`first` has chosen a term"),
        Ok(Made {
        Ok(Made {
        Ok(Made::of(all[k]))
        Ok(Made::of(tc.checked(text, tc.goal)?))
        Ok(Made::of(tc.var(cx, last)))
        Ok(Made::of(unknown))
        Ok(match self {
        panic!("{by:?}")
        panic!("{by:?}")
        Pick(true).answer(tc, given)
        plus.to_string(),
        refusal: HeldMessage,
        return e.message.finding();
        rows,
        Runs::asking(&[&[true, false]])
        Runs::asking(&[&[true]])
        Runs::asking(&[&[true]])
        Runs::asking(&[&[true]])
        Runs::asking(&[])
        Runs::asking(&[])
        Runs::asking(&[])
        Runs::asking(&[])
        Runs::asking(&[])
        said(&check("f : (n : same ℕ) → same Bool\nf n = true\n")),
        said(&check("g : Bool → ℕ\ng b = assumption\n")),
        said(&check("x : ℕ → ℕ\nx = first (yes, one)\n")),
        Same.shapes()
        Same.shapes()
        Some((
        Some((
        Some((code, e.message.to_string(), e.related.len(), about))
        Some(antt_elab::session::Child::among(["Host.Tactics"], name))
        Some(at.found(antt_elab::matter::of_code::<Failure>(
        Some(at.found(antt_elab::matter::of_code::<NoFunction>(
        Some(Runs::Code {
        Some(Runs::Code {
        Some(Runs::OrElse)
        tc.checked(given.rests[0], ty)?;
        tc.doing = Part::Form("in-words", says.into());
        tc.note(tc.at, "entry {k}", vec![("k", Part::Number(k as i128))]);
        tc.options = v::ours::OF_SEARCH.into();
        told("(f (ℕ × _))"),
        told("(f _)"),
        tried: Vec<Tried>,
        unnumbered(refusal.message().finding()),
        unnumbered(said(&open)),
        unreachable!("it exports no syntax")
        unreachable!("it exports no syntax")
        v::ours::cc(tc, v::Given::default()).or_else(|_| self.0(tc, v::Given::default()))
        Via.shapes()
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
        })
        })
        })
        })
        })
        };
        };
        };
        };
        };
        }]
        }]
        }]
        }]
        }]
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
    ) -> Option<ElabError> {
    ) -> Option<ElabError> {
    ) -> Result<antt_elab::build::Node, antt_elab::plugin::Refusal> {
    ) -> Result<String, antt_elab::plugin::Refusal> {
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
    // (first: the matter still says what the error means, and the words say no more than the data)
    // (the error still names the unknown that it waits for: that is what lets such a call wait)
    // a stranger's: each field by its name
    // an entry that is a term
    // an entry whose type holds an unknown that nothing decides
    // its other refusal, which has no field: a list of which nothing can be tried (`idl` has a level parameter)
    // its own refusal shows a term
    // the elaborator's refusal of an entry comes through
    // …and a host reads it as data
    /// a term, which it elaborated
    /// An entry is not determined yet, so no kernel can be asked for its type. The elaborator's own refusal says which unknown is open.
    /// No entry has the goal's type.
    /// No entry of the list can be tried: each is the name of something that is no plain constant.
    /// the bare name of a definition
    /// The term's type is an open unknown.
    /// The term's type is no function type.
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    AName,
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(!error.reclassed());
    assert!(!said(&check("x : same zero\nx = zero\n")).is_empty());
    assert!(!said(&check("x : ℕ\nx = first (suc true, one)\n")).is_empty());
    assert!(error.message.added().is_empty());
    assert!(error.undetermined().is_some());
    assert!(matches!(by.as_a(), Some(Failure::NothingToTry)), "{by:?}");
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(&*goal.print(), "ℕ → ℕ");
    assert_eq!(by.class(), Class::CallIllFormed);
    assert_eq!(by.class(), Class::NothingFound);
    assert_eq!(by.finding().code(), "first-no-entry-fits");
    assert_eq!(by.tactic().map(|t| t.spelled()), Some("first"));
    assert_eq!(entry.text(), Some("idn _"));
    assert_eq!(error.message.since(), antt_elab::message::Since::Whole);
    assert_eq!(notes[0], "`first` took `one`");
    assert_eq!(said(&c), "");
    assert_eq!(said(&check("f : ℕ → Bool → ℕ\nf n b = assumption\n")), "");
    assert_eq!(said(&check("f : ℕ → ℕ\nf n = first (yes, n)\n")), "");
    assert_eq!(said(&check("x : same ℕ\nx = suc zero\n")), "");
    assert_eq!(said(&check("x : ℕ\nx = via (suc zero)\n")), "");
    assert_eq!(said(&check(&format!("{set}x : ℕ\nx = first Mine\n"))), "");
    assert_eq!(said(&nothing), "`first`: no entry of the list can be tried");
    assert_eq!(told("(any ℕ)"), None);
    ATerm,
    Bare,
    by.finding().fields(&mut |name, datum| {
    const ANY: &str = "any : (A : Type 0) → ℕ → A → A\nany A n a = a\n\n";
    Cut,
    EntryNotDetermined = "first-entry-not-determined" in TacticRefused, NotDeterminedYet {
    explained(&check("x : ℕ → ℕ\nx = first (yes, one)\n"));
    fn answer(&self, tc: &mut v::Tc<'_, '_>, _: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
    fn build(
    fn children(&self, name: &str) -> Option<Vec<antt_elab::session::Child>> {
    fn describe(&self) -> String {
    fn finding(
    fn finding(
    fn format(
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn root(&self) -> &str {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn runs(&self) -> Option<Runs> {
    fn sees_all(&self) -> bool {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn shapes(&self) -> &'static [Shape] {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
    fn word(&self, to: &mut Wording) {
    fn word(&self, to: &mut Wording) {
    for (body, told) in [
    for (call, accepted) in [
    for (call, accepted) in [
    for (call, accepted) in [
    for (call, status) in [
    for (goal, call) in [
    for (tactic, took) in [
    for (text, accepted) in [
    for (text, accepted) in [
    for (text, accepted) in [
    for (ty, body, status) in [
    for (ty, term, accepted) in [
    for body in [
    for call in ["od n", "ev n"] {
    for head in [
    for inner in [
    for text in [
    for text in [
    for text in [
    for then in ["then_assumption", "then_search"] {
    if let Some(e) = &c.stopped {
    let (spared, shown) = (Status::Admitted, Status::HasHoles);
    let by = (error.message.matter())
    let by = (error.message.matter())
    let by = (first_error(&nothing).message.matter())
    let c = check("x : ℕ\nx = first (yes, one)\n");
    let entry = format!("{PRE}{decls}");
    let error = first_error(&open);
    let error = first_error(c);
    let mut fields = Vec::new();
    let mut wrong = Vec::new();
    let mut wrong = Vec::new();
    let notes: Vec<&str> = (c.decls.iter())
    let nothing = check("idl {ℓ} : (A : Type ℓ) → A → A\nidl A a = a\n\nx : ℕ\nx = first idl\n");
    let open = check("idn : (A : Type 0) → A → A\nidn A a = a\n\nx : ℕ\nx = first (idn _, one)\n");
    let plus = "infixl 6 ◌⊕◌\n◌⊕◌ : ℕ × ℕ → ℕ → ℕ\n(k , zero) ⊕ m = m\n(k , suc n) ⊕ m = app ((orelse k ELSE , n) ⊕◌)";
    let pre = "data L {ℓ} : Type ℓ where\n  c : L\n\nhl {ℓ} : L {ℓ} → ℕ\nhl a = zero\n\nup {a (b ≥ a + 1)} : L {a} → L {b} → ℕ\nup x y = zero\n\nidl {ℓ} : (A : Type ℓ) → A → A\nidl A x = x\n\n";
    let pre = "data P (n : ℕ) : Type 0 where\n  p : P n\n\nabbrev ix : {n : ℕ} → (P n → ℕ) → ℕ\nix {n} k = n\n\nthe_n : ℕ → ℕ\nthe_n n = n\n\n";
    let pre = "data V : ℕ → Type 0 where\n  v : (n : ℕ) → V n\n\nk : ⊥ → V zero\nk e = v zero\n\nabbrev ix : {n : ℕ} → V n → ℕ\nix {n} x = n\n\n";
    let pre = "data Void : Type 0 where\n\napp : (ℕ → ℕ) → ℕ\napp f = f zero\n\n";
    let pre = "k : (a b : ℕ) → Id ℕ a b → ℕ\nk a b e = a\n\nkp : (a b : ℕ) → Id ℕ a b → Path ℕ a a\nkp a b e = λ i. a\n\ntwo : ℕ → ℕ → ℕ\ntwo a b = a\n\nsnd : {A B : Type 0} → A → B → B\nsnd a b = b\n\nabbrev T : Bool → Type 0\nT true = ℕ → ℕ\nT false = ℕ\n\nby : (b : Bool) → T b → ℕ\nby b t = zero\n\ndata V : ℕ → Type 0 where\n  v : (n : ℕ) → V n\n\nw : ⊥ → V zero\nw e = v zero\n\nabbrev ix : {n : ℕ} → V n → ℕ\nix {n} x = n\n\n";
    let pre = "k : ℕ → ℕ → ℕ\nk _ _ = zero\n\n";
    let pre = "k : ℕ → ℕ\nk n = n\n\nby : Path ℕ zero (suc zero) → ℕ\nby p = zero\n\nat : (m : ℕ) → Path ℕ m m → ℕ\nat m p = m\n\n";
    let pre = "l2 : Path ℕ zero one → Path ℕ zero zero\nl2 a = λ i. zero\n\nat : {A : Type 0} → (A → ℕ) → A → ℕ\nat g a = g a\n\n";
    let pre = "two : ℕ → ℕ → ℕ\ntwo a b = a\n\ntell : (x : ℕ) → Id ℕ x zero → ℕ\ntell x e = zero\n\nkz : ℕ → (a : ℕ) → Id ℕ a zero → Bool\nkz n a e = true\n\ndata P (n : ℕ) : Type 0 where\n  mkP : P n\n\n";
    let row = "first_of (cc (l2 cc), Prim.assumption only x)";
    let row = |ty| {
    let rows: Vec<(Option<&str>, String)> = (tried.iter())
    let set = "ruleset Mine = (yes, one)\n\n";
    let Some(Failure::EntryNotDetermined { entry, refusal }) = by.as_a() else {
    let Some(Failure::NoEntryFits { goal, tried }) = by.as_a::<Failure>() else {
    let told = |term: &str| {
    let unnumbered = |said: String| said.replace(|c: char| c.is_ascii_digit(), "");
    NoEntryFits = "first-no-entry-fits" in TacticRefused, NothingFound {
    NothingToTry = "first-nothing-to-try" in TacticRefused, CallIllFormed,
    OfAnotherType = "function-of-another-type" in TacticRefused, CallIllFormed { its_type: ShownTerm, whose: Reason },
    OfAnUnknownType = "function-of-an-unknown-type" in TacticRefused, NotDeterminedYet { its_type: Box<Undetermined> },
    Plain,
    pub its_type: ShownTerm,
    pub read_as: ReadAs,
    pub written: Quoted,
    Spelled,
    Stated,
    Twice,
    Vec::from_iter((c.decls.iter()).flat_map(|d| d.notes.iter().map(|n| n.1.as_str())))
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
    })
    });
    },
    },
    };
    };
    };
    };
  suc : ℕ → ℕ
  true false : Bool
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A tactic from outside this crate gets what antt's own tactics get. This file is a crate of its own, so
//! that it compiles shows that what it names is public: the task's handle, its machine, and refusals as data.
/// `assumption`: the innermost variable of the context whose type the kernel finds equal to the goal.
/// `cut L` is `fits L` after work by spelling that was broken off.
/// `first L`: the first entry of `L` whose type the kernel finds equal to the goal. An entry is a term, the bare name of a
/// `fits L`: the first entry of `L` that `tc.check` takes at the goal; `spelled L` asks by spelling, after `fits` was broken off and has then asked;
/// `function e`: `e`, if its type is a function type.
/// `leave L`: as `pick L`, and the other entries are not read.
/// `like e`: `e` is checked at the type of the last variable but one, and the last is the term.
/// `orelse a b`: `a`, or `b` if a call in `a` finds nothing.
/// `pick L`: the first entry of `L`, checked against the goal; `never L` looks at nothing and finds nothing.
/// `same e`: `e`, with the type that it states.
/// `then`: antt's `cc`, and after its no another of antt's tactics.
/// `value e`: the value of `e`, read back, with the type that `e` states.
/// `via e`: an unknown of the goal's type, solved by `e`.
/// A block whose one hole is in reserve, and is not read, is a finished block.
/// A call that has its text checked, or tries it, waits for what later text decides.
/// A call whose shape states its own type may stand where a type is read: in a signature, and at a binder.
/// A fault that stands past a refused call of an entry is no reason to go on.
/// A finding may hold the clause on the unknowns that a shown value has, or the unknown that a type is. The error then names where each was introduced, and it is about an unknown that is open.
/// A hole in a term in reserve that is never read is spared in a body, but in no type there and in no entry.
/// A hole in a text that it has checked is shown at the type that it was checked against.
/// A hole in reserve is not spared beside a call that gave no term in a row's lists, nor in a recursive call however it is written.
/// A last term has the type at which it was asked, whatever the call makes of it.
/// A row goes past a call that is refused in the text of a call that reads on demand, and all that text is read.
/// A term that is tried and undone is read as far as the call that found nothing; the lists of a call that is tried are read whole.
/// A text that is checked at a type of the tactic's choosing decides nothing outside the call.
/// An entry that goes into no term is put to the kernel over the levels that it leaves open.
/// An entry that was tried, with the type that the kernel found for it. (A row of a list is a struct: no tuple is a datum.)
/// antt's own tactics type by spelling, also in a row, and say so; `assumption` tries that equation last.
/// definition with no level parameter. (It knows nothing of sets: where a set's name is written it is given the members.)
/// goal, and `twice a e` is its first part twice.
/// How `first` read an entry. (One of a few things is a small enum.)
/// In a signature the term that is tried decides nothing around it.
/// The binders that `cc` has entered are no hypotheses of what is called after it.
/// The first error; empty if all is admitted.
/// The list of a call that reads on demand is read also where `first_of` does not make the call, or goes past it.
/// What `first` finds: its failures as data. After each code stand the kind of the error that is made of it, and what sort of failure it is.
/// What `function` finds.
/// What a HOST does with a tactic's failure: whose it is; what sort, without knowing the tactic; the typed enum, if it knows the tactic; the fields by name, if it does not.
/// What has stopped a row or a term with a reserve stops what is around it.
/// What is applied to a term that a call gives with its type is compared with that type.
/// What is made of a last term `e` that is asked at the type of `a`: `stated a e` is `e` with that type, `bare a e` is `e` at the
/// What is typed because any two proofs of a negation are equal is typed to `check`, `infer` and `sort`, but in `by_spelling`.
/// Where nothing but its own text would decide what it goes by, it is refused.
/// Which term stands does not turn on when a blank is told.
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
antt_elab::shaped! {
const EMPTY: &str = "of : (F : ¬ ℕ → Type 0) (h : ¬ ℕ) → F h → ℕ → ℕ → ℕ\nof F h x m n = m\n\n";
const PRE: &str = "\
data Bool : Type 0 where
data ℕ : Type 0 where
enum Fits {
enum Last {
fn a_blank_that_is_told_later_does_not_move_the_branch() {
fn a_call_that_states_its_type_may_stand_where_a_type_is_read() {
fn a_fault_past_a_refused_call_stands() {
fn a_hole_in_reserve_is_not_spared_past_a_refused_entry() {
fn a_hole_in_reserve_is_shown_in_a_type_and_in_an_entry() {
fn a_hole_in_reserve_makes_no_sketch_of_a_block() {
fn a_hole_in_what_it_has_checked_is_a_hole() {
fn a_last_term_is_compared_with_what_was_asked() {
fn a_list_that_is_read_on_demand_is_read_in_any_case() {
fn a_row_goes_past_a_refusal_in_what_is_read_on_demand() {
fn a_term_that_is_given_with_its_type_stands_under_it() {
fn a_term_that_is_undone_is_read_up_to_the_call_that_found_nothing() {
fn a_try_in_a_signature_waits_for_its_goal() {
fn a_type_of_its_choosing_decides_nothing_outside() {
fn an_entry_is_asked_about_over_its_levels() {
fn antts_tactics_type_by_spelling() {
fn check(decls: &str) -> Checked {
fn explained(c: &Checked) {
fn first_error(c: &Checked) -> &ElabError {
fn it_gives_no_term_while_what_it_goes_by_is_open() {
fn it_goes_on_after_a_no_of_cc() {
fn it_is_given_the_members_of_a_set() {
fn it_makes_an_unknown_and_solves_it() {
fn it_reads_declarations_asks_the_kernel_and_tells() {
fn it_tells_of_unknowns_as_data() {
fn it_types_by_the_kernels_rule_unless_it_asks_by_spelling() {
fn it_waits_for_what_later_text_decides() {
fn it_walks_the_context() {
fn notes(c: &Checked) -> Vec<&str> {
fn said(c: &Checked) -> String {
fn what_has_stopped_inside_is_not_gone_past_outside() {
from Host.Tactics use first, via, assumption, same, function, pick, never, orelse, like, leave, stated, bare, twice, value
impl Plugin for Host {
impl Tactic for Assumption {
impl Tactic for First {
impl Tactic for Fits {
impl Tactic for Function {
impl Tactic for Last {
impl Tactic for Leave {
impl Tactic for Like {
impl Tactic for OrElse {
impl Tactic for Pick {
impl Tactic for Same {
impl Tactic for Then {
impl Tactic for Value {
impl Tactic for Via {
impl Worded for Failure {
impl Worded for NoFunction {
one : ℕ
one = suc zero
pub enum Failure of a tactic {
pub enum NoFunction of a tactic {
pub enum ReadAs {
pub struct Tried {
struct Assumption;
struct First;
struct Function;
struct Host;
struct Leave;
struct Like;
struct OrElse;
struct Pick(bool);
struct Same;
struct Then(fn(&mut v::Tc<'_, '_>, v::Given) -> v::Res<Made>);
struct Value;
struct Via;
use antt_elab::elab::error::ElabError;
use antt_elab::hash::Map;
use antt_elab::matter::clauses::Undetermined;
use antt_elab::matter::reason::Reason;
use antt_elab::matter::{Class, Data, HeldMessage, Matter, Quoted, ShownTerm, Worded, Wording};
use antt_elab::plugin::{Bracket, NamedTactic, Plugin, PluginModule, Plugins, Scope, WithPlugins};
use antt_elab::session::{CheckOptions, Checked, MemoryModules, Status, check_with};
use antt_elab::tactic::on_values::{self as v, Made, No, Part};
use antt_elab::tactic::{At, Draft, Mode, Place, Shape, Tactic};
use antt_elab::tactic::{Kind, Reads, Runs};
use std::sync::Arc;
yes : Bool
yes = true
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
