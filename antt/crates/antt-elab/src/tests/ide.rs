





































































































































































































































































































































































































                        "{at}: {:?} {:?} {:?}",
                        ([(_, whole)], [_]) => format!("{word}={whole}"),
                        ([], [DefSite::ThisFile(at)]) => format!("{word}@{}", at.start),
                        .with_max_steps(max_steps),
                        .with_max_steps(max_steps),
                        .with_max_steps(max_steps),
                        a.definition(at)
                        a.hover(at),
                        other => format!("{word}?{other:?}"),
                        t.kind,
                    "Fits=p.Fits.Fits w32=p.W.W.w32".to_string(),
                    "narrow=p.Fits.narrow c@{c} size=p.Fits.Box.size c@{c} w32=p.W.W.w32 Box=p.Fits.Box"
                    "{lines}"
                    "{} hover types for {n} binders",
                    ));
                    ..crate::session::CheckOptions::on(stack)
                    ..crate::session::CheckOptions::on(stack)
                    .analyze(&p, &s);
                    .with_cache(cache)
                    a.info_count()
                    a.info_count() >= n,
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    assert_eq!(it.of.is_none(), typed.is_some(), "{text}");
                    assert_eq!(it.proofs_left, text.contains("same"), "{text}");
                    at.to_string(),
                    Box::new(modules),
                    cache: Some(c),
                    d.kind.clone(),
                    d.severity,
                    dirs.push(p);
                    dirs.push(p);
                    files.push(p);
                    format!("host.generated.{}", stem.expect("a name")),
                    format!("{c} ≈=p.Fits.◌≈◌ {c}")
                    let at = t.span.start;
                    let rel = p.strip_prefix(root).unwrap().to_string_lossy().into_owned();
                    let rel = p.strip_prefix(root).unwrap().to_string_lossy().into_owned();
                    let word = &text[it.span.start as usize..it.span.end as usize];
                    limit: None,
                    match (&it.items[..], &it.sites[..]) {
                    name.to_string(),
                    names.to_string(),
                    out.insert(rel, std::fs::read(&p).unwrap());
                    out.insert(rel, std::fs::read(&p).unwrap());
                    out.push(format!(
                    record_info: true,
                    record_info: true,
                    room: 20_000,
                    Some(std::slice::from_ref(&joined)),
                    stack.push(p);
                    TokenKind::Definition,
                    told.as_deref(),
                    vec![site.clone()],
                    }
                !d.message.starts_with(crate::report::INTERNAL_NOTE),
                "(basic.Data.Monoid) Monoid (A : Type 0) : Type 0",
                "(basic.Data.Monoid) ℕ+ : Monoid ℕ",
                "(basic.Data.Nat) ℕ : Type 0",
                "(basic.Data.Nat.Double) double : ℕ → ℕ",
                "(par.Data.Par) nested : Box (Box ℕ)\"",
                "\"again : Box (Box ℕ)\"",
                "\"inner : Box (Box ℕ)\"",
                "d",
                "Fam".to_string(),
                "instantiated: Some(\"Box (Box ℕ)\")",
                "narrow=p.Fits.narrow Box=p.Fits.Box Fits=p.Fits.Fits w32=p.W.W.w32 Fits=p.Fits.Fits size=p.Fits.Box.size"
                "src/Data/Par.antt\", span: Span { start: 51, end: 54 } } }",
                "{marks}: {}",
                "{name}"
                "{name}: {origin:?}"
                "{text}"
                "{}: {text}: {from_source:#?}",
                "{}: {}",
                && (n.words()).contains("shows no types inside this declaration")
                &[inner("  d : D", "d"), inner("  d : E", "d")].concat(),
                &p,
                &p,
                &s,
                &src,
                &src,
                &src,
                &text,
                &text[n.span.start as usize..n.span.end as usize],
                (
                (color, sites),
                (colored(name), a.definition(at(name))),
                (Err(why), Err(begins)) if why.starts_with(begins) => {}
                (Ok(it), Ok(text)) if it.text == text => {
                (public, public && brought.unfoldable),
                (public, public && unfolds),
                (std::fs::remove_file(&moved).or_else(|_| std::fs::write(&moved, ""))).unwrap();
                (t, a.hover(at), a.definition(at))
                )
                )
                )
                )
                )
                )
                ))
                );
                );
                ..antt_ide::Brought::new(
                ..crate::session::CheckOptions::on(stack)
                ..crate::session::CheckOptions::on(stack)
                ..crate::session::CheckOptions::on(stack)
                ..crate::session::CheckOptions::on(stack)
                ..crate::session::CheckOptions::under(
                ..crate::session::CheckOptions::under(
                ..crate::session::CheckOptions::under(
                .analysis(&path, main);
                .analysis(&path.display().to_string(), text);
                .and_then(|l| l.split(" :").next());
                .ends_with("so raise that limit and run them again)"),
                .expect("a binder's type")
                .expect("a name's signature")
                .expect("declared")
                .filter(|d| d.severity == antt_ide::Severity::Error)
                .keeping_the_session()
                .keeping_the_session()
                .lines()
                .map(|d| d.kind);
                .map(|g| Vec::from_iter(g.parts.0.iter().map(shown))),
                .next()
                .span
                .with_cache(Some(crate::session::Cache { dir, threads }))
                .with_cache(Some(crate::session::Cache { dir, threads }))
                .with_cache(Some(crate::session::Cache { dir, threads: 0 }))
                .with_cache(Some(crate::session::Cache { dir, threads: 0 }))
                // (a name in a printed type, placed in the imported module's file: `data Box`)
                // (hover types recorded for the nest: at least one per binder)
                // (room for `keep`'s own two long types, of about 9,000 bytes each)
                [
                [DefSite::ThisFile(at)] => at.start,
                ]
                _ => panic!("{made:?}, where {expected:?} was expected"),
                _ => u32::MAX,
                a.definition(off(&text, ctx, &brought.name))
                a.hover(at).expect("a binder's type").declared_cut
                arena,
                arena,
                arena,
                assert!(
                assert!(brought.iter().all(|b| b.name != name), "{lines}");
                assert_eq!(
                assert_eq!(a.brings(at).as_deref(), Some(brought), "{lines}: {glob}");
                assert_eq!(a.joins(at), Some(Vec::new()), "{lines}: {glob}");
                assert_eq!(brought.len(), 7, "{lines}");
                assert_eq!(errors(&a), [], "{lines}");
                assert_eq!(seen.names_shown(at as u32 + 4, &said), names);
                Box::new(resolve.expect("each root is a library")),
                brought.name
                cache: cache.clone(),
                cache: Some(crate::session::Cache { dir: d, threads: 0 }),
                Constructor,
                copy(&e.path(), &dest);
                crate::session::CheckOptions {
                crate::session::CheckOptions {
                crate::session::try_check_with((&path, main), &module, &mut *found, (opts, false));
                crate::session::try_check_with(text, &module, &mut *found, (opts.clone(), false));
                d.message
                Default::default(),
                Default::default(),
                Default::default(),
                f.display(),
                false => format!("Is A (same {x})"),
                false,
                for t in a.tokens() {
                format!(
                format!("{:?} {places:?}", a.diagnostics())
                format!("{all:?} {:?}", a.changed_files())
                format!("{leaf}{of_the_glob}from {glob}\n"),
                format!("{name} : {}", goal.glued)
                format!("{of_the_glob}from {glob}\n{leaf}"),
                format!("{} is {id}", &text.1[at.start as usize..at.end as usize])
                format!("{}: {} = {}", it.site.text(text.1), it.lhs, it.rhs)
                from_source.iter().any(|l| l.contains(text)),
                if p.is_dir() {
                if p.is_dir() {
                if p.is_dir() {
                kind(&a, &text, ctx, &brought.name),
                let (_, names) = seen.declared(item).expect("a signature");
                let (name, goal) = (g.name.clone().unwrap(), g.goal.as_ref().unwrap());
                let _ = of("r0", u32::MAX);
                let a = analyze(&src);
                let a = analyzed_at(&dir, "F", &text, None);
                let a = crate::ide::Surface::on_stack(stack)
                let a = it.analyze(&path, &text);
                let all = (a.diagnostics(), a.tokens(), Vec::from_iter(places));
                let at = &main[d.span.start as usize..d.span.end as usize];
                let at = off(&src, &format!("keep{k} x{k} = zero"), &format!("x{k}"));
                let at = off(&text, glob, glob);
                let at = t.span.start;
                let at = text.find('?').expect("a hole") as u32;
                let brought = a.brings(at).expect("a glob");
                let item = seen.items_at(text.find(set).expect("named") as u32)[0];
                let modules = crate::session::ProjectModules::new(project.clone(), 0);
                let mut a = it.analyze(&path, &text);
                let mut out = vec![format!("{:?}", a.diagnostics())];
                let names = d.message.find('`').map_or("", |i| &d.message[i..]);
                let of = |name, at| surface.contents((&path, &text), &seen, at, name);
                let one = |it: crate::ide::NameShown| {
                let p = e.expect("entry").path();
                let p = e.path();
                let p = e.path();
                let places = (0..text.len() as u32).map(|at| (a.hover(at), a.definition(at)));
                let places = (0..text.len() as u32).map(|at| a.hover(at));
                let places = Vec::from_iter(places);
                let seen = surface.analysis(&path, &text);
                let stem = path.file_stem().and_then(|stem| stem.to_str());
                let surface = crate::ide::Surface::on_stack(stack).with_cache(cache);
                let surface = surface.past_holes().keeping_the_session();
                let t = super::OnCpu::start();
                let text = &g.goal.as_ref().unwrap().glued;
                let told = a.joins(at);
                matches!(origin, crate::session::ModuleOrigin::Artifact { .. }),
                message: "`?0` is the implicit argument {A} of `apply`, introduced here".into(),
                message: "`?1` is the implicit argument {B} of `apply`, introduced here".into(),
                message: "checking this text decided the value of a `_` the message shows".into(),
                message: "checking this text decided the value of a `_` the message shows".into(),
                message: "this `_` was given the value the message shows".into(),
                message: "this `_` was given the value the message shows".into(),
                n.site.clone(),
                NAMES.map(|name| of(name, at))
                None,
                None,
                None,
                None,
                None,
                None,
                Ok((
                out
                path,
                path,
                path.display()
                path: nat.display().to_string(),
                record_info: true,
                record_info: true,
                record_info: true,
                record_info: true,
                record_info: true,
                record_info: true,
                seen_from_beside(&dir, &text, &format!("from m.F use {name}")),
                seen_from_beside(&dir, &text, &format!("from m.F use {}", brought.name)),
                session_wanted: false,
                Some((stated?.to_path_buf(), crate::span::Span::default()))
                Some(c),
                span: at_apply,
                span: at_apply,
                span: span(src, "decided = let c : ℕ = _ in k3 (len c one", "one"),
                span: span(src, "decided = let c : ℕ = _", "_"),
                span: span(src, "probed = let c : ℕ = _ in k3 (len c one", "one"),
                span: span(src, "probed = let c : ℕ = _", "_"),
                span: Span::new(place, place + 4),
                src: dir.join("host"),
                stack,
                stack,
                stack,
                std::fs::copy(e.path(), dest).unwrap();
                std::fs::create_dir_all(moved.parent().unwrap()).unwrap();
                t.elapsed()
                text = format!("{MODS_OF_MARKED_F}{lines}");
                told(&text, names),
                told(term, a.names_shown(k, term)),
                told(text, a.names_shown(g.span.start, text))
                true => format!("Is A (same {{A = A}} {x})"),
                unfoldable,
                Vec::from_iter(goals),
                Vec::from_iter(names.into_iter().flat_map(|it| it.items).map(|it| it.1))
                Vec::from_iter(names.into_iter().map(one)).join(" ")
                whole,
                whole_types,
                whole_types: Some(crate::report::WholeTypes {
                }
                }
                }
                }
                }
                } else if p.extension().is_some_and(|x| x == "antt") {
                } else {
                } else {
                }),
                },
                },
                };
             abbrev f : ℕ → ℕ\nf a = {lets}{body}\n"
             abbrev keep : {{A : Type 0}} → A → ℕ → ℕ\nkeep x n = n\n\
             abbrev t : (a_b : ℕ) → Vc a_b → (a_b : ℕ) → (a_b' : ℕ) → ℕ\n\
             abbrev u : (n : ℕ) → Vc n → ℕ\nu n w = n\n\n\
             data Tk {{Y : Type 0}} (y : Y) : Type 0 where\n  tk : Tk y\nabbrev taken : {{Y : Type 0}} (y : Y) → Tk y → ℕ\ntaken y t = zero\n\
             t = λ a_b. λ q. λ a_b. λ a_b'. {body}\n"
            !(d.notes.iter()).any(|(_, n)| n.contains("shows no types inside this declaration")),
            !inside().any(|i| i.ty == crate::elab::TYPE_NOT_SHOWN),
            !inside().any(|i| i.ty.contains('?')),
            "(do k λ x. (do s; x); z)",
            "(do s; k (λ x. x) do s; z)",
            "(do\n      k λ x. do\n        s\n        x\n      z)",
            "(do\n      s\n      k (λ x. x) do\n        s\n        z)",
            "(let x : N = (do s; z) in x)",
            "(let x : N = do\n          s\n          z\n      in x)",
            "(n : ℕ) → Vec ℕ n → ℕ",
            "(r (record { a = (do s; z) ; b = z }))",
            "(r (record { a = do\n          s\n          z\n        ; b = z }))",
            ")".repeat(steps)
            "`l.H1`, `l.H2`, `l.H3`, 1 more".to_string()
            "`l.H4`, `l.H1`, `l.H2`, 1 more".to_string()
            "`l.Other` does not stand below `l.F`",
            "`one` comes by two globs and means two things",
            "A",
            "abbrev keep{k} : P ({long}) → ℕ\nkeep{k} x{k} = zero\n"
            "abbrev pub f : Type 0 → Type 0\nf A = {! h A !}\n",
            "abbrev x : Type 1\nx = Type 0\n",
            "already fixes part of its value",
            "At zero record {car = w.car; op = λ x x'. w.op x x'}",
            "b",
            "b",
            "basic.Data.Nat.Double"
            "c",
            "data W : N → Type 0 where\n  nil : W z\n  cons : {n : N} → N → W n → W (s n)\n\nf : (n : N) → W n → N → N\nf _ nil m = z\nf _ (cons {n = n} a w) m =\n  let e : Path N m m = λ i. m in let t : N = un (mk m) in\n  let v = mk (f n w t) in\n  first (let k = n in first (f k w t) (un {n = m} (rw e (let y = un v in mk m))))\n    (let k = a in un {n = m} (rw e (let x = un v in mk m)))\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev dup : {{A : Type 0}} → A → A × A\ndup x = (x , x)\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n\ndata Vc : ℕ → Type 0 where\n  vc : (n : ℕ) → Vc n\n\n\
            "f (_ ∷ []) _ = zero\nf l n = ?",
            "f (_ ∷ []) _ = zero\nf l zero = ?\nf l (suc n) = ?",
            "f (cons head tail) = ?",
            "f (cons {n} x nil) = {! n !}\nf (cons {n} x (cons head tail)) = {! n !}",
            "f (cons {n} x v) = {! n !}",
            "f (suc i₁) i = elim i [ ]\nf zero i = elim i [ ]",
            "f : (a : N) → Prim.Path N a a → 𝕀 → N\nf a e i =\n  {body}\n"
            "f : (F : Type 0 → Type 0) → Id (Type 0 → Type 0) F F\nf F = let G : Id (Type 0 → Type 0) F {! !} = refl in G\n",
            "f : (n : N) (g : 𝕀 → V (first 1 n)) → N\nf z g = z\nf (s k) g = un (g 0)\n",
            "f : (n : N) → (m : N) × Path N n m\nf z = (z, λ i. z)\nf (s n) = (s (f n).0, let e = (f n).1 in rw (← e) (λ i. s n))\n",
            "f : (n : ℕ) (i : 𝕀) → [ i = 0 ] → ℕ\nf n i = {! h i !}\n",
            "f : (n : ℕ) (v : Vec ℕ (suc n)) → Path (Vec ℕ (suc n)) v v\nf n v = {! h (suc n) !}\n",
            "f : (n : ℕ) → Path ℕ (suc n) n\nf n = λ i. {! h n i !}\n",
            "f : (n : ℕ) → Vec ℕ n → Vec ℕ n\nf n xs = {! h xs n !}\n",
            "f : (n : ℕ) → Vec ℕ n → ℕ → Vec ℕ (suc n)\nf n xs m = cons {n = {! !}} m xs\n",
            "f : (n : ℕ) → Vec ℕ n\nf zero = nil\nf (suc n) = cons zero (f {! !})\n",
            "f : (n m : ℕ) → Vec ℕ (add n m) → Path ℕ (add n m) n\nf n m xs = {! h (add n m) xs !}\n",
            "f : (p : P) → Vec ℕ p.a → Vec ℕ p.a\nf p v = {! h v !}\n",
            "f : N × N → N\nf (z , b) = b\nf p = un (mk p.1)\n",
            "f : N → N\nf z = z\nf (s n) = let v = mk (f n) in un v\n",
            "f : N → N\nf z = z\nf (s z) = z\nf (s (s n)) = un (mk (f n))\n",
            "f : N → N\nf z = z\nf n = un (mk n)\n",
            "f : {A B : Type 0} → (A → B) → A → B\nf g x = {! !}\n",
            "f : {n : ℕ} (Q : ℕ → Type 0) → ((m : ℕ) → Q m) → Q n\nf Q g = {! !}\n",
            "f : {p : P} → Path P p p → Vec ℕ p.a\nf e = {! h !}\n",
            "f : ℕ → ℕ\nf n = (\n  where\n    k : ℕ\n    k = n",
            "f : ℕ → ℕ\nf n = elim n\n  [ zero ↦ zero\n  | suc k ↦ (k\n  ]",
            "f : ℕ → ℕ\nf n = k\n  where\n    k : ℕ\n    k = )",
            "f : ℕ → ℕ\nf n = {! !}\n\nsearch : ℕ\nsearch = zero\n",
            "f : ℕ\nf = {! h !}\n\ng : ℕ\ng = later\n\nlater : ℕ\nlater = zero\n",
            "f = do\n  suc\n  {! do suc\n        zero !}",
            "f = suc {! add {A = ℕ} !}",
            "f = {! do suc\n          zero !}",
            "f [] = zero\nf (l ∷ []) = {! l !}\nf (l ∷ (l₁ ∷ ls)) = {! l !}",
            "f [] = zero\nf (l ∷ ls) = {! l !}",
            "f [] = {! zero !}\nf (x ∷ xs) = {! zero !}",
            "f base _ = ?\nf (loop i) _ = ?",
            "f head nil = {! head !}\nf head (cons head₁ tail) = {! head !}",
            "f head v = {! head !}",
            "f l = elim l [ [] ↦ zero | h ∷ (t → ih) ↦ {! ih !} ]",
            "f l = elim l [ [] ↦ zero | h ∷ (t → ih) ↦ {! ih !} ]",
            "f l = elim l [ [] ↦ zero | h ∷ [] ↦ {! h !} | h ∷ (x ∷ t) ↦ {! h !} ]",
            "f l = elim l [ [] ↦ zero | h ∷ t ↦ {! h !} ]",
            "f l = elim l [ [] ↦ zero | zero ∷ (t → ih) ↦ {! ih !} | suc h ∷ (t → ih) ↦ {! ih !} ]",
            "f l = g nil l\n  where\n    g : {n : ℕ} → Vec ℕ n → List ℕ → ℕ\n    g nil [] = zero\n    g v (k ∷ _) = ?\n    g _ _ = zero",
            "f n = (?) -- c",
            "f n = elim n [ zero ↦ zero | suc k ↦ ? ]",
            "f n = elim n [ zero ↦ zero | suc zero ↦ ? | suc (suc k) ↦ ? ]",
            "f n = g n\n  where\n    g : ℕ → ℕ\n    g k = ?",
            "f n = g n\n  where\n    g : ℕ → ℕ\n    g zero = ?\n    g (suc k) = ?",
            "f n = suc (elim n [ zero ↦ ? | suc n ↦ ? ])",
            "f n = suc ?",
            "f n m = ?a",
            "f n zero = ?\nf n (suc m) = ?",
            "f none m = m\nf (more n) m = {! m !}",
            "f none m = m\nf (more none) m = {! m !}\nf (more (more n)) m = {! m !}",
            "f record { w = c; u = a == b } = {! a !}\nf _ = leaf",
            "f record { w = c; u = a == leaf } = {! a !}\nf record { w = c; u = a == (b == b₁) } = {! a !}\nf _ = leaf",
            "f s _ = ?",
            "f v = ?",
            "f x [] = ?\nf x (x₁ ∷ xs) = ?",
            "f x xs =\n  ?",
            "f xs = {! zero !}",
            "f zero = ?\nf (suc n) = ? -- c",
            "f zero _ = zero\nf (suc zero) (a, b) = ?\nf _ _ = zero",
            "f zero _ = zero\nf (suc zero) (a, zero) = ?\nf (suc zero) (a, suc b) = ?\nf _ _ = zero",
            "f zero _ _ = zero\nf x record { a = y; b = b } c = {! y !}",
            "f zero _ _ = zero\nf x record { a = y; b = b } zero = {! y !}\nf x record { a = y; b = b } (suc c) = {! y !}",
            "f zero base = {! zero !}\nf (suc s₁) s = ?\nf zero (loop i) = {! zero !}",
            "f zero i = ?",
            "f zero s = {! zero !}",
            "f zero y = y\nf (suc x) y = {! y !}",
            "f zero y = y\nf x y = {! y !}",
            "f {a (b ≥ a + 1)} : {A : Type a} {B : Type b} → A → B → B\nf x y = {! h !}\n",
            "f {m = k} nil w = {! k !}\nf {m = k} (cons head tail) w = {! k !}",
            "f {m = k} v w = {! k !}",
            "f {n = zero} v = ?\nf {n = suc n} v = ?",
            "f {n} nil = {! n !}\nf {n} (cons head tail) = {! n !}",
            "f {n} v = ?",
            "f {n} v = {! n !}",
            "f {ℓ κ} : {A : Type ℓ} {B : Type κ} (n : ℕ) → (A → ℕ) → B → Path ℕ n n\nf n g y = {! h g n !}\n",
            "f\n  [] = ?\nf\n  (use₁ ∷ uses) = ?",
            "f\n  uses = ?",
            "Fam" | "Fam.Text" | "Fam.Bare" => None,
            "Fam.Built" => Some(crate::plugin::BuiltModule::default()),
            "from basic.Data.Nat.Double",
            "from l.F use C.*, B.*\n\npub two : ℕ\ntwo = next one\n",
            "from l.F.B use *\nfrom l.F.B use one as uno\n\npub x : ℕ\nx = uno + one\n",
            "from l.F.B use *\nfrom l.F.B.ℕ use *\n",
            "from l.F.B use *\nfrom l.F.D use *\n",
            "from l.F.B use *\nfrom l.F.D use *\nfrom l.F.E use *\n",
            "from l.F.B use *\nfrom l.Other use *\n",
            "from par.Data.Par use ℕ, Box, nested\n\nabbrev pub again : Box (Box ℕ)\nagain = inner\n  where\n    inner : Box (Box ℕ)\n    inner = nested\n",
            "fst : A -- under record Pair (A : Type 0) : Type 0",
            "fst : A -- under record Pair (A : Type 0) : Type 0",
            "fst : A -- under record Pair (A : Type 0) : Type 0",
            "h",
            "has `ℕ`, which is no module",
            "i",
            "ImportHasErrors".to_string(),
            "ImportHasHoles".to_string(),
            "its induction hypothesis is named",
            "k",
            "k",
            "kept",
            "kept",
            "l.F.B.ℕ use *",
            "l.F.D use *",
            "l.F.E use *",
            "l.Other use *",
            "let x : N = k _ (s a) in let q : P (k a (s a)) → N = λ _. a in k (q mk) (let r : P x = mk in let w : P (k a (s a)) = r in q mk)"
            "let x = elim a as (λ _. N) [ z ↦ a | s m ↦ m ] in let q : P (elim a as (λ _. N) [ z ↦ a | s m ↦ m ]) = mk in a"
            "let x = k (e i) (s a) in let w : N = hcom 0 1 a [ i = 0 ↦ j. let q : P (k a (s a)) = mk in a ] in let r : P (k a (s a)) = mk in a"
            "let x = k (s a) a in let g = k a in let q : P (k (s a) a) = mk in let r : P (k a z) = mk in a"
            "let x = k a a in let w : 𝕀 → N = λ i. hcom 0 1 a [ i = 0 ↦ j. let q : P x = mk in a ] in let r : P x = mk in a"
            "List (List ℕ) → ℕ",
            "List ℕ → ℕ → ℕ",
            "List ℕ → ℕ",
            "List ℕ → ℕ",
            "List ℕ → ℕ",
            "List ℕ → ℕ",
            "live_names_agree_with_a_fresh_replay_everywhere: nothing to check without debug assertions"
            "ls",
            "m",
            "module `Prelude`: not found: `Prelude` is no child of the module that writes it and no module that a `use` line of it brings"
            "n : ℕ\nn = zero\n\nmutual\n  f : (n : ℕ) → Vec ℕ n → ℕ\n  f n v = {! h v !}\n",
            "n",
            "n",
            "n",
            "n",
            "n",
            "nil : Vec A zero -- under data Vec (A : Type 0) : ℕ → Type 0",
            "other n w h",
            "Other"
            "P → ℕ → ℕ",
            "Pair Other"
            "par/src/App/UsePar.antt",
            "par/src/Data/Par.antt",
            "Path N n (f n).0",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\nabbrev pub nested : Box (Box ℕ)\nnested = box (box zero)\n",
            "pub from l.F.B use *\nfrom l.F.B use one, zero\n",
            "pub from m.F.Inner use *\n\npub kept : Type 1\nkept = Type 0\n",
            "pub from m.F.Inner use *\nfrom m.Src use u as kept\n",
            "pub from m.F.Sh use *\nunfoldable from m.F.Un use *\n",
            "pub mod Kid\nmod Hid\npub use m.A.Kid as Shown\n\npub data T : Type 0 where\n  z a : T\n\ndata Own : Type 0 where\n  own : Own\n\npub record R : Type 0 where\n  pub x : T\n  y : T\n",
            "rw p.S.all",
            "S → Fin zero → ℕ",
            "s",
            "s",
            "simp (p.B.b, p.S.all)",
            "simp p.S.all",
            "step (".repeat(steps),
            "T : ⦃p : P⦄ → Type 0\nT = ℕ\n\nf : P → ℕ\nf q = let instance d = q in let y : T = {! h !} in zero\n",
            "t",
            "t",
            "u".to_string(),
            "u".to_string(),
            "unfoldable from m.F.Un use *\npub from m.F.Sh use *\n",
            "unfoldable pub from m.F.Sh use *\nfrom m.F.Un use *\n",
            "unfoldable pub use package.l.F.B.G.*\n",
            "uses",
            "V (f n w t)",
            "V (f n) → N",
            "V (f n)",
            "V n → N",
            "V p.1 → N",
            "v",
            "v",
            "v",
            "v",
            "v",
            "v",
            "Vec ℕ (suc (suc m))",
            "W → T",
            "w",
            "x",
            "xs",
            "xs",
            "{body}: each type is shown"
            "{body}: no blank is left showing"
            "{body}: x0's type is shown"
            "{body}: x20's type is shown"
            "{body}: {:?}",
            "{body}: {:?}",
            "{broken}: {errors:?}"
            "{changed:?}"
            "{ctx}"
            "{head}infixl 2 ◌⊕◌\nabbrev ◌⊕◌ : N → N → N\na ⊕ b = a\n\nabbrev h : N → N\nh z = z\nh (s n) = search ({entry})\n"
            "{lines}: {diagnostics:?}"
            "{line}"
            "{m : ℕ} → Vec ℕ m → {k : ℕ} → Vec ℕ k → ℕ",
            "{n : ℕ} → Vec ℕ (suc n) → ℕ",
            "{n : ℕ} → Vec ℕ (suc n) → ℕ",
            "{n : ℕ} → Vec ℕ n → ℕ",
            "{n : ℕ} → Vec ℕ n → ℕ",
            "{name}: {origin:?}"
            "{refused:?}"
            "{}",
            "{}",
            "λ i. u",
            "ℕ → Fin zero → ℕ",
            "ℕ → List ℕ → ℕ",
            "ℕ → R → ℕ → ℕ",
            "ℕ → S → ℕ",
            "ℕ → ℕ × ℕ → ℕ",
            "ℕ → ℕ → ℕ",
            "ℕ → ℕ → ℕ",
            "ℕ → ℕ",
            "ℕ → ℕ",
            "ℕ → ℕ",
            "ℕ → ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "𝕀 → V (first 1 (s k))",
            && d.message.contains("4 MiB of stack")
            && d.span.start > 60),
            && said.ends_with("so raise that limit and run them again)"),
            &[
            &[
            &[
            &["(basic.Data.Blk) tag : ℕ → Tagged"],
            &["(basic.Data.Nat) ℕ : Type 0", "(basic.Data.Nat) ℕ-isSet : "],
            &["\"ℕ : Type 0\"", "\"ℕ-isSet : "],
            &["one", "zero"],
            &["Vec", "ℕ", "suc", "suc", "m"][..],
            &[("C.*", &of_c[..]), ("B.*", &of_b[..])],
            &[("l.F.B.G.*", &of_g[..])],
            &[],
            &format!("inner : B → A -- under {block}; mod _ {{B : Type 0}}"),
            &format!("none : Opt C -- under {block}; data Opt (C : Type 0) : Type 0"),
            &p,
            &p,
            &s,
            &seen,
            &src,
            &src,
            &src,
            &src,
            &src,
            &src,
            &src,
            &src,
            &surface,
            &text,
            (
            (
            ("(g 0)", "g"),
            ("-- the root", Comment),
            ("= un (mk (f", "un"),
            ("= un (mk p", "un"),
            ("A", Module),
            ("antt-project.json", r#"{"name": "m"}"#),
            ("antt-project.json", r#"{"name": "p"}"#),
            ("B", Module),
            ("Bare", Some(TokenKind::Module), vec![]),
            ("Built", Some(TokenKind::Module), vec![built]),
            ("C", here("{B = C}", "C")),
            ("C", here("{B = C}", "C")),
            ("e", Constructor),
            ("f n = un", "un"),
            ("G", DataType),
            ("G", Module),
            ("Goal", antt_ide::Severity::Information)
            ("Gone", None, vec![]),
            ("in un v", "v"),
            ("k", here("{m = k}", "k")),
            ("mod", Keyword),
            ("mod", Keyword),
            ("mod", Keyword),
            ("next", Constructor),
            ("one", Definition),
            ("pub", Keyword),
            ("src/A.antt", &same("a")),
            ("src/B.antt", &same("b")),
            ("src/H.antt", h),
            ("src/Main.antt", ""),
            ("src/P.antt", p),
            ("src/S.antt", sets),
            ("src/U.antt", text),
            ("src/X.antt", x),
            ("suc", suc.clone()),
            ("Text", Some(TokenKind::Module), vec![text]),
            ("two", here("two : ℕ", "two")),
            ("TypeMismatch", antt_ide::Severity::Error),
            ("Vec", vec.clone()),
            ("Vec", vec.clone()),
            ("x = un v", "v"),
            ("← e", "e"),
            (&path, &src),
            (*name, &text[start..end], declares.unwrap_or(""))
            (a.brings(at).expect("a glob"), a.joins(at).expect("a glob"))
            (a.diagnostics(), formatted, shallow)
            (c.decls.iter().find(|d| d.name == name))
            (crate::ide::Surface::on_stack(stack))
            (crate::ide::Surface::on_stack(stack).past_holes())
            (d.kind.as_str(), d.severity, at)
            (d.notes.iter()).any(|(_, n)| n.contains("shows no types inside this declaration"));
            (deep_is_in, tokens, a.diagnostics())
            (edited, kinds.collect::<Vec<_>>())
            (goals.collect::<Vec<_>>(), errors.collect::<Vec<_>>())
            (it, is_admitted)
            (of_a_leaf.iter()).flat_map(|leaf| MARKS.iter().map(move |glob| (*leaf, *glob)));
            (Some(brought.kind), brought.sites.clone()),
            )
            )
            )
            )
            ))
            ),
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
            ..antt_ide::Brought::new(name.to_string(), kind, sites.to_vec())
            ..antt_ide::Brought::new(name.to_string(), kind, sites.to_vec())
            ..crate::session::CheckOptions::on(stack)
            ..crate::session::CheckOptions::on(stack)
            ..crate::session::CheckOptions::on(stack)
            ..crate::session::CheckOptions::on(stack)
            ..crate::session::CheckOptions::on(stack)
            ..crate::session::CheckOptions::on(stack)
            .0
            .all(|r| r.ends_with(antt_text::print::CUT_MARKER))
            .any(|d| matches!(d, DefSite::ThisFile(s) if s.start == decl)),
            .any(|i| from <= i.span.start && i.span.start < to)
            .any(|l| l.starts_with("use ") || l.starts_with("from "));
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_deref(),
            .as_ref()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .contains("(basic.Data.Nat.Double) double : ℕ → ℕ"),
            .contains("`rw L at h`, `rw L t` or `rw L`; then any of `steps n`"),
            .expect("a binder's type");
            .expect("a binder's type");
            .expect("hover")
            .expect("the binder's type")
            .expect("three runs")
            .filter(|d| d.severity != antt_ide::Severity::Information)
            .filter(|i| i.kind == InfoKind::Projection)
            .filter(|name| !gone.contains(name))
            .filter(|ty| ty.len() > 8)
            .find(|d| d.span.start >= s && d.span.end <= s + ctx.len() as u32)
            .find(|t| t.span.start == modtok)
            .hover(off(src, "both k p", binder))
            .hover(off(src, "keep m v w", at))
            .instantiated
            .is_some_and(|h| h.declared == "two : ℕ → ℕ")
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .lines()
            .map(|(name, _)| name)
            .map(|_| {
            .map(|d| d.kind);
            .map(|d| {
            .map(|h| (h.declared, h.instantiated))
            .map(|h| h.declared)
            .map(|h| h.declared)
            .map(|h| h.declared)
            .map(|h| h.declared)
            .map(|h| h.declared)
            .map(|it| format!("{} / {}", it.signature, it.call));
            .map(|it| steps_of(&crate::session::check_file_with(src, opts(it, limit))));
            .map(|i| &src[i.span.start as usize..i.span.end as usize])
            .map(|k| {
            .map(|m| (m.name.clone(), m.origin.clone()))
            .map(|m| (m.name.clone(), m.origin.clone()))
            .map(|t| t.kind),
            .min()
            .modules
            .shown()
            .to_string();
            .unwrap_or_else(|| panic!("no error inside {ctx:?}: {errors:?}"))
            .with_max_steps(max_steps),
            .with_resolver(Box::new(|_, _| Err("this is no crate's".to_string())));
            // (an imported name's, the file's own, and a `where`-bound one's)
            // (of what a glob brings and nothing names, nothing false is said)
            // each name, with the whole name of what it means or else its place in the file
            0 => "let x0 = dup a in ".to_string(),
            0 => "let x0 = dup a in ".to_string(),
            0,
            1,
            1,
            1,
            1,
            1,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            2,
            3,
            3,
            4,
            6,
            7,
            7,
            ["Fam.Built", "Fam.Text", "Fam.Bare"].map(whole)
            [("P", here("data P", "P")), (written, here("c : A", "c"))]
            [(1, false), (0, true)]
            [(name, here(declared_at, name))]
            [DefSite::OtherFile {
            [whole(file)],
            ] {
            ],
            ],
            ],
            _ => None,
            _ => return Err(format!("the family has no `{name}`")),
            a.computed_type(span(src, "= far y", "far y"), "Pick ff"),
            a.definition(off(src, "z = zero", "zero")),
            a.definition(off(src, ctx, name)),
            a.goals()
            a.hover(off(&src, "keep n x = zero", "x"))
            a.hover(off(&src, "keep x = zero", "keep"))
            a.hover(off(&src, "t : W", "t")).map(|h| h.declared)
            a.joins(at).expect("a glob"),
            abstract_definitions,
            abstract_definitions,
            abstract_definitions,
            allow_holes: true,
            allow_holes: true,
            antt_ide::RelatedPlace {
            antt_ide::RelatedPlace {
            antt_ide::RelatedPlace {
            antt_ide::RelatedPlace {
            antt_ide::RelatedPlace {
            antt_ide::RelatedPlace {
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::with_large_stack(move |stack| {
            antt_terms::with_large_stack(move |stack| {
            arena,
            arena,
            arena,
            arena,
            assert!(
            assert!(
            assert!(
            assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
            assert!(a.diagnostics().is_empty(), "{src}{:?}", a.diagnostics());
            assert!(path.ends_with("Data/Nat/Double.antt"), "{path}");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(a.brings(at.end), None, "{lines}: {glob}");
            assert_eq!(a.brings(t.span.start), None, "{lines}: {t:?}");
            assert_eq!(a.hover(p.start).map(|it| it.declared), Some(of("y")));
            assert_eq!(a.joins(at.end), None, "{lines}: {glob}");
            assert_eq!(a.joins(t.span.start), None, "{lines}: {t:?}");
            assert_eq!(cold, ["m.B.f", "m.A.N", "m.A.N"]);
            assert_eq!(goal, Some(&of("x")));
            assert_eq!(head.items[0].1, "p.Fits.Box");
            assert_eq!(held.opened.get(), 1, "{text}");
            assert_eq!(held.opened.get(), opened, "{text}");
            assert_eq!(kind(&a, &text, glob, glob), Some(Module), "{glob}");
            assert_eq!(leads_to("S"), ["m.P.S"]);
            assert_eq!(leads_to("T"), ["m.P.T", "m.H.e"]);
            assert_eq!(lib.definition(at), [whole(file)], "{line}");
            assert_eq!(told("W.size", a.names_shown(k, "W.size")), "");
            assert_eq!(told(&holds), told(&surface()), "{text}");
            assert_eq!(told(&holds), told(&surface()), "{text}");
            assert_eq!(told(message, a.names_quoted(0, message)), "Box=p.Fits.Box");
            assert_eq!(warm, cold[..if all { 3 } else { 1 }], "{text}");
            at("(two + y) +", "(two + y)"),
            at("= two + double n", "two + double n"),
            at("?h", "?h"),
            at("?h", "?h"),
            at("?h", "?h"),
            at("?h\n\nfits", "?h\n\nfits"),
            at("?r", "?r"),
            at("data", "data"),
            at("double zero", "zero"),
            at("known :", "known"),
            at("m + two", "m"),
            at("two = n", "two"),
            basic.join("../Data/Nat.antt"),
            basic.join("Derived.antt"),
            basic.join("Main.antt"),
            basic.join("OpenMonoid.antt"),
            basic.join("UseBlk.antt"),
            block,
            brought.map(|b| (b.name, b.kind, b.unfoldable)).collect(),
            brought.name
            built,
            c.info.iter().any(|i| inside(&i)),
            cache: Some(c),
            cache: Some(cache),
            cache: Some(crate::session::Cache { dir, threads }),
            caret(at("(x + two) !}", "(")),
            caret(at("= record", "record")),
            caret(at("y) + ?h", "+")),
            caret(at("{! double", "{!")),
            caret(at("{! double", "{!")),
            crate::fmt::format(SRC, antt_terms::StackBudget::UNLIMITED).unwrap()
            crate::ide::analyze_path(&p, &text, stack, None)
            crate::ide::analyze_path(&p, main, stack, None)
            crate::ide::analyze_path(&path, files[2].1, stack, cache)
            crate::ide::analyze_path(&path, text, stack, None)
            crate::ide::analyze_path_in(
            crate::ide::Surface::on_stack(stack).with_resolver(Box::new(move |path, _| {
            crate::session::check_file_with(
            crate::session::check_path(
            crate::session::CheckOptions {
            crate::session::CheckOptions {
            crate::session::CheckOptions {
            crate::session::CheckOptions {
            crate::session::CheckOptions {
            crate::session::CheckOptions {
            crate::session::hooks::AFTER_THE_CHECK.set(Some(Box::new(move || {
            crate::session::Placed::Nowhere => {
            crate::session::Status::Admitted,
            crate::session::Status::HasHoles
            crate::session::Status::HasHoles,
            cut.declared_names.len() < deep + 2 && last.span.end as usize <= cut.declared.len()
            d.errors
            d.message
            d.message
            d.notes
            d.status,
            declared("snd : ℕ\n\nabbrev first", "snd"),
            Default::default(),
            Default::default(),
            Default::default(),
            Default::default(),
            DefSite::ThisFile(span(src, "  zero : Bin", "zero")),
            DefSite::ThisFile(span(src, "  zero : ℕ", "zero")),
            deps: Vec::new(),
            diagnostics.iter().any(|d| d.message.contains(says)),
            dir.join("par/src/App/UsePar.antt"),
            dir.join("src/U.antt").display().to_string(),
            dir: dir.join("cache"),
            Err("`below` is not in scope"),
            Err("an operand is missing"),
            Err("there's no hole here"),
            Err("there's no term here"),
            Err("there's no term here"),
            Err("this doesn't parse"),
            Error,
            false,
            family.asked.take(),
            folds: Some(|name| name == "l.Holed.far"),
            for at in [at.start, at.end - 1] {
            for e in std::fs::read_dir(&d).unwrap().flatten() {
            for e in std::fs::read_dir(&d).unwrap().flatten() {
            for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
            for lines in [
            format!("\n{top}X : N\nX = s one"),
            format!("mod In where\n  {all}  a : Type 1\n  a = ?\n\nb : Type 1\nb = Type 0\n"),
            format!("use m.B.K (Unit {{0}}) as P\nfrom P use rk\n\n{hole}"),
            format!("{all}\nmod _ (c : Type 0) where\n  a : Type 1\n  a = ?\n"),
            format!("{top}mod X where\n  pub x : N\n  x = ?\n\ny : N\ny = X.x"),
            format!("{top}use p.Far as F\n\nX : N\nX = Far.far"),
            format!("{top}{is}x : N\nx = nothing\n\ny : Is x x\ny = ?"),
            format!("{top}{is}x : N\nx = z\n\ny : Is x z\ny = is"),
            held.hold("Fam", SRC, Some("made/up/Fam.antt".into()));
            held.hold("Fam.Bare", "", None);
            held.hold("Fam.Text", "", Some(STATED.into()));
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            here,
            identity: String::new(),
            if e.file_type().unwrap().is_dir() {
            if let Some(at) = text.find("use f") {
            import: None,
            Information,
            inside().any(|i| i.ty == "ℕ × ℕ"),
            inside().any(|i| i.ty.ends_with("in t20 × t20") && i.cut.is_none()),
            k => format!("let x{k} = dup x{} in ", k - 1),
            k => format!("let x{k} = dup x{} in ", k - 1),
            keeps_its_imports: false,
            let (dir, threads) = (cache.clone(), 1);
            let (dir, threads) = (cache.clone(), 1);
            let (from, to) = (edit.span.start as usize, edit.span.end as usize);
            let (from, to) = (edit.span.start as usize, edit.span.end as usize);
            let (module, mut found) = crate::session::resolver_for(&path, stack).unwrap();
            let (module, mut found) = crate::session::resolver_for(&path, stack).unwrap();
            let (p, s) = (path.to_str().unwrap().to_string(), src.clone());
            let (path, text, dir) = (path.clone(), text.clone(), dir.join("cache"));
            let (said, names) = seen.declared(f.items[0].0).expect("a signature");
            let (start, end) = (span.start as usize, span.end as usize);
            let (surface, path) = (surface(), super::scratch_path().display().to_string());
            let (surface, path) = (surface(), super::scratch_path().display().to_string());
            let (surface, path) = (surface(), super::scratch_path().display().to_string());
            let (text, names) = a.declared(narrow).unwrap();
            let [cold, _, warm] = [None, cache(), cache()].map(|it| told(&text, it));
            let a = analyze(&src);
            let a = crate::ide::analyze_path(&path, main, stack, cache);
            let a = crate::ide::analyze_path(super::scratch_path(), &src, stack, None);
            let a = crate::ide::analyze_path_in(
            let a = crate::ide::analyze_path_in(
            let a = crate::ide::Surface::on_stack(stack)
            let a = made(stack).analysis(&path, main);
            let a = surface.analysis(&path, src);
            let after = surface.analysis(&path, &edited);
            let all = named || rest == same;
            let all = surface.contents((&path, text), &seen, at, name).ok()?;
            let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
            let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
            let at = &src[d.span.start as usize..d.span.end as usize];
            let at = off(&text, glob, glob);
            let at = seen.goals().next().unwrap().span.start;
            let at = seen.goals().next().unwrap().span.start;
            let at = seen.goals().next().unwrap().span.start;
            let at = span(&text, glob, glob);
            let at = text.find('?').expect("a hole") as u32;
            let at = |t: antt_ide::Token| {
            let blank = |(at, id): &(Span, String)| {
            let blanks = found.blanks.iter().map(blank);
            let c =
            let c =
            let c = format!("c@{} size=p.Fits.Box.size", off(main, "g c", "c"));
            let c = off(main, "g c", "c");
            let cache = (!cold).then_some(crate::session::Cache { dir, threads: 0 });
            let cache = cached.then_some(crate::session::Cache { dir, threads: 0 });
            let cache = || Some(dir.join("cache"));
            let declares = text[line..]
            let deep_is_in = c.unwrap().globals.lookup("p.Two.deep").is_some();
            let dest = to.join(e.file_name());
            let e = e.unwrap();
            let edit = surface.refine((&path, &src), &seen, at).ok()?;
            let edit = surface.split((&path, &src), &seen, at, variable).unwrap();
            let edited = [&src[..from], &edit.text, &src[to..]].concat();
            let errors = (a.diagnostics().into_iter())
            let f = seen.names_shown(text.len() as u32, "f").swap_remove(0);
            let formatted = front.format("deep.antt", &src);
            let found = it.constraints(text, seen, at).expect("an answer");
            let front = crate::ide::Surface::on_stack(stack);
            let goal = a.goals().next().and_then(|g| Some(&g.goal.as_ref()?.glued));
            let goals = a.goals().map(|g| {
            let goals = a.goals().map(|g| {
            let head = a.head_of_the_type(off(main, "narrow c", "c")).unwrap();
            let is_admitted = it.diagnostics().is_empty();
            let it = crate::ide::analyze_path(super::scratch_path(), text, stack, None);
            let joined = antt_ide::Brought {
            let k = off(main, "= ?k", "?k");
            let kinds = after.diagnostics().into_iter().map(|d| d.kind);
            let leads_to = |set| {
            let leaf = format!("{of_the_leaf}from m.F.Inner use {name}\n");
            let line = text[..start].rfind('\n').map_or(0, |k| k + 1);
            let made = surface.normal_form((&path, SRC), &seen, at, typed, how);
            let message = "expected `Box`, not a W";
            let mut held = crate::session::HeldTexts::new(none);
            let mut text = String::new();
            let names = a.names_shown(g.span.start, &g.goal.as_ref().unwrap().glued);
            let narrow = a.items_at(off(main, "= narrow", "narrow"))[0];
            let nested = nest(300).replace("ff", &over);
            let none = Box::new(crate::session::MemoryModules(Default::default()));
            let of = |x: &str| match shown {
            let one = |it: &crate::report::ConstraintRef| {
            let one = |it: crate::ide::Member| it.declared.map_or(it.name, |it| it.0);
            let opts = crate::session::CheckOptions {
            let part = it.computed.as_ref().unwrap_or(&it.stated);
            let path = super::scratch_path();
            let path = super::scratch_path();
            let public = of_the_leaf.contains("pub") || of_the_glob.contains("pub");
            let resolve = crate::plugin::WithPlugins::new(Box::new(held), plugins.clone());
            let room = crate::report::DATA_ROOM;
            let seen = crate::ide::Surface::on_stack(stack)
            let seen = surface.analysis(&path, &src);
            let seen = surface.analysis(&path, &src);
            let seen = surface.analysis(&path, &src);
            let seen = surface.analysis(&path, text);
            let seen = surface.keeping_the_session().analysis(&path, &text);
            let shallow = front.format("ok.antt", "abbrev two : ℕ\ntwo = suc (suc zero)\n");
            let src = format!("{head}t : W {ty}\nt = w\n");
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let surface = crate::ide::Surface::on_stack(stack).with_cache(cache);
            let surface = crate::ide::Surface::on_stack(stack);
            let term = "(λ Box. Box) (narrow c) .size (elim c [ w32 ↦ Box | c ↦ c ])";
            let text = (&*path, src);
            let text = format!("from p.S use k\n\nx : (u : k) → Path k u u\nx u = {body}\n");
            let text = format!("{line}{rest}");
            let tokens = Vec::from_iter(a.tokens().into_iter().map(at));
            let told = |it: &crate::ide::Surface| {
            let told = |it: &crate::ide::Surface| {
            let told = |text: &str, names: Vec<crate::ide::NameShown>| {
            let unfoldable = has_the_right && of_the_glob.contains("unfoldable");
            let unfolds = of_the_leaf.contains("unfoldable") || unfoldable;
            let whole = Some(crate::report::WholeTypes { room, limit });
            limit: None,
            match (&made, expected) {
            match names.last().unwrap().sites[..] {
            matches!(&errors[..], [one] if one == "Parse" || one == "Layout"),
            matches!(changed.as_slice(), [ReadFile::Module { name, .. }] if name == "host.Nat"),
            matches!(origin, crate::session::ModuleOrigin::Artifact { .. }),
            module: "Fam.Built".to_string(),
            n.kind == crate::report::NoteKind::NoTypesRecorded
            name(
            name("D", DataType, &inner("data D", "D"), false),
            name("E", DataType, &inner("data E", "E"), false),
            name("given", Definition, &inner("pub given", "given"), false),
            name("kept", Definition, &inner("pub kept", "kept"), false),
            name("routed", Definition, &inner("pub routed", "routed"), marked),
            name("short", Definition, &inner("pub short", "short"), marked),
            name("Src", Module, &[at("Src", "", "")], false),
            name: "host".into(),
            name: "p".to_string(),
            name: None,
            named(&h.declared, &h.declared_names),
            named(text, names),
            None
            None
            None
            None
            None => (&h.declared, &h.declared_names),
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            of: format!("{module}.At"),
            Ok("2 + (2 + double x)"),
            Ok("2 + double n"),
            Ok("4"),
            Ok("double (suc (suc x))"),
            Ok("record {val = 4; why = same (two + two)}"),
            Ok("record {val = 4; why = λ i. 4}"),
            Ok("suc (suc (2 + x)) + ?0 x"),
            Ok("suc (suc (2 + x))"),
            Ok("suc (suc (suc (suc x) + x))"),
            Ok("suc (suc x)"),
            Ok("suc (suc x)"),
            Ok((
            over = format!("x{d}");
            panic!("one refusal: {diagnostics:?}")
            part.print().into_text()
            parts_of_the_goal: vec![wanted],
            path,
            path: path.map(|p| p.display().to_string()),
            path: root.display().to_string(),
            path: STATED.to_string(),
            place: crate::session::ArgumentPlace::FromTheEnd(0),
            proofs,
            ReadFile::Module { name, .. } => name,
            ReadFile::Project { .. } => "the project".to_owned(),
            record_info: true,
            record_info: true,
            record_info: true,
            refused.message.contains("the family has no `Fam.Gone`"),
            room: 1 << 28,
            row("l.Holed", "ImportHasHoles", Information),
            row("l.Waits", "ImportHasErrors", Error),
            row("l.Wrong", "ImportHasErrors", Error),
            row("u", "ImportHasErrors", Error),
            s.push_str(&format!("  let x{i} : ℕ = suc zero in\n"));
            says(&format!("{declared} -- under {heads}"), None)
            session_wanted: false,
            session_wanted: false,
            shown(&declared, name),
            Some("("),
            Some("(k"),
            Some(")"),
            Some("below"),
            Some("double two"),
            Some("f =    do suc\n          zero"),
            Some("f = do\n  suc\n  (  do suc\n        zero)"),
            Some("f = suc (add {A = ℕ} ? ?)"),
            Some("F"),
            Some("g x"),
            Some("h : (i : 𝕀) → [ i = 0 ] → ℕ / h i"),
            Some("h : (n : ℕ) (i : 𝕀) → ℕ [ i = 0 ↦ suc n | i = 1 ↦ n ] / h n i"),
            Some("h : (p : P) → Vec ℕ p.a → Vec ℕ p.a / h p v"),
            Some("h : (q : P) → T ⦃p = q⦄ / h q"),
            Some("h : {n : ℕ} (w : ℕ) → Vec ℕ w → Path ℕ w n / h (add n m) xs"),
            Some("h : {n : ℕ} {v : Vec ℕ (suc n)} → ℕ → Path (Vec ℕ (suc n)) v v / h (suc n)"),
            Some("h : {n : ℕ} → Vec ℕ n → ℕ / h v"),
            Some("h : {n : ℕ} → Vec ℕ n → ℕ → Vec ℕ n / h xs n"),
            Some("h : {n' : ℕ} → ℕ → Vec ℕ n' → B → B / h y xs b"),
            Some("h : ℕ / h"),
            Some("h {b} : {B : Type b} → B / h"),
            Some("h {ℓ} : {A : Type ℓ} → (A → ℕ) → (n : ℕ) → Path ℕ n n / h g n"),
            Some("n"),
            Some("n"),
            Some("n"),
            Some("pub h : Type 0 → Type 0 / h A"),
            Some("search"),
            Some("two"),
            Some("x) + (y"),
            Some("y + y"),
            Some("y +"),
            Some("y"),
            Some("ℕ")
            Some([&src[..from], &edit.text, &src[to..]].concat())
            Some(antt_ide::Cut::Caller)
            Some(antt_ide::Cut::Display),
            Some(c),
            Some(low.replace("one", "uno")),
            Some(room),
            Some(text) => (text, &h.instantiated_names),
            Some(Vec::from_iter(all.into_iter().map(one)).join("; "))
            source: crate::project::Source::Folder {
            span: Span::new(0, 0),
            src.rfind(at).expect(at) as u32,
            stack,
            stack,
            stack,
            stack,
            String::from("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndeep : ℕ\ndeep =\n");
            super::scratch_path(),
            super::scratch_path(),
            surface.show_implicits(shown);
            surface.split((&path, &src), &seen, at, variable)
            syntax: Vec::new(),
            text += &format!("\nabbrev pub x{d} : Two\nx{d} = {nested}\n");
            text.to_string(),
            threads: 0,
            true,
            true,
            twice.definition(off(both, line, name)),
            types_within: Some(crate::span::Span::new(y.start as usize, y.end as usize)),
            unfoldable,
            unfoldable,
            Vec::from_iter(c.modules.iter().map(told)),
            Vec::from_iter(c.unwrap().decls.into_iter().map(|d| d.reused))
            Vec::from_iter(found.waiting.iter().map(one).chain(blanks))
            Vec::from_iter(names.into_iter().flat_map(|it| it.items).map(|it| it.1))
            whole_types: Some(whole),
            write.inspect(|it| std::fs::write(&below, it).unwrap());
            x.ty.ends_with(antt_text::print::CUT_MARKER),
            |i: &&crate::elab::Info| stops.start < i.span.start && i.span.start < keep.start;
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
            })
            })
            })
            })
            })));
            }));
            });
            });
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
            },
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
            }]
         abbrev f : ℕ → ℕ\nf a = keep (fst (mk ({sixteen}) a)) a\n"
         abbrev fst : {{A B : Type 0}} → A × B → A\nfst p = p.0\nabbrev keep : {{A : Type 0}} → A → ℕ → ℕ\nkeep x n = n\n\
         abbrev h : (P : ℕ → Type 0) → ((n : ℕ) × P n) → ℕ\nh P = λ (_ , a). {lets}let t = tk2 in taken2 x39 t\n"
         abbrev mk : (n k : ℕ) → T n k\nmk zero k = at k\nmk (suc n) k = (mk n (l k) , mk n (r k))\n\
         abbrev T : ℕ → ℕ → Type 0\nT zero k = P k\nT (suc n) k = T n (l k) × T n (r k)\n\
         axiom pub given : Type 1\n\npub data D : Type 0 where\n  d : D\n\npub data E : Type 0 where\n  d : E\n",
         data Tk2 (Y : Type 0) : Type 0 where\n  tk2 : Tk2 Y\nabbrev taken2 : {{Y : Type 0}} → Y → Tk2 Y → ℕ\ntaken2 y t = zero\n\
        !(d.notes.iter()).any(|(_, n)| n.contains("shows no types inside this declaration")),
        !(d.notes.iter()).any(|(_, n)| n.contains("shows no types inside this declaration")),
        ")".repeat(1500)
        ")".repeat(20_000)
        ")".repeat(40)
        ")".repeat(40)
        ")".repeat(deep)
        "-- another text than the analysis could have read\n",
        "[needs a calm machine] hover information for an 8,000-deep nest took {large:?}, for a 1,000-deep one {small:?}: not linear"
        "a module rewritten back to the text that was read is no longer named"
        "a plain .antt is surface whatever its first line"
        "a plug-in whose root has children".into()
        "a text of the same size and modification time is named"
        "all : (k : ℕ) → P k → ℕ\nall k x = forget (",
        "apply (λ q. q) (".repeat(40),
        "apply (λ q. q) (".repeat(40),
        "at its import: {changed:?}"
        "Bool → Is n → Bool → Bool"
        "data N : Type 0 where\n  z : N\n  s : N → N\nabbrev p : {{a b : N}} → Path N a b → Path N a b\np e = e\n\
        "data Two : Type 0 where\n  ff tt : Two\n\nabbrev not : Two → Two\nnot ff = tt\nnot tt = ff\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\ndata Q : ℕ → ℕ → Type 0 where\n  c : (m n : ℕ) → Q m n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev apply : {{A B : Type 0}} → (A → B) → A → B\napply f a = f a\nabbrev keep : ℕ → ℕ → ℕ\nkeep a b = a\nabbrev late : ({}ℕ) → ℕ\nlate n = keep (apply (λ q. zero) ({}n{})) ?\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev deep : ℕ\ndeep = {}zero{}\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev dup : {{A : Type 0}} → A → A × A\ndup x = (x , x)\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev keep : ℕ → ℕ → ℕ\nkeep a b = a\nabbrev big : ℕ\nbig = keep ({}zero{}) ?\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  at : (k : ℕ) → P k\nl : ℕ → ℕ\nl k = k\nr : ℕ → ℕ\nr k = k\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\nabbrev keep : (n : ℕ) → P ({}n{}) → ℕ\nkeep n x = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\nabbrev keep : P ({long}) → ℕ\nkeep x = zero\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nrecord Two : Type 0 where\n  fst : ℕ\n  snd : ℕ\nabbrev apply : {{A B : Type 0}} → (A → B) → A → B\napply f a = f a\nabbrev keep : ℕ → ℕ → ℕ\nkeep a b = a\nabbrev late : Two → ({}ℕ) → ℕ\nlate p n = keep (apply (λ q. p.fst) ({}n{})) (keep p.snd ?)\n",
        "data ℕ : Type 0 where\nf : ℕ →",
        "data ℕ : Type 0 where\nf : ℕ →\n\n",
        "double k = [[ k + k ]]",
        "double k = [[ k + k ]]",
        "double k = {- :) (-: -} [[ k + k ]]",
        "double k = {- :) (-: -} [[ k + k ]]",
        "each : {Q : ℕ → ℕ} → ((j : ℕ) → P j → P (Q j)) → ℕ\neach f = zero\nall : ℕ\nall = each (λ k x. ",
        "f : T \"a  b -- c\" \"\\\"  \" x"
        "F/C",
        "F/Inner",
        "Fam"
        "fixtures/surface/accept",
        "fixtures/surface/reject",
        "fixtures/surface/report",
        "forget : {n : ℕ} → P n → ℕ\nforget x = zero",
        "found only {} files under {}",
        "from l.F.B use *\n\npub x : (\n",
        "from l.F.B use *\n\npub x : ℕ\nx = nope\n",
        "from l.F.B use *\n\npub x : ℕ\nx = red\n\npub y : ℕ\ny = ?\n",
        "from m.F.Inner use d\nunfoldable pub from m.F.Inner use *\n",
        "from p.Low use N, z\n\npub far : N\nfar = z\n\npub data F : Type 0 where\n  s : F\n",
        "h : T b'\"' x b'\"'"
        "held-set",
        "Is false → Is true → Bool"
        "Is true → Is false → Bool"
        "it is as unreadable as it was"
        "let x = x in ".repeat(12)
        "lib/src",
        "line : ℕ → ℕ → (i : 𝕀) → ℕ\nline a b i = a\nabbrev W : (f g : (i : 𝕀) → ℕ) → Type 0\nW f g = ℕ\n\
        "m.F.Inner use *",
        "m.F.Inner use *",
        "mod Deep\n",
        "nothing the analysis read has changed on disk"
        "only {nodes} hover types over {} files",
        "pair : Type 0 × Type 0\npair = (Unit {0}, Unit {0})\n\nt : Type 0\nt = scratch.T.pair.1\n";
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub one : N\none = s z\n";
        "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub not : Two → Two\nnot ff = tt\nnot tt = ff\n",
        "pub from m.F.Inner use *\nfrom m.F.Inner use kept as held\n",
        "pub from m.X use k\nfrom m.H use e\n\npub ruleset S = (e)\n\npub ruleset T = (m.H.e)\n";
        "pub use l.F.B.G\npub from l.F.B.G use G\npub from l.F.B use one, suc as next\n\npub data E : Type 0 where\n  e : E\n",
        "pub use m.Src\n\nunfoldable pub routed : Type 1\nrouted = Type 0\n\npub kept : Type 1\nkept = Type 0\n\nabbrev pub short : Type 1\nshort = Type 0\n\n\
        "r0", "T", "T2", "t0", "f", "Hid", "Q.r0", "m.B.t0", "v", "r1", "rk", "P.rk",
        "record { holds = is true }",
        "record { holds = is true }",
        "set-not-taken",
        "src/A.antt",
        "src/Far.antt",
        "src/Four.antt",
        "src/Two.antt",
        "src/Two.antt",
        "src/Waits.antt",
        "suc (".repeat(1500),
        "suc (".repeat(20_000),
        "suc (".repeat(deep),
        "these two are refused, and nothing else"
        "this text is not antt's, and nobody reads it\n",
        "tk2's type is shown"
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{cut:?}"
        "{d:?}"
        "{declared}"
        "{diags:?}"
        "{h:?}"
        "{OVER_LETS}all : (n : N) → P (k n n)\nall n = p\n\nf : N → N\nf a = let x = k a a in let g = all in a\n"
        "{OVER_LETS}data W (r : R) : Type 0 where\n  w : W r\n\nf : N → N\nf a = let t : R = record {{ fst = a ; snd = a }} in let x = g t in let q : P (g t) = p in let u : W t = w in a\n"
        "{OVER_LETS}f : N → N\nf x0 =\n{lets}  let q : P x40 = mk in\n  let r : P _ = q in\n  x0\n"
        "{OVER_LETS}f : N → N\nf x0 =\n{lets}  let q : P x40 = p in\n  let r : P x40 → N = λ u. x0 in\n  r q\n"
        "{refused:?}"
        "{refused:?}"
        "{said}"
        "{said}"
        "{ts:?}"
        "{} ",
        "{}",
        "{}",
        "ℕ → ".repeat(60),
        "ℕ → ".repeat(60),
        "𝕀 → (b : Bool) → Is b → Bool"
        &[
        &[
        &format!("from l.Wrong use bad\n\n{sound}\nabbrev pub w : Type 0\nw = bad\n"),
        &format!("use l.H1\nuse l.H2\nuse l.H3\nuse l.H4\n\n{sound}"),
        &format!("{two}\npub deep : Two\ndeep = {deep}\n"),
        &named(&h.declared, &h.declared_names)[..]
        &self,
        &self,
        &self,
        &src,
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
        (
        (
        (
        (
        ("", Some("f : Q.R → Q.T")),
        ("((x : ℕ) → ℕ) → ‸ℕ", false),
        ("(_ : Alias) →", "Alias"),
        ("(_ : ℕ) (y", "Alias"),
        ("(_ : ℕ) × ℕ", "ℕ"),
        ("(A : Type 0) → (ℕ → ℕ) → A", "f = ?a", Some("f = λ A x. ?")),
        ("(do s; z)", "(do s; z)"),
        ("(do\n      s -- the first\n      z)", "(do s; z)"),
        ("(do\n      s\n      h n) ⊕ z", "`(do s; h n) ⊕ z`"),
        ("(id t)", "[ i = 0 ] → B"),
        ("(id x)", "F f ∣ F u"),
        ("(id y)", "q 0 ∣ q 1"),
        ("(m : Bool) → Is m".to_string(), "Bool → Is n".to_string())
        ("(x : ℕ) × ‸ℕ", true),
        ("(y, _)", "Alias"),
        ("-- a comment in a term", "-- a"),
        ("-- a comment in a term", "term"),
        ("?a", vec!["n"]),
        ("?b", vec![]),
        ("?z", vec![]),
        ("A", ""),
        ("A", ""),
        ("A", "pub data N : Type 0 where\n  z : N\n"),
        ("A", None)
        ("A", records),
        ("A/Hid", "pub h : Type 1\nh = Type 0\n"),
        ("A/Kid", "pub k : Type 1\nk = Type 0\n"),
        ("A/Lib", "p.A"),
        ("above x = x", "x", "P c", "c"),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("Aside", ""),
        ("Aside", "p.C.Link"),
        ("Axiom.antt", "Lem", "abbrev pub Lem {ℓ}")
        ("B", "from m.A use N\n\npub f : N → N\nf k = k\n"),
        ("B", "p.B"),
        ("B", values),
        ("below y = y", "y", "P c", "c"),
        ("C", "mod Kid\nmod Link\nuse p.A\nuse p.B\nuse p.D\n"),
        ("C", "pub data N : Type 0 where\n  c : N\n"),
        ("C", "use p.A\nuse p.B\n"),
        ("C/Kid", ""),
        ("C/Kid", "p.C.Kid"),
        ("C/Lib", "p.C"),
        ("coe 0 1 (x. ℕ) ‸zero", false),
        ("d : R p → B", "p", "P c", "c"),
        ("D", "mod Kid\n"),
        ("D/Kid", ""),
        ("D/Kid", "p.D.Kid"),
        ("do\n  x ← zero\n  ‸x", true),
        ("do\n  x ← ‸zero\n  x", false),
        ("elim zero [ suc x ↦ x | zero ↦ ‸zero ]", false),
        ("f : {A : Type 0} → A\nf = {! !}\n", None),
        ("f : ℕ × ℕ\nf = {! zero !}\n", Some("(0, 0)")),
        ("f : ℕ → ℕ\nf n = ", Some(" \n")),
        ("f : ℕ → ℕ\nf n = \"abc", Some("\"abc")),
        ("f : ℕ → ℕ\nf n = suc (suc n", Some("suc (suc n")),
        ("f : ℕ → ℕ\nf n = suc {! (n !}", Some("{! (n !}")),
        ("f : ℕ → ℕ\nf n = {! -- n\n  !}\n", None),
        ("f : ℕ → ℕ\nf n = {! suc ?a !}\n".to_owned(), "?a", "inside"),
        ("f : ℕ → ℕ\nf n = {! suc {! !} !}\n", None),
        ("f : ℕ → ℕ\nf n = {- n", Some("{- n")),
        ("f : ℕ → ℕ\nf n =", None),
        ("f : ℕ → ℕ\nf n =\n  suc\n    (n", Some("(n")),
        ("f : ℕ → ℕ\nf zero = zero\nf (suc n = n", None),
        ("f : ℕ →\nf n = n", None),
        ("f : ℕ\nf = zero\n\t", None),
        ("f : ℕ\nf = {! !}\n", None),
        ("f : ℕ\nf = {! add zero !}\n", None),
        ("f : ℕ\nf = {! h (λ x. x) !}\n", None),
        ("f [] = ?\nf _ = zero", "[]", "it's a constructor"),
        ("f", None),
        ("field t h", "At zero t.one"),
        ("Fin zero → ℕ", "f i = ?", "i", 0, "f i = elim i [ ]"),
        ("from l.C", "l.C", "src/C.antt"),
        ("from l.F.B use *\n\npub red : ℕ\nred = one\n", &["red"]),
        ("from l.F.B use *\nfrom l.F.D use one\n", &["one"]),
        ("from l.F.B use *\npub from l.F.B use nope\n", "l.F.B use *"),
        ("from l.F.B use «in»\npub from l.F.B use *\n", &["«in»"]),
        ("from p.Low use N, s\n\nX : N\nX = s one".into(), None, 4),
        ("g : ", vec!["n", "ℕ"]),
        ("g : (q", "q"),
        ("hcom 0 1 zero [ 0 = 1 ↦ x. ‸zero ]", true),
        ("inner _ = a", "B"),
        ("k", "kept", "kept : Type 1"),
        ("later", "mod Named {n : ℕ}; mod In (i : ℕ)"),
        ("let t = tk in taken x20 t", 5_000_000),
        ("let x = zero in\n  let y = ‸", true),
        ("let x = ‸zero in x", false),
        ("Lib", "mod A\nmod B\nmod C\n"),
        ("Lib", "mod A\nmod B\nmod C\nmod D\n"),
        ("Lib", "pub mod A\npub mod B\n"),
        ("Lib", "pub mod A\npub mod B\npub mod C\npub mod U\n"),
        ("Lib", "pub mod A\npub mod B\npub mod U\n"),
        ("m.A", Some(of_a)),
        ("m.A.Hid", None),
        ("m.A.T", Some("(m.A) z : T; (m.A) a : T")),
        ("mod a_b", "a_b", "src/a_b.antt"),
        ("mod B", "B", "src/B.antt"),
        ("mutual\n  f : ℕ → → ℕ", None),
        ("other", "mod In (o : ℕ)"),
        ("P", "f = ?", Some("f = record { a = ?; b = ? }")),
        ("p", "plain", "plain : Type 1"),
        ("par/antt-project.json", r#"{"name":"par"}"#),
        ("plain w h", "At zero w"),
        ("Prim.antt", "tr", "abbrev pub tr {ℓ κ}")
        ("Prim.antt", "Unit")
        ("pub from l.F.B use *\n", &[][..]),
        ("pub from m.F.Inner use *\nuse m.Src as S\n", "Src"),
        ("pub from m.F.Inner use *\nuse m.Src\n", true),
        ("pub mod A", "A", "src/A.antt"),
        ("pub mod C", "C", "src/C.antt"),
        ("pub use l.F.B.*\n", &[("l.F.B.*", &of_b[..])][..]),
        ("pub use m.Src\nfrom m.F.Inner use *\n", true),
        ("Q", Some(of_a)),
        ("Q.Kid", Some("(m.A.Kid) k : Type 1")),
        ("Q.Own", None),
        ("Q.Shown", Some("(m.A.Kid) k : Type 1")),
        ("Q.T", Some("(m.A) z : T; (m.A) a : T")),
        ("r", Some("(m.A) x : T")),
        ("record { x : ℕ; y : ‸ℕ }", true),
        ("ResourceLimit", said.as_str())
        ("ResourceLimit", said.as_str())
        ("s (do\n      s\n      h n)", "`s (do s; h n)`"),
        ("s do\n      s\n      h n", "`s (do s; h n)`"),
        ("S → ℕ", "f s = ?", "s", 2, "f base = ?\nf (loop i) = ?"),
        ("Scope", span(src, "Prelude", "Prelude"))
        ("src/Lib.antt", "pub mod Q\n"),
        ("src/Q.antt", "k : Type 1\nk = Type 0\n"),
        ("src/Q/X.antt", ""),
        ("t x =", "x"),
        ("Tagged (_ : Alias)", "Alias"),
        ("Type 0", "f = ?", None),
        ("u : {y", "y"),
        ("U/D", "from m.A use N as K\n\npub f : K → K\nf k = k\n"),
        ("U/E", "pub data K : Type 0 where\n  c : K\n"),
        ("U/W", "pub from m.B use f\n"),
        ("U/W", values),
        ("use l.F.B.*\n", &[("l.F.B.*", &of_b[..])]),
        ("use l.F.B.*{- all of it -}\n", &[("l.F.B.*", &of_b[..])]),
        ("use m.Src\nfrom m.F.Inner use *\n", false),
        ("use m.Src\nunfoldable pub from m.F.Inner use *\n", true),
        ("v z =", "z"),
        ("v", "Vec ℕ 2", &["Vec", "ℕ"][..]),
        ("zero", 5_000_000),
        ("{! n", vec![]),
        ("{- (\n-}\nf : ℕ → ℕ\nf n = )", Some(")")),
        ("{- and a block comment -}", "block"),
        ("{- and a block comment -}", "{-"),
        ("λ (x : ‸ℕ). x", false),
        ("λ _. zero", "𝕀"),
        ("λ n _. n", "ℕ"),
        ("λ x (y : ‸x). y", true),
        ("ℕ × ℕ", "f = ({! zero !}, ?)", Some("f = (zero, ?)")),
        ("ℕ → {A : Type 0} → A → A", "f = ?a", Some("f = λ x. ?")),
        ("ℕ → ℕ × ℕ × ℕ", "f n = {! !}", Some("f n = (? , ? , ?)")),
        ("ℕ → ℕ", "f = {! hidden !}", Some("f = hidden ?")),
        ("ℕ", "f = ?a", None),
        ("ℕ", "f = suc {! zero !}", Some("f = suc zero")),
        ("ℕ", "f = suc{! zero !}", Some("f = suc(zero)")),
        ("ℕ", "f = {! suc !}", Some("f = suc ?")),
        ("ℕ", "f = {! suc ∘ suc !}", Some("f = (suc ∘ suc) ?")),
        ("ℕ", "f = {! zero -- c\n  !}", None),
        ("ℕ", "f = {! ℕ !}", None),
        ("→ ((y", "y"),
        (&*doubling, Some("h : ℕ / h")),
        (&*many, 10_000_000),
        (*name, &text[span.start as usize..span.end as usize]),
        (0..3)
        (0..5)
        (a.diagnostics().iter().filter(|d| d.kind != "UnusedUse"))
        (at("(two + zero)", "two + zero"), None, here, Ok("2")),
        (at("?h", "?h"), None, here, Err("this hole is empty")),
        (at("inside =", "inside"), None, here, Ok("suc (suc m)")),
        (at("known :", "known"), None, here, Ok("known")),
        (at("m + two", "m"), Some("inside"), here, Ok("suc (suc m)")),
        (at("rw (same", "same"), None, here, Ok("λ n. λ i. n")),
        (caret(at("{! same", "{!")), None, here, Ok("λ i. 2")),
        (checked.modules.iter())
        (crate::session::Status::HasHoles, false, 0)
        (crate::session::Status::HasHoles, true, 0, 0)
        (cut[whole..].iter()).all(|cut| *cut == Some(antt_ide::Cut::Answer)),
        (d.status, d.steps.elaboration)
        (d.status, d.steps.elaboration, said, projections, others)
        (d.status, said, shown().count(), open)
        (d[0].kind.as_str(), d[0].span),
        (ds[0].kind.as_str(), ds[0].message.as_str()),
        (ds[0].kind.as_str(), ds[0].message.as_str()),
        (errors.iter())
        (format!("\n{top}X : N\nX = one"), None, 4),
        (format!("\n{top}X : N\nX = p.Main.X"), None, 6),
        (format!("use m.B as Q\nfrom m.B use r0 as v\n\n{hole}"), 3),
        (format!("use p.Far\n{top}X : N\nX = Far.far"), None, 4),
        (format!("{all}\nc : Type 0\nc = (r0.\n\n{hole}"), 7),
        (format!("{all}\n{hole}"), 7),
        (format!("{all}\n{hole}\nc : Type 0\nc = (r0."), 7),
        (format!("{all}\n{hole}\n{{- half"), 7),
        (format!("{all}{refused}\n{hole}"), 7),
        (format!("{glob}\n{hole}"), 6),
        (format!("{glob}{refused}\n{hole}"), 6),
        (format!("{size}f : ℕ\nf = size {{! nil !}}\n"), "{!", "{A}"),
        (format!("{size}f : ℕ\nf = {{! size nil !}}\n"), "{!", "{A}"),
        (format!("{top}from p.Far use s\n\nX : N\nX = s z"), None, 4),
        (format!("{top}mod Child\n"), None, 5),
        (format!("{top}X : N\nX = (z"), None, 1),
        (format!("{top}X : N\nX = far"), None, 2),
        (format!("{top}X : N\nX = p.Far.far"), None, 1),
        (format!("{top}X : N\nX = p.Far.far"), None, 2),
        (format!("{top}X : N\nX = p.Far.far\n\n{clash}"), None, 2),
        (format!("{top}X : N\nX = p.New.new"), None, 3),
        (format!("{top}{is}{f}{opens}?"), None, 1),
        (format!("{top}{is}{f}{opens}is"), None, 1),
        (format!("{top}{two}a : Is\n\nb : B\nb = A.c\n"), None, 1),
        (from_source.each_ref()).map(|(brought, joined)| (brought.len(), joined.len())),
        (h.declared.as_str(), h.instantiated.as_deref()),
        (has_holes, true, both, 0)
        (hover, reads_back)
        (hover.declared, hover.instantiated)
        (hover.declared, hover.instantiated)
        (hover.declared, hover.instantiated.expect("its type here"))
        (hover.declared.as_str(), hover.instantiated.as_deref()),
        (inside().map(|i| preview_of(&i.ty)))
        (refused.message).contains("is the file of the module in whose folder it lies"),
        (self.asked.borrow_mut()).push((name.to_string(), at.clone()));
        (signature.clone(), "Is true → Is false → Bool".to_string())
        (st0, st1),
        (status, said, open),
        (status, said, projections, others),
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ))
        ))
        )),
        )),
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
        );
        );
        );
        );
        );
        );
        );
        )]
        )]
        *(if enough(half) { &mut long } else { &mut short }) = half;
        ..antt_terms::syntax::ArenaCapacity::SMALL
        ..at
        ..here
        ..here
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .declared;
        .declared;
        .diagnostics()
        .diagnostics()
        .diagnostics()
        .diagnostics()
        .expect("a binder's type");
        .expect("a hover")
        .expect("a use");
        .expect("hover on Lem")
        .expect("no stack overflow");
        .expect("the hole's goal");
        .filter(|(_, kind)| module || *kind != Module)
        .filter(|(at, _)| *at >= OVER_LETS.len());
        .filter(|d| d.message.contains("the session's term arena is full"))
        .filter(|d| d.severity == antt_ide::Severity::Error)
        .filter(|d| d.severity == antt_ide::Severity::Error)
        .filter(|d| d.severity == antt_ide::Severity::Error)
        .filter(|d| matches!(d.kind.as_str(), "Lexical" | "Layout" | "Parse" | "Scope"))
        .filter(|t| t.kind != TokenKind::Comment)
        .filter(|t| t.kind == Module)
        .filter_map(|t| Some((t.span.into(), crate::ide::lexical_kind(t.kind)?)))
        .find(sub)
        .find(|d| d.kind == "Goal")
        .hover(off(&src, "deep : Type 1", "deep"))
        .hover(off(ax, "use Lem", "Lem"))
        .hover(off(src, "= leveled zero", "leveled"))
        .hover(off(src, "same u = u", "u"))
        .into_iter()
        .into_iter()
        .into_iter()
        .into_iter()
        .into_iter()
        .iter()
        .iter()
        .join("../../fixtures/surface/libraries/basic");
        .join("../../fixtures/surface/libraries/basic/src");
        .join("../../fixtures/surface/libraries/basic/src/App");
        .join("../../fixtures/surface/libraries/basic/src/App/Main.antt");
        .join()
        .map(|(name, kind)| (name.to_string(), kind))
        .map(|d| (d.kind.clone(), d.message.clone()))
        .map(|d| {
        .map(|i| format!("  let x{i} : N = k x{0} x{0} in\n", i - 1))
        .map(|i| format!("  let x{i} : N = k x{0} x{0} in\n", i - 1))
        .map(|k| match k {
        .map(|k| match k {
        .map(|n| {
        .map(|shown| shown.expect("a type at this use"))
        .map(|t| &both[t.span.start as usize..t.span.end as usize])
        .map(|t| (&root[t.span.start as usize..t.span.end as usize], t.kind))
        .map(|t| (t.span, t.kind))
        .match_indices("mk")
        .spawn(move || {
        .stack_size(STACK)
        .take_while(|t| t.span.end <= header_ends)
        .unwrap()
        .unwrap_or_else(|| panic!("no {sub:?} in {ctx:?}"))) as u32
        // (a folder of this test's own, with no project file in it; none stands above the temporary folder either, or
        // (a project file that appears now is not watched: the host said which module the text is)
        // (a token stands right behind the glob)
        // (An assertion that fires does not end the run. The session catches it, elaborates the
        // (at a variable its type is all there is; at the constructor `p` it stands beside the signature)
        // (but for the warnings that nothing uses the lines, which are here to have the modules loaded)
        // (each over the one before, so that no two share their nodes)
        // (in the list each name stands behind a space)
        // (it imports nothing)
        // (its type is the domain's, which the written one converts with)
        // (left to project files, the text is no module)
        // (nothing uses the lines of these texts, and each is warned of: not what is looked at here)
        // (the caret just past a name counts as on it)
        // (the globs are read in written order when the header has ended)
        // (what was read for the first call, under another `k`, does not serve the second)
        // declaration again without recording, and leaves a note that begins `internal:`. An `open` that
        // each child that is there was asked about once, as a whole
        // is then accepted leaves none, and a declaration whose second run stops too may leave none, so
        // nothing but a glob's token has the answer
        // the first analysis over the cache elaborates what is not cached yet, and caches it
        // the first assertion fails)
        // the list of what was caught is read as well.)
        // the second loads every import: shown by a session of the same kind over the same cache
        // what the editor shows at each token, as text, through the front end the server uses
        // what the host calls no module is not checked, and is told why in the host's words
        1,
        [
        [
        [
        [
        [
        [
        ["B.*", "C.*", "E.*"].map(|glob| {
        ["g", "x", "y", "z", "P"].map(|name| it.contents(text, seen, at, name).is_ok())
        ["h", "k", "b"].map(|name| head(name).items[0].1.rsplit('.').next().map(str::to_owned))
        ["P (k a 1)"]
        ["P (k a a)"]
        ["P t.fst"]
        ["P x", "P (g 0)"]
        ["P x", "P (k a (s a))"]
        ["P x", "P (k a a)"]
        ["P x", "P x", "P (k a a)"]
        ["P x", "P x", "P x"]
        ["P x", "P x"]
        ["P x"]
        ["P x"]
        ["P x"]
        ["p.A p.B p.C", "p.A p.B"]
        ["scratch.T.pair", ".1"].map(|sub| kind(&analyze(far), far, "= scratch.T.pair.1", sub));
        ["Vec", "ℕ", "Vec", "ℕ", "two", "Vec", "ℕ"]
        ["ℕ", "Vec", "two"]
        [(
        [(
        [("C", DefSite::ThisFile(span(src, "{B = C}", "C")))]
        [("routed", true, &MARKS[..]), ("kept", false, &MARKS[..2])]
        [("ℕ", DefSite::ThisFile(span(src, "data ℕ", "ℕ")))]
        [(7, 1), (4, 1), (0, 0)]
        [] => None,
        [DefSite::BuiltIn { name, text, span }] => {
        [DefSite::OtherFile { path, .. }] => {
        [DefSite::ThisFile(s)] => Some(*s),
        [named(&mut root), named(&mut user)],
        [row("l.Wrong", "ImportHasErrors", Error)]
        [shown.declared_cut, data.declared_cut, limited.declared_cut],
        [TokenKind::Definition, TokenKind::Projection].map(Some)
        [value, lacking],
        [whole("src/A/Deep.antt")]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ] {
        ] {
        ],
        ],
        ];
        _: &mut crate::fmt::FmtScope<'_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
        a
        a.changed_files(),
        a.changed_files(),
        a.changed_files(),
        a.changed_files(),
        a.changed_files().len(),
        a.definition(at)
        a.definition(at)
        a.definition(at),
        a.definition(off(src, "= r.fst", "fst")),
        a.definition(off(SRC, "[[ k + k ]]", " ]]")),
        a.definition(off(src, "as ax", "ax")),
        a.definition(off(src, "fst = p }", "fst")),
        a.definition(off(src, "i = 0 ↦ q j", "q")),
        a.definition(off(src, "n = p.snd", ".snd")),
        a.definition(off(src, "o.snd", ".snd")),
        a.definition(off(src, "p.fst", ".fst")),
        a.definition(off(src, "Prim.Axiom", "Prim")),
        a.definition(off(src, "twice zero", "zero")),
        a.definition(off(src, "{ holds = is true }", "holds")),
        a.definition(off(src, "{ snd = false }", "snd")),
        a.definition(off(src, "{ snd = true; fst", "snd")),
        a.hover(at).map(|h| h.declared).as_deref(),
        a.hover(inside.start)
        a.hover(inside.start)
        a.hover(off(&src, "λ w.", "w"))
        a.hover(off(src, "= given", "given"))
        a.hover(off(src, "twice zero", "twice"))
        a.hover(off(src, "twice zero", "zero"))
        a.hover(off(src, ctx, sub))
        a.tokens()
        a.type_of(span(src, "(two) {-", "(two)")),
        abbrev cat : (b : N) {{c : N}} → Path N b c → Path N b c → Path N b c\ncat b e q = e\n\
        abstract_definitions: all,
        all
        all.sort_by(|x, y| x.0.cmp(&y.0));
        allow_holes: false,
        analyzed_at(&dir, "C", files[2].1, None),
        analyzed_at(&dir, "Lib", files[0].1, None),
        antt_ide::Brought::new(name.to_string(), kind, sites.to_vec())
        antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&p, &s, stack, None));
        antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&p, &s, stack, None));
        antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&p, src, stack, None))
        antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&p, src, stack, None));
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        artifacts.iter().map(|(k, _)| *k).collect::<Vec<_>>()
        ask(
        asked(text, at, |it, text, seen, at| {
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!a.diagnostics().is_empty(), "{lines}");
        assert!(!a.diagnostics().is_empty(), "{lines}");
        assert!(!a.tokens().is_empty());
        assert!(!colored(what), "{what}");
        assert!(!cut.declared.contains("[cut") && cut.shown().0.ends_with(antt_ide::CUT_MARKER));
        assert!(!has(&brought, "Src"), "{lines}");
        assert!(!has(&brought, covered), "{lines}");
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        assert!(a.diagnostics().iter().any(quotes), "{:?}", a.diagnostics());
        assert!(checked.accepted());
        assert!(data.declared.starts_with(cut.declared.trim_end()));
        assert!(edit.as_ref().is_err_and(|it| it.contains(why)), "{edit:?}");
        assert!(edit.as_ref().is_err_and(|it| it.contains(why)), "{edit:?}");
        assert!(editor[name] == *bytes, "{name}: the editor's file differs");
        assert!(has(&brought, "Src"), "{glob}");
        assert!(in_the_hole.iter().any(|it| it == name), "{name}");
        assert!(is_admitted, "{:?}", it.diagnostics());
        assert!(is_it, "{file} {cached}: {changed:?}");
        assert!(lexed.iter().any(|(_, k)| *k == kind), "{kind:?}");
        assert!(shown.contains("(f b).pt {X = B}"), "{shown}");
        assert!(steps < most, "{body}: {steps} steps");
        assert!(text.contains("\n--@ reads complete "), "{name}");
        assert!(told.is_empty(), "{told:?}");
        assert!(why.contains("has no project file"), "{why}");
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
        assert_eq!(
        assert_eq!(a.brings(glob).as_deref(), Some(&of_inner[..]), "{marks}");
        assert_eq!(a.brings(off(&text, "l.F.B use *", "l")), whole, "{lines}");
        assert_eq!(a.brings(off(&text, "l.F.B use *", "l")), whole, "{lines}");
        assert_eq!(a.brings(off(&text, refused, refused)), None, "{lines}");
        assert_eq!(a.brings(off(&text, unread, unread)), None, "{lines}");
        assert_eq!(a.caught(), [], "{}", f.display());
        assert_eq!(a.changed_files(), []);
        assert_eq!(a.changed_files(), named(Some(&project)), "{what}");
        assert_eq!(a.computed_type(y, "Pick ff"), Some("Two"));
        assert_eq!(a.diagnostics(), []);
        assert_eq!(a.diagnostics(), []);
        assert_eq!(a.diagnostics(), [], "{lines}");
        assert_eq!(a.diagnostics()[0].kind, "NoModule");
        assert_eq!(a.goals().count(), 1);
        assert_eq!(a.hover(off(src, ctx, comment)), None, "{comment}");
        assert_eq!(a.joins(glob), Some(Vec::new()), "{marks}");
        assert_eq!(a.joins(off(&text, refused, refused)), None, "{lines}");
        assert_eq!(a.joins(off(&text, unread, unread)), None, "{lines}");
        assert_eq!(a.other_files(), [STATED]);
        assert_eq!(a.refused().as_deref(), Some("this is no crate's"));
        assert_eq!(a.type_of(span(src, "= far y", "far y")), None);
        assert_eq!(both.as_deref().ok(), signature, "{text}: {said:?}");
        assert_eq!(brought, left, "{lines}");
        assert_eq!(brought.last(), Some(&u), "{child}");
        assert_eq!(cold, warm, "{text:?}");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].span, span(src, "ℕ →", "→"));
        assert_eq!(declared(shown), line);
        assert_eq!(declared(written), line);
        assert_eq!(edit.as_ref().ok().map(|it| &*it.text), found, "{edit:?}");
        assert_eq!(edited, expected);
        assert_eq!(edited, format!("{data}f : {signature}\n{expected}\n"));
        assert_eq!(errors(&a), [], "{child}");
        assert_eq!(errors(&a), [], "{lines}");
        assert_eq!(errors(&a), [], "{lines}");
        assert_eq!(errors(&a), [], "{marks}");
        assert_eq!(found, listed_there, "{text:?}");
        assert_eq!(goals, expected, "{broken}");
        assert_eq!(h.declared, name);
        assert_eq!(h.declared, shown);
        assert_eq!(h.instantiated.unwrap_or(h.declared), shown, "{text}");
        assert_eq!(hover.instantiated.as_deref(), Some("ℕ → ℕ"), "{at}");
        assert_eq!(hover.instantiated.as_deref(), Some(shown));
        assert_eq!(joined, [], "{glob}");
        assert_eq!(joined, [], "{lines}");
        assert_eq!(joined, Some(Vec::new()), "{lines}");
        assert_eq!(joined, std::slice::from_ref(&src), "{lines}");
        assert_eq!(kind(&a, &text, unread, path), None, "{lines}");
        assert_eq!(kind(&a, src, ctx, "_"), Some(TokenKind::Binder), "{ctx}");
        assert_eq!(kind(&a, src, ctx, label), Some(TokenKind::Field), "{label}");
        assert_eq!(left, vec!["Goal"; goals], "{edited}");
        assert_eq!(lib.definition(at + 2), [], "nor does the next line");
        assert_eq!(lib.definition(at - 2), [], "the word `mod` leads nowhere");
        assert_eq!(lib.hover(at), None);
        assert_eq!(listed(name).as_deref(), members, "{name}");
        assert_eq!(named.iter().map(|(n, _)| *n).collect::<Vec<_>>(), names);
        assert_eq!(names(&lines, "l.F.C use *"), of_c(false), "{leaf}");
        assert_eq!(names.iter().any(|it| it.0 == "x"), offered, "{body}");
        assert_eq!(origins.is_empty(), !imports);
        assert_eq!(refused.span, span(SRC, "mod Gone", "Gone"));
        assert_eq!(reused(), [false; 4]);
        assert_eq!(reused(), [true, true, true, false]);
        assert_eq!(seen(lines, "from m.F use u"), (true, unfolds), "{lines}");
        assert_eq!(seen(lines, "use m.F.Src"), (public, false), "{lines}");
        assert_eq!(seen, (true, unfoldable), "{child}");
        assert_eq!(shown(ctx, "_"), says(ty, None), "{ctx}");
        assert_eq!(shown(Some(cache())), from_source, "{}", path.display());
        assert_eq!(shown(Some(cache())), from_source, "{}", path.display());
        assert_eq!(shown(span(src, "far x", "x")), None);
        assert_eq!(shown(y).as_deref(), Some("Pick ff"));
        assert_eq!(shown, types);
        assert_eq!(text, shown);
        assert_eq!(texts, filled, "{at}: {edits:?}");
        assert_eq!(told(lines, "m.F.Sh use *"), of_sh, "{lines}");
        assert_eq!(told(lines, "m.F.Un use *"), (of_un, Vec::new()), "{lines}");
        assert_eq!(with, without, "{limit}");
        at("F/B", "  zero : Col", "zero"),
        at("F/B", "  zero : ℕ", "zero"),
        at: &crate::plugin::Bracket<'_>,
        at: &crate::plugin::Bracket<'_>,
        at: &crate::session::Placed,
        at_each_mk(&format!(
        axioms: Default::default(),
        axioms: Vec::new(),
        b.hover(off(&src2, "suc (m + n)", "("))
        below.definition(off(a, "mod Deep", "Deep")),
        brief("use l.Sound\nuse l.Wrong\nuse l.Holed\nuse l.Waits\nuse l.Via\n"),
        brief("use package.l.Wrong\n"),
        brought.into_iter().map(|b| (b.name, b.kind)).collect()
        built_in(a.definition(at)),
        built_in(analyze(ax).definition(at)),
        by_statement: true,
        c.info
        c.info.iter().map(|i| i.ty.clone()).collect::<Vec<_>>()
        cache: None,
        cache_below: Vec::new(),
        carry: None,
        chosen("(two (suc zero))", "two (suc zero)"),
        chosen("(two (suc zero))", "two (suc"),
        chosen("= (id (ℕ → ℕ) two) zero", "(id (ℕ → ℕ) two) zero"),
        chosen("= (id (ℕ → ℕ) two) zero", "(id (ℕ → ℕ) two)"),
        chosen(line, "{- twice -} (two (suc zero)) -- done\n"),
        computed_types: false,
        crate::ide::analyze_path(&p, &main, stack, Some(c))
        crate::ide::analyze_path(super::scratch_path(), &src, unlimited, None)
        crate::ide::analyze_path_in(
        crate::ide::analyze_path_in(
        crate::ide::analyze_path_in(
        crate::ide::Surface::under(crate::session::CheckOptions {
        crate::session::check_file_with(
        crate::session::check_file_with(
        crate::session::check_file_with(
        crate::session::check_file_with(
        crate::session::check_file_with(
        crate::session::CheckOptions::under(antt_terms::store::Limits::on(
        crate::session::one_line(byte, &[], &[], whole),
        crate::session::one_line(src, &[], &[], whole),
        crate::session::try_check_with(text, &module, &mut *found, (opts.clone(), false)).unwrap();
        d.iter().map(|d| (d.kind.as_str(), d.severity)).collect();
        d.notes
        d.notes
        d[0].message.contains(
        decided.related,
        declared("fst : A", "fst")
        declared("fst : A", "fst")
        declared("fst : A", "fst")
        declared("holds : Is flag", "holds")
        declared("snd : Bool\n\nrecord Other", "snd")
        declared("snd : Bool\n\nrecord Proved", "snd")
        declared("snd : ℕ\n\nabbrev first", "snd")
        declared("snd : ℕ\n\nrecord Other", "snd")
        declared.starts_with("deep : Type 1 -- under mod _ (X0 : Type 0); mod _ (X1 : Type 0); "),
        def("double :", "double"),
        diags.iter().any(|d| d.kind == "ResourceLimit"
        dir: dir.join("cache"),
        dir: dir.join("cache"),
        dir: dir.join("cache"),
        dir: dir.join("cache"),
        dir: dir.join("cache"),
        editor.keys().collect::<Vec<_>>(),
        end: at.start,
        end: s + sub.len() as u32,
        eprintln!(
        Err(crate::plugin::Refusal::new(at.whole, "it has no syntax"))
        Err(crate::plugin::Refusal::new(at.whole, "it has no syntax"))
        errors(&analyzed_at(dir, "Probe", &line, None)).is_empty()
        f (s (s n)) m k e = f (s (s n)) m k e\n"
        f : (n m k : N) → Path N m k → Path N m k\nf z m k e = e\nf (s z) m k e = cat m (f z m k e) (rw e ({large}))\n\
        f(
        f(
        f(
        f(
        f(
        f("let q : P (k a a) → N = λ _. a in k (let x = k a a in let r : P x = mk in q mk) (q mk)"),
        f("let t : R = record { fst = k a a ; snd = a } in let q : P t.fst = mk in a"),
        f("let x : N = k (let y = k a a in y) a in let q : P (k (k a a) a) = mk in a"),
        f("let x = k a a in let q : P _ = mk in let r : P x = q in a"),
        f("let x = k a a in let q : P x → N = λ _. a in elim x [ z ↦ q mk | s _ ↦ a ]"),
        f("let x = k a a in let q : P x → N = λ _. a in k (q mk) (let x = z in q mk)"),
        f("let x = k a z in let q : P (k a (s z)) = mk in a"),
        file: dir.join(crate::project::PROJECT_FILE),
        files.len()
        files.len() > 100,
        files.len(),
        first.contains("x : Vc (f 0)") && first.contains("given i = 0"),
        folds: None,
        for &(glob, brought) in globs {
        for (at, typed, how, expected) in rows {
        for (name, color, sites) in [
        for (name, origin) in &origins {
        for (of_the_leaf, of_the_glob) in pairs {
        for (text, write, opened) in texts {
        for at in [at, at + 1] {
        for body in [
        for brought in of_inner.iter().filter(|b| b.kind == Definition) {
        for d in 0..10 {
        for d in a.diagnostics() {
        for e in std::fs::read_dir(from).unwrap() {
        for i in 0..n {
        for rest in ["", other, same] {
        for shown in [false, true, false, true] {
        for t in a.tokens().iter().filter(|t| !globs.contains(&t.span)) {
        for text in expected {
        for_a_report: false,
        format!(
        format!(
        format!("from p.Two use Two\n{lines}{uses}")
        format!("{SRC}\nabbrev oops : ℕ\noops = nope\n\nabbrev later : ℕ\nlater = double zero\n");
        full("[[ k + k ]]", "+")
        goal.related,
        h.declared
        h.declared
        h.declared
        h.declared
        h.declared
        h.declared
        h.declared.starts_with("(prelude) refl :"),
        h.declared.starts_with("(prelude) tr {ℓ κ} :"),
        header,
        heads: None,
        hover("(j. A j)", "(")
        hover("(j. A j)", "(").is_some_and(|t| t.starts_with("Type")),
        hover("(x y : 𝕀)", "y").map(|h| h.declared).as_deref(),
        hover("[[ k + k ]]", "+").as_deref(),
        hover("double :", "double").as_deref(),
        hover("λ i j. surf i j", "surf")
        hover("λ i. a", "λ")
        hover("λ i. a", "λ").is_some_and(|t| t.starts_with("Path")),
        hover("→ A → A → Type ℓ", "A").as_deref(),
        implicits_shown: false,
        import.map(|s| s.start),
        inside().any(|i| i.ty.contains(" in Tk2 (") && i.cut.is_none()),
        interfaces: Default::default(),
        is("(id (ℕ → ℕ) two) zero", "ℕ")
        is("(id (ℕ → ℕ) two) zero", "ℕ")
        is("two (suc zero)", "ℕ")
        is("two (suc zero)", "ℕ")
        is("two (suc zero)", "ℕ")
        it.contents(text, seen, at, "c")
        it.contents(text, seen, at, "c.self")
        it.contents(text, seen, at, "d")
        item_encoder: Default::default(),
        k("(k : ℕ)   -- the argument", "-- the argument"),
        keeps_files: |_| true,
        keeps_records: |_, _| true,
        kernel: None,
        kind(&a, &src, "= double zero", "double"),
        kind(&a, &src, "double :", "double"),
        kind(&a, &src, "later =", "later"),
        kind(&a, src, "-- header", "-- header"),
        kind(&a, src, "= r.fst", ".fst"),
        kind(&a, src, "twice zero", "zero"),
        kind(&a, src, "x = 0 ↦ q y", "y"),
        kind(&a, src, "zero :", "zero"),
        kind(&a, src, "{ holds = is true }", "holds"),
        kind(&c, tactic, "(normalize x", "normalize"),
        kind(&c, tactic, "normalize x at)", "at"),
        kind(&c, tactic, "rw x at (", "at"),
        kinds,
        kinds,
        large < small * 16,
        late(&check(needed - 1)),
        let (a, text) = analyzed_as_f(&dir, lines, cache);
        let (a, text) = analyzed_as_f(&dir, lines, None);
        let (a, text) = analyzed_as_f(&dir, lines, None);
        let (a, text) = analyzed_as_f(&dir, lines, None);
        let (a, text) = analyzed_as_f(&dir, lines, None);
        let (a, text) = analyzed_as_f(&dir, lines, None);
        let (before, after) = (&text[..at], &text[at + sub.len()..]);
        let (brought, joined) = told(lines, "m.F.Inner use *");
        let (brought, joined) = told(lines, "m.F.Inner use *");
        let (brought, joined) = told(lines, glob);
        let (dir, threads) = (cache, 0);
        let (edited, left) = super::with_large_stack(move |_| {
        let (it, is_admitted) = analyzed(&text);
        let (module, _) = crate::session::resolver_for(path, stack).unwrap();
        let (module, mut found) = crate::session::resolver_for(&path, stack).unwrap();
        let (p, c, text) = (path.clone(), cache(), importing(from..from + 5));
        let (p, s, c) = (path.clone(), src.clone(), cache());
        let (path, dir) = (dir.join("src/Main.antt"), dir.join("cache"));
        let (path, dir) = (path.clone(), dir.join("cache"));
        let (path, dir) = (tree.path("src/U.antt"), tree.path("cache"));
        let (path, moved) = (dir.join("src/C.antt"), dir.join(format!("src/{file}.antt")));
        let (path, text) = (
        let (stops, keep) = (span_of("stops"), span_of("keep"));
        let (surface, path) = (surface(), super::scratch_path().display().to_string());
        let (surface, path) = (surface(), super::scratch_path().display().to_string());
        let (text, names) = match &h.instantiated {
        let [cold, _, warm] = [true, false, false].map(listed);
        let [refused] = diagnostics.as_slice() else {
        let [with, without] = [true, false]
        let _ = std::fs::remove_dir_all(&dir);
        let a = analyze(&src);
        let a = analyze(&src);
        let a = analyze(&src);
        let a = analyzed_at(&dir, "F", &text, None);
        let a = analyzed_at(&dir, "F", &text, None);
        let a = analyzed_at(&dir, "F", &text, None);
        let a = antt_terms::with_large_stack(move |stack| {
        let a = antt_terms::with_large_stack(move |stack| {
        let a = crate::ide::analyze_path(&dir.join("T.antt"), SRC, unlimited, None);
        let a = crate::ide::analyze_path(&p, &s, stack, Some(cache));
        let a = crate::ide::analyze_path(super::scratch_path(), &src, stack, None);
        let a = crate::ide::analyze_path_in(
        let a = crate::ide::Surface::under(opts).analysis(&path.display().to_string(), src);
        let a = surface.analysis(&path.display().to_string(), src);
        let a = surface.analysis(&super::scratch_path().display().to_string(), src);
        let a = surface.analysis(&super::scratch_path().display().to_string(), src);
        let a = surface.analyze("made/up/Fam.antt", SRC);
        let a = surface.analyze(&made_up, src);
        let about = &src[hover.span.start as usize..hover.span.end as usize];
        let all = ["Fam.Built", "Fam.Text", "Fam.Bare"];
        let all = some.diagnostics();
        let analyzed = |text: &str| {
        let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
        let at = off(&text, glob, glob);
        let at = off(root, line, name);
        let at = off(src, &clause, " at") + 1;
        let at = off(src, ctx, field) as usize;
        let at = off(src, ctx, field) as usize;
        let at = |g: &crate::report::Goal| &src[g.span.start as usize..g.span.end as usize];
        let at = |it: &str| text.find(it).expect("it is there") as u32;
        let at = |name: &str| off(SRC, &format!("mod {name}"), name);
        let bind = "infixl 1 ◌>>=◌\n◌>>=◌ : ℕ → (ℕ → ℕ) → ℕ\nm >>= k = k m\n";
        let body = preview_of(body);
        let both = said
        let brought = a.brings(at).expect("a glob").into_iter();
        let brought = a.brings(off(&text, "m.F.", "m")).expect("a glob");
        let brought = a.brings(off(&text, glob, glob)).expect("a glob");
        let brought: Vec<String> = (names(lines, "l.F.B use *").into_iter())
        let built = DefSite::Built {
        let built = match name {
        let c = antt_terms::with_large_stack(move |stack| {
        let c = check(limit);
        let c = crate::session::check_file_with(&src, opts);
        let c = crate::session::check_modules(&roots, &mut *found, opts).unwrap();
        let cache = cache.map(|dir| crate::session::Cache { dir, threads: 0 });
        let cache = cached.then(|| crate::session::Cache {
        let cache = crate::session::Cache { dir: d, threads: 0 };
        let changed = a.changed_files();
        let changed = a.changed_files();
        let checked = crate::session::check_path(
        let checked = crate::session::check_path(&path, &text, options);
        let clause = format!("{clause} = first {{tag = zero}} _ h at");
        let colored = |name: &str| kind(&*a, SRC, &format!("mod {name}"), name);
        let ctx = &format!(" {}", brought.name);
        let d = analyze(src).diagnostics();
        let d = c.decls.iter().find(|d| d.name == "big").expect("big");
        let d = c.decls.iter().find(|d| d.name == "f").expect("f");
        let d = c.decls.iter().find(|d| d.name == "late").expect("late");
        let d = c.decls.iter().find(|d| d.name == "late").expect("late");
        let declared = format!("{name} : ℕ");
        let declared = |ty: &str| {
        let diagnostics = a.diagnostics();
        let diagnostics = a.diagnostics();
        let dir = laid_out("meanwhile", "p", &files);
        let dir = std::env::temp_dir().join(format!("antt-ide-no-module-{}", std::process::id()));
        let edit = asked(&text, at, |it, text, seen, at| it.refine(text, seen, at));
        let edit = asked(text, "{!", |it, text, seen, at| it.auto(text, seen, at));
        let edit = super::with_large_stack(move |_| {
        let edited = super::with_large_stack(move |_| {
        let edits = asked(forced, at, |it, text, seen, at| it.solve(text, seen, at));
        let errors = (a.diagnostics().into_iter())
        let errors: Vec<_> = errors.collect();
        let expected = expected.map(|it| format!("{data}f : {signature}\n{it}\n"));
        let expected: Vec<_> = held.into_iter().chain(["?h"]).collect();
        let family = std::sync::Arc::new(Family::default());
        let found = cold.iter().filter(|it| it.is_ok()).count();
        let from = off(&src, "stops x = let", "let");
        let from_source = shown(None);
        let glob = off(&text, "m.F.Inner use *", "m");
        let globs: Vec<Span> = globs.iter().map(|(g, _)| span(&text, g, g)).collect();
        let goals: Vec<_> = a.goals().map(at).collect();
        let h = a
        let h = a
        let h = a.hover(off(&src, at.0, at.1)).expect("a type");
        let h = a.hover(off(src, at, name)).expect("a type");
        let half = (short + long) / 2;
        let head = |name| a.head_of_the_type(off(src, "t A h k b", name)).unwrap();
        let held = std::rc::Rc::new(crate::session::Held::new(true));
        let held = std::rc::Rc::new(crate::session::Held::new(true));
        let holds = surface().holding(held.clone());
        let holds = surface().holding(held.clone());
        let hover = a.hover(at).expect("a hover");
        let hover = a.hover(off(src, ctx, at)).expect("a hover");
        let hover = a.hover(off(src, ctx, label)).expect("a hover");
        let hover = a.hover(off(src, ctx, name)).expect("a hover");
        let hover = a.type_of(span(src, ctx, stretch))?;
        let hover = analyze(src).hover(at).expect("a hover");
        let hover = it.hover(at as u32).expect("a hover");
        let imports = src
        let inside =
        let inside = || c.info.iter().filter(|i| i.span.start > d.span.start);
        let inside = || c.info.iter().filter(|i| i.span.start > d.span.start);
        let is_it = matches!(&changed[..], [ReadFile::Module { name, .. }] if name == module);
        let joined = a.joins(off(&text, "l.F.B use *", "l"));
        let last = cut.declared_names.last().expect("names");
        let last = |g: &crate::report::Goal| {
        let left: Vec<&str> = (all.into_iter())
        let line = format!("{marks}{line}\n");
        let line = Some(format!("t : W {shown}"));
        let lines = format!("from l.F.C use *\n{leaf}\n");
        let lines: String = (some.clone().map(|m| format!("use p.M{m:02}\n"))).collect();
        let listed = |cold: bool| {
        let marked = marks.contains("unfoldable");
        let mut a = antt_terms::with_large_stack(move |stack| {
        let mut a = surface.analyze(&made_up, src);
        let mut all: Vec<_> = seen(main).into_iter().map(|d| (d.0, d.1, d.2)).collect();
        let mut dirs = vec![root.to_path_buf()];
        let mut dirs = vec![root.to_path_buf()];
        let mut out = std::collections::BTreeMap::new();
        let mut out = std::collections::BTreeMap::new();
        let mut over = "ff".to_string();
        let mut s =
        let mut stack = vec![root.join(dir)];
        let mut surface = crate::ide::Surface::on_stack(stack).with_cache(Some(cache));
        let mut text = "from p.Two use Two, ff, not\n".to_string();
        let name = |it| match it {
        let named = named(&h.declared, &h.declared_names);
        let names = analyze(&src.replace('‸', "")).names_at(src.find('‸').unwrap() as u32);
        let near = surface.analyze_near(&path, &text, at("a = "), false);
        let of_inner = [
        let of_sh = (vec![name("u", Definition, false)], Vec::new());
        let of_un = vec![name("Src", Module, false), name("u", Definition, unfolds)];
        let one = vec![std::sync::Arc::clone(&family) as std::sync::Arc<dyn crate::plugin::Plugin>];
        let open = shown().filter(|i| i.ty.contains('?')).count();
        let options = crate::session::CheckOptions {
        let opts = crate::session::CheckOptions {
        let opts = crate::session::CheckOptions {
        let opts = crate::session::CheckOptions {
        let origins = antt_terms::with_large_stack(move |stack| {
        let others = inside().count() - projections.len();
        let p = dir.join("src/Main.antt");
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = f.clone();
        let p = path.clone();
        let p = span(src, "= p", "p");
        let pairs =
        let pasted = format!("{before}(let it : {ty} = {sub} in it){after}");
        let path = dir.join(file);
        let path = dir.join(format!("src/{file}.antt"));
        let path = path.clone();
        let path = path.clone();
        let path = path.display().to_string();
        let path = path.display().to_string();
        let path = super::scratch_path();
        let path = super::scratch_path();
        let path = unread.trim_end_matches(" use *");
        let place = text.find("zero").expect("declared");
        let plain = crate::ide::Surface::on_stack(stack).analyze(&made_up, src);
        let plugins = crate::plugin::Plugins::new(one).expect("one");
        let projections: Vec<&str> = inside()
        let projections: Vec<String> = projections.into_iter().map(str::to_owned).collect();
        let public = marks.contains("pub");
        let quotes = |d: &antt_ide::Diagnostic| d.message.contains(shown);
        let reads_back = analyzed(&pasted).1;
        let reused = || {
        let roots = [module, "p.Q.X".to_string()];
        let s = off(src, ctx, ctx);
        let said =
        let said = (d.noted.iter()).any(|n| {
        let said = asked(text, "{!", |it, text, seen, at| it.helper(text, seen, at));
        let seen = seen_from_beside(&dir, &text, "from m.F use u");
        let seen = surface.analysis(&path, &src);
        let seen = surface.analysis(&path, SRC);
        let shown = a.hover(off(src, around, name)).expect("a binder").declared;
        let shown = a.hover(off(src, term, "(")).expect("a type").shown().0;
        let shown = |at: Span| a.hover(at.start).map(|it| it.declared);
        let shown = |cache: Option<crate::session::Cache>| -> Vec<String> {
        let shown = |it: &crate::elab::error::PartOfTheGoal| {
        let shown = || c.info.iter().filter(|i| i.span.start > d.span.start);
        let site = placed_in(&MARKED, &dir, "F/Inner", &format!("pub {name}"), name);
        let some = antt_terms::with_large_stack(move |stack| {
        let span_of = |name| {
        let src = "from host.Nat use ℕ, zero\n\npub z : ℕ\nz = zero\n";
        let src = format!(
        let src = format!(
        let src = format!("{data}f : List ℕ → ℕ\n{body}\n");
        let src = format!("{data}f : {signature}\n{body}\n");
        let src = format!("{data}f : {signature}\n{body}\n");
        let src = format!("{data}{broken}{later}");
        let src = format!("{PRE}{text}");
        let src = format!("{src}\n{bind}\ng : ℕ\ng = {body}");
        let src = nest(n);
        let src = src.clone();
        let src = src.clone();
        let src = std::fs::read_to_string(&path).expect("fixture");
        let steps = d.steps.elaboration;
        let surface =
        let surface = crate::ide::Surface::on_stack(stack)
        let surface = crate::ide::Surface::on_stack(stack).keeping_the_session();
        let surface = crate::ide::Surface::on_stack(stack).keeping_the_session();
        let surface = crate::ide::Surface::on_stack(stack).with_resolver(Box::new(move |_, _| {
        let surface = crate::ide::Surface::on_stack(stack);
        let surface = crate::ide::Surface::under(crate::session::CheckOptions {
        let surface = surface.past_holes();
        let surface = || {
        let surface = || {
        let text = (&*path, "pub mod X\n");
        let text = DefSite::OtherFile {
        let text = format!("{MODS_OF_MARKED_F}unfoldable pub from m.F.{child} use *\n");
        let text = format!("{MODS_OF_MARKED_F}{lines}");
        let text = format!("{MODS_OF_MARKED_F}{marks}from m.F.Inner use *\n");
        let text = std::fs::read_to_string(f).expect("readable");
        let text = String::from_utf8_lossy(bytes);
        let texts = Vec::from_iter(edits.iter().flatten().map(|it| &*it.text));
        let to = off(&src, "abbrev keep", "abbrev");
        let told = |m: &crate::session::ModuleReport| (m.decls.len(), m.stopped.is_some());
        let told: Vec<_> = all.iter().filter(|d| d.kind != "UnusedUse").collect();
        let ty = hover.instantiated.as_ref().expect("a type at the use");
        let u = name("u", Definition, &[at("Src", "u : Type 1", "u")], unfoldable);
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let uses: String = (some.map(|m| format!("\ny{m} : Two\ny{m} = M{m:02}.x9\n"))).collect();
        let wanted = crate::session::WantedArgument {
        let whole = crate::report::WholeTypes {
        let whole = |name: &str| (name.to_string(), crate::session::Placed::Nowhere);
        let why = plain.refused().expect("no module");
        let x = (c.info.iter().find(|i| i.span.start == x)).expect("the binder's type");
        let x = off(&src, "keep x = zero", "x");
        let y = span(src, "= far y", "y");
        libraries: vec![crate::project::Library {
        limit: None,
        limits: antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
        lists_tactics: |_| false,
        match at {
        matches!(&refused[..], [d] if d.message.contains("`u` cannot be unfolded from here")),
        matches!(a.definition(two).as_slice(), [DefSite::OtherFile { path, .. }] if path.ends_with("Data/Nat.antt"))
        mounts: Vec::new(),
        name("Col", DataType, &[at("F/B", "data Col", "Col")]),
        name("e", Constructor, &[at("F/C", "  e : E", "e")]),
        name("g", Constructor, &[at("F/B/G", "  g : G", "g")]),
        name("G", DataType, &[at("F/B/G", "data G", "G")]),
        name("G", DataType, &[at("F/B/G", "data G", "G")]),
        name("G", Module, &[at("F/B/G", "", "")]),
        name("next", Constructor, &[suc]),
        name("one", Definition, &[one]),
        name("one", Definition, std::slice::from_ref(&one)),
        name("red", Constructor, &[at("F/B", "  red", "red")]),
        name("suc", Constructor, std::slice::from_ref(&suc)),
        name("zero", Constructor, &zeros),
        name("«in»", Definition, &[at("F/B", "pub «in»", "«in»")]),
        name("ℕ", DataType, &[at("F/B", "data ℕ", "ℕ")]),
        name("◌+◌", Definition, &[at("F/B", "pub ◌+◌", "◌+◌")]),
        name: &str,
        named(&h.declared, &h.declared_names),
        named(&h.declared, &h.declared_names),
        named(&q.declared, &q.declared_names),
        named(&r.declared, &r.declared_names),
        names.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        names.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        native_extensions: Vec::new(),
        natives: Default::default(),
        no_advice: false,
        nodes += a.info_count();
        nodes > 10_000,
        nodes: 1 << 32,
        normal_form_of: None,
        Ok(crate::plugin::PluginModule {
        Ok(Some(
        other => panic!("{ctx}: {other:?}"),
        other => panic!("{other:?}"),
        other => panic!("{other:?}"),
        out
        out
        p : Opt → Opt\np m = do\n  some (s (← m))\nq : Opt → Opt\nq k = do\n  x ← k\n  some (← some x)\n";
        panic!("one name, in the prelude: {h:?}")
        panic!("one refusal: {diagnostics:?}")
        panic!("one refusal: {diagnostics:?}")
        panic!("the one refusal: {found:?}");
        panic!("the one rewritten module, no other: {changed:?}");
        panic!("{diagnostics:?}")
        parts_of_the_goal: Vec::new(),
        passes: Vec::new(),
        path: dir.join(file).display().to_string(),
        path: dir.join(format!("src/{file}.antt")).display().to_string(),
        places.map(|it| near.answers_at(at(it)))
        places: None,
        progress: None,
        proofs: all,
        readings
        record_info,
        refused,
        rest.instantiated.as_deref(),
        return;
        room: 40_000,
        root.display()
        s
        s.push_str("  zero\n");
        said.starts_with("nothing in this file was checked: cannot open a session's term arena (4294967296 term nodes, "),
        said.starts_with("this file's analysis stopped, so nothing else is shown for it: the session's term arena is full")
        says(
        says(
        says(
        says(
        says(
        says("holds : Is flag", "Is false")
        says("holds : Is flag", "Is true")
        says("keeps : Sealed true", "Sealed true")
        says("owes : Claim true", "Pair (Is true)")
        says(&format!("Box : Type 0 -- under {block}"), None)
        says(&format!("held : A -- under {block}"), None)
        says(&format!("keep : A → A -- under {block}"), None)
        seen(four),
        seen(four),
        seen_from_beside(&dir, &format!("{MODS_OF_MARKED_F}{lines}"), line)
        session_wanted: true,
        shallow.expect("not refused").as_deref(),
        shown("= f n", "f"),
        shown("fst = p }", "fst"),
        shown("fst = record {", "fst"),
        shown("held : A", "held"),
        shown("holds = is true", "holds"),
        shown("holds = true }", "holds"),
        shown("inner : B", "inner"),
        shown("keep : A", "keep"),
        shown("keeps = p", "keeps"),
        shown("later n (is n) false", "later").1,
        shown("line 0 true", "line").1,
        shown("nil : Vec", "nil"),
        shown("none : Opt", "none"),
        shown("owes = p", "owes"),
        shown("record Box", "Box"),
        shown("same (is true) (is false)", "same"),
        shown("same (is true)\n", "same").1,
        shown("same {b = true}", "same").1,
        shown.message
        shown.message.contains("(introduced at 15:11)"),
        shown.related,
        shows_goals: |_, _| true,
        Some("A : Type ℓ")
        Some("abbrev two : ℕ\ntwo = suc (suc zero)\n")
        Some("double : (k : ℕ) → ℕ")
        Some("ruleset Two = (One, same-is)")
        Some("Same (C.comp f f) f")
        Some("surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]")
        Some("twice : Bin → Bin")
        Some("y : 𝕀")
        Some("zero : ℕ\nzero : Bin")
        Some("ℕ → (A' : Type 0) → A' → A'")
        Some("ℕ → ℕ → ℕ")
        Some("ℕ")
        Some("◌+◌ : ℕ → ℕ → ℕ")
        Some((about, hover.declared))
        Some(crate::session::Child::among(all, name))
        Some(off(
        Some(span(SRC, "double :", "double"))
        Some(TokenKind::Comment)
        Some(TokenKind::Comment)
        Some(TokenKind::Constructor)
        Some(TokenKind::Constructor)
        Some(TokenKind::Definition)
        Some(TokenKind::Definition)
        Some(TokenKind::Definition)
        Some(TokenKind::Dimension)
        Some(TokenKind::Field)
        Some(TokenKind::Keyword)
        Some(TokenKind::Keyword)
        Some(TokenKind::Module)
        Some(TokenKind::Projection)
        Some(TokenKind::Variable)
        span: span(text, ctx, sub),
        span: Span::new(0, 0),
        src += &format!("\ny{d} : Two\ny{d} = ff\n\nabbrev x{d} : Two\nx{d} = {open}y{d}{shut}\n");
        src += &format!("{}mod _ (X{k} : Type 0) where\n", "  ".repeat(k));
        src,
        src.push_str(&format!(
        start: s,
        stated: Option<&std::path::Path>,
        std::fs::create_dir_all(&dir).expect("a folder");
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder is made");
        std::fs::create_dir_all(to).unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        std::fs::write(&nat, format!("{text}-- one more line\n")).expect("a file is written");
        std::fs::write(&path, &text).expect("a file");
        std::fs::write(&project, text).unwrap();
        std::fs::write(&project_file, "{\"name\": \"other\"}").expect("a file is written");
        std::fs::write(dir.join(rel), text).unwrap();
        std::fs::write(path, text).expect("written");
        std::os::unix::fs::symlink("../Aside.antt", dir.join("src/C/Link.antt")).unwrap();
        super::tree::write(&p, main).unwrap();
        super::tree::write(p, text).unwrap();
        super::tree::write(p, text).unwrap();
        super::tree::write(p, text).unwrap();
        surface().analyze(&path, "use p.Far\n");
        surface().analyze(&path, "use p.S\n");
        surface().format("x.antt", SRC),
        surface().handles("x.antt", "-- expect: accept\ndef x : U0 := U0"),
        surface.types_within(Some(p));
        threads: 0,
        threads: 0,
        threads: 0,
        threads: 0,
        threads: 0,
        too_large.clone().count() > 0 && too_large.clone().all(|i| i.cut.is_none()),
        ts.windows(2).all(|w| w[0].span.end <= w[1].span.start),
        types_within: None,
        unread: Vec::new(),
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![DefSite::ThisFile(span(src, "  q    :", "q"))]
        vec![DefSite::ThisFile(span(SRC, "double k =", "k"))]
        vec![DefSite::ThisFile(span(src, "ruleset Two", "Two"))]
        vec![DefSite::ThisFile(Span::new(at, at + field.len()))]
        vec![DefSite::ThisFile(Span::new(at, at + field.len()))]
        vec![ReadFile::Module {
        vec![ReadFile::Project {
        Vec::from_iter(
        Vec::from_iter(a.changed_files().into_iter().map(name)).join(" ")
        Vec::from_iter(a.goals().map(last))
        Vec::from_iter(all.expect("a record value").into_iter().map(|it| it.name))
        Vec::new(),
        Vec::new(),
        Vec::new(),
        was.strip_suffix('\n').expect("it ends in a new line")
        while let Some(d) = dirs.pop() {
        while let Some(d) = dirs.pop() {
        while let Some(d) = stack.pop() {
        whole_types: None,
        write(&format!("src/H{k}.antt"), &holed);
        write(&format!("src/M{m:02}.antt"), &text);
        written.keys()
        written.keys().any(|k| k.ends_with("M39.oantt")),
        |declared: &str, here: Option<&str>| (declared.to_string(), here.map(str::to_string));
        |name: &str, kind: TokenKind, sites: &[DefSite], unfoldable: bool| antt_ide::Brought {
        |name: &str, kind: TokenKind, sites: &[DefSite], unfoldable: bool| antt_ide::Brought {
        |what: &str| (lexed.iter()).any(|(at, _)| &SRC[at.start as usize..at.end as usize] == what);
        |x: &str| format!("pub {x} : (u : Unit {{0}}) → Path (Unit {{0}}) u u\n{x} u = λ i. u\n");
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
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }));
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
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
        }]
        }]
        }],
        ◌>>=◌ : Opt → (N → Opt) → Opt\n◌>>=◌ none f = none\n◌>>=◌ (some a) f = f a\n\
      m + two
     abbrev hidden : ℕ\nhidden = one\n";
     infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nm + n = m\n\nabbrev pub one : ℕ\none = suc zero\n\nabbrev pub «in» : ℕ\n«in» = one\n\n\
    (
    (
    ("F", MODS_OF_F),
    ("F", MODS_OF_MARKED_F),
    ("F/B", GLOBBED_B),
    ("F/B/G", "pub data G : Type 0 where\n  g : G\n"),
    ("F/D", "pub one : Type 1\none = Type 0\n"),
    ("F/E", "hidden : Type 1\nhidden = Type 0\n"),
    ("F/Sh", "pub from m.Src use u\n"),
    ("F/Un", "pub use m.Src\nunfoldable pub from m.Src use u\n"),
    ("Lib", "pub mod F\npub mod Other\n"),
    ("Lib", "pub mod F\npub mod Src\npub mod Probe\n"),
    ("Other", "pub o : Type 1\no = Type 0\n"),
    ("Probe", "-- (each test gives its text)\n"),
    ("Src", "unfoldable pub u : Type 1\nu = Type 0\n"),
    (a.diagnostics().into_iter())
    (analyzed_at(dir, "F", &text, cache), text)
    (c + ctx
    (names.iter())
    (taken(""), taken("unfoldable "))
    ) -> Option<(std::path::PathBuf, crate::span::Span)> {
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
    ) -> Result<String, crate::plugin::Refusal> {
    ));
    ),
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
    );
    );
    );
    );
    );
    );
    );
    );
    // (5,000 falls inside no letter of more than one byte here)
    // (`_` cannot stand for a pretype)
    // (`big` must be the file's most expensive task, so that a limit just above its own
    // (`E` of `l.F.C` is spelled like a child of `l.F`)
    // (`l.F.C` passes `one` of `l.F.B` on)
    // (`l.F.C`'s line is a plain `pub use`)
    // (`stops` has a hole, so that it never reaches the kernel, and is the file's most expensive task; `ℕ` has a third
    // (`x`'s type is `P` at successors on a variable, which take more than the display's cap to print; on `zero`
    // (`ℕ` has a third constructor, without which the long term would be shown in digits)
    // (a `"` that nothing closes on its line is a character like any other)
    // (a block that is opened again shows its first line)
    // (a deep term: on the kernel's large stack, as the language server runs)
    // (a definition that does not unfold there stays)
    // (a hole beside it, so that the declaration is elaborated in full but never reaches the kernel,
    // (a hole beside them, so that the declaration never reaches the kernel, whose check would be a task of its own; and
    // (a leaf takes the mark only where the row has the right)
    // (a leaf that gives the thing another name covers that name alone)
    // (a leaf with the mark is refused where the glob passes on less, so only a glob's line can say more than it does)
    // (a message that quotes a term has each block whole, and in brackets if it ends the text)
    // (a module; a definition that whoever names it may unfold, one that only the family may, and one that unfolds everywhere; what has no body)
    // (a name has no color of its own, nor has punctuation)
    // (a parenthesis inside a comment pairs with nothing: `{- :) -}` before the double does not
    // (a record with no parameters of its own adds nothing)
    // (a stretch that is no term, chosen with its parentheses: they lie outside every node)
    // (a use shows the same)
    // (a variable that the type itself binds leads nowhere)
    // (behind `package.` too: the diagnostic stands at the path that follows the word)
    // (beside each text, the steps that its recording run must stay under; at the tree's price the nine hundred names alone would take 59,000,000)
    // (both `?N` are implicit arguments of this `apply`: each place is the application they
    // (control: the keyword before the first comment answers for the term)
    // (deep terms: on the kernel's large stack, as the language server runs)
    // (each `xK`'s type takes about 9,000 bytes, and so does each `keepK`'s: the room here is for some of the ten;
    // (each entry serves one of the cases, and the notes on idle entries say so once, also inside another call)
    // (each passes `u` on, the first without the right to unfold it)
    // (it passes on a module and an item under one spelling, an item of `B`'s under its own name and one under another, and has a name that is spelled like a child of `l.F`)
    // (long, so that a pass for each note would be slow)
    // (nor of a name that the item's module has by renaming)
    // (of two records' fields of one name, the one of the record that is projected from)
    // (of two records' fields of one name, the one of the record that the term is checked against)
    // (on a `use` line a path's first segment may be its module, and what follows that is no projection)
    // (so behind a path)
    // (so does a name that is chosen with its parentheses)
    // (SRC defines `◌+◌` by clauses and uses a `where` block, which this version's elaborator
    // (the `_` of `mod _` binds nothing)
    // (the axiom of [`MARKED`], which a glob passes on)
    // (the best of three)
    // (the blocks' heads first, then the type's own)
    // (the comparison is a debug assertion: nothing is checked without)
    // (the constant of a form has no body to stand for it)
    // (the dot belongs to the projection, also where no declaration stands behind the field)
    // (the file in the editor, which uses the last definition of each of these modules)
    // (the marker that a display puts after a cut text is the printer's own)
    // (the mutual block itself is supported; every group is
    // (the printer writes a space where it stops)
    // (the quote of a byte literal opens none)
    // (the second is printed again once its blank is solved)
    // (the smallest: not the application around that one)
    // (the variable before the dot is colored as a variable)
    // (under the binder that the parts name)
    // (whether `x` is offered at `‸`)
    // (with room, no type is left showing a metavariable: the filling in has run)
    // (written in another order than declared)
    // `(j. A j)` is coe's LINE (a type at each j), not the coe (an `A 1`)
    // `double` in `six = s (s (double N.two))` is defined in Data/Nat/Double.antt
    // `m.Src` marks `u`. `m.F.Sh` passes it on by a plain `pub use`, and `m.F.Un` by a marked one
    // `P`, each `suc`, and `n`
    // `ℕ` has a third constructor, without which these terms would be shown in digits)
    // A `_` that binds is a binder, with the type of what it binds: under a λ, also at a path type, with a written type or in a tuple's
    // a `let`'s name
    // a `use` of a module that the file's library has not is an error at the module's name
    // a call that was never computed, and one that begins with it
    // a child that the text imports too: each of its two names is one token, and both lead to the one place. A name that is written in an escape
    // a clause's pattern variables, under a constructor and bare
    // a closing parenthesis flush against a name is still the parenthesized term, not the name
    // A comment starts no term: it shows nothing, though a term stands around it.
    // a constructor in a pattern goes to the constructor; a declaration site answers with itself
    // a dimension position is a node of its own, and so is a cofibration (`=` is in no name)
    // a dimension, a level
    // a field of its record, and a path
    // a filled hole whose contents do not fit: its goal lists the same places
    // a function type, but not the rest of one
    // a hole: its goal, as the report has it
    // a layout error is reported as such; keywords survive it (the raw tokens are kept)
    // a level that only the expected type settles
    // a lexical error (a bidirectional control character): nothing but the diagnostic
    // a library of its own for a signature that ends in a parenthesis
    // a line that is refused though a file lies where the child's would, here the root's own: the session's question decides, not what can be read
    // a long type at each application, so that showing them is the file's most expensive task)
    // a match that waits
    // a module's row
    // a name alone answers as it does at a position
    // a name of `Prim.Axiom` likewise
    // a name of the built-in axiom module shows its signature as written there
    // a name that an `open` brings is projected by its place in the `open`'s list, which leads to the field once
    // a parenthesis hovers as the term it encloses, also where the enclosing term's type differs:
    // a parse error: what stands around the line is analyzed, and the line's own identifiers are left alone
    // a path's dimension, bound by a λ and by a clause
    // a pattern variable's use goes to the pattern; a where function's use to its signature
    // a pattern variable: its elaborated type (the clause compiler reaches the body)
    // a prelude name's site is in the compiled-in text, at the declaring name: the name there, and
    // a record keeps its name: nothing is computed for this
    // a scope error mid-file: its group is a diagnostic, everything before AND after it is
    // a section's type is not its operator's: the operator keeps its own
    // a session with room analyzes the file without complaint
    // a signature over two lines with a comment in it hovers as one line without the comment
    // a stretch of a comment is no term
    // a stretch that is no term: the smallest term that holds it
    // a tactic resolves likewise: its name at the head of a call and the word of the call's shape have a keyword's color
    // a term that begins in parentheses is named with them
    // a term that lacks a field
    // a text that is no module of a library is colored by its words alone: nobody was asked for its children
    // a value that is refused leaves its label the answer
    // a variable has no signature: its own type, and beneath it its type at this use
    // a variable of the context in the new text leads to its binder
    // a variable that the new text binds keeps clear of the whole context, as in a first printing
    // A variable with no written type shows its own type wherever it stands, and beneath it what its place expects, if that reads otherwise.
    // a writer of lines and columns is told of the children's files, and the analysis rests on none of them
    // a written `_` whose decided value the message shows: the `_` and the text that decided it
    // a λ's binder shows its own type, never the type of the term around it
    // a λ's variables, an implicit one among them; the name before a `do` block's `←` is a λ's variable
    // admitted now — the test keeps guarding the scoping of their names)
    // an `elim` case's fields and hypothesis: of the function's argument, of a variable, of another term
    // an analysis made with no project file notices one that appears
    // an earlier path constructor inside a later face: the constructor's signature
    // an error at the very end of the file still has a visible range: the last non-blank
    // an explicit argument stands for its binder, and an implicit one after it is filled in too
    // an implicit argument that only a later argument settles
    // an operator part answers its operator: the declared signature AND its type at this use,
    // an operator part shows the operator's signature — from either part
    // an unambiguous one is unaffected
    // and a leaf beside the two
    // and that run takes the steps of a plain check, which records nothing
    // and the file after the unsupported groups is analyzed as usual
    // annotated binders: a Π binder and its use, an implicit, a line's dimension
    // another text of the same length, and the file's modification time put back: named at the next look, which reads the file
    // anywhere else: the smallest elaborated node around the position (the info tree, §7.3):
    // are `f`'s match on a sort of it and the `mod _` block (`Box` takes `A`
    // as its parameter); no spurious scope error, and nothing about `three`
    // at a use of a declared name: the signature as written, and the type at this use
    // binders where bound, variables where used; dimensions and levels told apart
    // both declarations (constructors of different data types may share a name:
    // by that, under another name too; hover says how a call is written; a variable of the word's spelling is a variable
    // character, with or without a final line break
    // check_file: no scope diagnostic on `tr`/`refl`, hover shows the prelude's written
    // coloring is unaffected by the rejection
    // constructor, without which the long terms would be shown in digits)
    // constructors that share a name
    // constructors, sorts, where-bound functions, holes
    // covered, and not joined: a declaration, a leaf that names another thing, a module that a leaf brings under another name
    // declarations color as what they declare; uses as what they resolve to
    // docs/kernel/signatures.md "Names"): no diagnostic
    // each diagnostic: the text it stands at, its kind and severity, the message from its first `
    // each goal's name and type, and the kinds of the errors
    // each name has the kind and the sites of a leaf that names it
    // each text, what is written below before it, and how many sessions have been opened after it
    // elaboration lets everything else through: a long numeral)
    // every file under a cache directory, by its path below it
    // every file under the cache directory, by its path below it
    // every piece of a mixfix application is an operator part — `[[ k + k ]]` — and so are the
    // every token of the header, in the text's order
    // first five imports at a time: they are elaborated and their cache files written
    // from one text that cannot be read to another: neither answer says where the file is
    // in a face and after it
    // in a face, what it comes to there
    // in source order and disjoint, as the server requires
    // is the token with its marks, and the child's file has the name without them
    // its line as far as the colon of a signature (a clause's line has none)
    // no term holds a stretch over two declarations
    // not a constructor
    // not one that a later binder hides, nor one that is out of scope
    // not one that differs in a leaf; and one with a blank, once that is solved
    // not what an `elim` matches, in its cases
    // not what names a binder of the type
    // nothing was retired or rewritten: the cache holds the same files with the same bytes, and
    // of those show a metavariable
    // one step short: no type, and both projections
    // one thing by two globs
    // one with a `let` or an annotation inside
    // other entries there are
    // parts of an operator-form left-hand side — `suc m + n`, `[[ n ]]`
    // pattern; in a Π and a Σ; in a clause's patterns; among a declaration's parameters.
    // punctuation and keywords have no definition; nor has a hole, whose row is itself
    // reports as not yet supported — those are declaration diagnostics, not syntax ones)
    // shift what the real parentheses after it answer)
    // shows the type, and likewise go to definition — both parts of `[[ k + k ]]`, and the `+` between
    // signature and the instantiated type, and `definition` gives its place in the prelude's text
    // still resolved and colored
    // the alias-qualified `N.two` leads to Data/Nat.antt; the module name in the import is a module
    // the ambient-dimension face is one diagnostic, located at its formula
    // the built-in prelude (session::PRIM_SRC) is in scope for the editor exactly as for
    // the caret just past a name still counts as on it: right after the second `k`
    // the child of a module that is no root lies in the folder that is named after its parent
    // the closing part of a mixfix application shows the operator's type too
    // the constructor at two dimensions in a term
    // the declaration's status and steps, whether the note is there, the texts of the projections recorded inside it, and how many
    // the declaration's status, whether the note is there, how many types are shown inside it, and how many
    // the earlier field's value stands in the later one's type
    // the first analysis over the cache fills it, and the second loads every module from it
    // the head of an application at both dimensions: its declared type
    // the hover's range is the occurrence, not the declaration
    // the kernel's own `Fiber` resolves, and is declared in no text
    // the lexer's kinds
    // the line that is refused: what there is at its name is the refusal
    // the one site, or none; several would be an overloaded constructor (tested below)
    // the parenthesized `(m + n)` is an ℕ, the λ of `refl` is checked against the path type
    // the pattern resolves to the constructor's declaration, not to itself
    // the qualified spelling resolves to the same prelude declaration
    // the reading of a header ends at a refusal that stops the file: a glob behind a refused one is not read, and no glob is where another line is refused
    // the same from every part (docs/tooling.md)
    // the same text again: read, hashed and found to be what the analysis read
    // the scope checker and the elaborator resolve the shared name by type and the kernel admits
    // the square type's dimension binder and its use in a face
    // the term that the answer is about, and its type
    // the type is computed to its head, and what stands inside it stays as it is
    // then all the imports at once, which that arena has no room for
    // they would be shown in digits)
    // transp's `A` here is the clause's pattern variable, unannotated: its elaborated type
    // two lines that do not parse, each with its error
    // were inserted for, `apply p`, with words that read alone)
    // What is declared under a head that binds variables says so: the text explains each variable that it mentions.
    // what is not applied yet stays
    // what the editor reports for it: nothing — the mutual block is admitted (one signature), so
    // what the glob `glob` of `m.F` brings and what it joins, where `lines` stand behind that module's `mod` lines
    // Where [[◌]] is defined and [[ t ]] written, hovering either [[ or ]]
    // where a dimension stands among the arguments, the name's own type
    // where it heads an application its type is its own, at the dot and just past the name
    // where the blank is solved only later
    // whether `stops` shows types, and whether the type at `keep`'s `x` is cut
    // white space, parentheses and a comment around the term may be chosen with it
    // whose own check of it would be the costlier task)
    // with room for steps, `stops`'s own long types take the room first
    /// As the trait has it, and noted.
    /// what [`crate::plugin::Plugin::place`] was asked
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
    ] {
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    a.diagnostics()
    a.tokens().into_iter().find(|t| t.span == s).map(|t| t.kind)
    abbrev inside : ℕ
    antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&path, &given, stack, cache))
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(|_| a_stopped_run_gives_its_room_back());
    antt_terms::with_large_stack(|_| recording_never_changes_a_verdict());
    ask: fn(&crate::ide::Surface, (&str, &str), &crate::ide::SurfaceAnalysis, u32) -> R,
    asked: crate::tests::cells::RefCell<Vec<(String, crate::session::Placed)>>,
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!dir.join("cache/p.Main.oantt").exists());
    assert!(!editor.is_empty());
    assert!(!full.is_empty(), "{:?}", a.diagnostics().first());
    assert!(!has(&brought, "d"));
    assert!(!in_the_hole.iter().any(|it| it == "k" || it == "below"));
    assert!(!origins.is_empty());
    assert!(!surface().handles("x.core.antt", SRC));
    assert!(!surface().handles("x.txt", SRC));
    assert!(0 < whole && whole < 5, "{cut:?}");
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    assert!(a.diagnostics().iter().any(said), "{:?}", a.diagnostics());
    assert!(a.hover(off(src, "box : A → Box", "Box")).is_some());
    assert!(a.hover(off(src, "three = suc", "three")).is_some());
    assert!(a.refused().is_none(), "the session opened");
    assert!(a.tokens().is_empty() && a.hover(0).is_none());
    assert!(a.type_of(at).is_some_and(|h| h.declared == "two : ℕ → ℕ"));
    assert!(b.definition(at).is_empty());
    assert!(b.tokens().iter().any(|t| t.span.start == at));
    assert!(c.definition(at).is_empty());
    assert!(c.iter().any(|ty| ty == "P x40"));
    assert!(check.keys().any(|k| is_pack(k)), "{:?}", check.keys());
    assert!(data.declared.ends_with(")"));
    assert!(declared.ends_with("; …"), "{declared}");
    assert!(declared.len() < 4200, "{}", declared.len());
    assert!(diags.is_empty(), "{diags:?}");
    assert!(diags.is_empty(), "{diags:?}");
    assert!(editor.keys().all(|k| !is_pack(k)), "{:?}", editor.keys());
    assert!(errors.is_empty(), "{errors:?}");
    assert!(errors.is_empty(), "{errors:?}");
    assert!(files(&dir.join("cache")) == written, "the cache changed");
    assert!(first.contains("x : Vc (f 1)"), "{}", h.declared);
    assert!(goal.message.contains("does not fit"), "{}", goal.message);
    assert!(h.declared.contains("unfolding g\n⊢ N"), "{}", h.declared);
    assert!(has(&brought, "kept"));
    assert!(idle.len() == 4 && idle.iter().all(once), "{idle:?}");
    assert!(inside().any(|i| i.ty == "ℕ"), "a's type is shown");
    assert!(long.instantiated_cut.is_none() && reads_back, "{text}");
    assert!(long.instantiated_cut.is_none() && reads_back, "{text}");
    assert!(matches!(own[..], [DefSite::BuiltIn { .. }]), "{own:?}");
    assert!(only.message.contains("has no project file"), "{only:?}");
    assert!(others > 40, "{others} types");
    assert!(path.ends_with("Data/Nat/Double.antt"), "{changed:?}");
    assert!(readings[0].starts_with("Q (q i") && readings[1].starts_with("Q zero (suc"));
    assert!(reads_back, "{:?}", long.instantiated);
    assert!(refusal.message.contains("add `mod Extra`"), "{refusal:?}");
    assert!(refused.message.contains("it has no file"), "{refused:?}");
    assert!(second.contains("⊢ Fo x"), "{}", h.declared);
    assert!(shown > 40, "{shown} types");
    assert!(shown.declared.len() < limited.declared.len() && limited.declared.len() <= 5_000);
    assert!(shown.declared.len() <= crate::report::SHOWN_CAP);
    assert!(steps < 5_000_000, "{steps} steps");
    assert!(surface().handles("x.antt", SRC));
    assert!(text.ends_with("in P (mix t28 (suc t28) t28) → ℕ"), "{text}");
    assert!(text.starts_with("((j : ℕ) → let t1 : _ = mix "), "{text}");
    assert!(text.starts_with(first), "{text}");
    assert!(told.is_empty(), "{told:?}");
    assert!(told.starts_with("`cc` went by 1 step(s): p"), "{told}");
    assert!(whole.declared.len() > 5_000 && whole.declared_cut.is_none());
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
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((&whole.1, &whole.2), (&cold.1, &cold.2));
    assert_eq!((&whole.1, &whole.2), (&warm.1, &warm.2));
    assert_eq!((*written, h.declared.as_str()), ("Unit", "Unit {0}"));
    assert_eq!((at("use"), at("*").as_deref()), (None, Some(&of_b[..])));
    assert_eq!((d.len(), d[0].kind.as_str()), (1, "Layout"), "{d:?}");
    assert_eq!((d.len(), d[0].kind.as_str()), (1, "Parse"), "{d:?}");
    assert_eq!((of_f.len(), &of_f[0]), (2, &waits));
    assert_eq!((refused.span, refused.kind.as_str()), (gone, "Scope"));
    assert_eq!((status, said, &projections), (has_holes, false, &both));
    assert_eq!((syntax_diagnostics(&a).len(), a.goals().count()), (2, 3));
    assert_eq!((whole.0, warm.0), (true, false));
    assert_eq!([named(&mut root), named(&mut user)], ["", ""]);
    assert_eq!([names(of_c), names(of_d)], [["a", "b"]; 2]);
    assert_eq!(a.brings(off(&text, "l.F.E use *", "l")), Some(Vec::new()));
    assert_eq!(a.caught(), []);
    assert_eq!(a.caught(), []);
    assert_eq!(a.changed_files(), named(None), "unreadable in another way");
    assert_eq!(a.changed_files(), named(Some(&project)), "it has come");
    assert_eq!(a.changed_files(), named(Some(&project)), "it has gone");
    assert_eq!(a.changed_files(), Vec::new(), "it says the same again");
    assert_eq!(a.changed_files(), Vec::new(), "nothing has changed yet");
    assert_eq!(a.changed_files(), Vec::new(), "nothing has changed yet");
    assert_eq!(a.changed_files(), Vec::new(), "nothing has changed yet");
    assert_eq!(a.changed_files(), Vec::new(), "the same to an analysis");
    assert_eq!(a.changed_files(), Vec::new(), "there is still none");
    assert_eq!(a.changed_files().len(), 1, "a removed file is named");
    assert_eq!(a.definition(dot), []);
    assert_eq!(a.diagnostics(), []);
    assert_eq!(a.diagnostics(), []);
    assert_eq!(a.diagnostics(), vec![]);
    assert_eq!(a.diagnostics(), Vec::new());
    assert_eq!(a.diagnostics().len(), 1);
    assert_eq!(a.diagnostics().len(), 1, "{:?}", a.diagnostics());
    assert_eq!(a.hover(dot).expect("a hover").declared, "ℕ");
    assert_eq!(a.joins(off(&text, "l.F.E use *", "l")), Some(Vec::new()));
    assert_eq!(a.tokens(), vec![]);
    assert_eq!(a.type_of(at), a.hover(at.start));
    assert_eq!(account.instantiated.as_deref(), Some(each));
    assert_eq!(all, [false; 5]);
    assert_eq!(alone, d.steps.elaboration);
    assert_eq!(analyze(&form).caught(), []);
    assert_eq!(answers, [true, true, true, true, false, false]);
    assert_eq!(at("t = refl", "refl").as_deref(), Some("Path N s s"));
    assert_eq!(at("u = same", "same").as_deref(), Some("N → N"));
    assert_eq!(at("v = (refl", "refl").as_deref(), Some("Path N s s"));
    assert_eq!(at_this_use, "P x40");
    assert_eq!(at_this_use, "Vec ℕ 1 → Vec ℕ two → Vec ℕ 1");
    assert_eq!(at_this_use, "ℕ → (B : Type 0) → B → Vec B two");
    assert_eq!(below.diagnostics(), []);
    assert_eq!(built_in(a.definition(at)), ("Prim.antt", "refl", "  refl"));
    assert_eq!(c.iter().filter(|ty| ty.len() > 40).count(), 0);
    assert_eq!(chosen("(ℕ → ℕ) two", "ℕ → ℕ"), is("ℕ → ℕ", "Type 0"));
    assert_eq!(chosen("(← some x)", "(← some x)"), "N");
    assert_eq!(chosen("(← some x)", "some x"), "Opt");
    assert_eq!(chosen("s (← m)", "(← m)"), "N");
    assert_eq!(chosen("suc n)\n\nit : ℕ", "n)\n\nit"), None);
    assert_eq!(chosen(line, "id (ℕ → ℕ)"), is(whole, "ℕ"));
    assert_eq!(chosen(line, "twice"), None);
    assert_eq!(chosen(line, "two) {- twice -} (two"), is(whole, "ℕ"));
    assert_eq!(chosen(line, "{- twice -}"), None);
    assert_eq!(crate::session::one_line(open, &[], &[], whole), "g : \"a b");
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(d[0].kind, "Scope");
    assert_eq!(d[0].span, span(&src, "= nope", "nope"));
    assert_eq!(d[1].message, "⊢ ℕ");
    assert_eq!(data.declared_names.len(), deep + 2);
    assert_eq!(declared("λ y.", "y").as_deref(), Some("ℕ"));
    assert_eq!(def("(A : Type ℓ)", "ℓ"), Some(span(SRC, "Path {ℓ} :", "ℓ")));
    assert_eq!(def("= ?todo", "?todo"), None);
    assert_eq!(def("[[ k + k ]]", "+"), Some(span(SRC, "◌+◌ :", "◌+◌"))); // not the fixity line
    assert_eq!(def("[[ k + k ]]", "[["), Some(brackets));
    assert_eq!(def("[[ k + k ]]", "]]"), Some(brackets));
    assert_eq!(def("[[ k + k ]]", "k"), Some(span(SRC, "double k =", "k")));
    assert_eq!(def("A j)", "j"), Some(span(SRC, "(j.", "j")));
    assert_eq!(def("data ℕ", "data"), None);
    assert_eq!(def("go x y", "go"), Some(span(SRC, "go : ℕ", "go")));
    assert_eq!(def("go x y", "y"), Some(span(SRC, "last x y", "y")));
    assert_eq!(def("i = 0 ↦ a", "↦"), None);
    assert_eq!(def("suc m + n", "suc"), Some(span(SRC, "suc  : ℕ", "suc")));
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(ds.len(), 1, "{ds:?}");
    assert_eq!(errors(&a).len() + a.caught().len(), 0, "{src}");
    assert_eq!(errors, ["DependsOnUnadmitted"]);
    assert_eq!(errs.len(), 1, "{d:?}");
    assert_eq!(errs[0].kind, "ExtBoundaryScope");
    assert_eq!(errs[0].span.start, off(src, "[ k = 0 ↦ u ]", "k = 0"));
    assert_eq!(f("let x = s a in let q : P (s a) = mk in a"), ["P (s a)"]);
    assert_eq!(f("let y = c.fst in let q : P c.fst = mk in a"), ["P y"]);
    assert_eq!(formatted, Ok(None));
    assert_eq!(goals, ["a : Type 0", "b : far g.x g.y g.z"]);
    assert_eq!(goals, ["a : Type 0", "b : far ‹g..›"]);
    assert_eq!(goals, ["a : Type 0"]);
    assert_eq!(h.context, None);
    assert_eq!(h.declared, "[[◌]] : ℕ → ℕ");
    assert_eq!(h.declared, "id {ℓ} : (A : Type ℓ) → A → A");
    assert_eq!(h.declared, "P x40");
    assert_eq!(h.declared, "q : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]");
    assert_eq!(h.declared, "SurfT");
    assert_eq!(h.declared, "T");
    assert_eq!(h.declared, "Vec C (suc k)");
    assert_eq!(h.declared_names, []);
    assert_eq!(h.expect("a binder's type").declared, "(n : N) → P (k n n)");
    assert_eq!(h.expect("a use").instantiated.as_deref(), Some("W t"));
    assert_eq!(h.instantiated.as_deref(), Some("N → N → N"));
    assert_eq!(h.instantiated.as_deref(), Some("Type 0 → ℕ → ℕ"));
    assert_eq!(h.instantiated.as_deref(), Some("ℕ → ℕ"));
    assert_eq!(h.instantiated.as_deref(), Some("ℕ → ℕ"));
    assert_eq!(h.span, span(SRC, "[[ k + k ]]", "]]"));
    assert_eq!(heads.map(Option::unwrap), ["◌⊎◌", "∥◌∥₁", "Box"]);
    assert_eq!(hover("(a : A) → Path", "A").as_deref(), Some("A : Type ℓ")); // refl's implicit
    assert_eq!(hover("(i : 𝕀)", "i").as_deref(), Some("i : 𝕀"));
    assert_eq!(hover("(k : ℕ)", "k").as_deref(), Some("k : ℕ"));
    assert_eq!(hover("(less → rest) ↦", "less"), shows("ℕ"));
    assert_eq!(hover("(less → rest) ↦", "rest"), shows("ℕ"));
    assert_eq!(hover("(t : ℕ).", "t"), shows("t : ℕ"));
    assert_eq!(hover("= ?todo", "?todo").as_deref(), Some("⊢ ℕ"));
    assert_eq!(hover("[ i = 0 ↦ a |", "=").as_deref(), Some("𝔽"));
    assert_eq!(hover("[[ k + k ]]", "[[").as_deref(), Some("[[◌]] : ℕ → ℕ"));
    assert_eq!(hover("[[ k + k ]]", "]]").as_deref(), Some("[[◌]] : ℕ → ℕ"));
    assert_eq!(hover("[[ k + k ]]", "k").as_deref(), Some("ℕ"));
    assert_eq!(hover("A j)", "A").as_deref(), Some("𝕀 → Type ℓ"));
    assert_eq!(hover("A j)", "j").as_deref(), Some("j : 𝕀"));
    assert_eq!(hover("both b = do", "b ="), shows("Box"));
    assert_eq!(hover("box inner ↦", "inner"), shows("ℕ"));
    assert_eq!(hover("box n >>= f =", "f"), shows("ℕ → Box"));
    assert_eq!(hover("box n >>= f =", "n"), shows("ℕ"));
    assert_eq!(hover("coe 0 1", "0").as_deref(), Some("𝕀"));
    assert_eq!(hover("f (f r)", "r"), shows("ℕ"));
    assert_eq!(hover("go : ℕ → ℕ → ℕ", "ℕ").as_deref(), Some("ℕ : Type 0"));
    assert_eq!(hover("go x y", "go").as_deref(), Some("go : ℕ → ℕ → ℕ"));
    assert_eq!(hover("got ← b", "got"), shows("ℕ"));
    assert_eq!(hover("held = b", "held"), shows("Box"));
    assert_eq!(hover("noted : Box", "noted"), shows("noted : Box"));
    assert_eq!(hover("stays a along", "along"), shows("𝕀"));
    assert_eq!(hover("suc (m + n)", "(").as_deref(), Some("ℕ"));
    assert_eq!(hover("suc (m + n)", ")").as_deref(), Some("ℕ"));
    assert_eq!(hover("suc (m + n)", "suc").as_deref(), Some("suc : ℕ → ℕ"));
    assert_eq!(hover("suc below ↦", "below"), shows("ℕ"));
    assert_eq!(hover("{A = B} x.", "B"), shows("Type 0"));
    assert_eq!(hover("{A = B} x.", "x"), shows("B"));
    assert_eq!(hover("λ at. a", "at"), shows("𝕀"));
    assert_eq!(hover("λ f r.", "f"), shows("ℕ → ℕ"));
    assert_eq!(hover("λ f r.", "r"), shows("ℕ"));
    assert_eq!(hover("λ i. a", "i").as_deref(), Some("𝕀"));
    assert_eq!(hover("λ kept dropped.", "dropped"), shows("Box"));
    assert_eq!(in_the_hole[..6], ["m", "n", "f", "suc", "zero", "ℕ"]);
    assert_eq!(itself.definition(off(own, "mod Lib", "Lib")), []);
    assert_eq!(itself.other_files(), Vec::<String>::new());
    assert_eq!(joined, []);
    assert_eq!(joined, [entry("d", Constructor, &sites, false)]);
    assert_eq!(k("(A : Type ℓ)", "ℓ"), Some(TokenKind::Level));
    assert_eq!(k("(i : 𝕀)", "i"), Some(TokenKind::Dimension));
    assert_eq!(k("(i : 𝕀)", "𝕀"), Some(TokenKind::Dimension));
    assert_eq!(k("(j. A j)", "j"), Some(TokenKind::Dimension));
    assert_eq!(k("(k : ℕ)", "("), None);
    assert_eq!(k("(k : ℕ)", ":"), None); // structural punctuation is the grammar's
    assert_eq!(k("(k : ℕ)", "k"), Some(TokenKind::Binder));
    assert_eq!(k("(One, same-is)", "One"), Some(TokenKind::Ruleset));
    assert_eq!(k("(One, same-is)", "same-is"), Some(TokenKind::Definition));
    assert_eq!(k("= ?todo", "?todo"), Some(TokenKind::Hole));
    assert_eq!(k("= instance in"), Some(TokenKind::Variable));
    assert_eq!(k("= pattern"), Some(TokenKind::Variable));
    assert_eq!(k("= suc zero", "suc"), Some(TokenKind::Constructor));
    assert_eq!(k("[[ k + k ]]", "+"), Some(TokenKind::OperatorPart));
    assert_eq!(k("[[ k + k ]]", "[["), Some(TokenKind::OperatorPart));
    assert_eq!(k("[[ k + k ]]", "]]"), Some(TokenKind::OperatorPart));
    assert_eq!(k("[[ k + k ]]", "k"), Some(TokenKind::Variable));
    assert_eq!(k("[[ n ]] =", "[["), Some(TokenKind::OperatorPart));
    assert_eq!(k("A j)", "j"), Some(TokenKind::Dimension));
    assert_eq!(k("box : A → Box", "box"), Some(TokenKind::Constructor));
    assert_eq!(k("data Odd", "Odd"), Some(TokenKind::DataType));
    assert_eq!(k("data ℕ", "data"), Some(TokenKind::Keyword));
    assert_eq!(k("data ℕ", "ℕ"), Some(TokenKind::DataType));
    assert_eq!(k("double :", "double"), Some(TokenKind::Definition));
    assert_eq!(k("double k =", "k"), Some(TokenKind::Binder)); // a pattern variable
    assert_eq!(k("ezero : Even", "ezero"), Some(TokenKind::Constructor));
    assert_eq!(k("f : Even", "Even"), Some(TokenKind::DataType));
    assert_eq!(k("f ezero", "ezero"), Some(TokenKind::Constructor));
    assert_eq!(k("go : ℕ", "go"), Some(TokenKind::Definition)); // … and its signature
    assert_eq!(k("go x y", "go"), Some(TokenKind::Definition)); // a where-bound function's use …
    assert_eq!(k("i = 0 ↦ a", "="), None);
    assert_eq!(k("i = 0 ↦ a", "i"), Some(TokenKind::Dimension));
    assert_eq!(k("infixl 6 ◌+◌", "◌+◌"), None); // a fixity line names, it does not resolve
    assert_eq!(k("instance none"), Some(TokenKind::Keyword));
    assert_eq!(k("let instance"), Some(TokenKind::Keyword));
    assert_eq!(k("Path {ℓ} :", "ℓ"), Some(TokenKind::Level));
    assert_eq!(k("pattern abbrev"), Some(TokenKind::Keyword));
    assert_eq!(k("ruleset One", "One"), Some(TokenKind::Ruleset));
    assert_eq!(k("simp Two refl", "Two"), Some(TokenKind::Ruleset));
    assert_eq!(k("suc  : ℕ → ℕ", "ℕ"), Some(TokenKind::DataType));
    assert_eq!(k("suc m + n =", "+"), Some(TokenKind::OperatorPart));
    assert_eq!(k("three = suc", "suc"), Some(TokenKind::Constructor));
    assert_eq!(k("Type 0", "0"), Some(TokenKind::Number));
    assert_eq!(k("zero  + n = n", "zero"), Some(TokenKind::Constructor));
    assert_eq!(k("zero : ℕ", "zero"), Some(TokenKind::Constructor));
    assert_eq!(k("λ i. a", "i"), Some(TokenKind::Binder)); // a λ's sort is the elaborator's to say
    assert_eq!(k("λ i. a", "λ"), Some(TokenKind::Keyword));
    assert_eq!(k("◌+◌ : ℕ", "◌+◌"), Some(TokenKind::Definition));
    assert_eq!(kind(&a, &src, "= nope", "nope"), None);
    assert_eq!(kind(&a, src, "= q.0", ".0"), Some(TokenKind::Projection));
    assert_eq!(kind(&a, src, "= q.0", "q"), Some(TokenKind::Variable));
    assert_eq!(kind(&a, src, "= r.fst", "r"), Some(TokenKind::Variable));
    assert_eq!(kind(&a, src, "as ax", "ax"), Some(TokenKind::Module));
    assert_eq!(kind(&a, src, "bad = id", "id"), Some(TokenKind::Definition));
    assert_eq!(kind(&a, src, "data N", "data"), Some(TokenKind::Keyword));
    assert_eq!(kind(&a, SRC, "data ℕ", "data"), Some(TokenKind::Keyword));
    assert_eq!(kind(&a, src, "data ℕ", "data"), Some(TokenKind::Keyword));
    assert_eq!(kind(&a, src, "f :", "f"), None);
    assert_eq!(kind(&a, src, "mod _ (A", "_"), None);
    assert_eq!(kind(&a, src, "p.fst", ".fst"), Some(TokenKind::Projection));
    assert_eq!(kind(&analyze(used), used, "Prim.Id", ".Id"), None);
    assert_eq!(kind(&below, a, "mod Deep", "Deep"), Some(Module));
    assert_eq!(kind(&c, tactic, "= rw x", "rw"), Some(TokenKind::Keyword));
    assert_eq!(kind(&itself, own, "mod Lib", "Lib"), None);
    assert_eq!(kind(&stray, a, "mod Deep", "Deep"), None);
    assert_eq!(kind(&stray, a, "mod Deep", "mod"), Some(Keyword));
    assert_eq!(lambda.declared, "ℕ → ℕ");
    assert_eq!(leveled.instantiated.as_deref(), Some("ℕ → Type 0 → ℕ"));
    assert_eq!(lib.changed_files(), []);
    assert_eq!(lib.definition(gone.start), []);
    assert_eq!(lib.other_files(), files);
    assert_eq!(limited.declared, whole.declared[..5_000]);
    assert_eq!(limited.declared_cut, Some(antt_ide::Cut::Caller));
    assert_eq!(listed("g : ")[1..3], ["?: ?0 n 0 = suc n", "?: ?0 n 1 = n"]);
    assert_eq!(listed, lexed);
    assert_eq!(modules, ["l.C", "C", "a_b"]);
    assert_eq!(name, "basic.Data.Nat.Double", "{changed:?}");
    assert_eq!(named(&at_this_use, &h.instantiated_names)[1], x40);
    assert_eq!(names("from l.F.C use *\n", "l.F.C use *"), of_c(true));
    assert_eq!(names(off(src, "= zero", "zero"))[..2], ["below", "f"]);
    assert_eq!(names(off(src, "x) n", "x"))[..3], ["m", "n", "x"]);
    assert_eq!(names[1].1, here("data ℕ", "ℕ"));
    assert_eq!(of("plain = true").related, vec![]);
    assert_eq!(only.kind, "NoModule");
    assert_eq!(only.span.start, 0);
    assert_eq!(other.len(), was.len());
    assert_eq!(own, alias);
    assert_eq!(q.declared, "ℕ");
    assert_eq!(readings.len(), 2, "{} readings", readings.len());
    assert_eq!(recorded, plain);
    assert_eq!(refused.span, span(own, "mod Lib", "Lib"));
    assert_eq!(said, [""; 0]);
    assert_eq!(same.instantiated.as_deref(), Some("ℕ → ℕ"));
    assert_eq!(seen(&check(least_limit(shows) - 1)), (false, false));
    assert_eq!(seen(&whole), (true, true));
    assert_eq!(seen(lines, "from m.F use u"), (true, true));
    assert_eq!(seen(lines, "use m.F.Src"), (true, false));
    assert_eq!(short.instantiated.as_deref(), Some(stated));
    assert_eq!(shown("(◌& false) true", "&").1, "(X : Type 0) → X → X → X");
    assert_eq!(shown("= record {", "record"), says("Box ℕ 0", None));
    assert_eq!(shown("n\n\nline", "n"), says("ℕ", None));
    assert_eq!(shown("own x", "x"), says("Alias", None));
    assert_eq!(shown("same (is n) p", "same").1, "Is n → Is n → Bool");
    assert_eq!(shown("true & false", "&").1, "Bool → Bool → Bool");
    assert_eq!(shown("x\n\nconst", "x"), says("Alias", Some("ℕ")));
    assert_eq!(shown("zero : ℕ", "zero"), says("zero : ℕ", None));
    assert_eq!(shown, "(Prim.Axiom) Lem {ℓ} : Type (ℓ + 1)");
    assert_eq!(shown.as_deref(), Some("Vc a_b''"));
    assert_eq!(shown.kind, "TypeMismatch");
    assert_eq!(shown.related.len(), 2, "{shown:?}");
    assert_eq!(sites, binders.map(|(line, name)| off(src, line, name)));
    assert_eq!(stray.definition(off(a, "mod Deep", "Deep")), []);
    assert_eq!(stray.diagnostics()[0].kind, "NoModule");
    assert_eq!(surface().format("x.antt", "f : → →\n"), Ok(None));
    assert_eq!(syntax_diagnostics(&a), vec![]);
    assert_eq!(syntax_diagnostics(&a), vec![]);
    assert_eq!(told(lines, "m.F.Sh use *"), (Vec::new(), vec![u(false)]));
    assert_eq!(told(lines, "m.F.Un use *"), (of_un, vec![u(true)]));
    assert_eq!(told(renamed, None), ["m.U.D.f"]);
    assert_eq!(told(Some(cache())), from_source);
    assert_eq!(told(Some(cache())), from_source);
    assert_eq!(told, "N → Path N m k → Path N m k → Path N m k");
    assert_eq!(told, [("UnusedUse", antt_ide::Severity::Warning, "tt")]);
    assert_eq!(told, [["0"], ["1"]]);
    assert_eq!(twice.diagnostics(), []);
    assert_eq!(twice.other_files(), files);
    assert_eq!(unfoldable, [true, false]);
    assert_eq!(Vec::from_iter(names), ["a", "b"]);
    assert_eq!(whole.as_ref().map(Vec::len), Some(8));
    at: &'static str,
    box : A → Box
    cache: Option<crate::session::Cache>,
    cache: Option<crate::session::Cache>,
    const MODULES: usize = 40;
    const NAMES: [&str; 12] = [
    const ONE: &str = r#"{"name": "p"}"#;
    const OTHER: &str = r#"{"name": "q"}"#;
    const PRE: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata V : N → Type 0 where\n  mk : (n : N) → V n\n\nun : {n : N} → V n → N\nun (mk n) = n\n\nabbrev first : N → N → N\nfirst a b = a\n\n";
    const SAME: &str = r#"{ "name": "p", "unread": 1 }"#;
    const SRC: &str = "\
    const SRC: &str = "pub mod Built\npub mod Text\nmod Bare\nmod Gone\n";
    const STACK: usize = 4 << 20;
    const STATED: &str = "/no/such/folder/Fam/Text.antt";
    copy(&fixture, &dir);
    crate::ide::Surface::on_stack(antt_terms::StackBudget::UNLIMITED)
    ctx: &str,
    DefSite::OtherFile {
    dir
    dir: &std::path::Path,
    dir: &std::path::Path,
    dir: &std::path::Path,
    else {
    esuc  : Odd → Even
    ezero : Even
    file.set_modified(mtime).unwrap();
    file: &str,
    file: &str,
    files.sort();
    files: &[(&str, &str)],
    first : ℕ
    first = n
    fn build(
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
    fn copy(from: &std::path::Path, to: &std::path::Path) {
    fn describe(&self) -> String {
    fn files(root: &std::path::Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    fn files(root: &std::path::Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    fn format(
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
    fn nest(n: usize) -> String {
    fn place(
    fn root(&self) -> &str {
    fn time(n: usize) -> std::time::Duration {
    for ((file, module), cached) in each.into_iter().flat_map(|it| [(it, false), (it, true)]) {
    for (around, name) in [("b h = h", "h"), ("λ y.", "y")] {
    for (at, filled) in [
    for (at, name, shown, written) in [
    for (at, shown, names) in [
    for (binder, name, declared_at) in [
    for (body, most) in [
    for (body, offered) in [
    for (body, variable, why) in [
    for (broken, held) in [
    for (child, unfoldable) in [("Sh", false), ("Un", true)] {
    for (clause, shown) in [
    for (ctx, comment) in [
    for (ctx, label) in [("{ snd = true; fst = p }", "snd"), ("fst = p }", "fst")] {
    for (ctx, name) in [("use snd", "snd"), ("opened = snd", "snd")] {
    for (ctx, ty) in [
    for (entry, shown) in [
    for (file, text) in files {
    for (line, name, file) in [
    for (line, name, file) in [
    for (line, named) in [("from m.B use f\n", true), ("mod W\nfrom W use *\n", false)] {
    for (lines, covered) in [
    for (lines, globs) in [
    for (lines, gone) in [
    for (lines, public) in [
    for (lines, refused, says) in [
    for (lines, unfolds) in [
    for (lines, unread) in [
    for (name, bytes) in artifacts {
    for (name, has_the_right, of_a_leaf) in
    for (name, heads) in [
    for (name, members) in [
    for (name, origin) in &origins {
    for (path, expected) in files {
    for (rel, text) in [
    for (rel, text) in [
    for (signature, body, expected) in [
    for (signature, body, variable, goals, expected) in [
    for (term, types) in [
    for (text, at, shown) in [
    for (text, at, why) in [
    for (text, found) in [
    for (text, listed_there) in [
    for (text, signature) in [
    for (text, what) in [(OTHER, "another name"), ("{", "it cannot be read")] {
    for (written, shown) in [
    for _ in ["cold", "warm"] {
    for _ in ["cold", "warm"] {
    for at in [dot, dot + ".app".len() as u32] {
    for brought in &of_b {
    for cut in [&shown, &limited] {
    for d in &full {
    for d in 0..200 {
    for dir in [
    for f in &files {
    for from in (0..MODULES).step_by(5) {
    for glob in ["m.F.Inner use *", "m.F.Un use *"] {
    for k in 0..5 {
    for k in 0..depth {
    for k in 1..=4 {
    for kind in [TokenKind::Keyword, TokenKind::Number, TokenKind::Hole] {
    for leaf in ["use l.F.B.G as H", "use l.F.B.G"] {
    for limit in [plain / 2, plain - 1, plain, plain + 1] {
    for lines in [
    for m in 0..MODULES {
    for marks in MARKS {
    for name in ["refl", "Axiom", "Axiom.lem", "Prim.refl"] {
    for src in [
    for what in ["ℕ", "(", "="] {
    held : A
    if !cfg!(debug_assertions) {
    inner : B → A
    inner _ = a
    inside =
    laid_out(tag, "l", &GLOBBED)
    later : ℕ
    later = i
    let (a, deep) = (
    let (a, text) = analyzed_as_f(&dir, "from l.F.B use *\n", None);
    let (a, text) = analyzed_as_f(&dir, "from l.F.B use *\n", None);
    let (a, text) = analyzed_as_f(&dir, "pub from l.F.E use *\n", None);
    let (a, text) = analyzed_as_f(&dir, leaves, None);
    let (b, at) = (analyze(fiber), off(fiber, "= Fiber", "Fiber"));
    let (brought, joined) = told(
    let (brought, joined) = told(
    let (by_editor, by_check) = (dir.join("editor"), dir.join("check"));
    let (diags, formatted, shallow) = std::thread::Builder::new()
    let (editor, check) = (files(&by_editor), files(&by_check));
    let (first, second) = h.declared.split_once("given i = 1").expect("two sections");
    let (glob, refused) = ("mod W\nfrom m.U.W use *\n", "use m.B.*\n");
    let (goals, errors) = seen(crate::ide::Surface::on_stack);
    let (goals, errors) = seen(|stack| crate::ide::Surface::on_stack(stack).past_holes());
    let (goals, errors) = seen(|stack| {
    let (here, all) = (Computing::default(), true);
    let (long, reads_back) = at_its_use(&lines, "= forget (", "forget");
    let (long, reads_back) = at_its_use(&src(30), "= forget (", "forget");
    let (long, reads_back) = at_its_use(&under, "= each (", "each");
    let (mut root, mut user) = (
    let (mut short, mut long) = (0, 1 << 24);
    let (one, suc) = (at("F/B", "pub one", "one"), at("F/B", "  suc : ℕ", "suc"));
    let (open, shut) = ("not (".repeat(600), ")".repeat(600));
    let (own, alias) = (
    let (p, c) = (path.clone(), cache());
    let (p, c, text) = (path.clone(), cache(), main.clone());
    let (p, s) = (path.clone(), src.clone());
    let (p, s) = (path.clone(), src.clone());
    let (p, s, d) = (path.clone(), src.clone(), by_check.clone());
    let (p, s, d) = (path.clone(), src.clone(), by_editor.clone());
    let (path, cache) = (dir.join("src/Main.antt"), dir.join("cache"));
    let (path, cache) = (dir.join("src/Q.antt"), dir.join("cache"));
    let (path, cache) = (tree.path("src/Main.antt"), tree.path("cache"));
    let (path, given) = (dir.join(format!("src/{file}.antt")), text.to_string());
    let (path, text) = (dir.join("src/F.antt"), format!("{MODS_OF_F}{lines}"));
    let (project, path) = (dir.join("antt-project.json"), dir.join("src/Lib.antt"));
    let (root, path) = (dir.join("src/Lib.antt"), dir.join("src/Extra.antt"));
    let (short, _) = at_its_use(&src(2), "= forget (", "forget");
    let (shown, data, limited) = (hover(None), hover(whole(None)), hover(whole(Some(5_000))));
    let (st0, plain) = steps_of(&crate::session::check_file_with(src, opts(false, u64::MAX)));
    let (st1, recorded) = steps_of(&crate::session::check_file_with(src, opts(true, u64::MAX)));
    let (status, _, said, projections, others) = late(&check(u64::MAX));
    let (status, alone, said, projections, others) = late(&check(needed - 1));
    let (status, said, shown, open) = late(&whole);
    let (text, sub) = (src.to_string(), sub.to_string());
    let (vec, suc) = (here("data Vec", "Vec"), here("suc  :", "suc"));
    let (whole, cold, warm) = (seen(false), seen(true), seen(true));
    let (whole, limited) = (hover(None), hover(Some(5_000)));
    let [(written, DefSite::BuiltIn { name, text, span })] =
    let [only] = diagnostics.as_slice() else {
    let [ReadFile::Module { name, path, import }] = changed.as_slice() else {
    let [refusal] = found.as_slice() else {
    let [refused] = diagnostics.as_slice() else {
    let [refused] = diagnostics.as_slice() else {
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(dir);
    let _ = std::fs::remove_dir_all(dir);
    let _ = std::fs::remove_dir_all(dir);
    let a =
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(&src);
    let a = analyze(SRC);
    let a = analyze(SRC);
    let a = analyze(SRC);
    let a = analyze(SRC);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = analyze(src);
    let a = antt_terms::with_large_stack(move |stack| {
    let a = antt_terms::with_large_stack(move |stack| {
    let a = super::with_large_stack(move |_| {
    let abstract_definitions = Computing {
    let account = a.hover(off(src, "cc (p", "cc")).expect("an account");
    let all = "from m.B use r0, T, T2, t0, f, Hid, r1, K.rk\n";
    let all = ["Col", "one", "red", "suc", "zero", "«in»", "ℕ", "◌+◌"];
    let all = a.diagnostics();
    let all = asked(text, "?", |it, text, seen, at| {
    let all = asked(text, "?", |it, text, seen, at| {
    let all = third.diagnostics();
    let analyzed = |file: &str, text: &'static str| {
    let analyzed = || {
    let answers = antt_terms::with_large_stack(move |stack| {
    let arena = antt_terms::syntax::ArenaCapacity {
    let arena = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
    let arena = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
    let artifacts: Vec<_> = check.iter().filter(|(k, _)| !is_pack(k)).collect();
    let at = off(&src, "zero Prim.refl", "Prim.refl");
    let at = off(ax, "= Lem", "Lem");
    let at = off(src, "f ezero", "ezero");
    let at = off(src, "simp Two refl", "Two");
    let at = off(src, "two = tr", "tr");
    let at = off(src, ctx, sub) as usize;
    let at = off(tactic, "= rw x", "rw");
    let at = span(src, "(two (suc", "two");
    let at = |around, what| span(SRC, around, what);
    let at = |ctx, sub| a.hover(off(src, ctx, sub)).and_then(|h| h.instantiated);
    let at = |file: &str, ctx: &str, sub: &str| in_globbed(&dir, file, ctx, sub);
    let at = |file: &str, ctx: &str, sub: &str| placed_in(&MARKED, &dir, file, ctx, sub);
    let at = |file: &str, ctx: &str, sub: &str| placed_in(&MARKED, &dir, file, ctx, sub);
    let at = |it| a.brings(off(&text, "use *", it));
    let at_apply = span(src, "shown p = apply p zero", "apply p");
    let at_this_use = h.instantiated.expect("its type at this use");
    let at_this_use = h.instantiated.expect("its type at this use");
    let at_this_use = h.instantiated.expect("its type at this use");
    let ax = "from Prim.Axiom use Lem\n\nabbrev pub lem : Type 1\nlem = Lem {0}\n";
    let ax = "from Prim.Axiom use Lem\n\nabbrev pub lem : Type 1\nlem = Lem {0}\n";
    let b = analyze(&SRC.replace(
    let basic = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let below = analyzed("src/A.antt", a);
    let below = dir.join("src/Low.antt");
    let binders = [
    let blank = of_f[1].strip_prefix("_ is ").expect("the blank");
    let block = "mod _ (A : Type 0) (a : A)";
    let block = "mod _ {ℓ} (B : Type ℓ) where\n  f : (n : ℕ) → Vec ℕ n → B → B\n  f n nil b = b\n  f n (cons x xs) b = let y = add x x in {! h y xs b !}\n";
    let both = "from l.C use c\npub mod C\nmod a_b\n\npub y : Type 1\ny = c\n";
    let both = vec![".fst".to_string(), ".snd".to_string()];
    let brackets = span(SRC, "[[◌]] :", "[[◌]]");
    let brief = |main| -> Vec<(String, String, antt_ide::Severity)> {
    let built_in = |sites: Vec<DefSite>| match sites.as_slice() {
    let byte = "h :  T b'\"'  x  b'\"'";
    let c = analyze(tactic);
    let c = antt_terms::with_large_stack(move |stack| {
    let c = antt_terms::with_large_stack(move |stack| {
    let c = cache();
    let c = src.find(ctx).unwrap_or_else(|| panic!("no {ctx:?}"));
    let c = super::with_large_stack(move |stack| {
    let cache = crate::session::Cache {
    let cache = crate::session::Cache {
    let cache = || crate::session::Cache {
    let cache = || crate::session::Cache {
    let cache = || crate::session::Cache {
    let caret = |at: Span| Span {
    let changed = a.changed_files();
    let check = |max_steps| {
    let check = |max_steps| {
    let check = |max_steps| {
    let chosen = |ctx, stretch| a.type_of(span(src, ctx, stretch)).expect("a type").declared;
    let chosen = |ctx: &str, stretch: &str| {
    let clash = "infixl 6 ◌+◌\nmod _ where\n  infixl 7 ◌+◌\n  ◌+◌ : N → N → N\n  a + b = a\n";
    let colored =
    let cut: Vec<_> = antt_terms::with_large_stack(move |stack| {
    let d = a.diagnostics();
    let d = a.diagnostics();
    let d = a.diagnostics();
    let d = a.diagnostics();
    let d = analyze(src).diagnostics();
    let d = c.decls.iter().find(|d| d.name == "f").expect("f");
    let d = c.decls.iter().find(|d| d.name == "h").expect("h");
    let d = plain.decls.iter().find(|d| d.name == "late").expect("late");
    let d = syntax_diagnostics(&a);
    let data = "\
    let data = "\
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let decided = of("decided = let c : ℕ = _ in k3 (len c one) (len c two) zero");
    let decl = off(src, "ezero : Even", "ezero");
    let declared = a
    let declared = |ctx, sub| a.hover(off(src, ctx, sub)).map(|h| h.declared);
    let declared = |ctx: &str, field: &str| {
    let declared = |ctx: &str, field: &str| {
    let deep = 1_000;
    let deep = format!("{}ff{}", "not (".repeat(300), ")".repeat(300));
    let def = |ctx, sub| match a.definition(off(SRC, ctx, sub)).as_slice() {
    let depth = 300;
    let diagnostics = a.diagnostics();
    let diagnostics = itself.diagnostics();
    let diagnostics = lib.diagnostics();
    let diags = a.diagnostics();
    let diags: Vec<_> = a
    let dir = globbed("brings");
    let dir = globbed("cache");
    let dir = globbed("covered");
    let dir = globbed("near");
    let dir = globbed("refused");
    let dir = laid_out("comes", "p", &files);
    let dir = laid_out("joined", "m", &MARKED);
    let dir = laid_out("joins", "m", &MARKED);
    let dir = laid_out("members", "m", &files);
    let dir = laid_out("members_warm", "m", &files);
    let dir = laid_out("names_warm", "m", &files);
    let dir = laid_out("unfoldable", "m", &MARKED);
    let dir = std::env::temp_dir().join(format!("antt-ide-arena-import-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-cache-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-changed-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-globs-{tag}-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-held-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-holes-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-host-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-implicits-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-imports-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-kept-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-mod-lines-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-need-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-no-mod-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-project-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-shown-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-within-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-ide-writes-{}", std::process::id()));
    let dot = off(src, "= q.0", ".0");
    let dot = off(src, "f.app zero", ".app");
    let double = dir.join("src/Data/Nat/Double.antt");
    let doubling = format!("f : ℕ → ℕ\nf a0 = {}{{! h !}}\n", String::from_iter(lets));
    let ds = a.diagnostics();
    let ds = second.diagnostics();
    let each = "`cc` went by 1 step(s): p ∣ `cc` went by 1 step(s): q";
    let each = [
    let entry =
    let errors: Vec<antt_ide::Diagnostic> = a
    let errs: Vec<_> = d
    let f = "f : N → N\nf z = one\nf (s n) = f n\n\n";
    let f = |body: &str| at_each_mk(&format!("f : N → R → N\nf a c =\n  {body}\n"));
    let f = |body: &str| {
    let far =
    let fiber = "abbrev f : Type 0\nf = Fiber\n";
    let file = std::fs::File::options().write(true).open(&double).unwrap();
    let files = [
    let files = [
    let files = [
    let files = [
    let files = [
    let files = ["src/A.antt", "src/B.antt"].map(|file| dir.join(file).display().to_string());
    let files = ["src/C.antt", "src/a_b.antt"].map(|file| dir.join(file).display().to_string());
    let files: [(std::path::PathBuf, &[&str]); 6] = [
    let first = "let t1 : _ = mix (mix k (suc k) k) (suc (mix k (suc k) k)) (mix k (suc k) k) in let t2 : _ = mix t1 (suc t1) t1 in";
    let fits = "\
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let forced = "f : (n : ℕ) → Vec ℕ n → Vec ℕ (suc n)\nf n xs = cons {n = ?a} ?b xs\n\ng : Vec ℕ zero\ng = let t : ?c = add zero zero in nil\n\nk : (n : ℕ) → Vec ℕ n → Vec ℕ (suc n)\nk n xs = cons {n = {! n !}} n xs\n\nr : ℕ → ℕ\nr zero = let u = ( in zero\nr (suc n) = add (r ?d) ?e\n\ns : ℕ\ns = ?z zero\n";
    let form = shut.replace(&format!("rw e ({large})"), "unfold p in e");
    let found = a.diagnostics();
    let four = "use l.Four\n";
    let from_source = told(None);
    let full = |ctx, sub| a.hover(off(SRC, ctx, sub));
    let full: Vec<_> = a
    let glob = "m.F.Inner use *";
    let goal = a
    let gone = span(root, "mod Gone", "Gone");
    let h = "pub e : (u : Unit {0}) → Path (Unit {0}) u u\ne u = λ i. u\n";
    let h = a
    let h = a.hover(at).expect("hover on Prim.refl");
    let h = a.hover(at).expect("hover on tr");
    let h = a.hover(off(&src, "= p in", "p")).expect("a use");
    let h = a.hover(off(&src, "k a a", "k")).expect("a use");
    let h = a.hover(off(&src, "let g", "g")).expect("a binder's type");
    let h = a.hover(off(&src, "λ u", "u")).expect("a binder's type");
    let h = a.hover(off(src, "= fill zero", "fill")).expect("a use");
    let h = a.hover(off(src, "= id {0} ℕ (suc", "id")).expect("hover");
    let h = a.hover(off(src, "= keep B y", "keep")).expect("a use");
    let h = a.hover(off(SRC, "[[ k + k ]]", "]]")).unwrap();
    let h = a.hover(off(src, "id A x = x", "= x") + 2).expect("hover");
    let h = a.hover(off(src, "k0 u ?", "?")).expect("the hole's goals");
    let h = a.hover(off(src, "u = ?", "?")).expect("the hole's goal");
    let h = a.hover(off(src, "v w = v", "v")).expect("a binder's type");
    let h = a.hover(off(src, "v w = v", "w")).expect("a binder's type");
    let h = a.hover(use_).expect("hover");
    let h = analyze(&src).hover(off(&src, "= w in", "w"));
    let h = analyze(&src).hover(off(&src, "let g", "g"));
    let h = c.hover(at).expect("hover on rw");
    let h = full("[[ k + k ]]", "[[").expect("hover");
    let h = hover("= s k k", "s").expect("hover on s");
    let h = hover("i = 0 ↦ q j", "q").expect("hover on q in a face");
    let has = |names: &Names, name: &str| names.iter().any(|(n, ..)| n == name);
    let has_holes = crate::session::Status::HasHoles;
    let head = "data N : Type 0 where\n  z : N\n  s : N → N\n\ninfixl 1 ◌>>◌\nabbrev ◌>>◌ : (N → N) → N → N\na >> b = b\n\ndata W (n : N) : Type 0 where\n  w : W n\n\nabbrev k : (N → N) → N → N\nk f = f\n\nrecord R : Type 0 where\n  a : N\n  b : N\n\nabbrev r : R → N\nr x = x.a\n\n";
    let header: Vec<(&str, TokenKind)> = (lib.tokens().iter())
    let header_ends = off(root, "\n\npub x", "\n");
    let heads = super::with_large_stack(move |stack| {
    let here = |ctx, sub| DefSite::ThisFile(span(src, ctx, sub));
    let here = |ctx, sub| DefSite::ThisFile(span(src, ctx, sub));
    let here = |ctx, sub| DefSite::ThisFile(span(src, ctx, sub));
    let hole = "a : Type 1\na = ?\n";
    let holed = "pub far : (A B C : Type 0) → Type 0\nfar A B C = ?\n";
    let holed = format!("{sound}\nabbrev later : Type 1\nlater = ?\n");
    let hover = a.hover(off(src, "p.fst", ".fst")).expect("a hover");
    let hover = |ctx, sub| a.hover(off(SRC, ctx, sub)).map(|h| h.declared);
    let hover = |ctx, sub| a.hover(off(src, ctx, sub));
    let hover = |ctx, sub| {
    let hover = |limit| {
    let hover = |whole_types| {
    let idle = |d: &antt_ide::Diagnostic| d.message.contains("took no step");
    let idle: Vec<_> = a.diagnostics().into_iter().filter(idle).collect();
    let importing = |some: std::ops::Range<usize>| {
    let in_the_hole = names(off(src, "n !}", "n"));
    let inner = |ctx: &str, sub: &str| [at("F/Inner", ctx, sub)];
    let inside = span(src, "(two) {-", "two");
    let inside = || c.info.iter().filter(|i| i.span.start > d.span.start);
    let inside = || c.info.iter().filter(|i| i.span.start > d.span.start);
    let is = "data Is (n : N) : N → Type 0 where\n  is : Is n n\n\n";
    let is = |about: &'static str, ty: &str| Some((about, ty.to_string()));
    let is_pack = |name: &str| name.starts_with("records");
    let itself = analyzed("src/Lib.antt", own);
    let k = |ctx, sub| kind(&a, SRC, ctx, sub);
    let k = |ctx, sub| kind(&a, src, ctx, sub);
    let k = |ctx, sub| kind(&a, src, ctx, sub);
    let k = |ctx| kind(&a, src, ctx, "instance");
    let k = |ctx| kind(&a, src, ctx, "pattern");
    let kinds =
    let kinds: Vec<(&str, antt_ide::Severity)> =
    let lacking = span(
    let lambda = a.hover(off(src, "(λ q. zero)", "λ")).expect("the λ's type");
    let large = format!("{}λ i. k{}", "p (".repeat(2400), ")".repeat(2400));
    let large = time(8_000);
    let late = |c: &crate::session::Checked| {
    let late = |c: &crate::session::Checked| {
    let later = "\n\ng : ℕ\ng = suc ?h\n";
    let leaves = "from l.F.B use Col, one, red, suc, zero, «in», ℕ, ◌+◌\n";
    let lets = (1..40).map(|k| format!("let a{k} = add a{0} a{0} in ", k - 1));
    let lets: String = (0..21)
    let lets: String = (0..40)
    let lets: String = (1..=40)
    let lets: String = (1..=40)
    let leveled = a
    let lexed: Vec<(Span, TokenKind)> = (crate::token::lex(SRC).expect("lexes").toks.iter())
    let lib = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let line = "it = id (ℕ → ℕ) (two) {- twice -} (two (suc zero)) -- done\n";
    let lines = "from m.F.Inner use *\npub from m.F.Un use *\n";
    let lines = "from m.Src use u\npub from m.F.Sh use *\nunfoldable from m.F.Un use *\n";
    let lines = "unfoldable pub from l.F use B.*, C.*, E.*\nfrom l.F.B use one\n";
    let lines = src(30).replace(
    let listed = |at| {
    let listed = |name: &'static str| {
    let listed: Vec<(Span, TokenKind)> = (a.tokens().into_iter())
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let low =
    let made_up = dir.join("generated/Z.antt").display().to_string();
    let main = "\
    let main = "from p.Fits use Box, narrow, ◌≈◌\n\nf : (b : Box) → b.size ≈ b.size\nf c = narrow c ?h\n\ng : (b : Box) → b.size ≈ b.size\ng c = ?k\n";
    let main = "from p.Two use Two, ff, not\n\ny : Two\ny = not ?h\n\nz : Two\nz = not ff\n";
    let main = importing(0..MODULES);
    let many = format!("{}zero{}", "keep x20 (".repeat(900), ")".repeat(900));
    let modtok = off(&src, "from basic.Data.Nat.Double", "basic.Data.Nat.Double");
    let modules: Vec<&str> = (twice.tokens().iter())
    let mtime = std::fs::metadata(&double).unwrap().modified().unwrap();
    let mut a =
    let mut a =
    let mut a = a;
    let mut a = analyzed();
    let mut a = analyzed();
    let mut a = analyzed();
    let mut files: Vec<std::path::PathBuf> = Vec::new();
    let mut lib = analyzed("src/Lib.antt", root);
    let mut nodes = 0usize;
    let mut src =
    let mut src = String::from(
    let mut src = String::new();
    let name =
    let name = |name: &str, kind: TokenKind, sites: &[DefSite]| {
    let name = |name: &str, kind: TokenKind, unfoldable: bool| (name.to_string(), kind, unfoldable);
    let named = |a: &mut crate::ide::SurfaceAnalysis| {
    let named = |path: Option<&std::path::Path>| {
    let names = all.expect("a record").into_iter().map(|it| it.name);
    let names = named(&at_this_use, &h.instantiated_names);
    let names = named(&at_this_use, &h.instantiated_names);
    let names = |all: Result<Vec<crate::ide::Member>, String>| {
    let names = |at: u32| Vec::from_iter(a.names_at(at).into_iter().map(|(name, _)| name));
    let names = |lines: &str, glob: &str| -> Vec<(String, TokenKind)> {
    let nat = dir.join("host/Nat.antt");
    let needed = least_limit(|limit| late(&check(limit)).2 > 0);
    let needed = least_limit(|limit| late(&check(limit)).4 > 0);
    let nest = |depth: usize| format!("{}ff{}", "not (".repeat(depth), ")".repeat(depth));
    let of = |ctx: &str| {
    let of_a = "Kid; Shown; (m.A) T : Type 0; (m.A) z : T; (m.A) a : T; (m.A) R : Type 0";
    let of_b = [
    let of_c = [
    let of_c = asked(text, "zero", |it, text, seen, at| {
    let of_c = |module: bool| -> Vec<(String, TokenKind)> {
    let of_d = asked(text, "zero", |it, text, seen, at| {
    let of_f = listed("?x");
    let of_g = [
    let of_un = vec![name("Src", Module, false)];
    let once = |d: &antt_ide::Diagnostic| d.message.matches("only some of them").count() == 1;
    let open = "g :  \"a  b";
    let opens = "g : Is (f z) (s z)\nunfolding f one\ng = ";
    let opts = |record_info, max_steps| crate::session::CheckOptions {
    let origins = antt_terms::with_large_stack(move |stack| {
    let other = "from m.C use N\n\nt : N → N\nt x = ?\n";
    let other = format!(
    let own = "mod Lib\n";
    let p =
    let p = path.clone();
    let path = dir.join("src/App/Main.antt");
    let path = dir.join("src/B.antt").display().to_string();
    let path = dir.join("src/F.antt").display().to_string();
    let path = dir.join("src/Main.antt").display().to_string();
    let path = dir.join("src/Main.antt").display().to_string();
    let path = dir.join("src/Main.antt");
    let path = dir.join("src/Main.antt");
    let path = dir.join("src/Main.antt");
    let path = dir.join("src/U.antt").display().to_string();
    let path = lib.join("App/Main.antt");
    let path = path.display().to_string();
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let places = ["one\n\nab", "pub a", "a = ", "-- c", "n : ℕ", "b = "];
    let plain = crate::session::check_file_with(
    let project = crate::project::Project {
    let project = format!(r#"{{"axioms": ["m.F.Inner.given"], "name": "{name}"}}"#);
    let project = r#"{"name": "p"}"#;
    let project_file = dir.join(crate::project::PROJECT_FILE);
    let proofs = Computing {
    let q = a.hover(off(src, "λ q.", "q")).expect("the binder's type");
    let r = a.hover(off(src, "λ r.", "r")).expect("the binder's type");
    let readings: Vec<&str> = shown.split(" ∣ ").collect();
    let records = "pub record S : Type 1 where\n  pub z : Type 0\n\npub record R : Type 1 where\n  pub x : Type 0\n  pub s : S\n";
    let refused = errors(&analyzed_at(&dir, "F", &text, None));
    let refused: Vec<Span> = a.diagnostics().iter().map(|d| d.span).collect();
    let renamed = "mod D\nmod E\nfrom D use f\nfrom E use K\n\nt : K → K\nt x = ?\n";
    let rest = a.hover(off(src, "= rest A", "rest")).expect("a use");
    let room = crate::report::DATA_ROOM;
    let room = crate::report::WholeTypes {
    let root = "-- the root\npub mod A\nmod B\nmod Gone\n\npub x : Type 1\nx = Type 0\n";
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let row = |at: &str, kind: &str, s| (at.to_string(), kind.to_string(), s);
    let rows = [
    let s = off(src, ctx, sub);
    let s = span(src, ctx, sub);
    let said = a.refused().expect("the analysis did not begin");
    let said = second.refused().expect("the analysis could not go on");
    let said = Vec::from_iter(analyze(src).diagnostics().into_iter().map(|it| it.message));
    let said = |d: &antt_ide::Diagnostic| d.message.starts_with("unfolding g\n⊢ N");
    let same =
    let same = "from m.A use N\nuse m.C\n\nt : N → C.N\nt x = ?\n";
    let same = a.hover(off(src, "= same (suc", "same")).expect("a use");
    let says =
    let says = |declared: &str, here: &str| (declared.to_string(), Some(here.to_string()));
    let second = antt_terms::with_large_stack(move |stack| {
    let seen = |c: &crate::session::Checked| {
    let seen = |cached: bool| {
    let seen = |lines: &str, line: &str| {
    let seen = |made: Made| {
    let seen = |main: &'static str| -> Vec<(String, String, antt_ide::Severity, String)> {
    let sets = "pub ruleset all = (p.A.a, p.B.b)\n\nabbrev pub k : Type 0\nk = Unit {0}\n";
    let shown = a.hover(off(&src, "u _ q", "q")).map(|h| h.declared);
    let shown = analyze(ax)
    let shown = antt_terms::with_large_stack(move |stack| {
    let shown = of("shown p = apply p zero");
    let shown = |ctx: &str, at: &str| {
    let shown = |ctx: &str, label: &str| {
    let shown = |ctx: &str, name: &str| {
    let shows = |limit| {
    let shows = |t: &str| Some((t.to_string(), None));
    let shut = src.replace("abbrev p :", "p :");
    let signature = "same : {a b : Bool} → Is a → Is b → Bool".to_string();
    let sites = [at("F/Inner", "  d : D", "d"), at("F/Inner", "  d : E", "d")];
    let sites = super::with_large_stack(move |stack| {
    let sixteen = format!("{}zero{}", "suc (".repeat(16), ")".repeat(16));
    let size = "size : {A : Type 0} {n : ℕ} → Vec A n → ℕ\nsize v = zero\n\n";
    let small = time(1_000);
    let sound = "abbrev a : Type 1\na = Type 0\n";
    let src =
    let src = "-- header\ndata ℕ : Type 0 where\n  zero : ℕ\nf : ℕ → → ℕ\n";
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = "abbrev keep : (A : Type 0) → A → A\nkeep A a = a\n";
    let src = "abbrev keep : (A : Type 0) → A → A\nkeep A a = a\n";
    let src = "data E : Type 0 where\n\nt : (A : Type 0) (f : E → A) (x : E) → A\nt A f x = same x 0\n  where\n    any : E → A\n    any y = elim y [ ]\n\n    same : (y : E) → Path A (any y) (f y)\n    same y i = let p : Path A (any y) (f y) = elim y [ ] in p i\n";
    let src = "data N : Type 0 where\n    z : N\n  s : N\n";
    let src = "data N : Type 0 where\n  z : N\n  s : N → N\ndata Opt : Type 0 where\n  none : Opt\n  some : N → Opt\n\
    let src = "data N : Type 0 where\n  z : N\n\ng : N\ng = z\n\nu : N\nunfolding g\nu = ?\n";
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\ninstance none : ℕ\nnone = zero\n\nf : ℕ → ℕ\nf instance = let instance x = instance in x\n";
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\npattern abbrev none : ℕ\nnone = zero\n\nf : ℕ → ℕ\nf pattern = pattern\n\nabbrev g : ℕ\ng = zero\n";
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\nt : (f : ℕ → ℕ) (a b : ℕ) → Path ℕ a b → Path ℕ (f a) (f b)\nt f a b p = cc\n";
    let src = "f :  T \"a  b -- c\"\n    \"\\\"  \"   x";
    let src = "f : \u{202E}ℕ\n";
    let src = "from Prim use Unit, tt\n\nabbrev t : Type 0\nt = Unit\n";
    let src = "use Prelude\nabbrev pub x : ℕ\nx = zero\n";
    let src = "use Prim.Axiom as ax\n\nabbrev T : Type 1\nT = Type 0\n";
    let src = entry("Src", Module, &[at("Src", "", "")], false);
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{AT_A_HOLE}{text}");
    let src = format!("{data}e : ℕ\ne = (\n\nf : ℕ\nf = ){later}");
    let src = format!("{OVER_LETS}f : N → N\nf a = let T = N → N in let g = k a in k a a\n");
    let src = format!("{OVER_LETS}{body}");
    let src = src.as_str();
    let src = src.replace("zero refl (suc", "zero Prim.refl (suc");
    let src = src.to_string();
    let src = std::fs::read_to_string(&path).expect("fixture");
    let src = std::fs::read_to_string(&path).expect("fixture");
    let src = std::fs::read_to_string(&path).expect("fixture");
    let src = text("u _ q");
    let src = |steps: usize| {
    let src2 = SRC.replace(
    let stated = "P (mix (mix k (suc k) k) (suc (mix k (suc k) k)) (mix k (suc k) k)) → ℕ";
    let steps = d.steps.elaboration;
    let steps_of = |c: &crate::session::Checked| {
    let stray = analyzed("Stray.antt", a);
    let tactic = "from Prim use simp as normalize\n\nabbrev t : (x at : Type 0) → Type 0\nt x at = rw x at (normalize x at)\n";
    let taken = |marks: &str| {
    let text = "abbrev El : ℕ → Type 0\nEl zero = P\nEl (suc n) = ℕ\n\nrecord C : Type 0 where\n  self : El zero\n\nf : C → ℕ\nf c = ?\n";
    let text = "e : ℕ\ne = ?\n\nf : (n m : ℕ) → Vec ℕ (add n m) → ℕ\nf n m xs = let k : (a b : ℕ) → Vec ℕ (add a b) → ℕ = ?k in k ?x _ xs\n\ng : (n : ℕ) → Path ℕ (suc n) n\ng n = λ i. ?\n";
    let text = "from l.F.B use ℕ, one\n\nabbrev pub a : ℕ\na = one\n\n-- c\nmod _ (n : ℕ) where\n  b : ℕ\n  b = n\n";
    let text = "g : ℕ → P\ng n = record { a = zero; b = nil }\n\nf : P × ℕ → (ℕ → P) → (P : Type 0) → P → ℕ\nf x y P z = ?\n";
    let text = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let text = "pub from m.P use S, T\n";
    let text = "record ⌈◌⌉ (A : Type 0) : Type 0 where\n  a : A\n  b : A\n\nmod _ (c : P) where\n  f : ⌈ ℕ ⌉ → ℕ\n  f d = zero\n";
    let text = "use m.A as Q\n\nf : Q.R → Q.T\nf r = ?\n";
    let text = files.iter().find(|(f, _)| *f == file).expect("a file").1;
    let text = format!("{MODS_OF_F}{lines}");
    let text = format!("{MODS_OF_F}{text}");
    let text = format!("{MODS_OF_MARKED_F}unfoldable pub from m.F.Sh use u\n");
    let text = long.instantiated.expect("a type");
    let text = long.instantiated.expect("a type");
    let text = |body: &str| {
    let texts = [
    let third = antt_terms::with_large_stack(move |stack| {
    let told = a.hover(off(&src, "= cat m", "cat"));
    let told = analyze(src).hover(off(src, "= cc", "cc"));
    let told = super::with_large_stack(move |stack| {
    let told = told.and_then(|h| h.instantiated).expect("an account");
    let told = told.and_then(|it| it.instantiated).expect("its type there");
    let told = |cache: Option<crate::session::Cache>| {
    let told = |lines: &str, glob: &str| -> (Names, Vec<antt_ide::Brought>) {
    let told = |text: &str, cache: Option<std::path::PathBuf>| {
    let told: Vec<(&str, antt_ide::Severity, &str)> = (all.iter())
    let told: Vec<_> = all.iter().filter(|d| d.kind != "UnusedUse").collect();
    let too_large = inside().filter(|i| i.ty == crate::elab::TYPE_NOT_SHOWN);
    let top = "from p.Low use N, z, s, one\n\n";
    let tree = super::modules::Tree::new(
    let tree = super::modules::Tree::new(
    let ts = a.tokens();
    let twice = analyzed("src/Lib.antt", both);
    let two = "data A : Type 0 where\n  c : A\n\ndata B : Type 0 where\n  c : B\n\n";
    let two = "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub not : Two → Two\nnot ff = tt\nnot tt = ff\n";
    let two = off(&src, "N.two))", "N.two");
    let u = |unfoldable: bool| entry("u", Definition, &[at("Src", "u : Type 1", "u")], unfoldable);
    let under = src(7).replace(
    let unfoldable = [0, 1].map(|glob| from_source[glob].1[0].unfoldable);
    let use_ = off(&src, "(double N.two)", "double");
    let used = "from Prim.Id use refl\n";
    let uses = src
    let value = span(src, "holds = true }", "true");
    let values = "from m.A use R, S\n\npub s0 : S\ns0 = record { z = Unit {0} }\n\npub r0 : R\nr0 = record { x = Unit {0}; s = s0 }\n\nabbrev pub T : Type 1\nT = R\n\nabbrev pub T2 : Type 1\nT2 = T\n\npub t0 : T2\nt0 = r0\n\npub Hid : Type 1\nHid = R\n\npub f : R → R\nf r = r\n\npub r1 : {A : Type 0} → R\nr1 = r0\n\npub mod K (A : Type 0) where\n  pub rk : T\n  rk = r0\n";
    let waits = format!("xs: add (?1 n m xs) ({blank} n m xs) = add n m");
    let was = std::fs::read_to_string(&double).unwrap();
    let whole = "id (ℕ → ℕ) (two) {- twice -} (two (suc zero))";
    let whole = a.brings(off(&text, "l.F.B use *", "l"));
    let whole = check(u64::MAX);
    let whole = check(u64::MAX);
    let whole = crate::span::Span::new(0, byte.len());
    let whole = crate::span::Span::new(0, open.len());
    let whole = crate::span::Span::new(0, src.len());
    let whole = cut.iter().take_while(|cut| cut.is_none()).count();
    let whole = |file: &str| DefSite::OtherFile {
    let whole = |limit| Some(crate::report::WholeTypes { room, limit });
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("written");
    let write = |rel: &str, text: &str| super::tree::write(dir.join(rel), text).unwrap();
    let write = |rel: &str, text: &str| super::tree::write(dir.join(rel), text).unwrap();
    let write = |rel: &str, text: &str| super::tree::write(dir.join(rel), text).unwrap();
    let write = |rel: &str, text: &str| {
    let write = |rel: &str, text: &str| {
    let written = files(&dir.join("cache"));
    let wrong = format!("{sound}\nabbrev pub bad : Type 0\nbad = Type 0\n");
    let x = "pub e : Unit {0}\ne = tt\n\npub k : Unit {0}\nk = tt\n";
    let x40 = ("x40", DefSite::ThisFile(span(&src, "let x40", "x40")));
    let zeros = [
    lines: &str,
    long
    match a.definition(use_).as_slice() {
    none : Opt C
    osuc : Even → Odd
    other : ℕ
    other = o
    placed_in(&GLOBBED, dir, file, ctx, sub)
    Span {
    src += &format!("{}deep : Type 1\n{0}deep = Type 0\n", "  ".repeat(depth));
    std::fs::create_dir(dir.join("src/A")).unwrap();
    std::fs::create_dir_all(&dir).expect("a folder is made");
    std::fs::create_dir_all(dir.join("host")).expect("a folder is made");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src/A")).expect("a folder is made");
    std::fs::create_dir_all(dir.join("src/Q")).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::remove_file(&double).unwrap();
    std::fs::remove_file(&project).unwrap();
    std::fs::remove_file(&project).unwrap();
    std::fs::remove_file(dir.join("src/C.antt")).unwrap();
    std::fs::write(&double, &was).unwrap();
    std::fs::write(&double, format!("{was}\n-- one more line\n")).unwrap();
    std::fs::write(&double, other).unwrap();
    std::fs::write(&nat, text).expect("a file is written");
    std::fs::write(&path, src).unwrap();
    std::fs::write(&path, src).unwrap();
    std::fs::write(&project, "{").unwrap();
    std::fs::write(&project, "{}").unwrap();
    std::fs::write(&project, ONE).unwrap();
    std::fs::write(&project, ONE).unwrap();
    std::fs::write(&project, ONE).unwrap();
    std::fs::write(&project, SAME).unwrap();
    std::fs::write(&root, "").unwrap();
    std::fs::write(&root, "mod Extra\n").unwrap();
    std::fs::write(dir.join("antt-project.json"), project).unwrap();
    std::fs::write(dir.join("host/Lib.antt"), "pub mod Nat\n").expect("a file is written");
    std::fs::write(dir.join("src/A/Lib.antt"), "").unwrap();
    std::fs::write(dir.join("src/B.antt"), "").unwrap();
    std::fs::write(dir.join("src/F.antt"), f).expect("written");
    std::fs::write(dir.join(crate::project::PROJECT_FILE), project).expect("written");
    sub: &str,
    super::tree::write(&path, main).unwrap();
    super::tree::write(dir.join("antt-project.json"), r#"{"name":"l"}"#).unwrap();
    super::tree::write(dir.join("antt-project.json"), r#"{"name":"p"}"#).unwrap();
    super::tree::write(dir.join("antt-project.json"), r#"{"name":"p"}"#).unwrap();
    super::tree::write(dir.join("src/Holed.antt"), holed).unwrap();
    super::tree::write(dir.join("src/Main.antt"), src).unwrap();
    super::tree::write(dir.join("src/Main.antt"), src).unwrap();
    super::with_large_stack(move |_| {
    super::with_large_stack(move |_| {
    super::with_large_stack(move |_| {
    text.chars().take(40).collect()
    text: &str,
    text: &str,
    two : ℕ
    two = n
    type Made = fn(antt_terms::StackBudget) -> crate::ide::Surface;
    type Names = Vec<(String, TokenKind, bool)>;
    use antt_ide::FrontEnd;
    use antt_ide::Severity::{Error, Information};
    use crate::elab::InfoKind;
    use crate::session::Computing;
    use TokenKind::{Comment, Keyword, Module};
    use TokenKind::{Constructor, DataType, Definition, Module};
    use TokenKind::{Constructor, DataType, Definition, Module};
    use TokenKind::{Constructor, DataType, Definition, Module};
    use TokenKind::{Constructor, Definition, Module};
    uses.map(|(at, _)| a.hover(at as u32).and_then(|h| h.instantiated))
    while short + 1 < long {
    write(
    write(
    write(
    write(
    write(
    write(
    write("antt-project.json", r#"{"name":"l"}"#);
    write("antt-project.json", r#"{"name":"p"}"#);
    write("antt-project.json", r#"{"name":"p"}"#);
    write("antt-project.json", r#"{"name":"p"}"#);
    write("antt-project.json", r#"{"name":"p"}"#);
    write("src/A.antt", a);
    write("src/A.antt", a);
    write("src/A/Deep.antt", deep);
    write("src/a_b.antt", deep);
    write("src/B.antt", deep);
    write("src/C.antt", "pub c : Type 1\nc = Type 0\n");
    write("src/Deep.antt", &wrong);
    write("src/Fits.antt", fits);
    write("src/H4.antt", &wrong);
    write("src/Holed.antt", &holed);
    write("src/Lib.antt", root);
    write("src/Low.antt", low);
    write("src/Main.antt", "");
    write("src/Main.antt", "on_disk : Type 1\non_disk = Type 0\n");
    write("src/Main.antt", &main);
    write("src/Main.antt", main);
    write("src/New.antt", "from p.Low use N\n\npub new : N\nnew = ?\n");
    write("src/Sound.antt", sound);
    write("src/Via.antt", &format!("use l.Deep\n\n{sound}"));
    write("src/W.antt", "pub data W : Type 0 where\n  w32 w64 : W\n");
    write("src/Wrong.antt", &wrong);
    write(crate::project::PROJECT_FILE, r#"{"name": "l"}"#);
    wrong : ℕ
    wrong = known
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
    })
    })
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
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
  (m : ℕ) where
  -- a comment in a term
  [] : List A
  a : ℕ
  a : ℕ
  a : ℕ
  abbrev opened : ℕ
  app : ℕ → ℕ
  at : At n
  at : At tag u
  b : B
  b : Vec ℕ a
  b : ℕ
  b : ℕ
  base : S
  box (suc got)
  box : ℕ → Box
  c : A
  c : B
  car : Type 0
  comp : {X Y Z : Ob} → Hom X Y → Hom Y Z → Hom X Z
  cons : {n : ℕ} → (head : A) → (tail : Vec A n) → Vec A (suc n)
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  d : R p → B
  data Box : Type 0 where
  data Even : Type 0 where
  data Odd : Type 0 where
  data Opt (C : Type 0) : Type 0 where
  ff tt : Two
  flag : Bool
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fst : A
  fst : A
  fst : N
  fz : {n : ℕ} → Fin (suc n)
  go : ℕ → ℕ → ℕ
  go a b = b
  got ← b
  held = {- and a block comment -} zero
  holds : Is flag
  holds : ℕ
  Hom : Ob → Ob → Type 0
  inl : A → A ⊎ B
  is : (b : Bool) → Is b
  is : (b : Bool) → Is b
  is : Is A x
  keep : A → A
  keep x = x
  keeps : Sealed true
  leaf : T
  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]
  mk : H A op
  mod _ {B : Type 0} where
  mod In (i : ℕ) where
  mod In (o : ℕ) where
  mod In i where
  more : P → P
  nil  : Vec A zero
  nil  : Vec A zero
  nil : Vec A zero
  nil : Vec A zero
  nil : Vec A zero
  none : P
  Ob : Type 0
  Ob : Type 0 → Type 0
  one : M zero
  op : car → car → car
  open q use snd
  opened = snd
  owes : Claim true
  p    : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  p : P c
  p : P n
  pair : A → B → Pair A B
  pt   : T²
  pt : {X : Type 0} → Ob X
  pub size : W
  q    : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]
  r : R p
  record Box : Type 0 where
  s : N → N
  s : N → N
  snd : Bool
  snd : Bool
  snd : N
  snd : ℕ
  snd : ℕ
  so : (w : W) → Fits w
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc  : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]
  t f u : B
  tag : (_ : ℕ) × ℕ
  true : Bool
  true false : Bool
  true false : Bool
  twice : Bin → Bin
  two : ℕ
  u : T
  val : ℕ
  vc : Vc n
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  w : W n x
  w : ℕ
  where
  why : Path ℕ val val
  x : Type 0
  y : Type 0
  z : N
  z : N
  z : N
  z : Type 0
  zero : Bin
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  → ℕ
  ◌==◌ : T → T → T
  ◌∷◌ : A → List A → List A
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
";
#[derive(Default)]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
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
(f ∘ g) x = f (g x)
) -> (crate::ide::SurfaceAnalysis, String) {
) -> crate::ide::SurfaceAnalysis {
) -> DefSite {
) -> R {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and goals as diagnostics, the formatter behind `format`.
//! colored by the resolution table — operator parts included — go-to-definition and hover from
//! it plus the elaborated type at the use, syntax errors and per-declaration elaboration errors
//! The surface front end as the language server sees it (`ide`; `docs/tooling.md`): tokens
/// (`reads complete`), so a later check can hold the module by its reads. The editor writes no
/// (an imported name's, the file's own and a `where`-bound one's alike), and a derived lemma's
/// 18 s when every node's context was settled afresh; `antt check` 0.02 s). Here: an 8,000-deep
/// `antt check` of the same file writes, byte for byte: they list every read the module made
/// `import` is colored as a module and leads to the module's file.
/// A binder written `a_b'` inside two written `a_b`: a hover names the outermost as a goal does. A suffix stands inside the marks, and the names that
/// A blank that was split into its fields is shown as the variable, or the field of one, whose projections they are; not at another instance of the record type.
/// A chosen stretch of the text answers with the type of the term that stands in it ([`Analysis::type_of`]).
/// A closed operator heads a type only if it stands around all of it.
/// A constructor in a printed type leads to its own declaration, `A`'s `c`, though `B` has a `c` too. Three hovers:
/// A constructor name shared by two data types has one resolution row per candidate until the
/// A definition that keeps its body to itself is a sealed constant to the kernel. In a printed type its name leads to its declaration,
/// A field's name in a record term is colored as a field and leads to the field's declaration, of the record that the term is checked against. It hovers as
/// A file of a library (a fixture tree with its project file, docs/packaging.md §2.2): its
/// A file that no project file governs is not checked. The editor shows the one error at the
/// A folder of the test `tag`'s own that holds [`GLOBBED`].
/// A folder of the test `tag`'s own that holds the library `name`: `files`, each module by its file under `src`.
/// A glob says which rows of the file's leaves it joins: where a leaf names the very thing that the glob would bring under that spelling, the glob does not bring it,
/// A glob that brings nothing has an empty answer. A glob that is refused has none, nor has one that was never read, while a glob that was read before the refusal
/// A group this version does not support yet — a `mutual` block, a declaration inside an
/// A hole's goal has the arguments that a host wants of the innermost type around it.
/// A host's own project, which stands in no file ([`crate::ide::Surface::with_resolver`]). The text is analyzed as the module that the
/// A hover shows a field's implicit arguments as a goal does. (A build with debug assertions also holds each
/// A hover writes the braces of a field whose record a function's type tells, as a refusal does.
/// A hover's type holds what a `where` function computes to. A build with debug assertions holds that print to a fresh one.
/// A hover's type is shown with what the rest of its declaration determines: a λ's variable whose type only a
/// A hover's type shows a closed number in digits (s4 §4.5), and the digits are no name: they lead nowhere.
/// a later constructor's face resolve as elsewhere, and go-to-definition from that face leads to
/// A leaf of a `use` line that nothing uses is a warning in the editor, at the leaf.
/// A module that the file's imports reach and that is not wholly admitted gets a diagnostic of a
/// A name noted at several types shows each reading once, also when the readings are cut: a λ's variable under three
/// A name that does not meet the expected type shows the type that it has there, with its implicit arguments put in.
/// A name that heads an application hovers as its signature over its type at this use: the implicit arguments are filled in as they were solved, and
/// A place in a file of [`GLOBBED`] under `dir` ([`placed_in`]).
/// A place in a file of `files`, laid out under `dir`: `sub` inside `ctx`, or the file as a whole if both are empty.
/// A plug-in with the module `Fam`, a text, and its children: `Fam.Built`, which it builds, and `Fam.Text` and `Fam.Bare`, which are texts.
/// A prelude name in a printed type is placed in the prelude's text.
/// A printed type names the written `let`s as a goal does, and the name leads to its binder. Written out, this type has 2⁴⁰ leaves.
/// A projection `.f` leads to the declaration of the field of the record that it projects from, and hovers as the field's
/// a record term, a field's type is the statement that is being proved.)
/// A resolver that has served an analysis keeps nothing of the unsaved text: neither it nor its `mod` lines.
/// A session that is held answers as a new one does, and serves until a `mod` line or a file below changes, a module is no longer reached, or one is to be made.
/// A session that is held looks a cached set's members up for the text that takes the set, and they serve the texts after it.
/// A session whose arena fills during an editor analysis shows the kernel's refusal with the
/// A set's name has a kind of its own where `ruleset` declares it and where it is named: here, in another set's list
/// A signature is shown on one line, and a quoted text in it keeps its blanks: with one blank for two it would be another text.
/// A split at a hole gives clauses where the hole is a clause's right side and an `elim` elsewhere, leaves out what the indices rule out, and
/// A term is computed at its place, with the calls that are stuck shown as calls, as far as is asked.
/// A term that is a `let`'s definition is named if it has one type wherever it stands.
/// A term that is read once for each case of a catch-all clause, or for each branch of a face, shows its type in each.
/// A type that is a small graph and a huge tree costs a hover little, and is shown with its shared parts bound once. Each `let`
/// A type that is filled in as a graph is not then walked as a tree. The `_` of the tuple pattern leaves a binder with no name, which the type of `a` mentions, so the
/// A type that the elaborator printed comes with the place of each name in it: a data type's, a
/// A type too long for a display is cut for a person, and the hover says so, and by which bound, beside the text and
/// A type whose graph is too large to write out costs its own hover and no other. The halves of `T`'s pairs differ, so the value of `T 16` shares
/// A type whose tree triples at each step is shown whole, with each shared part bound once; a short one has no `let`.
/// A value that came through a solved blank is made of other nodes than the `let`'s, and is known by its definition. Here with no type limit, where a type's cap is 16 MiB.
/// A variable in a goal leads to the binder that is in scope at the hole, or to the signature's if no clause names it.
/// A variable that the type itself binds has none, nor has a text as written.
/// A variable with a written type shows that.
/// A λ passed to a function whose implicit arguments are still open binds its variable at an undetermined type. Where
/// above `B`; inside `B`'s own declaration, below its `c`, which is not in view until `B` is whole; and below `B`,
/// address-space limit, so the note says to raise that limit.
/// After an edit, what belongs to no declaration is answered with the edited one.
/// An analysis names the project file when that has changed: other words, words that cannot be read, no file, a file
/// An analysis of a file that no `mod` line names rests on the headers above the file: once the line is written
/// An analysis says which of the files it read no longer hold what it read: an imported module's
/// An editor's session that cannot be opened is one diagnostic saying so, and the analysis says
/// An error whose message ends by saying where each `?N` it shows came from gives the editor
/// An import's cache file is decoded outside any declaration's task, so an arena that fills there
/// and in a call's. Hover shows the declaration as written, since a set has no type, and the name leads to the
/// And the names in its type lead to the same items.
/// and the two lines make one row with the marks of both. Each such name says what the glob passes on of the right to unfold it, as a name that is brought does. Whatever
/// anonymous module — still enters its names with their true kinds, so a later clause pattern
/// are kept while a declaration is elaborated have to look for it there.
/// as a text writes it, with the kind and the binding sites that a leaf which names it has. Constructors that share a spelling are one name with a site each. A row
/// as an `abbrev`'s does.
/// At a glob's token an analysis says what the glob brings into the file, which the text does not show: each `pub` name of the module, in the order of the names' bytes,
/// at the module's import. The modules that only other modules import share one entry at the top of
/// Blocks nested without end do not cost the square of their depth: past a bound the inner heads are left out, and a mark says so.
/// builds is given by its name, and a child that is a text has its color and no place. None of them is imported, so none is filled.
/// by a plain `pub use`, nor for what has no body. So the line's own mark does not tell. What is told is what a module beside the file finds.
/// Byte offset of `sub` inside the first occurrence of `ctx`: a readable way to point at one
/// check) and elaborates it, and before the load took the thread's budget a document nested
/// constructor's and a definition's declaration, and for a variable of the context the name that binds it.
/// Constructors that share a name are one entry. One thing that two globs bring stands under what each brings, with that glob's own word on unfolding, and under
/// declaration's errors and every hole's goal are diagnostics — while coloring and navigation
/// declaration's type is whole in a room that holds it alone.
/// declaration. A member keeps its kind.
/// deeper than the server's stack — twenty thousand parentheses on this 4 MiB thread — overflowed
/// display names are kept live from node to node ([`crate::elab::LiveNames`]), so a definition
/// does, though nothing imports the child and the check reads none of it. A line whose child has no file is refused, and its name has
/// each explicit argument stands in the types after it. That is how a reader sees what a lemma proves here.
/// Each name that a glob brings says whether the glob passes on the right to unfold it. A glob that is not marked `unfoldable` does so for none. One that is marked does
/// editor's note after it. Here the arena is smaller than the largest, as under an
/// elaborator picks one: go-to-definition offers both, hover shows both signatures.
/// every node to depth 300, so analyzing a file for hover exercises the check. Here over
/// every surface fixture (accepted, rejected, and the report fixtures with their holes) and every
/// Extension types of any arity in the editor (docs/tooling.md; docs/kernel/extension-types.md §8):
/// faces, of which the first and the third give it one type. For a person each cut reading ends in the marker.
/// fields' values in it. That holds also where the value is refused; and in a term that lacks a field the labels still lead to their declarations. (In a proof that is
/// file's top, and the text keeps what color the lexer alone gives it: its comments, and each token's lexical color,
/// Four things that tripped a reader of proofs (docs/tooling.md, "hover").
/// fresh replay of the node's context: it is asserted under debug assertions, at
/// Goals and hovers show the implicit arguments on demand, and a goal that was recorded in one form is not taken for the other.
/// holds the one before it twice, so the type of the last has 2²¹ leaves and some twenty nodes. In the second text the type of `tk` shows two blanks when it is first
/// host says, one that has no file, under a path that names none. An imported name leads to the imported module's file, and that file is watched; no project file is.
/// Hover at the place that binds a variable with no written type shows the variable's type, whether or not it is used.
/// Hover information is one printed type per syntax node, each under that node's context; the
/// hover on the head of an application at two dimensions shows its declared type, hover on a dimension binder of a square's type and on an earlier path constructor inside
/// hover's text to a fresh print of the same type.)
/// imports resolve through the project file above it, an imported name's definition is in the
/// In a clause a printed type shows what the text writes for a variable that it cannot name, as a goal does: a recursive call, a name, a projection, a matched value.
/// in the document, and `format` declines the same text the same way (`None`: left as it is).
/// in the one that lacked it, the analysis names that module.
/// is not, alone and in a group, of a child and of a grandchild. One thing that two globs bring stands under both. Nothing else in the file has such an answer. None
/// it did not begin ([`Analysis::refused`]). Forced here without an address-space limit: more
/// it in the parser and took the server down; now it is one `ResourceLimit` diagnostic, located
/// keeps its own. An error further down in the file takes nothing from the answer. What a glob joins is told exactly where what it brings is.
/// kind of its own: information where holes are all that is not admitted, else an error. It stands
/// later argument settles, the λ itself, and the level of a name that takes one. The names in the new text have
/// leads is recorded in that run too: it prints no type and takes no step, and the editor's "go to definition" needs it.
/// leaf brings under whatever name. A leaf that gives a thing another name covers that name alone.
/// library module (with their imports, as the language server reads them), so that a lineage
/// maker had more room.)
/// marks the two lines have and whichever is written first, the row is `pub` if either line is, and has the right to unfold if the leaf is marked or the glob's entry
/// names is what is listed here: signatures as written, a parenthesis at the end of one included
/// neither color nor place.
/// nest against a 1,000-deep one, the ratio bounded well under the 64× a quadratic pass would
/// nested N deep is analyzed in time linear in N, not quadratic (a 4,000-deep `let` nest took
/// nodes than the 32-bit term ids can number.
/// not in it: the names stop with the text. For a program the same type is whole, with every name, or cut at
/// nothing: its graph is its tree, of 2¹⁶ leaves. `fst` makes antt compute it. The read-back for a hover is bounded as its print is: the declaration keeps its types, the
/// of the tree would not end.
/// of these globs joins a leaf, and each says so.
/// On one line a `do` block writes its line breaks as `;`, and has brackets where it would not end without them. With a blank for each break, `do suc zero` is another term.
/// on one of its constructors is a constructor pattern (colored and resolved as one, its clause
/// one rewritten back to the same text is not.
/// One step at a hole: the term is given or applied to holes, or the form that the type asks for is written.
/// one that is too large says so, and the recording run stays far from the limit.
/// one that the analysis fills, and with a full one whose imports it loads; and what it shows of
/// other file, hover shows the imported signature as written, and the module name in the
/// out of the kernel, and the answers are those of an analysis with no cache.
/// over `x : Vc (f 0)`.)
/// Over a cache an analysis loads what the text uses and no more, and reads the text that it is given, not the file: an imported definition that the text does not use stays
/// own lines. A goal's texts are read under them. (Guards against all the goals standing over the first one's context: `⊢ Fo x` twice
/// pattern variable with no annotation shows its elaborated type, and every rejected
/// print looks for the unnamed binders that the type shows. `Y` is explicit in `Tk2`, so the type of `tk2`, once filled in, shows a type of 2⁴⁰ leaves: a walk
/// printed, and the call after it solves one by that large type, which is filled in when the declaration ends. In the third, nine hundred names have that type: at the
/// record packs.
/// Recording the info tree costs the declaration no step, so the editor never refuses what `antt check` admits (spec §7.3).
/// rejects one group) — as opposed to a declaration's elaboration errors and goals.
/// says so: that is what a module beside the file finds.
/// scoping normally) rather than a fresh variable, and the rest of the file keeps its tokens.
/// Self-contained: every name it uses it declares, so it scope-checks with nothing imported.
/// show (16× allows for noise on a loaded machine).
/// shows none gives none.
/// signature over its type at this use.
/// site and kind at every token, and the diagnostics) is the same with no cache, with an empty
/// so the row is `pub`, and whether it may also pass on the right to unfold it, so the row has that right too.
/// so where the other module's row has the right: not for a definition that only that module's family may unfold, nor for one that the other module itself passes on
/// source rewritten on disk is named, with the place in the analyzed text that imports it, and
/// step the live scope mishandles fails the gate rather than a hover some day.
/// still come from the scope checker.
/// Syntax-side diagnostics (lexical, layout, parse — which stop the file — and scope, which
/// term can stand for what was put aside, that has a goal too.
/// that denotes a module leads to the module's file as a whole, and stands behind an item of its spelling. The same holds for a glob that is `pub` and for one that
/// that same small arena, by analyses that imported a few of the modules each: a session does not take a file whose
/// The `mod` lines of `l.F` in [`GLOBBED`]. Each test writes the other lines of that module.
/// The `mod` lines of `m.F` in [`MARKED`]. Each test writes the other lines of that module.
/// The analysis of `l.F` in the folder `dir` ([`globbed`]), with `lines` behind its `mod` lines, and that text.
/// The analysis of `text` as the file `file` of the library under `dir` ([`laid_out`]).
/// the bound that the caller sets.
/// The cache files an editor's analysis writes for the imports it had to elaborate are the ones
/// The caller's bound holds for every text of a hover: also for a signature as written, which antt does not print.
/// The child of a plug-in's module lies where the plug-in places the module as a whole. Where that is nowhere, a child that the plug-in
/// the constructor; a face mentioning an ambient dimension is one diagnostic located at the face's formula.
/// the document, which names three of them, those with errors first.
/// The editor over the checked-module cache: what it shows of a file (the hover, definition
/// The editor's path under a stack budget. `analyze_path` loads the file (parse, imports, scope
/// The errors of an analysis.
/// the field's signature over the type that its value is checked against, computed to its head, with the record's parameters and the earlier
/// The first words of a test's text, for a failing assertion's message.
/// The front end's analysis, on the kernel's large stack (it elaborates through the kernel).
/// The front end, with no stack check: these texts are small.
/// The hover at `sub` in `ctx`, and whether its type at that use is taken as the stated type of the name there.
/// The hover at a hole that has one goal for each branch of a disjunction: where the branches' contexts differ, each goal stands under its
/// The hover at a hole, and its diagnostic, say what the text unfolds there.
/// the kernel's refusal and the editor's note after it, and says it could not go on. (The cache files were written under
/// The least step limit of which `enough` holds.
/// The library `l` for the tests of what a glob brings, each module by its file under `src`: `l.F`, the modules below it, and one beside it.
/// The library `m` for the tests of what a glob's marks do, each module by its file under `src`: `m.F`, three modules below it, and two beside it.
/// The live display names ([`crate::elab::LiveNames`], moved from node to node) agree with a
/// The marks that a `use` line may have.
/// The members of a set that a text names and does not take lead where they do with no cache.
/// The name behind `as` on a `use` line that brings a module is a module's name, and leads where the module's own name leads.
/// The name on a `mod` line is colored as a module's name and leads to the child's file as a whole, as a module's name on a `use` line
/// The names in `text` with a place, each as it is written there with its binding site.
/// The names in a goal, a message and an imported signature lead to where they are bound, and so does the head of a term's type.
/// The names that are offered at a place: the nearest first, nothing that is declared below, and at a hole no variable that is out of scope.
/// The reading whose recursion is refused has named a tactic's large term, or a form, and the name has gone with the reading.
/// The token kind at exactly that span.
/// The type at each use of `mk` in `body`, in the text's order.
/// The types that a recording run printed before it stopped at a limit are in no answer, and take no room: a later
/// The whole types of one file have one room between them. A file whose types would take more gets the first ones
/// the λ's body determines it, the binder shows the type and no metavariable.
/// their places.
/// those places too (`Diagnostic::related`, LSP's relatedInformation), and one whose message
/// token among many spelled alike.
/// tree's price each would take its whole bound, and together they would take the recording run past the task's limit, which costs the declaration all its types.
/// type as a message shows a term.
/// Under a limit one step short of what showing the hover types needs, the declaration keeps its verdict, shows no types, and the session's note says so.
/// unwinds past the session: the analysis answers with the one "analysis stopped" diagnostic,
/// What `ask` answers at the last place of `AT_A_HOLE` and `text` that reads `at`.
/// What `m.Probe`, which stands beside `m.F`, gets through `m.F` where that module's text is `f`: whether it may have the line `line`,
/// What a glob brings and what it joins are told alike whether the modules that it leads to are elaborated in this analysis or loaded from the cache.
/// What a glob joins is a row that a leaf made for the same thing under the same spelling, an item's or a module's, and nothing else that covers the glob's name.
/// What a line brings and the text does not use yet has the same members over a cache as from nothing.
/// What counts is what stood there when the check looked.
/// What does not parse is put aside, and the rest is analyzed: the one error is the parser's, a later hole has its goal, and where a
/// what it gives checks, with a goal in each case.
/// what neither joins; a leaf that names it is joined by both.
/// What the file names itself is not among what a glob brings: a spelling that a leaf names, that the file declares, or that a `mod` line has, and a module that a
/// Where the hover types do not fit a declaration's budget, it is elaborated again with no type recorded. Where each projection `.f`
/// where there was none. White space, and a key that antt does not read, are no change.
/// where two constructors share the spelling that the type writes.
/// Which `let`s are named: those that the text at the place can write, with the values that they have there.
/// which a program that lexes the text itself gets from [`crate::ide::lexical_kind`].
/// whole and the rest cut, with `declared_cut` naming that bound on each of the rest.
/// With `past_holes`, or a host's `allow_holes`, a user of a holed definition is analyzed and its own hole has a goal, in the form that the host asks for.
/// With a stretch given, only what lies inside it has types, each with its computed form, and the declarations outside it come from the records of the analysis before,
/// With elaboration behind it, hover adds the type at the use under the written signature, a
/// with their goals.
[[ n ]] = suc n
];
];
a >> b = b
a ≈ b = Fits a
abbrev [[◌]] : ℕ → ℕ
abbrev above : P c → P c
abbrev add : ℕ → ℕ → ℕ
abbrev again : Vec ℕ (suc zero) → Vec ℕ two → Vec ℕ (suc zero)
abbrev Alias : Type 0
abbrev amb : (u : T²) (k : 𝕀) → Type 0
abbrev apply : {A B : Type 0} → (A → B) → A → B
abbrev apply : {A B : Type 0} → (A → B) → A → B
abbrev apply : {A B : Type 0} → (A → B) → A → B
abbrev at0 : Bool
abbrev at_a_level : Type 0 → ℕ
abbrev b : Bin
abbrev bad : ℕ
abbrev below : P c → P c
abbrev both : Box → Box
abbrev both : kept → plain → kept
abbrev br : (f : 𝕀 → N) (i : 𝕀) (x : Vc (f i)) (u : W (f i) x) → N
abbrev by : ((m : Bool) → Is m) → (n : Bool) → Is n
abbrev Claim : Bool → Type 0
abbrev const : ℕ → Box → ℕ
abbrev decided : ℕ
abbrev diag : (s : SurfT) (k : 𝕀) → T²
abbrev double : (k : ℕ)   -- the argument
abbrev f : Even → ℕ
abbrev fill : ℕ → (B : Type 0) → B → Vec B two
abbrev first : Pair ℕ → ℕ
abbrev g : (q : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) (i j k : 𝕀) → [ j = 0 ∨ i = 0 ∨ k = 0 ] → T q i j k\n\
abbrev H : B → B → B → B
abbrev half : ℕ → ℕ
abbrev hole : ℕ
abbrev id {ℓ} : (A : Type ℓ) → A → A
abbrev k0 : {n : N} {x : Vc n} → W n x → Fo x → N
abbrev k3 : ℕ → ℕ → ℕ → ℕ
abbrev keep : (m : ℕ) → Vec ℕ (suc (suc zero)) → Vec ℕ (suc (suc m)) → ℕ
abbrev keep : {B : Type 0} {m : ℕ} → Vec B (suc m) → Vec B two → Vec B (suc m)
abbrev kept : Sealed true → Kept
abbrev last : ℕ → ℕ → ℕ
abbrev late : (B : Type 0) (f : B → C) (b : B) → P ((f b).pt {X = B}) → B
abbrev late : (n : Bool) → Is n → Bool
abbrev late : ℕ → ℕ
abbrev later : (a : Bool) {X : Type 0} → Is a → X → X
abbrev len : (n : ℕ) → Vec ℕ n → ℕ
abbrev leveled {ℓ} : ℕ → Type ℓ → ℕ
abbrev line : (i : 𝕀) (b : Bool) → Is b → Bool
abbrev named : Bool
abbrev named : Box → Box
abbrev nested : Pair Other
abbrev next : ℕ → ℕ
abbrev next : ℕ → ℕ
abbrev numbered : ℕ × ℕ → ℕ
abbrev one : Bool
abbrev one : Vec ℕ (suc zero)
abbrev one : ℕ
abbrev op : Bool
abbrev others : Other → ℕ
abbrev owed : Pair (Is true) → Owed
abbrev pair : Pair Other → Pair (Pair Other)
abbrev partly : (B : Type 0) → B → Vec B two
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev Pick : Two → Type 0
abbrev pick : {B : Type 0} → B → B
abbrev plain : Type 1
abbrev plain : ℕ
abbrev pred : ℕ → ℕ
abbrev probed : ℕ
abbrev proved : Proved
abbrev pub ◌≈◌ : W → W → Type 0
abbrev refl : {A : Type 0} {a : A} → Path A a a
abbrev refl {ℓ} : {A : Type ℓ} (a : A) → Path {ℓ} A a a
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
abbrev rest {ℓ} : {X : Type ℓ} → X → (A : Type 0) → A → A
abbrev run : Fn → ℕ
abbrev S : B → B → B
abbrev same : (B : Type 0) (f : B → C) (b : B) → P ((f b).pt {X = B}) → P ((f b).pt {X = B})
abbrev same : (n : ℕ) → Path ℕ n n
abbrev same : Unit {0} → Unit {0}
abbrev same : {A : Type 0} → A → A
abbrev same : {A : Type 0} → A → A
abbrev same : {a b : Bool} → Is a → Is b → Bool
abbrev same {ℓ} : {A : Type ℓ} → A → A
abbrev second : Pair ℕ → Other → ℕ → ℕ
abbrev section : Bool
abbrev short : Is false → Bool
abbrev short : Proved
abbrev shown : Pair Bool ℕ → ℕ
abbrev stays : (a : ℕ) → Path ℕ a a
abbrev still : (a : ℕ) → Path ℕ a a
abbrev stops : P ({long}) → P ({long})\nstops x = let h : ℕ = ? in {}x\nabbrev keep : P ({long}) → ℕ\nkeep x = zero\n",
abbrev surfE : SurfT
abbrev SurfT : Type 0
abbrev T : (q : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) (i j k : 𝕀) → [ j = 0 ∨ i = 0 ∨ k = 0 ] → Type 0\n\
abbrev three : ℕ
abbrev tight : Pair ℕ → ℕ
abbrev to : {A : Type 0} → (A → A) → A → A
abbrev todo : ℕ
abbrev transp {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1
abbrev twice : (ℕ → ℕ) → ℕ → ℕ
abbrev Twice : Type 0
abbrev two : Bool → Bool
abbrev two : Vec ℕ (suc (suc zero))
abbrev two : ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev typed : ℕ → ℕ
abbrev unbox : Box → ℕ
abbrev under : ℕ → (A : Type 0) → A → A
abbrev wrong : Proved
abbrev ◌&◌ : {X : Type 0} → X → X → X
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌>>=◌ : Box → (ℕ → Box) → Box
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
above x = x
add (suc n) m = suc (add n m)
add : {A : Type 0} → (m n : A) → A
add m n = m
add zero m = m
again B y = keep B y
Alias = ℕ
amb u k = (i : 𝕀) → T² [ k = 0 ↦ u ]
apply f a = f a
apply f a = f a
apply f a = f a
at-zero : ℕ
at-zero = (id (ℕ → ℕ) two) zero
at0 = line 0 true (is true)
at_a_level = leveled zero
b = twice zero
bad = id {0} ℕ ℕ
below : ℕ
below : ℕ
below = two
below = zero
below y = y
both : (g : G) → near → far g.x g.y g.z
both b = do
both g n = ?b
both k p = k
box n >>= f = f n
boxed : Box ℕ zero
boxed = record {
br f i _ u = hcom 0 1 z [ i = 0 ∨ i = 1 ↦ j. k0 u ? ]
by f n = f n
called : Path ℕ two two
called = rw (same (two + zero))
Claim b = Pair (Is b)
const : ℕ → ℕ → ℕ
const = λ kept dropped. kept
const = λ n _. n
const AT_A_HOLE: &str = "\
const GLOBBED: [(&str, &str); 8] = [
const GLOBBED_B: &str = "pub mod G\n\npub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Col : Type 0 where\n  zero : Col\n  red : Col\n\n\
const MARKED: [(&str, &str); 7] = [
const MARKS: [&str; 4] = ["", "pub ", "unfoldable ", "unfoldable pub "];
const MODS_OF_F: &str = "pub mod B\npub mod C\npub mod D\npub mod E\n";
const MODS_OF_MARKED_F: &str = "mod Inner\nmod Sh\nmod Un\n";
const OVER_LETS: &str = "\
const SRC: &str = "\
data A : Type 0 where
data At (n : ℕ) : Type 0 where
data At (tag : ℕ) (u : M tag) : Type 0 where
data B : Type 0 where
data B : Type 0 where
data B : Type 0 where
data Bin : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box : Type 0 where
data Fin : ℕ → Type 0 where
data H (A : Type 0) (op : A → A → A) : Type 0 where
data Is (A : Type 0) (x : A) : Type 0 where
data Is : Bool → Type 0 where
data Is : Bool → Type 0 where
data List (A : Type 0) : Type 0 where
data N : Type 0 where
data N : Type 0 where
data N : Type 0 where
data P (n : N) : Type 0 where
data P : A → Type 0 where
data P : Type 0 where
data P {A : Type 0} (a : A) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data R : P c → Type 0 where
data S : Type 0 where
data T : Type 0 where
data Two : Type 0 where
data T² : Type 0 where
data Vc (n : N) : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W (n : N) (x : Vc n) : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ◌⊎◌ (A B : Type 0) : Type 0 where
decided = let c : ℕ = _ in k3 (len c one) (len c two) zero
diag s k = s k k
double (suc n) = two + double n
double : ℕ → ℕ
double k = [[ k + k ]]
double zero = zero
f (esuc o) = suc zero
f : (k : ℕ) → ℕ → ℕ
F : B → Type 0
F b = B
f ezero    = zero
f n m = {! (λ x. x) n !}
far : Two → Two
far : {A : Type 0} (x : A) → Is A (same x)
far x = ?h
far x = ?h
field : (t : Two) → H t.one.car t.one.op → ℕ
field t h = first {tag = zero} _ h at
fill n B b = cons b (cons b nil)
first : {tag : ℕ} (u : M tag) → H u.car (λ x y. u.op x y) → At tag u → ℕ
first p = p.fst
first u h a = zero
fits : ℕ → ℕ
fits x = {! double (x + two) !}
fn a_binder_shows_the_type_that_its_scope_determines() {
fn a_call_in_a_hole_gives_the_signature_of_its_function() {
fn a_chosen_stretch_has_the_type_of_its_term() {
fn a_clean_file_has_no_syntax_diagnostics_and_is_claimed() {
fn a_closed_operator_is_a_pair_of_brackets() {
fn a_constructor_in_a_printed_type_leads_to_the_one_that_was_meant() {
fn a_diagnostic_carries_the_places_its_message_speaks_of() {
fn a_do_block_keeps_its_statements_apart_on_one_line() {
fn a_document_nested_deeper_than_the_stack_is_a_diagnostic_not_a_dead_server() {
fn a_file_that_is_no_module_is_one_diagnostic_and_keeps_its_tokens() {
fn a_full_arena_in_an_editor_analysis_says_what_to_do() {
fn a_full_arena_while_an_import_s_cache_file_loads_stops_the_analysis_with_one_diagnostic() {
fn a_glob_joins_a_leaf_of_the_same_thing_alone() {
fn a_glob_says_which_leaves_it_joins() {
fn a_glob_that_brings_nothing_says_so_and_one_that_is_refused_says_nothing() {
fn a_goals_variable_leads_to_its_binder() {
fn a_held_session_answers_as_a_new_one() {
fn a_held_session_takes_a_set() {
fn a_hole_is_filled_with_what_decides_it_or_with_what_a_search_finds() {
fn a_hole_is_refined() {
fn a_hole_is_split_into_cases() {
fn a_hole_is_told_the_parts_that_a_host_wants() {
fn a_host_says_which_module_a_text_is_and_no_project_file_is_asked() {
fn a_hover_in_a_clause_shows_what_the_text_writes() {
fn a_hover_knows_the_record_of_a_functions_result() {
fn a_hover_names_a_binder_in_marks_as_a_goal_does() {
fn a_hover_names_a_let() {
fn a_hover_names_a_let_whose_value_came_through_a_blank() {
fn a_hover_names_a_term_that_is_a_lets_definition() {
fn a_hover_names_the_lets_that_a_goal_would_name() {
fn a_hover_over_a_call_of_a_where_function_draws_no_diagnostic() {
fn a_hover_shows_a_closed_number_in_digits() {
fn a_hover_shows_a_fields_implicit_arguments_as_a_goal_does() {
fn a_hover_shows_a_value_for_the_record_of_its_projections() {
fn a_hover_shows_what_its_declaration_goes_on_to_solve() {
fn a_label_of_a_record_term_leads_to_its_field() {
fn a_limit_met_while_hover_types_are_filled_in_ends_the_recording_alone() {
fn a_long_type_binds_its_shared_parts_once() {
fn a_long_type_is_cut_for_a_display_and_whole_for_a_program() {
fn a_name_that_heads_an_application_shows_its_type_at_that_use() {
fn a_nested_action_has_the_type_of_what_it_gave() {
fn a_printed_type_places_a_prelude_name_in_the_prelude() {
fn a_printed_type_says_where_its_names_are_bound() {
fn a_projection_leads_to_its_field() {
fn a_quoted_text_keeps_its_blanks_on_one_line() {
fn a_reading_that_is_cut_is_still_shown_once() {
fn a_recording_run_that_stops_gives_its_room_back() {
fn a_refused_recursion_keeps_its_types_beside_a_large_call() {
fn a_sealed_definition_in_a_printed_type_leads_to_its_declaration() {
fn a_session_that_cannot_be_opened_is_one_diagnostic() {
fn a_signature_as_written_keeps_the_callers_bound() {
fn a_stopped_run_gives_its_room_back() {
fn a_term_is_computed_where_it_stands() {
fn a_term_shows_its_type_in_each_case_and_branch() {
fn a_text_in_hand_is_not_kept_for_the_next_check() {
fn a_type_that_is_a_small_graph_and_a_huge_tree_is_shown_and_costs_little() {
fn a_type_whose_graph_is_too_large_costs_its_own_hover_alone() {
fn a_value_that_is_no_record_has_no_fields_listed() {
fn an_analysis_loads_by_need_and_reads_the_text_in_hand() {
fn an_analysis_names_the_imported_files_that_have_changed_on_disk() {
fn an_analysis_names_the_project_file_that_has_changed() {
fn an_analysis_near_an_edit_says_where_it_answers() {
fn an_analysis_of_a_file_that_no_mod_line_names_sees_the_line_come() {
fn an_analysis_sees_a_file_come_or_go_while_it_runs() {
fn an_analysis_sees_the_file_of_a_module_come_or_go() {
fn an_import_that_is_not_admitted_is_a_diagnostic_of_its_own_kind() {
fn an_overloaded_constructor_offers_every_candidate() {
fn an_unused_leaf_is_a_warning() {
fn analyze(src: &str) -> crate::ide::SurfaceAnalysis {
fn analyzed_as_f(
fn analyzed_at(
fn asked<R: Send + 'static>(
fn at_a_globs_token_an_analysis_says_what_the_glob_brings() {
fn at_each_mk(body: &str) -> Vec<String> {
fn at_its_use(src: &str, ctx: &str, sub: &str) -> (antt_ide::Hover, bool) {
fn definition_from_every_part_of_a_mixfix_application() {
fn elaborated_types_and_goals() {
fn errors(a: &dyn Analysis) -> Vec<antt_ide::Diagnostic> {
fn format_is_the_formatter() {
fn globbed(tag: &str) -> std::path::PathBuf {
fn hover_at_a_binder_shows_its_type() {
fn hover_at_a_refused_name_shows_its_type_at_that_use() {
fn hover_information_is_linear_in_the_nesting() {
fn hover_over_a_tactic_with_no_list_shows_its_account() {
fn hover_shows_the_signature_as_written() {
fn implicit_arguments_are_shown_on_demand() {
fn imports_resolve_across_files_in_the_editor() {
fn in_globbed(dir: &std::path::Path, file: &str, ctx: &str, sub: &str) -> DefSite {
fn kind(a: &dyn Analysis, src: &str, ctx: &str, sub: &str) -> Option<TokenKind> {
fn laid_out(tag: &str, name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
fn least_limit(enough: impl Fn(u64) -> bool) -> u64 {
fn live_names_agree_with_a_fresh_replay_everywhere() {
fn named<'t>(text: &'t str, names: &[antt_ide::NameInText]) -> Vec<(&'t str, DefSite)> {
fn names_are_offered_nearest_first() {
fn nary_extension_types_in_the_editor() {
fn off(src: &str, ctx: &str, sub: &str) -> u32 {
fn past_holes_the_users_of_a_hole_have_goals() {
fn placed_in(
fn prelude_names_resolve_in_the_editor() {
fn preview_of(text: &str) -> String {
fn recording_never_changes_a_verdict() {
fn recording_the_info_tree_never_changes_a_verdict() {
fn scope_errors_are_diagnostics_and_the_rest_keeps_its_color() {
fn seen_from_beside(dir: &std::path::Path, f: &str, line: &str) -> (bool, bool) {
fn span(src: &str, ctx: &str, sub: &str) -> Span {
fn surface() -> crate::ide::Surface {
fn syntax_diagnostics(a: &dyn Analysis) -> Vec<antt_ide::Diagnostic> {
fn the_alias_of_a_module_leads_to_the_module() {
fn the_comparisons_that_wait_for_a_hole_are_listed_at_their_places() {
fn the_editor_shows_the_same_of_imports_loaded_from_the_cache() {
fn the_editor_writes_the_cache_files_a_check_writes_for_imports() {
fn the_fields_of_a_projection_whose_type_computes_are_listed_at_a_hole() {
fn the_fields_of_a_variable_are_listed_outside_a_hole() {
fn the_heads_behind_a_declaration_are_bounded() {
fn the_hover_at_a_hole_says_what_unfolds() {
fn the_hover_at_a_hole_shows_each_branchs_goal_under_its_own_lines() {
fn the_mark_instance_is_a_keyword_and_the_name_is_not() {
fn the_mark_pattern_is_a_keyword_and_the_name_is_not() {
fn the_members_of_a_module_a_type_or_a_value_are_listed() {
fn the_members_of_a_set_that_is_not_taken_are_found_over_a_cache() {
fn the_members_of_an_item_that_is_not_used_yet_are_listed_over_a_cache() {
fn the_name_of_a_set_of_lemmas_is_no_definition() {
fn the_name_on_a_mod_line_is_a_modules_name_and_leads_to_the_childs_file() {
fn the_name_on_a_mod_line_leads_to_a_plug_ins_child_where_the_plug_in_says() {
fn the_names_in_the_type_of_an_item_that_is_not_used_yet_are_found_over_a_cache() {
fn the_names_in_what_is_shown_lead_to_their_sites() {
fn the_unnamed_binders_of_a_type_filled_in_as_a_graph_are_found_in_the_graph() {
fn tokens_are_colored_by_resolution() {
fn types_are_recorded_within_a_stretch_and_the_rest_is_reused() {
fn unsupported_groups_enter_their_names_with_their_kinds() {
fn what_a_check_cannot_judge_or_leaves_open_is_not_given() {
fn what_a_glob_brings_is_told_alike_over_the_cache() {
fn what_a_glob_brings_says_whether_it_comes_unfoldable() {
fn what_a_reader_of_proofs_is_shown() {
fn what_does_not_parse_is_put_aside() {
fn what_the_file_names_itself_is_not_among_what_a_glob_brings() {
fn where_a_projection_leads_is_recorded_though_the_types_did_not_fit() {
fn whole_types_share_one_room() {
Fo : {n : N} → Vc n → Type 0
Fo v = N
forget : {n : ℕ} → P n → W (line (suc n) n) (line (suc n) n)\nforget x = zero",
forget : {{n : ℕ}} → P n → ℕ\nforget x = zero\nall : (k : ℕ) → P k → ℕ\nall k x = forget ({}x{})\n",
from l.Holed use far
from p.W use W, w32
g : (b : B) → F b → F b
g : R → N
g b x = id (id x)
g q i j k = [ j = 0 ∨ i = 0 ∨ k = 0 ↦ λ w. zero ]\n"
g r = r.fst
g t x = x
H b x y = y
H f x y = x
half m = suc (elim m [ zero ↦ zero | suc (less → rest) ↦ rest ])
hidden : Twice
hidden : ℕ → ℕ
hidden = λ m n. m
hidden n = two
hole = ?todo
id : (A : Type 0) → A → A
id : {A : Type 0} → A → A
id A x = x
id A x = x
id x = x
impl crate::plugin::Plugin for Family {
infix 4 ◌≈◌
infix 4 ◌≡◌
infixl 1 ◌>>◌
infixl 20 ◌>>=◌
infixl 4 ◌==◌
infixl 6 ◌&◌
infixl 6 ◌+◌
infixl 65 ◌+◌
infixr 5 ◌∷◌
infixr 5 ◌⊎◌
infixr 9 ◌∘◌
it : ℕ
it = id (ℕ → ℕ) (two) {- twice -} (two (suc zero)) -- done
k : (q : 𝕀 → Type 0) (i : 𝕀) (y : q i) → [ i = 0 ∨ i = 1 ] → q i
k : (ℕ → ℕ) → (A : Type 0) → A → A
k : N → N → N
k a b = a
k f A a = a
k q i y = id (id y)
k0 a b = z
k3 a b c = a
keep m v w = zero
keep {B = C} {m = k} v w = v
keeps : (C : Cat) (A : C.Ob) (f : C.Hom A A) → Same (C.comp f f) f → Same (C.comp f f) f
keeps C A f given = given
kept : Type 1
kept = Type 0
kept p = record { keeps = p }
known : Known
known = record { val = two + two; why = same (two + two) }
last x y = go x y where
late B f b h = let k = to (λ y. y) h in b
late n = apply (λ q. zero) n
late n p = same (is n) p
later a p x = x
len n v = n
leveled n A = n
line : (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]
line = λ _. zero
line i b p = b
m : (i : 𝕀) → [ i = 0 ] → B
m i = (id t)
misfit : ℕ → Known
misfit x = {! same two !}
mix : ℕ → ℕ → ℕ → ℕ\nmix a b c = a\nstep : {{n : ℕ}} → P n → P (mix n (suc n) n)\nstep x = p _\n\
mk : {n : N} → P n
mk = p
mod _ (A : Type 0) (a : A) where
mod _ (A : Type 0) where
mod _ (q : Other) where
mod _ ⦃k : Known⦄
mod Named {n : ℕ} where
mod Named {n} where
mod Other where
mutual
n + suc m = suc (n + m)
n + zero = n
n : (x y z : B) (p : Path B x z) (q : Path B y z) (b : B) → Path B (H b x y) z
n x y z p q b = cc (p, q)
n x y z p q t = q
named = same {b = true} (is false) (is true)
named b = let held = b in let noted : Box = held in noted
narrow b x = so b.size
near : Pick ff → Two
near : Type 0
near : {A : Type 0} (y : A) → Is A (same y) → Is A (same y)
near = ?a
near y = far y
near y p = p
nested = record { fst = record { snd = false }; snd = true }
next n = apply (λ y. suc y) n
next n = suc n
numbered q = q.0
o : (x y z : B) (p : Path B x z) (q : Path B y z) (s : Path B x x) (e : Path B f u) (i : 𝕀) → B → Path B x x
o x y z p q s e i b = rw s (let r : [ i = 0 ∨ i = 1 ] → Path B (H (S b (e i)) x y) z = cc (q, p) in s)
o x y z p q s e i t = s
one = same (is true) (is false)
one = same (suc zero)
one = vcons zero vnil
op = true & false
other : (n : ℕ) (w : M n) → H w.car w.op → ℕ
other n w h = first {tag = zero} _ h at
others o = suc o.snd
owed p = record { owes = p }
own : Alias → ℕ
own x = x
pair p = record { snd = true; fst = p }
partly = fill zero
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pattern abbrev two+ : P → P
Pick ff = Two
Pick tt = Two → Two
pick {B = C} c = apply (λ r. c) c
plain : (w : M zero) → H w.car w.op → ℕ
plain = true
plain = Type 0
plain w h = first {tag = zero} _ h at
pred = elim [ zero ↦ zero | suc below ↦ below ]
probed = let c : ℕ = _ in k3 (len c one) {! len c two !} zero
proved = record { flag = true; holds = is true }
pub data Fits : W → Type 0 where
pub narrow : (b : Box) → Fits w32 → Fits b.size
pub record Box : Type 0 where
record At (n : ℕ) : Type 0 where
record C : Type 1 where
record Cat : Type 1 where
record Fn : Type 0 where
record G : Type 1 where
record Kept : Type 0 where
record Known : Type 0 where
record M (tag : ℕ) : Type 1 where
record Other : Type 0 where
record Other : Type 0 where
record Owed : Type 0 where
record P : Type 0 where
record P : Type 0 where
record Pair (A : Type 0) : Type 0 where
record Pair (A : Type 0) : Type 0 where
record Proved : Type 0 where
record R : Type 0 where
record R : Type 0 where
record Tagged (_ : Alias) : Type 0 where
record Two : Type 1 where
record W : Type 0 where
refl a = λ i. a
refl {a = a} = λ _. a
refl {a = a} = λ _. a
refused : ℕ → ℕ
refused two = known + ?r
rest x A a = a
ruleset One = same-is
ruleset Two = (One, same-is)
run f = f.app zero
s : N
s = z
S b y = f
S u y = y
same : {A : Type 0} → A → A
Same : {A : Type 0} → A → A → Type 0
same : ℕ → ℕ
same = λ {A = B} x. x
same a = a
same B f b h = h
same n = n
same n = λ i. n
same p q = true
same u = u
same x = x
same x = x
Same x y = ℕ
same-is : (n : ℕ) → same n ≡ n
same-is n = refl
Sealed : Bool → Type 0
Sealed b = Pair (Is b)
second p o n = p.snd
section = (◌& false) true
short = record { holds = is true }
short = same (is true)
shown p = apply p zero
stays a along = a
step : {n : ℕ} → ℕ → At (next n) → At n
step k s = record { holds = k }
still a = λ at. a
struct Family {
suc m + n = suc (m + n)
surfE = λ i j. surf i j
SurfT = (x y : 𝕀) → T² [ x = 0 ↦ q y | x = 1 ↦ q y | y = 0 ↦ p x | y = 1 ↦ p x ]
t : (A : Type 0) → ∥ A ∥₁ ⊎ A → ∥ A ⊎ A ∥₁ → Box ∥ A ∥₁ → Type 0
t : (x : ℕ) → At x
t : Path N s z
t = refl
t A h k b = A
T q i j k = [ j = 0 ↦ (Q (q i) ({long}) → ℕ) | i = 0 ↦ (Q zero ({long}) → ℕ) | k = 0 ↦ (Q (q i) ({long}) → ℕ) ]\n\
t x = k (λ x. x) (At x) ?
three = suc (suc (suc zero))
tight r = r.fst
to g a = g a
todo = suc ?k
transp A a = coe 0 1 (j. A j) a
twice = λ f r. f (f r)
Twice = ℕ → ℕ → ℕ
two : ℕ → ℕ
two = id {0} ℕ (suc zero)
two = suc (suc zero)
two = suc (suc zero)
two = tr {0, 0} ℕ zero (λ k. ℕ) zero refl (suc (suc zero))
two = vcons zero one
two n = later n (is n) false
two n = suc (suc n)
two+ n = more (more n)
typed : (_ : Alias) → ℕ × Alias → ℕ
typed = λ (_ : ℕ) (y, _). y
typed = λ (t : ℕ). t
u : N → B
u : {y : ℕ} → At y → At y
u = same
u a = k (λ y. y) _ ?
unbox b = suc (elim (b >>= box) [ box inner ↦ inner ])
under : ℕ → ℕ
under A = rest A
under x = let y = x + two in (two + y) + ?h
unfolding same
use antt_ide::{Analysis, DefSite, FrontEnd, ReadFile, Span, TokenKind};
use Prim.Axiom
used : (n : ℕ) → same n ≡ n
used n = simp Two refl
v : (z : ℕ) → At z
v : Path N s z × N
v = (refl, z)
v z = let z : At z = ? in z
w : ℕ → ((y : ℕ) → At y)
w a _ = let g : (q : ℕ) → At q = λ _. ? in ?
walk : At zero
walk = step ?k ?rest
wrong = record { flag = false; holds = true }
x & y = x
zero  + n = n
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
◌>>◌ : {A B : Type 0} → A → B → B
◌∘◌ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
