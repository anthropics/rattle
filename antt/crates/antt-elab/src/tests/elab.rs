































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































































                         abbrev t : S → {ty}\nt base = {nest}\nt (loop i) = {nest}"
                         loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\n\
                         t = λ i. {nest}"
                         t i = [ i = 0 ↦ ({nest}) | i = 1 ↦ ({nest}) ]"
                        " would have to contain itself; here {}",
                        "`_`" => format!("`{name}` is the `_` written at {l}:{c}"),
                        "a hole" => format!("`{name}` is the hole at {l}:{c}"),
                        "abbrev t : (i : 𝕀) → ({ty}) [ i = 0 ↦ ({nest}) | i = 1 ↦ ({nest}) ]\n\
                        "abbrev t : (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → {ty}\n\
                        "data S : Type 0 where\n  base : S\n  \
                        .iter()
                        .map(|e| (d.name.clone(), e.message.finding()))
                        _ => format!("`{name}` is {describe} (introduced at {l}:{c})"),
                        closing(level)
                        | Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit))
                    "later" => format!(
                    "let y{i} : N = s (s (s (s (s (s (s z)))))) in "
                    "path" => format!(
                    "the implicit argument {A} of `lenℓ`",
                    "the implicit argument {A} of `lineOfFive`",
                    "the implicit argument {A} of `pathTwo`",
                    "the implicit argument {A} of `wantsTwo`",
                    "the implicit argument {A} of `◌⊕◌`",
                    "the implicit argument {B} of `lineOfFive`",
                    "the implicit argument {B} of `onPairFn`",
                    "the implicit argument {B} of `pathTwo`",
                    "the implicit argument {B} of `wantsTwo`",
                    "the implicit argument {C} of `lineOfFive`",
                    "the implicit argument {D} of `lineOfFive`",
                    "the implicit argument {E} of `lineOfFive`",
                    "the level argument {ℓ} of `lenℓ`",
                    "{level}"
                    "{m}"
                    "{n}"
                    "{n}: {}",
                    && at(*by) == text("probed", "one", ")")
                    && m.ends_with(&format!(") — here {}", closing(level))),
                    &format!("the implicit argument {{{binder}}} of `{head}`")
                    &src(depth),
                    &src(depth),
                    &src(shape, n),
                    (name.clone(), describe.clone())
                    )),
                    ),
                    ),
                    ),
                    .collect::<Vec<_>>()
                    .collect::<Vec<_>>()
                    .iter()
                    .join(" ")
                    .map(|d| (&d.name, &d.errors))
                    .map(|i| format!("x{i}"))
                    // (what the user wrote is said to be that, where it is written)
                    _ => format!(
                    assert_eq!(d.status, Status::HasHoles);
                    crate::session::CheckOptions::on(stack),
                    crate::session::CheckOptions::on(stack),
                    crate::session::CheckOptions::on(stack),
                    d.errors
                    d.goals[0].clone()
                    describe,
                    format!("{describe} (`{name}`, introduced at {l}:{c})")
                    format!("{}N", "N → ".repeat(n)),
                    format!("{}z", names("", &|i| format!("λ y{i}. "))),
                    let (l, c) = lines.line_col(&owned, at.start);
                    let (l, c) = lines.line_col(&src, at.start);
                    let d = c.decls.iter().find(|d| d.name == "t").unwrap();
                    level.starts_with("the level argument {ℓ} of `k` (`?ℓ1`, introduced at "),
                    m.ends_with(&format!(
                    match describe.as_str() {
                    msg(n)
                    msg(n).contains(&format!("{name} ({describe})")),
                    Some(EK::ResourceLimit)
                    src[at.start as usize..at.end as usize].starts_with(&format!("{head} ")),
                    v.2,
                    || first.ends_with(&format!(" at {l}:{c}")),
                    }
                   my_nat-isSet : IsSet my_nat\nmy_nat-isSet = my_nat.set_by_fields\n";
                " z".repeat(n)
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                " — here ",
                "",
                "",
                "",
                "",
                "; here ",
                "? (◌∷ [])",
                "`.0` projects from a `×` type or a record, but this has type `List ?0`",
                "`.unbox` projects from a record, but this has type `List ?0`",
                "`_`" => "the `_` written at",
                "`Box ?0` is a declared record, built with `record { … }`, not a tuple",
                "`five` is a point constructor of `Five ?0 ?1 ?2 ?3 ?4` and is checked against a path (extension) type: for the constant path write `λ _. five` (applied to its fields)",
                "`merid` applied to what is written has type `Susp Bool ?0`, but the expected type binds 1 more argument(s) or dimension(s) before reaching `Susp Bool ?0` — more than `merid` takes",
                "`merid` used as a function: its next argument is a `Pair ?1 ?1`, but the expected type binds a `List ?0` at that position",
                "`meridL` used as a function: its next argument is a `List ?0`, but the expected type binds a `ℕ` at that position",
                "`mk` used as a function: its next missing field takes a `List ?0`, but the expected type binds a `ℕ` at that position",
                "`pair` is a point constructor and is checked against a type ending in a path (extension) type, `𝕀 → ?0`: for the constant path write `λ _. pair …` (applied to its fields)",
                "`pair` is a point constructor of `Pair ?0 ℕ` and is checked against a path (extension) type: for the constant path write `λ _. pair` (applied to its fields)",
                "`pair`, a constructor of `Pair`, is checked against `ℕ × ?0`, which is not a data type",
                "`record { … }` is checked against `List ?0`, which is not a record type",
                "`vin` builds an element of a V type, but the expected type is not one (where the context makes the r of a `V r A B e` equal to 0 that type IS A, and where it makes it 1, B: there, write the element of A or of B directly, without `vin`): the expected type is `List ?0`",
                "`vproj` projects from an element of a V type, but this has type `List ?0`",
                "`zero`, a constructor of `ℕ`, is checked against `Type ?ℓ0`, which is not a data type",
                "`◌∷◌` used as a function: the place the section leaves open takes a `List ?0`, but the expected type binds a `Bool` at that position",
                "`◌∷◌` used as a function: the place the section leaves open takes a `List ?0`, but the expected type binds a `Bool` at that position",
                "`◌∷◌` used as a function: the place the section leaves open takes a `List ℕ`, but the expected type binds a `Bool` at that position",
                "a cofibration is expected, but this has type `List ?0`",
                "a hole" => "the hole at",
                "a tuple is checked against `List ?0`, which is not a `×` type",
                "a tuple is checked against `Two ?1 ?0`, which is not a `×` type",
                "a tuple pattern takes apart a `×` type, but this binds a `List ?0`",
                "abbrev id : (A : Type 0) → A → A\nid A x = x\n",
                "abbrev t : (A : Type 0) (i : 𝕀) (u : [ i = 0 ] → A) → [ {} ] → A\nt A i u = u\n",
                "abbrev t : (i : 𝕀) → [ i = 0 ] → {}N\nt i = [ i = 0 ↦ {}z ]",
                "abbrev t : N → N\nt (s {}) = z\nt y = y\n",
                "abbrev t : N\nt = {}z",
                "abbrev t : N\nt = {}z",
                "abbrev T : Type 0\nT = ({} : N) → N",
                "abbrev T : Type 0\nT = {} → N",
                "abbrev t : {}N\nt = {}z",
                "aHole",
                "an interval variable is expected, but this has type `List ?0`",
                "anyList in let T = ℕ [ x = 0",
                "anyList in let T = ℕ [ x ↦",
                "anyList zero",
                "anyList zero",
                "anyList.0",
                "anyList.unbox",
                "anyList\nnotAType = zero",
                "as printed, the two indices differ only where one has `(suc zero)` (the constructor's), right after `suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc`, and the other has `zero` (the expected type's): this `mk` lands at index `{THIRTEEN}` (position 2) but the expected type `{F} zero ({TWELVE})` has `{TWELVE}` there"
                "as printed, the two sides differ only where one has `(suc zero)` (left), right after `{F} (suc (suc zero))`, and the other has `zero` (right): `{F} (suc (suc zero)) (suc zero)` ≟ `{F} (suc (suc zero)) zero`: does not hold (this comparison"
                "as printed, the two types differ only where one has `(suc n)` (expected), right after `{F} (suc (suc n))`, and the other has `n` (found): expected type `{F} (suc (suc n)) (suc n)`, but this has type `{F} (suc (suc n)) n`"
                "as printed, the two values differ only where one has `(suc zero)` (found), right after `suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc`, and the other has `zero` (required): on the face `i = 0` this λ's body is `{THIRTEEN}`, but the extension (path) type requires `{TWELVE}` there"
                "data D : Type 0 where\n  c : s{} → D\n\nabbrev t : N\nt = z\n",
                "expected a type, but `anyList {A = ?0}` has type `List ?0`",
                "expected a type, but `lenOf {A = ?0} (anyList {A = ?0})` has type `ℕ`",
                "expected a type, but `wrapOf {A = List ?1} nil` has type `ℕ`",
                "fiveShown",
                "infixr 5 ◌∷◌\ndata List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\n\nabbrev t : List N\nt = {}[]\n",
                "infixr 9 ¬◌\nabbrev ¬◌ : N → N\n¬ x = x\n\nabbrev t : N\nt = {}z\n",
                "insideSolution",
                "inTextOrder",
                "inTextOrder",
                "keepI (pair true)",
                "lamNotFunction",
                "len (vin 0 zero zero)",
                "len (◌∷ [])",
                "lenOf anyList\ntermOnly = zero",
                "lenℓ (◌∷ [])",
                "levelOnly",
                "lineOf (pair true zero)",
                "lineOfFive five",
                "mod _ (x : Undefined) where {}data U : Type 0 where\n\nt : N\nt = z\n",
                "mod _ where ".repeat(n)
                "mod _ where ".repeat(n)
                "N → ".repeat(n),
                "N → ".repeat(n),
                "nil\ninsideSolution = zero",
                "no argument can be matched first here: at argument {k} clause 1 has a constructor and clause 2 has a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type)"
                "no report for {n}: {:?}",
                "noMetavariable",
                "notACofibration",
                "notAFunction",
                "notAnInterval",
                "notAProduct",
                "notARecord",
                "notAType",
                "notData",
                "oneDimension",
                "onList (λ (x , y). x)",
                "onListFn (◌+ zero)",
                "onPair (λ (x , y , z). x)",
                "openField (◌∷ [])",
                "openPlace",
                "openPlaceField",
                "pathField",
                "pathFn meridL",
                "pathTwo merid",
                "patternNotProduct",
                "pointField",
                "pointFn mk",
                "pointOnFlexLine",
                "pointOnLine",
                "qualified by the module that declared it"
                "recordNotRecord",
                "same : (g : Unit → ℕ)",
                "second (pair true true)",
                "sectionPlace",
                "solvedByThen",
                "squareOf (merid true)",
                "termOnly",
                "termThenLevel",
                "the implicit argument {A} of `wantsListℓ`",
                "the level argument {ℓ} of `wantsListℓ`",
                "this is applied to an argument but has type `List ?0`, which is not a function or extension (path) type — this call writes 1 explicit argument more than `anyList` takes",
                "this section leaves 1 argument place(s) open, so it denotes a function of 1 argument(s), but the type it is checked against is `List ?0`, which binds 0 argument(s) before the data type",
                "this section leaves 1 argument place(s) open, so it denotes a function of 1 argument(s), but the type it is checked against is `List {?ℓ1} ?0`, which binds 0 argument(s) before the data type",
                "this section of `◌+◌` takes a `ℕ` at the place it leaves open, but the type it is checked against binds a `List ?0` for it",
                "this section of `◌⊕◌` takes a `List ?1` at the place it leaves open, but the type it is checked against binds a `Pair ?0 ?0` for it",
                "this tube in a constructor's face has a cofibration that can never hold here (it reads `{reads}`), so it is not checked or used: the face is read without the tube. To be rid of this note, remove the tube, or correct its cofibration"
                "this tuple pattern has 3 components, but `ℕ × ?0` has 2",
                "this λ binds 1 of the 2 dimensions of the extension type `(i j : 𝕀) → ?0 n [ ]` it is checked against, whose elements abstract all 2 at once",
                "this λ is checked against `List ?0`, which is not a function or extension (path) type",
                "this λ is checked against `List ?0`, which is not a function type",
                "this λ is checked against `List ℕ`, which is not a function or extension (path) type",
                "tooManyBinders",
                "tooManyComponents",
                "tupleForRecord",
                "tupleLamNotFunction",
                "tupleNotProduct",
                "two equal closed calls were unfolded after the blank beside them was solved: {steps} steps"
                "twoTypes",
                "vinAgainstList",
                "vprojFromList",
                "wantsBox (zero , zero)",
                "wantsList (record { unbox = zero })",
                "wantsList (zero , zero)",
                "wantsList (λ (x , y). x)",
                "wantsList (λ x. x)",
                "wantsSquare (λ i. n)",
                "wantsTwo (zero , zero)",
                "wantsType zero",
                "with the contents in place not everything is checked yet: these wait for a hole outside them: `w (loop i) (pt n) zero = ?wz`, "
                "z ∷ ".repeat(n)
                "{:?}",
                "{block}"
                "{fixture}: `{}` {:?}",
                "{m} / {level}"
                "{name} not admitted ({e}): {:?}",
                "{n}: {first} / {l}:{c}"
                "{stands} that can never hold here ({reads}), so it is not checked or used: {becomes}. To be rid of this note, {remedy}"
                "{}: {:?} {v:?}",
                "{}data U : Type 0 where\n\nabbrev t : N\nt = z\n",
                "¬ ".repeat(n)
                "◌⊕ nil)",
                && found.contains(&format!(" must be a type in `Type ({l} + 1)`, but the one found for it is in `Type 0`, where `{l}` is the level argument {{ℓ}} of `{head}` (introduced at ")),
                && m.contains(&format!("; give it as `{head} {{{binder} = …}}`")),
                && matches!(
                && said.contains("write it escaped")
                && said.contains(&format!(": `«{word}»`")),
                &format!("same : {binders}(g : Unit → ℕ)"),
                &format!("w (loop i) (seg n j) (suc k) = {{! {contents} !}}"),
                ("?ℓ1", true)
                (0..n)
                (c.stopped.clone(), verdicts(&c))
                (c.stopped.clone(), verdicts(&c))
                (c.stopped.clone(), verdicts(&c))
                (d.name.clone(), d.status, d.steps.elaboration, goals)
                (d.status == Status::Admitted).then(|| held_data(c, n)),
                (level.shown_as.as_str(), level.solved_to.is_none()),
                (name.as_str(), describe.as_str())
                (start.elapsed(), goal)
                )
                ))
                );
                );
                );
                );
                );
                );
                );
                );
                );
                ..
                ..row("f")
                ..row(name)
                .any(|e| e.message.finding().contains(needle)),
                .any(|v| v.0 == who && v.1 != Status::Admitted && !limit(&v.2)),
                .chain(goals)
                .collect()
                .collect();
                .collect();
                .collect::<Vec<_>>()
                .collect::<Vec<_>>(),
                .collect::<Vec<_>>(),
                .contains(" — here `?0` is the hole at 15:21, `?1` is the hole at 16:24"),
                .contains(" — here `?0` is the hole at 22:21, `?1` is the hole at 23:24"),
                .contains(", but the earlier tube on `k = 0` is `p j")
                .contains("a `mutual` block unfolds as a whole, so `abbrev` stands on the block")),
                .contains("share one parameter telescope")
                .contains(&format!("but this has type `{got}`")),
                .count(),
                .decls
                .expect("declared")
                .filter(|d| d.name.is_empty())
                .find(|d| d.name == n)
                .finding()
                .finding()
                .finding()
                .finding()
                .finding()
                .first()
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
                .flat_map(|d| {
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .join("\n")
                .map(|e| e.message.finding())
                .map(|k| (k.name.to_string(), k.sort))
                .map(|s| s.name.to_string())
                .matches("was given its value when the text at")
                .message
                .status
                .unwrap_or_default(),
                // (the application's text, which begins at its head)
                ],
                ],
                ],
                ],
                ],
                abbrev ◌>>◌ : Type 0 → Type 0 → Type 0\n◌>>◌ a b = a\n\nt : Type 0 → Type 0\nt A = do\n  if A then do\n    A\n  else A\n";
                assert!(
                assert!(
                assert!(
                assert!(
                assert!(ok, "{shape} {n}: {v:?}");
                assert!(spent < 100, "{name}: {spent}")
                assert_eq!(
                assert_eq!(refused, Some(want));
                back: false,
                c.decls.iter().find(|d| d.name == name)
                c.decls.iter().map(|d| (d.name.clone(), d.status)).collect();
                c.normal_form(n).expect("admitted"),
                c.normal_form(n).expect("admitted"),
                c.ty(n).expect("admitted"),
                c.ty(n).expect("admitted"),
                crate::elab::error::Related::Introduced { name, .. } => name.clone(),
                crate::elab::error::Related::Introduced { name, describe, .. } => {
                crate::elab::error::Related::Introduced { name, describe, at } => {
                crate::elab::error::Related::Introduced { name, describe, at } => {
                crate::message::antt_syntax::the_commands_flags(&e.message),
                crate::session::CheckOptions::under(limits.with_stack(stack)),
                d => d,
                d.errors
                d.errors
                d.errors.first().map(|e| e.kind.clone()),
                d.errors.first().map(|e| e.kind.name()),
                d.errors.len(),
                d.name,
                d.name,
                d.name.clone(),
                d.notes.first().map(|(_, m)| m.clone()),
                d.status,
                d.status,
                d.status,
                d.status,
                d.status,
                d.status,
                d.steps
                d.steps.elaboration + d.steps.kernel
                d.steps.elaboration + d.steps.kernel < 5_000,
                data At : {n : ℕ} → F n → Type 0 where\n\n";
                decls
                e.kind == EK::ResourceLimit && e.message.finding().contains("4 MiB of stack")
                e.kind.name(),
                e.message.raising().collect::<Vec<_>>(),
                e.words().into_owned(),
                edit,
                EK::ConstructorOfWrongType,
                EK::ConstructorOfWrongType,
                EK::ExpectedFunctionType,
                EK::ExpectedFunctionType,
                EK::ExpectedFunctionType,
                EK::ExpectedFunctionType,
                EK::ExpectedFunctionType,
                EK::ExpectedFunctionType,
                EK::ExpectedFunctionType,
                EK::ExpectedRecord,
                EK::ExpectedRecord,
                EK::ExpectedRecord,
                EK::ExpectedRecord,
                EK::ExpectedRecord,
                EK::ExpectedRecord,
                EK::ExpectedRecord,
                EK::ExpectedType,
                EK::ExpectedType,
                EK::ExpectedType,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                EK::TypeMismatch,
                file: crate::scope::FileId(0),
                first.ends_with(&format!("(introduced at {l}:{c})"))
                format!("abbrev t : (i j : 𝕀) → [ (i = 0) ∨ (j = 0) ] → ℕ\nt i j = [ {faces} ]")
                from + src[from..].find(at).unwrap(),
                home: Some("M.".into()),
                if at(*placeholder).starts_with(&format!("{}–", under("probed", 1)))
                index.get("f"),
                intersected,
                kind: e.kind,
                let (ok, v) = check(&src);
                let (ty, nest) = (
                let _ = table.get(g);
                let c = crate::session::check_file_with(
                let c = crate::session::check_file_with(
                let c = crate::session::check_file_with(
                let d = c.decls.iter().find(|d| d.name == n).expect("declared");
                let goal = with(&s, |c| {
                let goals: Vec<String> = shown.map(|s| s.glued.clone()).collect();
                let name = x.into();
                let refused = with(&src, |c| verdicts(c).pop());
                let shown = d.goals.iter().filter_map(|g| g.goal.as_ref());
                let src = src.clone();
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let start = super::OnCpu::start();
                let started = super::OnCpu::start();
                let started = super::OnCpu::start();
                let took = started.elapsed();
                let took = started.elapsed();
                let want = ("t".to_string(), Status::Rejected, Some(refusal.clone()));
                level.starts_with("the level argument {ℓ} of `app4` (`?ℓ1`, introduced at ")
                match shape {
                member: f,
                name: e.name.clone(),
                names(" ", &|i| format!("y{i}"))
                names(" → ", &|i| format!("(y{i} : N)"))
                names("", &|i| format!(
                names("", &|i| format!("let y{i} : N = z in "))
                names("", &|i| format!("λ y{i}. "))
                names("", &|i| format!("λ y{i}. "))
                None,
                notes_on(&text, &c.decls, n),
                one,
                other => panic!("{n}: {other:?}"),
                other => panic!("{n}: {other:?}"),
                other => panic!("{other:?}"),
                other => panic!("{other:?}"),
                other,
                panic!("one hole: {:?}", d.goals)
                panic!("{decided:?}")
                panic!("{edit:?}")
                panic!("{rest:?}")
                panic!("{shown:?}")
                panic!("{stand_for:?}")
                passes: Default::default(),
                s.start as usize,
                seen_also_by,
                seg[1],
                site: e.site,
                span: crate::span::Span::default(),
                stand_for,
                Status::Admitted,
                Status::Admitted,
                steps < 5_000,
                stops = n
                subject,
                t.an_open_line_brought("o"),
                t.an_open_line_brought("p"),
                t.bound_in_the_group("x"),
                t.filled(f).is_some(),
                t.filled(g).is_some(),
                t.find_row(|row| row.name == "g").is_some(),
                t.header_says(APart, "h"),
                t.header_says(Brings, "g"),
                t.header_says(Brings, "h◌"),
                t.header_says(Brings, "u"),
                t.lookup(globals, "M.g").is_some(),
                t.name_taken(globals, "M.f"),
                t.name_taken(globals, "M.g"),
                t.row_of_definition(late).is_some(),
                telescope,
                took
                took
                vec![
                vec![
                vec![
                vec![
                vec![
                vec!["a hole"],
                vec!["a part of the implicit argument {A} of `wrapOf`"],
                vec!["i = 0"; n].join(" ∨ ")
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `anyList`"],
                vec!["the implicit argument {A} of `len`"],
                vec!["the implicit argument {A} of `len`"],
                vec!["the implicit argument {A} of `lenOf`"],
                vec!["the implicit argument {A} of `lineOf`"],
                vec!["the implicit argument {A} of `onList`"],
                vec!["the implicit argument {A} of `onListFn`"],
                vec!["the implicit argument {A} of `onPair`"],
                vec!["the implicit argument {A} of `openField`"],
                vec!["the implicit argument {A} of `pathFn`"],
                vec!["the implicit argument {A} of `pointFn`"],
                vec!["the implicit argument {A} of `wantsBox`"],
                vec!["the implicit argument {A} of `wantsList`"],
                vec!["the implicit argument {A} of `wantsList`"],
                vec!["the implicit argument {A} of `wantsList`"],
                vec!["the implicit argument {A} of `wantsList`"],
                vec!["the implicit argument {A} of `wantsSquare`"],
                vec!["the implicit argument {B} of `second`"],
                vec!["the implicit argument {B} of `squareOf`"],
                vec!["the implicit argument {T} of `keepI`"],
                vec!["the level argument {ℓ} of `wantsType`"],
                vec![],
                vec![],
                vec![None, Some(crate::ast::ImplicitBinder { name, instance })]
                | Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit))
                | Some(EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit))
                }
                }
                }
                }
                })
                });
               abbrev Inv : N → N → Type 0\nInv n i = Le (s i) n\n\n";
               record Owed : Type 0 where\n  add-1 : (a : N) → Le a a → Le a (s a)\n\nT : Type 0\nT = N → N\n\n";
             abbrev wrong : F {same}zero → F {same}(suc zero)\nwrong x = x\n"
             let h : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → {ty} = {term} in\n  let y : (i : 𝕀) → F (b i) = x in zero\n"
             off {{κ}} : Type (κ + 16777000) → Type κ → ℕ\noff A B = zero\n\ng : ℕ\ng = {all}{chain}{rest}\n"
             t i j = [ i = 0 ↦ zero | j = 0 ↦ ? ]",
             t i j = [ i = 0 ↦ λ n. n | j = 0 ↦ λ n. ? ]",
             t i j = com 0 1 (l. ℕ) zero [ i = 0 ↦ k. zero | j = 0 ↦ k. ? ]",
             t i j = hcom 0 1 zero [ i = 0 ↦ k. zero | j = 0 ↦ k. ? ]",
             t i j = ℕ [ i = 0 ↦ zero | j = 0 ↦ ? ]",
            !admitted
            " (at `j = 0`), but the cap is `tb` there — an `hcom`'s tubes must start at the cap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit field {A} of constructor `ta` (introduced at ",
            " (at `j = 0`), but the cap is `tb` there — an `hcom`'s tubes must start at the cap — here `?0` is the implicit field {A} of constructor `ta` (introduced at ",
            " must be a type in `Type (?ℓ0 + 1)`, but the one found for it is in `Type 0`, where `?ℓ0` is the level argument {{ℓ}} of `appU` (introduced at {l}:{c}) — expected type"
            " there — an `hcom`'s tubes must agree where they overlap (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit field {A} of constructor `ta` (introduced at ",
            " there — an `hcom`'s tubes must agree where they overlap — here `?0` is the implicit field {A} of constructor `ta` (introduced at ",
            " — here ",
            " — the `_` at {} was given its value when the text at {} was checked",
            " — the universe levels `?ℓ0 + 1` and `0` cannot be made equal, where `?ℓ0` is the level argument {{ℓ}} of `U` (introduced at {l}:{c})"
            "" => assert_eq!(shown, None, "{block}"),
            "",
            "",
            "",
            "",
            "",
            "",
            "([ i = 1 ] → F (b i)) → F (b i)",
            "(A [ i = 0 ↦ ",
            "(n : N) → Inv n z",
            "(n : N) → Le (s z) n",
            "(suc ".repeat(depth),
            "(x : ",
            "(zero, (suc zero, zero))",
            "(zero, suc zero, zero)",
            "(λ _. ℕ) ?",
            ")".repeat(depth)
            ")".repeat(depth)
            "../../../../fixtures/surface/accept/core/ALevelsSolutionRenewsTheBudgetOfAttempts.antt"
            "../../../../fixtures/surface/accept/core/ASolutionRenewsTheBudgetOfAttempts.antt"
            "; `--memory-limit SIZE` sets the memory limit",
            "; `--step-limit N` sets the step limit",
            "; give it as `two {Res = …}`, or write a type for `r`, whose type is this same undetermined one (`λ (r : …). …` where a λ binds it, or `let r : … = r in …`), or put the numeral under a typed `let`"
            "; the two sides as the solver recorded them) — the `_` at {} was given its value when the text at {} was checked; the `_` at {} was given its value when the text at {} was checked",
            "?",
            "?",
            "?",
            "?",
            "?forgotten".to_string(),
            "[ ]",
            "[ ]",
            "[ ]",
            "[ i = 0 ↦ F (b 1) | j = 0 ↦ F (b i) ]",
            "[ i = 0 ↦ F zero | j = 0 ↦ F (suc (b i)) ]",
            "[ i = 0 ↦ true ]",
            "[needs a calm machine] {shape}: depth {n} took {small:?} but depth {} took {large:?} — more than 10×, so not linear",
            "[needs a calm machine] {}: 20,000 components took {large:?} against {small:?} for 5,000: not linear",
            "\
            "\nabbrev back-{n} : {ty}\nback-{n} = {nf}\nabbrev same-{n} : Eq ({ty}) back-{n} {n}\nsame-{n} = λ i. {n}\n"
            "_",
            "`, but its type `… [ i = 0 ↦ … ]` requires `tb` there (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?1` is the implicit argument {A} of `KA` (introduced at ",
            "`, but the extension (path) type requires `f tb` there (decided only once a metavariable the comparison depended on was solved; the comparison was made at this position) — here `?0` is the implicit field {A} of constructor `ta` (introduced at ",
            "`2 ⊔ ?ℓ0` ≟ `1`: these universe levels cannot be made equal, where `?ℓ0` is the level argument {{ℓ}} of `mk` (introduced at {}){late}",
            "`abbrev` goes on a signature",
            "`comLine` took the kernel {steps} steps (1,024 when this was set): is what the tube's face kills typed again?"
            "`elim [ … ]` without a scrutinee is a function of the value it matches, but the type expected here is not yet determined: it waits for `?0`",
            "`elim … as` needs a scrutinee of a data type, but this one has a type not yet determined here",
            "`List ?0` ≟ `ℕ`: does not hold (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration; the two sides as the solver recorded them) — here `?0` is the implicit argument {A} of `allNil` (introduced at ",
            "`Listℓ {{?ℓ0 + 1}} (Type ?ℓ0)` ≟ `ℕ`: does not hold{late} — here "
            "`Listℓ {{?ℓ0}} ?0` ≟ `ℕ`: does not hold{late} — here "
            "`unfoldable` goes on a signature",
            "`vin` builds an element of a V type, but the type expected here is not yet determined — it depends on ?0 (the implicit argument {A} of `app`)",
            "`vproj` projects from an element of a V type, but this has a type not yet determined here",
            "`zero` is not a constructor of `Box ?0`: it is a constructor of `ℕ` — here `?0` is the implicit argument {A} of `wantsBox` (introduced at ",
            "a cofibration is expected, but this variable's type is not yet determined (it waits on ?0 (the implicit argument {A} of `HEAD`)) and, whatever that becomes, is a type in some `Type ℓ`, never `𝔽`: a λ binds a cofibration variable only where `(φ : 𝔽) → …` is expected",
            "a constructor takes no level arguments",
            "a definition has one `unfolding` line",
            "a dimension (`0`, `1` or an interval variable) is expected, but this variable's type is not yet determined (it waits on ?0 (the implicit argument {A} of `HEAD`)) and, whatever that becomes, is a type in some `Type ℓ`, never `𝕀`: a λ binds an interval variable only where `(i : 𝕀) → …` or a path (extension) type is expected",
            "a tuple is checked against `List {?ℓ1} ?0`, which is not a `×` type",
            "a tuple pattern takes apart a `×` type, but this binds a `ℕ`",
            "A",
            "A",
            "abbrev f : N × N → N\nf p = let («in» , b) = p in «in»\n",
            "abbrev f : N → N\nf n = elim n [ z ↦ z | s «com» ↦ «com» ]\n",
            "abbrev mutual
            "abbrev t : (A : Type 0) (a : A) (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → [ i = 1 ] → (A [ i = 0 ↦ 𝕀 𝕀 ])\nt A a i = [ i = 1 ↦ a | i = 0 ↦ [ ] ]\n",
            "abbrev t : (A : Type 0) (a : A) → A\nt A a = hcom 0 1 a [ 0 = 1 ↦ z. 𝕀 ]\n",
            "abbrev t : (A : Type 0) [ 0 = 1 ] (x : [ ]) → 𝕀 𝕀\nt A = [ ]\n",
            "abbrev t : (A : Type 0) → A → [ 0 = 1 ] → [ ]\nt = λ A x y z. [ ]\n",
            "abbrev t : (B : Type 0) → Type 0\nt B = V 1 [ ] B (λ x. x x x 𝕀)\n",
            "abbrev t : (i j : 𝕀) → [ (i = 0) ∨ (j = 0) ] → ℕ → ℕ\n\
            "abbrev t : (i j : 𝕀) → [ (i = 0) ∨ (j = 0) ] → ℕ\n\
            "abbrev t : (i j : 𝕀) → Type 0\n\
            "abbrev t : (i j : 𝕀) → ℕ\n\
            "abbrev t : (i j : 𝕀) → ℕ\n\
            "abbrev t : (u : [ 0 = 1 ] → [ ]) → [ 0 = 1 ] → [ ]\nt u = u\n",
            "abbrev t : [ 0 = 1 ] → [ ]\nt x y z = [ ]\n",
            "abbrev {w} : Type 1\n{w} = Type 0\nabbrev uses : ({w} : Type 1) → Type 1\nuses = λ {w}. {w}\n"
            "an `hcom`'s tubes must start at the cap — the `_` at {} was given its value when the text at {} was checked",
            "an `unfolding` line stands directly under the signature",
            "an `unfolding` line stands directly under the signature",
            "an interval variable is expected, but this variable's type is not yet determined (it waits on ?0 (the implicit argument {A} of `HEAD`)) and, whatever that becomes, is a type in some `Type ℓ`, never `𝕀`: a λ binds an interval variable only where `(i : 𝕀) → …` or a path (extension) type is expected",
            "annotated",
            "app",
            "app",
            "app",
            "app",
            "app1",
            "app2",
            "apppat" => format!(
            "arrow" => format!("abbrev T : Type 0\nT = {}N", "N → ".repeat(n)),
            "as printed, the two types first differ where one has `two` (expected), right after `{F} (plus`, and the other has `n` (found); computed as far as they go, the two types differ only where one has `suc (suc n)` (expected) and the other has `plus n 2` (found): expected type `{F} (plus two n)`, but this has type `{F} (plus n two)`",
            "as",
            "as-cofibration",
            "as-dimension",
            "B (",
            "B",
            "Bool → Box",
            "Bool → Box",
            "Bool",
            "BoundaryMismatch",
            "Box",
            "Box",
            "built",
            "cof" => format!(
            "com",
            "computed as far as they go, the two indices are `1` (the constructor's) and `0` (the expected type's): this `refl` lands at index `konst (suc (suc",
            "computed as far as they go, the two indices are `plus n 0` (the constructor's) and `n` (the expected type's): this `refl` lands at index `plus n 0` (position 1) but the expected type `Eq ℕ (plus n 0) n` has `n` there",
            "computed as far as they go, the two values are `n` (found) and `plus n 0` (required): on the face `i = 0` this term is `n`, but its type `… [ i = 0 ↦ … ]` requires `plus n 0` there",
            "computed as far as they go, the two values are `n` (found) and `plus n 0` (required): on the face `i = 0` this λ's body is `n`, but the extension (path) type requires `plus n 0` there",
            "cons" => format!(
            "control" => assert!(spent > 150, "{name}: {spent}"),
            "ctorapp" => format!(
            "cut-side",
            "data D : Type 0 where\n  «in» : D\nabbrev d : D\nd = «in»\n",
            "data L : Type 0 where\n  nil : L\n  cons : L → L → L\n",
            "data W : Type 0 where\n  leaf : W\n  sq : (i j : 𝕀) → W [ i = 0 ↦ hcom 0 1 leaf [ i = 1 ↦ z. leaf leaf ] ]\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  {OTHER} : ℕ\n\ndata F : {arrows}Type 0 where\n  mk : F {same}zero\n\n\
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev before : ℕ\nbefore = zero\nabbrev deep : ℕ\ndeep = {}zero{}\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev f : ℕ → ℕ\nf {}x{} = x\nf y = y\n",
            "decidedLate",
            "delete those binders and write `[ ]` for the body",
            "delete those patterns and write `[ ]` for the body",
            "do\n  box zero\n  (x : Bool) ← box zero\n  box zero",
            "do\n  box zero\n  y ← do\n    x ← box zero\n    box x\n  box y",
            "elim {scrutinee} as {motives}"
            "elim-there",
            "expected type `Same n (suc n)`, but this has type `Same n n`",
            "expected type `Vec (Vec ℕ 2) 1`, but this has type `Vec (Vec ℕ 1) 1` — the `_` at "
            "expected type `Vec ℕ 1`, but this has type `Vec ℕ 2` — the `_` at {} was given its value when the text at {} was checked",
            "f a {A = B} {A = C} b zero = zero\nf a b (suc n) = n",
            "f {A} a zero = a\nf {A} {A = B} a (suc n) = a",
            "f {A} a zero {A = B} = a\nf {A} a (suc n) = a",
            "f {A} {A = B} a b zero = zero\nf a b (suc n) = n",
            "f",
            "face" => format!(
            "face",
            "face",
            "from Prim use Unit as «in»\nabbrev pub u : Type 0\nu = «in»\n",
            "g : ℕ → ℕ\nabbrev g zero = zero\ng (suc n) = n\n",
            "g : ℕ → ℕ\ng zero = zero\nunfolding f\ng (suc n) = n\n",
            "g : ℕ → ℕ\nunfoldable g zero = zero\ng (suc n) = n\n",
            "g",
            "g",
            "g",
            "g",
            "globals" => format!(
            "group" => format!(
            "h : ℕ\nh = f\n\ng : Path ℕ h zero\nunfolding f\nunfolding h\ng = λ _. zero\n",
            "h",
            "hcom 0 1 leaf [ ",
            "hole",
            "i = 1",
            "in",
            "in",
            "in",
            "in-a-face",
            "index",
            "infixl 6 ◌+◌\nabbrev ◌+◌ : (A : Type 0) → A → A\nA + a = a\n\nabbrev t : (A : Type 0) → [ 0 = 1 ] → [ ]\nt = (◌+ 𝕀)\n",
            "inFo",
            "inWhere",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "it reads `0 = 1`",
            "lam" => format!(
            "late",
            "late",
            "late-overlap",
            "late-path-face",
            "late-subtype-face",
            "late-tube",
            "later" | "path" | "case" => {
            "let T = ℕ × elim n [ suc m ↦ One | zero ↦ ℕ ] in n".to_string(),
            "let T = ℕ × elim n [ suc m ↦ ℕ | zero ↦ One ] in n".to_string(),
            "let T = ℕ × elim n [ zero ↦ ℕ | suc m ↦ Type 0 ] in n".to_string(),
            "let" => format!(
            "looking ahead: {test} steps; not looking ahead: {control}"
            "lvlplus" => format!("abbrev t : Type 1\nt = Type (0{})\n", " + 0".repeat(n)),
            "mod _ (A : Type 0) where
            "mod _ (A B : Type 0) where
            "mode",
            "mods" => format!(
            "must be one term over the variables in scope there",
            "needs this system defined wherever `i = 0` holds; give it faces that cover `i = 0`"
            "none of them holds on all of `i = 1`, nor on all of `j = 0`; add a face for each"
            "occ",
            "one empty system `[ ]` stands for everything after that hypothesis",
            "only",
            "overlap",
            "overlap",
            "P : Type 0 → Type 0\nP x = x\nrecord A : Type 1 where\n  T : Type 0\nrecord B : Type 1 where\n  a : A\n  open a use *\n  t : {open}T{close}\n"
            "pi" => format!(
            "prefix" => format!(
            "r : (i : 𝕀) → N [ i = 0 ↦ z | i = 1 ↦ z ]\nr = λ i j. z\n",
            "r : N → N\nr = λ a (b , c). a\n",
            "r : N → N\nr = λ a (b c : N). a\n",
            "r : N → T\nr = λ a b. b\n",
            "r : N\nr = λ a. a\n",
            "r : Owed\nr = record { add-1 = λ a small fits. fits }\n",
            "r : {a b : N} → Le a b → N\nr = λ {b} x y. b\n",
            "r = let p = some zero zero in zero\n",
            "r = let p = vcons {0} zero in zero\n",
            "r"
            "record R : Type 0 where\n  «as» : N\nabbrev r : R → N\nr x = x.«as»\n",
            "remove the tube, or correct its cofibration",
            "same" | "settled" | "general" | "at-big" | "by-λ" | "solved" => {
            "same-parts",
            "scoped",
            "sF",
            "sF",
            "skipmods" => format!(
            "slow-side",
            "sT",
            "sT",
            "sT",
            "startAtR",
            "stuck",
            "subtype",
            "suc (".repeat(depth),
            "suc zero",
            "t : (φ : 𝔽) → ([ {}φ ] → Type 0) → Type 1\nt φ p = Type 0\n",
            "t = (",
            "t u = ",
            "t x y z = ",
            "termThenLevel",
            "the `_` at {} was given its value when the text at {} was checked",
            "the empty system `[ ]` stands for it and for the clause's patterns after that hypothesis",
            "the empty system `[ ]` stands for it and for the λ's binders after that hypothesis",
            "the face is read without the tube",
            "the implicit argument {A} of `atZero`",
            "the implicit argument {A} of `k`",
            "the type expected here has a hypothesis `[φ]`; after it this operator section stands under `φ`, a hypothesis",
            "this `refl` lands at index `plus n (?0 n)` (position 1) but",
            "this `vin` is written at the dimension `k`, but the type expected here is `V j …`"
            "this `vproj` is written at the dimension `k`, but the element it projects from has type `V j …`"
            "this `zero-le` lands at index `0` (position 1) but the expected type `Inv n 0`, which is `Le 1 n`, has `1` there",
            "this `zero-le` lands at index `0` (position 1) but the expected type `Le 1 n` has `1` there",
            "this binder is annotated `Pair ℕ ℕ` but the function's domain at this binder is `ℕ`"
            "this binder is annotated `ℕ` but the function's domain at this binder is `Box ?0` — here `?0` is the implicit argument {A} of `onBox` (introduced at ",
            "this is expected at a partial type `[φ] → …`, so it stands under `φ`, a hypothesis",
            "this parameter of `F` has type `ℕ` where `T`'s at the same position has `Type 0`"
            "this part of a V form stands under `r = 0`, where `r` is the form's dimension, a face",
            "this tube in a constructor's face has a cofibration",
            "this λ has 2 binders, but its type has room for only 1: at `j` the type is `N`, which is not a function or extension (path) type",
            "this λ has 2 binders, but its type has room for only 1: at its tuple pattern the type is `N`, which is not a function type",
            "this λ has 3 binders, but its type has room for only 1: at `b` the type is `N`, which is not a function or extension (path) type",
            "this λ has 3 binders, but its type has room for only 2: at `fits` the type is `Le a (s a)`, which is not a function or extension (path) type",
            "this λ has 3 binders, but its type has room for only 2: at `y` the type is `N`, which is not a function or extension (path) type",
            "this λ is checked against `N`, which is not a function or extension (path) type",
            "this λ is checked against a type not yet determined here",
            "too many arguments for constructor `some`",
            "tube",
            "tuple-pattern-λ",
            "Type 0",
            "Type 0",
            "u",
            "under-elim-as",
            "under-vproj",
            "unfolding f\ng : ℕ\ng = zero\n",
            "Vec Bool (suc m)",
            "Vec ℕ a",
            "Vec ℕ k"
            "Vec ℕ n",
            "Vec ℕ n",
            "vin-there",
            "wantsListℓ (zero , zero)",
            "what the two indices compute to is not shown, because one could not be computed (the constructor's: computing it took more than 200000 steps): this `refl` lands at index `suc (ack four four)` (position 1) but",
            "where `k = 0` this tube starts with `1` (at `j = 0`), but the cap is `0` there — a `com`'s tubes must start at the cap",
            "where `k = 0` this tube starts with `a'` (at `j = 0`), but the cap is `a` there — a `com`'s tubes must start at the cap (decided only once a metavariable",
            "where `k = 0` this tube starts with `a'` (at `j = 0`), but the cap is `a` there",
            "where `k = 0` this tube starts with `b` (at `j = 0`), but the cap is `a` there — a `com`'s tubes must start at the cap",
            "where `k = 0` this tube starts with `let x : V r A ⊤ e = vin r a' (e.0 a') in x` (at `j = r`), but the cap is `let x : V r A ⊤ e = vin r a (e.0 a) in x` there",
            "where `l = 0 ∧ k = 0` this tube is `p j`, but the earlier tube on `k = 0` is `0` there — a `com`'s tubes must agree where they overlap",
            "where `l = 0 ∧ k = 0` this tube is `w2 j",
            "where `l = 0` this tube starts with `a'` (at `j = 0`), but the cap is `a` there",
            "with `i = 1` assumed it reads `0 = 1`",
            "would have to contain itself",
            "write a λ instead of the section, with `[ ]` for its body from that hypothesis on",
            "write one `[ ]` for all of it, as in `[ φ ] → [ ]`",
            "write the line `unfolding T` under the signature, as its one such line: a trial run with it got past this refusal; this λ is checked against `T`, which is not a function or extension (path) type",
            "wrongCap",
            "wrongOverALine",
            "wrongOverlap",
            "x ← box zero",
            "x ← box zero",
            "y z. ",
            "z. ",
            "zero".to_string(),
            "{:?}",
            "{:?}",
            "{:?}",
            "{bad}: {d:?}"
            "{bare}\n{said}"
            "{clauses}: {message}"
            "{data}t : (g : 𝕀 → ℕ) → ((i : 𝕀) → F (g i)) → ℕ\nt g x =\n  let b : 𝕀 → ℕ = {value} in\n  \
            "{found}"
            "{message}"
            "{NAT}
            "{NAT}
            "{NAT}
            "{NAT}
            "{NAT}\ndata U {{κ}} : Type κ where\n  u : U\n\nsame {{κ}} : Type κ → Type κ → ℕ\nsame A B = zero\n\n\
            "{noted:?}"
            "{n}"
            "{n}"
            "{n}"
            "{n}"
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {:?}",
            "{n}: {kind:?}"
            "{n}: {m} / {place}"
            "{n}: {m} / {place}"
            "{n}: {m}"
            "{n}: {}",
            "{n}: {}",
            "{n}: {}",
            "{n}: {}",
            "{n}: {}",
            "{n}: {}",
            "{p:?}"
            "{pre}abbrev f : (n : ℕ) → Vec ℕ (two + n)\nf n = let m = two + n in ?\nabbrev g : (n : ℕ) → Vec ℕ n\ng n = ?\nabbrev p : (x : ℕ) → (i : 𝕀) → Vec ℕ (two + x)\np x i = ?\nabbrev pn : (i : 𝕀) → ℕ\npn i = ?\nabbrev idV : (k : ℕ) → Vec ℕ k → Vec ℕ k\nidV k xs = xs\nabbrev h : (n : ℕ) → Vec ℕ (two + n)\nh n = let v = two + n in idV v ?\n"
            "{pre}abbrev vlen : {{A : Type 0}} {{n : ℕ}} → Vec A n → ℕ\nvlen vnil = zero\nvlen (vcons x xs) = suc (vlen xs)\nabbrev r : ℕ\nr = let f = vcons in vlen (f zero vnil)\n"
            "{pre}mutual\n  data E : Type 0 where\n    ezero : E\n    esuc : O → E\n  data O : Type 0 where\n    osuc : E → O\nabbrev mutual\n  mE : E → Vec ℕ (two + zero)\n  mE ezero = ?\n  mE (esuc o) = vcons zero (vcons (mP o 0) vnil)\n  mP : O → (i : 𝕀) → ℕ [ ]\n  mP (osuc e) = λ i. hcom 0 1 zero [ (i = 0) ∨ (i = 1) ↦ j. ? ]\n"
            "{shape} ×60000 is an ordinary rejection: {vs:?}"
            "{shape} ×{n} is refused with ResourceLimit: {stopped:?} {vs:?}"
            "{sign}: {e}"
            "{src}
            "{src}"
            "{src}: {:?} / {:?}",
            "{src}: {others:?}"
            "{text}: {loose:?}"
            "{text}: {statuses:?}"
            "{TREE_AND_FOREST}a : (g : ℕ → Tree) (gᶠ : ℕ → Forest) (t : Tree) (f : Forest) → ℕ → ℕ\na g gᶠ t f m = (elim {scrutinee} as {motives} {cases}) m\n"
            "{TREE_AND_FOREST}a : (w : Tree → Tree) (t : Tree) → ℕ → ℕ\na w t m = (elim {scrutinee} as {rest}) m\n"
            "{v:?}"
            "{v:?}"
            "{}",
            "{}",
            "{}",
            "λ b. do box zero ; box do x ← box zero ; box x",
            "λ b. do\n  box zero\n  box do\n    x ← box zero\n    box x",
            "λ h r. h r.g",
            "λ i j u. mk (b i)",
            "λ k. (k zero).g",
            "λ p. p.1.g",
            "λ q. q (zero, suc zero)",
            "λ r. r.f r.g",
            "λ x. x x x 𝕀",
            "φ ∧ ".repeat(n)
            "— a `com`'s tubes must agree where they overlap",
            "— a `com`'s tubes must start at the cap",
            "— a `com`'s tubes must start at the cap",
            "— a `com`'s tubes must start at the cap",
            "ℕ × elim n [ zero ↦ One | suc m ↦ ℕ ]".to_string(),
            "ℕ × elim n [ zero ↦ ℕ | suc m ↦ Type 0 ]".to_string(),
            "ℕ",
            "ℕ",
            "ℕ",
            "◌+ 𝕀",
            "𝕀 𝕀",
            "𝕀",
            && !legend.contains("?ℓ1"),
            && !w.errors[0].message.finding().contains("coe"),
            && e.advice().is_some_and(|a| a.starts_with("write all 2 dimension patterns, or none and bind the dimensions on the right")),
            && e.message
            && e.message
            && e.message
            && e.message.finding().contains("), `?0` is the implicit argument {A} of `Tag` (introduced at "),
            && e.message.finding().contains("4 MiB of stack"),
            && e.message.finding().contains("extension type `(i j : 𝕀) → List (?0 i j) [ i = 0 ↦ nil ]` — here `?0` is the hole at "),
            && e.message.finding().ends_with('`')
            && e.message.finding().ends_with(late),
            && ending.contains(", `?0` is the hole at "),
            && legend.contains("), `?ℓ0` is the level argument {ℓ} of `allNilℓ` (introduced at "),
            && legend.contains("), `?ℓ0` is the level argument {ℓ} of `mk` (introduced at ")
            && m.contains("), `?ℓ0` is the level argument {ℓ} of `"),
            && m.ends_with(") must be a family of types in `Type 0`, but the one found for it is in `Type 1` — expected type `?1 n`, but this has type `Big`"),
            && message.ends_with(" was checked"),
            && message[said.len()..].starts_with(" — the `_` at ")
            && text.contains(" — here `?1` is the `_` written at "),
            && text.contains(", `?0` is the hole at "),
            && w.errors[0]
            && w.errors[0].message.finding().contains("this tube is `q ")
            &["i = 0 ↦ 0"],
            &["i = 0 ↦ 0"][..],
            &["i = 0 ↦ n"],
            &["k = 0 ↦ 0", "i = 0 ↦ 0"],
            &["k = 0 ↦ 0", "i = 0 ↦ 0"],
            &["𝕀 𝕀"]
            &[]
            &format!("{pre}abbrev r : ℕ\nr = let l = merid zero in zero\n"),
            &format!("{pre}abbrev r : ℕ\n{src}"),
            &mismatch,
            &mismatch,
            &mismatch,
            &mismatch,
            &src[at.start as usize..at.end as usize],
            &|t| _ = t.filled(f),
            &|t| _ = t.find_row(|row| row.name == "f"),
            &|t| _ = t.get(f),
            &|t| _ = t.kernel_of(f),
            &|t| _ = t.rhash(&globals, f),
            &|t| _ = t.row_of_definition(d),
            &|t| _ = t.stable_name(&globals, f),
            &|t| _ = t.whether_it_waits_or_not(f),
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
            ("late", [level]) => assert!(
            ("occ", [level]) => {
            ("scoped", []) => {}
            ("solved" | "illTyped", []) => {}
            (binder.spelled().to_string(), head.spelled().to_string())
            (c.decls.iter())
            (d.errors.first().expect("rejected").words()).into_owned()
            (d.errors.iter().map(|e| e.words().into_owned()))
            (d.errors[0].advice()).is_some_and(|a| a.starts_with("give it as `app {A = …}`")),
            (d.errors[0].words()).contains("the implicit argument {A} of `app`"),
            (d.status, d.errors.first().map(|e| e.kind.clone()), goals)
            (d.status, d.goals.len(), d.errors.len())
            (e.expected().as_deref(), e.actual().as_deref()),
            (e.message.finding(), e.kind.clone())
            (f.goals.iter()).any(|g| g.waiting.iter().any(|w| w.text == owed)),
            (f.status, loose)
            (format!("mk ({v}) nil"), format!("P i (List ℕ) ({t})"))
            (found, t.end_the_run())
            (loose, statuses)
            (other.1, other.2.clone()),
            (Some("ℕ"), None),
            (status, kind.as_str()),
            (Status::HasHoles, 1, 0),
            (Status::Rejected, "ResourceLimit"),
            (Status::Rejected, None),
            (Status::Rejected, Some(EK::NotYetSupported)),
            (steps("test"), steps("control"))
            (super::own("esuc"), 0),
            (super::own("ezero"), 0),
            (super::own("osuc"), 1)
            (text.to_string(), said.clone())
            (told.1, told.2.clone()),
            )
            )
            )
            )
            )
            )
            )
            )
            )
            )),
            )),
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
            + format!("{n} = let y = ").len();
            ..Default::default()
            ..Default::default()
            ..row("s")
            ..row(name)
            .2
            .any(|m| m
            .any(|m| m.starts_with("`n` is a local variable here")),
            .chain(c.decls.iter().flat_map(|d| &d.errors)))
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .contains("[ zero ↦ ?0 0 | suc w' ↦ ?1 0 w' ]")
            .contains("[ zero ↦ ?0 0 | suc w' ↦ ?1 0 w' ]")
            .contains("answers no implicit here"),
            .contains("is a function, and the type that is expected here, `ℕ`, is a data type"),
            .contains("not a constructor of"),
            .contains("on the face"),
            .contains("the implicit(s) here: `{n}`"),
            .contains(&format!("has type `{got}`, but `S¹` is expected")),
            .contains(&format!("must have type `{want}`"))
            .count();
            .datas()
            .datas()
            .decls
            .decls
            .errors
            .errors
            .expect("a data declaration"),
            .expect("a data declaration");
            .expect("a data declaration");
            .expect("a definition"),
            .expect("comLine");
            .expect("declared")
            .expect("declared")
            .expect("declared")
            .expect("declared")
            .expect("declared")
            .expect("no stack overflow, no stray panic")
            .expect("no stack overflow, no stray panic")
            .expect("shallow enough to print")
            .expect("shallow enough to print")
            .expect("three runs")
            .expect("three runs")
            .expect("three runs")
            .filter(|r| matches!(r, crate::elab::error::Related::Decided { .. }))
            .find(|(m, ..)| m == "implicitRequired")
            .find(|(m, ..)| m == n)
            .find(|d| d.name == "blocked")
            .find(|d| d.name == "comLine")
            .find(|d| d.name == "named")
            .find(|d| d.name == "sq")
            .find(|d| d.name == "torus")
            .find(|d| d.name == "wind")
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|d| d.name == n)
            .find(|e| e.kind == EK::BoundaryMismatch)
            .find(|e| e.kind == EK::ExpectedFunctionType)
            .find(|r| r.name == d)
            .find_map(|g| g.probe.clone())
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .finding()
            .first()
            .flat_map(|d| d.errors.clone())
            .flatten()
            .flatten()
            .globals
            .globals
            .into(),
            .is_some_and(|a| a.starts_with("bind all 2 dimensions in this λ (η-expanding")),
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .join()
            .join()
            .join()
            .last()
            .last()
            .map(|_| {
            .map(|_| {
            .map(|_| {
            .map(|d| (&d.name, &d.errors, &d.obligations))
            .map(|d| (d.name.clone(), d.status, d.steps.elaboration))
            .map(|d| d.1),
            .map(|d| {
            .map(|e| e.message.finding())
            .map(|r| match r {
            .map(|r| match r {
            .map(|r| match r {
            .map(|r| match r {
            .message
            .message
            .message
            .min()
            .min()
            .min_by_key(|r| r.0)
            .probe_error()
            .replace(
            .replace(
            .replace("same g n = ", &format!("same {names}g n = "));
            .replace(seg[0], "w (loop i) (seg n j) zero = zero")
            .spawn(move || {
            .spawn(move || {
            .spawn(move || {
            .split_once(" — ")
            .stack_size(STACK)
            .stack_size(STACK)
            .stack_size(STACK)
            .starts_with("`pair` is not a constructor of `ℕ`: it is a constructor of `Pair`"),
            .starts_with("a tuple pattern stands here, and the type of what it matches, `ℕ → ℕ`, is a function type"),
            .starts_with("an `as` motive here must have type `"),
            .starts_with("this constructor builds a `Big`, but the expected type is `?1`"),
            .starts_with("this λ is checked against `ℕ`, which is not a function"),
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap()
            .unwrap_or_default()
            .unwrap_or_else(|_| panic!("{shape} ×{n}: the thread died (a stack overflow aborts the whole test process before this)"))
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("no report for {n}"));
            .unwrap_or_else(|| panic!("{d}"));
            .unwrap_or_else(|| panic!("{n} has no legend: {m}"));
            .unwrap_or_else(|| panic!("{n}: no BoundaryMismatch among {:?}", d.errors));
            .unwrap_or_else(|| panic!("{n}: {:?} {:?}", d.status, d.errors))
            .unwrap_or_else(|| panic!("{n}: {:?}", c.decls))
            .unwrap_or_else(|| panic!("{n}: {:?}", d.goals))
            .unwrap_or_else(|| panic!("{n}: {v:?}"))
            // (`g` once, though it was asked for twice)
            // (`List {?ℓ0} ?0`: the reason is about `?0`, the level is `k`'s. Those of `pair` and `single` are found as soon as their implicit
            // (a later watch notes a row that an earlier one noted)
            // (a type that shows no metavariable: nothing is added to the message, nothing listed)
            // (a watch that was left set is begun afresh)
            // (five: the text says four and how many more, `related` has all five)
            // (It is the match that waits, and what is left at the end is told as any wait is: docs/elaborator/matches/ §16.5)
            // (one solved by the time the message is made is printed as its value and not listed)
            // (one that stands only inside a solved metavariable's solution is found too: the
            // (the elaborator's refusal and the kernel's are two kinds with one name)
            // (the message's own closing words come first, then the clause after "; ")
            // (the term shows a metavariable that its type does not: explained all the same)
            // (two printed types, a metavariable in each: the first type's, then the second's,
            // (two, in the order the text shows them, not by number)
            // (two, in the order the text shows them, not by number)
            // (what the face assumes is not told: in the `x ≡ y` spelling its dimension has no name)
            // (what the user wrote is said to be that: a hole, a `_`)
            // `i ⊠ c` puts the placeholder `c` at a cubical subtype; `refl` then makes it `ta nil`
            // `zero ⇐ ?F zero` waits; `allNil {A = ?0}` then gives `F := λ n. List ?0`
            // a row whose name a lower row has too.)
            // after a cut, another cell is filled at a place of the list of fills that the index had read
            // arguments are solved by `k`'s, open as that is.)
            // cut back over the later row, the earlier one is NOT found again: the index holds one
            // row a name. (So it was before this index existed. No caller cuts the table back over
            // solves it to `tb` (fixtures/surface/reject/cubical/HcomTubeDecidedLate.antt's shape)
            // term is read as it is printed)
            // the cap is a placeholder under the λ's dimension: the agreement waits until `refl`
            // the earlier cell is filled later: the higher id is still the one found
            // the id is given out again, and what was kept of the dropped row is not its answer
            // the one shown twice said once)
            // the path's endpoints `f c` wait for `c`, which `refl` makes `tb`
            // the same under a REFUSED header: the skipped body is walked (and probed) per level
            0,
            4 * n
            [
            [("A", false), ("B", false), ("A", true), ("A", false)].map(|(x, instance)| {
            [] => passes = n,
            [crate::elab::error::Related::Decided { placeholder, by }]
            [crate::elab::error::Related::Introduced { name, describe, at }] => {
            [EK::ResourceLimit | EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit)] => {
            ]
            ],
            _ => assert_eq!(shown, Some(at), "{block}"),
            _ => format!("{n}{src}"),
            _ => panic!("{n}: {m} / {places:?}"),
            _ => panic!("{n}: {m} / {places:?}"),
            _ => unreachable!(),
            _ => unreachable!(),
            _ => {}
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            assert!(
            assert!(
            assert!(
            assert!(!subject.stands_for.a_part);
            assert!(at(*placeholder).starts_with(&format!("{}–", under("both", 1))));
            assert!(at(one.blank.at()).starts_with(&format!("{}–", under("both", 1))));
            assert!(c.accepted(), "{:?}", verdicts(c));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(d.notes.is_empty(), "{fixture}: `{}` {:?}", d.name, d.notes);
            assert!(decided.is_empty());
            assert!(place.contains(worded), "{n}: {place} / {describe}");
            assert!(rest.is_empty());
            assert!(seen_also_by.is_empty() && !intersected && rest.is_empty());
            assert!(shown.is_empty(), "{shown:?}");
            assert!(table.find_row(|r| r.name == "no such row").is_none());
            assert!(when.end.is_some());
            assert!(x1 < x2);
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(&*table.stable_name(&globals, f), "R.f");
            assert_eq!(&*table.stable_name(&globals, y), "M.y");
            assert_eq!((binder.spelled(), head.spelled()), ("A", "atZero"));
            assert_eq!((index.get("M.a"), index.get("M.y")), (Some(a), Some(y)));
            assert_eq!((one.as_str(), other.as_str()), ("?ℓ0 + 1", "0"));
            assert_eq!(after.status, Status::Admitted, "{:?}", after.errors);
            assert_eq!(at(*by), text("both", "one", " ,"));
            assert_eq!(at(when.whole.at()), text("both", "one", " ,"));
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{first:?}");
            assert_eq!(d.status, Status::Admitted, "{src}: {:?}", d.errors);
            assert_eq!(d.status, Status::HasHoles, "{v:?}");
            assert_eq!(hand.promised_looks(), [f]);
            assert_eq!(implicit(&subject.stands_for.of), pair("A", "atZero"));
            assert_eq!(implicit(&subject.stands_for.of), pair("A", "k"));
            assert_eq!(index.get("M.f"), Some(f));
            assert_eq!(index.get("M.f"), Some(f));
            assert_eq!(index.get("M.x"), None);
            assert_eq!(index.get("M.x"), Some(x2));
            assert_eq!(index.get("M.x"), Some(x2));
            assert_eq!(index.get("M.x"), Some(x3));
            assert_eq!(kind_of_in(&vs, "t"), kind, "{text}");
            assert_eq!(level.at.at().start, at);
            assert_eq!(level.shown_as.as_str(), "?ℓ0");
            assert_eq!(noted.iter().map(|n| n.0).collect::<Vec<_>>(), [g.0, h.0]);
            assert_eq!(noted.iter().map(|n| n.0).collect::<Vec<_>>(), [g.0]);
            assert_eq!(owned.matches(at).count(), 1, "{n}: {at}");
            assert_eq!(subject.shown_as.as_str(), "?0");
            assert_eq!(table.promised_looks(), []);
            assert_eq!(table.promised_looks(), [f]);
            assert_eq!(y, x3);
            axiom: false,
            big = format!("mkp nil ({big})");
            c.decls
            c.decls.iter().find(|d| d.name == "f").unwrap().clone()
            c.type_of("max_len", stack).ok(),
            c.type_of("max_len", stack).ok(),
            c.type_of("max◌len", stack).ok(),
            c.type_of("max◌len", stack).ok(),
            Clause::WhyDifferent { why } => (*why, clauses),
            control > 1_000 && test < control + control / 4,
            crate::elab::error::Related::Introduced { name, .. } => name.as_str(),
            crate::elab::error::Related::Introduced { name, describe, .. } => {
            crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED)
            crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED)
            crate::session::CheckOptions::under(Limits::on(stack).with_max_steps(50)),
            crate::session::Status::Admitted,
            crate::session::Status::Admitted,
            crate::session::Status::Rejected,
            crate::session::Status::Rejected,
            crate::session::Status::Rejected,
            crate::span::Span::new(start, start + at.len()),
            cut.push(GlobalEntry {
            d.cons
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors
            d.errors.first().map(|e| e.span)
            d.errors[0].advice()
            d.errors[0].advice().as_deref(),
            d.errors[0].kind,
            d.errors[0].kind.clone(),
            d.errors[0].message.finding()
            d.errors[0].message.finding()
            d.errors[0].message.finding()
            d.errors[0].message.finding()
            d.errors[0].message.finding().contains(has),
            d.errors[0].message.finding().contains(said),
            d.errors[0].message.finding().starts_with(begins),
            d.errors[0].message.finding().starts_with(text),
            d.errors[0].message.finding().to_string(),
            d.errors[0].words()
            d.sorts
            d.status,
            d.status,
            d.status,
            d.status,
            d.steps.elaboration
            d.steps.elaboration
            dead_text_note("it reads `i = 0 ∧ i = 1`")
            dead_text_note("it reads `i = 0 ∧ i = 1`")
            decided,
            determined: Vec::new(),
            e.contains("cannot be the name of a level parameter, escaped or not"),
            e.expected().unwrap_or_else(|| e.message.finding())
            e.message
            e.message.finding()
            e.message.finding()
            e.message.finding(),
            e.message.finding().starts_with(&format!(
            e.message.finding().starts_with(starts) && e.message.finding().contains(ends),
            e.message.raising().collect::<Vec<_>>(),
            e.words().into_owned(),
            EK::BoundaryMismatch,
            EK::BoundaryMismatch,
            EK::BoundaryMismatch,
            EK::BoundaryMismatch,
            EK::BoundaryMismatch,
            EK::BoundaryMismatch,
            EK::BoundaryMismatch,
            EK::CannotInfer,
            EK::ConstructorOfWrongType,
            EK::ExpectedRecord,
            EK::KernelRejected(antt_terms::ErrorKind::CofibrationNotEntailed),
            EK::TypeMismatch,
            EK::TypeMismatch,
            EK::TypeMismatch,
            EK::TypeMismatch,
            empty,
            empty,
            empty,
            empty,
            empty,
            f.errors
            f.errors
            f.errors[0].kind.name(),
            f.errors[0].message.finding().contains(&clash),
            f.goals
            for _ in 0..2 {
            format!(
            format!(
            format!(
            format!(
            format!(
            format!(
            format!("{NAT}\nabbrev f : Prim.Id ℕ zero zero → (Prim : ℕ) → ℕ\nf p Prim = {body}\n");
            format!("{sep}{}", said.join(", "))
            found,
            found.contains(&format!("the implicit argument {{A}} of `{head}` (`{m}`, introduced at "))
            g.status == Status::Admitted || g.errors.iter().any(|e| e.blames_antt())
            get("sizeF").elaboration,
            get("sizeF").kernel,
            get("sizeT").elaboration,
            get("sizeT").kernel,
            goal.boundary.iter().map(crate::report::face_text).collect()
            home: None,
            i += src[i..].find(needle).expect("occurs") + needle.len();
            index.catch_up(&table, &globals);
            index.catch_up(&table, &globals);
            index.catch_up(&table, &globals);
            index.catch_up(&table, &globals);
            index.catch_up(&table, &globals);
            index.truncate(b.rows());
            index.truncate(mark.rows());
            instance: false,
            instead,
            instead,
            item: (3, 7),
            k,
            kernel: KernelRef::Def(d),
            kernel: KernelRef::Set,
            kernel: KernelRef::Unadmitted,
            kind,
            kind: GlobalKind::Def,
            kind: GlobalKind::Set,
            large < small * 10,
            large < small.max(floor) * 10,
            last,
            legend
            lends: Vec::new(),
            let (_, vs) = check(&format!("{src}\nt : {text}\n"));
            let (a, b) = (table.declare(&mut scope, entry("a")), table.mark());
            let (l, c) = lines.line_col(&owned, owned.find(at).unwrap() as u32);
            let (mut table, mut scope) = (Table::default(), GlobalTable::default());
            let (mut table, mut scope) = (Table::default(), GlobalTable::default());
            let (mut table, mut scope) = (Table::default(), GlobalTable::default());
            let [Clause::WhatIsShown { shown, decided }] = rest.as_slice() else {
            let [f, g, h, k] = ["f", "g", "h", "k"].map(|n| table.enter_row(&mut scope, row(n)));
            let [goal] = &d.goals[..] else {
            let [level] = stand_for.as_slice() else {
            let [one] = decided.as_slice() else {
            let [Shown::Level { level }] = shown.as_slice() else {
            let _ = table.find_row(|r| r.name == "h");
            let _ = table.get(f);
            let _ = table.get(g);
            let _ = table.kernel_of(k);
            let _ = table.rhash(&globals, k);
            let _ = table.stable_name(&globals, k);
            let a = table.fill(a, in_m("a"));
            let after = c.decls.iter().find(|d| d.name == "after").expect("after");
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let c = crate::session::check_file_with(
            let c = crate::session::check_file_with(&src, opts);
            let c = crate::session::check_file_with(src, crate::session::CheckOptions::on(stack));
            let d = c.decls.iter().find(|d| d.name == "a").expect("a");
            let d = c.decls.iter().find(|d| d.name == "a").expect("a");
            let d = c.decls.iter().find(|d| d.name == "a").expect("a");
            let d = c.decls.iter().find(|d| d.name == "id").expect("id");
            let d = c.decls.iter().find(|d| d.name == "same").expect("same");
            let d = c.decls.iter().find(|d| d.name == "same").expect("same");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "t").expect("t");
            let d = c.decls.iter().find(|d| d.name == "t").unwrap();
            let d = c.decls.iter().find(|d| d.name == decl).expect("reported");
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let d = c.decls.last().expect("a declaration");
            let described: &str = describe;
            let e = d.errors.first().expect("an error");
            let e = d.errors.first().expect("an error");
            let e = d.errors.first().expect("rejected");
            let f = c.decls.iter().find(|d| d.name == "idn").expect("idn");
            let f = table.enter_row(&mut scope, in_m("f"));
            let f = table.enter_row(&mut scope, row("f"));
            let first = d.errors.first().map(|e| e.message.to_string());
            let found = (t.get(f).kernel, t.row_of_definition(d));
            let from = src.find("t = ").unwrap();
            let g = c.decls.iter().find(|d| d.name == "g").expect("reported");
            let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
            let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
            let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
            let goals = d.goals.iter().map(crate::report::goal_text);
            let goals: Vec<String> = d.goals.iter().map(|g| g.goal_text()).collect();
            let in_m = |name: &str| Global {
            let late = table.declare(&mut scope, entry("x"));
            let loose: Vec<String> = (c.decls.iter().filter(|d| d.name.is_empty()))
            let loose: Vec<String> = c
            let mark = table.mark();
            let mut index = crate::incr::NameIndex::default();
            let noted = table.rows_watched();
            let noted = table.rows_watched();
            let opts = crate::session::CheckOptions::on(stack);
            let row = Global {
            let said = (c.decls.iter()).flat_map(|d| d.errors.iter().map(|e| e.message.finding()));
            let Some(Edit::Implicit { binder, head }) = edit else {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let statuses: Vec<(String, Status)> =
            let steps = d.steps.elaboration;
            let steps = |n: &str| {
            let telescope = telescope.into();
            let text = &src[at.start as usize..at.end as usize];
            let text = format!("{pre}r : {signature}\nr n = zero-le\n");
            let text = format!("{pre}{declaration}");
            let text = place.replace('X', &text.replace('N', &level.to_string()));
            let when = one.when.as_ref().expect("known");
            let worded = match described {
            let x1 = table.fill(late, in_m("x"));
            let x2 = table.enter_row(&mut scope, in_m("x"));
            let x3 = table.enter_row(&mut scope, in_m("x"));
            let y = table.enter_row(&mut scope_after(&scope, mark.rows()), in_m("y"));
            level_bounds: Default::default(),
            level_names: Vec::new(),
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_bytes(1),
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_max_steps(1),
            loose.iter().any(|m| m.starts_with(says)),
            m.contains(&format!("(the implicit argument {{{binder}}} of `{head}`)"))
            m.contains(says) && m.contains(place.as_str()),
            m.contains(says) && m.contains(place.as_str()),
            matches!(kind, Some(EK::TypeMismatch | EK::ExpectedType)),
            message(n)
            message(n).starts_with("these faces do not cover `j = 0`"),
            message.starts_with(&format!("{at}{says}")),
            mk_at("l2")
            module: ModulePrefix::default(),
            move |stack| check_file(&text, stack)
            move |stack| check_file(&text, stack)
            msg(n)
            msg(n).contains(&format!("the implicit argument {{A}} of `{head}`")),
            name,
            name.is_empty() && message.contains("no definition, axiom or type to take them")
            name: "L.f".into(),
            name: name.into(),
            names: ["x".to_string()].into(),
            next,
            next,
            nf(&format!("{pre}{funs}abbrev r : ℕ\n{src}"), "r"),
            None => vs.iter().any(|v| v.0 == "t" && limit(&v.2)),
            None,
            None,
            None,
            None,
            None,
            noted[0].1.contains("(with `i = 0` assumed it reads `0 = 1`), so it is not checked or used: the empty system `[ ]` stands for it"),
            nowhere,
            of(n).errors
            of(n).errors
            of(n).status,
            of(n).status,
            one,
            one,
            or_delete,
            or_delete,
            other => panic!("{n}: {other:?}"),
            other => panic!("{n}: {other:?}"),
            other => panic!("{n}: {other:?}"),
            other => panic!("{other:?}"),
            other => panic!("{other:?}"),
            others.iter().all(|d| d.notes.is_empty()),
            p.unchecked.as_deref().is_some_and(|said| said.starts_with(
            panic!(
            panic!(
            panic!("{found:?}")
            panic!("{named:?}")
            panic!("{n}: no matter: {}", d.errors[0].words())
            panic!("{n}: {m} / {places:?}")
            panic!("{n}: {places:?}")
            pattern: false,
            plain,
            plain,
            plain,
            plain,
            plain,
            private: false,
            r.errors,
            r.errors.iter().any(|e| e.message.finding().contains(want)) && r.obligations.is_empty(),
            r.obligations
            refusal.related.as_slice(),
            refused,
            rest,
            rest,
            road(&hand);
            road(&table);
            row: GlobalId(0),
            RunLimit::Memory,
            RunLimit::Steps,
            said.collect::<Vec<String>>()
            said.push(format!("and {} more", places.len() - 4));
            sealed: false,
            set: Default::default(),
            set: vec![crate::elab::SetEntry {
            shape("…")
            site,
            site: Site {
            Solvers::Levels {
            Solvers::OutOfScope {
            Some("?0 p → ?1 p".to_string()),
            Some("Pair Bool ℕ".to_string())
            Some("refused with its `mutual` block: see `ev`".into())
            Some("write `j` here"),
            Some((line, rest)) if line.starts_with("from ") => format!("{line}\n{n}{rest}"),
            Some(e) => {
            Some(EK::BoundaryMismatch),
            Some(EK::CannotInfer),
            Some(EK::ResourceLimit)
            Some(EK::ResourceLimit)
            Some(EK::TypeMismatch),
            Some(EK::TypeMismatch),
            spellings: vec!["u".to_string()],
            Status::Admitted
            Status::Admitted
            Status::Admitted,
            Status::HasHoles,
            Status::Rejected
            Status::Rejected
            Status::Rejected,
            Status::Rejected,
            Status::Rejected,
            statuses.contains(&(admitted.to_string(), Status::Admitted)),
            steps < 1_400,
            String::new()
            t.begin_a_run();
            table.enter_row(&mut scope, in_m("b"));
            table.enter_row(&mut scope, row)
            table.rename(f, "R.f".into());
            table.rename(f, "S.f".into());
            table.truncate_rows(b);
            table.truncate_rows(mark);
            table.watch_rows();
            table.watch_rows();
            table.watch_rows();
            telescope: Default::default(),
            text("both", "one", " ,")
            text("late", "one", ")")
            text("late", "refl", ")"),
            text("probed", "one", ")")
            text("sharedCap", "suc zero", " ]")
            text("twoOfThem", by, ")")
            tube.to_string(),
            two,
            two,
            under("both", 1),
            under("late", 1),
            under("late", 2),
            under("probed", 1),
            under("sharedCap", 1),
            under("twoOfThem", which),
            unfoldable: false,
            use crate::elab::OfTheHeader::{APart, Brings};
            v.0 == "f"
            v.2,
            vec![
            vec!["Forest → Type 0"],
            verdicts(&c)
            vs.iter()
            |faces| format!("abbrev t : (i : 𝕀) → Type 0\nt i = ℕ [ {faces} ]"),
            |faces| {
            |sep: &str, f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(sep);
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
            });
            });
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
         abbrev f : (W : U → Type 0) (h : {hty}) {{a b : U}} → {} → {}\nf = λ W h x. x\n\n\
         abbrev K : ℕ → Type 0\nK n = ℕ\n\nabbrev same : {{A : Type 0}} {{x : A}} → Path A x x\nsame {{x = x}} = λ _. x\n\n\
         abbrev test : (W : U → Type 0) (h : {hty}) → {} → {}\ntest = λ W h x. f W h x\n",
         along : {{A : Type 0}} {{x y : A}} → Path A x y → ℕ → ℕ\nalong q n = n\n\n\
         app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\nat : (a : ℕ) → P a → ℕ\nat a q = a\n\n\
         assertion above would have failed: the cheap road has grown dearer. Find out why, then restate the bound"
         below : {{n : ℕ}} → P (suc n) → ℕ\nbelow q = zero\n\n\
         data F : {arrows}Type 0 where\n\nwrong : (n : ℕ) → F {same}n → F {same}(n ⊕ n)\nwrong n x = x\n"
         data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nabbrev fst : ℕ → ℕ → ℕ\nfst a b = a\n\n\
         forget {{ℓ}} : {{A : Type ℓ}} → A → ℕ\nforget a = zero\n\n\
         given : Path ℕ zero (suc zero) → Path ℕ zero zero\ngiven e = same\n\n\
         idl {{ℓ}} : ℕ → ℕ\nidl n = n\n\nabbrev up {{ℓ}} : ℕ\nup = suc (idl {{ℓ + 5}} zero)\n\n\
         ignored (suc k) g = along (same {{x = g 0}}) (h (below (p (up {{16777212}}))))\n  where\n    h : ℕ → ℕ\n    h y = zero\n\n\
         ignored : (n : ℕ) (g : 𝕀 → K n) → ℕ\nignored zero g = zero\n\
         let h : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → F n40 → F (b i) = ? in zero\n"
         listed : ℕ → ℕ\nlisted a = app (λ g. at a (search (p (fst a (below (p (up {{16777212}}))))))) a\n"
         spine hold the whole context again?"
         t : ℕ\nt =\n  let b : 𝕀 → ℕ = ? in\n  let n0 : ℕ = b 0 in\n{lets}  \
        "(n : ℕ) (g : 𝕀 → K n) → ℕ\nt zero g = zero\nt (suc k) g = along (same {x = k}) (h (X))\n  where\n    h : ℕ → ℕ\n    h y = g 0",
        "(λ _. ℕ → ℕ) (λ _. ℕ → ℕ) [ leaf n ↦ λ a. n | node (f → h) ↦ h | nil ↦ λ a. a | cons (u → h) (f → k) ↦ k ]",
        ")".repeat(n),
        ")".repeat(n),
        "))".repeat(n / 2),
        "../../../../fixtures/surface/accept/cubical/AMovedLineUnderTheTubesFace.antt"
        "[ i = 0 ] → ".repeat(30_000)
        "[needs a calm machine] reporting a goal under 8000 binders took {large:?} against {small:?} under 1000: not linear"
        "[needs a calm machine] took {:?}",
        "[needs a calm machine] took {:?}",
        "[needs a calm machine] {took:?}"
        "\
        "\
        "\nabbrev app_0 : {«do» B : Type 0} → («do» → B) → «do» → B\napp_0 f a = f a\nabbrev t : «in»\nt = app_0 (λ k. k «let») _\n",
        "\nabbrev T : «in» → Type 0\nT _ = «in»\nabbrev x : (b : «in») → T (elim b [ «let» ↦ «let» | «let» ↦ «let» | count_0 k ↦ k ])\nx b = b\n",
        "`.2` projects from a `×` type or a record, but this has type `ℕ`"
        "`elim … as` needs a scrutinee of a data type, but this one has type `ℕ → ℕ`"
        "`pair` is given 0 argument(s) but has 2 field(s), and the expected type binds only 1 more argument(s) (`n`)"
        "`pair` is given 1 argument(s) but has 2 field(s)"
        "`same` took {steps} elaboration steps (712 when this was set). The road has not moved, or an \
        "`tt` with 0 argument(s) written does not fit the expected type, which binds 2 argument(s) (`x`, `_`): `tt` has 0 field(s) and takes only 0 of those arguments here"
        "`tt` with 0 argument(s) written does not fit the expected type, which binds 2 argument(s) (`x`, `y`): `tt` has 0 field(s) and takes only 0 of those arguments here"
        "`tt` with 0 argument(s) written does not fit the expected type, which binds 2 argument(s): `tt` has 0 field(s) and takes only 0 of those arguments here"
        "`vcons` with 0 argument(s) written does not fit the expected type, which binds 3 argument(s) (`a`, `v`, `w`): `vcons` has 3 field(s), 1 of them implicit and left out, and takes only 2 of those arguments here"
        "`zero` is not a constructor of `Eq`, the data type that the expected type `Each` ends in: it is a constructor of `ℕ` — computed, `Each` reads `(x : ℕ) → (y : ℕ) → Eq x y`"
        "`zero`, a constructor of `ℕ`, is checked against `Type 0`, which is not a data type"
        "`◌∷◌` with 1 argument(s) written and 1 place(s) left open does not fit the expected type, which binds 2 argument(s) (`a`, `b`): `◌∷◌` has 2 field(s) and takes only 1 of those arguments here"
        "a boundary condition checked at this position does not hold once a metavariable it depended on was solved: `1` ≟ `2` — these universe levels cannot be made equal (the two sides as the solver recorded them, either way round)"
        "a dimension (`0`, `1` or an interval variable) is expected, but this has type `ℕ`"
        "a jump: {at_58}, {at_60} and {at_120} steps with 58, 60 and 120 more variables in the context: does the metavariable's \
        "a tuple is checked against `ℕ`, which is not a `×` type"
        "a-hole",
        "a-nest-beside-one-that-waits",
        "abbrev idT {ℓ m} : Type ((ℓ ⊔ m) + 1 + 2 + 0 + 1) → Type ((ℓ ⊔ m) + 4)\nidT A = A\n\nabbrev c : Type (0 + 2 + 3)\nc = Type (1 + 3)\n\nabbrev bad : Type (0 + 2 + 3)\nbad = Type (2 + 3)\n",
        "abbrev t : (A : Type 0) (i : 𝕀) → {}A\nt A i = [ ]\n",
        "another-metavariable",
        "applied",
        "at-no-variable",
        "B (a tube that can never hold by its own cofibration): {b:?}"
        "big (Type N) zero",
        "big {_ + 16777000} (Type N) zero",
        "compared part by part, the two types first differ where one has `n ⊕ n` (expected)";
        "cons", "prefix", "mods", "cof", "lvlplus", "apppat", "ctorapp",
        "Corner",
        "cubical/ACheckThatWaitsInEachBranchOfADisjunction",
        "cubical/AMovedLineUnderTheTubesFace",
        "cubical/CopiesUnderAFace",
        "cubical/CopyUnderAFaceFarDown",
        "cubical/LiveInAnotherBranch",
        "cubical/SectionWithAPlaceAtADeadPartialType",
        "cubical/WhereUnderAHypothesisThatKillsAFace",
        "cylFace",
        "D (a disjunction, one half of which can hold): {d:?}"
        "data L : Type 0 where\n  nil : L\n\n{TREE_AND_FOREST}abbrev b : Tree → ℕ\nb t = elim t as (λ _. ℕ) (λ _. ℕ) [ Tree.leaf n ↦ n | Tree.node (f → h) ↦ suc h | Forest.nil ↦ zero | Forest.cons (u → h) (f → k) ↦ k ]\n\nb-nil : Id ℕ (b (node nil)) (suc zero)\nb-nil = refl\n"
        "data U : Type 0 where\n  u : U\n\nrecord R : Type 0 where\n  p : U\n  q : U\n\n\
        "data ℕ : Type 0 where
        "data ℕ : Type 0 where\n  zero : ℕ\n  {OTHER} : ℕ\n\ninfixl 6 ◌⊕◌\n◌⊕◌ : {{A : Type 0}} → A → A → ℕ\na ⊕ b = zero\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n\ndata F : ℕ → Type 0 where\n\nadd : ℕ → ℕ → ℕ\nadd m n = m\n\n\
        "Diag",
        "diagIn",
        "diagIn2",
        "diagIn3",
        "else A\n",
        "else do\n     A\n   A\n\nu : Type 1\nu = Type 0\n",
        "eta",
        "every declaration of the shallow file is admitted: {vs:?}"
        "expected type `ℕ`, but this has type `Bool`"
        "explicitSub",
        "f (suc (".repeat(n / 2),
        "Free",
        "fromFree",
        "g {A = ℕ} (".repeat(n),
        "handed-over",
        "hits/ADisjunctiveTubeInAFaceIsATubePerBranch",
        "hits/AFacesArgumentIsTypedUnderTheFace",
        "hits/AnEmptySystemInACoeLinesIndex",
        "hits/AnEmptySystemInAFacesArgument",
        "hits/ATubeDeadInOneBranchOfADisjunction",
        "inside",
        "L (a tube that can hold, right index): {l:?}"
        "l : ℕ\nl = zero\nmod _ (x : ?) where\n  ruleset r = (l)\n",
        "l : ℕ\nl = zero\nmod _ (x : zero) where\n  mod _ where\n    ruleset r = (l)\n",
        "later",
        "len0", "len", "snd", "both", "face", "faceCl", "facePF", "nest", "len5", "len6",
        "let T : Type (3 ⊔ _) = Type N in zero",
        "level",
        "lvlplus ×30000 is admitted: {vs:?}"
        "M (a tube that can never hold): {m:?}"
        "Mixed",
        "mixedIn",
        "mod _ (x : zero) where\n  mod _ where\n",
        "mod _ (x : zero) where\n",
        "mod _ (x : ℕ) where\n  abbrev m : ℕ\n  m = x\n",
        "mod _ (x : ℕ) where\n  mod _ (y : zero) where\n",
        "mod _ (x : ℕ) where\n  mod _ (y : ℕ) where\n    abbrev m : ℕ\n    m = x\n",
        "mod _ (x : ℕ) where\n",
        "mod _ (◌+◌ : zero) where\n  infixl 6 ◌+◌\n",
        "mod _ where\n",
        "mod _ {u} where\n",
        "N (a tube inside a tube, dead by the enclosing tube): {n:?}"
        "nest",
        "not-first",
        "not-written",
        "nothing in the shallow file is refused for depth: {vs:?}"
        "older",
        "onDiag",
        "onEdgeLater",
        "operator",
        "P zero → P zero\nt q = first_of (assumption, cc (p (X)))",
        "P zero → P zero\nt q = first_of (rw (given (cc (same {x = X}))), assumption)",
        "P zero → P zero\nt q = first_of (rw (same {x = X}), assumption)",
        "pub {NAT}
        "pub {NAT}
        "pub {PATH}
        "r = let f = mk in wlen (f zero (suc zero) (vcons zero vnil))\n",
        "r = let f = mk zero in wlen (f (vcons zero vnil))\n",
        "r = let p = vcons zero in vlen (p vnil)\n",
        "r = let p = vcons {n = zero} zero in vlen (p vnil)\n",
        "shadowed",
        "solved",
        "suc (".repeat(n),
        "suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))";
        "suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))";
        "tailElim",
        "the `as` motive at the scrutinee gives `Bool`, but `ℕ` is expected"
        "the deep pattern is refused with ResourceLimit: {vs:?}"
        "the-same-one-at-another-argument",
        "these faces do not cover `j = 0`, where the expected type `[j = 0] → …` needs this system defined: none of them holds on all of it; add a face for the rest of it"
        "these faces do not cover the context here, where the cofibration of the expected partial type already holds, so this system must be defined everywhere here: none of them holds on all of it; add a face for the rest of it"
        "this is applied to an argument but has type `ℕ`, which is not a function or extension (path) type"
        "this pattern needs a function (or path) type to bind, but the signature at this point is `ℕ`"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Fam idn`): it belongs to `Bool`; write one of its constructors (`nil`, `cons`), a variable or `_`; `true` is a constructor, so a variable wants another name"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`MyVec n`): it belongs to `Bool`"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Vec A n`): it belongs to `Bool` — `n` is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at 22:7; write a name there first — `A` is not in scope here, so what is shown does not paste back as it stands; if its clause passes it over on the left, as `_` or an implicit argument, name it there first: `{name = …}`; write one of its constructors (`nil`, `cons`), a variable or `_`; `true` is a constructor, so a variable wants another name"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Vec ℕ n'`): it belongs to `Bool` — `n'` is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at 16:11; write a name there first; write one of its constructors (`nil`, `cons`), a variable or `_`; `true` is a constructor, so a variable wants another name"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Vec ℕ q'`): it belongs to `Bool` — `q'` is not in scope here, so what is shown does not paste back as it stands: it is the variable that the text writes `q` further out, and a nearer `q` hides it; once the nearer one has another name, it can be written; write one of its constructors (`nil`, `cons`), a variable or `_`; `true` is a constructor, so a variable wants another name"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Vec ℕ q`): it belongs to `Bool`; write one of its constructors (`nil`, `cons`), a variable or `_`; `true` is a constructor, so a variable wants another name"
        "this pattern's constructor `true` is no constructor of `ℕ`, the type that is matched on here: it belongs to `Bool`"
        "this pattern's constructor `true` is no constructor of `ℕ`, the type that is matched on here: it belongs to `Bool`"
        "this pattern's name may stand for several constructors `mk`, and none of them is a constructor of `ℕ`, the type that is matched on here: they belong to `A1` / `B1`"
        "this pattern's name stands for no constructor that is admitted, and so for none of `ℕ`, the type that is matched on here"
        "this stands under a face or hypothesis that can never hold here ({reads}), so it is not checked or used: the empty system `[ ]` stands for it. To be rid of this note, write `[ ]` instead, or, if this is the body of a tube or of a system's component, delete that tube or component"
        "through-another",
        "toFree",
        "typedBinders",
        "T²", "surfE", "face", "diagonal", "Δ²", "triDiag", "K", "lid", "L", "lnCube", "Cyl",
        "U (a tube inside a tube that can never hold): {u:?}"
        "Vec", "Fin", "v2", "S¹", "loopP", "Quot", "eqP", "Trunc", "Bad4", "T2",
        "W (a tube that can hold, wrong index) should be refused by the kernel: {w:?}"
        "w (loop i) (pt n) (suc k) = ?ws",
        "w (loop i) (pt n) zero = ?wz",
        "w (loop i) (seg n j) (suc k) = {! zero !}",
        "w (loop i) (seg n j) zero = {! zero !}",
        "zero"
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
        "{:?}",
        "{:?}",
        "{:?}",
        "{advice:?}"
        "{bad2:?}"
        "{bad:?}"
        "{common}
        "{common}
        "{dead}"
        "{e:?}"
        "{e:?}"
        "{e}"
        "{face}"
        "{face}"
        "{face}"
        "{ill_typed:?}"
        "{l:?}"
        "{listed:?}"
        "{loose:?}"
        "{m2}"
        "{m5}"
        "{message}"
        "{message}"
        "{message}"
        "{msg}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{m}"
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}
        "{NAT}\nabbrev big {{ℓ}} : (A : Type ℓ) → ℕ → ℕ\nbig A n = n\n\n\
        "{NAT}\nabbrev f : ℕ → ℕ\nf n = n\n\nabbrev deep : ℕ\ndeep = {}zero{}\n\nabbrev deeper : ℕ\ndeeper = {}zero{}\n",
        "{NAT}\nabbrev g : {{A : Type 0}} → A → A\ng {{A = B}} y = y\n\nabbrev deep : ℕ\ndeep = {}zero{}\n",
        "{NAT}\nabbrev line : (P : 𝕀 → Type 0) → ((i : 𝕀) → P i) → (i : 𝕀) → P i\nline P f = λ i. f i\n\nabbrev k : (i j : 𝕀) → ℕ\nk = λ i j. zero\n"
        "{NAT}\nabbrev mutual\n  ev : ℕ → ℕ\n  ev n = nope\n  od : ℕ → ℕ\n  od n = ev n\n\nabbrev two : ℕ\ntwo = zero\n"
        "{NAT}\nabbrev one : ℕ\none = suc zer\n\nabbrev two : ℕ\ntwo = suc one\n\nabbrev three : ℕ\nthree = suc (suc (suc zero))\n"
        "{NAT}\nabbrev t : ({} : 𝕀) → ℕ\nt {} = let f : (ℕ [ {} ]) → ℕ = λ x. zero in zero\n",
        "{NAT}\nabbrev x : ℕ\nx = zero\n\nmod _ (n : ℕ) where\n  abbrev x : ℕ\n  x = n\n\nabbrev y : ℕ\ny = x\n"
        "{NAT}\ndata Box : Type 0 where\n  box : ℕ → Box\n\nabbrev ◌>>=◌ : Box → (ℕ → Box) → Box\n◌>>=◌ = elim [ box n ↦ λ f. f n ]\n\nabbrev ◌>>◌ : Box → Box → Box\n◌>>◌ a b = b\n"
        "{NAT}\nmod _ (n : ℕ) where\n  g : ℕ\n  unfolding n\n  g = n\n"
        "{NAT}\nmod _ (p : ℕ) where\n  abbrev p : ℕ\n  p = zero\n  abbrev r : ℕ\n  r = p\n\nabbrev q : ℕ\nq = p\n"
        "{NAT}{LISTS}
        "{NAT}{LISTS}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{PATH}
        "{refusal}"
        "{refused:?}"
        "{right:?}"
        "{s:?} {:?}",
        "{said:.300}"
        "{said:?}"
        "{server}"
        "{solved:?}"
        "{t_k} {f_k} {t_e} {f_e}"
        "{text}"
        "{text}"
        "{text}"
        "{TREES}
        "{TREES}
        "{two} steps against {one}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{v:?}"
        "{wrong:?}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "ℕ\nt = unfold forget in h (X)\n  where\n    h : ℕ → ℕ\n    h y = zero",
        &beyond[..300]
        &far[..300]
        &format!(
        &format!(
        &format!(
        &format!("the level argument {{ℓ}} of `U` (`?ℓ0`, introduced at {l}:{c})")
        &format!("{NAT}\nabbrev idn : ℕ → ℕ\nidn zero = zero\npub idn (suc n) = suc n\n"),
        &g.context_text()[..40]
        &src,
        &src,
        &src,
        &src,
        &src,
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
        ("(g ?)", "(λ _. ℕ → ℕ) (λ _. ℕ → ℕ)"),
        ("(gᶠ ?)", "(λ _. ℕ → ℕ) (λ _. ℕ → ℕ)"),
        ("(λ _. _) (λ _. ℕ)", Status::Admitted, None, vec![]),
        ("(λ _. ℕ) (λ _. ?)", Status::HasHoles, None, vec!["Type 0"]),
        ("(λ _. ℕ) (λ _. _)", Status::Admitted, None, vec![]),
        ("(λ _. ℕ) _", Status::Admitted, None, vec![]),
        ("? (λ _. ℕ)", Status::HasHoles, None, vec!["Tree → Type 0"]),
        ("?", "At (x i) → F (b i)", "?", Status::HasHoles, None),
        ("?", "F (b i)", "?", Status::HasHoles, None),
        ("?", split, "?", Status::HasHoles, None),
        ("?0 0", "Tag {0}")
        ("?4", "the implicit argument {E} of `apply5`"),
        ("_ (λ _. ℕ)", Status::Admitted, None, vec![]),
        ("_", "F (b i)", "λ i j. mk (b i)", Status::Admitted, None),
        ("_", split, "λ i j. mk (b i)", Status::Admitted, None),
        ("abbrev t : Type 0\nt = Type 4294967295\n", "t"),
        ("abbrev u {ℓ} : Type 0\nu = Type (ℓ + 4294967295)\n", "u"),
        ("abbrev v : Type 4294967295 → Type 0\nv A = ℕ\n", "v"),
        ("abbrev w : Type 0\nw = Type (3 ⊔ 16777217)\n", "w"),
        ("after-a-proof", "pf"),
        ("annot", "never binds the proof"),
        ("arrow", 2_500),
        ("as", "abbrev f : N × N → N\nf = λ («as» , b). «as»\n"),
        ("as", "abbrev f : N → N → N\nf «as» bs = «as»\n"),
        ("as", "abbrev f : N → N\nf = λ «as». «as»\n"),
        ("as", "abbrev f : N → N\nf z = z\nf (s «as») = «as»\n"),
        ("Box", "do x ← box zero ; suc x", "suc"),
        ("Box", "do\n  true\n  box zero", "true"),
        ("Box", "do\n  x ← box zero\n  suc x", "suc"),
        ("Box", "do\n  x ← zero\n  box x", "zero"),
        ("case", 2_500),
        ("coe", "abbrev f : N × N → N\nf («coe» , b) = «coe»\n"),
        ("cof", 40_000),
        ("com", "abbrev f : N → N → N\nf «com» b = b\n"),
        ("com", "abbrev f : N → N\nf «com» = «com»\n"),
        ("cons", 40_000),
        ("control", "first"),
        ("data", "record «data» : Type 0 where\n  r : N\n"),
        ("f", "(λ _. ℕ → ℕ) (λ _. ℕ → ?)"),
        ("face", 2_500),
        ("fcoe", "abbrev «fcoe» : N\n«fcoe» = z\n"),
        ("globals", 10_000),
        ("group", 2_500),
        ("illTyped", "must be a type in `Type 0`"),
        ("in", "abbrev f : («in» : N) → N\nf x = x\n"),
        ("lam", 2_500),
        ("late", "does not hold"),
        ("later", 2_500),
        ("let", "abbrev «let» : N\n«let» = z\n"),
        ("let", 2_500),
        ("mods", 40_000),
        ("named", "never named"),
        ("nested", "first"),
        ("path", 2_500),
        ("pi", 2_500),
        ("prefix", 40_000),
        ("record", "data «record» : Type 0 where\n  r : «record»\n"),
        ("same-name", "ap'"),
        ("skipmods", 40_000),
        ("solved", "must be a family of types in"),
        ("swallow", ""),
        ("t", "(λ _. ℕ → ?) (λ _. ℕ → ℕ)"),
        ("tcoe", "abbrev f : N → N\nf = λ «tcoe». «tcoe»\n"),
        ("true".into(), "false".into(), "λ (k : 𝕀). true".into())
        ("tuple-pattern-λ", "B", "app2"),
        ("Type 0", format!("(k : ℕ) → ℕ → {by_cases}"), None),
        ("Type 0", format!("({by_cases}) → ℕ"), None),
        ("Type 0", format!("ℕ × {by_cases}"), None),
        ("Type 1", format!("U × {by_cases}"), None),
        ("U", format!("record {{ a : ℕ; b : {by_cases} }}"), None),
        ("U", format!("ℕ × (let j = n in {by_cases})"), None),
        ("under-elim-as", "A", "app"),
        ("under-vproj", "A", "app"),
        ("use2", ""),
        ("use4", ""),
        ("useG2", ""),
        ("ℕ", "do box zero ; x ← box zero ; box x", "box zero"),
        ("ℕ", "do\n  box zero\n  x ← box zero\n  box x", "box zero"),
        ("ℕ", format!("fact (ℕ → ℕ × {by_cases})"), None),
        ("ℕ", format!("let f : {by_cases} → ℕ = λ _. n in n"), None),
        ("ℕ", format!("let T = ℕ × {by_cases} in n"), None),
        ("ℕ", format!("same (ℕ × {by_cases}) ℕ"), None),
        ("ℕ", format!("twice (ℕ × {by_cases}) ℕ"), None),
        ("ℕ", format!("twice ℕ (ℕ × {by_cases})"), None),
        (0..3)
        (0..3)
        (0..3)
        (2, vec![pt[0], pt[1], seg[0], seg[1]]),
        (3, vec![pt[0], pt[1], seg[0]]),
        (advice.as_deref())
        (c.accepted(), format!("{:?} {errors:?}", c.stopped))
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.iter())
        (c.decls.len(), c.stopped.as_ref().map(|e| e.kind.clone()))
        (c.stopped
        (c.stopped.as_ref().map(|e| e.kind.clone()), verdicts(c), od)
        (d("M"), d("L"), d("W"), d("N"), d("D"), d("B"), d("U"))
        (d.0, &d.2[..]),
        (d.1, d.2.clone()),
        (d.errors.iter())
        (d.goals.iter())
        (d.obligations.len(), d.signature)
        (d.status, d.errors.first().map(|e| e.words().into_owned()))
        (e.expected(), e.actual())
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.expected().as_deref(), e.actual().as_deref()),
        (e.kind.clone(), e.message.finding())
        (e.message.finding(), places)
        (e.related.iter())
        (e.related.iter())
        (f.1, f.2.clone()),
        (globals.add_assumed_definition(name, &[], ty)).expect("a type")
        (kind_of("p"), kind_of("q")),
        (l.0, &l.2[..]),
        (line, col)
        (nf(&src, "c1"), nf(&src, "c2"), nf(&src, "c3")),
        (None, Some("ℕ → ℕ"))
        (None, Some("ℕ"))
        (None, Some("ℕ"))
        (None, Some("ℕ"))
        (None, Some("ℕ"))
        (o.constraints[0].lhs.as_str(), o.constraints[0].rhs.as_str()),
        (one, "f a {A = B} n = a", &mismatch, "", nowhere),
        (one, "f {A} a n {A = B} = a", &mismatch, "", last),
        (pick("f"), pick("g"), c.accepted())
        (refusal.expected.as_deref(), refusal.actual.as_deref()),
        (Solvers::Occurs { subject }, rest) => {
        (Some("?1"), Some("Big"))
        (Some("MyVec n"), Some("Bool"))
        (Some("Type 0"), None)
        (Some("Type 0"), Some("ℕ"))
        (Some("Vec ℕ 1"), Some("Vec ℕ 2"))
        (Some("ℕ → ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), None)
        (Some("ℕ"), Some("Bool"))
        (Some("ℕ"), Some("Bool"))
        (Some("ℕ"), Some("Bool"))
        (Some("ℕ"), Some("Pair ℕ ℕ"))
        (Some("ℕ".to_string()), Some("Bool".to_string()))
        (Some(EK::Scope), Some(EK::Scope)),
        (sorts, d.nparams())
        (status("forced"), status("free"))
        (Status::Admitted, &[][..]),
        (Status::Admitted, &[][..]),
        (Status::Rejected, Some("IndexMismatch")),
        (Status::Rejected, Some(EK::ExpectedRecord)),
        (Status::Rejected, Some(EK::TypeMismatch))
        (table.settle(&globals, 0, Some(d))).expect("it is what the row says");
        (two, "f a {A = B} {A = C} b n = n", &mismatch, "", nowhere),
        (two, "f {A} a {A = B} {A = C} b n = n", &mismatch, "", next),
        (two, "f {A} {A = B} a b n = n", &mismatch, "", next),
        (vec, "f (cons {n} {n = m} x xs) = m", &mismatch, "", field),
        (verdicts(&c).pop(), c.decls.last().map(|d| d.steps.kernel))
        (verdicts(c), c.stopped.as_ref().map(|e| e.kind.clone()))
        (w.0, w.1.as_deref()),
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
        ) => {
        ) => {
        )) && legend.starts_with("`?0` is the implicit argument {A} of `mk` (introduced at ")
        )) && legend.starts_with("`?ℓ0` is the level argument {ℓ} of `mkU` (introduced at "),
        ))),
        )),
        )),
        )),
        )),
        )),
        )),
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
        )]
        )]
        )]
        )],
        .2
        .clone()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Vec<_>>()
        .errors[0];
        .errors[0];
        .errors[0];
        .expect("both-sides");
        .expect("declared")
        .expect("declared")
        .expect("declared")
        .expect("declared");
        .expect("no stack overflow, no stray panic");
        .filter(|(name, ..)| holed.contains(&&**name))
        .find(|(m, ..)| m == n)
        .find(|d| d.name == "both-sides")
        .find(|d| d.name == "lateAlias")
        .find(|d| d.name == "lateCompound")
        .find(|d| d.name == "lateConst")
        .find(|d| d.name == "written")
        .find(|e| e.kind == EK::BoundaryMismatch)
        .find(|e| e.kind == EK::BoundaryMismatch)
        .find(|e| e.kind == EK::ExpectedFunctionType)
        .find(|e| {
        .find_map(|g| g.probe.clone())
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .join("../../fixtures/surface/accept/cubical/DeadInAComsLine.antt");
        .join()
        .map(|(at, said)| (at.start as usize, said.clone()))
        .map(|(at, said)| {
        .map(|(name, _, kind)| (name.as_str(), kind.clone()))
        .map(|d| {
        .map(|e| e.message.finding().to_string())
        .map(|i| format!("let b{i} : Type 0 = b{} → b{} in ", i - 1, i - 1))
        .map(|k| format!("  let n{k} : ℕ = add n{0} n{0} in\n", k - 1))
        .map(|r| match r {
        .map(|r| match r {
        .nth(1)
        .replace("?ws", "suc k")
        .replace("?xs", "suc k");
        .replace('"', "")
        .spawn(move || {
        .split(" — here ")
        .stack_size(STACK)
        .unwrap()
        .unwrap_or_else(|| panic!("no report for {n}: {v:?}"))
        .unwrap_or_else(|| panic!("{:?} {:?}", d.status, d.errors));
        .unwrap_or_else(|| panic!("{:?} {:?}", d.status, d.errors));
        .unwrap_or_else(|| panic!("{:?} {:?}", n.status, n.errors));
        .unwrap_or_else(|| panic!("{:?}", d.goals));
        .unwrap_or_else(|| panic!("{errors:?}"));
        .unwrap_or_else(|| panic!("{text}"));
        // (`?0` and `?1` are the text's two holes, the probe among them)
        // (a `use` line stands above every declaration)
        // (a hole as a whole motive: a sketch, whose goal is the motive's type)
        // (a subtype is no `Type 0`, so this one is refused; its hole is reported all the same)
        // (and a member rooted at another data signature than the first member's: told at the member that differs)
        // (and its own watch)
        // (another sort's whole motive: what the cases say decides it)
        // (each is the first such text of the block)
        // (its status, its first error's kind, its notes, and the declaration as the kernel holds it)
        // (the inner λ is the outer one's body: it meets the codomain)
        // (the scrutinee's own sort's motive: the expected type decides it, as under a λ)
        // (the table itself lets a later name be entered meanwhile; the session does not do so yet)
        // (the table itself too, and what it gets meanwhile is in view)
        // (the text says the first four places and then how many more)
        // (what a dropped try left open is not counted)
        // (whoever walks the rows passes over the empty cell)
        // a second implicit of that name stands after the next explicit argument
        // a subtype's system; a subtype is no `Type 0`
        // a system against a partial type, whose faces do not cover `j = 0`
        // in a pattern
        // located at the tube's body, not at the whole `com`
        // no repeats: written too late, or behind an implicit of that name that is still unnamed
        // on one line: the statement's text, and not the `;` beside it
        // the application that a statement stands for has the wrong type
        // the words name no flag; which limit they speak of raising is data, and the `antt` command's flag for it is said apart
        // what the branch of the visit assumed is told
        // written terms: a right side, an annotation's clash, the last statement
        5
        [
        [
        [
        ["?0", "?ℓ0"]
        ["module", "get", "make"].map(|n| {
        ["re-bound", "renamed", "a-field", "unnamed", "a-tuple"].map(first)
        ["short", "whole", "argument"].map(told),
        ["unnamed", "like-a-global", "plain", "outside", "renamed"].map(first)
        [(
        [(
        [("which_inside", no_type.clone()), ("which_below", no_type)],
        [("𝕀 𝕀".to_string(), dead_text_note("it reads `0 = 1`"))]
        [crate::elab::error::Related::Decided { placeholder, by }] => {
        [crate::matter::reason::Clause::WhatIsShown { shown, decided }] => {
        [EK::ResourceLimit]
        [true, false, true]
        ]
        ]
        ]
        ],
        ],
        ],
        ],
        ],
        ];
        _ = (hand.get(g), hand.get(g), table.get(g), table.get(s));
        _ = table.promised_looks();
        a_type_that_is_large_as_a_tree()
        a_type_that_is_large_as_a_tree()
        advised += usize::from(rw.escaped().is_some());
        again.push_str(&format!(
        again.push_str(&format!("\nabbrev back{k} : {ty}\nback{k} = {nf}\n"));
        all.map(|e| e.kind.clone()).collect()
        antt_terms::ErrorKind::CofibrationNotEntailed,
        antt_terms::ErrorKind::CofibrationNotEntailed,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(move |_| {
        antt_terms::with_large_stack(|_| {
        antt_terms::with_large_stack(|_| {
        antt_terms::with_large_stack(|_| {
        antt_text::session::print_data(&c.globals, s.data, antt_terms::StackBudget::UNLIMITED)
        antt_text::session::print_def(&c.globals, d, antt_terms::StackBudget::UNLIMITED)
        args("a", "b", "p"),
        args("a", "b", "p"),
        args("u", "u", "p"),
        args("u", "u", "q"),
        as_written(&format!("0 = i ∧ 1 = j {marker}  {marker}")),
        as_written(&format!("0 = i ∧ 1 = j {marker}")),
        as_written(&format!("0 = i ∧ 1 = {marker}")),
        as_written(&format!("0 = i ∧ 1 {marker}")),
        as_written(&format!("[0 = i ∧ (0 = {marker}")),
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
        assert!(
        assert!(
        assert!(
        assert!(!at.starts_with("com"), "{n}: located at `{at}`");
        assert!(!blames_antt, "{rest}");
        assert!(!decls.is_empty(), "{fixture}");
        assert!(!m.contains("was given its value"), "{n}: {m}");
        assert!(!message.contains("--"), "{message}");
        assert!(!ok, "{v:?}");
        assert!(!said(n).contains("write a type for"), "{n}: {}", said(n));
        assert!(admitted, "{escaped}\n{said}");
        assert!(c.accepted(), "{:?}", verdicts(c));
        assert!(c.accepted(), "{:?}", verdicts(c));
        assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
        assert!(d.errors.is_empty(), "{v:?}");
        assert!(d.goals.iter().all(|g| g.unreachable.is_some()), "{d:?}");
        assert!(d.goals[0].unreachable.is_none(), "{n}: {:?}", d.goals);
        assert!(d.notes.is_empty(), "`{}` {:?}", d.name, d.notes);
        assert!(f.errors.is_empty(), "{:?}", f.errors);
        assert!(found.starts_with(said), "{declaration}: {found}");
        assert!(m.contains(&said), "{said}: {m}");
        assert!(m.starts_with(&begins), "{name}: {m}");
        assert!(m.starts_with(&begins.replace("{F}", F)), "{name}: {m}");
        assert!(m.starts_with(begins), "{n}: {m}");
        assert!(msg.contains("16777216"), "{decl}: {msg}");
        assert!(noted[0].0.ends_with(hole), "{noted:?}");
        assert!(now[0] != as_promised[0] && now[1] != as_promised[1]);
        assert!(p.fits && p.error.is_none(), "{p:?}");
        assert!(place.starts_with(describe), "{n}: {place}");
        assert!(said.contains("write a λ"), "{said}");
        assert!(said.iter().any(told), "{empty}: {said:?}");
        assert!(spent < 100, "{name}: {spent}");
        assert!(std::panic::catch_unwind(no_row).is_err());
        assert!(std::sync::Arc::ptr_eq(held[0], held[3]));
        assert!(stopped.is_none(), "{shape} ×3: {stopped:?}");
        assert!(stopped.is_none(), "{shape}: {stopped:?}");
        assert!(table.filled(g).is_none());
        assert!(table.filled(GlobalId(3)).is_none());
        assert!(table.name_taken(&globals, "M.k"));
        assert!(vs.iter().all(|v| !limit(&v.2)), "{shape} ×3: {vs:?}");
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
        assert_eq!(&f.errors[0].kind, kind, "{clauses}: {f:?}");
        assert_eq!((d.1, d.2.clone()), (Status::Unsolved, None), "{v:?}");
        assert_eq!((e.expected(), e.actual()), (None, None), "{n}");
        assert_eq!((first, g), (GlobalId(0), GlobalId(1)));
        assert_eq!((ids(&hand), ids(&table)), (vec![g.0], vec![g.0, s.0]));
        assert_eq!((raising, flags.as_str()), (vec![limit], flag), "{message}");
        assert_eq!((table.len(), scope.entries.len()), (2, 2));
        assert_eq!(asked(&hand, &globals), now);
        assert_eq!(asked(&hand, &globals), then);
        assert_eq!(asked(&table, &globals), now);
        assert_eq!(asked(&table, &globals), then);
        assert_eq!(at, expected, "`{}` {noted:?}", d.name);
        assert_eq!(d.counters.metas_created, d.counters.metas_solved, "{d:?}");
        assert_eq!(d.errors.len(), 1, "{:?}", d.errors);
        assert_eq!(d.errors.len(), 1, "{n}: {:?}", d.errors);
        assert_eq!(d.errors[0].kind, EK::ExpectedFunctionType, "{declaration}");
        assert_eq!(d.errors[0].kind, EK::TypeMismatch, "{d:?}");
        assert_eq!(d.errors[0].kind, EK::TypeMismatch, "{n}");
        assert_eq!(d.errors[0].kind, kind, "{d:?}");
        assert_eq!(d.errors[0].kind, kind, "{d:?}");
        assert_eq!(d.errors[0].kind, kind, "{d:?}");
        assert_eq!(d.errors[0].message.finding(), message, "{n}");
        assert_eq!(d.goals.len(), 1, "{d:?}");
        assert_eq!(d.goals.len(), 1, "{n}: {:?}", d.goals);
        assert_eq!(d.goals.len(), 1, "{n}: {d:?}");
        assert_eq!(d.goals.len(), goals, "{name}: {:?}", d.goals);
        assert_eq!(d.goals[0].unreachable.is_some(), unreachable, "{n}: {d:?}");
        assert_eq!(d.status, crate::session::Status::Rejected, "{n}");
        assert_eq!(d.status, crate::session::Status::Rejected, "{n}");
        assert_eq!(d.status, Status::Admitted, "`{}` {:?}", d.name, d.errors);
        assert_eq!(d.status, Status::Admitted, "`{}` {:?}", d.name, d.errors);
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{d:?}");
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        assert_eq!(d.status, Status::HasHoles, "{name}: {:?}", d.errors);
        assert_eq!(d.status, Status::HasHoles, "{n}: {:?}", d.errors);
        assert_eq!(d.status, Status::HasHoles, "{n}: {v:?}");
        assert_eq!(d.status, Status::HasHoles, "{v:?}");
        assert_eq!(d.status, Status::Rejected, "{bad}: {d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{d:?}");
        assert_eq!(d.status, Status::Rejected, "{declaration}");
        assert_eq!(d.status, Status::Rejected, "{n}: {:?}", d.errors);
        assert_eq!(d.status, Status::Rejected, "{n}: {:?}", d.errors);
        assert_eq!(d.status, Status::Rejected, "{signature}");
        assert_eq!(e.kind, EK::NotExactSplit, "{n}: {}", e.message.finding());
        assert_eq!(e.kind, kind, "{n}: {}", e.message.finding());
        assert_eq!(e.message.finding(), format!("{says}{ending}"), "{n}");
        assert_eq!(f.status, Status::HasHoles, "{:?}", f.errors);
        assert_eq!(f.status, Status::Rejected, "{:?}", f.goals);
        assert_eq!(f.status, Status::Rejected, "{clauses}");
        assert_eq!(find(n).status, Status::Admitted, "{n}");
        assert_eq!(find(n).status, Status::Rejected, "{n}");
        assert_eq!(first(followed, n), (Status::Admitted, None), "{n}");
        assert_eq!(found, (status, kind), "{ty}: {:?}", t.errors);
        assert_eq!(found, (status, kind, goals), "as {motives}");
        assert_eq!(get(ok).status, Status::Admitted, "{ok}: {:?}", get(ok));
        assert_eq!(goals, ["T big"], "{name}");
        assert_eq!(h, GlobalId(2));
        assert_eq!(held.map(|it| it.to_vec()), written);
        assert_eq!(kind, EK::LevelTooLarge, "{decl}: {msg}");
        assert_eq!(kind_of(n), cne, "{v:?}");
        assert_eq!(kind_of(ok), None, "{ok}: {v:?}");
        assert_eq!(kind_of_in(&found, "t"), refused, "{body}");
        assert_eq!(kind_of_in(&vs, decl), Some(too_large.clone()), "{decl}");
        assert_eq!(last.notes, [note], "{src}");
        assert_eq!(look(&hand), ((kernel, Some(f)), vec![]));
        assert_eq!(look(&hand), ((KernelRef::Waiting(0), None), vec![(3, 7)]));
        assert_eq!(look(&table), ((kernel, Some(f)), vec![]));
        assert_eq!(msg(n), whole.replace("HEAD", head), "{n}");
        assert_eq!(names(&table), ["f", "g", "h"]);
        assert_eq!(names(&table), ["f", "k"]);
        assert_eq!(names(&table), ["f"]);
        assert_eq!(names, ["in", "module", "open", "get", "make"]);
        assert_eq!(noted.iter().map(|n| n.0).collect::<Vec<_>>(), [f.0]);
        assert_eq!(noted.len(), 1, "{noted:?}");
        assert_eq!(owed, waits, "{k}");
        assert_eq!(places.len(), describes.len(), "{n}: {places:?}");
        assert_eq!(r.goals.len(), 1, "{d}: {:?}", r.errors);
        assert_eq!(r.status, Status::Rejected, "{src}: {:?}", r.errors);
        assert_eq!(refusals(taken), Vec::new(), "{taken}");
        assert_eq!(scope.get(g).name, "g");
        assert_eq!(seen.expect("it ends"), ["f"]);
        assert_eq!(status(ok), Status::Admitted, "{ok}: {decls:?}");
        assert_eq!(status(ok), Status::Admitted, "{ok}: {v:?}");
        assert_eq!(status(ok), Status::Admitted, "{ok}: {v:?}");
        assert_eq!(status(ok), Status::Admitted, "{ok}: {} — {v:?}", msg(ok));
        assert_eq!(status, is, "{argument}");
        assert_eq!(status, Status::Admitted, "{name}");
        assert_eq!(status, Status::HasHoles, "{name}");
        assert_eq!(t, Some(want), "{shape} ×3: {vs:?}");
        assert_eq!(table.fill(declared, row("g")), g);
        assert_eq!(table.get(f).kernel, KernelRef::Unadmitted);
        assert_eq!(table.get(g).name, "g");
        assert_eq!(table.promised_looks(), []);
        assert_eq!(table.row_of_definition(d), None);
        assert_eq!(told, carried, "{decl}");
        assert_eq!(w.goals.len(), 1, "{:?}", w.goals);
        assert_eq!(with(&src, |c| c.accepted()), rw.escaped().is_some(), "{w}");
        at_60 - at_58 < 200 && at_120 - at_60 < 60 * 45,
        b.0,
        bad.errors[0]
        bad2.errors[0]
        beyond.contains("as printed, the first 4096 bytes of the two types are identical"),
        c.accepted(),
        c.decls
        c.decls
        c.decls
        c.decls
        c.decls.last().expect("bigLate").errors[0].message.finding()
        c.normal_form(&name).unwrap_or_else(|e| {
        c.ty("«module»") == c.ty("module") && c.ty("module").is_some()
        cons,
        crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED)
        crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED)
        crate::session::Status::HasHoles,
        cut
        d.errors.first().expect("rejected").clone()
        d.errors[0].clone()
        d.errors[0].clone()
        d.errors[0].clone()
        d.errors[0].clone()
        d.errors[0].clone()
        d.errors[0].message.finding()
        d.errors[0].message.finding()
        d.errors[0].message.finding()
        d.errors[0].message.finding()
        d.errors[0].message.finding()
        d.errors[0].words().contains("lacks an explicit argument")
        d.errors[0].words().into_owned()
        d.errors[0].words().into_owned()
        d.errors[0].words().to_string()
        d.expect("declared").errors[0].advice()
        d.goals[0].context_text()
        d.goals[0].goal.clone().expect("a type")
        dead.contains("i = 1 ↦ []") && !dead.contains("zero"),
        decls
        decls.iter().find(|d| d.name == "wrongEnd").unwrap().errors
        decls.iter().find(|d| d.name == "wrongEnd").unwrap().errors[0]
        dh.goals
        dh.goals[0].goal_text().starts_with("(unreachable"),
        dims.join(" "),
        dims.join(" "),
        drop(hand);
        e.contains("`λ` is in scope (a binder's dot is followed by a space: `λ. n`)"),
        e.kind,
        e.kind,
        e.kind,
        e.kind,
        e.kind,
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding()
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding(),
        e.message.finding().contains("deep nesting")
        e.message.finding().contains("this parameter of `MB` has type `Tag {A = ?1} nil` where `MA`'s at the same position has `Tag {A = ?0} nil` — here `?1` is the implicit argument {A} of `Tag` (introduced at ")
        e.message.finding().contains(&format!(
        e.message.finding().ends_with(
        e.message.finding().starts_with(
        e.message.finding().starts_with("`2 ⊔ ?ℓ0` ≟ `1`: these universe levels cannot be made equal, where `?ℓ0` is the level argument {m} of `Prod` (introduced at ")
        e.message.finding().starts_with("this clause writes 1 of the 2 dimension patterns, but an extension type's elements bind all its dimensions at once; ")
        e.message.finding().starts_with("this clause writes 1 of the 2 dimension patterns, but an extension type's elements bind all its dimensions at once; the signature from this pattern on is the 2-dimensional extension type `")
        e.message.finding().starts_with("this pattern needs a function (or path) type to bind, but the signature at this point is `List ?0` — here `?0` is the hole at "),
        e.message.finding().starts_with(&format!(
        e.message.finding().starts_with(&format!(
        e.span.start > 65 && (e.span.start as usize) < src(20_000).len(),
        EK::ConstructorOfWrongType,
        EK::ConstructorOfWrongType,
        EK::ConstructorOfWrongType,
        EK::ConstructorOfWrongType,
        EK::ConstructorOfWrongType,
        EK::KernelRejected(antt_terms::ErrorKind::CofibrationNotEntailed),
        ending.starts_with("`?2` is the `_` written at ")
        face.contains("[j = 1 ↦ k. hcom 0 k (N n) [] (pn n)]") && !face.contains("suc n"),
        face.contains("hcom 0 1 (M n) [] (pt n)") && !face.contains("suc n"),
        face.contains("hcom 0 1 (U n) [] (pu n)") && !face.contains("suc n"),
        faces.join(" | ")
        far.starts_with(&format!("{leads}{begins}")),
        find(n).errors[0].words().into_owned()
        first("bindsNothing"),
        first("implicitField"),
        first("mixedBinders"),
        first("openPlace"),
        first("suppliesTooFew"),
        first("tooFewFields"),
        first("unnamedBinders"),
        for (level, kind) in [(1 << 24, Some(EK::LevelTooLarge)), ((1 << 24) - 1, None)] {
        for (place, describe) in places.iter().zip(&describes) {
        for _ in 0..n {
        for _ in 0..nth {
        for d in &c.decls {
        for d in &decls {
        for d in &decls {
        for e in &scope.entries[..n] {
        for road in roads {
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("[i = 0 ∧ (0 = {marker}")
        format!("`Listℓ ℕ` ≟ `ℕ`: does not hold{late}")
        format!("`{name}` is {describe} ({at}")
        format!("data N : Type 0 where\n  z : N\n  s : N → N\n\n{body}\n")
        format!("i = 0 ∧ 1 = {marker}")
        format!("i = 0 ∧ 1 {marker}")
        format!("i = 0 ∧ j = 1 {marker}  {marker}")
        format!("i = 0 ∧ j = 1 {marker}")
        format!("this tuple pattern has 3 components, but `{matched}` has 2")
        format!("this tuple pattern has 3 components, but `{want}` has 2")
        format!("W (h {}).{last}", v.join(" "))
        format!("{HDR}{body}")
        format!("{l0}:{c0}–{l1}:{c1}")
        format!("{l}:{c}")
        format!("{l}:{c}")
        format!("{l}:{c}–{l}:{}", c + text.chars().count())
        format!("{NAT}\nabbrev t : {pis}ℕ\nt = {lams}?\n")
        format!("{NAT}g : {imps}{args}ℕ\ng {pats}= zero\n")
        forms,
        g.context_text().starts_with("x0 : ℕ\nx1 : ℕ\n"),
        get("h").goals
        get("h").goals.iter().all(|gl| gl.probe_error().is_none()),
        get("probe").goals
        get("probe").goals[0]
        Global {
        GlobalEntry {
        h : ([ i = 0 ] → A) → A
        h : Type 0
        h = ?l
        h v = a
        h.normal_note
        hand.stand_at(at_g.clone());
        hand.stand_at(before);
        hand.watch_rows();
        if d.name == "holeDisj" {
        if let Some(first) = places.first() {
        if let Some(s) = found {
        if places.len() > 4 {
        include_str!(
        include_str!(
        kind,
        kind_of("ambient"),
        kind_of("BadCorner"),
        kind_of("cofvar"),
        kind_of("constructorOfWrongType"),
        kind_of("expectedFunctionType"),
        kind_of("notStrictlyPositive"),
        kind_of("partial"),
        kind_of("tooFew"),
        kind_of("universeTooSmall"),
        kind_of("vinAt"),
        kind_of("vprojAt"),
        l.3.as_deref().unwrap().contains("[j = 1 ↦ k. pl n]"),
        large < small.max(floor) * 24,
        legend.starts_with("`?0` is the implicit argument {A} of `allNilℓ` (introduced at ")
        let (_, found) = check(&format!("{head}t : ℕ → {ty}\nt n = {body}\n"));
        let (_, legend) = m
        let (admitted, said) = admitted_and_said(&bare);
        let (admitted, said) = admitted_and_said(&escaped);
        let (describe, rest) = place.split_once(" (`").expect("a place");
        let (found, named) = (e.message.finding(), names(&e));
        let (l, c) = lines.line_col(&src, at as u32);
        let (l, c) = pos(decl, "_", nth);
        let (l, c) = pos(decl, &format!("{text}{after}"), 1);
        let (l0, c0) = lines.line_col(&src, s.start);
        let (l1, c1) = lines.line_col(&src, s.end);
        let (last, others) = decls.split_last().expect("a declaration");
        let (loose, statuses) = with(&format!("{NAT}\n{f}\n{text}"), |c| {
        let (m, places) = named(n);
        let (m, places) = named(n);
        let (msg, kind) = with(&format!("{NAT}\n{src}"), move |c| {
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut table, mut scope) = (Table::default(), GlobalTable::default());
        let (mut whole, kernel) = (Table::default(), KernelRef::Def(d));
        let (name, at) = rest.split_once("`, ").expect("a place");
        let (ok, v) = check(&src);
        let (open, close) = ("P (".repeat(n), ")".repeat(n));
        let (small, large) = (best_of_three(shape, n), best_of_three(shape, 4 * n));
        let (small, large) = (time(shape, &refusal, 5_000), time(shape, &refusal, 20_000));
        let (status, kind, message, raising, flags) = antt_terms::with_large_stack(move |stack| {
        let (stopped, vs) = run(shape, 3);
        let (stopped, vs) = run(shape, 60_000);
        let (stopped, vs) = run(shape, n);
        let (test, control) = with(&src, |c| {
        let (value, ty) = (0..n).fold(("zero".to_string(), "ℕ".to_string()), |(v, t), _| {
        let [m, l, _] = &named[..] else {
        let [place, others @ ..] = places.as_slice() else {
        let [place, others @ ..] = places.as_slice() else {
        let _ = table.get(declared.id());
        let _ = table.get(f);
        let _ = table.get(GlobalId(1));
        let _hand = table.hand(&globals);
        let all = c.decls.iter().flat_map(|d| &d.errors).chain(&c.stopped);
        let args: String = (1..=n).map(|i| format!("A{i} → ")).collect();
        let arrows = "ℕ → ".repeat(n + 1);
        let as_promised = hashes(&table);
        let asked = |t: &Table, globals: &antt_terms::Globals| {
        let at = &src[d.errors[0].span.start as usize..d.errors[0].span.end as usize];
        let at = d.errors[0].span;
        let at = src.find(&format!("{n} = let y = mk")).expect("written")
        let at: Vec<&str> = noted.iter().map(|(at, _)| at.as_str()).collect();
        let at_g = table.stand();
        let back = table.stand_at(at_g);
        let bare = escaped.replace(&format!("«{word}»"), word);
        let before = table.stand();
        let binders: String = (0..n).map(|i| format!("(d{i} : Unit) ")).collect();
        let binders: String = (0..n).map(|i| format!("(d{i} : Unit) ")).collect();
        let blames_antt = with(&src, |c| {
        let body = match shape {
        let body = match shape {
        let bound = table.group_binds(&[], &x);
        let c = antt_terms::with_large_stack({
        let c = antt_terms::with_large_stack({
        let c = check_file(
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = checked(text);
        let c = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = crate::session::check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = crate::session::check_file(text, antt_terms::StackBudget::UNLIMITED);
        let c = crate::session::check_file_with(
        let c = crate::session::check_file_with(&src, crate::session::CheckOptions::on(stack));
        let c = crate::session::check_file_with(&src, crate::session::CheckOptions::under(limits));
        let clash = format!("on the face `j = 0` the case `{name} (loop i) (seg n j) k` gives `");
        let col = src[..i].rsplit('\n').next().unwrap().chars().count() + 1;
        let crate::matter::type_mismatch::Finding::OfATerm { reason, .. } = &**found else {
        let d = (decls.iter()).find(|d| d.name == n).expect("declared");
        let d = (decls.iter()).find(|d| d.name == n).expect("declared");
        let d = (decls.iter()).find(|d| d.name == n).expect("declared");
        let d = (decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
        let d = an_axiom(&mut globals, "L.f");
        let d = an_axiom(&mut globals, "M.f");
        let d = c
        let d = c
        let d = c
        let d = c.decls.iter().find(|d| d.name == "asVar").expect("asVar");
        let d = c.decls.iter().find(|d| d.name == "cE").unwrap();
        let d = c.decls.iter().find(|d| d.name == "L").expect("L");
        let d = c.decls.iter().find(|d| d.name == "oneDimension");
        let d = c.decls.iter().find(|d| d.name == "r").expect("reported");
        let d = c.decls.iter().find(|d| d.name == "r").expect("reported");
        let d = c.decls.iter().find(|d| d.name == "t").unwrap();
        let d = c.decls.iter().find(|d| d.name == "test").unwrap();
        let d = decls
        let d = decls
        let d = decls
        let d = decls
        let d = decls
        let d = decls
        let d = decls
        let d = decls.iter().find(|d| d.name == "wrong").expect("wrong");
        let d = decls.iter().find(|d| d.name == n).expect("a report");
        let d = decls.iter().find(|d| d.name == n).expect("a report");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).expect("declared");
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap();
        let d = decls.iter().find(|d| d.name == n).unwrap_or_else(|| {
        let d = decls.iter().find(|d| d.name == name).expect("declared");
        let d = decls.iter().find(|d| d.name == name).expect("declared");
        let d = get(bad);
        let d = get(n);
        let d = get(name);
        let d = of(n);
        let d = of(n);
        let d = v.iter().find(|(n, ..)| n == m).expect("a member");
        let d = |n: &str| {
        let decided = (d.errors[0].related.iter())
        let declared = table.declare(&mut scope, entry("g"));
        let declared = table.declare(&mut scope, entry("g"));
        let decls = with(&src, |c| c.decls.clone());
        let decls = with(&src, |c| c.decls.clone());
        let decls = with(&src.replace("#3", three), |c| c.decls.clone());
        let decls = with(&text(n), |c| c.decls.clone());
        let decls = with(src, |c| c.decls.clone());
        let e = &c.decls.iter().find(|d| d.name == "t").expect("t").errors[0];
        let e = &d.errors[0];
        let e = &d.errors[0];
        let e = &decls.iter().find(|d| d.name == n).unwrap().errors[0];
        let e = d
        let e = d.errors.first().expect("an error");
        let e = error(n);
        let e = first(n);
        let e = first(n);
        let e = said(&format!("\nabbrev lv {{{sign}}} : Type 1\nlv = Type 0\n"));
        let early = an_axiom(&mut globals, "M.f");
        let ending = if said.is_empty() {
        let errors = c.decls.iter().flat_map(|d| &d.errors).collect::<Vec<_>>();
        let escaped = match src.split_once('\n') {
        let expected: &[&str] = if d.name == "dead" {
        let f = c.decls.iter().find(|d| d.name == name).expect("declared");
        let f = c.decls.iter().find(|d| d.name == name).expect("declared");
        let f = table.enter_row(&mut scope, Global { kernel, ..row("f") });
        let f = table.enter_row(&mut scope, Global { kernel, ..row("f") });
        let f = table.enter_row(&mut scope, of("f", early));
        let f = table.enter_row(&mut scope, row("f"));
        let f = with(&src, |c| c.decls.iter().find(|d| d.name == "f").cloned()).unwrap();
        let first = table.enter_row(&mut scope, row("f"));
        let first = |n: &str| {
        let first = |n: &str| {
        let floor = std::time::Duration::from_millis(30);
        let followed = ["λ y. sq _ y", "λ i. me (a, a) i", "λ i. lp i"];
        let found = (t.status, t.errors.first().map(|e| e.kind.clone()));
        let found = d.errors[0].message.finding();
        let found = with(&src, |c| {
        let found = with(&src, |c| {
        let found = with(&src, |c| {
        let from = src.find(&format!("\n{decl} =")).expect("declared") + 1;
        let g = declared.id();
        let g = table.enter_row(&mut scope, of("g", late));
        let g = table.enter_row(&mut scope, row("g"));
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("member").steps;
        let GlobalEntry { name, kind, site } = entry(name);
        let globals = antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED);
        let goals: Vec<String> = goals.into_iter().map(String::from).collect();
        let h = table.enter_row(&mut scope, row("h"));
        let hand = table.hand(&globals);
        let hashes = |t: &Table| [f, s].map(|it| t.rhash(&globals, it));
        let header = table.header_aside();
        let held = ids.map(|g| &table.get(g).telescope);
        let i = i - needle.len();
        let ids = written.clone().map(|telescope| {
        let ids = |t: &Table| Vec::from_iter(t.rows_watched().into_iter().map(|it| it.0));
        let imps: String = (1..=n).map(|i| format!("{{A{i} : Type 0}} → ")).collect();
        let is = if admitted {
        let kernel = KernelRef::Def(d);
        let kernel = table.waits(crate::elab::Waiting {
        let kind = kind_of_in(&v, n);
        let lams: String = (0..n).map(|i| format!("λ x{i}. ")).collect();
        let late = an_axiom(&mut globals, "M.g");
        let level = ts.level(antt_terms::level::Level::constant(0));
        let limits = antt_terms::store::Limits::on(stack).with_max_steps(500_000);
        let line = src[..i].matches('\n').count() + 1;
        let look = |t: &Table| {
        let m = &d.errors[0].message.finding();
        let m = &d.errors[0].message.finding();
        let m = d.errors[0].message.finding();
        let m = first(n);
        let m = msg(n);
        let meanwhile = an_axiom(&mut globals, "M.k");
        let message = &f.errors[0].message.finding();
        let mut big = String::from("nil");
        let mut clauses = reason(n);
        let mut cut = GlobalTable::default();
        let mut globals = crate::session::kernel::judged(antt_terms::Globals::on(
        let mut globals = crate::session::kernel::judged(antt_terms::Globals::on(
        let mut globals = crate::session::kernel::judged(antt_terms::Globals::on(
        let mut hand = table.hand(&globals);
        let mut hand = table.hand(&globals);
        let mut i = from;
        let mut said: Vec<String> = places.iter().take(4).cloned().collect();
        let mut v: Vec<String> = vec!["u".into(); n];
        let n = "data N : Type 0 where\n  z : N\n  s : N → N\n";
        let n = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
        let n = (0..depth).fold("zero".to_string(), |n, _| format!("(suc {n})"));
        let n = (passes + stops) / 2;
        let names =
        let names = |t: &Table| -> Vec<String> { t.rows().map(|(_, r)| r.name.clone()).collect() };
        let names: String = (0..n).map(|i| format!("d{i} ")).collect();
        let names: String = (0..n).map(|i| format!("d{i} ")).collect();
        let names: Vec<String> = c.decls.iter().map(|d| d.name.clone()).collect();
        let no_row = std::panic::AssertUnwindSafe(|| table.kernel_of(GlobalId(7)));
        let note = (
        let noted = notes_on(&src, &decls, &d.name);
        let noted = notes_on(&src, &decls, n);
        let noted = table.rows_watched();
        let now = hashes(&table);
        let now = std::array::from_fn(|k| k != 4 && k != 5);
        let od = c.decls.iter().find(|d| d.name == "od").map(|d| {
        let of = |name: &str, d| Global {
        let other = v.iter().find(|(n, ..)| n == other).expect("the other");
        let owed = format!("{name} (loop i) (seg n j) zero = zero");
        let owed: Vec<&str> = p.owed.iter().map(|w| w.text.as_str()).collect();
        let p = w.goals[k].probe.as_ref().expect("a probe");
        let pats: String = (1..=n).map(|i| format!("a{i} ")).collect();
        let pick = |n: &str| c.decls.iter().find(|d| d.name == n).unwrap().clone();
        let pis: String = (0..n).map(|i| format!("(x{i} : ℕ) → ")).collect();
        let places = (e.related.iter())
        let places: Vec<String> = (e.related.iter())
        let r = c
        let r = c.decls.iter().find(|d| d.name == "r").expect("r");
        let refused = (c.stopped.iter()).chain(c.decls.iter().flat_map(|d| &d.errors));
        let refused = match &stopped {
        let roads: [&dyn Fn(&Table); 8] = [
        let s = d.errors[0].span;
        let s = src(n);
        let s = table.enter_row(&mut scope, set);
        let said = first(short, n).1.expect(n);
        let said = format!(
        let said = refusals(empty);
        let same = format!("{OTHER} ").repeat(n);
        let scrutinee = format!("{}t{}", "(w ".repeat(calls), ")".repeat(calls));
        let seen = std::thread::scope(|s| s.spawn(move || names(&hand)).join());
        let set = Global {
        let shown = found.map(|s| &src[s.start as usize..s.end as usize]);
        let Some(crate::matter::Matter::TypeMismatch(found)) = d.errors[0].message.matter() else {
        let sorts: Vec<String> = d.sorts.iter().map(|s| s.name.to_string()).collect();
        let src =
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!(
        let src = format!("{NAT}\n{sig}{clauses}\n");
        let src = format!("{NAT}\n{}\n", shape(&vec!["i = 0 ↦ zero"; n].join(" | ")));
        let src = format!("{nat}{rest}\nafter : ℕ\nafter = zero\n");
        let src = format!("{pre}\nabbrev t : {ty}\nt = {block}\n");
        let src = format!("{TREE_AND_FOREST}a : Tree → ℕ\na t = elim t as {motives} {cases}\n");
        let src = format!("{TREES}{bad}");
        let src = program(shape, n);
        let src = src
        let src = src.replace("#1", one).replace("#2", two);
        let src = std::fs::read_to_string(accept.join(format!("{fixture}.antt"))).expect(fixture);
        let stack = antt_terms::StackBudget::at_thread_entry(bytes);
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        let start = src.find(before).expect(before) + before.len();
        let status = with(&text, |c| c.decls.last().expect("t").status);
        let status = |n: &str| {
        let steps = d.steps.kernel;
        let t = vs.iter().find(|v| v.0 == "t").map(|v| v.1);
        let t = with(&src, |c| c.decls.last().expect("t").clone());
        let text = (src.replace("= ?wz", "= zero").replace("= ?ws", "= suc k"))
        let text = format!(
        let then = std::array::from_fn(|k| k <= 5);
        let told = v.iter().find(|(n, ..)| n == told_at).expect(told_at);
        let told = |(name, message): &(String, String)| {
        let told: Vec<String> = with(&format!("{NAT}\n{decl}\n"), |c| {
        let ts = globals.terms();
        let ty = ts.add(antt_terms::syntax::Tm::Type(level));
        let w = c.decls.iter().find(|d| d.name == "w").expect("declared");
        let w = format!("«{}»", rw.spelling());
        let want = if shape == "apppat" {
        let written =
        let x = crate::elab::Binds {
        listed[4],
        live.goals
        live.goals.iter().all(|g| g.probe_error().is_none()),
        loose[0].starts_with("`pub` goes on a signature"),
        m,
        m,
        m.0,
        m.contains("the expected type `(x : ℕ) → (y : ℕ) → Eq x y` ends in"),
        m.ends_with(&format!(
        m.ends_with(&format!(
        m.ends_with(&format!(
        m.starts_with(
        m.starts_with("`Listℓ {?ℓ0} ?0` ≟ `ℕ`: does not hold"),
        m.starts_with("expected type `Bool`, but this has type `Listℓ {?ℓ0} ?0` — here `?0` is ")
        m.starts_with("the implicit argument {F} of `app` (`?1`, introduced at ")
        m.starts_with("this binder is annotated `Pair ?0 Bool` but the function's domain at this binder is `Pair ?0 ℕ` — here `?0` is "),
        m2.contains("), `?1` is the implicit argument {B} of `apply` (introduced at "),
        m5.contains("`?3` is the implicit argument {D} of `apply5`"),
        match &*name {
        match &kinds(n)[..] {
        match (n, others) {
        match (n, others) {
        match at {
        match clauses.remove(0) {
        match d.errors[0].related.as_slice() {
        matches!(
        matches!(
        matches!(&ill_typed, (Solvers::Universe { family: false, .. }, rest) if rest.is_empty()),
        matches!(&solved, (Solvers::Universe { family: true, .. }, rest) if rest.is_empty()),
        matches!(refused[..], [(name, _, Some(EK::IndexEquationNotSolved))] if name == "bound_before"),
        message("half")
        message("half").ends_with("none of them holds on all of `i = 1`; add a face for `i = 1`"),
        message("hcomSub")
        message("hcomSub").starts_with("`hcom` composes in a Kan type (one in some `Type ℓ`), but"),
        message("many")
        message("many").ends_with(
        message("none")
        message("none").ends_with(
        message("short"),
        message("under"),
        message("underEmpty")
        message("underEmpty").starts_with("the empty system `[ ]` is defined nowhere, but here"),
        message("vinAt")
        message("vinAt").starts_with(
        message("vprojAt")
        message("vprojAt").starts_with(
        message.contains("raise the step limit") && !message.contains("--"),
        message.starts_with(said)
        messages[0],
        messages[1],
        messages[2],
        messages[3],
        messages[4],
        msg("ambient")
        msg("ambient")
        msg("ambient").contains("(i : 𝕀) → (A [ k = 0 ↦ u ])"),
        msg("lineNotCube")
        msg("lineNotCube").contains("η-expand"),
        msg("lineNotCubeWhose")
        msg("lineNotCubeWhose").contains("η-expand it: `λ i. e i`; here `?0` is the implicit argument {B} of `useFree` (introduced at "),
        msg("partial")
        msg("partial")
        msg("partial").contains("applied to 1 dimension(s)"),
        msg("shows-none"),
        msg("tooFew")
        msg("tooFew")
        msg("tooFew").contains("binds 1 of the 2 dimensions"),
        msg.contains("`?1` is the implicit argument {b} of `f`"),
        n.0,
        n.goals
        n.goals.iter().all(|gl| gl.probe_error().is_none()),
        names(e).iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
        names.map(|n| {
        nf(
        None => vs.iter().any(|v| {
        notes_on(&src, &decls, "dead"),
        notes_on(&src, &decls, "dh"),
        notes_on(src, &decls, "t"),
        od,
        of("written")
        of("written").status,
        one > 100 && two < one + one / 4,
        Origin::Implicit { binder, head } => {
        other => panic!("levels: {other:?}"),
        other => panic!("occ: {other:?}"),
        other => panic!("scoped: {other:?}"),
        other => panic!("{other:?}"),
        other => panic!("{other:?}"),
        other => panic!("{other:?}"),
        p.goal.as_ref().unwrap().normal.as_deref(),
        p.normal_note
        panic!("arity: {e:?}")
        panic!("levels: {m} / {places:?}")
        panic!("no matter")
        panic!("no sort {name}")
        panic!("pruned: {places:?}")
        panic!("{d:?}")
        panic!("{found:?}")
        place,
        probe.error
        probe.error.as_ref().is_some_and(|m| m.ends_with(&format!(
        probed.errors
        probed.status,
        quoted,
        r.goals[0].clone()
        r.goals[0].goal.as_ref().and_then(|s| s.normal.as_deref()),
        reason.0.clone()
        refusal.related
        refusal.starts_with("on the face `i = 0` the case `wind (loop i)` gives `suc (idn {A = ℕ} (?1 0))`, where `0` is wanted (at type `ℕ`): a clause for the path constructor `loop` must agree there with the clauses for its end points — here `?1` is the `_` written at "),
        refused
        refused,
        refused,
        refused,
        refused.map(|e| e.words().into_owned()).collect::<String>()
        refused_on_a_stack_of(4 << 20, src(50_000)),
        right.fits && right.owed.is_empty() && right.unchecked.is_none(),
        s.normal.as_deref(),
        said("its-own-type")
        said("its-own-type").ends_with(
        said("under-variables")
        said("under-variables").contains("write a type for `r`"),
        said.contains("on the face `j = 0` the case `w (loop i) (seg n j) k` gives `"),
        said.iter()
        said.starts_with(leads) && said.contains(goes_on),
        server.starts_with("the implicit argument {k} of `app2`"),
        short.message.finding()
        short.message.finding().contains(" is expected (apply it to all its fields and its dimension(s)); here `?0` is the implicit argument {R} of `useQ` (introduced at "),
        sides("shows-none"),
        sides("shows-two"),
        Some("(A : Type 0) → (a : A) → Diag A a")
        Some("(A : Type 0) → (𝕀 → A) → Free A")
        Some("(A : Type ℓ) → (a : A) → (b : A) → Path A a b → Path A b a")
        Some("(i : 𝕀) → [ i = 0 ] → Bool")
        Some("(j : 𝕀) → [ j = 0 ∨ j = 1 ] → [ j = 1 ] → Bool")
        Some("Vec ℕ (suc (suc n))"),
        Some("Vec ℕ (suc (suc x))"),
        Some("Vec ℕ 2")
        Some("{A : Type ℓ} → {B : Type ℓ} → {C : Type ℓ} → (B → C) → (A → B) → A → C")
        Some("λ A B. A × A × B")
        Some((
        Some(("t".to_string(), Status::Rejected, Some(limit)))
        Some(e) => e.kind == EK::ResourceLimit,
        Some(EK::ConstructorOfWrongType)
        Some(EK::DependsOnUnadmitted),
        Some(EK::DependsOnUnadmitted),
        Some(EK::ExpectedFunctionType)
        Some(EK::ExpectedFunctionType),
        Some(EK::ExpectedFunctionType),
        Some(EK::KernelRejected(antt_terms::ErrorKind::BoundaryMismatch))
        Some(EK::KernelRejected(antt_terms::ErrorKind::ExpectedVType)),
        Some(EK::KernelRejected(antt_terms::ErrorKind::ExtBoundaryScope))
        Some(EK::KernelRejected(antt_terms::ErrorKind::ExtBoundaryScope)),
        Some(EK::KernelRejected(antt_terms::ErrorKind::InvalidSignature))
        Some(EK::KernelRejected(antt_terms::ErrorKind::TypeMismatch)),
        Some(EK::NotStrictlyPositive)
        Some(EK::Unsupported)
        Some(Status::Admitted)
        src[s.start as usize..s.end as usize].to_string()
        started.elapsed()
        started.elapsed()
        started.elapsed() < std::time::Duration::from_secs(20),
        started.elapsed() < std::time::Duration::from_secs(20),
        Status::Admitted,
        Status::Admitted,
        Status::Admitted,
        Status::Admitted,
        Status::Admitted,
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/accept");
        std::thread::Builder::new()
        std::thread::Builder::new()
        std::thread::Builder::new()
        steps < 850,
        steps_of_same(&src)
        super::with_large_stack(move |stack| {
        t.notes
        t.notes.iter().any(|(_, said)| said.contains(of_the_block)),
        t.rows().map(|(_, r)| r.name.clone()).collect()
        t_k > 0 && f_k > 0 && t_e > 0 && f_e == 0,
        table.break_promise(f, row("f"));
        table.came(&[antt_terms::globals::ItemRef::Def(late)]);
        table.enter_row(&mut scope, of("k", meanwhile));
        table.enter_row(&mut scope, row("f"));
        table.enter_row(&mut scope, row("f"));
        table.group_declares(["f", "g"].into_iter());
        table.group_declares(["h◌", "f"].into_iter());
        table.group_done(bound);
        table.header_back(header);
        table.header_read(crate::elab::HeaderSays {
        table.home.prefix = "M.".into();
        table.installed(&globals, &[], &[d]);
        table.its_hash_is(f, whole.rhash(&globals, f));
        table.keep(g);
        table.opens_brought(["o"].into_iter());
        table.opens_brought(["p", "o"].into_iter());
        table.promise(f, &[]);
        table.promise(g, &[]);
        table.stand_at(back);
        table.watch_rows();
        table.watch_rows();
        text.contains("on the face `i = 0` the case `ec (loop i) x''` gives `")
        text.contains("on the face `i = 0` the case `ec (loop i) x''` gives `")
        took < std::time::Duration::from_secs(60),
        u.0,
        v.iter()
        v.iter()
        v.iter().filter(|(_, s, _)| *s == Status::Admitted).count(),
        v.iter().find(|(m, ..)| m == "T").unwrap().2,
        v.iter().find(|(n, ..)| n == "f1").unwrap().2,
        v.iter().find(|(n, ..)| n == "h").unwrap().2,
        v[0] = a.into();
        v[67] = b.into();
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![(
        vec![(
        vs.iter().all(|v| !matches!(
        vs.iter().all(|v| v.1 == Status::Admitted),
        vs.iter().all(|v| v.1 == Status::Admitted),
        w.errors[0].message.finding()
        w.errors[0].message.finding().starts_with("where `")
        w.goals[0].probe.clone().expect("a probe")
        whole.enter_row(&mut GlobalTable::default(), Global { kernel, ..row("f") });
        with(&format!("{src}{more}"), |c| {
        with(&src, |c| c.normal_form("S")).ok().as_deref(),
        with(&src, |c| c.ty("allFace")).as_deref(),
        with(&src, |c| c.ty("compose")).as_deref(),
        with(&src, |c| c.ty("diagIn")).as_deref(),
        with(&src, |c| c.ty("g3")).as_deref(),
        with(&src, |c| c.ty("sym")).as_deref(),
        with(&src, |c| c.ty("toFree")).as_deref(),
        with(&src, |c| {
        with(&src, |c| {
        with(&text, |c| {
        with(src, |c| {
        with(src, |c| {
        |c| {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        } else {
        } else {
        } else {
        } else {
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
        })
        })
        }),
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
      k : At k
      k : B
      ma : X → MB → MA
      mb : MA → MB
      me : MB
      swap : (x : B) (i : 𝕀) → B [ i = 0 ↦ n ∷ m ∷ x | i = 1 ↦ m ∷ n ∷ x ]
      where
      where
      ◌∷◌ : ℕ → B → B
    #[should_panic(expected = "after the cache had asked for its name")]
    #[should_panic(expected = "was read before it was filled")]
    #[should_panic(expected = "was read, and the table has 1 rows")]
    #[should_panic(expected = "while another thread reads it")]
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
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    (d.notes.iter())
    )
    )
    )
    ));
    ));
    ));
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
    ); // ℕ, Bool, id, implicitRequired, fine
    // ("pruned" is refused by a place that is not converted yet, "this `mk` lands at index …": its reason's words are held to the data where the clause is made)
    // ("the `_` at L:C": the `nth` written placeholder of `decl`)
    // ("the text at L:C–L:C'": the first `text` of `decl` that is followed by `after`)
    // ("this constructor builds a `D`, but the expected type is `T`" carries `T` as
    // (6,000 bytes in: the pair that differs leads)
    // (600 bytes in: within the cap, as ever)
    // (90,000 bytes in)
    // (`app7`'s level was open when `?0 0 ≟ Tag` was recorded; the last argument solved it. `Tag`'s level is always printed:
    // (`h`'s probe `{! suc n !}` beneath the dimension-abstracted case: not refused)
    // (`w`'s binder prints anonymously: the type after it does not mention it)
    // (`{F}` stands for the family's long name)
    // (`ℕ` has a third constructor, without which the closed terms would be shown in digits, which are short)
    // (a 30 ms floor for timer noise: with it the bound is 0.72 s at the least, and the quadratic
    // (a `mutual` block's data declarations share one parameter telescope: the first one's is
    // (a clause with a pattern more than its signature has arguments)
    // (a comparison that had to wait and was found false at the declaration's end says it too: `f`
    // (a constructor name two data types share: the message names both, so there is no `actual`)
    // (a declared name, asked after as it is written)
    // (a definition is asked for by its name, or as it is written and printed)
    // (a hole's contents that do not fit: the probe's message says it too, and `refusal` beside
    // (a name on the line that is a variable, and no definition, is refused)
    // (a refusal behind a second block costs the next declaration nothing)
    // (a type written through a definition does not say its data type: the message names it too)
    // (a variable more costs some 35 steps, so sixty of them some 2,100)
    // (a variable written like an item of the module keeps its name)
    // (against the data type itself there is no binder to speak of)
    // (an implicit and an argument the clause does not name print by their declared names; the text can write neither as it stands, and each is told of in its own way)
    // (an implicit field left out is counted among the fields, so the message says so)
    // (and in the finding's reason: `crate::matter::reason`)
    // (and not when the late refusal's sides show nothing of the `_` decided elsewhere)
    // (and the other way about: the operator is not found by the atom's spelling)
    // (and the same two places as data, for a program that reads the report: s7 §7.2 `related`)
    // (and the two sides as data, as printed: the report's `expected` and `actual`, s7 §7.2)
    // (antt derives names out of the type's, the constructors' and the fields' names)
    // (as a hypothesis line prints it: bracketed, the cut inside a parenthesis)
    // (as data all five are listed, each with what it is: the report's `related`, s7 §7.2)
    // (both sides: what the application has is `actual`, what is expected of it `expected`)
    // (by the end every level metavariable is solved, so the pair is closed and there is nothing to
    // (cut after a whole equation, in the middle of one, and right after its `=`)
    // (each advises the type's own dimension, not the one that was written)
    // (each place as the prose writes it: "(`?N`, introduced at L:C)" with what it stands for)
    // (every marker at the end is left as printed, with the spaces between)
    // (how often the first error's legend tells of a placeholder, and how many such places the error has as data)
    // (in a mix the unnamed one is `_`, so the list stays as long as the count)
    // (inside a `mutual` block a member's error is the block's)
    // (line and column, as messages print them, of the `nth` occurrence, from 1, of `needle` at or
    // (no λ serves where the blank is the caller's)
    // (nothing is expected of the `elim` but `{B}`'s metavariable, the same in every case; at the outermost call's end `zero`, checked against it,
    // (nothing is wrong with `dh`, and it is not finished either: a `?` stands in its text)
    // (one metavariable solved later and one never: the solved one is filled in all the same)
    // (one note, about the outer tube: the inner one goes with it)
    // (refused late, as it should be: `F zero` is a `Pair`, not `ℕ`)
    // (successors on a variable, whose text is longer than a message quotes: on `zero` they would be shown in digits)
    // (text under a face that can never hold is not elaborated, ill-typed as here or not: the
    // (the cap shown, `1`, is the value the first `com` decided for the written `_`: the
    // (The enclosing clause wrote `q`; the helper's own `q` hides it. No pattern on the left of the helper's clause passes it over, so nothing is said of naming it there.)
    // (the error lies in F's text, so F's report carries it; T shares the verdict)
    // (the fastest of three)
    // (the fastest of three: the machine is shared)
    // (the hole's type was `?1` when it was met; `zero` then made it ℕ)
    // (the kernel's own words for a data declaration whose eliminators outgrow the step limit: the same holds of them)
    // (the match on the vector determines its length to be `zero`, where the clause writes `true`: it is told as any wrong constructor is, and so has its `actual`)
    // (the note on a clause with a block says what becomes of the block)
    // (the place the ending names is in the refusal's data too)
    // (the placeholder stands in the module telescope, before the first member: reported on it;
    // (the same `?0` shows on both sides: the legend says it once)
    // (the sentence's own two sides are cut where they were)
    // (the solver's own clause, which comes first, and the clauses after it)
    // (the text; what stands right before the place of the note; what the note points at; the four parts of its words)
    // (the two values clash at their first components, before anything open is met)
    // (the type a pattern is matched against is `expected`, though the message's words are "this binds a":
    // (two variables of one name: the mark goes inside the atom, and the print is a term that antt takes)
    // (what is advised, done: the type is shown by the text's own name, and nothing more is said)
    // (what the motive GIVES at the scrutinee is named first, the goal second)
    // (what to write instead comes after the legend, as the error's advice)
    // (where that implicit was introduced is one of the error's places: s7 §7.2's `related`)
    // (where the clash lies behind the hole, in a case that goes on to match a later argument, the probe is refused too)
    // (with `ec`'s hole filled its probe is refused)
    // (With the hole in the scrutinee, or in a motive, nothing is refused: a sketch with the one goal.)
    // `?ℓ0` of `y`: pair and reason are both printed at the end and both say `?ℓ0`
    // `expected` and `D` as `actual`)
    // `idf`'s `{A : Type ℓ}`, so the refusal is at the cap, before any `hcom` is made at one
    // `k3 i true _` at goal Bool: the `_` is the second Bool, left undetermined — not the proof
    // `n` arguments alike, each of sixty bytes and a space, and then the one that differs
    // `sizeF` is admitted as `Π (A : Type 0) (w : ℕ). Forest A → ℕ`
    // `t`'s own verdict — and located
    // `𝕀` and `𝔽` are no values of an implicit: these three are definite, and advise no edit to it
    // a bare constructor with an implicit field: the field a metavariable, the rest its Π
    // a block inside an anonymous module: the module's telescope leads every declaration of it,
    // a block with no declaration in it (fixity lines only) admits nothing and does not crash
    // a boundary mismatch on the diagonal face is caught by the elaborator's own comparison of the
    // a closed parameter at the top level: the empty common context's case
    // a constructor of a REJECTED data type under an undetermined expected type depends on that
    // a constructor that its data type declares twice is entered once: a later use has one candidate of
    // A cost guard and no more.
    // a duplicate data declaration enters nothing: the first one's constructors still synthesize
    // a face may reach further than ψ
    // a face that holds only by an enclosing face covers; a ψ that cannot hold needs no face
    // a first walk (the hole at `?A`) STOPS at `n`, which the rest of the type mentions; the
    // a group failing because it redeclares an enclosing module's parameter enters nothing: the
    // a hole UNDER `suc`, not as the body: the case stands for the later ones as an opaque
    // a keyword in a message's prose is no name: an `elim` outside any clause goes by its keyword,
    // A late failure's two values are printed as recorded, their levels not substituted; a level
    // a level equation that waited and failed; the pair shows what the reason names: nothing follows
    // a level error the elaborator leaves to the kernel comes back with the kernel's kind
    // a level metavariable solved to another open one is shown, and listed, as that one
    // a level metavariable, after the term metavariable the text shows
    // a level parameter written escaped; the two signs of level expressions are no level names
    // a level-polymorphic block: one {ℓ} list for the signature, on every entered name, so uses
    // a member of a `mutual` block (its task does not go through `run_recording`) too —
    // a metavariable solved by then, a sole candidate of another universe, and a comparison that
    // a name in an anonymous module clashing with the enclosing block: one error, at the name
    // a parse error stops the file where it is
    // a path constructor of one dimension short of it: the function of its fields into the path that it is
    // a pretype cannot be let-bound as a value: an error, not a panic in read-back
    // a pretype whatever its `_` becomes is refused by its shape, the `_` still open
    // A probe there is asked of the case's faces. The match on `k` stands inside the cube, so a face is one comparison for both clauses of `seg`, and it meets a hole first: neither probe is
    // a reason about universe levels shows its `?ℓN` inside a level, and says after the two
    // a remainder of a pruning names two, the subject first: each is in the message as listed
    // a scope-rejected level-parametrized name used with its levels: depends-on-unadmitted
    // a second explicit argument where the function (after its silent proof) takes one: rejected
    // a solution's universe is told where the two types meet (of `P i` the formers say nothing, and the codomain's says enough)
    // a tube whose own face splits: the overlap is checked, and worded, per branch of that face
    // A tuple pattern in a clause beside one that has a constructor there: no argument can be matched first, and the refusal says of which two kinds the patterns are. It is made before the
    // a type not yet known at the `hcom` would be decided by its cap: a pretype never solves
    // a type under hypotheses that contradict each other is text in a dead position: nothing of it
    // a type with a face dead in one branch of an enclosing disjunction is one type
    // a universe that shows a level metavariable: `{A}` is solved to ℕ under the Π, where the sort
    // a V type and a data type are: whose implicit it is and how to give it. (Nothing in these applications decides it: where a
    // a wrong endpoint on the η-built λ is the elaborator's own located boundary error
    // a λ at a `[φ] →` goal binds the NEXT argument (the Bool), the proof being silent: `o` is
    // AFTER an explicit one, applied up to it (the skeleton inserts it) or bare (a plain Π, every
    // after the line `decl = …`)
    // already normal: nothing added
    // an `elim [ … ]` right after `λ {n}.` is still in tail position of the signature
    // an error's terms, a goal's context and type, a missing case's pattern
    // an omitted level argument is a level metavariable (spec §5.5), determined here by the
    // an under-applied path constructor against its own data type: the hint, then what the
    // and as a plain argument that a later argument's type mentions
    // and every declaration of the block is rejected with it
    // and its hole under a disjunction is still ONE goal (the branch merge runs after)
    // and what is no qualified name at all is shown as it is written
    // applied to some of its fields, the implicit one omitted or named; with an implicit field
    // are reported
    // argument's type is looked at, so it carries no type. (Alone in its function such a pattern is refused for its type, as `tuple-at-function` is.)
    // B := ℕ × ℕ from the signature's result, before the λ is read
    // binder then written at the `let`-bound value, which has no skeleton): a function head,
    // by substitution (a β-redex), not read back as `f 0` in one branch
    // cannot be made equal")
    // com computes at a data type: empty tubes give the carried cap, agreeing tubes likewise
    // cons lands in Vec ℕ (suc zero), not Vec ℕ zero: the kernel compares the target's indices
    // constant of its method type, read back as `suc ?np` where a later case or probe meets it
    // constructor field are the type errors they are at any length (`s` takes one argument),
    // data; the hole stays one)
    // decides it, as in `ap'' (λ r. zero) _`. What is left open is the `_`, at ℕ.)
    // each declaration below is rejected for the reason its name says; the rest of the file
    // each member's report carries its OWN admission's kernel steps (so the block's members sum
    // each printed type and normal form, put back as a declaration under the program
    // elaborating as a function of that signature would
    // every branch of ψ that no face reaches is named
    // every level by necessity)
    // explain; before, the reason's own sentence followed: "… — the universe levels `1` and `2`
    // failed only once it was woken: the reason's one place, as the message writes it; the late
    // for the parameter that mentions the implicit, and the expected type decides
    // forced by the λ's comparison with the path type's faces, or not: refused at the `hcom`
    // g depends on f, which the kernel never saw: not checked, and its report names f
    // genuinely ill-formed (a ≢ b on the overlap): refused at the second face, not "define by cases"
    // gets a report, and the kernel knows Even and Odd as sorts 0 and 1 of ONE declaration
    // goes on
    // has holes but its tuple is accepted (before §4.5 looked ahead: rejected at the tuple)
    // implicit
    // in an annotation the uncovered split is refused where it is written, not evaluated
    // in synthesis position (an unannotated `let`) nothing reaches the λ early, and here nothing does later
    // in the explicit one: a phantom implicit `g : {{x : ℕ}} → ℕ` to nest inside is no longer a legal
    // inside a mutual block there is no per-member recovery: the block is refused whole — the
    // inside the nested modules is the elaborator's business, not this test's)
    // is decided by the `refl` that woke the comparison, `a` was decided before it waited)
    // is elaborated, so its system is asked to cover nothing. The body stands under them too.
    // it carries the error's kind, its own place (the argument `two`) and the same two places as
    // it has no argument to tell it)
    // judged on the SETTLED types, after the record's horizon: a `_` in f's type that only the
    // kernel is handed `[]` for it, and a note at the text says so)
    // later argument does, the check waits for that, spec §4.5.)
    // later field g solves (to `Vec ℕ`) leaves f's `{{x}}` in pattern position — admitted
    // later λ walks again from its own position, past `n`, and settles `B` — the declaration
    // let through: in a `mod _` block; the argument that waits is not the first; an operator application; the term that
    // level metavariables: one alone, and one after the term metavariable the text shows
    // levels what it stands for, in a closing clause's words: one place
    // located inside `deep`'s parentheses: past the header (65 bytes), before the end
    // member the error is in rejected with it, the others "not checked" — and the file goes on
    // message ends by saying which `_` and where, s5 §5.10)
    // message; a `_` is an ordinary placeholder, so `k i _ false` and `k3 i false _ true` are over-applied
    // metavariable solved since to a constant or to another one is NAMED by that, so the text
    // metavariable the two types show stands for (`{A}` is solved by then, `{R}` is not)
    // more than four: the rest are counted; a hole is named as one
    // names that a message states in its prose are written like those in its terms
    // naming the proof in a Π, or annotating a λ binder with `[φ]`, is refused with §4.4 (ii)'s
    // one parameter telescope for the block: a mismatch is refused, on the first declaration,
    // one solved to a COMPOUND level is shown as that
    // one's sides also show `app4`'s level, explained after the parenthesis that says it is late
    // other abstracts it: the refusal is the block's, told once, at its first member, and the other shares the verdict
    // parameter stays what the name means inside, and outside it is not in scope
    // refused for depth, `t` admitted (the pattern one is the same type error; what stands
    // refused, the wrong one either (on its faces the last clause must be `suc k`), and neither is told that it fits: each is told what still waits. A listed loss.
    // refused: a later parameter that does not mention it (in `after-a-proof`, after a proof binder); a nested application's
    // regression this guards read 1.8 s at 8000; load is answered by taking the fastest of three)
    // second `com`'s tube then fails it, and is the one refused
    // seg's endpoints are b0 and b0: a path from b0 to b1 it is not (the elaborator compares the
    // shallow, every shape is the ordinary program it looks like: read and scoped whole, nothing
    // shows `0`, or the older open one, which the clause explains.
    // sides show that the reason has not named is explained after it, in a closing clause's words
    // signature — spec §4.11 — and nesting inside a non-phantom one costs its size in typing at
    // so the one signature takes `X` as its parameter and both sorts are at it (spec §4.12)
    // spec §4.12 as built: the block's sorts are one kernel signature — a recursive field may
    // step at the comparison's entry does not look, and `?ℓ0 + 1 ≡ 0` has no solution; the reason
    // target a sibling sort, the constructors are numbered through the block, every declaration
    // task's steps stay on the first member
    // text that a message offers for writing: the edit that would decide an implicit
    // that type, and depends on the rejected type
    // the block's `A` is the parameter of both matched types and its `w` is used in a body;
    // the Bool here, so `o o` is ill-typed
    // the branch of ψ that no face reaches is named
    // the clause form aligns its patterns with the skeleton the same way (matches §3.8 INTRO)
    // the closing clause follows the hint
    // the declared type mentions `f i` under a disjunction on i: one type, its endpoints built
    // the elaborated signature is the kernel's Π with the binder names kept, printed with the signature's braces
    // the first `com`'s premise determines the placeholder `c` (as an `hcom`'s would); the
    // the hole's goal is Bool, under i = 0 — not the partial type
    // the holes filled by what their own faces ask for: the clash is told
    // the kinds are the kernel's own for the same mistakes; the refusal is at the dimension
    // the occurs check and the scope check name one metavariable each; a metavariable the two
    // the readers that became loops: deep is just long — the flat pattern and the flat
    // the recursions that probe: deep, each is refused for depth — by the file stopping or by
    // THE SAME AS DATA (`crate::matter::reason`): which reason it is, about which metavariable, and what that stands for. A caller reads no word.
    // the same through an implicit position given by name (the named argument shallow, the nesting
    // the same, but the level it showed (`Prod`'s `?ℓ2`) was afterward identified with the older
    // the sibling shares the verdict)
    // the sketch stands, and the faulty case is listed among what waits for a hole
    // the summed level an admitted `Type 0`
    // the three λ spellings are one term; application at both dimensions η-expands a neutral
    // then says what `?ℓ0` stands for, and the error lists it after the metavariable it is about
    // there is nothing to say
    // through an application's instantiation, with a `let` in the context
    // to the block's kernel work and the file total counts it); the block's one elaboration
    // two implicits of one name, each named once
    // two instances of the signature in one block, and a parameter one member fixes while the
    // type — it is not told to supply the type it is checked against (which would not help)
    // under a dimension binder too — unless the type is plainly its own normal form (`ℕ`), when
    // universe of the written type argument: `id ℕ zero` is admitted — no error
    // waits stands inside another application's argument, and the outer one's later argument decides; no argument was written
    // what a place is in a closing clause's words: "`?N` is … (introduced at L:C)"
    // what the later one's is held to)
    // where the `mk` of declaration `n`'s `let` stands, as a message writes it
    // where ψ already holds it is not quoted (decided where the type was formed, it reads `⊤`)
    // whichever way that type came, a λ's domain or the type of a `let`'s right-hand side)
    // with the level written or omitted both check
    // With the other holes filled the wrong contents are refused, and the right ones fit, with nothing left to wait for.
    // λ's faces (s4 §4.4 as built), ahead of the kernel's
    // λ's faces with the path type's, s4 §4.4 as built)
    // — so the split beneath `seg` is typed and all three goals
    // ∀ under a disjunctive hypothesis is eliminated on the written formula, not per branch
    /// `kernel_of` and the cache's own names and hashes are outside the watch.
    /// a declaration of `t`, given the system's components
    /// A row's stable name is kept once asked for, so the row cannot be renamed afterward.
    /// comes back to it; of two rows with one name it finds the one with the higher id, whichever
    /// elaborator's back does.
    /// The index of rows by stable name passes over a cell that is declared and not yet filled and
    /// The scope checker's table cut back to its first `n` entries, as a caller that cuts the
    /// was filled first; and it forgets what the table is cut back over.
    [60, 61, 62].into_iter().for_each(cheap_with);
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
    abbrev first : A → ℕ
    abbrev inner : B
    abbrev outer : A
    antt_terms::with_large_stack(move |_| {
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
    assert!(!accepted);
    assert!(!m.contains("was given its value"), "{m}");
    assert!(!ok);
    assert!(!ok);
    assert!(!ok, "{v:?}");
    assert!(!ok, "{v:?}");
    assert!(!ok, "{v:?}");
    assert!(!ok, "{vs:?}");
    assert!(!probe.fits);
    assert!(!said.contains("write a λ"), "{said}");
    assert!(!w.contains("bad") && !w.contains("mk"), "{w}");
    assert!(accepted, "{v:?}");
    assert!(advised > 0);
    assert!(c.accepted(), "{:?}", c.decls.last());
    assert!(check(&format!("{NAT}\n{two}f {{A}} a {{A = B}} b n = n\n")).0);
    assert!(d.depends_on_unadmitted.is_empty(), "{d:?}");
    assert!(d.errors.is_empty(), "{d:?}");
    assert!(dh.errors.is_empty(), "{v:?}");
    assert!(e.contains("    «do» : «in»\n  ⊢ «in»"), "{e}");
    assert!(e.contains("`app_0 {«do» = …}`"), "{e}");
    assert!(e.contains("`«in»`") && e.contains("`«open»`"), "{e}");
    assert!(e.contains("all match `«let»`"), "{e}");
    assert!(e.contains("partial (count_0 "), "{e}");
    assert!(e.related.is_empty(), "{:?}", e.related);
    assert!(far.contains(&goes_on), "{}", &far[..400]);
    assert!(found.contains("{A} of `lone`"), "{found}");
    assert!(goal.glued.starts_with("ℕ × ?"), "{}", goal.glued);
    assert!(j.notes.is_empty(), "{:?}", j.notes);
    assert!(kind_of("badIdx").is_some(), "{v:?}");
    assert!(kind_of("stale").is_some(), "{v:?}");
    assert!(live.notes.is_empty(), "{:?}", live.notes);
    assert!(m.ends_with("`, which does not end in a data type"), "{m}");
    assert!(m2.starts_with("expected type `?0 p → ?1 p`, but this has type `Pair Bool ℕ` — here `?0` is the implicit argument {A} of `apply` (introduced at "), "{m2}");
    assert!(m5.contains(", and 1 more"), "{m5}");
    assert!(message.contains("wherever `i = 0` holds"), "{message}");
    assert!(mh.contains("`?0` is the hole at "), "{mh}");
    assert!(msg("cofvar").contains("[ φ ] → A"), "{}", msg("cofvar"));
    assert!(msg.contains(".p") && msg.contains(".q"), "{msg}");
    assert!(near.starts_with(begins), "{}", &near[..200]);
    assert!(ok, "{again}\n{v:?}");
    assert!(ok, "{again}\n{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{v:?}");
    assert!(ok, "{vs:?}");
    assert!(printed.contains("a_b'"), "{printed}");
    assert!(probe.fits && probe.refusal.is_none(), "{probe:?}");
    assert!(s.is_some() && v.is_some() && s < v, "{m} / {places:?}");
    assert!(said(text).contains("start it at its block's column"));
    assert!(said.contains("it is a dimension for which"), "{said}");
    assert!(said.contains("≟ `ℕ`: does not hold"), "{said}");
    assert!(said.ends_with("indent that line further"), "{said}");
    assert!(same);
    assert!(stopped.is_none(), "lvlplus: {stopped:?}");
    assert!(stopped.is_none(), "{stopped:?}");
    assert!(stopped.is_none(), "{stopped:?}");
    assert!(text.contains(", and 1 more; "), "{text}");
    assert!(with_a_last.contains("for a new statement"), "{with_a_last}");
    assert!(written.errors[0].related.is_empty());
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
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((bare.as_deref(), atom), (Some("ℕ → ℕ"), None));
    assert_eq!((d.1, d.2.clone()), (Status::HasHoles, None), "{v:?}");
    assert_eq!((goal.glued.as_str(), goal.normal.as_deref()), ("ℕ", None));
    assert_eq!((kinds(passes), kinds(stops).len()), (vec![], 1));
    assert_eq!((last[0].1, &kinds[1..]), (Status::Admitted, &refused[..]));
    assert_eq!((pn.goal.unwrap().normal, pn.normal_note), (None, None));
    assert_eq!((scope_errs, stopped.map(|e| e.kind)), (1, None), "{v:?}");
    assert_eq!((t.1, t.2.clone()), (Status::Rejected, None));
    assert_eq!((ty.as_deref(), bare), (Some("ℕ → ℕ"), None));
    assert_eq!((ty.as_str(), nf.as_str()), ("Type («in» + 1)", "Type «in»"));
    assert_eq!((want.as_str(), e.actual()), ("ℕ × Bool", None));
    assert_eq!(as_written("0 = i ∧ (1 = j)"), "i = 0 ∧ (j = 1)");
    assert_eq!(at("hcomSub"), "hcom 0 1 (λ x. a) [ ]");
    assert_eq!(at("vinAt"), "k");
    assert_eq!(at("vprojAt"), "k");
    assert_eq!(at(refusal.span), text("probed", "two", " !"));
    assert_eq!(at, ["P bad", "mk zero"], "{noted:?}");
    assert_eq!(at, ["R (λ k. [ i = 1 ↦ true ]) zero", "vnil"], "{noted:?}");
    assert_eq!(b.2, left_out("0 = 1", "0 = 1"));
    assert_eq!(b.errors[0].kind, EK::BoundaryMismatch, "{:?}", b.errors);
    assert_eq!(bad.errors[0].kind, EK::CannotInfer);
    assert_eq!(bad.status, Status::Rejected);
    assert_eq!(bad2.status, Status::Rejected);
    assert_eq!(context, "max_len : ℕ\nmax : ℕ");
    assert_eq!(cx, "p : package.Prim.Id ℕ 0 0\nPrim : ℕ");
    assert_eq!(d.errors.len(), 1, "{:?}", d.errors);
    assert_eq!(d.errors[0].kind, EK::ExpectedRecord, "{d:?}");
    assert_eq!(d.errors[0].kind, EK::TypeMismatch);
    assert_eq!(d.errors[0].kind, EK::TypeMismatch);
    assert_eq!(d.obligations.len(), 1, "{:?}", d.obligations);
    assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    assert_eq!(d.status, Status::Admitted, "{d:?}");
    assert_eq!(d.status, Status::Rejected, "{d:?}");
    assert_eq!(d.status, Status::Unsolved, "{d:?}");
    assert_eq!(data.related.len(), 1, "{:?}", data.related);
    assert_eq!(dead.status, Status::HasHoles, "{:?}", dead.errors);
    assert_eq!(decls.len(), 4);
    assert_eq!(decls[0].status, Status::Admitted, "{:?}", decls[0].errors);
    assert_eq!(dh.status, Status::HasHoles, "{v:?}");
    assert_eq!(e, "`+` is not in scope");
    assert_eq!(e, "`count_1` is not in scope; did you mean `count_0`?");
    assert_eq!(e.actual(), None);
    assert_eq!(e.expected().as_deref(), Some("S¹"));
    assert_eq!(e.kind, EK::BoundaryMismatch);
    assert_eq!(e.kind, EK::ExpectedRecord, "{}", e.message.finding());
    assert_eq!(e.kind, EK::ResourceLimit, "{e:?}");
    assert_eq!(e.kind, EK::TypeMismatch, "{}", e.message.finding());
    assert_eq!(e.message.finding(), "expected a type, but `0` has type `ℕ`");
    assert_eq!(e.related.len(), 1, "{:?}", e.related);
    assert_eq!(e.related.len(), 1, "{:?}", e.related);
    assert_eq!(e.related.len(), 2, "{:?}", e.related);
    assert_eq!(f.goals.len(), 1);
    assert_eq!(f.goals[0].context_text(), "n : ℕ\nb : Bool");
    assert_eq!(f.goals[0].goal_text(), "ℕ");
    assert_eq!(f.goals[0].id, "f/?0");
    assert_eq!(f.goals[0].name.as_deref(), Some("here"));
    assert_eq!(f.normal_note, None);
    assert_eq!(f.signature, crate::report::Signature::Admitted);
    assert_eq!(f.status, Status::HasHoles);
    assert_eq!(far.matches(antt_text::print::CUT_MARKER).count(), 2);
    assert_eq!(forced, Status::Admitted);
    assert_eq!(free, Status::Unsolved);
    assert_eq!(g.context_text().lines().count(), 1000);
    assert_eq!(g.context_text().lines().count(), 8000);
    assert_eq!(g.depends_on_unadmitted, vec!["f".to_string()]);
    assert_eq!(g.errors[0].kind, EK::DependsOnUnadmitted);
    assert_eq!(g.goal.as_ref().unwrap().normal, None);
    assert_eq!(g.goal_text(), "ℕ");
    assert_eq!(g.normal_note, None);
    assert_eq!(g.signature, crate::report::Signature::Admitted);
    assert_eq!(g.status, Status::Skipped);
    assert_eq!(get("after"), ("after".into(), Status::Admitted, None));
    assert_eq!(get("bad").status, Status::Rejected, "{:?}", get("bad"));
    assert_eq!(get("deep"), ("deep".into(), Status::Admitted, None));
    assert_eq!(get("Dep").status, Status::Admitted, "{v:?}");
    assert_eq!(get("faceHyp").status, Status::Admitted, "{v:?}");
    assert_eq!(get("mb").1, Status::Admitted);
    assert_eq!(get("probe").goals[0].goal_text(), "ℕ");
    assert_eq!(get("probe").status, Status::HasHoles);
    assert_eq!(get("synthHole").goals[0].goal_text(), "ℕ");
    assert_eq!(get("synthHole").status, Status::HasHoles);
    assert_eq!(get("use3").status, Status::Unsolved, "{:?}", get("use3"));
    assert_eq!(get("viaLet").status, Status::Admitted);
    assert_eq!(got, "ℕ");
    assert_eq!(h.goals[0].goal_text(), "Bool", "{h:?}");
    assert_eq!(h.status, Status::HasHoles, "{h:?}");
    assert_eq!(holed.status, Status::HasHoles, "{holed:?}");
    assert_eq!(j.status, Status::Admitted, "{v:?}");
    assert_eq!(k, EK::ConstructorOfWrongType, "{m}");
    assert_eq!(k, EK::ConstructorOfWrongType, "{m}");
    assert_eq!(k, EK::ConstructorOfWrongType, "{m}");
    assert_eq!(kernel_steps, Some(0));
    assert_eq!(kind_of("Bad"), Some(EK::NotASignature), "{v:?}");
    assert_eq!(kind_of("bad"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("bad"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("Bad2"), Some(EK::ConstructorOfWrongType), "{v:?}");
    assert_eq!(kind_of("Bad3"), Some(EK::NotASignature), "{v:?}");
    assert_eq!(kind_of("BadArity"), Some(EK::ConstructorArity));
    assert_eq!(kind_of("BadLine"), Some(EK::NotASignature));
    assert_eq!(kind_of("both"), None, "{v:?}");
    assert_eq!(kind_of("byEnclosing"), None, "{v:?}");
    assert_eq!(kind_of("cap"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("dead"), None, "{v:?}");
    assert_eq!(kind_of("deadHyp"), None, "{v:?}");
    assert_eq!(kind_of("E1"), cne, "{v:?}");
    assert_eq!(kind_of("extB"), None, "{v:?}");
    assert_eq!(kind_of("extOk"), None, "{v:?}");
    assert_eq!(kind_of("fi"), None, "{v:?}");
    assert_eq!(kind_of("fine"), None);
    assert_eq!(kind_of("half"), cne, "{v:?}");
    assert_eq!(kind_of("hcomFn"), None, "{v:?}");
    assert_eq!(kind_of("hcomSub"), not_kan, "{v:?}");
    assert_eq!(kind_of("hcomSubLate"), Some(EK::TypeMismatch), "{v:?}");
    assert_eq!(kind_of("hcomSubOpen"), not_kan, "{v:?}");
    assert_eq!(kind_of("hcomSubUnforced"), not_kan, "{v:?}");
    assert_eq!(kind_of("implicitRequired"), None);
    assert_eq!(kind_of("inArg"), cne, "{v:?}");
    assert_eq!(kind_of("letLam"), None, "{v:?}");
    assert_eq!(kind_of("letPre"), Some(EK::TypeMismatch), "{v:?}");
    assert_eq!(kind_of("lineNotCube"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("lineNotCubeWhose"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("ll"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("many"), cne, "{v:?}");
    assert_eq!(kind_of("nest"), None, "{v:?}");
    assert_eq!(kind_of("never"), None, "{v:?}");
    assert_eq!(kind_of("none"), cne, "{v:?}");
    assert_eq!(kind_of("offDiag"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("okAnn"), None, "{v:?}");
    assert_eq!(kind_of("one"), Some(EK::Scope), "{v:?}");
    assert_eq!(kind_of("pappB"), None, "{v:?}");
    assert_eq!(kind_of("r1"), None, "{v:?}");
    assert_eq!(kind_of("r8"), Some(EK::BoundaryMismatch), "{v:?}");
    assert_eq!(kind_of("short"), cne, "{v:?}");
    assert_eq!(kind_of("shortEq"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("subS"), cne, "{v:?}");
    assert_eq!(kind_of("three"), None, "{v:?}");
    assert_eq!(kind_of("two"), Some(EK::DependsOnUnadmitted), "{v:?}");
    assert_eq!(kind_of("typeMismatch"), Some(EK::TypeMismatch));
    assert_eq!(kind_of("u"), None);
    assert_eq!(kind_of("under"), cne, "{v:?}");
    assert_eq!(kind_of("underEmpty"), cne, "{v:?}");
    assert_eq!(kind_of("underOk"), None, "{v:?}");
    assert_eq!(kind_of("useG"), None, "{v:?}");
    assert_eq!(kind_of("useP"), None, "{v:?}");
    assert_eq!(kind_of("vBoth"), None, "{v:?}");
    assert_eq!(kind_of("w"), None);
    assert_eq!(kind_of("w2"), None, "{v:?}");
    assert_eq!(kind_of("w3"), None, "{v:?}");
    assert_eq!(kind_of("wider"), None, "{v:?}");
    assert_eq!(kind_of("wrong"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("wrongClause"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("wrongEnd"), Some(EK::BoundaryMismatch));
    assert_eq!(kind_of("wrongEnd"), Some(EK::BoundaryMismatch), "{v:?}");
    assert_eq!(kind_of_in(&v, "D"), Some(EK::Scope), "{v:?}");
    assert_eq!(kind_of_in(&v, "ev"), Some(EK::Scope), "{v:?}");
    assert_eq!(kind_of_in(&v, "two"), None, "{v:?}");
    assert_eq!(kind_of_in(&v, "x"), Some(EK::DependsOnUnadmitted), "{v:?}");
    assert_eq!(last[3].1, Status::Admitted);
    assert_eq!(legend("closed"), (1, 1));
    assert_eq!(legend("twoClosed"), (2, 2));
    assert_eq!(legend("twoUnder"), legend("twoClosed"));
    assert_eq!(legend("under"), legend("closed"));
    assert_eq!(listed.len(), 5, "{listed:?}");
    assert_eq!(live.status, Status::HasHoles, "{:?}", live.errors);
    assert_eq!(loose.len(), 1, "{loose:?}");
    assert_eq!(m.2, left_out("i = 1", "0 = 1"));
    assert_eq!(m.matches("`?0` is ").count(), 1, "{m}");
    assert_eq!(n, 0);
    assert_eq!(n.2, left_out("j = 0", "0 = 1"));
    assert_eq!(n.goals.len(), 3);
    assert_eq!(n.status, Status::HasHoles, "{:?}", n.errors);
    assert_eq!(names(&e), ["?ℓ0"]);
    assert_eq!(names(&e), ["?ℓ0"]);
    assert_eq!(names(e), Vec::<(String, String)>::new());
    assert_eq!(names, ["?0", "?ℓ0"], "{:?}", e.related);
    assert_eq!(names, ["ℕ", "Bool", "Even", "Odd", "three"]);
    assert_eq!(nf(&closed, "three"), "suc (suc (suc zero))");
    assert_eq!(nf(&in_module, "vma"), "ma zero (mb (ma (suc zero) me))");
    assert_eq!(nf(&src, "atℕ"), "zero");
    assert_eq!(nf(&src, "below"), "suc zero");
    assert_eq!(nf(&src, "comSyn"), "true");
    assert_eq!(nf(&src, "diagIn"), "λ A a. λ i j. a");
    assert_eq!(nf(&src, "diagIn"), nf(&src, "diagIn2"));
    assert_eq!(nf(&src, "diagIn"), nf(&src, "diagIn3"));
    assert_eq!(nf(&src, "diagonal"), "λ k. surf k k");
    assert_eq!(nf(&src, "first"), "true");
    assert_eq!(nf(&src, "five"), "suc (suc (suc (suc (suc zero))))");
    assert_eq!(nf(&src, "four"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "implEta"), "λ n. λ i. lki {n = n} i");
    assert_eq!(nf(&src, "inner"), "suc zero");
    assert_eq!(nf(&src, "k"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "l"), "λ i. loop i");
    assert_eq!(nf(&src, "l2"), "cons zero (cons (suc zero) nil)");
    assert_eq!(nf(&src, "late"), nf(&src, "written"));
    assert_eq!(nf(&src, "lid"), "λ i. sq i 1");
    assert_eq!(nf(&src, "moved"), "false");
    assert_eq!(nf(&src, "one"), "suc zero");
    assert_eq!(nf(&src, "p"), "suc zero");
    assert_eq!(nf(&src, "q"), "suc zero");
    assert_eq!(nf(&src, "t"), "node (λ n. leaf) false");
    assert_eq!(nf(&src, "t"), "λ x y e b r. record {it = r.q}");
    assert_eq!(nf(&src, "three"), "osuc (esuc (osuc ezero))");
    assert_eq!(nf(&src, "two"), "suc (suc (suc (suc zero)))");
    assert_eq!(nf(&src, "two"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "two"), "suc (suc zero)");
    assert_eq!(nf(&src, "uaβ"), "λ A B e a. coe 0 1 (z. B) (e.0 a)");
    assert_eq!(nf(&src, "viaProj"), "suc (suc (suc zero))");
    assert_eq!(nf(&src, "w"), "suc zero");
    assert_eq!(nf(&src, "whole"), "λ i j. sq i j");
    assert_eq!(nf(&twice(&printed), "k"), printed);
    assert_eq!(nf(src, "one"), "suc zero");
    assert_eq!(nf(src, "two"), "suc (suc zero)");
    assert_eq!(nf(src, "two5"), "suc (suc zero)");
    assert_eq!(nf(src, "twoT"), "suc (suc zero)");
    assert_eq!(noted, [(at, dead_text_note("it reads `i = 0 ∧ i = 1`"))]);
    assert_eq!(o.constraints.len(), 1, "{:?}", o.constraints);
    assert_eq!(obligations, 1);
    assert_eq!(open.ty.glued, "ℕ", "{d:?}");
    assert_eq!(p.normal_note, None);
    assert_eq!(p.refusal.expect("refused").related.len(), 2);
    assert_eq!(p.refusal.expect("refused").related.len(), 5);
    assert_eq!(params, 1);
    assert_eq!(pasted.status, Status::Admitted, "{:?}", pasted.errors);
    assert_eq!(printed[0].0, "«in» → «in»");
    assert_eq!(printed[0].1, "λ «λ». count_0 «λ»");
    assert_eq!(printed[1].0, "«open» → «in»");
    assert_eq!(printed[1].1, "λ r. r.data");
    assert_eq!(printed[2].1, "λ «=». record {«data» = «=»}");
    assert_eq!(r.goals.len(), 1, "{:?} {:?}", r.errors, r.goals);
    assert_eq!(r.goals.len(), 1, "{:?}", r.errors);
    assert_eq!(raising, [RunLimit::Steps], "{message}");
    assert_eq!(refusal.kind, EK::TypeMismatch);
    assert_eq!(refused_on_a_stack_of(4 << 20, src(3)), []);
    assert_eq!(s.glued, "Vec ℕ m");
    assert_eq!(s.normal.as_deref(), Some("Vec ℕ (suc (suc n))"));
    assert_eq!(said, [""; 0]);
    assert_eq!(seen.len(), holed.len());
    assert_eq!(short.related.len(), 1, "{:?}", short.related);
    assert_eq!(sig, crate::report::Signature::HasHoles);
    assert_eq!(sorts, [super::own("Even"), super::own("Odd")]);
    assert_eq!(sorts, [super::own("MA"), super::own("MB")]);
    assert_eq!(st("bad"), Some(Status::Rejected), "{vs:?}");
    assert_eq!(st("c"), Some(Status::Admitted), "{vs:?}");
    assert_eq!(st("idT"), Some(Status::Admitted), "{vs:?}");
    assert_eq!(status, Status::Admitted);
    assert_eq!(status, Status::HasHoles);
    assert_eq!(status, Status::Rejected);
    assert_eq!(stopped, None);
    assert_eq!(stopped, None, "{v:?}");
    assert_eq!(stopped, Some(EK::Layout)); // the unclosed bracket is caught by layout
    assert_eq!(ty, "(A : Type 0) → ℕ → Forest A → ℕ");
    assert_eq!(ty, "(x : D ℕ) → Id (D ℕ) x x → E zero → ℕ");
    assert_eq!(u.2, left_out("i = 1", "0 = 1"));
    assert_eq!(v.goals.len(), 6);
    assert_eq!(v.last().unwrap().2, None, "{v:?}");
    assert_eq!(v.len(), 11);
    assert_eq!(v.status, Status::HasHoles, "{:?}", v.errors);
    assert_eq!(Vec::from_iter(refused.map(|d| &*d.name)), ["t"]);
    assert_eq!(w.errors[0].kind, EK::BoundaryMismatch, "{:?}", w.errors);
    assert_eq!(w.goals.len(), 4);
    assert_eq!(w.status, Status::HasHoles, "{:?}", w.errors);
    c.decls
    cE (es o) = suc (cO o)
    cE : E zero → ℕ
    cE : Id (D _) x x → E zero → ℕ
    cE ee     = zero
    cE p (es o) = suc (cO p o)
    cE p ee     = zero
    check_closing_rows(
    check_closing_rows(
    check_closing_rows(
    check_closing_rows(
    check_closing_rows(
    check_closing_rows(
    cO (os e) = suc (cE e)
    cO : Id (D ℕ) x x → O zero → ℕ
    cO : O zero → ℕ
    cO p (os e) = suc (cE refl e)
    cons : Tree → Forest → Forest
    const F: &str = "AFamilyOverOneNaturalNumberWithAVeryVeryLongName";
    const F: &str = "AFamilyOverTwoNaturalNumbersWithAVeryLongName";
    const HDR: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\n";
    const LISTS: &str = "
    const OTHER: &str = "another-constructor-whose-name-is-sixty-bytes-long-to-fill-a";
    const OTHER: &str = "another-constructor-whose-name-is-sixty-bytes-long-to-fill-a";
    const STACK: usize = 4 << 20;
    const STACK: usize = 4 << 20;
    const STACK: usize = 4 << 20;
    const STACK: usize = 4 << 20;
    const THIRTEEN: &str =
    const TREES: &str = "\
    const TWELVE: &str =
    core.replace(&format!("\"{}", super::own("")), "")
    data At : A → Type 0 where
    data B : Type 0 where
    data MA : Type 0 where
    data MB : Type 0 where
    ee : E n
    ee : E n
    EK,
    else {
    eprintln!("{at_58}, {at_60}, {at_120} steps with 58, 60 and 120 more variables");
    es : O n → E n
    es : O n → E n
    esuc  : {{n : ℕ}} → Odd n → Even (suc n)
    ezero : Even zero
    fcons : Tr → Fo → Fo
    fcons : Tree A → Forest A → Forest A
    fcons : Tree → Forest → Forest
    fe : F A
    fe : F A
    ff : (A : Type 0) (a : A) → Forest → A
    ff A a (fcons t f) = tf A a t
    ff A a fnil = h ([ i = 0 ↦ a | i = 1 ↦ a ])
    first (x ∷ y) = x
    first k = n
    fn a_declared_name_has_its_id_and_its_entry_and_its_row_once_filled() {
    fn a_hand_answers_as_the_table_did_where_it_stands() {
    fn a_row_is_not_renamed_once_its_stable_name_has_been_asked_for() {
    fn a_row_read_before_it_is_filled_is_a_bug_said_in_words() {
    fn a_row_that_no_name_has_is_a_bug_said_in_words() {
    fn a_row_that_was_settled_after_the_stand_is_missed_there() {
    fn an_axiom(globals: &mut antt_terms::Globals, name: &str) -> antt_terms::syntax::DefId {
    fn an_unwind_through_a_look_outside_the_watch_keeps_the_watch() {
    fn best_of_three(shape: &str, n: usize) -> std::time::Duration {
    fn each_table_notes_its_own_looks_at_promised_rows() {
    fn entry(name: &str) -> GlobalEntry {
    fn names(t: &Table) -> Vec<String> {
    fn nest(n: usize) -> String {
    fn nothing_is_written_while_a_hand_lives() {
    fn program(shape: &str, n: usize) -> String {
    fn row(name: &str) -> Global {
    fn rows_with_equal_telescopes_hold_one_and_each_row_has_its_own_binders() {
    fn scope_after(scope: &GlobalTable, n: usize) -> GlobalTable {
    fn src(depth: usize) -> String {
    fn src(depth: usize) -> String {
    fn src(n: usize) -> String {
    fn src(shape: &str, n: usize) -> String {
    fn tele(n: usize) -> String {
    fn text(depth: usize) -> String {
    fn text(depth: usize) -> String {
    fn the_index_by_stable_name_goes_by_what_is_filled_and_by_id() {
    fn the_watch_notes_the_rows_handed_out_and_no_others() {
    fn time(n: usize) -> (std::time::Duration, crate::elab::Goal) {
    fn time(shape: Shape, refusal: &EK, n: usize) -> std::time::Duration {
    fnil  : Forest
    fnil  : Forest A
    fnil : Fo
    for (argument, admitted) in [("zero", true), ("(zero zero)", false)] {
    for (bad, needle) in [
    for (bad, told_at, other) in [
    for (decl, carried) in [
    for (declaration, said) in [
    for (k, (ty, nf)) in printed.iter().enumerate() {
    for (k, waits) in [
    for (limits, limit, flag) in [
    for (motives, status, kind, goals) in [
    for (n, (ty, nf)) in names.iter().zip(&printed) {
    for (n, binder, head) in [
    for (n, binder, head, begins) in [
    for (n, describe, says) in [
    for (n, head) in [
    for (n, head) in [("s1", "appU2"), ("s2", "appU3")] {
    for (n, head, whole) in [
    for (n, hole) in [("dc", "?h"), ("dl", "?h2")] {
    for (n, k) in [("tuple-at-data", 1), ("a-whole-type", 2)] {
    for (n, kind, begins) in [
    for (n, kind, has) in [
    for (n, kind, says, sep, describes, at) in rows {
    for (n, kind, text) in [
    for (n, message) in [
    for (n, says) in [
    for (n, starts, ends) in [
    for (n, unreachable) in [("t", true), ("u", true), ("v", true), ("w", false)] {
    for (name, begins) in [
    for (name, begins) in [
    for (name, goals) in [("f", 4), ("h", 3), ("m1", 2), ("m2", 3)] {
    for (name, status, spent) in steps {
    for (name, status, spent, goals) in seen {
    for (place, text) in places.iter().flat_map(|p| texts.map(|t| (p, t))) {
    for (scrutinee, motives) in [
    for (shape, n) in [
    for (shape, n) in [
    for (shape, refusal) in shapes {
    for (shape, who) in [("apppat", "t"), ("ctorapp", "D")] {
    for (sig, clauses, kind, at, says) in [
    for (signature, said) in [
    for (src, before, at, stands, reads, becomes, remedy) in [
    for (src, decl) in [
    for (src, want) in [
    for (text, says, admitted) in [
    for (ty, block, at) in [
    for (ty, body, refused) in [
    for (value, ty, term, status, kind) in [
    for (which, by) in [(1, "one"), (2, "two")] {
    for (word, src) in [
    for d in &decls {
    for d in &decls {
    for d in &decls {
    for d in &decls {
    for decl in ["ignored", "listed"] {
    for empty in [
    for fixture in [
    for m in ["cE", "cO"] {
    for n in [
    for n in [
    for n in [
    for n in ["blank", "tuple", "line"] {
    for n in ["cured-at-the-binder", "cured-by-a-let"] {
    for n in ["fine", "splitFace", "overALine", "placeholderCap"] {
    for n in ["inAnn", "inAnnOpen"] {
    for n in ["interval", "cofibrations", "proofs", "subtype", "partial"] {
    for n in ["overlapFine", "decidedLateFine"] {
    for n in ["pat", "viaLet"] {
    for n in ["vprojAt", "vinAt"] {
    for n in ["written", "implicitOnly"] {
    for n in ["x", "u"] {
    for name in ["w", "x"] {
    for name in ["w", "x"] {
    for ok in [
    for ok in [
    for ok in [
    for ok in [
    for ok in ["k", "k2", "use1", "fi", "fi2"] {
    for ok in ["l", "eqP", "whole", "half", "at3", "symLoop", "implEta"] {
    for rest in ["same a1 ℕ", "let v : a300 = u in let r = same a1 ℕ in ?"] {
    for rw in words.filter(|rw| rw.is_wordlike()) {
    for shape in [
    for sign in ["+", "⊔", "«+»", "«⊔»"] {
    for src in [
    for src in [
    for src in [holds_at_once, waits] {
    for taken in [
    format!(
    format!("let b0 : Type 0 = ℕ in {lets}")
    g : [ 0 = 1 ] → ℕ → ℕ
    g m = m
    go : 𝕀 → ⊤
    go l = com 0 1 (i. V i A ⊤ e) a [ l = 0 ↦ j. vin j a' (e.0 a') ]
    grows_less_than(20, [50, 200], Status::HasHoles, |n| {
    grows_less_than(6, [100, 400], Status::Admitted, tele);
    grows_less_than(6, [200, 800], Status::Rejected, nest);
    grows_less_than(6, [8, 10], Status::Admitted, text);
    grows_less_than(6, [8, 10], Status::Admitted, text);
    idle : ℕ
    idle : ℕ
    idle = zero
    idle = zero
    inner = n ∷ m ∷ k
    k : C
    la : X → LB X → LA X
    lb : LA X → LB X
    leaf : ℕ → Tree
    let (_, v) = check(
    let (_, v) = check(&src);
    let (_, v) = check(&src);
    let (_, verdicts) = check(&src);
    let (_, vs) = check(&src);
    let (accepted, v) = check(
    let (arrows, same) = ("ℕ → ".repeat(101), format!("{OTHER} ").repeat(100));
    let (bare, atom) = with(&operator, |c| {
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(&src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v) = with(src, |c| (c.decls.clone(), verdicts(c)));
    let (decls, v, dead) = with(&src, |c| (c.decls.clone(), verdicts(c), held(c, "dead")));
    let (decls, w) = with(&src, |c| (c.decls.clone(), held(c, "w")));
    let (f, g, accepted) = with(&src, |c| {
    let (forced, free) = with(src, |c| {
    let (k, m) = first("none");
    let (k, m) = first("other");
    let (k, m) = first("written");
    let (kind, message) = super::with_large_stack(move |_| {
    let (l, c) = lines.line_col(&src, at);
    let (l, c) = lines.line_col(&src, at);
    let (large, g) = time(8000);
    let (m, l, w, n, d, b, u) = with(&src, move |c| {
    let (m, places) = named("levels");
    let (m, places) = named("pruned");
    let (message, raising) = antt_terms::with_large_stack(move |stack| {
    let (mut passes, mut stops) = (1, 20_000);
    let (n, stopped) = with(&src, |c| {
    let (obligations, sig) = with(&src, |c| {
    let (ok, v) = check(&again);
    let (ok, v) = check(&again);
    let (ok, v) = check(&bad);
    let (ok, v) = check(&closed);
    let (ok, v) = check(&empty);
    let (ok, v) = check(&in_module);
    let (ok, v) = check(&later);
    let (ok, v) = check(&poly);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, v) = check(&src);
    let (ok, vs) = check(
    let (ok, vs) = check("abbrev atMax : Type 16777216\natMax = Type 16777215\n");
    let (refused, kernel_steps) = super::with_large_stack(move |stack| {
    let (s, v) = (m.find(subject.as_str()), m.find(server.as_str()));
    let (small, g) = time(1000);
    let (sorts, cons) = with(&src, |c| {
    let (sorts, params) = with(&in_module, |c| {
    let (src, name) = (src.to_string(), name.to_string());
    let (status, loose) = with(
    let (status, msg) = with(&src, |c| {
    let (stopped, _) = run(20_000);
    let (stopped, v, od) = with(&src, |c| {
    let (stopped, vs) = run("lvlplus", 30_000);
    let (stopped, vs) = run(100);
    let (stopped, vs) = run(20_000);
    let (stopped, vs) = run(3);
    let (t_k, f_k, t_e, f_e) = with(&src, |c| {
    let (ty, bare) = with(&declared, |c| {
    let (ty, nf) = with(lv, |c| (c.ty("lv").unwrap(), c.normal_form("lv").unwrap()));
    let (v, stopped) = with(&src, |c| (verdicts(c), c.stopped.clone()));
    let (v, stopped) = with(&src, |c| {
    let (want, got) = (e.expected().expect("expected"), e.actual().expect("actual"));
    let [at_58, at_60, at_120] = [58, 60, 120].map(|n| with_more(n) as i64);
    let [open] = &d.obligations[..] else {
    let [place] = places.as_slice() else {
    let [subject, server] = places.as_slice() else {
    let a = decls.iter().find(|d| d.name == "aliased").expect("aliased");
    let above = |k: u32| format!("let e{k} : ℕ = off a{} a{k} in ", k + 1);
    let accept =
    let advice = with(&src, |c| {
    let all: String = (1..=300).map(|k| format!("let a{k} = U in ")).collect();
    let all_said = |text: String| {
    let args = |a: &str, b: &str, last: &str| {
    let at = (src.find("appU idN").expect("written")) as u32;
    let at = (src.find("needs0 U").expect("written") + "needs0 ".len()) as u32;
    let at = src.find("i = 1 ↦ a ])").unwrap() + "i = 1 ↦ ".len();
    let at = |n: &str| {
    let at = |s: crate::span::Span| {
    let at: Vec<&str> = noted.iter().map(|(at, _)| at.as_str()).collect();
    let at: Vec<&str> = noted.iter().map(|(at, _)| at.as_str()).collect();
    let b = of("blamesOtherCom");
    let bad = decls.iter().find(|d| d.name == "bad").unwrap();
    let bad = format!(
    let bad2 = decls.iter().find(|d| d.name == "bad2").unwrap();
    let begins = "as printed, the two types differ only where one has `(suc zero)` (expected), right after `";
    let beyond = said(1_500);
    let both = decls
    let both = decls.iter().find(|d| d.name == "both").expect("declared");
    let by_cases = "elim n [ zero ↦ ℕ | suc m ↦ ℕ × elim m [ zero ↦ ℕ | suc k ↦ ℕ → ℕ ] ]";
    let c = antt_terms::with_large_stack(move |_| {
    let c = antt_terms::with_large_stack(move |_| {
    let c = check_file(
    let c = check_file(
    let c = check_file(
    let c = checked(filled);
    let c = checked(src.to_string());
    let c = checked(src.to_string());
    let c = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
    let c = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
    let c = crate::session::check_file(text, antt_terms::StackBudget::UNLIMITED);
    let cases = "[ leaf n ↦ n | node (f → h) ↦ suc h | nil ↦ zero | cons (u → h) (f → k) ↦ k ]";
    let cases = "[ leaf n ↦ λ a. n | node (f → h) ↦ h | nil ↦ λ a. a | cons (u → h) (f → k) ↦ k ]";
    let chain: String = (1..300).rev().map(above).collect();
    let cheap_with = |n: usize| {
    let checked = |text: String| {
    let checked = |text: String| {
    let closed = format!(
    let closing = |place: &str| -> String {
    let cne = Some(EK::KernelRejected(
    let cne = Some(EK::KernelRejected(
    let common = format!(
    let context = with(&goal, |c| {
    let crate::matter::type_mismatch::Finding::OfATerm { reason, .. } = &**found else {
    let cx = holed.goals[0].context_text();
    let d = (decls.iter()).find(|d| d.name == "ec").expect("declared");
    let d = (decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let d = c.lookup_written(name).expect("an admitted definition");
    let d = decls.iter().find(|d| d.name == "latel").expect("latel");
    let d = decls.iter().find(|d| d.name == "left-waiting").unwrap();
    let d = decls.iter().find(|d| d.name == "lv").expect("declared");
    let d = decls.iter().find(|d| d.name == "never").unwrap();
    let d = decls.iter().find(|d| d.name == "w").expect("declared");
    let d = decls.iter().find(|d| d.name == "wrong").expect("wrong");
    let d = decls.iter().find(|d| d.name == "y1").expect("y1");
    let d = decls.iter().find(|d| d.name == "y2").expect("y2");
    let d = of("left-out");
    let d = v.iter().find(|(n, ..)| n == "diag").expect("diag");
    let d = v.iter().find(|(n, ..)| n == "use").expect("use");
    let d = with(&src, |c| {
    let d = with(&src, |c| {
    let d = with(&src, |c| {
    let d = with(&src, |c| {
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata F : ℕ → Type 0 where\n  mk : (n : ℕ) → F n\n\n\
    let data = probe.refusal.expect("refused");
    let dead = get("dead");
    let declared = format!("{NAT}\nabbrev max_len : ℕ → ℕ\nmax_len a_b = a_b\n");
    let decls = with(&filled, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&src, |c| c.decls.clone());
    let decls = with(&text, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let decls = with(src, |c| c.decls.clone());
    let depth = format!("{}zero{}", "suc (".repeat(24), ")".repeat(24));
    let depth = format!("{}zero{}", "suc (".repeat(8), ")".repeat(8));
    let derived = "data my_nat : Type 0 where\n  z_0 : my_nat\n  s_1 : (p_q : my_nat) → my_nat\n\n\
    let dh = decls.iter().find(|d| d.name == "dh").unwrap();
    let dims: Vec<String> = (0..n).map(|k| format!("i{k}")).collect();
    let e : Eq c next = rf in let e : Eq q zero = rf in o
    let e : Eq p (konst c) = rf in
    let e : Eq p next = rf in
    let e = &d.errors[0];
    let e = &d.errors[0];
    let e = &decls
    let e = &decls
    let e = &decls
    let e = &decls.iter().find(|d| d.name == "s").unwrap().errors[0];
    let e = (d.errors.iter())
    let e = (d.errors.iter())
    let e = (errors.iter())
    let e = (n.errors.iter())
    let e = antt_terms::with_large_stack(move |_| {
    let e = error("l1");
    let e = error("l2");
    let e = first("annotated");
    let e = first("applied");
    let e = first("arity");
    let e = first("at-a-determined-index");
    let e = first("at-a-number");
    let e = first("con");
    let e = first("F");
    let e = first("lam");
    let e = first("motive");
    let e = first("motive-at");
    let e = first("no-scrutinee");
    let e = first("not-a-type");
    let e = first("not-data");
    let e = first("other");
    let e = first("short");
    let e = first("sigHole");
    let e = first("sqHole");
    let e = first("third");
    let e = first("too-many");
    let e = first("tup");
    let e = first("tuple-arity");
    let e = first("tuple-at-function");
    let e = first("two-candidates");
    let e = first("via-a-definition");
    let e = first("wrong-constructor");
    let e = said(
    let e = said(
    let e = said("\nabbrev bad : «in» → «in»\nbad = λ.n\n");
    let e = said("\nabbrev bad : «open»\nbad = «module» «let»\n");
    let e = said("\nabbrev hole : («do» : «in») → «in»\nhole «do» = ?\n");
    let e = said("\nabbrev partial : «in» → «in»\npartial «let» = «let»\n");
    let e = said("\nabbrev plus : «in»\nplus = «let» + «let»\n");
    let e = said("\nabbrev uses : «in»\nuses = count_1\n");
    let e = stopped.expect("the deep file stops");
    let e2 : Eq h zero = rf in k
    let e2 : Eq q zero = rf in y ]
    let empty = "the empty system `[ ]` stands for it";
    let empty = format!("{NAT}abbrev ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ m n = n\nmutual\n  infixl 6 ◌+◌\n");
    let ending = text
    let error = |n: &str| {
    let errors = with(&src, |c| {
    let f = "f : ℕ\nf = zero\n";
    let f = goal("f");
    let f = v.iter().find(|(n, ..)| n == "F").expect("F");
    let f = |body: &str| {
    let face = m.3.as_deref().unwrap();
    let face = n.3.as_deref().unwrap();
    let face = u.3.as_deref().unwrap();
    let faces: Vec<String> = dims.iter().map(|i| format!("{i} = 0 ↦ zero")).collect();
    let far = said(100);
    let field = "`{n = …}`: a pattern before this one already names `cons`'s implicit `{n}`, and `cons` has no further `{n}`; remove";
    let filled = (src.replace("?wz", "zero").replace("?xz", "zero"))
    let filled = src.replace("ec base zero = ?", "ec base zero = zero");
    let find = |n: &str| decls.iter().find(|d| d.name == n).expect(n);
    let first = |[one, two, three]: [&str; 3], n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let first = |n: &str| {
    let five = decls.iter().find(|d| d.name == "shows-five").unwrap();
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let floor = std::time::Duration::from_millis(30);
    let forms: Vec<&str> = printed.iter().map(|(_, nf)| nf.as_str()).collect();
    let found = d.errors[0].message.finding();
    let found = e.message.finding();
    let found = e.message.finding();
    let funs = "abbrev vlen : {A : Type 0} {n : ℕ} → Vec A n → ℕ\nvlen vnil = zero\nvlen (vcons x xs) = suc (vlen xs)\nabbrev wlen : {A : Type 0} {n : ℕ} → W A n → ℕ\nwlen (mk _ v) = vlen v\n";
    let g = goal("g");
    let get = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    let get = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    let get = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    let get = |n: &str| verdicts.iter().find(|v| v.0 == n).cloned().unwrap();
    let get = |n: &str| {
    let get = |x: &str| c.decls.iter().find(|d| d.name == x).expect("declared");
    let get = |x: &str| c.decls.iter().find(|d| d.name == x).expect("declared");
    let goal = format!("{NAT}\nabbrev t : ℕ → ℕ → ℕ\nt = λ max_len. λ max. ?\n");
    let goal = goal_of("later");
    let goal = goal_of("partly");
    let goal = |d: &str| {
    let goal_of = |n: &str| {
    let goes_on = "; as printed, the two types differ only where one has `(n ⊕ n)` (expected)";
    let goes_on = format!("and the other has `zero` (found): expected type `F {OTHER} {OTHER}");
    let got = e.actual().expect("the application's own type");
    let growth = |rest: &str| steps(200, rest) - steps(100, rest);
    let h = get("hole");
    let h = goal("h");
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev U : Type 1\nU = Type 0\n\nfact : Type 0 → ℕ\nfact A = zero\n\ntwice {ℓ} : Type ℓ → Type ℓ → ℕ\ntwice A B = zero\n\nsame : {A : Type 1} → A → A → ℕ\nsame a b = zero\n\nrecord One {ℓ} : Type ℓ where\n\n";
    let holds_at_once = format!(
    let holed = ["bare", "under-a-binder", "probed"];
    let holed = f("?");
    let hty: String = "U → ".repeat(n) + "R";
    let ill_typed = solvers("illTyped");
    let implicit = |origin: &Origin| match origin {
    let in_module = format!(
    let instead = "write `[ ]` instead (in parentheses where it is an argument)";
    let j = get("join2");
    let k : Bool = call (λ a p c. (after {{1}} (suc a) p).go (rw e (at y (suc c) assumption)) t) (suc h) x r x in
    let kind_of = |n: &str| kind_of_in(&v, n);
    let kind_of = |n: &str| kind_of_in(&v, n);
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| v.iter().find(|(m, ..)| m == n).unwrap().2.clone();
    let kind_of = |n: &str| {
    let kinds = Vec::from_iter(last.iter().map(|it| it.2.clone()));
    let kinds = |n| refused_on_a_stack_of(2 << 20, src(n));
    let last = "`{A = …}`: a pattern before this one already names `f`'s implicit `{A}`, and `f` has no further `{A}`; remove";
    let last = &verdicts[verdicts.len() - 4..];
    let late = " (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration)";
    let late = " (this comparison, made at this position, had to wait for a metavariable; it failed once that was solved, or when re-run at the end of the declaration; the two sides as the solver recorded them)";
    let later = format!(
    let leads =
    let leads = "compared part by part, the two types first differ where one has `suc zero` (expected) and the other has `zero` (found); ";
    let left_out = |tube: &str, reads: &str| {
    let legend = found.split(" — here ").nth(1).expect("a legend");
    let legend = found.split(" — here ").nth(1).expect("a legend");
    let legend = m.split(" — here ").nth(1).expect("a legend");
    let legend = |n: &str| {
    let lets: String = (1..=14)
    let lets: String = (1..=40)
    let limit = EK::KernelRejected(antt_terms::ErrorKind::ResourceLimit);
    let limit = |k: &Option<EK>| {
    let lines = crate::span::LineMap::new(&owned);
    let lines = crate::span::LineMap::new(&src);
    let lines = crate::span::LineMap::new(&src);
    let lines = crate::span::LineMap::new(&src);
    let lines = crate::span::LineMap::new(&src);
    let listed: Vec<(&str, &str)> = (five.errors[0].related.iter())
    let live = get("live");
    let long = format!("{}n{}", "suc (".repeat(900), ")".repeat(900));
    let lv = "abbrev lv {«in»} : Type («in» + 1)\nlv = Type «in»\n";
    let m = &a.errors[0].message.finding();
    let m = &both.errors[0].message.finding();
    let m = &d.errors[0].message.finding();
    let m = &d.errors[0].message.finding();
    let m = first("both");
    let m = first("late");
    let m = first("lateNoneShown");
    let m = first("sharedCap");
    let m = first("twoOfThem");
    let m2 = msg("shows-two");
    let m5 = msg("shows-five");
    let marker = antt_text::print::CUT_MARKER;
    let message = &b.errors[0].message.finding();
    let message = |n: &str| {
    let message = |n: &str| {
    let messages = antt_terms::with_large_stack(move |_| {
    let mh = msg("shows-hole");
    let mismatch = EK::TypeMismatch;
    let mk_at = |n: &str| {
    let msg = |n: &str| {
    let msg = |n: &str| {
    let msg = |n: &str| {
    let msg = |n: &str| {
    let mut advised = 0;
    let mut again = src.to_string();
    let mut again = src.to_string();
    let n = 20_000;
    let n = 3_000;
    let n = 50_000;
    let n = 70;
    let n = get("n");
    let n = with(&src, |c| {
    let named = |n: &str| -> (String, Vec<String>) {
    let names = ["arg", "head", "fromApp", "chain", "nested", "flat", "inArg"];
    let names = |e: &crate::elab::error::ElabError| -> Vec<(String, String)> {
    let names = |e: &crate::elab::error::ElabError| -> Vec<String> {
    let names: Vec<&str> = (e.related.iter())
    let names: Vec<&str> = v.iter().map(|(n, ..)| n.as_str()).collect();
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let near = said(10);
    let nest = format!("{}r{}", "wrapℓ (".repeat(1000), ")".repeat(1000));
    let next = "`{A = …}`: a pattern before this one already names `f`'s implicit `{A}`, and `f` has no further `{A}` before its next explicit argument; remove";
    let no_type = Some(EK::CannotInfer);
    let not_kan = Some(EK::KernelRejected(antt_terms::ErrorKind::NotKan));
    let noted = notes_on(&src, &decls, "deadHyp");
    let noted = notes_on(&src, &decls, "w");
    let noted: Vec<_> = (decls.iter().flat_map(|d| &d.notes))
    let nowhere = "`{A}`: the signature has no implicit `A` at this position";
    let o : ℕ = ap (λ (c, record {{ a = a }}). a) (n, v) in
    let o : ℕ = woken n v (both (λ (c, record {{ b = b }}). c) (n, v)) in
    let o = &d.obligations[0];
    let of = |n: &str| decls.iter().find(|d| d.name == n).expect("declared");
    let of = |n: &str| decls.iter().find(|d| d.name == n).expect("declared");
    let of = |n: &str| decls.iter().find(|d| d.name == n).unwrap();
    let of_the_block = "and the clause's `where` block is not checked there";
    let one = "abbrev f : {A : Type 0} → A → ℕ → A\n";
    let one = growth("(λ _. ℕ → ℕ) [ leaf n ↦ λ a. n | node f ↦ λ a. a ]");
    let operator = format!("{NAT}\nabbrev max◌len : ℕ → ℕ\nmax◌len n = n\n");
    let or_delete = "write `[ ]` instead, or, if this is the body of a tube or of a system's component, delete that tube or component";
    let owned = src.to_string();
    let p = (d.goals.iter().find_map(|g| g.probe.clone())).expect("a probe");
    let p = goal("p");
    let p = probe_of("ecl");
    let p = probe_of("many");
    let pair = |binder: &str, head: &str| (binder.to_string(), head.to_string());
    let pasted = f("let c : package.Prim.Id ℕ 0 0 = p in let d : ℕ = Prim in d");
    let places = [
    let plain = "this stands under a face or hypothesis";
    let pn = goal("pn");
    let poly = format!(
    let pos = |decl: &str, needle: &str, nth: usize| -> (usize, usize) {
    let pre = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Le : N → N → Type 0 where\n  le : (a b : N) → Le a b\n\n\
    let pre = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Le : N → N → Type 0 where\n  zero-le : {n : N} → Le z n\n\n\
    let pre = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\ndata Susp (A : Type 0) : Type 0 where\n  north south : Susp A\n  merid : A → (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]\ndata Opt (A : Type 0) : Type 0 where\n  none : Opt A\n  some : A → Opt A\ndata W (A : Type 0) : ℕ → Type 0 where\n  mk : (x : A) → {n : ℕ} → Vec A n → W A n\n";
    let pre = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\nabbrev two : ℕ\ntwo = suc (suc zero)\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n";
    let pre = format!(
    let printed = nf(&twice("λ a_b. let f = a_b in λ a_b. f"), "k");
    let printed = with(src, move |c| {
    let printed = with(src, |c| {
    let probe = (d.goals.iter())
    let probe = dead.goals[0].probe.as_ref().expect("a probe");
    let probe = probed.goals[0].probe.as_ref().expect("a probe");
    let probe_of = |n: &str| {
    let probed = decls.iter().find(|d| d.name == "probed").expect("declared");
    let pt = [
    let quoted = antt_terms::with_large_stack(move |_| {
    let r = c.decls.iter().find(|r| r.name == "mE").expect("mE");
    let r = c.decls.iter().find(|r| r.name == "mP").expect("mP");
    let reason = |n: &str| -> Vec<Clause> {
    let refusal = probe.error.clone().expect("refused");
    let refusal = probe.refusal.as_ref().expect("a refusal");
    let refusals = |rest: &str| -> Vec<(String, String)> {
    let refused = [Some(EK::ScrutineeInCase), Some(EK::ExpectedType), None];
    let refused = all_said(format!("{NAT}\nmutual\n  abbrev g : ℕ\n  g = zero\n"));
    let refused = c.decls.iter().filter(|d| !d.errors.is_empty());
    let refused = match stopped {
    let refused: Vec<_> = (v.iter().filter(|d| d.1 != Status::Admitted))
    let refused: Vec<_> = v.iter().filter(|d| d.1 != Status::Admitted).collect();
    let right = with_the_rest_filled("suc k");
    let run = |depth: usize| {
    let run = |depth: usize| {
    let run = |shape: &'static str, n: usize| {
    let s = f.goal.as_ref().expect("a type");
    let s = h.goal.as_ref().expect("a type");
    let said = "where `k = 0` this tube starts with `0` (at `j = 0`), but the cap is `1` there — a `com`'s tubes must start at the cap";
    let said = all_said(format!(
    let said = c.decls.last().expect("t").errors[0].words();
    let said = d.errors[0].words().to_string();
    let said = first(short, "callers").1.expect("refused");
    let said = first(short, "line").1.expect("refused");
    let said = with(&nest(3), |c| {
    let said = with(derived, |c| {
    let said = wrong.error.as_deref().unwrap_or_default();
    let said = |more: &str| -> String {
    let said = |n: &str| {
    let said = |n: usize| {
    let said = |text: &str| {
    let same = with(src, |c| {
    let scope_errs = v.iter().filter(|(_, _, k)| *k == Some(EK::Scope)).count();
    let seen = with(src, |c| {
    let seen: Vec<_> = (seen.into_iter())
    let seg = [
    let shapes: [(Shape, EK); 2] = [
    let short = &decls.iter().find(|d| d.name == "shortEq").unwrap().errors[0];
    let short = ["sq _", "me (a, a)", "lp"];
    let sides = |n: &str| {
    let solved = solvers("solved");
    let solvers = |n: &str| -> (Solvers, Vec<Clause>) {
    let Some(antt_terms::globals::DataName::Sort(s)) = c.globals.lookup_data(&c.kernel_name(name))
    let Some(crate::matter::Matter::TypeMismatch(found)) = both.errors[0].message.matter() else {
    let Some(matched) = e.expected() else {
    let split = "[ i = 0 ↦ F (b 0) | j = 0 ↦ F (b i) ]";
    let src = "
    let src = "
    let src = "
    let src = "
    let src = "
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
    let src = "abbrev t : (A : Type 0) (x y : [ 0 = 1 ] → 𝕀 𝕀) → A → A\nt A x y a = a\n";
    let src = "data Bool : Type 0 where
    let src = "data D : Type 0 where\n  c : D\n  c : D\n\nabbrev x : D\nx = c\n";
    let src = "data L {ℓ} (A : Type ℓ) : Type ℓ where\n  mk : Bogus → L A\n\nabbrev h {ℓ} : (A : Type ℓ) → L {ℓ} A → L {ℓ} A\nh A l = l\n";
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\ninfixl 6 ◌⊕◌\ndata Big : Type 1 where\n  big : Big\n  ◌⊕◌ : Big → Big → Big\n\nabbrev app : {A : Type 0} {B : A → Type 0} → ((a : A) → B a) → (a : A) → B a\napp f a = f a\n\nabbrev s : ℕ\ns = let x = app (big ⊕◌) big in zero\n";
    let src = "data ℕ : Type 0 where\n  zero : ℕ\ndata K : Type 0 where\n  mk : {B : Type 0} → B → K\nabbrev id : {A : Type 0} → A → A\nid a = a\nabbrev f1 : ℕ\nf1 = let p = id (mk zero) in zero\n";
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
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!("{NAT}\none : ℕ\none = suc (zero\n\ntwo : ℕ\ntwo = zero\n");
    let src = format!("{NAT}{NAT}\nabbrev two : ℕ\ntwo = let x = suc zero in suc x\n");
    let src = include_str!(
    let src = r"
    let src = src.to_string();
    let src = std::fs::read_to_string(fixture).expect("the fixture");
    let src = |n: usize| {
    let src = |n: usize| {
    let st = |n: &str| vs.iter().find(|v| v.0 == n).map(|v| v.1);
    let started = super::OnCpu::start();
    let started = super::OnCpu::start();
    let started = super::OnCpu::start();
    let status = with(&src, |c| c.decls.last().expect("t").status);
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let status = |n: &str| decls.iter().find(|d| d.name == n).unwrap().status;
    let steps = steps_of_same(src);
    let steps = with(src, |c| {
    let steps = |calls: usize, rest: &str| {
    let steps_of_same = |src: &str| {
    let t = decls.iter().find(|d| d.name == "t").unwrap();
    let t = v.iter().find(|(n, ..)| n == "T").expect("T");
    let text = "abbrev ◌>>=◌ : Type 0 → (Type 0 → Type 0) → Type 0\n◌>>=◌ a f = f a\n\nt : (Type 0 → Type 0) → Type 0\nt f = do\n  x ← f do\n      Unit {0}\n   f x\n";
    let text = "infix 0 if◌then◌else◌\nabbrev if◌then◌else◌ : Type 0 → Type 0 → Type 0 → Type 0\nif a then b else c = a\n\n\
    let text = format!(
    let text = p.error.clone().expect("refused");
    let text = p.error.clone().expect("refused");
    let text = p.error.expect("refused");
    let text = probe_of("ec").error.expect("refused");
    let text = src.clone();
    let text = text.replace(
    let text = text.replace("  else", "   else");
    let text = |decl: &str, text: &str, after: &str| {
    let text = |n: usize| {
    let texts = [
    let told = |n: &str| {
    let too_large = EK::KernelRejected(antt_terms::ErrorKind::LevelTooLarge);
    let took = started.elapsed();
    let twice = |body: &str| format!("{NAT}\nabbrev k : ℕ → ℕ → ℕ\nk = {body}\n");
    let two = "abbrev f : {A : Type 0} → A → {A : Type 0} → A → ℕ → ℕ\n";
    let two = growth(
    let ty = with(&src, |c| c.ty("cE").expect("cE admitted"));
    let ty = with(&src, |c| c.ty("sizeF").expect("sizeF admitted"));
    let under = |decl: &str, nth: usize| {
    let v = get("v");
    let v = with(&src, verdicts);
    let v = with(&src, verdicts);
    let v = with(&src, verdicts);
    let v = with(&src, verdicts);
    let v = with(&src, verdicts);
    let v = with(src, verdicts);
    let v = with(src, verdicts);
    let v = with(src, verdicts);
    let vec = "data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n\nabbrev f : {k : ℕ} → Vec k → ℕ\nf nil = zero\n";
    let verdicts = std::thread::Builder::new()
    let w = get("w");
    let w = of("wrongSplitFace");
    let waits = format!(
    let want = e.expected().expect("expected").to_string();
    let with_a_last = said(&format!("{text}  x\n"));
    let with_more = |n: usize| {
    let with_the_rest_filled = |contents: &str| {
    let words = crate::token::RESERVED.iter().map(|(_, rw)| *rw);
    let written = decls
    let wrong = with_the_rest_filled("zero");
    let y : ℕ = after {{0}} (suc q) p m in
    let y : ℕ = after {{0}} (suc q) p zero {argument} in
    lz : LA X
    ma : MA t
    match both.errors[0].related.as_slice() {
    match reason.0.as_slice() {
    match solvers("levels") {
    match solvers("occ") {
    match solvers("scoped") {
    mb : MB t
    mk : {{A B : Type 0}} → B → A → P i A B
    mk b a = ?
    nil : Forest
    node : A → Forest A → Tree A
    node : Forest → Tree
    node : Forest → Tree
    os : E n → O n
    os : E n → O n
    osuc  : {{n : ℕ}} → Even n → Odd (suc n)
    outer = n ∷ m ∷ k
    sF (fcons t f) = sT t
    sF (fcons t f) = sT t
    sF : Forest A → ℕ
    sF : Forest B → ℕ
    sF fnil        = zero
    sF fnil        = zero
    sizeF (fcons t f) = sizeT t + sizeF f
    sizeF : Forest A → ℕ
    sizeF fnil        = w
    sizeT (node a f) = suc (sizeF f)
    sizeT : Tree A → ℕ
    sT (node a f) = suc (sF f)
    sT (node a f) = suc (sF f)
    sT : Tree A → ℕ
    sT : {X : Type 0} → Tree X → ℕ
    super::clauses_depth::on_a_stack_of(bytes, move || {
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    tf : (A : Type 0) (a : A) → Tree → A
    tf A a (node f) = ff A a f
    tn : Fo → Tr
    tn : T A
    tn : ℕ → F ℕ → T
    type Shape = fn(&str) -> String;
    use antt_terms::store::Limits;
    use crate::ast::GlobalId;
    use crate::elab::as_written;
    use crate::elab::error::ElabErrorKind as EK;
    use crate::elab::{Global, KernelRef, ModulePrefix, Table};
    use crate::matter::reason::{Clause, Edit, Origin, Shown, Solvers};
    use crate::message::RunLimit;
    use crate::scope::{GlobalEntry, GlobalKind, GlobalTable, Site};
    v.iter()
    Vec<&'static str>,
    W (suc m) k = W m (l k) → W m (r k)
    W : ℕ → Pa → Type 0
    W zero k = Q k
    which_inside : Same k k
    which_inside = same
    while passes + 1 < stops {
    with(src, |c| (c.accepted(), verdicts(c)))
    with(src, |c| {
    with(src, |c| {
    with(src, |c| {
    with_bare_names(
    with_bare_names(
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
  -- a field TYPE using the earlier fields with their implicits inserted (`comp id f`)
  []  : List A
  []  : List A
  []  : List A
  []  : List A
  a : ℕ
  abbrev all : A × B zero × At zero k × C
  abbrev apm : {{A B : Type 0}} (f : A → B) {{x y : A}} → Two A x y → T → ℕ
  abbrev both : Forest A → ℕ
  abbrev f : S¹ → C → ℕ
  abbrev inside : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → T → ℕ
  abbrev mutual
  abbrev mutual
  abbrev mutual
  abbrev mutual
  abbrev mutual
  abbrev mutual
  all = (k , k , k , k)
  ap : {{X : Type 0}} → (X → ℕ) → X → ℕ
  apm f w t = zero
  ask : ℕ → (ℕ → Prog) → Prog
  b : Bool
  b : Lp A
  b0 : BadArity
  b0 b1 : Bad4
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  big : Big
  big : Big
  big : Big
  big : Type 0 → universeTooSmall
  bnil : Bag A
  both f = sizeF f + sizeF fnil
  box : A → Box A
  box : A → Box A
  bp : (i : 𝕀) → BadArity [ i = 0 ↦ b0 | i = 1 ↦ b0 ]
  bs : (i j : 𝕀) → BadArity [ i = 0 ↦ bp | i = 1 ↦ bp j ]
  c0 : C³
  c2 : {{n : ℕ}} → Vec A n → T2 A
  cls : A → Quot A R
  cls : A → Quot A R
  cntF (fcons t f) = cntT t + cntF f
  cntF : Forest ℕ → ℕ
  cntF fnil        = zero
  cntT (node a f) = a + cntF f
  cntT : Tree ℕ → ℕ
  comm : (x y : A) (xs : Bag A) (i : 𝕀) → Bag A [ i = 0 ↦ x ∷ y ∷ xs | i = 1 ↦ y ∷ x ∷ xs ]
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : A → List A → List A
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  cons : ℕ → {{n : ℕ}} → V n → V (suc n)
  consℓ : A → Listℓ A → Listℓ A
  count_0 : «in» → «in»
  csq : (a : A) (i j : 𝕀) → Cyl A [ i = 0 ↦ seg a j | i = 1 ↦ seg a j | j = 0 ↦ inl a | j = 1 ↦ inr a ]
  cube : (i j k : 𝕀) → C³ [ ]
  d : X → D X
  d : X → D X
  d : ℕ → D
  data C : Type 0 where
  data E (n : ℕ) : Type 0 where
  data E (n : ℕ) : Type 0 where
  data Even : ℕ → Type 0 where
  data F (A : Type 0) : Type 0 where
  data F (A : ℕ) : Type 0 where
  data Fo : Type 0 where
  data Forest (A : Type 0) : Type 0 where
  data Forest : Type 0 where
  data Forest : Type 0 where
  data LA {{ℓ}} (X : Type ℓ) : Type ℓ where
  data LB {{ℓ}} (X : Type ℓ) : Type ℓ where
  data MA (t : Tag nil) : Type 0 where
  data MB (t : Tag nil) : Type 0 where
  data O (n : ℕ) : Type 0 where
  data O (n : ℕ) : Type 0 where
  data Odd : ℕ → Type 0 where
  data T (A : Type 0) : Type 0 where
  data T : Type 0 where
  data Tr : Type 0 where
  data Tree (A : Type 0) : Type 0 where
  data Tree : Type 0 where
  data Tree : Type 0 where
  dd : (y : ℕ) → Path D (d y) (d y)
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
  done : Prog
  dt : D true
  e : Pa
  e01 : (i : 𝕀) → Δ² [ i = 0 ↦ v0 | i = 1 ↦ v1 ]
  e02 : (k : 𝕀) → Δ² [ k = 0 ↦ v0 | k = 1 ↦ v2 ]
  e12 : (j : 𝕀) → Δ² [ j = 0 ↦ v1 | j = 1 ↦ v2 ]
  eq  : (a b : A) → R a b → (i : 𝕀) → Quot A R [ i = 0 ↦ cls a | i = 1 ↦ cls b ]
  eq : (a b : A) → R a b → (i : 𝕀) → Quot A R [ i = 0 ↦ cls a | i = 1 ↦ cls b ]
  f (loop i) (pt n) = {! !}
  f (loop i) (seg n j) = {! !}
  f : (d : D _) {{x : ℕ}} → at d x → ℕ
  f : ℕ → ℕ
  f base (pt n) = k φ ([ φ ↦ {! !} ])
  f base (seg n j) = k φ ([ φ ↦ {! !} ])
  five : Five A B C D E
  fs : (n : ℕ) → Fin n → Fin (suc n)
  fs : {{n : ℕ}} → Fin n → Fin (suc n)
  fst : A
  fz : (n : ℕ) → Fin (suc n)
  fz : {{n : ℕ}} → Fin (suc n)
  g : (n : ℕ) (y : Vec ℕ n) → f mk {{x = n}} y ≡ zero
  g : Type 0
  g : Type 0
  g : Type 0
  g : ℕ
  g = ?h
  g = ?h
  g = ?m
  go : {{n : ℕ}} → At n → Tag n → Bool
  h (suc n) = h n
  h : ℕ → ℕ
  h zero    = zero
  Hom  : Ob → Ob → Type 0
  id   : {{X : Ob}} → Hom X X
  inA : Maybe A → PM A
  inc    : A → Trunc A
  inf : (f : (m n : A) → Two A B) → Two A B
  inFo : (A : Type 0) (e : Eqv A ⊤) (a a' : A) → Fo → (k : 𝕀) → ⊤ [ ]
  inFo A e a a' (fcons t f) = λ k. inTr A e a a' t k
  inFo A e a a' fnil = λ k. com 0 1 (i. V i A ⊤ e) a [ k = 0 ↦ j. vin j a' (e.0 a') ]
  inj : (B : Type 0) → B → T1
  inl inr : A → Cyl A
  inner : (k : ℕ) → Vec ℕ q → ℕ
  inner : (k : ℕ) → Vec ℕ q → ℕ
  inner q true = zero
  inner r true = zero
  inside p q e t = apm (λ r. suc r.0) e t
  inTr : (A : Type 0) (e : Eqv A ⊤) (a a' : A) → Tr → (k : 𝕀) → ⊤ [ ]
  inTr A e a a' (tn f) = λ k. inFo A e a a' f k
  ipt : (n : ℕ) → IZ n
  it : Bool
  it : Bool
  just : A → Maybe A
  just : A → Maybe A
  k : A
  ka kb kc : BadCorner
  kpt : K
  kseg : (i : 𝕀) → BadCorner [ i = 0 ↦ kb | i = 1 ↦ kc ]
  l : Pa → Pa
  l : ℕ
  l0 : BadLine
  law  : {{X Y : Ob}} (f : Hom X Y) (P : Hom X Y → Type 0) → P (comp id f) → P f
  leaf : Tree A
  leaf : ℕ → Tree
  let g : (j : 𝕀) → Bool = λ j. vproj k (y j) e in
  let g : (k : 𝕀) → Bool = λ k. (let y : V j Bool Bool e = vin k true (e.0 true) in vproj j y e) in
  let y : (j : 𝕀) → V j Bool Bool e = λ j. vin j true (e.0 true) in
  lki : {{n : ℕ}} → (i : 𝕀) → IZ (suc n) [ i = 0 ↦ ipt (suc n) | i = 1 ↦ ipt (suc n) ]
  ll : (i : 𝕀) → BadLine
  ln  : (i : 𝕀) → L [ ]
  ln : (i : 𝕀) → Bad3 [ i = 0 ↦ Bad3 | i = 1 ↦ pt ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  lp : Path (Lp A) b b
  lp lq : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  lpt : L
  me : A → Path (Su A) n s
  merid : A → (i : 𝕀) → Susp A B [ i = 0 ↦ north | i = 1 ↦ south ]
  meridL : List A → (i : 𝕀) → Susp A B [ i = 0 ↦ north | i = 1 ↦ south ]
  mk  : (x : T1) → (B : Type 0) → (b : B) → (i : 𝕀) → T1 [ i = 0 ↦ x | i = 1 ↦ inj B (idf B b) ]
  mk : (n : ℕ) → P n
  mk : (n : ℕ) → P n
  mk : (n : ℕ) → {F} n
  mk : (n m : ℕ) → {F} n m
  mk : (notStrictlyPositive → ℕ) → notStrictlyPositive
  mk : A1
  mk : B1
  mk : Bad ℕ
  mk : D F
  mk : List A → W A
  mk : R X Y
  mk : W
  mk : ℕ → {{u : U}} → T
  mk2 : Bad2 nil
  mkE : (k : ℕ) → E k
  mkp : A → B → Pair A B
  mkp : Pr a b c d
  mkR : (n : ℕ) → R n
  mod _ (m : ℕ) where
  mutual
  n s : Su A
  nil  : Vec A zero
  nil  : Vec A zero
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : List A
  nil : Listℓ A
  nil : Vec A zero
  nil : Vec A zero
  nil : Vec A zero
  nil : Vec A zero
  nilℓ : Listℓ A
  node : (l r : Two A B) → Two A B
  node : (ℕ → Tree A) → A → Tree A
  node : C → C
  node : C → C
  node : Tree → Tree → Tree
  north south : Susp A B
  nothing : Maybe A
  nothing : Maybe A
  one : One
  oops : (i j : 𝕀) → BadCorner [ i = j ↦ kb | j = 1 ↦ kseg i ]
  other : ℕ
  p    : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  p2 : (a : A) → (i : 𝕀) → T2 A [ i = 0 ↦ c2 {{n = zero}} nil | i = 1 ↦ c2 {{n = suc zero}} (cons {{n = zero}} a nil) ]
  pair : A → B → Pair A B
  pair : A → B → Pair A B
  pair : A → B → Pair A B
  pair : A → B → Pair A B
  pair : A → B → Pair A B
  pair : A → B → Pair A B
  pair : A → B → Prod A B
  pb : (n : ℕ) → B n
  pd : (n : ℕ) → D n
  ph : Ph
  ph : Ph
  pl : (n : ℕ) → L n
  pn : (n : ℕ) → N n
  pt   : T²
  pt : (n : ℕ) → M n
  pt : Bad3
  pt : T²
  pt : ℕ → C
  pt : ℕ → C
  pt : ℕ → C
  pth : (a : A) → (i : 𝕀) → PM A [ i = 0 ↦ inA (just a) | i = 1 ↦ inA nothing ]
  pu : (n : ℕ) → U n
  pw : (n : ℕ) → W n
  q    : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]
  q : Bool
  q : {{p : Pa}} → Q p
  r : Pa → Pa
  r : ℕ
  rbad : (x : TR A) (g : TR A → A) → (i : 𝕀) → TR A [ i = 0 ↦ x | i = 1 ↦ rinc (g x) ]
  refl : Eq A x x
  rf : Eq x x
  rf : Eq x x
  rinc : A → TR A
  same : Eq x y
  same : Same x x
  same : Same x x
  same : Same x x
  seg : (a : A) (i : 𝕀) → Cyl A [ i = 0 ↦ inl a | i = 1 ↦ inr a ]
  seg : (i : 𝕀) → Bad4 [ i = 0 ↦ b0 | i = 1 ↦ b0 ]
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]
  sg : (n : ℕ) → Sg n
  snd : B
  spt : Sq
  sq  : (i j : 𝕀) → K [ i = 0 ↦ kpt | i = 1 ↦ kpt | j = 0 ↦ kpt ]
  sq : (i j : 𝕀) → Sq [ i = 0 ↦ spt | j = 0 ↦ spt ]
  sq : (n : ℕ) (i j : 𝕀) → N n [ i = 0 ↦ hcom 0 1 (pn n) [ j = 1 ↦ k. hcom 0 k (pn n) [ j = 0 ↦ l. pn (suc n) ] ] | i = 1 ↦ pn n ]
  sq : (x y : Tr A) → Path (Tr A) x y
  squash : (x y : Trunc A) → (i : 𝕀) → Trunc A [ i = 0 ↦ x | i = 1 ↦ y ]
  sT (node a f) = a
  sT : Tree ℕ → ℕ
  su : (n : ℕ) (i j : 𝕀) → U n [ i = 0 ↦ hcom 0 1 (pu n) [ i = 1 ↦ k. hcom 0 k (pu n) [ j = 0 ↦ l. pu (suc n) ] ] | i = 1 ↦ pu n ]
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
  surf : (i j : 𝕀) → T² [ i = 0 ↦ lp j | i = 1 ↦ lp j | j = 0 ↦ lq i | j = 1 ↦ lq i ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]
  ta : {{A : Type 0}} → List A → Tag
  tag : Tag
  tb : (n : ℕ) (i : 𝕀) → B n [ i = 0 ↦ hcom 0 1 (pb n) [ 0 = 1 ↦ k. pb (suc n) ] | i = 1 ↦ pb n ]
  tb : Tag
  td : (n : ℕ) (i j : 𝕀) → D n [ i = 0 ↦ hcom 0 1 (pd n) [ i = 1 ∨ j = 1 ↦ k. pd n ] | i = 1 ↦ pd n ]
  tg : Tag xs
  tinc : A → TH A
  tl : (n : ℕ) (i j : 𝕀) → L n [ i = 0 ↦ hcom 0 1 (pl n) [ j = 1 ↦ k. pl n ] | i = 1 ↦ pl n ]
  tr : A → Tr A
  tri : (i j : 𝕀) → Δ² [ j = 0 ↦ e01 i | i = 1 ↦ e12 j | i = j ↦ e02 i ]
  true : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  tsq  : (x : TH A) (a : A) → (i : 𝕀) → TH A [ i = 0 ↦ x | i = 1 ↦ tinc {{! a !}} ]
  tt : Unit
  tt : Unit
  tt : Unit
  tw : (n : ℕ) (i : 𝕀) → M n [ i = 0 ↦ hcom 0 1 (pt n) [ i = 1 ↦ k. pt (suc n) ] | i = 1 ↦ pt n ]
  twice : {{X : Ob}} (f : Hom X X) → Hom X X
  two : (x y : A) (z : B) → Two A B
  two : A → B → Two A B
  two : Two A x y
  two2 : Two2 A B
  unbox : A
  v : T
  v0 v1 v2 : Δ²
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  vcons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)
  vnil : Vec A zero
  vnil : Vec A zero
  vnil : Vec A zero
  vnil : Vec A zero
  vnil : Vec A zero
  where
  where
  where
  where
  where
  where
  wrap : ℕ → Wrap
  ww : (n : ℕ) (i j : 𝕀) → W n [ i = 0 ↦ hcom 0 1 (pw n) [ j = 1 ↦ k. pw (suc n) ] | i = 1 ↦ pw n ]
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
  zero : ℕ
  zero : ℕ
  zero : ℕ
  «data» : «in»
  «let» : «in»
  λ i. g 0
  λ i. g 0
  ◌∷◌  : A → Bag A → Bag A
  ◌∷◌ : A → List A → List A
  ◌∷◌ : A → List A → List A
  ◌∷◌ : A → List A → List A
  ◌∷◌ : A → List A → List A
  ◌∷◌ : ℕ → A → A
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
"
",
",
",
",
",
",
",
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
);
-- (m is bound before the face, so the match cannot solve it)
-- `zero + f` computes to `f`, so `law`'s value is the identity
-- a dependent Σ: the second component's type mentions the first
-- an implicit answered by the body's own binder, and one inserted silently
-- an infinitary recursive field
-- constructors η-expand against a function type
-- let, typed and untyped
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! in, per-declaration verdicts and kernel normal forms out. Every test runs on the kernel's
//! large stack, as the `antt` command does.
//! The elaborating session end to end (spec §4 through the kernel's front door): surface source
///
///   where it stands, in its own words, when the second try has left it again.
/// "An interval variable is expected", "a cofibration is expected", `vin`'s and `vproj`'s refusals
/// "it reads `0 = 1`", or "with `i = 0` assumed it reads `0 = 1`".
/// (`[ ]`, the boundary-less cube, the type of lines) — a λ binds all n dimensions
/// (`report::what_they_compute_to`, s7 §7.2): short normal forms whole, also where the quoted side
/// (`report::where_they_differ`, s7 §7.2), and its own sentence follows whole: a term whose own
/// (`λ A. λ {n} v. n`); a `{m}` naming no implicit there lists the ones available; and a `{x}`
/// (`λ i. λ j.` too, and clause patterns), an application takes all n and carries the boundary
/// (accepted, verdicts)
/// (the kernel's prelude and the elaborator's) starts all the same, since those are admitted under
/// (the torus), a diagonal face over them (the 2-simplex), a one-sided square and a free
/// (what the clause compiler then makes of the overlapping clauses is not this test's subject).
/// (which the shape `globals` — seven global names under each binder, four times as deep —
/// - `a-nest-beside-one-that-waits`: the first argument waits after it has made something, and the second holds such a nest. (Guards against an internal error when ranges of dropped metavariables had to lie apart.)
/// - `handed-over`: inside the scrutinee a tuple waits and is let through. Its stand-in goes with the try.
/// - `left-waiting`: inside the scrutinee a tuple waits that nothing lets through. It goes with the first try. It is refused
/// - `nest`: the scrutinee holds an `elim` that has itself waited after it had made something.
/// - `never`: nothing decides `{B}`: the `elim` is refused where it stands, in its own words.
/// - `older`: the scrutinee decides `{C}`, which is older than the `elim`.
/// - `solved`: the scrutinee makes an implicit and solves it. `level`: a level metavariable too.
/// [`a_value_a_comparison_decided_for_a_placeholder_is_said_to_be_so`] under a parameter that the value does not name. The placeholder's solution
/// `"scratch.T.pt"`.
/// `[φ ↦ …]` at a term variable; `h`'s `seg` case is a SMALL term over `seg n i`'s dimension with a system
/// `_`. The message then says which `_` that is and where it got the value (positions
/// `antt check` on deeply nested SURFACE binders is linear in the nesting depth, as the core
/// `b14`, a type of fourteen doubling `let`s: as a tree it is past the bound under which `Elab::determined` reads a type back plainly.
/// `Big {?A[k …]} twelve (g u)` where `Big {?A[suc k …]} twelve (g u)` is expected. The solution
/// `com` as the derived hcom-of-coe, and `∀ i. φ` eliminated to the clauses not mentioning `i` —
/// `deep`, as the next test shows for a value). The first syntax error stops a surface file, so
/// `elim e as P Q [ … ]`, a motive for each sort of a `mutual` signature: a blank or a hole in the place of a motive, whole or under a λ.
/// `Ev::assert_head_form_here`). Every build does so however many there are, and
/// `expected` and `actual`, s7 §7.2). This checks four that say "has type `T`" (a term where a
/// `Fam d̄ k` ignores `k`. The step's `ih u x` compares `Big {A = Fam d̄ k} twelve (g u)` with `Big {A = Fam d̄ (suc k)} twelve (g u)`, where the two
/// `HoleBeneathSecondCube` met the dimension only through a case too large to be read back
/// `i = 0` is passed over by the run that ends first, and elaborated by the check that waited.
/// `Id ?X` stands as a definition applied and unfolds to a metavariable. A constructor's application
/// `KernelRejected` — keeps its witnesses elsewhere: antt-text's tower of stuck compositions,
/// `name : type` and a line `name = body`. Stored text prints as it was handed over.
/// `out_s` (matches §16.6): so a later case that splits further — whose motive reads the
/// `pub` on a clause line, rather than on the signature, is an error at the keyword,
/// `R ?X (B … p)` and `R (ℕ × ℕ) (C … p)` can only be told equal unfolded. The λ in `test` makes `use` look ahead, and the `pair` in `control`
/// `ResourceLimit` error (the parser's, the scope checker's or the kernel's, whichever gives out
/// `S`, which is still open when the `elim` is met. So the `elim` waits, the application looks ahead to its expected type, and that decides the level. Were the
/// `Shown.normal`): computed after the declaration in a task of its own over the
/// `suc`, not as the body, so it carries no boundary and the split beneath `seg` still names it.
/// `T n` takes about 3 n steps to reach its head form. A use that only asks whether it is `𝕀`, `𝔽`,
/// `tests::pattern_at_an_open_type`.)
/// `useP F g u` asks `F (g ?m) ≡ F (g y)`, so `g ?m ≡ g y` at the record type. `P` has a field of
/// `vin` against an expected type that is still an unsolved implicit, and an `elim [ … ]` without a scrutinee against such a goal: each
/// `w` nothing.
/// `{! e !}` records whether `e` fits without failing the declaration; a filled hole where a
/// a `[φ]`, a cubical subtype or a partial type does not compute that form. A constructor checked
/// A `com` whose tube does not start at its cap, or disagrees with an earlier tube where they
/// A `com`'s line that is moved under a tube is moved as it stands. What the tube's face kills
/// A `mod _` block's parameters are elaborated with what stands under them, never on their
/// A `mutual` block of DEFINITIONS inside `mod _ (Γ)` (spec §4.12 with matches §11.9 as built): Γ is
/// a `mutual` group, with `r` a variable, for overlapping tubes, and for a comparison that waited.
/// A binder named like a MODULE, the first segment of published items' names, as `Prim` is of `Prim.Id`, keeps its name in a goal's
/// A blank, or a level left to be inferred, that sixty-nine definitions hand down spends the path's sixty-five attempts. Once it is solved the
/// A case of `elim e as P Q [ … ]` may write its constructor behind its type, which tells an overloaded name apart: `nil` is `L`'s too. (A test, and no accept
/// A chain of level solutions whose offsets add up past 2³² is refused in words.
/// A check opened with a byte budget or a step limit far below what antt's built-in texts cost
/// A check waits also if its first try has made metavariables, as long as all that the try did is confined to them (spec §4.5,
/// A cofibration shown in a goal or a message is rewritten variable-first (`i = 0`); where the
/// A comparison over LEVELS or over a solution's UNIVERSE that failed late prints its pair at the
/// A constructor is checked beneath the binders of an expected function type, which supply the fields that it is short of (§4.5). A
/// A constructor of a `mod _` block shares its name with those above the block, inside the block as below it, and an operator shares their fixity (spec §3.4).
/// A constructor of one data type with parameters, where no type is expected, states its own
/// A constructor PATTERN nested deeper than the thread can read: the scope checker's pattern
/// A constructor whose missing fields are more or fewer than the binders of its expected type:
/// A declaration's name, its first error's kind, the message before its closing clause (which says
/// A deeply nested constructor spine (and nested applications) elaborates in linear time and
/// A face's refusal can print a case that is a hole. The message must end by saying what each one is: here, which hole. (The `lp` clauses match the later
/// A field's type may wait on a metavariable without being headed by one. `Box T` has one field, of
/// A goal's context listing is linear in the context's depth: eight times the binders, about
/// A goal's type is shown in NORMAL form too when that differs from the glued form (spec §7.2
/// A hole does not compute the head form of a defined type to record its goal, so a goal that
/// A hole in a later component of a system, or a later tube of a composition, is told the faces the
/// A hole in text that is never elaborated is still listed, so a file with `?` in it never reports complete: also one in the `where`
/// A hole or an undetermined placeholder in the signatures of a `mutual` function block — the
/// A hole whose text one visit passes over and another elaborates is listed once, as an ordinary goal. In `x` the branch `i = 0`
/// A hole written as a path constructor's case's body is assumed, by the cases beneath that must
/// A hole written in a signature shows in the two refusals of a clause's patterns against that
/// A hole's goal is recorded when the hole is met; a metavariable in its type that the rest of
/// A kernel rule on a text where the "one definition" would be a
/// A level equation met under a boundary comparison keeps the boundary's wording when it fails
/// A LEVEL metavariable a refusal shows is explained in its legend too, after the
/// A level that is inferred past the bound, in text that the finished term does not hold: an argument that a `where`
/// A metavariable in the argument of a neutral at a record type is solved only if a field forces it.
/// A mismatch with wording of its own that shows an unsolved `?N`, and for which the solver has
/// A name's row in the elaborator's table: declared (an id, the scope checker's entry, an empty
/// A note is taken back if its text is elaborated after the run that noted it has ended. Where `i = 1` is assumed the tuple's type
/// A numeral refused at a type not yet determined names a variable to write a type for only if that
/// A path constructor that lacks arguments or dimensions is advised a λ where one serves, and the added dimension is not called an implicit argument.
/// A path constructor used bare or under-applied against an extension type η-expands
/// A path type's faces are typed under their equation (`B i [ i = 0 ↦ b0 | … ]` is PathP itself;
/// A pattern refusal prints its argument's type by the refusing clause's own names, as a goal in
/// A pattern refused for not fitting its argument's type carries the types its
/// A pattern's constructor that belongs only to a data type that was not admitted (its declaration
/// A placeholder in the module telescope that an EARLIER member's signature mentions and a LATER
/// A premise under a cofibration is elaborated in every branch and joined by a split; a face that
/// A printed projection and a printed tuple read back, and to the same term: as an argument, as a head, from
/// A probe `{! e !}` with the right type but the wrong value on a face is told what the text with `e` in its place is told: the value
/// A record FIELD's type may open with implicit binders (spec §4.11 lists a field's type among
/// A refusal can show a value the reader never wrote: the one a comparison chose for a written
/// A refusal that quotes two long sides begins with where the two first differ as printed
/// A refused call is told of a constructor among its arguments only if that one lacks an argument.
/// a rejection; cofibration arguments; projection from a partial Σ where φ holds; a cubical
/// A scope error rejects its own declaration group and the file goes on: the group's names
/// A signature with n implicit arguments, each determined by a later explicit one, is examined for determinedness (§4.11) binder by binder.
/// A sketch whose last clause is wrong whatever fills the holes: it has `zero` where its faces want `suc k`. A later argument's match stands inside the cube, so a face is ONE comparison of
/// A system checked against a partial type `[ψ] → A` must cover `ψ`. The elaborator checks that
/// A system's elaboration is linear in its components: four times as many, about four times the
/// A tactic in a step that nothing can put off does not refuse for a wait (`vain`). A step that a recursive call wakes is held to the case that it stands in (`woken`). What is no
/// A type metavariable (here a family, `{F}`) whose only solution is a type of the wrong universe: the
/// A type mismatch that shows unsolved metavariables, where the solver has no reason of its own
/// A type under a cofibration that can never hold is text in a dead position whatever it mentions:
/// A type under a disjunction may name a `let` whose value is still open. Read alike in every branch it stands, also with text that is dead in one, and the kernel has it when the
/// A value of n nested constructors checked against a FLEXIBLE type refines that type n times. Each refinement's universe is read off its
/// A variable whose type is still an unsolved implicit, used where a dimension, a cofibration, a
/// A written `+` chain in a level is summed by the scope checker into one node (the chain is
/// A λ against a dependent function type over the interval instantiates the codomain in the
/// A λ with more binders than its type has room for is told so, with both numbers, at the first binder that is one too many. The rows: a field's λ; a typed group; a written `{b}` that answers an implicit of the signature; a
/// admitted — where the recursive checker it replaced had to answer `ResourceLimit` here — with
/// AFTER an explicit one, is a function head: its η-expansion ascribed with its
/// against `T n` does, and a λ or a clause's binder still finds the function type behind `Fn`.
/// agree with it on shared faces, as a constant OF ITS BOUNDARY TYPE `Π Γ. A [φ ↦ u]`, read through
/// ambient dimension or a cofibration variable, a λ with too few binders, a partial application
/// An `elim` with no motive is a body behind `[φ] →`, also where the signature has an implicit position before the face or after it (spec §4.10).
/// An `elim` with no motive may stand where a type is written. As a part of a type that is checked against `Type 0` it is a type of `Type 0`; elsewhere its cases decide its level, in any order.
/// an `hcom` is (§4.8 cites the published rules; this premise implies the one the kernel checks
/// An `hcom`'s type must be Kan, and a `vin`'s or `vproj`'s dimension its V type's own. The
/// an application, in a chain; a tuple nested, flat and as an argument. Each definition's printed type and normal form are put back
/// an endpoint may apply a partial element live only there); a hole in a dead λ or clause body is
/// An obligation's waiting constraint is printed as recorded, its levels not substituted; a level
/// An omitted implicit that only a LATER argument of the same application decides: the check of an earlier
/// and `?A` at either spine is evaluated through to one and the same call. What is held is that there is no jump.
/// and a line where the cube is expected are located errors.
/// and admitted. In a `mutual` block a member's mark or line is the block's error.
/// and one taking it as an argument, are refused at the later member's root split.
/// and the declaration is admitted.
/// and whatever else it holds; the file goes on. A block without parameters is accepted, and so
/// apart from the copies an earlier split re-bound).
/// applied to an argument) and the one that prints both sides (a path constructor short of its
/// are both consumed.
/// are entered unadmitted, so a later use is "depends on unadmitted" rather than "not in
/// are said once) and the reason says what it stands for; nothing is left for a closing clause.
/// argument and is not counted out (the fixtures' heads tell the story).
/// argument and the clause for their end point does not, so whatever fills the holes the two do not meet by computation.)
/// argument follow a proof binder), and when the implicit is a nested application's (of another name or of the same one).
/// argument's part that needs it waits, and is let through (spec §4.5 "A check waits for its type"). It is refused where it
/// arguments of an infinitary field, and recursive fields.
/// arguments, level arguments written on a constructor. (A path constructor of two dimensions or
/// as a declaration, and the two are held equal by `λ i. …`, which is a path between them only if they are convertible.
/// as a definition's implicits — inserted and solved, result-determined ones where the use is
/// as a goal's context notes it; where every name is one that the clause writes, nothing.
/// as at any application); one applied to SOME of its fields, or bare with an implicit field
/// as much with two motives as with one, and with one the scrutinee is read once. Read twice, it would cost a reading more.
/// Asserts that each row's declaration in `src` is rejected with exactly the row's first error.
/// at a time — with a level parameter and a `⊔` underneath, and with nonzero summands.
/// become the kernel's path type, λ into a path type, path application, `hcom`, `coe` — and the
/// before η-expanding them.)
/// binder shares an implicit's name is explicit, and implicits are given in declaration order.
/// binder's annotation is compared with the expected domain), and the evaluator panics there.
/// blank beneath it; the written type then solves the blanks one by one, the youngest first. At four times the depth the cost may grow sixteenfold, as the wakes do, and no faster.
/// block is admitted.
/// block of a clause that is passed over from a pattern on (`t`; in `v` that clause stands in a `where` block itself, which is read
/// blocks (the scope checker's block reader recurses once per block; nested `where` blocks,
/// body says (here a point at the wrong index), and a note at the tube's cofibration says so. A tube
/// both types, and explains the first type's metavariables before the second's.
/// bound and used when escaped. The other words spelled like names are refused when escaped.
/// bound by a `{n}` written there; a `{b}` naming a later implicit lets the earlier one be
/// bound by a cofibration binder, otherwise the goals beneath, reading the case back, decide
/// Boundaries: a λ into a path type whose endpoints are wrong is caught by the elaborator, which
/// boundary shape elaborates to the kernel's `Ext` — a diagonal, one side, a conjunction, none
/// Brackets whose formula is too long for the stack are not taken for a list.
/// brings in (the case is read back as what it computes to): the hole is explained after the
/// budget is whole again, so the closed call of 2 ^ 32 that stands beside it, the same on both sides, is told equal from its
/// budget's REJECTION path — and with it this crate's mapping of the kernel's `ResourceLimit` to
/// builds, and the kernel's evaluator has no value for an uncovered split); a hole in a face that
/// built); a clause that binds the dimension as a PATTERN the same; an `hcom` tube
/// by computation up to a `coe` along a constant line.
/// calls of `Fam` differ in their last argument, behind many others. (For a solved metavariable: the test below.)
/// can never hold is still reported; a type under a disjunction serves when one branch's reading
/// cannot hold yields the empty split without being elaborated (no evaluation outside a branch,
/// capped printer stopped the text, its marker stays whole at the end wherever the cut fell.
/// carry those types as data too (the report's `expected` and `actual`, s7 §7.2).
/// cell), then filled once.
/// chain instead of descending it). On a 4 MiB thread every one of them ends in a verdict —
/// Check `src` on the kernel's stack and hand the result to `f` there (the checked session
/// checked against a type, nameable `{X = e}`, bound by `λ {X}` or inserted in a literal. A field
/// checked it (a later comparison forces a `let`-bound composite), and the evaluator panics there.
/// cofibration, so for the cases beneath `loop` they stand opaque over `φ` among other entries —
/// compared with the declared one first and the refusal read `TypeMismatch`. Exactly at the bound
/// compares the body's faces with the type's itself (`BoundaryMismatch` at the λ's body, s4 §4.4 as
/// comparison that failed late.
/// conditions (2) and (3)). Each `elim` here is refused for its motive, `{B}` of `ap''`, which the argument after it decides,
/// constant leaves with its split however the split is left (matches §16.6 "An unfinished case stands by
/// constant line is the identity).
/// constant stood, `m2`'s second `elim` compares `suc zero` with its own `base` case `suc ?`,
/// constructor belongs to — each the very string the message quotes.
/// constructors computing to their faces; a face applying a path constructor without its
/// context. It hides the module there, so the module's item beside it is shown behind `package.`: what the context
/// converts to every other's (whichever branch that is); a path type's endpoints may mention a
/// Core text with the names of the checked text's own items as the text writes them: `pt` for
/// cube the body's own case opened is recorded, not only the last). `n`: the hole stands under
/// cures it: the variable's type is the numeral's own, a metavariable applied to distinct variables.
/// data (the report's `expected` and `actual`, s7 §7.2): what the context supplies is `expected`,
/// dead position is what stands there anyway: neither gets a note. While dead text was refused,
/// debug assertions, and went past the bound on a busy one.
/// declaration ends. Read otherwise, or wrong, it is refused.
/// declaration's end, when a level metavariable the failure showed may since have been identified
/// deep evaluation the parser can express flat, a follow-up for whoever finds one.
/// definitions taking Γ first. A closed parameter at the top level (`Tree ℕ`) is the same case
/// depends on an argument not yet elaborated, nothing is compared early and the old order stands.
/// dimension of a path type; a tuple pattern. The controls, with the old words: a type that is no function type from the first; and one
/// dimension with `[ ]` (docs/kernel/extension-types.md §7; spec §4.9) — admitted, their
/// dimension); "lands at index …" is checked in tests/determined.rs.
/// dimension, and corners that disagree, rejected where they are declared.
/// directly under a signature. Each is an error at the word, recorded on no declaration, and what stands there is still read
/// does not. Were the type of `use p (λ n. (n , n))` compared with the expected type again after the arguments, `test` would take twice the steps
/// Each kind of place where text stands under a cofibration that can never hold has its own words
/// each metavariable the type shows stands for, and lists each in `related` (spec §5.10, s7 §7.2).
/// Each program is admitted as written. With the marks `«»` taken off `word` it is refused, and the
/// Each refusal of a constructor application that prints a type says, after its own words, what
/// Each try of a check that waits makes level metavariables of its own, however many. Here the `elim` waits for four later arguments in turn, and its
/// each tube compared with the cap at `j = r`).
/// earlier cases back as faces that must agree where they overlap — is typed, its goals are
/// earlier ones left (spec §4.8), with what has been applied since.
/// Eight more wordings that print a type carry it as data (the report's
/// eight times the time to report the hole under them (measured ≈7× in this profile) — not
/// elaborator requires both itself because it evaluates what it builds before the kernel has
/// elaborator's comparison refuses it. That must hold in a `where`-bound function, in a member of
/// enclosing `mod _`'s telescope included, which those signatures are what settles — withholds
/// Entering a `[φ]` binder assumes φ, however it is entered: silently before a λ or any term, a clause, a
/// equation (or under that and an enclosing tube's) is a dead position, and the grammar of boundary
/// error (the parser's own, `ElabErrorKind::ResourceLimit`, named like the kernel's) instead of
/// error says how to write the word as a name.
/// every shape is an ordinary admitted program (the pattern one an ordinary type error).
/// Every word for which a message advises an escape ([`crate::token::Rw::escaped`]) can be declared,
/// extended interval scope (the dimension variable exists only there).
/// Faces on different formulas are compared pair by pair, and every comparison is counted. So a
/// faces. Bound ×10 against timer noise. Both shapes are refused once the elaborator has been
/// far as a goal's text goes, for that question alone; the sentence quotes them as it did. Where the two part past that cap too, the message is what it was.
/// field's type is a `coe` stuck on `?U` in its type line. The unifier sees what the type waits on and
/// first on this build), never in a stack overflow; three deep is read and scoped as usual
/// fixture: the print of every accept fixture is read back, and the print of a module with such a pattern beside an overloaded name does not come back as the same
/// FLAT text that nests deep. Each of these shapes is written without brackets piling up, so the
/// for each visit: the type of a binder group, visited once for each binder, and a `com`'s line, visited
/// for the note (`DeadText::message`): how the text comes to stand there, how the cofibration reads,
/// front end is. Four things were each quadratic in it: an expression's span found by walking
/// function ignores, and an entry of a tactic's list. In the first two it lies in the value of `{n}`, where only the kernel sees it.
/// given, it ends by saying what each metavariable shown is (spec §5.10).
/// groups, with one motive as with several.)
/// head, so no obligation waits on what stands beneath it.
/// Higher-inductive declarations whose faces apply EARLIER PATH constructors at dimension terms
/// hold their holes inside an argument and use the module's COFIBRATION parameter `φ` as a
/// hold together it is refused in the words of the first. Those words are made once, not at every
/// holds the kernel's term arena and is not `Send`; what `f` extracts is).
/// holds the pair of projections back. Afterward the type is `One`, and η holds. (A rule that takes
/// hole's context; not in a cubical context (said, when the type could reduce), not when the
/// hypothesis, so the block is read before the body is passed over: its hole is an ordinary goal, listed once.
/// ignores `k`, so `Big twelve` need not be unfolded. The bound on the steps is a cost guard.
/// implicit its type cannot determine refuses the record at that field.
/// implicit position is inserted unnamed (`λ A v.` binds `v` to the vector, not to the length) or
/// Implicit positions are the head's skeleton positions, not binder names: a later Π whose
/// Implicit λ-insertion follows the signature's skeleton through the body's whole binder list, not
/// in `Tree A`) is mentioned by the shared motives and methods as it is, the same term in every
/// In `x` antt has something to fill in, the `{A}` of `id`; in
/// In a `mutual` block of functions, text in a dead position is noted once, at its own place, and the
/// In a path constructor's face, a composition's tube that can never hold under the face's
/// In a type that is read back as a graph, a `where`-bound function stays folded, as a definition does. Looked through, `W 24 e` would be computed: 2²⁴ leaves, and
/// in it is text in a dead position, which the kernel does not type. A cost guard: 1,024 kernel steps when it was set.
/// Indexed families and higher inductive types are declared through the kernel's theory of
/// inserted; a typed group may straddle an inserted implicit; a `[φ]` before one is entered
/// is a level like any other.
/// is about to meet an undetermined one; in synthesis position, or where the rest of the type
/// is checked too.
/// is known at once, and the tube on `i = 0` is passed over. Where `i = 0` is assumed the type is `{B}`, so the tuple waits, and the
/// is named there only, and is admitted.
/// is one whose only declaration stands in an inner block.
/// is then cut to its support, and in values the placeholder stands as the metavariable that holds the cut solution.
/// is what each did before its reader probed the budget or became a loop; three levels deep,
/// isolates), and the eliminations deferred on a carried boundary copied at every binder (in live
/// it —, and a parameter of the matched types that is a term of that context (the block's `A`
/// item at a time, 12× and up — each the best of three runs, to stand clear of a shared machine's
/// its right spine (the scope checker asks once per node), the elaboration context's map from
/// its thread's): a declaration whose check is a million Church successors deep, compared one by
/// its type"; guards against internal errors and, in `m2`, a false mismatch): `f`'s `base` cases
/// itself because it may evaluate what it builds before the kernel has checked it (a typed λ
/// just its leading implicits (s4 §4.11 "Implicit λ-insertion"): after an explicit `λ A.` an
/// kernel computes with them (`sym refl` is `refl` at `Bool` definitionally; `coe` along a
/// kind of item that an elimination is deferred on. Their boundaries are written out,
/// late (fixtures/surface/reject/cubical/BoundaryLevelDecidedLate's program), and it too says the
/// leaf is the record without fields, so η holds whatever `?m` is: nothing forces it, and it must stay
/// level, so thirty thousand hypotheses are refused about as fast as they are read. (The bound on
/// lowered term: each refused program below would be admitted by the kernel, so only the
/// made for, and an error in a term that is written, at that term.
/// means", where the walk along a long spine uses up the machine's in-place allowance before it reaches `k`.
/// member's signature solves: every signature is zonked after the whole block's signatures, so
/// member; one that is a member's own argument is abstracted. The kernel sees closed
/// memory too). The last four shapes are λ nests: `face` in a system's
/// memory: the argument of each application is passed to the codomain lazily, as the kernel's
/// message prints as data too: `expected` the argument's type, `actual` the data type the written
/// metavariable in it that was solved since to a constant is named by that constant, as the
/// metavariable over the motive's binder `k`. So the step's `ih u x` has the type
/// metavariables: `allNilℓ`'s omitted level is still open when its result type is compared. (`Listℓ` lies in `Type 0` whatever ℓ is.)
/// Mismatches that are not plain two-type mismatches also end by saying what each unsolved `?N`
/// more than 6 GB; here 50,000-deep takes a fraction of a
/// more that is short of its fields or dimensions: `tests/simp_iff.rs`.)
/// most 10× the time — linear measures 2–6× here; the copying, put back on purpose for one kind of
/// motive, is not read again: a hole in either is one goal. The scrutinee is of the first sort, then of the second.
/// neither. The user's first declaration is the one refused, at the limit.
/// nested Π binders), name resolution comparing a global's name with every enclosing binder
/// nests them deep), a flat `∨` chain in a cofibration (its formula reader), a flat constructor
/// no reason to give, says whose each one is, as the plain mismatch does.
/// no stack overflow, and the declarations after it are elaborated and admitted too. The
/// No step waits in a call's own task: refused there, the call is made in place, where the level comes first and `assumption` waits for the type of `q`.
/// noise.
/// not named by a definition `g`. To compare the nest with `g`, conversion applies both to one more
/// nothing of it is elaborated. So the declaration does not depend on a rejected declaration that
/// numbers, where the two projections are equal only if congruent, so `?m := y` is forced. `W`'s one
/// obligation decided late (a tube's, a cubical subtype's face, a path type's face).
/// obligation's own type shows it (one solved to a compound level would keep its own name).
/// of `control`. In the second text the look-ahead's comparison waits for `around`'s omitted `{k}`, and nothing is solved before the mode switch.
/// Of a line of types at a dimension, `P i A B`, the formers do not say the universe. So in a nest of n calls each `{B}` owes it, and waits on every
/// of them each time one is added or the two sides are compared (`Ev::glued_frames`,
/// omitted implicit argument holds, even in a declaration where a `_` was decided.
/// on it, read back under its interval binder by the goal beneath `loop j` (the report fixture
/// on the lowered term). Like an `hcom`'s, the comparison can solve an older placeholder.
/// once its scrutinee has been read.
/// One comparison meets 2ⁿ parts of a blank, each under a shared head.
/// One comparison solves 2ⁿ parts of a blank, each under one binder more than the last, and all under one interval variable.
/// one try.)
/// one, on a 4 MiB thread. Conversion keeps its pending work on the heap
/// only component, where no boundary is carried, `later` in a system's second component, `path`
/// operator whose type is an n-ary extension type takes dimensions written after the application.
/// or a section checked against it still states its own type, as against the metavariable itself.
/// order, and the source text that starts where the first was introduced (the position printed).
/// over the missing fields and dimensions (spec §4.5), and one of one dimension is refused at a line; a point constructor there is an error; an
/// over there as anywhere. Contents with a face live in another branch fit too.
/// overflowing the thread; the same file a hundred deep is admitted there (at two thousand
/// overlap, ON THE TERMS AS WRITTEN, is refused by the elaborator at the tube, naming the face, as
/// own checker does. Evaluating it strictly at every level is quadratic — 20,000-deep takes
/// own. So a block with parameters that declares nothing, or a `ruleset` alone, is refused, whatever its parameters say
/// parameters and earlier fields given; an earlier field met in a later field's type, a
/// parser reads it in a loop or in a recursion of small frames and hands the later passes a
/// passes the clause over from its pattern on, with its `where` block, and the branch `i = 1` reads the block. In `u` the tube on
/// path constructor `c : (x̄ : Ā) → (i : 𝕀) → X p̄ ē [ i = 0 ↦ m₀ | i = 1 ↦ m₁ ]` with faces in
/// path constructor applied in a term, its boundary checked by the kernel.
/// pattern and a flat constructor field type with sixty thousand arguments (the scope checker's
/// pattern of a missing case. The report's NAME of a declaration is the name itself.
/// per branch is refused rather than silently taken from one branch; two written proof arguments
/// pinned). A program that writes the value out gets no such ending, nor does a value that an
/// prefix operators (mixfix resolution recurses once per operator), nested one-line `mod _`
/// print a type, and end by saying what each metavariable shown is (spec §5.10).
/// probe's own metavariable. And with five metavariables in the value: the text names four and
/// probed the same way, need a line and a deeper indentation per level, so no file of sane size
/// projection `r.f`, the projection function `R.f r` and a record literal's `f = …` all treat them
/// rather than rejecting it.
/// read by a loop and may be longer than the stack): the sum is the level the summands give one
/// reader is its own recursion (a parenthesized pattern does not pass through the expression
/// reader), probed like it — twenty thousand nested `suc` patterns on a 4 MiB thread end in a
/// readers no longer recurse at all, the ordinary verdict — and never in a stack overflow, which
/// reason name that level metavariable alike (and a level equation's two levels, being the pair's,
/// reason says whose metavariable it is and names the two universes. In `y1` both universes are known when
/// recorded on no declaration; the clause still counts, so its function is complete and admitted.
/// refusal says how many it wrote, says to write them all, and then shows the signature.
/// refusal says which data type it is: `Inv n z` is `Le (s z) n`. Where it is written as that data type, nothing is added.
/// refusal says whose implicit it is and what to write. (A tuple pattern whose own type is one says that it is a product:
/// refusal there shows the whole type, whose own binders explain its variables, and not what stands beneath them.
/// Refusals say before their own sentence what their two sides compute to
/// refused with `ResourceLimit` by whichever probed pass gives out first, or, for the two whose
/// refused, holed, or given up with its group) has no data type to name: the refusal says so.
/// reported and the definition has holes rather than an error. `w`: two cubes; `v`: three (every
/// reported on the member it lies in (every signature must stand alone before a body is read),
/// run ends with that tube elaborated on no visit. When the second argument has decided `{B}`, the check that waited elaborates it.
/// says how many more, and the refusal's data carries all five.
/// scope", and unrelated later declarations are admitted. A parse error still stops the file.
/// scoped in, in every telescope that can hold them: Π, ×, typed λ, constructor fields, the
/// scrutinee leaves 1,000 level arguments out, so five tries make 5,000. (With the implicit arguments written there is
/// second.
/// shape, and "expected a type", end by saying what each metavariable shown is (spec §5.10).
/// Shared binder types `(x y : A)` are elaborated once per name with the numbering the type was
/// shows is read back at the hole.
/// signature that is no function type and a `mutual` block's data parameter carry that type as
/// signature, and each ends by saying what the hole is.
/// signatures: an index telescope after the colon, constructor targets `X p̄ ē` with the index
/// silently (also between two written binders and before a hole, whose goal is then `A` under
/// silently, also when no written binder is left (`faceCl i = idv`); a nested λ may name it
/// since); `m1`'s and `m2`'s probes hold an `elim` whose holed `base` case stands opaque and
/// sixty-four, which it was while each line copied the scope's whole name table and searched the
/// so a VARIABLE of the type computes to its face under the face's equation; a face mentioning an
/// so this is no recursion at all: the declaration is
/// solved level taken for determined, the `elim` would be checked at once, at a type that mentions an open level, and be refused.
/// SOLVED METAVARIABLE. The inline motive's `Big twelve (g u)` carries `Big`'s hidden `{A}` as a
/// Spec §4.5, "A step waits". `assumption` waits for the next argument, as where `R` is written; and `o`'s check, which wakes the step, does not hide its refusal.
/// Spec §4.5: an application checked against a determined type looks ahead — its head's result
/// Spec §4.5: an application that looks ahead meets its expected type once. `B` and `C` are two definitions with the same 2⁸ leaves, so
/// spine readers and the elaborator's syntactic walk, now loops) and a level summed from thirty
/// split's constant gone with it: `m1`'s later clause uses the dimension bound where that
/// stands, in the words of its own rule, when no later parameter mentions the implicit (in `after-a-proof` too, whose λ and later
/// stated Π, to which the written arguments are applied as to a function; refused, in its own
/// structure tens of thousands of levels deep: a right-associative operator chain and a run of
/// subtype as a hypothesis (a pretype domain).
/// such a type for one without an η-rule, and congruence's "no" for final, gives a `TypeMismatch` on
/// surface slots for its level. Bound ×24 against timer noise on a shared machine; the content
/// surface to kernel indices copied at every binder (in live memory too: gigabytes for 20,000
/// synthesizes; an implicit binder outside a signature's leading telescope is refused.
/// system too wide for that is stopped by the step limit in the elaborator, before the kernel sees it.
/// Ten right-nested shapes, each checked at depth n and 4n: four times the binders may cost at
/// terms checked against it (parameters uniform), recursive fields at their own instances; a
/// terms has no `[ ]` to put there. So the face is handed to the kernel without the tube, whatever its
/// Text in a dead position inside a probe's contents does not keep them from fitting: it is passed
/// text in a dead position like any other, noted and not elaborated, and is still listed, as
/// Text that is passed over on one visit and elaborated on another is not dead, and `[ ]` written in a
/// Text that the elaborator visits more than once, and passes over each time, gets one note and not one
/// that can hold, even by one disjunct, is kept, and one at the wrong index is refused by the kernel.
/// that clause's body would: not by the walker's (the signature's and the fields' names, primed
/// that costs the square of the depth: with `g`, `path` measured 8–9× on an idle core, in a build with
/// that disagrees with its cap is likewise the elaborator's (s4 §4.8 as built:
/// that only waits for a definition to unfold, which may have room yet.
/// that the case has there, and what each metavariable in that value is.
/// The `elim` expression's four wordings that print a type, a clause's pattern against a
/// The admitted data declaration of the sort `name` as the kernel holds it, in the core text format.
/// The admitted definition `name` as the kernel holds it, in the core text format: a line
/// the block (has-holes, or unsolved when there are only obligations), the goal or obligation
/// the block's common context — every signature and body is elaborated under it and closed over
/// the closed boundary grammar (earlier point constructors applied, recursive fields), and a
/// The data declarations of a `mutual` block whose parameters' types differ: the refusal prints
/// the declaration solves is filled in when the declaration ends, in the goal's text too.
/// the declared telescopes): decided determined at the declaration with the
/// the earlier member's admitted type carries the solution, not the open metavariable.
/// The elaborator never builds a split that does not cover where it stands (it evaluates what it
/// The empty system is passed on from one partial type to the next, and where the hypotheses can
/// The kernel's bound on written levels (2²⁴, `Level::INPUT_MAX`) is the elaborator's too,
/// the kernel's read-back and checker-depth tests; a surface-level witness here would need a
/// The kinds of all that is refused in `src`, on a stack of so many bytes.
/// The legend and its data are the same as in a closed declaration.
/// the message names those binders, and says nothing of names when none of them has one.
/// The n-ary extension type (docs/kernel/extension-types.md §1–§2, §8; spec §4.3–§4.5): every
/// The note on plain text under a face or hypothesis that can never hold, which `reads` tells of:
/// The notes on the declaration `n` of `src`, each as the text that it points at and its words.
/// the parser is fine and it is the elaborator's and kernel's probed recursion that refuses
/// The parts that differ past a message's cap are printed as one writes them, if the second print is whole: an operator between its operands, no implicit argument that the text tells.
/// The path library of the surface-syntax page §1.6, in the explicit language: extension types
/// the premises on the terms as written are stronger than the ones the kernel checks on the
/// The refusals of a λ, a tuple, a tuple pattern or a record literal against a type of another
/// The same by its cost, which a second reading shows where the number of goals does not. Where no type is expected, growing the scrutinee by a hundred calls costs
/// The same refusal beside an unfinished earlier case, whose hole the wanted value
/// The same where the argument's type is large as a tree, so that it is read back as a graph: there the look itself reads the solved level
/// The second half has up to 120 more variables in the context. It does not come to the EDGE that the decision states under "What 'at once'
/// the solution is found, so it is not recorded, and the expected type still shows the metavariable.
/// The solution is recorded over its support, which has neither `k` nor the variables before it,
/// The solver's reason for a refusal names a metavariable by what it stands for and where it
/// The status and first error kind of each declaration, by name.
/// the step limit.
/// The surface parser under a stack budget: text nested deeper than the thread can read — here
/// The surface path under a stack budget (`CheckOptions::stack`, as the `antt` command passes
/// the time is loose: it takes about a second.)
/// The wordings that say what a term was CHECKED AGAINST, or what a binder was annotated with,
/// these fixtures showed that by being accepted, which a wrong note would not undo.
/// they show stands for, when the solver has no reason to give: a comparison that had to wait and
/// this correct program.)
/// thousand `+ 0`s (read by the grammar's one left-recursive loop; the scope checker sums the
/// through the system: one this wide that reached the kernel would only meet its step limit.
/// through, since the read-back writes a level as the value holds it.
/// time, not sixteen, as it would be if each component were handed a copy of all the earlier ones'
/// to give, says whose each one is; one whose sides show none says nothing more.
/// To see that something is open behind a `let` whose value is a call takes steps in proportion to the `let`s, though each doubles the one before.
/// too (s7 §7.2 `related`), in the clause's order, and keeps it when another refusal quotes it.
/// turned out false, an `hcom` tube against its cap or an earlier tube, and each boundary
/// twenty thousand parentheses on a 4 MiB thread — stops the file with a located `ResourceLimit`
/// two eliminators: it meets the holes first, waits, and is owed whole. So the sketch stands, with the case listed among what waits for a hole; and the finished text is refused. A listed loss.
/// two levels once.
/// Two projections of a 70-argument spine with two implicits in it differ in their names: the refusal shows both, and says what each `?N` is.
/// Two types that part past what a message prints of each, 4,096 bytes: the clause in front still says where. The two are printed a second time, as
/// type (s4 §4.5) — a bare one with an IMPLICIT field too (the field a metavariable,
/// type `T`. `late` asks `g a ≡ g b : Box (El ?U One)` before `w` gives `?U := constU`. Until then the
/// type is its own normal form (nothing added).
/// type is refused once its own type is known (`value`). A step waits below a tactic's list as anywhere (`listed`).
/// type is synthesized takes its goal from the contents; a constructor of a plain data type
/// type is wanted, a variable where a dimension is wanted, `.2` on what is no tuple, a number
/// type meets another expected type, a constructor at the wrong index, a boundary, and a
/// type meets that type — when an argument that can only be checked (a λ whose body is a tuple)
/// Under `open f use *` a later field's type is searched for the names to lend. However deep it is, a name is lent or the limit is told.
/// under a hypothesis), and one in the type written on a binder after the hypothesis (`u`). In `w` no pattern comes after the
/// under a path λ and `case` in a path constructor's case. Between them the last three carry every
/// universe inside a BODY, where the kernel never saw it: the body's type `Type (2³² …)` was
/// unknown type is and how to give it, not a bare `?0 …`.
/// unlike a too-deep VALUE nothing after the refusal is elaborated.
/// unreachable; a face live in its own branch of an enclosing disjunction is not dead.
/// unsolved rather than be CHOSEN by congruence. (Pinned for any later rule that compares two neutrals
/// V type's element or a data type's element is needed: each refusal says whose implicit the
/// V types (formation; `vin` against a V type with the equivalence read from the type; `vproj`),
/// variable an enclosing face determines.
/// variable at every binder, so `g y0 … yk` comes to have as many arguments as the nest is deep.
/// was cut, long ones where they differ, and a step limit that ran out, in words. Nothing is said
/// was introduced (spec §5.3 "Failed constraints"). The error carries each such place as data
/// What an unfinished case's constant is abstracted over is bound by each entry's SORT, and the
/// What antt prints into the surface language reads back (§2.1): a name that
/// What antt prints of a name with a `_` in an atom is that name, and reads back: in a goal's context, in a normal form
/// what becomes of the text, and what to write so that the note goes. There is one note, at the text,
/// what each metavariable shown stands for), what joins the two, what `related` says each is, in
/// What the test above rests on: none of the five is a term, so no definition unfolds to one.
/// what the written text has or gives is `actual`.
/// When a clause writes fewer dimension patterns than its signature's extension type binds, the
/// Where a `com`'s line collapses at its far end (into `⊤`, a record with no fields, or into `T false`)
/// Where a constructor lands at another index than the expected type has, and the expected type is written by a name that hides the data type, the
/// where it stands and again in each tube.
/// Where no type is expected, `elim e as P Q [ … ]` is checked against the type that it states, and what was read to state it, the scrutinee and its sort's
/// Where one of them is a dimension, as under `path`'s λ, two of the kernel's assertions read all
/// where the kernel's evaluator refuses an uncovered split); a TYPE that reads back differently
/// Where the quoted type shows a variable that the text cannot write as it is shown, the refusal says which it is,
/// Where the refusal of an application, a projection or a section prints the type of what it was
/// Where the scope checker refuses a mark or an `unfolding` line (spec §4.14): a mark on a clause, a line that does not stand
/// where the signature has no implicit says so.
/// where unfolding leaves the differing parts beginning as they did, or beside a hole.
/// wherever the level is written — a declared type, an offset on a parameter, a `⊔`, or a
/// Whether `src` is admitted, and what was said of it.
/// Whether an argument's type is determined (`Elab::determined`) is asked with solved LEVELS read through to their solutions. In `t` the level of `T` is solved to the level of
/// which reaches the hole and waits (no mismatch against the OTHER `elim`'s stale case).
/// whose `loop` case then fails — the probe records that and the declaration goes on, the failed
/// with an empty common context; two members fixing a parameter differently, or one fixing it
/// with another. The reason's levels are printed then too, with the same substitution, so pair and
/// with the mark that tells a second variable apart, from `antt type` asked by the name as it is written, and in what antt derives for it.
/// with the prelude's `Equiv` met structurally by a Σ-type of the same shape. ua's β-rule holds
/// words and before any metavariable is made (no stray obligation beside the error): too many
/// would not, bare, is written escaped, in a normal form, a type, an error's terms, a goal, and the
/// would take the whole step limit to compute can still be seen.
/// §2.3 "`do`": an error in what the sugar makes is reported at the text of the statement that it was
/// §4.4 (ii): at a `[φ] → A` goal a λ binds A's first argument and the proof of φ is introduced
/// Π codomain, a system against a partial type; a hole under a disjunctive face is a hole, not
/// φ); at an application the proof is inserted by entailment, and nothing is written for it.
a && b = b
a-field n (cons m a v) true = zero
a-field n nil w = zero
a-hole = two {{Res = ?}} (λ (r : ℕ) k. k 0)
a-nest-beside-one-that-waits = f5 (elim (wrap zero) [ zero ↦ two2 | suc n ↦ two2 ]) (λ h. elim (h (elim (wrap zero) [ zero ↦ zero | suc n ↦ n ])) [ zero ↦ two2 | suc n ↦ two2 ]) zero zero zero
a-tuple false k v = zero
a-tuple true k (a , b) = zero
a-whole-type n (a , b) = zero
a-whole-type n nil = zero
a1 = mk _ _
a2 n = mk _ _
abbrev a-field : (n : ℕ) → Vec Bool n → Vec Bool n → ℕ
abbrev a-hole : ℕ
abbrev a-nest-beside-one-that-waits : ℕ
abbrev a-tuple : Bool → (n : ℕ) → Vec ℕ n → ℕ
abbrev a-whole-type : (n : ℕ) → Vec ℕ n → ℕ
abbrev a1 : {F} (suc (suc zero)) zero
abbrev a2 : ℕ → {F} (suc (suc zero)) (suc zero)
abbrev ack : ℕ → ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
abbrev after : Nat
abbrev after : {{C : Type 0}} → ℕ → C → C
abbrev after {{ℓ}} : {{C : Type ℓ}} → ℕ → C → C
abbrev after {{ℓ}} : {{C : Type ℓ}} → ℕ → C → C
abbrev after-a-proof : ℕ
abbrev aHole : ℕ
abbrev aliased : Bool
abbrev allFace : (i : 𝕀) → [ ∀ j. (i = 0 ∨ j = 1) ] → Bool
abbrev allNil : {{A : Type 0}} → (n : ℕ) → List A
abbrev allNilℓ {{ℓ}} : {{A : Type ℓ}} → (n : ℕ) → Listℓ A
abbrev ambient : (A : Type 0) (u : A) (k : 𝕀) → Type 0
abbrev annot : (i : 𝕀) → Bool
abbrev annotated : ℕ
abbrev annotated : ℕ → ℕ
abbrev another-metavariable : ℕ
abbrev anyList : {{A : Type 0}} → List A
abbrev anyList : {{A : Type 0}} → List A
abbrev anyList : {{A : Type 0}} → List A
abbrev anyList : {{A : Type 0}} → List A
abbrev ap : {{A : Type 0}} → (A → ℕ) → A → ℕ
abbrev ap {{ℓ}} : (A B : Type ℓ) (f : A → B) (x y : A) → Path {{ℓ}} A x y → Path {{ℓ}} B (f x) (f y)
abbrev ap' : {{A B : Type 0}} (f : A → B) {{x y : A}} → Two A x y → ℕ
abbrev ap'' : {{A B : Type 0}} (f : A → B) → B → ℕ
abbrev app : {{A : Type 0}} → {{F : A → Type 0}} → ((n : A) → F n) → A → ℕ
abbrev app : {{A : Type 0}} → {{F : A → Type 0}} → ((n : A) → F n) → A → ℕ
abbrev app : {{A B : Type 0}} → (A → B) → A → B
abbrev app : {{A B : Type 0}} → (A → B) → A → B
abbrev app : {{g : ℕ → ℕ}} → Vec ℕ (g zero) → Id {{0}} (ℕ → ℕ) g suc → ℕ
abbrev app {ℓ} : {A : Type ℓ} → (A → Bool) → Bool
abbrev app1 : {{A : Type 0}} {{B : Type 1}} → (A → B) → A → B
abbrev app2 : (Wit : PathU → Type 0) {U : PathU} (k : (F : Box (El U One) → Type 0) (g : ℕ → Box (El U One)) (a b : ℕ) → F (g a) → F (g b)) → Wit U → ℕ
abbrev app2 : {{A B : Type 0}} → (A → B) → A → ℕ
abbrev app2 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
abbrev app2 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
abbrev app2 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
abbrev app2 : {{k : ℕ}} → ((y : ℕ) → R k → ℕ) → R k → ℕ
abbrev app3 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → F zero → ℕ
abbrev app3 : {{F : ℕ → Type 0}} → F zero → ((n : ℕ) → F n) → ℕ
abbrev app4 {{ℓ}} : {{A : Type ℓ}} → {{F : ℕ → Type ℓ}} → (A → F zero) → ((n : ℕ) → F n → A) → ℕ
abbrev app7 {{ℓ}} : {{F : ℕ → Type ℓ}} → {{A : Type ℓ}} → (Tag {{ℓ}} → F zero) → ((n : ℕ) → F n → ℕ) → A → ℕ
abbrev appA : {{A : Type 0}} → A → ℕ
abbrev applied : (A : Type 0) (a : A) (e : Diag A a) → A
abbrev applied : ℕ → ℕ
abbrev apply : {{A B : Type 0}} → (A → B) → A → B
abbrev apply : {{A B : Type 0}} → (A → B) → A → B
abbrev apply2 : {{A B C : Type 0}} → (A → B → C) → A → B → C
abbrev apply5 : {{A B C D E : Type 0}} → (A → B → C → D → E) → A → ℕ
abbrev appU {{ℓ}} : {{A : Type (ℓ + 1)}} → (A → ℕ) → ℕ
abbrev appU2 {{ℓ}} : {{A : Type (ℓ + 1)}} → (A → ℕ) → A → ℕ
abbrev appU3 {{ℓ}} : {{A : Type (ℓ + 1)}} → {{B : Type ℓ}} → (A → ℕ) → A → Listℓ B → ℕ
abbrev arg : (ℕ → ℕ) → R → ℕ
abbrev arity : ℕ × ℕ → ℕ
abbrev as-cofibration : Type 0
abbrev as-dimension : ℕ
abbrev asks : (n : ℕ) → Leaves n → Prog → Prog
abbrev asVar : ℕ × ℕ → ℕ
abbrev at : (n k : ℕ) → Bool → At n
abbrev at : (n k : ℕ) → Bool → At n
abbrev at : {{F : ℕ → Type 0}} → D F → ℕ → Type 0
abbrev at-a-determined-index : (n : ℕ) → Vec ℕ n → ℕ
abbrev at-a-number : ℕ → ℕ
abbrev at-a-path-constructor : 𝕀 → ℕ
abbrev at-a-point-constructor : ℕ
abbrev at-a-section : ℕ
abbrev at-big : T big → T big
abbrev at-no-variable : ℕ
abbrev at-suc : (A : ℕ → Type 0) → ((n : ℕ) → A (suc n) → (A (suc n) → Type 0) → Type 0) → ℕ
abbrev at3 : (k l m : 𝕀) → Bool
abbrev atZero {{ℓ}} : {{A : Type ℓ}} → ((i : 𝕀) → A) → A
abbrev atℕ : ℕ
abbrev bad : (A : Type 0) → ℕ → ℕ
abbrev bad : (i : 𝕀) → [ i = 0 ] → Bool
abbrev bad : Path {{0}} S¹ base base
abbrev bad : ℕ
abbrev bad : ℕ
abbrev bad2 : (A : Type 0) {n : ℕ} → Vec A n → ℕ
abbrev badIdx : Vec ℕ zero
abbrev bare : T big
abbrev before : (i : 𝕀) {{n : ℕ}} → [ i = 0 ] → Bool → Fin n → Bool
abbrev below : ℕ
abbrev Big : {A : Type 0} → ℕ → A → Type 0
abbrev Big : {{A : Type 0}} → ℕ → A → Type 0
abbrev big : ℕ
abbrev big : ℕ
abbrev bigLate : ℕ
abbrev bindsNothing : Pair ℕ Bool
abbrev blamesOtherCom : (k : 𝕀) → ℕ × (ℕ × Path ℕ zero zero)
abbrev blocked : ℕ
abbrev both : (A : Type 0) {n : ℕ} (B : Type 0) → Vec A n → B → ℕ
abbrev both : {{A B : Type 0}} → (A → B) → A → B
abbrev both : ℕ × ℕ
abbrev both-sides : ℕ
abbrev bound_before : (i : 𝕀) {{m : ℕ}} → [ i = 0 ] → Fin m → ℕ
abbrev built : ℕ
abbrev by-λ : T big → T big
abbrev C : (B : Type 0) (i : 𝕀) → [ (i = 1) ∨ (i = 0) ] → Type 0
abbrev C : (B : Type 0) (i : 𝕀) → [ (i = 1) ∨ (i = 0) ] → Type 0
abbrev c1 : Bool
abbrev c2 : Bool
abbrev c3 : (k : 𝕀) → Bool
abbrev call : {{A : Type 0}} {{T : Type 1}} {{C : Type 0}} → (A → T → C → Bool) → ℕ → A → T → C → Bool
abbrev cap : Path {{0}} Bool false true
abbrev chain : ℕ × R → ℕ
abbrev clause-at-a-name : Fn
abbrev clauseO : (i : 𝕀) (u : [ i = 0 ] → Bool) → [ i = 0 ] → Bool
abbrev closed : ℕ × ℕ
abbrev cnt : S¹ → ℕ
abbrev cofArg : (i : 𝕀) → ([ i = 0 ] → Bool) → [ i = 0 ] → Bool
abbrev cofibrations : Type 0
abbrev cofvar : (A : Type 0) (u : A) (φ : 𝔽) → Type 0
abbrev cofVar : (φ : 𝔽) (u : [ φ ] → Bool) → [ φ ] → Bool
abbrev comDep : (B : 𝕀 → Type 0) (p : (i : 𝕀) → B i) (k : 𝕀) → B 1
abbrev comLine : (B : 𝕀 → Type 0) (b : B 0) (p : (i : 𝕀) → B i) → B 1
abbrev comP : (u : 𝕀 → Path {{0}} Bool true true) (k : 𝕀) → Path {{0}} Bool true true
abbrev compose {{ℓ}} : {{A B C : Type ℓ}} → (B → C) → (A → B) → A → C
abbrev comRefl : (A : Type 0) (a : A) → A
abbrev comS : (k : 𝕀) (b : Bool) → Bool
abbrev comSyn : Bool
abbrev con : Type 0
abbrev const : {{A B : Type 0}} → A → B → A
abbrev const {{ℓ}} : {{A : Type ℓ}} {{B : Type ℓ}} → A → B → A
abbrev constructorOfWrongType : ℕ
abbrev constU : PathU
abbrev Contr : (C : Type 0) → Type 0
abbrev Contr : (C : Type 0) → Type 0
abbrev Contr : (C : Type 0) → Type 0
abbrev control : T big
abbrev control : ℕ → ℕ
abbrev Corner : (A : Type 0) (a b : A) (p : Path {{0}} A a b) → (i j : 𝕀) → A [ i = 0 ∧ j = 1 ↦ b ]
abbrev cured-at-the-binder : ℕ
abbrev cured-by-a-let : ℕ
abbrev cut-side : (n : ℕ) → Eq ℕ (konst ({long}) (suc zero)) zero
abbrev cylFace : (A : Type 0) (a : A) (j : 𝕀) → Path {{0}} (Cyl A) (csq a 1 j) (seg a j)
abbrev dc : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
abbrev dead : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ] → A
abbrev dead : (i : 𝕀) → [ i = 0 ] → Q i
abbrev decidedLate : (A : Type 0) (e : Eqv A ⊤) (a a' : A) → 𝕀 → ⊤ × Path A a' a'
abbrev decidedLateFine : (A : Type 0) (e : Eqv A ⊤) (a a' : A) → 𝕀 → ⊤ × Path A a a
abbrev deep : Eq3 Nat m mb
abbrev dep : (b : Bool) × Pair {{0}} Bool ℕ
abbrev Dep : (B : 𝕀 → Type 0) (b0 : B 0) (b1 : B 1) → Type 0
abbrev dep : (p : 𝕀 → Bool) (i : 𝕀) → [ i = 0 ] → Path {{0}} Bool (p i) (p 0)
abbrev dep2 : (B : 𝕀 → Type 0) (b0 : B 0) (b1 : B 1) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → B i
abbrev dep2l : (B : 𝕀 → Type 0) (b0 : B 0) (b1 : B 1) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → B i
abbrev dh : (i : 𝕀) → [ i = 0 ] → Bool
abbrev Diag : (A : Type 0) (a : A) → Type 0
abbrev diag : List ℕ → List (ℕ × ℕ)
abbrev diag : List ℕ → List (ℕ × ℕ)
abbrev diagIn : (A : Type 0) (a : A) → Diag A a
abbrev diagIn2 : (A : Type 0) (a : A) → Diag A a
abbrev diagIn3 : (A : Type 0) (a : A) → Diag A a
abbrev diagonal : Path {{0}} T² pt pt
abbrev dl : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → [ ]
abbrev E1 : Type 0
abbrev Each : Type 0
abbrev ec : S¹ → ℕ → ℕ
abbrev ecl : S¹ → List ℕ
abbrev El : PathU → Type 0 → Type 0
abbrev elim-there : ℕ
abbrev Endo : Type 1
abbrev Eq : (A : Type 0) → A → A → Type 0
abbrev Eq3 : (A : Type 3) → A → A → Type 4
abbrev eqP : (A : Type 0) (R : A → A → Type 0) (a b : A) → R a b → Path {{0}} (Quot A R) (cls a) (cls b)
abbrev eqP : (A : Type 0) (R : A → A → Type 0) (a b : A) → R a b → Path {{0}} (Quot A R) (cls a) (cls b)
abbrev Eqv : (A B : Type 0) → Type 0
abbrev Eqv : (A B : Type 0) → Type 0
abbrev Eqv : (A B : Type 0) → Type 0
abbrev eta : (A : Type 0) (a : A) (e : Diag A a) → Path {{0}} (Diag A a) (λ i j. e i j) e
abbrev expectedFunctionType : ℕ
abbrev explicitSub : (A : Type 0) (u : A) (k : 𝕀) → (i : 𝕀) → (A [ k = 0 ↦ u ])
abbrev extB : (f : 𝕀 → Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (j : 𝕀) → Bool [ j = 0 ↦ f i | j = 1 ↦ f i ]
abbrev extOk : (f : 𝕀 → Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → (j : 𝕀) → Bool [ j = 0 ↦ f i | j = 1 ↦ f i ]
abbrev f : Tag → Tag
abbrev f : {{n : Type 0}} → n → (n : ℕ) → ℕ
abbrev f : ℕ → Bool → ℕ
abbrev f5 : {{M N K : Type 0}} → Two2 M N → ((K → ℕ) → Two2 M N) → N → M → K → ℕ
abbrev face : (i : 𝕀) → [ i = 0 ] → {n : ℕ} → Vec ℕ n → ℕ
abbrev face : (i : 𝕀) → ℕ [ i = 0 ↦ {TWELVE} | i = 1 ↦ {TWELVE} ]
abbrev face : (j : 𝕀) → Path {{0}} T² (surf 1 j) (q j)
abbrev face : (n : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ plus n zero | i = 1 ↦ n ]
abbrev faceCl : (i : 𝕀) → [ i = 0 ] → {n : ℕ} → Vec ℕ n → Vec ℕ n
abbrev faceHyp : (u : (i : 𝕀) → [ i = 0 ] → Bool) (b : Bool) → Type 0
abbrev facePF : (i : 𝕀) → [ i = 0 ] → {n : ℕ} → Vec ℕ n → Vec ℕ n
abbrev Fam : {binders}(k : ℕ) → Type 0
abbrev Fam : ℕ → Type 0
abbrev fi : (i : 𝕀) → [ i = 0 ] → {A : Type 0} → A → A
abbrev fi : (i : 𝕀) → [ i = 0 ] → {{A : Type 0}} → A → A
abbrev fi2 : (i : 𝕀) → [ i = 0 ] → {A : Type 0} → A → A
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
abbrev fine : Path ℕ zero (suc zero) → (k l : 𝕀) → ℕ
abbrev fine : ℕ
abbrev first : Bool
abbrev first : {{A B : Type 0}} → (A → B) → ℕ → ℕ
abbrev firstOf : {{A B : Type 0}} → A × B → A
abbrev five : Nat
abbrev five : ℕ
abbrev fiveShown : ℕ
abbrev flag : Bool
abbrev flat : ℕ × ℕ × ℕ
abbrev Fn : Type 0
abbrev fold' : {{A B : Type 0}} (f : A → B → B) (z : B) (p : A × A) → B
abbrev forced : (F : P → Type 0) (g : ℕ → P) (y : ℕ) → F (g y) → ℕ
abbrev four : ℕ
abbrev four : ℕ
abbrev Free : (A : Type 0) → Type 0
abbrev free : (F : W → Type 0) (g : ℕ → W) (y : ℕ) → F (g y) → ℕ
abbrev fromApp : (ℕ → R) → ℕ
abbrev fromFree : (A : Type 0) → Free A → (i : 𝕀) → A
abbrev full : ℕ → ℕ → Tree
abbrev funext {{ℓ}} : (A B : Type ℓ) (f g : A → B) → ((x : A) → Path {{ℓ}} B (f x) (g x)) → Path {{ℓ}} (A → B) f g
abbrev further_on : (i : 𝕀) → [ i = 0 ] → Bool → {{m : ℕ}} → Fin m → ℕ
abbrev g : (i : 𝕀) → [ i = 0 ] → {A : Type 0} → A → A
abbrev g : (i : 𝕀) → [ i = 0 ] → {{A : Type 0}} → A → A
abbrev G : (φ : 𝔽) → ([ φ ] → Bool) → [ φ ] → Bool
abbrev g : {{A : Type 0}} → A → Endo
abbrev g : ℕ
abbrev g3 : (j : 𝕀) → [ j = 0 ∨ j = 1 ] → [ ∀ i. (j = 1 ∨ i = 0) ] → Bool
abbrev general : (n : ℕ) → T n → T n
abbrev get : «open» → «in»
abbrev given : (A : Type 0) → (Bool → List (List A)) → ℕ
abbrev glW : (A B : Type 0) (f : A → B) (c : (b : B) → Contr (Fib A B f b)) (i : 𝕀) (a : A) → W A B f c i
abbrev grove : Forest ℕ
abbrev h : (i : 𝕀) → [ i = 0 ] → Bool → Bool
abbrev h : Nat
abbrev h : S¹ → C → S¹ → ℕ
abbrev half : (i : 𝕀) → (j : 𝕀) → Sq [ j = 0 ↦ spt ]
abbrev handed-over : ℕ × ℕ → ℕ
abbrev have : (n : ℕ) → {F} (plus n two)
abbrev hb : Nat
abbrev hcomFn : (A : Type 0) (a : A) → A → A
abbrev hcomSub : (A : Type 0) (a : A) (i : 𝕀) → (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ a ]
abbrev hcomSubLate : (A : Type 0) (a : A) (i : 𝕀) (g : (x : A) → A [ i = 0 ↦ a ]) → (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ a ]
abbrev hcomSubOpen : (A : Type 0) (a : A) (i : 𝕀) → (j : 𝕀) → A [ j = 0 ↦ a | j = 1 ↦ a ]
abbrev hcomSubUnforced : (A : Type 0) (a : A) (i : 𝕀) → A
abbrev head : R → ℕ
abbrev hole : (i : 𝕀) → [ i = 0 ] → Bool
abbrev hole : (n : ℕ) → Eq ℕ (plus n ?) (suc n)
abbrev holeDisj : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
abbrev Id : Type 0 → Type 0
abbrev id : {A : Type 0} → A → A
abbrev id {{ℓ}} : (A : Type ℓ) → A → A
abbrev id {{ℓ}} : (A : Type ℓ) → A → A
abbrev idf : (C : Type 0) → C → C
abbrev idf : {{X : Type 0}} → X → X
abbrev idf : {{X : Type 0}} → X → X
abbrev idf {{ℓ}} : {{A : Type ℓ}} → A → A
abbrev idl {{ℓ}} : {{A : Type ℓ}} → Listℓ A → Listℓ A
abbrev idn : {{A : Type 0}} → A → A
abbrev idn : {{A : Type 0}} → A → A
abbrev idn : {{A : Type 0}} → A → A
abbrev idN : ℕ → ℕ
abbrev idn : ℕ → ℕ
abbrev idv : {n : ℕ} → Vec ℕ n → Vec ℕ n
abbrev illTyped : ℕ
abbrev implEta : (n : ℕ) → Path {{0}} (IZ (suc n)) (ipt (suc n)) (ipt (suc n))
abbrev implicitField : ℕ
abbrev implicitOnly : ℕ
abbrev implicitRequired : ℕ
abbrev in-a-face : ℕ
abbrev inArg : (ℕ × ℕ → ℕ) → ℕ
abbrev index : {F} zero ({TWELVE})
abbrev inner : ℕ
abbrev insideSolution : wrapOf nil
abbrev interval : Type 0
abbrev inTextOrder : ℕ
abbrev inTextOrder : ℕ
abbrev into : (n : ℕ) → (i : 𝕀) → (ℕ [ i = 0 ↦ plus n zero ]) → ℕ
abbrev inWhere : (A : Type 0) (e : Eqv A ⊤) (a a' : A) → 𝕀 → ⊤
abbrev isSuc : (g : ℕ → ℕ) → Id {{0}} (ℕ → ℕ) g suc → ℕ
abbrev its-own-type : ℕ
abbrev join : (i : 𝕀) (a : [ i = 0 ] → Bool) (b : [ i = 1 ] → Bool) → [ i = 0 ∨ i = 1 ] → Bool
abbrev join2 : (i : 𝕀) (a b : Bool) → [ i = 0 ∨ i = 1 ] → Bool
abbrev k : (i : 𝕀) → [ i = 0 ] → Bool → Bool
abbrev k : (φ : 𝔽) → ([ φ ] → ℕ) → ℕ
abbrev K : Tag → (c : Tag) → Id {{1}} Tag c tb → Tag
abbrev k : {X : Type 0} → Id X → ℕ
abbrev k : ℕ
abbrev k {{ℓ}} : {{A : Type ℓ}} → (A → A) → ℕ
abbrev k2 : (i : 𝕀) → Bool → [ i = 0 ] → [ i = 1 ∨ i = 0 ] → Bool → Bool
abbrev k2 : {B : Type 0} → ((i : 𝕀) → [ (i = 1) ∨ (i = 0) ] → C B i) → (B → ℕ) → ℕ
abbrev k2 : {B : Type 0} → ((i : 𝕀) → [ (i = 1) ∨ (i = 0) ] → C B i) → (B → ℕ) → ℕ
abbrev K2 : {{c : Tag}} → Path {{1}} Tag (f c) (f c) → Id {{1}} Tag c tb → Tag
abbrev k3 : (i : 𝕀) → [ i = 0 ] → Bool → Bool → Bool
abbrev k3 : {{B C : Type 0}} → ((C → C) → B) → B → C → ℕ
abbrev k3 : ℕ → ℕ → ℕ → ℕ
abbrev k3 : ℕ → ℕ → ℕ → ℕ
abbrev K4 {ℓ1 ℓ2} : Path {1} (Type 0) (W {ℓ1 ⊔ ℓ2}) (W {ℓ1 ⊔ ℓ2}) → (A : Type ℓ1) → (B : Type ℓ2) → Bool
abbrev KA : {{A : Type 0}} → Tag → (c : Tag) → Id {{1}} Tag c (ta {{A = A}} nil) → Tag
abbrev keepI : {{T : Type 0}} → (𝕀 → T) → T
abbrev konst : {{C : Type 0}} → C → ℕ → C
abbrev konst : ℕ → ℕ → ℕ
abbrev l : Path {{0}} S¹ base base
abbrev l1 : ℕ
abbrev l2 : List {{0}} ℕ
abbrev l2 : ℕ
abbrev lam : ℕ
abbrev lamNotFunction : ℕ
abbrev lamO : (i : 𝕀) (u : [ i = 0 ] → Bool) → [ i = 0 ] → Bool → Bool
abbrev late : (Wit : PathU → Type 0) (w : Wit constU) → ℕ
abbrev late : ℕ
abbrev late : ℕ
abbrev late : ℕ
abbrev late : ℕ
abbrev late-overlap : (Tag → Path {{1}} Tag tb tb) → (i k : 𝕀) → Tag
abbrev late-path-face : Tag
abbrev late-subtype-face : (i : 𝕀) → Tag
abbrev late-tube : 𝕀 → Tag
abbrev lateAlias : ℕ
abbrev lateCompound : ℕ
abbrev lateConst : ℕ
abbrev latel : ℕ
abbrev lateNoneShown : ℕ
abbrev later : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
abbrev later : ℕ
abbrev Leaves : ℕ → Type 0
abbrev Leaves : ℕ → Type 0
abbrev left-out : ℕ
abbrev left-waiting : ℕ
abbrev len : (A : Type 0) {n : ℕ} → Vec A n → ℕ
abbrev len : (n : ℕ) → Vec ℕ n → ℕ
abbrev len : (n : ℕ) → Vec ℕ n → ℕ
abbrev len : {{A : Type 0}} → List A → ℕ
abbrev len : {{A : Type 0}} → List A → ℕ
abbrev len0 : (A : Type 0) {n : ℕ} → Vec A n → ℕ
abbrev len5 : (A : Type 0) {n : ℕ} → Vec A n → ℕ
abbrev len5 : {{A B C D E : Type 0}} → List A → List B → List C → List D → List E → ℕ
abbrev len6 : (A : Type 0) {n : ℕ} → Vec A n → Vec A n
abbrev lenL : (P : (i : 𝕀) → Type 0 [ ]) (i : 𝕀) {{X : Type 0}} → (P i → List X) → ℕ
abbrev lenOf : {{A : Type 0}} → List A → ℕ
abbrev lenℓ {{ℓ}} : {{A : Type ℓ}} → List A → ℕ
abbrev letLam : (i : 𝕀) (u : [ i = 0 ] → Bool) → [ i = 0 ] → Bool
abbrev letPre : (A : Type 0) (i : 𝕀) (a : A) → A
abbrev level : ℕ
abbrev levelOnly : ℕ
abbrev levels : ℕ
abbrev lid : Path {{0}} K kpt kpt
abbrev like-a-global : (k : ℕ) → Fam k → ℕ
abbrev line : (i : 𝕀) → ℕ
abbrev lineNotCube : (A : Type 0) (f : (i : 𝕀) → A) → Free A
abbrev lineNotCubeWhose : (A : Type 0) (f : (i : 𝕀) → A) → Bool
abbrev lineOf : {{A : Type 0}} → ((i : 𝕀) → Pair A ℕ) → ℕ
abbrev lineOfFive : {{A B C D E : Type 0}} → ((i : 𝕀) → Five A B C D E) → ℕ
abbrev live : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → A
abbrev ll : (i : 𝕀) → S¹
abbrev lnCube : (i : 𝕀) → L [ ]
abbrev lone : {{A : Type 0}} → A → ℕ → ℕ
abbrev loopP : Path {{0}} S¹ base base
abbrev lv : Bool
abbrev m : Maybe {{0}} (List {{0}} Bool)
abbrev m : Nat
abbrev m1 : S¹ → S¹ → ℕ
abbrev m2 : S¹ → S¹ → ℕ
abbrev make : «in» → «open»
abbrev many : S¹ → ℕ
abbrev mapL : {A B : Type 0} → (A → B) → List A → List B
abbrev mb : Nat
abbrev Mixed : (A : Type 0) → Type 0
abbrev mixedBinders : ℕ
abbrev mixedIn : (A : Type 0) → Mixed A
abbrev mk {{ℓ}} : {{A : Type ℓ}} → ℕ → Listℓ A
abbrev mk {{ℓ}} : {{A : Type ℓ}} → ℕ → Listℓ A
abbrev mkU {{ℓ}} : ℕ → Listℓ {{ℓ + 1}} (Type ℓ)
abbrev mode : (n : ℕ) → {F} (plus two n)
abbrev motive : ℕ → ℕ
abbrev motive-at : ℕ → ℕ
abbrev moved : Bool
abbrev mul : Nat → Nat → Nat
abbrev mutual
abbrev mutual
abbrev MyVec : ℕ → Type 0
abbrev n : S¹ → C → ℕ
abbrev named : (i : 𝕀) (o : [ i = 0 ]) → Bool
abbrev named : T² → ℕ → ℕ
abbrev Nat : Type 3
abbrev natInd : {p : ℕ → Type 0} → p zero → ((k : ℕ) → p k → p (suc k)) → (n : ℕ) → p n
abbrev natInd : {{p : ℕ → Type 0}} → p zero → ((k : ℕ) → p k → p (suc k)) → (n : ℕ) → p n
abbrev need1 : (T : Type 1) → T → ℕ
abbrev needs0 : Type 0 → ℕ
abbrev nest : (A : Type 0) {n : ℕ} → Vec A n → ℕ
abbrev nest : (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Bool
abbrev nest : (n m : ℕ) → Vec (Vec ℕ m) n → ℕ
abbrev nest : (n m : ℕ) → Vec (Vec ℕ m) n → ℕ
abbrev nest : ℕ
abbrev nested : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
abbrev nested : ℕ × (ℕ × ℕ)
abbrev nestedCube : (i : 𝕀) → ((j k : 𝕀) → C³ [ ]) [ ]
abbrev never : ℕ
abbrev next : ℕ → ℕ
abbrev next : ℕ → ℕ
abbrev no-scrutinee : ℕ
abbrev noMetavariable : ℕ
abbrev none : (x : ℕ) → Type 0
abbrev not : Bool → Bool
abbrev not-a-type : zero
abbrev not-data : (ℕ → ℕ) → ℕ
abbrev not-first : ℕ × ℕ → ℕ
abbrev not-written : (ℕ × ℕ) × (ℕ × ℕ) → ℕ
abbrev notACofibration : ℕ
abbrev notAFunction : ℕ
abbrev notAnInterval : ℕ
abbrev notAProduct : ℕ
abbrev notARecord : ℕ
abbrev notAType : anyList
abbrev notData : ℕ
abbrev occ : ℕ
abbrev of {{ℓ}} : {{A : Type ℓ}} → A → Listℓ A
abbrev of_one : {{x : D}} → ((y : ℕ) → Path D x x) → ℕ
abbrev offDiag : (A : Type 0) (a : A) (p : Path {{0}} A a a) → Diag A a
abbrev older : ℕ
abbrev on_a_value : (φ : 𝔽) (b : Bool) → [ φ ] → {{m : ℕ}} → Fin m → ℕ
abbrev onBox : {{A B : Type 0}} → (Box A → B) → Box A → B
abbrev onDiag : (A : Type 0) (a : A) (e : Diag A a) (k : 𝕀) → Path {{0}} A (e k k) a
abbrev one : One {{0}} → ℕ
abbrev one : Vec ℕ (suc zero)
abbrev one : Vec ℕ (suc zero)
abbrev one : ℕ
abbrev one : ℕ
abbrev one : ℕ
abbrev onEdgeLater : (A : Type 0) (a : A) (e : Diag A a) (k l : 𝕀) → [ k = 0 ] → Path {{0}} A (e k l) a
abbrev oneDimension : ℕ → ℕ
abbrev ones : Vec (Vec ℕ (suc zero)) (suc zero)
abbrev ones : Vec (Vec ℕ (suc zero)) (suc zero)
abbrev onList : {{A : Type 0}} → (List A → ℕ) → ℕ
abbrev onListFn : {{A : Type 0}} → (List A → ℕ) → ℕ
abbrev only : (n : ℕ) → {F} (suc (suc n)) n → ℕ
abbrev onPair : {{A : Type 0}} → (Pair A ℕ → ℕ) → A → ℕ
abbrev onPair : {{A : Type 0}} → (ℕ × A → ℕ) → ℕ
abbrev onPairFn : {{B : Type 0}} → (Pair B B → ℕ) → ℕ
abbrev openField : {{A : Type 0}} → (Bool → List (List A)) → ℕ
abbrev openPlace : ℕ
abbrev openPlace : ℕ
abbrev openPlaceField : ℕ
abbrev opens : (i : 𝕀) → [ i = 0 ] → {{m : ℕ}} → Fin m → ℕ
abbrev operator : ℕ × ℕ → ℕ
abbrev other : Each
abbrev other : {{Res Oth : Type 0}} → (Oth → (Res → Type 0) → Type 0) → ℕ
abbrev other : ℕ
abbrev out {{π}} : {{T C : Type 0}} (n m : ℕ) → (One {{π}} → T → C → At m) → T → C → Out {{π}} n
abbrev outside : (n : ℕ) → Vec ℕ n → ℕ
abbrev overALine : (P : 𝕀 → Type 0) (a : P 0) → ((j : 𝕀) → P j [ j = 0 ↦ a ]) → 𝕀 → P 1
abbrev overlap : (p : Path Bool true false) (w1 w2 : (j : 𝕀) → T (p j) [ j = 0 ↦ zero ]) → (k l : 𝕀) → ⊤
abbrev overlap : (Tag → Path {{1}} Tag tb tb) → (i k : 𝕀) → Tag
abbrev overlapFine : (p : Path Bool true false) (w1 w2 : (j : 𝕀) → T (p j) [ j = 0 ↦ zero ]) → (k l : 𝕀) → ⊤
abbrev p : Pair {{0}} ℕ Bool
abbrev p : ℕ
abbrev pair {{ℓ}} : {{A : Type ℓ}} → A → A → A
abbrev pairP : {{n : ℕ}} → R (suc n) → P n → ℕ
abbrev pairUp : {{A : Type 0}} → A → A → A
abbrev pappB : (f : 𝕀 → Bool) (p : (j : 𝕀) → Path {{0}} Bool (f j) (f j)) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Path {{0}} Bool (f i) (f i)
abbrev partial : (A : Type 0) (a : A) (e : Diag A a) (k : 𝕀) → (j : 𝕀) → A
abbrev partial : (i : 𝕀) → Type 0
abbrev partly : ℕ
abbrev pat : ℕ → ℕ
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ
abbrev Path {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ
abbrev Path {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev pathField : ℕ
abbrev pathFn : {{A B : Type 0}} → (ℕ → (i : 𝕀) → Susp A B) → ℕ
abbrev PathP : (A : 𝕀 → Type 0) → A 0 → A 1 → Type 0
abbrev pathTwo : {{B A : Type 0}} → (List B → (i : 𝕀) → Susp (Pair A A) ℕ) → ℕ
abbrev PathU : Type 2
abbrev patternNotProduct : ℕ
abbrev pe : (i : 𝕀) → [ i = 0 ] → Bool
abbrev pf : {{A : Type 0}} (i : 𝕀) → [ i = 0 ] → (g : A → ℕ) → ℕ → ℕ
abbrev pick : (A B : Type 0) → A → A → B → A
abbrev pick : {{A : Type 0}} → A → A → ℕ → ℕ
abbrev placeholderCap : 𝕀 → ℕ
abbrev plain : {A : Type 0} → (n : ℕ) → Vec A n → ℕ
abbrev plus : ℕ → ℕ → ℕ
abbrev plus2 : ℕ → ℕ
abbrev pointField : ℕ
abbrev pointFn : {{A : Type 0}} → (ℕ → W A) → ℕ
abbrev pointOnFlexLine : ℕ
abbrev pointOnLine : ℕ
abbrev probe : ℕ
abbrev probed : T big → T big
abbrev probed : ℕ
abbrev projP : (i : 𝕀) (u : [ i = 0 ] → Bool × Bool) → [ i = 0 ] → Bool
abbrev proofs : (i : 𝕀) → Type 0
abbrev pruned : ℕ
abbrev pub add : ℕ → ℕ → ℕ
abbrev pub around : {{k : ℕ}} (p : ℕ → Type 0) → R (ℕ × ℕ) (C ({depth}) k p) → E k → ℕ
abbrev pub B : ℕ → ℕ → (ℕ → Type 0) → Type 0
abbrev pub both : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
abbrev pub byEnclosing : (i j : 𝕀) → [ i = 0 ] → ([ j = 0 ] → Bool)
abbrev pub C : ℕ → ℕ → (ℕ → Type 0) → Type 0
abbrev pub control : (p : ℕ → Type 0) → R (ℕ × ℕ) (C ({depth}) zero p)
abbrev pub control : (p : ℕ → Type 0) → ℕ
abbrev pub dbl : ℕ → ℕ
abbrev pub deadHyp : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → R (λ k. [ i = 1 ↦ true ]) zero
abbrev pub g : (f : (i : 𝕀) → [ i = 0 ] → Bool) → Q f zero → ℕ
abbrev pub half : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool
abbrev pub inAnn : (i : 𝕀) → ℕ
abbrev pub inAnnOpen : (i : 𝕀) → ℕ
abbrev pub inArg : (i : 𝕀) → ℕ
abbrev pub many : (i j : 𝕀) → [ i = 0 ∨ i = 1 ∨ j = 0 ] → Bool
abbrev pub mk : (f : (i : 𝕀) → [ i = 0 ] → Bool) → Q f zero
abbrev pub never : (i : 𝕀) → [ i = 0 ∧ i = 1 ] → [ ]
abbrev pub none : (i : 𝕀) → [ i = 0 ] → Bool
abbrev pub okAnn : (i : 𝕀) → ℕ
abbrev pub P : ℕ → Type 0
abbrev pub pair : ℕ → ℕ × ℕ
abbrev pub Q : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → Type 0
abbrev pub R : ((i : 𝕀) → [ i = 0 ] → Bool) → ℕ → Type 0
abbrev pub short : (i j : 𝕀) → [ j = 0 ] → Bool
abbrev pub test : (p : ℕ → Type 0) → R (ℕ × ℕ) (C ({depth}) zero p)
abbrev pub test : (p : ℕ → Type 0) → ℕ
abbrev pub two' : {{A B : Type 0}} → A → (n : ℕ) → P n → (ℕ → B) → A × B
abbrev pub under : (i j : 𝕀) → [ j = 0 ] → ([ j = 0 ] → Bool)
abbrev pub underEmpty : (i j : 𝕀) → [ j = 0 ] → ([ j = 0 ] → Bool)
abbrev pub underOk : (i j : 𝕀) → [ j = 0 ] → ([ j = 0 ] → Bool)
abbrev pub wider : (i j : 𝕀) → [ i = 0 ∧ j = 0 ] → Bool
abbrev pub «use» : {{n : ℕ}} → (R (λ i. [ i = 0 ↦ true ]) n → ℕ) → Vec ℕ n → ℕ
abbrev pub «use» : {{X : Type 0}} (p : ℕ → Type 0) → (ℕ → X) → R X (B ({depth}) zero p)
abbrev pub «use» : ℕ × (ℕ × ℕ)
abbrev Q : (i : 𝕀) → [ i = 0 ] → T (pe i)
abbrev Q : (i : 𝕀) → [ i = 0 ] → Type 0
abbrev q : ℕ
abbrev r1 : (A : Type 0) (a : A) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → A [ i = 0 ↦ a ]
abbrev r8 : (A : Type 0) (a b : A) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → A [ i = 0 ↦ a | j = 0 ↦ b ] → A
abbrev re-bound : Bool → (n : ℕ) → Vec ℕ n → ℕ
abbrev recordNotRecord : ℕ
abbrev refl {ℓ} : (A : Type ℓ) (a : A) → Path {ℓ} A a a
abbrev renamed : (m : ℕ) → Wrap → Vec ℕ m → ℕ
abbrev renamed : (n : ℕ) → Vec ℕ n → ℕ
abbrev rfl : Path ℕ zero zero
abbrev S : (A B : Type 0) → Type 0
abbrev s : S ℕ Bool
abbrev s1 : (P : (i : 𝕀) → Type 0 [ ]) (i : 𝕀) → ℕ
abbrev s2 : (P : (i : 𝕀) → Type 0 [ ]) (i : 𝕀) → ℕ
abbrev same : (g : Unit → ℕ) (n : ℕ) → (u : Unit) → Big twelve (g u) → Big twelve (g u)
abbrev same : T big → T big
abbrev same : {binders}(g : Unit → ℕ) (n : ℕ) → (u : Unit) → Big {{A = Fam {names}n}} twelve (g u) → Big {{A = Fam {names}n}} twelve (g u)
abbrev same : {{n : ℕ}} → Vec ℕ n → Vec ℕ n → ℕ
abbrev same : ℕ → ℕ → Prog → Prog
abbrev Same : ℕ → ℕ → Type 0
abbrev same-name : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
abbrev same-parts : (n : ℕ) → Same n n → Same n (suc n)
abbrev scoped : (P : 𝕀 → Type 0) → ((i : 𝕀) → P i) → P 0
abbrev second : {{B : Type 0}} → ℕ × B → ℕ
abbrev sectionPlace : ℕ
abbrev settled : {A : Type 0} (x : A) → T big → T big
abbrev shadowed : ℕ
abbrev sharedCap : 𝕀 → ℕ × (ℕ × ((i : 𝕀) → ℕ [ ]))
abbrev short : S¹
abbrev shortEq : (A : Type 0) (a b : A) → Bool
abbrev shows-five : Pair Bool ℕ → ℕ
abbrev shows-hole : Pair Bool ℕ → ℕ
abbrev shows-none : ℕ
abbrev shows-two : Pair Bool ℕ → ℕ
abbrev sigHole : List ?
abbrev single {{ℓ}} : {{A : Type ℓ}} → A → List A
abbrev sink : {{a b c d : ℕ}} (f : ℕ → Pr a b c d) → Sg d → Sg c → Sg b → Sg a → ℕ
abbrev six : ℕ
abbrev six : ℕ
abbrev size1 : Tree {{0}} Bool → ℕ
abbrev skipF : (i : 𝕀) {a : ℕ} → [ i = 0 ] → {b : ℕ} → Vec ℕ a → Vec ℕ b → ℕ
abbrev slow-side : Eq ℕ (suc (ack four four)) zero
abbrev snd : {a : ℕ} {b : ℕ} → Vec ℕ a → Vec ℕ b → ℕ
abbrev solved : T big → T big
abbrev solved : ℕ
abbrev solved : ℕ
abbrev solvedByThen : ℕ
abbrev solvedFirst : {{A : Type 0}} → A → (Bool → List (List A)) → ℕ
abbrev splitCod : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → TS i
abbrev splitCod1 : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → TS i
abbrev splitFace : (q : 𝕀 → Path ℕ zero (suc zero)) → (k l : 𝕀) → ℕ
abbrev sq : (i j : 𝕀) → ℕ [ i = 0 ↦ zero ]
abbrev sqHole : (i j : 𝕀) → List ? [ i = 0 ↦ nil ]
abbrev squareOf : {{A B : Type 0}} → ((i j : 𝕀) → Susp A B) → ℕ
abbrev stale : (i : 𝕀) (x : Bool) → [ i = 0 ] → Bool → Bool
abbrev startAtR : (A : Type 0) (e : Eqv A ⊤) (a a' : A) (r : 𝕀) → 𝕀 → ⊤
abbrev step : {{A : ℕ → Type 0}} → ((n : ℕ) → A (suc n) → (A n → Type 0) → Type 0) → ℕ
abbrev still : {{a : Prog}} → Path Prog a a
abbrev stuck : (n : ℕ) → Eq ℕ (plus n zero) n
abbrev subHyp : (a : Bool) (i : 𝕀) (s : Bool [ i = 0 ↦ a ]) → Bool
abbrev subS : (i : 𝕀) → Bool [ i = 0 ↦ [ ] ] → Bool
abbrev subtype : (n : ℕ) → (i : 𝕀) → ℕ
abbrev subtype : Type 0
abbrev suppliesTooFew : ℕ
abbrev surfE : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]
abbrev swallow : (i : 𝕀) → [ i = 0 ] → Bool
abbrev swapped : Bool × ℕ
abbrev sym : {{A : Type 0}} {{a b : A}} → Path {{0}} A a b → Path {{0}} A b a
abbrev sym {{ℓ}} : (A : Type ℓ) (a b : A) → Path {{ℓ}} A a b → Path {{ℓ}} A b a
abbrev sym-refl : Path {{0}} (Path {{0}} Bool true true) (sym {{0}} Bool true true (refl {{0}} Bool true)) (refl {{0}} Bool true)
abbrev symLoop : Path {{0}} S¹ base base
abbrev synFin : ℕ
abbrev synLoop : S¹
abbrev synthHole : ℕ
abbrev sysPsi : (B : 𝕀 → Type 0) (b : B 0) (φ : 𝔽) (i : 𝕀) → [ i = 0 ] → B i
abbrev T : Bool → Type 0
abbrev T : Bool → Type 0
abbrev t : Tree {{0}} Bool
abbrev t : Two ℕ Bool
abbrev T : Type 1
abbrev T : ℕ → Type 0
abbrev T : ℕ → Type 0
abbrev t : ℕ → ℕ
abbrev tailElim : {n : ℕ} → Vec ℕ n → ℕ
abbrev takes : (n : ℕ) → {F} (suc (suc n)) (suc n) → ℕ
abbrev ten : Nat
abbrev tenb : Nat
abbrev termOnly : lenOf anyList
abbrev termThenLevel : ℕ
abbrev termThenLevel : ℕ
abbrev the-same-one-at-another-argument : ℕ
abbrev third : {{A B : Type 0}} (n : ℕ) (f : A → B) (x : A) → ℕ
abbrev third : ℕ
abbrev three : Odd (suc (suc (suc zero)))
abbrev three : ℕ
abbrev through-another : (p q : ℕ × ℕ) → Two (ℕ × ℕ) p q → ℕ
abbrev times : ℕ → ℕ → ℕ
abbrev times : ℕ → ℕ → ℕ
abbrev tk : Nat
abbrev tkb : Nat
abbrev toFree : (A : Type 0) → ((i : 𝕀) → A) → Free A
abbrev too-many : ℕ
abbrev tooFew : (A : Type 0) (f : (i j : 𝕀) → A) → (i j : 𝕀) → A [ ]
abbrev tooFewFields : ℕ
abbrev tooManyBinders : ℕ
abbrev tooManyComponents : ℕ
abbrev torus : T² → ℕ → ℕ
abbrev trans {{ℓ}} : (A : Type ℓ) (a b c : A) → Path {{ℓ}} A a b → Path {{ℓ}} A b c → Path {{ℓ}} A a c
abbrev transport {{ℓ}} : (A B : Type ℓ) → Path {{ℓ + 1}} (Type ℓ) A B → A → B
abbrev transport-refl : (b : Bool) → Path {{0}} Bool (transport {{0}} Bool Bool (refl {{1}} (Type 0) Bool) b) b
abbrev tree : (n : ℕ) → Leaves n → Tree
abbrev triDiag : (k : 𝕀) → Path {{0}} Δ² (tri k k) (e02 k)
abbrev TS : (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Type 0
abbrev tube : 𝕀 → Tag
abbrev tup : ℕ
abbrev tuple-arity : (ℕ × Bool) → ℕ
abbrev tuple-at-data : ℕ → ℕ
abbrev tuple-at-function : (ℕ → ℕ) → ℕ
abbrev tuple-pattern-λ : ℕ
abbrev tupleForRecord : ℕ
abbrev tupleLamNotFunction : ℕ
abbrev tupleNotProduct : ℕ
abbrev twelve : ℕ
abbrev twelve : ℕ
abbrev twice : {A : Type 0} → A → A → A
abbrev two : (B : 𝕀 → Type 0) (b0 : B 0) (i j : 𝕀) → [ i = 0 ∨ i = 1 ] → [ j = 0 ] → B j
abbrev two : Nat
abbrev two : Vec ℕ (suc (suc zero))
abbrev two : Vec ℕ (suc (suc zero))
abbrev two : {{Res : Type 0}} → (Res → (Res → Type 0) → Type 0) → ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev two-candidates : ℕ → ℕ
abbrev two5 : ℕ
abbrev two_faces : (i j : 𝕀) → [ i = 0 ] → {{n : ℕ}} → [ j = 0 ∨ j = 1 ] → {{m : ℕ}} → Fin m → Fin n → ℕ
abbrev twoClosed : ℕ
abbrev twoOfThem : ℕ
abbrev twoP : (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Bool → Bool
abbrev twoT : ℕ
abbrev twoTypes : ℕ
abbrev twoUnder : ℕ → ℕ
abbrev typedBinders : (A : Type 0) (a : A) → Diag A a
abbrev typeMismatch : Bool
abbrev U : Type 0
abbrev u : ℕ
abbrev u : ℕ → ℕ
abbrev U {{ℓ}} : Type (ℓ + 1)
abbrev uaβ : (A B : Type 0) (e : Eqv A B) (a : A) → B
abbrev unapplied : Path {{0}} S¹ base base
abbrev under : ℕ → ℕ × ℕ
abbrev under-a-binder : ℕ → T big
abbrev under-elim-as : ℕ
abbrev under-variables : ℕ → ℕ → ℕ
abbrev under-vproj : ℕ
abbrev unnamed : (m : ℕ) → (n : ℕ) → Vec ℕ n → ℕ
abbrev unnamed : Bool → (n : ℕ) → Vec ℕ n → ℕ
abbrev unnamedBinders : ℕ
abbrev unW : (A B : Type 0) (f : A → B) (c : (b : B) → Contr (Fib A B f b)) (i : 𝕀) → W A B f c i → B
abbrev use1 : (i : 𝕀) → [ i = 0 ] → Bool
abbrev use2 : (i : 𝕀) → [ i = 0 ] → Bool
abbrev use3 : (i : 𝕀) → [ i = 0 ] → Bool
abbrev use4 : (i : 𝕀) → [ i = 0 ] → Bool → Bool
abbrev useAll : Bool
abbrev useFree : {{B : Type 0}} → Free B → Bool
abbrev useG : Bool
abbrev useG2 : Bool → Bool
abbrev useP : (F : P → Type 0) (g : ℕ → P) {m : ℕ} → F (g m) → ℕ
abbrev useP : (i j : 𝕀) → [ i = 0 ] → [ j = 1 ] → Bool
abbrev useQ : {{A : Type 0}} {{R : A → A → Type 0}} → Quot A R → Bool
abbrev useW : (F : W → Type 0) (g : ℕ → W) {m : ℕ} → F (g m) → ℕ
abbrev v : S¹ → S¹ → C → ℕ
abbrev v2 : Vec ℕ (suc (suc zero))
abbrev vBoth : (e : Eqv Bool Bool) (j : 𝕀) → Bool
abbrev via-a-definition : (n : ℕ) → MyVec n → ℕ
abbrev viaFn : (𝒞 : Cat ℕ) (x : ℕ) → 𝒞.Hom x x
abbrev viaLet : ℕ
abbrev viaLet : ℕ
abbrev viaProj : ℕ
abbrev VId : (A : Type 0) (e : Eqv A A) (i : 𝕀) → Type 0
abbrev vin-there : ℕ
abbrev vinAgainstList : ℕ
abbrev vinAt : (e : Eqv Bool Bool) (j : 𝕀) → Path {{0}} Bool true true
abbrev vinEx : (A B : Type 0) (e : Eqv A B) (i : 𝕀) (a : A) → V i A B e
abbrev vla : LA {{0}} ℕ
abbrev vlb : LB Bool
abbrev vma : MA ℕ
abbrev vprojAt : (e : Eqv Bool Bool) (k : 𝕀) → Path {{0}} Bool true true
abbrev vprojEx : (A B : Type 0) (e : Eqv A B) (i : 𝕀) → V i A B e → B
abbrev vprojFromList : ℕ
abbrev W : (A B : Type 0) (f : A → B) (c : (b : B) → Contr (Fib A B f b)) → 𝕀 → Type 0
abbrev w : (i : 𝕀) → [ i = 0 ] → [ i = 1 ] → P bad
abbrev w : S¹ → C → ℕ → ℕ
abbrev w : S¹ → C → ℕ → ℕ
abbrev w : ℕ
abbrev w2 : (b : Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool [ i = 1 ↦ b ] → Bool
abbrev w3 : (b : Bool) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → Bool [ i = 0 ↦ b ] → Bool
abbrev wantsBox : {{A : Type 0}} → Box A → ℕ
abbrev wantsBox : {{A : Type 0}} → Box A → ℕ
abbrev wantsBox : {{A : Type 0}} → Box A → ℕ
abbrev wantsList : {{A : Type 0}} → List A → ℕ
abbrev wantsListℓ {{ℓ}} : {{A : Type ℓ}} → List A → ℕ
abbrev wantsMixed : ((x : ℕ) → ℕ → Unit) → ℕ
abbrev wantsNamed : ((x y : ℕ) → Unit) → ℕ
abbrev wantsNats : List ℕ → ℕ
abbrev wantsOpen : ((a b : List ℕ) → List ℕ) → ℕ
abbrev wantsPair : ((n : ℕ) → Pair ℕ Bool) → ℕ
abbrev wantsSquare : {{A : Type 0}} → ((i j : 𝕀) → A [ ]) → ℕ
abbrev wantsThree : ((a : ℕ) → (v : Vec ℕ zero) → (w : ℕ) → Vec ℕ (suc zero)) → ℕ
abbrev wantsTwo : {{B A : Type 0}} → Two A B → ℕ
abbrev wantsType {{ℓ}} : Type ℓ → ℕ
abbrev wantsUnnamed : (ℕ → ℕ → Unit) → ℕ
abbrev whole : (i j : 𝕀) → Sq [ i = 0 ↦ spt | j = 0 ↦ spt ]
abbrev wind : S¹ → ℕ
abbrev with : {{A B : Type 0}} (n : ℕ) → (A → B → At n) → A → B → At n
abbrev wrap : {{X : Type 0}} → X → X
abbrev wrap : ℕ → Tree
abbrev wrapOf : {{A : Type 0}} → A → ℕ
abbrev wrapℓ {{ℓ}} : {{X : Type ℓ}} → X → X
abbrev wrapℓ {{ℓ}} : {{X : Type ℓ}} → X → X
abbrev written : (x y : ℕ) → Eq x y
abbrev written : ℕ
abbrev written : ℕ × ℕ
abbrev wrong : Path {{0}} Bool true false
abbrev wrong-constructor : ℕ → ℕ
abbrev wrongCap : 𝕀 → ℕ
abbrev wrongClause : Path {{0}} Bool true false
abbrev wrongEnd : Path {{0}} (Quot Bool (λ _ _. Bool)) (cls true) (cls true)
abbrev wrongEnd : Path {{0}} Bad4 b0 b1
abbrev wrongOverALine : (P : 𝕀 → Type 0) (a b : P 0) → ((j : 𝕀) → P j [ j = 0 ↦ b ]) → 𝕀 → P 1
abbrev wrongOverlap : Path ℕ zero (suc zero) → (k l : 𝕀) → ℕ
abbrev wrongSplitFace : (p : Path ℕ zero (suc zero)) (q : 𝕀 → Path ℕ zero (suc zero)) → (k l : 𝕀) → ℕ
abbrev x : S¹ → C → ℕ → ℕ
abbrev y1 : ℕ
abbrev y2 : ℕ
abbrev «module» : «in» → «in»
abbrev λ-at-a-name : Fn
abbrev ℕCat : Cat ℕ
abbrev ◌&&◌ : Bool → Bool → Bool
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌<$>◌ : {{A B : Type 0}} → (A → B) → A → B
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
abbrev ◌⊕◌ : {{A : Type 0}} → List A → List A → ℕ
abbrev ◌⊞◌ : (i j k : 𝕀) → Bool [ ]
abbrev ◌⊠◌ : (i : 𝕀) → (Tag [ i = 0 ↦ tb ]) → Tag
ack (suc m) (suc n) = ack m (ack (suc m) n)
ack (suc m) zero = ack m (suc zero)
ack zero n = suc n
add (suc a) b = suc (add a b)
add (suc n) m = suc (add n m)
add zero b = b
add zero m = m
after = five
after n c = c
after n c = c
after n c = c
after-a-proof = pf 0 (λ r. suc r.0) zero
aHole = given ? (◌∷ [])
aliased = let y = mk zero in idl y
allFace i = true
allNil n = nil
allNilℓ n = nil
ambient A u k = (i : 𝕀) → A [ k = 0 ↦ u ]
annot i = app {0} (λ (o : [ i = 0 ]). true)
annotated = onBox (λ (x : ℕ). zero) (box zero)
annotated = λ (x : Pair ℕ ℕ). zero
another-metavariable = other (λ o k. k 0)
anyList = nil
anyList = nil
anyList = nil
anyList = nil
ap A B f x y p = λ i. f (p i)
ap f a = f a
ap' f w = zero
ap'' f b = zero
app : (B P : Type 0) → (B → P) → ℕ → ℕ
app B P p n = n
app f = true
app f a = f a
app f a = f a
app f a = zero
app f a = zero
app v e = zero
app1 f a = f a
app2 f a = zero
app2 f r = f zero r
app2 t f = zero
app2 t f = zero
app2 t f = zero
app2 Wit k w = zero
app3 t f u = zero
app3 x f = zero
app4 f g = zero
app7 f g a = zero
appA a = zero
applied A a e = e 0 1
applied n = n n
apply f a = f a
apply f a = f a
apply2 f a b = f a b
apply5 f a = zero
appU f = zero
appU2 f a = zero
appU3 f a l = zero
arg h r = h r.g
argument : (n : ℕ) → V n → V (suc n)
argument n v = apply2 cons zero v
arity = λ (x , y , z). zero
around p r e = zero
as-cofibration = app1 (λ φ. [ φ ] → ℕ) zero
as-dimension = app (λ i. rfl i) zero
asks (suc n) p k = asks n p.0 (asks n p.1 k)
asks zero x k = ask x λ _. k
asVar (true , n) = n
at n k b = record {{ b = b }}
at n k b = record {{ it = b }}
at {{F = F}} d n = F n
at-a-determined-index n (cons m a v) = zero
at-a-determined-index true nil = zero
at-a-number n = line n
at-a-path-constructor i = k (loop i)
at-a-point-constructor = k (suc zero)
at-a-section = k (zero +◌)
at-big p = general big p
at-no-variable = at-suc _ (λ n x k. k 0)
at-suc A f = zero
at3 k l m = (k ⊞ l) m
atZero p = p 0
atℕ = viaFn ℕCat zero
B (suc n) k p = B n (dbl k) p × B n (suc (dbl k)) p
B zero k p = p k
bad = base
bad = const {{B = Bool}} {{A = ℕ}} zero true
bad = zero zero
bad = λ A {n}. n
bad i = k i true true
bad2 = λ A {m} v. m
badIdx = cons {{n = zero}} zero nil
bare = ?
before i = elim [ true ↦ λ j. false | false ↦ λ j. true ]
below = first zero zero (suc zero ∷ zero ∷ k)
Big (suc n) a = Big n a → Big n a
Big (suc n) a = Big n a → Big n a
big : (P : (i : 𝕀) → (Type 0 → Type 0 → Type 0) [ ]) (i : 𝕀) (use' : {ty} → ℕ) → ℕ
big = times six (times six six)
big = times six (times six six)
big P i use' = let v = {value} in use' v
Big zero a = ℕ
Big zero a = ℕ
bigLate = app2 zero (λ n. {big})
bindsNothing = pair zero
blamesOtherCom = let c : ℕ = _ in λ k. (com 0 1 (i. ℕ) c [ k = 0 ↦ j. suc zero ] , (com 0 1 (i. ℕ) c [ k = 0 ↦ j. zero ] , λ i. c))
blank : (y : Tr ℕ) → Path (Tr ℕ) y y
blank = #1
blocked = app7 (λ xs. xs) (λ n x. zero) zero
both = let c : ℕ = _ in (len c one , len c two)
both = λ (A B : Type 0) v b. zero
both f a = f a
both i = [ i = 0 ↦ true | i = 1 ↦ false ]
both-sides = onPair (λ (x : Pair _ Bool). zero) zero
bound_before i = elim [ fz k ↦ k | fs k j ↦ k ]
built = wantsBox zero
by-λ = λ p. p
byEnclosing i j = [ i = 0 ↦ [ i = 0 ↦ true ] ]
C (suc n) k p = C n (add k k) p × C n (suc (add k k)) p
C B i = [ i = 1 ↦ ℕ × ℕ | i = 0 ↦ B ]
C B i = [ i = 1 ↦ ℕ × ℕ | i = 0 ↦ B ]
C zero k p = p k
c1 = com 0 1 (i. Bool) true [ ]
c2 = com 0 1 (i. refl {{1}} (Type 0) Bool i) false [ ]
c3 k = com 0 1 (i. Bool) true [ k = 0 ↦ j. true | k = 1 ↦ j. true ]
call f n a t c = f a t c
callers : ℕ
callers = of_one dd
cap = λ i. hcom 0 1 true [ i = 0 ↦ j. false | i = 1 ↦ j. true ]
chain p = p.1.g
clause-at-a-name n = n
clauseO i u = u
closed = let c : ℕ = _ in (len c one , len c two)
cnt (loop i) = zero
cnt base = zero
cofArg i u = G (i = 0) u
cofibrations = 𝔽
cofvar A u φ = (i : 𝕀) → A [ φ ↦ u ]
cofVar φ u = G φ u
comDep B p k = com 0 1 (i. B i) (p 0) [ k = 0 ↦ j. p j | k = 1 ↦ j. p j ]
comLine B b p = com 0 1 (i. B i) b [ 0 = 1 ↦ j. [ ] ]
comP u k = com 0 k (i. Path {{0}} Bool true true) (u 0) [ 0 = 0 ↦ j. u j ]
compose g f = λ x. g (f x)
comRefl A a = com 0 1 (i. A) a [ ]
comS k b = com 0 k (i. Bool) b [ 0 = 0 ↦ j. b ]
comSyn = (com 0 1 (i. Bool × Bool) (true , false) [ ]).0
con = zero
const = λ {{A}} a b. a
const a b = a
const NAT: &str = "\
const PATH: &str = "\
const TREE_AND_FOREST: &str = "data ℕ : Type 0 where
constructorOfWrongType = true
constU i = Type 0
Contr C = (c : C) × ((x : C) → Path {{0}} C x c)
Contr C = (c : C) × ((x : C) → Path {{0}} C x c)
Contr C = (c : C) × ((x : C) → Path {{0}} C x c)
control = zero
control n = first (λ r. suc r.0) n
control p = around p («use» p pair) (mkE zero)
control p = «use» p pair
Corner A a b p = λ i j. p j
cured-at-the-binder = two (λ (r : ℕ) k. k 0)
cured-by-a-let = two (λ r k. let r : ℕ = r in k 0)
cut-side n = refl
cylFace A a j = λ _. seg a j
data A : Type 0 where
data A1 : Type 0 where
data B : ℕ → Type 0 where
data B1 : Type 0 where
data Bad (A : Type 0) : Type 0 where
data Bad2 : ℕ → Type 0 where
data Bad3 : Type 0 where
data Bad4 : Type 0 where
data BadArity : Type 0 where
data BadCorner : Type 0 where
data BadLine : Type 0 where
data Bag (A : Type 0) : Type 0 where
data Big : Type 1 where
data Big : Type 1 where
data Big : Type 2 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Box (A : Type 0) : Type 0 where
data Box (A : Type 0) : Type 0 where
data C : Type 0 where
data C : Type 0 where
data C : Type 0 where
data Cyl (A : Type 0) : Type 0 where
data C³ : Type 0 where
data D (F : ℕ → Type 0) : Type 1 where
data D (X : Type 0) : Type 0 where
data D (X : Type 0) : Type 0 where
data D : Bool → Type 0 where
data D : Type 0 where
data D : ℕ → Type 0 where
data Eq (A : Type 0) (x : A) : A → Type 0 where
data Eq (x y : ℕ) : Type 0 where
data Eq {{A : Type 0}} (x : A) : A → Type 0 where
data Eq {{A : Type 0}} (x : A) : A → Type 0 where
data Fin : ℕ → Type 0 where
data Fin : ℕ → Type 0 where
data Five (A B C D E : Type 0) : Type 0 where
data IZ : ℕ → Type 0 where
data K : Type 0 where
data L : Type 0 where
data L : ℕ → Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List (A : Type 0) : Type 0 where
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
data List {{ℓ}} (A : Type ℓ) : Type ℓ where
data Listℓ {{ℓ}} (A : Type ℓ) : Type 0 where
data Listℓ {{ℓ}} (A : Type ℓ) : Type ℓ where
data Lp (A : Type 0) : Type 0 where
data M : ℕ → Type 0 where
data Maybe (A : Type 0) : Type 0 where
data Maybe {{ℓ}} (A : Type ℓ) : Type ℓ where
data N : ℕ → Type 0 where
data notStrictlyPositive : Type 0 where
data P : ℕ → Type 0 where
data P : ℕ → Type 0 where
data Pa : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Pair (A B : Type 0) : Type 0 where
data Ph {{α}} : Type 0 where
data Ph {{α}} : Type 0 where
data PM (A : Type 0) : Type 0 where
data Pr (a b c d : ℕ) : Type 0 where
data Prod {{ℓ m}} (A : Type ℓ) (B : Type m) : Type (ℓ ⊔ m) where
data Prog : Type 0 where
data Q : Pa → Type 0 where
data Quot (A : Type 0) (R : A → A → Type 0) : Type 0 where
data Quot (A : Type 0) (R : A → A → Type 0) : Type 0 where
data R : ℕ → Type 0 where
data Same (x : Type 0) : Type 0 → Type 1 where
data Same (x : Type 0) : Type 0 → Type 1 where
data Same {{A : Type 0}} (x : A) : A → Type 0 where
data Sg : ℕ → Type 0 where
data Sq : Type 0 where
data Su (A : Type 0) : Type 0 where
data Susp (A B : Type 0) : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data T : Type 0 where
data T1 : Type 1 where
data T2 (A : Type 0) : Type 0 where
data Tag (n : ℕ) : Type 0 where
data Tag : Type 1 where
data Tag {{A : Type 0}} (xs : List A) : Type 0 where
data Tag {{ℓ}} : Type ℓ where
data TH (A : Type 0) : Type 0 where
data TR (A : Type 0) : Type 0 where
data Tr (A : Type 0) : Type 0 where
data Tree : Type 0 where
data Tree {{ℓ}} (A : Type ℓ) : Type ℓ where
data Trunc (A : Type 0) : Type 0 where
data Two (A : Type 0) (x y : A) : Type 0 where
data Two (A B : Type 0) : Type 0 where
data Two (A B : Type 0) : Type 0 where
data Two2 (A B : Type 0) : Type 0 where
data T² : Type 0 where
data T² : Type 0 where
data U : ℕ → Type 0 where
data Unit : Type 0 where
data Unit : Type 0 where
data Unit : Type 0 where
data universeTooSmall : Type 0 where
data V : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data W (A : Type 0) : Type 0 where
data W : ℕ → Type 0 where
data W {ℓ} : Type 0 where
data Wrap : Type 0 where
data {F} : ℕ → Type 0 where
data {F} : ℕ → ℕ → Type 0 where
data «in» : Type 0 where
data Δ² : Type 0 where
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
dbl (suc n) = suc (suc (dbl n))
dbl zero = zero
dc i = ?h
dead A a i = {! [ i = 0 ↦ a | i = 1 ↦ a ] !}
dead i = [ i = 0 ↦ true | i = 1 ↦ zero ]
deadHyp i = vnil
decidedLate A e a a' k = let x : A = _ in (com 0 1 (i. V i A ⊤ e) a [ k = 0 ↦ j. vin j x (e.0 x) ] , λ i. x)
decidedLateFine A e a a' k = let x : A = _ in (com 0 1 (i. V i A ⊤ e) a [ k = 0 ↦ j. vin j x (e.0 x) ] , λ i. x)
deep P px = px
dep = (false , record {{ fst = first ; snd = q }})
Dep B b0 b1 = (i : 𝕀) → B i [ i = 0 ↦ b0 | i = 1 ↦ b1 ]
dep p i = refl {{0}} Bool (p 0)
dep2 B b0 b1 i = [ i = 0 ↦ b0 | i = 1 ↦ b1 ]
dep2l B b0 b1 i = let x : B 0 = b0 in [ i = 0 ↦ x | i = 1 ↦ b1 ]
dh i = [ i = 0 ↦ true | i = 1 ↦ ?forgotten ]
Diag A a = (i j : 𝕀) → A [ i = j ↦ a | i = 0 ↦ a ]
diag xs = let r = mapL (λ n. (n , n)) xs in []
diag xs = mapL (λ n. (n , n)) xs
diagIn A a = λ i j. a
diagIn2 A a = λ i. λ j. a
diagIn3 A a i j = a
diagonal = λ k. surf k k
dl i = (λ (b : Bool). b) ?h2
E1 = (i : 𝕀) → Bool [ i = 0 ↦ [ ] | i = 1 ↦ true ]
Each = (x y : ℕ) → Eq x y
ec (loop i) (suc n) = {{! suc (idn _) !}}
ec (loop i) zero = zero
ec base (suc n) = zero
ec base zero = ?
ecl (loop i) = {{! cons zero (cons (idn _) nil) !}}
ecl base = cons (suc zero) (cons ? nil)
El U x = coe 0 1 (i. U i) x
elim-there = app (λ x. zero) (elim [ zero ↦ zero | suc n ↦ zero ])
Endo = (A : Type 0) → A → A
Eq A x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
Eq3 A x y = (P : A → Type 3) → P x → P y
eqP A R a b = eq a b
eqP A R a b r = λ i. eq a b r i
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))
eta A a e = λ _. e
expectedFunctionType = id {{0}} ℕ zero zero
explicitSub A u k = λ i. u
extB f i = λ j. f i
extOk f i = λ j. f i
f (ta xs) = tb
f <$> a = f a
f n b = suc ?here
f tb = tb
f x m = m
f5 c o n m k = zero
face = λ i v. zero
face = λ i. {THIRTEEN}
face j = λ _. q j
face n = λ i. n
faceCl i = idv
faceHyp u b = (i : 𝕀) → Bool [ i = 0 ↦ u i | i = 1 ↦ b ]
facePF = λ i. idv
Fam x = Vec ℕ (idn x)
Fam {names}k = ℕ
fi i = λ x. x
fi i x = x
fi2 i = λ {A} x. x
Fib A B f b = (a : A) × Path {{0}} B (f a) b
Fib A B f b = (a : A) × Path {{0}} B (f a) b
Fib A B f b = (a : A) × Path {{0}} B (f a) b
fine = id {{0}} ℕ zero
fine p k l = com 0 1 (i. ℕ) zero [ k = 0 ↦ j. p j | l = 0 ↦ j. p j ]
first = swapped.0
first f n = n
firstOf p = p.0
five = let n : ℕ = suc four in let m = n in m
five N s z = s (s (s (s (s z))))
fiveShown = lineOfFive five
flag = true
flat = (zero , suc zero , zero)
Fn = ℕ → ℕ
fn a_binder_named_like_a_module_keeps_its_name() {
fn a_blank_or_a_hole_where_one_of_several_motives_stands() {
fn a_blank_solved_under_many_binders_does_not_go_through_them() {
fn a_call_is_told_of_a_constructor_only_if_it_is_short() {
fn a_case_of_an_elim_with_several_motives_may_write_its_constructor_behind_its_type() {
fn a_chain_of_level_solutions_past_the_bound_is_refused() {
fn a_check_waits_for_the_later_argument_that_decides_its_type() {
fn a_checked_application_hears_of_its_expected_type_before_its_arguments() {
fn a_clause_of_a_sketch_that_misses_a_face_behind_a_hole_is_refused_once_the_holes_are_filled() {
fn a_com_on_a_collapsing_line_is_held_to_its_written_premises_in_every_form() {
fn a_com_tube_that_disagrees_is_refused_at_the_tube_in_the_written_terms() {
fn a_constructor_against_a_definition_over_a_metavariable_states_its_own_type() {
fn a_constructor_applications_refusal_explains_the_metavariables_it_prints() {
fn a_constructor_of_a_module_block_shares_its_name_with_those_above() {
fn a_constructor_of_a_refused_data_type_is_said_to_be_one() {
fn a_constructor_that_cannot_state_its_type_says_why() {
fn a_constructors_refusal_beneath_the_expected_types_binders_shows_the_whole_type() {
fn a_cubical_refusal_explains_the_metavariables_it_prints() {
fn a_cut_cofibration_keeps_the_printers_marker_whole() {
fn a_declaration_a_million_conversions_deep_is_admitted_on_a_small_stack_and_the_file_goes_on() {
fn a_deep_constructor_nest_against_a_flexible_type_costs_no_hidden_power_of_its_depth() {
fn a_defined_type_is_not_unfolded_to_ask_whether_it_is_a_pretype() {
fn a_face_that_is_too_deep_to_read_is_a_limit() {
fn a_field_that_is_too_deep_to_search_for_names_is_a_limit() {
fn a_field_type_that_waits_on_a_metavariable_through_a_coercion_holds_the_pair_back() {
fn a_goal_is_also_shown_in_normal_form() {
fn a_goal_under_many_binders_is_reported_in_linear_time() {
fn a_goals_type_shows_what_was_solved_after_the_hole_was_met() {
fn a_hole_as_a_path_case_body_carries_its_boundary_to_the_cases_beneath() {
fn a_hole_beside_a_body_that_is_passed_over_is_listed() {
fn a_hole_does_not_compute_its_goal_s_head_form() {
fn a_hole_in_a_later_component_carries_the_earlier_faces() {
fn a_hole_that_a_faces_refusal_shows_is_explained() {
fn a_hole_that_some_visit_reaches_is_not_listed_as_unreachable_too() {
fn a_lambda_with_a_binder_too_many_is_told_both_numbers() {
fn a_late_level_failure_under_a_boundary_says_its_two_levels_once() {
fn a_late_level_or_universe_failure_names_a_level_metavariable_alike_in_pair_and_reason() {
fn a_late_or_tube_mismatch_says_whose_each_metavariable_is() {
fn a_later_signature_settles_an_earlier_members_placeholder() {
fn a_level_sum_is_the_level_of_its_summands() {
fn a_level_that_is_solved_to_an_open_one_is_read_through_in_a_type_read_as_a_graph() {
fn a_level_that_is_solved_to_an_open_one_leaves_an_arguments_type_undetermined() {
fn a_line_moved_under_a_tubes_face_costs_the_kernel_little() {
fn a_long_telescope_of_implicits_is_examined_without_rescanning_every_argument() {
fn a_mark_goes_on_a_signature_and_the_line_directly_under_one() {
fn a_metavariable_under_a_neutral_at_a_record_type_is_solved_only_if_a_field_forces_it() {
fn a_mismatch_legend_explains_a_level_metavariable_too() {
fn a_mismatch_showing_metavariables_says_whose_they_are() {
fn a_mismatch_with_its_own_wording_says_whose_each_metavariable_is() {
fn a_module_block_with_parameters_that_declares_nothing_is_refused() {
fn a_mutual_block_of_data_declarations_is_one_signature() {
fn a_mutual_block_of_definitions_inside_an_anonymous_module() {
fn a_mutual_blocks_parameter_refusal_explains_both_types_metavariables() {
fn a_name_with_an_underscore_in_an_atom_is_printed_as_it_is_written() {
fn a_note_is_taken_back_when_a_check_that_waited_elaborates_the_text() {
fn a_numerals_refusal_names_a_variable_only_of_the_numerals_own_type() {
fn a_part_at_the_statements_column_is_told_to_move_right() {
fn a_partial_system_must_cover_its_cofibration() {
fn a_pattern_nested_deeper_than_the_stack_is_refused_not_overflowed() {
fn a_pattern_refusal_prints_a_type_by_the_clauses_own_names() {
fn a_pattern_refusal_says_which_variable_a_primed_name_is() {
fn a_placeholders_legend_is_told_under_a_parameter_that_its_value_drops() {
fn a_printed_projection_and_a_printed_tuple_read_back_to_the_same_term() {
fn a_probes_boundary_refusal_explains_a_hole_read_back_and_carries_every_place() {
fn a_probes_boundary_refusal_explains_the_metavariables_its_value_shows() {
fn a_refusal_begins_with_what_its_two_sides_compute_to() {
fn a_refusal_that_quotes_two_long_sides_begins_with_where_they_differ() {
fn a_reserved_word_meant_as_a_name_is_told_the_escape_and_the_escape_is_taken() {
fn a_scope_error_rejects_its_group_and_the_file_goes_on() {
fn a_shape_refusal_explains_the_metavariables_it_prints() {
fn a_short_path_constructor_is_advised_a_lambda() {
fn a_signature_refusal_explains_a_hole_in_the_signature() {
fn a_solution_in_the_wrong_universe_names_the_metavariable_and_both_universes() {
fn a_solution_renews_the_budget_of_attempts() {
fn a_solvers_reason_carries_the_places_it_names() {
fn a_statement_too_far_right_behind_an_inner_block_is_told() {
fn a_step_beside_tactics_and_recursive_calls() {
fn a_step_is_read_like_any_spine_and_its_refusal_is_final() {
fn a_system_of_many_components_is_elaborated_in_linear_time() {
fn a_try_that_has_made_something_waits_if_that_is_all_it_did() {
fn a_tube_that_can_never_hold_in_a_constructors_face_is_left_out() {
fn a_type_that_is_large_as_a_tree() -> String {
fn a_type_under_a_cofibration_that_never_holds_is_passed_over_whatever_it_mentions() {
fn a_type_under_a_disjunction_may_name_an_open_let() {
fn a_value_a_comparison_decided_for_a_placeholder_is_said_to_be_so() {
fn a_variable_of_undetermined_type_is_refused_with_whose_implicit_it_is() {
fn a_waiting_constraint_names_a_level_solved_since_by_its_solution() {
fn a_where_function_stays_folded_in_a_type_read_as_a_graph() {
fn a_wide_system_whose_faces_all_overlap_meets_the_step_limit() {
fn a_written_level_beyond_the_bound_is_refused_where_it_stands() {
fn admitted_and_said(src: &str) -> (bool, String) {
fn an_application_that_looks_ahead_meets_its_expected_type_once() {
fn an_arity_refusal_of_a_constructor_names_the_expected_types_binders() {
fn an_elim_is_a_body_behind_a_face_with_implicits_around() {
fn an_elim_with_no_motive_stands_as_a_type() {
fn an_elim_with_several_motives_that_states_its_type_pays_for_its_scrutinee_once() {
fn an_elim_with_several_motives_that_states_its_type_reads_its_scrutinee_once() {
fn an_elimination_refusal_explains_the_metavariables_it_prints() {
fn an_error_in_a_do_block_stands_at_its_statement() {
fn an_implicit_named_twice_in_a_list_of_patterns_is_told_so() {
fn an_index_mismatch_says_what_data_type_the_expected_type_is() {
fn an_inferred_level_beyond_the_bound_in_dropped_text_is_the_texts_fault() {
fn an_open_signature_withholds_a_mutual_block_with_its_obligation() {
fn an_unfinished_case_is_abstracted_by_sort_and_scoped_to_its_split() {
fn branches_are_joined_not_rechecked() {
fn check(src: &str) -> (bool, Verdicts) {
fn check_closing_rows(src: &str, rows: Vec<ClosingRow>) {
fn checked_against_wordings_carry_the_type_as_data() {
fn cubical_boundary_errors_are_the_elaborators() {
fn dead_text_in_a_mutual_block_is_noted_once_at_its_place() {
fn dead_text_in_a_probe_does_not_keep_it_from_fitting() {
fn dead_text_note(reads: &str) -> String {
fn debts_of_universes_that_are_woken_often_cost_no_hidden_power_of_the_depth() {
fn definitions_data_and_application_go_through_the_kernel() {
fn dependent_paths_and_dead_code_reporting() {
fn each_kind_of_dead_text_has_its_note() {
fn each_try_of_a_check_that_waits_may_make_its_own_level_metavariables() {
fn elim_wordings_that_print_a_type_carry_it_as_data() {
fn errors_are_located_and_named() {
fn every_escape_that_is_advised_is_taken() {
fn flat_text_that_nests_deep_is_refused_or_read_never_overflowed() {
fn hcom_needs_a_kan_type_and_vin_vproj_their_types_dimension() {
fn held(c: &Checked, name: &str) -> String {
fn held_data(c: &Checked, name: &str) -> String {
fn higher_constructors_with_path_faces_and_diagonals() {
fn holes_report_goals_and_do_not_admit() {
fn implicit_arguments_are_positional() {
fn implicit_lambdas_are_inserted_after_explicit_binders() {
fn indexed_families_and_hits_are_declared() {
fn kind_of_in(v: &Verdicts, n: &str) -> Option<EK> {
fn lambda_over_the_interval() {
fn limits_below_the_preludes_cost_refuse_the_users_declarations_not_the_start() {
fn many_parts_of_a_blank_in_one_comparison_cost_their_number() {
fn nary_extension_types() {
fn nested_arguments_are_linear() {
fn nested_binders_are_linear() {
fn nf(src: &str, name: &str) -> String {
fn no_definition_has_a_sort_or_a_pretype_for_its_body() {
fn no_step_waits_in_the_task_of_a_call() {
fn no_uncovered_split_and_branch_independent_types() {
fn notes_on(src: &str, decls: &[crate::session::DeclReport], n: &str) -> Vec<(String, String)> {
fn one_metavariable_over_two_spines_is_compared_through_its_solution() {
fn parametrized_data_and_constructor_checking() {
fn partial_types_assume_their_cofibration() {
fn path_constructor_eta_and_operator_cubes() {
fn paths_hcom_and_coe_go_through_the_kernel() {
fn pattern_wordings_that_print_a_type_carry_it_as_data() {
fn probes_synthesis_and_implicit_placement() {
fn pub_on_a_clause_is_an_error_and_the_clause_still_counts() {
fn record_fields_may_bind_implicits() {
fn records_sigma_and_projections() {
fn refused_on_a_stack_of(bytes: usize, src: String) -> Vec<EK> {
fn shared_binder_types_in_every_telescope() {
fn text_nested_deeper_than_the_stack_stops_the_file_with_resource_limit() {
fn text_that_is_passed_over_on_several_visits_gets_one_note() {
fn text_that_some_visit_elaborates_gets_no_note() {
fn the_empty_system_under_many_hypotheses_that_can_hold_is_refused_quickly() {
fn the_parts_that_differ_past_a_messages_cap_are_printed_as_written() {
fn the_proof_of_a_cofibration_is_never_written() {
fn too_few_dimension_patterns_says_what_to_write_then_shows_the_signature() {
fn two_calls_of_one_definition_over_long_spines_are_cheap() {
fn two_projections_of_a_long_spine_differ_in_their_names() {
fn two_types_that_part_past_a_messages_cap_are_told_where() {
fn v_types_com_and_forall() {
fn verdicts(c: &Checked) -> Verdicts {
fn vin_and_a_bare_elim_against_an_undetermined_type_say_whose_it_is() {
fn what_is_open_behind_doubling_lets_is_seen_at_once() {
fn what_is_printed_of_a_surprising_name_is_escaped_and_reads_back() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
fn with_bare_names(core: String) -> String {
fn wordings_that_print_a_type_carry_it_as_data() {
fold' f z p = z
forced F g y u = useP F g u
found : (x : ℕ) → (p : Leaves {n}) × Id Tree (full {n} x) (tree {n} p)
found : (x : ℕ) → (p : Leaves {n}) × Path Prog (same {n} x done) (asks {n} p done)
found x = (_, refl)
found x = (_, still)
four = plus two two
four = plus2 two
Free A = (i : 𝕀) → A [ ]
free F g y u = useW F g u
fromApp k = (k zero).g
fromFree A e = λ i. e i
full (suc n) x = node (full n x) (full n x)
full zero x = wrap x
funext A B f g h = λ i x. h x i
further_on i = elim [ true ↦ λ {{m}} j. m | false ↦ λ j. zero ]
g = f zero true
g a = λ A x. x
g f q = q
g i x = x
g i {{A}} x = x
G φ u = u
g3 j = true
general n p = p
get r = r.«data»
given A f = zero
glW A B f c i a = vin i a (f a)
grove = fcons (node zero fnil) (fcons (node (suc zero) fnil) fnil)
h (loop l) d y = {! !}
h = mul ten ten
h base (pt n) (loop j) = suc n
h base (pt n) base = suc n
h base (seg n i) (loop j) = {! suc n !}
h base (seg n i) base = hcom 0 1 (suc {! !}) [ i = 0 ↦ _. suc n | i = 1 ↦ _. suc n ]
h i b = b
half i = [ i = 0 ↦ true ]
half i = sq i
handed-over p = ap'' (λ (r : ℕ). elim (pick (r, r) p r) [ zero ↦ zero | suc n ↦ n ]) zero
have n = mk _
hb = mul tenb tenb
hcomFn A a = hcom 0 1 (λ x. a) [ ]
hcomSub A a i = let f : (x : A) → (A [ i = 0 ↦ a ]) = hcom 0 1 (λ x. a) [ ] in λ j. f a
hcomSubLate A a i g = λ j. idf (hcom 0 1 g [ ]) a
hcomSubOpen A a i = let f : (x : A) → (A [ i = 0 ↦ _ ]) = hcom 0 1 (λ x. a) [ ] in λ j. f a
hcomSubUnforced A a i = let f : (x : A) → (A [ i = 0 ↦ a ]) = hcom 0 1 (λ x. a) [ ] in f a
head r = r.f r.g
hole i = ?g
hole n = refl
holeDisj i = [ i = 0 ∨ i = 1 ↦ ? ]
Id A = A
id a = a
id A x = x
id A x = x
idf C c = c
idf x = x
idf x = x
idf x = x
idl l = l
idN n = n
idn x = x
idn x = x
idn x = x
idn x = x
idr : {{A : Type 0}} → Same A A
idr : {{A : Type 0}} → Same A A
idr = same
idr = same
idv v = v
illTyped = appA big
implEta n = lki
implicitField = wantsThree vcons
implicitOnly = let c : ℕ = _ in k3 (len c one) (same one two) zero
implicitRequired = id ℕ zero
in-a-face = app (λ i. hcom 0 1 zero [ i = 0 ↦ _. zero ]) zero
inAnn = λ i. «use» (λ (x : R (λ j. [ i = 0 ↦ true ]) (suc zero)). zero) (vcons zero vnil)
inAnnOpen = λ i. «use» (λ (x : R (λ j. [ i = 0 ↦ true ]) _). zero) (vcons zero vnil)
inArg = λ i. g (λ j. [ i = 0 ↦ true ]) (mk (λ j. [ j = 0 ↦ true ]))
inArg q = q (zero , suc zero)
index = mk zero ({THIRTEEN})
infix 4 ◌≡◌
infix 4 ◌≡◌
infix 5 ◌⊞◌
infix 5 ◌⊠◌
infixl 20 ◌<$>◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌+◌
infixl 6 ◌⊕◌
infixr 3 ◌&&◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
infixr 5 ◌∷◌
inner = dep.1.snd
insideSolution = zero
interval = 𝕀
inTextOrder = pathTwo merid
inTextOrder = wantsTwo (zero , zero)
into n i x = zero
inWhere A e a a' k = go k
isSuc g e = zero
its-own-type = two (λ r k. k 0)
join i a b = [ i = 0 ↦ a | i = 1 ↦ b ]
join2 i a b = [ i = 0 ↦ a | i = 1 ↦ b ]
k : {{S T : Type 0}} (B : Type 0) → S → T → Same S T → (B → T) → T
k : {{S T : Type 0}} → S → T → Same S T → T → T
k = const {{0}} {{A = ℕ}} {{B = Bool}} four true
k B s t e r = t
k f = zero
k i = λ b. b
k s t e r = r
k x = zero
K x c e = x
k φ u = zero
k2 f g = zero
k2 f g = zero
k2 i = λ a b. a
K2 p e = tb
k3 a b c = a
k3 a b c = a
k3 f b c = zero
k3 i = λ a b. a
K4 p A B = true
KA x c e = x
keepI l = l 0
konst a b = b
konst c n = c
l = loop
l1 = need1 (Prod _ (Listℓ _)) (pair big (mk zero))
l2 = cons zero (cons (suc zero) nil)
l2 = let y = mk zero in need1 (Prod _ (Listℓ _)) (pair big y)
lam = λ x. x
lamNotFunction = wantsList (λ x. x)
lamO i u = λ b. u
late : ℕ → R → ℕ
late = app2 zero allNil
late = app3 a1 a2
late = app4 (λ a. single a) (λ n x. x)
late = let a : ℕ = _ in let f : ℕ → ℕ = _ in k3 (len a one) (len (f a) one) (isSuc f refl)
late n r = let k : _ → _ → ℕ = λ q p. (after {{1}} (suc q) p).ap (λ y. assumption) zero in k n r
late Wit w = app2 Wit (λ F g a b u. u) w
late-overlap q i k = let c : Tag = _ in K (hcom 0 1 c [ i = 0 ↦ j. c | k = 0 ↦ j. q (ta nil) j ]) c refl
late-path-face = K2 (λ i. ta nil) refl
late-subtype-face = λ i. let c : Tag = _ in KA (i ⊠ c) c refl
late-tube = λ i. let c : Tag = _ in K (hcom 0 1 c [ i = 0 ↦ j. ta nil ]) c refl
lateAlias = let y = mk zero in app3 zero allNilℓ y
lateCompound = let y = mkU zero in app3 zero allNilℓ y
lateConst = app3 zero allNilℓ (of zero)
latel = app2 zero allNilℓ
lateNoneShown = let a : ℕ = _ in k3 (len a one) (app two refl) zero
later = let r = pairUp (idn ?) zero in r
later p q e = ap' (λ r. suc r.0) e
Leaves (suc n) = Leaves n × Leaves n
Leaves (suc n) = Leaves n × Leaves n
Leaves zero = ℕ
Leaves zero = ℕ
left-out = sink (λ (r : ℕ). elim ({nest}) [ zero ↦ mkp | suc n ↦ mkp ]) (sg zero) (sg zero) (sg zero) (sg zero)
left-waiting = ap'' (λ (r : ℕ). elim (lone (r, r) r) [ zero ↦ zero | suc n ↦ n ]) zero
len = λ A {n} v. n
len n v = n
len n v = n
len xs = zero
len xs = zero
len0 = λ A v. zero
len5 a b c d e = zero
len5 A {n} v = n
len6 A v = v
lenL P i l = zero
lenOf xs = zero
lenℓ xs = zero
letLam i u = let v : [ i = 0 ] → Bool = u in v
letPre A i a = let X = A [ i = 0 ↦ a ] in a
level = ap'' (λ (r : ℕ). elim (wrapℓ r) [ zero ↦ zero | suc n ↦ n ]) zero
levelOnly = wantsType zero
levels = needs0 U
lid = λ i. sq i 1
like-a-global idn true = zero
line : (F : 𝕀 → Type 0) → (i : 𝕀) → Lp (F i) [ i = 0 ↦ b | i = 1 ↦ b ]
line F = #3
line i = zero
lineNotCube A f = f
lineNotCubeWhose A f = useFree f
lineOf l = zero
lineOfFive l = zero
listed : (x y : ℕ) (e : Path ℕ x y) → At x → At x
listed x y e r = assumption (idf {{X = At x}} (rw e (with y (λ c p. at y y (after {{0}} (suc c) p).b) x r)))
live A a i = {! [ i = 0 ↦ a | i = 1 ↦ a ] !}
ll = loop
lnCube = λ i. ln i
lone a n = n
loopP = λ i. loop i
lv = K4 (λ i. W {1}) (Type 1) Bool
m = just (cons true nil)
m = mul tk h
m1 (loop i) y = cnt (loop i)
m1 base y = {! elim y [ base ↦ suc {! !} | loop i ↦ true ] !}
m2 x y = add {! elim y [ base ↦ suc (suc {! !}) | loop i ↦ true ] !} (elim x [ base ↦ suc {! !} | loop i ↦ suc zero ])
make «=» = record { «data» = «=» }
many (loop i) = {{! suc (len5 anyList anyList anyList anyList anyList) !}}
many base = zero
many i j = [ i = 0 ↦ true ]
mapL f (x ∷ xs) = f x ∷ mapL f xs
mapL f []       = []
mb = mul tkb hb
Mixed A = (x : A) (i j : 𝕀) → A [ i = 0 ↦ x ]
mixedBinders = wantsMixed tt
mixedIn A = λ x (i j : 𝕀). x
mk = ph
mk = ph
mk f = zero
mk n = nil
mk n = nilℓ
mk {{γ}} : Ph {{γ}}
mk {{γ}} : Ph {{γ}}
mkU n = nil
mod _ (A : Type 0) (w : ℕ) where
mod _ (i : 𝕀) where
mod _ (n : ℕ) where
mod _ (T : Type 0) where
mod _ (x : D _) where
mod _ (x : D _) where
mod _ (X : Type 0) where
mod _ (φ : 𝔽) where
mod table_rows {
mode n = have n
motive n = elim n as zero [ zero ↦ zero | suc m ↦ m ]
motive-at n = elim n as (λ _. Bool) [ zero ↦ true | suc m ↦ true ]
moved = transport {{0}} Bool Bool (refl {{1}} (Type 0) Bool) false
mul a b N s z = a N (b N s) z
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
mutual
MyVec n = Vec ℕ n
n (loop i) (node c) = n (loop i) c
n (loop i) (pt m) = suc ?np
n (loop i) (seg (suc m) j) = ?
n (loop i) (seg zero j) = ?
n base (node c) = n base c
n base (pt m) = suc m
n base (seg m j) = suc m
named (lp k) (suc w) = ?second
named (lp k) zero = ?first
named (lq k) w = suc zero
named (surf k l) w = zero
named i = true
named pt w = suc zero
Nat = (N : Type 2) → (N → N) → N → N
natInd z s (suc n) = s n (natInd z s n)
natInd z s (suc n) = s n (natInd z s n)
natInd z s zero = z
natInd z s zero = z
need1 T t = zero
needs0 A = zero
nest = ap'' (λ (r : ℕ). elim (ap'' (λ (s : ℕ). elim (wrap s) [ zero ↦ zero | suc n ↦ n ]) zero) [ zero ↦ zero | suc n ↦ n ]) zero
nest = λ A. λ {n} v. n
nest i j = twoP i j (not true)
nest n m v = n
nest n m v = n
nested = (zero , (suc zero , zero))
nested p q e = ap' (λ (s : ℕ × ℕ). first (λ r. suc r.0) zero) e
nestedCube = cube
never = ap'' (λ (r : ℕ). elim (wrap r) [ zero ↦ zero | suc n ↦ n ]) _
never i = [ ]
next n = suc n
next n = suc n
no-scrutinee = elim [ zero ↦ zero | suc n ↦ n ]
noMetavariable = wantsNats (λ x. x)
none = zero
none i = [ ]
not b = b
not-a-type = zero
not-data h = elim h as (λ _. ℕ) [ ]
not-first p = third zero (λ r. suc r.0) p
not-written = fold' (λ a acc. suc a.0) zero
notACofibration = let x = anyList in let T = ℕ [ x ↦ zero ] in zero
notAFunction = anyList zero
notAnInterval = let x = anyList in let T = ℕ [ x = 0 ↦ zero ] in zero
notAProduct = anyList.0
notARecord = anyList.unbox
notAType = zero
notData = second (pair true true)
occ = k (λ x. pair x (single x))
of a = nil
of_one _ = zero
offDiag A a p = λ i j. p i
okAnn = λ i. «use» (λ (x : R (λ j. [ j = 0 ↦ true ]) (suc zero)). zero) (vcons zero vnil)
older = k3 (λ g. elim (g zero) [ zero ↦ zero | suc n ↦ n ]) zero zero
on_a_value φ b {{m}} = elim b [ true ↦ λ j. m | false ↦ λ j. zero ]
onBox f b = f b
onDiag A a e k = λ _. a
one = opens 0 (fs (suc zero) (fz zero))
one = snd nil (cons zero nil)
one = suc zero
one = vcons zero vnil
one = vcons zero vnil
one o = zero
onEdgeLater A a e k l = λ _. a
oneDimension n = wantsSquare (λ i. n)
ones = vcons one vnil
ones = vcons one vnil
onList f = zero
onListFn f = zero
only n p = takes n p
onPair f = zero
onPair f a = zero
onPairFn f = zero
openField f = zero
openPlace = len (◌∷ [])
openPlace = wantsOpen (zero ∷◌)
openPlaceField = openField (◌∷ [])
opens i = elim [ fz k ↦ zero | fs k (j → h) ↦ suc h ]
operator p = (λ r. suc r.0) <$> p
other = pair zero zero
other = zero
other f = zero
out n m f t c = record {{ it = (f record {{}} t c).it }}
outside q v = inner zero v where
overALine P a u k = com 0 1 (i. P i) a [ k = 0 ↦ j. u j ]
overlap p w1 w2 k l = com 0 1 (i. T (p i)) zero [ k = 0 ↦ j. w1 j | l = 0 ↦ j. w2 j ]
overlap q i k = hcom 0 1 tb [ i = 0 ↦ j. tb | k = 0 ↦ j. q (ta nil) j ]
overlapFine p w1 w2 k l = com 0 1 (i. T (p i)) zero [ k = 0 ↦ j. w1 j | l = 0 ↦ j. w1 j ]
P (suc _) = ℕ
p = pick ℕ Bool zero (suc zero) true
p = record {{ snd = true ; fst = suc zero }}   -- any order; reordered to the declaration's
P zero = ℕ
pair a b = a
pair n = (n , n)
pairP r p = zero
pairUp x y = x
pappB f p i = p i
partial A a e k = e k
partial i = [ i = 0 ] → ℕ
partly = pairUp (firstOf ?) zero
pat = λ (x , y). zero
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pathField = pathFn meridL
pathFn f = zero
PathP A a b = (i : 𝕀) → A i [ i = 0 ↦ a | i = 1 ↦ b ]
pathTwo f = zero
PathU = (i : 𝕀) → Type 1 [ i = 0 ↦ Type 0 | i = 1 ↦ Type 0 ]
patternNotProduct = onList (λ (x , y). x)
pe i = [ i = 0 ↦ true ]
pf i g n = n
pick A B = λ (a b : A) (c : B). b
pick a b n = n
placeholderCap = let c : ℕ = _ in λ k. com 0 1 (i. ℕ) c [ k = 0 ↦ j. suc zero ]
plain _ true = zero
plus (suc n) m = suc (plus n m)
plus zero m = m
plus2 = compose {{0}} {{A = ℕ}} {{B = ℕ}} {{C = ℕ}} suc suc
pointField = pointFn mk
pointFn f = zero
pointOnFlexLine = let x = keepI (pair true) in zero
pointOnLine = lineOf (pair true zero)
probe = {{! true !}}
probed = let c : ℕ = _ in k3 (len c one) {{! len c two !}} zero
probed p = {! p !}
projP i u = u.0
proofs i = [ i = 0 ]
pruned = app2 (λ y r. pairP r (mk y)) (mkR (suc zero))
pub data E : ℕ → Type 0 where
pub data R (X Y : Type 0) : Type 0 where
pub data Vec (A : Type 0) : ℕ → Type 0 where
pub data ℕ : Type 0 where
q = p.fst
Q f n = ℕ
Q i = [ i = 0 ↦ Bool ]
Q i = true
R f n = Vec ℕ n
r1 A a i = a
r8 A a b i j s = s
re-bound false n v = zero
re-bound true n true = zero
record At (n : ℕ) : Type 0 where
record At (n : ℕ) : Type 0 where
record Box (A : Type 0) : Type 0 where
record Box (T : Type 0) : Type 0 where
record Cat (Ob : Type 0) : Type 1 where
record One : Type 0 where
record One : Type 0 where
record One {{π}} : Type π where
record Out {{π}} (n : ℕ) : Type 0 where
record P : Type 0 where
record P : Type 0 where
record Pair {{ℓ}} (A B : Type ℓ) : Type ℓ where
record R : Type 0 where
record R : Type 0 where
record R : Type 1 where
record R : Type 1 where
record R : Type 1 where
record W : Type 0 where
record «open» : Type 0 where
record ⊤ : Type 0 where
recordNotRecord = wantsList (record {{ unbox = zero }})
refl A a = λ i. a
renamed a (wrap b) true = zero
renamed q v = inner zero v where
rfl = λ _. zero
s = (zero , suc zero , true)
S A B = (x y : A) × B
s1 P i = appU2 (lenL P i) (λ p. cons zero nil)
s2 P i = let y = mk zero in appU3 (lenL P i) (λ p. cons zero nil) y
same (suc n) x k = same n x (same n x k)
Same a b = Eq ℕ a b
same g n = natInd {p = λ (k : ℕ). (u : Unit) → Big twelve (g u) → Big twelve (g u)} (λ u x. x) (λ k ih. λ u x. ih u x) n
same p = p
same v w = zero
same zero x k = ask x λ _. k
same {names}g n = natInd {{p = λ (k : ℕ). (u : Unit) → Big {{A = Fam {names}k}} twelve (g u) → Big {{A = Fam {names}k}} twelve (g u)}} (λ u x. x) (λ k ih. λ u x. ih u x) n
same-name p q e = ap' (λ (s : ℕ × ℕ). ap' (λ r. suc r.0)) e
same-parts n e = e
scoped P h = atZero (λ i. h i)
second p = zero
sectionPlace = onListFn (◌+ zero)
settled x p = p
shadowed = two (λ r k. let r : ℕ = zero in k 0)
sharedCap = let c : ℕ = _ in λ k. (hcom 0 1 c [ k = 0 ↦ j. suc zero ] , (hcom 0 1 c [ k = 0 ↦ j. zero ] , λ i. c))
short : T
short = apply mk zero
short = loop
short i j = [ i = 0 ↦ true ]
shortEq A a b = useQ (eq a b)
shows-five p = apply5 p zero
shows-hole p = apply {{A = ?}} p zero
shows-none = flag
shows-two p = apply p zero
sigHole x = nil
single x = cons x nil
sink f w x y z = zero
six = suc (suc (suc (suc (suc (suc zero)))))
six = suc (suc (suc (suc (suc (suc zero)))))
size1 = λ t. suc zero
skipF = λ i {b} v w. b
slow-side = refl
snd = λ {b} v w. b
solved = ap'' (λ (r : ℕ). elim (wrap r) [ zero ↦ zero | suc n ↦ n ]) zero
solved = app (λ n. big) zero
solved p = twice p p
solvedByThen = solvedFirst zero (◌∷ [])
solvedFirst a f = zero
splitCod i = [ i = 0 ↦ true | i = 1 ↦ false ]
splitCod1 i = true
splitFace q k l = com 0 1 (i. ℕ) zero [ k = 0 ↦ j. q 0 j | l = 0 ∨ l = 1 ↦ j. q 0 j ]
sq i = λ j. zero
sqHole i = λ j. nil
squareOf s = zero
stale i x = λ o. h i x && o o
startAtR A e a a' r k = com r 1 (i. V i A ⊤ e) (vin r a (e.0 a)) [ k = 0 ↦ j. vin j a' (e.0 a') ]
step f = zero
still {{a}} = λ _. a
stuck n = refl
subHyp a i s = s
subS i s = s
subtype = ℕ [ 1 = 1 ↦ zero ]
subtype n i = into n i n
suc m + n = suc (m + n)
suc m + n = suc (m + n)
suc m + n = suc (m + n)
suc n + m = suc (n + m)
suc n + m = suc (n + m)
suc n + m = suc (n + m)
suppliesTooFew = wantsPair pair
surfE = λ i j. surf i j
swallow i = k3 i false _ true
swapped = (p.snd , p.fst)
sym A a b p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ j. a ]
sym {{a = a}} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ _. a ]
sym-refl = refl {{0}} (Path {{0}} Bool true true) (refl {{0}} Bool true)
symLoop = sym loop
synFin = let k = fz {{n = zero}} in zero
synLoop = let x = loop 0 in x
synthHole = let k = {{! suc zero !}} in k
sysPsi B b φ i = [ φ ∨ i = 0 ↦ b ]
T (suc n) = T n
T (suc n) = T n
t : (x y : ℕ) (e : Path ℕ x y) (b : Bool) → R → Out {{0}} x
t : [ 0 = 1 ] → [ ]
t : ℕ → P → ℕ
t : ℕ → Ph {{0}}
t : ℕ → Ph {{0}}
t : ℕ → ℕ
T = elim [ true ↦ ℕ | false ↦ ⊤ ]
t = node (two zero (suc zero) true) (inf (λ m n. two m n false))
t = node (λ n. leaf) false
T = {{A : Type 0}} → A → A
T b = Bool
t n = k2 (λ i. (hcom 0 1 n [ i = 0 ↦ j. n | i = 1 ↦ _. n ], zero)) (λ (p : ℕ × ℕ). zero)
t n v = let q = idf _ in let p = idf _ in let c = idf _ in
t x = [ ] where
t x = k mk mk idr (elim x [ zero ↦ ph | suc m ↦ ph ])
t x = {}app b14 (W ({depth}) e → ℕ) (elim x [ zero ↦ λ _ _. zero | suc m ↦ λ _ _. m ]) zero
t x = {}k b14 mk mk idr (elim x [ zero ↦ λ _. ph | suc m ↦ λ _. ph ])
t x y e b r = rw e (out y x (λ o p c. let q = (after (one o) p).q in rw e (at y (suc c) assumption)) r x)
T zero = ℕ
T zero = ℕ
tailElim = λ {n} v. elim v as (λ k w. ℕ) [ nil ↦ zero | cons x (xs → h) ↦ suc h ]
takes n p = zero
ten = mul two five
tenb = mul five two
termOnly = zero
termThenLevel = lenℓ (◌∷ [])
termThenLevel = wantsListℓ (zero , zero)
test p = around p («use» p (λ n. (n , n))) (mkE zero)
test p = «use» p (λ n. (n , n))
the-same-one-at-another-argument = step (λ n x k. k 0)
third = zero.2
third n f x = n
three = cntF (fcons (node (suc (suc zero)) fnil) grove)
three = osuc (esuc (osuc ezero))
through-another p q e = ap' (λ r. first (λ (n : ℕ). suc r.0) zero) e
times (suc m) n = n + times m n
times (suc m) n = n + times m n
times zero n = zero
times zero n = zero
tk = mul h h
tkb = mul hb hb
toFree A f = λ i. f i
too-many x = x
tooFew A f = λ i. f i
tooFewFields = wantsNamed tt
tooManyBinders = squareOf (merid true)
tooManyComponents = onPair (λ (x , y , z). x)
torus (lp k) (suc w) = ?
torus (lp k) zero = ?
torus (lq k) w = suc zero
torus (surf k l) w = zero
torus pt w = suc zero
trans A a b c p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ j. a | i = 1 ↦ j. q j ]
transport A B p a = coe 0 1 (i. p i) a
transport-refl b = refl {{0}} Bool b
tree (suc n) p = node (tree n p.0) (tree n p.1)
tree zero x = wrap x
triDiag k = λ _. e02 k
TS i = [ i = 0 ↦ Bool | i = 1 ↦ Bool ]
tube = λ i. hcom 0 1 tb [ i = 0 ↦ j. ta nil ]
tup = (zero , zero)
tuple : (A : Type 0) (a : A) (p : (i : 𝕀) → Su (_ × _) [ i = 0 ↦ n | i = 1 ↦ s ]) → p ≡ (#2) → ℕ
tuple A a p h = zero
tuple-arity (a , b , c) = zero
tuple-at-data (a , b) = zero
tuple-at-data zero = zero
tuple-at-function (a , b) = zero
tuple-pattern-λ = app2 (λ x. λ (a , b). a) zero
tupleForRecord = wantsBox (zero , zero)
tupleLamNotFunction = wantsList (λ (x , y). x)
tupleNotProduct = wantsList (zero , zero)
twelve = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))
twelve = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))
twice x y = y
two = cO (d zero) refl (os (es (os ee)))
two = elim (diag (zero ∷ [])) [ [] ↦ zero | p ∷ _ ↦ suc (suc p.0) ]
two = id {{0}} ℕ (suc one)
two = len ℕ (cons zero (cons zero nil))
two = sizeF ℕ zero grove + both ℕ (suc zero) fnil
two = suc (suc zero)
two = vcons zero one
two = vcons zero one
two B b0 i j = b0
two f = zero
two N s z = s (s z)
two' a n v g = (a , g n)
two-candidates mk = zero
two5 = len5 ℕ (cons zero (cons zero nil))
two_faces i j = elim [ fz k ↦ λ x. k | fs k y ↦ λ x. k ]
twoClosed = let c : ℕ = _ in let d : ℕ = _ in k3 (len c one) (len d two) (nest c d ones)
twoOfThem = let c : ℕ = _ in let d : ℕ = _ in k3 (len c one) (len d two) (nest c d ones)
twoP i j b = b
twoT = tailElim (cons zero (cons zero nil))
twoTypes = onPairFn (◌⊕ nil)
twoUnder q = let c : ℕ = _ in let d : ℕ = _ in k3 (len c one) (len d two) (nest c d ones)
type ClosingRow = (
type Verdicts = Vec<(String, Status, Option<EK>)>;
typedBinders A a = λ (i : 𝕀) (j : 𝕀). a
typeMismatch = id {{0}} ℕ zero
u : (A : Type 0) → A → [ 0 = 1 ] → [ ]
u = f {{n = Bool}} true zero
U = Type ℓ
U = Unit
u = λ A x (y : ?k). [ ]
u n = k2 (λ i. (hcom 0 1 n [ i = 0 ↦ j. ?k | i = 1 ↦ _. n ], zero)) (λ (p : ℕ × ℕ). zero)
uaβ A B e a = coe 0 1 (i. V i A B e) a
unapplied = loop
under i j = [ j = 0 ↦ [ i = 0 ↦ true ] ]
under q = let c : ℕ = _ in (len c one , len c two)
under-a-binder x = ?
under-elim-as = app (λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ]) _
under-variables a b = two (λ r k. k 0)
under-vproj = app (λ v. vproj 0 v zero) _
underEmpty i j = [ j = 0 ↦ [ ] ]
underOk i j = [ j = 0 ↦ [ j = 0 ↦ true ] ]
unnamed false _ v = zero
unnamed n _ true = zero
unnamed true _ true = zero
unnamedBinders = wantsUnnamed tt
unW A B f c i v = vproj i v (f , c)
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
use super::growth::grows_less_than;
use1 i = k i true
use2 i = k i _ false
use3 i = k3 i true _
use4 i = k3 i true _
useAll = allFace 0
useFree e = true
useG = g 0 {{A = Bool}} true
useG2 = g 0 {A = Bool} _
useP F g u = zero
useP i j = twoP i j true
useQ q = true
useW F g u = zero
v (loop i) (loop i') (node c) = v (loop i) (loop i') c
v (loop i) (loop i') (pt n) = ?
v (loop i) (loop i') (seg n j) = ?
v (loop i) base (node c) = v (loop i) base c
v (loop i) base (pt n) = ?
v (loop i) base (seg n j) = ?
v : (i : 𝕀) → [ i = 0 ] → ℕ → ℕ
v base (loop i') (node c) = v base (loop i') c
v base (loop i') (pt n) = ?
v base (loop i') (seg n j) = ?
v base base (node c) = v base base c
v base base (pt n) = n
v base base (seg n j) = n
v i n = n
v2 = cons {{n = suc zero}} zero (cons {{n = zero}} (suc zero) nil)
vain : (x y : ℕ) (e : Path ℕ x y) (b : Bool) (t : Tag x) → R → Bool
vain x y e b t r = let h = idf _ in
value : ℕ → ℕ
value n = both (λ (x, p). let f : Tag x → p → ℕ = λ a b. zero in zero) (n, n)
vBoth e j = let y : V j Bool Bool e = vin j true (e.0 true) in vproj j y e
via-a-definition n true = zero
viaFn 𝒞 x = Cat.comp 𝒞 𝒞.id (Cat.id 𝒞 {{X = x}})
viaLet = let (x , y) = zero in zero
viaLet = let k = suc zero in k
viaProj = ℕCat.comp {{X = zero}} {{Y = zero}} {{Z = zero}} (ℕCat.twice {{X = zero}} (suc zero)) (suc zero)
VId A e i = V i A A e
vin-there = app (λ x. zero) (vin 0 zero zero)
vinAgainstList = len (vin 0 zero zero)
vinAt e j =
vinEx A B e i a = vin i a (e.0 a)
vla = la zero (lb lz)
vlb = lb (la true (lb lz))
vma = ma zero (mb (ma (suc zero) me))
vprojAt e k =
vprojEx A B e i v = vproj i v e
vprojFromList = vproj 0 anyList zero
w (loop i) (node c) k = w (loop i) c k
w (loop i) (node c) k = w (loop i) c k
w (loop i) (pt n) (suc k) = ?ws
w (loop i) (pt n) (suc k) = ?ws
w (loop i) (pt n) zero = ?wz
w (loop i) (pt n) zero = ?wz
w (loop i) (seg n j) (suc k) = zero
w (loop i) (seg n j) (suc k) = {! zero !}
w (loop i) (seg n j) zero = zero
w (loop i) (seg n j) zero = {! zero !}
w : [ 0 = 1 ] → ℕ
w = g {{A = Bool}} true ℕ (suc zero)
w = zero where
W A B f c i = V i A B (f , c)
w base (node c) k = w base c k
w base (node c) k = w base c k
w base (pt n) (suc k) = suc k
w base (pt n) (suc k) = suc k
w base (pt n) zero = zero
w base (pt n) zero = zero
w base (seg n j) (suc k) = suc k
w base (seg n j) (suc k) = suc k
w base (seg n j) zero = zero
w base (seg n j) zero = zero
w i = mk zero
w2 b i s = s
w3 b i s = s
wantsBox b = zero
wantsBox b = zero
wantsBox b = zero
wantsList xs = zero
wantsListℓ xs = zero
wantsMixed f = zero
wantsNamed f = zero
wantsNats xs = zero
wantsOpen f = zero
wantsPair f = zero
wantsSquare s = zero
wantsThree f = zero
wantsTwo t = zero
wantsType T = zero
wantsUnnamed f = zero
which_below : Same k k
which_below = same
whole : ℕ
whole = apply (λ t. t) (mk zero)
whole = sq
wider i j = [ i = 0 ↦ true ]
wind (loop i) = {{! suc (idn _) !}}
wind base = zero
with n f a b = f a b
woken (suc n) v m = elim m [ zero ↦ zero | suc k ↦ let q = idf _ in let p = idf _ in
woken : ℕ → At zero → ℕ → ℕ
woken zero v m = zero
wrap x = leaf x
wrap x = x
wrapOf a = zero
wrapℓ x = x
wrapℓ x = x
written : ℕ → R → ℕ
written = let c : ℕ = suc zero in (len c one , len c two)
written = sink {{a = zero}} {{b = zero}} {{c = zero}} {{d = zero}} (λ (r : ℕ). elim ({nest}) [ zero ↦ mkp | suc n ↦ mkp ]) (sg zero) (sg zero) (sg zero) (sg zero)
written = zero
written n r = let k : _ → R → ℕ = λ q p. (after {{1}} (suc q) p).ap (λ y. assumption) zero in k n r
wrong = λ i. true
wrong-constructor false = zero
wrong-constructor true = zero
wrongCap k = com 0 1 (i. ℕ) zero [ k = 0 ↦ j. suc zero ]
wrongClause i = true
wrongEnd = eq true false true
wrongEnd = λ i. seg i
wrongOverALine P a b u k = com 0 1 (i. P i) a [ k = 0 ↦ j. u j ]
wrongOverlap p k l = com 0 1 (i. ℕ) zero [ k = 0 ↦ j. zero | l = 0 ↦ j. p j ]
wrongSplitFace p q k l = com 0 1 (i. ℕ) zero [ k = 0 ↦ j. p j | l = 0 ∨ l = 1 ↦ j. q l j ]
x (loop i) (node c) k = x (loop i) c k
x (loop i) (pt n) (suc k) = ?xs
x (loop i) (pt n) zero = ?xz
x (loop i) (seg n j) (suc k) = id zero
x (loop i) (seg n j) zero = zero
x : (i : 𝕀) → [ (i = 0) ∨ (i = 1) ] → [ i = 1 ] → ℕ → [ i = 0 ] → ℕ
x base (node c) k = x base c k
x base (pt n) (suc k) = suc k
x base (pt n) zero = zero
x base (seg n j) (suc k) = suc k
x base (seg n j) zero = zero
x i n = zero where
xs ⊕ ys = zero
y1 = app (λ n. big) zero
y2 = appU idN
zero  + n = n
zero  + n = n
zero  + n = n
zero + m = m
zero + m = m
zero + m = m
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
«module» = λ «λ». count_0 «λ»
«use» = two' ? zero (suc zero) (λ m. (m , m))
«use» f v = f v
«use» p f = mk
λ-at-a-name = λ n. n
ℕCat = record {{ Hom = λ _ _. ℕ ; id = zero ; comp = λ {{X}} {{Y}} {{Z}} f g. f + g ; twice = λ f. f + f ; law = λ f P p. p }}
◌≡◌ {{A = A}} a b = PathP (λ _. A) a b
◌≡◌ {{A = A}} x y = Path A x y
◌⊞◌ = λ i j k. true
◌⊠◌ = λ i n. n
