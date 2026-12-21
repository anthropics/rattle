






























                        "not admitted, with its `mutual` block: what was not determined is in `uT`"
                    "not admitted, with its `mutual` block: the hole is in `bT`, and what was not determined is in `bF`"
                    ..CheckOptions::on(stack)
                    ]
                    allow_holes,
                    assert_eq!(*at, d.span, "{name}");
                    ConstraintKind::Value,
                    id.into(),
                    n.as_str()
                    rhs.to_string(),
                    span,
                    Status::Unsolved,
                    Stuck::FlexFlex,
                    vec![
                "  try the edit for ?2, above, first: what it asks for has the type `Type ?ℓ10`, so what is written there may decide this too"
                "  try the edit for ?3, below, first: what it asks for has the type `?2`, so what is written there may decide this too"
                "{name}"
                && !open(OriginKind::Level)
                && d.errors.is_empty()
                && open(OriginKind::Implicit)
                &src,
                (
                )
                )
                .collect();
                .map(|(at, n)| {
                ]
                at: *at,
                CheckOptions {
                ConstraintRef::new(
                d.goals.is_empty() && d.obligations.is_empty() && d.errors.is_empty(),
                edit: edit.to_string(),
                slot_type: Shown::text(*slot),
                Status::HasHoles,
                told(name),
                vec![
                })
                },
             decided by the same edit as ?1, above\n  \
             to decide it, write: a term of type `ℕ` in place of `_`\n  \
             to decide it, write: f {R = ▢} with ▢ : Rel\n  \
             tried: `?1` ≟ `a`: both sides are undetermined\n",
             tried: `?2` ≟ `b`: both sides are undetermined\n",
             ⊢ ?1 : IsProp R\n  \
             ⊢ ?3 : ℕ → ℕ  (as a function of the variables in scope there)\n",
            "  decided by the same edit as ?ℓ0, above",
            "  to decide it, write: (rfl {A = ▢}) with ▢ : Type 0",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  try the edit for ?1, below, first: what it asks for has the type `?0`, so what is written there may decide this too",
            "?1",
            "?2",
            "?3",
            "?4",
            "admitted by its signature with its `mutual` block: the hole is in `hT`"
            "F:24:16: unsolved ?0 in `l`: the implicit argument {A} of `rfl` was not determined",
            "F@10: unsolved ?1 in `«--g»`: the `.holds-prop` component of the implicit argument {R} of `f` was not determined\n  \
            "F@20: unsolved ?2 in `«--g»`: the `.mono` component of the implicit argument {R} of `f` was not determined\n  \
            "F@30: unsolved ?3 in `«--g»`: `_` was not determined\n  \
            "IsProp R",
            "Level",
            "Level",
            "Mono R",
            "not admitted, with its `mutual` block: the hole is in `hT`"
            "{level}: {tight}"
            "{name}"
            "ℕ → ℕ",
            "ℕ",
            "ℕ",
            &["a"],
            &["b"],
            &[],
            &[],
            &[],
            &[],
            &[],
            &format!("?{k}"),
            &format!("spare {{ {level} }} : Type {level} → ℕ\nspare X = length []\n"),
            (
            (d.status, notes)
            (OriginKind::Implicit, None, &describe),
            (OriginKind::Level, None, "the level argument {ℓ} of `f`"),
            (OriginKind::Level, None, "the level argument {ℓ} of `f`"),
            (OriginKind::Placeholder, None, "`_`"),
            (OriginKind::Placeholder, None, describe),
            (OriginKind::Projected, Some("?0"), &holds),
            (OriginKind::Projected, Some("?0"), &mono),
            )
            )
            ),
            ),
            );
            );
            .collect(),
            .collect(),
            .find_map(|o| o.decided_by.first())
            .map(|(edit, at, slot)| Edit {
            .map(|rhs| {
            .replace("?ℓ1", "?ℓ")
            .replace("?ℓ2", "?ℓ"),
            .unwrap_or_else(|| panic!("{level}: no edit for the level"));
            // (each its own edit, so that none is a repeat)
            assert!(
            assert_eq!(
            assert_eq!(told(name), (Status::HasHoles, vec![by_signature]));
            at,
            binder: None,
            check_file_with(
            check_file_with(&text, CheckOptions::on(stack))
            d.goals.is_empty() && d.obligations.is_empty() && d.errors.is_empty(),
            d.name == "spare"
            decided(&whole(put(&tight))),
            describe: describe.into(),
            edit,
            edit,
            false,
            format!("{before}{words}{after}")
            from: from.map(str::to_string),
            head: None,
            id,
            id,
            id,
            kind,
            let (before, after) = (&src[..edit.at.start as usize], &src[edit.at.end as usize..]);
            let d = decl(&c, name);
            let notes: Vec<&str> = (d.notes.iter())
            let open = |kind: OriginKind| d.obligations.iter().any(|o| o.origin.kind == kind);
            level == "ℓ",
            None,
            None,
            None,
            None,
            None,
            origin,
            s,
            s,
            site: span,
            slot,
            Some(
            Some(
            Some(("f { ▢ }", Span::new(at, at + 1), "Level")),
            Some(("▢", s, "R")),
            Some(("▢", Span::new(30, 31), "ℕ")),
            Some((&edit, s, slot)),
            Some((&format!("f {{ ▢ }} {id}"), s, "Level")),
            Span::new(0, 1),
            Span::new(10, 12),
            Span::new(20, 22),
            Span::new(30, 31),
            Span::new(at, at + 1),
            Status::HasHoles,
            Status::Rejected,
            Status::Unsolved,
            told("bG"),
            tried,
            vec![(at("B"), "not admitted, with its `mutual` block: see `A`")]
            vec![(at("E"), "not admitted, with its `mutual` block: see `C`")]
            vec![(at("I"), "refused with its `mutual` block: see `H`")]
            })
            })
         abbrev const : {A B : Type 0} → A → B → A\nconst a b = a\n\n\
         abbrev l : ℕ\nl = const zero rfl\n\n\
         abbrev l2 : ℕ\nl2 = const zero (rfl {a = zero})\n\n\
         abbrev l3 : ℕ\nl3 = const zero (rfl {A = ℕ})\n",
         abbrev rfl : {A : Type 0} {a : A} → Path A a a\nrfl = λ {a} i. a\n\n\
         decided by the same edit as ?0, above; what is written must also have the type `F c`\n"
         F:15:9: unsolved ?ℓ in `spare`: the level argument {ℓ} of `length` was not determined\n  \
         form : ℕ → ℕ\nunfolding V\nform a = (λ (f : ℕ → ℕ). a) (λ b. let y : ℕ = _ in b)\n",
         line : (a : ℕ) → V a → ℕ\n  unfolding two\n  line a v = let y : V a = _ in a\n\n\
         mutual\n  data C : Type 0 where\n    c0 : C\n    c1 : ? → C\n  data E : Type 0 where\n    e0 : C → E\n\n\
         mutual\n  data H : Type 0 where\n    h0 : zero → H\n  data I : Type 0 where\n    i0 : H → I\n",
         note: level arguments are written all or none, in braces after `length`, in the order of its level parameters; `ℓ` is the one undetermined here\n  \
         t : (a : ℕ) → ℕ\nt a = let p : Id {0} ℕ (app (λ x. _) (suc a)) a = refl in zero\n",
         to decide it, write: a term of type `ℕ` in place of `_`\n  \
         to decide it, write: length { ▢ } with ▢ : Level\n  \
         to decide it, write: length {A = ▢} with ▢ : Type ?ℓ\n  \
         tried: `?0 a (suc a)` ≟ `a`: the metavariable is applied to something other than distinct variables\n"
         try the edit for ?0, above, first: what it asks for has the type `Type ?ℓ`, so what is written there may decide this too\n  \
         {x}F : F → ℕ\n  {x}F nil = {nil}\n  {x}F (cons t g) = {x}G g\n  \
         {x}G : G → ℕ\n  {x}G stop = zero\n  {x}G (more f) = {x}F f\n\n"
         ⊢ ?0 : Type ?ℓ\n\
         ⊢ ?0 : ℕ → ℕ → ℕ  (as a function of the variables in scope there)\n  \
         ⊢ ?ℓ : Level\n"
        ", whose type antt has not confirmed"
        "abbrev app : (ℕ → ℕ) → ℕ → ℕ\napp f n = f n\n\n\
        "abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
        "F: unsolved ?1 in `h`: `_` was not determined\n  \
        "F: unsolved ?4 in `t`: a term whose type antt has not confirmed was not determined"
        "F: unsolved ?4 in `t`: the term `x`, whose type antt has not confirmed, was not determined"
        "F:15:9: unsolved ?0 in `spare`: the implicit argument {A} of `length` was not determined\n  \
        "F:18:35: unsolved ?0 in `t`: `_` was not determined\n  \
        "mutual\n  data A : Type 0 where\n    a0 : A\n    a1 : List _ → A\n  data B : Type 0 where\n    b0 : A → B\n\n\
        "mutual\n  {x}T : T → ℕ\n  {x}T leaf = {leaf}\n  {x}T (node f) = {x}F f\n  \
        "spare : ℕ\nspare = length []\n\nnone : ℕ\nnone = length {A = ℕ} []\n",
        "t : (j : 𝕀) → (ℕ → Type 0) → ℕ\nt j P = let x : P (hcom 0 1 _ [ j = 1 ↦ k. _ ]) = ?h in zero\n",
        "two : ℕ\ntwo = suc (suc zero)\n\nmod _ (k : ℕ) where\n  V : ℕ → Type 0\n  V n = Id {0} ℕ k n\n\n  \
        "{said}"
        "{SORTS}{}{}{}",
        "{SORTS}{}{}{}{}",
        "{text}"
        "{text}"
        "{}",
        "{}",
        (
        (
        (
        ("form", "ℕ → ℕ → ℕ"),
        ("line", "(k : ℕ) → (a : ℕ) → V a → V a"),
        (c.decls.iter()).any(|d| {
        (c.decls.iter().filter(|d| has(d)).map(|d| &*d.name)).collect()
        (d.status, notes)
        )
        )
        )
        )
        )
        )
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        .collect();
        .collect();
        .find(|d| d.name == name)
        .iter()
        .map(|b| b.lines().find(|l| l.starts_with("  try ")))
        .map(|b| b.lines().nth(1).expect("a second line").to_string())
        .unwrap_or_else(|| panic!("no declaration `{name}`"))
        // (from the 30th on at another place; the 7th has a `tried:` line)
        [
        [
        [
        [
        [Span::new(10, 12), Span::new(20, 22), Span::new(30, 31)]
        ]
        ]
        ]
        ],
        antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)))
        antt_terms::with_large_stack(move |stack| {
        asked.borrow_mut().push(span);
        asked.into_inner(),
        assert!(
        assert!(!decided(&c), "{level}");
        assert!(decided(&whole(put(&filled))), "{level}: {filled}");
        assert!(edits.contains(&edit), "{body}: {edits:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(decl(&c, name).obligations[0].ty.glued, ty);
        assert_eq!(edit.edit, "length { ▢ }");
        block("a", "zero", noted)
        block("b", "?", "length []")
        block("h", "?", "zero"),
        block("h", "?", noted),
        block("n", noted, "leaf"),
        block("r", "?", "leaf"),
        block("u", "length []", "zero"),
        blocks,
        blocks[0].lines().next().expect("a line").to_string()
        blocks[5]
        blocks[5]
        constraints: (tried.iter())
        crate::report::NOT_CONFIRMED,
        decided_by: (edit.iter())
        false,
        false,
        false,
        false,
        false,
        false,
        first_line("a term whose type antt has not confirmed"),
        first_line("the term `x`, whose type antt has not confirmed"),
        for name in ["hF", "hG"] {
        for name in ["uF", "uG"] {
        format!("F:{l}:{c}")
        format!("F@0: unsolved {which} in all: decided by the same edit as ?1, above\n")
        format!("F@{}", span.start)
        hints,
        id: id.into(),
        implicit("?2", "A", "Type ?ℓ10"),
        implicit("?3", "a", "?2"),
        implicit("?5", "k", "ℕ"),
        implicit("?6", "H", "F (dbl ?5)"),
        let (_, c) = check(&text, allow_holes);
        let (at, tried) = (Span::new(k / 30, 40), &["a"][..usize::from(k == 7)]);
        let (l, c) = lines.line_col(src, span.start);
        let (src, c) = check(
        let blocks = obligations_text("t", &[o], |_| "F".into());
        let by_signature = if allow_holes {
        let c = antt_terms::with_large_stack(move |stack| {
        let d = decl(&c, name);
        let describe = format!("the `.f{k}` component of `_`");
        let describe = format!("the implicit argument {{{binder}}} of `f`");
        let edit = (edits.filter(|o| o.origin.kind == OriginKind::Level))
        let edit = format!("f {{{binder} = ▢}}");
        let edits = decl(&c, "spare").obligations.iter();
        let edits = Vec::from_iter(open.flat_map(|o| &o.decided_by).map(|it| &*it.edit));
        let filled = edit.edit.replace('▢', level);
        let mut o = obligation(
        let notes: Vec<(Span, &str)> = d.notes.iter().map(|(at, n)| (*at, n.as_str())).collect();
        let o = obligation(
        let open = c.decls.iter().flat_map(|d| &d.obligations);
        let open = Vec::from_iter((1..=n).map(part));
        let origin = (OriginKind::Placeholder, None, "`_`");
        let origin = (OriginKind::Projected, Some("?0"), describe.as_str());
        let put = |words: &str| {
        let src = src.clone();
        let text = format!("{pre}t : N\nt = {body}\n");
        let tight = filled.replace("{ ", "{").replace(" }", "}");
        let told = |name: &str| {
        level("?ℓ0", 5, "n"),
        level("?ℓ1"),
        level("?ℓ1", 9, "n"),
        level("?ℓ10"),
        level("?ℓ2", 5, "m"),
        level("?ℓ3", 5, "n"),
        lines[..3],
        lines[1].starts_with("  try the edit for ?2, above, first: "),
        lines[2], "  to decide it, write: f { ▢ } ?ℓ10 with ▢ : Level",
        note: None,
        o
        o.note = Some(note.into());
        obligation(
        obligation(
        obligation(
        obligation(
        obligation(
        obligation(
        obligation(id, at, origin, ty, Some(("▢", at, ty)), &[])
        obligations_text("g", &open, |at| format!("F@{}", at.start))
        origin: Origin {
        printed(&src, &c, "spare")
        printed(&src, &c, "t"),
        said.ends_with("a term of type `V a` in place of `_`\n"),
        second_lines,
        span,
        text.contains("\n  to decide it, write: (rfl {a = ▢}) with ▢ : ?0\n"),
        told("B"),
        told("E"),
        told("I"),
        told[1],
        ty: Shown::text(ty),
        |field: &str| format!("the `.{field}` component of the implicit argument {{R}} of `f`");
        }
        }
        } else {
        })
        })
        });
        },
        };
        };
        };
    (c.decls.iter())
    (kind, from, describe): (OriginKind, Option<&str>, &str),
    (src, checked)
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .concat()
    // (it stands before the obligation's own edit)
    // (nothing was tried, so the text leaves that type out)
    // (the level is decided, and nothing is wrong but that `{A}` is still open)
    // (what a tactic says inside a probe)
    ] {
    ];
    ];
    ];
    assert!(
    assert!(
    assert!(
    assert!(inside(decl(&c, "pF")), "{:?}", decl(&c, "pF").notes);
    assert!(obligations_text("--g", &[], |_| unreachable!("no obligation, no place")).is_empty());
    assert!(said.contains("⊢ ?0 : ℕ → Type 0  (as a"), "{said}");
    assert!(text.contains(": it holds only on a face (a "), "{text}");
    assert!(told[2].ends_with("as ?0, above\n"), "{told:?}");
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
    assert_eq!(blocks(31).len(), 6);
    assert_eq!(blocks(31)[3], shared("?4, …, ?29 in `g`, 26") + tried);
    assert_eq!(blocks(4).len(), 4);
    assert_eq!(blocks(5)[3..], [shared("?4, ?5 in `g`, 2")]);
    assert_eq!(decl(&c, "A").status, Status::Unsolved);
    assert_eq!(decl(&c, "C").status, Status::HasHoles);
    assert_eq!(decl(&c, "H").status, Status::Rejected);
    assert_eq!(decl(&c, "l2").status, Status::Admitted);
    assert_eq!(decl(&c, "l3").status, Status::Unsolved);
    assert_eq!(decl(&c, "none").status, Status::Admitted);
    assert_eq!(decl(&c, "spare").status, Status::Unsolved);
    assert_eq!(text.matches("  try the edit for ").count(), 1, "{text}");
    assert_eq!(with(&inside), ["nT", "hF", "aF"]);
    assert_eq!(with(&|d| !d.errors.is_empty()), ["rF", "nF"]);
    assert_eq!(with(&|d| !d.goals.is_empty()), ["rT", "hT"]);
    cons : T → G → F
    ConstraintKind, ConstraintRef, Edit, Obligation, Origin, OriginKind, Shown, Stuck,
    edit: Option<(&str, Span, &str)>,
    for (body, edit) in [("ap k", "(k {A = ▢})"), ("ap (k)", "k {A = ▢}")] {
    for (name, ty) in [
    for allow_holes in [false, true] {
    for level in ["ℓ", "-ℓ", "!ℓ", "-", "!"] {
    format!(
    id: &str,
    leaf : T
    let (_, c) = check(
    let (_, c) = check(&format!("{SORTS}{idle}{}", block("p", "zero", probe)), true);
    let (_, c) = check(&text, true);
    let (holds, mono) = (part("holds-prop"), part("mono"));
    let (src, c) = check(
    let (src, c) = check(
    let (src, c) = check(
    let (src, c) = check(
    let (src, c) = check(
    let (src, c) = check(text, false);
    let asked: RefCell<Vec<Span>> = RefCell::new(Vec::new());
    let at = Span::new(30, 31);
    let at = |name: &str| decl(&c, name).span;
    let blank = |id, ty| {
    let blocks = obligations_text("--g", &open, |span| {
    let blocks = obligations_text("g", &open, |_| "F".into());
    let blocks = |n: usize| {
    let checked = {
    let d = decl(c, name);
    let decided = |c: &Checked| {
    let edit = Some(("f {R = ▢}", Span::new(10, 11), "Rel"));
    let first_line = |describe: &str| {
    let hints: Vec<Option<&str>> = (blocks.iter())
    let idle = "idle : Path ℕ zero zero\nidle = λ i. zero\n\n";
    let implicit = |id: &str, binder: &str, slot: &str| {
    let inside = |d: &DeclReport| d.notes.iter().any(|(at, _)| *at != d.span);
    let level = |id: &str, at: usize, note: &str| {
    let level = |id: &str| {
    let lines = LineMap::new(src);
    let lines: Vec<&str> = blocks[5].lines().collect();
    let lines: Vec<&str> = text.lines().collect();
    let noted = "let n : ℕ = zero in let m : ℕ = assumption in m";
    let open = [
    let open = [
    let open = [
    let open = [blank("?0", "F b"), blank("?1", "F c"), blank("?2", "F ?3")];
    let part =
    let part = |k: usize| {
    let pre = "data N : Type 0 where\n  z : N\n\nk : {A : Type 0} → (A → A) → N\nk f = z\n\nap : {B : Type 0} → (B → N) → N\nap f = z\n\n";
    let probe = "let p : Path ℕ zero zero = {! search idle !} in zero";
    let s = Span::new(0, 1);
    let s = Span::new(0, 1);
    let said = printed(&src, &c, "line");
    let said = printed(&src, &c, "t");
    let second_lines: Vec<String> = obligations_text("g", &open, |_| "F".into())
    let shared = |which: &str| {
    let src = format!("{PRE}{text}");
    let text = "t : ℕ → ℕ\nt x = let y : Type 0 = _ in let z : y = _ in x\n";
    let text = format!(
    let text = format!(
    let text = printed(&src, &c, "l");
    let text = printed(&src, &c, "t");
    let told = obligations_text("h", &open, |_| "F".to_string());
    let told = |name: &str| {
    let tried = "  tried: `?7` ≟ `a`: both sides are undetermined\n";
    let whole = |src: String| {
    let with = |has: &dyn Fn(&DeclReport) -> bool| -> Vec<&str> {
    more : F → G
    nil : F
    node : F → T
    Obligation {
    obligations_text(&d.name, &d.obligations, |span| {
    obligations_text,
    span: Span,
    stop : G
    tried: &[&str],
    ty: &str,
    }
    }
    }
    }
    }
    })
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
  [] : List A
  data F : Type 0 where
  data G : Type 0 where
  data T : Type 0 where
  suc : ℕ → ℕ
  zero : ℕ
  ◌∷◌ : A → List A → List A
";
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
) -> Obligation {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `report::obligations_text`: what `antt check` prints for the obligations of one declaration (an
//! implicit argument, a level or a `_` that nothing determined), and what a program that hosts antt
//! note on a member of a `mutual` block that is withheld for what another member leaves open.
//! prints for them too. First on obligations made by hand, then on what real texts leave. With them, the
/// `length []` leaves the type and its universe's level open. Writing the type decides both, and the
/// `rfl`'s `{a}` has `{A}` for its type: writing `{a = zero}` decides both, and `{A}`'s block says that it
/// A `_` in a clause that covers two cases is one edit, at two types.
/// A `mutual` block of three functions, `xT`, `xF` and `xG`, with the given bodies for `leaf` and `nil`.
/// A description that ends in a clause set off by a comma closes it with one before the verb.
/// A goal or a note is listed with the member in whose text it stands, whatever becomes of the block.
/// A member of a `mutual` block with nothing open of its own shares the block's status, and a note at
/// A string for each obligation, in order. The place is asked for once for each, with its own span. The
/// after the brace, and `{-` opens a comment and `{!` a probe, so a space keeps the two apart. The edit is taken as it is
/// An edit of a name that is an argument stands in brackets, or its braces would go to the function before it.
/// An edit whose type shows a metavariable applied keeps the line that explains it.
/// An obligation `id` at `span`, with one edit or none (its words, its place, the type of what it
/// asks for) and an equation `id ≟ rhs` for each of `tried`.
/// declaration's name is written as a term writes it. Two parts of one argument: the edit is said with
/// function: the line says why the two differ.
/// In a `mutual` block of data declarations the first member carries all that is said of the block. The
/// its name says which member holds what is open: a hole, something undetermined, or both.
/// level's block says that it may.
/// may. Writing `{A = ℕ}` leaves `{a}` open.
/// Of four or more later parts at one place, all but two share a string, with their `tried:` lines.
/// offered, filled in, and put into the text at the place that it names. Then the level is decided and nothing is refused. The control: without
/// others share its status, and a note at the name of each points at it.
/// stands deeper in that type, and `Type ?ℓ10` is not the universe at `?ℓ1`.
/// The blocks of `name`, joined, with places as `antt check` writes them for a file `F`.
/// The edit that antt offers for a level is read back whatever level is written into its slot, one named `-ℓ` or `!ℓ` too. The slot stands right
/// the first, and the second points at it and keeps its own `tried:` line.
/// The same words at ANOTHER place are another edit, and so are the same words under another note.
/// the spaces the same text is not read so.
/// Under binders the metavariable's own type is a function type, and what is to be written is not a
/// universe, a line says that the other edit may decide both, above or below. Not where this one
/// What fixes a blank on a face alone is told so.
/// What is unfolded at the blank is no binder of its type: no text writes `[ Υ two ] →`.
/// Where what another obligation's edit asks for has this one for its type, or for the level of its
const PRE: &str = "\
const SORTS: &str = "\
data List {ℓ} (A : Type ℓ) : Type ℓ where
data ℕ : Type 0 where
fn a_blank_that_is_fixed_on_a_face() {
fn a_blank_under_binders() {
fn a_blank_whose_type_is_a_blank() {
fn a_blanks_type_leaves_out_what_is_unfolded() {
fn a_block_for_each_with_its_own_place_and_an_edit_is_said_once() {
fn a_goal_or_a_note_is_its_own_members() {
fn a_member_withheld_with_its_block_is_told_where_to_look() {
fn a_sort_withheld_or_refused_with_its_block_is_told_where_to_look() {
fn an_edit_of_an_argument_stands_in_brackets() {
fn an_edit_that_asks_for_something_of_this_type_is_pointed_at() {
fn an_omitted_term_and_its_type() {
fn an_omitted_type_and_its_level() {
fn block(x: &str, leaf: &str, nil: &str) -> String {
fn check(text: &str, allow_holes: bool) -> (String, Checked) {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn many_parts_of_one_argument_share_a_line() {
fn obligation(
fn printed(src: &str, c: &Checked, name: &str) -> String {
fn the_clause_of_a_term_that_waits_is_closed_by_a_comma() {
fn the_edit_for_a_level_is_read_back_whatever_is_written_into_it() {
fn the_same_edit_at_another_type_says_so() {
fn the_same_words_elsewhere_or_under_another_note_are_another_edit() {
infixr 5 ◌∷◌
length (a ∷ l) = suc (length l)
length [] = zero
length {ℓ} : {A : Type ℓ} → List A → ℕ
mutual
use crate::report::{
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use crate::span::{LineMap, Span};
use std::cell::RefCell;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
};
