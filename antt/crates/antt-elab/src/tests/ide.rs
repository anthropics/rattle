// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The surface front end as the language server sees it (`ide`; `docs/tooling.md`): tokens
//! colored by the resolution table — operator parts included — go-to-definition and hover from
//! it plus the elaborated type at the use, syntax errors and per-declaration elaboration errors
//! and goals as diagnostics, the formatter behind `format`.

/// The front end, with no stack check: these texts are small.
fn surface() -> crate::ide::Surface {
    crate::ide::Surface::on_stack(antt_terms::StackBudget::UNLIMITED)
}

/// The front end's analysis, on the kernel's large stack (it elaborates through the kernel).
fn analyze(src: &str) -> crate::ide::SurfaceAnalysis {
    let src = src.to_string();
    super::with_large_stack(move |_| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        crate::ide::analyze_path(super::scratch_path(), &src, unlimited, None)
    })
}
use antt_ide::{Analysis, DefSite, FrontEnd, ReadFile, Span, TokenKind};

/// Self-contained: every name it uses it declares, so it scope-checks with nothing imported.
const SRC: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero  + n = n
suc m + n = suc (m + n)

abbrev [[◌]] : ℕ → ℕ
[[ n ]] = suc n

abbrev double : (k : ℕ)   -- the argument
  → ℕ
double k = [[ k + k ]]

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} (a : A) → Path {ℓ} A a a
refl a = λ i. a

abbrev transp {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → A 1
transp A a = coe 0 1 (j. A j) a

abbrev last : ℕ → ℕ → ℕ
last x y = go x y where
  go : ℕ → ℕ → ℕ
  go a b = b

abbrev hole : ℕ
hole = ?todo
";

/// Byte offset of `sub` inside the first occurrence of `ctx`: a readable way to point at one
/// token among many spelled alike.
fn off(src: &str, ctx: &str, sub: &str) -> u32 {
    let c = src.find(ctx).unwrap_or_else(|| panic!("no {ctx:?}"));
    (c + ctx
        .find(sub)
        .unwrap_or_else(|| panic!("no {sub:?} in {ctx:?}"))) as u32
}

fn span(src: &str, ctx: &str, sub: &str) -> Span {
    let s = off(src, ctx, sub);
    Span {
        start: s,
        end: s + sub.len() as u32,
    }
}

/// The token kind at exactly that span.
fn kind(a: &dyn Analysis, src: &str, ctx: &str, sub: &str) -> Option<TokenKind> {
    let s = span(src, ctx, sub);
    a.tokens().into_iter().find(|t| t.span == s).map(|t| t.kind)
}

/// Syntax-side diagnostics (lexical, layout, parse — which stop the file — and scope, which
/// rejects one group) — as opposed to a declaration's elaboration errors and goals.
fn syntax_diagnostics(a: &dyn Analysis) -> Vec<antt_ide::Diagnostic> {
    a.diagnostics()
        .into_iter()
        .filter(|d| matches!(d.kind.as_str(), "Lexical" | "Layout" | "Parse" | "Scope"))
        .collect()
}

/// A file that no project file governs is not checked. The editor shows the one error at the
/// file's top, and the text keeps what color the lexer alone gives it: its comments, and each token's lexical color,
/// which a program that lexes the text itself gets from [`crate::ide::lexical_kind`].
#[test]
fn a_file_that_is_no_module_is_one_diagnostic_and_keeps_its_tokens() {
    let a = super::with_large_stack(move |_| {
        // (a folder of this test's own, with no project file in it; none stands above the temporary folder either, or
        // the first assertion fails)
        let dir = std::env::temp_dir().join(format!("antt-ide-no-module-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a folder");
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let a = crate::ide::analyze_path(&dir.join("T.antt"), SRC, unlimited, None);
        let _ = std::fs::remove_dir_all(&dir);
        a
    });
    let diagnostics = a.diagnostics();
    let [only] = diagnostics.as_slice() else {
        panic!("{diagnostics:?}")
    };
    assert_eq!(only.kind, "NoModule");
    assert_eq!(only.span.start, 0);
    assert!(only.message.contains("has no project file"), "{only:?}");
    assert_eq!(kind(&a, SRC, "data ℕ", "data"), Some(TokenKind::Keyword));
    let listed: Vec<(Span, TokenKind)> = (a.tokens().into_iter())
        .filter(|t| t.kind != TokenKind::Comment)
        .map(|t| (t.span, t.kind))
        .collect();
    let lexed: Vec<(Span, TokenKind)> = (crate::token::lex(SRC).expect("lexes").toks.iter())
        .filter_map(|t| Some((t.span.into(), crate::ide::lexical_kind(t.kind)?)))
        .collect();
    assert_eq!(listed, lexed);
    for kind in [TokenKind::Keyword, TokenKind::Number, TokenKind::Hole] {
        assert!(lexed.iter().any(|(_, k)| *k == kind), "{kind:?}");
    }
    // (a name has no color of its own, nor has punctuation)
    let colored =
        |what: &str| (lexed.iter()).any(|(at, _)| &SRC[at.start as usize..at.end as usize] == what);
    for what in ["ℕ", "(", "="] {
        assert!(!colored(what), "{what}");
    }
}

#[test]
fn a_clean_file_has_no_syntax_diagnostics_and_is_claimed() {
    let a = analyze(SRC);
    // (SRC defines `◌+◌` by clauses and uses a `where` block, which this version's elaborator
    // reports as not yet supported — those are declaration diagnostics, not syntax ones)
    assert_eq!(syntax_diagnostics(&a), vec![]);
    assert!(surface().handles("x.antt", SRC));
    assert!(!surface().handles("x.core.antt", SRC));
    assert!(
        surface().handles("x.antt", "-- expect: accept\ndef x : U0 := U0"),
        "a plain .antt is surface whatever its first line"
    );
    assert!(!surface().handles("x.txt", SRC));
}

/// A hover's type holds what a `where` function computes to. A build with debug assertions holds that print to a fresh one.
#[test]
fn a_hover_over_a_call_of_a_where_function_draws_no_diagnostic() {
    let src = "data E : Type 0 where\n\nt : (A : Type 0) (f : E → A) (x : E) → A\nt A f x = same x 0\n  where\n    any : E → A\n    any y = elim y [ ]\n\n    same : (y : E) → Path A (any y) (f y)\n    same y i = let p : Path A (any y) (f y) = elim y [ ] in p i\n";
    let said = Vec::from_iter(analyze(src).diagnostics().into_iter().map(|it| it.message));
    assert_eq!(said, [""; 0]);
}

/// An error whose message ends by saying where each `?N` it shows came from gives the editor
/// those places too (`Diagnostic::related`, LSP's relatedInformation), and one whose message
/// shows none gives none.
#[test]
fn a_diagnostic_carries_the_places_its_message_speaks_of() {
    let src = "data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bool : Type 0 where
  true : Bool

data Pair (A B : Type 0) : Type 0 where
  pair : A → B → Pair A B

abbrev apply : {A B : Type 0} → (A → B) → A → B
apply f a = f a

abbrev shown : Pair Bool ℕ → ℕ
shown p = apply p zero

abbrev plain : ℕ
plain = true

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil : Vec A zero
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev len : (n : ℕ) → Vec ℕ n → ℕ
len n v = n

abbrev k3 : ℕ → ℕ → ℕ → ℕ
k3 a b c = a

abbrev one : Vec ℕ (suc zero)
one = vcons zero vnil

abbrev two : Vec ℕ (suc (suc zero))
two = vcons zero one

abbrev decided : ℕ
decided = let c : ℕ = _ in k3 (len c one) (len c two) zero

abbrev probed : ℕ
probed = let c : ℕ = _ in k3 (len c one) {! len c two !} zero
";
    let a = analyze(src);
    let errors: Vec<antt_ide::Diagnostic> = a
        .diagnostics()
        .into_iter()
        .filter(|d| d.severity == antt_ide::Severity::Error)
        .collect();
    let of = |ctx: &str| {
        let s = off(src, ctx, ctx);
        (errors.iter())
            .find(|d| d.span.start >= s && d.span.end <= s + ctx.len() as u32)
            .unwrap_or_else(|| panic!("no error inside {ctx:?}: {errors:?}"))
    };
    let shown = of("shown p = apply p zero");
    assert_eq!(shown.kind, "TypeMismatch");
    assert_eq!(shown.related.len(), 2, "{shown:?}");
    // (both `?N` are implicit arguments of this `apply`: each place is the application they
    // were inserted for, `apply p`, with words that read alone)
    let at_apply = span(src, "shown p = apply p zero", "apply p");
    assert_eq!(
        shown.related,
        vec![
            antt_ide::RelatedPlace {
                span: at_apply,
                message: "`?0` is the implicit argument {A} of `apply`, introduced here".into(),
            },
            antt_ide::RelatedPlace {
                span: at_apply,
                message: "`?1` is the implicit argument {B} of `apply`, introduced here".into(),
            },
        ]
    );
    assert!(
        shown.message.contains("(introduced at 15:11)"),
        "{}",
        shown.message
    );
    assert_eq!(of("plain = true").related, vec![]);
    // a written `_` whose decided value the message shows: the `_` and the text that decided it
    let decided = of("decided = let c : ℕ = _ in k3 (len c one) (len c two) zero");
    assert_eq!(
        decided.related,
        vec![
            antt_ide::RelatedPlace {
                span: span(src, "decided = let c : ℕ = _", "_"),
                message: "this `_` was given the value the message shows".into(),
            },
            antt_ide::RelatedPlace {
                span: span(src, "decided = let c : ℕ = _ in k3 (len c one", "one"),
                message: "checking this text decided the value of a `_` the message shows".into(),
            },
        ]
    );
    // a filled hole whose contents do not fit: its goal lists the same places
    let goal = a
        .diagnostics()
        .into_iter()
        .find(|d| d.kind == "Goal")
        .expect("the hole's goal");
    assert!(goal.message.contains("does not fit"), "{}", goal.message);
    assert_eq!(
        goal.related,
        vec![
            antt_ide::RelatedPlace {
                span: span(src, "probed = let c : ℕ = _", "_"),
                message: "this `_` was given the value the message shows".into(),
            },
            antt_ide::RelatedPlace {
                span: span(src, "probed = let c : ℕ = _ in k3 (len c one", "one"),
                message: "checking this text decided the value of a `_` the message shows".into(),
            },
        ]
    );
}

#[test]
fn tokens_are_colored_by_resolution() {
    let a = analyze(SRC);
    let k = |ctx, sub| kind(&a, SRC, ctx, sub);
    // declarations color as what they declare; uses as what they resolve to
    assert_eq!(k("data ℕ", "ℕ"), Some(TokenKind::DataType));
    assert_eq!(k("suc  : ℕ → ℕ", "ℕ"), Some(TokenKind::DataType));
    assert_eq!(k("zero : ℕ", "zero"), Some(TokenKind::Constructor));
    assert_eq!(k("zero  + n = n", "zero"), Some(TokenKind::Constructor));
    assert_eq!(k("◌+◌ : ℕ", "◌+◌"), Some(TokenKind::Definition));
    assert_eq!(k("infixl 6 ◌+◌", "◌+◌"), None); // a fixity line names, it does not resolve
    assert_eq!(k("double :", "double"), Some(TokenKind::Definition));
    assert_eq!(k("go x y", "go"), Some(TokenKind::Definition)); // a where-bound function's use …
    assert_eq!(k("go : ℕ", "go"), Some(TokenKind::Definition)); // … and its signature
    // every piece of a mixfix application is an operator part — `[[ k + k ]]` — and so are the
    // parts of an operator-form left-hand side — `suc m + n`, `[[ n ]]`
    assert_eq!(k("[[ k + k ]]", "[["), Some(TokenKind::OperatorPart));
    assert_eq!(k("[[ k + k ]]", "]]"), Some(TokenKind::OperatorPart));
    assert_eq!(k("[[ k + k ]]", "+"), Some(TokenKind::OperatorPart));
    assert_eq!(k("suc m + n =", "+"), Some(TokenKind::OperatorPart));
    assert_eq!(k("[[ n ]] =", "[["), Some(TokenKind::OperatorPart));
    // binders where bound, variables where used; dimensions and levels told apart
    assert_eq!(k("(k : ℕ)", "k"), Some(TokenKind::Binder));
    assert_eq!(k("double k =", "k"), Some(TokenKind::Binder)); // a pattern variable
    assert_eq!(k("[[ k + k ]]", "k"), Some(TokenKind::Variable));
    assert_eq!(k("(i : 𝕀)", "i"), Some(TokenKind::Dimension));
    assert_eq!(k("i = 0 ↦ a", "i"), Some(TokenKind::Dimension));
    assert_eq!(k("(j. A j)", "j"), Some(TokenKind::Dimension));
    assert_eq!(k("A j)", "j"), Some(TokenKind::Dimension));
    assert_eq!(k("λ i. a", "i"), Some(TokenKind::Binder)); // a λ's sort is the elaborator's to say
    assert_eq!(k("(A : Type ℓ)", "ℓ"), Some(TokenKind::Level));
    assert_eq!(k("Path {ℓ} :", "ℓ"), Some(TokenKind::Level));
    assert_eq!(k("(i : 𝕀)", "𝕀"), Some(TokenKind::Dimension));
    // the lexer's kinds
    assert_eq!(k("data ℕ", "data"), Some(TokenKind::Keyword));
    assert_eq!(k("λ i. a", "λ"), Some(TokenKind::Keyword));
    assert_eq!(k("Type 0", "0"), Some(TokenKind::Number));
    assert_eq!(k("= ?todo", "?todo"), Some(TokenKind::Hole));
    assert_eq!(
        k("(k : ℕ)   -- the argument", "-- the argument"),
        Some(TokenKind::Comment)
    );
    assert_eq!(k("(k : ℕ)", "("), None);
    assert_eq!(k("(k : ℕ)", ":"), None); // structural punctuation is the grammar's
    assert_eq!(k("i = 0 ↦ a", "="), None);
    // in source order and disjoint, as the server requires
    let ts = a.tokens();
    assert!(
        ts.windows(2).all(|w| w[0].span.end <= w[1].span.start),
        "{ts:?}"
    );
}

/// A set's name has a kind of its own where `ruleset` declares it and where it is named: here, in another set's list
/// and in a call's. Hover shows the declaration as written, since a set has no type, and the name leads to the
/// declaration. A member keeps its kind.
#[test]
fn the_name_of_a_set_of_lemmas_is_no_definition() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

same : ℕ → ℕ
same n = n

same-is : (n : ℕ) → same n ≡ n
unfolding same
same-is n = refl

ruleset One = same-is

ruleset Two = (One, same-is)

used : (n : ℕ) → same n ≡ n
used n = simp Two refl
";
    let a = analyze(src);
    let k = |ctx, sub| kind(&a, src, ctx, sub);
    assert_eq!(k("ruleset One", "One"), Some(TokenKind::Ruleset));
    assert_eq!(k("(One, same-is)", "One"), Some(TokenKind::Ruleset));
    assert_eq!(k("(One, same-is)", "same-is"), Some(TokenKind::Definition));
    assert_eq!(k("simp Two refl", "Two"), Some(TokenKind::Ruleset));
    let at = off(src, "simp Two refl", "Two");
    assert_eq!(
        a.hover(at).map(|h| h.declared).as_deref(),
        Some("ruleset Two = (One, same-is)")
    );
    assert_eq!(
        a.definition(at),
        vec![DefSite::ThisFile(span(src, "ruleset Two", "Two"))]
    );
}

#[test]
fn definition_from_every_part_of_a_mixfix_application() {
    let a = analyze(SRC);
    // the one site, or none; several would be an overloaded constructor (tested below)
    let def = |ctx, sub| match a.definition(off(SRC, ctx, sub)).as_slice() {
        [DefSite::ThisFile(s)] => Some(*s),
        [] => None,
        other => panic!("{ctx}: {other:?}"),
    };
    let brackets = span(SRC, "[[◌]] :", "[[◌]]");
    // Where [[◌]] is defined and [[ t ]] written, hovering either [[ or ]]
    // shows the type, and likewise go to definition — both parts of `[[ k + k ]]`, and the `+` between
    assert_eq!(def("[[ k + k ]]", "[["), Some(brackets));
    assert_eq!(def("[[ k + k ]]", "]]"), Some(brackets));
    assert_eq!(def("[[ k + k ]]", "+"), Some(span(SRC, "◌+◌ :", "◌+◌"))); // not the fixity line
    // the caret just past a name still counts as on it: right after the second `k`
    assert_eq!(
        a.definition(off(SRC, "[[ k + k ]]", " ]]")),
        vec![DefSite::ThisFile(span(SRC, "double k =", "k"))]
    );
    // a pattern variable's use goes to the pattern; a where function's use to its signature
    assert_eq!(def("[[ k + k ]]", "k"), Some(span(SRC, "double k =", "k")));
    assert_eq!(def("go x y", "go"), Some(span(SRC, "go : ℕ", "go")));
    assert_eq!(def("go x y", "y"), Some(span(SRC, "last x y", "y")));
    // a constructor in a pattern goes to the constructor; a declaration site answers with itself
    assert_eq!(def("suc m + n", "suc"), Some(span(SRC, "suc  : ℕ", "suc")));
    assert_eq!(
        def("double :", "double"),
        Some(span(SRC, "double :", "double"))
    );
    // a dimension, a level
    assert_eq!(def("A j)", "j"), Some(span(SRC, "(j.", "j")));
    assert_eq!(def("(A : Type ℓ)", "ℓ"), Some(span(SRC, "Path {ℓ} :", "ℓ")));
    // punctuation and keywords have no definition; nor has a hole, whose row is itself
    assert_eq!(def("i = 0 ↦ a", "↦"), None);
    assert_eq!(def("data ℕ", "data"), None);
    assert_eq!(def("= ?todo", "?todo"), None);
}

/// A constructor name shared by two data types has one resolution row per candidate until the
/// elaborator picks one: go-to-definition offers both, hover shows both signatures.
#[test]
fn an_overloaded_constructor_offers_every_candidate() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Bin : Type 0 where
  zero : Bin
  twice : Bin → Bin

abbrev b : Bin
b = twice zero
";
    let a = analyze(src);
    // the scope checker and the elaborator resolve the shared name by type and the kernel admits
    // both declarations (constructors of different data types may share a name:
    // docs/kernel/signatures.md "Names"): no diagnostic
    assert_eq!(syntax_diagnostics(&a), vec![]);
    assert_eq!(a.diagnostics(), vec![]);
    assert_eq!(
        a.definition(off(src, "twice zero", "zero")),
        vec![
            DefSite::ThisFile(span(src, "  zero : ℕ", "zero")),
            DefSite::ThisFile(span(src, "  zero : Bin", "zero")),
        ]
    );
    assert_eq!(
        a.hover(off(src, "twice zero", "zero"))
            .map(|h| h.declared)
            .as_deref(),
        Some("zero : ℕ\nzero : Bin")
    );
    assert_eq!(
        kind(&a, src, "twice zero", "zero"),
        Some(TokenKind::Constructor)
    );
    // an unambiguous one is unaffected
    assert_eq!(
        a.hover(off(src, "twice zero", "twice"))
            .map(|h| h.declared)
            .as_deref(),
        Some("twice : Bin → Bin")
    );
}

#[test]
fn the_mark_pattern_is_a_keyword_and_the_name_is_not() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\npattern abbrev none : ℕ\nnone = zero\n\nf : ℕ → ℕ\nf pattern = pattern\n\nabbrev g : ℕ\ng = zero\n";
    let a = analyze(src);
    let k = |ctx| kind(&a, src, ctx, "pattern");
    assert_eq!(k("pattern abbrev"), Some(TokenKind::Keyword));
    assert_eq!(k("= pattern"), Some(TokenKind::Variable));
}

#[test]
fn the_mark_instance_is_a_keyword_and_the_name_is_not() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\ninstance none : ℕ\nnone = zero\n\nf : ℕ → ℕ\nf instance = let instance x = instance in x\n";
    let a = analyze(src);
    let k = |ctx| kind(&a, src, ctx, "instance");
    assert_eq!(k("instance none"), Some(TokenKind::Keyword));
    assert_eq!(k("let instance"), Some(TokenKind::Keyword));
    assert_eq!(k("= instance in"), Some(TokenKind::Variable));
}

#[test]
fn hover_over_a_tactic_with_no_list_shows_its_account() {
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\nt : (f : ℕ → ℕ) (a b : ℕ) → Path ℕ a b → Path ℕ (f a) (f b)\nt f a b p = cc\n";
    let told = analyze(src).hover(off(src, "= cc", "cc"));
    let told = told.and_then(|h| h.instantiated).expect("an account");
    assert!(told.starts_with("`cc` went by 1 step(s): p"), "{told}");
}

#[test]
fn hover_shows_the_signature_as_written() {
    let a = analyze(SRC);
    let hover = |ctx, sub| a.hover(off(SRC, ctx, sub)).map(|h| h.declared);
    // an operator part shows the operator's signature — from either part
    assert_eq!(hover("[[ k + k ]]", "]]").as_deref(), Some("[[◌]] : ℕ → ℕ"));
    assert_eq!(hover("[[ k + k ]]", "[[").as_deref(), Some("[[◌]] : ℕ → ℕ"));
    assert_eq!(
        hover("[[ k + k ]]", "+").as_deref(),
        Some("◌+◌ : ℕ → ℕ → ℕ")
    );
    // a pattern variable: its elaborated type (the clause compiler reaches the body)
    assert_eq!(hover("[[ k + k ]]", "k").as_deref(), Some("ℕ"));
    // a signature over two lines with a comment in it hovers as one line without the comment
    assert_eq!(
        hover("double :", "double").as_deref(),
        Some("double : (k : ℕ) → ℕ")
    );
    // a name of the built-in axiom module shows its signature as written there
    let ax = "from Prim.Axiom use Lem\n\nabbrev pub lem : Type 1\nlem = Lem {0}\n";
    let shown = analyze(ax)
        .hover(off(ax, "use Lem", "Lem"))
        .expect("hover on Lem")
        .declared;
    assert_eq!(shown, "(Prim.Axiom) Lem {ℓ} : Type (ℓ + 1)");
    // constructors, sorts, where-bound functions, holes
    assert_eq!(hover("suc (m + n)", "suc").as_deref(), Some("suc : ℕ → ℕ"));
    assert_eq!(hover("go : ℕ → ℕ → ℕ", "ℕ").as_deref(), Some("ℕ : Type 0"));
    assert_eq!(hover("go x y", "go").as_deref(), Some("go : ℕ → ℕ → ℕ"));
    // a hole: its goal, as the report has it
    assert_eq!(hover("= ?todo", "?todo").as_deref(), Some("⊢ ℕ"));
    // anywhere else: the smallest elaborated node around the position (the info tree, §7.3):
    // the parenthesized `(m + n)` is an ℕ, the λ of `refl` is checked against the path type
    assert_eq!(hover("suc (m + n)", "(").as_deref(), Some("ℕ"));
    // a parenthesis hovers as the term it encloses, also where the enclosing term's type differs:
    // `(j. A j)` is coe's LINE (a type at each j), not the coe (an `A 1`)
    assert!(
        hover("(j. A j)", "(").is_some_and(|t| t.starts_with("Type")),
        "{:?}",
        hover("(j. A j)", "(")
    );
    // (a parenthesis inside a comment pairs with nothing: `{- :) -}` before the double does not
    // shift what the real parentheses after it answer)
    let b = analyze(&SRC.replace(
        "double k = [[ k + k ]]",
        "double k = {- :) (-: -} [[ k + k ]]",
    ));
    let src2 = SRC.replace(
        "double k = [[ k + k ]]",
        "double k = {- :) (-: -} [[ k + k ]]",
    );
    assert_eq!(
        b.hover(off(&src2, "suc (m + n)", "("))
            .map(|h| h.declared)
            .as_deref(),
        Some("ℕ")
    );
    // a closing parenthesis flush against a name is still the parenthesized term, not the name
    assert_eq!(hover("suc (m + n)", ")").as_deref(), Some("ℕ"));
    // a λ's binder shows its own type, never the type of the term around it
    assert_eq!(hover("λ i. a", "i").as_deref(), Some("𝕀"));
    // a dimension position is a node of its own, and so is a cofibration (`=` is in no name)
    assert_eq!(hover("coe 0 1", "0").as_deref(), Some("𝕀"));
    assert_eq!(hover("[ i = 0 ↦ a |", "=").as_deref(), Some("𝔽"));
    assert!(
        hover("λ i. a", "λ").is_some_and(|t| t.starts_with("Path")),
        "{:?}",
        hover("λ i. a", "λ")
    );
    // an operator part answers its operator: the declared signature AND its type at this use,
    // the same from every part (docs/tooling.md)
    let full = |ctx, sub| a.hover(off(SRC, ctx, sub));
    let h = full("[[ k + k ]]", "[[").expect("hover");
    assert_eq!(h.declared, "[[◌]] : ℕ → ℕ");
    assert_eq!(h.instantiated.as_deref(), Some("ℕ → ℕ"));
    assert_eq!(
        full("[[ k + k ]]", "+")
            .expect("hover")
            .instantiated
            .as_deref(),
        Some("ℕ → ℕ → ℕ")
    );
    // annotated binders: a Π binder and its use, an implicit, a line's dimension
    assert_eq!(hover("(k : ℕ)", "k").as_deref(), Some("k : ℕ"));
    assert_eq!(
        hover("→ A → A → Type ℓ", "A").as_deref(),
        Some("A : Type ℓ")
    );
    assert_eq!(hover("(a : A) → Path", "A").as_deref(), Some("A : Type ℓ")); // refl's implicit
    // transp's `A` here is the clause's pattern variable, unannotated: its elaborated type
    assert_eq!(hover("A j)", "A").as_deref(), Some("𝕀 → Type ℓ"));
    assert_eq!(hover("A j)", "j").as_deref(), Some("j : 𝕀"));
    assert_eq!(hover("(i : 𝕀)", "i").as_deref(), Some("i : 𝕀"));
    // the hover's range is the occurrence, not the declaration
    let h = a.hover(off(SRC, "[[ k + k ]]", "]]")).unwrap();
    assert_eq!(h.span, span(SRC, "[[ k + k ]]", "]]"));
    // the closing part of a mixfix application shows the operator's type too
    assert_eq!(h.instantiated.as_deref(), Some("ℕ → ℕ"));
}

/// Extension types of any arity in the editor (docs/tooling.md; docs/kernel/extension-types.md §8):
/// hover on the head of an application at two dimensions shows its declared type, hover on a dimension binder of a square's type and on an earlier path constructor inside
/// a later constructor's face resolve as elsewhere, and go-to-definition from that face leads to
/// the constructor; a face mentioning an ambient dimension is one diagnostic located at the face's formula.
#[test]
fn nary_extension_types_in_the_editor() {
    let src = "\
data T² : Type 0 where
  pt   : T²
  p    : (i : 𝕀) → T² [ i = 0 ↦ pt | i = 1 ↦ pt ]
  q    : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]
  surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]

abbrev SurfT : Type 0
SurfT = (x y : 𝕀) → T² [ x = 0 ↦ q y | x = 1 ↦ q y | y = 0 ↦ p x | y = 1 ↦ p x ]

abbrev surfE : SurfT
surfE = λ i j. surf i j

abbrev diag : (s : SurfT) (k : 𝕀) → T²
diag s k = s k k

abbrev amb : (u : T²) (k : 𝕀) → Type 0
amb u k = (i : 𝕀) → T² [ k = 0 ↦ u ]
";
    let a = analyze(src);
    let hover = |ctx, sub| a.hover(off(src, ctx, sub));
    // the head of an application at both dimensions: its declared type
    let h = hover("= s k k", "s").expect("hover on s");
    assert_eq!(h.declared, "SurfT");
    // an earlier path constructor inside a later face: the constructor's signature
    let h = hover("i = 0 ↦ q j", "q").expect("hover on q in a face");
    assert_eq!(h.declared, "q : (j : 𝕀) → T² [ j = 0 ↦ pt | j = 1 ↦ pt ]");
    assert_eq!(
        a.definition(off(src, "i = 0 ↦ q j", "q")),
        vec![DefSite::ThisFile(span(src, "  q    :", "q"))]
    );
    // the square type's dimension binder and its use in a face
    assert_eq!(
        hover("(x y : 𝕀)", "y").map(|h| h.declared).as_deref(),
        Some("y : 𝕀")
    );
    assert_eq!(
        kind(&a, src, "x = 0 ↦ q y", "y"),
        Some(TokenKind::Dimension)
    );
    // the constructor at two dimensions in a term
    assert_eq!(
        hover("λ i j. surf i j", "surf")
            .map(|h| h.declared)
            .as_deref(),
        Some("surf : (i j : 𝕀) → T² [ i = 0 ↦ q j | i = 1 ↦ q j | j = 0 ↦ p i | j = 1 ↦ p i ]")
    );
    // the ambient-dimension face is one diagnostic, located at its formula
    let d = a.diagnostics();
    let errs: Vec<_> = d
        .iter()
        .filter(|d| d.severity == antt_ide::Severity::Error)
        .collect();
    assert_eq!(errs.len(), 1, "{d:?}");
    assert_eq!(errs[0].kind, "ExtBoundaryScope");
    assert_eq!(errs[0].span.start, off(src, "[ k = 0 ↦ u ]", "k = 0"));
}

#[test]
fn scope_errors_are_diagnostics_and_the_rest_keeps_its_color() {
    // a scope error mid-file: its group is a diagnostic, everything before AND after it is
    // still resolved and colored
    let src =
        format!("{SRC}\nabbrev oops : ℕ\noops = nope\n\nabbrev later : ℕ\nlater = double zero\n");
    let a = analyze(&src);
    let d = syntax_diagnostics(&a);
    assert_eq!(d.len(), 1, "{d:?}");
    assert_eq!(d[0].kind, "Scope");
    assert_eq!(d[0].span, span(&src, "= nope", "nope"));
    assert_eq!(
        kind(&a, &src, "double :", "double"),
        Some(TokenKind::Definition)
    );
    assert_eq!(kind(&a, &src, "= nope", "nope"), None);
    assert_eq!(
        kind(&a, &src, "= double zero", "double"),
        Some(TokenKind::Definition)
    );
    assert_eq!(
        kind(&a, &src, "later =", "later"),
        Some(TokenKind::Definition)
    );
    // a parse error: what stands around the line is analyzed, and the line's own identifiers are left alone
    let src = "-- header\ndata ℕ : Type 0 where\n  zero : ℕ\nf : ℕ → → ℕ\n";
    let a = analyze(src);
    let d = a.diagnostics();
    assert_eq!((d.len(), d[0].kind.as_str()), (1, "Parse"), "{d:?}");
    assert_eq!(
        kind(&a, src, "-- header", "-- header"),
        Some(TokenKind::Comment)
    );
    assert_eq!(kind(&a, src, "data ℕ", "data"), Some(TokenKind::Keyword));
    assert_eq!(
        kind(&a, src, "zero :", "zero"),
        Some(TokenKind::Constructor)
    );
    assert_eq!(kind(&a, src, "f :", "f"), None);
    // a layout error is reported as such; keywords survive it (the raw tokens are kept)
    let src = "data N : Type 0 where\n    z : N\n  s : N\n";
    let a = analyze(src);
    let d = a.diagnostics();
    assert_eq!((d.len(), d[0].kind.as_str()), (1, "Layout"), "{d:?}");
    assert_eq!(kind(&a, src, "data N", "data"), Some(TokenKind::Keyword));
    // an error at the very end of the file still has a visible range: the last non-blank
    // character, with or without a final line break
    for src in [
        "data ℕ : Type 0 where\nf : ℕ →",
        "data ℕ : Type 0 where\nf : ℕ →\n\n",
    ] {
        let d = analyze(src).diagnostics();
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].span, span(src, "ℕ →", "→"));
    }
    // a `use` of a module that the file's library has not is an error at the module's name
    let src = "use Prelude\nabbrev pub x : ℕ\nx = zero\n";
    let d = analyze(src).diagnostics();
    assert_eq!(
        (d[0].kind.as_str(), d[0].span),
        ("Scope", span(src, "Prelude", "Prelude"))
    );
    assert!(
        d[0].message.contains(
            "module `Prelude`: not found: `Prelude` is no child of the module that writes it and no module that a `use` line of it brings"
        ),
        "{d:?}"
    );
    // a lexical error (a bidirectional control character): nothing but the diagnostic
    let src = "f : \u{202E}ℕ\n";
    let a = analyze(src);
    assert_eq!(a.diagnostics().len(), 1);
    assert_eq!(a.tokens(), vec![]);
}

#[test]
fn format_is_the_formatter() {
    assert_eq!(
        surface().format("x.antt", SRC),
        Ok(Some(
            crate::fmt::format(SRC, antt_terms::StackBudget::UNLIMITED).unwrap()
        ))
    );
    assert_eq!(surface().format("x.antt", "f : → →\n"), Ok(None));
}

/// The hover at a hole that has one goal for each branch of a disjunction: where the branches' contexts differ, each goal stands under its
/// own lines. A goal's texts are read under them. (Guards against all the goals standing over the first one's context: `⊢ Fo x` twice
/// over `x : Vc (f 0)`.)
#[test]
fn the_hover_at_a_hole_shows_each_branchs_goal_under_its_own_lines() {
    let src = "\
data N : Type 0 where
  z : N
  s : N → N

data Vc (n : N) : Type 0 where
  vc : Vc n

data W (n : N) (x : Vc n) : Type 0 where
  w : W n x

Fo : {n : N} → Vc n → Type 0
Fo v = N

abbrev k0 : {n : N} {x : Vc n} → W n x → Fo x → N
k0 a b = z

abbrev br : (f : 𝕀 → N) (i : 𝕀) (x : Vc (f i)) (u : W (f i) x) → N
br f i _ u = hcom 0 1 z [ i = 0 ∨ i = 1 ↦ j. k0 u ? ]
";
    let a = analyze(src);
    let h = a.hover(off(src, "k0 u ?", "?")).expect("the hole's goals");
    assert_eq!(h.context, None);
    let (first, second) = h.declared.split_once("given i = 1").expect("two sections");
    assert!(
        first.contains("x : Vc (f 0)") && first.contains("given i = 0"),
        "{}",
        h.declared
    );
    assert!(first.contains("x : Vc (f 1)"), "{}", h.declared);
    assert!(second.contains("⊢ Fo x"), "{}", h.declared);
}

/// The hover at a hole, and its diagnostic, say what the text unfolds there.
#[test]
fn the_hover_at_a_hole_says_what_unfolds() {
    let src = "data N : Type 0 where\n  z : N\n\ng : N\ng = z\n\nu : N\nunfolding g\nu = ?\n";
    let a = analyze(src);
    let h = a.hover(off(src, "u = ?", "?")).expect("the hole's goal");
    assert!(h.declared.contains("unfolding g\n⊢ N"), "{}", h.declared);
    let said = |d: &antt_ide::Diagnostic| d.message.starts_with("unfolding g\n⊢ N");
    assert!(a.diagnostics().iter().any(said), "{:?}", a.diagnostics());
}

/// With elaboration behind it, hover adds the type at the use under the written signature, a
/// pattern variable with no annotation shows its elaborated type, and every rejected
/// declaration's errors and every hole's goal are diagnostics — while coloring and navigation
/// still come from the scope checker.
#[test]
fn elaborated_types_and_goals() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev id {ℓ} : (A : Type ℓ) → A → A
id A x = x

abbrev two : ℕ
two = id {0} ℕ (suc zero)

abbrev bad : ℕ
bad = id {0} ℕ ℕ

abbrev todo : ℕ
todo = suc ?k
";
    let a = analyze(src);
    let h = a.hover(off(src, "= id {0} ℕ (suc", "id")).expect("hover");
    assert_eq!(h.declared, "id {ℓ} : (A : Type ℓ) → A → A");
    assert_eq!(h.instantiated.as_deref(), Some("Type 0 → ℕ → ℕ"));
    let h = a.hover(off(src, "id A x = x", "= x") + 2).expect("hover");
    assert_eq!(
        (h.declared.as_str(), h.instantiated.as_deref()),
        ("A", None)
    );
    let d = a.diagnostics();
    let kinds: Vec<(&str, antt_ide::Severity)> =
        d.iter().map(|d| (d.kind.as_str(), d.severity)).collect();
    assert_eq!(
        kinds,
        vec![
            ("TypeMismatch", antt_ide::Severity::Error),
            ("Goal", antt_ide::Severity::Information)
        ]
    );
    assert_eq!(d[1].message, "⊢ ℕ");
    // coloring is unaffected by the rejection
    assert_eq!(kind(&a, src, "bad = id", "id"), Some(TokenKind::Definition));
}

/// A leaf of a `use` line that nothing uses is a warning in the editor, at the leaf.
#[test]
fn an_unused_leaf_is_a_warning() {
    let src = "from Prim use Unit, tt\n\nabbrev t : Type 0\nt = Unit\n";
    let a = analyze(src);
    let all = a.diagnostics();
    let told: Vec<(&str, antt_ide::Severity, &str)> = (all.iter())
        .map(|d| {
            let at = &src[d.span.start as usize..d.span.end as usize];
            (d.kind.as_str(), d.severity, at)
        })
        .collect();
    assert_eq!(told, [("UnusedUse", antt_ide::Severity::Warning, "tt")]);
}

/// A group this version does not support yet — a `mutual` block, a declaration inside an
/// anonymous module — still enters its names with their true kinds, so a later clause pattern
/// on one of its constructors is a constructor pattern (colored and resolved as one, its clause
/// scoping normally) rather than a fresh variable, and the rest of the file keeps its tokens.
#[test]
fn unsupported_groups_enter_their_names_with_their_kinds() {
    // (the mutual block itself is supported; every group is
    // admitted now — the test keeps guarding the scoping of their names)
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

mutual
  data Even : Type 0 where
    ezero : Even
    esuc  : Odd → Even
  data Odd : Type 0 where
    osuc : Even → Odd

abbrev f : Even → ℕ
f ezero    = zero
f (esuc o) = suc zero

mod _ (A : Type 0) where
  data Box : Type 0 where
    box : A → Box

abbrev three : ℕ
three = suc (suc (suc zero))
";
    let a = analyze(src);
    let k = |ctx, sub| kind(&a, src, ctx, sub);
    assert_eq!(k("ezero : Even", "ezero"), Some(TokenKind::Constructor));
    assert_eq!(k("f ezero", "ezero"), Some(TokenKind::Constructor));
    assert_eq!(k("data Odd", "Odd"), Some(TokenKind::DataType));
    assert_eq!(k("f : Even", "Even"), Some(TokenKind::DataType));
    assert_eq!(k("= suc zero", "suc"), Some(TokenKind::Constructor));
    assert_eq!(k("box : A → Box", "box"), Some(TokenKind::Constructor));
    // the pattern resolves to the constructor's declaration, not to itself
    let at = off(src, "f ezero", "ezero");
    let decl = off(src, "ezero : Even", "ezero");
    assert!(
        a.definition(at)
            .iter()
            .any(|d| matches!(d, DefSite::ThisFile(s) if s.start == decl)),
        "{:?}",
        a.definition(at)
    );
    // and the file after the unsupported groups is analyzed as usual
    assert_eq!(k("three = suc", "suc"), Some(TokenKind::Constructor));
    assert!(a.hover(off(src, "three = suc", "three")).is_some());
    // what the editor reports for it: nothing — the mutual block is admitted (one signature), so
    // are `f`'s match on a sort of it and the `mod _` block (`Box` takes `A`
    // as its parameter); no spurious scope error, and nothing about `three`
    let diags = a.diagnostics();
    assert!(diags.is_empty(), "{diags:?}");
    assert!(a.hover(off(src, "box : A → Box", "Box")).is_some());
}

/// A name that does not meet the expected type shows the type that it has there, with its implicit arguments put in.
#[test]
fn hover_at_a_refused_name_shows_its_type_at_that_use() {
    let src = "\
data N : Type 0 where
  z : N

data B : Type 0 where
  b : B

abbrev refl : {A : Type 0} {a : A} → Path A a a
refl {a = a} = λ _. a

abbrev same : {A : Type 0} → A → A
same x = x

s : N
s = z

t : Path N s z
t = refl

u : N → B
u = same

v : Path N s z × N
v = (refl, z)
";
    let a = analyze(src);
    let at = |ctx, sub| a.hover(off(src, ctx, sub)).and_then(|h| h.instantiated);
    assert_eq!(at("t = refl", "refl").as_deref(), Some("Path N s s"));
    assert_eq!(at("u = same", "same").as_deref(), Some("N → N"));
    assert_eq!(at("v = (refl", "refl").as_deref(), Some("Path N s s"));
}

/// Hover at the place that binds a variable with no written type shows the variable's type, whether or not it is used.
/// A variable with a written type shows that.
#[test]
fn hover_at_a_binder_shows_its_type() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Box : Type 0 where
  box : ℕ → Box

infixl 20 ◌>>=◌
abbrev ◌>>=◌ : Box → (ℕ → Box) → Box
box n >>= f = f n

abbrev twice : (ℕ → ℕ) → ℕ → ℕ
twice = λ f r. f (f r)

abbrev const : ℕ → Box → ℕ
const = λ kept dropped. kept

abbrev same : {A : Type 0} → A → A
same = λ {A = B} x. x

abbrev typed : ℕ → ℕ
typed = λ (t : ℕ). t

abbrev both : Box → Box
both b = do
  got ← b
  box (suc got)

abbrev named : Box → Box
named b = let held = b in let noted : Box = held in noted

abbrev pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc below ↦ below ]

abbrev half : ℕ → ℕ
half m = suc (elim m [ zero ↦ zero | suc (less → rest) ↦ rest ])

abbrev unbox : Box → ℕ
unbox b = suc (elim (b >>= box) [ box inner ↦ inner ])

abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev still : (a : ℕ) → Path ℕ a a
still a = λ at. a

abbrev stays : (a : ℕ) → Path ℕ a a
stays a along = a
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let hover = |ctx, sub| {
        a.hover(off(src, ctx, sub))
            .map(|h| (h.declared, h.instantiated))
    };
    let shows = |t: &str| Some((t.to_string(), None));
    // a λ's variables, an implicit one among them; the name before a `do` block's `←` is a λ's variable
    assert_eq!(hover("λ f r.", "f"), shows("ℕ → ℕ"));
    assert_eq!(hover("λ f r.", "r"), shows("ℕ"));
    assert_eq!(hover("λ kept dropped.", "dropped"), shows("Box"));
    assert_eq!(hover("{A = B} x.", "B"), shows("Type 0"));
    assert_eq!(hover("{A = B} x.", "x"), shows("B"));
    assert_eq!(hover("got ← b", "got"), shows("ℕ"));
    // (a use shows the same)
    assert_eq!(hover("f (f r)", "r"), shows("ℕ"));
    assert_eq!(hover("(t : ℕ).", "t"), shows("t : ℕ"));
    // a `let`'s name
    assert_eq!(hover("held = b", "held"), shows("Box"));
    assert_eq!(hover("noted : Box", "noted"), shows("noted : Box"));
    // a clause's pattern variables, under a constructor and bare
    assert_eq!(hover("box n >>= f =", "n"), shows("ℕ"));
    assert_eq!(hover("box n >>= f =", "f"), shows("ℕ → Box"));
    assert_eq!(hover("both b = do", "b ="), shows("Box"));
    // an `elim` case's fields and hypothesis: of the function's argument, of a variable, of another term
    assert_eq!(hover("suc below ↦", "below"), shows("ℕ"));
    assert_eq!(hover("(less → rest) ↦", "less"), shows("ℕ"));
    assert_eq!(hover("(less → rest) ↦", "rest"), shows("ℕ"));
    assert_eq!(hover("box inner ↦", "inner"), shows("ℕ"));
    // a path's dimension, bound by a λ and by a clause
    assert_eq!(hover("λ at. a", "at"), shows("𝕀"));
    assert_eq!(hover("stays a along", "along"), shows("𝕀"));
}

/// A hover writes the braces of a field whose record a function's type tells, as a refusal does.
#[test]
fn a_hover_knows_the_record_of_a_functions_result() {
    let src = "\
record C : Type 1 where
  Ob : Type 0 → Type 0
  pt : {X : Type 0} → Ob X

data P {A : Type 0} (a : A) : Type 0 where

abbrev same : (B : Type 0) (f : B → C) (b : B) → P ((f b).pt {X = B}) → P ((f b).pt {X = B})
same B f b h = h

abbrev to : {A : Type 0} → (A → A) → A → A
to g a = g a

abbrev late : (B : Type 0) (f : B → C) (b : B) → P ((f b).pt {X = B}) → B
late B f b h = let k = to (λ y. y) h in b
";
    let a = analyze(src);
    // (the second is printed again once its blank is solved)
    for (around, name) in [("b h = h", "h"), ("λ y.", "y")] {
        let shown = a.hover(off(src, around, name)).expect("a binder").declared;
        assert!(shown.contains("(f b).pt {X = B}"), "{shown}");
    }
}

/// A λ passed to a function whose implicit arguments are still open binds its variable at an undetermined type. Where
/// the λ's body determines it, the binder shows the type and no metavariable.
#[test]
fn a_binder_shows_the_type_that_its_scope_determines() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

abbrev apply : {A B : Type 0} → (A → B) → A → B
apply f a = f a

abbrev next : ℕ → ℕ
next n = apply (λ y. suc y) n
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let declared = |ctx, sub| a.hover(off(src, ctx, sub)).map(|h| h.declared);
    assert_eq!(declared("λ y.", "y").as_deref(), Some("ℕ"));
}

/// A hover's type is shown with what the rest of its declaration determines: a λ's variable whose type only a
/// later argument settles, the λ itself, and the level of a name that takes one. The names in the new text have
/// their places.
#[test]
fn a_hover_shows_what_its_declaration_goes_on_to_solve() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

abbrev apply : {A B : Type 0} → (A → B) → A → B
apply f a = f a

abbrev late : ℕ → ℕ
late n = apply (λ q. zero) n

abbrev same {ℓ} : {A : Type ℓ} → A → A
same a = a

abbrev one : ℕ
one = same (suc zero)

abbrev pick : {B : Type 0} → B → B
pick {B = C} c = apply (λ r. c) c

abbrev rest {ℓ} : {X : Type ℓ} → X → (A : Type 0) → A → A
rest x A a = a

abbrev under : ℕ → (A : Type 0) → A → A
under A = rest A

abbrev leveled {ℓ} : ℕ → Type ℓ → ℕ
leveled n A = n

abbrev at_a_level : Type 0 → ℕ
at_a_level = leveled zero
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let q = a.hover(off(src, "λ q.", "q")).expect("the binder's type");
    assert_eq!(q.declared, "ℕ");
    assert_eq!(
        named(&q.declared, &q.declared_names),
        [("ℕ", DefSite::ThisFile(span(src, "data ℕ", "ℕ")))]
    );
    let lambda = a.hover(off(src, "(λ q. zero)", "λ")).expect("the λ's type");
    assert_eq!(lambda.declared, "ℕ → ℕ");
    // a variable of the context in the new text leads to its binder
    let r = a.hover(off(src, "λ r.", "r")).expect("the binder's type");
    assert_eq!(
        named(&r.declared, &r.declared_names),
        [("C", DefSite::ThisFile(span(src, "{B = C}", "C")))]
    );
    let same = a.hover(off(src, "= same (suc", "same")).expect("a use");
    assert_eq!(same.instantiated.as_deref(), Some("ℕ → ℕ"));
    // a variable that the new text binds keeps clear of the whole context, as in a first printing
    let rest = a.hover(off(src, "= rest A", "rest")).expect("a use");
    assert_eq!(
        rest.instantiated.as_deref(),
        Some("ℕ → (A' : Type 0) → A' → A'")
    );
    // a level that only the expected type settles
    let leveled = a
        .hover(off(src, "= leveled zero", "leveled"))
        .expect("a use");
    assert_eq!(leveled.instantiated.as_deref(), Some("ℕ → Type 0 → ℕ"));
}

/// The names in `text` with a place, each as it is written there with its binding site.
fn named<'t>(text: &'t str, names: &[antt_ide::NameInText]) -> Vec<(&'t str, DefSite)> {
    (names.iter())
        .map(|n| {
            (
                &text[n.span.start as usize..n.span.end as usize],
                n.site.clone(),
            )
        })
        .collect()
}

/// A type that the elaborator printed comes with the place of each name in it: a data type's, a
/// constructor's and a definition's declaration, and for a variable of the context the name that binds it.
/// A variable that the type itself binds has none, nor has a text as written.
#[test]
fn a_printed_type_says_where_its_names_are_bound() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev two : ℕ
two = suc (suc zero)

abbrev keep : {B : Type 0} {m : ℕ} → Vec B (suc m) → Vec B two → Vec B (suc m)
keep {B = C} {m = k} v w = v

abbrev again : Vec ℕ (suc zero) → Vec ℕ two → Vec ℕ (suc zero)
again B y = keep B y

abbrev fill : ℕ → (B : Type 0) → B → Vec B two
fill n B b = cons b (cons b nil)

abbrev partly : (B : Type 0) → B → Vec B two
partly = fill zero
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let here = |ctx, sub| DefSite::ThisFile(span(src, ctx, sub));
    let (vec, suc) = (here("data Vec", "Vec"), here("suc  :", "suc"));
    let h = a.hover(off(src, "v w = v", "v")).expect("a binder's type");
    assert_eq!(h.declared, "Vec C (suc k)");
    assert_eq!(
        named(&h.declared, &h.declared_names),
        [
            ("Vec", vec.clone()),
            ("C", here("{B = C}", "C")),
            ("suc", suc.clone()),
            ("k", here("{m = k}", "k")),
        ]
    );
    let h = a.hover(off(src, "v w = v", "w")).expect("a binder's type");
    assert_eq!(
        named(&h.declared, &h.declared_names),
        [
            ("Vec", vec.clone()),
            ("C", here("{B = C}", "C")),
            ("two", here("two : ℕ", "two")),
        ]
    );
    // at a use of a declared name: the signature as written, and the type at this use
    let h = a.hover(off(src, "= keep B y", "keep")).expect("a use");
    assert_eq!(h.declared_names, []);
    let at_this_use = h.instantiated.expect("its type at this use");
    assert_eq!(at_this_use, "Vec ℕ 1 → Vec ℕ two → Vec ℕ 1");
    let names = named(&at_this_use, &h.instantiated_names);
    assert_eq!(
        names.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        ["Vec", "ℕ", "Vec", "ℕ", "two", "Vec", "ℕ"]
    );
    assert_eq!(names[1].1, here("data ℕ", "ℕ"));
    // (a variable that the type itself binds leads nowhere)
    let h = a.hover(off(src, "= fill zero", "fill")).expect("a use");
    let at_this_use = h.instantiated.expect("its type at this use");
    assert_eq!(at_this_use, "ℕ → (B : Type 0) → B → Vec B two");
    let names = named(&at_this_use, &h.instantiated_names);
    assert_eq!(
        names.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        ["ℕ", "Vec", "two"]
    );
}

const OVER_LETS: &str = "\
data N : Type 0 where
  z : N
  s : N → N

k : N → N → N
k a b = a

data P (n : N) : Type 0 where
  p : P n

mk : {n : N} → P n
mk = p

record R : Type 0 where
  fst : N
  snd : N

g : R → N
g r = r.fst

";

/// The type at each use of `mk` in `body`, in the text's order.
fn at_each_mk(body: &str) -> Vec<String> {
    let src = format!("{OVER_LETS}{body}");
    let a = analyze(&src);
    assert_eq!(errors(&a).len() + a.caught().len(), 0, "{src}");
    let uses = src
        .match_indices("mk")
        .filter(|(at, _)| *at >= OVER_LETS.len());
    uses.map(|(at, _)| a.hover(at as u32).and_then(|h| h.instantiated))
        .map(|shown| shown.expect("a type at this use"))
        .collect()
}

/// A printed type names the written `let`s as a goal does, and the name leads to its binder. Written out, this type has 2⁴⁰ leaves.
#[test]
fn a_hover_names_a_let() {
    let lets: String = (1..=40)
        .map(|i| format!("  let x{i} : N = k x{0} x{0} in\n", i - 1))
        .collect();
    let src = format!(
        "{OVER_LETS}f : N → N\nf x0 =\n{lets}  let q : P x40 = p in\n  let r : P x40 → N = λ u. x0 in\n  r q\n"
    );
    let a = analyze(&src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let x40 = ("x40", DefSite::ThisFile(span(&src, "let x40", "x40")));
    let h = a.hover(off(&src, "= p in", "p")).expect("a use");
    let at_this_use = h.instantiated.expect("its type at this use");
    assert_eq!(at_this_use, "P x40");
    assert_eq!(named(&at_this_use, &h.instantiated_names)[1], x40);
    let h = a.hover(off(&src, "λ u", "u")).expect("a binder's type");
    assert_eq!(h.declared, "P x40");
}

/// In a clause a printed type shows what the text writes for a variable that it cannot name, as a goal does: a recursive call, a name, a projection, a matched value.
#[test]
fn a_hover_in_a_clause_shows_what_the_text_writes() {
    const PRE: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata V : N → Type 0 where\n  mk : (n : N) → V n\n\nun : {n : N} → V n → N\nun (mk n) = n\n\nabbrev first : N → N → N\nfirst a b = a\n\n";
    for (text, at, shown) in [
        (
            "f : N → N\nf z = z\nf (s n) = let v = mk (f n) in un v\n",
            ("in un v", "v"),
            "V (f n)",
        ),
        (
            "f : N → N\nf z = z\nf (s z) = z\nf (s (s n)) = un (mk (f n))\n",
            ("= un (mk (f", "un"),
            "V (f n) → N",
        ),
        (
            "f : (n : N) → (m : N) × Path N n m\nf z = (z, λ i. z)\nf (s n) = (s (f n).0, let e = (f n).1 in rw (← e) (λ i. s n))\n",
            ("← e", "e"),
            "Path N n (f n).0",
        ),
        // (what was read for the first call, under another `k`, does not serve the second)
        (
            "data W : N → Type 0 where\n  nil : W z\n  cons : {n : N} → N → W n → W (s n)\n\nf : (n : N) → W n → N → N\nf _ nil m = z\nf _ (cons {n = n} a w) m =\n  let e : Path N m m = λ i. m in let t : N = un (mk m) in\n  let v = mk (f n w t) in\n  first (let k = n in first (f k w t) (un {n = m} (rw e (let y = un v in mk m))))\n    (let k = a in un {n = m} (rw e (let x = un v in mk m)))\n",
            ("x = un v", "v"),
            "V (f n w t)",
        ),
        (
            "f : N → N\nf z = z\nf n = un (mk n)\n",
            ("f n = un", "un"),
            "V n → N",
        ),
        (
            "f : N × N → N\nf (z , b) = b\nf p = un (mk p.1)\n",
            ("= un (mk p", "un"),
            "V p.1 → N",
        ),
        (
            "f : (n : N) (g : 𝕀 → V (first 1 n)) → N\nf z g = z\nf (s k) g = un (g 0)\n",
            ("(g 0)", "g"),
            "𝕀 → V (first 1 (s k))",
        ),
    ] {
        let src = format!("{PRE}{text}");
        let a = analyze(&src);
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        let h = a.hover(off(&src, at.0, at.1)).expect("a type");
        assert_eq!(h.instantiated.unwrap_or(h.declared), shown, "{text}");
    }
}

/// A value that came through a solved blank is made of other nodes than the `let`'s, and is known by its definition. Here with no type limit, where a type's cap is 16 MiB.
#[test]
fn a_hover_names_a_let_whose_value_came_through_a_blank() {
    let lets: String = (1..=40)
        .map(|i| format!("  let x{i} : N = k x{0} x{0} in\n", i - 1))
        .collect();
    let src = format!(
        "{OVER_LETS}f : N → N\nf x0 =\n{lets}  let q : P x40 = mk in\n  let r : P _ = q in\n  x0\n"
    );
    let c = super::with_large_stack(move |stack| {
        let whole = crate::report::WholeTypes {
            room: 1 << 28,
            limit: None,
        };
        let opts = crate::session::CheckOptions {
            record_info: true,
            whole_types: Some(whole),
            ..crate::session::CheckOptions::on(stack)
        };
        let c = crate::session::check_file_with(&src, opts);
        c.info.iter().map(|i| i.ty.clone()).collect::<Vec<_>>()
    });
    assert!(c.iter().any(|ty| ty == "P x40"));
    assert_eq!(c.iter().filter(|ty| ty.len() > 40).count(), 0);
}

/// A term that is a `let`'s definition is named if it has one type wherever it stands.
#[test]
fn a_hover_names_a_term_that_is_a_lets_definition() {
    let f = |body: &str| {
        at_each_mk(&format!(
            "f : (a : N) → Prim.Path N a a → 𝕀 → N\nf a e i =\n  {body}\n"
        ))
    };
    // a call that was never computed, and one that begins with it
    assert_eq!(
        f(
            "let x = k (s a) a in let g = k a in let q : P (k (s a) a) = mk in let r : P (k a z) = mk in a"
        ),
        ["P x", "P (g 0)"]
    );
    // not one that differs in a leaf; and one with a blank, once that is solved
    assert_eq!(
        f("let x = k a z in let q : P (k a (s z)) = mk in a"),
        ["P (k a 1)"]
    );
    assert_eq!(
        f(
            "let x : N = k _ (s a) in let q : P (k a (s a)) → N = λ _. a in k (q mk) (let r : P x = mk in let w : P (k a (s a)) = r in q mk)"
        ),
        ["P x", "P x", "P x"]
    );
    // a record keeps its name: nothing is computed for this
    let src = format!(
        "{OVER_LETS}data W (r : R) : Type 0 where\n  w : W r\n\nf : N → N\nf a = let t : R = record {{ fst = a ; snd = a }} in let x = g t in let q : P (g t) = p in let u : W t = w in a\n"
    );
    let h = analyze(&src).hover(off(&src, "= w in", "w"));
    assert_eq!(h.expect("a use").instantiated.as_deref(), Some("W t"));
    // a function type, but not the rest of one
    let src = format!("{OVER_LETS}f : N → N\nf a = let T = N → N in let g = k a in k a a\n");
    let a = analyze(&src);
    let h = a.hover(off(&src, "let g", "g")).expect("a binder's type");
    assert_eq!(h.declared, "T");
    let h = a.hover(off(&src, "k a a", "k")).expect("a use");
    assert_eq!(h.instantiated.as_deref(), Some("N → N → N"));
    // not what names a binder of the type
    let src = format!(
        "{OVER_LETS}all : (n : N) → P (k n n)\nall n = p\n\nf : N → N\nf a = let x = k a a in let g = all in a\n"
    );
    let h = analyze(&src).hover(off(&src, "let g", "g"));
    assert_eq!(h.expect("a binder's type").declared, "(n : N) → P (k n n)");
    // one with a `let` or an annotation inside
    assert_eq!(
        f("let x : N = k (let y = k a a in y) a in let q : P (k (k a a) a) = mk in a"),
        ["P x"]
    );
    // a match that waits
    assert_eq!(
        f(
            "let x = elim a as (λ _. N) [ z ↦ a | s m ↦ m ] in let q : P (elim a as (λ _. N) [ z ↦ a | s m ↦ m ]) = mk in a"
        ),
        ["P x"]
    );
    // not a constructor
    assert_eq!(f("let x = s a in let q : P (s a) = mk in a"), ["P (s a)"]);
    // in a face, what it comes to there
    assert_eq!(
        f(
            "let x = k (e i) (s a) in let w : N = hcom 0 1 a [ i = 0 ↦ j. let q : P (k a (s a)) = mk in a ] in let r : P (k a (s a)) = mk in a"
        ),
        ["P x", "P (k a (s a))"]
    );
}

/// Which `let`s are named: those that the text at the place can write, with the values that they have there.
#[test]
fn a_hover_names_the_lets_that_a_goal_would_name() {
    let f = |body: &str| at_each_mk(&format!("f : N → R → N\nf a c =\n  {body}\n"));
    // not one that a later binder hides, nor one that is out of scope
    assert_eq!(
        f("let x = k a a in let q : P x → N = λ _. a in k (q mk) (let x = z in q mk)"),
        ["P x", "P (k a a)"]
    );
    assert_eq!(
        f("let q : P (k a a) → N = λ _. a in k (let x = k a a in let r : P x = mk in q mk) (q mk)"),
        ["P x", "P x", "P (k a a)"]
    );
    // not what an `elim` matches, in its cases
    assert_eq!(
        f("let x = k a a in let q : P x → N = λ _. a in elim x [ z ↦ q mk | s _ ↦ a ]"),
        ["P (k a a)"]
    );
    // a field of its record, and a path
    assert_eq!(
        f("let t : R = record { fst = k a a ; snd = a } in let q : P t.fst = mk in a"),
        ["P t.fst"]
    );
    assert_eq!(f("let y = c.fst in let q : P c.fst = mk in a"), ["P y"]);
    // in a face and after it
    assert_eq!(
        f(
            "let x = k a a in let w : 𝕀 → N = λ i. hcom 0 1 a [ i = 0 ↦ j. let q : P x = mk in a ] in let r : P x = mk in a"
        ),
        ["P x", "P x"]
    );
    // where the blank is solved only later
    assert_eq!(
        f("let x = k a a in let q : P _ = mk in let r : P x = q in a"),
        ["P x"]
    );
}

/// A definition that keeps its body to itself is a sealed constant to the kernel. In a printed type its name leads to its declaration,
/// as an `abbrev`'s does.
#[test]
fn a_sealed_definition_in_a_printed_type_leads_to_its_declaration() {
    let src = "\
kept : Type 1
kept = Type 0

abbrev plain : Type 1
plain = Type 0

abbrev both : kept → plain → kept
both k p = k
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let here = |ctx, sub| DefSite::ThisFile(span(src, ctx, sub));
    for (binder, name, declared_at) in [
        ("k", "kept", "kept : Type 1"),
        ("p", "plain", "plain : Type 1"),
    ] {
        let h = a
            .hover(off(src, "both k p", binder))
            .expect("a binder's type");
        assert_eq!(h.declared, name);
        assert_eq!(
            named(&h.declared, &h.declared_names),
            [(name, here(declared_at, name))]
        );
    }
}

/// A constructor in a printed type leads to its own declaration, `A`'s `c`, though `B` has a `c` too. Three hovers:
/// above `B`; inside `B`'s own declaration, below its `c`, which is not in view until `B` is whole; and below `B`,
/// where two constructors share the spelling that the type writes.
#[test]
fn a_constructor_in_a_printed_type_leads_to_the_one_that_was_meant() {
    let src = "\
data A : Type 0 where
  c : A

data P : A → Type 0 where
  p : P c

abbrev above : P c → P c
above x = x

data R : P c → Type 0 where
  r : R p

data B : Type 0 where
  c : B
  d : R p → B

abbrev below : P c → P c
below y = y
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let here = |ctx, sub| DefSite::ThisFile(span(src, ctx, sub));
    for (at, name, shown, written) in [
        ("above x = x", "x", "P c", "c"),
        ("d : R p → B", "p", "P c", "c"),
        ("below y = y", "y", "P c", "c"),
    ] {
        let h = a.hover(off(src, at, name)).expect("a type");
        // (at a variable its type is all there is; at the constructor `p` it stands beside the signature)
        let (text, names) = match &h.instantiated {
            Some(text) => (text, &h.instantiated_names),
            None => (&h.declared, &h.declared_names),
        };
        assert_eq!(text, shown);
        assert_eq!(
            named(text, names),
            [("P", here("data P", "P")), (written, here("c : A", "c"))]
        );
    }
}

/// A hover's type shows a closed number in digits (s4 §4.5), and the digits are no name: they lead nowhere.
#[test]
fn a_hover_shows_a_closed_number_in_digits() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil  : Vec A zero
  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)

abbrev keep : (m : ℕ) → Vec ℕ (suc (suc zero)) → Vec ℕ (suc (suc m)) → ℕ
keep m v w = zero
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    for (at, shown, names) in [
        ("v", "Vec ℕ 2", &["Vec", "ℕ"][..]),
        (
            "w",
            "Vec ℕ (suc (suc m))",
            &["Vec", "ℕ", "suc", "suc", "m"][..],
        ),
    ] {
        let h = a
            .hover(off(src, "keep m v w", at))
            .expect("a binder's type");
        assert_eq!(h.declared, shown);
        let named = named(&h.declared, &h.declared_names);
        assert_eq!(named.iter().map(|(n, _)| *n).collect::<Vec<_>>(), names);
    }
}

/// A type too long for a display is cut for a person, and the hover says so, and by which bound, beside the text and
/// not in it: the names stop with the text. For a program the same type is whole, with every name, or cut at
/// the bound that the caller sets.
#[test]
fn a_long_type_is_cut_for_a_display_and_whole_for_a_program() {
    // (`x`'s type is `P` at successors on a variable, which take more than the display's cap to print; on `zero`
    // they would be shown in digits)
    let deep = 1_000;
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\nabbrev keep : (n : ℕ) → P ({}n{}) → ℕ\nkeep n x = zero\n",
        "suc (".repeat(deep),
        ")".repeat(deep)
    );
    let hover = |whole_types| {
        let src = src.clone();
        antt_terms::with_large_stack(move |stack| {
            let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
            let path = super::scratch_path();
            let a = crate::ide::analyze_path_in(
                path,
                &src,
                stack,
                None,
                arena,
                None,
                whole_types,
                Default::default(),
            );
            assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
            a.hover(off(&src, "keep n x = zero", "x"))
                .expect("a binder's type")
        })
    };
    let room = crate::report::DATA_ROOM;
    let whole = |limit| Some(crate::report::WholeTypes { room, limit });
    let (shown, data, limited) = (hover(None), hover(whole(None)), hover(whole(Some(5_000))));
    assert_eq!(
        [shown.declared_cut, data.declared_cut, limited.declared_cut],
        [
            Some(antt_ide::Cut::Display),
            None,
            Some(antt_ide::Cut::Caller)
        ]
    );
    assert!(shown.declared.len() <= crate::report::SHOWN_CAP);
    assert!(shown.declared.len() < limited.declared.len() && limited.declared.len() <= 5_000);
    // (the printer writes a space where it stops)
    for cut in [&shown, &limited] {
        assert!(data.declared.starts_with(cut.declared.trim_end()));
        assert!(!cut.declared.contains("[cut") && cut.shown().0.ends_with(antt_ide::CUT_MARKER));
        let last = cut.declared_names.last().expect("names");
        assert!(
            cut.declared_names.len() < deep + 2 && last.span.end as usize <= cut.declared.len()
        );
    }
    // `P`, each `suc`, and `n`
    assert!(data.declared.ends_with(")"));
    assert_eq!(data.declared_names.len(), deep + 2);
}

/// The hover at `sub` in `ctx`, and whether its type at that use is taken as the stated type of the name there.
fn at_its_use(src: &str, ctx: &str, sub: &str) -> (antt_ide::Hover, bool) {
    let at = off(src, ctx, sub) as usize;
    let (text, sub) = (src.to_string(), sub.to_string());
    antt_terms::with_large_stack(move |stack| {
        let analyzed = |text: &str| {
            let it = crate::ide::analyze_path(super::scratch_path(), text, stack, None);
            let is_admitted = it.diagnostics().is_empty();
            (it, is_admitted)
        };
        let (it, is_admitted) = analyzed(&text);
        assert!(is_admitted, "{:?}", it.diagnostics());
        let hover = it.hover(at as u32).expect("a hover");
        let ty = hover.instantiated.as_ref().expect("a type at the use");
        let (before, after) = (&text[..at], &text[at + sub.len()..]);
        let pasted = format!("{before}(let it : {ty} = {sub} in it){after}");
        let reads_back = analyzed(&pasted).1;
        (hover, reads_back)
    })
}

/// A type whose tree triples at each step is shown whole, with each shared part bound once; a short one has no `let`.
#[test]
fn a_long_type_binds_its_shared_parts_once() {
    let src = |steps: usize| {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
mix : ℕ → ℕ → ℕ → ℕ\nmix a b c = a\nstep : {{n : ℕ}} → P n → P (mix n (suc n) n)\nstep x = p _\n\
forget : {{n : ℕ}} → P n → ℕ\nforget x = zero\nall : (k : ℕ) → P k → ℕ\nall k x = forget ({}x{})\n",
            "step (".repeat(steps),
            ")".repeat(steps)
        )
    };
    let (short, _) = at_its_use(&src(2), "= forget (", "forget");
    let stated = "P (mix (mix k (suc k) k) (suc (mix k (suc k) k)) (mix k (suc k) k)) → ℕ";
    assert_eq!(short.instantiated.as_deref(), Some(stated));
    let (long, reads_back) = at_its_use(&src(30), "= forget (", "forget");
    let text = long.instantiated.expect("a type");
    assert!(long.instantiated_cut.is_none() && reads_back, "{text}");
    let first = "let t1 : _ = mix (mix k (suc k) k) (suc (mix k (suc k) k)) (mix k (suc k) k) in let t2 : _ = mix t1 (suc t1) t1 in";
    assert!(text.starts_with(first), "{text}");
    assert!(text.ends_with("in P (mix t28 (suc t28) t28) → ℕ"), "{text}");
    // (under the binder that the parts name)
    let under = src(7).replace(
        "all : (k : ℕ) → P k → ℕ\nall k x = forget (",
        "each : {Q : ℕ → ℕ} → ((j : ℕ) → P j → P (Q j)) → ℕ\neach f = zero\nall : ℕ\nall = each (λ k x. ",
    );
    let (long, reads_back) = at_its_use(&under, "= each (", "each");
    let text = long.instantiated.expect("a type");
    assert!(long.instantiated_cut.is_none() && reads_back, "{text}");
    assert!(text.starts_with("((j : ℕ) → let t1 : _ = mix "), "{text}");
    // (`_` cannot stand for a pretype)
    let lines = src(30).replace(
        "forget : {n : ℕ} → P n → ℕ\nforget x = zero",
        "line : ℕ → ℕ → (i : 𝕀) → ℕ\nline a b i = a\nabbrev W : (f g : (i : 𝕀) → ℕ) → Type 0\nW f g = ℕ\n\
forget : {n : ℕ} → P n → W (line (suc n) n) (line (suc n) n)\nforget x = zero",
    );
    let (long, reads_back) = at_its_use(&lines, "= forget (", "forget");
    assert!(reads_back, "{:?}", long.instantiated);
}

/// A blank that was split into its fields is shown as the variable, or the field of one, whose projections they are; not at another instance of the record type.
#[test]
fn a_hover_shows_a_value_for_the_record_of_its_projections() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
record M (tag : ℕ) : Type 1 where
  car : Type 0
  op : car → car → car
record Two : Type 1 where
  one : M zero
  two : ℕ
data H (A : Type 0) (op : A → A → A) : Type 0 where
  mk : H A op
data At (tag : ℕ) (u : M tag) : Type 0 where
  at : At tag u
first : {tag : ℕ} (u : M tag) → H u.car (λ x y. u.op x y) → At tag u → ℕ
first u h a = zero
plain : (w : M zero) → H w.car w.op → ℕ
plain w h = first {tag = zero} _ h at
field : (t : Two) → H t.one.car t.one.op → ℕ
field t h = first {tag = zero} _ h at
other : (n : ℕ) (w : M n) → H w.car w.op → ℕ
other n w h = first {tag = zero} _ h at
";
    for (clause, shown) in [
        ("plain w h", "At zero w"),
        ("field t h", "At zero t.one"),
        (
            "other n w h",
            "At zero record {car = w.car; op = λ x x'. w.op x x'}",
        ),
    ] {
        let clause = format!("{clause} = first {{tag = zero}} _ h at");
        let at = off(src, &clause, " at") + 1;
        let hover = analyze(src).hover(at).expect("a hover");
        assert_eq!(hover.instantiated.as_deref(), Some(shown));
    }
}

/// The caller's bound holds for every text of a hover: also for a signature as written, which antt does not print.
#[test]
fn a_signature_as_written_keeps_the_callers_bound() {
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\nabbrev keep : P ({long}) → ℕ\nkeep x = zero\n"
    );
    let hover = |limit| {
        let src = src.clone();
        antt_terms::with_large_stack(move |stack| {
            let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
            let room = crate::report::DATA_ROOM;
            let whole = Some(crate::report::WholeTypes { room, limit });
            let path = super::scratch_path();
            let a = crate::ide::analyze_path_in(
                path,
                &src,
                stack,
                None,
                arena,
                None,
                whole,
                Default::default(),
            );
            a.hover(off(&src, "keep x = zero", "keep"))
                .expect("a name's signature")
        })
    };
    let (whole, limited) = (hover(None), hover(Some(5_000)));
    assert!(whole.declared.len() > 5_000 && whole.declared_cut.is_none());
    assert_eq!(limited.declared_cut, Some(antt_ide::Cut::Caller));
    // (5,000 falls inside no letter of more than one byte here)
    assert_eq!(limited.declared, whole.declared[..5_000]);
}

/// The whole types of one file have one room between them. A file whose types would take more gets the first ones
/// whole and the rest cut, with `declared_cut` naming that bound on each of the rest.
#[test]
fn whole_types_share_one_room() {
    // (each `xK`'s type takes about 9,000 bytes, and so does each `keepK`'s: the room here is for some of the ten;
    // `ℕ` has a third constructor, without which these terms would be shown in digits)
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let mut src = String::from(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n",
    );
    for k in 0..5 {
        src.push_str(&format!(
            "abbrev keep{k} : P ({long}) → ℕ\nkeep{k} x{k} = zero\n"
        ));
    }
    let room = crate::report::WholeTypes {
        room: 40_000,
        limit: None,
    };
    let cut: Vec<_> = antt_terms::with_large_stack(move |stack| {
        let arena = antt_terms::syntax::ArenaCapacity::for_this_process();
        let path = super::scratch_path();
        let a = crate::ide::analyze_path_in(
            path,
            &src,
            stack,
            None,
            arena,
            None,
            Some(room),
            Default::default(),
        );
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        (0..5)
            .map(|k| {
                let at = off(&src, &format!("keep{k} x{k} = zero"), &format!("x{k}"));
                a.hover(at).expect("a binder's type").declared_cut
            })
            .collect()
    });
    let whole = cut.iter().take_while(|cut| cut.is_none()).count();
    assert!(0 < whole && whole < 5, "{cut:?}");
    assert!(
        (cut[whole..].iter()).all(|cut| *cut == Some(antt_ide::Cut::Answer)),
        "{cut:?}"
    );
}

/// The types that a recording run printed before it stopped at a limit are in no answer, and take no room: a later
/// declaration's type is whole in a room that holds it alone.
#[test]
fn a_recording_run_that_stops_gives_its_room_back() {
    // (deep terms: on the kernel's large stack, as the language server runs)
    antt_terms::with_large_stack(|_| a_stopped_run_gives_its_room_back());
}

/// The least step limit of which `enough` holds.
fn least_limit(enough: impl Fn(u64) -> bool) -> u64 {
    let (mut short, mut long) = (0, 1 << 24);
    while short + 1 < long {
        let half = (short + long) / 2;
        *(if enough(half) { &mut long } else { &mut short }) = half;
    }
    long
}

fn a_stopped_run_gives_its_room_back() {
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    // (`stops` has a hole, so that it never reaches the kernel, and is the file's most expensive task; `ℕ` has a third
    // constructor, without which the long terms would be shown in digits)
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\
abbrev stops : P ({long}) → P ({long})\nstops x = let h : ℕ = ? in {}x\nabbrev keep : P ({long}) → ℕ\nkeep x = zero\n",
        "let x = x in ".repeat(12)
    );
    let check = |max_steps| {
        crate::session::check_file_with(
            &src,
            crate::session::CheckOptions {
                record_info: true,
                // (room for `keep`'s own two long types, of about 9,000 bytes each)
                whole_types: Some(crate::report::WholeTypes {
                    room: 20_000,
                    limit: None,
                }),
                ..crate::session::CheckOptions::under(
                    antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                        .with_max_steps(max_steps),
                )
            },
        )
    };
    // whether `stops` shows types, and whether the type at `keep`'s `x` is cut
    let seen = |c: &crate::session::Checked| {
        let span_of = |name| {
            (c.decls.iter().find(|d| d.name == name))
                .expect("declared")
                .span
        };
        let (stops, keep) = (span_of("stops"), span_of("keep"));
        let inside =
            |i: &&crate::elab::Info| stops.start < i.span.start && i.span.start < keep.start;
        let x = off(&src, "keep x = zero", "x");
        let x = (c.info.iter().find(|i| i.span.start == x)).expect("the binder's type");
        (
            c.info.iter().any(|i| inside(&i)),
            x.ty.ends_with(antt_text::print::CUT_MARKER),
        )
    };
    // with room for steps, `stops`'s own long types take the room first
    let whole = check(u64::MAX);
    assert_eq!(seen(&whole), (true, true));
    let shows = |limit| {
        let c = check(limit);
        let from = off(&src, "stops x = let", "let");
        let to = off(&src, "abbrev keep", "abbrev");
        c.info
            .iter()
            .any(|i| from <= i.span.start && i.span.start < to)
    };
    assert_eq!(seen(&check(least_limit(shows) - 1)), (false, false));
}

/// A name noted at several types shows each reading once, also when the readings are cut: a λ's variable under three
/// faces, of which the first and the third give it one type. For a person each cut reading ends in the marker.
#[test]
fn a_reading_that_is_cut_is_still_shown_once() {
    // (`ℕ` has a third constructor, without which the long term would be shown in digits)
    let long = format!("{}zero{}", "suc (".repeat(1_500), ")".repeat(1_500));
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n  other : ℕ\ndata Q : ℕ → ℕ → Type 0 where\n  c : (m n : ℕ) → Q m n\n\
abbrev T : (q : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) (i j k : 𝕀) → [ j = 0 ∨ i = 0 ∨ k = 0 ] → Type 0\n\
T q i j k = [ j = 0 ↦ (Q (q i) ({long}) → ℕ) | i = 0 ↦ (Q zero ({long}) → ℕ) | k = 0 ↦ (Q (q i) ({long}) → ℕ) ]\n\
abbrev g : (q : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) (i j k : 𝕀) → [ j = 0 ∨ i = 0 ∨ k = 0 ] → T q i j k\n\
g q i j k = [ j = 0 ∨ i = 0 ∨ k = 0 ↦ λ w. zero ]\n"
    );
    let shown = antt_terms::with_large_stack(move |stack| {
        let a = crate::ide::analyze_path(super::scratch_path(), &src, stack, None);
        assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
        a.hover(off(&src, "λ w.", "w"))
            .expect("the binder's type")
            .shown()
            .0
    });
    let readings: Vec<&str> = shown.split(" ∣ ").collect();
    assert_eq!(readings.len(), 2, "{} readings", readings.len());
    assert!(readings[0].starts_with("Q (q i") && readings[1].starts_with("Q zero (suc"));
    // (the marker that a display puts after a cut text is the printer's own)
    assert!(
        readings
            .iter()
            .all(|r| r.ends_with(antt_text::print::CUT_MARKER))
    );
}

/// A term that is read once for each case of a catch-all clause, or for each branch of a face, shows its type in each.
#[test]
fn a_term_shows_its_type_in_each_case_and_branch() {
    let src = "\
data B : Type 0 where
  t f u : B

F : B → Type 0
F b = B

id : {A : Type 0} → A → A
id x = x

g : (b : B) → F b → F b
g t x = x
g b x = id (id x)

k : (q : 𝕀 → Type 0) (i : 𝕀) (y : q i) → [ i = 0 ∨ i = 1 ] → q i
k q i y = id (id y)

m : (i : 𝕀) → [ i = 0 ] → B
m i = (id t)

abbrev H : B → B → B → B
H f x y = x
H b x y = y

n : (x y z : B) (p : Path B x z) (q : Path B y z) (b : B) → Path B (H b x y) z
n x y z p q t = q
n x y z p q b = cc (p, q)

abbrev S : B → B → B
S u y = y
S b y = f

o : (x y z : B) (p : Path B x z) (q : Path B y z) (s : Path B x x) (e : Path B f u) (i : 𝕀) → B → Path B x x
o x y z p q s e i t = s
o x y z p q s e i b = rw s (let r : [ i = 0 ∨ i = 1 ] → Path B (H (S b (e i)) x y) z = cc (q, p) in s)
";
    let a = analyze(src);
    for (term, types) in [
        ("(id x)", "F f ∣ F u"),
        ("(id y)", "q 0 ∣ q 1"),
        ("(id t)", "[ i = 0 ] → B"),
    ] {
        let shown = a.hover(off(src, term, "(")).expect("a type").shown().0;
        assert_eq!(shown, types);
    }
    // (each entry serves one of the cases, and the notes on idle entries say so once, also inside another call)
    let idle = |d: &antt_ide::Diagnostic| d.message.contains("took no step");
    let idle: Vec<_> = a.diagnostics().into_iter().filter(idle).collect();
    let once = |d: &antt_ide::Diagnostic| d.message.matches("only some of them").count() == 1;
    assert!(idle.len() == 4 && idle.iter().all(once), "{idle:?}");
    let account = a.hover(off(src, "cc (p", "cc")).expect("an account");
    let each = "`cc` went by 1 step(s): p ∣ `cc` went by 1 step(s): q";
    assert_eq!(account.instantiated.as_deref(), Some(each));
}

/// A prelude name in a printed type is placed in the prelude's text.
#[test]
fn a_printed_type_places_a_prelude_name_in_the_prelude() {
    let src = "\
abbrev same : Unit {0} → Unit {0}
same u = u
";
    let a = analyze(src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let h = a
        .hover(off(src, "same u = u", "u"))
        .expect("a binder's type");
    let [(written, DefSite::BuiltIn { name, text, span })] =
        &named(&h.declared, &h.declared_names)[..]
    else {
        panic!("one name, in the prelude: {h:?}")
    };
    assert_eq!((*written, h.declared.as_str()), ("Unit", "Unit {0}"));
    assert_eq!(
        (*name, &text[span.start as usize..span.end as usize]),
        ("Prim.antt", "Unit")
    );
}

#[test]
fn prelude_names_resolve_in_the_editor() {
    // the built-in prelude (session::PRIM_SRC) is in scope for the editor exactly as for
    // check_file: no scope diagnostic on `tr`/`refl`, hover shows the prelude's written
    // signature and the instantiated type, and `definition` gives its place in the prelude's text
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

abbrev two : ℕ
two = tr {0, 0} ℕ zero (λ k. ℕ) zero refl (suc (suc zero))
";
    let a = analyze(src);
    let diags: Vec<_> = a
        .diagnostics()
        .iter()
        .map(|d| (d.kind.clone(), d.message.clone()))
        .collect();
    assert!(diags.is_empty(), "{diags:?}");
    // a prelude name's site is in the compiled-in text, at the declaring name: the name there, and
    // its line as far as the colon of a signature (a clause's line has none)
    let built_in = |sites: Vec<DefSite>| match sites.as_slice() {
        [DefSite::BuiltIn { name, text, span }] => {
            let (start, end) = (span.start as usize, span.end as usize);
            let line = text[..start].rfind('\n').map_or(0, |k| k + 1);
            let declares = text[line..]
                .lines()
                .next()
                .and_then(|l| l.split(" :").next());
            (*name, &text[start..end], declares.unwrap_or(""))
        }
        other => panic!("{other:?}"),
    };
    let at = off(src, "two = tr", "tr");
    assert_eq!(
        built_in(a.definition(at)),
        ("Prim.antt", "tr", "abbrev pub tr {ℓ κ}")
    );
    let h = a.hover(at).expect("hover on tr");
    assert!(
        h.declared.starts_with("(prelude) tr {ℓ κ} :"),
        "{:?}",
        h.declared
    );
    // the qualified spelling resolves to the same prelude declaration
    let src = src.replace("zero refl (suc", "zero Prim.refl (suc");
    let a = analyze(&src);
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    let at = off(&src, "zero Prim.refl", "Prim.refl");
    assert_eq!(built_in(a.definition(at)), ("Prim.antt", "refl", "  refl"));
    let h = a.hover(at).expect("hover on Prim.refl");
    assert!(
        h.declared.starts_with("(prelude) refl :"),
        "{:?}",
        h.declared
    );
    // a name of `Prim.Axiom` likewise
    let ax = "from Prim.Axiom use Lem\n\nabbrev pub lem : Type 1\nlem = Lem {0}\n";
    let at = off(ax, "= Lem", "Lem");
    assert_eq!(
        built_in(analyze(ax).definition(at)),
        ("Axiom.antt", "Lem", "abbrev pub Lem {ℓ}")
    );
    // the kernel's own `Fiber` resolves, and is declared in no text
    let fiber = "abbrev f : Type 0\nf = Fiber\n";
    let (b, at) = (analyze(fiber), off(fiber, "= Fiber", "Fiber"));
    assert!(b.tokens().iter().any(|t| t.span.start == at));
    assert!(b.definition(at).is_empty());
    // a tactic resolves likewise: its name at the head of a call and the word of the call's shape have a keyword's color
    // by that, under another name too; hover says how a call is written; a variable of the word's spelling is a variable
    let tactic = "from Prim use simp as normalize\n\nabbrev t : (x at : Type 0) → Type 0\nt x at = rw x at (normalize x at)\n";
    let c = analyze(tactic);
    assert_eq!(kind(&c, tactic, "= rw x", "rw"), Some(TokenKind::Keyword));
    assert_eq!(
        kind(&c, tactic, "rw x at (", "at"),
        Some(TokenKind::Keyword)
    );
    assert_eq!(
        kind(&c, tactic, "(normalize x", "normalize"),
        Some(TokenKind::Keyword)
    );
    assert_eq!(
        kind(&c, tactic, "normalize x at)", "at"),
        Some(TokenKind::Variable)
    );
    let at = off(tactic, "= rw x", "rw");
    assert!(c.definition(at).is_empty());
    let h = c.hover(at).expect("hover on rw");
    assert!(
        h.declared
            .contains("`rw L at h`, `rw L t` or `rw L`; then any of `steps n`"),
        "{:?}",
        h.declared
    );
}

/// A file of a library (a fixture tree with its project file, docs/packaging.md §2.2): its
/// imports resolve through the project file above it, an imported name's definition is in the
/// other file, hover shows the imported signature as written, and the module name in the
/// `import` is colored as a module and leads to the module's file.
#[test]
fn imports_resolve_across_files_in_the_editor() {
    let lib = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../fixtures/surface/libraries/basic/src");
    let path = lib.join("App/Main.antt");
    let src = std::fs::read_to_string(&path).expect("fixture");
    let (p, s) = (path.clone(), src.clone());
    let a =
        antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&p, &s, stack, None));
    assert!(a.diagnostics().is_empty(), "{:?}", a.diagnostics());
    // `double` in `six = s (s (double N.two))` is defined in Data/Nat/Double.antt
    let use_ = off(&src, "(double N.two)", "double");
    match a.definition(use_).as_slice() {
        [DefSite::OtherFile { path, .. }] => {
            assert!(path.ends_with("Data/Nat/Double.antt"), "{path}");
        }
        other => panic!("{other:?}"),
    }
    let h = a.hover(use_).expect("hover");
    assert!(
        h.declared
            .contains("(basic.Data.Nat.Double) double : ℕ → ℕ"),
        "{h:?}"
    );
    // the alias-qualified `N.two` leads to Data/Nat.antt; the module name in the import is a module
    let two = off(&src, "N.two))", "N.two");
    assert!(
        matches!(a.definition(two).as_slice(), [DefSite::OtherFile { path, .. }] if path.ends_with("Data/Nat.antt"))
    );
    let modtok = off(&src, "from basic.Data.Nat.Double", "basic.Data.Nat.Double");
    assert_eq!(
        a.tokens()
            .iter()
            .find(|t| t.span.start == modtok)
            .map(|t| t.kind),
        Some(TokenKind::Module)
    );
    let mut a = a;
    assert_eq!(
        a.changed_files(),
        Vec::new(),
        "nothing the analysis read has changed on disk"
    );
}

/// A field's name in a record term is colored as a field and leads to the field's declaration, of the record that the term is checked against. It hovers as
/// the field's signature over the type that its value is checked against, computed to its head, with the record's parameters and the earlier
/// fields' values in it. That holds also where the value is refused; and in a term that lacks a field the labels still lead to their declarations. (In a proof that is
/// a record term, a field's type is the statement that is being proved.)
#[test]
fn a_label_of_a_record_term_leads_to_its_field() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

data Is : Bool → Type 0 where
  is : (b : Bool) → Is b

record Pair (A : Type 0) : Type 0 where
  fst : A
  snd : Bool

record Other : Type 0 where
  snd : Bool

record Proved : Type 0 where
  flag : Bool
  holds : Is flag

abbrev pair : Pair Other → Pair (Pair Other)
pair p = record { snd = true; fst = p }

abbrev nested : Pair Other
nested = record { fst = record { snd = false }; snd = true }

abbrev proved : Proved
proved = record { flag = true; holds = is true }

abbrev wrong : Proved
wrong = record { flag = false; holds = true }

abbrev short : Proved
short = record { holds = is true }

abbrev Claim : Bool → Type 0
Claim b = Pair (Is b)

record Owed : Type 0 where
  owes : Claim true

abbrev owed : Pair (Is true) → Owed
owed p = record { owes = p }

Sealed : Bool → Type 0
Sealed b = Pair (Is b)

record Kept : Type 0 where
  keeps : Sealed true

abbrev kept : Sealed true → Kept
kept p = record { keeps = p }
";
    let a = analyze(src);
    let declared = |ctx: &str, field: &str| {
        let at = off(src, ctx, field) as usize;
        vec![DefSite::ThisFile(Span::new(at, at + field.len()))]
    };
    let shown = |ctx: &str, label: &str| {
        let hover = a.hover(off(src, ctx, label)).expect("a hover");
        (hover.declared, hover.instantiated)
    };
    let says = |declared: &str, here: &str| (declared.to_string(), Some(here.to_string()));
    for (ctx, label) in [("{ snd = true; fst = p }", "snd"), ("fst = p }", "fst")] {
        assert_eq!(kind(&a, src, ctx, label), Some(TokenKind::Field), "{label}");
    }
    // (written in another order than declared)
    assert_eq!(
        a.definition(off(src, "{ snd = true; fst", "snd")),
        declared("snd : Bool\n\nrecord Other", "snd")
    );
    assert_eq!(
        a.definition(off(src, "fst = p }", "fst")),
        declared("fst : A", "fst")
    );
    assert_eq!(
        shown("fst = p }", "fst"),
        says(
            "fst : A -- under record Pair (A : Type 0) : Type 0",
            "Pair Other"
        )
    );
    // (of two records' fields of one name, the one of the record that the term is checked against)
    assert_eq!(
        a.definition(off(src, "{ snd = false }", "snd")),
        declared("snd : Bool\n\nrecord Proved", "snd")
    );
    assert_eq!(
        shown("fst = record {", "fst"),
        says(
            "fst : A -- under record Pair (A : Type 0) : Type 0",
            "Other"
        )
    );
    // the earlier field's value stands in the later one's type
    assert_eq!(
        shown("holds = is true", "holds"),
        says("holds : Is flag", "Is true")
    );
    // a value that is refused leaves its label the answer
    let value = span(src, "holds = true }", "true");
    let refused: Vec<Span> = a.diagnostics().iter().map(|d| d.span).collect();
    let lacking = span(
        src,
        "record { holds = is true }",
        "record { holds = is true }",
    );
    assert_eq!(
        refused,
        [value, lacking],
        "these two are refused, and nothing else"
    );
    assert_eq!(
        shown("holds = true }", "holds"),
        says("holds : Is flag", "Is false")
    );
    // the type is computed to its head, and what stands inside it stays as it is
    assert_eq!(
        shown("owes = p", "owes"),
        says("owes : Claim true", "Pair (Is true)")
    );
    // (a definition that does not unfold there stays)
    assert_eq!(
        shown("keeps = p", "keeps"),
        says("keeps : Sealed true", "Sealed true")
    );
    // a term that lacks a field
    assert_eq!(
        a.definition(off(src, "{ holds = is true }", "holds")),
        declared("holds : Is flag", "holds")
    );
    assert_eq!(
        kind(&a, src, "{ holds = is true }", "holds"),
        Some(TokenKind::Field)
    );
}

/// A name that heads an application hovers as its signature over its type at this use: the implicit arguments are filled in as they were solved, and
/// each explicit argument stands in the types after it. That is how a reader sees what a lemma proves here.
#[test]
fn a_name_that_heads_an_application_shows_its_type_at_that_use() {
    let src = "\
data Bool : Type 0 where
  true false : Bool

data Is : Bool → Type 0 where
  is : (b : Bool) → Is b

abbrev same : {a b : Bool} → Is a → Is b → Bool
same p q = true

abbrev later : (a : Bool) {X : Type 0} → Is a → X → X
later a p x = x

infixl 6 ◌&◌
abbrev ◌&◌ : {X : Type 0} → X → X → X
x & y = x

abbrev one : Bool
one = same (is true) (is false)

abbrev two : Bool → Bool
two n = later n (is n) false

abbrev named : Bool
named = same {b = true} (is false) (is true)

abbrev short : Is false → Bool
short = same (is true)

abbrev op : Bool
op = true & false

abbrev section : Bool
section = (◌& false) true

abbrev by : ((m : Bool) → Is m) → (n : Bool) → Is n
by f n = f n

abbrev line : (i : 𝕀) (b : Bool) → Is b → Bool
line i b p = b

abbrev at0 : Bool
at0 = line 0 true (is true)

abbrev late : (n : Bool) → Is n → Bool
late n p = same (is n) p
";
    let a = analyze(src);
    assert_eq!(a.diagnostics(), Vec::new());
    let shown = |ctx: &str, name: &str| {
        let hover = a.hover(off(src, ctx, name)).expect("a hover");
        (hover.declared, hover.instantiated.expect("its type here"))
    };
    let signature = "same : {a b : Bool} → Is a → Is b → Bool".to_string();
    assert_eq!(
        shown("same (is true) (is false)", "same"),
        (signature.clone(), "Is true → Is false → Bool".to_string())
    );
    // an explicit argument stands for its binder, and an implicit one after it is filled in too
    assert_eq!(
        shown("later n (is n) false", "later").1,
        "Bool → Is n → Bool → Bool"
    );
    assert_eq!(
        shown("same {b = true}", "same").1,
        "Is false → Is true → Bool"
    );
    // what is not applied yet stays
    assert_eq!(
        shown("same (is true)\n", "same").1,
        "Is true → Is false → Bool"
    );
    assert_eq!(shown("true & false", "&").1, "Bool → Bool → Bool");
    // an implicit argument that only a later argument settles
    assert_eq!(shown("same (is n) p", "same").1, "Is n → Is n → Bool");
    // a section's type is not its operator's: the operator keeps its own
    assert_eq!(shown("(◌& false) true", "&").1, "(X : Type 0) → X → X → X");
    // a variable has no signature: its own type, and beneath it its type at this use
    assert_eq!(
        shown("= f n", "f"),
        ("(m : Bool) → Is m".to_string(), "Bool → Is n".to_string())
    );
    // where a dimension stands among the arguments, the name's own type
    assert_eq!(
        shown("line 0 true", "line").1,
        "𝕀 → (b : Bool) → Is b → Bool"
    );
}

/// A projection `.f` leads to the declaration of the field of the record that it projects from, and hovers as the field's
/// signature over its type at this use.
#[test]
fn a_projection_leads_to_its_field() {
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

record Pair (A : Type 0) : Type 0 where
  fst : A
  snd : ℕ

record Other : Type 0 where
  snd : ℕ

abbrev first : Pair ℕ → ℕ
first p = p.fst

abbrev second : Pair ℕ → Other → ℕ → ℕ
second p o n = p.snd

abbrev others : Other → ℕ
others o = suc o.snd

record Fn : Type 0 where
  app : ℕ → ℕ

abbrev run : Fn → ℕ
run f = f.app zero

abbrev tight : Pair ℕ → ℕ
tight r = r.fst

abbrev numbered : ℕ × ℕ → ℕ
numbered q = q.0

mod _ (q : Other) where
  open q use snd
  abbrev opened : ℕ
  opened = snd
";
    let a = analyze(src);
    let declared = |ctx: &str, field: &str| {
        let at = off(src, ctx, field) as usize;
        vec![DefSite::ThisFile(Span::new(at, at + field.len()))]
    };
    assert_eq!(
        a.definition(off(src, "p.fst", ".fst")),
        declared("fst : A", "fst")
    );
    // (of two records' fields of one name, the one of the record that is projected from)
    assert_eq!(
        a.definition(off(src, "n = p.snd", ".snd")),
        declared("snd : ℕ\n\nrecord Other", "snd")
    );
    assert_eq!(
        a.definition(off(src, "o.snd", ".snd")),
        declared("snd : ℕ\n\nabbrev first", "snd")
    );
    let hover = a.hover(off(src, "p.fst", ".fst")).expect("a hover");
    assert_eq!(
        (hover.declared.as_str(), hover.instantiated.as_deref()),
        (
            "fst : A -- under record Pair (A : Type 0) : Type 0",
            Some("ℕ")
        )
    );
    assert_eq!(kind(&a, src, "p.fst", ".fst"), Some(TokenKind::Projection));
    // (the variable before the dot is colored as a variable)
    assert_eq!(kind(&a, src, "= r.fst", "r"), Some(TokenKind::Variable));
    assert_eq!(
        kind(&a, src, "= r.fst", ".fst"),
        Some(TokenKind::Projection)
    );
    assert_eq!(
        a.definition(off(src, "= r.fst", "fst")),
        declared("fst : A", "fst")
    );
    assert_eq!(kind(&a, src, "= q.0", "q"), Some(TokenKind::Variable));
    assert_eq!(kind(&a, src, "= q.0", ".0"), Some(TokenKind::Projection));
    // (the dot belongs to the projection, also where no declaration stands behind the field)
    let dot = off(src, "= q.0", ".0");
    assert_eq!(a.hover(dot).expect("a hover").declared, "ℕ");
    assert_eq!(a.definition(dot), []);
    // (so behind a path)
    let far =
        "pair : Type 0 × Type 0\npair = (Unit {0}, Unit {0})\n\nt : Type 0\nt = scratch.T.pair.1\n";
    let kinds =
        ["scratch.T.pair", ".1"].map(|sub| kind(&analyze(far), far, "= scratch.T.pair.1", sub));
    assert_eq!(
        kinds,
        [TokenKind::Definition, TokenKind::Projection].map(Some)
    );
    // (on a `use` line a path's first segment may be its module, and what follows that is no projection)
    let used = "from Prim.Id use refl\n";
    assert_eq!(kind(&analyze(used), used, "Prim.Id", ".Id"), None);
    // where it heads an application its type is its own, at the dot and just past the name
    let dot = off(src, "f.app zero", ".app");
    for at in [dot, dot + ".app".len() as u32] {
        let hover = a.hover(at).expect("a hover");
        assert_eq!(hover.instantiated.as_deref(), Some("ℕ → ℕ"), "{at}");
    }
    // a name that an `open` brings is projected by its place in the `open`'s list, which leads to the field once
    for (ctx, name) in [("use snd", "snd"), ("opened = snd", "snd")] {
        assert_eq!(
            a.definition(off(src, ctx, name)),
            declared("snd : ℕ\n\nabbrev first", "snd"),
            "{ctx}"
        );
    }
}

/// A host's own project, which stands in no file ([`crate::ide::Surface::with_resolver`]). The text is analyzed as the module that the
/// host says, one that has no file, under a path that names none. An imported name leads to the imported module's file, and that file is watched; no project file is.
#[test]
fn a_host_says_which_module_a_text_is_and_no_project_file_is_asked() {
    let dir = std::env::temp_dir().join(format!("antt-ide-host-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("host")).expect("a folder is made");
    let nat = dir.join("host/Nat.antt");
    let text = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    std::fs::write(&nat, text).expect("a file is written");
    std::fs::write(dir.join("host/Lib.antt"), "pub mod Nat\n").expect("a file is written");
    let project = crate::project::Project {
        file: dir.join(crate::project::PROJECT_FILE),
        libraries: vec![crate::project::Library {
            name: "host".into(),
            source: crate::project::Source::Folder {
                src: dir.join("host"),
            },
            deps: Vec::new(),
        }],
        native_extensions: Vec::new(),
        axioms: Vec::new(),
        mounts: Vec::new(),
        unread: Vec::new(),
    };
    let made_up = dir.join("generated/Z.antt").display().to_string();
    let project_file = dir.join(crate::project::PROJECT_FILE);
    antt_terms::with_large_stack(move |stack| {
        let src = "from host.Nat use ℕ, zero\n\npub z : ℕ\nz = zero\n";
        // (left to project files, the text is no module)
        let plain = crate::ide::Surface::on_stack(stack).analyze(&made_up, src);
        let why = plain.refused().expect("no module");
        assert!(why.contains("has no project file"), "{why}");
        let surface =
            crate::ide::Surface::on_stack(stack).with_resolver(Box::new(move |path, _| {
                let stem = path.file_stem().and_then(|stem| stem.to_str());
                let modules = crate::session::ProjectModules::new(project.clone(), 0);
                Ok((
                    format!("host.generated.{}", stem.expect("a name")),
                    Box::new(modules),
                ))
            }));
        let mut a = surface.analyze(&made_up, src);
        assert_eq!(a.diagnostics(), []);
        let place = text.find("zero").expect("declared");
        assert_eq!(
            a.definition(off(src, "z = zero", "zero")),
            [DefSite::OtherFile {
                path: nat.display().to_string(),
                span: Span::new(place, place + 4),
            }]
        );
        assert_eq!(a.changed_files(), []);
        // (a project file that appears now is not watched: the host said which module the text is)
        std::fs::write(&project_file, "{\"name\": \"other\"}").expect("a file is written");
        std::fs::write(&nat, format!("{text}-- one more line\n")).expect("a file is written");
        let changed = a.changed_files();
        assert!(
            matches!(changed.as_slice(), [ReadFile::Module { name, .. }] if name == "host.Nat"),
            "{changed:?}"
        );
        // what the host calls no module is not checked, and is told why in the host's words
        let surface = crate::ide::Surface::on_stack(stack)
            .with_resolver(Box::new(|_, _| Err("this is no crate's".to_string())));
        let a = surface.analyze(&made_up, src);
        assert_eq!(a.refused().as_deref(), Some("this is no crate's"));
        assert_eq!(a.diagnostics()[0].kind, "NoModule");
        assert!(!a.tokens().is_empty());
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// The name on a `mod` line is colored as a module's name and leads to the child's file as a whole, as a module's name on a `use` line
/// does, though nothing imports the child and the check reads none of it. A line whose child has no file is refused, and its name has
/// neither color nor place.
#[test]
fn the_name_on_a_mod_line_is_a_modules_name_and_leads_to_the_childs_file() {
    use TokenKind::{Comment, Keyword, Module};
    let dir = std::env::temp_dir().join(format!("antt-ide-mod-lines-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src/A")).expect("a folder is made");
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("written");
    write(crate::project::PROJECT_FILE, r#"{"name": "l"}"#);
    let root = "-- the root\npub mod A\nmod B\nmod Gone\n\npub x : Type 1\nx = Type 0\n";
    let (a, deep) = (
        "mod Deep\n",
        "this text is not antt's, and nobody reads it\n",
    );
    write("src/Lib.antt", root);
    write("src/A.antt", a);
    write("src/B.antt", deep);
    write("src/A/Deep.antt", deep);
    let analyzed = |file: &str, text: &'static str| {
        let path = dir.join(file);
        antt_terms::with_large_stack(move |stack| {
            crate::ide::analyze_path(&path, text, stack, None)
        })
    };
    let whole = |file: &str| DefSite::OtherFile {
        path: dir.join(file).display().to_string(),
        span: Span::new(0, 0),
    };
    let mut lib = analyzed("src/Lib.antt", root);
    // every token of the header, in the text's order
    let header_ends = off(root, "\n\npub x", "\n");
    let header: Vec<(&str, TokenKind)> = (lib.tokens().iter())
        .take_while(|t| t.span.end <= header_ends)
        .map(|t| (&root[t.span.start as usize..t.span.end as usize], t.kind))
        .collect();
    assert_eq!(
        header,
        [
            ("-- the root", Comment),
            ("pub", Keyword),
            ("mod", Keyword),
            ("A", Module),
            ("mod", Keyword),
            ("B", Module),
            ("mod", Keyword),
        ]
    );
    for (line, name, file) in [
        ("pub mod A", "A", "src/A.antt"),
        ("mod B", "B", "src/B.antt"),
    ] {
        let at = off(root, line, name);
        // (the caret just past a name counts as on it)
        for at in [at, at + 1] {
            assert_eq!(lib.definition(at), [whole(file)], "{line}");
        }
        assert_eq!(lib.definition(at - 2), [], "the word `mod` leads nowhere");
        assert_eq!(lib.definition(at + 2), [], "nor does the next line");
        assert_eq!(lib.hover(at), None);
    }
    // the line that is refused: what there is at its name is the refusal
    let gone = span(root, "mod Gone", "Gone");
    assert_eq!(lib.definition(gone.start), []);
    let diagnostics = lib.diagnostics();
    let [refused] = diagnostics.as_slice() else {
        panic!("one refusal: {diagnostics:?}")
    };
    assert_eq!((refused.span, refused.kind.as_str()), (gone, "Scope"));
    assert!(refused.message.contains("it has no file"), "{refused:?}");
    // a writer of lines and columns is told of the children's files, and the analysis rests on none of them
    let files = ["src/A.antt", "src/B.antt"].map(|file| dir.join(file).display().to_string());
    assert_eq!(lib.other_files(), files);
    write(
        "src/A.antt",
        "-- another text than the analysis could have read\n",
    );
    assert_eq!(lib.changed_files(), []);
    write("src/A.antt", a);
    // the child of a module that is no root lies in the folder that is named after its parent
    let below = analyzed("src/A.antt", a);
    assert_eq!(below.diagnostics(), []);
    assert_eq!(kind(&below, a, "mod Deep", "Deep"), Some(Module));
    assert_eq!(
        below.definition(off(a, "mod Deep", "Deep")),
        [whole("src/A/Deep.antt")]
    );
    // a child that the text imports too: each of its two names is one token, and both lead to the one place. A name that is written in an escape
    // is the token with its marks, and the child's file has the name without them
    let both = "from l.C use c\npub mod C\nmod a_b\n\npub y : Type 1\ny = c\n";
    write("src/C.antt", "pub c : Type 1\nc = Type 0\n");
    write("src/a_b.antt", deep);
    let twice = analyzed("src/Lib.antt", both);
    assert_eq!(twice.diagnostics(), []);
    let modules: Vec<&str> = (twice.tokens().iter())
        .filter(|t| t.kind == Module)
        .map(|t| &both[t.span.start as usize..t.span.end as usize])
        .collect();
    assert_eq!(modules, ["l.C", "C", "a_b"]);
    for (line, name, file) in [
        ("from l.C", "l.C", "src/C.antt"),
        ("pub mod C", "C", "src/C.antt"),
        ("mod a_b", "a_b", "src/a_b.antt"),
    ] {
        assert_eq!(
            twice.definition(off(both, line, name)),
            [whole(file)],
            "{line}"
        );
    }
    let files = ["src/C.antt", "src/a_b.antt"].map(|file| dir.join(file).display().to_string());
    assert_eq!(twice.other_files(), files);
    // a line that is refused though a file lies where the child's would, here the root's own: the session's question decides, not what can be read
    let own = "mod Lib\n";
    let itself = analyzed("src/Lib.antt", own);
    let diagnostics = itself.diagnostics();
    let [refused] = diagnostics.as_slice() else {
        panic!("one refusal: {diagnostics:?}")
    };
    assert_eq!(refused.span, span(own, "mod Lib", "Lib"));
    assert!(
        (refused.message).contains("is the file of the module in whose folder it lies"),
        "{refused:?}"
    );
    assert_eq!(kind(&itself, own, "mod Lib", "Lib"), None);
    assert_eq!(itself.definition(off(own, "mod Lib", "Lib")), []);
    assert_eq!(itself.other_files(), Vec::<String>::new());
    // a text that is no module of a library is colored by its words alone: nobody was asked for its children
    let stray = analyzed("Stray.antt", a);
    assert_eq!(stray.diagnostics()[0].kind, "NoModule");
    assert_eq!(kind(&stray, a, "mod Deep", "mod"), Some(Keyword));
    assert_eq!(kind(&stray, a, "mod Deep", "Deep"), None);
    assert_eq!(stray.definition(off(a, "mod Deep", "Deep")), []);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A plug-in with the module `Fam`, a text, and its children: `Fam.Built`, which it builds, and `Fam.Text` and `Fam.Bare`, which are texts.
#[derive(Default)]
struct Family {
    /// what [`crate::plugin::Plugin::place`] was asked
    asked: crate::tests::cells::RefCell<Vec<(String, crate::session::Placed)>>,
}

impl crate::plugin::Plugin for Family {
    fn root(&self) -> &str {
        "Fam"
    }
    fn describe(&self) -> String {
        "a plug-in whose root has children".into()
    }
    fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
        let all = ["Fam.Built", "Fam.Text", "Fam.Bare"];
        Some(crate::session::Child::among(all, name))
    }
    fn module(&self, name: &str) -> Result<crate::plugin::PluginModule, String> {
        let built = match name {
            "Fam.Built" => Some(crate::plugin::BuiltModule::default()),
            "Fam" | "Fam.Text" | "Fam.Bare" => None,
            _ => return Err(format!("the family has no `{name}`")),
        };
        Ok(crate::plugin::PluginModule {
            built,
            syntax: Vec::new(),
            identity: String::new(),
            keeps_its_imports: false,
        })
    }
    fn build(
        &self,
        at: &crate::plugin::Bracket<'_>,
        _: &mut crate::plugin::Scope<'_, '_, '_>,
    ) -> Result<crate::build::Node, crate::plugin::Refusal> {
        Err(crate::plugin::Refusal::new(at.whole, "it has no syntax"))
    }
    fn format(
        &self,
        at: &crate::plugin::Bracket<'_>,
        _: &mut crate::fmt::FmtScope<'_>,
    ) -> Result<String, crate::plugin::Refusal> {
        Err(crate::plugin::Refusal::new(at.whole, "it has no syntax"))
    }
    /// As the trait has it, and noted.
    fn place(
        &self,
        name: &str,
        stated: Option<&std::path::Path>,
        at: &crate::session::Placed,
    ) -> Option<(std::path::PathBuf, crate::span::Span)> {
        (self.asked.borrow_mut()).push((name.to_string(), at.clone()));
        match at {
            crate::session::Placed::Nowhere => {
                Some((stated?.to_path_buf(), crate::span::Span::default()))
            }
            _ => None,
        }
    }
}

/// The child of a plug-in's module lies where the plug-in places the module as a whole. Where that is nowhere, a child that the plug-in
/// builds is given by its name, and a child that is a text has its color and no place. None of them is imported, so none is filled.
#[test]
fn the_name_on_a_mod_line_leads_to_a_plug_ins_child_where_the_plug_in_says() {
    const SRC: &str = "pub mod Built\npub mod Text\nmod Bare\nmod Gone\n";
    const STATED: &str = "/no/such/folder/Fam/Text.antt";
    antt_terms::with_large_stack(move |stack| {
        let family = std::sync::Arc::new(Family::default());
        let one = vec![std::sync::Arc::clone(&family) as std::sync::Arc<dyn crate::plugin::Plugin>];
        let plugins = crate::plugin::Plugins::new(one).expect("one");
        let surface = crate::ide::Surface::on_stack(stack).with_resolver(Box::new(move |_, _| {
            let none = Box::new(crate::session::MemoryModules(Default::default()));
            let mut held = crate::session::HeldTexts::new(none);
            held.hold("Fam", SRC, Some("made/up/Fam.antt".into()));
            held.hold("Fam.Text", "", Some(STATED.into()));
            held.hold("Fam.Bare", "", None);
            let resolve = crate::plugin::WithPlugins::new(Box::new(held), plugins.clone());
            Ok((
                "Fam".to_string(),
                Box::new(resolve.expect("each root is a library")),
            ))
        }));
        let a = surface.analyze("made/up/Fam.antt", SRC);
        let at = |name: &str| off(SRC, &format!("mod {name}"), name);
        let colored = |name: &str| kind(&*a, SRC, &format!("mod {name}"), name);
        let built = DefSite::Built {
            module: "Fam.Built".to_string(),
            name: None,
        };
        let text = DefSite::OtherFile {
            path: STATED.to_string(),
            span: Span::new(0, 0),
        };
        for (name, color, sites) in [
            ("Built", Some(TokenKind::Module), vec![built]),
            ("Text", Some(TokenKind::Module), vec![text]),
            ("Bare", Some(TokenKind::Module), vec![]),
            ("Gone", None, vec![]),
        ] {
            assert_eq!(
                (colored(name), a.definition(at(name))),
                (color, sites),
                "{name}"
            );
        }
        let diagnostics = a.diagnostics();
        let [refused] = diagnostics.as_slice() else {
            panic!("one refusal: {diagnostics:?}")
        };
        assert_eq!(refused.span, span(SRC, "mod Gone", "Gone"));
        assert!(
            refused.message.contains("the family has no `Fam.Gone`"),
            "{refused:?}"
        );
        assert_eq!(a.other_files(), [STATED]);
        // each child that is there was asked about once, as a whole
        let whole = |name: &str| (name.to_string(), crate::session::Placed::Nowhere);
        assert_eq!(
            family.asked.take(),
            ["Fam.Built", "Fam.Text", "Fam.Bare"].map(whole)
        );
    });
}

/// The `mod` lines of `l.F` in [`GLOBBED`]. Each test writes the other lines of that module.
const MODS_OF_F: &str = "pub mod B\npub mod C\npub mod D\npub mod E\n";
const GLOBBED_B: &str = "pub mod G\n\npub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Col : Type 0 where\n  zero : Col\n  red : Col\n\n\
     infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nm + n = m\n\nabbrev pub one : ℕ\none = suc zero\n\nabbrev pub «in» : ℕ\n«in» = one\n\n\
     abbrev hidden : ℕ\nhidden = one\n";

/// The library `l` for the tests of what a glob brings, each module by its file under `src`: `l.F`, the modules below it, and one beside it.
const GLOBBED: [(&str, &str); 8] = [
    ("Lib", "pub mod F\npub mod Other\n"),
    ("Other", "pub o : Type 1\no = Type 0\n"),
    ("F", MODS_OF_F),
    ("F/B", GLOBBED_B),
    ("F/B/G", "pub data G : Type 0 where\n  g : G\n"),
    // (it passes on a module and an item under one spelling, an item of `B`'s under its own name and one under another, and has a name that is spelled like a child of `l.F`)
    (
        "F/C",
        "pub use l.F.B.G\npub from l.F.B.G use G\npub from l.F.B use one, suc as next\n\npub data E : Type 0 where\n  e : E\n",
    ),
    ("F/D", "pub one : Type 1\none = Type 0\n"),
    ("F/E", "hidden : Type 1\nhidden = Type 0\n"),
];

/// A folder of the test `tag`'s own that holds the library `name`: `files`, each module by its file under `src`.
fn laid_out(tag: &str, name: &str, files: &[(&str, &str)]) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("antt-ide-globs-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a folder is made");
    // (the axiom of [`MARKED`], which a glob passes on)
    let project = format!(r#"{{"axioms": ["m.F.Inner.given"], "name": "{name}"}}"#);
    std::fs::write(dir.join(crate::project::PROJECT_FILE), project).expect("written");
    for (file, text) in files {
        let path = dir.join(format!("src/{file}.antt"));
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder is made");
        std::fs::write(path, text).expect("written");
    }
    dir
}

/// A folder of the test `tag`'s own that holds [`GLOBBED`].
fn globbed(tag: &str) -> std::path::PathBuf {
    laid_out(tag, "l", &GLOBBED)
}

/// The analysis of `text` as the file `file` of the library under `dir` ([`laid_out`]).
fn analyzed_at(
    dir: &std::path::Path,
    file: &str,
    text: &str,
    cache: Option<crate::session::Cache>,
) -> crate::ide::SurfaceAnalysis {
    let (path, given) = (dir.join(format!("src/{file}.antt")), text.to_string());
    antt_terms::with_large_stack(move |stack| crate::ide::analyze_path(&path, &given, stack, cache))
}

/// The analysis of `l.F` in the folder `dir` ([`globbed`]), with `lines` behind its `mod` lines, and that text.
fn analyzed_as_f(
    dir: &std::path::Path,
    lines: &str,
    cache: Option<crate::session::Cache>,
) -> (crate::ide::SurfaceAnalysis, String) {
    let text = format!("{MODS_OF_F}{lines}");
    (analyzed_at(dir, "F", &text, cache), text)
}

/// After an edit, what belongs to no declaration is answered with the edited one.
#[test]
fn an_analysis_near_an_edit_says_where_it_answers() {
    use antt_ide::FrontEnd;
    let dir = globbed("near");
    let text = "from l.F.B use ℕ, one\n\nabbrev pub a : ℕ\na = one\n\n-- c\nmod _ (n : ℕ) where\n  b : ℕ\n  b = n\n";
    let text = format!("{MODS_OF_F}{text}");
    let path = dir.join("src/F.antt").display().to_string();
    let places = ["one\n\nab", "pub a", "a = ", "-- c", "n : ℕ", "b = "];
    let answers = antt_terms::with_large_stack(move |stack| {
        let at = |it: &str| text.find(it).expect("it is there") as u32;
        let surface = crate::ide::Surface::on_stack(stack);
        let near = surface.analyze_near(&path, &text, at("a = "), false);
        places.map(|it| near.answers_at(at(it)))
    });
    assert_eq!(answers, [true, true, true, true, false, false]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A place in a file of `files`, laid out under `dir`: `sub` inside `ctx`, or the file as a whole if both are empty.
fn placed_in(
    files: &[(&str, &str)],
    dir: &std::path::Path,
    file: &str,
    ctx: &str,
    sub: &str,
) -> DefSite {
    let text = files.iter().find(|(f, _)| *f == file).expect("a file").1;
    DefSite::OtherFile {
        path: dir.join(format!("src/{file}.antt")).display().to_string(),
        span: span(text, ctx, sub),
    }
}

/// A place in a file of [`GLOBBED`] under `dir` ([`placed_in`]).
fn in_globbed(dir: &std::path::Path, file: &str, ctx: &str, sub: &str) -> DefSite {
    placed_in(&GLOBBED, dir, file, ctx, sub)
}

/// The errors of an analysis.
fn errors(a: &dyn Analysis) -> Vec<antt_ide::Diagnostic> {
    (a.diagnostics().into_iter())
        .filter(|d| d.severity == antt_ide::Severity::Error)
        .collect()
}

/// At a glob's token an analysis says what the glob brings into the file, which the text does not show: each `pub` name of the module, in the order of the names' bytes,
/// as a text writes it, with the kind and the binding sites that a leaf which names it has. Constructors that share a spelling are one name with a site each. A row
/// that denotes a module leads to the module's file as a whole, and stands behind an item of its spelling. The same holds for a glob that is `pub` and for one that
/// is not, alone and in a group, of a child and of a grandchild. One thing that two globs bring stands under both. Nothing else in the file has such an answer. None
/// of these globs joins a leaf, and each says so.
#[test]
fn at_a_globs_token_an_analysis_says_what_the_glob_brings() {
    use TokenKind::{Constructor, DataType, Definition, Module};
    let dir = globbed("brings");
    let at = |file: &str, ctx: &str, sub: &str| in_globbed(&dir, file, ctx, sub);
    let name = |name: &str, kind: TokenKind, sites: &[DefSite]| {
        antt_ide::Brought::new(name.to_string(), kind, sites.to_vec())
    };
    let (one, suc) = (at("F/B", "pub one", "one"), at("F/B", "  suc : ℕ", "suc"));
    let zeros = [
        at("F/B", "  zero : ℕ", "zero"),
        at("F/B", "  zero : Col", "zero"),
    ];
    let of_b = [
        name("Col", DataType, &[at("F/B", "data Col", "Col")]),
        name("one", Definition, std::slice::from_ref(&one)),
        name("red", Constructor, &[at("F/B", "  red", "red")]),
        name("suc", Constructor, std::slice::from_ref(&suc)),
        name("zero", Constructor, &zeros),
        name("«in»", Definition, &[at("F/B", "pub «in»", "«in»")]),
        name("ℕ", DataType, &[at("F/B", "data ℕ", "ℕ")]),
        name("◌+◌", Definition, &[at("F/B", "pub ◌+◌", "◌+◌")]),
    ];
    let of_c = [
        name("G", DataType, &[at("F/B/G", "data G", "G")]),
        name("G", Module, &[at("F/B/G", "", "")]),
        name("e", Constructor, &[at("F/C", "  e : E", "e")]),
        name("next", Constructor, &[suc]),
        name("one", Definition, &[one]),
    ];
    let of_g = [
        name("G", DataType, &[at("F/B/G", "data G", "G")]),
        name("g", Constructor, &[at("F/B/G", "  g : G", "g")]),
    ];
    for (lines, globs) in [
        ("pub use l.F.B.*\n", &[("l.F.B.*", &of_b[..])][..]),
        ("use l.F.B.*\n", &[("l.F.B.*", &of_b[..])]),
        // (a token stands right behind the glob)
        ("use l.F.B.*{- all of it -}\n", &[("l.F.B.*", &of_b[..])]),
        (
            "from l.F use C.*, B.*\n\npub two : ℕ\ntwo = next one\n",
            &[("C.*", &of_c[..]), ("B.*", &of_b[..])],
        ),
        (
            "unfoldable pub use package.l.F.B.G.*\n",
            &[("l.F.B.G.*", &of_g[..])],
        ),
    ] {
        let (a, text) = analyzed_as_f(&dir, lines, None);
        assert_eq!(a.diagnostics(), [], "{lines}");
        for &(glob, brought) in globs {
            let at = span(&text, glob, glob);
            assert_eq!(kind(&a, &text, glob, glob), Some(Module), "{glob}");
            for at in [at.start, at.end - 1] {
                assert_eq!(a.brings(at).as_deref(), Some(brought), "{lines}: {glob}");
                assert_eq!(a.joins(at), Some(Vec::new()), "{lines}: {glob}");
            }
            assert_eq!(a.brings(at.end), None, "{lines}: {glob}");
            assert_eq!(a.joins(at.end), None, "{lines}: {glob}");
        }
        // nothing but a glob's token has the answer
        let globs: Vec<Span> = globs.iter().map(|(g, _)| span(&text, g, g)).collect();
        for t in a.tokens().iter().filter(|t| !globs.contains(&t.span)) {
            assert_eq!(a.brings(t.span.start), None, "{lines}: {t:?}");
            assert_eq!(a.joins(t.span.start), None, "{lines}: {t:?}");
        }
    }
    let (a, text) = analyzed_as_f(&dir, "from l.F.B use *\n", None);
    let at = |it| a.brings(off(&text, "use *", it));
    assert_eq!((at("use"), at("*").as_deref()), (None, Some(&of_b[..])));
    // each name has the kind and the sites of a leaf that names it
    let leaves = "from l.F.B use Col, one, red, suc, zero, «in», ℕ, ◌+◌\n";
    let (a, text) = analyzed_as_f(&dir, leaves, None);
    assert_eq!(a.diagnostics(), []);
    for brought in &of_b {
        // (in the list each name stands behind a space)
        let ctx = &format!(" {}", brought.name);
        assert_eq!(
            (
                kind(&a, &text, ctx, &brought.name),
                a.definition(off(&text, ctx, &brought.name))
            ),
            (Some(brought.kind), brought.sites.clone()),
            "{}",
            brought.name
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// What the file names itself is not among what a glob brings: a spelling that a leaf names, that the file declares, or that a `mod` line has, and a module that a
/// leaf brings under whatever name. A leaf that gives a thing another name covers that name alone.
#[test]
fn what_the_file_names_itself_is_not_among_what_a_glob_brings() {
    use TokenKind::{Constructor, DataType, Definition, Module};
    let dir = globbed("covered");
    let names = |lines: &str, glob: &str| -> Vec<(String, TokenKind)> {
        let (a, text) = analyzed_as_f(&dir, lines, None);
        assert_eq!(errors(&a), [], "{lines}");
        let brought = a.brings(off(&text, glob, glob)).expect("a glob");
        brought.into_iter().map(|b| (b.name, b.kind)).collect()
    };
    let all = ["Col", "one", "red", "suc", "zero", "«in»", "ℕ", "◌+◌"];
    for (lines, gone) in [
        ("pub from l.F.B use *\n", &[][..]),
        (
            "pub from l.F.B use *\nfrom l.F.B use one, zero\n",
            &["one", "zero"],
        ),
        ("from l.F.B use «in»\npub from l.F.B use *\n", &["«in»"]),
        ("from l.F.B use *\n\npub red : ℕ\nred = one\n", &["red"]),
        (
            "from l.F.B use *\nfrom l.F.B use one as uno\n\npub x : ℕ\nx = uno + one\n",
            &[],
        ),
        ("from l.F.B use *\nfrom l.F.D use one\n", &["one"]),
    ] {
        let brought: Vec<String> = (names(lines, "l.F.B use *").into_iter())
            .map(|(name, _)| name)
            .collect();
        let left: Vec<&str> = (all.into_iter())
            .filter(|name| !gone.contains(name))
            .collect();
        assert_eq!(brought, left, "{lines}");
    }
    // (`E` of `l.F.C` is spelled like a child of `l.F`)
    let of_c = |module: bool| -> Vec<(String, TokenKind)> {
        [
            ("G", DataType),
            ("G", Module),
            ("e", Constructor),
            ("next", Constructor),
            ("one", Definition),
        ]
        .into_iter()
        .filter(|(_, kind)| module || *kind != Module)
        .map(|(name, kind)| (name.to_string(), kind))
        .collect()
    };
    assert_eq!(names("from l.F.C use *\n", "l.F.C use *"), of_c(true));
    for leaf in ["use l.F.B.G as H", "use l.F.B.G"] {
        let lines = format!("from l.F.C use *\n{leaf}\n");
        assert_eq!(names(&lines, "l.F.C use *"), of_c(false), "{leaf}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// A glob that brings nothing has an empty answer. A glob that is refused has none, nor has one that was never read, while a glob that was read before the refusal
/// keeps its own. An error further down in the file takes nothing from the answer. What a glob joins is told exactly where what it brings is.
#[test]
fn a_glob_that_brings_nothing_says_so_and_one_that_is_refused_says_nothing() {
    let dir = globbed("refused");
    let (a, text) = analyzed_as_f(&dir, "pub from l.F.E use *\n", None);
    assert_eq!(a.diagnostics(), []);
    assert_eq!(a.brings(off(&text, "l.F.E use *", "l")), Some(Vec::new()));
    assert_eq!(a.joins(off(&text, "l.F.E use *", "l")), Some(Vec::new()));
    let (a, text) = analyzed_as_f(&dir, "from l.F.B use *\n", None);
    let whole = a.brings(off(&text, "l.F.B use *", "l"));
    assert_eq!(whole.as_ref().map(Vec::len), Some(8));
    for (lines, refused, says) in [
        (
            "from l.F.B use *\nfrom l.F.D use *\n",
            "l.F.D use *",
            "`one` comes by two globs and means two things",
        ),
        (
            "from l.F.B use *\nfrom l.Other use *\n",
            "l.Other use *",
            "`l.Other` does not stand below `l.F`",
        ),
        (
            "from l.F.B use *\nfrom l.F.B.ℕ use *\n",
            "l.F.B.ℕ use *",
            "has `ℕ`, which is no module",
        ),
    ] {
        let (a, text) = analyzed_as_f(&dir, lines, None);
        let diagnostics = a.diagnostics();
        assert!(
            diagnostics.iter().any(|d| d.message.contains(says)),
            "{lines}: {diagnostics:?}"
        );
        assert_eq!(a.brings(off(&text, refused, refused)), None, "{lines}");
        assert_eq!(a.joins(off(&text, refused, refused)), None, "{lines}");
        // (the globs are read in written order when the header has ended)
        assert_eq!(a.brings(off(&text, "l.F.B use *", "l")), whole, "{lines}");
        let joined = a.joins(off(&text, "l.F.B use *", "l"));
        assert_eq!(joined, Some(Vec::new()), "{lines}");
    }
    // the reading of a header ends at a refusal that stops the file: a glob behind a refused one is not read, and no glob is where another line is refused
    for (lines, unread) in [
        (
            "from l.F.B use *\nfrom l.F.D use *\nfrom l.F.E use *\n",
            "l.F.E use *",
        ),
        ("from l.F.B use *\npub from l.F.B use nope\n", "l.F.B use *"),
    ] {
        let (a, text) = analyzed_as_f(&dir, lines, None);
        assert!(!a.diagnostics().is_empty(), "{lines}");
        assert_eq!(a.brings(off(&text, unread, unread)), None, "{lines}");
        assert_eq!(a.joins(off(&text, unread, unread)), None, "{lines}");
        let path = unread.trim_end_matches(" use *");
        assert_eq!(kind(&a, &text, unread, path), None, "{lines}");
    }
    for lines in [
        "from l.F.B use *\n\npub x : ℕ\nx = nope\n",
        "from l.F.B use *\n\npub x : (\n",
        "from l.F.B use *\n\npub x : ℕ\nx = red\n\npub y : ℕ\ny = ?\n",
    ] {
        let (a, text) = analyzed_as_f(&dir, lines, None);
        assert!(!a.diagnostics().is_empty(), "{lines}");
        assert_eq!(a.brings(off(&text, "l.F.B use *", "l")), whole, "{lines}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// What a glob brings and what it joins are told alike whether the modules that it leads to are elaborated in this analysis or loaded from the cache.
#[test]
fn what_a_glob_brings_is_told_alike_over_the_cache() {
    let dir = globbed("cache");
    let cache = || crate::session::Cache {
        dir: dir.join("cache"),
        threads: 0,
    };
    // (`l.F.C` passes `one` of `l.F.B` on)
    let lines = "unfoldable pub from l.F use B.*, C.*, E.*\nfrom l.F.B use one\n";
    let told = |cache: Option<crate::session::Cache>| {
        let (a, text) = analyzed_as_f(&dir, lines, cache);
        assert_eq!(a.diagnostics(), []);
        ["B.*", "C.*", "E.*"].map(|glob| {
            let at = off(&text, glob, glob);
            (a.brings(at).expect("a glob"), a.joins(at).expect("a glob"))
        })
    };
    let from_source = told(None);
    assert_eq!(
        (from_source.each_ref()).map(|(brought, joined)| (brought.len(), joined.len())),
        [(7, 1), (4, 1), (0, 0)]
    );
    // (`l.F.C`'s line is a plain `pub use`)
    let unfoldable = [0, 1].map(|glob| from_source[glob].1[0].unfoldable);
    assert_eq!(unfoldable, [true, false]);
    // the first analysis over the cache fills it, and the second loads every module from it
    assert_eq!(told(Some(cache())), from_source);
    let (path, text) = (dir.join("src/F.antt"), format!("{MODS_OF_F}{lines}"));
    let c = cache();
    let origins = antt_terms::with_large_stack(move |stack| {
        let options = crate::session::CheckOptions {
            record_info: true,
            cache: Some(c),
            ..crate::session::CheckOptions::on(stack)
        };
        let checked = crate::session::check_path(&path, &text, options);
        (checked.modules.iter())
            .map(|m| (m.name.clone(), m.origin.clone()))
            .collect::<Vec<_>>()
    });
    assert!(!origins.is_empty());
    for (name, origin) in &origins {
        assert!(
            matches!(origin, crate::session::ModuleOrigin::Artifact { .. }),
            "{name}: {origin:?}"
        );
    }
    assert_eq!(told(Some(cache())), from_source);
    let _ = std::fs::remove_dir_all(&dir);
}

/// The `mod` lines of `m.F` in [`MARKED`]. Each test writes the other lines of that module.
const MODS_OF_MARKED_F: &str = "mod Inner\nmod Sh\nmod Un\n";

/// The library `m` for the tests of what a glob's marks do, each module by its file under `src`: `m.F`, three modules below it, and two beside it.
const MARKED: [(&str, &str); 7] = [
    ("Lib", "pub mod F\npub mod Src\npub mod Probe\n"),
    ("Src", "unfoldable pub u : Type 1\nu = Type 0\n"),
    ("Probe", "-- (each test gives its text)\n"),
    ("F", MODS_OF_MARKED_F),
    // (a module; a definition that whoever names it may unfold, one that only the family may, and one that unfolds everywhere; what has no body)
    (
        "F/Inner",
        "pub use m.Src\n\nunfoldable pub routed : Type 1\nrouted = Type 0\n\npub kept : Type 1\nkept = Type 0\n\nabbrev pub short : Type 1\nshort = Type 0\n\n\
         axiom pub given : Type 1\n\npub data D : Type 0 where\n  d : D\n\npub data E : Type 0 where\n  d : E\n",
    ),
    // (each passes `u` on, the first without the right to unfold it)
    ("F/Sh", "pub from m.Src use u\n"),
    ("F/Un", "pub use m.Src\nunfoldable pub from m.Src use u\n"),
];

/// The marks that a `use` line may have.
const MARKS: [&str; 4] = ["", "pub ", "unfoldable ", "unfoldable pub "];

/// What `m.Probe`, which stands beside `m.F`, gets through `m.F` where that module's text is `f`: whether it may have the line `line`,
/// so the row is `pub`, and whether it may also pass on the right to unfold it, so the row has that right too.
fn seen_from_beside(dir: &std::path::Path, f: &str, line: &str) -> (bool, bool) {
    std::fs::write(dir.join("src/F.antt"), f).expect("written");
    let taken = |marks: &str| {
        let line = format!("{marks}{line}\n");
        errors(&analyzed_at(dir, "Probe", &line, None)).is_empty()
    };
    (taken(""), taken("unfoldable "))
}

/// Each name that a glob brings says whether the glob passes on the right to unfold it. A glob that is not marked `unfoldable` does so for none. One that is marked does
/// so where the other module's row has the right: not for a definition that only that module's family may unfold, nor for one that the other module itself passes on
/// by a plain `pub use`, nor for what has no body. So the line's own mark does not tell. What is told is what a module beside the file finds.
#[test]
fn what_a_glob_brings_says_whether_it_comes_unfoldable() {
    use TokenKind::{Constructor, DataType, Definition, Module};
    let dir = laid_out("unfoldable", "m", &MARKED);
    let at = |file: &str, ctx: &str, sub: &str| placed_in(&MARKED, &dir, file, ctx, sub);
    let name =
        |name: &str, kind: TokenKind, sites: &[DefSite], unfoldable: bool| antt_ide::Brought {
            unfoldable,
            ..antt_ide::Brought::new(name.to_string(), kind, sites.to_vec())
        };
    let inner = |ctx: &str, sub: &str| [at("F/Inner", ctx, sub)];
    for marks in MARKS {
        let marked = marks.contains("unfoldable");
        let of_inner = [
            name("D", DataType, &inner("data D", "D"), false),
            name("E", DataType, &inner("data E", "E"), false),
            name("Src", Module, &[at("Src", "", "")], false),
            name(
                "d",
                Constructor,
                &[inner("  d : D", "d"), inner("  d : E", "d")].concat(),
                false,
            ),
            name("given", Definition, &inner("pub given", "given"), false),
            name("kept", Definition, &inner("pub kept", "kept"), false),
            name("routed", Definition, &inner("pub routed", "routed"), marked),
            name("short", Definition, &inner("pub short", "short"), marked),
        ];
        let text = format!("{MODS_OF_MARKED_F}{marks}from m.F.Inner use *\n");
        let a = analyzed_at(&dir, "F", &text, None);
        assert_eq!(errors(&a), [], "{marks}");
        let glob = off(&text, "m.F.Inner use *", "m");
        assert_eq!(a.brings(glob).as_deref(), Some(&of_inner[..]), "{marks}");
        assert_eq!(a.joins(glob), Some(Vec::new()), "{marks}");
        let public = marks.contains("pub");
        for brought in of_inner.iter().filter(|b| b.kind == Definition) {
            assert_eq!(
                seen_from_beside(&dir, &text, &format!("from m.F use {}", brought.name)),
                (public, public && brought.unfoldable),
                "{marks}: {}",
                brought.name
            );
        }
    }
    // `m.Src` marks `u`. `m.F.Sh` passes it on by a plain `pub use`, and `m.F.Un` by a marked one
    for (child, unfoldable) in [("Sh", false), ("Un", true)] {
        let text = format!("{MODS_OF_MARKED_F}unfoldable pub from m.F.{child} use *\n");
        let a = analyzed_at(&dir, "F", &text, None);
        assert_eq!(errors(&a), [], "{child}");
        let brought = a.brings(off(&text, "m.F.", "m")).expect("a glob");
        let u = name("u", Definition, &[at("Src", "u : Type 1", "u")], unfoldable);
        assert_eq!(brought.last(), Some(&u), "{child}");
        let seen = seen_from_beside(&dir, &text, "from m.F use u");
        assert_eq!(seen, (true, unfoldable), "{child}");
    }
    // (a leaf with the mark is refused where the glob passes on less, so only a glob's line can say more than it does)
    let text = format!("{MODS_OF_MARKED_F}unfoldable pub from m.F.Sh use u\n");
    let refused = errors(&analyzed_at(&dir, "F", &text, None));
    assert!(
        matches!(&refused[..], [d] if d.message.contains("`u` cannot be unfolded from here")),
        "{refused:?}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A glob says which rows of the file's leaves it joins: where a leaf names the very thing that the glob would bring under that spelling, the glob does not bring it,
/// and the two lines make one row with the marks of both. Each such name says what the glob passes on of the right to unfold it, as a name that is brought does. Whatever
/// marks the two lines have and whichever is written first, the row is `pub` if either line is, and has the right to unfold if the leaf is marked or the glob's entry
/// says so: that is what a module beside the file finds.
#[test]
fn a_glob_says_which_leaves_it_joins() {
    let dir = laid_out("joins", "m", &MARKED);
    let glob = "m.F.Inner use *";
    // (a leaf takes the mark only where the row has the right)
    for (name, has_the_right, of_a_leaf) in
        [("routed", true, &MARKS[..]), ("kept", false, &MARKS[..2])]
    {
        let site = placed_in(&MARKED, &dir, "F/Inner", &format!("pub {name}"), name);
        let pairs =
            (of_a_leaf.iter()).flat_map(|leaf| MARKS.iter().map(move |glob| (*leaf, *glob)));
        for (of_the_leaf, of_the_glob) in pairs {
            let leaf = format!("{of_the_leaf}from m.F.Inner use {name}\n");
            let unfoldable = has_the_right && of_the_glob.contains("unfoldable");
            let joined = antt_ide::Brought {
                unfoldable,
                ..antt_ide::Brought::new(
                    name.to_string(),
                    TokenKind::Definition,
                    vec![site.clone()],
                )
            };
            let mut text = String::new();
            for lines in [
                format!("{leaf}{of_the_glob}from {glob}\n"),
                format!("{of_the_glob}from {glob}\n{leaf}"),
            ] {
                text = format!("{MODS_OF_MARKED_F}{lines}");
                let a = analyzed_at(&dir, "F", &text, None);
                assert_eq!(errors(&a), [], "{lines}");
                let at = off(&text, glob, glob);
                let told = a.joins(at);
                assert_eq!(
                    told.as_deref(),
                    Some(std::slice::from_ref(&joined)),
                    "{lines}"
                );
                let brought = a.brings(at).expect("a glob");
                assert_eq!(brought.len(), 7, "{lines}");
                assert!(brought.iter().all(|b| b.name != name), "{lines}");
            }
            let public = of_the_leaf.contains("pub") || of_the_glob.contains("pub");
            let unfolds = of_the_leaf.contains("unfoldable") || unfoldable;
            assert_eq!(
                seen_from_beside(&dir, &text, &format!("from m.F use {name}")),
                (public, public && unfolds),
                "{text}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// What a glob joins is a row that a leaf made for the same thing under the same spelling, an item's or a module's, and nothing else that covers the glob's name.
/// Constructors that share a name are one entry. One thing that two globs bring stands under what each brings, with that glob's own word on unfolding, and under
/// what neither joins; a leaf that names it is joined by both.
#[test]
fn a_glob_joins_a_leaf_of_the_same_thing_alone() {
    use TokenKind::{Constructor, Definition, Module};
    let dir = laid_out("joined", "m", &MARKED);
    type Names = Vec<(String, TokenKind, bool)>;
    // what the glob `glob` of `m.F` brings and what it joins, where `lines` stand behind that module's `mod` lines
    let told = |lines: &str, glob: &str| -> (Names, Vec<antt_ide::Brought>) {
        let text = format!("{MODS_OF_MARKED_F}{lines}");
        let a = analyzed_at(&dir, "F", &text, None);
        assert_eq!(errors(&a), [], "{lines}");
        let at = off(&text, glob, glob);
        let brought = a.brings(at).expect("a glob").into_iter();
        (
            brought.map(|b| (b.name, b.kind, b.unfoldable)).collect(),
            a.joins(at).expect("a glob"),
        )
    };
    let seen = |lines: &str, line: &str| {
        seen_from_beside(&dir, &format!("{MODS_OF_MARKED_F}{lines}"), line)
    };
    let has = |names: &Names, name: &str| names.iter().any(|(n, ..)| n == name);
    let at = |file: &str, ctx: &str, sub: &str| placed_in(&MARKED, &dir, file, ctx, sub);
    let entry =
