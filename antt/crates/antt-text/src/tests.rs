// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::digest::Hashed as _;
use crate::{FrontErrorKind, Session, door};
use antt_terms::{ErrorKind, StackBudget};

#[path = "../tests/common/judged.rs"]
mod judged;
pub(crate) use judged::judged;

fn opened(fresh: antt_terms::Globals) -> Session {
    Session::with_globals(judged(fresh))
}

fn session(stack: StackBudget) -> Session {
    opened(antt_terms::Globals::on(stack))
}

fn load(src: &str) -> Result<Session, crate::FrontError> {
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    s.load(src)?;
    Ok(s)
}

/// The body of a definition, printed as it stands.
fn body(s: &Session, name: &str) -> String {
    (s.normal_form(name, as_it_stands)).unwrap_or_else(|e| panic!("{}", e.message))
}

fn as_it_stands(
    g: &antt_terms::Globals,
    d: antt_terms::syntax::DefId,
) -> Result<antt_terms::syntax::TmId, crate::refusal::Refusal> {
    Ok(g.def(d).and_then(|it| it.body.term()).expect("a body"))
}

fn kind(src: &str) -> (FrontErrorKind, Option<(usize, usize)>) {
    match load(src) {
        Ok(_) => panic!("accepted, but a rejection was expected:\n{src}"),
        Err(e) => (e.kind, e.pos),
    }
}

/// The rejection's kind and message.
fn rejection(src: &str) -> (FrontErrorKind, String) {
    match load(src) {
        Ok(_) => panic!("accepted, but a rejection was expected:\n{src}"),
        Err(e) => (e.kind, e.message),
    }
}

const CHURCH: &str = "\
-- Church numerals over glued definitions
Nat : Type 1
Nat = (N : Type 0) → (N → N) → N → N

five : Nat
five = λ N s z. s (s (s (s (s z))))

add : Nat → Nat → Nat
add = λ m n N s z. m N s (n N s z)

mul : Nat → Nat → Nat
mul = λ m n N s z. m N (n N s) z

ten : Nat
ten = add five five

hundred : Nat
hundred = mul ten ten

-- η over a glued definition: λ x. add x  is  add
addEta : Nat → Nat → Nat
addEta = λ x. add x
";

#[test]
fn church_file_loads() {
    let s = load(CHURCH).unwrap();
    assert_eq!(s.items().len(), 7);
    assert_eq!(
        s.type_of("add", StackBudget::UNLIMITED).unwrap(),
        "Nat → Nat → Nat"
    );
}

#[test]
fn level_parameters_and_instantiation() {
    let s = load(
        "id {α} : (A : Type α) → A → A
id = λ A x. x

const {α β} : (A : Type α) (B : Type β) → A → B → A
const = λ A B x y. x

idid : (A : Type 3) → A → A
idid = id {4} ((A : Type 3) → A → A) (id {3})

-- Type (1 ⊔ (α+1)) and Type (α+1) are the same universe
T {α} : Type ((1 ⊔ (α + 1)) + 1)
T = Type (α + 1)
",
    )
    .unwrap();
    assert_eq!(
        s.type_of("const", StackBudget::UNLIMITED).unwrap(),
        "(A : Type α) → (B : Type β) → A → B → A"
    );
    assert_eq!(
        s.type_of("T", StackBudget::UNLIMITED).unwrap(),
        "Type (α + 2)"
    );
}

#[test]
fn records_parse_check_and_project() {
    let s = load(
        "Pointed : Type 1
Pointed = {A : Type 0; a : A}

mk : (N : Type 0) → N → Pointed
mk = λ N n. record {A = N; a = n}

point : (p : Pointed) → p.A
point = λ p. p.a

-- a record type passed as an argument is not mistaken for level arguments
K : Type 1 → Type 1
K = λ X. X
KP : Type 1
KP = K {A : Type 0; a : A}
",
    )
    .unwrap();
    assert_eq!(body(&s, "KP"), "K {A : Type 0; a : A}");
    assert_eq!(
        s.type_of("point", StackBudget::UNLIMITED).unwrap(),
        "(p : Pointed) → p.A"
    );
}

#[test]
fn front_end_errors_have_kinds_and_positions() {
    // unbound name (a later definition), reported at the use
    let (k, pos) = kind("a : Type 1\na = b\nb : Type 1\nb = Type 0\n");
    assert_eq!(k, FrontErrorKind::UnboundName);
    assert_eq!(pos, Some((2, 5)));
    // a definition mentioning itself
    assert_eq!(
        kind("loop : Type 0\nloop = loop\n").0,
        FrontErrorKind::UnboundName
    );
    // unknown level parameter
    assert_eq!(
        kind("u : Type (β + 1)\nu = Type β\n").0,
        FrontErrorKind::UnboundName
    );
    // parse errors
    assert_eq!(kind("x : Type 0 Type\nx = x\n").0, FrontErrorKind::Parse);
    assert_eq!(kind("x : Type 1\ny = Type 0\n").0, FrontErrorKind::Parse); // signature/definition name mismatch
    assert_eq!(kind("x : Type 1\n").0, FrontErrorKind::Parse); // no defining equation
    assert_eq!(kind("x : Type 1\nx = λ. x\n").0, FrontErrorKind::Parse);
    // kernel errors pass through with their kind, positioned at the declaration
    let (k, pos) = kind("A : Type 1\nA = Type 0\n\nU : Type 0\nU = Type 0\n");
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    assert_eq!(pos, Some((4, 1)));
    assert_eq!(
        kind("h : Type 1\nh = ?\n").0,
        FrontErrorKind::Kernel(ErrorKind::MetaInKernel)
    );
    assert_eq!(
        kind("l : Type 1\nl = let x : Type 0 = Type 0 in x\n").0,
        FrontErrorKind::Kernel(ErrorKind::TypeMismatch)
    );
}

/// A system has no trailing bar: after `|` a face must stand. (After the FIRST face's bar the reader
/// took `]`, by way of the list that may be empty, `[ ]`; after a later one it never did.)
#[test]
fn a_systems_trailing_bar_is_refused() {
    let sys = |s: &str| format!("t : (A : Type 0) → (a : A) → A\nt = λ A a. {s}\n");
    for (s, col) in [
        ("[⊤ ↦ a | ]", 21),
        ("[⊤ ↦ a |]", 20),
        ("[⊤ ↦ a | ⊤ ↦ a | ]", 29),
    ] {
        let e = load(&sys(s)).err().expect(s);
        assert_eq!(e.kind, crate::FrontErrorKind::Parse, "{s}: {e}");
        assert_eq!(e.pos, Some((2, col)), "{s}: {e}");
    }
    let e = load(&sys("[⊤ ↦ a | ]")).err().expect("refused");
    assert!(
        e.message
            .starts_with("a face `φ ↦ t` is expected after `|`"),
        "{e}"
    );
    // a path constructor's boundary is read the same way
    let hit = |b: &str| format!("data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S {b}\n");
    let e = load(&hit("[i = 0 ↦ base | ]")).err().expect("refused");
    assert!(
        e.message
            .starts_with("a face `φ ↦ t` is expected after `|`"),
        "{e}"
    );
    load(&hit("[i = 0 ↦ base | i = 1 ↦ base]")).unwrap();
    load(&sys("[⊤ ↦ a]")).unwrap();
    load(&sys("[⊤ ↦ a | ⊤ ↦ a]")).unwrap();
}

/// An annotated λ binder names at least one variable: an empty group binds nothing, so a name dropped
/// from one would go unseen. Refused where the first name should stand, wherever the group stands
/// among the binders.
#[test]
fn an_empty_binder_group_is_refused() {
    for (body, col) in [
        ("λ A ( : 𝕀). A", 11),
        ("λ ( : 𝕀) A. A", 9),
        ("λ ( : 𝕀). Type 0", 9),
        ("λ A ( : 𝔽). A", 11),
        ("λ A (i : 𝕀) ( : 𝕀). A", 19),
        ("λ A (). A", 10),
    ] {
        let e = load(&format!("t : Type 0 → Type 0\nt = {body}\n"))
            .err()
            .expect(body);
        assert_eq!(e.kind, crate::FrontErrorKind::Parse, "{body}: {e}");
        assert_eq!(e.pos, Some((2, col)), "{body}: {e}");
        assert!(
            e.message
                .starts_with("an annotated λ binder names at least one"),
            "{body}: {e}"
        );
    }
    load("t : Type 0 → 𝕀 → 𝕀 → Type 0\nt = λ A (i j : 𝕀). A\n").unwrap();
}

#[test]
fn layout_comments_and_dots() {
    let s = load(
        "{- a block comment
spanning an unindented line
-}
-- a definition may span indented lines; comments may sit anywhere
pair : (A : Type 0)
       (B : Type 0)
     → Type 0              -- the codomain
pair = λ A B.
  {fst : A;   {- inline -}
   snd : B}

swap : (A B : Type 0) → pair A B → pair B A
swap = λ A B p. record {fst = p.snd; snd = p.fst}
",
    )
    .unwrap();
    assert_eq!(
        s.type_of("swap", StackBudget::UNLIMITED).unwrap(),
        "(A : Type 0) → (B : Type 0) → pair A B → pair B A"
    );
    // a dot ends a binder's names, with white space after it, or begins a projection, with none
    // around it; any other dot is an error at the dot
    let id = |body: &str| format!("N : Type 1\nN = Type 0\nq : N → N\nq = {body}\n");
    for body in [
        "λ p. p",
        "λ p .\n  p",
        "λ p.{- c -} p",
        "λ p.{--}p",
        "λ p.\n  p",
    ] {
        load(&id(body)).unwrap_or_else(|e| panic!("{body}: {e}"));
    }
    for body in [
        "λ p .p",
        "λ p.(p)",
        "λ p.λ r. r",
        "λ p.?",
        "λ p.{a : N}",
        "λ p.[]",
        "λ p..",
    ] {
        let src = id(body);
        let e = load(&src).err().unwrap_or_else(|| panic!("{body}: loaded"));
        assert_eq!(e.kind, FrontErrorKind::Parse, "{body}: {e}");
        assert!(
            e.message
                .starts_with("a dot must be followed by white space"),
            "{body}: {e}"
        );
        assert_eq!(e.span.map(|s| s.0), src.find('.'), "{body}: {e}");
    }
    // likewise before a quoted field's name: `p."snd"` is the projection, `p ."snd"` is not
    let proj = |p: &str| {
        format!("R : Type 1\nR = {{fst : Type 0; snd : Type 0}}\nq : R → Type 0\nq = λ p. {p}\n")
    };
    load(&proj("p.\"snd\"")).unwrap();
    load(&proj("p.snd")).unwrap();
    for p in ["p .\"snd\"", "p .snd", "p. \"snd\""] {
        assert_eq!(kind(&proj(p)).0, FrontErrorKind::Parse, "{p}");
    }
    // what parts a projection's dot from its term is white space right before the dot: a comment
    // that touches the dot does not
    load(&proj("p {- c -}.snd")).unwrap();
    // a dot that is the text's last character is a binder's: the parser then misses the body
    let e = load("q : Type 1\nq = λ p.").err().expect("no body");
    assert!(!e.message.starts_with("a dot must"), "{e}");
    // a `⟩` that touches the dot is no white space
    assert!(crate::lexer::lex("⟨i.⟩", 0, "⟨i.⟩".len()).is_err());
}

/// Print ∘ parse round trip: every definition of every accept fixture,
/// printed back from the kernel's terms (type and body) and loaded into a fresh session, is
/// accepted again and prints identically. Exercises the printer's precedence, naming and
/// level syntax against the parser's.
#[test]
fn printed_definitions_reparse_and_recheck() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
    let mut files = Vec::new();
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(dir).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out)
            } else if p.extension().is_some_and(|x| x == "antt") {
                out.push(p)
            }
        }
    }
    walk(&root, &mut files);
    assert!(!files.is_empty());
    for path in files {
        let src = std::fs::read_to_string(&path).unwrap();
        let first = load(&src).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let reprint = |s: &Session| s.print_all(StackBudget::UNLIMITED).unwrap();
        let text1 = reprint(&first);
        let second = load(&text1).unwrap_or_else(|e| {
            panic!(
                "{}: reprint does not load: {e}\n---\n{text1}",
                path.display()
            )
        });
        let text2 = reprint(&second);
        assert_eq!(
            text1,
            text2,
            "{}: printing is not stable under reparse",
            path.display()
        );
    }
}

/// Corners of the text layer, pinned.
#[test]
fn grouped_binders_weaken_the_shared_domain() {
    // (A B : A) → … : B's domain is the OUTER A (here: Type 0), not the binder A just introduced
    let s = load("A : Type 1\nA = Type 0\n\nf : (A B : A) → Type 0\nf = λ x y. x\n").unwrap();
    // both domains are the outer A (printed as arrows since neither binder is used)
    assert_eq!(
        s.type_of("f", StackBudget::UNLIMITED).unwrap(),
        "A → A → Type 0"
    );
    // and when the binders are used: (A' B : A) → … prints with the outer A intact
    let s = load(
        "A : Type 1
A = Type 0

P : A → A → Type 2
P = λ a b. Type 1

g : (a b : A) → P a b
g = λ a b. Type 0
",
    )
    .unwrap();
    assert_eq!(
        s.type_of("g", StackBudget::UNLIMITED).unwrap(),
        "(a : A) → (b : A) → P a b"
    );
    // and a later binder of the group cannot see an earlier one
    assert_eq!(
        kind("g : (x y : x) → Type 0\ng = λ a b. Type 0\n").0,
        FrontErrorKind::UnboundName
    );
}

/// Groups nested in one another's types double the reading at each level. The reader stops at the step limit, before the kernel is asked.
#[test]
fn a_nest_of_binder_groups_meets_the_step_limit() {
    use antt_terms::{Globals, store::Limits};
    let read = |levels: usize| {
        let nest = (0..levels).fold("Type 0".to_string(), |t, _| format!("(a b : {t}) → Type 0"));
        let limits = Limits::on(StackBudget::UNLIMITED).with_max_steps(100_000);
        let mut s = opened(Globals::with_limits(limits));
        s.load(&format!("T : Type 1\nT = {nest}\n")).map(|_| ())
    };
    assert!(read(8).is_ok());
    let e = read(18).expect_err("refused");
    let steps = Some(antt_terms::store::Resource::Steps);
    assert_eq!((e.kind, e.limit), (FrontErrorKind::ResourceLimit, steps));
}

/// Block comments nest, and the lexer and the cut into declarations agree on where one ends.
#[test]
fn block_comments_nest() {
    use crate::lexer::{block_comment_end, blocks, lex_with_comments};
    for (src, end) in [
        ("{--}", Some(4)),
        ("{- a -} b", Some(7)),
        ("{- {- -} -} b", Some(11)),
        ("{-{--}-}", Some(8)),
        ("{- ℕ {- ℕ -} ℕ -}-}", Some(23)),
        // an opener uses up its two characters, at any depth
        ("{-}", None),
        ("{-{-}-}", None),
        ("{- {- -}", None),
        ("{-", None),
    ] {
        assert_eq!(block_comment_end(src, 0), end, "{src:?}");
        match end {
            Some(end) => {
                let comments = lex_with_comments(src, 0, end).unwrap().comments;
                assert_eq!(
                    comments
                        .iter()
                        .map(|c| (c.start, c.end))
                        .collect::<Vec<_>>(),
                    [(0, end)],
                    "{src:?}"
                );
            }
            None => {
                let e = lex_with_comments(src, 0, src.len()).err().expect("lexed");
                assert_eq!(
                    (e.kind, e.pos),
                    (FrontErrorKind::Parse, Some((1, 1))),
                    "{src:?}"
                );
            }
        }
    }
    // an unindented line inside the outer comment, after the inner one has closed, starts nothing
    let src =
        "a : Type 1\na = Type 0\n{- {- -}\nb : Type 1\nb = Type 0\n-- -}\nc : Type 1\nc = a\n";
    let starts: Vec<usize> = blocks(src).iter().map(|b| b.0).collect();
    assert_eq!(
        starts,
        ["a :", "a =", "c :", "c ="].map(|line| src.find(line).unwrap())
    );
    let s = load(src).unwrap();
    assert_eq!(s.items().len(), 2);
    assert!(s.globals().lookup("b").is_none());
    // code resumes on the line where the outer comment closes
    let s = load("{- {- -}\n-} -- c\nU : Type 1\nU = {- {- -} -} Type 0\n").unwrap();
    assert_eq!(s.items().len(), 1);
}

/// The cut into declarations and the lexer read a text alike. A declaration starts at each token
/// that begins a line, and nowhere else; and read piece by piece (what stands before the first
/// declaration, then each declaration), a text gives the tokens, the comments and the error that it
/// gives read in one go. Held of every text up to a length over five small alphabets: the three
/// characters comments are made of, the newline and a letter; those and the space; those and the
/// double quote; and what else can stand before a `--` or a `{-`: a numbered hole (there with no
/// `}`, so no comment closes), a dot. The two share one walk ([`crate::lexer::piece`]), so this guards
/// against a second scanner coming back; what pins the walk itself are the examples below, the
/// fixtures and the reference checker.
#[test]
fn the_cut_into_declarations_divides_no_comment() {
    use crate::lexer::{blocks, lex_with_comments};
    fn walk(alphabet: &[char], left: usize, text: &mut String, check: &mut impl FnMut(&str)) {
        check(text);
        if left > 0 {
            for &c in alphabet {
                text.push(c);
                walk(alphabet, left - 1, text, check);
                text.pop();
            }
        }
    }
    let mut check = |src: &str| {
        let starts: Vec<usize> = blocks(src).iter().map(|b| b.0).collect();
        let mut bounds = vec![0];
        bounds.extend(&starts);
        bounds.push(src.len());
        let (mut tokens, mut comments, mut error) = (Vec::new(), Vec::new(), None);
        for piece in bounds.windows(2) {
            match lex_with_comments(src, piece[0], piece[1]) {
                Ok(lexed) => {
                    tokens.extend(lexed.tokens);
                    comments.extend(lexed.comments.iter().map(|c| (c.start, c.end)));
                }
                Err(e) => {
                    error = Some((e.pos, e.message));
                    break;
                }
            }
        }
        match lex_with_comments(src, 0, src.len()) {
            Ok(whole) => {
                assert_eq!(error, None, "{src:?}");
                let begin_a_line: Vec<usize> = (whole.tokens.iter().map(|t| t.1.start))
                    .filter(|&at| at == 0 || src.as_bytes()[at - 1] == b'\n')
                    .collect();
                assert_eq!(starts, begin_a_line, "{src:?}");
                assert_eq!(tokens, whole.tokens, "{src:?}");
                let whole: Vec<_> = whole.comments.iter().map(|c| (c.start, c.end)).collect();
                assert_eq!(comments, whole, "{src:?}");
            }
            // (of an unclosed quote the message says whether another quote follows in the text
            // read, which is less of it piece by piece: the place is the same)
            Err(e) if e.message.contains("quoted name") => {
                assert_eq!(error.map(|e| e.0), Some(e.pos), "{src:?}");
            }
            Err(e) => assert_eq!(error, Some((e.pos, e.message)), "{src:?}"),
        }
    };
    for (alphabet, length) in [
        ("{-}\na", 9),
        ("{-}\n a", 7),
        ("{-}\n\"a", 7),
        ("{-\n?0", 8),
        ("{-}\n.", 9),
    ] {
        let alphabet: Vec<char> = alphabet.chars().collect();
        walk(&alphabet, length, &mut String::new(), &mut check);
    }
}

/// The cut and the lexer are linear in a line's length. antt's printer writes a whole body on one
/// line with every qualified name quoted (a file has a line of 122 MB with 5.8 million
/// of them), so nothing may look ahead to the line's end at each token. At a cost quadratic in the
/// line this text, one line of 9.6 MB, takes minutes; at a linear one it takes no time to speak of
/// (no time is asserted: a timing under load proves nothing, a test that takes minutes is seen).
#[test]
fn one_long_line_of_quoted_names_is_read_in_linear_time() {
    use crate::lexer::{blocks, lex};
    let names = 400_000;
    let src = format!("U = {}\n", "\"Core.Path.refl\" x.f ?0 ".repeat(names));
    assert_eq!(blocks(&src).len(), 1);
    assert_eq!(lex(&src, 0, src.len()).unwrap().len(), 2 + 4 * names);
}

/// A `--` or a `{-` opens a comment where a token could start: not inside a quoted name, a word or a
/// projection, and right after a numbered hole. The line-by-line scan that the cut used
/// read each of these texts otherwise than the lexer.
#[test]
fn a_comment_starts_where_the_lexer_says() {
    use crate::lexer::blocks;
    let starts = |src: &str| -> Vec<usize> { blocks(src).iter().map(|b| b.0).collect() };
    // a quoted name that holds an opener: the line below starts a declaration
    let src = "u = k \"{-\"\na -- -}\n";
    assert_eq!(starts(src), [0, src.find("a --").unwrap()]);
    let src = "data \"{-\" : Type 0 where\nthm : \"{-\"\n";
    assert_eq!(starts(src), [0, src.find("thm").unwrap()]);
    assert_eq!(kind(src).0, FrontErrorKind::Parse);
    // a quoted `--` is no comment: the block comment after it is one, over two lines
    let s = load("U : Type 0 → Type 0\nU = λ \"--\". \"--\" {- a\nb -}\n").unwrap();
    assert_eq!(s.items().len(), 1);
    let src = "U = \"--\" {- a\nb -}\n";
    assert_eq!(starts(src), [0]);
    // after a numbered hole a `--` starts a comment, so the `{-` behind it opens nothing
    let src = "f = ?0-- {-\ng : Type 1\n";
    assert_eq!(starts(src), [0, src.find("g :").unwrap()]);
    // a projection `.--` is a token: the `{-` after it opens a comment
    let src = "x = a.-- {- c\ny\n-}\n";
    assert_eq!(starts(src), [0]);
    // the editor's scan of a declaration that does not lex (the number is too large) finds the
    // comment that is there, and none in the quoted name
    let pool = crate::Pool::new(0);
    let comments = |src: &str| -> Vec<(u32, u32)> {
        use antt_ide::Analysis;
        (crate::ide::analyze(src, &pool, antt_terms::StackBudget::UNLIMITED, &opened)
            .tokens()
            .iter())
        .map(|t| (t.span.start, t.span.end))
        .collect()
    };
    assert_eq!(comments("U = \"--\" 99999999999\n"), []);
    assert_eq!(comments("U = \"{-\" 99999999999 -- c\n"), [(21, 25)]);
}

/// A parameter `_` binds nothing, so it does not hide a sort `_` in a constructor's type. No text can name such a parameter, so the declaration can have no
/// constructor: both words of `_ _` are the sort, and what is refused is the argument, not the head.
#[test]
fn a_parameter_underscore_does_not_hide_a_sort_underscore() {
    let (_, msg) = rejection("data _ (_ : Type 0) : Type 0 where\n  c : _ _\n");
    assert!(msg.contains("applied to its parameters unchanged"), "{msg}");
    load("data _ (_ : Type 0) : Type 0 where\n").unwrap();
}

/// A number has one spelling, wherever it stands: `0`, or digits that do not begin with `0`, within 32 bits (docs/listing.md, "A number has one spelling too").
/// Any other word of digits alone is a lexical error, and its words say what to write. (`07` was the number 7 at a label, and after a dot the
/// label of those characters.)
#[test]
fn a_number_has_one_spelling() {
    let at = |t: &str| format!("T : Type 1\nT = {t}\n");
    for (src, said) in [
        (
            at("{07 : Type 0}"),
            "the number 07 begins with a zero: write `7`. For a name with these digits, write `\"07\"`",
        ),
        (
            at("{00 : Type 0}"),
            "the number 00 begins with a zero: write `0`",
        ),
        (
            at("(r : {7 : Type 0}) → r.07"),
            "the number 07 begins with a zero",
        ),
        (
            at("(r : {\"07\" : Type 0}) → r.07"),
            "the number 07 begins with a zero",
        ),
        (
            at("(r : {\"4294967296\" : Type 0}) → r.4294967296"),
            "the number 4294967296 is too large: a number is less than 4294967296. For a name with these digits, write `\"4294967296\"`",
        ),
        (
            at("{4294967296 : Type 0}"),
            "the number 4294967296 is too large",
        ),
        // (no number is proposed that is itself too large)
        (
            at("{04294967296 : Type 0}"),
            "the number 04294967296 begins with a zero, and is too large: a number is less than 4294967296. For a name with these digits, write `\"04294967296\"`",
        ),
        (at("Type 01"), "the number 01 begins with a zero"),
        (
            "T {α} : Type (α + 01)\nT = Type α\n".to_string(),
            "the number 01 begins with a zero",
        ),
        (
            "u : (A : Type 0) → A → A\nu = λ A x. coe 00 1 (i. A) x\n".to_string(),
            "the number 00 begins with a zero",
        ),
        (
            "data D : Type 0 where\n  \"07\" : D\n\nd : D\nd = D.07\n".to_string(),
            "the number 07 begins with a zero",
        ),
    ] {
        let (k, msg) = rejection(&src);
        assert_eq!(k, FrontErrorKind::Parse, "{src}");
        assert!(msg.contains(said), "{src}: {msg}");
    }
    // the error stands at the first digit, after a dot too
    assert_eq!(kind("T : Type 1\nT = {07 : Type 0}\n").1, Some((2, 6)));
    assert_eq!(kind("f : Type 1\nf = (r : {}) → r.07\n").1, Some((2, 18)));
    for src in [
        at("{0 : Type 0; 7 : Type 0; 10 : Type 0; 4294967295 : Type 0}"),
        at(
            "(r : {0 : Type 0; 10 : Type 0; 4294967295 : Type 0}) → {a : r.0; b : r.10; c : r.4294967295}",
        ),
        at(
            "(r : {\"07\" : Type 0; \"4294967296\" : Type 0}) → {a : r.\"07\"; b : r.\"4294967296\"}",
        ),
        // (a word after a dot is kept as it is written, and one that only begins with digits is no number)
        at("(r : {\"in\" : Type 0; \"07a\" : Type 0}) → {a : r.in; b : r.07a}"),
        "data D : Type 0 where\n  \"07\" : D\n\nd : D\nd = D.\"07\"\n".to_string(),
    ] {
        load(&src).unwrap_or_else(|e| panic!("{src}: {}", e.message));
    }
}

#[test]
fn comments_and_reserved_words() {
    // "{-" inside a line comment does not open a block comment
    let s = load("-- a {- in a line comment\nU : Type 1\nU = Type 0\n").unwrap();
    assert_eq!(s.items().len(), 1);
    // "{--" is a block comment even though it contains "--"
    let s = load("{-- block --}\nU : Type 1\nU = Type 0\n").unwrap();
    assert_eq!(s.items().len(), 1);
    // reserved words, duplicate level parameters
    assert_eq!(
        kind("data : Type 1\ndata = Type 0\n").0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind("d {α α} : Type 1\nd = Type 0\n").0,
        FrontErrorKind::Parse
    );
    // `_` is a name that a definition or a symbol can have
    let s = load("_ : Type 1\n_ = Type 0\n\nu : Type 1\nu = _\n").unwrap();
    assert!(s.globals().lookup("_").is_some());
    load("symbol _\n").unwrap();
    // no level parameters, no braces: on a definition, a data declaration and a record alike
    for src in [
        "x {} : Type 1\nx = Type 0\n",
        "data P {} : Type 0 where\n  p : P\n",
        "record R {} : Type 0 where\n",
    ] {
        let (k, msg) = rejection(src);
        assert_eq!(k, FrontErrorKind::Parse, "{src:?}");
        assert!(msg.contains("omit the braces"), "{src:?}: {msg}");
    }
    // inside its declaration a sort stands at the declaration's own levels, compared by value
    let w = |levels: &str| {
        format!("data W {{ℓ}} (A : Type ℓ) : Type ℓ where\n  sup : A → W {levels} A → W A\n")
    };
    for own in ["", "{ℓ}", "{ℓ ⊔ 0}", "{ℓ ⊔ ℓ}", "{(ℓ) + 0}"] {
        load(&w(own)).unwrap_or_else(|e| panic!("{own}: {}", e.message));
    }
    let invalid = FrontErrorKind::Kernel(ErrorKind::InvalidSignature);
    for (other, k) in [
        ("{ℓ + 1}", invalid),
        ("{0}", invalid),
        ("{ℓ ⊔ 1}", invalid),
        ("{ℓ, ℓ}", invalid),
        ("{κ}", FrontErrorKind::UnboundName),
    ] {
        assert_eq!(kind(&w(other)).0, k, "{other}");
    }
    // '+' inside a name is part of the name; as a level operator it stands alone
    let s =
        load("+-comm : Type 1\n+-comm = Type 0\nu {α} : Type (α + 2)\nu = Type (α + 1)\n").unwrap();
    assert!(s.globals().lookup("+-comm").is_some());
    assert_eq!(
        kind("v {α} : Type (α+2)\nv = Type 0\n").0,
        FrontErrorKind::UnboundName
    ); // `α+2` is one name
    // numbered holes lex
    assert_eq!(
        kind("h : Type 1\nh = ?3\n").0,
        FrontErrorKind::Kernel(ErrorKind::MetaInKernel)
    );
}

#[test]
fn ascription_can_head_an_application() {
    let s = load("Nat : Type 1\nNat = (N : Type 0) → (N → N) → N → N\nidN : Nat → Nat\nidN = λ n. the (Nat → Nat) (λ m. m) n\n").unwrap();
    assert_eq!(s.items().len(), 2);
}

const NAT: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m

two : ℕ
two = suc (suc zero)

four : ℕ
four = add two two
";

/// One pool serving several sessions at once, load after load (`pool.rs`): callers on
/// different threads take turns, every load ends, and what each session admits is what it
/// admits alone — the property the language server (one pool for every document) and the
/// parallel oracle (pools reused across the corpus) rely on.
#[test]
fn a_pool_serves_many_sessions_in_turn() {
    use crate::{Pool, Schedule};
    let pool = Pool::new(3);
    let alone = |src: &str| {
        load(src)
            .map(|s| s.print_all(StackBudget::UNLIMITED).unwrap())
            .map_err(|e| e.message)
    };
    let expected = [alone(CHURCH), alone(NAT), alone("x : Type 0\nx = x x\n")];
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|t| {
                let (pool, expected) = (&pool, &expected);
                std::thread::Builder::new()
                    .stack_size(antt_terms::STACK_BYTES)
                    .spawn_scoped(scope, move || {
                        for round in 0..12 {
                            let k = (t + round) % 3;
                            let src = [CHURCH, NAT, "x : Type 0\nx = x x\n"][k];
                            let mut s = session(antt_terms::StackBudget::UNLIMITED);
                            let got = s
                                .load_on(src, pool, Schedule::Fifo)
                                .map(|_| s.print_all(StackBudget::UNLIMITED).unwrap())
                                .map_err(|e| e.message);
                            assert_eq!(got, expected[k], "thread {t}, round {round}");
                        }
                    })
                    .expect("spawn")
            })
            .collect();
        for h in handles {
            h.join().unwrap();
        }
    });
}

/// The pool starts threads only for work that can pay for them (`pool.rs`, `THREAD_START_MICROS`):
/// a file whose items form a chain never has two items ready at once and starts none, however
/// large the pool; a file with many independent non-trivial items starts some, and never more
/// than the pool's size.
#[test]
fn helper_threads_start_only_for_parallel_slack() {
    use crate::{Pool, Schedule};
    use std::fmt::Write as _;
    antt_terms::with_large_stack(|_| {
        let mut chain = String::from("d0 : Type 1\nd0 = Type 0\n");
        for k in 1..200 {
            writeln!(chain, "d{k} : Type 1\nd{k} = d{}", k - 1).unwrap();
        }
        let pool = Pool::new(4);
        session(antt_terms::StackBudget::UNLIMITED)
            .load_on(&chain, &pool, Schedule::Fifo)
            .expect("the chain checks");
        assert_eq!(pool.started(), 0, "a chain has no parallel slack");

        // 64 independent lemmas each holding by computing 32 + 32 in unary: far more than a
        // thread's price of checking in any build, so the pool must start helpers — and no more
        // than its size
        fn numeral(n: usize) -> String {
            (0..n).fold("zero".to_owned(), |s, _| format!("suc ({s})"))
        }
        let mut wide = String::from(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\nadd : ℕ → ℕ → ℕ\nadd = λ m n. elim ℕ {0} (λ _. ℕ) n (λ _ ih. suc ih) m\n\n",
        );
        let (lhs, rhs) = (
            format!("add ({}) ({})", numeral(32), numeral(32)),
            numeral(64),
        );
        for k in 0..64 {
            writeln!(
                wide,
                "step{k} : Path ℕ ({lhs}) ({rhs})\nstep{k} = ⟨i⟩ {rhs}\n"
            )
            .unwrap();
        }
        session(antt_terms::StackBudget::UNLIMITED)
            .load_on(&wide, &pool, Schedule::Fifo)
            .expect("the wide file checks");
        // at least one thread is earned after 100 µs of checking on any machine; how many of
        // the four depends on how fast this machine checks, never more than the pool's size
        assert!(
            (1..=4).contains(&pool.started()),
            "64 independent lemmas should start helpers, within the pool's size (started {})",
            pool.started()
        );
        // and they are kept: a second wide load starts no more than the size allows
        session(antt_terms::StackBudget::UNLIMITED)
            .load_on(&wide, &pool, Schedule::Fifo)
            .expect("again");
        assert!(pool.started() <= 4);
    });
}

#[test]
fn data_declarations_parse_and_install() {
    let s = load(NAT).unwrap();
    assert_eq!(
        s.type_of("add", StackBudget::UNLIMITED).unwrap(),
        "ℕ → ℕ → ℕ"
    );
    // parameters, a level, an infinitary field; the eliminator's type is derived and printable
    let s = load(
        "data List {α} (A : Type α) : Type α where
  nil  : List A
  cons : A → List A → List A

data W (S : Type 0) (P : S → Type 0) : Type 0 where
  sup : (s : S) → (P s → W S P) → W S P

length {α} : (A : Type α) → List {α} A → List {α} A
length = λ A xs. elim List {α, α} A (λ _. List {α} A) nil (λ x xs ih. cons x ih) xs
",
    )
    .unwrap();
    assert_eq!(s.globals().datas().len(), 2);
    // errors: a non-positive occurrence cannot even be written; under-applied constructor; bad target
    let (k, _) = kind("data Bad : Type 0 where\n  lam : (Bad → Bad) → Bad\n");
    assert_eq!(k, FrontErrorKind::NotStrictlyPositive);
    // shadowing a parameter makes the target an index (refused), and a mutual block works
    assert_eq!(
        kind("data T (A : Type 1) : Type 1 where\n  c : (A : Type 0) → T A\n").0,
        FrontErrorKind::Parse
    );
    let s = load("data Even | Odd : Type 0 where\n  ezero : Even\n  esuc : Odd → Even\n  osuc : Even → Odd\n").unwrap();
    assert_eq!(s.globals().datas().get(0).unwrap().sorts.len(), 2);
    assert_eq!(
        kind(&(NAT.to_string() + "f : ℕ → ℕ\nf = suc\n")).0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind("data T (A : Type 0) : Type 0 where\n  mk : T (T A)\n").0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind("data U (A : Type 0) : Type 0 where\n  big : Type 0 → U A\n").0,
        FrontErrorKind::Kernel(ErrorKind::InvalidSignature)
    );
    // an index telescope after the colon: installed with its length recorded, printed back with
    // the telescope, and each constructor's target carrying its index terms
    let vec = NAT.to_string()
        + "data Vec (A : Type 0) : (n : ℕ) → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)
";
    let s = load(&vec).unwrap();
    let d = s.globals().datas().get(1).unwrap();
    assert_eq!(d.sorts[0].nindices, 1);
    let printed = s.print_data(d.id, StackBudget::UNLIMITED).unwrap().unwrap();
    assert!(
        printed.starts_with("data Vec (A : Type 0) : ℕ → Type 0 where\n  vnil : Vec A zero\n"),
        "{printed}"
    );
    assert!(
        printed.contains("  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)\n"),
        "{printed}"
    );
    // the declared type must end in a universe; a record takes no indices; a target short of
    // its index and a sort inside an index term are refused before the kernel is asked
    assert_eq!(kind("data D : ℕ where\n").0, FrontErrorKind::UnboundName);
    assert_eq!(
        kind(&(NAT.to_string() + "data D : ℕ where\n  d : D\n")).0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind(&(NAT.to_string() + "record R : ℕ → Type 0 where\n  f : ℕ\n")).0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind(&(NAT.to_string() + "data F : ℕ → Type 0 where\n  f : F\n")).0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind(&(NAT.to_string() + "data F : Type 0 → Type 1 where\n  f : F (F ℕ)\n")).0,
        FrontErrorKind::NotStrictlyPositive
    );
    // the kernel's own refusals come through with their kinds
    assert_eq!(
        kind(&(vec + "v : Vec ℕ (suc zero)\nv = vnil\n")).0,
        FrontErrorKind::Kernel(ErrorKind::IndexMismatch)
    );
}

/// Numeric field names: the surface language's anonymous Σ-types elaborate to records with
/// fields 0, 1, 2, …; the core format accepts them in braces types, literals and projections (a
/// numeric field cannot be referred to by name inside a braces telescope — a numeral there is an
/// interval endpoint; the `×` form below is how dependency is written), and prints the type as `×`.
#[test]
fn numeric_field_names() {
    let s = load("U : Type 1\nU = Type 0\n\npair : {0 : Type 1; 1 : Type 1}\npair = record {0 = Type 0; 1 = U}\n\nfst : Type 1\nfst = pair.0\n\nf : {0 : Type 1; snd : Type 1} → Type 1\nf = λ p. p.snd\n").unwrap();
    assert_eq!(body(&s, "fst"), "pair.0");
    assert_eq!(
        s.type_of("pair", StackBudget::UNLIMITED).unwrap(),
        "Type 1 × Type 1"
    );
}

/// `×`: the positional record type — fields `0`, `1`, … with binders for dependency, flat
/// n-ary (`A × B × C` is one three-field type, `A × (B × C)` a different one), tighter
/// than `→`; `{0 : A; 1 : B}` written with braces is the same term and prints as `×`, while a
/// telescope whose names are not exactly `0 … n-1` keeps its braces. Printed types re-parse to
/// the same term (the round-trip property `antt print` relies on).
#[test]
fn sigma_notation() {
    let src = "\
IsContr' {α} : (A : Type α) → Type α
IsContr' = λ A. (c : A) × ((y : A) → Path A y c)

Triple : Type 1
Triple = Type 0 × Type 0 × Type 0

Nested : Type 1
Nested = Type 0 × (Type 0 × Type 0)

Fn : Type 1
Fn = Type 0 × Type 0 → Type 0

braces : Type 1
braces = {0 : Type 0; 1 : Type 0}

mixed : Type 1
mixed = {0 : Type 0; snd : Type 0}

third : Triple → Type 0
third = λ t. t.2

center {α} : (A : Type α) → IsContr' {α} A → A
center = λ A c. c.0
";
    let s = load(src).unwrap();
    assert_eq!(
        body(&s, "IsContr'"),
        "λ A. (x : A) × ((y : A) → Path A y x)"
    );
    assert_eq!(body(&s, "Triple"), "Type 0 × Type 0 × Type 0");
    assert_eq!(body(&s, "Nested"), "Type 0 × (Type 0 × Type 0)");
    assert_eq!(body(&s, "Fn"), "(Type 0 × Type 0) → Type 0");
    assert_eq!(body(&s, "braces"), "Type 0 × Type 0");
    assert_eq!(body(&s, "mixed"), "{0 : Type 0; snd : Type 0}");
    // flat versus nested are different types
    assert_eq!(
        kind("T : Type 1\nT = Type 0 × Type 0 × Type 0\n\nN : Type 1\nN = Type 0 × (Type 0 × Type 0)\n\nf : T → N\nf = λ t. t\n").0,
        FrontErrorKind::Kernel(ErrorKind::TypeMismatch)
    );
    // a component binds one name, in its own parentheses
    assert_eq!(
        kind("P : Type 1\nP = (A B : Type 0) × A\n").0,
        FrontErrorKind::Parse
    );
    assert_eq!(
        kind("P : Type 1\nP = (A : Type 0) (B : Type 0) × A\n").0,
        FrontErrorKind::Parse
    );
    // a component binder shadows an outer binder inside the chain and is gone after it: the
    // codomain's `a` is the outer one
    let s2 = load("f : Type 1 → Type 2\nf = λ a. (a : Type 0) × (b : a) × Type 1 → a\n").unwrap();
    assert_eq!(body(&s2, "f"), "λ a. ((x : Type 0) × x × Type 1) → a");
    // `×` is a token, no longer an identifier character
    assert_eq!(kind("× : Type 1\n× = Type 0\n").0, FrontErrorKind::Parse);
    // printed back, the file re-loads and prints identically
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    assert_eq!(
        load(&text)
            .unwrap()
            .print_all(StackBudget::UNLIMITED)
            .unwrap(),
        text
    );
    // the component binder is in scope in later components only, never in an arrow's codomain …
    assert_eq!(
        kind("T : Type 1\nT = (a : Type 0) × a → a\n").0,
        FrontErrorKind::UnboundName
    );
    // … and a NAMED last component followed by `→` — the Agda habit `(c : A) × (y : A) → P y`,
    // which would be a function out of the pair with `y` binding nothing — is refused outright
    let (k, msg) = rejection("T : Type 1\nT = (c : Type 0) × (y : Type 0) → y\n");
    assert_eq!(k, FrontErrorKind::Parse);
    assert!(msg.contains("parenthesize the function type"), "{msg}");
}

/// The printer's side of `×`: fresh binder names avoid what the component types mention (an
/// outer variable, an earlier definition), a component is named only when a later one uses it
/// (the middle of three here is not), a nested positional type inside a named component, and
/// the shapes that are NOT positional (one numeric field; numerals out of order or with a gap)
/// keep their braces. Each printed form is re-loaded and must print identically.
#[test]
fn sigma_printing_round_trips() {
    let src = "\
x : Type 2
x = Type 1

outer : Type 1 → Type 2
outer = λ x. (y : Type 1) × (x → y) × Type 1

mentionsDef : Type 2
mentionsDef = (a : Type 1) × (x → a)

gap : Type 1
gap = (a : Type 0) × Type 0 × (a → a)

nested : Type 1
nested = (p : (a : Type 0) × a) × (q : Type 0 × Type 0) × (p.0 → q.1)

one : Type 1
one = {0 : Type 0}

swapped : Type 1
swapped = {1 : Type 0; 0 : Type 0}

skipped : Type 1
skipped = {0 : Type 0; 2 : Type 0}

signed : Type 1
signed = {+0 : Type 0; +1 : Type 0}

threeDeep : Type 1
threeDeep = (A : Type 0) × (B : A → Type 0) × ((a : A) → B a)

inLet : Type 1
inLet = let P : Type 2 = (A : Type 1) × A in Type 0
";
    let s = load(src).unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    // the definitions as printed (not their normal forms, which would unfold `x`)
    for line in [
        "outer = λ x. (x' : Type 1) × (x → x') × Type 1",
        "mentionsDef = (x' : Type 1) × (x → x')",
        "gap = (x : Type 0) × Type 0 × (x → x)",
        "nested = (x : (x : Type 0) × x) × (x' : Type 0 × Type 0) × (x.0 → x'.1)",
        "one = {0 : Type 0}",
        "swapped = {1 : Type 0; 0 : Type 0}",
        "skipped = {0 : Type 0; 2 : Type 0}",
        "signed = {+0 : Type 0; +1 : Type 0}",
        "threeDeep = (x : Type 0) × (x' : x → Type 0) × ((a : x) → x' a)",
        "inLet = let P : Type 2 = (x : Type 1) × x in Type 0",
    ] {
        assert!(
            text.lines().any(|l| l == line),
            "missing `{line}` in:\n{text}"
        );
    }
    assert_eq!(
        load(&text)
            .unwrap()
            .print_all(StackBudget::UNLIMITED)
            .unwrap(),
        text
    );
}

#[test]
fn record_declarations() {
    let s = load("record Pair (A : Type 0) (B : A → Type 0) : Type 0 where\n  fst : A\n  snd : B fst\n\nU : Type 1\nU = Type 0\n").unwrap();
    assert_eq!(s.globals().records().len(), 1);
    // printed back and re-loadable
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    assert!(
        text.starts_with(
            "record Pair (A : Type 0) (B : A → Type 0) : Type 0 where\n  fst : A\n  snd : B fst\n"
        ),
        "{text}"
    );
    assert!(load(&text).is_ok());
    // a record literal at a declared type needs the type's own fields, in order
    let (k, _) = kind("record R : Type 1 where\n  a : Type 0\n\nr : R\nr = record {b = Type 0}\n");
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::FieldMismatch));
    // distinct names: a duplicated parameter, and a field named like a parameter, are refused
    // (so a printed declaration always reads back)
    assert_eq!(
        kind("record D (A : Type 0) (A : Type 0) : Type 0 where\n  f : A\n").0,
        FrontErrorKind::Kernel(ErrorKind::InvalidSignature)
    );
    assert_eq!(
        kind("record S (A : Type 0) : Type 1 where\n  A : Type 0\n  f : A\n").0,
        FrontErrorKind::Kernel(ErrorKind::InvalidSignature)
    );
}

/// Per-item admission timings and what each admission read, by name (`antt check --timings`;
/// the workload's numbers come from here): one entry per admitted item in file order; a proof by computation looks
/// through bodies, a definition checked against a declared type only reads interfaces.
#[test]
fn admission_timings_are_recorded() {
    let s = load("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ntwo : ℕ\ntwo = suc (suc zero)\n\nadd : ℕ → ℕ → ℕ\nadd = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m\n\nfour : ℕ\nfour = add two two\n\nEqN : ℕ → ℕ → Type 1\nEqN = λ m n. (P : ℕ → Type 0) → P m → P n\n\npf : EqN four (suc (suc (suc (suc zero))))\npf = λ P p. p\n").unwrap();
    let ts = s.timings();
    let names: Vec<&str> = ts.iter().map(|t| t.name.as_str()).collect();
    assert_eq!(names, ["ℕ", "two", "add", "four", "EqN", "pf"]);
    let four = &ts[3];
    assert!(
        four.bodies.is_empty(),
        "checking `add two two ⇐ ℕ` unfolds nothing: {four:?}"
    );
    for dep in ["add", "two", "ℕ"] {
        assert!(
            four.interfaces.iter().any(|d| d == dep),
            "{dep} among {four:?}"
        );
    }
    let pf = &ts[5];
    for dep in ["four", "add", "two"] {
        assert!(
            pf.bodies.iter().any(|d| d == dep),
            "the proof by computation unfolds {dep}: {pf:?}"
        );
    }
    // every definition's check took steps, and the proof by computation, which evaluates `add two two` and
    // compares, took more than checking `four` against ℕ, which evaluates nothing.
    assert!(ts.iter().all(|t| t.steps > 0 || t.name == "ℕ"), "{ts:?}");
    assert!(pf.steps > 2 * four.steps, "{} vs {}", pf.steps, four.steps);
}

/// Every printer of a session goes as deep as what it prints, outside any task, and probes the budget
/// that its caller hands it. The text is loaded on the whole of a large stack. What is then asked for
/// on a budget of 2 MiB is refused if it holds the deep term, and printed if it does not.
#[test]
fn a_print_too_deep_for_the_budget_in_hand_is_refused() {
    let deep = (0..20_000).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
         P : ℕ → Type 0\nP = λ n. ℕ\n\n\
         data D (x : P ({deep})) : Type 0 where\n  d : D x\n\n\
         record R (x : P ({deep})) : Type 0 where\n  f : ℕ\n\n\
         deep : P ({deep})\ndeep = zero\n"
    );
    antt_terms::with_large_stack(move |all| {
        let mut s = session(all);
        let loaded = s.load(&src).expect("1 GiB follows 20,000 levels");
        let small = StackBudget::at_thread_entry(2 * StackBudget::MARGIN);
        let stack_limit = |e: crate::refusal::Refusal| {
            let words = "its type is nested too deep to print on the 2 MiB of stack";
            (e.kind == ErrorKind::ResourceLimit) && e.message.starts_with(words)
        };
        for name in ["deep", "D", "d", "R"] {
            assert!(s.type_of_name(name, all).is_ok(), "{name}");
            assert!(
                s.type_of_name(name, small).is_err_and(stack_limit),
                "{name}"
            );
        }
        assert!(s.type_of("deep", small).is_err_and(stack_limit));
        assert_eq!(s.type_of("P", small).unwrap(), "ℕ → Type 0");
        assert_eq!(s.type_of_name("suc", small).unwrap(), "ℕ → ℕ");
        assert!(s.print_data(loaded.datas[0], small).unwrap().is_some());
        assert!(s.print_data(loaded.datas[1], small).is_err());
        assert!(s.print_record(loaded.records[0], small).is_err());
        assert!(crate::session::print_def(s.globals(), loaded.admitted[1], small).is_err());
        let first = s
            .print_all(small)
            .expect_err("`D` is the first that holds the deep term");
        assert!(
            first.message.starts_with("`D` is nested too deep to print"),
            "{first:?}"
        );
        assert!(s.print_all(all).unwrap().ends_with("deep = zero\n\n"));
    });
}

/// The parser's descent is as deep as the text's nesting and runs before anything in the kernel
/// could probe: a definition nested deeper than the thread's stack — here twenty thousand
/// parentheses on a 4 MiB thread; on the command's 1 GiB thread it takes about a million —
/// is refused with a located `ResourceLimit` error naming the stack, and does not overflow the
/// thread and abort the process, and the items before it are admitted. The same nesting is an
/// ordinary program on a larger stack: a depth the 4 MiB thread refuses is read, checked and
/// admitted on the 1 GiB one.
#[test]
fn a_term_nested_deeper_than_the_stack_is_refused_not_overflowed() {
    const STACK: usize = 4 << 20;
    fn src(depth: usize) -> String {
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nbefore : ℕ\nbefore = zero\n\ndeep : ℕ\ndeep = {}zero{}\n",
            "suc (".repeat(depth),
            ")".repeat(depth)
        )
    }
    let (err, admitted) = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let stack = antt_terms::StackBudget::at_thread_entry(STACK);
            let mut s = session(stack);
            let err = s.load(&src(20_000)).expect_err("deep is refused");
            (err, s.globals().lookup("before").is_some())
        })
        .unwrap()
        .join()
        .expect("the thread ended normally: no stack overflow");
    assert_eq!(err.kind, FrontErrorKind::ResourceLimit, "{err}");
    assert!(
        err.message.contains("deep nesting") && err.message.contains("4 MiB of stack"),
        "{err}"
    );
    // located: on `deep = …`'s line (line 9), inside the parentheses
    assert_eq!(err.pos.map(|(l, _)| l), Some(9), "{err}");
    assert!(err.pos.map(|(_, c)| c).unwrap_or(0) > 10, "{err}");
    assert!(admitted, "the item before the refused one is admitted");
    // and the same program two hundred deep is fine there (an unoptimized test build spends
    // several KB of stack per nesting level), a quarter of a million deep fine on 1 GiB
    let shallow = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let mut s = session(antt_terms::StackBudget::at_thread_entry(STACK));
            s.load(&src(200)).map(|_| ()).map_err(|e| e.to_string())
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(shallow, Ok(()));
    let deep_on_big = antt_terms::with_large_stack(|stack| {
        let mut s = session(stack);
        s.load(&src(250_000)).map(|_| ()).map_err(|e| e.to_string())
    });
    assert_eq!(deep_on_big, Ok(()));
}

/// A constructor whose type is ONE binder group of n names is read and derived in time linear
/// in n: the data-signature builder (`data::build_sig`'s `reindex`) and the kernel's derivation
/// (`data::derive`) must not rebuild, for every field they place, the level map of every
/// binder before it — quadratic, ≈4 s of reading and ≈1.5 s of deriving at 100,000 names. What is
/// timed is the session's preparation — reading, resolution and the kernel's derivation — not the
/// kernel's CHECK of the signature (whose own cost on such a telescope is a separate matter):
/// 5,000 vs 20,000 names may cost at most 8× (linear is 4×, such a rebuild ≈13×). The session times
/// it by the wall clock, so each is the least of seven runs, against a busy machine.
#[test]
fn a_wide_binder_group_is_read_and_derived_in_linear_time() {
    fn src(n: usize) -> String {
        let names: Vec<String> = (0..n).map(|i| format!("y{i}")).collect();
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D : Type 0 where\n  c : ({} : ℕ) → D\n",
            names.join(" ")
        )
    }
    fn front(n: usize) -> std::time::Duration {
        antt_terms::with_large_stack(move |stack| {
            let s = src(n);
            let mut sess = session(stack);
            sess.load(&s).expect("admitted");
            sess.stats().preparing
        })
    }
    let (n, large_n) = (5_000, 20_000);
    let small = (0..7).map(|_| front(n)).min().expect("runs");
    let large = (0..7).map(|_| front(large_n)).min().expect("runs");
    assert!(
        large < small * 8,
        "[needs a calm machine] {n} names took {small:?} to prepare but {large_n} took {large:?} — more than 8×"
    );
}

/// The scope pass that lowers a parsed term to kernel terms recurses as deep as the term too,
/// and in MORE stack per level than the parser reads some shapes in (a nest of projections,
/// `((x).a).a`), so it probes on its own. Tested past the parser: a hundred thousand nested Π
/// built as syntax directly and resolved on a 4 MiB thread is a located `ResourceLimit` error,
/// not an overflow.
#[test]
fn the_scope_pass_refuses_a_term_nested_deeper_than_the_stack() {
    use crate::ast::{Raw, Span};
    use crate::scope::{Declared, NameEnv, Scope};
    const STACK: usize = 4 << 20;
    const DEPTH: usize = 100_000;
    let sp = Span { start: 0, end: 1 };
    // `(y : Type 0) → (y : Type 0) → … → Type 0`, DEPTH binders, built inside out (no recursion)
    let mut t = Raw::Type(crate::ast::RawLevel::Num(0), sp);
    for _ in 0..DEPTH {
        t = Raw::Pi(
            "y".into(),
            Box::new(Raw::Type(crate::ast::RawLevel::Num(0), sp)),
            Box::new(t),
            sp,
        );
    }
    let err = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(s, || {
                let stack = antt_terms::StackBudget::at_thread_entry(STACK);
                let globals = judged(antt_terms::Globals::on(stack));
                let declared = Declared::default();
                let env = NameEnv {
                    globals: &globals,
                    declared: &declared,
                };
                Scope::new("T", env, Vec::new()).term(&t)
            })
            .unwrap()
            .join()
            .expect("the thread ended normally: no stack overflow")
    })
    .expect_err("too deep for 4 MiB");
    assert_eq!(err.kind, FrontErrorKind::ResourceLimit, "{err}");
    assert!(err.message.contains("resolving the names"), "{err}");
    // and dropping the syntax tree — DEPTH nested boxes — is no recursion either (`Raw`'s Drop)
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || drop(t))
        .unwrap()
        .join()
        .expect("dropped without overflowing the thread");
}

/// The forms the parser builds by LOOPS — application spines, projection chains, `∧`/`∨`
/// chains, the binders of one `λ`/`⟨⟩`, a telescope — are as deep as the text is long, not as
/// it is nested, so no parser probe bounds them and the derived drop, one frame per node,
/// overflowed on a flat application of some twenty million arguments on the 1 GiB thread.
/// `Raw`'s drop frees every subterm off a work list (`ast.rs`): six million such links, stacked,
/// are freed on a 4 MiB thread; and end to end, a flat application of two hundred thousand
/// arguments read on that thread is refused by the probed scope pass and then freed.
#[test]
fn loop_built_syntax_is_freed_without_recursion() {
    use crate::ast::{Raw, Span};
    const STACK: usize = 4 << 20;
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let sp = Span { start: 0, end: 1 };
            let mut t = Raw::Var("f".into(), 0, sp);
            for _ in 0..1_000_000 {
                t = Raw::App(Box::new(t), Box::new(Raw::Var("x".into(), 0, sp)), sp);
            }
            for _ in 0..1_000_000 {
                t = Raw::Proj(Box::new(t), "p".into(), Vec::new(), sp);
            }
            for _ in 0..1_000_000 {
                t = Raw::CofOr(
                    Box::new(Raw::CofAnd(Box::new(t), Box::new(Raw::CofTop(sp)), sp)),
                    Box::new(Raw::CofBot(sp)),
                    sp,
                );
            }
            // and the binder chains one `λ x₁ … xₙ.`, `⟨i₁ … iₙ⟩` or telescope makes
            for _ in 0..1_000_000 {
                t = Raw::Lam(crate::ast::BinderSort::Term, "y".into(), Box::new(t), sp);
            }
            for _ in 0..1_000_000 {
                t = Raw::PLam("i".into(), Box::new(t), sp);
            }
            for _ in 0..1_000_000 {
                t = Raw::Pi(
                    "y".into(),
                    Box::new(Raw::Var("N".into(), 0, sp)),
                    Box::new(t),
                    sp,
                );
            }
            drop(t);
        })
        .unwrap()
        .join()
        .expect("freed without overflowing the thread");
    let src = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nt : (ℕ → ℕ) → ℕ\nt = λ f. f{}\n",
        " zero".repeat(200_000)
    );
    let err = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut s = session(antt_terms::StackBudget::at_thread_entry(STACK));
            s.load(&src).map(|_| ()).map_err(|e| e.kind)
        })
        .unwrap()
        .join()
        .expect("read, refused and freed without overflowing the thread");
    assert!(
        matches!(
            err,
            Err(FrontErrorKind::ResourceLimit | FrontErrorKind::Kernel(_))
        ),
        "{err:?}"
    );
    // the same spine where a DATA declaration meets it before the kernel does: a parameter's
    // type (moved, not copied), the shared declared type of two sorts (stored once), and a
    // constructor's field type, which the signature builder classifies and re-indexes by work
    // lists — each an ordinary error or a located ResourceLimit on the 4 MiB thread, never an
    // overflow
    let spine = " zero".repeat(200_000);
    for src in [
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D (p : suc{spine}) : Type 0 where\n  c : D p\n"
        ),
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata P | Q : suc{spine} → Type 0 where\n  c : P zero\n"
        ),
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf = λ x. x\n\ndata D : Type 0 where\n  c : f{spine} → D\n"
        ),
        // headed by a definition the spine is a kernel `App` chain, which the kernel's signature
        // scan and derivation meet when the declaration is prepared (`vars_below`, `rescope`,
        // `mentions` — work lists now): as a parameter type, an index type, and inside
        // a path constructor's boundary face
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf = λ x. x\n\ndata D (p : f{spine}) : Type 0 where\n  c : D p\n"
        ),
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → ℕ\nf = λ x. x\n\ndata D : f{spine} → Type 0 where\n  c : D zero\n"
        ),
        format!(
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata B : Type 0 where\n  b : B\n  p : (i : 𝕀) → B [ i = 0 ↦ b | i = 1 ↦ b ]\n\nf : ℕ → B\nf = λ x. b\n\ndata G : Type 0 where\n  g : G\n  h : B → G\n  r : (i : 𝕀) → G [ i = 0 ↦ h (f{spine}) | i = 1 ↦ g ]\n"
        ),
    ] {
        let head: String = src.chars().take(90).collect();
        let r = std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let mut s = session(antt_terms::StackBudget::at_thread_entry(STACK));
                s.load(&src).map(|_| ()).map_err(|e| e.kind)
            })
            .unwrap()
            .join()
            .unwrap_or_else(|_| panic!("overflowed on: {head}…"));
        assert!(r.is_err(), "{head}…: {r:?}");
    }
}

/// The editor front end over the core format (crate::ide): tokens classified by resolution,
/// declaration sites and declared types of top-level names, the first error at its term.
#[test]
fn the_ide_front_end_classifies_resolves_and_reports() {
    use antt_ide::{Analysis, DefSite, TokenKind};
    antt_terms::with_large_stack(|_| {
        // on two helper threads, as the language server analyzes (the answers do not depend on
        // the pool; parallel_oracle.rs holds the whole corpus to that)
        let pool = crate::Pool::new(2);
        let analyze = |src: &str| {
            crate::ide::analyze(src, &pool, antt_terms::StackBudget::UNLIMITED, &opened)
        };
        let src = "-- naturals\ndata ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\none : ℕ\none = suc zero\n\nbad : ℕ\nbad = suc (one one)\n";
        let a = analyze(src);
        let at = |needle: &str, nth: usize| -> u32 {
            src.match_indices(needle).nth(nth).expect("needle").0 as u32
        };
        let kind_at = |off: u32| {
            a.tokens()
                .into_iter()
                .find(|t| t.span.contains(off))
                .map(|t| t.kind)
        };
        // the comment, the keyword, the sort at its declaration and at a use, a constructor use,
        // a definition use, a numeral
        assert_eq!(kind_at(at("-- naturals", 0)), Some(TokenKind::Comment));
        assert_eq!(kind_at(at("data", 0)), Some(TokenKind::Keyword));
        assert_eq!(kind_at(at("ℕ", 0)), Some(TokenKind::DataType));
        assert_eq!(kind_at(at("ℕ", 2)), Some(TokenKind::DataType)); // in `suc : ℕ → ℕ`
        assert_eq!(kind_at(at("suc zero", 0)), Some(TokenKind::Constructor));
        assert_eq!(kind_at(at("(one one", 0) + 1), Some(TokenKind::Definition)); // `one` in bad's body
        assert_eq!(kind_at(at("0", 0)), Some(TokenKind::Number));
        // a marked name is colored as what it means, the whole token
        let marked = "data ℕ : Type 0 where\n  zero : ℕ\n\none : ℕ\none = zero\n\n\
                      t : (f : ℕ → ℕ → ℕ → ℕ) → (ℕ : ℕ) → (zero one x x : ℕ@1) → ℕ@1\n\
                      t = λ f ℕ zero one x x. f zero@1 one@1 x@1\n";
        let m = analyze(marked);
        for (name, kind) in [
            ("ℕ@1", TokenKind::DataType),
            ("zero@1", TokenKind::Constructor),
            ("one@1", TokenKind::Definition),
            ("x@1", TokenKind::Variable),
        ] {
            let off = marked.rfind(name).expect("needle") as u32;
            let tok = (m.tokens().into_iter()).find(|t| t.span.contains(off));
            let tok = tok.expect("a token");
            assert_eq!(
                (tok.kind, tok.span.end - tok.span.start),
                (kind, name.len() as u32),
                "{name}"
            );
        }
        // go to definition: `zero` in one's body → its constructor line; `one` in bad → its signature
        assert_eq!(
            a.definition(at("suc zero", 0) + 4),
            vec![DefSite::ThisFile(antt_ide::Span::new(
                at("zero", 0) as usize,
                at("zero", 0) as usize + 4
            ))]
        );
        assert_eq!(
            a.definition(at("(one one", 0) + 1),
            vec![DefSite::ThisFile(antt_ide::Span::new(
                at("one", 0) as usize,
                at("one", 0) as usize + 3
            ))]
        );
        // hover: a definition's and a constructor's declared types, also at the declaration itself
        // — a constructor ALWAYS named by its sort, `X.c`, whether or not another sort shares
        // the name: the editor's one key for a constructor (docs/tooling.md; unlike the printer,
        // which qualifies only where the bare name would be ambiguous)
        assert_eq!(a.hover(at("(one one", 0) + 1).unwrap().declared, "one : ℕ");
        assert_eq!(
            a.hover(at("suc zero", 0)).unwrap().declared,
            "ℕ.suc : ℕ → ℕ"
        );
        assert_eq!(a.hover(at("zero", 0)).unwrap().declared, "ℕ.zero : ℕ");
        assert_eq!(a.hover(at("one", 0)).unwrap().declared, "one : ℕ");
        assert!(a.hover(at("-- naturals", 0)).is_none());
        // the error: `one one`, with the kernel's kind
        let d = a.diagnostics();
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].kind, "ExpectedFunction");
        // a file that does not even lex still yields the comment and a diagnostic, no panic
        let b = analyze("-- x\n§§§\n");
        assert_eq!(b.diagnostics().len(), 1);
        assert_eq!(b.tokens()[0].kind, TokenKind::Comment);
        // there, too, block comments nest: one comment token, to the outer `-}`
        let nested = "{- {- -} x -}\na\t{- {- -} y -} b\n";
        let spans: Vec<(u32, u32)> = (analyze(nested).tokens().iter())
            .map(|t| (t.span.start, t.span.end))
            .collect();
        let second = nested.rfind("{- {-").unwrap() as u32;
        assert_eq!(spans, [(0, 13), (second, second + 13)]);
        // the clause head refers to its definition; `elim X {…}` colors X itself, not the node
        assert_eq!(kind_at(at("one =", 0)), Some(TokenKind::Definition));
        let csrc = "data U : Type 0 where\n  u : U\nf : U → U\nf = λ x. elim U {0} (λ _. U) u x\n";
        let c = analyze(csrc);
        let u_at = (csrc.find("elim U").unwrap() + 5) as u32;
        let e = c
            .tokens()
            .into_iter()
            .find(|t| t.span.start == u_at)
            .expect("a token at `U` after elim");
        assert_eq!(
            (e.kind, e.span.len()),
            (TokenKind::DataType, 1),
            "{:?}",
            c.tokens()
        );
        // tokens never overlap, whatever the text: half-typed comments, `--` inside names, CRLF
        for src in [
            "a : Type 1\na = Type 0 {-}\nb : Type 1\nb = Type 0\n-- -}\n",
            "a--b : Type 1\na--b = Type 0\nc : Type 1\nc = a--b -- and a comment\n",
            "-- c\r\none : Type 1\r\none = Type 0 {- a\r\nb -}\r\n",
            "{- never closed\nx : Type 0",
            "",
        ] {
            let toks = analyze(src).tokens();
            for w in toks.windows(2) {
                assert!(
                    w[0].span.end <= w[1].span.start,
                    "overlap in {src:?}: {:?} then {:?}",
                    w[0],
                    w[1]
                );
            }
            assert!(toks.iter().all(|t| t.span.end as usize <= src.len()));
        }
    });
}

/// Which files the core front end claims: `.core.antt`, by extension alone (an `-- expect:`
/// header on a plain `.antt` no longer makes it core — fixtures are `.core.antt` themselves).
#[test]
fn the_core_front_end_claims_core_files_only() {
    use antt_ide::FrontEnd;
    let core = crate::ide::CoreText::on(
        crate::Pool::new(0),
        antt_terms::StackBudget::UNLIMITED,
        Box::new(opened),
    );
    assert!(core.handles("/x/Nat.core.antt", "one : Type 1\n"));
    assert!(core.handles(
        "/x/fixtures/accept/core/Church.core.antt",
        "-- expect: accept\n…"
    ));
    assert!(
        !core.handles("/x/List.antt", "module where\n"),
        "plain .antt is the surface language's"
    );
    assert!(!core.handles("/x/notes.txt", "-- expect: accept"));
    assert!(
        !core.handles("/x/Old.antt", "-- expect: accept\n…"),
        "the header no longer decides the file type"
    );
}

/// `offset_of` inverts `line_col` (1-based line, character column), which `antt info` relies on.
#[test]
fn offset_of_inverts_line_col() {
    use crate::lexer::{line_col, offset_of};
    let src = "ab\nλ x. 𝕀y\n\nlast";
    for off in 0..=src.len() {
        if !src.is_char_boundary(off) {
            continue;
        }
        let (l, c) = line_col(src, off);
        assert_eq!(offset_of(src, l, c), Some(off), "offset {off} = {l}:{c}");
    }
    assert_eq!(
        offset_of(src, 2, 99),
        Some(src.find("\n\n").unwrap()),
        "past the end of a line is its end"
    );
    assert_eq!(offset_of(src, 9, 1), None);
    assert_eq!(offset_of(src, 0, 1), None);
}

/// `line_col` answers for EVERY offset: one inside a multi-byte character is that character's
/// position, and one past the end is the end's. (A position comes from a span, and a span can
/// be stale or come from a rewritten cache file; `antt info` positions a definition in another
/// file this way.)
#[test]
fn line_col_is_total() {
    use crate::lexer::{LineMap, line_col};
    let src = "ab\nλ x. 𝕀y\n\nlast";
    let map = LineMap::new(src);
    for off in 0..=src.len() + 3 {
        // the last character boundary at or before the offset, within the text
        let floor = (0..=off.min(src.len()))
            .rev()
            .find(|&o| src.is_char_boundary(o))
            .expect("0 is a boundary");
        assert_eq!(map.line_col(off), map.line_col(floor), "offset {off}");
        assert_eq!(line_col(src, off), map.line_col(floor), "offset {off}");
    }
    // (λ is two bytes at 3..5, 𝕀 four at 9..13: inside either is its start)
    assert_eq!(line_col(src, 4), (2, 1));
    assert_eq!((line_col(src, 10), line_col(src, 12)), ((2, 6), (2, 6)));
    assert_eq!(line_col(src, 13), (2, 7));
    // a text that ends in a multi-byte character (λ at 2..4), and the largest offset there is
    assert_eq!(line_col("a\nλ", 3), (2, 1));
    assert_eq!(line_col(src, usize::MAX), line_col(src, src.len()));
}

/// `LineMap` positions every offset as counting newlines and characters from the start would —
/// including offset 0, line starts, the inside of a multi-byte character's line, a blank line and
/// a text that ends with a newline (whose last, empty line exists).
#[test]
fn line_map_agrees_with_counting() {
    use crate::lexer::LineMap;
    for src in ["ab\nλ x. 𝕀y\n\nlast", "ab\nλ x. 𝕀y\n\nlast\n", "", "\n\n"] {
        let map = LineMap::new(src);
        for off in (0..=src.len()).filter(|&o| src.is_char_boundary(o)) {
            let line = src[..off].matches('\n').count() + 1;
            let col = src[..off]
                .rsplit('\n')
                .next()
                .map_or(0, |l| l.chars().count())
                + 1;
            assert_eq!(map.line_col(off), (line, col), "{src:?} at {off}");
            assert_eq!(map.line(off), line, "{src:?} at {off}");
            assert_eq!(map.offset_of(line, col), Some(off), "{src:?} at {off}");
        }
        assert_eq!(
            map.line(src.len() + 5),
            map.line(src.len()),
            "clamped past the end"
        );
    }
}

/// The kernel's builtins live in `Prim` (`docs/kernel/universe.md`): a binder named `Prim` is
/// renamed apart where the printer writes `Prim.Equiv`, so the printed file reads back; and a
/// file's SORT named like a builtin is what `type_of_name`/`normal_form` answer for the bare
/// name — the builtin only as `Prim.Fiber`.
#[test]
fn builtins_print_by_their_module_and_a_files_own_name_wins_in_queries() {
    let s = load("g : Type 0 → Type 0 → Type 0\ng = λ Prim B. Equiv {0} Prim B\n\ndata Fiber : Type 0 where\n  pt : Fiber\n\nx : Fiber\nx = pt\n").unwrap();
    let reprinted = s.print_all(StackBudget::UNLIMITED).unwrap();
    assert!(
        // (the builtin prints by its full name, QUOTED — `print_all` writes text that loads back
        // whatever the session's names are, and a dotted name is not a plain identifier of the
        // format; the binder is still renamed apart from the name's head segment)
        reprinted.contains("λ Prim' B. \"Prim.Equiv\" {0} Prim' B"),
        "{reprinted}"
    );
    load(&reprinted).unwrap_or_else(|e| panic!("{e}\n{reprinted}"));
    assert_eq!(
        s.type_of_name("Fiber", StackBudget::UNLIMITED)
            .ok()
            .as_deref(),
        Some("Type 0")
    );
    assert!(
        s.normal_form("Fiber", as_it_stands).is_err(),
        "the sort is not a definition"
    );
    assert_eq!(
        s.type_of_name("Prim.Fiber", StackBudget::UNLIMITED)
            .ok()
            .as_deref(),
        Some("(A : Type α) → (B : Type α) → (A → B) → B → Type α")
    );
    assert_eq!(
        s.type_of_name("Equiv", StackBudget::UNLIMITED)
            .ok()
            .as_deref(),
        Some("Type α → Type α → Type α")
    );
}

/// Constructor names shared between sorts in the text format (`docs/kernel/signatures.md`,
/// "Names"; the grammar in `lib.rs`): a bare name denotes the one constructor in view bearing it,
/// `X.c` sort `X`'s always, an ambiguous bare name is `AmbiguousName` naming the spellings, the
/// printer qualifies exactly where needed and what it prints loads back, `print_all` of the
/// declarations reads back too, a local shadows a sort's name (the text is then a projection),
/// and a projection takes no level arguments.
#[test]
fn constructors_are_written_by_their_sort_where_names_are_shared() {
    let base = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\none : ℕ\none = suc zero\n\ndata Bin : Type 0 where\n  zero : Bin\n  twice : Bin → Bin\n\n";
    let s = load(&(base.to_string() + "two : ℕ\ntwo = suc one\n\nb : Bin\nb = twice Bin.zero\n"))
        .unwrap();
    assert_eq!(body(&s, "one"), "suc ℕ.zero");
    assert_eq!(body(&s, "b"), "twice Bin.zero");
    assert_eq!(
        s.type_of_name("ℕ.zero", StackBudget::UNLIMITED)
            .ok()
            .as_deref(),
        Some("ℕ")
    );
    assert_eq!(
        s.type_of_name("Bin.zero", StackBudget::UNLIMITED)
            .ok()
            .as_deref(),
        Some("Bin")
    );
    assert_eq!(
        s.type_of_name("zero", StackBudget::UNLIMITED).ok(),
        None,
        "ambiguous bare name"
    );
    assert_eq!(
        s.type_of_name("twice", StackBudget::UNLIMITED)
            .ok()
            .as_deref(),
        Some("Bin → Bin")
    );
    // what the printer writes — qualified constructors inside the declarations' own types too —
    // is a file that loads again to the same terms
    let reprinted = s.print_all(StackBudget::UNLIMITED).unwrap();
    let again = load(&reprinted).unwrap_or_else(|e| panic!("{e}\n{reprinted}"));
    assert_eq!(body(&again, "one"), "suc ℕ.zero");
    assert_eq!(body(&again, "b"), "twice Bin.zero");
    // a PARAMETER spelled like a sort the printer writes (`ℕ`, once D's own `zero` makes ℕ's
    // print as `ℕ.zero`) is renamed where it is bound too, so the printed declaration reads back
    let s = load("data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nnat : Type 0\nnat = ℕ\n\ndata D (ℕ : Type 0) : (n : nat) → Type 0 where\n  mk : ℕ → D ℕ (suc zero)\n  zero : D ℕ zero\n\nx : D nat (suc ℕ.zero)\nx = mk ℕ.zero\n").unwrap();
    let reprinted = s.print_all(StackBudget::UNLIMITED).unwrap();
    assert!(
        reprinted
            .contains("data D (ℕ' : Type 0) : nat → Type 0 where\n  mk : ℕ' → D ℕ' (suc ℕ.zero)\n"),
        "{reprinted}"
    );
    let again = load(&reprinted).unwrap_or_else(|e| panic!("{e}\n{reprinted}"));
    assert_eq!(body(&again, "x"), "mk ℕ.zero");
    // the bare name, once two sorts bear it
    let (k, msg) = rejection(&(base.to_string() + "x : ℕ\nx = zero\n"));
    assert_eq!(k, FrontErrorKind::AmbiguousName);
    assert!(
        msg.contains("`ℕ.zero`") && msg.contains("`Bin.zero`"),
        "{msg}"
    );
    // the wrong sort's constructor is the kernel's to refuse, by sort not by name
    let (k, _) = rejection(&(base.to_string() + "x : ℕ\nx = Bin.zero\n"));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::ExpectedDataType));
    // a sort that has no such constructor; a definition named like a constructor
    let (k, msg) = rejection(&(base.to_string() + "x : ℕ\nx = ℕ.twice one\n"));
    assert_eq!(k, FrontErrorKind::UnboundName);
    assert!(msg.contains("sort `ℕ` has no constructor `twice`"), "{msg}");
    let (k, msg) = rejection(&(base.to_string() + "zero : Type 1\nzero = Type 0\n"));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition));
    // the holder is named in the kernel's words although it is this file's, not yet installed
    assert!(
        msg.contains("already taken, by a constructor of `ℕ`"),
        "{msg}"
    );
    // one declaration's two constructors of a name: refused, in the kernel's words, before any
    // type is read — also when a later boundary mentions the name (never an ambiguity)
    let (k, msg) = rejection("data D : Type 0 where\n  c : D\n  c : D → D\n");
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition));
    assert!(msg.contains("gives the name `c` twice"), "{msg}");
    let (k, _) = rejection(
        "data D : Type 0 where\n  c : D\n  c : D\n  p : (i : 𝕀) → D [i = 0 ↦ c | i = 1 ↦ c]\n",
    );
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition));
    // a local `ℕ` shadows the sort: `ℕ.zero` is then a projection from it (and ill-typed here)
    let (k, _) = rejection(&(base.to_string() + "f : ℕ → ℕ\nf = λ ℕ. ℕ.zero\n"));
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::ExpectedRecord));
    // level arguments after a real projection are a parse error, after `X.c` a path
    // constructor's (a point constructor refuses them as before)
    let (k, _) = rejection(
        "R : Type 2\nR = {f : Type 1}\nr : R\nr = record {f = Type 0}\nx : Type 1\nx = r.f {0}\n",
    );
    assert_eq!(k, FrontErrorKind::Parse);
    let (k, msg) = rejection(&(base.to_string() + "x : ℕ\nx = ℕ.zero {0}\n"));
    assert_eq!(k, FrontErrorKind::Parse);
    assert!(msg.contains("takes no level arguments"), "{msg}");
    // the editor: `.zero` after `Bin` is the constructor (colored so, and going to its line),
    // `Bin` before it the sort
    antt_terms::with_large_stack(|_| {
        use antt_ide::{Analysis, DefSite, TokenKind};
        let pool = crate::Pool::new(1);
        let src = base.to_string() + "b : Bin\nb = twice Bin.zero\n";
        let a = crate::ide::analyze(&src, &pool, antt_terms::StackBudget::UNLIMITED, &opened);
        let use_at = src.rfind("Bin.zero").unwrap() as u32;
        let tok = |off: u32| {
            a.tokens()
                .into_iter()
                .find(|t| t.span.contains(off))
                .map(|t| t.kind)
        };
        assert_eq!(tok(use_at), Some(TokenKind::DataType));
        assert_eq!(tok(use_at + 4), Some(TokenKind::Constructor)); // inside `.zero`
        let decl = src.find("zero : Bin").unwrap();
        assert_eq!(
            a.definition(use_at + 5),
            vec![DefSite::ThisFile(antt_ide::Span::new(decl, decl + 4))]
        );
        assert_eq!(a.hover(use_at + 5).unwrap().declared, "Bin.zero : Bin");
    });
}

/// Quoted names (`crate::names::text_name`): a name between double quotes is ONE
/// identifier whatever delimiters or keyword it holds, and `x."f"` a projection — how a surface
/// module's qualified and operator names travel through this format (antt-elab's checked-module
/// artifacts). And a name whose last UTF-8 byte is 0x85 (`𝔅`) followed by `.f` is a projection:
/// the lexer once read the byte as the NEL space and split it.
#[test]
fn quoted_names_and_projections_after_multibyte_names_lex_as_one_token_each() {
    use crate::lexer::{Tok, lex};
    let src = "\"Core.Path.◌≡◌\" {ℓ} A (r.\"the\") 𝔅.pure";
    let toks: Vec<Tok> = lex(src, 0, src.len())
        .unwrap()
        .into_iter()
        .map(|(t, _)| t)
        .collect();
    assert!(
        matches!(&toks[0], Tok::Ident(n) if n == "Core.Path.◌≡◌"),
        "{toks:?}"
    );
    assert!(
        toks.iter().any(|t| matches!(t, Tok::Proj(f) if f == "the")),
        "{toks:?}"
    );
    assert!(
        toks.iter()
            .any(|t| matches!(t, Tok::Proj(f) if f == "pure")),
        "{toks:?}"
    );
    assert!(!toks.contains(&Tok::Dot), "{toks:?}");
    assert!(lex("\"unclosed", 0, 9).is_err());
    // a definition so named loads and prints back quoted
    let s = load("\"M.id\" {ℓ} : (A : Type ℓ) → A → A\n\"M.id\" = λ A a. a\n\n\"M.use\" : (A : Type 0) → A → A\n\"M.use\" = λ A a. \"M.id\" {0} A a\n").unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    assert!(
        text.contains("\"M.use\" = λ A a. \"M.id\" {0} A a"),
        "{text}"
    );
    assert_eq!(
        load(&text)
            .unwrap()
            .print_all(StackBudget::UNLIMITED)
            .unwrap(),
        text
    );
}

/// An `Ext` type's boundary inside a `let`'s TYPE: its `[` re-admits equations as
/// cofibrations (the let's type otherwise refuses `=` until its own), as every other system's
/// bracket does — the elaborator writes such lets in its checked-module artifacts.
#[test]
fn an_ext_boundary_inside_a_let_type_reads_its_equations() {
    let s = load(
        "f : (A : Type 0) → (a : A) → Ext (i. A) [i = 0 ↦ a | 1 = i ↦ a]\nf = λ A a. let p : Ext (i. A) [i = 0 ↦ a | 1 = i ↦ a] = ⟨i⟩ a in p\n",
    );
    let s = s.unwrap_or_else(|e| panic!("{}", e.message));
    assert_eq!(
        load(&s.print_all(StackBudget::UNLIMITED).unwrap())
            .unwrap()
            .print_all(StackBudget::UNLIMITED)
            .unwrap(),
        s.print_all(StackBudget::UNLIMITED).unwrap()
    );
}

/// A name as the printers write it is read back as that one name, whatever stands before and after
/// it. (`{-a}` once opened a block comment and `{b-}` closed it, so that the reference checker never
/// read the items between two such level lists of a listing, and said yes to the rest.)
#[test]
fn a_written_name_reads_back_as_itself_wherever_it_stands() {
    use crate::names::{is_text_name, text_label, text_name};
    let lex = |text: &str| -> Vec<String> {
        let toks = crate::lexer::lex(text, 0, text.len()).unwrap_or_else(|e| panic!("{text}: {e}"));
        toks.into_iter().map(|(t, _)| format!("{t:?}")).collect()
    };
    let names = [
        "-",
        "-a",
        "b-",
        "-a-",
        "--",
        "--x",
        "-}",
        "{-",
        "-1",
        "1-",
        "a--b",
        "a-b",
        "is-prop",
        "‹…›",
        "x'",
        "_",
        "*",
        "+",
        "let",
        "Type",
        "a b",
        "?",
        "?x",
        "x?",
        "a@1",
        "λ",
        "→",
        "i0",
        "α",
        "·",
        "≡-refl",
        "{",
        "}",
        "01",
        "007",
        "12345678901",
    ];
    let (before, after) = (
        ["", "{", "(", "[", "x ", "{x ", ": "],
        ["", "}", ")", "]", " x", " x}", " :", " @ 0"],
    );
    for name in names {
        // (with its mark it is one token)
        let marked = format!("{}@1", text_name(name));
        assert_eq!(lex(&marked), [format!("Marked({name:?}, 1)")], "{marked}");
        for written in [text_name(name), text_label(name)] {
            for (b, a) in before
                .iter()
                .flat_map(|b| after.iter().map(move |a| (b, a)))
            {
                let (text, alone) = (format!("{b}{written}{a}"), format!("\"{name}\""));
                assert_eq!(lex(&text), [lex(b), lex(&alone), lex(a)].concat(), "{text}");
            }
        }
    }
    // a number as one writes it stands bare as a field's name, and nowhere else; there it is one token
    for number in ["0", "7", "12", "123456789"] {
        assert!(!is_text_name(number), "{number}");
        assert_eq!(text_label(number), number);
        for text in [
            format!("{{{number} : A}}"),
            format!("x.{number}"),
            format!("{{{number} = x}}"),
        ] {
            let quoted = text.replace(number, &format!("\"{number}\""));
            assert_eq!(lex(&text).len(), lex(&quoted).len(), "{text}");
        }
    }
    for number in ["00", "01", "1234567890", "9999999999"] {
        assert_eq!(text_label(number), format!("\"{number}\""));
    }
}

/// Every string is a name, and its quoted spelling reads back as it: each Unicode scalar value alone,
/// and between two letters.
#[test]
fn every_character_has_a_spelling_in_a_quoted_name() {
    use crate::lexer::{Tok, lex};
    use crate::names::{is_escaped, pieces, text_name};
    for c in (0..=0x10ffff).filter_map(char::from_u32) {
        for name in [c.to_string(), format!("a{c}b")] {
            let quoted = format!("\"{}\"", pieces(&name));
            assert_eq!(quoted.contains('\\'), is_escaped(c), "{quoted}");
            // (its quoted spelling, and what the printers write, which may be the bare word)
            for text in [&*quoted, &*text_name(&name)] {
                let toks = lex(text, 0, text.len()).unwrap_or_else(|e| panic!("{text}: {e}"));
                assert!(
                    matches!(&toks[..], [(Tok::Ident(n), _)] if *n == name),
                    "{text}: {toks:?}"
                );
            }
        }
    }
}

/// A name has one quoted spelling: whatever else a backslash does is a lexical error, and so is a backslash
/// outside quotes that begins no native literal.
#[test]
fn an_escape_is_written_in_one_way_and_only_where_it_is_needed() {
    use crate::lexer::{Tok, lex};
    let read = |text: &str| lex(text, 0, text.len());
    for (text, name) in [
        ("\"\"", ""),
        ("\"\\u{a}\"", "\n"),
        ("\"\\u{0}\"", "\0"),
        ("\"\\u{22}\\u{5c}\"", "\"\\"),
        ("\"a\\u{200b}\"", "a\u{200b}"),
        ("\" \"", " "),
    ] {
        let toks = read(text).unwrap_or_else(|e| panic!("{text}: {e}"));
        assert!(
            matches!(&toks[..], [(Tok::Ident(n), _)] if n == name),
            "{text}: {toks:?}"
        );
    }
    let toks = read("x.\"\\u{22}\" \"\".\"\" \"\"@1").unwrap();
    let shown: Vec<String> = toks.iter().map(|(t, _)| format!("{t:?}")).collect();
    assert_eq!(
        shown,
        [
            "Ident(\"x\")",
            "Proj(\"\\\"\")",
            "Ident(\"\")",
            "Proj(\"\")",
            "Marked(\"\", 1)"
        ],
    );
    for text in [
        "\"\\u{00}\"",
        "\"\\u{0a}\"",
        "\"\\u{A}\"",
        "\"\\u{}\"",
        "\"\\u{12\"",
        "\"\\u{1234567}\"",
        "\"\\u{d800}\"",
        "\"\\u{110000}\"",
        "\"\\u{20}\"",
        "\"\\u{61}\"",
        "\"\\n\"",
        "\"\\\\\"",
        "\"a\\\"",
        "\"\\",
        "\"a",
        "\"a\nb\"",
        "a\\b",
        "\\",
        "x.a\\b",
        "x.\\",
    ] {
        let e = read(text).err().unwrap_or_else(|| panic!("{text} is read"));
        assert_eq!(e.kind, FrontErrorKind::Parse, "{text}: {e}");
    }
    // an error points at the backslash, also after an earlier escape and a character of several bytes
    let e = read("x \"é\\u{a}\\u{61}\"").expect_err("not needed");
    assert_eq!(e.span.map(|s| s.0), Some("x \"é\\u{a}".len()), "{e}");
    let e = read("\"a\n  b\"").expect_err("not closed");
    assert!(
        e.message
            .contains("a quoted name must end on the line it starts on"),
        "{e}"
    );
}

/// The empty name is a name like any other: a definition's, a binder's, a label's, a field's, a level's. No
/// binder that cannot be named answers to it, or to any other spelling: not the hidden dimension under
/// which a path's type stands, nor the earlier names of `(x y : A) →`.
#[test]
fn the_empty_name_is_a_name() {
    let s = load(
        "\"\" : Type 1\n\"\" = Type 0\n\n\
         two : Type 1\ntwo = (x y : \"\") → \"\"\n\n\
         id : (A : Type 0) → A → A\nid = λ A \"\". \"\"\n\n\
         refl : (A : Type 0) (\"\" : A) → Path A \"\" \"\"\nrefl = λ A \"\". ⟨i⟩ \"\"\n\n\
         R : Type 1\nR = {\"\" : Type 0; z : \"\"}\n\n\
         w : (r : R) → r.\"\"\nw = λ r. r.z\n\n\
         l {\"\"} : Type (\"\" + 1)\nl = Type \"\"\n\n\
         record Q : Type 1 where\n  \"\" : Type 0\n  z : \"\"\n",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(s.globals().lookup("").is_some());
    // (were y's domain read under x by that name, it would be no type)
    load("data \"\" : Type 0 where\n  c : \"\"\n\ntwo : Type 0\ntwo = (x y : \"\") → \"\"\n")
        .unwrap_or_else(|e| panic!("{e}"));
    // (the proof that `λ [φ].` binds can be named: as a variable it is spelled `"*"`. The reader takes
    // it for that variable, so the refusal is the kernel's: a proof variable may stand nowhere)
    let e = load("t : [⊤] → Type 1\nt = λ [⊤]. \"*\"\n")
        .err()
        .expect("a proof variable is no term");
    assert_eq!(e.kind, FrontErrorKind::Kernel(ErrorKind::IllSorted), "{e}");
    assert!(e.to_string().contains("a proof variable"), "{e}");
    // with nothing of the name in scope it is unbound, wherever it stands in a path type
    for path in [
        "Path A \"\" \"\"",
        "Path \"\" A A",
        "Path \"_\" A A",
        "PathP (i. \"\") A A",
    ] {
        let e = load(&format!("p : (A : Type 0) → Type 1\np = λ A. {path}\n")).err();
        assert_eq!(
            e.map(|e| e.kind),
            Some(FrontErrorKind::UnboundName),
            "{path}"
        );
    }
}

/// A declared record's field hides a constructor, which is printed with a mark.
#[test]
fn a_constructor_behind_a_field_is_printed_with_a_mark() {
    let s = load("data D : Type 0 where\n  c : D\n\ndata E : D → Type 0 where\n  e : E c\n\nrecord Rc : Type 0 where\n  c : D\n  z : E D.c\n").unwrap();
    let text = s.print_all(StackBudget::UNLIMITED).unwrap();
    assert!(text.contains("  c : D\n  z : E c@1\n"), "{text}");
    let again = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
    assert_same_items(&s, &again, &text);
}

/// What `x@k` means: the binding of the spelling `x` after `k` nearer ones: the locals, innermost first; then
/// the top-level item of the name; then the built-in. Each text is well typed only under that reading.
#[test]
fn a_mark_passes_over_so_many_bindings() {
    let before = "data N : Type 0 where\n  zero : N\n\ndata B : Type 0 where\n  tt : B\n\n\
                  data IsN : N → Type 0 where\n  isn : IsN zero\n\n\
                  x : N\nx = zero\n\n";
    for (text, kind) in [
        ("t : (x : B) → (x : N) → IsN x → B\nt = λ x x p. x@1", None),
        ("t : (x : B) → (x : N) → IsN x → N\nt = λ x x p. x@2", None),
        ("t : (x : B) → (x : B) → IsN x@2\nt = λ x x. isn", None),
        ("t : (x : B) → IsN x@1\nt = λ x. isn", None),
        // a label, a field of a declared record, a let, a dimension
        ("t : Type 0\nt = {x : B; p : IsN x@1}", None),
        ("record R : Type 0 where\n  x : B\n  p : IsN x@1", None),
        ("t : IsN x\nt = let x : B = tt in the (IsN x@1) isn", None),
        // a sort and a constructor past a local; a constructor with its fields; by its sort
        ("t : (N : B) → N@1\nt = λ N. zero", None),
        ("t : (zero : B) → IsN zero@1\nt = λ zero. isn", None),
        ("t : (N : B) → IsN N@1.zero\nt = λ N. isn", None),
        // a projection from what the marked name means
        ("t : (r : {f : N}) → (r : B) → N\nt = λ r r. r@1.f", None),
        // the built-in past a definition of its name, and with level arguments
        (
            "Equiv : N\nEquiv = zero\n\nt : Type 0\nt = Equiv@1 {0} N N",
            None,
        ),
        (
            "t : (Equiv : B) → Type 0\nt = λ Equiv. Equiv@1 {0} N N",
            None,
        ),
        // an own sort, with the declaration's level parameters
        (
            "data D {a} (D : N) : Type a where\n  c : IsN D → D@1 {a} D",
            None,
        ),
        // the built-in stands past an ITEM of its name, and past nothing else; `Prim@k` is never the module;
        // past the item stands no sort; nor a constructor to be applied
        (
            "t : Type 0\nt = Equiv@1 {0} N N",
            Some(FrontErrorKind::UnboundName),
        ),
        (
            "t : (Equiv : B) → Type 0\nt = λ Equiv. Equiv@2 {0} N N",
            Some(FrontErrorKind::UnboundName),
        ),
        (
            "t : Type 0\nt = Prim@1.Equiv",
            Some(FrontErrorKind::UnboundName),
        ),
        ("t : N\nt = N@1.zero", Some(FrontErrorKind::UnboundName)),
        (
            "t : (N : B) → N@1\nt = λ N. N@2.zero",
            Some(FrontErrorKind::UnboundName),
        ),
        ("t : N\nt = zero@1 zero", Some(FrontErrorKind::UnboundName)),
        // more than there are; the wrong one
        (
            "t : (x : B) → N\nt = λ x. x@2",
            Some(FrontErrorKind::UnboundName),
        ),
        ("t : N\nt = zero@1", Some(FrontErrorKind::UnboundName)),
        (
            "t : (x : B) → (x : N) → N\nt = λ x x. x@1",
            Some(FrontErrorKind::Kernel(antt_terms::ErrorKind::TypeMismatch)),
        ),
        // where no marked name may stand
        ("t : (x@1 : B) → B\nt = λ x. x", Some(FrontErrorKind::Parse)),
        ("t : B → B\nt = λ x@1. tt", Some(FrontErrorKind::Parse)),
        ("t@1 : B\nt = tt", Some(FrontErrorKind::Parse)),
        ("t : Type 0\nt = {x@1 : B}", Some(FrontErrorKind::Parse)),
        (
            "t {a} : Type (a@1 + 1)\nt = Type a",
            Some(FrontErrorKind::Parse),
        ),
        (
            "t : (N : B) → N@1 → B\nt = λ N. elim N@1 {0} (λ n. B) tt",
            Some(FrontErrorKind::Parse),
        ),
        // what ends the digits; a digit that is none of the ten is a name's character
        (
            "t : (f : B → N) → (f : B) → (y : B) → N\nt = λ f f y. f@1(y)",
            None,
        ),
        (
            "t : (f : B → N) → (f : B) → (\"y\" : B) → N\nt = λ f f y. f@1\"y\"",
            None,
        ),
        ("t : (𝟏 : N) → (𝟏 : B) → N\nt = λ 𝟏 𝟏. 𝟏@1", None),
        (
            "t : (x : N) → (x : B) → N\nt = λ x x. x@1-- note",
            Some(FrontErrorKind::Parse),
        ),
        // what the printer writes for a label `_` that is meant (the kernel's API alone makes one) is refused,
        // also where a top-level item is named `_`
        (
            "data _ : Type 0 where\n\nt : Type 1\nt = {_ : Type 0; z : _@0}",
            Some(FrontErrorKind::Parse),
        ),
        (
            "data _ : Type 0 where\n\nt : Type 1\nt = {_ : Type 0; z : _}",
            None,
        ),
        // `_` has at most one binding
        ("t : B → B\nt = λ _. _@1", Some(FrontErrorKind::UnboundName)),
        // a mark is written in one way
        ("t : (x : B) → B\nt = λ x. x@0", Some(FrontErrorKind::Parse)),
        (
            "t : (x : B) → N\nt = λ x. x@01",
            Some(FrontErrorKind::Parse),
        ),
        (
            "t : (x : B) → N\nt = λ x. x@1x",
            Some(FrontErrorKind::Parse),
        ),
        (
            "t : (x : B) → N\nt = λ x. x@4294967296",
            Some(FrontErrorKind::Parse),
        ),
    ] {
        let got = load(&format!("{before}{text}\n")).err().map(|e| e.kind);
        assert_eq!(got, kind, "{text}");
    }
}

/// A label `_`, and a declared record's field `_`, that a later field means: the kernel's API alone makes them. A label binds whatever its spelling, so each is printed
/// `_`, and the print reads back as the same item, also beside a top-level item named `_` (it was printed `_@0`, which
/// is refused).
#[test]
fn an_underscore_that_is_meant_is_printed_as_text_that_reads_back() {
    use antt_terms::syntax::{Ix, Tm};
    let mut g = judged(antt_terms::Globals::on(antt_terms::StackBudget::UNLIMITED));
    let (ty1, body, sig) = {
        let ts = g.terms();
        let level = |n| ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(n))));
        let meant = || ts.add(Tm::Var(Ix(0)));
        let fields = ts.fields(&[(ts.name("_"), level(0)), (ts.name("z"), meant())]);
        let sig = antt_terms::record::RecordSig {
            name: "R".into(),
            level_names: vec![],
            level: antt_terms::level::Level::constant(1),
            params: vec![],
            fields: vec![("_".into(), level(0)), ("z".into(), meant())],
        };
        (level(1), ts.add(Tm::RecTy(fields)), sig)
    };
    let t = g.add_definition("t", &[], ty1, body).expect("t checks");
    let r = g.add_record(&sig).expect("R checks");
    let printed = [
        crate::session::print_def(&g, t, StackBudget::UNLIMITED)
            .unwrap()
            .expect("a definition"),
        crate::session::print_record(&g, r, StackBudget::UNLIMITED)
            .unwrap()
            .expect("a record"),
    ];
    assert!(
        printed[0].contains("t = {_ : Type 0; z : _}"),
        "{}",
        printed[0]
    );
    assert!(
        printed[1].contains("  _ : Type 0\n  z : _\n"),
        "{}",
        printed[1]
    );
    let built = (g.body_hash(t), g.record_hash(r));
    for before in [
        "",
        "data _ : Type 0 where\n\n",
        "record _ : Type 0 where\n\n",
    ] {
        let text = format!("{before}{}\n{}", printed[0], printed[1]);
        let s = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        let read = s.globals();
        let t = read.lookup("t").expect("t");
        let r = (s.items().iter().rev())
            .find_map(|item| match item {
                crate::Item::Record(r) => Some(*r),
                _ => None,
            })
            .expect("R");
        assert_eq!((read.body_hash(t), read.record_hash(r)), built, "{text}");
    }
    // `_@0` is still no mark
    let e = load("t : Type 1\nt = {_ : Type 0; z : _@0}\n")
        .err()
        .expect("refused");
    assert_eq!(e.kind, FrontErrorKind::Parse);
    assert!(
        e.message.contains("after `@` a mark has a number from 1"),
        "{e}"
    );
}

/// What is said of a mark that means nothing, and of a constructor whose sort a local hides.
#[test]
fn messages_about_marks_state_the_mark() {
    let before = "data D1 : Type 0 where\n  c : D1\n\ndata D2 : Type 0 where\n  c : D2\n\n";
    let said = |text: &str| {
        load(&format!("{before}{text}\n"))
            .err()
            .expect(text)
            .message
    };
    let unbound = said("t : (x : D1) → D1\nt = λ x. x@2");
    assert!(
        unbound.contains("`x@2` is not in scope: the mark passes over more bindings of `x`"),
        "{unbound}"
    );
    let ambiguous = said("t : (D1 : D2) → (D1 : D2) → D2\nt = λ D1 D1. c");
    assert!(
        ambiguous.contains("write it by its sort: `D1@2.c` or `D2.c`"),
        "{ambiguous}"
    );
    load(&format!(
        "{before}t : (D1 : D2) → (D1 : D2) → D1@2\nt = λ D1 D1. D1@2.c\n"
    ))
    .unwrap();
    // a head is stated with its mark: bare, it would be another thing at that place
    let e = "data E : Type 0 where\n  e : D1 → E\n\n";
    for (text, states) in [
        (
            "t : (D1 : D2) → D2\nt = λ D1. D1@1.nope",
            "`D1@1.nope`: sort `D1@1` has no constructor `nope`",
        ),
        (
            "t : (x x : D1) → D1\nt = λ x x. x@1 {0}",
            "`x@1` is a local variable",
        ),
        (
            "t : (e : D1) → E\nt = λ e. e@1",
            "the constructor `e@1` must be applied",
        ),
        (
            "t : (e : D1) → E\nt = λ e. e@1 e e",
            "the constructor `e@1` must be applied",
        ),
        (
            "t : (E : D1) → E@1\nt = λ E. E@1.e",
            "the constructor `E@1.e` must be applied",
        ),
        (
            "t : (E : D1) → E@1\nt = λ E. E@1.e E E",
            "the constructor `E@1.e` must be applied",
        ),
    ] {
        let message = said(&format!("{e}{text}"));
        assert!(message.contains(states), "{text}: {message}");
    }
    // where a marked name stands for a binder, a label, a level or the sort after `elim`, the parser says
    // what the token is and where one may stand (not everywhere: of a declaration's parameters
    // `(y x@1 : A)` it sees the first name only)
    for text in [
        "t : D1 → D1\nt = λ x@1. c",
        "t : (x@1 : D1) → D1\nt = λ x. x",
        "t : (x@1 y z : D1) → D1\nt = λ x y z. x",
        "t : (x y@1 z : D1) → D1\nt = λ x y z. x",
        "t : 𝕀 → D1\nt = λ (i@1 : 𝕀). D1.c",
        "t : Type 0\nt = {x@1 : D1}",
        "t : D1 → D1\nt = elim D1@1 {0} (λ x. D1) D1.c",
        "record R@1 : Type 0 where",
        "data D (x@1 : D1) : Type 0 where",
    ] {
        let message = said(text);
        let told = message.matches("marked name").count() == 1
            && message.contains("@1`")
            && message.contains(" stands where a name is used as a term, not where one is bound");
        assert!(told, "{text}: {message}");
    }
    // no marked name near the fault, or an honest one further off: no hint
    for text in [
        "t : D1\nt = λ. c",
        "t : (x x : D1) → D1\nt = λ x x. f (x@1) )",
        "t : (x x : D1) → Type 0\nt = λ x x. {a : f x@1 b : D1}",
    ] {
        assert!(!said(text).contains("marked name"), "{text}");
    }
}

/// Everywhere else `@` is the extension application's, as it was.
#[test]
fn an_at_sign_that_is_no_mark_applies_an_extension() {
    let before = "data N : Type 0 where\n  zero : N\n\n";
    for at in [
        "p @ 1",
        "p @1",
        "p@ 1",
        "p@i",
        "(p)@1",
        "p{- -}@1",
        "r.f@1",
        "r.\"f\"@1",
        "p@𝟏",
        "p@₁",
        "p@1@1",
    ] {
        let text = format!(
            "{before}t : (p p : Path N zero zero) → (r : {{f : Path N zero zero}}) → (i 𝟏 ₁ : 𝕀) → N\n\
             t = λ p p r (i 𝟏 ₁ : 𝕀). {at}\n"
        );
        load(&text).unwrap_or_else(|e| panic!("{at}: {e}"));
    }
}

/// A message is one line, whatever the names it states hold.
#[test]
fn a_name_with_a_line_end_does_not_break_a_message() {
    let e = load("x : Type 1\nx = \"a\\u{a}ok (1 definition)\"\n")
        .err()
        .expect("unbound");
    let said = e.to_string();
    assert!(
        said.contains("`a\\u{a}ok (1 definition)` is not in scope") && !said.contains('\n'),
        "{said}"
    );
    // the prose of a message is left as it is written
    let e = load("x : Type 1\nx = \"\\n\"\n").err().expect("no escape");
    assert!(e.to_string().contains("an escape is `\\u{H}`"), "{e}");
    let e = load("a\\b : Type 1\n").err().expect("a backslash");
    assert!(e.to_string().contains("`\"a\\u{22}b\"`"), "{e}");
    // the editor's diagnostic and its hover are one line each too
    use antt_ide::Analysis;
    let text = "\"a\\u{a}b\" : Type 1\n\"a\\u{a}b\" = Type 0\n\nx : Type 1\nx = \"c\\u{a}d\"\n";
    let a = antt_terms::with_large_stack(move |stack| {
        let arena = antt_terms::syntax::ArenaCapacity::SMALL;
        crate::ide::analyze_in(text, &crate::Pool::new(0), stack, arena, &opened)
    });
    assert!(a.diagnostics().iter().all(|d| !d.message.contains('\n')));
    assert!(
        a.diagnostics()
            .iter()
            .any(|d| d.message.contains("`c\\u{a}d`"))
    );
    let hover = (0..9).find_map(|at| a.hover(at)).expect("a hover");
    assert_eq!(hover.declared, "a\\u{a}b : Type 1");
}

/// Texts whose names were made to hide something from whoever reads the listing. Outside quoted names a
/// listing of them has nothing that opens or closes a comment but `--` at the start of a line, and each
/// item's header stands at the start of a line, in order. And the core text reads back as the same items.
#[test]
fn a_listing_hides_nothing_behind_a_name() {
    let texts = [
        // level lists that once opened and closed a comment around `hidden`
        "data X { -a } : Type 0 where\n\nhidden : Type 1\nhidden = Type 0\n\ndata Y { b- } : Type 0 where\n",
        "record R { -a } : Type 0 where\n\nhidden : Type 1\nhidden = Type 0\n\nrecord S { b- } : Type 0 where\n",
        // a level list that was a whole comment
        "record R { -a- } : Type 0 where\n",
        // the comment closed from inside a quoted binder, which went on to state another type
        "f {\"-a\"} : let \"-} : (Type 7) -- \" : Type 1 = Type 0 in Type 1\nf = Type 0\n",
        // an item that lost its own level list
        "f {\"-a\" \"b-\"} : Type 1\nf = Type 0\n\ng : Type 1\ng = f {0, 0}\n",
        // a level parameter spelled like a level
        "f {\"0\"} : Type (\"0\" + 1)\nf = Type \"0\"\n\ng : Type 2\ng = f {1}\n",
        // labels that are one number and two names
        "R : Type 1\nR = {\"1\" : Type 0; \"01\" : Type 0; z : \"1\"}\n",
        // a binder spelled like the printer's mark
        "f : (A : Type 0) → A → A\nf = λ A \"‹…›\". \"‹…›\"\n",
        // names that only an escape can spell: a level that once closed its quotes and stated another
        // type, with a comment or a line end after it; the empty name; what no text may hold
        "f {\"a\\u{22}} : (Pi _ (Type 1) (Type 1)) --\"} : (b : Type 0) → Type 1\nf = λ b. Type 0\n",
        "f {\"a\\u{22}} : (Pi _ (Type 1) (Type 1))\\u{a}-- \"} : (b : Type 0) → Type 1\nf = λ b. Type 0\n",
        "\"\" : Type 1\n\"\" = Type 0\n\ng : (\"\\u{5c}\" : \"\") → \"\"\ng = λ \"\\u{0}\". \"\\u{0}\"\n",
        "R : Type 1\nR = {\"\" : Type 0; \"\\u{200b}\" : \"\"; \"\\u{a}\" : \"\"}\n\nw : (r : R) → r.\"\"\nw = λ r. r.\"\\u{a}\"\n",
        "data \"\\u{22}\" : Type 0 where\n  \"\" : \"\\u{22}\"\n  \"\\u{a}\" : \"\\u{22}\" → \"\\u{22}\"\n",
    ];
    for src in texts {
        let s = load(src).unwrap_or_else(|e| panic!("{src}: {e}"));
        let listing = print_listing(&encode_session(&s)).expect("a listing");
        for line in listing.lines().filter(|l| !l.starts_with("--")) {
            // (every second piece between double quotes is a quoted name)
            for bare in line.split('"').step_by(2) {
                assert!(
                    !["{-", "-}", "--"].iter().any(|c| bare.contains(c)),
                    "{line}"
                );
            }
        }
        let g = s.globals();
        let mut rest = listing.as_str();
        for it in s.items() {
            let header = match *it {
                crate::Item::Def(d) => {
                    format!("\n{} ", crate::names::text_name(&g.def(d).unwrap().name))
                }
                crate::Item::Data(_) => "\ndata ".to_string(),
                crate::Item::Record(r) => {
                    format!(
                        "\nrecord {} ",
                        crate::names::text_name(&g.record(r).unwrap().name)
                    )
                }
            };
            let text = format!("\n{rest}");
            let at = text
                .find(&header)
                .unwrap_or_else(|| panic!("{header:?} in {listing}"));
            rest = &rest[at + header.len() - 1..];
        }
        let text = s.print_all(StackBudget::UNLIMITED).unwrap();
        let again = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        assert_same_items(&s, &again, &text);
    }
    let listed = |src: &str| print_listing(&encode_session(&load(src).unwrap())).unwrap();
    let levels = listed("f {\"0\"} : Type (\"0\" + 1)\nf = Type \"0\"\n");
    assert!(
        levels.contains("f {\"0\"} : (Type \"0\" + 1)\nf = (Type \"0\")"),
        "{levels}"
    );
    let labels = listed("R : Type 1\nR = {\"1\" : Type 0; \"01\" : Type 0; z : \"1\"}\n");
    assert!(
        labels.contains("(Sg (1 (Type 0)) (\"01\" (Type 0)) (z 1))"),
        "{labels}"
    );
}

/// A declared record's field is written, and meant by the later fields, under the name it has, whatever
/// that is: a numeral or the empty name (for which the printer of terms would invent `x`), the name of a
/// global that an earlier field means, of the record's own level parameter, or of the proof of a
/// `λ [φ].` in another field (from all of which it would prime a binder of its own). A binder inside a
/// parameter's type keeps a name that only a field has. A parameter's name can be changed, and where it is,
/// the new one keeps off the fields' too.
#[test]
fn a_declared_records_fields_are_printed_under_their_own_names() {
    let before = "x : Type 1\nx = Type 0\n\na : Type 1\na = Type 0\n\na' : Type 1\na' = Type 0\n\n\
                  \"*'\" : Type 1\n\"*'\" = Type 0\n\nP : ([⊤] → Type 0) → Type 0\nP = λ u. u *\n\n";
    for (record, printed) in [
        (
            "record Q : Type 1 where\n  \"7\" : Type 0\n  z : \"7\"\n",
            "  \"7\" : Type 0\n  z : \"7\"\n",
        ),
        (
            "record Q : Type 1 where\n  \"01\" : Type 0\n  z : \"01\"\n",
            "  z : \"01\"\n",
        ),
        (
            "record Q : Type 1 where\n  x : Type 0\n  \"\" : Type 0\n  z : \"\"\n",
            "  z : \"\"\n",
        ),
        (
            "record Q : Type 1 where\n  b : a\n  a : Type 0\n  c : a\n",
            "  b : a\n  a : Type 0\n  c : a\n",
        ),
        (
            "record Q {a} : Type (a + 1) where\n  a : Type a\n  c : a\n",
            "  a : Type a\n  c : a\n",
        ),
        (
            "record Q : Type 1 where\n  \"*\" : Type 0\n  y : Type 0\n  g : P (λ [⊤]. y)\n  h : \"*\"\n",
            "  h : \"*\"\n",
        ),
        (
            "record Q (\"7\" : Type 0) : Type 1 where\n  x : \"7\"\n",
            "record Q (\"7\" : Type 0) : Type 1 where\n  x : \"7\"\n",
        ),
        (
            "record Q (C : (a : Type 0) → a → Type 0) : Type 1 where\n  a : Type 0\n",
            "record Q (C : (a : Type 0) → a → Type 0)",
        ),
    ] {
        let s = load(&format!("{before}{record}")).unwrap_or_else(|e| panic!("{record}: {e}"));
        let text = s.print_all(StackBudget::UNLIMITED).unwrap();
        assert!(text.contains(printed), "{text}");
        let again = load(&text).unwrap_or_else(|e| panic!("{text}: {e}"));
        assert_same_items(&s, &again, &text);
    }
}

/// The printers decide by the lexer's own tables what stands bare: a word of the format is quoted, an
/// ordinary name is not.
#[test]
fn a_word_of_the_format_is_quoted_and_an_ordinary_name_is_not() {
    use crate::names::{is_text_name, text_name};
    for word in [
        "let",
        "in",
        "the",
        "Type",
        "record",
        "+",
        "data",
        "where",
        "elim",
        "com",
        "𝕀",
        "𝔽",
        "*",
        "Ext",
        "PathP",
        "Path",
        "coe",
        "fcoe",
        "tcoe",
        "hcom",
        "V",
        "vin",
        "vproj",
        "box",
        "cap",
        "in_s",
        "out_s",
        "Sub",
        "Core.Path.refl",
        "◌×◌",
        "is-prop?no",
        "0",
    ] {
        assert_eq!(text_name(word), format!("\"{word}\""));
    }
    for plain in ["x", "x'", "Nat·add", "◌⊕◌", "ℓ₁", "lets", "Types"] {
        assert!(is_text_name(plain) && text_name(plain) == plain, "{plain}");
    }
}

// ============================================================ characters no text may hold
// (lexer.rs `is_forbidden`; the table is generated: tools/invisible-characters)

/// What the lookup's binary search and its ASCII short cut rely on: the ranges are in order, do
/// not overlap, hold only code points a `char` can be, and start above ASCII. Two ranges of one
/// class never touch (the generator merges them), so the table has one spelling.
#[test]
fn the_invisible_table_is_sorted_disjoint_and_merged() {
    use crate::invisible_table::INVISIBLE;
    assert!(INVISIBLE[0].0 > 0x7F);
    for &(first, last, _) in INVISIBLE {
        assert!(first <= last, "U+{first:04X}..U+{last:04X}");
        assert!(char::from_u32(first).is_some() && char::from_u32(last).is_some());
        assert!(
            last < 0xD800 || first > 0xDFFF,
            "U+{first:04X}..U+{last:04X} runs over the surrogates"
        );
    }
    for w in INVISIBLE.windows(2) {
        assert!(w[0].1 < w[1].0, "out of order at U+{:04X}", w[1].0);
        assert!(
            w[0].1 + 1 < w[1].0 || w[0].2 != w[1].2,
            "two ranges that should be one at U+{:04X}",
            w[1].0
        );
    }
}

/// The lookup against a plain scan of the table, at both ends of every range and one step outside
/// each.
#[test]
fn the_invisible_lookup_agrees_with_a_scan_of_the_table() {
    use crate::invisible_table::INVISIBLE;
    use crate::lexer::invisible;
    for &(first, last, _) in INVISIBLE {
        for code in [first - 1, first, last, last + 1] {
            let Some(c) = char::from_u32(code) else {
                continue;
            };
            let scanned = INVISIBLE
                .iter()
                .find(|&&(a, b, _)| a <= code && code <= b)
                .map(|&(_, _, class)| class);
            assert_eq!(invisible(c), scanned, "U+{code:04X}");
        }
    }
}

/// Each class by representatives and by the ends of several of its ranges, with the visible
/// neighbors of those ends. These are facts of Unicode 15.1.0 written here by hand, so a fault in
/// the generator does not pass by agreeing with itself.
#[test]
fn each_class_of_invisible_character_is_recognized() {
    use crate::lexer::Invisible::{self, *};
    use crate::lexer::{forbidden, invisible, is_forbidden};
    let classes: [(Invisible, &[u32]); 6] = [
        (
            Format,
            &[
                0xAD, 0x600, 0x605, 0x61C, 0x6DD, 0x180E, 0x200B, 0x200F, 0x202A, 0x202E, 0x2060,
                0x2064, 0x2066, 0x206F, 0xFEFF, 0xFFF9, 0xFFFB, 0x110BD, 0x13430, 0x1343F, 0x1BCA0,
                0x1BCA3, 0x1D173, 0x1D17A, 0xE0001, 0xE0020, 0xE007F,
            ],
        ),
        (
            Ignorable,
            &[
                0x34F, 0x115F, 0x1160, 0x17B4, 0x17B5, 0x180B, 0x180D, 0x180F, 0x3164, 0xFE00,
                0xFE0F, 0xFFA0, 0xE0100, 0xE01EF,
            ],
        ),
        (Blank, &[0x2800, 0xFFFC, 0x13441, 0x13442, 0x16FE4, 0x1D159]),
        (
            RightToLeft,
            &[
                0x5BE, 0x5D0, 0x5EA, 0x608, 0x627, 0x660, 0x669, 0x6FF, 0x710, 0x7C0, 0xFB1D,
                0xFDFC, 0xFE70, 0x10800, 0x1E900, 0x1EE00,
            ],
        ),
        (
            PrivateUse,
            &[0xE000, 0xF8FF, 0xF0000, 0xFFFFD, 0x100000, 0x10FFFD],
        ),
        (
            Unassigned,
            &[
                0x378, 0x2065, 0xFDD0, 0xFDEF, 0xFFF0, 0xFFF8, 0xFFFE, 0xFFFF, 0x1FFFE, 0x323B0,
                0xDFFFF, 0xE0000, 0xE0002, 0xE001F, 0xE0080, 0xE00FF, 0xE01F0, 0xE0FFF, 0x10FFFE,
                0x10FFFF,
            ],
        ),
    ];
    for (class, codes) in classes {
        for &code in codes {
            let c = char::from_u32(code).unwrap();
            assert_eq!(invisible(c), Some(class), "U+{code:04X}");
            assert!(is_forbidden(c));
            let message = forbidden(c).unwrap();
            assert!(message.contains(&format!("U+{code:04X}")), "{message}");
        }
    }
    for code in [
        0x7E, 0xAC, 0xAE, 0x34E, 0x350, 0x377, 0x37A, 0x5BD, 0x606, 0x6F0, 0x2135, 0x2138, 0x115E,
        0x1161, 0x17B3, 0x17B6, 0x2010, 0x2027, 0x2030, 0x2070, 0x27FF, 0x2801, 0x3163, 0x3165,
        0xFDCF, 0xFE10, 0xFFA1, 0xFFFD, 0x1BC9F, 0x1D158, 0x1D15A, 0x1D172, 0x1D17B, 0x323AF,
    ] {
        let c = char::from_u32(code).unwrap();
        assert!(!is_forbidden(c) && forbidden(c).is_none(), "U+{code:04X}");
    }
}

/// White space is the space and the newline. Every other character of Unicode's White_Space and
/// every other control character is refused, by a message that names it.
#[test]
fn white_space_is_the_space_and_the_newline() {
    use crate::lexer::{forbidden, is_forbidden};
    assert!(!is_forbidden(' ') && !is_forbidden('\n'));
    for c in (0..=0x10FFFF).filter_map(char::from_u32) {
        if (c.is_whitespace() || c.is_control()) && c != ' ' && c != '\n' {
            assert!(is_forbidden(c), "{c:?}");
        }
    }
    for (c, says) in [
        ('\t', "tab"),
        ('\r', "carriage return"),
        ('\u{0}', "U+0000"),
        ('\u{1B}', "U+001B"),
        ('\u{85}', "U+0085"),
        ('\u{A0}', "U+00A0"),
        ('\u{1680}', "U+1680"),
        ('\u{200A}', "U+200A"),
        ('\u{2028}', "U+2028"),
        ('\u{3000}', "U+3000"),
    ] {
        let message = forbidden(c).unwrap();
        assert!(message.contains(says), "{message}");
    }
}

/// [`crate::lexer::forbidden_what`] is the first clause of the message, in each of its eleven forms.
#[test]
fn which_character_it_is_without_the_advice() {
    use crate::invisible_table::UNICODE_VERSION as version;
    use crate::lexer::{forbidden, forbidden_what};
    for (c, what) in [
        ('\t', "tab character (U+0009)".to_string()),
        ('\r', "carriage return (U+000D)".to_string()),
        ('\u{feff}', "byte-order mark (U+FEFF)".to_string()),
        ('\u{202e}', "format control U+202E".to_string()),
        ('\u{34f}', "invisible character U+034F".to_string()),
        ('\u{2800}', "blank character U+2800".to_string()),
        ('\u{e000}', "private-use code point U+E000".to_string()),
        (
            '\u{ffff}',
            format!(
                "U+FFFF is not a character in Unicode {version}, the version antt reads text by"
            ),
        ),
        ('\u{5d0}', "right-to-left character U+05D0".to_string()),
        ('\u{1}', "control character U+0001".to_string()),
        ('\u{a0}', "whitespace character U+00A0".to_string()),
    ] {
        assert_eq!(
            forbidden_what(c),
            Some(what.clone()),
            "U+{:04X}",
            u32::from(c)
        );
        // it is how the whole message begins, and the message goes on
        let whole = forbidden(c).unwrap();
        assert!(
            whole.starts_with(&what) && whole.len() > what.len(),
            "{whole}"
        );
    }
    assert_eq!(forbidden_what('a'), None);
    assert_eq!(forbidden_what('\n'), None);
}

/// A core text with a forbidden character anywhere in it is refused at that character, and admits
/// nothing: in a name, a reserved word, a number, a quoted name, between tokens, in a comment of
/// either kind, inside the two characters that end a block comment, before the first declaration
/// and after the last.
#[test]
fn a_core_text_with_a_forbidden_character_is_refused_wherever_it_stands() {
    // `·` marks where the character goes
    let places = [
        "A· : Type 1\nA· = Type 0\n",
        "·A : Type 1\n",
        "A : Ty·pe 1\nA = Type 0\n",
        "A : Type 1·\nA = Type 0\n",
        "\"A·\" : Type 1\n\"A·\" = Type 0\n",
        "A :· Type 1\nA = Type 0\n",
        "A : Type 1\nA =·Type 0\n",
        "A : Type 1 -- a · comment\nA = Type 0\n",
        "A : Type 1 {- a · comment -}\nA = Type 0\n",
        "A : Type 1\n{- hidden -·}\nA = Type 0\n{- -}\n",
        "-- a · header\nA : Type 1\nA = Type 0\n",
        "{- a · header -}\nA : Type 1\nA = Type 0\n",
        "·\nA : Type 1\nA = Type 0\n",
        " ·\nA : Type 1\nA = Type 0\n",
        "A : Type 1\nA = Type 0\n-- the · end",
        "A : Type 1\nA = Type 0\n·",
    ];
    let characters = [
        '\u{1D173}',
        '\u{202E}',
        '\u{200B}',
        '\u{FE0F}',
        '\u{2800}',
        '\u{E000}',
        '\u{378}',
        '\u{FFFF}',
        '\u{E0080}',
        '\u{5D0}',
        '\t',
        '\r',
        '\u{1B}',
        '\u{A0}',
        '\u{200A}',
        '\u{2028}',
    ];
    for place in places {
        for c in characters {
            let src = place.replace('·', &c.to_string());
            let at = src.find(c).unwrap();
            let mut s = session(antt_terms::StackBudget::UNLIMITED);
            let e = s.load(&src).expect_err("accepted");
            assert_eq!(e.kind, FrontErrorKind::Parse, "{src:?}");
            assert_eq!(
                e.span,
                Some((at, at + c.len_utf8())),
                "{src:?}: {}",
                e.message
            );
            assert_eq!(e.message, crate::lexer::forbidden(c).unwrap(), "{src:?}");
            assert!(s.items().is_empty(), "{src:?} admitted something");
        }
        // the same text without the character is in order, or at least is not refused for one
        let plain = place.replace('·', "");
        if let Err(e) = load(&plain) {
            assert!(!e.message.contains("U+"), "{plain:?}: {}", e.message);
        }
    }
}

/// Before the first declaration stand comments and blank lines only. Anything else there belongs to
/// no declaration and is refused where it starts.
#[test]
fn text_before_the_first_declaration_is_read() {
    for (src, at, span) in [
        (
            "  bad : Type 0\n  bad = Type 0\nA : Type 1\nA = Type 0\n",
            (1, 3),
            (2, 5),
        ),
        (
            "-- c\n\n bad : Type 0\nA : Type 1\nA = Type 0\n",
            (3, 2),
            (7, 10),
        ),
        ("  bad : Type 0\n", (1, 3), (2, 5)),
        // (the span is the whole token's, and ends on a character boundary)
        ("  ℕ : Type 1\nA : Type 1\nA = Type 0\n", (1, 3), (2, 5)),
        (
            "{- c -} bad : Type 0\nA : Type 1\nA = Type 0\n",
            (1, 9),
            (8, 11),
        ),
        ("{- never closed\nA : Type 1\nA = Type 0\n", (1, 1), (0, 1)),
    ] {
        let mut s = session(antt_terms::StackBudget::UNLIMITED);
        let e = s.load(src).expect_err("accepted");
        assert_eq!(
            (e.kind, e.pos, e.span),
            (FrontErrorKind::Parse, Some(at), Some(span)),
            "{src:?}: {}",
            e.message
        );
        assert!(s.items().is_empty(), "{src:?} admitted something");
    }
    for src in [
        "",
        "\n\n",
        "-- c\n  -- d\n{- e\n f -}\n  {- g -}\n",
        "-- c\n  -- d\n{- e\n f -}\n\nA : Type 1\nA = Type 0\n",
    ] {
        load(src).unwrap_or_else(|e| panic!("{src:?}: {}", e.message));
    }
}

/// The lexer refuses the same characters by itself, for a caller that has not run
/// `check_characters`: none is part of a name or is skipped as white space.
#[test]
fn the_core_lexer_takes_no_forbidden_character_into_a_token() {
    use crate::lexer::{forbidden, lex};
    for c in [
        '\u{1D173}',
        '\u{2800}',
        '\u{E000}',
        '\u{378}',
        '\u{5D0}',
        '\t',
        '\u{A0}',
    ] {
        for src in [
            format!("A{c}"),
            format!("{c}A"),
            format!("A {c} B"),
            format!("x.f{c}"),
            format!("\"A{c}\""),
            format!("x.\"f{c}\""),
        ] {
            let e = lex(&src, 0, src.len()).expect_err("lexed");
            let at = src.find(c).unwrap();
            assert_eq!(
                (e.message, e.span),
                (forbidden(c).unwrap(), Some((at, at + c.len_utf8()))),
                "{src:?}"
            );
        }
    }
}

/// Every character of every antt text in `lib/` and `port/`, comments included, is one a text may
/// hold: the rule refuses what cannot be seen, not what mathematics is written in.
#[test]
fn the_libraries_hold_no_forbidden_character() {
    fn walk(dir: &std::path::Path, texts: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(&path, texts);
            } else if path.extension().is_some_and(|e| e == "antt") {
                texts.push(path);
            }
        }
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut texts = Vec::new();
    walk(&root.join("lib"), &mut texts);
    walk(&root.join("port"), &mut texts);
    assert!(texts.len() > 500, "only {} texts found", texts.len());
    for path in texts {
        let text = std::fs::read_to_string(&path).unwrap();
        if let Err(e) = crate::lexer::check_characters(&text) {
            panic!("{}:{:?}: {}", path.display(), e.pos, e.message);
        }
    }
}

// ============================================================ admission on trust
// (antt_terms::trust; `Session::load_trusted`, the text-format twin of `load_items_trusted`,
// which antt-elab's artifact loader uses for a file of the cache)

const TRUSTED: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

data Even | Odd : Type 0 where
  ezero : Even
  esuc : Odd → Even
  osuc : Even → Odd

record Pair {ℓ} (A : Type ℓ) : Type ℓ where
  fst : A
  snd : A

data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [i = 0 ↦ base | i = 1 ↦ base]

data Vec (A : Type 0) : ℕ → Type 0 where
  vnil  : Vec A zero
  vcons : (m : ℕ) → A → Vec A m → Vec A (suc m)

add : ℕ → ℕ → ℕ
add = λ m n. elim ℕ {0} (λ _. ℕ) n (λ k ih. suc ih) m

two : ℕ
two = suc (suc zero)

four : ℕ
four = add two two

EqN : ℕ → ℕ → Type 1
EqN = λ m n. (P : ℕ → Type 0) → P m → P n

pf : EqN four (suc (suc (suc (suc zero))))
pf = λ P p. p

swap {ℓ} : (A : Type ℓ) → Pair {ℓ} A → Pair {ℓ} A
swap = λ A p. record {fst = p.snd; snd = p.fst}
";

fn load_trusted(src: &str) -> Result<Session, crate::FrontError> {
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    s.load_trusted(
        src,
        antt_terms::trust::TrustedAdmission::granted_by_the_user(),
    )?;
    Ok(s)
}

/// `Session::load_trusted` installs exactly the table `Session::load` installs — the same items in
/// the same order with the same interface, body and declaration hashes (what LATER items' traces
/// record of them, so an item checked against a trusted import reads what it would have read
/// against a checked one) — every one of them marked `Admission::Trusted` and counted by the
/// session, the prelude's and a checked load's marked `Checked`; and it runs no CHECK task (the
/// scope pass's own is not reported): the timings record no steps and no reads.
#[test]
fn trusted_admission_installs_what_a_check_installs_without_checking() {
    use antt_terms::trust::Admission;
    let checked = load(TRUSTED).unwrap();
    let trusted = load_trusted(TRUSTED).unwrap();
    let (gc, gt) = (checked.globals(), trusted.globals());
    assert_eq!(gc.defs().len(), gt.defs().len());
    for (c, t) in gc.defs().iter().flatten().zip(gt.defs().iter().flatten()) {
        assert_eq!(c.name, t.name);
        assert_eq!(hashes_of(gc, c), hashes_of(gt, t), "{}", c.name);
        assert_eq!(c.level_params, t.level_params);
        assert_eq!(c.mentions, t.mentions, "{}", c.name);
    }
    assert_eq!(gc.datas().len(), 4);
    for (c, t) in gc.datas().iter().flatten().zip(gt.datas().iter().flatten()) {
        assert_eq!(
            gc.data_hash(c.id),
            gt.data_hash(t.id),
            "{}",
            c.sorts[0].name
        );
        assert_eq!(c.mentions, t.mentions);
        assert_eq!(
            (c.admission, t.admission),
            (Admission::Checked, Admission::Trusted)
        );
        assert!(t.trace.reads.is_empty());
    }
    assert_eq!(gc.records().len(), 1);
    for (c, t) in gc
        .records()
        .iter()
        .flatten()
        .zip(gt.records().iter().flatten())
    {
        assert_eq!(gc.record_hash(c.id), gt.record_hash(t.id));
        assert_eq!(
            (c.admission, t.admission),
            (Admission::Checked, Admission::Trusted)
        );
    }
    // the file's own definitions are trusted; the prelude's, admitted when the session opened,
    // were checked — in both sessions
    let own: Vec<&str> = trusted
        .items()
        .iter()
        .filter_map(|i| match i {
            crate::Item::Def(d) => Some(&*gt.def(*d).unwrap().name),
            _ => None,
        })
        .collect();
    assert_eq!(own, ["add", "two", "four", "EqN", "pf", "swap"]);
    for d in gt.defs().iter().flatten() {
        let expect = if own.contains(&&*d.name) {
            Admission::Trusted
        } else {
            Admission::Checked
        };
        assert_eq!(d.admission, expect, "{}", d.name);
        if d.admission.is_trusted() {
            assert!(
                d.trace.reads.is_empty(),
                "{}: nothing was read — nothing ran",
                d.name
            );
        }
    }
    assert!(
        gc.defs()
            .iter()
            .flatten()
            .all(|d| d.admission == Admission::Checked)
    );
    assert_eq!(gt.admitted_on_trust(), own.len() + 4 + 1);
    assert_eq!(gc.admitted_on_trust(), 0);
    // no task ran: no steps, no reads; the checked load's proof by computation took steps and
    // unfolded `four`
    assert!(
        trusted
            .timings()
            .iter()
            .all(|t| t.steps == 0 && t.bodies.is_empty() && t.interfaces.is_empty())
    );
    let pf = checked.timings().iter().find(|t| t.name == "pf").unwrap();
    assert!(
        pf.steps > 0 && pf.bodies.iter().any(|b| b == "four"),
        "{pf:?}"
    );
}

/// What admission on trust still refuses, and what it does not. A name already taken is refused
/// with the check's own words (the session's tables would otherwise hold two items of one name);
/// a text that does not scope admits nothing, as under a check. But an ILL-TYPED definition —
/// `Type 0` claimed to be a natural number — which the check rejects, is ADMITTED on trust: that
/// is the trust, and why the grant is made only where a user asked for it. NOT admitted are the
/// two malformations this front end lets through to the kernel — a written hole `?` and an item
/// given the wrong number of level arguments: the kernel's scope pass, the one pass a trusted
/// item still gets, refuses them with a check's kind and words (docs/soundness-ledger.md I13:
/// well-scoped is established at load, well-typed is what is trusted).
#[test]
fn trusted_admission_refuses_taken_names_and_believes_types() {
    let ill = format!("{NAT}bad : ℕ\nbad = Type 0\n");
    let (k, _) = kind(&ill);
    assert_eq!(k, FrontErrorKind::Kernel(ErrorKind::TypeMismatch));
    let s = load_trusted(&ill).expect("admitted on trust, unchecked");
    assert_eq!(s.type_of("bad", StackBudget::UNLIMITED).unwrap(), "ℕ");
    assert!(
        s.globals()
            .def(s.globals().lookup("bad").unwrap())
            .unwrap()
            .admission
            .is_trusted()
    );
    let hole = "h : Type 1\nh = ?\n";
    let arity = "T {ℓ} : Type (ℓ + 1)\nT = Type ℓ\n\nnoLevels : Type 1\nnoLevels = T\n";
    let in_sig = "T {ℓ} : Type (ℓ + 1)\nT = Type ℓ\n\ndata D : Type 1 where\n  mk : T → D\n";
    let in_rec = "T {ℓ} : Type (ℓ + 1)\nT = Type ℓ\n\nrecord R : Type 1 where\n  f : T\n";
    for (src, k) in [
        (hole, ErrorKind::MetaInKernel),
        (arity, ErrorKind::LevelArity),
        (in_sig, ErrorKind::LevelArity),
        (in_rec, ErrorKind::LevelArity),
    ] {
        let (by_check, by_trust) = (load(src).err(), load_trusted(src).err());
        let (by_check, by_trust) = (by_check.expect("refused"), by_trust.expect("refused"));
        assert_eq!(by_check.kind, FrontErrorKind::Kernel(k), "{src}");
        assert_eq!(by_trust.kind, by_check.kind, "{src}");
    }
    // a taken name: the same refusal either way, nothing after it admitted
    let dup = format!("{NAT}two : ℕ\ntwo = zero\nfive : ℕ\nfive = suc four\n");
    let by_check = load(&dup).err().expect("refused");
    let by_trust = load_trusted(&dup).err().expect("refused");
    assert_eq!(by_check.kind, by_trust.kind);
    assert_eq!(by_check.message, by_trust.message);
    let mut s = session(antt_terms::StackBudget::UNLIMITED);
    let _ = s.load_trusted(
        &dup,
        antt_terms::trust::TrustedAdmission::granted_by_the_user(),
    );
    assert!(s.globals().lookup("four").is_some() && s.globals().lookup("five").is_none());
    // likewise a data declaration whose constructor (or sort) bears a taken name, and a
    // definition named like an installed constructor: the data signature's name rule is the
    // check's (`DataSig::first_unavailable_name`), shared, not re-implemented
    for dup in [
        format!("{NAT}data B : Type 0 where\n  add : B\n"),
        format!("{NAT}data two : Type 0 where\n  tt : two\n"),
        format!("{NAT}suc : ℕ\nsuc = zero\n"),
    ] {
        let (by_check, by_trust) = (load(&dup).err(), load_trusted(&dup).err());
        let (by_check, by_trust) = (by_check.expect("refused"), by_trust.expect("refused"));
        assert_eq!(
            by_check.kind,
            FrontErrorKind::Kernel(ErrorKind::DuplicateDefinition),
            "{dup}"
        );
        assert_eq!(
            (by_check.kind, &by_check.message),
            (by_trust.kind, &by_trust.message)
        );
    }
    // a text that does not scope admits nothing past the error
    let unbound = format!("{NAT}six : ℕ\nsix = suc fivv\n");
    assert_eq!(
        load_trusted(&unbound).err().expect("refused").kind,
        FrontErrorKind::UnboundName
    );
}

// ============================================================ the binary form of a module's items
// (`crate::binary`; what a checked-module artifact's body holds — antt-elab's `artifact.rs`)

use crate::{Item, Pool, Schedule};

/// A session's admitted items, as the artifact writer lists them.
fn item_refs(s: &Session) -> Vec<antt_terms::globals::ItemRef> {
    use antt_terms::globals::ItemRef;
    s.items()
        .iter()
        .map(|it| match *it {
            Item::Def(d) => ItemRef::Def(d),
            Item::Data(x) => ItemRef::Data(x),
            Item::Record(r) => ItemRef::Record(r),
        })
        .collect()
}

fn encode_session(s: &Session) -> Vec<u8> {
    crate::binary::encode(s.globals(), &item_refs(s), &|x| s.data_sig(x).cloned())
        .expect("encodable")
}

/// The writer's check of `bytes` against every item of the session they were encoded from.
fn read_back_in(s: &Session, bytes: &[u8]) -> Result<(), crate::binary::NotReadBack> {
    crate::binary::read_back(
        bytes,
        s.globals(),
        &item_refs(s),
        &|x| s.data_sig(x).cloned(),
        "",
    )
}

/// The hashes of the interface and of the body of `d`, a definition that `g` holds.
fn hashes_of(
    g: &antt_terms::Globals,
    d: &antt_terms::globals::Def,
) -> (crate::hash::Digest, crate::hash::Digest) {
    let id = g.lookup(&d.name).expect("held");
    (
        g.iface_hash(id).expect("held"),
        g.body_hash(id).expect("held"),
    )
}

/// A table of hashes makes a hash when it is first asked for, keeps it, and gives what is made anew: of every item of a
/// session, so no two items share a place in the table.
#[test]
fn a_kept_hash_is_made_once_and_is_the_one_made_anew() {
    use antt_terms::syntax::{DataId, DefId, RecordId};
    let session = load(TRUSTED).unwrap();
    let (g, kept) = (session.globals(), crate::digest::Digests::default());
    let hashes = kept.of(g);
    assert_eq!(kept.kept(), 0);
    let mut asked = 0;
    for _ in 0..2 {
        for d in (0..g.defs().len() as u32).map(DefId) {
            assert_eq!(hashes.iface_hash(d), g.iface_hash(d), "{d:?}");
            assert_eq!(hashes.body_hash(d), g.body_hash(d), "{d:?}");
        }
        for x in (0..g.datas().len() as u32).map(DataId) {
            assert_eq!(hashes.data_hash(x), g.data_hash(x), "{x:?}");
        }
        for r in (0..g.records().len() as u32).map(RecordId) {
            assert_eq!(hashes.record_hash(r), g.record_hash(r), "{r:?}");
        }
        let items = g.datas().iter().flatten().count() + g.records().iter().flatten().count();
        let all = 2 * g.defs().iter().flatten().count() + items;
        assert!(all > 20 && (asked == 0 || asked == all), "{asked}, {all}");
        assert_eq!(kept.kept(), all);
        asked = all;
    }
    assert_eq!(hashes.iface_hash(DefId(u32::MAX)), None);
    assert_eq!(kept.kept(), asked);
}

/// Hashes that other threads make ahead are those that are made when asked for, with bound names and without.
#[test]
fn hashes_made_ahead_are_those_made_when_asked_for() {
    use crate::digest::Digests;
    use antt_terms::syntax::{DataId, DefId, RecordId};
    let session = load(TRUSTED).unwrap();
    let g = session.globals();
    for table in [Digests::default, Digests::with_bound_names] {
        let (early, late) = (table(), table());
        let (ahead, items) = (&early.ahead(g), &Vec::from_iter(g.item_refs()));
        let make =
            |n| (items.iter().skip(n).step_by(3)).for_each(|it| _ = ahead.of(&ahead.terms(), *it));
        std::thread::scope(|s| (0..3).for_each(|n| _ = s.spawn(move || make(n))));
        let made = early.kept();
        let all = |of: crate::digest::DigestsOf<'_>| {
            let ids = |n: usize| 0..n as u32;
            let defs = ids(g.defs().len()).map(DefId);
            let defs = defs.flat_map(|d| [of.iface_hash(d), of.body_hash(d)]);
            let datas = ids(g.datas().len()).map(|x| of.data_hash(DataId(x)));
            let records = ids(g.records().len()).map(|r| of.record_hash(RecordId(r)));
            defs.chain(datas).chain(records).collect::<Vec<_>>()
        };
        assert_eq!(all(early.of(g)), all(late.of(g)));
        assert!(made > 20 && made == late.kept() && made == early.kept());
    }
}

/// A content hash leaves the names of bound variables out, and a cache's hash covers them: at each form of term that binds a name, and in
/// each of the four hashes of an item.
#[test]
fn a_caches_hash_tells_bound_names_apart_and_a_content_hash_does_not() {
    use crate::digest::{BoundNamesToo, Digests, hash_term};
    use antt_terms::syntax::{DataId, Ix, Name, RecordId, Tm};
    let session = load(TRUSTED).unwrap();
    let g = session.globals();
    let ts = g.terms();
    let v = ts.add(Tm::Var(Ix(0)));
    let forms: [(&str, &dyn Fn(Name) -> Tm); 8] = [
        ("Let", &|x| Tm::Let(x, v, v, v)),
        ("Pi", &|x| Tm::Pi(x, v, v)),
        ("Lam", &|x| Tm::Lam(x, v)),
        ("Bind", &|x| Tm::Bind(x, v)),
        ("ILam", &|x| Tm::ILam(x, v)),
        ("CLam", &|x| Tm::CLam(x, v)),
        ("Ext", &|x| Tm::Ext(x, v)),
        ("ExtLam", &|x| Tm::ExtLam(x, v)),
    ];
    for (what, form) in forms {
        let (a, b) = (ts.add(form(ts.name("x"))), ts.add(form(ts.name("y"))));
        assert_eq!(hash_term(ts, g, a), hash_term(ts, g, b), "{what}");
        // (nor where the name is changed in one of two equal parts)
        let pair = |l, r| hash_term(ts, g, ts.add(Tm::App(l, r)));
        assert_eq!(pair(a, a), pair(a, b), "{what}");
        let named = |t| hash_term(ts, &BoundNamesToo(g), t);
        assert_ne!(named(a), named(b), "{what}");
