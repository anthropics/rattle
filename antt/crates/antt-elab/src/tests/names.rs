// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! [`NameTable`]: the names another front end hands antt (src/names.rs).

use super::nm;
use crate::names::NameTable;
use crate::span::Span;

/// The span of the first `what` in `src`.
fn at(src: &str, what: &str) -> Span {
    let s = src
        .find(what)
        .unwrap_or_else(|| panic!("`{what}` is in the source"));
    Span::new(s, s + what.len())
}

/// A name is minted at its own place in the front end's text, and read back from that text: its
/// text, its span, and the token the scoped tree stores, which the session's view of the table
/// reads the same.
#[test]
fn a_name_is_minted_at_its_place_and_read_back_from_the_source() {
    let src = "fn idℕ (x : ℕ) = x\n  where _ = x";
    let mut names = NameTable::unbranded(src);
    let id = names
        .name(&nm("idℕ"), at(src, "idℕ"))
        .expect("a name with a non-ASCII letter");
    let x = names.name(&nm("x"), at(src, "x")).expect("x");
    let blank = names.underscore(at(src, "_")).expect("a written _");
    assert_eq!((names.text(id), names.span(id)), ("idℕ", at(src, "idℕ")));
    assert_eq!(names.text(x), "x");
    assert!(blank.is_underscore() && !x.is_underscore());
    assert_eq!(
        names.text(blank),
        "_",
        "the elaborator knows an unnamed binder by this text"
    );
    assert_ne!(id.tok(), x.tok(), "one token per occurrence");
    let toks = names.toks();
    assert_eq!(
        (toks.text(x.tok()), toks.span(x.tok())),
        ("x", at(src, "x"))
    );
    // line and column as the lexer counts them (0-based; columns in code points, not bytes: `x`
    // stands after `fn idℕ (`, eight characters and ten bytes)
    let t = toks.tokens().get(x.tok());
    assert_eq!((t.line, t.col), (0, 8), "{t:?}");
    let t = toks.tokens().get(blank.tok());
    assert_eq!((t.line, t.col), (1, 8), "{t:?}");
    // operator names, primes and subscripts are names
    let ops = "◌+◌ if◌then◌else◌ ∷◌ x' x₁";
    let mut names = NameTable::unbranded(ops);
    for w in ops.split(' ') {
        names
            .name(&nm(w), at(ops, w))
            .unwrap_or_else(|e| panic!("{w}: {e}"));
    }
}

/// What is refused, each with the place and words that say what to do: a place that is not in
/// the text or splits a character, a place whose text is not the name, and a spelling antt's
/// lexer does not read as one name, bare or escaped (a hole, two tokens).
#[test]
fn a_name_antt_could_not_read_back_is_refused_with_its_place() {
    let src = "let λx = 12 in ?h a b ℕ";
    let mut names = NameTable::unbranded(src);
    let why = |r: Result<_, crate::names::NameRefused>| r.expect_err("refused").to_string();
    // (what is no name is refused where the name is made, with the place that its maker's caller gives; the rest at the door)
    fn mint<'t>(
        names: &mut NameTable<'_, 't>,
        text: &str,
        place: Span,
    ) -> Result<crate::names::NameRef<'t>, crate::names::NameRefused> {
        use crate::names::Name;
        let name = Name::read(text).or_else(|_| Name::atom(text));
        names.name(&name.map_err(|e| e.at(place))?, place)
    }
    // each refusal carries the place it was given
    assert_eq!(
        mint(&mut names, "?h", at(src, "?h"))
            .expect_err("refused")
            .at,
        at(src, "?h")
    );
    let past = Span::new(src.len(), src.len() + 1);
    assert!(
        why(mint(&mut names, "x", past)).contains("not a piece of the source text"),
        "past the end"
    );
    let n = src.find('ℕ').unwrap();
    let inside = Span::new(n + 1, n + 2);
    assert!(
        why(mint(&mut names, "x", inside)).contains("between characters"),
        "inside ℕ"
    );
    assert!(
        why(mint(&mut names, "y", at(src, "a"))).contains("reads `a`"),
        "the text there is another name"
    );
    assert!(
        why(mint(&mut names, "?h", at(src, "?h"))).contains("cannot be a name in antt"),
        "a hole"
    );
    assert!(
        why(mint(&mut names, "a b", at(src, "a b"))).contains("more than one word"),
        "two names"
    );
    assert!(
        why(mint(&mut names, "a ", at(src, "a "))).contains("a space or a comment around"),
        "a space after it"
    );
    assert!(
        why(mint(&mut names, "", Span::new(0, 0))).contains("cannot be empty"),
        "nothing"
    );
    assert!(
        why(mint(&mut names, "_", at(src, "a"))).contains("`_` is not a name in antt"),
        "no name"
    );
    assert!(
        why(names.underscore(at(src, "a"))).contains("reads `a`"),
        "no _ there"
    );
    // nothing refused left a token behind
    assert_eq!(names.toks().tokens().len(), 0);
}

/// A spelling is a name here if antt's lexer reads it as one name, bare or escaped: what antt's own
/// text writes `«in»` a front end hands over as `in`. The name is the spelling itself; the escape is
/// how it is WRITTEN ([`crate::names::written`]).
#[test]
fn what_antts_text_writes_escaped_is_a_front_ends_name() {
    let src = "in λ → : = -- --x abbrev unfolding where 0x10 0b6a 1_000 42 007";
    let mut names = NameTable::unbranded(src);
    for w in src.split(' ') {
        let n = names
            .name(&nm(w), at(src, w))
            .unwrap_or_else(|e| panic!("{w}: {e}"));
        assert_eq!(names.text(n), w);
        assert_eq!(crate::names::written(w), format!("«{w}»"));
    }
    // what no escape may hold is no name: a dot, a parenthesis, a delimiter of the escape itself; and
    // nothing that begins with `?`; nor `deriving`
    for w in "a.b a(b a,b a«b a»b «a» ?b ? deriving".split(' ') {
        assert!(crate::names::Name::atom(w).is_err(), "{w}");
    }
}

/// No name that a text or a host gives is read as a segment that antt made, or as more than one segment: it holds no `@`, no dot and no brace.
#[test]
fn a_users_name_is_one_segment_and_none_that_antt_makes() {
    for held in ["@", ".", "{", "}", ","] {
        for name in [held.to_string(), format!("{held}a"), format!("a{held}b")] {
            assert!(crate::names::Name::atom(&name).is_err(), "{name}");
            assert!(crate::names::Name::read(&format!("«{name}»")).is_err());
            assert!(crate::project::check_module_segment(&name).is_err());
        }
    }
}

/// A front end may hand over `unfolding` as a name by every route, though antt's own text reserves it: it
/// is an ordinary word in its users' text. (`opaque` is a name like any other in both.)
#[test]
fn a_front_end_hands_over_a_word_that_antts_text_reserves() {
    use crate::build::Var;
    let src = "opaque unfolding";
    let mut names = NameTable::unbranded(src);
    for w in src.split(' ') {
        let here = at(src, w);
        let given = names.given(&nm(w), "a front end", here);
        assert_eq!(names.text(given.unwrap_or_else(|e| panic!("{w}: {e}"))), w);
        assert!(names.generated(&nm(w), "a front end", here).is_ok(), "{w}");
        assert!(Var::named(&mut names, &nm(w), here).is_ok(), "{w}");
        assert!(
            Var::given(&mut names, &nm(w), "a front end", here).is_ok(),
            "{w}"
        );
        assert!(
            Var::generated(&mut names, &nm(w), "a front end", here).is_ok(),
            "{w}"
        );
    }
}

/// The shortcut for plain words answers as the lexer does, bare and escaped.
#[test]
fn a_plain_word_is_a_name_where_the_lexer_reads_one() {
    let one = |text: &str| {
        crate::token::lex(text).is_ok_and(|ts| {
            matches!(&ts.toks[..], [it, _] if it.kind == crate::token::TokKind::Name && it.span == Span::new(0, text.len()))
        })
    };
    let reserved = crate::token::RESERVED.iter().map(|it| it.0);
    let others = [
        "x", "x'", "b", "b'", "b'a'", "b'a'x", "a--b", "a-", "a!", "a?", "x_1", "A0x1", "a#b",
        "a:b", "a.b", "a b", "a@1",
    ];
    for word in reserved.chain(others) {
        assert_eq!(crate::names::Name::read(word).is_ok(), one(word), "{word}");
        let atom = crate::names::Name::atom(word).is_ok();
        assert_eq!(atom, one(&format!("«{word}»")), "{word}");
    }
}

/// How a name is written in antt's own text, so that it reads back as that one name.
#[test]
fn a_name_is_written_escaped_only_where_it_must_be() {
    use crate::names::written;
    // bare: ordinary names, operators and sections of the notation, what antt itself generates
    for name in [
        "x",
        "ℕ",
        "+",
        "⊔",
        "+-comm",
        "even?",
        "a--b",
        "◌+◌",
        "if◌then◌else◌",
        "[[◌]]",
        "count◌plus",
        "_",
        "x'",
        "‹hidden›",
        "*",
        "M.f",
        "Data.Nat.◌+◌",
        "f.@where.g.@again-2",
        "M.where.g",
        "M.in",
        // a `_` in a word is a character like another
        "max_len",
        "count_0",
        "a__b",
        "◌_+_◌",
        "M.max_len",
    ] {
        assert_eq!(written(name), name);
        assert_eq!(crate::names::spelled(name), name);
    }
    // (a name that antt derives is kept by its characters, and is found by them: `Scoper::derived_named`)
    assert_eq!(written("Sg.tail_pair_0"), "Sg.tail_pair_0");
    for (name, is) in [
        ("in", "«in»"),
        ("--x", "«--x»"),
        // a qualified name's segments are held to what the lexer asks of a segment, no more
        ("M.--x.f", "M.«--x».f"),
        ("0x1.0b6a.1_0.0", "«0x1».«0b6a».«1_0».0"),
        ("0", "«0»"),
        ("0.a.07.4294967296", "«0».a.«07».«4294967296»"),
    ] {
        assert_eq!(written(name), is);
        // and it reads back as one name that spells `name`
        let toks =
            crate::token::lex(is).unwrap_or_else(|e| panic!("{is}: {}", e.message.finding()));
        assert_eq!(toks.len(), 2, "{is}");
        assert_eq!(toks.text(is, crate::token::TokIx(0)), name);
        assert_eq!(crate::names::spelled(is), name);
    }
    // a hole's and a metavariable's notation is left alone (no name begins with `?`), and a
    // number behind a dot, and what has no written form
    for name in [
        "?",
        "?3",
        "?ℓ3",
        "?goal",
        "v.344",
        "a b",
        "a(b",
        "a»b",
        "count◌0",
    ] {
        assert_eq!(written(name), name);
    }
}

/// A file antt's own lexer read is a table already: each token is the occurrence it is.
#[test]
fn a_lexed_file_is_a_name_table() {
    let src = "f : ℕ → ℕ\nf _ = zero\n";
    let toks = crate::token::lex(src).expect("lexes");
    let names = NameTable::from_toks(crate::scope::Toks::new(src, &toks));
    let f = names.of_token(crate::token::TokIx(0));
    assert_eq!((names.text(f), f.is_underscore()), ("f", false));
    let blank = (0..toks.len() as u32)
        .map(|k| names.of_token(crate::token::TokIx(k)))
        .find(|n| names.text(*n) == "_")
        .expect("the _ of the clause");
    assert!(blank.is_underscore());
}

/// By its type a `NameRef` is no generated name's. The session holds a group to that all the same. Here
/// two tables have one `'t`, which only the crate's tests can bring about, and a written name of the one
/// has the number that a generated name has in the other.
#[test]
fn the_session_refuses_a_generated_name_that_stands_as_a_label() {
    use crate::build::{Group, Level, Lhs, Node, Var};
    use crate::session::entry::Entry;
    use crate::session::{CheckOptions, NoModules};
    const SRC: &str = "f = [..]";
    let (anchor, whole) = (at(SRC, "[..]"), Span::new(0, SRC.len()));
    let mut other = NameTable::unbranded(SRC);
    let foreign = other.name(&nm("f"), at(SRC, "f")).expect("f");
    let submit = |body: &dyn Fn(&mut Group<'static>) -> Node, declared_by_foreign: bool| {
        let mut entry = Entry::open(
            "M",
            &[],
            &mut NoModules,
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        )
        .expect("opens");
        let mut names = NameTable::unbranded(SRC);
        // (the first name of each table: `foreign` has this one's number)
        Var::generated(&mut names, &nm("x"), "this test", anchor).expect("x");
        let f = names.name(&nm("f"), at(SRC, "f")).expect("f");
        let mut builder = entry.builder();
        let mut g = builder.group(&[], &[]);
        let ty = g.universe(Level::num(1), whole);
        let body = body(&mut g);
        g.clause(Lhs::Alias, body, Vec::new(), whole);
        let name = if declared_by_foreign { foreign } else { f };
        let out = entry.submit(&names, &g.function(name, ty).expect("well shaped"));
        out.refused.expect("refused").message.finding()
    };
    let why = submit(&|g| g.hole(Some(foreign), None, anchor), false);
    assert!(why.contains("`x` stands as a hole's name"), "{why}");
    let why = submit(&|g| g.universe(Level::num(0), whole), true);
    assert!(
        why.contains("generated for a binder, declares a function"),
        "{why}"
    );
}

/// A space keeps a brace from a `-` or a `!` at either end of what it holds. A slot or an ellipsis right after the opening brace stands for what the
/// reader will write: there both braces get a space. Nothing else does ([`crate::names::braces`]).
#[test]
fn a_brace_is_kept_from_a_dash_or_a_bang_at_either_end() {
    for (inside, group) in [
        ("▢", "{ ▢ }"),
        ("▢, 0", "{ ▢, 0 }"),
        ("0, ▢", "{0, ▢}"),
        ("…", "{ … }"),
        ("…, c", "{ …, c }"),
        ("x = ▢", "{x = ▢}"),
        ("x = …", "{x = …}"),
        ("ℓ, ℓ'", "{ℓ, ℓ'}"),
        ("-ℓ", "{ -ℓ}"),
        ("!f : A", "{ !f : A}"),
        ("x = f-", "{x = f- }"),
        ("x = f!", "{x = f! }"),
        ("-A = -A", "{ -A = -A}"),
        ("!", "{ ! }"),
        ("a-b = c!d", "{a-b = c!d}"),
    ] {
        assert_eq!(crate::names::braces(inside), group);
    }
    // (the members of an unfolding symbol, as they are shown)
    assert_eq!(crate::names::written("M.@{-a,-b}"), "M.{ -a, -b}");
}

/// A format string that writes a brace and at once something interpolated, `{{{name}}}`, puts the brace right before whatever the
/// name begins with, and `{-` opens a comment, `{!` a probe. A reader may copy what a message shows into a file. So a brace group
/// that holds a name goes through [`crate::names::braces`], or `braced` and `braced_given` beside it. These are
/// the places in this crate's sources, the folder of tests apart, where a format string still has the three braces, counted by
/// file. These are no brace groups of the language: in `elab/shows/told/tactics/sentences.rs` the marks of a sentence's slots; in
/// `project.rs` an escape, `\u{…}`; in `report.rs` a value of the report's `stuck` key, `UnderFace{…}`.
/// ONE MORE OR FEWER fails this test: write a new one with `braces`, and set the count.
#[test]
fn a_format_string_puts_no_brace_right_before_a_name() {
    fn sources(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for entry in std::fs::read_dir(dir).expect("a source folder") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                if path.file_name().is_some_and(|n| n != "tests") {
                    sources(&path, out);
                }
            } else if path.extension().is_some_and(|e| e == "rs") {
                out.push(path);
            }
        }
    }
    let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut files = Vec::new();
    sources(&src, &mut files);
    files.sort();
    let three = "{".repeat(3);
    let found: Vec<(String, usize)> = (files.iter())
        .filter_map(|f| {
            let n = (std::fs::read_to_string(f).expect("a source file"))
                .matches(&three)
                .count();
            let name = f
                .strip_prefix(&src)
                .expect("under src")
                .display()
                .to_string();
            (n > 0).then_some((name, n))
        })
        .collect();
    let known = [
        ("elab/shows/told/tactics/sentences.rs", 2),
        ("project.rs", 1),
        ("report.rs", 1),
    ];
    assert_eq!(found, known.map(|(file, n)| (file.to_string(), n)));
    // Likewise a brace and at once an ellipsis or a slot, which the reader fills in: no format string has one.
    let to_fill: Vec<(String, usize)> = (files.iter())
        .filter_map(|f| {
            let text = std::fs::read_to_string(f).expect("a source file");
            let n = text.matches("{{…").count() + text.matches("{{▢").count();
            let name = f
                .strip_prefix(&src)
                .expect("under src")
                .display()
                .to_string();
            (n > 0).then_some((name, n))
        })
        .collect();
    assert_eq!(to_fill, Vec::new());
    // The sentences under `matter/` are no format strings, and spell the same with one brace. Two of the three that are known say where a binder's `{…}` stands in a signature; the
    // lexer's says what may follow a binder's dot, `x. {…}`.
    let to_fill: Vec<(String, usize)> = (files.iter())
        .filter_map(|f| {
            let name = f
                .strip_prefix(&src)
                .expect("under src")
                .display()
                .to_string();
            let text = std::fs::read_to_string(f).expect("a source file");
            let n = text.matches("{…").count() + text.matches("{▢").count();
            (name.starts_with("matter") && n > 0).then_some((name, n))
        })
        .collect();
    let known = [("matter/cannot_infer.rs", 2), ("matter/parse.rs", 1)];
    assert_eq!(to_fill, known.map(|(file, n)| (file.to_string(), n)));
}
