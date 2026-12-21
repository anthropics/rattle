// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lexer tests (spec §2.1, docs/elaborator/s2-lexing-layout-mixfix.md).

use crate::error::SyntaxErrorKind;
use crate::token::{Rw, TokKind, Trivium, lex};

fn kinds(src: &str) -> Vec<(TokKind, &str)> {
    let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
    toks.toks
        .iter()
        .map(|t| (t.kind, t.span.text(src)))
        .filter(|(k, _)| *k != TokKind::Eof)
        .collect()
}

fn lex_err(src: &str) -> String {
    match lex(src) {
        Ok(t) => panic!("expected a lexical error, got {:?}", t.toks),
        Err(e) => {
            assert_eq!(e.kind, SyntaxErrorKind::Parse);
            e.render(src)
        }
    }
}

#[test]
fn names_are_maximal_runs() {
    use TokKind::*;
    assert_eq!(
        kinds("[] [[◌]] +-comm x=y ∣◌∣ a--b even? x' α₁"),
        vec![
            (Name, "[]"),
            (Name, "[[◌]]"),
            (Name, "+-comm"),
            (Name, "x=y"),
            (Name, "∣◌∣"),
            (Name, "a--b"),
            (Name, "even?"),
            (Name, "x'"),
            (Name, "α₁")
        ]
    );
    // free-standing, the same characters are reserved words
    assert_eq!(
        kinds("[ | ] = : → λ _ ×"),
        vec![
            (Rw(self::Rw::LBrack), "["),
            (Rw(self::Rw::Bar), "|"),
            (Rw(self::Rw::RBrack), "]"),
            (Rw(self::Rw::Eq), "="),
            (Rw(self::Rw::Colon), ":"),
            (Rw(self::Rw::Arrow), "→"),
            (Rw(self::Rw::Lambda), "λ"),
            (Rw(self::Rw::Underscore), "_"),
            (Rw(self::Rw::Times), "×"),
        ]
    );
    // `λx` is one name, not λ then x (Agda's rule; the space is required)
    assert_eq!(kinds("λx"), vec![(Name, "λx")]);
    // delimiters split runs without spaces
    assert_eq!(
        kinds("f(x,y){z;w}"),
        vec![
            (Name, "f"),
            (LParen, "("),
            (Name, "x"),
            (Comma, ","),
            (Name, "y"),
            (RParen, ")"),
            (LBrace, "{"),
            (Name, "z"),
            (Semi, ";"),
            (Name, "w"),
            (RBrace, "}")
        ]
    );
    assert_eq!(
        kinds("f⦃-x⦄-- y"),
        vec![
            (Name, "f"),
            (LInstance, "⦃"),
            (Name, "-x"),
            (RInstance, "⦄")
        ]
    );
}

/// The lexer has no rule on the parts of a name: `_` is a name character like another to it. (That
/// each part between `_` places be a name is a rule of antt's operator notation, which the scope
/// checker holds the names antt's own text declares and binds to: tests/scope.rs.)
#[test]
fn a_names_parts_are_not_the_lexers_business() {
    use TokKind::*;
    assert_eq!(
        kinds(
            "◌rw◌ count◌0 and◌elim◌left [◌] λ◌ ◌?a◌ ◌--◌ ◌inj◌ a__b M.◌rw◌ Sg.tail_pair_0 r .◌in◌"
        ),
        vec![
            (Name, "◌rw◌"),
            (Name, "count◌0"),
            (Name, "and◌elim◌left"),
            (Name, "[◌]"),
            (Name, "λ◌"),
            (Name, "◌?a◌"),
            (Name, "◌--◌"),
            (Name, "◌inj◌"),
            (Name, "a__b"),
            (QName, "M.◌rw◌"),
            (QName, "Sg.tail_pair_0"),
            (Name, "r"),
            (ProjName, ".◌in◌"),
        ]
    );
    // what `not_a_name` refuses are exactly the runs that alone do not lex as a name
    for part in [
        "do", "in", "λ", "∧", "[", "|", "=", ":", "0", "42", "0x1f", "?", "?x", "--", "--x", "x",
        "+", "[]", "even?", "a--b", "Type₁", "do'", "rw",
    ] {
        let alone = lex(part).unwrap();
        let is_name = alone.toks.first().is_some_and(|t| t.kind == Name);
        assert_eq!(crate::token::not_a_name(part).is_none(), is_name, "{part}");
    }
    // and a name with such a part is no operator's; nor is one atom, whatever it holds
    for name in [
        "◌do◌",
        "count◌0",
        "and◌elim◌left",
        "[◌]",
        "λ◌",
        "◌?a◌",
        "◌--◌",
        "a◌◌b",
        "max_len",
        "_+_",
    ] {
        assert!(!crate::fixity::is_operator_name(name), "{name}");
    }
    assert!(crate::fixity::is_operator_name("◌_+_◌"));
    for name in [
        "◌inj◌",
        "do'◌",
        "◌rw◌",
        "∷◌",
        "even?◌",
        "[[◌]]",
        "count◌plus",
    ] {
        assert!(crate::fixity::is_operator_name(name), "{name}");
    }
}

/// An escaped name, `«in»` (§2.1): one name, whatever it spells. The token's span is the whole of
/// what is written; its text is the name.
#[test]
fn an_escaped_name_is_one_name_whatever_it_spells() {
    use TokKind::*;
    // (kind, as written, what it spells)
    let read = |src: &str| -> Vec<(TokKind, String, String)> {
        let toks = lex(src).unwrap_or_else(|e| panic!("{}", e.render(src)));
        (0..toks.len() - 1)
            .map(|k| crate::token::TokIx(k as u32))
            .map(|t| {
                assert_eq!(
                    toks.is_escaped(t),
                    toks.written(src, t).contains('«'),
                    "{src}"
                );
                let (written, text) = (toks.written(src, t), toks.text(src, t));
                (toks.kind(t), written.to_string(), text.to_string())
            })
            .collect()
    };
    let one = |k: TokKind, w: &str, t: &str| vec![(k, w.to_string(), t.to_string())];
    // a reserved word, the start of a comment, a part that is no name, two holes
    // together, an operator's name, punctuation that is a name character
    for name in ["in", "λ", "→", ":", "=", "|", "--", "--x", "x"] {
        assert_eq!(
            read(&format!("«{name}»")),
            one(Name, &format!("«{name}»"), name)
        );
    }
    for name in [
        "count_0", "a__b", "_+_", "0x1f", "0b", "0b6a", "1_000", "1_",
    ] {
        let escaped = format!("«{name}»");
        assert_eq!(read(&escaped), one(Name, &escaped, name));
    }
    // an escape may touch a hole: it is one atom of an operator's name
    assert_eq!(read("◌_+_◌"), one(Name, "◌_+_◌", "◌_+_◌"));
    assert_eq!(read("◌«+»◌"), one(Name, "◌«+»◌", "◌+◌"));
    assert_eq!(read("◌«in»◌"), one(Name, "◌«in»◌", "◌in◌"));
    assert_eq!(read("a_◌_b"), one(Name, "a_◌_b", "a_◌_b"));
    assert_eq!(
        read("if◌«then»◌else◌"),
        one(Name, "if◌«then»◌else◌", "if◌then◌else◌")
    );
    assert_eq!(read("M.◌_+_◌"), one(QName, "M.◌_+_◌", "M.◌_+_◌"));
    assert_eq!(read("M.a_b.f"), one(QName, "M.a_b.f", "M.a_b.f"));
    // a segment of a qualified name, first, middle or last; a projection's field
    assert_eq!(read("M.«in».f"), one(QName, "M.«in».f", "M.in.f"));
    assert_eq!(read("«in».f"), one(QName, "«in».f", "in.f"));
    assert_eq!(read("M.«--»"), one(QName, "M.«--»", "M.--"));
    assert_eq!(
        read("r .«in»"),
        vec![
            (Name, "r".to_string(), "r".to_string()),
            (ProjName, ".«in»".to_string(), ".in".to_string())
        ]
    );
    // among other tokens, each keeps its own text; brackets and a binder's dot may touch it
    assert_eq!(
        read("λ «in». («in» x)")
            .into_iter()
            .map(|t| t.2)
            .collect::<Vec<_>>(),
        ["λ", "in", ".", "(", "in", "x", ")"]
    );
    // the layout pass carries the table along
    let src = "abbrev f : ℕ\nf = «in»\n";
    let laid = crate::layout::layout(src, lex(src).unwrap()).unwrap();
    let names: Vec<&str> = (0..laid.len())
        .map(|k| crate::token::TokIx(k as u32))
        .filter(|&t| laid.kind(t) == Name)
        .map(|t| laid.text(src, t))
        .collect();
    assert_eq!(names, ["f", "ℕ", "f", "in"]);
    // in a hole, whose `!}` may touch it as it may touch a run
    assert_eq!(
        read("{! «in»!}")
            .into_iter()
            .map(|t| t.2)
            .collect::<Vec<_>>(),
        ["{!", "in", "!}"]
    );
    // in a comment the two characters are text like any other
    assert_eq!(kinds("x -- «forall» » «\n{- » -} y").len(), 2);
}

/// A syntax error's note on the nearest name with a part that is no name passes over a name written
/// escaped, which is not held to that rule, and over the name of a syntax behind a word.
#[test]
fn the_note_on_a_bad_part_passes_over_an_escaped_name() {
    let note = |src: &str| {
        let toks = lex(src).unwrap();
        crate::token::bad_part_near(src, &toks.toks, toks.len())
            .map(|(at, name)| crate::token::bad_part_note_of(at, name))
            .map(|note| crate::message::antt_syntax::parts(note.as_slice()))
    };
    assert!(note("a◌in◌b x").is_some_and(|n| n.contains("the part `in`")));
    assert_eq!(note("a_in_b x"), None);
    assert_eq!(note("«λ_» x"), None);
    assert_eq!(note("from M use syntax sum [◌], syntax q{◌}\n\nx"), None);
}

/// What is no escape: each is an error at the place that is wrong.
#[test]
fn what_an_escape_may_not_be() {
    for (src, says) in [
        ("«»", "with no name in it"),
        ("«_»", "`_` is no name"),
        ("«?b»", "no name begins with `?`"),
        ("«?»", "no name begins with `?`"),
        ("«a b»", "a space cannot stand in an escaped name"),
        ("«a", "is not closed by a `»` on its line"),
        ("«a\n»", "is not closed by a `»` on its line"),
        ("«a.b»", "`.` cannot stand in an escaped name"),
        ("«a(b)»", "`(` cannot stand in an escaped name"),
        ("«a,»", "`,` cannot stand in an escaped name"),
        ("««a»»", "`«` cannot stand in an escaped name"),
        ("«deriving»", "`deriving` is no name, escaped or not"),
        ("M.«deriving».g", "`deriving` is no name, escaped or not"),
        ("«@3»", "`@` cannot stand in an escaped name"),
        ("a»", "with no `«` before it"),
        ("»", "with no `«` before it"),
        ("«a»b", "or a space after it"),
        ("«a»«b»", "or a space after it"),
        ("a«b»", "or a space before it"),
        ("M.a«b»", "or a space before it"),
        ("M.«a»b", "or a space after it"),
        ("◌«a»b", "or a space after it"),
        ("a◌b«c»", "or a space before it"),
    ] {
        let e = lex_err(src);
        assert!(e.contains(says), "{src}: {e}");
    }
    // a character no text may hold is refused as itself
    assert!(lex_err("«a\u{200b}»").contains("U+200B"));
}

#[test]
fn numerals_holes_placeholder() {
    use TokKind::*;
    assert_eq!(
        kinds("0 42 ? ?goal _ {! x !} {!x!} {!!}"),
        vec![
            (Numeral(0), "0"),
            (Numeral(42), "42"),
            (Hole, "?"),
            (NamedHole, "?goal"),
            (Rw(self::Rw::Underscore), "_"),
            (HoleOpen, "{!"),
            (Name, "x"),
            (HoleClose, "!}"),
            (HoleOpen, "{!"),
            (Name, "x"),
            (HoleClose, "!}"),
            (HoleOpen, "{!"),
            (HoleClose, "!}"),
        ]
    );
    // a numeral too large for u32 is still one token, of a kind accepted only as a term
    assert_eq!(kinds("99999999999"), vec![(BigNumeral, "99999999999")]);
    assert!(lex_err("p .99999999999").contains("too large"));
    // `!` is an ordinary name character away from `}`
    assert_eq!(kinds("x! !"), vec![(Name, "x!"), (Name, "!")]);
}

#[test]
fn a_numeral_has_four_bases_and_separators() {
    use TokKind::*;
    assert_eq!(
        kinds("0x1f 0x1F 0o37 0b1_1111 1_000 0x0 007 p .0x1"),
        vec![
            (Numeral(31), "0x1f"),
            (Numeral(31), "0x1F"),
            (Numeral(31), "0o37"),
            (Numeral(31), "0b1_1111"),
            (Numeral(1000), "1_000"),
            (Numeral(0), "0x0"),
            (Numeral(7), "007"),
            (Name, "p"),
            (ProjNum(1), ".0x1"),
        ]
    );
    assert_eq!(
        kinds("0xffff_ffff 0x1_0000_0000"),
        vec![
            (Numeral(u32::MAX), "0xffff_ffff"),
            (BigNumeral, "0x1_0000_0000")
        ]
    );
    assert!(lex_err("p .0x1_0000_0000").contains("too large"));
    // a run with any other character is a name
    assert_eq!(
        kinds("0≤n 3kg 0A 0x≡0 1_+_"),
        vec![
            (Name, "0≤n"),
            (Name, "3kg"),
            (Name, "0A"),
            (Name, "0x≡0"),
            (Name, "1_+_"),
        ]
    );
    for (text, says) in [
        (
            "0X1F",
            "a numeral's prefix is written in lower case: write `0x1F`",
        ),
        (
            "0x",
            "`0x` is read as a numeral in hexadecimal, since it begins `0x`, and it has no digits: add some, as in `0x0`, or, for a name, write `«0x»`",
        ),
        (
            "0b_",
            "`0b_` is read as a numeral in binary, since it begins `0b`, and it has no digits",
        ),
        (
            "0b2",
            "`0b2` is read as a numeral in binary, since it begins `0b`, and `2` is not a digit there: mend it, or, for a name, write `«0b2»`",
        ),
        (
            "0o18",
            "in octal, since it begins `0o`, and `8` is not a digit there",
        ),
        (
            "0xfg",
            "in hexadecimal, since it begins `0x`, and `g` is not a digit there",
        ),
        (
            "1__0",
            "in a numeral each `_` must stand alone between two digits: write `1_0`",
        ),
        ("1_", "write `1`"),
        ("0x_1", "write `0x1`"),
        ("0x1_", "write `0x1`"),
        ("p .0b2", "`2` is not a digit there"),
        ("M.0b", "`0b` is read as a numeral in binary"),
        ("1.0x1", "a numeral after a numeral and a dot"),
        ("p.99999999999", "is too large for a projection"),
        // a prefix in upper case and a second fault: the message names the second, and any spelling that it offers is well formed
        ("0X_1", "write `0x1`"),
        ("0Bit", "`i` is not a digit there"),
        ("0X", "add some, as in `0x0`"),
    ] {
        let said = lex_err(text);
        assert!(said.contains(says), "{text}: {said}");
    }
    assert_eq!(
        crate::token::part_not_a_name("x◌0x1f"),
        Some((4, "0x1f", "a numeral".to_string()))
    );
    assert_eq!(
        crate::token::part_not_a_name("x◌0b"),
        Some((4, "0b", "a malformed numeral".to_string()))
    );
}

/// `b' '` is the byte 32, so a print that has the name `'` behind the name `b'` writes it escaped. Behind a dot a byte is a place.
#[test]
fn no_print_makes_a_byte_of_two_names() {
    let head = "data N : Type 0 where\n  z : N\n\ndata P (n : N) : Type 0 where\n\n";
    for (text, shown) in [
        (
            "g : (b' : N → N) («'» : N) → P (b' «'»)\ng b' «'» = ?\n",
            "P (b' «'»)",
        ),
        (
            "g : (b' : N → N) («'» : record { x : N }) → P (b' «'».x)\ng b' «'» = ?\n",
            "P (b' «'».x)",
        ),
        (
            "g : (b' : record { «'» : N }) → P b'.«'»\ng b' = ?\n",
            "P b'.«'»",
        ),
        (
            "infixl 9 ◌'\n◌' : N → N\nx ' = x\n\ng : (b' : N) → P (b' «'»)\ng b' = ?\n",
            "P (◌' b')",
        ),
    ] {
        let src = format!("{head}{text}");
        let said: Vec<String> = super::with_large_stack(move |stack| {
            let checked = crate::session::check_file(&src, stack);
            let goals = checked.decls.iter().flat_map(|d| &d.goals);
            goals.map(crate::report::goal_type_text).collect()
        });
        assert!(said.len() == 1 && said[0].starts_with(shown), "{said:?}");
    }
    assert_eq!(
        lex("(p).b'0'").map(|t| t.toks[3].kind).ok(),
        Some(TokKind::ProjNum(48))
    );
}

/// antt's printers tell variables of one name apart by a mark at the end: `x x' x'' x3`.
#[test]
fn a_name_with_a_printers_mark_is_still_a_name() {
    let is_name =
        |run: &str| lex(run).is_ok_and(|t| t.toks.len() == 2 && t.toks[0].kind == TokKind::Name);
    assert!(is_name("0a") && !is_name("0x") && !is_name("0b1") && !is_name("1_"));
    // every run of up to four of these characters
    let alphabet = ["0", "1", "a", "b", "x", "o", "X", "_", "'"];
    let mut longest: Vec<String> = vec![String::new()];
    for _ in 0..4 {
        longest = (longest.iter())
            .flat_map(|run| alphabet.map(|c| format!("{run}{c}")))
            .collect();
        for run in longest.iter().filter(|run| is_name(run)) {
            for mark in [1, 2, 3, 10] {
                let marked = antt_text::print::Names::suffixed(run, mark);
                // (`b'0` with a prime is spelled as a byte is, so it is written `«b'0'»` to stay a name)
                let written = crate::names::written(&marked);
                assert!(is_name(&written), "{run}: {marked}");
                // (and it reads back as itself, not as the spelling of another name)
                let itself = |name: &str| crate::names::spelled(name) == name;
                assert!(!itself(run) || itself(&marked), "{run}: {marked}");
            }
        }
    }
    // four nested binders all named `0a`, as the error on `g` prints them; `h` is written in that printed form and must check
    let src = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

g : Id (ℕ → ℕ → ℕ → ℕ → ℕ) (λ 0a. λ 0a. λ 0a. λ 0a. 0a) (λ a b c d. a)
g = refl

h : ℕ → ℕ → ℕ → ℕ → ℕ
h = λ 0a 0a' 0a'' 0a3. 0a3
";
    let said: Vec<String> = super::with_large_stack(move |stack| {
        let checked = crate::session::check_file(src, stack);
        let errors = checked.decls.iter().flat_map(|d| &d.errors);
        errors.map(|e| e.message.finding()).collect()
    });
    assert!(
        said.len() == 1 && said[0].contains("lands at index `λ 0a 0a' 0a'' 0a3. 0a3`"),
        "{said:?}"
    );
}

#[test]
fn a_numerals_decimal_digits() {
    let decimal = |written: &str| {
        let read = crate::token::Numeral::read(written).unwrap().unwrap();
        read.decimal().into_owned()
    };
    for (written, digits) in [
        ("1_000", "1000"),
        ("0x0", "0"),
        ("b'a'", "97"),
        ("b'\\0'", "0"),
        ("0b0000_0000_0", "0"),
        ("0x9e37_79b1_85eb_ca87", "11400714785074694791"),
        // powers of ten, where a group of nine decimal digits is all zeros
        ("0x3b9aca00", "1000000000"),
        ("0xde0b6b3a7640000", "1000000000000000000"),
        (
            "0o635456171177204003635000000000",
            "1000000000000000000000000000",
        ),
        (
            "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
            "115792089237316195423570985008687907853269984665640564039457584007913129639935",
        ),
    ] {
        assert_eq!(decimal(written), digits, "{written}");
    }
    // against Rust's own reading, at every length that fits 128 bits
    for (prefix, base, longest) in [("0x", 16, 32), ("0o", 8, 42), ("0b", 2, 128)] {
        let mut seed = 1u64;
        for length in 1..=longest {
            let digits: String = (0..length)
                .map(|_| {
                    seed = seed
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    char::from_digit((seed >> 33) as u32 % base, base).unwrap()
