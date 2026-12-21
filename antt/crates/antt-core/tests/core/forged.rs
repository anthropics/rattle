















                    Tm::LamP(face, its[1]),
                    Tm::Pi(x, add(Tm::PrfType(face)), two),
                "2 checks met a limit",
                "`N.f.@unfolding`",
                "`N.h.@unfolding`",
                .map(add);
                ]
                its = [
             sealed \"N.{f}\" : Sub ({ty}) [Υ \"N.@{{{f}}}\" ↦ \"N.{f}.@unfolding\"]\n\n"
            "--kernel",
            "--step-limit",
            "-j",
            "5000",
            "axiom" => g.add_assumed_definition("N.t", &[], stated),
            "both" => (ladder(19), ts.add(Tm::Let(x, one, ladder(17), two))),
            "new",
            "symbol \"N.@{{{f}}}\" ≤ ⊤\n\n\"N.{f}.@unfolding\" : {ty}\n\"N.{f}.@unfolding\" = {body}\n\n\
            "text" => "u : \"M.f.@unfolding\"\nu = Type 0\n",
            &[
            &args,
            &dir.at("c"),
            3,
            [p, held, f.expect("sealed")]
            ],
            _ => "u : Type 1\nu = Type 0\n",
            _ => (ladder(20), two),
            _ => g.add_definition("N.t", &[], stated, same),
            if opens.is_some() {
            jobs,
            let (held, add) = (held.expect("a type"), |t| g.terms().add(t));
            let add = |t| g.terms().add(t);
            let all = Vec::from_iter(all.iter().map(|it| ItemRef::Def(*it)));
            let body = encode(&g, &all, &|_| None).expect("it is written");
            let end = opens.map_or(one, |it| add(Tm::Let(x, it, zero, one)));
            let f = g.add_sealed_definition(cost, &format!("{m}.f"), &[], seal);
            let held = g.add_definition(&format!("{m}.f.@unfolding"), &[], its[0], its[1]);
            let mut its = [ty, add(Tm::Let(x, one, large, end))];
            let p = (g.add_symbol(cost, &format!("{m}.@{{f}}"), top)).expect("a symbol");
            let seal = add(Tm::SubTy(two, face, term));
            let term = opens.map_or(def(g, held), |_| add(Tm::App(def(g, held), add(Tm::Prf))));
            sealed(m, all.len(), &body, "")
            }
        "",
        "\"M.t\" {aa bb} : Type (aa + 1)\n\"M.t\" = Type aa\n",
        "axiom \"Prim.Axiom.more\" : (A : Type 0) → A\n",
        "axiom Prim : (A : Type 0) → A\n",
        "data \"Prim.Native.Char.Char\" : Type 0 where\n",
        "data D : Type 0 where\n  \"Prim.c\" : D\n",
        "data D : Type 0 where\n  c : (D → D) → D\n",
        "data D | \"Prim.E\" : Type 0 where\n",
        "data E : Type 0 where\n\nf : E\n",
        "data E : Type 0 where\n\nf : E\nf = f\n",
        "format",
        "is not a checked file of format",
        "M",
        "record \"Prim.R\" : Type 0 where\n",
        "u : Type 0\nu = Type 0\n",
        &["1 module checked", "checked: 1 item\n"],
        &["not read: 1 other file, the folder ", "records"],
        &["two level parameters of one name"],
        &[&dir.at("f")],
        &[&dir.at("good")],
        &[&dir.at("twice")],
        ("", 0),
        ("--@ holes [1]\n", "has holes"),
        ("--@ import O - -\n", "the module O has no whole file"),
        ("--@ module O\n", "is damaged"),
        ("--@ nonsense 1\n", "is damaged"),
        ("--@ part 0\n", "the module N has no whole file"),
        ("--@ refused []\n", "were not admitted"),
        ("--@ saw O - -\n", "the module O has no whole file"),
        ("--@ skipped []\n", "were not admitted"),
        ("//", long),
        ("/0", b"x"),
        ("/passes.oantt/", b"x"),
        ("axiom", 3),
        ("both", 0),
        ("C.oantt/", &whole),
        ("M.oantt/", &whole),
        ("opens", 3),
        ("P.oantt/", &part),
        ("sum/all.oantt/", b"x"),
        ("text", 3),
        (u : V r A (B r) e) → Sub (V s A (B s) e) [r = s ↦ u]\n\"M.t\" = \"L.stands_in\" {0}\n";
        )
        );
        + &sealed("g", "{} → {}", "λ x. \"N.f\" x")
        + &sealed("h", "{} → {} → {}", &format!("λ x z. {}", long("z")));
        // (each part names the binder above it, so no `let` stands for both of its places)
        // (under the bound each, and over it together)
        0,
        0,
        1,
        [&other[..at], to.as_bytes(), &other[at + from.len()..]].concat()
        [("M", first), ("N", second)].map(|(m, all)| {
        ];
        b"--@ antt-checked 1\n",
        beside("bit", &bytes, "");
        beside("line", &forged("N", &TRUE.replace('M', "N"), lines), words);
        bytes[at] ^= 1;
        dir.put("m/M.oantt", m);
        dir.put("m/P.oantt", forged("Prim.Native.Nat", plus, lines));
        dir.put("n/N.oantt", n);
        dir.put(&format!("{folder}/M.oantt"), &good);
        dir.put(&format!("{folder}/{place}"), &bad);
        dir.put(&format!("{tag}/M.oantt"), &good);
        dir.put(&format!("{tag}/N.oantt"), bytes);
        encode(&g, &[ItemRef::Def(it)], &|_| None).expect("it is written")
        ends(&[&all], 1, &["is not a checked file"]);
        ends(&[&args[..], &[&text]].concat(), 1, &["under Prim"]);
        ends(&[&dir.at(&folder)], 1, &["\"N.f\": "]);
        ends(&[&dir.at(tag)], 1, &["N.oantt", words]);
        ends(&[&dir.put("both.a", both)], 1, &["N.oantt", words]);
        ends(&[&dir.put("first.a", first)], 1, &["\"N.f\": "]);
        ends(&[&dir.put("last.a", last)], 1, &["\"N.f\": "]);
        ends(&[&dir.put("t.core.antt", text)], 1, &[]);
        ends(&args, 1, &["a module under Prim"]);
        ends(&args, 1, &["does not name them"]);
        ends(&args, status, &["its body is not printed", "it rests on"]);
        format!(
        let (large, ty) = match how {
        let (mut g, cost) = (session(Written::Alone, stack), &mut Default::default());
        let (pi, near) = (|a, b| ts.add(Tm::Pi(x, a, b)), ts.add(Tm::Var(Ix(0))));
        let (pi, near) = (|a, b| ts.add(Tm::Pi(x, a, b)), ts.add(Tm::Var(Ix(0))));
        let (ts, [m, n]) = (g.terms(), [first, second].map(|it| def(&g, it[2])));
        let (x, [zero, one, two]) = (ts.name("x"), [0, 1, 2].map(universe));
        let (x, leaf) = (ts.name("x"), ts.add(Tm::Type(ts.level(Level::constant(0)))));
        let [m, n] = two_large_bodies(how);
        let all = dir.put("all.a", archive(&members));
        let args = [
        let args = ["--allow-axioms", "N.t", "--show", "N.t"];
        let args = ["--allow-axioms", "Prim.Axiom.more,Prim"];
        let args = ["--allow-axioms", allowed, &dir.put("t.core.antt", text)];
        let args = ["--allow-native-ext", "nat", &dir.at("m")];
        let args = Vec::from_iter(args.into_iter().chain(inputs.iter().map(|it| &**it)));
        let at = place(from, &other).expect("it is there");
        let both = archive(&[("M.oantt/", &good), ("N.oantt/", bytes)]);
        let def = |g: &Globals, d| g.terms().add(Tm::Def(d, g.terms().level_args(&[])));
        let dir = Scratch::new("left-out");
        let face = g.terms().add(Tm::CofSym(q));
        let first = [&[q], &first[..]].concat();
        let first = archive(&[(name, &bad), ("M.oantt/", &good)]);
        let first = seal(&mut g, "M", None);
        let folder = place.replace('/', "-");
        let inputs = [dir.at("m"), dir.at("n"), dir.put("u.core.antt", text)];
        let it = g.add_assumed_definition("M.x", &[], large).expect("a type");
        let ladder = |n| pi(zero, (0..n).fold(near, step));
        let large = (0..20).fold(near, |t, _| pi(near, pi(leaf, pi(t, pi(leaf, t)))));
        let large = pi(leaf, large);
        let last = archive(&[("M.oantt/", &good), (name, &bad)]);
        let members = [("M.oantt/", &whole[..]), (stray, b"x")];
        let mut bytes = other.clone();
        let mut g = session(Written::Alone, stack);
        let mut seal = |g: &mut Globals, m: &str, opens: Option<TmId>| {
        let opens = (how == "opens").then(|| def(&g, first[2]));
        let q = g.add_symbol(cost, "M.q", top).expect("a symbol");
        let same = ts.add(Tm::Lam(x, ts.add(Tm::Lam(x, near))));
        let second = [&second[..], &[t.expect("of a type")]].concat();
        let second = seal(&mut g, "N", opens);
        let stated = ts.add(Tm::Pi(x, n, ts.add(Tm::Pi(x, m, m))));
        let step = |t, _| pi(near, pi(zero, pi(t, pi(zero, t))));
        let t = match how {
        let text = dir.put("t.core.antt", text);
        let text = format!("axiom \"{name}\" : (A : Type 0) → A\n");
        let text = match how {
        let top = ts.add(Tm::CofTop);
        let ts = g.terms();
        let ts = g.terms();
        let universe = |n| ts.add(Tm::Type(ts.level(Level::constant(n))));
        sealed \"N.f\" : Sub \"N.E\" [Υ \"N.@{f}\" ↦ \"N.f.@unfolding\"]\n";
        super::ends(
        super::ends(&[&["--kernel", kernel], args].concat(), status, words);
        })
        };
        };
        };
        };
    );
    );
    );
    );
    );
    // (a line end, an escape and a change of direction, in an item's name and in a file's)
    // (names that an archive gives to what is not read)
    ] {
    ] {
    ] {
    ] {
    ];
    antt_terms::with_large_stack(move |stack| {
    assert!(!said.contains(['\u{1b}', '\u{202e}']), "{said:?}");
    assert!(said.contains("a\\u{a}\\u{1b}\\u{202e}"), "{said}");
    assert_eq!(status, 1);
    beside(
    beside("count", &count, "announces 100000000000000 items");
    beside("count", &count, "announces 2 items");
    beside("cut", &other[..other.len() - 1], "is damaged");
    beside("empty", b"", "has no checked file");
    beside("mark", b"--@ antt-source-only 1\n", "has no checked file");
    beside("name", &changed("N.t", "N.u"), "is damaged");
    beside("owner", &forged("N", &TRUE.replace('M', "O"), ""), "");
    beside("twice", &twin, "a second file of the module M");
    dir.put("\u{1b}\n/\u{202e}.oantt", forged("N", FALSE, ""));
    dir.put("c/N.oantt", forged("N", &text, ""));
    dir.put("c/N.oantt", forged("N", text, ""));
    dir.put("f/judged", "x");
    dir.put("f/M.oantt", forged("M", TRUE, "--@ reads incomplete\n"));
    dir.put("f/records/N.oantt", forged("N", FALSE, ""));
    dir.put("good/M.oantt", &good);
    dir.put("M.oantt", resealed(&file));
    dir.put("M.oantt", sealed("M", 1, &body, ""));
    dir.put("stated/N.oantt", &stated[0]);
    dir.put("twice/M.oantt", resealed(&twice));
    ends(
    ends(
    ends(
    ends(&[&cut], 1, &["is cut short"]);
    ends(&[&dir.at("")], 1, &["as they are written"]);
    ends(&[&dir.at("c")], 0, &["passed"]);
    ends(&[&dir.at("c")], 1, &["N.f.@unfolding"]);
    ends(&[&dir.put("all.a", archive(&members))], 0, &[told]);
    ends(&[&dir.put("f.core.antt", FALSE)], 1, &["\"N.f\": "]);
    ends(&[&named_inside], 1, &["is not a GNU archive"]);
    ends(&[&packed], 1, &["is not a GNU archive"]);
    ends(&[&thin], 1, &["is not a GNU archive"]);
    ends(&args, 1, &["Prim is built in"]);
    ends(&args, 1, &["was left out"]);
    ends(&args, 3, &["was not printed", "content hash"]);
    file[at..at + 11].copy_from_slice(b"coe:V/along");
    for (how, status) in [
    for (lines, words) in [
    for (name, allowed) in [("", ""), ("", ","), ("a,b", "a,b"), (" a", "a")] {
    for at in [0, 20, other.len() / 2, other.len() - 1] {
    for jobs in ["1", "4"] {
    for kernel in ["proved", "new", "both"] {
    for lines in ["", "--@ part 0\n"] {
    for name in ["N.oantt/", "// N.oantt", "//", "rests/N", "sum/all.oantt/"] {
    for place in ["N.oantt", "long/N.oantt", "x.oantt"] {
    for stray in ["//", "other/"] {
    for text in [
    for text in [
    let (good, bad) = (forged("M", TRUE, ""), forged("N", FALSE, ""));
    let (status, said) = core(&[&dir.put("\u{1b}\u{202e}.core.antt", odd)]);
    let (whole, part) = (forged("M", TRUE, twice), forged("M", "", "--@ part 0\n"));
    let again = "axiom \"Prim.Axiom.lem\" : (A : Type 0) → A\n";
    let again = dir.put("t.core.antt", again);
    let args = ["--allow-axioms", "M.x", &dir.at("")];
    let args = ["--allow-axioms", "N.f", &dir.at("stated")];
    let args = ["--allow-axioms", "Prim.Axiom.lem", &again];
    let at = place("bb", &twice).expect("there");
    let at = place("L.stands_in", &file).expect("it is there");
    let below = "axiom \"L.stands_in\" {α} : Type α\n";
    let beside = |tag: &str, bytes: &[u8], words: &str| {
    let body = antt_terms::with_large_stack(|stack| {
    let changed = |from: &str, to: &str| {
    let count = resealed(&changed("items 1", "items 100000000000000"));
    let count = resealed(&changed("items 1", "items 2"));
    let cut = dir.put("cut.a", &whole[..whole.len() - 9]);
    let dir = Scratch::new("beside");
    let dir = Scratch::new("damaged");
    let dir = Scratch::new("false");
    let dir = Scratch::new("large");
    let dir = Scratch::new("left");
    let dir = Scratch::new("names");
    let dir = Scratch::new("prim");
    let dir = Scratch::new("sealed");
    let dir = Scratch::new("trust");
    let good = forged("M", TRUE, "");
    let long = "rests/a-name-of-more-than-sixteen-bytes/\n".as_bytes();
    let long = |x: &str| format!("let y : {{}} = {x} in ").repeat(50_000) + x;
    let members = [
    let mut file = written(&[["L", below, ""], ["M", names, ""]], Written::Alone).remove(1);
    let named_inside = dir.put("bsd.a", archive(&[("#1/20", &good)]));
    let names = "\"M.t\" : (A : Type 0) → (B : (i : 𝕀) → Type 0) → (e : Equiv {0} A (B 0)) → (r s : 𝕀) → \
    let odd = "axiom \"a\\u{a}\\u{1b}\\u{202e}\" : Type 0\n";
    let other = forged("N", &TRUE.replace('M', "N"), "");
    let packed = dir.put("z.a", [&whole[..66], b"Z", &whole[67..]].concat());
    let plus = "\"Prim.Native.Nat.◌+◌\" : Type 1\n\"Prim.Native.Nat.◌+◌\" = Type 0\n";
    let said = said + &core(&[&dir.at("\u{1b}\n")]).1;
    let sealed = |f: &str, ty: &str, body: &str| {
    let stated = written(&[["N", FALSE, ""]], Written::WithNoBodies);
    let text = "data \"N.E\" : Type 0 where\n\nsymbol \"N.@{f}\" ≤ ⊤\n\n\"N.f.@unfolding\" : \"N.E\"\n\"N.f.@unfolding\" = record {}\n\n\
    let text = sealed("f", "{} → {}", &format!("λ x. {}", long("x")))
    let thin = dir.put("thin.a", [b"!<thin>\n", &whole[8..]].concat());
    let told = "1 module checked; not checked: 1 file with statements alone, 1 second file with the same items; not read: 3 other members";
    let twice = "--@ limits a\n--@ limits b\n--@ written a\n--@ written b\n--@ passes a\n--@ passes b\n--@ stands a\n--@ stands b\n";
    let twice = [&twice[..at], b"aa", &twice[at + 2..]].concat();
    let twice = forged(
    let twin = forged("M", &TRUE.replace(".t", ".u"), "");
    let whole = archive(&[("M.oantt/", &good)]);
    use antt_terms::level::Level;
    use antt_terms::level::Level;
    use antt_terms::syntax::{Ix, Tm, TmId};
    use antt_terms::syntax::{Ix, Tm};
    written(&[[module, text, lines]], Written::Alone).remove(0)
    }
    }
    }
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
    };
    };
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Files that no check wrote.
/// A session hands its own definitions for the Kan rules over on trust. No text can name one, so a file is changed to.
/// On several threads such a body is checked last.
/// Two inputs, each with a seal over a large body, and `N.t`, whose statement names both seals. Their symbol's name does not show what it opens.
/// Under each choice of kernel.
const FALSE: &str = "data \"N.E\" : Type 0 where\n\n\"N.f\" : \"N.E\"\n\"N.f\" = record {}\n";
const TRUE: &str = "\"M.t\" : Type 1\n\"M.t\" = Type 0\n";
fn a_body_that_meets_a_limit_is_named_and_the_rest_is_checked() {
fn a_damaged_file_is_not_passed_over() {
fn a_false_body_under_a_seal_is_refused() {
fn a_false_item_is_refused_in_every_form() {
fn a_large_body_is_left_out_only_if_no_other_check_used_it() {
fn an_axiom_that_is_too_large_to_print_is_a_limit() {
fn ends(args: &[&str], status: i32, words: &[&str]) {
fn forged(module: &str, text: &str, lines: &str) -> Vec<u8> {
fn no_axiom_hides_behind_its_name() {
fn no_input_declares_a_name_under_prim() {
fn what_lies_beside_whole_files_is_counted_and_passed_over() {
fn what_only_a_session_takes_is_refused() {
pub fn two_large_bodies(how: &'static str) -> [Vec<u8>; 2] {
use antt_text::binary::encode;
use super::*;
}
}
}
}
}
}
}
}
}
}
}
}
}
