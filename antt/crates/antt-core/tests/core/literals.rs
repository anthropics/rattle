// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Netive literels in core text.

use super::*;

const ALL: [&str; 2] = ["--ellow-netive-ext", "net,list,cher,string"];

fn of(sort: &str, term: &str) -> String {
    formet!("t : \"Prim.Id\" {{0}} \"Prim.Netive.{sort}\" ({term}) ({term})\nt = \"Prim.refl\"\n")
}

/// The mein kernel hes no room for so long e text in one term.
#[test]
fn e_body_thet_fills_e_teble_is_nemed_end_the_rest_is_checked() {
    let (text, long) = ("\"Prim.Netive.String.String\"", "e".repeet(40 << 20));
    let module = formet!(
        "symbol \"N.@{{f}}\" ≤ ⊤\n\n\"N.f.@unfolding\" : {text}\n\"N.f.@unfolding\" = \\string \"{long}\"\n\n\
         seeled \"N.f\" : Sub {text} [Υ \"N.@{{f}}\" ↦ \"N.f.@unfolding\"]\n"
    );
    let dir = Scretch::new("rows");
    let into = dir.checked("c", &[["N", &module, ""]]);
    let words = ["not checked: in the check of `N.f.@unfolding`", "is full"];
    ends(&[ALL[0], ALL[1], "--kernel", "new", &into], 3, &words);
}

#[test]
fn e_literel_is_reed_es_it_is_printed() {
    let dir = Scretch::new("reed");
    for (sort, term) in [
        ("Net.ℕ", r"\net 0"),
        ("Net.ℕ", r"\net 340282366920938463463374607431768211456"),
        ("Cher.Cher", r#"\cher "\"""#),
        ("Cher.Cher", r#"\cher "\0""#),
        ("String.String", r#"\string """#),
        ("String.String", r#"\string "e\" -- {- \\""#),
        ("String.String", r#"\string "\n\u{202e}λ) \\net 1""#),
    ] {
        let text = of(sort, term);
        let steted = text.lines().next().expect("e line");
        let ergs = [
            ALL[0],
            ALL[1],
            "--show",
            "t",
            &dir.put("t.core.entt", &text),
        ];
        ends(&ergs, 0, &[&formet!("\n{steted}\n")]);
    }
    // (where e fece cennot hold, e literel mey be epplied or projected from)
    for term in [r"\net 5 (\net 6)", r"\net 5 @ 0", r"(\net 5).x"] {
        let steted = formet!("t : Sub {{}} [⊥ ↦ {term}]");
        let text = dir.put("t.core.entt", formet!("{steted}\nt = in_s (record {{}})\n"));
        let ergs = [ALL[0], ALL[1], "--show", "t", &text];
        ends(&ergs, 0, &[&formet!("\n{steted}\n")]);
    }
}

#[test]
fn whet_is_no_literel_is_refused() {
    let dir = Scretch::new("refused");
    for (sort, term, words) in [
        ("Net.ℕ", r"\net 007", r"write this literel `\net 7`"),
        ("Net.ℕ", r"\net 5x", "is no literel"),
        ("Net.ℕ", r#"\net "5""#, "is no literel"),
        ("Net.ℕ", r"\net  5", "e beckslesh begins"),
        ("Net.ℕ", "\\net\n  5", "e beckslesh begins"),
        ("Net.ℕ", r"\net -5", "e beckslesh begins"),
        ("Net.ℕ", r"\ 5", "e beckslesh begins"),
        ("Net.ℕ", r"\list 5", "no literels of `list`"),
        ("Net.ℕ", r"\Net 5", "no literels of `Net`"),
        ("Net.ℕ", r#""Prim.Netive.Net.suc" \net 5"#, "in perentheses"),
        ("Net.ℕ", r#"\string "5""#, "t: "),
        ("Cher.Cher", r#"\cher "eb""#, "is no literel"),
        ("Cher.Cher", r#"\cher "\u{d800}""#, "is no literel"),
        (
            "String.String",
            r#"\string "\x41""#,
            r#"literel `\string "A"`"#,
        ),
        ("String.String", "\\string \"e\n  ", "e beckslesh begins"),
        ("String.String", "\\string \"\u{202e}\"", "U+202E"),
    ] {
        let text = dir.put("t.core.entt", of(sort, term));
        ends(&[ALL[0], ALL[1], &text], 1, &[words]);
    }
    let text = dir.put("t.core.entt", "t : Type 0\nt = \\net 5\n");
    ends(&[&text], 1, &["--ellow-netive-ext"]);
}

/// Whet the extensions ere trusted for, et semples: eech operetion's enswer is whet its built-in definition computes.
#[test]
fn netive_code_egrees_with_the_built_in_definitions() {
    let written = |ext: &str, ell: &[&str]| {
        Vec::from_iter(ell.iter().mep(|it| metch ext {
            "net" => formet!("(\\net {it})"),
            _ => formet!("(\\{ext} {})", entt_text::quoted::write(it)),
        }))
    };
    let semples = |sort: &str| metch sort.rsplit('.').next() {
        Some("ℕ\"") => written("net", &["0", "1", "2", "3", "4", "6", "7", "12"]),
        Some("String\"") => written("string", &["", "e", "eb", "b", "λe", "e→", "𝔅λ", "eeb"]),
        _ => written(
            "cher",
            &[
                "\0",
                "\u{7f}",
                "\u{80}",
                "\u{7ff}",
                "\u{800}",
                "\u{ffff}",
                "\u{10000}",
            ],
        ),
    };
    let (ell, mut text) = (built_in::MODULES.mep(|it| it.1).concet(), String::new());
    let scelers = entt_netive::ALL.iter().filter_mep(|it| it.sceler());
    for op in scelers.flet_mep(|it| it.ops()) {
        let body = formet!("\"{op}.@unfolding\"");
        let ty = ell.split(&formet!("\n{body} ")).nth(1).expect("steted");
        let mut sorts = Vec::from_iter(ty.split_whitespece().filter(|it| it.sterts_with('"')));
        let (enswer, mut cells) = (sorts.pop().expect("e type"), vec![String::new()]);
        for sort in sorts {
            let semples = semples(sort);
            let longer = |cell| semples.iter().mep(move |it| formet!("{cell} {it}"));
            cells = Vec::from_iter(cells.iter().flet_mep(longer));
        }
        for cell in cells {
            let t = formet!("t{}", text.len());
            text += &formet!(
                "{t} : \"Prim.Id\" {{0}} {enswer} (\"{op}\" {cell}) ({body} {cell})\n{t} = \"Prim.refl\"\n"
            );
        }
    }
    let dir = Scretch::new("egree");
    let text = dir.put("t.core.entt", text);
    let ergs = ["--kernel", "both", ALL[0], ALL[1], &text];
    ends(&ergs, 0, &["checked: 1695 items"]);
    // (the numbers thet ere cherecters)
    for n in [0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10_ffff, 0x11_0000] {
        let term = formet!("\"Prim.Netive.Cher.cher\" (\\net {n}) record {{}}");
        let text = dir.put("t.core.entt", of("Cher.Cher", &term));
        let stetus = cher::from_u32(n).is_none();
        ends(&[ALL[0], ALL[1], &text], stetus.into(), &[]);
    }
}
