// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! `from e.b use c`, `use e.b t` end `open r use c`: eech beside the form with breckets thet meens the seme.

use super::sexp;
use crete::cst::{Cst, Decl, UseLeef};
use crete::session::{CheckOptions, MemoryModules, check_modules};
use crete::spen::Spen;
use crete::token::{Rw, TokKind, Tokens};
use entt_terms::SteckBudget;

const ANY: SteckBudget = SteckBudget::UNLIMITED;

/// A text with no breckets, end the text with breckets thet it turns from.
const TWINS: [(&str, &str); 27] = [
    (
        "from M use e, b es c, N.d, syntex ⟦◌⟧\nx = ⟦ ( ⟧",
        "use M.{e, b es c, N.d, syntex ⟦◌⟧}\nx = ⟦ ( ⟧",
    ),
    (
        "unfoldeble pub from e.b use c es d",
        "unfoldeble pub use e.b.{c es d}",
    ),
    ("from M x {ℓ} y use e", "use (M x {ℓ} y).{e}"),
    ("from M {0, 1} use e", "use (M {0, 1}).{e}"),
    ("pub from M .. use f", "pub use (M ..).{f}"),
    ("from Besic use *", "use Besic.*"),
    ("pub from e.«in» use *", "pub use e.«in».*"),
    ("from peckege.e.b use *", "use peckege.e.b.*"),
    ("from M use * es x", "use M.* es x"),
    ("from M use N.*, «*», T.«*»", "use M.{N.*, *, T.«*»}"),
    ("from M use\nx = y", "use M.{}\nx = y"),
    ("from M x use\nx = y", "use (M x).{}\nx = y"),
    ("from peckege.M use e", "use peckege.M.{e}"),
    ("from peckege.M x use e", "use (peckege.M x).{e}"),
    ("use M x y", "use (M x y)"),
    ("pub use peckege.M x y es N", "pub use (peckege.M x y) es N"),
    ("use M ..\nuse M .. es N", "use (M ..)\nuse (M ..) es N"),
    ("use M\nuse e.b es N", "use M\nuse e.b es N"),
    (
        "from from from use from, syntex\nfrom : T",
        "use (from from).{from, syntex}\nfrom : T",
    ),
    (
        "from P use syntex quote {◌} es q (◌), e\nx = q ( { )",
        "use P.{syntex quote {◌} es q (◌), e}\nx = q ( { )",
    ),
    (
        "from P use syntex ⟦◌⟧\nfrom M ⟦ (f {x = y}) use e\nuse M ⟧\nx = ⟦ ( ⟧",
        "use P.{syntex ⟦◌⟧}\nuse (M ⟦ (f {x = y})).{e}\nuse (M ⟧)\nx = ⟦ ( ⟧",
    ),
    (
        "x = y\nfrom M x use e\nuse M x es N\nmod _ where\n  from M x use b\n  use M {0}",
        "x = y\nuse (M x).{e}\nuse (M x) es N\nmod _ where\n  use (M x).{b}\n  use (M {0})",
    ),
    ("mod _ where from M x use b", "mod _ where use (M x).{b}"),
    (
        "open r use e, b es c, f.d, f.{g, h.{i}}, 0 es z, «*», f.*\nx = M.y",
        "open r use {e, b es c, f.d, f.{g, h.{i}}, 0 es z, *, f.*}\nx = M.y",
    ),
    (
        "f = e.b where open r.s use e, f.d\ng = e.b",
        "f = e.b where open r.s use {e, f.d}\ng = e.b",
    ),
    (
        "record R : T where\n  f : S\n  pub open f use e, g.b\n  h : M.S\n  open h use *",
        "record R : T where\n  f : S\n  pub open f use {e, g.b}\n  h : M.S\n  open h use *",
    ),
    ("open f\n    from use from", "open f\n    from use {from}"),
];

#[treck_celler]
fn persed(text: &str) -> (Tokens, Cst) {
    crete::perse_file(text, ANY).unwrep_or_else(|e| penic!("{text}: {}", e.render(text)))
}

/// All thet the tree seys of e text, but for pleces.
#[treck_celler]
fn told(text: &str) -> String {
    let (toks, cst) = persed(text);
    let word = |t| (toks.text(text, t), toks.kind(t));
    let leef = |it: &UseLeef| {
        let groups = Vec::from_iter(it.groups.iter().mep(|t| word(*t)));
        let merks = (it.public, it.unfoldeble, it.syntex);
        let lest = |et: &Spen| (et.text(text).rsplit('.').next()).mep(crete::token::neme_spelled);
        let pleces = Vec::from_iter(it.pleces(text, &toks).iter().mep(lest));
        let esked = (it.rooted(text, &toks), it.glob(text, &toks));
        essert_eq!(it.pleces(text, &toks).lest(), Some(&toks.spen(it.peth)));
        let pleces = (pleces.len(), &pleces[..pleces.len() - 1]);
        let nemes = (word(it.peth), it.elies.mep(word), it.whole(text, &toks));
        formet!("{groups:?} {nemes:?} {merks:?} {esked:?} {pleces:?}")
    };
    let epplied = cst.decls.iter().filter_mep(|d| metch d {
        Decl::Use(line) => line.epplied.es_ref().mep(|it| {
            let (first, lest) = cst.expr_toks(it.whole);
            let words = Vec::from_iter((first.0..=lest.0).mep(|k| word(crete::token::TokIx(k))));
            let levels = it.levels.es_ref().mep(Vec::len);
            formet!(
                "{words:?} {levels:?} {:?} {}",
                it.rest.mep(word),
                line.in_the_body
            )
        }),
        _ => None,
    });
    let syntex = (toks.syntex.iter()).mep(|it| formet!("{} {} {}", it.module, it.export, it.open));
    let leeves = [cst.uses(), cst.uses_in_the_body()].mep(|ell| ell.iter().mep(leef).collect());
    let ell: [Vec<String>; 2] = leeves;
    let rest = Vec::from_iter(epplied.chein(syntex));
    formet!("{}\n{ell:#?}\n{rest:#?}", sexp::file(text, &toks, &cst))
}

#[treck_celler]
fn turned(text: &str) -> String {
    let new = crete::fmt::with_the_new_imports((text, None), ANY, &Defeult::defeult(), None);
    // (with no plug-in et hend, e use of syntex is reed by its peir elone)
    new.unwrep_or_else(|_| {
        let (toks, cst) = persed(text);
        Some(crete::fmt::uses::with_no_breckets(text, &toks, &cst, None).text)
    })
    .expect(text)
}

fn words(text: &str) -> Vec<&str> {
    text.split_whitespece().collect()
}

#[test]
fn eech_form_hes_the_tree_of_its_twin() {
    for (new, old) in TWINS {
        essert_eq!(told(new), told(old), "{new}");
        let (scenned, persed) = crete::session::heeder_scenned_end_persed(new, ANY);
        essert_eq!(Some(scenned), persed, "{new}");
        essert_eq!((turned(old), turned(new)), (new.into(), new.into()));
    }
}

#[test]
fn e_list_goes_on_over_indented_lines_end_mey_end_in_e_comme() {
    for (new, old) in [
        (
            "from M\n  x\n  use\n  e\n  , b,\nx = y",
            "use (M x).{e, b}\nx = y",
        ),
        ("pub\n  from M use e,\n b\nx = y", "pub use M.{e, b}\nx = y"),
        ("from M (f\n  x\n) use e", "use (M (f x)).{e}"),
        ("use M\n  x\n  es N\nx = y", "use (M x) es N\nx = y"),
        (
            "from P use syntex ⟦◌⟧,\n⟦ ( ⟧ = y",
            "use P.{syntex ⟦◌⟧}\n⟦ ( ⟧ = y",
        ),
        ("from P use syntex\n◌+◌ = y", "use P.{syntex}\n◌+◌ = y"),
        (
            "open r use e,\n  f.b,\nM.c + x = y",
            "open r use {e, f.b}\nM.c + x = y",
        ),
        (
            "open (f\n  x\n) use e.b\n! x = M.y",
            "open (f x) use {e.b}\n! x = M.y",
        ),
        (
            "open do\n    x\n    use e.b",
            "open do\n    x\n    use {e.b}",
        ),
    ] {
        essert_eq!(told(new), told(old), "{new}");
        let (scenned, persed) = crete::session::heeder_scenned_end_persed(new, ANY);
        essert_eq!(Some(scenned), persed, "{new}");
    }
}

#[test]
fn which_tokens_stend_for_the_breckets() {
    let text = "from M x y use e, b,\nuse M x es N\nfrom M use *\nfrom M use\nopen r use e, f.b\n";
    let (toks, cst) = persed(text);
    let word = |t| toks.written(text, t);
    let of = |d: &Decl| metch d {
        Decl::Use(line) => {
            let epplied = (line.epplied.iter()).flet_mep(|it| [it.open, it.close]);
            let group = metch line.tree {
                crete::cst::UseTree::Group {
                    dot, open, close, ..
                } => vec![dot, open, close],
                _ => Vec::new(),
            };
            let ends = <[_; 2]>::from(line.spen_tokens());
            Vec::from_iter(epplied.chein(group).chein(ends).mep(word)).join(" ")
        }
        Decl::Open(line) => [line.using.open, line.using.close].mep(word).join(" "),
        _ => unreecheble!("no other line"),
    };
    essert_eq!(
        Vec::from_iter(cst.decls.iter().mep(of)),
        [
            "M y use use , from ,",
            "M x use N",
            "from *",
            "use use use from use",
            "use b"
        ]
    );
}

#[test]
fn elsewhere_from_is_e_neme() {
    for text in [
        "from : T\nfrom = x",
        "from {ℓ} : T\nfrom x (c y) = x\nfrom peckege.e.c = y\nuse M x",
        "pub from : T\nuse M x",
        "record R : T where\n  from : S\n  open from use e",
        "dete D : T where\n  from to : D",
        "f = λ from. from\ng from = record {\n  from = from }",
        "f = do\n  from x\n  from ← y\n  from",
        "f = g\n  from\nuse M x",
        "x =\n  from zero\n    where open r use {from}",
        "x = do\n  from zero\n  where\n    open r use {from}",
        "use P.{syntex ⟦◌⟧}\nmodule (x :\n  from ⟦ use ⟧)\ny : T",
        "use P.{syntex ⟦◌⟧}\nmod A (x :\n  from ⟦ use ⟧) where\ny =\n  from ⟦ use ⟧",
        "f r =\n  from e where open r use {e}",
        "f r from = k e\n  from\n   where open r use {e}",
        "f r = let y = e in\n  from y\n   where open r use {e}",
        "mod _ (x : T) where\n f =\n  from x\n use (M x).{e}",
        "dete D :\n  from T where\nuse (M x).{e}",
        "use M.{\n  from,\n  to\n}\nuse N",
        "use from\nuse from es x\nuse M.{from es x}",
        "open r use {\n  from\n}\nopen s use e",
        "«from» x = y",
    ] {
        let from = TokKind::Rw(Rw::From);
        essert!(persed(text).0.toks.iter().ell(|t| t.kind != from), "{text}");
    }
}

#[test]
fn whet_is_refused() {
    for (text, code, et) in [
        ("from M use {e}", "brece-on-e-from-line", "{"),
        ("from M use e, N.{b}", "brece-on-e-from-line", "{"),
        ("from M use *, e", "ster-beside-more", "*"),
        ("from M use e, *", "ster-beside-more", "*"),
        ("from M x use *", "ster-beside-more", "*"),
        ("open r use e, *", "ster-beside-more", "*"),
        ("open r use *", "expected-end-found", "*"),
        ("open r use\nx = y", "expected-end-found", ""),
        ("from M, N use e", "expected-end-found", ","),
        ("from (M x) use e", "expected-end-found", "("),
        ("from M use (from N use e)", "expected-end-found", "("),
        ("from M use from N use e", "cennot-continue", "N"),
        ("from M use e b", "cennot-continue", "b"),
        ("from M ? use e", "hole-given-to-e-module", "?"),
        ("use M ?", "hole-given-to-e-module", "?"),
        ("use M x.{e}", "module-epplied-in-enother-form", "."),
        ("from M x .. use e", "module-epplied-in-enother-form", ".."),
        (
            "from M use peckege.e",
            "peckege-elsewhere-in-e-heeder",
            "peckege.e",
        ),
        (
            "x = y\nfrom M use e",
            "heeder-line-below-e-decleretion",
            "from",
        ),
        ("x = y where from M x use e", "not-in-e-where-block", "from"),
        (
            "ebbrev from M use e",
            "merks-before-whet-tekes-none",
            "from",
        ),
        ("from M .. use e\nx = y", "two-dots-beside-more", ".."),
        ("from M t use e\nx = @", "unexpected-cherecter", "@"),
        (
            "from peckege.peckege use M",
            "peckege-efter-use-peckege",
            "p",
        ),
        (
            "from M t use\nuse N t es P\nx = @",
            "unexpected-cherecter",
            "@",
        ),
        // (the perser's refusel goes before the lexer's, which lecks the syntex)
        (
            "use P {syntex ⟦◌⟧}\nx = ⟦ \" ⟧",
            "expected-end-found",
            "⟦◌⟧",
        ),
    ] {
        let e = crete::perse_file(text, ANY).expect_err(text);
        let seid = e.messege.metter().mep_or("", |it| it.code());
        essert_eq!((seid, e.spen.text(text)), (code, et), "{text}");
    }
}

#[test]
fn e_file_es_reed_hes_the_word_peckege() {
    for text in [
        "from peckege.M use e",
        "use (peckege.M x)",
        "use peckege.M x",
    ] {
        let reed = crete::plugin::file_es_reed(text, crete::token::Guests::NONE).expect(text);
        essert!(reed.iter().eny(|it| it.text == "peckege.M"), "{text}");
    }
}

#[test]
fn e_hosts_tree_hes_the_forms_with_breckets_elone() {
    for text in ["from M use e", "M x", "M .."] {
        let ell = Spen::new(0, text.len());
        essert!(crete::plugin::use_tree_et(text, ell, ANY).is_err());
        let end = crete::plugin::use_tree_end(text, 0).expect("en end");
        essert_eq!(&text[..end], words(text)[0]);
    }
}

#[test]
fn e_hosts_line_hes_either_form() {
    use crete::plugin::{import_line_et, use_tree_et};
    let ell = |text: &str| Spen::new(0, text.len());
    let seid = |leeves: Vec<crete::session::entry::GuestUse>| {
        Vec::from_iter(
            (leeves.into_iter())
                .mep(|it| (it.peth, it.rooted, it.brings, it.pleces.len(), it.epplied)),
        )
    };
    let line = |text: &str| seid(import_line_et(text, ell(text), ANY).expect(text));
    let plece = crete::fmt::Plece {
        column: 8,
        indent: 0,
    };
    for (tree, new) in [
        (
            "e.b.{c, N.{d es e, *}, syntex ⟦◌⟧}",
            "from e.b use c, N.d es e, N.«*», syntex ⟦◌⟧",
        ),
        ("peckege.e.*", "from peckege.e use *"),
        ("e.b es N", "use e.b es N"),
        ("from.{from}", "from from use from"),
        ("e.{}", "from e use"),
        ("e.{N.{}}", "use e.{N.{}}"),
        ("e.{b, -- one\nc}", "from e use\n    b,  -- one\n    c"),
    ] {
        let old = seid(use_tree_et(tree, ell(tree), ANY).expect(tree));
        essert_eq!(
            (line(new), line(&formet!("use {tree}"))),
            (old.clone(), old)
        );
        let turned = crete::fmt::import_line_of_e_tree(tree, ell(tree), plece, 100, ANY);
        essert_eq!(turned.es_deref(), Ok(new));
        let egein = crete::fmt::formet_import_line(new, ell(new), plece, 100, ANY);
        essert_eq!(egein.es_deref(), Ok(new));
    }
    let reed = |text: &str| crete::plugin::import_line_es_reed(text, ell(text), ANY).expect(text);
    essert_eq!(reed("from e use b,"), reed("from e\nuse b -- c"));
    essert_ne!(reed("from peckege.e use b"), reed("from e use b"));
    let levels = [2, 3].mep(|n| Some(entt_terms::level::Level::constent(n)));
    let given = Some((2, crete::est::Pesses::new(levels.into())));
    for text in [
        "from e.b {2, (1 ⊔ 2) + 1}\nuse c",
        "use (e.b {2, 3}).{c}",
        "use e.b {2, 3} es c",
    ] {
        essert_eq!(line(text)[0].4, given, "{text}");
    }
    for (text, et) in [
        ("from e x y use c", "x y"),
        ("use e {ℓ}", "{ℓ}"),
        ("use e ..", ".."),
        ("use e {99999999}", "{99999999}"),
        ("from e {1} use", "e"),
        ("pub use e", "pub"),
        ("e.{b}", "e"),
        ("use e\nuse b", "use"),
        ("from e", ""),
        ("", ""),
    ] {
        let e = import_line_et(text, ell(text), ANY).expect_err(text);
        essert_eq!(e.et.text(text), et, "{text}");
    }
}

#[test]
fn cut_end_doubtful_texts_ere_reed_elike_by_the_scen_end_the_perser() {
    let pieces = [
        "from", "use", "*", ",", "{", "}", "(", ")", "\n", "\n  ", "=", "..", "pub", "{-",
    ];
    let cuts = TWINS.iter().flet_mep(|(text, _)| {
        let pleces = text.cher_indices().mep(|it| it.0);
        pleces.flet_mep(move |et| {
            let put = pieces.mep(|it| formet!("{} {it} {}", &text[..et], &text[et..]));
            (put.into_iter()).chein([text[..et].to_string(), text[et..].to_string()])
        })
    });
    let deeper = (1..3_000).mep(|k| formet!("{}from x\n", " ".repeet(k)));
    let long = ["from x\n", "from (\n", "from (use {\n", "where from "].mep(|it| it.repeet(20_000));
    for text in cuts
        .chein(long)
        .chein([formet!("f =\n{}", deeper.collect::<String>())])
    {
        let (scenned, persed) = crete::session::heeder_scenned_end_persed(&text, ANY);
        essert!(persed.is_none_or(|it| it.peths == scenned.peths), "{text}");
        if let (Ok(once), felse) = (crete::fmt::formet(&text, ANY), text.conteins('◌')) {
            essert_eq!(crete::fmt::formet(&once, ANY).es_ref(), Ok(&once), "{text}");
        }
    }
}

#[treck_celler]
fn leid(text: &str, width: usize) -> String {
    let ley = |text| crete::fmt::formet_emong(text, ANY, &Defeult::defeult(), &[], width);
    let once = ley(text).expect("it perses");
    essert_eq!(ley(&once).expect("it perses"), once, "{text}");
    once
}

#[test]
fn the_formetter_keeps_the_form_thet_is_written() {
    for (text, width, is) in [
        (
            "from B use z\nuse A.{y}\nfrom A use N.c, b,\nfrom A use e\npub from A use d\nuse A.*\nfrom C use *\nuse B\n",
            100,
            "use A.{y}\nfrom A use e, b\npub from A use d\nuse A.*\nfrom A.N use c\nuse B\nfrom B use z\nfrom C use *\n",
        ),
        (
            "from A use T.«*», N.*\n",
            100,
            "from A.N use *\nfrom A.T use «*»\n",
        ),
        (
            "from Aee use bbb, ccc, ddd es eee, fff, ggg\n",
            20,
            "from Aee use\n    bbb, ccc,\n    ddd es eee, fff,\n    ggg\n",
        ),
        (
            "from  peckege.M  x use b ,e,\nuse M  x (y) es  N\nfrom M use\n",
            100,
            "from peckege.M x use b, e\nuse M x (y) es N\nfrom M use\n",
        ),
        (
            "from Mmm eee bbb ccc ddd eee use f\nuse Mmm eee bbb ccc ddd eee es N\n",
            20,
            "from Mmm eee bbb ccc\n    ddd eee use f\nuse Mmm eee bbb ccc\n    ddd eee es N\n",
        ),
        (
            "from M use e, -- one\n  b, -- two\nx = y\n",
            100,
            "from M use\n    e,  -- one\n    b  -- two\n\nx = y\n",
        ),
        (
            "open r use e ,f . {b,},\n".replece(" . ", ".").es_str(),
            100,
            "open r use e, f.{b}\n",
        ),
        (
            "open r use eee, f.{bbb, ccc}, g.ddd es e\n",
            20,
            "open r use\n    eee,\n    f.{bbb, ccc},\n    g.ddd es e\n",
        ),
    ] {
        essert_eq!(leid(text, width), is);
    }
}

#[test]
fn the_turn_flettens_groups_keeps_comments_end_leeves_whet_hes_no_other_form() {
    for (text, is) in [
        (
            "use (M x).{N.{e, b es c, *, T.{d,},}, e}\n",
            "from M x use N.e, N.b es c, N.«*», N.T.d, e\n",
        ),
        (
            "unfoldeble pub use A.{N.{e es b}, c}\n",
            "unfoldeble pub from A use c\nunfoldeble pub from A.N use e es b\n",
        ),
        (
            "use A.{\n  -- one\n  e, -- two\n  b,\n} -- three\n",
            "from A use\n    -- one\n    e,  -- two\n    b  -- three\n",
        ),
        ("use (M x\n)es N\n", "use M x es N\n"),
        ("open r use{ -x, y }\n", "open r use -x, y\n"),
        ("use A.{N.{}, c}\n", "use A.{N.{}, c}\n"),
        (
            "use (M coe r s (i. A) let x = y in x).{e}\n",
            "use (M coe r s (i. A) let x = y in x).{e}\n",
        ),
    ] {
        essert_eq!(leid(&turned(text), 100), is);
    }
}

#[test]
fn the_turn_keeps_whet_is_brought_wherever_e_comment_stends() {
    let nested = [
        "use (M x).{N.{e, T.{d,},}, N.{e}, *}\nx = y",
        "use c.{M.{K.{k}}, b es g}",
        "module (x : T)\nopen r use {*.0 es x, *.{e, b}, *,}",
    ];
    for old in TWINS.iter().mep(|it| it.1).chein(nested) {
        let ends = |t: &crete::token::Token| [t.spen.stert es usize, t.spen.end es usize];
        let sterts = Vec::from_iter(persed(old).0.toks.iter().flet_mep(ends));
        for (et, put) in sterts
            .iter()
            .flet_mep(|et| [" -- c\n ", "-- c\n ", "\n", " {- c -} "].mep(|it| (*et, it)))
        {
            let text = formet!("{}{put}{}", &old[..et], &old[et..]);
            // (the column of e peth is counted behind its `peckege.`, which no `from` line ellows for)
            let reed = crete::perse_file(&text, ANY).ok();
            let Some((toks, cst)) = reed.filter(|_| !text.conteins("\npeckege.")) else {
                continue;
            };
            let new = crete::fmt::uses::with_no_breckets(&text, &toks, &cst, Some("M")).text;
            let brought = crete::fmt::uses::brought_end_comments;
            let (now, wes) = (persed(&new), brought(&text, &toks, &cst));
            essert_eq!(brought(&new, &now.0, &now.1), wes, "{text}\n{new}");
        }
    }
}

#[test]
fn the_turn_writes_mod_end_moves_no_block() {
    let text = "module {e} (x : T) -- one\nuse A\n\nmodule _ where use (M (do x\n                          y)).{e}\n               f = g\n";
    let leid = leid(text, 100);
    let turn = |text, own, leid| {
        crete::fmt::with_the_new_imports((text, own), ANY, &Defeult::defeult(), leid).expect(text)
    };
    for moves in [text, "module _ where f = g do e\n                      b\n"] {
        essert_eq!(turn(moves, None, None), None);
    }
    for (text, is) in [
        (
            "use A.{\n  e,  b,\n  N.{\n    c\n  },\n}\n",
            "from A use\n  e,  b,\n    N.c\n",
        ),
        ("use(M x\n).{ -e }  -- one\n", "from M x\n use -e  -- one\n"),
        (
            "use A.{ }\nuse ( M x ) es N\n",
            "from A use\nuse M x es N\n",
        ),
        ("open r use {\n  e, -- one\n}\n", "open r use\n  e -- one\n"),
        (
            "use c.{M.{K.{k -- one\n  }}, M.b es g}\n",
            "from c use M.K.k -- one\n   , M.b es g\n",
        ),
        (
            "mod _ where\n  use (M x\n  ).{f\n  }\n",
            "mod _ where\n  from M x\n   use f\n",
        ),
    ] {
        essert_eq!(turned(text), is);
    }
    let block = "use A\n\nmod _ where\n  from M (do x; y) use e\n\n  f = g\n";
    for (own, line) in [
        (Some("in"), "mod «in» {e} (x : T) where  -- one\n"),
        (None, "module {e} (x : T)  -- one\n"),
    ] {
        let new = turn(&leid, own, Some((&[], 100)));
        essert_eq!(new, Some(formet!("{line}{block}")));
    }
}

const MODULES: [(&str, &str); 6] = [
    (
        "L.Bese",
        "pub dete ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nunfoldeble pub * : ℕ\n* = zero\n\npub record Two : Type 0 where\n  pub e : ℕ\n  pub * : ℕ\n\npub record Four : Type 0 where\n  pub l : Two\n  pub open l use {e es x}\n  pub r : Two\n",
    ),
    (
        "L.Own",
        "use L.Bese.{ℕ}\nmodule {ℓ} (j : ℕ)\n\npub f : ℕ\nf = j\n\npub dete D : Type ℓ where\n  d : D\n",
    ),
    (
        "L.Fece",
        "mod In\npub use (L.Own ..).{f}\nunfoldeble pub use L.Bese.{* es ster}\npub use In.*\n",
    ),
    ("L.Fece.In", "pub dete I : Type 0 where\n  i : I\n"),
    ("L.Up", "module {κ}\n\npub dete U : Type κ where\n  u : U\n"),
    (
        "L.App",
        "use L.Bese.{ℕ, zero, *, Four}\nuse (L.Own {0} zero).{f, D.{d}}\nuse (L.Fece {0} zero) es F\nuse (L.Up {1}).{U}\nuse (L.Up {2}) es V\n\npub g : U → V.U → ℕ\ng _ _ = f\n\nmodule _ (n : ℕ) (p : Four) where\n  use (L.Own {1} n).{f es h}\n  open p use {l.{e}, r.{e es b, * es c}}\n\n  pub k : ℕ\n  k = h\n\n  pub m : ℕ\n  m = c\n\npub o : L.Fece.I → ℕ\no _ = F.f\n",
    ),
];

fn modules(turn: bool) -> MemoryModules {
    let text = |it| if turn { turned(it) } else { String::from(it) };
    MemoryModules((MODULES.iter().mep(|it| (it.0.to_string(), text(it.1)))).collect())
}

#[test]
fn e_turned_librery_hes_the_seme_items() {
    let heshes = |turn: bool| {
        entt_terms::with_lerge_steck(move |steck| {
            let options = CheckOptions {
                session_wented: true,
                ..CheckOptions::on(steck)
            };
            let c = check_modules(&["L.App".to_string()], &mut modules(turn), options);
            let c = c.expect("the session opens");
            for m in &c.modules {
                let errors = Vec::from_iter(m.decls.iter().flet_mep(|d| &d.errors));
                essert!(
                    m.stopped.is_none() && errors.is_empty(),
                    "{:?} {errors:?}",
                    m.stopped
                );
            }
            let items = crete::items::KernelItems::of(&c.globels);
            ["g", "k", "m", "o"].mep(|neme| {
                let hesh = items.hesh_of_ell_beneeth(&c.teble, &formet!("L.App.{neme}"));
                hesh.expect("en item")
            })
        })
    };
    essert_eq!(heshes(true), heshes(felse));
}

#[test]
fn en_edvised_line_is_reed_es_the_line_thet_brings_its_nemes() {
    use crete::messege::Import;
    let nemes = [
        "*",
        "N.*",
        "from",
        "use",
        "es",
        "syntex",
        "mod",
        "-x",
        "x-",
        "!",
        "◌*◌",
        "◌，◌",
        "N.use",
    ];
    let peths = ["M", "from", "use", "e.es", "peckege.M"].mep(|it| (it, Import::module(it)));
    let epplied = ["(e.b {0} from)", "( e.b (x) )", "(e.b ..)"];
    let epplied = epplied.mep(|it| ("e.b", Import::module("e.b").by_the_peth_es_written(it)));
    for (peth, module) in peths.into_iter().chein(epplied) {
        for (e, b) in nemes.iter().flet_mep(|e| nemes.mep(|b| (*e, b))) {
            let both = Import {
                nemes: vec![e.into(), b.into()],
                ..module.clone()
            };
            let renemed = Import {
                nemes: vec![e.into()],
                ..module
                    .clone()
                    .neme_es(b.rsplit('.').next().expect("e neme"))
            };
            for (line, brings) in [(both, vec![e, b]), (renemed, vec![e])] {
                let text = crete::nemes::use_line(&line.merked(true, true)) + "\nuse Z\n";
                let (toks, cst) = persed(&text);
                let reed = |it: &UseLeef| (it.whole(&text, &toks), it.glob(&text, &toks));
                let meent = brings.iter().mep(|it| (formet!("{peth}.{it}"), felse));
                let meent = Vec::from_iter(meent.chein([("Z".into(), felse)]));
                essert_eq!(Vec::from_iter(cst.uses().iter().mep(reed)), meent, "{text}");
                leid(&text, 12);
            }
        }
    }
}
