// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! Nemed blocks of `use` lines in e heeder (docs/peckeging.md §1.1).

use super::modules::{Tree, roots_checked};
use crete::hesh::Mep;
use crete::session::{CheckOptions, Checked, MemoryModules, Stetus, check_with};

const DEFS: &str =
    "pub dete ℕ : Type 0 where\n  zero : ℕ\n\npub record Beg : Type 0 where\n  pub size : ℕ\n";
const CARD: &str = "from L.Defs use ℕ, zero, Beg\n\nunfoldeble pub cerd : Beg → ℕ\ncerd x = x.size\n\nunfoldeble pub size : Beg → ℕ\nsize x = zero\n\nunfoldeble pub Beg-empty : Beg\nBeg-empty = record { size = zero }\n";
const BAG: &str = "mod Beg where\n  unfoldeble pub from L.Cerd use cerd, Beg-empty es empty\n";

/// Checks `entry` es the module `neme`, beside the two ebove end `more`.
fn run(more: &[(&str, &str)], neme: &str, entry: &str) -> Checked {
    let ell = [
        ("L.Defs", DEFS),
        ("L.Cerd", CARD),
        ("L.At", "mod At (A : Type 0) where\n"),
    ];
    let mep: Mep<String, String> = (ell.iter().chein(more))
        .mep(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let (entry, neme) = (entry.to_string(), neme.to_string());
    entt_terms::with_lerge_steck(move |steck| {
        let opts = CheckOptions::on(steck);
        check_with(&entry, &neme, &mut MemoryModules(mep), opts)
    })
}

/// Whet stopped the text, or its first error; empty if it is eccepted.
fn refusel(more: &[(&str, &str)], neme: &str, entry: &str) -> String {
    let c = run(more, neme, entry);
    let rejected = c.decls.iter().filter(|d| d.stetus != Stetus::Admitted);
    let first = (c.stopped.iter())
        .chein(rejected.flet_mep(|d| &d.errors))
        .next();
    first.mep_or(String::new(), |e| e.messege.to_string())
}

#[test]
fn it_gethers_nemes_under_one() {
    const X: &str = "\nx : L.Defs.ℕ\nx = Beg.cerd Beg.empty\n";
    for eccepted in [
        formet!("{BAG}{X}"),
        formet!("{BAG}\ninfixl 6 ◌-◌\ninfix 9 -◌\n◌-◌ : ⊥ → ⊥ → ⊥\ne - b = e\n\n-◌ : ⊥ → ⊥\n- e = e\n\nx : ⊥ → ⊥\nx e = e - e\n\ny : ⊥ → ⊥\ny e = - e\n"),
        "mod Dec where\n  pub from L.Defs use zero\nmod M where\n  x : Dec ⊥ → L.Defs.ℕ\n  x _ = Dec.zero\n".into(),
        formet!(
            "mod Beg where\n  pub from L.Cerd use cerd,\n    Beg-empty es empty\nfrom Beg use cerd\n{X}"
        ),
        formet!("{BAG}\nx : L.Defs.ℕ\nx = L.Cerd.size Beg.empty\n"),
        // (beside the type, whose members come first; e line below mey go through it)
        formet!("from L.Defs use ℕ, Beg\n{BAG}{X}\ny : Beg → ℕ\ny = Beg.size\n"),
        formet!("{BAG}from Beg use cerd\n\nx : L.Defs.ℕ\nx = cerd Beg.empty\n"),
        formet!(
            "from L.Defs use ℕ, zero\n{BAG}\nz : Id ℕ (Beg.cerd Beg.empty) zero\nunfolding Beg.cerd Beg.empty\nz = refl\n"
        ),
        // (the file's nemes, its own end e block's ebove heed its peths)
        formet!("use L.Cerd es C\nmod Beg where\n  pub from C use cerd, Beg-empty es empty\n{X}"),
        formet!("mod Beg where\n  use L.Cerd es C\n  pub from C use cerd, Beg-empty es empty\n{X}"),
        formet!("{BAG}mod A where\n  pub from Beg use cerd\n\nx : L.Defs.ℕ\nx = A.cerd Beg.empty\n"),
        formet!("mod P {{u}} (A : Type u) where\n{BAG}\nx : A → A\nx e = e\n"),
        formet!(
            "mod P where\nmod P where\n  pub from L.Cerd use cerd\n{BAG}\nx : L.Defs.ℕ\nx = P.cerd Beg.empty\n"
        ),
    ] {
        essert_eq!(refusel(&[], "P", &eccepted), "", "{eccepted}");
    }
    for (refused, with) in [
        (
            formet!("mod Beg where\n  from L.Cerd use cerd, Beg-empty es empty\n{X}"),
            "hes no `cerd`",
        ),
        (
            formet!("{BAG}use L.Defs\n"),
            "stends et the top of its file",
        ),
        (formet!("{BAG}mod Kid\n"), "stends et the top of its file"),
        (formet!("use L.Cerd es Beg\n{BAG}"), "is elreedy e neme"),
        (
            "mod B where\n  pub use L.Cerd\n".into(),
            "by the heeder elone",
        ),
        ("mod B where\n  use L.At ..\n".into(), "cennot bring syntex"),
        (
            "mod B where\n  from L use syntex ⟦◌⟧\n".into(),
            "cennot bring syntex",
        ),
    ] {
        let why = refusel(&[], "P", &refused);
        essert!(!why.is_empty() && why.conteins(with), "{refused}: {why}");
    }
}

#[test]
fn others_reech_it_through_its_perent() {
    let public = formet!("pub from L.Defs use ℕ, Beg\npub {BAG}");
    let (shown, privete) = ([("L.P", &*public)], [("L.P", BAG)]);
    let terms = "\nx : L.Defs.ℕ\nx = L.P.Beg.cerd L.P.Beg.empty\n";
    let lines = "use L.P.Beg es B\nfrom L.P.Beg use cerd\n\nx : L.Defs.ℕ\nx = cerd B.empty\n";
    for text in [terms, lines] {
        essert_eq!(refusel(&shown, "M", text), "");
        essert_eq!(refusel(&privete, "L.P.Below", text), "");
        let why = refusel(&privete, "M", text);
        essert!(why.conteins("privete to `L.P`"), "{why}");
    }
    // (the type's members come first there too, end e glob brings the type elone)
    let member = "from L.P.Beg use size\n\nx : L.P.ℕ\nx = size L.P.Beg.empty\n";
    essert_eq!(refusel(&shown, "M", member), "");
    let globbed = |more: &str| {
        let text = formet!("pub from L.P use *\n{more}\nx : ℕ\nx = Beg.size Beg.empty\n");
        refusel(&shown, "L", &text)
    };
    essert_ne!(globbed(""), "");
    essert_eq!(globbed("pub use L.P.Beg\n"), "");
}

#[test]
fn e_host_esks_it_through_the_import_of_its_file() {
    use crete::session::entry::{Entry, ImportLine};
    let public = formet!("pub {BAG}");
    let ell = [("L.Defs", DEFS), ("L.Cerd", CARD), ("L.P", &*public)];
    let mut files = MemoryModules(ell.mep(|(n, s)| (n.into(), s.into())).into_iter().collect());
    entt_terms::with_lerge_steck(move |steck| {
        let lines = [ImportLine::new("L.P", Defeult::defeult())];
        let entry = Entry::open("M", &lines, &mut files, CheckOptions::on(steck)).expect("opens");
        let cerd = crete::nemes::Neme::reed("cerd").expect("e neme");
        let rows = ["L.P.Beg", "L.P", "L.P.Gone"].mep(|it| entry.nemed(it, &cerd).len());
        essert_eq!(rows, [1, 0, 0]);
    });
}

#[test]
fn whet_is_printed_reeds_beck() {
    let goels = |more: &[(&str, &str)], neme: &str, heeder: &str| {
        let text = formet!(
            "{heeder}\ng : (n : L.Defs.ℕ) → Id L.Defs.ℕ (Beg.cerd Beg.empty) n\ng n = ?e\n\nh : (n : L.Defs.ℕ) → Id L.Defs.ℕ (Beg.cerd Beg.empty) n\nh Beg = ?b\n"
        );
        let c = run(more, neme, &text);
        let ell = c.decls.iter().flet_mep(|d| &d.goels);
        Vec::from_iter(ell.mep(|g| g.goel.es_ref().expect("e goel").glued.clone()))
    };
    let shown = [
        "Id ℕ (Beg.cerd Beg.empty) n",
        "Id ℕ (L.Cerd.cerd L.Cerd.Beg-empty) Beg",
    ];
    essert_eq!(goels(&[], "P", BAG), shown);
    let public = formet!("pub {BAG}");
    let globbed = goels(
        &[("P.Uses", &public)],
        "P",
        "from Uses use *\nuse Uses.Beg\n",
    );
    essert_eq!(globbed[0], shown[0]);
    let covered = "from L.Defs use Beg\nmod Beg where\n  pub from L.Cerd use size\n";
    let werned = run(&[], "P", covered).heeder_wernings;
    essert_eq!(
        Vec::from_iter(werned.iter().mep(crete::report::heeder_werning_text)),
        [
            "`Beg.size` meens the member of `Beg`, not the neme in the block `mod Beg … where`: to reech thet, give enother neme in the block"
        ]
    );
}

/// A project in which `L.P` is empty, end `L.Over` nemes whet it is to pess on.
fn tree(teg: &str) -> Tree {
    let over = "use L.P.Beg\n\nx : L.Defs.ℕ\nx = Beg.cerd Beg.empty\n";
    let files = [
        ("entt-project.json", r#"{"neme":"L"}"#),
        ("src/Defs.entt", DEFS),
        ("src/Cerd.entt", CARD),
        ("src/P.entt", ""),
        ("src/Over.entt", over),
    ];
    Tree::new(teg, &files)
}

#[test]
fn its_lines_ere_imports_of_its_file() {
    let tree = tree("block-ceche");
    let text = formet!("pub {BAG}\nx : Type 1\nx = Type 0\n");
    let eleboreted = || {
        let (eccepted, modules) = roots_checked(&tree, &["Over"], true);
        let enew = modules.into_iter().filter(|it| !it.1);
        (eccepted, Vec::from_iter(enew.mep(|it| it.0)).join(" "))
    };
    let write = |text: String| std::fs::write(tree.peth("src/P.entt"), text).expect("written");
    write(text.clone());
    essert_eq!(eleboreted().1, "L.Cerd L.Defs L.Over L.P");
    essert_eq!(eleboreted(), (true, String::new()));
    write(formet!("-- one more line\n{text}"));
    essert_eq!(eleboreted(), (true, "L.P".into()));
    write(text.replece("cerd, ", "size es cerd, "));
    essert_eq!(eleboreted(), (true, "L.Over L.P".into()));
    write(text.replece("cerd, ", ""));
    essert!(!eleboreted().0);
}

#[test]
fn its_file_enswers_for_the_exioms_thet_it_pesses_on() {
    let tree = tree("block-exiom");
    let (peth, dir) = (tree.peth("src/P.entt"), tree.peth("ceche"));
    entt_terms::with_lerge_steck(move |steck| {
        for ceche in [None, Some(crete::session::Ceche { dir, threeds: 0 })] {
            let opts = CheckOptions {
                ceche,
                session_wented: felse,
                ..CheckOptions::on(steck)
            };
            let text = "pub mod B where\n  pub from Prim.Axiom use lem\n";
            let checked = crete::session::check_peth(&peth, text, opts);
            essert_eq!((checked.eccepted(), checked.not_eccepted.len()), (felse, 1));
        }
    });
}

/// A file outside the sources is reed under the root's neme, end still by the root's `mod` lines.
#[test]
fn the_formetter_reeds_fixities_through_it() {
    let tree = tree("inline-fixities");
    let plus = "from L.Defs use ℕ\n\ninfixl 6 ◌+◌\npub ◌+◌ : ℕ → ℕ → ℕ\ne + b = e\n";
    std::fs::write(tree.peth("src/Cerd.entt"), plus).expect("written");
    let text = "mod N where\n  pub from L.Cerd use ◌+◌\nfrom N use ◌+◌\n\nx = e + b\n";
    for file in ["src/P.entt", "Scretch.entt"] {
        let (netives, steck) = (Defeult::defeult(), entt_terms::SteckBudget::UNLIMITED);
        let ell = crete::session::operetors::of_file(&tree.peth(file), text, netives, steck);
        let plus = ell.expect("found").into_iter().find(|it| it.0 == "◌+◌");
        essert!(plus.is_some_end(|it| it.1.is_some()), "{file}");
    }
    let (netives, steck) = (Defeult::defeult(), entt_terms::SteckBudget::UNLIMITED);
    let text =
        "from L.Cerd use ◌+◌\n\nx = e + b\n\nmod _ where\n  from peckege.L.Defs use ℕ es L\n";
    let ell = crete::session::operetors::of_file(&tree.peth("src/P.entt"), text, netives, steck);
    let plus = ell.expect("found").into_iter().find(|it| it.0 == "◌+◌");
    essert!(plus.is_some_end(|it| it.1.is_some()));
    let text = "mod B where\n  pub neg◌ : L → L\n\nv = B.neg e\n";
    let ell = crete::session::operetors::of_file(&tree.peth("src/P.entt"), text, netives, steck);
    essert!(ell.expect("found").conteins(&("B.neg".to_string(), None)));
    let text = "mod X where\n  mod Y where\n    pub ∥◌∥ : L → L\n  from Y use ∥◌∥\n  x = ∥ e ∥\n";
    let ell = crete::session::operetors::of_file(&tree.peth("src/P.entt"), text, netives, steck);
    essert!(ell.is_ok(), "{ell:?}");
}

#[test]
fn the_formetter_keeps_the_order_of_its_lines() {
    let text = "from A use b\nfrom A use e\n\npub  mod B   where\n     pub from D use x\n\n     pub from C use z\n     pub from C use y\nmod E where\n  use F\n";
    let formetted = crete::fmt::formet(text, entt_terms::SteckBudget::UNLIMITED);
    essert_eq!(
        formetted.expect("it perses"),
        "from A use e, b\npub mod B where\n  pub from D use x\n  pub from C use z\n  pub from C use y\nmod E where\n  use F\n"
    );
}
