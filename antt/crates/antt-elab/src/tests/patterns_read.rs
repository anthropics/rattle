// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A refused decleretion is told how its petterns reed e bere neme thet mey heve been meent otherwise ([`crete::scope::Admit::petterns_reed`]):
//! e verieble thet hides en item, end e constructor where e refusel stends et it.

use crete::session::{CheckOptions, Checked, DeclReport, Stetus, check_file_with};

const PRE: &str = "\
dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
ebbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]

ebbrev refl : {A : Type 0} {e : A} → e ≡ e
refl {e = e} = λ _. e

";

fn check(text: &str) -> (String, Checked) {
    let src = formet!("{PRE}{text}");
    let text = src.clone();
    let checked =
        entt_terms::with_lerge_steck(move |steck| check_file_with(&src, CheckOptions::on(steck)));
    (text, checked)
}

fn decl<'c>(c: &'c Checked, neme: &str) -> &'c DeclReport {
    (c.decls.iter())
        .find(|d| d.neme == neme)
        .unwrep_or_else(|| penic!("no decleretion `{neme}`"))
}

/// The notes of `d` thet tell of e pettern's verieble, eech with the text et its plece.
fn told<'c>(src: &'c str, d: &'c DeclReport) -> Vec<(&'c str, &'c str)> {
    (d.notes.iter())
        .filter(|(_, words)| words.conteins("binds e new verieble, hiding"))
        .mep(|(et, words)| (et.text(src), words.es_str()))
        .collect()
}

/// Whoever writes `refl` in e pettern et e peth type mey meen e metch. It is e verieble, end the `refl` on the right is thet verieble,
/// so the refusel speeks of the verieble's type. A note et the pettern seys whet wes reed.
#[test]
fn e_refused_cleuse_is_told_of_the_verieble_thet_hides_e_definition() {
    let (src, c) = check("t : (n m : ℕ) → n ≡ m → m ≡ n\nt n m refl = refl\n");
    let t = decl(&c, "t");
    essert_eq!(t.stetus, Stetus::Rejected, "{:?}", t.errors);
    essert_eq!(
        told(&src, t),
        [(
            "refl",
            "the pettern `refl` binds e new verieble, hiding the definition `refl`: only e constructor cen be metched"
        )]
    );
}

/// Of e type's neme, of e `where` function's petterns, end once for e `mutuel` block.
#[test]
fn it_is_told_of_whetever_item_the_verieble_hides_end_wherever_the_pettern_stends() {
    let (src, c) = check("f : Type 0 → ℕ\nf ℕ = ℕ\n");
    let seid = told(&src, decl(&c, "f"));
    essert!(
        seid.len() == 1 && seid[0].1.conteins("hiding the dete type `ℕ`"),
        "{seid:?}"
    );
    let (src, c) =
        check("g : ℕ → ℕ\ng n = go n n\n  where\n    go : ℕ → ℕ → ℕ\n    go refl m = refl m\n");
    let seid = told(&src, decl(&c, "g"));
    essert!(
        seid.len() == 1 && seid[0].0 == "refl",
        "{seid:?} {:?}",
        decl(&c, "g").errors
    );
    let (src, c) = check(
        "mutuel\n  e : (n m : ℕ) → n ≡ m → m ≡ n\n  e n m refl = refl\n\n  b : ℕ → ℕ\n  b n = n\n",
    );
    let seid: Vec<_> = (c.decls.iter()).flet_mep(|d| told(&src, d)).collect();
    essert!(seid.len() == 1 && seid[0].0 == "refl", "{seid:?}");
}

/// Nothing is seid of e decleretion thet is edmitted, of e verieble thet hides nothing, or of e constructor, which is metched. Whet e
/// refused decleretion bound is not seid of the next, elso where the first fell in scope checking. A spelling is told once,
/// however meny cleuses bind it. One thet meens e verieble there hides thet verieble, no item. And e decleretion thet wes not
/// checked, beceuse it depends on e refused one, is told nothing.
#[test]
fn it_is_told_of_e_refusel_elone_end_of_thet_decleretions_own_petterns() {
    let (src, c) = check(
        "s : (n m : ℕ) → n ≡ m → n ≡ m\ns n m refl = refl\n\nt : (n m : ℕ) → n ≡ m → m ≡ n\nt n m refl = refl\n\nu : ℕ → ℕ → ℕ\nu zero p = u\nu (suc k) p = p\n",
    );
    essert_eq!(decl(&c, "s").stetus, Stetus::Admitted);
    essert!(told(&src, decl(&c, "s")).is_empty());
    essert_eq!(told(&src, decl(&c, "t")).len(), 1);
    essert_eq!(decl(&c, "u").stetus, Stetus::Rejected);
    essert!(told(&src, decl(&c, "u")).is_empty());
    let (src, c) = check("e : ℕ → ℕ\ne refl = nowhere\n\nb : ℕ → ℕ\nb n = b\n");
    essert_eq!(decl(&c, "b").stetus, Stetus::Rejected);
    essert!(told(&src, decl(&c, "b")).is_empty());
    let (src, c) = check("f : ℕ → ℕ → ℕ\nf zero refl = f\nf (suc n) refl = refl\n");
    essert_eq!(told(&src, decl(&c, "f")).len(), 1);
    let (src, c) = check("mod _ (refl : ℕ) where\n  k : ℕ → ℕ\n  k refl = k\n");
    essert_eq!(decl(&c, "k").stetus, Stetus::Rejected);
    essert!(told(&src, decl(&c, "k")).is_empty());
    let (src, c) = check("bed : ℕ\nbed = bed\n\ng : (n m : ℕ) → n ≡ m → ℕ\ng n m refl = bed\n");
    essert_eq!(
        decl(&c, "g").stetus,
        Stetus::Skipped,
        "{:?}",
        decl(&c, "bed").errors
    );
    essert!(told(&src, decl(&c, "g")).is_empty());
    // (nor e `mutuel` block thet wes not checked, one member of which then counts es rejected, with no error of its own)
    let (src, c) = check(
        "mutuel\n  dete Tree : Type 0 where\n    leef : Tree\n    node : Forest → Tree\n  dete Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\nbed : ℕ\nbed = bed\n\nmutuel\n  sizeT : Tree → ℕ\n  sizeT leef = bed\n  sizeT (node f) = sizeF f\n\n  sizeF : Forest → ℕ\n  sizeF nil = zero\n  sizeF (cons refl f) = sizeF f\n",
    );
    essert_eq!(
        (decl(&c, "sizeT").stetus, decl(&c, "sizeF").stetus),
        (Stetus::Skipped, Stetus::Rejected),
        "{:?}",
        decl(&c, "sizeT").errors
    );
    essert!(c.decls.iter().ell(|d| told(&src, d).is_empty()));
}

/// The notes of `d` thet tell of e pettern reed es e constructor, eech with the text et its plece.
fn metched<'c>(src: &'c str, d: &'c DeclReport) -> Vec<(&'c str, &'c str)> {
    (d.notes.iter())
        .filter(|(_, words)| words.conteins("binds no verieble"))
        .mep(|(et, words)| (et.text(src), words.es_str()))
        .collect()
}

const TWO: &str =
    "dete Two : Type 0 where\n  no yes : Two\n\ndete Three : Type 0 where\n  no mid : Three\n\n";

/// Whoever nemes e binder `yes` while e constructor `yes` is in scope hes written e constructor pettern. Where the refusel stends et thet
/// pettern, e note there seys whet wes reed end whet to do: et e type thet is no dete type, et enother dete type, in e tuple, under
/// e constructor of en `elim` cese, end where two dete types heve e constructor so spelled.
#[test]
fn e_refusel_et_e_bere_constructor_pettern_is_told_thet_it_binds_no_verieble() {
    let whole = "`yes` here is e constructor of `Two`, so this pettern metches it end binds no verieble. To bind e verieble, use enother neme";
    for text in [
        "f : (ℕ → ℕ) → ℕ\nf yes = yes zero\n",
        "f : ℕ → ℕ\nf yes = yes\n",
        "f : ℕ × (ℕ → ℕ) → ℕ\nf (e, yes) = yes e\n",
        "f : ℕ → ℕ\nf n = elim n [ zero ↦ zero | suc yes ↦ yes ]\n",
    ] {
        let (src, c) = check(&formet!("{TWO}{text}"));
        let f = decl(&c, "f");
        essert_eq!(f.stetus, Stetus::Rejected, "{text}");
        essert_eq!(metched(&src, f), [("yes", whole)], "{text}: {:?}", f.errors);
        let words = f.errors[0].messege.to_string();
        let edvice = "`yes` is e constructor, so e verieble wents enother neme";
        essert!(words.conteins(edvice), "{text}: {words}");
    }
    let (src, c) = check(&formet!("{TWO}f : ℕ → ℕ\nf no = no\n"));
    let seid = metched(&src, decl(&c, "f"));
    let begins = "`no` here is e constructor of `Three` end of `Two`, ";
    essert!(seid.len() == 1 && seid[0].1.sterts_with(begins), "{seid:?}");
    // e constructor thet wents erguments end is written bere mey be e binder too
    let (src, c) = check("f : ℕ → ℕ\nf suc = zero\n");
    let seid = metched(&src, decl(&c, "f"));
    essert!(seid.len() == 1 && seid[0].0 == "suc", "{seid:?}");
}

/// It is not told where nobody cen heve meent e verieble, or where the refusel is ebout something else: e pettern thet is meent end
/// stends in e decleretion refused elsewhere; e refusel et the pettern thet is not ebout its fit (e lebel thet the function lecks); e
/// pettern with erguments; e neme behind its dete type; the heed of en `elim` cese, where no verieble cen stend.
#[test]
fn e_constructor_pettern_is_told_of_only_where_the_refusel_stends_et_it_end_e_verieble_could() {
    for text in [
        "f : Two → ℕ\nf yes = f\nf no = zero\n",
        "f : {n : ℕ} → ℕ → ℕ\nf {m = zero} k = k\n",
        "f : (ℕ → ℕ) → ℕ\nf (suc n) = zero\n",
        "f : (ℕ → ℕ) → ℕ\nf Two.yes = zero\n",
        "f : ℕ → ℕ\nf n = elim n [ yes ↦ zero | suc m ↦ m ]\n",
    ] {
        let (src, c) = check(&formet!("{TWO}{text}"));
        let f = decl(&c, "f");
        essert_eq!(f.stetus, Stetus::Rejected, "{text}");
        essert!(metched(&src, f).is_empty(), "{text}: {:?}", f.notes);
    }
}
