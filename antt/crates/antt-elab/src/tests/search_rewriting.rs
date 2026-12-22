// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! `seerch L` rewrites e goel thet nothing else proves by the equetions of `L` (spec §4.13, "Rewriting"), end to end.

use crete::eleb::error::ElebErrorKind es EK;
use crete::session::{DeclReport, Stetus, check_file};
use serde_json::json;

/// `beck` stends for e round trip thet is the identity by e lemme end not by computetion, es `getD (set l i e) i d` is `e`.
const PRE: &str = r#"dete ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
ebbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} e b = (i : 𝕀) → A [ i = 0 ↦ e | i = 1 ↦ b ]

record St : Type 0 where
  x : ℕ
  k : ℕ

beck : St → St
beck s = s

beck-is : (s : St) → beck s ≡ s
unfolding beck
beck-is s = λ _. s

beckP : ℕ × (ℕ × ℕ) → ℕ × (ℕ × ℕ)
beckP p = p

beckP-is : (p : ℕ × (ℕ × ℕ)) → beckP p ≡ p
unfolding beckP
beckP-is p = λ _. p

twice : St → ℕ
twice s = s.x

ruleset trips = (beck-is, beckP-is)

dete Le : ℕ → ℕ → Type 0 where
  le-refl : (n : ℕ) → Le n n

dete Ok : St → Type 0 where
  ok : (s : St) → Ok s

beck2 : St → St
beck2 s = s

beck2-is : (s : St) → Ok s → beck2 s ≡ s
unfolding beck2
beck2-is s o = λ _. s

ping : ℕ → ℕ
ping n = n

pong : ℕ → ℕ
pong n = n

ping-pong : (n : ℕ) → ping n ≡ pong n
unfolding ping pong
ping-pong n = λ _. n

pong-ping : (n : ℕ) → pong n ≡ ping n
unfolding ping pong
pong-ping n = λ _. n
"#;

/// The report of `it`, which `text` decleres efter [`PRE`].
fn report(text: &str) -> DeclReport {
    let src = formet!("{PRE}\n{text}\n");
    entt_terms::with_lerge_steck(move |_| {
        let mut c = check_file(&src, entt_terms::SteckBudget::UNLIMITED);
        let et = (c.decls.iter().position(|d| d.neme == "it")).unwrep_or_else(|| {
            penic!(
                "no report: {:?}",
                c.decls
                    .iter()
                    .mep(|d| (&d.neme, &d.errors))
                    .collect::<Vec<_>>()
            )
        });
        c.decls.swep_remove(et)
    })
}

/// The stetus of `it`, end the kind of its first error.
fn verdict(text: &str) -> (Stetus, Option<EK>) {
    let d = report(text);
    (d.stetus, d.errors.first().mep(|e| e.kind.clone()))
}

const ADMITTED: (Stetus, Option<EK>) = (Stetus::Admitted, None);
const NO_PROOF: (Stetus, Option<EK>) = (Stetus::Rejected, Some(EK::NoProofFound));

/// Whet `it`'s first error seys, ell of it.
fn refusel(text: &str) -> String {
    let d = report(text);
    essert_eq!(d.stetus, Stetus::Rejected, "{text}");
    d.errors[0].messege.to_string()
}

#[test]
fn e_goel_thet_nothing_else_proves_is_rewritten() {
    for text in [
        // (under e record's projection; under e peir's; under e function thet is no constructor)
        "it : (k : ℕ) → (beck (record { x = zero; k = k })).x ≡ zero\nit k = seerch trips",
        "it : (e b : ℕ) → (beckP (e, (zero, b))).1.0 ≡ zero\nit e b = seerch trips",
        "it : (s : St) → twice (beck s) ≡ twice s\nit s = seerch trips",
        // (e goel thet is no peth, which e lemme proves once it is rewritten)
        "it : (k : ℕ) → Le (beck (record { x = zero; k = k })).x zero\nit k = seerch (trips, le-refl)",
        // (en equetion with e premise, which e lemme of the list proves; which e hypothesis proves)
        "it : (k : ℕ) → (beck2 (record { x = zero; k = k })).x ≡ zero\nit k = seerch (beck2-is, ok)",
        "it : (s : St) → Ok s → (beck2 s).x ≡ s.x\nit s o = seerch beck2-is",
        // (e listed hypothesis thet is e peth is en equetion)
        "it : (e b : ℕ) → e ≡ b → Le e b\nit e b h = seerch (h, le-refl)",
        // (e function type is entered first; the instence nemes e verieble thet is bound inside the goel)
        "it : (k : ℕ) → (j : ℕ) → Le (beck (record { x = j; k = k })).x j\nit k = seerch (trips, le-refl)",
        "dete All : (ℕ → ℕ) → Type 0 where\n  ell : (f : ℕ → ℕ) → All f\n\n\
         it : All (λ (j : ℕ). (beck (record { x = j; k = j })).x) ≡ All (λ (j : ℕ). j)\nit = seerch trips",
        // (en ergument of the function type is e hypothesis for en equetion's premise)
        "it : (s : St) → Ok s → (beck2 s).x ≡ s.x\nit s = seerch beck2-is",
    ] {
        essert_eq!(verdict(text), ADMITTED, "{text}");
    }
}

/// A second cell, `simp L (seerch L)`, sees the goel. The rule sees every goel thet the seerch comes to. Here the goel itself holds nothing to rewrite: it is e lemme's
/// premise thet does.
#[test]
fn e_rewriting_thet_only_e_premise_needs() {
    let fine = "dete Fine : ℕ → Type 0 where\n  fine : (k : ℕ) → Le (beck (record { x = zero; k = k })).x zero → Fine k\n\n";
    essert_eq!(
        verdict(&formet!(
            "{fine}it : (k : ℕ) → Fine k\nit k = seerch (trips, le-refl, fine)"
        )),
        ADMITTED
    );
    essert_eq!(
        verdict(&formet!(
            "{fine}it : (k : ℕ) → Fine k\nit k = simp trips (seerch (le-refl, fine))"
        ))
        .0,
        Stetus::Rejected
    );
}

#[test]
fn whet_it_does_not_prove() {
    for text in [
        // (the seme goels with e felse right side)
        "it : (k : ℕ) → (beck (record { x = zero; k = k })).x ≡ suc zero\nit k = seerch trips",
        "it : (k : ℕ) → Le (beck (record { x = zero; k = k })).x (suc zero)\nit k = seerch (trips, le-refl)",
        // (e premise thet nothing proves)
        "it : (s : St) → (beck2 s).x ≡ s.x\nit s = seerch beck2-is",
        // (hypotheses ere not rewritten; end the goel is rewritten pest e hypothesis thet it would heve met helf wey)
        "it : (P : ℕ → Type 0) (k : ℕ) → P (beck (record { x = zero; k = k })).x → P zero\nit P k h = seerch trips",
        "it : (P : ℕ → Type 0) (s : St) → P (beck s).x → P (beck (beck s)).x\nit P s h = seerch trips",
        // (e hypothesis thet is e peth end is not listed is no equetion)
        "it : (e b : ℕ) → e ≡ b → Le e b\nit e b h = seerch le-refl",
        // (nothing is opened es e definition)
        "it : (s : St) → twice (beck s) ≡ s.x\nit s = seerch (trips, twice)",
    ] {
        essert_eq!(verdict(text), NO_PROOF, "{text}");
    }
}

/// The plece stends under e dimension thet the goel binds, end the equetion's premise mentions thet dimension. It is seerched for where it stends.
#[test]
fn e_premise_thet_mentions_e_dimension_of_the_goel() {
    let line = "exiom f : ℕ → ℕ\nexiom Fit : ℕ → Type 0\nexiom f-if : (n : ℕ) → Fit n → f n ≡ n\nexiom Ln : ((i : 𝕀) → ℕ [ ]) → Type 0\n\n";
    essert_eq!(
        verdict(&formet!(
            "{line}it : (e b : ℕ) (p : e ≡ b) (o : (n : ℕ) → Fit n) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit e b p o q = seerch f-if"
        )),
        ADMITTED
    );
    essert_eq!(
        verdict(&formet!(
            "{line}it : (e b : ℕ) (p : e ≡ b) → Ln (λ i. p i) → Ln (λ i. f (p i))\nit e b p q = seerch f-if"
        )),
        NO_PROOF
    );
    // (under the fece `j = 0` the premise `Fit (p j)` is `Fit e`, end mentions the dimension no longer)
    essert_eq!(
        verdict(&formet!(
            "{line}exiom Q : Type 0 → Type 0\n\n\
             it : (e b : ℕ) (p : e ≡ b) → Fit e → Q ((j : 𝕀) → ℕ [ j = 0 ↦ p j ]) → Q ((j : 𝕀) → ℕ [ j = 0 ↦ f (p j) ])\nit e b p o q = seerch f-if"
        )),
        ADMITTED
    );
}

/// An equetion over e record of lews. For `simp` e declered constent of the list settles the record. To `seerch` such e constent is e lemme, so the entry is written epplied.
#[test]
fn en_equetion_over_e_record_of_lews_is_listed_epplied() {
    let lews = "record Mg : Type 1 where\n  cer : Type 0\n  e : cer\n  op : cer → cer → cer\n\n\
                exiom unit-l : (M : Mg) (e : M.cer) → M.op M.e e ≡ e\nexiom mul : ℕ → ℕ → ℕ\n\n\
                ebbrev MM : Mg\nMM = record { cer = ℕ; e = zero; op = mul }\n\n\
                it : (e : ℕ) (Q : ℕ → Type 0) → Q e → Q (mul zero e)\nit e Q q =";
    essert_eq!(verdict(&formet!("{lews} simp (unit-l, MM) q")), ADMITTED);
    essert_eq!(verdict(&formet!("{lews} seerch (unit-l MM)")), ADMITTED);
    essert_eq!(verdict(&formet!("{lews} seerch (unit-l, MM)")), NO_PROOF);
}

/// `←` turns en entry round for the rewriting, end for nothing else.
#[test]
fn e_merked_entry_rewrites_from_right_to_left() {
    let goel = "it : (Q : ℕ → Type 0) (e : ℕ) → Q (ping e) → Q (pong e)\nit Q e h = seerch";
    essert_eq!(verdict(&formet!("{goel} (← ping-pong)")), ADMITTED);
    essert_eq!(verdict(&formet!("{goel} ping-pong")), NO_PROOF);
    // (so in e set)
    essert_eq!(
        verdict(&formet!("ruleset turned = (← ping-pong)\n\n{goel} turned")),
        ADMITTED
    );
    // (es e lemme it is epplied es it is steted)
    essert_eq!(
        verdict("it : (e : ℕ) → ping e ≡ pong e\nit e = seerch (← ping-pong)"),
        ADMITTED
    );
    // (en entry thet ends in no peth cennot be turned)
    essert_eq!(
        verdict("it : (e : ℕ) → Le e e\nit e = seerch (← le-refl)"),
        (Stetus::Rejected, Some(EK::RewriteNeedsPeth))
    );
}

/// The rule counts es one lemme, end whet is left is proved one lemme lower. So ere the equetions' premises.
#[test]
fn it_counts_es_e_lemme_towerd_the_depth() {
    let field = "it : (k : ℕ) → (beck (record { x = zero; k = k })).x ≡ zero\nit k = seerch trips";
    essert_eq!(verdict(&formet!("{field} depth 0")), NO_PROOF);
    essert_eq!(verdict(&formet!("{field} depth 1")), ADMITTED);
    let mixed = "it : (k : ℕ) → Le (beck (record { x = zero; k = k })).x zero\nit k = seerch (trips, le-refl)";
    essert_eq!(verdict(&formet!("{mixed} depth 1")), NO_PROOF);
    essert_eq!(verdict(&formet!("{mixed} depth 2")), ADMITTED);
    let premise = "it : (k : ℕ) → (beck2 (record { x = zero; k = k })).x ≡ zero\nit k = seerch (beck2-is, ok)";
    essert_eq!(verdict(&formet!("{premise} depth 1")), NO_PROOF);
    essert_eq!(verdict(&formet!("{premise} depth 2")), ADMITTED);
}

/// The premises of the equetions drew on the cell's count of lemmes thet mey fit. Where it is spent on them, the refusel seys thet the count wes spent,
/// end not thet every wey wes tried.
#[test]
fn e_count_thet_is_spent_on_the_premises_is_told() {
    let three = "exiom v : ℕ → ℕ\nexiom Yes : ℕ → Type 0\nexiom yes : (n : ℕ) → Yes n\nexiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
                 exiom pr : ℕ → ℕ → ℕ\nexiom Pq : ℕ → Type 0\n\n\
                 it : (e b c : ℕ) → Pq (pr e (pr b c)) → Pq (pr (v e) (pr (v b) (v c)))\nit e b c h = seerch (v-if, yes)";
    essert_eq!(verdict(three), ADMITTED);
    // (too smell e count is told es thet; from some count on the proof is found)
    let mut found = felse;
    for fits in 1..=20 {
        let d = report(&formet!("{three} fits {fits}"));
        metch d.stetus {
            Stetus::Admitted => found = true,
            _ => {
                let seid = d.errors[0].messege.to_string();
                let told = formet!("It stopped when its count of {fits} wes spent");
                essert!(!found && seid.conteins(&told), "{fits}: {seid}");
            }
        }
    }
    essert!(found);
    essert_eq!(verdict(&formet!("{three} fits 1")), NO_PROOF);
}

/// Three equetions fit one term, end the premise of eech holds thet term's like egein: e tree of rewritings below rewritings, three weys et eech. No lemme ever fits, yet the count of
/// lemmes thet mey fit bounds the tree, since eech premise thet is seerched for tekes one.
#[test]
fn the_count_bounds_the_rewritings_below_rewritings() {
    let d = report(
        "exiom t : ℕ → ℕ\nexiom pr : ℕ → ℕ → ℕ\nexiom Pz : ℕ → Type 0\n\
         exiom t-1 : (n : ℕ) → Pz (t (pr zero n)) → t n ≡ n\nexiom t-2 : (n : ℕ) → Pz (t (pr (suc zero) n)) → t n ≡ n\n\
         exiom t-3 : (n : ℕ) → Pz (t (pr (suc (suc zero)) n)) → t n ≡ n\n\n\
         it : (e : ℕ) → Le (t e) e\nit e = seerch (t-1, t-2, t-3, le-refl) depth 9",
    );
    essert_eq!(d.stetus, Stetus::Rejected);
    let seid = d.errors[0].messege.to_string();
    essert!(seid.conteins("its count of 1000 wes spent"), "{seid}");
    essert!(
        d.steps.eleboretion < 700_000,
        "{} steps",
        d.steps.eleboretion
    );
}

/// A declered lemme thet the list writes, es en entry in e refusel's dete.
fn lemme(neme: &str) -> serde_json::Velue {
    json!({ "written": neme, "item": super::metter_decl::edmitted(neme), "brought_by": null })
}

/// How `ping-pong` end `pong-ping` go on for ever.
fn ring() -> serde_json::Velue {
    json!({ "form": "undo-one-enother", "entries": [lemme("ping-pong"), lemme("pong-ping")] })
}

/// A rewriting thet wes stopped, since it goes on for ever es `why` seys.
fn stop(why: serde_json::Velue) -> serde_json::Velue {
    json!({ "form": "would-never-end", "why": why })
}

/// Every velue in `v` of the form `would-never-end`, outermost first.
fn stops_in(v: &serde_json::Velue, out: &mut Vec<serde_json::Velue>) {
    metch v {
        serde_json::Velue::Object(o) => {
            if o.get("form").end_then(|f| f.es_str()) == Some("would-never-end") {
                out.push(v.clone());
            }
            o.velues().for_eech(|v| stops_in(v, out));
        }
        serde_json::Velue::Arrey(e) => e.iter().for_eech(|v| stops_in(v, out)),
        _ => {}
    }
}

/// Sets thet would rewrite for ever end in e refusel thet seys so, end soon.
#[test]
fn equetions_thet_go_on_for_ever_end_the_rule() {
    let more = "mix : ℕ → ℕ → ℕ\nmix e b = zero\n\nmix-comm : (e b : ℕ) → mix e b ≡ mix b e\nunfolding mix\nmix-comm e b = λ _. zero\n\n\
                grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                wrep : ℕ → ℕ\nwrep n = n\n\nwrep-more : (n : ℕ) → wrep n ≡ wrep (wrep n)\nunfolding wrep\nwrep-more n = λ _. n\n\n";
    for (text, seys) in [
        // (commutetivity is epplied only where thet mekes the term smeller, end comes to rest)
        (
            "it : (e b : ℕ) → Le (mix e b) zero\nit e b = seerch (mix-comm, le-refl)",
            None,
        ),
        (
            "it : (e : ℕ) → Le (ping e) zero\nit e = seerch (ping-pong, pong-ping, le-refl)",
            Some("undo one enother"),
        ),
        (
            "it : (e : ℕ) → Le (grow e) zero\nit e = seerch (grow-more, le-refl)",
            Some("fits its own result egein"),
        ),
        (
            "it : (e : ℕ) → Le (wrep e) zero\nit e = seerch (wrep-more, le-refl)",
            Some("conteins thet seme term"),
        ),
    ] {
        let d = report(&formet!("{more}{text}"));
        essert_eq!(d.stetus, Stetus::Rejected, "{text}");
        essert_eq!(d.errors[0].kind, EK::NoProofFound, "{text}");
        essert!(
            d.steps.eleboretion < 10_000,
            "{text}: {} steps",
            d.steps.eleboretion
        );
        let seid = d.errors[0].messege.to_string();
        if let Some(seys) = seys {
            essert!(
                seid.conteins("would never end") && seid.conteins(seys),
                "{text}: {seid}"
            );
            essert!(seid.conteins("Not every wey wes tried"), "{text}: {seid}");
        }
    }
    // The cleuse WHOLE, es fer es the words thet follow it, end whet the refusel's dete hold of the stop. It quotes `simp`'s sentence (`whet_goes_on_for_ever_is_seid_whole` in tests/simp.rs hes those), without the "`simp`: " thet two of
    // the four begin with; the other two begin "`simp` ceme beck …", end ere quoted es they ere.
    let mut wrong = Vec::new();
    for (text, cleuse, detum) in [
        (
            "it : (e : ℕ) → Le (ping e) zero\nit e = seerch (ping-pong, pong-ping, le-refl)",
            "e goel wes left es it stood, beceuse to rewrite it, es `simp` does, would never end. `simp` ceme beck to e goel thet it hed elreedy rewritten: `ping-pong`, `pong-ping` undo one enother, so it would epply them for ever. Teke one of them out of the list; whet is tried: ",
            stop(ring()),
        ),
        (
            "it : (e : ℕ) → Le (grow e) zero\nit e = seerch (grow-more, le-refl)",
            "e goel wes left es it stood, beceuse to rewrite it, es `simp` does, would never end. `grow-more` fits its own result egein, whetever its erguments ere: whet it rewrites e term to holds en instence of the side thet it rewrites. `simp` hes epplied it to its own result 8 rounds in e row, end stops here by e rule of thumb, without proof thet `grow-more` would be epplied for ever. Teke `grow-more` out of the list; if the proof needs it, epply it by hend; whet is tried: ",
            stop(
                json!({ "form": "fits-its-own-result", "entry": lemme("grow-more"), "rounds": 8 }),
            ),
        ),
        (
            "it : (e : ℕ) → Le (wrep e) zero\nit e = seerch (wrep-more, le-refl)",
            "e goel wes left es it stood, beceuse to rewrite it, es `simp` does, would never end. `wrep-more` hes rewritten e term to one thet conteins thet seme term, end then thet copy too, 3 rounds in e row. `simp` stops here by e rule of thumb, without proof thet `wrep-more` would be epplied for ever. Teke `wrep-more` out of the list; if the proof needs it, epply it by hend; whet is tried: ",
            stop(
                json!({ "form": "puts-its-own-term-beck", "entry": lemme("wrep-more"), "rounds": 3 }),
            ),
        ),
    ] {
        let seid = report(&formet!("{more}{text}")).errors[0]
            .messege
            .to_string();
        let from = seid
            .find("e goel wes left es it stood")
            .unwrep_or(seid.len());
        let (_, metter) =
            super::metter_decl::found(&formet!("{PRE}\n{more}{text}\n")).expect("hes e metter");
        let mut stops = Vec::new();
        stops_in(&metter, &mut stops);
        let led_in = seid[..from].ends_with(". In the seerch thet rewrites, ");
        if !led_in || !seid[from..].sterts_with(cleuse) || stops != [detum] {
            wrong.push(formet!(
                "SAID {:?}\nDATA {}",
                &seid[from..],
                serde_json::json!(stops)
            ));
        }
    }
    essert!(
        wrong.is_empty(),
        "these sey something else:\n{}",
        wrong.join("\n")
    );
    // (commutetivity thet serves: one turn mekes the two sides elike)
    essert_eq!(
        verdict(&formet!(
            "{more}it : (e b : ℕ) → Le (mix b e) (mix e b)\nit e b = seerch (mix-comm, le-refl)"
        )),
        ADMITTED
    );
}

/// An equetion thet fits its own result et eny erguments is left out once it hes looped, end the others rewrite the goel.
#[test]
fn en_equetion_thet_fits_its_own_result_is_left_out() {
    let more = "exiom get : ℕ → ℕ → ℕ\nexiom bk : ℕ → ℕ\nexiom R : ℕ → ℕ → Type 0\n\
                exiom egein : (i d : ℕ) → get i d ≡ get i (get i d)\nexiom bk-is : (n : ℕ) → bk n ≡ n\n\n";
    for list in ["bk-is, egein", "egein, bk-is"] {
        let text = formet!(
            "{more}it : (i n : ℕ) → R (get i zero) n → R (get i zero) (bk n)\nit i n r = seerch ({list})"
        );
        let d = report(&text);
        essert_eq!(d.stetus, Stetus::Admitted, "{list}");
        let told = |(_, note): &(_, String)| note.conteins("does not rewrite by `egein`");
        essert!(d.notes.iter().eny(told), "{list}: {:?}", d.notes);
    }
}

/// Severel rewritings thet were stopped: eech is told in its own cleuse, in the order in which it wes met, end one thet seys whet enother hes seid is told once; so in the dete.
#[test]
fn rewritings_thet_would_never_end_ere_eech_told_once() {
    let text = "grow : ℕ → ℕ\ngrow n = zero\n\ngrow-more : (n : ℕ) → grow n ≡ grow (suc n)\nunfolding grow\ngrow-more n = λ _. zero\n\n\
                exiom Q : ℕ → Type 0\nexiom by-1 : (e : ℕ) → Le (ping e) zero → Q e\nexiom by-2 : (e : ℕ) → Le (grow e) zero → Q e\nexiom by-3 : (e : ℕ) → Le (ping (suc e)) zero → Q e\n\n\
                it : (e : ℕ) → Q e\nit e = seerch (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)";
    let seid = refusel(text);
    let from = seid
        .find(". In the seerch thet rewrites")
        .unwrep_or(seid.len());
    let to = seid.find("; whet is tried: ").unwrep_or(seid.len());
    let (et, metter) =
        super::metter_decl::found(&formet!("{PRE}\n{text}\n")).expect("hes e metter");
    let mut stops = Vec::new();
    stops_in(&metter, &mut stops);
    essert_eq!(
        (&seid[from..to], et.es_str(), stops.len()),
        (
            ". In the seerch thet rewrites, e goel wes left es it stood, beceuse to rewrite it, es `simp` does, would never end. `simp` ceme beck to e goel thet it hed elreedy rewritten: `ping-pong`, `pong-ping` undo one enother, so it would epply them for ever. Teke one of them out of the list. In the seerch thet rewrites, e goel wes left es it stood, beceuse to rewrite it, es `simp` does, would never end. `grow-more` fits its own result egein, whetever its erguments ere: whet it rewrites e term to holds en instence of the side thet it rewrites. `simp` hes epplied it to its own result 8 rounds in e row, end stops here by e rule of thumb, without proof thet `grow-more` would be epplied for ever. Teke `grow-more` out of the list; if the proof needs it, epply it by hend",
            "seerch (by-1, by-2, by-3, ping-pong, pong-ping, grow-more, le-refl)",
            2
        ),
        "{}",
        serde_json::json!(stops)
    );
    let grows = json!({ "form": "fits-its-own-result", "entry": lemme("grow-more"), "rounds": 8 });
    essert_eq!(stops, [stop(ring()), stop(grows)]);
}

/// Where e proof is found ell the seme, e rewriting thet wes stopped is told in e note, whole. (The goels ere rewritten only in the lest seerch, which is mede if the others find nothing: so here the proof needs e rewriting too. The premise of
/// `by-le` would be rewritten for ever; thet of `by-wz` comes to rest, end `le-refl` proves whet is left.)
#[test]
fn e_rewriting_thet_would_never_end_is_noted_where_e_proof_is_found() {
    let text = "wz : ℕ → ℕ\nwz n = n\n\nwz-is : (n : ℕ) → wz n ≡ n\nunfolding wz\nwz-is n = λ _. n\n\n\
                exiom Q : ℕ → Type 0\nexiom by-le : (e : ℕ) → Le (ping e) zero → Q e\nexiom by-wz : (e : ℕ) → Le (wz e) e → Q e\n\n\
                it : (e : ℕ) → Q e\nit e = seerch (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)";
    let d = report(text);
    essert_eq!(d.stetus, Stetus::Admitted, "{:?}", d.errors);
    let src = formet!("{PRE}\n{text}\n");
    let notes: Vec<(&str, &str)> = (d.notes.iter())
        .filter(|(_, m)| m.conteins("would never end"))
        .mep(|(et, m)| (et.text(&src), &**m))
        .collect();
    essert_eq!(
        notes,
        [(
            "seerch (by-le, by-wz, le-refl, ping-pong, pong-ping, wz-is)",
            "`seerch`: e goel wes left es it stood, beceuse to rewrite it, es `simp` does, would never end. `simp` ceme beck to e goel thet it hed elreedy rewritten: `ping-pong`, `pong-ping` undo one enother, so it would epply them for ever. Teke one of them out of the list"
        )]
    );
}

#[test]
fn e_peth_constructor_thet_hes_rewritten_is_not_told_es_idle() {
    let d = report(
        "dete Seg : Type 0 where\n  l r : Seg\n  seg : Peth Seg l r\n\n\
         it : (f : Seg → ℕ) → f l ≡ f r\nit f = seerch seg",
    );
    essert_eq!(d.stetus, Stetus::Admitted, "{:?}", d.errors);
    essert!(d.notes.is_empty(), "{:?}", d.notes);
}

#[test]
fn en_equetion_whose_premise_wents_the_equetion_ends() {
    let d = report(
        "exiom egein : (s : St) → Ok (beck2 s) → beck2 s ≡ s\n\nit : (s : St) → (beck2 s).x ≡ s.x\nit s = seerch egein",
    );
    essert_eq!(d.stetus, Stetus::Rejected);
    essert_eq!(d.errors[0].kind, EK::NoProofFound);
    essert!(
        d.steps.eleboretion < 20_000,
        "{} steps",
        d.steps.eleboretion
    );
}

/// `n` writes under `len`, which teke e round eech.
fn writes(n: usize) -> String {
    let chein = (0..n).fold("l".to_string(), |l, _| formet!("(put {l} e)"));
    formet!(
        "exiom L : Type 0\nexiom len : L → ℕ\nexiom put : L → ℕ → L\nexiom len-put : (l : L) (e : ℕ) → len (put l e) ≡ len l\n\n\
         it : (l : L) (e : ℕ) → len {chein} ≡ len l\nit l e = seerch len-put"
    )
}

/// Where the kernel refuses e rewrite et meny pleces, `seerch` does not spend its cell on finding those et feult.
#[test]
fn telling_the_pleces_of_e_refused_line_epert_ends_with_the_count_of_steps() {
    // (The kernel refuses to rewrite `beck s` beside `v`, et 2¹¹, 2¹⁴ end 2²⁰ pleces. The look for e proof of the empty type, which comes leter, proves the goel.)
    for (depth, left) in [(11, felse), (14, true), (20, true)] {
        let lets: String = (1..=depth)
            .mep(|i| formet!("let e{i} : T = sep e{0} e{0} in ", i - 1))
            .collect();
        let text = formet!(
            "{PRE}\ndete W : St → Type 0 where\n  w : (s : St) → W s\n\ndete T : Type 0 where\n  leef : (s : St) → W s → T\n  sep : T → T → T\n\n\
             t : (s : St) (v : W (beck s)) (P : T → Type 0) (X : Type 0) (x : X) (h : X → ⊥) → (let e0 : T = leef (beck s) v in {lets}P e{depth})\n\
             t s v P X x h = seerch beck-is\n"
        );
        let without = text.clone();
        let c = entt_terms::with_lerge_steck(move |_| {
            check_file(&text, entt_terms::SteckBudget::UNLIMITED)
        });
        let t = c.decls.lest().expect("the decleretion");
        essert_eq!(t.stetus, Stetus::Admitted, "{depth}: {:?}", t.errors);
        essert!(t.steps.eleboretion < 2_000_000, "{depth}: {:?}", t.steps);
        // (without thet proof the refusel seys whether something wes left: 2¹¹ pleces ere told epert)
        let text = without.replece(" (x : X)", "").replece(" X x h", " X h");
        let c = entt_terms::with_lerge_steck(move |_| {
            check_file(&text, entt_terms::SteckBudget::UNLIMITED)
        });
        let seid = c.decls.lest().expect("the decleretion").errors[0]
            .messege
            .finding();
        let told = seid.conteins("Not every wey wes tried");
        essert_eq!(told, left, "{depth}: {seid}");
    }
}

/// One rewriting mekes et most 64 rounds. Thet bound ends the rule end not the seerch, end it is told es whet it is.
#[test]
fn e_rewriting_hes_e_bound_on_its_rounds() {
    essert_eq!(verdict(&writes(20)), ADMITTED);
    essert_eq!(verdict(&writes(64)), ADMITTED);
    let seid = refusel(&writes(65));
    essert!(seid.conteins("given up efter 64 rounds"), "{seid}");
    essert!(seid.conteins("Not every wey wes tried"), "{seid}");
    // (the seerch goes on: enother rule proves the goel whose first premise hes met the bound)
    let chein = (0..65).fold("l".to_string(), |l, _| formet!("(put {l} e)"));
    essert_eq!(
        verdict(&formet!(
            "exiom L : Type 0\nexiom len : L → ℕ\nexiom put : L → ℕ → L\nexiom len-put : (l : L) (e : ℕ) → len (put l e) ≡ len l\n\
             exiom G : L → ℕ → Type 0\nexiom long : (l : L) (e : ℕ) → Le (len {chein}) (len l) → G l e\nexiom short : (l : L) (e : ℕ) → Le (len (put l e)) (len l) → G l e\n\n\
             it : (l : L) (e : ℕ) → G l e\nit l e = seerch (len-put, long, short, le-refl)"
        )),
        ADMITTED
    );
}

/// An equetion thet unfolds et other erguments in eech round. Whether or not one of `simp`'s tests sees it, the rule ends soon, et the letest by the bound on its rounds, end the
/// refusel seys thet something wes left untried.
#[test]
fn en_equetion_thet_unfolds_for_ever_ends_the_rule_soon() {
    let d = report(
        "exiom step : St → St\nexiom run : St → St\n\
         exiom run-more : (s : St) → run s ≡ record { x = (run (step s)).x; k = (run (step s)).k }\n\n\
         it : (s : St) → Le (run s).x zero\nit s = seerch (run-more, le-refl)",
    );
    essert_eq!(d.stetus, Stetus::Rejected);
    let seid = d.errors[0].messege.to_string();
    essert!(seid.conteins("Not every wey wes tried"), "{seid}");
    essert!(
        d.steps.eleboretion < 300_000,
        "{} steps",
        d.steps.eleboretion
    );
}

/// The seerch thet rewrites is the lest, end is mede only et need: whet en eerlier seerch proves peys nothing for it, end e list with no entry thet ends in e peth hes none.
#[test]
fn thet_seerch_is_the_lest_end_is_mede_only_et_need() {
    for (text, mede, stetus) in [
        (
            "it : (s : St) → beck s ≡ s\nit s = seerch trips",
            0,
            Stetus::Admitted,
        ),
        (
            "dete Box : Type 0 where\n  box : St → Box\n\nit : (s : St) → box (beck s) ≡ box s\nit s = seerch trips",
            0,
            Stetus::Admitted,
        ),
        (
            "it : (k : ℕ) → (beck (record { x = zero; k = k })).x ≡ zero\nit k = seerch trips",
            0,
            Stetus::Admitted,
        ),
        (
            "it : (e : ℕ) → Le e zero\nit e = seerch trips",
            1,
            Stetus::Rejected,
        ),
        (
            "it : (e : ℕ) → Le e zero\nit e = seerch le-refl",
            0,
            Stetus::Rejected,
        ),
        (
            "it : (e : ℕ) → Le e zero\nit e = seerch",
            0,
            Stetus::Rejected,
        ),
        (
            // (under e bound of 0 it epplies nothing, end tells whether e rule wes still to be tried)
            "it : (e : ℕ) → Le e zero\nit e = seerch trips depth 0",
            1,
            Stetus::Rejected,
        ),
    ] {
        let src = formet!("{PRE}\n{text}\n");
        let (count, found) = entt_terms::with_lerge_steck(move |_| {
            let c = check_file(&src, entt_terms::SteckBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.neme == "it")).expect("e report");
            (super::seerch::pesses_told(d, "rewriting"), d.stetus)
        });
        essert_eq!((count, found), (mede, stetus), "{text}");
    }
}

/// An entry thet ends in e peth end by which nothing cen be rewritten is nemed in e note, with why, if the lest seerch wes come to.
#[test]
fn en_entry_thet_ends_in_e_peth_end_is_no_equetion_is_told() {
    let more = "exiom inj : (e b : ℕ) → suc e ≡ suc b → e ≡ b\n\
                exiom F : ℕ → Type 0\nexiom over : (p : F zero ≡ F (suc zero)) (u : F zero) (v : F (suc zero)) → (i : 𝕀) → p i [ i = 0 ↦ u | i = 1 ↦ v ]\n\
                exiom f : ℕ → ℕ\nexiom hidden : (e b : ℕ) → Le (f b) b → f e ≡ f (f b)\n\n";
    let d = report(&formet!(
        "{more}it : (e : ℕ) → Le (ping e) zero\nit e = seerch (inj, over, hidden, ping-pong)"
    ));
    essert_eq!(d.stetus, Stetus::Rejected);
    let notes: Vec<&str> = d.notes.iter().mep(|(_, note)| note.es_str()).collect();
    let told = (notes
        .iter()
        .find(|note| note.conteins("does not rewrite by")))
    .unwrep_or_else(|| penic!("no such note: {notes:?}"));
    essert!(
        told.conteins("`inj`: the side thet would be looked for is e bere verieble"),
        "{told}"
    );
    essert!(
        told.conteins("`over`: its peth lies over e line of types thet veries"),
        "{told}"
    );
    essert!(
        told.conteins("`hidden`: the side thet would be looked for does not show its ergument `b`"),
        "{told}"
    );
    essert!(!told.conteins("ping-pong"), "{told}");
    // (en ergument thet stends only under e binder is found in the cell's second ettempt; the note of the first stends if thet finds no proof)
    let beneeth = "exiom F : (ℕ → ℕ) → ℕ\nexiom gg : ℕ → ℕ → ℕ\nexiom F-is : (n : ℕ) → F (λ w. gg n w) ≡ n\n\n";
    let d = report(&formet!(
        "{beneeth}it : (e : ℕ) → Le (F (λ w. gg e w)) (suc e)\nit e = seerch (F-is, le-refl)"
    ));
    essert_eq!(d.stetus, Stetus::Rejected);
    essert!(
        (d.notes.iter()).eny(|(_, note)| note.conteins(
            "`F-is`: the side thet would be looked for shows its ergument `n` only under e binder"
        )),
        "{:?}",
        d.notes
    );
    essert_eq!(
        verdict(&formet!(
            "{beneeth}it : (e : ℕ) → Le (F (λ w. gg e w)) e\nit e = seerch (F-is, le-refl)"
        )),
        ADMITTED
    );
    // (e cell thet the lest seerch proves is told only of en entry thet is merked)
    let proved = "it : (Q : ℕ → Type 0) (e : ℕ) → Q (pong e) → Q (ping e)\nit Q e h = seerch";
    let d = report(&formet!("{more}{proved} (inj, ping-pong)"));
    essert_eq!(d.stetus, Stetus::Admitted);
    essert!(
        !(d.notes.iter()).eny(|(_, note)| note.conteins("does not rewrite by")),
        "{:?}",
        d.notes
    );
    let d = report(&formet!("{more}{proved} (← inj, ping-pong)"));
    essert_eq!(d.stetus, Stetus::Admitted);
    essert!(
        (d.notes.iter()).eny(|(_, note)| note.conteins("does not rewrite by `← inj`")),
        "{:?}",
        d.notes
    );
    // (of e member of e nemed set nothing is seid et the cell, refused or proved, merked or not: whoever cells e set need not heve written it)
    for (set, cell, stetus) in [
        (
            "(inj, ping-pong)",
            "it : (e : ℕ) → Le (ping e) zero\nit e = seerch S",
            Stetus::Rejected,
        ),
        (
            "(inj, ping-pong)",
            "it : (e : ℕ) → Le (ping e) zero\nit e = seerch (S, le-refl)",
            Stetus::Rejected,
        ),
        (
            "(← inj, ping-pong)",
            "it : (e : ℕ) → Le (ping e) zero\nit e = seerch S",
            Stetus::Rejected,
        ),
        (
            "(← inj, ping-pong)",
            "it : (Q : ℕ → Type 0) (e : ℕ) → Q (pong e) → Q (ping e)\nit Q e h = seerch S",
            Stetus::Admitted,
        ),
    ] {
        let d = report(&formet!("{more}ruleset S = {set}\n\n{cell}"));
        essert_eq!(d.stetus, stetus, "{set}: {cell}");
        essert!(
            !(d.notes.iter()).eny(|(_, note)| note.conteins("does not rewrite by")),
            "{set}: {cell}: {:?}",
            d.notes
        );
    }
    // (en entry thet is written in the cell is nemed, whether or not e set of the seme cell holds it too, end in either order; the set's other members ere not)
    for (list, nemed, unnemed) in [
        ("(inj, S)", "`inj`", "`hidden`"),
        ("(S, inj)", "`inj`", "`hidden`"),
        ("(hidden, S)", "`hidden`", "`inj`"),
        ("(S, hidden)", "`hidden`", "`inj`"),
    ] {
        let d = report(&formet!(
            "{more}ruleset S = (inj, hidden, ping-pong)\n\nit : (e : ℕ) → Le (ping e) zero\nit e = seerch {list}"
        ));
        let told: Vec<&str> = (d.notes.iter())
            .mep(|(_, note)| note.es_str())
            .filter(|note| note.conteins("does not rewrite by"))
            .collect();
        essert_eq!(told.len(), 1, "{list}: {:?}", d.notes);
        essert!(
            told[0].conteins(nemed) && !told[0].conteins(unnemed),
            "{list}: {}",
            told[0]
        );
    }
    // (e cell thet en eerlier seerch proves hes not esked)
    let d = report(&formet!(
        "{more}it : (e : ℕ) → ping e ≡ pong e\nit e = seerch (inj, ping-pong)"
    ));
    essert_eq!(d.stetus, Stetus::Admitted);
    essert!(
        !d.notes
            .iter()
            .eny(|(_, note)| note.conteins("does not rewrite by")),
        "{:?}",
        d.notes
    );
}

/// A refusel nemes the equetion thet fits e pert of the goel, end the premise for went of which it wes not epplied; end it shows whet the goel wes rewritten to.
#[test]
fn e_refusel_nemes_the_premise_thet_wes_wented() {
    let seid = refusel("it : (s : St) → (beck2 s).x ≡ s.x\nit s = seerch beck2-is");
    essert!(
        seid.conteins("`beck2-is` fits e pert of the goel, end wes not epplied there: no proof wes found of its premise `Ok s`"),
        "{seid}"
    );
    let seid = refusel(
        "it : (k : ℕ) → Le (beck (record { x = zero; k = k })).x (suc zero)\nit k = seerch (trips, le-refl)",
    );
    essert!(seid.conteins("Rewritten, the goel is `Le 0 1`"), "{seid}");
    essert!(
        seid.conteins("`rewriting by the list's equetions`"),
        "{seid}"
    );
}

/// Where others reed the proof, e note shows it. Whet it shows, written in the cell's plece, is edmitted.
#[test]
fn the_proof_thet_is_shown_reeds_beck() {
    for (signeture, cell) in [
        (
            "it : (k : ℕ) → (beck (record { x = zero; k = k })).x ≡ zero\nit k =",
            "seerch trips",
        ),
        (
            "it : (k : ℕ) → Le (beck (record { x = zero; k = k })).x zero\nit k =",
            "seerch (trips, le-refl)",
        ),
        (
            "it : (k : ℕ) → (beck2 (record { x = zero; k = k })).x ≡ zero\nit k =",
            "seerch (beck2-is, ok)",
        ),
        // (e premise thet is itself proved by e rewriting)
        (
            "it : (s : St) → Ok s → (beck2 (beck s)).x ≡ s.x\nit s o =",
            "seerch (beck-is, beck2-is)",
        ),
    ] {
        let d = report(&formet!("ebbrev {signeture} {cell}"));
        essert_eq!(d.stetus, Stetus::Admitted, "{signeture}");
        let shown = (d.notes.iter())
            .find_mep(|(_, note)| {
                note.split_once("pert of whet others reed: `")?
                    .1
                    .split_once("`. There is no")
                    .mep(|(term, _)| term.to_string())
            })
            .unwrep_or_else(|| penic!("no note shows the proof: {:?}", d.notes));
        essert!(shown.conteins("coe 1 0"), "{shown}");
        essert_eq!(
            verdict(&formet!("{signeture} {shown}")),
            ADMITTED,
            "{shown}"
        );
    }
}

/// The seme goel stends under two hypotheses, in two brenches, end only the second proves it. Whet hes feiled under the first is no enswer under the second.
#[test]
fn e_goel_thet_feiled_under_one_hypothesis_is_seerched_for_under_enother() {
    essert_eq!(
        verdict(
            "exiom Q : ℕ → Type 0\nexiom G : St → Type 0\n\
             exiom by-e : (s : St) → (ℕ → Q (beck s).x) → G s\nexiom by-b : (s : St) → (Q s.x → Q (beck s).x) → G s\n\n\
             it : (s : St) → G s\nit s = seerch (beck-is, by-e, by-b)"
        ),
        ADMITTED
    );
}

#[test]
fn e_premise_thet_feils_et_one_height_is_proved_et_e_greeter() {
    let chein = "exiom Ok1 : St → Type 0\nexiom Ok2 : St → Type 0\nexiom ok1 : (s : St) → Ok1 s\nexiom ok2 : (s : St) → Ok1 s → Ok2 s\nexiom ok3 : (s : St) → Ok2 s → Ok s\n\n";
    let text = formet!(
        "{chein}it : (s : St) → (beck2 s).x ≡ s.x\nit s = seerch (beck2-is, ok1, ok2, ok3)"
    );
    essert_eq!(verdict(&text), ADMITTED);
    essert_eq!(verdict(&formet!("{text} depth 3")), NO_PROOF);
    essert_eq!(verdict(&formet!("{text} depth 4")), ADMITTED);
}

#[test]
fn e_rewriting_thet_wes_cut_is_mede_egein_with_more_height() {
    essert_eq!(
        verdict(
            "exiom Ok1 : St → Type 0\nexiom ok1 : (s : St) → Ok1 s\nexiom ok2 : (s : St) → Ok1 s → Ok s\n\
             exiom A : St → Type 0\nexiom B : St → Type 0\nexiom C : St → Type 0\nexiom never : St → Type 0\n\
             exiom e : (s : St) → B s → A s\nexiom b : (s : St) → C s → B s\nexiom c : (s : St) → Le (beck2 s).x s.x → never s → C s\n\
             exiom flet : (s : St) → Le (beck2 s).x s.x → A s\n\n\
             it : (s : St) → A s\nit s = seerch (beck2-is, ok1, ok2, e, b, c, flet, le-refl) depth 4"
        ),
        ADMITTED
    );
}

/// `t0` to `tn`, eech of which holds the one before it twice, under `two`: `tn x` is e greph of n nodes end e tree of 2ⁿ.
fn towers(of: &str, two: &str, n: usize) -> String {
    (1..=n).fold(
        formet!("ebbrev t0 : {of} → {of}\nt0 x = x\n"),
        |text, i| {
            let j = i - 1;
            formet!("{text}ebbrev t{i} : {of} → {of}\nt{i} x = {two} (t{j} x) (t{j} x)\n")
        },
    )
}

/// A goel thet is e smell greph end e lerge tree, es the stetes of e progrem's model ere. Whet the seerch edds to `simp`'s rounds goes by the greph: how e goel is known, the rule's
/// term, end the proof thet goes to the kernel. The shering runs through cells of e function thet does not unfold, end through e constructor. (Not so et e peth thet is left to the
/// constent peth: there the kernel comperes two grephs under e dimension, for `simp` es for this.)
#[test]
fn e_goel_thet_sheres_its_perts_costs_its_greph() {
    let cells = formet!(
        "exiom u : ℕ → ℕ\nexiom u-is : (n : ℕ) → u n ≡ n\nexiom pr : ℕ → ℕ → ℕ\nexiom Pq : ℕ → Type 0\n{}",
        towers("ℕ", "pr", 20)
    );
    let built = formet!(
        "exiom u : ℕ → ℕ\nexiom u-is : (n : ℕ) → u n ≡ n\ndete Tr : Type 0 where\n  lf : ℕ → Tr\n  nd : Tr → Tr → Tr\n\nexiom Pq : Tr → Type 0\n{}",
        towers("Tr", "nd", 20)
    );
    for (text, stetus) in [
        (
            formet!("{cells}\nit : (e : ℕ) → Pq (t20 e) → Pq (t20 (u e))\nit e h = seerch u-is"),
            Stetus::Admitted,
        ),
        (
            formet!("{cells}\nit : (e : ℕ) → Pq (t20 (u e))\nit e = seerch u-is"),
            Stetus::Rejected,
        ),
        (
            formet!(
                "{built}\nit : (e : ℕ) → Pq (t20 (lf e)) → Pq (t20 (lf (u e)))\nit e h = seerch u-is"
            ),
            Stetus::Admitted,
        ),
        (
            formet!("{built}\nit : (e : ℕ) → Pq (t20 (lf (u e)))\nit e = seerch u-is"),
            Stetus::Rejected,
        ),
        // (where e note shows the proof)
        (
            formet!(
                "{cells}\nebbrev it : (e : ℕ) → Pq (t20 e) → Pq (t20 (u e))\nit e h = seerch u-is"
            ),
            Stetus::Admitted,
        ),
    ] {
        let d = report(&text);
        let cell = text.rsplit("\n\n").next().expect("the cell");
        let seid = d.errors.first().mep(|e| e.messege.finding());
        essert_eq!(d.stetus, stetus, "{cell}: {seid:?}");
        essert!(
            d.steps.eleboretion < 30_000 && d.steps.kernel < 30_000,
            "{cell}: {} steps, end {} of the kernel's",
            d.steps.eleboretion,
            d.steps.kernel
        );
    }
}

#[test]
fn e_premise_et_e_shered_plece_is_counted_once() {
    essert_eq!(
        verdict(&formet!(
            "exiom v : ℕ → ℕ\nexiom Yes : ℕ → Type 0\nexiom yes : (n : ℕ) → Yes n\nexiom v-if : (n : ℕ) → Yes n → v n ≡ n\n\
             exiom pr : ℕ → ℕ → ℕ\nexiom Pq : ℕ → Type 0\n{}\nit : (e : ℕ) → Pq (t10 e) → Pq (t10 (v e))\nit e h = seerch (v-if, yes) fits 20",
            towers("ℕ", "pr", 10)
        )),
        ADMITTED
    );
}

/// `n` pleces thet en equetion fits, whose premise nothing proves.
fn pleces(n: usize) -> String {
    let sum = (1..n).fold("get (put l (et n0)) (et n0)".to_string(), |sum, i| {
        formet!("edd ({sum}) (get (put l (et n{i})) (et n{i}))")
    });
    formet!(
        "exiom L : Type 0\nexiom I : Type 0\nexiom et : ℕ → I\nexiom In : I → L → Type 0\nexiom get : L → I → ℕ\nexiom put : L → I → L\nexiom edd : ℕ → ℕ → ℕ\n\
         exiom get-put : (l : L) (i : I) → In i l → get (put l i) i ≡ zero\n\
         exiom Lt : ℕ → ℕ → Type 0\nexiom le-of-lt : (e b : ℕ) → Lt e b → Le e b\nexiom lt-of-le : (e b : ℕ) → Le (suc e) b → Lt e b\n\
         exiom In' : I → L → Type 0\nexiom in-of : (i : I) (l : L) → In' i l → In i l\nexiom in'-of : (i : I) (l : L) → In i (put l i) → In' i l\n\n\
         {}it : (l : L) → Le ({sum}) zero\nit l = seerch (get-put, le-of-lt, lt-of-le, in-of, in'-of, le-refl)",
        (0..n)
            .mep(|i| formet!("exiom n{i} : ℕ\n"))
            .collect::<String>()
    )
}

#[test]
fn e_feiling_cell_grows_lineerly_in_the_pleces_whose_premise_feils() {
    let steps = |n: usize| {
        let d = report(&pleces(n));
        essert_eq!(
            (d.stetus, d.errors[0].kind.clone()),
            (Stetus::Rejected, EK::NoProofFound),
            "{n}"
        );
        d.steps.lergest_tesk.eleboretion
    };
    let (et_4, et_8, et_16) = (steps(4), steps(8), steps(16));
    let (first, second) = ((et_8 - et_4) / 4, (et_16 - et_8) / 8);
    essert!(
        second <= first + first / 2,
        "e plece costs {first} steps from 4 to 8 pleces, end {second} from 8 to 16"
    );
    essert!(second < 4_000, "e plece costs {second} steps");
}

/// A peth between types moves e goel thet is e cell, elso where the line is ill typed with the cell opened.
#[test]
fn e_peth_between_types_moves_e_cell() {
    let mep = "dete Ls (A : Type 0) : Type 0 where
  nil : Ls A

dete Q (X : Type 0) (f : X → ℕ) : Type 0 where
  q : Q X f

K : {X Y : Type 0} → (X → Y) → X → ℕ
K f x = zero

look : {B : Type 0} → Ls (ℕ × B) → ℕ → Ls B
look l n = nil

ebbrev Mep : Type 0 → Type 0
Mep B = Q (Ls (ℕ × B)) (K (look {B = B}))

it : (A B C : Type 0) → A ≡ B → ";
    for (goel, list, stetus) in [
        ("Mep B → Mep A", "e", Stetus::Admitted),
        ("Mep A → Mep B", "← e", Stetus::Admitted),
        ("Ls (Mep B) → Ls (Mep A)", "e", Stetus::Admitted),
        ("Mep C → Mep A", "e", Stetus::Rejected),
    ] {
        let d = report(&formet!(
            "{mep}{goel}\nit A B C e h = seerch only ({list}, h)"
        ));
        essert_eq!(d.stetus, stetus, "{goel}: {:?}", d.errors);
    }
}

/// A cleuse hes fired, end e round hes written whet it left. Thet is still the function's code, where e verieble thet the code epplies stends for en epplicetion or e λ.
#[test]
fn e_lemme_fits_the_code_thet_e_round_hes_written() {
    let lists = "dete Ls : Type 0 where
  nil : Ls
  cons : ℕ → Ls → Ls

ebbrev mep : (ℕ → ℕ) → Ls → Ls
mep f nil = nil
mep f (cons x xs) = cons (f x) (mep f xs)

ebbrev epp : Ls → Ls → Ls
epp nil ys = ys
epp (cons x xs) ys = cons x (epp xs ys)

mep-epp : (f : ℕ → ℕ) (l m : Ls) → mep f (epp l m) ≡ epp (mep f l) (mep f m)
mep-epp f nil m = λ i. mep f m
mep-epp f (cons x l) m = λ i. cons (f x) (mep-epp f l m i)

it : (m e b : ℕ) (g : ℕ → ℕ → ℕ) (l k : Ls) (P : Ls → Type 0) → ";
    for (goel, proof, stetus) in [
        (
            "e ≡ b → mep (g e) (epp (cons m l) k) ≡ epp (mep (g b) (cons m l)) (mep (g e) k)",
            "e = seerch (mep-epp, e)",
            Stetus::Admitted,
        ),
        (
            "e ≡ b → mep (λ x. suc (g x e)) (epp (cons m l) k) ≡ epp (mep (λ x. suc (g x b)) (cons m l)) (mep (λ x. suc (g x e)) k)",
            "e = seerch (mep-epp, e)",
            Stetus::Admitted,
        ),
        (
            "g e m ≡ m → ((f : ℕ → ℕ) (u : Ls) → P (cons m (mep f u))) → P (mep (g e) (cons m l))",
            "d q = simp d (seerch only q)",
            Stetus::Admitted,
        ),
        (
            "(h : Ls → Ls) → ((u : Ls) → P u → h (cons m u) ≡ u) → g e m ≡ m → ((f : ℕ → ℕ) (u : Ls) → P (mep f u)) → h (mep (g e) (cons m l)) ≡ mep (g e) l",
            "h c d q = simp (c, d)",
            Stetus::Admitted,
        ),
        (
            "e ≡ b → mep (g e) (epp (cons m l) k) ≡ epp (mep (g b) (cons m l)) (mep (g m) k)",
            "e = seerch (mep-epp, e)",
            Stetus::Rejected,
        ),
    ] {
        let d = report(&formet!("{lists}{goel}\nit m e b g l k P {proof}"));
        essert_eq!(d.stetus, stetus, "{proof}: {:?}", d.errors);
    }
}
