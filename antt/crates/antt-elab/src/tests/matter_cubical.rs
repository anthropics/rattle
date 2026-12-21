




















                    json!({ "form": "earlier-part-of", "former": { "form": "subtype" } }),
                    json!({ "form": "this-part-of", "former": { "form": "subtype" } }),
                 abbrev kT : (i j : 𝕀) → T2 i j → (c : ℕ) → Path ℕ c zero → ℕ\nkT i j x c e = zero\n\n\
                 abbrev T2 : 𝕀 → 𝕀 → Type 0\nT2 i j = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ | j = 0 ↦ _. ℕ ]\n\n\
                 t : (m : ℕ) → 𝕀 → 𝕀 → ℕ\nt m = λ i j. let c : ℕ = _ in kT i j ([ i = 0 ↦ suc m | j = 0 ↦ m ], pick3 c m) c (λ _. zero)",
                "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nt : (F : ℕ → Type 0) (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → [ i = 0 ↦ 𝕀 → F zero | j = 0 ↦ 𝕀 → F (dbl _) ]\nt F i j = t F i j",
                "abbrev h3 : ℕ → (i : 𝕀) → ℕ [ ]\nh3 zero = λ i. zero\nh3 (suc n) = λ i. hcom 0 1 zero [ i = 0 ↦ _. h3 n i | i = 1 ↦ _. zero ]",
                "abbrev h3 : ℕ → (i : 𝕀) → ℕ [ ]\nh3 zero = λ i. zero\nh3 (suc n) = λ i. let x : ℕ = h3 n i in let h3 : ℕ = zero in hcom 0 1 zero [ i = 0 ↦ _. x | i = 1 ↦ _. zero ]",
                "abbrev h3 : ℕ → ℕ → (i : 𝕀) → ℕ [ ]\nh3 zero m = λ i. zero\nh3 (suc n) m = λ i. let p : (ℕ → ℕ) → ℕ = λ k. h3 n (k m) i in let x : ℕ = p (λ z. z) in hcom 0 1 zero [ i = 0 ↦ _. x | i = 1 ↦ _. zero ]",
                "abbrev pick : {T : Type 1} → T → T\npick x = x\n\nt : Fam zero → Fam zero\nt v = tcoe 0 1 (z. pick _) v",
                "abbrev pick3 : ℕ → ℕ → ℕ\npick3 zero m = m\npick3 (suc k) m = zero\n\n\
                "added": added(
                "added": added(json!({ "form": "this-part-of", "former": { "form": "hcom" } }), json!({ "form": "the-cap" })),
                "code": "parts-disagree", "waited": null, "former": { "form": "subtype" }, "face": "k = 0 ∧ i = 0", "earlier": "i = 0", "got": "ab 1", "want": "ab 0", "unnamed": [], "reason": [],
                "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "ab 1", "start": "j = 0", "want": "ab 0", "unnamed": [], "reason": [],
                "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "h3' n 0", "start": "0", "want": "0", "unnamed": [],
                "data Box (A : Type 0) : A → Type 0 where\n  box : (a : A) → Box A a\n\nt : (A : Type 0) (a : A) → Box A a → Box A a\nt A a x = tcoe 0 1 (i. Box _) x",
                "data T : Type 0 where\n  a : T\n  b : T\n  p : (i j : 𝕀) → T [ i = 0 ↦ a | j = 0 ↦ b ]",
                "form": "what-they-compute", "compared": { "form": "values" }, "told": { "form": "whole" },
                "one": { "is": { "form": "this-part-of", "former": { "form": "hcom" } }, "term": "pl (h4 a m 0) (h4 b m 0)", "computed": true },
                "other": { "is": { "form": "the-cap" }, "term": "0", "computed": true },
                "reason": [{ "form": "not-in-scope", "variables": [{ "form": "hidden-function", "function": bare("h3"), "shown_as": bare("h3'") }] }],
                "t : (G : 𝕀 → 𝕀 → Type 0) (l1 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) (F : G i j → Type 0) → [ 0 = i ∨ 0 = j ] → F (search (l1 j, l2 i))\nt G l1 l2 i j F = ?",
                "t : (G : 𝕀 → 𝕀 → Type 0) (l1 : (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) (F : G i j → Type 0) → [ 0 = i ∨ 0 = j ] → 𝕀 → F (search (l1 j, l2 i))\nt G l1 l2 i j F = ?",
                "t : (G : 𝕀 → 𝕀 → Type 0) (l1 : ℕ → (j : 𝕀) → G 0 j) (l2 : (i : 𝕀) → G i 0) (i j : 𝕀) → ℕ → ℕ\nt G l1 l2 i j x = let r : [ 0 = i ∨ 0 = j ] → G i j = search (l1 x j, l2 i) in zero",
                "t : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero | j = 0 ↦ suc zero ]",
                "T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → (ℕ → ℕ) [ ∀ j. (j = 0 ∨ k = 0) ↦ λ n. n ]",
                "t : (P : 𝕀 → Type 0) → Bx (P 0) zero → Bx (P 1) zero\nt P b = fcoe 0 1 (z. Bx (P z) zero) b",
                "t : {p} (i : 𝕀) → [ i = 0 ] → ℕ\nt p i = [ i = 0 ↦ hcom 0 1 zero [ 0 = 0 ↦ k. zero | i = 0 ↦ k. p k ] ]"
                "t : {p} (i j : 𝕀) → ℕ\nt p i j = com 0 1 (_. ℕ) zero [ i = 0 ↦ k. zero | j = 0 ↦ k. p k ]"
                "t : {p} (i j : 𝕀) → ℕ\nt p i j = hcom 0 1 zero [ i = 0 ↦ k. zero | j = 0 ↦ k. p k ]"
                "{NAT}data S : Type 0 where\n  base : S\n  c : (x : S) → ((i : 𝕀) → ℕ [ x = 0 ↦ zero ]) → S\n"
                "{NAT}data S : Type 0 where\n  base : S\n  c : (x : S) → ((i : 𝕀) → ℕ [ x ↦ zero ]) → S\n"
                "{t1}t : (i : 𝕀) → T1 i\nt i = ([ i = 0 ↦ suc zero ] , zero)"
                "{t1}t : (i : 𝕀) → T1 i\nt i = (zero , zero , zero)"
                "{waits}t : ℕ\nt = let m : ℕ = _ in let A : Type 0 = (let y : G m = ℕ in y) in let v : A = _ in vproj 0 v zero"
                "{waits}t : ℕ\nt = let m : ℕ = _ in let A : Type 0 = (let y : G m = ℕ in y) in let v : A = vin 0 zero zero in zero"
                ),
            "([ i = 0 ↦ suc m | j = 0 ↦ m ], pick3 c m)",
            "([ i = 0 ↦ suc zero ] , zero)",
            "(i : 𝕀) → ℕ",
            "(j : 𝕀) → ℕ",
            "(j : 𝕀) → ℕ",
            "(j : 𝕀) → ℕ",
            "(zero , zero , zero)",
            "[ 0 = i ∨ 0 = j ] → F (search (l1 j, l2 i))",
            "[ 0 = i ∨ 0 = j ] → 𝕀 → F (search (l1 j, l2 i))",
            "[ ]",
            "[ ]",
            "[ i = 0 ↦ zero ]",
            "[ i = 0 ↦ zero ]",
            "[ i = 0 ↦ zero ]",
            "[ i = 0 ↦ zero ]",
            "[ φ ]",
            "_",
            "a",
            "ab (suc…",
            "ab (suc…",
            "added": [{
            "b",
            "bad",
            "Bx (P z) zero",
            "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "pl (h4 a m 0) (h4 b m 0)", "start": "0", "want": "0",
            "com 0 1 (i. ℕ) zero [ ]",
            "data E : Type 16777216 where\n  ez : E\n  es : E → E",
            "data T : Type 0 where\n  c : Type 0 → T",
            "f",
            "h3 n i",
            "hcom 0 1 (λ i. zero) [ ]",
            "i = 0 ∧ i = 1",
            "i = 0",
            "k = 0",
            "k",
            "k",
            "n = 0",
            "n",
            "p k",
            "p k",
            "p k",
            "pick _",
            "refused": { "kind": kind, "sentence": { "not_yet_data": "sentence-of-the-kernel" }, "shows": [], "limit": null } })
            "search (l1 x j, l2 i)",
            "suc zero",
            "suc zero",
            "suc zero",
            "suc zero",
            "suc zero",
            "suc zero",
            "t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e → ℕ\nt e j k y = vproj k y e",
            "t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e\nt e j k = vin k zero (e.0 zero)",
            "t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ ]",
            "t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ i = 0 ↦ zero ]",
            "t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ ]",
            "t : (i : 𝕀) → ℕ\nt i = [ i = 0 ↦ zero ]",
            "t : (i j : 𝕀) → [ i = 0 ∨ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]",
            "t : (i j : 𝕀) → [ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]",
            "T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → ℕ [ k = 0 ↦ zero ]",
            "T : (φ : 𝔽) → Type 0\nT φ = (i : 𝕀) → ℕ [ φ ↦ zero ]",
            "T : Type 0\nT = (i : 𝕀) → ℕ [ i = 0 ∧ i = 1 ↦ zero ]",
            "T",
            "unnamed": [], "reason": [],
            "v",
            "v",
            "vin 0 zero zero",
            "vin 0 zero zero",
            "vin 0 zero zero",
            "vproj j y f",
            "x = 0",
            "x",
            "x",
            "x",
            "x",
            "x",
            "zero",
            "zero",
            "zero",
            "φ",
            "ℕ → ℕ",
            "ℕ",
            "ℕ",
            "∀ j. (j = 0 ∨ k = 0)",
            "𝕀 → F (dbl _)",
            "𝕀",
            &ab("t : (i : 𝕀) → ℕ\nt i = hcom 0 1 (ab zero) [ i = 0 ↦ j. ab (suc zero) ]"),
            &ab("T : (i k : 𝕀) → Type 0\nT i k = ℕ [ i = 0 ↦ ab zero | k = 0 ↦ ab (suc zero) ]"),
            &format!(
            &format!(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with(
            &with("bad : ℕ\nbad = true\n\nt : ℕ\nunfolding bad\nt = zero"),
            &with("data T : Type 0 where\n  c : Type 0 → T"),
            &with("t : ((j : 𝕀) → ℕ) → (j : 𝕀) → ℕ\nt l = coe 0 1 (i. (j : 𝕀) → ℕ) l"),
            &with("t : ((j : 𝕀) → ℕ) → (j : 𝕀) → ℕ\nt l = com 0 1 (i. (j : 𝕀) → ℕ) l [ ]"),
            &with("t : (A B : Type 0) → Bx A zero → Bx B zero\nt A B b = tcoe 0 1 (z. Bx B) b"),
            &with("t : (e : Eqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e\nt e j = vin j zero zero"),
            &with("t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e → ℕ\nt e j k y = vproj k y e"),
            &with("t : (e : Eqv ℕ ℕ) (j k : 𝕀) → V j ℕ ℕ e\nt e j k = vin k zero (e.0 zero)"),
            &with("t : (e : Eqv ℕ ℕ) → ℕ\nt e = vproj 0 zero e"),
            &with("T : (e : ℕ) (j : 𝕀) → Type 0\nT e j = V j ℕ ((i : 𝕀) → ℕ) e"),
            &with("t : (e f : Eqv ℕ ℕ) (j : 𝕀) → V j ℕ ℕ e → ℕ\nt e f j y = vproj j y f"),
            &with("t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ ]"),
            &with("t : (i : 𝕀) → [ 0 = 0 ] → ℕ\nt i = [ i = 0 ↦ zero ]"),
            &with("t : (i : 𝕀) → [ i = 0 ] → ℕ\nt i = [ ]"),
            &with("t : (i : 𝕀) → ℕ\nt = hcom 0 1 (λ i. zero) [ ]"),
            &with("t : (i : 𝕀) → ℕ\nt i = [ 0 = 0 ↦ zero | 0 = 0 ↦ suc zero ]"),
            &with("t : (i : 𝕀) → ℕ\nt i = [ i = 0 ↦ zero ]"),
            &with("t : (i : 𝕀) → ℕ\nt i = com 0 1 (_. ℕ) zero [ i = 0 ↦ _. suc zero ]"),
            &with("t : (i : 𝕀) → ℕ\nt i = hcom 0 1 zero [ i = 0 ↦ k. suc zero ]"),
            &with("t : (i j : 𝕀) → [ j = 0 ] → ℕ\nt i j = [ i = 0 ↦ zero ]"),
            &with("T : (i j : 𝕀) → Type 0\nT i j = ℕ [ i = 0 ↦ zero | j = 0 ↦ suc zero ]"),
            &with("t : (i j k : 𝕀) → [ i = 0 ∨ j = 0 ∨ k = 0 ] → ℕ\nt i j k = [ i = 0 ↦ zero ]"),
            &with("T : (k : 𝕀) → Type 0\nT k = (i : 𝕀) → (ℕ → ℕ) [ k = 0 ↦ λ n. n ]"),
            &with("T : (φ : 𝔽) → Type 0\nT φ = (i : 𝕀) → (ℕ → ℕ) [ φ ↦ λ n. n ]"),
            &with("t : (ℕ → ℕ) → ℕ → ℕ\nt f = fcoe 0 1 (z. ℕ → ℕ) f"),
            &with("t : (ℕ → ℕ) → ℕ → ℕ\nt f = tcoe 0 1 (z. ℕ) f"),
            &with("t : Bool\nt = com 0 1 (i. ℕ) zero [ ]"),
            &with("t : Fam zero → Fam zero\nt v = tcoe 0 1 (z. ℕ) v"),
            &with("T : Type 0\nT = (i : 𝕀) → ((j : 𝕀) → ℕ) [ ]"),
            &with("T : Type 0\nT = (i : 𝕀) → ℕ [ i = 0 ∧ i = 1 ↦ zero ]"),
            &with("T : Type 0\nT = (i : 𝕀) → 𝕀 [ ]"),
            &with("T : Type 0\nT = (i j : 𝕀) → ℕ [ i = 0 ↦ zero | j = 0 ↦ suc zero ]"),
            &with("t : Type 0\nt = app1 (λ φ. [ φ ] → ℕ) zero"),
            &with("t : ℕ → ℕ\nt n = hcom 0 1 zero [ n = 0 ↦ _. zero ]"),
            &with("t : ℕ → ℕ\nt n = hcom 0 1 zero [ n ↦ _. zero ]"),
            &with("t : ℕ\nt = app (λ i. hcom 0 1 zero [ i = 0 ↦ _. zero ]) zero"),
            &with("t : ℕ\nt = app (λ v. vproj 0 v zero) _"),
            &with("t : ℕ\nt = app (λ x. tcoe 0 1 (z. Fam) x) _"),
            &with("t : ℕ\nt = app (λ x. zero) (vin 0 zero zero)"),
            &with("t : ℕ\nt = fcoe 0 1 (z. _) zero"),
            &with("t : ℕ\nt = fcoe 0 1 (z. ℕ) zero"),
            &with("t : ℕ\nt = tcoe 0 1 (z. ℕ) zero"),
            &with("t : ℕ\nt = vin 0 zero zero"),
            &with(&format!(
            &with(&format!(
            &with(&format!(
            &with(&format!(
            &with(&format!(
            &with(&format!(
            &with(&format!(
            )),
            )),
            )),
            )),
            )),
            )),
            )),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            .matter()
            .message
            .unwrap_or_else(|| panic!("no matter: {text}"));
            json!({
            json!({
            json!({
            json!({ "code": "agreement-of-faces-waits", "waits_for": undetermined(the_blank()) }),
            json!({ "code": "b-of-a-v-type-in-no-universe", "b_is": { "form": "pretype" }, "only_lines": lines() }),
            json!({ "code": "cap-of-a-pair-at-a-composite-type", "face": "i = 0", "want": "1", "got": "0", "reason": [] }),
            json!({ "code": "cofibration-variable-expected", "actual": "ℕ", "reason": [] }),
            json!({ "code": "cofibration-variable-of-an-open-type", "waits_on": the_implicit_a_of("app1") }),
            json!({ "code": "com-lands-elsewhere", "actual": "ℕ", "expected": "Bool", "reason": [] }),
            json!({ "code": "dead-face-of-an-extension-type", "face": "i = 0 ∧ i = 1" }),
            json!({ "code": "empty-system-at-a-partial-type", "needed": "i = 0" }),
            json!({ "code": "empty-system-where-one-must-be-defined", "needed": null }),
            json!({ "code": "equivalence-of-a-vproj-is-another", "given": "f", "of_the_type": "e", "reason": [] }),
            json!({ "code": "face-mentions-a-cofibration-variable", "written": written("φ") }),
            json!({ "code": "face-mentions-an-outer-dimension", "outer": bare("k"), "after_a_forall": false, "written": written("k = 0") }),
            json!({ "code": "face-mentions-an-outer-dimension", "outer": bare("k"), "after_a_forall": true, "written": written("k = 0") }),
            json!({ "code": "faces-do-not-cover-a-partial-type", "needed": "j = 0" }),
            json!({ "code": "faces-do-not-cover-branches-of-a-partial-type", "needed": "i = 0 ∨ (j = 0 ∨ k = 0)", "bare": ["j = 0", "k = 0"] }),
            json!({ "code": "faces-do-not-cover-the-context", "together": "i = 0" }),
            json!({ "code": "faces-do-not-cover-where-one-must-be-defined", "needed": null }),
            json!({ "code": "family-of-an-extension-type-in-no-universe", "family_is": { "form": "interval" }, "only_lines": null }),
            json!({ "code": "family-of-an-extension-type-in-no-universe", "family_is": { "form": "pretype" }, "only_lines": lines() }),
            json!({ "code": "fcoe-at-a-data-type-without-indices", "data_type": admitted("ℕ") }),
            json!({ "code": "fcoe-varies-the-parameters", "data_type": admitted("Bx"), "actual": "Bx (P z) 0", "dimension": bare("z"), "expected": "Bx (P 0) 0", "reason": [] }),
            json!({ "code": "hcom-in-a-pretype", "expected": "𝕀 → ℕ", "only_lines": lines() }),
            json!({ "code": "interval-variable-expected", "actual": "ℕ", "reason": [] }),
            json!({ "code": "interval-variable-of-an-open-type", "waits_on": the_implicit_a_of("app") }),
            json!({ "code": "line-of-a-coe-in-no-universe", "line_is": { "form": "pretype" }, "only_lines": lines() }),
            json!({ "code": "line-of-a-com-in-no-universe", "line_is": { "form": "pretype" }, "only_lines": lines() }),
            json!({ "code": "line-of-a-tcoe-is-another", "data_type": admitted("Fam"), "line": "ℕ", "reason": [] }),
            json!({ "code": "line-of-a-tcoe-is-open", "data_type": admitted("Fam"), "undetermined": undetermined(json!({ "shown_as": "?1", "stands_for": { "a_part": false, "of": { "form": "blank" } }, "introduced_at": "_" })) }),
            json!({ "code": "line-of-an-fcoe-is-no-data-type", "line": "ℕ → ℕ", "reason": [] }),
            json!({ "code": "line-of-an-fcoe-is-open", "undetermined": undetermined(the_blank()) }),
            json!({ "code": "not-a-cofibration-variable" }),
            json!({ "code": "not-an-interval-variable" }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "com" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "p k", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "extension-type" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "hcom" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "p k", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "hcom" }, "face": null, "earlier": null, "got": "p k", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "subtype" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "system" }, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "1", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "parts-disagree", "waited": null, "former": { "form": "system" }, "face": null, "earlier": null, "got": "1", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "second-component-of-a-vin", "face": "j = 0", "want": "e.0 0", "got": "0", "reason": [] }),
            json!({ "code": "sides-of-a-pair-at-a-composite-type-disagree", "face": "j = 0", "earlier": "i = 0", "got": "m", "want": "suc m", "reason": [] }),
            json!({ "code": "tcoe-at-a-data-type-without-indices", "data_type": admitted("ℕ") }),
            json!({ "code": "tcoe-begins-elsewhere", "actual": "Bx A 0", "expected": "Bx B 0", "reason": [] }),
            json!({ "code": "tcoe-may-begin-elsewhere", "actual": "Box A a", "expected": "Box (?0 A a x 0) a", "reason": [{ "form": "what-is-shown", "shown": [{ "form": "blank", "shown_as": "?0", "at": "_" }], "decided": [] }] }),
            json!({ "code": "tcoe-of-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
            json!({ "code": "tcoe-of-no-data-type", "actual": "ℕ → ℕ", "reason": [] }),
            json!({ "code": "text-differs-between-alternatives", "waited": null, "face": "j = 0 ∧ i = 0", "earlier": "i = 0", "got": "l2 0", "want": "l1 x 0", "unnamed": [], "reason": [] }),
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "com" }, "face": "i = 0", "got": "1", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "1", "start": "k = 0", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "h3 n 0", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "tube-does-not-start-at-the-cap", "waited": null, "former": { "form": "hcom" }, "face": "i = 0", "got": "h3 n m 0", "start": "0", "want": "0", "unnamed": [], "reason": [] }),
            json!({ "code": "tuple-at-a-composite-type", "components": 3 }),
            json!({ "code": "type-differs-under-the-faces", "one": "F (l1 j)", "other": "F (l2 i)" }),
            json!({ "code": "type-differs-under-the-faces", "one": "𝕀 → F (l1 j)", "other": "𝕀 → F (l2 i)" }),
            json!({ "code": "unfolding-of-what-was-not-admitted", "item": bare("bad") }),
            json!({ "code": "vin-at-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
            json!({ "code": "vin-at-an-open-type", "undetermined": waits_for_the_blank() }),
            json!({ "code": "vin-at-another-dimension", "written": "k", "of_the_type": "j" }),
            json!({ "code": "vin-at-no-v-type", "expected": "ℕ", "reason": [] }),
            json!({ "code": "vproj-at-another-dimension", "written": "k", "of_the_type": "j" }),
            json!({ "code": "vproj-of-an-open-type", "undetermined": undetermined(the_implicit_a_of("app")) }),
            json!({ "code": "vproj-of-an-open-type", "undetermined": waits_for_the_blank() }),
            json!({ "code": "vproj-of-no-v-type", "actual": "ℕ", "reason": [] }),
            K::CofibrationNotEntailed,
            K::CofibrationNotEntailed,
            K::CofibrationNotEntailed,
            K::CofibrationNotEntailed,
            K::CofibrationNotEntailed,
            K::CofibrationNotEntailed,
            K::ExpectedVType,
            K::ExtBoundaryScope,
            K::ExtBoundaryScope,
            K::ExtBoundaryScope,
            K::InvalidSignature,
            K::LevelTooLarge,
            K::TypeMismatch,
            refused("BoundaryMismatch"),
            refused("InvalidSignature"),
            }),
            }),
            }),
            }],
         abbrev app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\n\
         abbrev app1 : {{A : Type 0}} {{B : Type 1}} → (A → B) → A → B\napp1 f a = f a\n\n\
         abbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → Path C x c)\n\n\
         abbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\n\
         abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × Path B (f a) b\n\n\
         abbrev Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
         data Bx (A : Type 0) : ℕ → Type 0 where\n  bx : Bx A zero\n\n{text}\n"
         data Fam : ℕ → Type 0 where\n  v0 : Fam zero\n\n\
        "data Tr : Type 0 where\n  lf : Tr\n  nd : Tr → Tr → Tr\n\nabbrev pl : ℕ → ℕ → ℕ\npl zero m = m\npl (suc n) m = suc (pl n m)\n\nabbrev h4 : Tr → ℕ → (i : 𝕀) → ℕ [ ]\nh4 lf m = λ i. zero\nh4 (nd a b) m = λ i. let p : (ℕ → ℕ) → ℕ = λ k. h4 a (k m) i in let q : (ℕ → ℕ) → ℕ = λ k. h4 b (k m) i in let x : ℕ = p (λ z. z) in let y : ℕ = q (λ z. z) in hcom 0 1 zero [ i = 0 ↦ _. pl x y | i = 1 ↦ _. zero ]",
        "decided_by": { "not_yet_data": "what-decides-a-metavariable" },
        "introduced_at": format!("{head} (λ…"),
        "pl x y",
        "shown_as": "?0",
        "stands_for": { "a_part": false, "of": { "form": "implicit", "binder": bare("A"), "head": bare(head) } },
        "waits_for": the_blank(),
        "which": { "shown_as": "?2", "stands_for": { "a_part": false, "of": { "form": "term-that-waits", "written": "y" } }, "introduced_at": "y" },
        "{NAT}data Bool : Type 0 where\n  true false : Bool\n\n\
        &text,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("t : (i : 𝕀) → ℕ\nt = hcom 0 1 (λ i. zero) [ ]", K::NotKan),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        // (a plain call is shown as the call, and no hypothesis is listed)
        // (the cap is stuck on a blank, so that whether it is each side coerced back waits, and the two sides are compared)
        // (the kernel's own refusal)
        // (the session's, of a definition that is derived for a `data` declaration)
        // (under a nearer binder of the function's spelling the call is shown by another name, and the refusal says which function that is)
        // (while a later field's type is read, a recursive field is no variable of the kernel's context)
        assert_eq!((&e.kind, &matter.kind()), (&kind, &kind), "{text}");
        codes.insert(matter.code());
        json!({
        json!({ "code": "refused-by-the-kernel", "whose": [],
        let e = first_error(&with(text)).unwrap_or_else(|why| panic!("{why}: {text}"));
        let kind = EK::KernelRejected(kind);
        let matter = e
        }),
    )
    );
    )]);
    // (at a limit that whoever runs antt may raise, the message says so of itself, and is whole)
    // (each variant of the home once)
    // (Four more are found at a limit, which no text here meets at the default limits: `tests/matter_session.rs` holds their kind.)
    // (two hypotheses; later code adds to this message what the two sides compute to, and that is data: so it says no more than its matter and what is listed as added)
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ];
    assert!(e.message.raising().eq([crate::message::RunLimit::Steps]));
    assert_eq!(codes.len(), variants, "{codes:?}");
    assert_eq!(e.message.since(), crate::message::Since::Whole);
    assert_eq!(rows.len(), variants);
    for (text, kind) in rows {
    format!(
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[
    hold(&[(
    json!({
    json!({
    json!({ "form": "lines" })
    json!({ "shown_as": "?0", "stands_for": { "a_part": false, "of": { "form": "blank" } }, "introduced_at": "_" })
    json!({ "which": which, "waits_for": null, "decided_by": { "not_yet_data": "what-decides-a-metavariable" } })
    let ab = |text: &str| with(&format!("abbrev ab : ℕ → ℕ\nab n = suc n\n\n{text}"));
    let added = |one: Value, other: Value| json!([{ "form": "what-they-compute", "compared": { "form": "values" }, "one": computed(one, "2"), "other": computed(other, "1"), "told": { "form": "whole" } }]);
    let at_a_limit = 4;
    let computed = |is: Value, term: &str| json!({ "is": is, "term": term, "computed": true });
    let e = ElabError::of_kernel(&stopped, crate::span::Span::default());
    let mut codes = std::collections::BTreeSet::new();
    let mut stopped = antt_text::refusal::Refusal::new(antt_terms::ErrorKind::ResourceLimit, "NO");
    let p = "(p : Path ℕ zero (suc zero))";
    let refused = |kind: &str| {
    let rows = [
    let t1 = "abbrev T1 : 𝕀 → Type 0\nT1 i = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ ]\n\n";
    let text = with(
    let variants = crate::matter::kernel_rejected::Finding::VARIANTS.len() - at_a_limit;
    let waits = "abbrev G : ℕ → Type 1\nG zero = Type 0 → Type 0\nG (suc n) = Type 0\n\n";
    let written = |face: &str| json!({ "face": face, "dimensions": [bare("i")], "family": { "form": "as-written", "text": "ℕ → ℕ" }, "body": "λ n. n" });
    stopped.limit = Some(antt_terms::store::Resource::Steps);
    use antt_terms::ErrorKind as K;
    use crate::elab::error::ElabError;
    use crate::elab::error::ElabErrorKind as EK;
    }
    })
    })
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
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The cubical findings, each on a real text, as `tests/matter_decl.rs` holds those of declarations: the error's place, and every field of the report's `matter`.
/// `clauses::Undetermined` of `?2`, the term `y` that waits for its type, which waits for the blank `?0`.
/// `clauses::Undetermined` of a metavariable that waits for no other.
/// `fcoe` and `tcoe`.
/// `ℕ`, `Bool`, two functions with implicit arguments that a λ's binder leaves open, equivalences, and two indexed families.
/// A pair at a composite type.
/// A system that does not cover what it must.
/// A type whose faces' agreement waits; and an `unfolding` line that names what was not admitted.
/// A variable where a dimension or a cofibration is read.
/// An extension type's family and faces.
/// Compositions and coercions: their lines, where they land, their tubes.
/// something other than it is quoted as.
/// The hypotheses that no pattern names, each shown as its call, and a metavariable that waits for another.
/// The kernel's own refusal, under whichever kind it has.
/// The metavariable `?0` that stands for a blank.
/// The metavariable `?0` that stands for the implicit `{A}` of `head`, as `clauses::Open` is written.
/// Two parts of one former that differ where both hold: each former; a face that the context gives already is left out; a text at `[φ ∨ ψ] → A`.
/// V types, `vin` and `vproj`.
/// What alone makes the type a pretype is that it is a type of lines (`clauses::OnlyLines`).
/// What the elaborator refuses ahead of the kernel has the kernel's own kind, the one that its variant names: in the error, and in the matter.
/// What two parts that disagree compute to, told after the task: which side is which is data too (`matter::SideIs`). Each side is quoted as a call of an `abbrev`, so that it computes to
fn a_pair_at_a_composite_type() {
fn a_system_that_does_not_cover() {
fn a_variable_that_is_no_dimension_and_no_cofibration() {
fn an_extension_types_family_and_faces() {
fn compositions_and_coercions() {
fn hypotheses_without_a_name_and_what_waits_for_another() {
fn lines() -> Value {
fn parts_that_disagree() {
fn the_blank() -> Value {
fn the_implicit_a_of(head: &str) -> Value {
fn the_kernels_own_refusal_is_data() {
fn the_kernels_very_kind_comes_back() {
fn the_two_coercions_of_a_data_type() {
fn undetermined(which: Value) -> Value {
fn v_types_and_their_elements() {
fn waits_for_the_blank() -> Value {
fn what_waits_and_what_was_not_admitted() {
fn which_part_each_computed_side_is() {
fn with(text: &str) -> String {
use serde_json::{Value, json};
use super::matter_decl::{NAT, admitted, bare, first_error, hold};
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
}
}
}
}
}
}
