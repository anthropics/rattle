

































                    "Box A [ i = 0 ↦ box a | i = 1 ↦ box b ]"
                    "same A [ i = 0 ↦ a | i = 1 ↦ b ]",
                    && matter["why"]["form"] == *why => {}
                " : (A : Type 0) → A → A → ℕ → Type 0",
                " {ℓ} : (A : Type (ℓ + 1)) → A → A → Type (ℓ + 1)",
                "A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]",
                "A a b = (i : 𝕀) → A [ i = 0 ↦ same A a | i = 1 ↦ b ]",
                "A a b = (i j : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]",
                "A a b n = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]",
                "abbrev same : (A : Type 0) → A → A\nsame A a = a\n\n{}",
                "data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\nabbrev {}",
                "S base base zero",
                "S base base",
                "S base base",
                "S base base",
                "SAID {i} {:?},",
                "{NAT}data F (n : ℕ) : Type 0 where\n\ndata T : {{n : ℕ}} → F n → Type 0 where\n  c : T {{n = zero}}\n"
                "{NAT}mutual\n  data A : ℕ → Type 0 where\n    a0 : A zero\n    c : (i : 𝕀) → A zero [ i = 0 ↦ fcoe 0 1 (z. B zero) a0 | i = 1 ↦ a0 ]\n  data B : ℕ → Type 0 where\n    b0 : B zero\n"
                "{PATH}{NAT}data W : ℕ → ℕ → Type 0 where\n  pt : (n : ℕ) → W n n\n  lp : (n : ℕ) → pt n ≡ pt n\n"
                "{text}\n  wanted at `{at}` {matter}\n  found  at `{found_at}` {found}"
                )
                comp.replace(
                d.name.as_str(),
                found.get(i).map_or("(no such row)", String::as_str)
                if agrees(&json!(at), &json!(found_at)) && agrees(matter, &found) => {}
                if matter["code"] == "constructor-ends-in-a-definition"
                past_what_to_write(d.errors.first()?.message.finding()),
                s_with_the_face("same S base")
                three,
                three,
            "(base , base)",
            "(i : 𝕀) → A",
            "(i : 𝕀) → ℕ",
            "(i : 𝕀) → ℕ",
            "(i : 𝕀) → ℕ",
            "(i : 𝕀) → ℕ",
            "(j : 𝕀) → S [ j = 0 ↦ base ]",
            "(x : ℕ) → S",
            "A",
            "A",
            "B zero",
            "B",
            "B",
            "B",
            "bad",
            "base base base",
            "base ≡◌",
            "base",
            "Chain",
            "code": "target-not-as-declared", "sort": bare("Fam"), "indices": 1,
            "coe 0 1 (z. Fam zero) v0",
            "coe 0 1 (z. S) base",
            "com 0 1 (k. Fam zero) v0 [ ]",
            "com 0 1 (k. S) base [ ]",
            "Comp S base base",
            "Comp S base base",
            "data S (A : Type 0) : Type 0 where\n  c : A\n",
            "data S (A : Type 0) : Type 0 where\n  end : A → S A\n  seg : (a : A) → (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ a ]\n",
            "data T (A B : Type 0) : Type 0 where\n  c : T A\n",
            "data T (i : Type 0) [ 0 = 1 ] : Type 0 where\n",
            "data T (i : 𝕀) : Type 0 where\n  c : T i\n",
            "data T : (i : 𝕀) → Type 0 where\n  c : T 0\n",
            "data T : [ 0 = 1 ] → Type 0 where\n",
            "data T : Type 0 where\n  c : [ 0 = 1 ] → T\n",
            "data T {ℓ} (A : Type ℓ) : Type ℓ where\n  c : T {ℓ} A\n",
            "endpoint-computed",
            "f : {a : Type 0} → {b : Type 0} → {c : Type 0} → a → b → c → a\nf {a = s} {x = y} k l m = k\n",
            "f : {x : Type 0} → x → x\nf {x = a} {x = b} n = n\n",
            "f {x = zero}",
            "f",
            "fault": { "form": "indices", "given": 0, "named": false },
            "fcoe 0 1 (z. S) base",
            "further-arguments",
            "hcom 0 1 base [ ]",
            "i",
            "i",
            "loop {x = i}",
            "mod _ (A : Type 0) (f : (i : 𝕀) → A) where\n  data X : Type 0 where\n    c : X\n",
            "mod _ (A : Type 0) (x : A) where\n  abbrev P : A → Type 0\n  P y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n  data S : Type 0 where\n    c : P x\n",
            "mod _ [ 0 = 1 ] where\n  data T : Type 0 where\n",
            "mod _ {ℓ} where\n  abbrev P : (A : Type ℓ) → A → A → Type ℓ\n  P A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n  data S : Type (ℓ + 1) where\n    base : S\n    c : P S base base\n",
            "mutual\n  data Node : Type 0 where\n    leaf : Node\n    weird : Chain\n  data Chain : Type 0 where\n    stop : Chain\n",
            "next {0}",
            "next {x = base}",
            "not-an-extension-type",
            "not-the-two-endpoints",
            "other-levels",
            "P S base base",
            "P x",
            "Path S base",
            "Path {0}",
            "Path {1} {1}",
            "Path0 S base base",
            "Path0 {0}",
            "pt n ≡ pt n",
            "R",
            "r",
            "S [ i = 0 ↦ base ]",
            "S × S",
            "S",
            "S",
            "same S base",
            "several-dimensions",
            "since": "says-more",
            "suc zero",
            "T A",
            "T zero",
            "T {n = zero}",
            "T {n = zero}",
            "T {ℓ}",
            "tcoe 0 1 (z. Fam) v0",
            "Type 1",
            "x : 𝕀\nx = 0\n",
            "x",
            "x",
            "x",
            "x",
            "x",
            "{! !}",
            "{NAT}mutual\n  data A{a} where\n    a0 : A{}\n  data B{b} where\n    b0 : B\n",
            "{NAT}same : (A : Type 0) → A → A\nsame A a = a\n\nabbrev Comp{signature}\nComp {body}\n\ndata S : Type 0 where\n  base : S\n  c : Comp {applied}\n"
            "{PATH}abbrev Path0 : (A : Type 0) → A → A → Type 0\nPath0 A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ndata S : Type 1 where\n  base : S\n  c : {ty}\n"
            "λ (m : ℕ). base",
            "λ m n. base",
            "λ m. λ n. base",
            "λ x. base",
            "…",
            "…",
            "…",
            "…",
            "…",
            "…",
            "…",
            "…",
            "ℕ × S",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "ℕ",
            "𝕀",
            "𝕀",
            "𝕀",
            "𝕀",
            &block(" (X : Type 0) : Type 0", " (X : ℕ) : Type 0"),
            &block(" (X : Type 0) : Type 0", " : Type 0"),
            &block(" (X : Type 0) : Type 0", " {X : Type 0} : Type 0"),
            &block(" : Type 0", " : Type 1"),
            &fam_with_the_face("(fcoe 0 1 (z. Fam zero) v0) v0 v0"),
            &fam_with_the_face("coe 0 1 (z. Fam zero) v0"),
            &fam_with_the_face("com 0 1 (k. Fam zero) v0 [ ]"),
            &fam_with_the_face("fcoe 0 1 (z. ℕ) v0"),
            &fam_with_the_face("tcoe 0 1 (z. Fam) v0"),
            &format!(
            &format!(
            &format!(
            &format!(
            &format!(
            &format!("{NAT}bad : Type 0\nbad = zero\n\ndata T : Type 0 where\n  c : bad\n"),
            &format!("{NAT}data T (A B : Type 0) : Type 0 where\n  c : T A ℕ\n"),
            &format!("{NAT}data T : ((i : 𝕀) → ℕ) → Type 0 where\n"),
            &format!("{NAT}data T : Type 0 where\n  c : (((i : 𝕀) → ℕ) → T) → T\n"),
            &format!("{NAT}data T : Type 0 where\n  c : (l : (i : 𝕀) → ℕ) → T\n"),
            &format!("{NAT}data T : Type 0 where\n  c : ({{n : ℕ}} → T) → T\n"),
            &format!("{NAT}data T : Type 0 where\n  c : {{_ : ℕ}} → T\n"),
            &format!("{NAT}data T : Type 0 where\n  z : T\n  n : {{r : T}} → ℕ → T\n"),
            &format!("{NAT}data T : ℕ where\n  c : T\n"),
            &format!("{NAT}data T : ℕ → Type 0 where\n  c : T {{n = zero}}\n"),
            &format!("{NAT}data T : ℕ → ℕ → Type 0 where\n  c : T zero\n"),
            &format!("{NAT}dim : {{n : ℕ}} {{i : 𝕀}} → ℕ\ndim = zero\n"),
            &format!("{NAT}f : (i j : 𝕀) → ℕ [ ]\nf i = zero\n"),
            &format!("{NAT}f : (i j : 𝕀) → ℕ [ ]\nf i {{x = j}} = zero\n"),
            &format!("{NAT}f : ℕ → ℕ\nf {{x = y}} n = n\n"),
            &format!("{NAT}f : ℕ\nf x = x\n"),
            &format!("{NAT}record R : Type 0 where\n  f : (i : 𝕀) → ℕ\n"),
            &format!("{NAT}record R : Type 0 where\n  f : ℕ\n\ndata S : Type 0 where\n  c : R\n"),
            &format!("{NAT}record R : Type 0 where\n  x : {{_ : ℕ}} → ℕ\n"),
            &format!("{NAT}record R : ℕ where\n  f : ℕ\n"),
            &format!("{PATH}data S : Type 0 where\n  base : S\n  c : base ≡◌\n"),
            &format!("{same}{comp}"),
            &s("Path S base base base"),
            &s("Path S base"),
            &s("Path {0} S base base"),
            &s("Path {1} {1} S base base"),
            &s("Path {B = S} S base base"),
            &s("Path0 S base base"),
            &s("Path0 {0} S base base"),
            &s_with("(i : 𝕀) {x : ℕ} → S"),
            &s_with("(i : 𝕀) → (S [ i = 0 ↦ base ])"),
            &s_with("(i : 𝕀) → (S × S) [ ]"),
            &s_with("(i j : 𝕀) → S"),
            &s_with("(i k : 𝕀) → (j : 𝕀) → S [ j = 0 ↦ base ]"),
            &s_with("(j : 𝕀) → ((x : ℕ) → S) [ j = 0 ↦ λ x. base ]"),
            &s_with("S → ℕ"),
            &s_with("{i : 𝕀} → S"),
            &s_with("ℕ → ℕ × S"),
            &s_with("𝕀 → S"),
            &s_with_the_face("(base , base)"),
            &s_with_the_face("(hcom 0 1 base [ ]) base"),
            &s_with_the_face("base base base"),
            &s_with_the_face("coe 0 1 (z. S) base"),
            &s_with_the_face("com 0 1 (k. S) base [ ]"),
            &s_with_the_face("f {x = zero}"),
            &s_with_the_face("fcoe 0 1 (z. S) base"),
            &s_with_the_face("loop f"),
            &s_with_the_face("loop {x = i}"),
            &s_with_the_face("next {0}"),
            &s_with_the_face("next {x = base}"),
            &s_with_the_face("suc zero"),
            &s_with_the_face("sup (hcom 0 1 base [ ])"),
            &s_with_the_face("sup (λ (m : ℕ). base)"),
            &s_with_the_face("sup (λ m n. base)"),
            &s_with_the_face("sup (λ m. λ n. base)"),
            &s_with_the_face("{! !}"),
            &s_with_the_face("λ x. base"),
            )
            ))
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
            *value = terms[k as usize]["text"].clone();
            .all(|((n, f), (name, s))| n == name && renumbered(f) == renumbered(s));
            after("j"),
            arity("base", 0, 0, 2),
            binds,
            binds.clone(),
            definition("family-computed"),
            definition("sealed"),
            Err(other) => wrong.push(format!("{text}\n  wanted {why}\n  {other}")),
            Err(why) => format!("NO ERROR: {why}"),
            Err(why) => wrong.push(format!("{text}\n  wanted at `{at}` {matter}\n  {why}")),
            fields.values_mut().for_each(|v| by_their_texts(v, terms));
            format!(
            if a.starts_with(" (X") { " X" } else { "" }
            items.iter_mut().for_each(|v| by_their_texts(v, terms));
            json!({ "code": "argument-of-a-recursive-field-in-no-universe", "argument": null, "argument_is": pretype.clone(), "only_lines": line.clone() }),
            json!({ "code": "binder-of-a-recursive-field-not-explicit", "binder": bare("n"), "written": { "form": "implicit" } }),
            json!({ "code": "binder-of-an-infinitary-field-is-no-name", "nth_binder": 1 }),
            json!({ "code": "boundary-in-parentheses", "dimensions": [bare("i")] }),
            json!({ "code": "clause-binds-too-few-dimensions", "writes": 1, "arity": 2, "expected": "(i j : 𝕀) → ℕ [ ]", "reason": [], "in_the_match": null }),
            json!({ "code": "coe-in-a-face" }),
            json!({ "code": "coe-in-a-face-along-another-type", "declared": [bare("Fam")], "position": bare("Fam") }),
            json!({ "code": "coe-in-a-face-leaves-its-sort", "position": bare("A"), "line_in": bare("B") }),
            json!({ "code": "coe-in-a-face-without-indices", "position": bare("S") }),
            json!({ "code": "coe-in-a-face-without-indices", "position": bare("S") }),
            json!({ "code": "com-in-a-face", "position": bare("Fam"), "indices": 1 }),
            json!({ "code": "com-in-a-face", "position": bare("S"), "indices": 0 }),
            json!({ "code": "composition-applied-in-a-face", "coercion": false, "arguments": 1 }),
            json!({ "code": "composition-applied-in-a-face", "coercion": true, "arguments": 2 }),
            json!({ "code": "composition-short-of-the-arguments-of-a-field", "constructor": bare("sup"), "nth_field": 1, "arguments": 1, "bound": 0 }),
            json!({ "code": "constructor-does-not-end-in-its-type", "declared": bare("S"), "mentions_a_declared_type": false }),
            json!({ "code": "constructor-does-not-end-in-its-type", "declared": bare("S"), "mentions_a_declared_type": true }),
            json!({ "code": "constructor-ends-in-a-section", "operator": admitted("◌≡◌"), "declared": bare("S") }),
            json!({ "code": "constructor-ends-in-a-sibling", "declared_under": bare("Node"), "ends_in": bare("Chain") }),
            json!({ "code": "constructor-ends-in-another-item", "head": admitted("R"), "head_is": { "form": "record" }, "declared": bare("S") }),
            json!({ "code": "constructor-ends-in-another-item", "head": admitted("ℕ"), "head_is": { "form": "data-type" }, "declared": bare("S") }),
            json!({ "code": "constructor-of-another-type-in-a-face", "constructor": admitted("suc"), "candidates": [admitted("suc")], "declared": s.clone() }),
            json!({ "code": "definition-in-a-face", "definition": admitted("same"), "declared": s }),
            json!({ "code": "dimension-argument-in-a-face-not-plain", "constructor": bare("loop") }),
            json!({ "code": "dimension-bound-by-an-implicit-pattern", "arity": 2, "written": bare("x") }),
            json!({ "code": "dimension-not-explicit", "binder": bare("i"), "written": { "form": "implicit" }, "is_a_dimension": true }),
            json!({ "code": "dimension-not-explicit", "binder": bare("x"), "written": { "form": "implicit" }, "is_a_dimension": false }),
            json!({ "code": "dimension-not-named", "dimension_at": "𝕀" }),
            json!({ "code": "dimensions-in-several-telescopes", "outer": [bare("i"), bare("k")], "inner": [bare("j")] }),
            json!({ "code": "dimensions-without-a-boundary", "dimensions": [bare("i"), bare("j")] }),
            json!({ "code": "family-of-a-path-constructor-left-implicit", "declared": bare("W"), "indices": 2 }),
            json!({ "code": "family-of-a-path-type-in-another-universe", "path_type": admitted("P"), "takes_it_in": "ℓ", "declared": bare("S"), "is_in": "ℓ + 1" }),
            json!({ "code": "family-of-a-path-type-in-another-universe", "path_type": admitted("Path0"), "takes_it_in": "0", "declared": bare("S"), "is_in": "1" }),
            json!({ "code": "field-of-a-constructor-in-no-universe", "field": bare("l"), "field_is": pretype.clone(), "only_lines": line.clone() }),
            json!({ "code": "field-of-a-constructor-in-no-universe", "field": null, "field_is": { "form": "proofs" }, "only_lines": null }),
            json!({ "code": "field-of-a-record-in-no-universe", "field": bare("f"), "field_is": pretype, "only_lines": line }),
            json!({ "code": "hole-in-a-face" }),
            json!({ "code": "implicit-argument-with-no-name-not-determined", "of": bare("R.x") }),
            json!({ "code": "implicit-argument-with-no-name-not-determined", "of": bare("T") }),
            json!({ "code": "implicit-named-again", "implicit": bare("x"), "of": bare("f"), "before_the_next_explicit": true, "in_the_match": null }),
            json!({ "code": "index-in-no-universe", "index": bare("i"), "index_is": interval.clone(), "only_lines": null }),
            json!({ "code": "index-in-no-universe", "index": null, "index_is": pretype.clone(), "only_lines": line.clone() }),
            json!({ "code": "index-in-no-universe", "index": null, "index_is": { "form": "proofs" }, "only_lines": null }),
            json!({ "code": "lambda-in-a-face" }),
            json!({ "code": "level-argument-of-a-path-type-is-another", "path_type": admitted("Path"), "declared": bare("S"), "is_in": "1", "given": "0" }),
            json!({ "code": "level-arguments-not-after-the-name" }),
            json!({ "code": "mutual-data-differ-in-implicit-parameters", "declared": bare("B"), "first": bare("A"), "nth": 1 }),
            json!({ "code": "mutual-data-differ-in-the-number-of-parameters", "declared": bare("B"), "takes": 0, "first": bare("A"), "first_takes": 1 }),
            json!({ "code": "mutual-data-differ-in-the-type-of-a-parameter", "declared": bare("B"), "first": bare("A"), "nth": 1, "expected": "Type 0", "actual": "ℕ", "reason": [] }),
            json!({ "code": "mutual-data-in-different-universes", "declared": bare("B"), "ends_in": "1", "first": bare("A"), "first_ends_in": "0" }),
            json!({ "code": "named-or-level-argument-in-a-face", "constructor": bare("next"), "nth_field": 1, "named": bare("x") }),
            json!({ "code": "named-or-level-argument-in-a-face", "constructor": bare("next"), "nth_field": 1, "named": null }),
            json!({ "code": "no-implicit-argument-of-that-name", "given": bare("B"), "the_block_gives_it": false, "names_a_field": false, "expected": [] }),
            json!({ "code": "not-in-the-grammar-of-faces", "declared": s.clone() }),
            json!({ "code": "parameter-in-no-universe", "parameter": bare("i"), "parameter_is": interval, "only_lines": null }),
            json!({ "code": "parameter-in-no-universe", "parameter": null, "parameter_is": { "form": "proofs" }, "only_lines": null }),
            json!({ "code": "parameter-of-a-block-in-no-universe", "parameter": bare("f"), "parameter_is": pretype.clone(), "only_lines": line.clone() }),
            json!({ "code": "parameter-of-a-block-in-no-universe", "parameter": null, "parameter_is": { "form": "proofs" }, "only_lines": null }),
            json!({ "code": "parameter-of-a-target-not-uniform", "nth": 2 }),
            json!({ "code": "path-constructor-in-another-type", "declared": bare("S"), "mentions_a_declared_type": false }),
            json!({ "code": "path-constructor-in-another-type", "declared": bare("S"), "mentions_a_declared_type": true }),
            json!({ "code": "path-type-given-too-few-arguments", "path_type": admitted("Path"), "nth": 3 }),
            json!({ "code": "path-type-given-too-many-arguments", "path_type": admitted("Path") }),
            json!({ "code": "path-type-over-the-parameters-of-a-block", "path_type": admitted("P") }),
            json!({ "code": "pattern-at-no-function-type", "pattern": bare("x"), "expected": "ℕ", "reason": [], "in_the_match": null, "written": null, "declared": null }),
            json!({ "code": "pattern-names-no-implicit", "written": bare("x"), "of": bare("f"), "nth": 1, "here": [] }),
            json!({ "code": "pattern-names-no-implicit", "written": bare("x"), "of": bare("f"), "nth": 4, "here": [bare("b"), bare("c")] }),
            json!({ "code": "recursive-field-in-a-face-applied-otherwise", "field": bare("f") }),
            json!({ "code": "recursive-field-where-a-dimension-is-expected", "constructor": bare("loop"), "field": bare("f") }),
            json!({ "code": "signature-is-a-binder-sort", "signature_is": interval.clone() }),
            json!({ "code": "target-takes-no-levels", "sort": bare("T") }),
            json!({ "code": "tcoe-in-a-face" }),
            json!({ "code": "type-of-a-constructor-ends-in-what-was-not-admitted", "item": bare("bad") }),
            json!({ "code": "type-of-a-data-declaration-ends-otherwise" }),
            json!({ "code": "type-of-a-record-declaration-is-no-universe" }),
            json!({ "code": "wrong-number-of-level-arguments", "of": admitted("Path0"), "takes": 0, "given": 1, "hides": null }),
            never("i", "dim", "dimension"),
            never("r", "T", "recursive-field"),
            None => renumbered(w) == renumbered(f),
            Ok((_, matter))
            Ok((_, matter)) => wrong.push(format!("{text}\n  wanted {why}\n  found {matter}")),
            Ok((found_at, found))
            Ok((found_at, found)) => wrong.push(format!(
            Ok(e) => past_what_to_write(e.message.finding()),
            Some((
            Some(begins) => renumbered(f).starts_with(&renumbered(begins)),
            target(0, json!({ "form": "parameter", "nth": 2 })),
            target(1, json!({ "form": "indices", "given": 1, "named": true })),
            target(1, json!({ "form": "indices", "given": 1, "named": true })),
            target(2, json!({ "form": "indices", "given": 1, "named": false })),
            w.len() == f.len() && (w.iter()).all(|(k, w)| f.get(k).is_some_and(|f| agrees(w, f)))
            w.len() == f.len() && w.iter().zip(f).all(|(w, f)| agrees(w, f))
            with(
            with(
            with(
            with(
            with(three, "A a b = (i : 𝕀) → A [ i = 0 ↦ a ]", "S base base"),
            with(three, "A a b = A", "S base base"),
        "(a0 , a0)",
        "mutual\n  data A : Type 0 where\n    a0 : A\n    c : (i : 𝕀) → A [ i = 0 ↦ (a0 , a0) | i = 1 ↦ a0 ]\n  data B : Type 0 where\n    b0 : B\n",
        "Q : (A : Type 0) → A → A → Type 0\nQ A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n{}",
        "the declarations that have an error say:\n{}",
        "these rows say something else:\n{}",
        "{NAT}data Fam : ℕ → Type 0 where\n  v0 : Fam zero\n  c : (i : 𝕀) → Fam zero [ i = 0 ↦ {face} | i = 1 ↦ v0 ]\n"
        "{NAT}data S : Type 0 where\n  base : S\n  next : S → S\n  sup : (ℕ → S) → S\n  loop : (j : 𝕀) → S [ j = 0 ↦ base | j = 1 ↦ base ]\n  c : (f : ℕ → S) (i : 𝕀) → S [ i = 0 ↦ {face} | i = 1 ↦ base ]\n"
        "{words}"
        && (found.iter().zip(said))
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
        (&s_with("(i : 𝕀) (x : ℕ) → S"), "ℕ", after("i")),
        (&s_with("(k : 𝕀) → (x : ℕ) → S"), "(x : ℕ) → S", after("k")),
        (&s_with_the_face("loop"), "loop", arity("loop", 0, 1, 0)),
        (&s_with_the_face("next"), "next", arity("next", 1, 0, 0)),
        (e.message.since(), e.message.changed_by()),
        (Since::SaysMore, &[Door::Prepend][..])
        (Value::Array(w), Value::Array(f)) => {
        (Value::Object(w), Value::Object(f)) => {
        (Value::String(w), _) if w == "…" => !found.is_null(),
        (Value::String(w), Value::String(f)) => match w.strip_suffix('…') {
        )
        )
        )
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
        .and_then(|it| it.1.split_once("; "));
        .chain([(behind, "sealed")])
        .cloned()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Vec<_>>();
        .filter(|i| found.get(*i).map(|it| renumbered(it)) != said.get(*i).map(|it| renumbered(it)))
        .filter_map(|d| {
        .into_iter()
        .map(|(name, f)| format!("SAID ({name:?}, {f:?}),"))
        .map(|(text, ..)| match first_error(text) {
        .map(|i| {
        .next()
        .ok_or_else(|| "accepted".to_string())
        .split_once(", which no tactic chooses")
        // (a definition that is no `abbrev` is sealed, and is not looked through)
        // (its family is computed from its argument)
        // (the implicit arguments that a pattern can name there: those behind the one that the pattern before has named)
        // (the same finding, from its second place: the path type takes its family at a level that it shares with the declaration, an enclosing block's)
        // (the sentence speaks of a dimension; what is not explicit is a field after one)
        _ => wanted == found,
        all.join("\n")
        format!(
        format!(
        format!(
        if let Some(k) = value.get("term").and_then(Value::as_u64) {
        in_the_report(&e, &text),
        json!({
        json!({ "code": "not-in-the-grammar-of-faces", "declared": [bare("A"), bare("B")] }),
        json.as_object_mut().expect("fields").remove("added");
        match found(text) {
        match found(text) {
        panic!("stopped: {}", e.words());
        return Err(format!("no matter: {words}"));
        return Err(format!("stopped: {}", e.words()));
        same,
        with(three, "A a b = Q A a b", "S base base")
        words.starts_with("the line of this `fcoe` in a face, read as a sort instance `(z. X p̄ ē)`: a constructor's (or recursive field's) target must be `Fam` applied"),
        wrong.is_empty(),
        wrong.join("\n")
        }
        }
        }
        }
        }
        } else if let Some(fields) = value.as_object_mut() {
        } else if let Some(items) = value.as_array_mut() {
        })
        })
        })
        })
        },
    )
    )
    );
    );
    );
    );
    );
    );
    )]);
    // (a sealed definition in the unfolding is what is in the way, though the definition that is named is none)
    // (held by `tactics::a_call_that_went_without_a_blank_says_first_what_to_write`, as the words are)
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
    ]);
    ];
    antt_terms::with_large_stack(move |stack| check_file_with(src, CheckOptions::on(stack)))
    assert!(
    assert!(
    assert!(
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
    assert_eq!(
    assert_eq!(
    assert_eq!(e.message.since(), Since::Whole, "{words}");
    assert_eq!(matter.kind(), e.kind, "{words}");
    by_their_texts(&mut matter, &terms);
    crate::report::matter_json(&mut o, &e.message, &|at| json!(at.text(text)));
    crate::report::terms_json(&mut o, &e.message);
    fn by_their_texts(value: &mut Value, terms: &Value) {
    for (text, at, matter) in rows {
    for (text, why) in &rows {
    format!(
    format!(
    format!("{NAT}data S : Type 0 where\n  base : S\n  c : {ty}\n")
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
    hold(&[
    hold(&[(
    if json["added"][0]["form"] == "what-no-tactic-chooses" && json["added"][1].is_null() {
    if let Some(e) = &checked.stopped {
    if let Some(e) = &checked.stopped {
    json!({ "spelled": spelled })
    json!({ "spelled": spelled, "whole": format!("scratch.T.{spelled}"), "module": "scratch.T" })
    let (pretype, interval) = (json!({ "form": "pretype" }), json!({ "form": "interval" }));
    let (terms, mut matter) = (o["terms"].take(), o["matter"].take());
    let after = |dimension: &str| json!({ "code": "field-after-a-dimension", "dimension": bare(dimension), "dimension_at": dimension });
    let all: Vec<String> = (found.iter())
    let arity = |constructor: &str, fields: usize, dimensions: usize, given: usize| json!({ "code": "arguments-of-a-constructor-in-a-face", "constructor": bare(constructor), "fields": fields, "dimensions": dimensions, "given": given });
    let behind = format!(
    let binds = json!({ "code": "infinitary-field-binds-too-many", "constructor": bare("sup"), "nth_field": 1, "arguments": 1, "bound": 2 });
    let block = |a: &str, b: &str| {
    let checked = check(text);
    let checked = check(text);
    let comp = "Comp : (A : Type 0) → A → A → Type 0\nComp A a b = (i : 𝕀) → same A [ i = 0 ↦ a | i = 1 ↦ b ]\n\ndata S : Type 0 where\n  base : S\n  c : Comp S base base\n";
    let definition = |why: &str| json!({ "code": "constructor-ends-in-a-definition", "definition": admitted("Comp"), "declared": bare("S"), "why": { "form": why } });
    let e = first_error(&text).expect("refused");
    let e = first_error(text)?;
    let found: Vec<(&str, String)> = (checked.decls.iter())
    let found: Vec<String> = (rows.iter())
    let line = json!({ "form": "lines" });
    let mut json = in_the_report(&e, text);
    let mut o = json!({});
    let mut refused = checked.decls.iter().rev().filter_map(|d| d.errors.first());
    let mut wrong = Vec::new();
    let mut wrong = Vec::new();
    let never = |argument: &str, of: &str, it_is: &str| json!({ "code": "implicit-argument-that-is-never-inferred", "argument": bare(argument), "of": bare(of), "it_is": { "form": it_is } });
    let rest = words
    let rows = [
    let rows = rows
    let s = json!([bare("S")]);
    let s = |ty: &str| {
    let same = "abbrev same : Type 0 → Type 0\nsame X = X\n\n";
    let same = found.len() == said.len()
    let Some(matter) = e.message.matter() else {
    let src: &'static str = Box::leak(src.to_string().into_boxed_str());
    let target = |indices: usize, fault: Value| json!({ "code": "target-not-as-declared", "sort": bare("T"), "indices": indices, "fault": fault });
    let text = fam_with_the_face("fcoe 0 1 (z. Fam) v0");
    let three = " : (A : Type 0) → A → A → Type 0";
    let with = |signature: &str, body: &str, applied: &str| {
    let words = e.words().into_owned();
    let words = e.words().into_owned();
    let wrong: Vec<String> = (0..found.len().max(said.len()))
    match (wanted, found) {
    matter
    Ok((e.span.text(text).to_string(), json))
    refused
    rest.map_or_else(|| words.clone(), |it| it.1.to_string())
    }
    }
    }
    }
    }
    }
    }
    };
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! no word prints. Each text also goes through old beside new (`ElabError::of_checked`) and the audits of the message, which run where its words are asked for.
//! The findings that `elab/decl.rs` makes, each on a real text: what a Rust caller gets, field by field. EVERY FIELD IS ASSERTED, through the report's `matter`: nothing else reads those that
/// [`hold_words`] for one text with many declarations: `said` has, for EACH declaration of `text` that has an error, in the text's order, its name and the whole of what its first error says was found.
/// `data Fam : ℕ → Type 0` with a point at `zero`, and then a path constructor whose face at `i = 0` is `face`.
/// `data S` with a point `base` and then the constructor `c` of the type `ty`.
/// `data S` with a point, a successor, an infinitary constructor and a loop, and then a path constructor over a field `f : ℕ → S` whose face at `i = 0` is `face`.
/// A constructor's dimensions out of their place.
/// A path-type definition at the end of a constructor's type, applied wrongly.
/// A target `X p̄ ē` that is not as the declaration gives it, and a recursive field's binder.
/// An admitted item of the module that a lone text is.
/// An earlier constructor in a face, with another number of arguments or of names bound than it has: the three places of the one finding, and the two of the other.
/// application whose first or last part stands in brackets begins or ends inside the bracket, which is nothing to pin.)
/// Binders that a declaration does not take, an implicit field that nothing determines, and a name that was not admitted.
/// Holds each row, a text with the place of its error ([`first_error`]) and that error's matter, and tells of all that fail together. (Of a text that is wanted as `abc…` only the beginning is held, and of `…` nothing: the place of an
/// Holds THE WORDS of the rows that [`hold`] holds the data of: `said` is, in the rows' order, the whole of what each row's error says was found, in antt's syntax, without its advice. Other tests hold parts of
/// In a `mutual` block the sentences name every type of the block, and so does the datum.
/// such sentences. Once the expression that made a message before is deleted (docs/elaborator/messages-as-data.md, section 6), nothing else holds one whole. It tells of all that fail together, each as a Rust string.
/// That error of `text`: the text at its place, and its matter ([`in_the_report`]).
/// The `data` declarations of a `mutual` block that do not agree.
/// The `matter` of `e`, an error of `text`, as `antt report` writes it (`report::matter_json`), but that a place is the text that stands there, and a term its text.
/// The arguments of an earlier constructor, and of a recursive field, in a face.
/// The first error of the last declaration of `text` that has one; `Err`: there is none, and why.
/// The line of an `fcoe` in a face is read as a target, and what is refused of it is told with a clause in front. That clause is no datum yet: the message says that it says more than its matter.
/// The patterns of a clause that is all variables, against its function's signature.
/// The three places that find a field after a dimension: in the dimension's own telescope, after its arrow, and inside the line of an extension type.
/// What a constructor's type ends in, where that is not its target.
/// What a face cannot be.
/// What is being declared, or bound, as the report's `matter` has a name: it has no whole name.
/// What lies in no universe where a declaration wants a type in one; and a declaration's type that is no universe.
/// Whether `found` is what is `wanted`; of a string that is wanted as `abc…`, whether it begins so. Where `…` alone is wanted, anything but `null` agrees.
/// Why a definition that a constructor's type ends in is no path type: no word says it.
fn a_constructors_dimensions_out_of_place() {
fn a_field_after_a_dimension() {
fn a_path_type_applied_wrongly() {
fn a_target_that_is_not_as_declared() {
fn agrees(wanted: &Value, found: &Value) -> bool {
fn an_earlier_constructors_arity_in_a_face() {
fn an_implicit_argument_that_no_use_can_give_has_its_data() {
fn arguments_in_a_face_that_are_not_plain() {
fn binders_and_names_that_a_declaration_does_not_take() {
fn check(src: &str) -> Checked {
fn fam_with_the_face(face: &str) -> String {
fn s_with(ty: &str) -> String {
fn s_with_the_face(face: &str) -> String {
fn the_data_declarations_of_a_block_that_do_not_agree() {
fn the_line_of_an_fcoe_in_a_face_is_told_with_a_clause_in_front() {
fn the_patterns_of_a_clause_of_variables() {
fn the_types_of_a_block_are_all_declared() {
fn what_a_constructors_type_ends_in() {
fn what_a_declaration_wants_in_a_universe() {
fn what_a_face_cannot_be() {
fn why_a_definition_is_no_path_type() {
pub(super) const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
pub(super) const PATH: &str = "infix 4 ◌≡◌\nabbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = Path A a b\n\n";
pub(super) fn admitted(spelled: &str) -> Value {
pub(super) fn bare(spelled: &str) -> Value {
pub(super) fn first_error(text: &str) -> Result<crate::elab::error::ElabError, String> {
pub(super) fn found(text: &str) -> Result<(String, Value), String> {
pub(super) fn hold(rows: &[(&str, &str, Value)]) {
pub(super) fn hold_said(text: &str, said: &[(&str, &str)]) {
pub(super) fn hold_words(rows: &[(&str, &str, Value)], said: &[&str]) {
pub(super) fn in_the_report(e: &crate::elab::error::ElabError, text: &str) -> Value {
pub(super) fn past_what_to_write(words: String) -> String {
use crate::message::{Door, Since};
use crate::session::{CheckOptions, Checked, check_file_with};
use serde_json::{Value, json};
use super::renumbered;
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
