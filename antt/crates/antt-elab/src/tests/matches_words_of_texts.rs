



































































































































































                    "an argument in both",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nf : Bool → (k : 𝕀) → [ k = 0 ] → ℕ\nf b k = elim b [ true ↦ zero | false ↦ zero ]\n",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nf : Bool → (k : 𝕀) → [ k = 0 ] → ℕ\nf b k = go b\n  where\n    go : Bool → ℕ\n    go true = zero\n    go false = zero\n",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A : Type 0) where\n  mutual\n    sizeT : Tree A → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest A → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
                    "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmutual\n  sizeT : {X : Type 0} → Tree X → ℕ\n  sizeT (node a f) = suc (sizeF f)\n  sizeF : {X : Type 0} → Forest X → ℕ\n  sizeF fnil        = zero\n  sizeF (fcons t f) = sizeT t\n",
                    "names alone, a helper under where",
                    "names alone, elim in the body",
                    "the function that is called matches there",
                    "the module's in both",
                    "the part is passed where it matches",
                    "{indent}g : {index}ℕ → {ty} → ℕ\n{first}{indent}g a ({slip}) = {body}\n{indent}g a ({step} n) = {call}\n"
                    r#"mutual
                    r#"mutual
                "a (suc m) y",
                "a constructor in every clause",
                "a constructor in every clause",
                "a variable of the pattern is passed",
                "a variable there, and the function outside the block",
                "a",
                "a",
                "after the block",
                "after the block",
                "after the block",
                "b",
                "before the block",
                "both as a module's parameters",
                "both pass a variable of the pattern",
                "both recurse on one type",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata ⊥ : Type 0 where\n\nf : ⊥ → (k : 𝕀) → [ k = 0 ] → ℕ\nf y k = let z = zero in elim y [ ]\n",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ\nf i y = elim y [ zero ↦ zero | suc n ↦ n ]\n",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → (i : 𝕀) → ℕ [ i = 0 ↦ zero ] → ℕ\nf zero i x = zero\nf (suc n) i x = f n i x\n",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmod _ (k : 𝕀) (s : ℕ [ k = 0 ↦ zero ]) where\n  mutual\n    f : ℕ → ℕ\n    f zero = zero\n    f (suc n) = g n\n\n    g : ℕ → ℕ\n    g zero = zero\n    g (suc n) = f n\n",
                "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A : Type 0) where\n  mutual\n    sizeT : Tree A → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest A → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
                "f _ (both (suc _) _) = zero",
                "f _ (both zero (suc _)) = zero",
                "f",
                "f",
                "f",
                "f",
                "f",
                "f",
                "f",
                "f",
                "f",
                "g a b",
                "g n (suc zero)",
                "g n zero",
                "g",
                "g",
                "g",
                "g",
                "g",
                "g",
                "in `{}` [{}]: {}; WRITE: {}\n",
                "its body in place of the call, and itself after the block",
                "its body in place of the call, and itself after the block",
                "k",
                "k",
                "k",
                "k",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-function-has-no-argument-to-recurse-on",
                "match-mutual-functions-recurse-on-unrelated-types",
                "match-no-choice-of-arguments-serves-the-calls",
                "match-no-choice-of-arguments-serves-the-calls",
                "match-no-choice-of-arguments-serves-the-calls",
                "match-no-choice-of-arguments-serves-the-calls",
                "named, and taken apart in the body",
                "on the left",
                "one of the two is changed",
                "one of the two is changed",
                "one of the two is changed",
                "one of the two is changed",
                "that argument is declared first",
                "the pattern's own variable at the argument that gets smaller",
                "the same parameters",
                "the value written out",
                "under a let",
                "{others}{data}mutual\n  f : {index}ℕ → {its_ty} → ℕ\n  f a {its_base} = a\n  f a ({its_step} n) = g a n\n{}",
                (
                (
                (
                (
                (
                (
                )
                ),
                ),
                ),
                ),
                ),
                ),
                abbrev Loop : ℕ → Type 0\nLoop n = (i : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ]\n\n";
                advice: e.advice().unwrap_or_default(),
                code: e.message.matter().map_or("", |m| m.code()),
                data W : Two zero zero → Type 0 where\n  w : (x : ℕ) → W (c zero (suc x))\n";
                declaration: d.name.clone(),
                finding: e.message.finding(),
                format!(
                format!("{said}\n  {case} ↦ …")
                g("  ", "f a n")
                kind: e.kind.name(),
                let body = if slip.contains(" n") { call } else { "zero" };
                let first = format!("{indent}g a {base} = a\n");
                let first = if in_place_of_a_case { "" } else { &first };
                r#"f : (ℕ → ℕ) → ℕ
                r#"f : ℕ → ℕ
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                r#"mutual
                sides: (e.expected(), e.actual()),
                span: (e.span.start, e.span.end),
                t.declaration, t.code, t.finding, t.advice
                words: e.words().into_owned(),
            !t.words.contains("match first on the argument"),
            !t.words.contains("write the type or the argument that"),
            "  b : ℕ → ℕ\n  b zero = zero\n  b (suc n) = b n\n  a : ℕ → Vec two → ℕ\n  a zero (cons x xs) = x\n  a (suc n) v = b n",
            "(`H` holds what the recursion gives at the smaller parts of its argument",
            "(a b : (ℕ → ℕ) × ℕ) (n : ℕ)",
            "(a b : Box) (n : ℕ)",
            "(a b : Box) (n : ℕ)",
            "(a b : Box) (n : ℕ)",
            "(a b : Box) (n : ℕ)",
            "(a b : T) (n : ℕ)",
            "(left b : Box) (n : ℕ)",
            "(many b n).0",
            "(many b n).0.0",
            "(many b n).left",
            "(many b n).left",
            "(many b n).left",
            "(many b n).left",
            "(many b n).left",
            "(step a).left",
            "(step a).left",
            "(un (mk a)).left",
            "`(x : ℕ) × Vec x` has 2",
            "`(x : ℕ) → Vec x`",
            "`a` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: a recursion on argument 1 of `a` would have to be the function's first match, because the type is declared in a `mutual` block that has a path constructor, and some clause writes no constructor there",
            "`f` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: no clause of it matches an argument on a constructor",
            "`f` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: no clause of it matches an argument on a constructor",
            "`f` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: the type of argument 1 of `f` is no data type",
            "`g` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: no clause of it matches an argument on a constructor",
            "`g` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: no clause of it matches an argument on a constructor",
            "`g` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: no clause of it matches an argument on a constructor",
            "`k` stands in a `mutual` block, each of whose functions recurses on one of its arguments, and it has none to recurse on: no clause of it matches an argument on a constructor",
            "`Vec n × ℕ × ℕ` has 3",
            "`Vec n × ℕ × ℕ` has 3",
            "`{ -n = …}` is written too late: constructor `mk`'s implicit `{ -n}` comes earlier",
            "`{B}`: the signature has no implicit `B` at this position",
            "a `where` function that takes `D` and then `d` as arguments",
            "a b n",
            "a b n",
            "a b n",
            "a b n",
            "a b n",
            "a b n",
            "a call gets smaller only at an argument before which another is matched in every clause",
            "a call gets smaller only at an argument on which the function that it calls does not match",
            "a call gets smaller only from an argument on which its own function cannot recurse",
            "a call into a function at an argument from which that function's own call does not get smaller",
            "a case two deep",
            "a constructor pattern at a function type",
            "a function that matches nothing, and that nothing of the block calls; no call is at fault",
            "a function that matches nothing, and that the block calls",
            "a function that matches nothing, calls the block and is called by it",
            "a function's call of itself and its call of another get smaller from two arguments",
            "a function's call of itself passes a part of another argument's pattern",
            "a function's call of itself, in a path constructor's clause, passes no part (no variable of that pattern is at the function's own type: what is admitted is the value written out)",
            "a later function's call of an earlier one passes no part of its clause's patterns; the earlier function's call is blameless",
            "a tuple pattern is no constructor's",
            "a.0",
            "a.0.0",
            "a.left",
            "abbrev many : (ℕ → ℕ) × ℕ → ℕ → (ℕ → ℕ) × ℕ\nmany b zero = b\nmany b (suc n) = many b n\nf : (a b : (ℕ → ℕ) × ℕ) (n : ℕ) → Eq a (many b n) → ℕ\nf a b n rfl = zero\n",
            "abbrev T : Type 0\nT = ((ℕ → ℕ) × ℕ) × ℕ\nabbrev many : T → ℕ → T\nmany b zero = b\nmany b (suc n) = many b n\nf : (a b : T) (n : ℕ) → Eq a (many b n) → ℕ\nf a b n rfl = zero\n",
            "an implicit field",
            "an operator",
            "and with as many fields",
            "at `{}`: {}",
            "at argument 1 the call `flat (xs ∷ [])` neither gets smaller",
            "bare : Fun",
            "bare = elim [ zero ↦ zero | suc n ↦ n ]",
            "bind `n'` on the left, as in `f (suc m) (s≤s {n = n'} q)`, and write argument 1 out at the call `f m (mk _ _ q)`, as `{n = g n'}`, or declare it after",
            "c : ℕ → Shut → ℕ\n  c zero b = elim b [ ]\n  c (suc n) b = d n\n  d : ℕ → ℕ\n  d zero = zero\n  d (suc n) = d n\n",
            "c : ℕ → Shut → ℕ\n",
            "c zero b = zero\nc (suc n) b = elim b [ ]\n",
            "cases 1, 2 all match `mk {n = n} y`",
            "cases 1, 2 all match `nil`",
            "cases 1, 2 all match `zero`",
            "cases 2, 3 all match `cons {n = n'} y zs`",
            "cases 2, 3 all match `loop j`",
            "cases 2, 3 all match `mk (suc b)`",
            "cases 2, 3 all match `suc m`",
            "cases 3, 4 all match `nil`",
            "cases 3, 4 all match `suc (suc m)`",
            "change one of the calls `g a b`, `f b a`, or the patterns of its clause, so that all of them get smaller along one argument of each function",
            "change one of the calls `g a`, `f (suc (suc a)) b`, or the patterns of its clause, so that all of them get smaller along one argument of each function",
            "change one of the calls `g a`, `g b`, or the patterns of its clause, so that all of them get smaller along one argument of each function",
            "change one of the calls `g n (suc zero)`, `g (suc (suc a)) b`, or the patterns of its clause, so that all of them get smaller along one argument of each function",
            "change the call `both (n + n) m` so that at argument 1 it passes a proper part of its clause's pattern, or that pattern again",
            "cons x xs",
            "cons x xs",
            "cons x xs",
            "cons x xs",
            "cons x xs",
            "constructor `mk` has no implicit argument `{ -m}` before its next explicit argument",
            "data A : Type 0 where\n  mk : ℕ → ℕ → A\ndata B : ℕ → Type 0 where\n  mk : {n : ℕ} → ℕ → B n\nf : (k : ℕ) → B k → ℕ\nf k b = elim b as (λ j _. ℕ) [ mk x ↦ x | mk y ↦ y ]\n",
            "data A : Type 0 where\n  mk : ℕ → ℕ → ℕ → A\ndata B : ℕ → Type 0 where\n  mk : {n : ℕ} → ℕ → ℕ → B n\nf : (k : ℕ) → B k → ℕ\nf k b = elim b as (λ j _. ℕ) [ mk zero y ↦ y ]\n",
            "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\nf : (n : ℕ) → Vec ℕ n → ℕ\nf n xs = elim xs as (λ k _. ℕ) [ nil ↦ zero | cons x ys ↦ x | cons y zs ↦ y ]\n",
            "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\nf : (n : ℕ) → Vec ℕ n → ℕ\nf n xs = elim xs as (λ k _. ℕ) [ nil ↦ zero | cons zero ys ↦ zero ]\n",
            "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\nf : List ℕ → ℕ\nf xs = elim xs as (λ _. ℕ) [ nil ↦ zero | nil ↦ zero | cons x ys ↦ x ]\n",
            "data LList {ℓ} (A : Type ℓ) : Type ℓ where\n  lnil : LList A\n  lcons : A → LList A → LList A\n\nt : ℕ\nt = elim lnil [ lnil ↦ zero | lcons _ _ ↦ zero ]\n",
            "data LU {ℓ} : Type ℓ where\n  lu : LU\n\nt : ℕ → ℕ\nt n = let p : LU × ℕ = elim n [ zero ↦ (lu, zero) | suc k ↦ (lu, k) ] in zero\n",
            "data P : Type 0 where\n  mk : ℕ → P\ndata Q : Type 0 where\n  mq : ℕ → Q\nf : P → Q → ℕ\nf p q = elim p as (λ _. ℕ) [ mk zero ↦ elim q as (λ _. ℕ) [ mq k ↦ k ] ]\n",
            "data P : Type 0 where\n  mk : ℕ → P\ndata Q : Type 0 where\n  mq : ℕ → Q\nf : P → Q → ℕ\nf p q = elim p as (λ _. ℕ) [ mk zero ↦ elim q as (λ _. ℕ) [ mq k ↦ k ] | mk (suc a) ↦ a | mk (suc b) ↦ b ]\n",
            "data P : Type 0 where\n  mk : ℕ → ℕ → P\nf : P → ℕ\nf p = elim p as (λ _. ℕ) [ mk zero zero ↦ zero ]\n",
            "data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\nf : S¹ → ℕ\nf x = elim x as (λ _. ℕ) [ base ↦ zero | loop i ↦ zero | loop j ↦ zero ]\n",
            "data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\nf : (n : ℕ) → Vec ℕ n → ℕ\nf n xs = elim xs as (λ k _. ℕ) [ nil ↦ zero | cons zero ys ↦ zero ]\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A : Type 0) where\n  abbrev mutual\n    sizeT : {X : Type 0} → Tree X → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest A → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc  : ℕ → ℕ\n\nmutual\n  data Tree (A : Type 0) : Type 0 where\n    node : A → Forest A → Tree A\n  data Forest (A : Type 0) : Type 0 where\n    fnil  : Forest A\n    fcons : Tree A → Forest A → Forest A\n\nmod _ (A B : Type 0) where\n  abbrev mutual\n    sizeT : Tree A → ℕ\n    sizeT (node a f) = suc (sizeF f)\n    sizeF : Forest B → ℕ\n    sizeF fnil        = zero\n    sizeF (fcons t f) = sizeT t\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Bool : Type 0 where\n  true : Bool\n  false : Bool\n\nf : Bool → (k : 𝕀) → [ k = 0 ] → ℕ\nf true k = zero\nf false k = zero\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata T : ℕ → Type 0 where\n  a : (n : ℕ) → T n\n  w : {{n : ℕ}} → T n → T n\n  q : {{n : ℕ}} (x : T n) → Prim.Path (T n) (w x) (fcoe 0 1 (k. T n) (w x))\n\nf : {ty} → ℕ\nf (a m) = zero\nf (w x) = f x\nf (q x i) = f x\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata ⊥ : Type 0 where\n\nf : ⊥ → (k : 𝕀) → [ k = 0 ] → ℕ\nf y k = elim y [ ]\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nf : ℕ → (i : 𝕀) → ℕ [ i = 0 ↦ zero ] → ℕ\nf zero = λ i x. zero\nf (suc n) = λ i x. f n i x\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ng : (i : 𝕀) ({args} : ℕ) (e : Id ℕ c n) (y : ℕ [ i = 0 ↦ {at} ]) → ℕ\ng i {args} {rest}\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  f : ℕ → (k : 𝕀) → (s : ℕ [ k = 0 ↦ zero ]) → ℕ\n  f zero = λ k s. zero\n  f (suc n) = λ k s. g n k s\n\n  g : ℕ → (k : 𝕀) → (s : ℕ [ k = 0 ↦ zero ]) → ℕ\n  g zero = λ k s. zero\n  g (suc n) = λ k s. f n k s\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata F : ℕ → Type 0 where\n  f : (n : ℕ) → F n\ndata St : Type 0 where\n  mk : {{n : ℕ}} → F n → ℕ → St\nrun : St → ℕ\nrun (mk {{n}} x zero) = n\nrun (mk {{n}} x (suc k)) = run (mk {field}(f (suc n)) k)\n"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata I : ℕ → Type 0 where\n  i : (k : ℕ) → I k\ndata V2 : Type 0 where\n  mk : { -n : ℕ} → I -n → { -m : ℕ} → I -m → V2\n\nf : V2 → ℕ\nf (mk x { -n = a} y) = zero\n",
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata I : ℕ → Type 0 where\n  i : (k : ℕ) → I k\ndata V2 : Type 0 where\n  mk : { -n : ℕ} → I -n → { -m : ℕ} → I -m → V2\n\nf : V2 → ℕ\nf (mk { -m = a} x y) = zero\n",
            "declare `add` before the block".to_string(),
            "declare `f` after the block",
            "declare `f` before the block",
            "declare `g` after the block",
            "declare `h` before the block".to_string(),
            "declare `h` before the block".to_string(),
            "declare `h`, `via` before the block, in this order, with `mutual` only around those calling each other".to_string(),
            "declare `k` after the block",
            "declare `k` as a module's parameter, and with it every other argument that is a dimension or stands at a pretype",
            "declare `k` before the block: the block's functions do not all call each other; or let every function of the block recurse on one type, or on types of one `mutual` block",
            "declare `main` after the block".to_string(),
            "declare `s` as a module's parameter, with whatever its type names, if every call passes it on as it is; else give it the type `ℕ`"
            "declare argument 2 before the other arguments of `a`",
            "e : (n : ℕ) → Vec (1 ⊕ n) → ℕ",
            "e n v = elim v [ cons x xs ↦ x ]",
            "each call can be served, and the two cannot be served together",
            "each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: `g a b` passes, at argument 1 of `g`, a proper part of the pattern at argument 1 of `f`, or at argument 2 of `g`, a proper part of the pattern at argument 2 of `f`; `f b a` passes, at argument 2 of `f`, a proper part of the pattern at argument 1 of `g`, or at argument 1 of `f`, a proper part of the pattern at argument 2 of `g`",
            "each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: `g a` passes, at argument 1 of `g`, a proper part of the pattern at argument 1 of `f`; `f (suc (suc a)) b` gets smaller at argument 2 of `f`",
            "each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: `g a` passes, at argument 1 of `g`, a proper part of the pattern at argument 1 of `f`; `g b` passes, at argument 1 of `g`, a proper part of the pattern at argument 2 of `f`",
            "each function of a `mutual` block recurses on one of its arguments, and no choice of those arguments serves these calls together: `g n (suc zero)` passes, at argument 1 of `g`, a proper part of the pattern at argument 1 of `f`; `g (suc (suc a)) b` gets smaller at argument 2 of `g`",
            "elim (g (λ x. elim e [ ]) t) [ zero ↦ zero | suc k ↦ k ]",
            "elim (none t) [ nil ↦ zero | cons zero r ↦ zero | cons (suc k) r ↦ k ]",
            "f (mk _) b n rfl",
            "f : (n : ℕ) → Fin n → ℕ\nf zero i = elim i [ ]\nf (suc n) i = n\n",
            "f : (p : R × ℕ) → H p.0.x → ℕ\nf (q , n) (holds zero) = zero\n",
            "f : (p : R) → G p.x p.y → ℕ\nf _ (both zero zero) = zero\n",
            "f : (p : R) → G zero p.y → H p.x → ℕ\nf p (both _ _) (holds (suc k)) = k\n",
            "f : (p : R) → H (same p.y) → ℕ\nf p (holds zero) = zero\n",
            "f : (p : R) → H p.y → ℕ\nf p (holds zero) = zero\n",
            "f : (p : R) → H p.y → ℕ\nf p (holds zero) = zero\nf p (holds (suc zero)) = zero\n",
            "f : (p : ℕ × E) → H p.0 → ℕ\nf p (holds zero) = zero\n",
            "f : (p : ℕ × ℕ) → H p.1 → ℕ\nf p (holds zero) = zero\n",
            "f : ℕ → ℕ\nf n = elim n as (λ _. ℕ) [ zero ↦ zero | suc k ↦ k | suc m ↦ n ]\n",
            "f : ℕ → ℕ\nf n = elim n as (λ _. ℕ) [ zero ↦ zero | suc zero ↦ n ]\n",
            "f : ℕ → ℕ\nf n = elim n as (λ _. ℕ) [ zero ↦ zero | suc zero ↦ n | suc (suc k) ↦ k | suc (suc m) ↦ m ]\n",
            "f : ℕ → ℕ\nf n = elim n as (λ _. ℕ) [ zero ↦ zero | zero ↦ n | suc k ↦ k ]\n",
            "f a b _ n rfl rfl",
            "f a b n rfl",
            "f a b n rfl",
            "f a b n rfl",
            "f a b n rfl",
            "f left b n rfl",
            "f {A = T} [] m = zero\nf {A = T} (cons x xs) m = zero\n",
            "f {B = T} [] m = zero\nf {B = T} (cons x xs) m = zero\n",
            "fst (a , b) = a",
            "fst : Two → ℕ",
            "Fun",
            "Fun",
            "g : (i : 𝕀) (q : ℕ) (s : ℕ [ i = 0 ↦ zero ]) (x : Lz (suc q) s) → ℕ\ng i q s (z0 k m) = zero\ng i q s (z1 k m t) = suc (g i k s t)\n",
            "g : (i : 𝕀) (q : ℕ) (s : ℕ) (x : Lz (suc q) s) → ℕ\ng i q s (z0 k m) = zero\ng i q s (z1 k m t) = suc (g i k s t)\n",
            "g : List ℕ → ℕ\ng [] = zero\ng (x ∷ []) = g [] + zero\ng (x ∷ y ∷ []) = g (y ∷ []) + y\ng (x ∷ y ∷ z ∷ zs) = g (y ∷ z ∷ zs) + g zs\n",
            "give it as `g {A = …}`",
            "give it as `none {A = …}`",
            "give it as `on {A = …}`",
            "give parameter 1 of the recursion's type in the same way in every function of the block",
            "give the types on which the block's functions recurse the same parameters",
            "gives `x`, where `suc c` is wanted",
            "gives `x`, where `suc n'` is wanted",
            "gives `y`, where `suc n'` is wanted",
            "go : List ℕ → List (List ℕ) → ℕ\ngo [] [] = zero\ngo [] (xs ∷ xss) = go xs xss\ngo (x ∷ xs) xss = x + go xs xss\nflat : List (List ℕ) → ℕ\nflat xss = go [] xss\n",
            "h (suc n) b = zero",
            "h (suc n) c = zero"
            "h zero b = zero",
            "h zero c = zero",
            "has 1 index. A motive binds the indices first, then the value: `as (λ i x. …)`.)",
            "has 2 indices. A motive binds the indices first, then the value: `as (λ i1 i2 x. …)`.)",
            "hd (cons x xs) = x",
            "hd : Vec two → ℕ",
            "if the call passes an end of `mbp`, or a part of one, write the call's value in its place (define it above if it is long): an end is no part of the pattern. Else write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call",
            "index 2 of its type holds `s`, a variable at the pretype `ℕ [ i = 0 ↦ 0 ]`: a recursion binds the variables in its argument's indices again, and one at a pretype cannot be bound again",
            "infixr 5 ◌∷◌\ndata L : Type 0 where\n  [] : L\n  ◌∷◌ : ℕ → L → L\nf : L → ℕ\nf xs = elim xs as (λ _. ℕ) [ [] ↦ zero | zero ∷ ys ↦ zero ]\n",
            "It passes a variable that a case of an `elim` binds",
            "k : ((x : ℕ) → Vec x) → ℕ\nk zero = zero\n",
            "k : (n : ℕ) → (i : 𝕀) → (b : ℕ) → ℕ [ i = 0 ↦ n ]\nk _ i zero = zero\nk _ i (suc b) = zero\n",
            "k : (n : ℕ) → Vec (suc n) → (a : ℕ) → Loop n\nk n (cons x xs) a j = x\n",
            "k : (n : ℕ) → Vec n → (a b : ℕ) → Loop n\nk n nil a b j = a\nk n (cons x xs) a b j = n\n",
            "k : (n : ℕ) → Vec n → Vec n → Loop n\nk n nil nil j = n\nk n (cons x xs) (cons y ys) j = y\n",
            "k : (n : ℕ) → Vec n → ℕ → Loop n\nk n nil b j = n\nk _ (cons x xs) zero j = x\nk _ (cons {n = c} x xs) (suc b) j = suc c\n",
            "k : (n : ℕ) → Vec n → ℕ → Loop n\nk n nil b j = n\nk n (cons x xs) zero j = x\nk n (cons x xs) (suc b) j = n\n",
            "k : (n b : ℕ) → Loop n\nk _ zero j = zero\nk zero (suc b) j = zero\nk (suc m) (suc b) j = suc m\n",
            "k : (n m : ℕ) → Vec n × ℕ × ℕ → ℕ\nk _ zero (a, b) = zero\nk w (suc m) (a, b, c) = zero\n",
            "k : (p : ℕ × ℕ) → (i : 𝕀) → (b : ℕ) → ℕ [ i = 0 ↦ p.0 ]\nk (_, c) i zero = zero\nk (_, c) i (suc d) = zero\n",
            "k : (p : ℕ × ℕ) → (i : 𝕀) → (b : ℕ) → ℕ [ i = 0 ↦ p.0 ]\nk (a, c) i zero = zero\nk (a, c) i (suc d) = zero\n",
            "k : (x : ℕ) × Vec x → ℕ\nk (a, b, c) = zero\n",
            "k : {n : ℕ} → Vec n × ℕ × ℕ → ℕ\nk (a, b) = zero\n",
            "left b n",
            "left.left",
            "LU { ▢ }",
            "match on argument 1 in the clauses of `g`, or pass the part of the pattern at an argument on which `g` matches",
            "match-call-beside-a-dimension-or-an-argument-at-a-pretype",
            "match-equation-solves-a-variable-by-what-stands-after-it"
            "match-equation-solves-a-variable-by-what-stands-after-it"
            "match-goal-is-no-function",
            "match-implicit-field-named-out-of-order",
            "match-implicit-field-named-out-of-order",
            "match-index-of-the-recursion-is-neither-fixed-nor-a-variable"
            "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype",
            "match-mutual-function-has-no-argument-to-recurse-on",
            "match-mutual-functions-differ-in-parameters",
            "match-mutual-functions-differ-in-parameters",
            "match-mutual-functions-differ-in-the-kind-of-a-parameter",
            "match-mutual-functions-recurse-on-unrelated-types",
            "match-no-choice-of-arguments-serves-the-calls",
            "match-not-structural",
            "match-not-structural",
            "match-not-structural",
            "match-on-no-data-type",
            "match-pattern-at-a-pretype",
            "match-proof-among-the-arguments",
            "match-proof-among-the-arguments",
            "match-tuple-pattern-at-no-record",
            "mix : ℕ → List ℕ → List ℕ → List ℕ\nmix zero xs ys = []\nmix (suc k) [] ys = ys\nmix (suc k) (x ∷ xs) ys = x ∷ mix k ys xs\n",
            "mod _ (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) where\n  g : (q : ℕ) (x : Lz (suc q) (suc s)) → ℕ\n  g q (z0 k m) = zero\n  g q (z1 k m t) = suc (g k t)\n",
            "mod _ (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) where\n  g : (q : ℕ) (x : Lz (suc q) s) → ℕ\n  g q (z0 k m) = zero\n  g q (z1 k m t) = suc (g k t)\n",
            "mod _ (i : 𝕀) (s : ℕ [ i = 0 ↦ zero ]) where\n  g : (q : ℕ) (x : Lz (suc q) s) → ℕ\n  g q (z0 k m) = zero\n  g q (z1 k m t) = suc (g k t)\n",
            "mod _ (i : 𝕀) where\n  g : (q : ℕ) (s : ℕ [ i = 0 ↦ zero ]) (x : Lz (suc q) (suc s)) → ℕ\n  g q s (z0 k m) = zero\n  g q s (z1 k m t) = suc (g k s t)\n",
            "mod _ (i : 𝕀) where\n  g : (q : ℕ) (s : ℕ [ i = 0 ↦ zero ]) (x : Lz (suc q) s) → ℕ\n  g q s (z0 k m) = zero\n  g q s (z1 k m t) = suc (g k s t)\n",
            "mod _ (i : 𝕀) where\n  g : (q : ℕ) (s : ℕ) (x : Lz (suc q) (suc s)) → ℕ\n  g q s (z0 k m) = zero\n  g q s (z1 k m t) = suc (g k s t)\n",
            "mod _ (i : 𝕀) where\n  g : (q : ℕ) (s : ℕ) (x : Lz (suc q) s) → ℕ\n  g q s (z0 k m) = zero\n  g q s (z1 k m t) = suc (g k s t)\n",
            "more : ℕ → Fun",
            "more zero b = b\nmore (suc a) b = a",
            "move `{ -m = …}` right",
            "move `{ -n = …}` left",
            "mutual",
            "mutual-functions-in-different-universes",
            "mutual\n  ",
            "mutual\n  data Tree : Type 0 where\n    leaf : ℕ → Tree\n    node : Forest → Tree\n\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\na : Tree → ℕ\na t = elim t as (λ _. ℕ) (λ _. ℕ) [ leaf n ↦ n | node (f → h) ↦ h | nil ↦ zero | nil ↦ zero | cons u (g → k) ↦ k ]\n",
            "name argument 2 (`y`), and take it apart in the body",
            "name one of the implicit arguments that the signature has at this position: {names}"
            "Nat",
            "no call in the whole block",
            "of two such calls the first in the text is told",
            "on (elim [ zero ↦ zero | suc k ↦ k ])",
            "on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block; ",
            "on the face `j = 0` the case `k n (cons {n = n'} x xs) a j` gives `x`, where `n` is wanted",
            "on the face `j = 0` the case `k n nil a b j` gives `a`, where `0` is wanted",
            "other : P three → ℕ",
            "other x = elim x [ ]",
            "other x = elim x [ ]",
            "pass `f`, at an argument on which it matches, a variable that a pattern of the clause binds at a recursive field",
            "pass `f`, at an argument on which it matches, a variable that a pattern of the clause binds at a recursive field",
            "pattern abbrev any : (m : ℕ) → H m\nany m = holds m\nf : (p : R) → H p.y → ℕ\nf p (holds zero) = zero\n",
            "pattern-at-no-function-type",
            "pred : Nat → ℕ",
            "pred zero = zero\npred (suc n) = n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub f : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) → ℕ\nf i zero = zero\nf i (suc n) = n\n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\npub data E2 : ℕ × ℕ → Type 0 where\n  c2 : (c d : ℕ) → E2 (c , d)\n{marks} swp : ℕ × ℕ → ℕ × ℕ\nswp x = (x.1 , x.0)\n"
            "put `lnil …` where its data type is known",
            "record Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev step : Box → Box\nstep b = record { left = b.left ; right = suc b.right }\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many (step b) n\ndata P : Type 0 where\n  mk : Box → P\nabbrev un : P → Box\nun (mk x) = x\nf : (p : P) (b : Box) (n : ℕ) → Eq (un p) (many b n) → ℕ\nf (mk a) b n rfl = zero\n",
            "record Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev step : Box → Box\nstep b = record { left = b.left ; right = suc b.right }\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many (step b) n\nf : (a b : Box) (n : ℕ) → Eq (step a) (many b n) → ℕ\nf a b n rfl = zero\n",
            "record Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev step : Box → Box\nstep b = record { left = b.left ; right = suc b.right }\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many (step b) n\nf : (a b : Box) (n : ℕ) → Eq a (many b n) → ℕ\nf a b n rfl = zero\n",
            "record Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev step : Box → Box\nstep b = record { left = b.left ; right = suc b.right }\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many (step b) n\nf : (a b : Box) (n : ℕ) → Eq a (many b n) → ℕ\nf left b n rfl = zero\n",
            "record Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev step : Box → Box\nstep b = record { left = b.left ; right = suc b.right }\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many (step b) n\nf : (a b c : Box) (n : ℕ) → Eq (step a) c → Eq (many b n) c → ℕ\nf a b c n rfl rfl = zero\n",
            "record { x = suc _; .. } ⊕ n = zero"
            "record { x = zero; y = suc _ } ⊕ n = zero",
            "recurse in a function that takes the field as an argument of its own",
            "take : (m n : ℕ) → Vec (m ⊕ n) → Vec m",
            "take `i`, and every argument after it that the body binds, on the left of the `=`",
            "take the arguments by names alone, in one clause (the hypothesis itself takes no pattern), and match in its body, by `elim` or in a helper under `where`",
            "take zero n xs = nil\ntake (suc m) n (cons x xs) = cons x (take m n xs)",
            "the argument `A` of `LList`",
            "the call `a (suc m) y` is not structural: it gets smaller only where the recursion cannot go. What it passes at argument 2 of `a` is a proper part of the pattern at argument 2 of `b`, but a recursion on argument 2 of `a` would have to be the function's first match, because the type is declared in a `mutual` block that has a path constructor, and every clause writes a constructor at an earlier argument too, which is matched first",
            "the call `b x` is not structural: it gets smaller only where the recursion cannot go. What it passes at argument 1 of `b` is a proper part of the pattern at argument 1 of `a`, but a recursion on argument 1 of `a` would have to be the function's first match, because the type is declared in a `mutual` block that has a path constructor, and some clause writes no constructor there",
            "the call `both n (m + m)` gets smaller, but at no place where the recursion can go: at argument 1 the call `both (n + n) m` neither gets smaller nor passes its clause's pattern again",
            "the call `f (n + n)` is not structural: at no argument",
            "the call `f (suc (suc n))` is not structural: nothing that it passes is a proper part of a pattern of the clause in which it stands (antt reads the text of the call against the patterns, and no value)",
            "the call `f (suc n)` is not structural: nothing that it passes is a proper part of a pattern of the clause in which it stands (antt reads the text of the call against the patterns, and no value)",
            "the call `f m n` is not structural: at no argument is what it passes a proper part of that argument's own pattern (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again)",
            "the call `fb A t mb0` is not structural: at no argument is what it passes a proper part of that argument's own pattern (antt reads the text of the call against the patterns; a blank argument counts as what unification forces, any other blank as the pattern again)",
            "the call `g n zero` is not structural: it gets smaller only where the recursion cannot go. What it passes at argument 1 of `g` is a proper part of the pattern at argument 1 of `f`, but no clause of `g` writes a constructor at argument 1",
            "the functions `f`, `k` cannot be compiled together: the arguments on which they recurse are not of one type, nor of types declared in one `mutual` block",
            "the level argument {ℓ} of `LU`",
            "the name stands here with no argument",
            "the one argument with a constructor has a variable in some clause, at a type of a `mutual` block",
            "the outer of two, after the inner was read",
            "the result type `ℕ [ i = 0 ↦ a ]`",
            "the result type `ℕ [ i = 0 ↦ n ]`",
            "the result type `ℕ [ i = 0 ↦ x ]`",
            "the text binds it as `_`",
            "the third function matches nothing; the first two are blameless",
            "the type of what this `elim` matches on here is not yet determined: it waits for `?0`",
            "this pattern's constructor `true` is no constructor of `ℕ`, the type that is matched on here: it belongs to `Bool`"
            "through a helper function that does the inner match and stands in a `mutual` block with `half`",
            "two calls in one clause get smaller from two arguments; the block's third call is not named",
            "two cases of one constructor",
            "two types in scope have a `cons`",
            "two unrelated types: told at the function that differs from the first",
            "Two",
            "w : Vec two → ℕ",
            "w v = go v\n  where\n    go : Vec two → ℕ\n    go (cons x xs) = x",
            "which depends on `n`, declared after argument 1 (`",
            "with a result `F k` (`F` defined by clauses on `k`)",
            "write `f` with its arguments",
            "write a constructor at argument 1 in every clause of `a`",
            "write a constructor at argument 1 in every clause of `a`",
            "write a variable at argument 1 in the clauses of `f`, and match on an argument whose type is a data type, or declare `f` outside the block",
            "write it under a `let`, as in `let z = … in elim y [ ]`",
            "write the body of `g` in place of the calls of it in the block's other functions, and declare it after the block",
            "write the body of `g` in place of the calls of it in the block's other functions, and declare it after the block",
            "write the pattern's own variable at the argument that gets smaller; if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call",
            "{block}  od (suc zero) = true\n  od (suc (suc m)) = ev m\n"
            "{drawn}: {advice}"
            "{function}"
            "{function}"
            "{half}half (suc zero) = zero\nhalf (suc (suc m)) = suc (half m)\nt : Id ℕ (half 4) 2\nt = Id.refl\n"
            "{head}  f (suc m) (s≤s {{n = n'}} q) = f {{n = g n'}} m (mk _ _ q)\n"
            "{i}i {{n = suc n}} (cons x nil) = zero\ni {{n = suc n}} (cons x (cons y ys)) = i ys\n"
            "{i}i {{n = suc n}} (cons x xs) = elim xs as (λ k v. ℕ) [ nil ↦ zero | cons y ys ↦ i ys ]\n"
            "{NAT}data K : Type 0 where\n  {cons}: K\nf : K → ℕ → ℕ\nf x y = elim x [ k0 ↦ zero | _ ↦ elim y [ zero ↦ zero | suc zero ↦ zero | suc (suc n) ↦ n ] ]\n"
            "{no}no {{n = zero}} ez o = elim o [ ]\nno {{n = suc n}} (es o) (os e) = no {{n = n}} e o\n"
            "{ORDINARY}{signature}\n{indent}unfolding {line}\n{clauses}\n"
            "{over}mutual\n  f : ℕ → ℕ\n  f zero = zero\n  f (suc n) = {call}\n  g : ℕ → ℕ → ℕ\n{g}"
            "{over}{declared}\npasted : {binders} → Eq ({one}) ({other}) → ℕ\npasted {names} e = zero\n"
            "{types}mutual\n  half : Ev → ℕ\n  half e0 = zero\n  half (e1 o) = go o\n  go : Od → ℕ\n  go (o1 e) = suc (half e)\n"
            "{}",
            "{}",
            &[
            &[
            &[
            &[
            &["c"],
            &["cons (suc _) ys"],
            &["cons (suc _) ys"],
            &["f (_ , suc _) (holds _) = zero"][..],
            &["f (q , n) (holds (suc _)) = zero"],
            &["f p (both _ _) (holds zero) = zero"],
            &["f p (holds (suc (suc _))) = zero"],
            &["f p (holds (suc _)) = elim p.1 [ ]"],
            &["f p (holds (suc _)) = zero"],
            &["f p (holds (suc _)) = zero"],
            &["f p (holds (suc _)) = zero"],
            &["mk (suc _)"],
            &["mk zero (suc _)", "mk (suc _) _"],
            &["mk {n = n} (suc _) y"],
            &["n"],
            &["n"],
            &["n"],
            &["n"],
            &["n'"],
            &["n'"],
            &["suc (suc _)"],
            &["suc _ ∷ ys"],
            &["two", "three"],
            &["two"],
            &["two"],
            &["two"],
            &["x"],
            &["◌⊕◌"],
            &["◌⊕◌"][..],
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &[(
            &format!("cannot solve the index equation `{one}` = `{other}`: "),
            &format!("{e}let (a, b) = f zero in elim b [ false ↦ a | true ↦ suc a ]\n"),
            &t.advice,
            &t.finding,
            &t.finding,
            &t.finding,
            &t.finding,
            &t.finding,
            &t.words,
            &t.words,
            &t.words,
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
            ("a", "match-no-choice-of-arguments-serves-the-calls", "b x"),
            ("f", "match-no-choice-of-arguments-serves-the-calls", "g a"),
            ("f", "match-no-choice-of-arguments-serves-the-calls", "g a"),
            ("f", "match-not-structural", "f m n"),
            ("fb", "match-not-structural", "fb A t mb0"),
            ("g", "match-not-structural", "f (suc (suc n))"),
            ("g", "match-not-structural", "f (suc n)"),
            (&*t.declaration, &*t.kind, t.code, t.span),
            (declaration, "MissingCases", "match-missing-case", span),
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
            );
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            )],
            ..CheckOptions::on(stack)
            .all(|clause| !clause.contains("◌+´◌+´◌")),
            .and_then(|rest| rest.split_once(" on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block); if the equation is still not solved, "))
            .collect::<Vec<_>>()
            .contains("at no argument is what it passes a proper part"),
            .expect("the refused function comes last");
            .filter(|note| note.kind == crate::report::NoteKind::CasesNotChecked)
            .flatten()
            .for_each(|name| holds(named, &format!("{name}`")));
            .iter()
            .iter()
            .map(|note| note.at.text(&text).starts_with("elim x0"))
            .split_once("\nf : ")
            .unwrap_or_else(|| panic!("{}", t.words));
            // (the note on `f zero ()`, whose words `matter_syntax` holds)
            [clauses],
            [one] => format!("write the case `{one} ↦ …`"),
            [x] => holds(&said, &format!("`{x}` is not in scope here")),
            ],
            ],
            ],
            ],
            _ => (cases.iter()).fold("write the cases:".to_string(), |said, case| {
            _ => assert!(!said.contains("does not paste back"), "{said}"),
            add.clone() + &swapped,
            advice,
            advice,
            all.push(Told {
            allow_holes,
            assert!(all.is_empty(), "{code}: {way}: {}", said(&all));
            assert!(all.is_empty(), "{shows}: {way}:\n{}", said(&all));
            assert!(within, "{block}\n{}", t.words);
            assert_eq!((&*t.declaration, t.code), ("g", lone.code), "{block}");
            at(&text, &t),
            at(&text, &t).starts_with("same"),
            block(&[&add, &swapped]),
            block(&[&f, &g, &len]),
            block(&[&f, &g, &main]),
            block(&[&f, &g]) + &main,
            block(&[&f_h, &g, &h]),
            block(&[&h, &sum]),
            block(&[&h, &ty]),
            block(&[&len, &on_l("len2", "ℕ", "len2 xs"), &lens]),
            block(&[&top, &via, &h]),
            crate::session::Status::Admitted,
            d.status,
            fin("λ i x. ℕ"),
            fin("λ y. ℕ"),
            first.and_then(|e| e.advice()).unwrap_or_default(),
            first.map_or("", |e| e.message.matter().map_or("", |m| m.code())),
            format!(
            format!("(elim x{k} [ zero ↦ zero | suc zero ↦ zero | suc (suc x{next}) ↦ {inner} ])")
            format!("declare `len` before {since}; or let every function"),
            format!("declare `lens` before {since}; or give the types"),
            format!("declare `T` before {since}"),
            format!("{said}: the first takes it, so the others can never apply")
            h.clone() + &block(&[&f_h, &g]),
            h.clone() + &block(&[&sum]),
            h.clone() + &via + &block(&[&top]),
            le("λ i1 i2 x. ℕ"),
            le("λ j. λ y. ℕ"),
            len.clone() + &block(&[&f, &g]),
            lens.clone() + &block(&[&len, &on_l("len2", "ℕ", "len2 xs")]),
            let all = told(&format!("{OVER}{mended}"));
            let all = told(taken);
            let block = format!(
            let g = |indent: &str, call: &str| {
            let lone = the_refusal(&format!("{others}{data}{}", g("", "zero")));
            let next = k + 1;
            let pattern = block.find(&format!("({slip})")).expect("it is there") as u32;
            let t = the_refusal(&block);
            let within = pattern < t.span.0 && t.span.1 <= pattern + 1 + slip.len() as u32;
            none,
            none,
            none,
            none,
            none,
            pasted_until_whole(&text, "", "zero"),
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            r#"mutual
            return rounds;
            status,
            t.advice,
            t.code,
            t.code,
            t.code,
            t.finding,
            t.finding,
            t.words
            t.words
            t.words
            text += &format!("{indent}{clause}\n");
            ty.clone() + &block(&[&h]),
            }),
            });
            };
         abbrev G : {{a b : ℕ}} → ℕ → Two a b → Type 0\nG x (c n y) = Id ℕ x y\n{of_an_equation}g n x y e = elim e as (λ k _. G x k) [ refl ↦ refl ]\n"
        !field.words.contains("has no implicit field called"),
        !in_an_elim.words.contains("`i` is not in scope here"),
        !named.words.contains("not in scope here"),
        !t.advice.contains("as arguments of their own"),
        !t.finding
        !unbound.words.contains("With no motive"),
        "  data C : Type 0 where\n    pt : C\n    lp : (i : 𝕀) → C [ i = 0 ↦ pt | i = 1 ↦ pt ]\n";
        "(a, false)",
        "(The type that is expected here names `n`, which this `elim n [ … ]` matches on. With no motive that type stays as it is in every case: `n` is not replaced by the case's constructor. Write the motive, `elim n as (λ k. …) [ … ]`, or match on `n` by clauses.)",
        "(The type that is expected here names `n`, which this `elim n [ … ]` matches on.",
        ")".repeat(200)
        "`(mk y).0` computes further where `scratch.T.mk`, which is sealed here, is unfolded; antt cannot tell that `mk y` never becomes `y` itself",
        "`elim [ … ]` without a scrutinee is a function of the value it matches, but the type expected here is not yet determined: it waits for `?0` — here `?0` is the implicit argument {A} of `app`",
        "`elim … as` needs a scrutinee of a data type, but this one has type `ℕ → ℕ`",
        "`g n zero` passes, at argument 1 of `g`, a proper part of the pattern at argument 1 of `f`; `f b` passes, at argument 1 of `f`, a proper part of the pattern at argument 2 of `g`",
        "`h p.0` computes further at other values of `h`, which is bound outside the match; antt cannot tell that `(h p.0, p.1)` never becomes `p` itself, or a part of it",
        "`h` names the hypothesis of `a`, which is no recursive field",
        "`h` never calls `sum`, directly or through another function",
        "a `where` function that takes `As` and then `n` as arguments",
        "a constructor, tuple or record pattern cannot stand at `i`: it is a dimension, which a pattern binds and does not match",
        "a pattern before this one already names `cons`'s implicit `{n}`, and `cons` has no further `{n}`",
        "a pattern before this one already names `f`'s implicit `{A}`, and `f` has no further `{A}` before its next explicit argument",
        "an `elim … as` has a case for every constructor of `Tree`, and none is written for `leaf`",
        "an `elim … as` with a motive for each type has a case for every constructor of the `mutual` block of `Tree`, and none is written for `cons`",
        "an earlier equation has solved `p` whole, which leaves the constructor's fields in the order in which they are declared",
        "as printed, the two values differ only where one has `n` (found)",
        "at `{}`: {}",
        "at `{}`: {}",
        "at `{}`: {}",
        "at argument 1 clause 1 has a constructor and clause 2 has a tuple or a record's pattern: no type is matched by both (a constructor matches a data type, the others a record type)",
        "at component 1 of the tuple at argument 1 clause 1 has a constructor and clause 2 has a tuple or a record's pattern",
        "at other values of `gs`, which is bound outside the match; antt cannot tell that `gs p.1` never becomes `p` itself",
        "bad : ℕ → ℕ\nbad zero = zero\n\ng : Three → Three → ℕ\ng b a = bad zero\ng c a = zero\n",
        "bind what is passed over, as in `f {a = a} b n rfl`; then write a variable for the pattern `rfl`, and match on that variable in a `where` function that takes `n` and then `a` as arguments",
        "both n (m + m)",
        "c : ℕ → ℕ\nc zero = zero\nc (suc n) = elim (n + n) [ zero ↦ zero | suc m ↦ c m ]\n",
        "c m",
        "c n",
        "cannot solve the index equation `a.left` = `(many b n).left`: ",
        "computes further once the holes are filled: `same-pair` stands by its signature alone, since it or its `mutual` block has holes",
        "data C : Type 0 where\n  pt : ℕ → C\n  seg : (n : ℕ) (j : 𝕀) → C [ j = 0 ↦ pt n | j = 1 ↦ pt n ]\nf : C → ℕ\nf c = elim c as (λ _. ℕ) [ pt n ↦ zero | seg zero j ↦ zero ]\n"
        "data D2 : ℕ → Type 0 where\n  d0 : (m : ℕ) → D2 m\n  d1 : (m : ℕ) → D2 m → D2 m\nmod _ (i : 𝕀) (k : ℕ → ℕ) where\n  gd : (s : ℕ [ i = 0 ↦ zero ]) → D2 (k s) → ℕ\n  gd s (d0 m) = zero\n  gd s (d1 m t) = suc (gd s t)\n"
        "data Dn : ℕ → Type 0 where\n  d0 : (m : ℕ) → Dn m\n  d1 : (m : ℕ) → Dn (suc m) → Dn m\nmod _ (i : 𝕀) where\n  g : (s : ℕ [ 0 = 1 ↦ zero ]) (x : Dn s) → ℕ\n  g s (d0 m) = zero\n  g s (d1 m t) = suc (g (suc m) t)\n"
        "data E : ℕ → Type 0 where\n  ez : E zero\ndata F : ℕ → Type 0 where\n  fz : F zero\n  fs : (k : ℕ) → F (suc k)\nabbrev add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\nf : (p : ℕ × ℕ) → E p.0 → F (add p.1 p.1) → ℕ\nf p ez fz = zero\nf p ez (fs k) = zero\n"
        "data Eq {A : Type 0} (x : A) : A → Type 0 where\n  rfl : Eq x x\n"
        "data Eq {A : Type 0} (x : A) : A → Type 0 where\n  rfl : Eq x x\nrecord Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many b n\n"
        "data Eq {A : Type 0} (x : A) : A → Type 0 where\n  rfl : Eq x x\nrecord Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many b n\n"
        "data L : Type 0 where\n  nil : L\n  cons : L → L → L\n\ng : L → L\ng {}r{} = nil\n",
        "data Lz : ℕ → ℕ → Type 0 where\n  z0 : (n m : ℕ) → Lz n m\n  z1 : (n m : ℕ) → Lz (suc n) m → Lz (suc (suc n)) m\n"
        "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata B : Type 0 where\n  t : B\n  ff : B\n\nabbrev U : B → Type 0\nU t = N × N × N\nU ff = N × N\n\nf : (c : B) → U c → N\nf t (k, z, m) = z\nf t (k, s n, m) = f ff (k, n)\nf ff r = z\n",
        "data Od : Type 0 where\n  suc : Od → Od\nw : ℕ → ℕ\n{below}w {} = w {}\n",
        "data P : Type 0 where\n  mk : ℕ → P\ndata Q : Type 0 where\n  mq : ℕ → Q\nf : P → Q → ℕ\nf p q = elim p as (λ _. ℕ) [ mk n ↦ elim q [ mq zero ↦ n ] ]\n",
        "data P : Type 0 where\n  mk : ℕ → P\ndata Q : Type 0 where\n  mq : ℕ → Q\nf : P → Q → ℕ\nf p q = elim p as (λ _. ℕ) [ mk n ↦ elim q as (λ _. ℕ) [ mq zero ↦ n ] ]\n",
        "data P : Type 0 where\n  mk : ℕ → ℕ → P\nf : P → ℕ\nf p = elim p as (λ _. ℕ) [ mk a b ↦ elim b [ ] ]\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata N : Type 0 where\n  lf : N\n  np : (c : ℕ) (i : 𝕀) → N [ i = 0 ↦ lf | i = 1 ↦ lf ]\n\na : N → ℕ\na x = elim x as (λ _. ℕ) [ lf ↦ zero | np c (i , j) ↦ zero ]\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nw3 : S¹ → ℕ → ℕ\nw3 base zero = suc zero\nw3 base (suc k) = suc k\nw3 (loop j) zero = zero\nw3 (loop j) (suc k) = suc k\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nfirst : ℕ × ℕ → ℕ\nfirst (zero , n) = n\nfirst ((a , b) , n) = a\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nmutual\n  data A : Type 0 where\n    a0 : A\n    ab : (zero : ℕ) → (n : ℕ) → (n : ℕ) → B → A\n\n  data B : Type 0 where\n    b0 : B\n    ba : A → B\n    np : (c : A) (i : 𝕀) → B [ i = 0 ↦ ba c | i = 1 ↦ ba c ]\n\na : A → ℕ\na x = elim x as (λ _. ℕ) (λ _. ℕ) [ a0 ↦ zero | ba (y → h) ↦ h ]\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nabbrev idn : ℕ → ℕ\nidn x = x\nabbrev Fam : ℕ → Type 0\nFam x = Vec ℕ (idn x)\n\nf : (k : ℕ) → Fam k → ℕ\nf idn true = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\ndata A1 : Type 0 where\n  mk : A1\ndata B1 : Type 0 where\n  mk : B1\n\nf : ℕ → ℕ\nf mk = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\ndata Eq (a : ℕ) : ℕ → Type 0 where\n  rfl : Eq a a\n\nf : (n : ℕ) → Eq (suc zero) n → ℕ\nf true rfl = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nf : (m : ℕ) → (n : ℕ) → Vec ℕ n → ℕ\nf n _ true = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nf : (n : ℕ) → (Vec Bool n × ℕ) → ℕ\nf n (a , b , c) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nf : (n : ℕ) → Vec Bool n → ℕ\nf n (a , b) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nf : ℕ → ℕ\nf n = elim n as (λ _. ℕ) [ true ↦ zero | suc k ↦ zero ]\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\nf : ℕ → ℕ\nf true = zero\nf false = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\ndata Wrap : Type 0 where\n  wrap : ℕ → Wrap\n\nf : ℕ → ℕ\nf zero = zero\nf (a , b) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\ndata Wrap : Type 0 where\n  wrap : ℕ → Wrap\n\nf : ℕ → ℕ\nf zero = zero\nf (suc n) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata I : ℕ → Type 0 where\n  i : (k : ℕ) → I k\ndata V2 : Type 0 where\n  mk : { -n : ℕ} → I -n → { -m : ℕ} → I -m → V2\n\nf : V2 → ℕ\nf (mk x { -m = a} y) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata I : ℕ → Type 0 where\n  i : (k : ℕ) → I k\ndata V2 : Type 0 where\n  mk : { -n : ℕ} → I -n → { -m : ℕ} → I -m → V2\n\nf : V2 → ℕ\nf (mk { -n = a} x y) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata T : Type 0 where\n  leaf : T\n  node : T → T\n  tp : (t : T) (i : 𝕀) → T [ i = 0 ↦ node t | i = 1 ↦ leaf ]\n\ng : T → ℕ\ng leaf = zero\ng (node t) = g t\ng (tp t i) = zero\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nmutual\n  f : ℕ → ℕ\n  f zero = zero\n  f (suc n) = g n\n  g : ℕ → ℕ\n  g zero = zero\n  g (suc n) = f n\n  g k = k\n",
        "data ⊥ : Type 0 where\ndata E : Type 0 where\n  a : E\n  b : ⊥ → E\ndata P : Type 0 where\n  mk : E → P\nf : P → ℕ\nf p = elim p as (λ _. ℕ) [ mk a ↦ zero ]\n"
        "declare `As` before argument 2 (`G'`), or keep the signature: write a variable for the pattern `refl`, and match on that variable in a `where` function that takes `As` and then `G'` as arguments",
        "declare `h`, `aa`, `bb` before the block",
        "declare argument 2, which the path constructor `loop` matches, before `p`, or after argument 3, which `ep` matches; or match it in the body by `elim`, or declare the parts of `p` as arguments of their own",
        "declare the parts of `p` as arguments of their own",
        "declare the parts of `p` as arguments of their own",
        "declare the parts of `p` as arguments of their own, or write a tuple or a record's pattern for `p`",
        "declare the parts of argument 1 (`p`) as arguments of their own",
        "depends on `As`, declared after argument 2 (`G'`)",
        "depends on `t`, declared after `y`, and whose type names `y`",
        "depends on `y`, which the match binds after `n` (`y` is bound in the pattern of argument 2)",
        "e y = h c n e y\n  where\n    h : (a b : ℕ) → Id ℕ a b → ℕ → ℕ\n    h a b refl w = w",
        "each clause writes 1 of the 2 dimension patterns",
        "else give it the type `ℕ`",
        "ev m",
        "eval (add a (neg b))",
        "f (n + n)",
        "f : (m n : ℕ) → Vec (m + n) → ℕ\nf m n nil = zero\nf m n (cons x xs) = x\n",
        "f a b n e = go n a e\n  where\n    go : (n : ℕ) (a : Box) → Eq a (many b n) → ℕ\n    go n a rfl = zero\n",
        "f a b n rfl = zero\n",
        "f m (mk _ _ q)",
        "f {A = S} {B = T} [] m = zero\nf {A = S} {B = T} (cons x xs) m = zero\n",
        "f {A = S} {B = T} l m = zero\n",
        "f\n",
        "first state the type of `t` without `y`, if it can be; then declare `t` before `y`",
        "flat : List (List ℕ) → ℕ\nflat [] = zero\nflat ([] ∷ xss) = flat xss\nflat ((x ∷ xs) ∷ []) = x + flat (xs ∷ [])\nflat ((x ∷ xs) ∷ ys ∷ xss) = x + flat (xs ∷ ys ∷ xss)\n",
        "flat xss",
        "g : List ℕ → ℕ\ng [] = zero\ng (x ∷ xs) = g xs + elim xs [ [] ↦ zero | y ∷ ys ↦ elim ys [ [] ↦ y | z ∷ zs ↦ g zs ] ]\n",
        "g false v",
        "g h x (other a b) = a\ng h x (same n) = n\n",
        "g h x e = elim e [ other a b ↦ a | same n ↦ n ]\n",
        "g zs",
        "g {A = S} [] {Z = T} l m = zero\ng {A = S} (cons x xs) {Z = T} l m = zero\n",
        "g {A = S} k {Z = T} l m = zero\n",
        "half e",
        "half m",
        "holds `k s`, which is neither a variable nor free of the function's arguments",
        "i ys",
        "if `lib.Low.swp` is yours to change, mark it `abbrev` where it is declared (it can be one if it unfolds nothing itself); else declare the parts of `y` as arguments of their own, or ",
        "In plain terms: on that face what is written computes to `n`, and there it must be `suc n` (both taken with this match's index equations proved by `refl`)",
        "in the case `f {a = a} b n rfl`, at type `ℕ → ℕ`; `a` is an implicit argument, which no clause binds",
        "is no constructor of `Vec`, the type that is matched on here (`Vec ℕ n'`): it belongs to `Bool` — `n'` is not in scope here, so what is shown does not paste back as it stands: the text binds it as `_`, at 11:5; write a name there first",
        "is the proof of an index equation of this match)",
        "it passes `suc n`, where `n` is wanted (at type `ℕ`)",
        "leaf n ↦ n | node (f → h) ↦ h | nil ↦ zero | cons _ _ ↦ zero",
        "make the case `w (suc (suc n)) (loop i)` compute to the wanted value on the face `i = 0`",
        "make the case `w3 (loop j) _` compute to the wanted value on the face `j = 0`",
        "mark `scratch.T.swp` `abbrev` where it is declared (it can be one if it unfolds nothing itself), put it on an `unfolding` line under this declaration's signature (in a `mutual` block: first inside the block), declare the parts of `y` as arguments of their own, or ",
        "match-equation-solves-a-variable-by-what-stands-after-it"
        "match-equation-solves-a-variable-by-what-stands-after-it"
        "match-equation-solves-a-variable-by-what-stands-after-it"
        "match-mutual-function-has-a-dimension-or-an-argument-at-a-pretype"
        "mix : List ℕ → List ℕ → List ℕ\nmix [] ys = ys\nmix (x ∷ xs) ys = x ∷ mix ys xs\n",
        "mix ys xs",
        "mk a b ↦ elim b [ ]",
        "mk a zero ↦ zero | mk a (suc _) ↦ zero",
        "mutual\n  data Tree : Type 0 where\n    leaf : ℕ → Tree\n    node : Forest → Tree\n\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\n"
        "n"
        "n",
        "name it on an `unfolding` line under this declaration's signature",
        "nil",
        "no : Three → ℕ\nno a = zero\nno b = zero\nno c = zero\n",
        "no clause covers 4 cases, and their index equations do not rule them out",
        "no clause covers the case `f zero i`: no constructor fits the type of `i` there, but antt does not search a case's arguments for one of an empty type",
        "no clause of `g` writes a constructor at argument 1",
        "no e o",
        "on the face `i = 0` the case `f (dl n i) (a , b)` gives `suc a`, where `a` is wanted",
        "on the face `i = 0` the case `g (tp t i)` gives `0`, where `g t` is wanted",
        "on the face `i = 0` the case `w (suc (suc n)) (loop i)` gives ",
        "on the face `j = 0` the case `p (loop j) i` gives `suc i`, where `i` is wanted",
        "on the face `j = 1` the case `ln m j` gives `m`, where `suc m` is wanted",
        "on the face `j = 1` the case `ln m j` gives `m`, where `suc m` is wanted",
        "only : Fin (suc zero) → ℕ\nonly i = elim i [ ]\n",
        "record Box : Type 0 where\n  left : ℕ → ℕ\n  right : ℕ\nabbrev step : Box → Box\nstep b = record { left = b.left ; right = suc b.right }\nabbrev many : Box → ℕ → Box\nmany b zero = b\nmany b (suc n) = many (step b) n\nf : (a b : Box) (n : ℕ) → Eq a (many b n) → ℕ\nf a b n rfl = zero\n"
        "rep false",
        "stands for argument 2, which the clauses match: it has no name in the text, so what is shown does not paste back as it stands; put one of the patterns that the clauses write there in its place",
        "takes `n` and then the part of argument 1 that has no name yet (name it first) as arguments",
        "the case `f (loop i) record { x = a; y = b }` gives `b`, where `a` is wanted",
        "the match cannot go on until `?0` is known — here `?0` is the implicit argument {v} of `any`",
        "the signature has no implicit `C` at this position",
        "the text binds it as `_`, at 10:28; write a name there first",
        "the text binds it as `_`, at 10:9; write a name there first",
        "the type that is expected here, `ℕ`, is a data type",
        "the type that is matched on here (`Vec ℕ q'`): it belongs to `Bool` — `q'` is not in scope here, so what is shown does not paste back as it stands: it is the variable that the text writes `q` further out, and a nearer `q` hides it; once the nearer one has another name, it can be written",
        "there it must be `g n` (both taken with this match's index equations proved by `refl`)",
        "this `elim … [ ]` claims that no constructor fits, and 3 cases are not ruled out by their index equations",
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Fam idn`): it belongs to `Bool`"
        "this pattern's constructor `true` is no constructor of `Vec`, the type that is matched on here (`Vec ℕ q`): it belongs to `Bool`"
        "this pattern's name may stand for several constructors `mk`, and none of them is a constructor of `ℕ`, the type that is matched on here: they belong to `A1` / `B1`"
        "to compute this value further antt would have to unfold `scratch.T.mk`",
        "via : ℕ → ℕ\nvia n = h n\n".to_string(),
        "w n (loop i"
        "What it passes at field 1 of `mk` at argument 3 is a proper part of the pattern there; but the index equations decide what stands there, so that pattern is a match on another argument, argument 2",
        "where an index is fixed, take it as a variable",
        "which the path constructor `p` matches, after argument 3",
        "write a variable for the pattern `rfl`, and match on that variable in a `where` function that takes `n` and then `a` as arguments"
        "write a variable for the pattern `rfl`, and match on that variable in a `where` function that takes `y` and then `n` as arguments",
        "write all 2 dimension patterns, or none and bind the dimensions on the right",
        "write the case `holds (suc _) ↦ …`"
        "write the case `mk (b x') ↦ elim x' [ ]`"
        "write the case `seg (suc _) j ↦ …`"
        "write the cases:\n  ab _ n _ _ ↦ …\n  b0 ↦ …\n  np c _ ↦ …"
        "write the clause `f (suc _) q = …`"
        "write the clauses:\n  f zero j _ = elim j [ ]\n  f (suc m) j (suc _) = …"
        "write the clauses:\n  g a _ = …\n  g b b = …\n  g b c = …\n  g c b = …\n  g c c = …"
        "write the clauses:\n  g a b = …\n  g a c = …\n  g b _ = …\n  g c _ = …"
        "write the clauses:\n  no a = …\n  no b = …\n  no c = …"
        "write the function by clauses that match on the argument that gets smaller; or, if its body is an `elim [ … ]`, name the hypothesis in the case, `(r → h)`, and write `h` for the call",
        "write the implicit argument that gets smaller at the call, set to a part of its pattern: `rep {n = …}`",
        "write the implicit field `n` of `mk` at argument 1 out at the call, as `{n = suc n}`",
        "write the kind of pattern that the type at argument 1 takes, in clause 1 or in clause 2",
        "write the kind of pattern that the type at component 1 of the tuple at argument 1 takes",
        "write the pattern that stands at field 1 of `mk` at argument 3 at argument 2 as well",
        "{:?}\n{text}",
        "{all:?}"
        "{B}f : (n : ℕ) → B n → Prim.Id ℕ n 2 → ℕ\nf _ nil e = elim e [ ]\nf _ (cons r) e = zero\nf _ (p r i) refl = zero\n"
        "{B}f : (n : ℕ) → Prim.Id ℕ n 2 → B n → ℕ\nf _ refl (cons r) = zero\nf _ refl (p r i) = zero\n"
        "{B}f : (t : ℕ × ℕ) → B 2 → Prim.Id ℕ (t.0) 0 → ℕ\nf (x, y) (cons r) refl = zero\nf (x, y) (p r i) refl = zero\n"
        "{data}data Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {{n : ℕ}} → ℕ → Vec n → Vec (suc n)\n\nh : {{k : ℕ}} → Vec k → ℕ\nh nil = zero\nh (cons {{n}} {{n = m}} x xs) = m\n"
        "{data}double = elim [ zero ↦ zero | suc (n → h) ↦ suc (suc h) ]\n"
        "{data}double = elim [ zero ↦ zero | suc n ↦ suc (suc (double n)) ]\n"
        "{data}double zero = zero\ndouble (suc n) = suc (suc (double n))\n"
        "{data}f (a k) = k\nf (w k x) = suc (f x)\nf (p k x i) = suc (f x)\n"
        "{data}f : (ℕ → ℕ) → D false → ℕ\nf g (df n) = idf (g n)\nf g (dl n i) = n\n"
        "{data}f : {{A : Type 0}} → A → ℕ → A\nf {{A}} a {{A = B}} zero = a\nf {{A}} a {{A = B}} (suc n) = a\n"
        "{data}f : ℕ → (n : ℕ) → Vv (suc n) → ℕ\nf zero n v = n\nf (suc j) n (v0 k) = k\nf (suc j) n (v1 a b) = a\n"
        "{data}f t = elim t [ a k ↦ k | w k (x → h) ↦ suc h | p k (x → h) i ↦ suc h ]\n"
        "{data}g : Sq → ℕ\ng = elim [ pt k ↦ k | ln m _ ↦ m ]\n"
        "{data}g : {{A : Type 0}} → A → ℕ → A\ng {{C = B}} a zero = a\ng {{C = B}} a (suc n) = a\n"
        "{data}g n nil (mk nil) = zero\ng n (cons {{n = k}} x xs) (mk (cons y ys)) = suc (g k xs (mk xs))\n"
        "{data}g n w (mk nil) = zero\ng n w (mk (cons {{n = k}} x xs)) = suc (g k xs (mk xs))\n"
        "{data}m : ℕ → ℕ\nm x = elim x as (λ _. ℕ) [ zero ↦ zero ]\n"
        "{data}m : ℕ → ℕ\nm x = elim x as (λ _. ℕ) [ zero ↦ zero | suc _ ↦ zero ]\n"
        "{data}mk : ℕ × ℕ → ℕ × ℕ\nmk x = x\n\nf : (y : ℕ × ℕ) → E2 (mk y) → ℕ\nf y (c2 c d) = d\n"
        "{data}mod _ (gs : ℕ → ℕ × ℕ) where\n  f : (p : ℕ × ℕ) → E2 (gs p.1) → ℕ\n  f p (c2 c d) = c\n"
        "{data}mod _ (h : ℕ → ℕ) where\n  f : (p : ℕ × ℕ) → E2 (h p.0 , p.1) → ℕ\n  f p (c2 c d) = c\n"
        "{data}p (loop j) n = n\n\nq : ℕ → S¹ → ℕ\nq = elim [ zero ↦ λ _. zero | suc (n → hn) ↦ elim [ base ↦ hn base | loop i ↦ suc zero ] ]\n"
        "{data}pz : (t : ℕ) → (y : ℕ) → Eq (double t) y → ℕ\npz t y rfl = t\n"
        "{data}pz : (y : ℕ) → (t : K y) → Eq (double t) y → ℕ\npz y t rfl = t\n"
        "{data}r (suc n) = go (r n)\n  where\n    go : ℕ → ℕ\n    go k = unfold ◌+◌ in (zero + k)\n"
        "{data}same-pair : ℕ × ℕ → ℕ × ℕ\nsame-pair p = ?\n\nf : (x : ℕ × ℕ) → E2 (same-pair x) → ℕ\nf x (c2 c d) = c\n"
        "{data}slip : ℕ → Opt ℕ → Opt ℕ\nslip n o = elim n [ zero ↦ some o | suc m ↦ o ]\n"
        "{data}t : D false → ℕ × ℕ\nt (df n) = (n , n)\nt (dl n i) = (n , zero)\n"
        "{data}v : (ℕ → ℕ) → D false → ℕ\nv g (df n) = g n\nv g (dl n i) = n\n"
        "{data}{signature}is-zero n = elim n [ zero ↦ nowhere | suc m ↦ none ]\n"
        "{data}{signature}is-zero n = elim n [ zero ↦ some refl | suc m ↦ none ]\n"
        "{data}{signature}is-zero n = elim n [ zero ↦ zero | suc m ↦ none ]\n"
        "{data}{signature}is-zero n = elim n as (λ k. Opt (Eq k zero)) [ zero ↦ some refl | suc m ↦ none ]\n"
        "{data}{signature}is-zero zero = some refl\nis-zero (suc m) = none\n"
        "{head}  f : (a b : ℕ) → EP (a , b) (k a) → ℕ\n  f a b (ep c d) = c\n"
        "{head}  f : (a b : ℕ) → EP (record {{ x = a ; y = b }}) (k a) → ℕ\n  f a b (ep c d) = c\n"
        "{head}  f : (p : XY) → EP p (k p.x) → ℕ\n  f (a , b) (ep c d) = c\n"
        "{head}  f : (p : XY) → EP p (k p.x) → ℕ\n  f p (ep c d) = c\n"
        "{head}  f : (p : XY) → EP p (k p.x) → ℕ\n  f record {{ x = a ; y = b }} (ep c d) = c\n"
        "{head}  f : (p : ℕ × ℕ) → EP p (k p.0) → ℕ\n  f (a , b) (ep c d) = c\n"
        "{head}  f : (p : ℕ × ℕ) → EP p (k p.0) → ℕ\n  f _ (ep c d) = c\n"
        "{head}  f : (p : ℕ × ℕ) → EP p (k p.0) → ℕ\n  f p (ep c d) = c\n"
        "{head}f : (c d : ℕ) → S¹ → Ep (c , d) → ℕ\nf c d base (ep a b) = zero\nf c d (loop i) (ep a b) = zero\n"
        "{head}f : (n : ℕ) → Vec ℕ n → ℕ\nf q v = inner zero v where\n  inner : (k : ℕ) → Vec ℕ q → ℕ\n  inner q true = zero\n"
        "{head}f : (n : ℕ) → Vec ℕ n → ℕ\nf q v = inner zero v where\n  inner : (k : ℕ) → Vec ℕ q → ℕ\n  inner r true = zero\n"
        "{head}f : (p : ℕ × ℕ) → Ep p → S¹ → ℕ\nf p (ep a b) base = zero\nf p (ep a b) (loop i) = zero\n"
        "{head}f : (p : ℕ × ℕ) → S¹ → Ep p → ℕ\nf p base (ep a b) = zero\nf p (loop i) (ep a b) = zero\n"
        "{head}f : (p : ℕ × ℕ) → S¹ → Ep p → ℕ\nf p s (ep a b) = elim s [ base ↦ zero | loop i ↦ zero ]\n"
        "{head}f : S → XY → ℕ\nf base record {{ x = a ; y = b }} = a\nf (loop i) record {{ y = b ; x = a }} = b\n"
        "{head}f : S¹ → (p : ℕ × ℕ) → Ep p → ℕ\nf base p (ep a b) = zero\nf (loop i) p (ep a b) = zero\n"
        "{head}g : ℕ → ℕ → ℕ\ng a b = a\n\nf : XY → ℕ\nf record {{ x = zero ; y = b }} = b\nf record {{ x = suc a ; y = b }} = g (f (record {{ y = b ; x = a }})) (f (record {{ x = suc (suc a) ; y = b }}))\n"
        "{head}record C : Type 1 where\n  pick : {{A : Type 0}} → A → A\n  n : ℕ\n\nf : C → ℕ\nf record {{ pick = _ ; n = zero }} = zero\n"
        "{head}sq zero = λ i j. zero\nsq (suc n) = λ i j. n\n"
        "{head}sq zero i = λ j. zero\nsq (suc n) i = λ j. n\n"
        "{nat}app : {{A B : Type 0}} → (A → B) → A → B\napp f a = f a\n\nelim-there : ℕ\nelim-there = app (λ x. zero) (elim [ zero ↦ zero | suc n ↦ zero ])\n"
        "{nat}data At : ℕ → Type 0 where\n  here : At zero\n\nany : {{v : ℕ}} → ⊥ → At v\nany e = elim e [ ]\n\nf : ⊥ → ℕ\nf e = elim (any e) [ here ↦ zero ]\n"
        "{nat}data EP : ℕ × ℕ → ℕ → Type 0 where\n  ep : (c d : ℕ) → EP (d , c) c\n\nmod _ (k : ℕ → ℕ) where\n"
        "{NAT}data H : ℕ → Type 0 where\n  holds : (m : ℕ) → H m\nf : {{n : ℕ}} → H n → ℕ\nf = elim [ holds zero ↦ zero ]\n"
        "{nat}data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\nf : L → ℕ\nf = elim [ nil ↦ zero | cons (a → h) t ↦ h ]\n"
        "{NAT}data Od : Type 0 where\n  suc : Od → Od\ndata H : Type 0 where\n  pt : ℕ → H\n  seg : (n : ℕ) (i : 𝕀) → H [ i = 0 ↦ pt n | i = 1 ↦ pt n ]\nmutual\n  data T : Type 0 where\n    t0 : T\n    t1 : T → T\n  data U : Type 0 where\n    u : T → U\nf : H → T → ℕ\n"
        "{nat}data Sq : Type 0 where\n  pt : ℕ → Sq\n  ln : (n : ℕ) (i : 𝕀) → Sq [ i = 0 ↦ pt n | i = 1 ↦ pt (suc n) ]\n\ng : Sq → ℕ\ng s = elim s [ pt k ↦ k | ln m j ↦ m ]\n"
        "{nat}data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\ndata Ep : ℕ × ℕ → Type 0 where\n  ep : (a b : ℕ) → Ep (a , b)\n\n"
        "{nat}data S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nparity : S¹ → ℕ\nparity = elim [ base ↦ zero | loop i ↦ suc zero ]\n"
        "{nat}f : (ℕ → ℕ) → ℕ\nf = elim [ zero ↦ zero | suc n ↦ n ]\n"
        "{nat}f : (ℕ → ℕ) → ℕ\nf h = elim h as (λ _. ℕ) [ ]\n"
        "{nat}f : ℕ\nf = elim [ zero ↦ zero | suc n ↦ n ]\n"
        "{nat}mod _ (φ : 𝔽) where\n  mutual\n    f : ℕ → ℕ\n    f zero = zero\n    f (suc n) = g n\n    g : ℕ → ℕ\n    g zero = zero\n    g (suc n) = f n\n"
        "{nat}mod _ (ψ : 𝔽) where\n  mutual\n    f : (φ : 𝔽) → ℕ → ℕ\n    f φ zero = zero\n    f φ (suc n) = g n\n    g : ℕ → ℕ\n    g zero = zero\n    g (suc n) = f ψ n\n"
        "{nat}mutual\n  data Tree : Type 0 where\n    leaf : ℕ → Tree\n    node : Forest → Tree\n\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\na : Tree → ℕ\na t = elim t as (λ _. ℕ) [ leaf n ↦ n | node (f → h) ↦ zero ]\n"
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{NAT}{}",
        "{ORDINARY}f : (m : ℕ) {{n : ℕ}} → suc m ≤ n → Fin n\nf zero (s≤s q) = fz\nf (suc m) (s≤s q) = fs (f m q)\n"
        "{over}abbrev F : {{a b : ℕ}} → Two a b → Type 0\nF (c n y) = (x : ℕ) × Id ℕ y (suc x)\nat : (k : Two zero zero) → W k → F k\nat k (w x) = (x, refl)\n{of_a_family}f y p = at (c zero y) p\n\
        "{over}f : (a b : Box) (n : ℕ) → Eq a (many b n) → ℕ\nf _ b n rfl = zero\n"
        "{over}record W : Type 0 where\n{fields}abbrev many : W → ℕ → W\nmany b zero = b\nmany b (suc n) = many b n\nf : (a b : W) (n : ℕ) → Eq a (many b n) → ℕ\nf a b n rfl = zero\n"
        "{over}{f}f {{a = a}} b n e = go n a e\n  where\n    go : (n : ℕ) (a : Box) → Eq a (many b n) → ℕ\n    go n a rfl = zero\n"
        "{OVER}{}",
        "{over}{}",
        "{rounds:?}"
        "{rounds:?}"
        "{said}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        "{}\ng : T 1 → ℕ\ng y = elim y as (λ k z. ℕ) [ a _ ↦ zero | w (x → r) ↦ suc r | q (x → r) i ↦ r ]\n",
        "λ i y. n",
        "λ i. elim i [ zero ↦ λ y. n | suc m ↦ λ y. ℕ ]",
        "λ y. nowhere",
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &[
        &["take a tuple apart first: `let (a, b) = e in elim b [ … ]`"],
        &["the call `eval (add a (neg b))` is not structural", advice],
        &["write the implicit argument that gets smaller at the call"],
        &["write the match by clauses, and pass `ev`"],
        &["write the pattern's own variable"],
        &[&format!(
        &[&format!(
        &[&format!(
        &[&format!(
        &[&format!(
        &[&format!(
        &[&format!("{both}n m\n"), &format!("{both}(suc n) m\n")],
        &[&format!("{eval}a\n")],
        &[&format!("{f}(f n)\n")],
        &[&format!("{f}n\n")],
        &[&format!("{h}{g}zero\n")],
        &[&format!("{rep}{{n = n}} false)) (rep {{n = n}} true)\n")],
        &[],
        &[],
        &[],
        &[advice],
        &[advice],
        &[advice],
        &[advice],
        &[advice],
        &advice,
        &clause.finding,
        &field.words,
        &format!(
        &format!("ap : (ℕ → ℕ) → ℕ\nap g = g zero\n{f}ap f\n"),
        &format!("{block}  od (suc n) = elim n [ zero ↦ true | suc m ↦ ev m ]\n"),
        &format!("{both}(n + n) m\n"),
        &format!("{eval}(add a (neg b))\n"),
        &format!("{e}elim (f zero) [ (a, false) ↦ a | (a, true) ↦ suc a ]\n"),
        &format!("{f}(n + n)\n"),
        &format!("{half}half (suc n) = elim n [ zero ↦ zero | suc m ↦ suc (half m) ]\n"),
        &format!("{head}  f (suc m) (s≤s q) = f m (mk _ _ q)\n"),
        &format!("{h}{g}g false v\n"),
        &format!("{no}no ez o = elim o [ ]\nno (es o) (os e) = no e o\n"),
        &format!("{rep}false)) (rep {{n = n}} true)\n"),
        &format!("{types}half : Ev → ℕ\nhalf e0 = zero\nhalf (e1 (o1 e)) = suc (half e)\n"),
        &named.finding,
        &none.words,
        &other.words,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.advice,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.finding,
        &t.words,
        &t.words,
        &t.words,
        &t.words,
        &t.words,
        &t.words,
        &t.words,
        &the_refusal(&changes_it).advice,
        &the_refusal(&format!("{OVER}{plus}{all}")).advice,
        &the_refusal(&format!("{OVER}{}", block(&[&h, &sum]))).finding,
        &the_refusal(&names_it).finding,
        &the_refusal(&text("T 1")).advice,
        &twice.words,
        &variable.finding,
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
        ("", ["ℕ", "zero", "suc"], ["ℕ", "zero", "suc"]),
        ("c : Shut → ℕ\n", "c b = elim b [ ]\n"),
        ("clause-binds-too-few-dimensions", "ExpectedFunctionType"),
        ("f {B = T} l m = zero\n", "f {A = T} l m = zero\n"),
        ("same : P two → ℕ", "same p = zero", "p", &["two"]),
        (&*with_a_circle, ["T", "t0", "ts"], ["U", "u0", "us"]),
        (AT_A_PATH_CONSTRUCTOR, "k", (348, 349)),
        (BENEATH_A_RECURSION, "h", (247, 248)),
        (f.noted.iter())
        (fin("λ y. Id (Fin n) y y"), "has 1 index.", fin("λ i x. ℕ")),
        (IN_A_BLOCK, "fchain", (512, 518)),
        (IN_AN_ELIM, "p", (247, 248)),
        (ONE, "f", (249, 252)),
        (SEVERAL, "g", (246, 247)),
        (SOME_EMPTY, "look", (379, 382)),
        (sorts, ["T", "t0", "ts"], ["U", "u0", "us"]),
        (t.code, &*t.kind),
        (vectors, ["V k", "v0", "vs"], ["V k", "v0", "vs"]),
        )
        )
        )
        )
        )
        )
        )
        ));
        ));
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        )],
        )],
        )],
        )],
        )],
        )],
        .and_then(|(_, rest)| rest.split_once('`'))
        .collect()
        .collect()
        .collect();
        .into_iter()
        .map(|(_, rest)| rest.lines().map(str::trim).collect::<Vec<_>>());
        .map(|(clause, _)| vec![clause]);
        .map(|clause| clause.replace('…', body))
        .map(|k| format!("w {} = zero\n", sucs(k).replace('n', "zero")))
        .map(|t| {
        .unwrap_or_else(|| panic!("no clause to write: {advice}"))
        // (a refusal that quotes an argument's type, or the result type)
        // (a variable that the clause writes as a tuple, or as `_` where another clause matches it)
        // (an application's span ends with its last argument's, which has no parenthesis of its own: so for every refusal that stands at such a term)
        // (another clause's name for that field means nothing in this body)
        // (another place has the same value, and no clause matches there)
        // (no name marked `pattern` around a constructor that was moved)
        // (the body names a component)
        // (the clause's `n` is `suc` of the field that it passes over)
        // (the type's own binder is no variable of the match)
        // (two steps: the constructors' heads, then the solution)
        1
        ["k base b = zero", "k base c = zero"],
        [[
        [[
        [["f (mk _ (D.c _)) = z"]]
        [["f record { n = suc _; .. } = zero"]]
        [["f zero i = elim i [ ]"]]
        [["fchain nil = zero"]]
        [["k { -n = suc _} t = zero"]]
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ]]
        ]]
        admitted(&format!(
        admitted(&format!(
        admitted(&format!("{before}{pasted} ]\n"));
        admitted(&format!("{data}{before}unfolding Shut\n{indent}{after}"));
        admitted(&format!("{data}{signature}\nunfolding {on}\n{clauses}\n"));
        admitted(&format!("{head}{f}{mended}"));
        admitted(&format!("{over}{as_a_parameter}"));
        admitted(&format!("{over}{at_the_type}"));
        admitted(&format!("{OVER}{followed}"));
        admitted(&text.replace("↦ n ] ]", "↦ n | mq (suc _) ↦ n ] ]"));
        admitted(&whole);
        all.is_sorted() && three.iter().all(|more| 2 * more > three[0]),
        assert!(
        assert!(
        assert!(
        assert!(!plain.finding.contains("elim"), "{}", plain.words);
        assert!(!slip.words.contains("A motive binds"), "{}", slip.words);
        assert!(!t.advice.contains("declare"), "{}", t.advice);
        assert!(!t.words.contains("{-"), "{}", t.words);
        assert!(!t.words.contains("{a = a}"), "{}", t.words);
        assert!(rounds.len() < 8, "it does not end:\n{text}");
        assert!(t.advice.starts_with(&advice), "{}\n{refused}", t.advice);
        assert!(text[t.span.0 as usize..].starts_with("elim b"), "{text}");
        assert!(text[t.span.0 as usize..].starts_with(at), "{shows}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((&*t.declaration, t.code), (*declaration, *code), "{shows}");
        assert_eq!((&*t.finding, &*t.advice), (*finding, *advice), "{shows}");
        assert_eq!(f.status, crate::session::Status::Admitted);
        assert_eq!(f.status, crate::session::Status::Admitted);
        assert_eq!(first.code, "match-missing-case", "{}\n{text}", said(&all));
        assert_eq!(t.advice, advice, "{shows}");
        assert_eq!(t.advice, lists("`{A}`, `{C}`"), "{clauses}");
        assert_eq!(t.advice, lists("`{B}`, `{C}`"), "{clauses}");
        assert_eq!(t.advice, lists("`{C}`"), "{clauses}");
        assert_eq!(t.code, "match-face-not-met", "{}", t.words);
        assert_eq!(t.code, "match-missing-case", "{shows}");
        assert_eq!(t.code, "match-on-no-data-type", "{}", t.words);
        assert_eq!(t.code, "match-overlap", "{rest}");
        assert_eq!(t.code, "match-records-pattern-at-no-record", "{}", t.words);
        assert_eq!(t.code, "match-wrong-constructor", "{}", t.words);
        assert_eq!(t.code, *code, "{}", t.words);
        assert_eq!(t.code, code, "{refused}");
        assert_eq!(t.code, code, "{}", t.words);
        assert_eq!(t.code, code, "{}", t.words);
        assert_eq!(t.code, code, "{}", t.words);
        assert_eq!(t.code, code, "{}", t.words);
        assert_eq!(t.code, code, "{}", t.words);
        assert_eq!(t.code, code, "{}", t.words);
        assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
        assert_eq!(t.kind, "TypeMismatch", "{}", t.words);
        assert_eq!(t.sides, sides("ℕ", Some("Bool")));
        assert_eq!(t.status, crate::session::Status::Unsolved);
        assert_eq!(the_refusal(&text).advice, "write the case `mq (suc _) ↦ …`");
        at(&text, &t),
        at(&text, &t),
        at(&text, &t),
        at(&text, &t).starts_with("v1"),
        at(&text, &t).starts_with("v1"),
        at(&text, &t).starts_with("v1"),
        at(r#"data ℕ : Type 0 where
        at(r#"data ℕ : Type 0 where
        block(&[&on_n("f", "g (h n)"), &g, &h])
        check_file_with(text, options)
        checked.stopped.is_none(),
        checked.stopped.map(|e| e.words().into_owned())
        clause.advice,
        clause.code, "match-elim-with-no-cases-is-missing-a-case",
        clause.words
        f.steps.elaboration
        field.words
        first.advice,
        for (slip, in_place_of_a_case) in slips.iter().flat_map(|s| [(s, false), (s, true)]) {
        for (way, mended) in *ways {
        for (way, taken) in *ways {
        for clause in &clauses {
        for e in &d.errors {
        form.advice, "write the cases:\n  a ↦ …\n  b ↦ …\n  c ↦ …",
        form.words
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("a : ℕ\na = zero\n{f}f b n rfl = a\n"),
        format!("g : ℕ → ℕ\ng a = a\n  where\n    {f}    f b n rfl = a\n"),
        format!("{block}a : Tree → ℕ\na t = elim t as (λ _. ℕ) (λ _. ℕ) [ {cases} ]\n")
        format!("{data}f : (n : ℕ) → Fin n → ℕ\nf n x = elim x as ({motive}) [ fz k ↦ k ]\n")
        format!("{data}f : (n : ℕ) → Le n n → ℕ\nf n x = elim x as ({motive}) [ le k ↦ k ]\n")
        format!("{data}f : (n : ℕ) → Vv (suc n) → ℕ\nf n v = elim v [ v0 k ↦ k | v1 a b ↦ a ]\n");
        format!("{f} : L {a} → ℕ\n{f} nil = zero\n{f} (cons x xs) = {step}\n")
        format!("{f}f a n rfl = zero\n"),
        format!("{head}infixl 6 ◌⊕◌\n◌⊕◌ : XY → ℕ → ℕ\nrecord {{ y = zero ; x = zero }} ⊕ n = n\n");
        format!("{of_a_family}f y (w x) = (x, refl)\n"),
        format!("{of_an_equation}g n x y refl = refl\n"),
        g.advice,
        holds(
        holds(
        holds(
        holds(
        holds(
        holds(
        holds(
        holds(
        holds(
        holds(&plain.finding, "the function's clause writes no pattern");
        holds(&said, edit);
        holds(&said, owed);
        holds(&said, says);
        holds(&t.advice, advice);
        holds(&t.advice, advice);
        holds(&t.advice, advises);
        holds(&t.finding, &format!(" — in the case `{case}`"));
        holds(&t.finding, says);
        holds(&t.words, &format!("{on}`, which does not unfold here"));
        holds(&t.words, aside);
        hole.code, "match-needs-what-is-still-open",
        hole.words
        implicit.code, "match-needs-what-is-still-open",
        implicit.words
        in_an_elim.code, "match-face-not-met",
        in_an_elim.words
        in_an_elim.words
        it.finding.starts_with("no clause covers 16 cases") && it.finding.contains("; at least "),
        it.words
        let (_, indent) = before.rsplit_once('\n').expect("a line ends");
        let (before, _) = text.rsplit_once(" ]").expect("the form's last bracket");
        let (declared, _) = rest
        let (named, _) = (t.advice.strip_prefix("name "))
        let (status, drawn, advice) = of_f(low, text);
        let (too_many, unknown) = (format!("{step} n m"), format!("{step} {{no = m}} n"));
        let advice = match cases {
        let all = told(&text);
        let checked = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
        let checked = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
        let checked = crate::session::check_file(&text, antt_terms::StackBudget::UNLIMITED);
        let checked = super::modules::run_as(&[("lib.Low", low)], "lib.App", &text);
        let clauses = clauses_to_write(&first.advice, body);
        let cons: String = (0..n).map(|k| format!("k{k} ")).collect();
        let d = (checked.decls.iter().find(|d| d.name == "f")).expect("f");
        let f = checked.decls.last().expect("f");
        let f = checked.decls.last().expect("f");
        let first = d.errors.first();
        let indent = &clauses[..clauses.len() - clauses.trim_start().len()];
        let index = if ty == "V k" { "{k : ℕ} → " } else { "" };
        let line = named.replace(" and ", " ").replace('`', "");
        let lines = all.iter().flat_map(|it| it.lines());
        let nest = (0..deep).rev().fold(format!("x{deep}"), |inner, k| {
        let options = CheckOptions {
        let pasted: String = cases.iter().map(|c| format!(" | {c} ↦ zero")).collect();
        let said = format!("{:?}", t.obligations[0]);
        let said = the_refusal(&format!("{head}{text}")).words;
        let slip = the_refusal(&fin(other));
        let slips = ["w0", "ws n", "wn n", "none", step, &too_many, &unknown];
        let small = sucs(k, "zero");
        let Some(first) = all.first() else {
        let t = checked.decls.last().expect("t");
        let t = drawn(text);
        let t = refused_and_mended(&text, at, &[" — it is stuck on `"], &[]);
        let t = the_refusal(&format!("{data}{signature}\n{clauses}\n"));
        let t = the_refusal(&format!("{head}g c kf record {{ {first} }} = t\n{rest}"));
        let t = the_refusal(&format!("{head}{f}{clauses}"));
        let t = the_refusal(&format!("{head}{f}{clauses}"));
        let t = the_refusal(&format!("{head}{g}{clauses}"));
        let t = the_refusal(&format!("{nat}{open}f : ⊥ → ℕ → ℕ\nf e t = {body}\n"));
        let t = the_refusal(&format!("{NAT}{rest}"));
        let t = the_refusal(&format!("{OVER}{refused}"));
        let t = the_refusal(&format!("{over}{refused}"));
        let t = the_refusal(&format!("{over}{refused}"));
        let t = the_refusal(&format!("{over}{rest}"));
        let t = the_refusal(&format!("{over}{taken}"));
        let t = the_refusal(&short);
        let t = the_refusal(&text);
        let t = the_refusal(&text);
        let t = the_refusal(&text);
        let t = the_refusal(&text);
        let t = the_refusal(&with_the_data(function));
        let t = the_refusal(text);
        let t = the_refusal(text);
        let t = the_refusal(text);
        let t = the_refusal(text);
        let t = the_refusal(text);
        let text = format!(
        let text = format!("from lib.Low use ℕ, E2, c2, swp\n\n{text}");
        let text = format!("{data}{before}{after}");
        let text = format!("{NAT}f : ℕ → ℕ → ℕ\nf zero x0 = {nest}\nf (suc y) x0 = {nest}\n");
        let text = format!("{NAT}{data}{function}");
        let text = format!("{NAT}{rest}");
        let text = format!("{NAT}{rest}");
        let text = format!("{nat}{text}");
        let text = format!("{OVER}{block}");
        let text = format!("{pairs}{clauses}");
        let text = format!("{signature}\n{clauses}\n");
        line.rfind('m').expect("it is there"),
        lines.fold("mutual\n".to_string(), |text, l| text + "  " + l + "\n")
        match out_of_scope {
        named.words
        names
        on_n("k", "add zero n"),
        pasted_until_whole(&text, "", "zero"),
        pasted_until_whole(&text, "", "zero"),
        pasted_until_whole(&with_the_data(BENEATH_A_RECURSION), "", "zero"),
        pasted_until_whole(&with_the_data(IN_A_BLOCK), "  ", "zero"),
        pasted_until_whole(&with_the_data(ONE), "", "zero"),
        pasted_until_whole(&with_the_data(SEVERAL), "", "zero").len(),
        pasted_until_whole(dash, "", "zero"),
        pasted_until_whole(hides_the_path, "  ", "z"),
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data Nt : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        r#"data ℕ : Type 0 where
        rounds
        rounds.push(clauses);
        rounds[0],
        said.contains("on the face `j = 0`") && !said.contains("not in scope"),
        several.advice,
        several.code, "match-no-case-for-a-constructor-under-a-written-motive",
        several.words
        String::from_iter((0..200).map(|k| format!("(cons x{k} "))),
        sucs(40),
        sucs(41)
        t
        t.advice
        t.advice,
        t.code,
        t.code,
        t.code,
        t.code,
        t.code, "match-equation-solves-a-field-by-what-stands-after-it",
        t.code, "match-equation-solves-a-variable-by-what-stands-after-it",
        t.code, "match-equation-solves-across-a-dimension-with-faces",
        t.code, "match-goal-has-no-argument-to-match-on",
        t.code, "match-hypothesis-of-no-recursive-field",
        t.code, "match-hypothesis-where-no-motive-is-written",
        t.finding,
        t.finding,
        t.finding,
        t.span.0 as usize,
        t.span.0 as usize,
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        t.words
        text += &format!("f (pt {small}) t = zero\nf (seg {small} i) t = zero\n");
        text += &format!("f {h} t0 = zero\nf {h} (t1 t) = f {h} t\n");
        text("{n : ℕ} → T n")
        text.rfind('m').expect("it is there"),
        text[t.span.0 as usize..t.span.1 as usize].to_string()
        the_refusal(&empty).advice,
        the_refusal(&first).advice,
        the_refusal(&format!("{NAT}{in_a_clause}")).advice,
        the_refusal(&path).advice,
        the_refusal(&text).advice,
        unbound.words
        |f: &str, step: &str| format!("{f} : ℕ → ℕ\n{f} zero = zero\n{f} (suc n) = {step}\n");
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
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    (all.iter())
    (mended.iter()).for_each(|mended| admitted(&format!("{ORDINARY}{mended}")));
    (one.or(several))
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (a bound variable takes no implicit argument: applied, it prints as it is written)
    // (a call on a cycle is told as ever, though a helper stands beside it)
    // (a hole may be the call back)
    // (a match is read at an open parameter or level, which is then owed, with whose it is and what decides it)
    // (a part of another argument is still named)
    // (a type that is written by the data type's bare name is not quoted a second time)
    // (A variable hides what is spelled like it in the patterns of its own clause: a field that is declared under the name `D` is no name to propose beside `D.c`.)
    // (an item with an implicit argument, which is left out of the print; a tuple)
    // (functions that call each other are named together, after what they call)
    // (Matched AFTER the path constructor, the second argument is split beneath the cube: the case that is held to its faces is `f (loop i) _`, which two clauses make. It has no one body: the refusal stands
    // (no `elim` stands in this body, and none is spoken of but under an "if")
    // (nor of a dimension that a case of an `elim` expression writes)
    // (one that fits among those that do not)
    // (so too after a refusal of another kind: a constructor of another type, here; not after a name that nothing binds)
    // (so too of a constructor's implicit field)
    // (taken: the type is a data type, so clause 2 has a constructor's pattern)
    // (the advice is printed first: it shows no name that only the sentence explains)
    // (the case is `w (suc (suc n)) (loop i)`, the fourth clause's; the first clause for `loop` is the third)
    // (the case is shown as the clause writes it)
    // (the implicit argument written at the call would be refused)
    // (the last `m` of the text: the case's body)
    // (the line goes between the first two)
    // (the proof on which the two as quoted are stuck is said to be one, and nobody is told to name it)
    // (they are two values, told in the order of the sentence: what is found, then what is required)
    // (what each advises, taken)
    // (what merely names such a variable is no variable, and is told as before)
    // (Where a value shows the record of the recursion's hypotheses, nobody is told to name it on the left: no text can.)
    // (where the clause writes that argument as a blank, it is told by its number)
    // (why no `unfolding` line is advised there)
    // a case that claims to be absurd and is not: the cases to write stand in its place, as where no motive is written
    // a component that is left when another has been solved, in a later argument's equation
    // a definition that is sealed here: which, and what to do about it
    // a definition with holes: a sketch is told to fill them, and not to change its signature
    // A hypothesis's position does not part the run.
    // a name in the quoted type that the clause passes over
    // a path constructor's case: its faces ask for the end point's value, which is `zero`
    // a pattern's variable, an item and an outer function's variable are spelled so
    // a record of more fields than a context reads notes: the first fields are shown so
    // a type that computes to the data type is quoted as it is written
    // a variable from outside the match
    // an `elim` on a computed value has no variable for a pattern to replace
    // an index is open
    // an outer head over ONE part of the variable: no value of `gs` makes `p` of it, and nothing says that one does
    // beneath another argument's match: the clause that makes the case, and not the first that writes the constructor
    // by clauses: the second clause's
    // from another module
    // in an `elim`: the second case's
    // in the definition's own module
    // no scrutinee, at a function type that has no argument to match on
    // no scrutinee, at a type that is no function type
    // nothing is said of unfolding where a side is stuck on a variable
    // one that an earlier pattern of the clause has named is not listed again
    // several candidates of one spelling: the name once, and no `actual`
    // the advice, taken to the letter
    // the advice, taken to the letter
    // The argument that is matched here has left the state, and has no name but one that antt made up: the two arguments are told by their numbers and by what matches them.
    // the declarations; then for `g`, and for `f`, the type and its two constructors
    // The first equation solves `p` whole; the second is stuck on the order of the constructor's own fields, which no order of the function's arguments changes.
    // the implicit argument is advised only to a call whose own clause matches on it
    // the type of what is matched on is open: of the scrutinee, of the form's own argument, of a field under a nested pattern
    // two more, of which the compiler before this one refused the first at `same n ↦ n`, and admitted the second
    // two runs of implicit arguments, parted by an explicit one; the wrong name stands in the second: the second run's alone are listed
    // what the case is to hold is said too, where no constructor fits a field's type
    // where the compiler put it, at the first of them, whole.)
    // with its motive, on a scrutinee at no data type
    // with no scrutinee, at a type that is itself what is open
    /// all of it
    /// in bytes of the text
    /// the report's `expected` and `actual`
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    ];
    ];
    ];
    a0 : ℕ → XA
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(
    admitted(&absurd.replace(
    admitted(&block("g zero n", matches_the_second));
    admitted(&cases(
    admitted(&changes_it.replace("ℕ [ 0 = 1 ↦ zero ]", "ℕ"));
    admitted(&empty.replace("a ↦ zero ]", "a ↦ zero | mk (b x') ↦ elim x' [ ] ]"));
    admitted(&first.replace(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!(
    admitted(&format!("{data}(rep {{n = n}}) in p (suc n)\n"));
    admitted(&format!("{data}abbrev {swp}{f}{clause}"));
    admitted(&format!("{data}{swp}{by_parts}"));
    admitted(&format!("{data}{swp}{f}unfolding swp\n{clause}"));
    admitted(&format!("{head}sq zero i j = zero\nsq (suc n) i j = n\n"));
    admitted(&format!("{head}{h}h i {{A = T}} l m = zero\n"));
    admitted(&format!("{head}{h}h i {{C = T}} l m = zero\n"));
    admitted(&path.replace("j ↦ zero ]", "j ↦ zero | seg (suc _) j ↦ zero ]"));
    admitted(&text(
    admitted(&text("c z n", "z", "refl y = y"));
    admitted(&text("{n : ℕ} → T n"));
    admitted(&text("{n = suc n} "));
    admitted(&text);
    admitted(&text.replace("↦ zero ]", "↦ zero | holds (suc _) ↦ zero ]"));
    admitted(&with_the_data(
    admitted_there(&low("abbrev pub"), &format!("{f}{clause}"));
    admitted_there(&low("pub"), by_parts);
    advice: String,
    all
    all.pop().expect("counted")
    ap : (k : ℕ) (i : 𝕀) → XA [ i = 0 ↦ a0 k | i = 1 ↦ a0 k ]
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!advice.contains("a motive over the indices"), "{advice}");
    assert!(!advice.contains("unfolding"), "{advice}");
    assert!(!slip.words.contains("With no motive"), "{}", slip.words);
    assert!(!t.advice.contains("before the argument"), "{}", t.advice);
    assert!(!t.advice.contains("declare"), "{}", t.advice);
    assert!(!t.advice.contains("declare"), "{}", t.advice);
    assert!(!t.advice.contains("hypothesis"), "{}", t.words);
    assert!(!t.advice.contains("implicit"), "{}", t.words);
    assert!(!t.advice.contains("tuple pattern"), "{}", t.advice);
    assert!(!t.advice.contains('x'), "{}", t.advice);
    assert!(!t.finding.contains("`x`"), "{}", t.finding);
    assert!(!t.finding.contains("not in scope"), "{}", t.finding);
    assert!(!t.words.contains("`elim`"), "{}", t.words);
    assert!(!t.words.contains("argument"), "{}", t.words);
    assert!(!t.words.contains("at no argument"), "{}", t.words);
    assert!(!t.words.contains("bound outside the match"), "{}", t.words);
    assert!(!t.words.contains("could"), "{}", t.words);
    assert!(!t.words.contains("is not in scope here"), "{}", t.words);
    assert!(!t.words.contains("name it there first"), "{}", t.words);
    assert!(!t.words.contains("name it there first"), "{}", t.words);
    assert!(!t.words.contains("name it there first"), "{}", t.words);
    assert!(!t.words.contains("name it there first"), "{}", t.words);
    assert!(!t.words.contains("name it there first"), "{}", t.words);
    assert!(!t.words.contains("not in scope"), "{}", t.words);
    assert!(!t.words.contains("not in scope"), "{}", t.words);
    assert!(!t.words.contains("the two types"), "{}", t.words);
    assert!(!t.words.contains("unfold"), "{}", t.words);
    assert!(!t.words.contains("{name = …}"), "{}", t.words);
    assert!(all.is_empty(), "{}", said(&all));
    assert!(it.advice.contains("g (cons x0 nil) = …"), "{}", it.words);
    assert!(notes(8).is_empty());
    assert!(place.starts_with(at), "at {place}\n{}", t.words);
    assert!(some_empty[0][0].ends_with(" [ ]"), "{some_empty:?}");
    assert!(text[t.span.0 as usize..].starts_with("elim b"), "{text}");
    assert!(whole.contains(part), "`{part}` is not in:\n{whole}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(&circle[t.span.0 as usize..t.span.1 as usize], "suc zero");
    assert_eq!(&text[t.span.0 as usize..t.span.1 as usize], "suc a");
    assert_eq!((&*t.declaration, t.code), ("hc", "match-face-not-met"));
    assert_eq!(all.len(), 1, "{}", said(&all));
    assert_eq!(at(later), "f (loop i) zero = zero");
    assert_eq!(drawn, "cannot-be-unfolded-here");
    assert_eq!(drawn, code);
    assert_eq!(field.code, "implicit-named-again", "{}", field.words);
    assert_eq!(g.code, "match-missing-case", "{}", g.words);
    assert_eq!(none.code, "pattern-names-no-implicit", "{}", none.words);
    assert_eq!(notes(11), [true, true]);
    assert_eq!(notes(9), [true, true]);
    assert_eq!(one.advice, "write the case `suc _ ↦ …`");
    assert_eq!(pasted[0][0], "(x ∷ []) ≤? suc _ = zero", "{pasted:?}");
    assert_eq!(pasted_until_whole(con, "", "z"), [["f ((x) _) = z"]]);
    assert_eq!(pasted_until_whole(field, "", "z"), [["f (c _) = z"]]);
    assert_eq!(pasted_until_whole(head, "", "z"), [["(x) w = z"]]);
    assert_eq!(pasted_until_whole(hidden, "  ", "z"), [["f (D.c _) = z"]]);
    assert_eq!(pasted_until_whole(like, "", "yea").len(), 1);
    assert_eq!(slip.kind, "TypeMismatch", "{}", slip.words);
    assert_eq!(some_empty.len(), 1, "{some_empty:?}");
    assert_eq!(some_empty[0].len(), 5, "{some_empty:?}");
    assert_eq!(t.advice, "write the case `cons _ _ ↦ …`");
    assert_eq!(t.advice, "write the cases:\n  b ↦ …\n  c ↦ …");
    assert_eq!(t.advice, "write the clause `f zero i = elim i [ ]`");
    assert_eq!(t.advice, format!("declare `z` before `n`, or {helper}"));
    assert_eq!(t.advice, helper);
    assert_eq!(t.advice, lists("`{A}`, `{C}`"));
    assert_eq!(t.code, "match-argument-of-a-call-is-at-no-record-type");
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-face-not-met", "{}", t.words);
    assert_eq!(t.code, "match-goal-is-no-function", "{}", t.words);
    assert_eq!(t.code, "match-no-choice-of-arguments-serves-the-calls");
    assert_eq!(t.code, "match-no-choice-of-arguments-serves-the-calls");
    assert_eq!(t.code, "match-not-exact-split", "{}", t.words);
    assert_eq!(t.code, "match-not-exact-split", "{}", t.words);
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    assert_eq!(t.code, "match-not-structural", "{}", t.words);
    assert_eq!(t.code, "match-pattern-at-a-dimension", "{}", t.words);
    assert_eq!(t.code, "match-tuple-pattern-at-no-record", "{}", t.words);
    assert_eq!(t.code, "match-tuple-pattern-at-no-record", "{}", t.words);
    assert_eq!(t.code, "match-wrong-constructor", "{}", t.words);
    assert_eq!(t.code, "match-wrong-constructor", "{}", t.words);
    assert_eq!(t.code, "tuple-pattern-of-another-length", "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.code, code, "{}", t.words);
    assert_eq!(t.declaration, "g");
    assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
    assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
    assert_eq!(t.kind, "IndexEquationNotSolved", "{}", t.words);
    assert_eq!(t.kind, "NotYetSupported", "{}", t.words);
    assert_eq!(t.kind, "TypeMismatch", "{}", t.words);
    assert_eq!(t.sides, (None, Some("ℕ → ℕ".to_string())));
    assert_eq!(t.sides, (Some("(ℕ → ℕ) → ℕ".to_string()), None));
    assert_eq!(t.sides, (Some("Vec Bool n × ℕ".to_string()), None));
    assert_eq!(t.sides, (Some("Vec Bool n".to_string()), None));
    assert_eq!(t.sides, (Some("ℕ".to_string()), None));
    assert_eq!(t.sides, sides("Fam idn", Some("Bool")));
    assert_eq!(t.sides, sides("Vec ℕ n'", Some("Bool")));
    assert_eq!(t.sides, sides("ℕ", None));
    assert_eq!(the_refusal(&absurd).advice, advice);
    assert_eq!(the_refusal(&no_motive).advice, advice);
    assert_eq!(twice.code, "implicit-named-again", "{}", twice.words);
    assert_eq!(unbound.kind, "Scope", "{}", unbound.words);
    assert_ne!(other.kind, "TypeMismatch", "{}", other.words);
    b0 : XA → XB
    base : T3
    bq : (k : ℕ) (i j : 𝕀) → XB [ i = 0 ↦ b0 (ap k j) | i = 1 ↦ b0 (ap k j) | j = 0 ↦ b0 (a0 k) | j = 1 ↦ b0 (a0 k) ]
    c0 : XB → XC
    code: &'static str,
    cons : Node → Chain → Chain
    const B: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata B : ℕ → Type 0 where\n  nil : B zero\n  cons : {n : ℕ} → B n → B (suc n)\n  p : {n : ℕ} (r : B n) → Prim.Path (B (suc (suc n))) (cons (cons r)) (cons (cons r))\n\n";
    const OVER: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : A → L A → L A\n";
    const OVER: &str = r#"data ℕ : Type 0 where
    cp : (k : ℕ) (i : 𝕀) → XC [ i = 0 ↦ c0 (bq k i i) | i = 1 ↦ c0 (b0 (a0 k)) ]
    declaration: String,
    es : {n : ℕ} → Odd n → Even (suc n)
    ez : Even zero
    finding: String,
    for (before, after) in [
    for (body, advice) in [
    for (clauses, mended) in [
    for (code, on, signature, clauses) in [
    for (code, text, advice, ways) in rows {
    for (data, [ty, base, step], [its_ty, its_base, its_step]) in types {
    for (function, clauses) in [
    for (function, declaration, span) in [
    for (refused, as_a_parameter, at_the_type) in [
    for (refused, code, advice, followed) in rows {
    for (rest, binders, names, one, other, case) in [
    for (rest, said) in [
    for (short, aside, whole) in [
    for (shows, block, (declaration, code, at), finding, advice, ways) in rows {
    for (shows, rest, cases) in rows {
    for (signature, clauses, at, names) in [
    for (text, code, says, advises) in [
    for (text, owed, edit) in [
    for (text, says, out_of_scope) in [
    for clauses in [
    for clauses in [
    for clauses in [
    for d in &checked.decls {
    for first in ["a = m ; b = t", "b = t ; a = m"] {
    for h in [format!("(pt {n})"), format!("(seg {n} i)")] {
    for k in 0..30 {
    for other in [
    for refused in [
    for rest in [
    for t in [&hole, &implicit] {
    for taken in [
    for text in [
    for text in [
    format!("{DATA}{function}")
    go : (As : L) → (n : Nt) → Eq (len As) n → Nt
    go : (D : Nt) → (d : Dc) → (ds : Ls) → In (ind D) (cs d ds) → Nt → Nt
    go : (G : L) → (As : L) → (G' : L) → Eq G' (app As G) → Lift G G'
    go As _ refl = z
    go D _ _ (there i) w = w
    go D _ _ here w = w
    go G As _ refl = lz {G = G} As
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(
    holds(&hole.advice, "fill the hole at ");
    holds(&implicit.advice, "{v = …}");
    holds(&implicit.finding, remark);
    holds(&later.finding, " — in the case `f p ez fz`");
    holds(&later.finding, "`0` = `add p.1 p.1`");
    holds(&one.finding, "claims that no constructor fits, and ");
    holds(&t.advice, "declare `φ` as a module's parameter");
    holds(&t.advice, "fill the holes of `same-pair`");
    holds(&t.advice, "give it as `app {A = …}`");
    holds(&t.advice, "matches, before `x`, or after argument 3");
    holds(&t.advice, "take clause 3 out");
    holds(&t.advice, "write a record's pattern for `p`");
    holds(&t.advice, "write a variable or `_` for the dimension `i`");
    holds(&t.finding, " true i` gives `jb`, where `ja` is wanted");
    holds(&t.finding, ") i)` gives ");
    holds(&t.finding, "` gives `suc k`, where `k` is wanted");
    holds(&t.finding, "`f`");
    holds(&t.finding, "`p` stands before a dimension that has faces");
    holds(&t.finding, "an earlier equation has solved `p` whole");
    holds(&t.finding, "cannot solve the index equation `p y` = `n`");
    holds(&t.finding, "in the case `f n (y , z) (rfl _) ");
    holds(&t.finding, "lacks a field of what the pattern takes apart");
    holds(&t.finding, "no case of the `elim` covers 2 cases");
    holds(&t.finding, "on the face `i = 1` the case `g2 (dl (fs ");
    holds(&t.finding, "on the face `i = 1` the case `ibp ");
    holds(&t.finding, "the call `g (h n)` is not structural");
    holds(&t.finding, "the function's clause writes no pattern");
    holds(&t.words, "gives `suc (f x)`, where `f x` is wanted");
    holds(&t.words, "in the case `f n (v1 a b)`");
    holds(&t.words, "in the case `f p (ep c d)`");
    holds(&t.words, "is not structural");
    holds(&t.words, "is the induction hypothesis of `x`");
    holds(&t.words, "the result of a recursive call");
    holds(&t.words, "this `refl` lands at index `n`");
    holds(&the_refusal(&wide).finding, "`a.f0` = `(many b n).f0`");
    holds(&told_with(&open, true)[0].finding, "is not structural");
    holds(&tuple.finding, remark);
    if plain.code == "match-not-structural" {
    if t.finding.contains("`H ") {
    kind: String,
    leaf : Three → Node
    let (_, drawn, _) = of_f(&low("pub"), &format!("{f}unfolding swp\n{clause}"));
    let (_, drawn, advice) = of_f(&low("pub"), &format!("{f}{clause}"));
    let (aa, bb) = (on_n("aa", "add2 (bb n) (h n)"), on_n("bb", "aa n"));
    let (f, g) = (on_n("f", "g n"), on_n("g", "f n"));
    let (f_h, main) = (on_n("f", "h (g n)"), on_n("main", "f (suc n)"));
    let (h, sum) = (on_n("h", "suc (h n)"), on_l("sum", "ℕ", "h x"));
    let (len, lens) = (on_l("len", "ℕ", "len xs"), on_l("lens", "(L ℕ)", "lens xs"));
    let (mut text, mut rounds) = (text.to_string(), Vec::new());
    let (swapped, via) = (
    let absurd = format!(
    let add = "add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = suc (add n m)\n".to_string();
    let admitted_there = |low: &str, text: &str| {
    let advice = "if only a size gets smaller, match on an index or an added number that counts it, and pass the smaller number at the call";
    let advice = "write a clause for each case of the `elim`, with the case's pattern in place of the variable that the `elim` matches on";
    let advice = "write the cases:\n  mk a zero ↦ …\n  mk a (suc _) ↦ …";
    let advice = "write the pattern's own variable at the argument that gets smaller";
    let advice = the_refusal(&by_a_motive).advice;
    let all = block(&[&aa, &bb, &h, &others[0], &others[1], &others[2]]);
    let all = told(&with_the_data(
    let all = told(text);
    let all = told_with(&sketch, true);
    let all: Vec<u64> = (6..13).map(steps).collect();
    let at = |text: &str, t: &Told| text[t.span.0 as usize..t.span.1 as usize].to_string();
    let at = |text: &str| {
    let below: String = (0..40)
    let block = "mutual\n  ev : ℕ → Bool\n  ev zero = true\n  ev (suc n) = od n\n  od : ℕ → Bool\n  od zero = false\n";
    let block = format!(
    let block = |all: &[&String]| {
    let block = |call: &str, g: &str| {
    let both = "both : ℕ → ℕ → ℕ\nboth zero m = m\nboth (suc n) zero = n\nboth (suc n) (suc m) = both n (m + m) + both ";
    let by_a_motive = format!(
    let by_parts = "f : (a b : ℕ) → E2 (swp (a , b)) → ℕ\nf a b (c2 c d) = d\n";
    let cases = |cases: &str| {
    let changes_it = format!(
    let checked = antt_terms::with_large_stack(move |stack| {
    let circle =
    let circle = format!(
    let clause = "f y (c2 c d) = d\n";
    let clause = the_refusal(&with_the_data("no : Three → ℕ\nno x = elim x [ ]\n"));
    let code = "match-equation-solves-a-field-by-what-stands-after-it";
    let code = "match-needs-what-is-still-open";
    let code = "match-side-of-an-equation-at-a-record-type-may-become-a-variable";
    let code = "match-side-of-an-equation-at-a-record-type-may-become-a-variable";
    let code = "pattern-names-no-implicit";
    let con = r#"data N : Type 0 where
    let dash = r#"data ℕ : Type 0 where
    let data = "data H : ℕ → Type 0 where\n  holds : (m : ℕ) → H m\ndata G : ℕ → ℕ → Type 0 where\n  both : (m n : ℕ) → G m n\nrecord R : Type 0 where\n  x : ℕ\n  y : ℕ\ndata E : Type 0 where\nabbrev same : ℕ → ℕ\nsame n = n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata E2 : ℕ × ℕ → Type 0 where\n  c2 : (c d : ℕ) → E2 (c , d)\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata E2 : ℕ × ℕ → Type 0 where\n  c2 : (c d : ℕ) → E2 (c , d)\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Sq : Type 0 where\n  pt : ℕ → Sq\n  ln : (n : ℕ) (i : 𝕀) → Sq [ i = 0 ↦ pt n | i = 1 ↦ pt (suc n) ]\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndouble : ℕ → ℕ\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc k + m = suc (k + m)\n\ndata Vv : ℕ → Type 0 where\n  v0 : (n : ℕ) → Vv n\n  v1 : (a b : ℕ) → Vv (a + b)\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\n◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nr : ℕ → ℕ\nr zero = zero\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nNat : Type 0\nNat = ℕ\n\nTwo : Type 0\nTwo = ℕ × ℕ\n\nFun : Type 0\nFun = ℕ → ℕ\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata D : Bool → Type 0 where\n  dt : D true\n  df : ℕ → D false\n  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]\nabbrev idf : {A : Type 0} → A → A\nidf a = a\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Eq (a : ℕ) : ℕ → Type 0 where\n  rfl : Eq a a\n\ndouble : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev K : ℕ → Type 0\nK n = ℕ\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Fin : ℕ → Type 0 where\n  fz : (n : ℕ) → Fin (suc n)\ndata Le : ℕ → ℕ → Type 0 where\n  le : (n : ℕ) → Le n n\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Opt (A : Type 0) : Type 0 where\n  none : Opt A\n  some : A → Opt A\ndata Eq (a : ℕ) : ℕ → Type 0 where\n  refl : Eq a a\n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\nign : {k : ℕ} → P k → ℕ\nign q = zero\n\nrep : {n : ℕ} → P n\nrep {n = zero} = p zero\nrep {n = suc n} = let u = ign ";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\np : S¹ → ℕ → ℕ\np base n = n\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata T : ℕ → Type 0 where\n  a : (n : ℕ) → T n\n  w : (n : ℕ) → T n → T n\n  p : (n : ℕ) (x : T n) (i : 𝕀) → T n [ i = 0 ↦ w n x | i = 1 ↦ x ]\n\nf : T zero → ℕ\n";
    let data = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\ndata S : (n : ℕ) → Vec n → Type 0 where\n  mk : {n : ℕ} → (v : Vec n) → S n v\n\ng : (n : ℕ) → (w : Vec n) → S n w → ℕ\n";
    let data = format!("{NAT}Shut : Type 0\nShut = ⊥\n");
    let drawn = |text: &str| {
    let e = "e : (ℕ → ℕ × Bool) → ℕ\ne f = ";
    let empty = format!(
    let eval = "eval : Exp → ℕ\neval (neg a) = eval a\neval (add a b) = eval a + eval b\neval (sub a b) = eval ";
    let f = "f : (y : ℕ × ℕ) → E2 (swp y) → ℕ\n";
    let f = "f : {a : Box} (b : Box) (n : ℕ) → Eq a (many b n) → ℕ\n";
    let f = "f : {A : Type 0} → {C : Type 0} → List A → List C → ℕ\n";
    let f = "f : ℕ → ℕ\nf zero = zero\nf (suc n) = f n + f ";
    let f = "f : ℕ → ℕ\nf zero = zero\nf (suc n) = n + ";
    let field = r#"data N : Type 0 where
    let field = the_refusal(&format!(
    let fields: String = (0..300).map(|k| format!("  f{k} : ℕ → ℕ\n")).collect();
    let fin = |motive: &str| {
    let first = format!(
    let first = told(text).remove(0);
    let form = the_refusal(&with_the_data("no : Three → ℕ\nno = λ x. elim x [ ]\n"));
    let g = "g : {A : Type 0} → List A → {B : Type 0} → {C : Type 0} → List B → List C → ℕ\n";
    let g = "g : {n : ℕ} → Bool → Vec n → ℕ\ng {n = zero} false v = zero\ng {n = suc n} false v = g {n = n} true (h n)\ng true v = ";
    let g = (all.iter().find(|t| t.declaration == "g")).unwrap_or_else(|| panic!("{}", said(&all)));
    let h = "h : (i : 𝕀) → {A : Type 0} → [ i = 0 ] → {C : Type 0} → List A → List C → ℕ\n";
    let h = "h : (n : ℕ) → Vec n\nh zero = nil\nh (suc n) = cons n (h n)\n";
    let half = "abbrev half : ℕ → ℕ\nhalf zero = zero\n";
    let head = "data B : Type 0 where\n  t f : B\n\nabbrev U : B → Type 0\nU t = record { b : B }\nU f = record { a : B ; b : B }\n\ndata K : B → Type 0 where\n  kt : K t\n  kf : K f\n\ng : (c : B) → K c → U c → B\n";
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\nrecord XY : Type 0 where\n  x : ℕ\n  y : ℕ\n\n";
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata Vec : ℕ → Type 0 where\n  nil : Vec zero\n  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)\n\n\
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord XY : Type 0 where\n  pub x : ℕ\n  pub y : ℕ\n\ndata EP : XY → ℕ → Type 0 where\n  ep : (c d : ℕ) → EP (record { x = d ; y = c }) c\n\nmod _ (k : ℕ → ℕ) where\n";
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nsq : ℕ → (i j : 𝕀) → ℕ [ ]\n";
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Bool : Type 0 where\n  true false : Bool\ndata Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)\n\n";
    let head = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata List (A : Type 0) : Type 0 where\n  [] : List A\n  cons : A → List A → List A\n\n";
    let head = "mod _ (g : ℕ → ℕ) (mk : (a b : ℕ) → a ≤ b → a ≤ g b) where\n  f : {n : ℕ} (m : ℕ) → suc m ≤ n → ℕ\n  f zero (s≤s q) = zero\n";
    let head = format!(
    let head = format!(
    let head = r#"data N : Type 0 where
    let helper = "write a variable for the pattern `Prim.refl`, and match on that variable in a `where` function that takes it, the variables in its type and what depends on them, and `y` at a type that is no pretype, or not at all";
    let hidden = r#"data N : Type 0 where
    let hides_the_path = r#"data N : Type 0 where
    let hole = the_refusal(
    let i = "i : {n : ℕ} → Vec n → ℕ\ni {n = zero} nil = zero\n";
    let implicit = the_refusal(
    let implicit = the_refusal(&format!(
    let in_a_clause = "data P : Type 0 where\n  mk : ℕ → P\ndata Q : Type 0 where\n  mq : ℕ → Q\nf : ℕ → Q → ℕ\nf zero q = elim q as (λ _. ℕ) [ mq k ↦ k ]\n";
    let in_an_elim = the_refusal(&format!(
    let it = &told(&text)[0];
    let later = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata S¹ : Type 0 where\n  base : S¹\n  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]\n\nf : S¹ → ℕ → ℕ\nf base zero = zero\nf base (suc n) = zero\nf (loop i) zero = zero\nf (loop i) (suc n) = suc (suc zero)\n";
    let later = the_refusal(&format!(
    let le = |motive: &str| {
    let like = r#"data Tw : Type 0 where
    let line = format!(
    let lists = |names: &str| {
    let low = |marks: &str| {
    let matches_both = "  g zero zero = zero\n  g (suc a) zero = zero\n  g zero (suc b) = f b\n  g (suc a) (suc b) = f b\n";
    let matches_the_second = "  g a zero = zero\n  g a (suc b) = f b\n";
    let mut all = told(text);
    let mut all = Vec::new();
    let mut text = format!(
    let n = sucs(30, "n");
    let named = the_refusal(&format!("{data}p (loop j) i = suc i\n"));
    let names_it = format!(
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let nat = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let no = "no : {n : ℕ} → Even n → Odd n → ⊥\n";
    let no_motive = absurd.replace(" as (λ _. ℕ)", "");
    let none = the_refusal(&format!(
    let none: &[&str] = &[];
    let notes = |deep: usize| {
    let of_a_family = "f : (y : ℕ) → W (c zero y) → (x : ℕ) × Id ℕ y (suc x)\n";
    let of_an_equation = "g : (n x y : ℕ) → Id (Two n n) (c n x) (c n y) → Id ℕ x y\n";
    let of_f = |low: &str, text: &str| {
    let on_l = |f: &str, a: &str, step: &str| {
    let on_n =
    let one = (advice.split_once("write the clause `"))
    let one = the_refusal(&format!(
    let one = the_refusal(&with_the_data(
    let open = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\ng : {A : Type 0} → (ℕ → A) → ℕ → A\ng f n = f n\n\non : {A : Type 0} → (A → ℕ) → ℕ\non f = zero\n\nnone : {A : Type 0} → ℕ → List A\nnone n = nil\n\n";
    let open = format!("{OVER}{}", block(&[&on_n("h", "?"), &sum]));
    let other = the_refusal(&format!(
    let others = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata W : Type 0 where\n  w0 : W\n  ws : W → W\n  wn : ℕ → W\npattern abbrev none : W\nnone = w0\n";
    let others = ["u", "v", "w"].map(|f| on_n(f, "aa (suc n)"));
    let over = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
    let over = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata Two : ℕ → ℕ → Type 0 where\n  c : (n x : ℕ) → Two n n\n\
    let over = format!(
    let over = format!(
    let over = format!(
    let over = format!(
    let pairs = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata E : ℕ → ℕ → Type 0 where\n  other : (a b : ℕ) → E a b\n  same : (n : ℕ) → E n n\n\ng : (h : ℕ → ℕ) (x : ℕ) → E (h x) (h x) → ℕ\n";
    let pasted = pasted_until_whole(text, "", "zero");
    let path = format!(
    let place = &whole[t.span.0 as usize..];
    let plain = the_refusal(&format!("{data}double = λ n. double n\n"));
    let plus = add.replace("add", "add2");
    let remark = "proved by `refl`; the value is in the notation antt prints, which is not always source syntax)";
    let rep = "ign : {k : ℕ} → Vec k → ℕ\nign v = zero\nrep : {n : ℕ} → Bool → Vec n\nrep {n = zero} b = nil\nrep {n = suc n} false = cons zero (rep {n = n} true)\nrep {n = suc n} true = cons (ign (rep ";
    let rest = "g c kf record { a = m ; b = f } = t\ng t k record { b = t } = t\ng t k record { b = f } = t\n";
    let rounds = pasted_until_whole(&with_the_data(AT_A_PATH_CONSTRUCTOR), "", "zero");
    let rounds = pasted_until_whole(text, "", "z");
    let rows = [
    let rows: &[(&str, &str, &[&str])] = &[
    let rows: &[(&str, &str, &str, &[(&str, &str)])] = &[
    let rows: &[(&str, &str, (&str, &str, &str), &str, &str, &[(&str, &str)])] = &[
    let said = &told(text)[0].words;
    let several = (advice.split_once("write the clauses:\n"))
    let several = the_refusal(
    let sides = |a: &str, b: Option<&str>| (Some(a.to_string()), b.map(str::to_string));
    let signature = "is-zero : (n : ℕ) → Opt (Eq n zero)\n";
    let since = "the block: the block's functions do not all call each other";
    let sketch = format!(
    let slip = the_refusal(&format!(
    let some_empty = pasted_until_whole(&with_the_data(SOME_EMPTY), "", "zero");
    let sorts = "mutual\n  data T : Type 0 where\n    t0 : T\n    ts : U → T\n  data U : Type 0 where\n    u0 : U\n    us : T → U\n";
    let steps = |n: usize| {
    let sucs = |k: usize, x: &str| format!("{}{x}{}", "(suc ".repeat(k), ")".repeat(k));
    let sucs = |k: usize| format!("{}n{}", "(suc ".repeat(k), ")".repeat(k));
    let swp = "swp : ℕ × ℕ → ℕ × ℕ\nswp x = (x.1 , x.0)\n\n";
    let t = (all.iter().find(|t| t.code == code)).unwrap_or_else(|| panic!("{}", said(&all)));
    let t = drawn(
    let t = drawn(
    let t = drawn(
    let t = refused_and_mended(
    let t = refused_and_mended(
    let t = refused_and_mended(
    let t = refused_and_mended(
    let t = refused_and_mended(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(
    let t = the_refusal(&block("g n zero", matches_both));
    let t = the_refusal(&block("g n zero", matches_the_second));
    let t = the_refusal(&cases("leaf n ↦ n | node (f → h) ↦ h | nil ↦ zero"));
    let t = the_refusal(&cases("node (f → h) ↦ h | nil ↦ zero | cons _ _ ↦ zero"));
    let t = the_refusal(&circle);
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!(
    let t = the_refusal(&format!("{data}p (loop _) i = suc i\n"));
    let t = the_refusal(&format!("{data}r (suc n) = unfold ◌+◌ in (zero + r n)\n"));
    let t = the_refusal(&format!("{data}rep in p (suc n)\n"));
    let t = the_refusal(&format!("{data}{swp}{f}{clause}"));
    let t = the_refusal(&format!("{head}{h}h i {{B = T}} l m = zero\n"));
    let t = the_refusal(&format!("{NAT}{text}"));
    let t = the_refusal(&format!("{over}{f}f b n rfl = zero\n"));
    let t = the_refusal(&line);
    let t = the_refusal(&text(""));
    let t = the_refusal(&text("c n z", "z", "refl y = y"));
    let t = the_refusal(&text("c n", "n", "refl y = y"));
    let t = the_refusal(&text);
    let t = the_refusal(&text);
    let t = the_refusal(&text);
    let t = the_refusal(&text);
    let t = the_refusal(&text);
    let t = the_refusal(&whole);
    let t = the_refusal(&with_the_data(IN_AN_ELIM));
    let t = the_refusal(&with_the_data(ONE));
    let t = the_refusal(&with_the_data(SEVERAL));
    let t = the_refusal(text);
    let text =
    let text =
    let text = "data N : Type 0 where\n  z : N\n\ninfixl 6 ◌+´◌\ndata D : Type 0 where\n  c : N → D\n  ◌+´◌ : D → D → D\n\ndata E : Type 0 where\n  g : (◌+´◌+´◌ : N) → D → E\n\nf : E → N\nf (g n (c m)) = n\n";
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev Loop : ℕ → Type 0\nLoop n = (i : 𝕀) → ℕ [ i = 0 ↦ n | i = 1 ↦ n ]\n\nk : (n : ℕ) → Loop n\nk zero j = suc zero\nk (suc m) j = suc m\n";
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ndata D : Type 0 where\n  d0 : D\n  dl : (n : ℕ) (i : 𝕀) → D [ i = 0 ↦ d0 | i = 1 ↦ d0 ]\n\nf : D → ℕ × ℕ → ℕ\nf d0 (a , b) = a\nf (dl n i) (a , b) = suc a\n";
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!("{data}f : (n : ℕ) → Vv (suc n) → ℕ\nf n (v0 k) = k\nf n (v1 a b) = a\n");
    let text = format!("{data}g : Sq → ℕ\ng s = elim s as (λ _. ℕ) [ pt k ↦ k | ln m j ↦ m ]\n");
    let text = format!("{NAT}c : (ℕ → ℕ) → ℕ\nc b = elim b [ ]\n");
    let text = r#"data ℕ : Type 0 where
    let text = r#"data ℕ : Type 0 where
    let text = |args: &str, at: &str, rest: &str| {
    let text = |field: &str| {
    let text = |ty: &str| {
    let text: &'static str = Box::leak(text.to_string().into_boxed_str());
    let three: Vec<u64> = all.windows(4).map(|w| w[3].abs_diff(w[0])).collect();
    let top = on_n("top", "via n");
    let tuple = the_refusal(&format!(
    let twice = the_refusal(&format!(
    let ty = "T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = T n\n".to_string();
    let types = "mutual\n  data Ev : Type 0 where\n    e0 : Ev\n    e1 : Od → Ev\n  data Od : Type 0 where\n    o1 : Ev → Od\n  data Ring : Type 0 where\n    knot : Ring\n    round : (i : 𝕀) → Ring [ i = 0 ↦ knot | i = 1 ↦ knot ]\n";
    let types = [
    let unbound = the_refusal(&format!(
    let variable = the_refusal(&format!(
    let vectors = "data V : ℕ → Type 0 where\n  v0 : V zero\n  vs : {k : ℕ} → V k → V (suc k)\n";
    let whole = format!("{ORDINARY}{text}");
    let wide = format!(
    let with_a_circle = format!("{sorts}{circle}");
    loop : (i : 𝕀) → T3 [ i = 0 ↦ base | i = 1 ↦ base ]
    loop {
    ma0 : ℕ → MA A
    ma0 : ℕ → MA A
    ma1 : MB A → MA A
    ma1 : MB A → MA A
    map : (k : ℕ) (i : 𝕀) → MA A [ i = 0 ↦ ma0 k | i = 1 ↦ ma0 k ]
    map : (k : ℕ) (i : 𝕀) → MA A [ i = 0 ↦ ma0 k | i = 1 ↦ ma0 k ]
    mb0 : MB A
    mb0 : MB A
    mb1 : MA A → MB A → MB A
    mb1 : MA A → MB A → MB A
    mbp : (x : MA A) (i : 𝕀) → MB A [ i = 0 ↦ mb1 x mb0 | i = 1 ↦ mb1 x mb0 ]
    mbp : (x : MA A) (i : 𝕀) → MB A [ i = 0 ↦ mb1 x mb0 | i = 1 ↦ mb1 x mb0 ]
    nil : Chain
    os : {n : ℕ} → Even n → Odd (suc n)
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    refused_and_mended(
    sides: (Option<String>, Option<String>),
    span: (u32, u32),
    t
    t0 : T1
    t1 : T2 → T1
    told_with(text, false)
    u1 : T1 → T2
    words.iter().for_each(|part| holds(&t.words, part));
    words: String,
    wrap : Chain → Node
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
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
  [] : List
  [] : List A
  a (suc n) (t1 x) = b n x
  a (suc n) t0 = zero
  a (t1 x) (suc n) = b n x
  a (t1 x) false = zero
  a (t1 x) true = b x
  a (t1 x) true = b x
  a (t1 x) zero = zero
  a (t1 y) = zero
  a : T1 → Bool → ℕ
  a : T1 → Bool → ℕ
  a : T1 → ℕ
  a : T1 → ℕ
  a : T1 → ℕ → ℕ
  a : ℕ → T1 → ℕ
  a b c : Three
  a t0 (suc n) = zero
  a t0 = zero
  a t0 = zero
  a t0 false = zero
  a t0 true = zero
  a t0 true = zero
  a t0 zero = zero
  a y = zero
  a y false = zero
  a zero (t1 x) = zero
  a zero t0 = zero
  add sub : Exp → Exp → Exp
  axm : Nt → Dc
  axm : Nt → Dc
  axm : Nt → Dc
  b (suc m) (u1 y) = a (suc m) y
  b (suc m) (u1 y) = a y (suc m)
  b (u1 x) = a x true
  b (u1 x) = a x true
  b (u1 x) = zero
  b (u1 x) = zero
  b : T2 → ℕ
  b : T2 → ℕ
  b : T2 → ℕ
  b : T2 → ℕ
  b : ℕ → T2 → ℕ
  b : ℕ → T2 → ℕ
  b zero (u1 y) = zero
  b zero (u1 y) = zero
  base : S¹
  base : S¹
  base : S¹
  base : S¹
  c : (x : N) → D
  c : N → D
  c : N → D
  cons : Nt → L → L
  cons : Nt → L → L
  cons : Nt → L → L
  cons : Nt → L → L
  cons : Nt → L → L
  cons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  cs : Dc → Ls → Ls
  cs : Dc → Ls → Ls
  cs : Dc → Ls → Ls
  d0 d1 : D
  data Chain : Type 0 where
  data Even : ℕ → Type 0 where
  data MA (A : Type 0) : Type 0 where
  data MA (A : Type 0) : Type 0 where
  data MB (A : Type 0) : Type 0 where
  data MB (A : Type 0) : Type 0 where
  data Node : Type 0 where
  data Odd : ℕ → Type 0 where
  data T1 : Type 0 where
  data T2 : Type 0 where
  data T3 : Type 0 where
  data XA : Type 0 where
  data XB : Type 0 where
  data XC : Type 0 where
  decl : {d : Dc} {ds : Ls} → Nt → Env (cs d ds)
  decl : {d : Dc} {ds : Ls} → Nt → Env (cs d ds)
  decl : {d : Dc} {ds : Ls} → Nt → Env (cs d ds)
  df : ℕ → D false
  df : ℕ → D false
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
  dl : (n : ℕ) (i : 𝕀) → D false [ i = 0 ↦ df n | i = 1 ↦ df n ]
  dl : (x : Fin (suc (suc zero))) (i : 𝕀) → D [ i = 0 ↦ d0 | i = 1 ↦ d0 ]
  dt : D true
  dt : D true
  f (mk _ y) = z
  f (suc a) (suc b) = f (suc (suc a)) b
  f (suc a) (suc b) = f a b
  f (suc a) (suc b) = g a b
  f (suc a) (suc b) = g a b
  f (suc a) (suc b) = plus (g a) (g a)
  f (suc a) (suc b) = plus (g a) (g b)
  f (suc a) zero = g a
  f (suc a) zero = g a
  f (suc a) zero = zero
  f (suc a) zero = zero
  f (suc a) zero = zero
  f (suc a) zero = zero
  f (suc n) = f n
  f (suc n) = f n
  f (suc n) = f n
  f (suc n) = f n
  f (suc n) = g (n , n)
  f (suc n) = g (suc zero) n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n
  f (suc n) = g n (suc zero)
  f (suc n) = g n zero
  f (suc n) = g n zero
  f (suc n) = g zero n
  f (suc n) = zero
  f (suc n) = zero
  f (suc n) m = f m n
  f (suc n) m = f n m
  f : (ℕ → ℕ) → ℕ
  f : D → N
  f : W → N
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ℕ → ℕ
  f : ℕ → ⊥ → ℕ
  f n y = elim y [ ]
  f x = x
  f y = z
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero b = zero
  f zero m = zero
  f zero m = zero
  fa : (A : Type 0) (t : ℕ) (y : MA A) → ℕ
  fa : (A : Type 0) (t : ℕ) (y : MA A) → ℕ
  fa A t (ma0 k) = plus k t
  fa A t (ma0 k) = plus k t
  fa A t (ma1 b) = fb A t b
  fa A t (ma1 b) = fb A t b
  fa A t (map k i) = plus k t
  fa A t (map k i) = plus k t
  false true : Bool
  fb : (A : Type 0) (t : ℕ) (y : MB A) → ℕ
  fb : (A : Type 0) (t : ℕ) (y : MB A) → ℕ
  fb A t (mb1 x r) = plus (fa A t x) (fb A t r)
  fb A t (mb1 x r) = plus (fa A t x) (fb A t r)
  fb A t (mbp x i) = plus (fa A t x) (fb A t mb0)
  fb A t (mbp x i) = plus (fa A t x) t
  fb A t mb0 = t
  fb A t mb0 = t
  fchain (cons n x) = suc (fnode n)
  fchain : Chain → ℕ
  fnode (leaf a) = zero
  fnode (leaf b) = zero
  fnode (leaf c) = zero
  fnode (wrap x) = fchain x
  fnode : Node → ℕ
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fs : {n : ℕ} → Fin n → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  fz : {n : ℕ} → Fin (suc n)
  g (a , b) = f a
  g (suc a) (suc b) = f a
  g (suc a) (suc b) = f a b
  g (suc a) (suc b) = f b a
  g (suc a) (suc b) = g (suc (suc a)) b
  g (suc a) (suc b) = g (suc (suc a)) b
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc a) zero = zero
  g (suc m) = f m m
  g (suc m) = f m m
  g (suc n) = f (suc (suc n))
  g (suc n) = f n
  g (suc n) = f n
  g (suc n) = f n
  g (suc n) = f n
  g (suc n) = f n
  g (suc n) = f n n
  g (suc n) = f n n
  g (suc n) = f n n
  g (suc n) = f n n
  g (suc n) = g n
  g (suc n) = g n
  g (suc n) = g n
  g (suc n) = g n
  g (suc n) = plus (f (suc n)) (g (suc (suc n)))
  g (suc n) = plus (f n) (g n)
  g : ℕ × ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g : ℕ → ℕ → ℕ
  g a (suc b) = f b
  g a (suc b) = f b
  g a zero = zero
  g a zero = zero
  g n = f n
  g x = zero
  g zero (suc b) = f b
  g zero (suc b) = f b
  g zero (suc b) = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero = zero
  g zero b = zero
  g zero b = zero
  g zero zero = zero
  g zero zero = zero
  g zero zero = zero
  ha (a0 k) = k
  ha (ap k i) = k
  ha : XA → ℕ
  hb (b0 x) = ha x
  hb (bq k i j) = k
  hb : XB → ℕ
  hc (c0 y) = hb y
  hc (cp k i) = suc k
  hc : XC → ℕ
  here : {xs : Ls} → In x (cs x xs)
  here : {xs : Ls} → In x (cs x xs)
  here : {xs : Ls} → In x (cs x xs)
  hereN : (v : ℕ) → AtN v
  ibp : (n : ℕ) (b : Bool) (i : 𝕀) → IB (suc n) [ i = 0 ↦ ibs n b | i = 1 ↦ ibs n b ]
  ibs : (n : ℕ) (b : Bool) → IB (suc n)
  ibz : IB zero
  induct : Nt → Dc
  induct : Nt → Dc
  induct : Nt → Dc
  ja jb : J
  jp : (i : 𝕀) → J [ i = 0 ↦ ja | i = 1 ↦ jb ]
  k (suc n) false = zero
  k (suc n) true = zero
  k : Bool → ℕ → ℕ
  k : ℕ → Bool → ℕ
  k : ℕ → ℕ
  k false (suc n) = zero
  k false zero = zero
  k n = n
  k true (suc n) = zero
  k true zero = zero
  k zero false = zero
  k zero true = zero
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
  lz : {G : L} (As : L) → Lift G (app As G)
  lz : {G : L} (As : L) → Lift G (app As G)
  lz : {G : L} (As : L) → Lift G (app As G)
  merid : (a : A) (i : 𝕀) → Susp A [ i = 0 ↦ north | i = 1 ↦ south ]
  mk : (D : N) → D' → W
  mk : (nay : Tw) → Tw → W
  nay yea : Tw
  neg : Exp → Exp
  nil : L
  nil : L
  nil : L
  nil : L
  nil : L
  nil : Vec zero
  nl : Ls
  nl : Ls
  nl : Ls
  north south : Susp A
  p : P two
  p0 p1 : P
  pp : (i : 𝕀) → P [ i = 0 ↦ p0 | i = 1 ↦ p0 ]
  pq : (i : 𝕀) → P [ i = 0 ↦ p0 | i = 1 ↦ p1 ]
  refl : Eq a a
  refl : Eq a a
  refl : Eq x x
  refl : Eq x x
  refl : Eq x x
  rfl : (k : ℕ) → Eq k k
  s : Nt → Nt
  s : Nt → Nt
  s : Nt → Nt
  s : Nt → Nt
  s : Nt → Nt
  s : Nt → Nt
  s : Nt → Nt
  s : Nt → Nt
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  s≤s : {m n : ℕ} → m ≤ n → suc m ≤ suc n
  tg : Tg n
  there : {y : Dc} {xs : Ls} → In x xs → In x (cs y xs)
  there : {y : Dc} {xs : Ls} → In x xs → In x (cs y xs)
  there : {y : Dc} {xs : Ls} → In x xs → In x (cs y xs)
  true false : Bool
  true false : Bool
  true false : Bool
  true false : Bool
  vcons : {n : ℕ} → A → Vec A n → Vec A (suc n)
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  vnil : Vec A zero
  vnil : Vec zero
  w : D
  where
  where
  where
  x : N → D
  y : D
  y : D
  y : D
  y : D
  y : D
  z : N
  z : N
  z : N
  z : N
  z : N
  z : Nt
  z : Nt
  z : Nt
  z : Nt
  z : Nt
  z : Nt
  z : Nt
  z : Nt
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zr : {n : Nt} (As : L) → Eq (len As) n → Lk n
  zr : {n : Nt} (As : L) → Eq (len As) n → Lk n
  z≤n : {n : ℕ} → zero ≤ n
  ◌∷◌ : A → List A → List A
  ◌∷◌ : ℕ → List → List
"#),
"#),
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#,
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
"#;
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[track_caller]
#[track_caller]
#[track_caller]
#[track_caller]
#[track_caller]
(x ∷ []) ≤? zero = x
(x) y = z
// ---------------------------------------------------------------- a variable that the match has opened is shown as the text writes it
// ---------------------------------------------------------------- every missing case, each as a whole clause
// ---------------------------------------------------------------- the text's own names
// ---------------------------------------------------------------- under a written motive a case is named with its constructor
// ---------------------------------------------------------------- what an ordinary author meets
// ---------------------------------------------------------------- what is advised can be followed
// ---------------------------------------------------------------- what is proposed can be pasted
// ---------------------------------------------------------------- whose a refusal is
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `mutual` block is its own function's. (`matches_words.rs` pins every sentence on samples built by hand; no sample shows whether the data that a real text gives is right.)
//! The words of a match's refusals OVER SMALL TEXTS: that they name what the text has, that what they propose can be pasted, that what they advise can be followed, and that a refusal in a
///
/// (In this test and the three after it the equation's other side is a call of a definition that does not unfold here (`p`, `app`, `len`, `ind`: none is an `abbrev`). Under a constructor, or
/// (The spans were taken from a build of the tree as it stood before the search was written. In the block that build filed the refusal on the block's first function.)
/// 7.2b's refusal says what antt cannot TELL, and claims nothing that is untrue of the text; and of why a part of the side may compute further it says the one reason that stands at the part's head.
/// [`DATA`], and then `function`.
/// [`told`]; `allow_holes`: as `antt check --allow-holes` checks a sketch.
/// `(r → h)` at a field that has no hypothesis to name: the field goes by the name `r` that the text gives it, and by none that antt makes up.
/// `expected` and `actual`, the latter where it is one. What of the quoted type's names the text cannot write is said after the sentence. So at each of the three places where the compiler refuses such a
/// `text` ends with the clauses of a function that lack cases. The clauses that the refusal says to write are pasted under them, behind `indent` and with `body` for a `…`, until none is missing. Each
/// `text` is refused once, where `at` begins, and the refusal holds each of `words`; each of `mended` is admitted.
/// `{-` opens a comment.
/// A `mutual` block of functions for which no recursion is found is told THE REASON THAT HOLDS, WHERE IT HOLDS, and nothing untrue is said of a call (the matches specification, 11.9.2, 3). A row:
/// A binder of what the result type computes to goes by the name that the clause gives it, as one of the signature's does.
/// A brace is kept from a `-` at the beginning of a name: `{-` would open a comment in the file of a reader who copies the sentence. On real texts, in each refusal of a constructor's implicit
/// A call leaves out the implicit argument on which the function recurses, and nothing forces it: the advice shows what to write, and with it the text is admitted.
/// A call on what a case of an `elim` binds is told to nest the pattern in the clause; the function so written is the one that was meant.
/// A call that changes a field which it leaves out is told which field to write, in terms that are well typed; and what it is told to write is admitted.
/// A case of an `elim` has no place for the implicit binders that the form opens, so what the match has split there is proposed in the case's own pattern.
/// A clause whose body is `elim b [ ]` at a type that is no data type there is refused at the `elim`; the `unfolding` line is admitted where the refusal says, in a `mutual` block too.
/// A column that the signature does not name is called as the function's other clauses call it; one that it does name, as the clauses do.
/// A constructor that a parameter of the block around the function hides stands behind its data type; a field that is called as a constructor is gets another name.
/// A constructor whose indices are no pattern is not known to be injective (7.3). What the refusal advises is admitted, of a family over such values and of an equation.
/// A constructor's pattern in one clause and a tuple pattern in another, at one place: whatever the type is, one of the two cannot match it. The refusal says that, and not only that "the others have none".
/// A face is checked above the node that matches a later argument: the refusal shows that argument as a variable, by a name that antt has made up. The clauses MATCH it, so there is no place in the text
/// A face is checked above the node that takes a later argument's tuple apart. The refusal speaks of that argument as the clause writes it, by the names of the tuple's parts, and by no name that
/// A face that is not met beneath an index equation that was solved: the variables that the solution has bound again go by the clause's names, and a name that the clause writes for a solved
/// A face's refusal of a function by clauses stands at the BODY of the clause that makes the case, where one clause does: there its variables are in scope, and a hole shows the goal. Beneath a later
/// A face's refusal stands at the FIRST clause of the path constructor's case. Where a later argument is matched beneath the cube, the clause that gives the value is another: the sentence and the advice
/// A field that is declared under an operator's name is no name for a pattern to bind beside that operator: it is proposed as a blank.
/// A function whose whole body is `elim [ … ]` has no pattern of its own: a call of itself in a case is told so, and is not told to write "the pattern's own variable", which it does. Both remedies
/// A function, a constructor and a field that are spelled like a part of the name of an operator in scope.
/// A match that waits for what nothing decides says what of the TEXT it has to look into, names what is open, says whose it is, and names the edit. The
/// A motive that leaves out the indices of the scrutinee's type is told what a motive binds, and the remedy is admitted.
/// A path constructor's case that is matched at a fixed index carries the proofs of its index equations, and what is compared at its faces is printed as that machinery. The refusal also says what the two are
/// A pattern `{x = p}` for which the signature has no implicit of that name is told which it has there: in clauses that match, where the compiler of matches finds it, and in a clause of names alone, where the
/// A pattern at a type that is only SEALED: definitions are abstract by default, so an author meets this often. The refusal names the definition that the type is stuck on and says to unfold it, and
/// A pattern on a field that the index equations make one with an earlier argument is a match on that argument. The call's text does descend there, and the refusal does not deny it; what it advises is
/// A pattern that does not fit the type of its argument is refused in a `mutual` block as in a function on its own: under the same code, at the pattern, in its function. The block may go by
/// A pattern's constructor that is none of the type's is told with BOTH types: the one that is matched on, as the text has it, and the one to which the constructor does belong; they are the report's
/// A quoted type names a variable of the ENCLOSING clause, which the helper's own binder of that spelling hides. No pattern passes it over, so nobody is told to "name it there first": the refusal says which
/// a record's pattern, and no tuple pattern. (At a `×` type it names that: `the_record_rules_refusals_advise_what_can_be_followed`.) What is advised is taken, and admitted; what is not advised is taken too, and refused.
/// A recursive call whose earlier argument makes a `×` type shorter than the clause's tuple pattern is refused, and is no internal error.
/// A refusal counts the clauses of the function that it names, and not those of the whole block.
/// A refusal that lies in one member's clause is that member's, also where it is made after every body is read; and the clause's names are in scope there.
/// A refusal: the declaration that bears it, its code, what was found, and what to write.
/// A tuple pattern matches a `×` type alone: at a DECLARED record it is refused. So where an earlier equation has solved a variable at a declared record whole, the advice names its parts as arguments and
/// admitted.
/// All of one message goes by one naming: the face, the case and the values call the dimension as the author does, also where the cube has been bound again since the label was made.
/// all of them or none, is admitted both ways.
/// An `elim n [ … ]` with no motive leaves the type that is expected as it is in every case (12.3). Where that type names `n`, a mismatch in a case's body is told with an aside that says so and what to write;
/// An `elim` in a case's body is a match of its own: a case that it lacks goes by ITS constructor, with a motive and with none; and one in a clause's body lends the function nothing.
/// An `elim` that each copy of a catch-all holds is no nest: the check of the clauses passes nothing over, so one more constructor never costs fewer steps.
/// An `elim` with no case, and a clause whose body is one, claim that no constructor fits: EACH that does is told, to be written out.
/// An `unfold … in` around a recursive call: the refusal names the call's result among what it speaks of, and what it advises is admitted.
/// An argument at a pretype cannot be declared before what its type names. What it names can be moved, if that is not what the equation solves; else a helper serves.
/// An equation that meets a path constructor's dimension does not advise to declare an argument before a field of that argument's own pattern. What it advises is admitted.
/// An implicit argument that a clause names twice, and one that the signature has not, are told as they are of a clause whose patterns are all names.
/// An index equation at a record type can open a variable that the text writes whole (matches §8.2). A refusal shows a component as `a.left`, and the record of them all as `a`: each side, pasted into a
/// An index equation that cannot be solved is told at the pattern of the constructor in whose case it arose, and not at the first clause's pattern, in a clause with which nothing is wrong. (The
/// An index equation that is stuck on a definition which does not unfold: the advice begins with the `unfolding` line.
/// An index of the recursion's type that is a variable at a cubical subtype is told as that, and both ways that are advised are admitted: where the subtype's dimension is a
/// An opened variable can be an implicit argument that no clause binds. A refusal then shows its component under the signature's name, says so, and advises to bind it. It does not where
/// An operator with a fixity in scope is proposed in operator form, and so are its patterns' constructors.
/// An unwritten argument that an index equation has solved, and that is not read (11.2a): what is to be written names a constructor's implicit field, which the advice binds.
/// antt makes up; so nothing that it shows is out of scope where it stands, at the clause's body.
/// are admitted.
/// argument that it solved), so that is not advised; the helper is admitted.
/// At a fixed index an end point that is an `fcoe` is not met by clauses: the refusal advises a variable index, which is admitted. Under a written motive it advises no motive.
/// At a fixed index the equations bind a recursive field and its hypothesis again; a face's refusal still shows the call, and in an `elim` the field by its name.
/// before the last bracket, each is admitted.
/// Beneath a path constructor's split the calls are read against deep patterns. Under an overloaded name that does not double with each level: no step limit would end it.
/// both remedies are admitted. The refusal itself is as it was; and where the type does not name `n`, nothing is added.
/// Cases that overlap under a written motive are told what they all match, with its constructor, and by the names that the last of them writes.
/// compiler before this one stood at that constructor's clause, whole, and in an `elim` at its case.)
/// does not advise another order of the matches; with the line written the text is admitted (`tests::unfolding_help` holds the line that antt tries).
/// EACH WAY THAT IS ADVISED IS TAKEN HERE, AND ADMITTED.
/// EARLIER argument's match that is the clause of the case in the sentence, and not the first clause of the path constructor's. Where several clauses make the case, the refusal stands where the compiler
/// elaborator does. What is advised is taken, and admitted. One that an earlier pattern of the clause has named is not listed again.
/// Every missing case is told at once, so that an author pastes once: also beneath a recursion, and where some of the cases have an argument of an empty type.
/// Every refusal of `text`, in the text's order.
/// field that writes one in braces.
/// form's own function type, which nobody wrote, is not shown.
/// gives them.
/// In a block of functions an argument at a pretype that the functions do not take alike is refused: the remedy is a module's parameter.
/// in a call that is stuck on a variable of the match, the later variable would be left alone where it stands, and the text admitted: matches §6.3, the third left-out.)
/// In an `elim` expression, as in clauses: a face's refusal stands at the body of the one case that gives the value, and speaks of the case's fields and dimensions by the names that the case
/// index is given to no other variable. What the text cannot name where the refusal stands is said.
/// is written out is what the term waits for, the term itself being written already.
/// made for the words ended as `DependsOnUnadmitted`, so that its words were not taken.)
/// module's parameter, where it is the function's own argument, and beneath a constructor. Where a call changes the variable, the second way is the one.
/// names. And a dimension that a case writes as `_` is told of as in clauses: where the text binds it.
/// next refusal says so, of both calls, and the other way is admitted.
/// Of nested `elim`s that the check of the clauses reads, those beyond the innermost eight are passed over, and a note at the outermost of each nest says so.
/// Of several calls the one that gets smaller nowhere is named, in whichever clause it stands.
/// Of very many long cases that are missing the first are listed, and the refusal says that there are more.
/// one are gone through with no body read. (While they were read, this text was told one clause alone, `g a _ = …`: a body that names what is not admitted is noted by `Elab::rests_on`, and the run that was
/// One of a square's two dimensions on the left: an extension type's elements bind all their dimensions at once. The refusal says so, under the code that the elaborator has for that fact; what it advises,
/// One of the two ways that are advised where a call gets smaller only at an argument on which its callee does not match can lead on: here the callee's own call then pulls the other way. The
/// Only a value whose every form is known to print as it is written is said in plain terms without a remark: of any other the sentence says that the notation is antt's.
/// or put it on an `unfolding` line. From another module, which may not unfold it: mark it `abbrev`, if it is the author's to change; of an `unfolding` line nothing is said, since one there is refused.
/// pasted clause must be read as a case that was missing: any other refusal fails the test. It gives back what was pasted, round by round.
/// pattern: at a split, in an `elim` with its motive, and at an argument whose value an equation has decided.
/// put it.
/// say which by its left-hand side.
/// signature over the same names, is read.
/// text that follows it, which is admitted.
/// that a text is known to draw. A row: the code; a text that draws it; what its advice must say; the ways, each with what it is.
/// that name means something else in the clause, which the advice would hide.
/// The cases of an `elim` expression, as they are written between its brackets.
/// The clauses that a missing case's refusal says to write, each as it is to be pasted, with `body` for a `…`.
/// The components of a tuple pattern, by the names that the clause in hand gives them; and no advice to "declare" what is declared nowhere.
/// the dimension named nothing of the kind is said.
/// The earlier of the two is a field of an earlier pattern. To declare the later argument before the argument whose pattern binds the field does NOT help (the field took the place of an implicit
/// the eliminators or by a memo, on one type or on two, and the slip may stand beside all the cases or in place of one.
/// The later of the two is a field of a pattern: no order of the arguments puts it first. The helper is admitted.
/// The list does not hang on the bodies of the function's other clauses: one of them names a definition that is not admitted, in a case that stands after the first missing one. The cases after a missing
/// The one refusal of `text`.
/// The order in which a record's pattern writes its labels decides nothing, also where the clauses stand at two record types.
/// The search for that call does not double with each level of a pattern whose constructor's name is overloaded: no step limit would end it.
/// The type against which a tuple pattern is held is the report's `expected`.
/// The type that an `elim` expression's refusal quotes is data too: what the context supplies is the report's `expected`, what the written text has is its `actual`.
/// to name it: it is told as what it is, and nobody is advised to name it on the left.
/// Two advices of the record rule's refusals, which named what nobody wrote or what nobody can do. EACH WAY THAT IS ADVISED IS TAKEN HERE, AND ADMITTED.
/// Two declared arguments, in the text's order: their order in the signature is the first remedy, and a helper that keeps the signature the second. Both are admitted.
/// Under a record's pattern a missing case is proposed as one, in the order of the type's fields, and refusals name the place by its label.
/// Under a written motive a case's label holds the constructor's fields and not the constructor: the case is said as the text writes it.
/// Under a written motive each case is a match of its own, whose columns are the constructor's fields and dimensions. There too a face's refusal stands at the case's body and goes by the case's
/// Under a written motive each constructor's cases are a match of their own, over its fields (matches §12.1). A case that is missing among them is told with its constructor, as the case to paste; pasted
/// Under a written motive no case is ruled out, so each constructor with no case is told: as the case to paste. A field goes by its declared name only if a pattern binds that name, and once; a field
/// variable it is and what hides it. What it advises is taken: with the nearer one renamed, the outer one is in scope, and the type is quoted by its own name.
/// What is sought for those words is sought in a second run of the refused declaration, and reaches no verdict: kind, code and span are what a build WITHOUT the search tells of the same texts.
/// what it shows; the block; the function that bears the refusal, its code, and the text at which it begins; what was found, whole; what to write, whole; and EACH WAY THAT IS ADVISED, TAKEN AS AN AUTHOR
/// What stands in a case of an `elim` is no argument of a function: it is not called "argument 2".
/// Where a face shows a dimension that the clause writes as `_`, the refusal says where the text binds it, and to write a name there. A dimension is never implicit: `{name = …}` is not advised. With
/// Where a match is "not supported yet", the refusal says what to write instead. EACH WAY THAT IS ADVISED IS TAKEN HERE, AS AN AUTHOR WOULD TAKE IT, AND ADMITTED: 10 ways, of the 7 such codes
/// Where a match waits for something that is left open, the advice is the edit that decides THAT: a hole is filled, an implicit argument given by its name, and of a term that waits for its type what
/// Where a side of the equation is stuck on a SEALED definition, what opens the definition is advised first; and only what can be done where the text stands. In the definition's own module: mark it `abbrev`,
/// Where a value holds a hypothesis of the recursion, the refusal shows the recursive call on the field. Nobody is told to name it.
/// Where an argument of the missing case has a type that no constructor fits, the clause to write is whole; pasted, it is admitted.
/// Where an index is a field of an argument that the text writes whole, a declared record stays whole in the clause to write, and a tuple has blanks.
/// Where every call gets smaller somewhere, the refusal says so, and names the call that stands in the way.
/// Where not all are told at once, each round's clauses are still read: in a block of functions the first alone is told; at a type with a path constructor, those of one of its cases.
/// Where the clause writes `_` for the variable that is opened, the advice names no component: it says to name it first.
/// Where the functions of a refused `mutual` block do not all call each other, the refusal says which to declare outside it. A row: the functions' texts; the code; how the advice begins; and the
/// Where the later argument's type names the earlier one, the two cannot change places as they are declared: the refusal says so, and the advice begins with the type. Here the type only spells `y`; stated
/// Where the place at which no exact split is lies within an argument's pattern, it is said so: the function has one argument, and no "argument 2".
/// With a motive for each type of a `mutual` block, a constructor that is left out may be another type's than the scrutinee's: then the block is spoken of.
/// with no name and a dimension are blanks.
/// with those proofs put to `refl`, in the clause's own variables.
/// without it, and the two exchanged, the text is admitted.
/// WOULD TAKE IT, AND ADMITTED.
[] ≤? n = n
a x b = a
a x b = a
a x b = a
abbrev D' : Type 0
abbrev f : (n : ℕ) → (i : Fin n) → ℕ → ℕ
abbrev f : (n : ℕ) → (u : ℕ × ℕ) → Eq (p u.0) n → ℕ → ℕ
abbrev f : {G : L} → (As : L) → {G' : L} → (x : Eq G' (app As G)) → Lift G G'
abbrev f : {G : L} → {G' : L} → (As : L) → (x : Eq G' (app As G)) → Lift G G'
abbrev f : {G : L} → {G' : L} → (As : L) → (x : Eq G' (app As G)) → Lift G G'
abbrev f : {n : Nt} → Lk n → Nt
abbrev f : {n : Nt} → Lk n → Nt
abbrev g : {l : Ls} → (D : Nt) → Env l → In (ind D) l → Nt
abbrev g : {l : Ls} → Env l → (D : Nt) → In (ind D) l → Nt
abbrev g : {l : Ls} → Env l → (D : Nt) → In (ind D) l → Nt
abbrev g2 : D → P
abbrev h5 : (m : ℕ) → Vec ℕ ? → ℕ
abbrev k : S¹ → Three → ℕ
abbrev k : ℕ
abbrev look : (n : ℕ) → Vec n → Fin n → Three → ℕ
abbrev mkN : {v : ℕ} → AtN v
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev p : D false → ℕ
abbrev p : D false → ℕ
abbrev pW : D false → ℕ
abbrev pW : D false → ℕ
abbrev w : ℕ → S¹ → ℕ
abbrev w : ℕ → S¹ → ℕ
abbrev w4 : (n : ℕ) → IB n → J
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≤?◌ : List → ℕ → ℕ
app (cons a l) m = cons a (app l m)
app (cons a l) m = cons a (app l m)
app (cons a l) m = cons a (app l m)
app : L → L → L
app : L → L → L
app : L → L → L
app nil m = m
app nil m = m
app nil m = m
const AT_A_PATH_CONSTRUCTOR: &str = r#"data S¹ : Type 0 where
const BENEATH_A_RECURSION: &str = r#"abbrev h : ℕ → Three → ℕ
const DATA: &str = r#"data ℕ : Type 0 where
const IN_A_BLOCK: &str = r#"mutual
const IN_AN_ELIM: &str = r#"abbrev p : Three → ℕ
const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const ONE: &str = r#"abbrev f : (n : ℕ) → Fin n → ℕ
const ORDINARY: &str = r#"data ℕ : Type 0 where
const SEVERAL: &str = r#"abbrev g : Three → Three → ℕ
const SOME_EMPTY: &str = r#"data Vec : ℕ → Type 0 where
D' = D
data AtN : ℕ → Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data Bool : Type 0 where
data D : Bool → Type 0 where
data D : Bool → Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data D : Type 0 where
data Dc : Type 0 where
data Dc : Type 0 where
data Dc : Type 0 where
data Env : Ls → Type 0 where
data Env : Ls → Type 0 where
data Env : Ls → Type 0 where
data Eq (a : Nt) : Nt → Type 0 where
data Eq (a : Nt) : Nt → Type 0 where
data Eq : ℕ → ℕ → Type 0 where
data Eq {A : Type 0} (x : A) : A → Type 0 where
data Eq {A : Type 0} (x : A) : A → Type 0 where
data Eq {A : Type 0} (x : A) : A → Type 0 where
data Exp : Type 0 where
data Fin : ℕ → Type 0 where
data Fin : ℕ → Type 0 where
data Fin : ℕ → Type 0 where
data Fin : ℕ → Type 0 where
data IB : ℕ → Type 0 where
data In (x : Dc) : Ls → Type 0 where
data In (x : Dc) : Ls → Type 0 where
data In (x : Dc) : Ls → Type 0 where
data J : Type 0 where
data L : Type 0 where
data L : Type 0 where
data L : Type 0 where
data L : Type 0 where
data L : Type 0 where
data Lift : L → L → Type 0 where
data Lift : L → L → Type 0 where
data Lift : L → L → Type 0 where
data List (A : Type 0) : Type 0 where
data List : Type 0 where
data Lk : Nt → Type 0 where
data Lk : Nt → Type 0 where
data Ls : Type 0 where
data Ls : Type 0 where
data Ls : Type 0 where
data P : Type 0 where
data P : ℕ → Type 0 where
data Susp (A : Type 0) : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data S¹ : Type 0 where
data Tg (n : ℕ) : Type 0 where
data Three : Type 0 where
data Vec (A : Type 0) : ℕ → Type 0 where
data Vec : ℕ → Type 0 where
data W : Type 0 where
data W : Type 0 where
data ⊥ : Type 0 where
data ◌≤◌ : ℕ → ℕ → Type 0 where
f (mk _ yea) = yea
f (suc m) j zero = m
f (suc n) i = n
f (zr As refl) = z
f : D → N
f : D → N
f : W → Tw
f : ℕ → ⊥ → ℕ
f h = zero
f n (y , z) (rfl _) (suc m) = f n (p y , z) (rfl _) m
f n (y , z) (rfl _) zero = y
f n y = elim y [ ]
f x = x
f y = z
f y = z
f {G = G} As refl = lz {G = G} As
f {G = G} As refl = lz {G = G} As
f {G = G} {G' = G'} As x = go G As G' x
f {n = n} (zr As e) = go As n e
fn a_binder_past_the_signature_has_the_clauses_name() {
fn a_block_that_no_recursion_serves_is_told_the_reason_that_holds_where_it_holds() {
fn a_call_at_a_shorter_tuple_type_is_refused() {
fn a_call_at_which_only_a_size_gets_smaller_is_told_to_match_on_the_size() {
fn a_call_on_what_a_case_of_an_elim_binds_is_told_to_write_clauses() {
fn a_call_that_changes_a_field_which_it_leaves_out_is_told_to_write_it() {
fn a_call_that_descends_where_the_equations_have_decided_is_told_where_to_write_the_pattern() {
fn a_call_that_gets_smaller_is_told_which_call_bars_the_place() {
fn a_call_that_leaves_out_the_implicit_argument_that_gets_smaller_is_told_what_to_write() {
fn a_call_two_deep_into_a_mutual_type_is_told_that_the_helper_is_mutual() {
fn a_case_is_proposed_without_the_implicit_binders_that_its_elim_opens() {
fn a_case_missing_in_an_inner_elim_goes_by_its_own_constructor() {
fn a_case_missing_under_a_written_motive_is_told_with_its_constructor() {
fn a_case_under_a_written_motive_is_said_under_its_constructor() {
fn a_constructor_and_a_tuple_pattern_at_one_place_are_told_as_that() {
fn a_constructor_of_another_type_of_the_block_is_not_called_the_scrutinees() {
fn a_constructor_that_is_not_invertible_is_told_a_way_that_is_admitted() {
fn a_crossing_at_a_component_of_a_tuple_pattern_names_what_the_clause_names() {
fn a_crossing_at_a_field_of_a_pattern_is_mended_by_a_helper() {
fn a_crossing_at_a_field_of_an_earlier_pattern_is_mended_by_a_helper_and_not_by_the_order() {
fn a_crossing_of_two_declared_arguments_is_mended_by_their_order_or_by_a_helper() {
fn a_crossing_whose_later_argument_is_typed_over_the_earlier_says_so() {
fn a_face_that_is_not_met_is_told_of_the_case_that_gives_the_value() {
fn a_face_that_shows_a_dimension_which_the_clause_writes_as_a_blank_says_where() {
fn a_faces_refusal_at_a_fixed_index_shows_the_recursive_call() {
fn a_faces_refusal_calls_the_dimension_as_the_author_does() {
fn a_faces_refusal_shows_a_tuple_pattern_by_its_names() {
fn a_faces_refusal_stands_at_the_body_of_the_clause_that_makes_the_case() {
fn a_faces_refusal_under_index_equations_says_the_two_in_plain_terms() {
fn a_field_of_a_case_is_not_called_an_argument() {
fn a_field_whose_hypothesis_cannot_be_named_goes_by_the_texts_name() {
fn a_function_that_need_not_be_in_the_block_is_told_to_leave_it() {
fn a_function_whose_body_is_an_elim_calls_itself_through_a_named_hypothesis() {
fn a_hypothesis_in_a_faces_refusal_is_shown_as_the_recursive_call() {
fn a_match_that_waits_says_what_decides_what_it_waits_for() {
fn a_mismatch_in_a_case_whose_goal_names_what_is_matched_on_says_so() {
fn a_missing_case_is_told_by_the_names_of_the_other_clauses() {
fn a_missing_case_with_an_argument_of_an_empty_type_is_told_as_a_whole_clause() {
fn a_motive_that_is_short_of_an_index_is_told_what_a_motive_binds() {
fn a_name_in_braces_is_kept_from_a_dash() {
fn a_nest_that_the_check_passes_over_is_told() {
fn a_pattern_at_a_type_that_is_only_sealed_is_told_what_to_unfold() {
fn a_pattern_that_names_no_implicit_is_told_which_the_signature_has() {
fn a_place_within_a_pattern_is_not_called_an_argument() {
fn a_proposed_clause_is_in_operator_form_where_that_is_read() {
fn a_proposed_clause_keeps_a_brace_off_a_dash() {
fn a_proposed_clause_writes_a_constructor_as_a_pattern_there_can() {
fn a_proposed_clause_writes_no_name_that_a_pattern_would_not_bind() {
fn a_proposed_clause_writes_what_is_spelled_like_a_part_of_an_operator_so_that_it_is_read() {
fn a_record_that_an_equation_opened_is_proposed_so_that_it_pastes() {
fn a_records_pattern_is_proposed_and_named_by_its_labels() {
fn a_recursive_call_without_its_parentheses_is_told_so() {
fn a_refusal_in_a_mutual_block_is_filed_on_the_function_in_whose_clause_it_lies() {
fn a_side_that_may_become_a_variable_is_told_as_what_antt_cannot_tell() {
fn a_slip_in_a_pattern_is_told_in_a_mutual_block_as_in_a_lone_function() {
fn a_tuple_as_a_case_and_an_absurd_pattern_are_told_what_to_write() {
fn a_tuple_pattern_is_advised_at_a_product_alone() {
fn a_tuple_patterns_refusal_has_the_type_as_data() {
fn a_variable_at_a_pretype_in_an_index_is_told_as_that() {
fn a_variable_that_a_nearer_binder_hides_is_told_as_that() {
fn a_wrong_constructor_is_told_with_both_types() {
fn admitted(text: &str) {
fn all_the_missing_cases_are_told_at_once_and_pasted_once() {
fn an_argument_of_a_block_that_cannot_be_bound_again_becomes_a_modules_parameter() {
fn an_argument_that_the_clauses_match_is_not_advised_to_be_named() {
fn an_elim_of_no_case_at_no_data_type_is_refused_at_the_elim() {
fn an_elim_that_waits_says_what_of_the_text_it_looks_into() {
fn an_elims_refusal_has_the_type_that_it_quotes_as_data() {
fn an_end_point_that_is_a_coercion_advises_a_variable_index() {
fn an_equation_that_is_stuck_on_an_abstract_definition_is_told_the_unfolding_line() {
fn an_equation_under_an_argument_at_a_pretype_is_mended_by_the_order_or_by_a_helper() {
fn an_equations_refusal_stands_at_the_pattern_of_its_own_case() {
fn an_implicit_that_a_clause_names_twice_is_told_so() {
fn an_opened_implicit_argument_that_no_clause_binds_goes_by_the_signatures_name() {
fn an_opened_variable_is_shown_as_the_text_writes_it() {
fn an_unfold_in_around_a_recursive_call_is_told_to_hand_the_result_in() {
fn an_unwritten_argument_that_an_equation_solved_is_told_where_to_bind_its_variable() {
fn beneath_a_solved_index_a_refusal_goes_by_the_clauses_names() {
fn cases_that_overlap_under_a_written_motive_are_told_the_constructor() {
fn clauses_to_write(advice: &str, body: &str) -> Vec<String> {
fn deep_patterns_under_an_overloaded_name_are_read_once_beneath_a_path_constructor() {
fn every_constructor_that_fits_is_told_at_an_elim_with_no_case() {
fn holds(whole: &str, part: &str) {
fn in_a_block_and_at_a_path_constructor_the_rounds_end() {
fn in_an_elim_a_faces_refusal_stands_at_the_cases_body_and_goes_by_its_names() {
fn no_argument_is_to_be_declared_before_a_field_of_its_own_pattern() {
fn of_many_long_cases_the_first_are_listed_and_the_rest_counted() {
fn pasted_until_whole(text: &str, indent: &str, body: &str) -> Vec<Vec<String>> {
fn refused_and_mended(text: &str, at: &str, words: &[&str], mended: &[&str]) -> Told {
fn said(all: &[Told]) -> String {
fn so_under_a_written_motive_and_of_a_dimension_that_a_case_writes_as_a_blank() {
fn some_of_a_squares_dimensions_on_the_left_are_told_all_or_none() {
fn the_advice_names_no_component_of_an_opened_blank() {
fn the_call_is_sought_once_under_an_overloaded_name() {
fn the_call_that_gets_smaller_nowhere_is_named() {
fn the_cases_left_out_under_a_written_motive_are_told_as_cases() {
fn the_clauses_of_a_function_in_a_mutual_block_are_counted_from_its_first() {
fn the_copies_of_a_case_do_not_nest() {
fn the_missing_cases_are_listed_whatever_the_other_clauses_bodies_name() {
fn the_missing_cases_of_an_elim_are_told_as_cases() {
fn the_order_of_a_patterns_labels_moves_no_verdict() {
fn the_plain_sentence_remarks_on_a_value_that_is_not_vouched_for_as_source() {
fn the_record_rules_refusals_advise_what_can_be_followed() {
fn the_refusal(text: &str) -> Told {
fn to_match_where_a_call_gets_smaller_can_set_it_against_another_call() {
fn told(text: &str) -> Vec<Told> {
fn told_with(text: &str, allow_holes: bool) -> Vec<Told> {
fn what_is_advised_where_a_match_is_not_supported_yet_is_admitted() {
fn what_is_sought_for_a_missing_cases_words_moves_no_kind_code_or_span() {
fn what_opens_a_sealed_definition_is_advised_where_it_can_be_done() {
fn with_the_data(function: &str) -> String {
g (a , b) = f a
g (decl w) D (there i) = w
g (decl {d = d} {ds = ds} w) D here = w
g (decl {d = d} {ds = ds} w) D i = go D d ds i w
g : ℕ × ℕ → ℕ
g : ℕ → ℕ
g : ℕ → ℕ
g a a = zero
g D (decl w) (there i) = w
g D (decl {d = d} {ds = ds} w) here = w
g n = f n
g x = zero
g2 (dl (fs fz) i) = pq i
g2 (dl fz i) = pp i
g2 d0 = p0
g2 d1 = p1
h (suc n) a = h n a
h zero a = zero
h5 m (vcons y ys) = y
h5 m vnil = zero
ind : Nt → Dc
ind : Nt → Dc
ind : Nt → Dc
ind n = induct n
ind n = induct n
ind n = induct n
infix 4 ◌≤?◌
infix 40 ◌≤◌
infixl 6 ◌x◌
infixl 6 ◌x◌
infixl 6 ◌x◌
infixl 60 ◌+◌
infixl 60 ◌⊕◌
infixr 5 ◌∷◌
infixr 50 ◌∷◌
k (loop i) a = zero
k : { -n : ℕ } → Tg -n → ℕ
k : ℕ → ℕ
k = let a = mkN in elim a [ hereN v ↦ zero ]
k base a = zero
k n = n
k { -n = zero } t = zero
len (cons _ l) = s (len l)
len (cons _ l) = s (len l)
len : L → Nt
len : L → Nt
len nil = z
len nil = z
look (suc n) (vcons x v) (fs i) a = look n v i a
look (suc n) (vcons x v) fz a = x
mkN {v} = hereN v
mod _ (c : N) where
mod _ (c : N) where
mutual
mutual
mutual
mutual
mutual
p (df n) = suc n
p (df n) = suc n
p (dl n i) = n
p (dl n i) = n
p : ℕ → ℕ
p n = n
p x = elim x [ a ↦ zero ]
plus (suc m) n = suc (plus m n)
plus : ℕ → ℕ → ℕ
plus zero n = n
pW (df n) = suc n
pW (df n) = suc n
pW (dl n i) = suc n
pW (dl n i) = suc n
struct Told {
suc n + m = suc (n + m)
suc n ⊕ m = suc (n ⊕ m)
three : ℕ
three = 3
two : ℕ
two = 2
use crate::session::{CheckOptions, check_file_with};
w (suc (suc n)) (loop i) = w n (loop i)
w (suc (suc n)) (loop i) = w n (loop i)
w (suc x) base = zero
w (suc x) base = zero
w (suc zero) (loop i) = zero
w (suc zero) (loop i) = zero
w zero s = zero
w zero s = zero
w4 n x = elim x as (λ _ _. J) [ ibz ↦ ja | ibs m b ↦ ja | ibp m true i ↦ jp i | ibp m false i ↦ ja ]
x : D → N
zero + m = m
zero ⊕ m = m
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
◌x◌ : N → N → N
◌x◌ : N → N → N
◌x◌ : N → N → N
◌⊕◌ : ℕ → ℕ → ℕ
