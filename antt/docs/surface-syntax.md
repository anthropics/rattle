# AnTT surface syntax

*AnTT's elaborator (`elaborator/s1-pipeline.md` names its crates) reads this language and lowers it to the kernel's core. §1 is a page of examples; §2 has the rules that need words; §3 has what is deliberately absent, and eight settled questions. "elaborator §4.13" means `elaborator/s4-…`, and "matches §11.3" means `elaborator/matches/s11.md`. Names follow one convention (types UpperCamelCase, constructors and all else snake case).*

**The design** is roughly a minimal Agda with some rough edges sanded off. A match needs no auxiliary definition, since `elim` is an expression, and there is no `with`. Keywords have no ASCII alternatives. Σ-types are flat, n-ary and anonymous, with components `.0`, `.1`, `.2`. Declared records are nominal; a record type with no name is structural (§2.2). `data` is recursive and `record` is not. Separators are OCaml's: an optional leading `|`, an optional trailing `;` (§2.1). Cases are written `pattern ↦ body`, so that `→` inside a pattern means only "names its induction hypothesis" (`suc (n → ih)`, redtt's form).

## 1. The examples

Assumed from a small library, all definable in this surface (§1.6 defines the path ones): `ap`, `sym`, `◌∙◌`, `refl`, `data ◌⊎◌` with `inl`/`inr`, and `+_assoc` proved like `+_comm`; `IsSet` and `data ⊥` are the prelude's (`elaborator/s1-pipeline.md` §1.4).

### 1.1 Natural numbers — clauses, `elim`, a match on an intermediate value, a mutual pair

```
data ℕ : Type 0 where
  zero : ℕ
  suc  : ℕ → ℕ

infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ                    -- no mark, so abstract (§2.1):  zero + n  is stuck everywhere but in the body of a
zero  + n = n                      --   declaration that has  unfolding ◌+◌  under its signature, and under  unfold ◌+◌ in
suc m + n = suc (m + n)            -- clauses are sugar for elim (§2.3); the call  m + n  is m's hypothesis at n

pred : ℕ → ℕ
pred = elim [ zero ↦ zero | suc n ↦ n ]                    -- elim as a λ: checked against (x : ℕ) → ℕ

+_idr : (m : ℕ) → m + zero ≡ m                             -- the statement is read with nothing unfolded,
unfolding ◌+◌                                              --   the body with ◌+◌ unfolded: the first goal is  zero ≡ zero
+_idr = elim [ zero ↦ refl | suc (m → h) ↦ ap suc h ]      -- (m → h) names the induction hypothesis h

+-suc : (m n : ℕ) → m + suc n ≡ suc (m + n)
unfolding ◌+◌
+-suc = elim [ zero ↦ λ n. refl | suc (m → h) ↦ λ n. ap suc (h n) ]

+_comm : (m n : ℕ) → m + n ≡ n + m
unfolding ◌+◌
+_comm m n = elim m as (λ x. x + n ≡ n + x)   -- elim on a scrutinee. The motive is written: with none the goal is taken
  [ zero        ↦ sym (+_idr n)     --   as it stands and does not follow m.  goal here: n ≡ n + zero
  | suc (k → h) ↦ ap suc h ∙ sym (+-suc n k) ]   -- h : k + n ≡ n + k;  goal: suc (k + n) ≡ n + suc k

data Bool : Type 0 where
  true false : Bool

infix 5 ◌≤?◌
◌≤?◌ : ℕ → ℕ → Bool
zero  ≤? n     = true
suc m ≤? zero  = false
suc m ≤? suc n = m ≤? n            -- split on the first argument, then (under suc) on the second

decide_≤ : (m n : ℕ) → (m ≤? n ≡ true) ⊎ (m ≤? n ≡ false)
decide_≤ m n = elim (m ≤? n) as (λ b. (b ≡ true) ⊎ (b ≡ false))   -- the no-with showcase: Agda needs  with m ≤? n  or the
  [ true ↦ inl refl                --   inspect idiom here. The motive is written because the scrutinee is no variable:
  | false ↦ inr refl ]             --   without  as  the goal is left as it is (§2.3, rule 2). Nothing is unfolded.

mutual                             -- one block = one kernel signature with two sorts, one eliminator family
  data Even : ℕ → Type 0 where
    ezero : Even zero
    esuc  : {n : ℕ} → Odd n → Even (suc n)
  data Odd : ℕ → Type 0 where
    osuc  : {n : ℕ} → Even n → Odd (suc n)

mutual
  depth_e : {n : ℕ} → Even n → ℕ
  depth_e ezero    = zero
  depth_e (esuc o) = suc (depth_o o) -- a sibling call on a recursive field is that field's hypothesis
  depth_o : {n : ℕ} → Odd n → ℕ
  depth_o (osuc e) = suc (depth_e e)
```
`+_comm` compiles to `λ m n. elim_ℕ (λ x. x + n ≡ n + x) (sym (+_idr n)) (λ k h. ap suc h ∙ sym (+-suc n k)) m`, which `antt print` shows as core text; the kernel is asked that both clauses of `◌+◌` hold by `refl`.

### 1.2 Lists

```
infixr 5 ◌∷◌ ◌++◌
data List {ℓ} (A : Type ℓ) : Type ℓ where       -- {ℓ}: level parameters, right after the name (§2.2)
  []  : List A
  ◌∷◌ : A → List A → List A

map {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs    -- f sits left of the split position: a fixed parameter of the motive

◌++◌ {ℓ} : {A : Type ℓ} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map-++ {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) (xs ys : List A)
       → map f (xs ++ ys) ≡ map f xs ++ map f ys
unfolding map ◌++◌                             -- one line for all that the body computes with, under the whole signature
map-++ f = elim
  [ []           ↦ λ ys. refl                  -- both sides compute to  map f ys
  | x ∷ (xs → h) ↦ λ ys. ap (f x ∷◌) (h ys) ]  -- h : (ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys

length {ℓ} : {A : Type ℓ} → List A → ℕ
length = elim [ [] ↦ zero | _ ∷ (_ → n) ↦ suc n ]          -- a hypothesis for an unnamed field
```

### 1.3 Vectors — the motive rule doing an auxiliary definition's work

```
data Vec {ℓ} (A : Type ℓ) : ℕ → Type ℓ where     -- left of the colon: parameters; right: indices
  []  : Vec A zero
  ◌∷◌ : {n : ℕ} → A → Vec A n → Vec A (suc n)    -- a constructor implicit: a real field, determined by the target

vhead {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
vhead (x ∷ xs) = x                 -- each split states an equation for the index, here with  suc n :
                                   --   the [] case would need zero = suc n and is impossible (omitted);
                                   --   the ∷ case solves the field's index as n.  antt print  shows the equation (§2.3, Q4)
vtail {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → Vec A n
vtail (x ∷ xs) = xs

infixr 5 ◌++ᵥ◌
◌++ᵥ◌ {ℓ} : {A : Type ℓ} {m n : ℕ} → Vec A m → Vec A n → Vec A (m + n)
unfolding ◌+◌                       -- the signature only mentions ◌+◌; the clauses' goals compute with it
[]       ++ᵥ ys = ys                -- the index m IS a variable: its index equation solves it,
(x ∷ xs) ++ᵥ ys = x ∷ (xs ++ᵥ ys)   --   as zero and as suc of the field's index; the [] case's goal is
                                   --   Vec A (zero + n), i.e. Vec A n by computation — nothing to transport by hand.
                                   --   (A SIGNATURE that has to compute with ◌+◌ is refused while ◌+◌ is abstract, except under  unfold ◌+◌ in …:
                                   --   in  vhead ((x ∷ xs) ++ᵥ ys) ≡ x  the index  suc m + n  has to be a suc. A library
                                   --   that states such things writes  abbrev ◌+◌ : … , and no line then names ◌+◌.)

vfilter_len {ℓ} : {A : Type ℓ} {n : ℕ} (p : A → Bool) (xs : Vec A n) → (k : ℕ) × Vec A k
vfilter_len {A = A} p v = elim v as (λ _ _. (k : ℕ) × Vec A k)   -- the motive is written: n, the index, is a variable in
  [ []           ↦ (zero , [])                                  --   scope, which a local elim does not solve
  | x ∷ (xs → r) ↦ elim (p x)      -- match on p x mid-definition; the goal does not mention it, so the
      [ true  ↦ (suc r.0 , x ∷ r.1)          -- motive need not be written (§2.3, rule 2)
      | false ↦ r ] ]

vlast {ℓ} : {A : Type ℓ} {n : ℕ} → Vec A (suc n) → A
vlast {A} (x ∷ xs) = go x xs  where  -- go is lifted to a top-level definition of its own over the clause's
  go : {k : ℕ} → A → Vec A k → A     --   variables that it needs, vlast.@where.go (§2.1); the call  go y ys  IS a hypothesis (§2.3);
  go x []       = x                  --   {A} binds the signature's implicit by name so the where block can use it.
  go x (y ∷ ys) = go y ys            --   (Agda's direct  vlast (x ∷ y ∷ ys) = vlast (y ∷ ys)  is accepted too: the
                                     --   call is the outer match's hypothesis for its field, one constructor deep,
                                     --   §2.3 — as built.)
```

### 1.4 Higher inductive types — the circle and the set quotient

```
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]   -- a path constructor: its dimensions, then its boundary
                                                        --   as a system; equivalently  loop : base ≡ base  (§1.6)
data ∥◌∥₋₁ {ℓ} (A : Type ℓ) : Type ℓ where                   -- (the prelude has this as
  inc    : A → ∥ A ∥₋₁                                          --   ∥◌∥₁ / ∣◌∣₁ / squash₁, cubical Agda's names;
  squash : (x y : ∥ A ∥₋₁) → x ≡ y                              --   elaborator/s1-pipeline.md §1.4)

infix 7 ◌/◌
data ◌/◌ {ℓ} (A : Type ℓ) (R : A → A → Type ℓ) : Type ℓ where   -- the set quotient: the relation
  cls   : A → A / R                                              --   part (cls, eq) plus hub-and-spokes
  eq    : (a b : A) → R a b → cls a ≡ cls b                       --   truncation over S¹ (hub, spoke)
  hub   : (S¹ → A / R) → A / R
  spoke : (s : S¹) (f : S¹ → A / R) → hub f ≡ f s

loop² : S¹ → S¹
loop² = elim
  [ base   ↦ base
  | loop i ↦ (loop ∙ loop) i ]      -- a path case binds its dimension; the body is checked against
                                    --   S¹ [ i = 0 ↦ base | i = 1 ↦ base ] — loop's boundary read through
                                    --   the base case. No  unfolding ◌∙◌ : the ends of  loop ∙ loop  are read
                                    --   off its type,  base ≡ base
rec_S¹ {ℓ} : {B : Type ℓ} (b : B) (l : b ≡ b) → S¹ → B
rec_S¹ b l = elim [ base ↦ b | loop i ↦ l i ]

mod _ {ℓ} {A B : Type ℓ} {R : A → A → Type ℓ} (setB : IsSet B) where   -- an anonymous parametrized block (Q2)

  -- the everyday recursor into a set takes two methods; this is its definition, with the hub and spoke
  -- cases discharged by library definitions written once (rec_hub, and rec_spoke by S¹-elimination using setB):
  rec_quot : (f : A → B) → ((a b : A) → R a b → f a ≡ f b) → A / R → B
  rec_quot f resp = elim
    [ cls a              ↦ f a
    | eq a b r i         ↦ resp a b r i          -- against  B [ i = 0 ↦ f a | i = 1 ↦ f b ]
    | hub (g → gᴮ)       ↦ rec_hub (A / R) setB g gᴮ   -- g : S¹ → A / R;  gᴮ : S¹ → B  is its (infinitary) hypothesis
    | spoke s (g → gᴮ) i ↦ rec_spoke (A / R) setB s g gᴮ i ]   -- against  B [ i = 0 ↦ rec_hub (A / R) setB g gᴮ | i = 1 ↦ gᴮ s ]

  -- rec_hub T setB g gᴮ = gᴮ base,   rec_spoke T setB s g gᴮ : rec_hub T setB g gᴮ ≡ gᴮ s   (library: lib/src/HubSpoke.antt;
  --                                     std.Quot has this type as Quot R, with mk for cls and lift for rec_quot)
```

### 1.5 Records (nominal), record types with no name, and Σ-types by `×`

```
record Monoid {ℓ} (A : Type ℓ) : Type ℓ where    -- nominal; fields directly under where; non-recursive
  infixl 7 ◌·◌                                  -- a fixity among the fields, in force for all of them (and for names an `open` brings in)
  ε     : A
  ◌·◌   : A → A → A
  assoc : (x y z : A) → (x · y) · z ≡ x · (y · z)
  idl   : (x : A) → ε · x ≡ x
  idr   : (x : A) → x · ε ≡ x

+_monoid : Monoid ℕ
unfolding ◌+◌                                   -- for idl, whose  refl  is checked against  zero + x ≡ x
+_monoid = record { ε = zero ; ◌·◌ = ◌+◌ ; assoc = +_assoc ; idl = λ x. refl ; idr = +_idr }

mconcat {ℓ} : {A : Type ℓ} → Monoid A → List A → A
mconcat M = elim [ [] ↦ M.ε | x ∷ (xs → r) ↦ M.◌·◌ x r ]   -- the projection  M.ε ; a projected
                                                               --   operator is used prefix (no  x M.· r)

mod _ {ℓ} {A : Type ℓ} (M : Monoid A) where  -- open: the listed fields of the VALUE M as names of this
  open M use ◌·◌, ε as unit  --   block — ◌·◌ infixl 7 as the record body declared, ε renamed —, each use

  msquare : A → A  --   the projection from M:  x · x · unit  is exactly
  msquare x = x · x · unit  --   M.◌·◌ (M.◌·◌ x x) M.ε; the list is mandatory (no glob)

record Iso {ℓ} (A B : Type ℓ) : Type ℓ where
  fun  : A → B
  inv  : B → A
  rinv : (b : B) → fun (inv b) ≡ b
  linv : (a : A) → inv (fun a) ≡ a

not : Bool → Bool
not = elim [ true ↦ false | false ↦ true ]

not-not : (b : Bool) → not (not b) ≡ b
unfolding not
not-not = elim [ true ↦ refl | false ↦ refl ]

not_iso : Iso Bool Bool
not_iso = record { fun = not ; inv = not ; rinv = not-not ; linv = not-not }

iso_comp {ℓ} : {A B C : Type ℓ} → Iso A B → Iso B C → Iso A C
iso_comp f g = record
  { fun  = λ a. g.fun (f.fun a)
  ; inv  = λ c. f.inv (g.inv c)
  ; rinv = λ c. ap g.fun (f.rinv (g.inv c)) ∙ g.rinv c
  ; linv = λ a. ap f.inv (g.linv (f.fun a)) ∙ f.linv a }

-- Σ-types: built-in binder notation, positional projections .0 .1 .2, flat.
-- The three names below are marked  abbrev  and so unfold everywhere (§2.1). Each only names a Σ-shape, which its
-- users build by tuples and take apart by projections, in signatures too (center's has  e.0), where nothing else unfolds.
abbrev Fiber {ℓ} : {A B : Type ℓ} → (A → B) → B → Type ℓ
Fiber {A} f b = (a : A) × f a ≡ b                     -- × parses as infixr 2, looser than ≡

abbrev IsContr {ℓ} : Type ℓ → Type ℓ
IsContr A = (c : A) × ((x : A) → x ≡ c)           -- contraction toward the center, as the kernel's universe.md

infix 1 ◌≃◌
abbrev ◌≃◌ {ℓ} : Type ℓ → Type ℓ → Type ℓ
A ≃ B = (f : A → B) × ((b : B) → IsContr (Fiber f b))   -- the shape the kernel expects of a V type's equivalence
                                                  -- (lib/src/Equiv.antt states Fiber, ◌≃◌ and Iso over TWO levels,
                                                  --  landing at ℓ ⊔ ℓ' as cubical Agda's do; this is their
                                                  --  one-level instance, which is all a V type takes)

fwd {ℓ} : {A B : Type ℓ} → A ≃ B → A → B
fwd e = e.0                                      -- never by binder name: (a : A) × B a  and  (x : A) × B x  are
                                                  --   the same type
center {ℓ} : {A B : Type ℓ} → (e : A ≃ B) → (b : B) → Fiber e.0 b
center e b = (e.1 b).0                            -- a projection binds tighter than application

swap {ℓ} : {A B : Type ℓ} → A × B → B × A
swap (a , b) = (b , a)                            -- tuple literal; tuple patterns are irrefutable (η), not a match

triple : ℕ × ℕ × ℕ                                -- ONE flat three-field type: p.2 exists, p.1.1 does not;
triple = (zero , zero , suc zero)                 --   ℕ × (ℕ × ℕ) is the nested pair — equivalent, different type

-- iso_to_equiv {ℓ} : {A B : Type ℓ} → Iso A B → A ≃ B     library (the usual proof); where it unfolds,  (iso_to_equiv i).0 = i.fun
```

### 1.6 Cubical proofs, with the spelling crib

```
-- the crib (Cartesian: no ~ ∧ ∨ on 𝕀; coe/hcom take two endpoints; V rather than Glue)
𝕀   0   1                                   -- the interval and its endpoints          (cubical Agda: I, i0, i1)
i = 0    i = j    φ ∧ ψ    φ ∨ ψ    ∀ i. φ   -- cofibrations; a variable for one is bound as (φ : 𝔽)
(i j : 𝕀) → A [ i = 0 ↦ a | j = 1 ↦ b ]    -- extension type: paths, squares, cubes with any partial boundary
(i : 𝕀) → A [ ]                             -- …with no boundary: the TYPE of lines in A (abstraction and application as for paths)
(i : 𝕀) → A                                 -- a function from the interval: a pretype (fine as the type of a definition or an argument; in no universe, no coe or hcom, no record or data field)
[ φ ] → A                                   -- partial elements (brackets free-standing) (Partial, PartialP; the proof is never named — a λ at this type binds A's first argument, and so does a name on a clause's left; such a function's clause takes names alone, and matches in its body (matches §3.8); in a call nothing is written for it)
[ i = 0 ↦ a | i = 1 ↦ b ]                   -- a system                                 (λ { (i = i0) → a ; … })
[ ]                                         -- the empty system: what stands, as a term or a type, for whatever is written under faces or hypotheses that can never hold together (kernel/cubical.md "Dead positions")
A [ φ ↦ u ]      in_s a      out_s t         -- cubical subtype; antt inserts in_s and out_s, a text cannot write them   (inS, outS)
λ i. e     p i                              -- the ordinary λ and application serve for paths too (§2.4)
coe r s (i. A) a                            -- coercion along i.A from r to s           (transp, endpoints only)
fcoe r s (i. X p e) a    tcoe r s (i. X p) a -- what coe computes to at a data type X with indices: between the indices e, and along the parameters p. antt prints them; one rarely writes them
hcom r s a [ φ ↦ j. u ]                     -- composition: cap first, each face binds its j   (hcomp)
com r s (i. A) a [ φ ↦ j. u ]               -- heterogeneous composition
V r A B e      vin r a b      vproj r v e   -- univalence                              (Glue, glue, unglue)
hcom r s A [ φ ↦ j. B ]                     -- …at cap A : Type ℓ this IS a type (composition in the universe), and may be written where a type is
([ φ ↦ u ], a)      cap v                   -- …its elements: a pair of the sides and the cap, checked against that type; cap is a name of Prim, not a keyword
rw L t         rw⁻¹ L t                    -- rewrite the goal along the equations of L, found arguments and motives (§2.5)     (subst with the motive written; Lean's rw)
rw L at h                                  -- h at its type rewritten along the equations of L (§2.5)     (Lean's rw … at h)
simp L t       simp L at h                 -- the same by all the equations of L together, anywhere, until none applies (§2.5)     (Lean's simp only […])
