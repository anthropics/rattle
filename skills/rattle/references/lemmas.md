# Lemmas to import

A clause's lists and numbers are those of `native.List` and `Prim.Native.Nat`. `some` and `none` below are the prelude's `Some` and `None`.

## `native.List`

```antt
abbrev length : List A → ℕ
abbrev get_or : List A → ℕ → A → A
abbrev get_elem? : List A → ℕ → Option A
abbrev take : ℕ → List A → List A
abbrev drop : ℕ → List A → List A
abbrev set : List A → ℕ → A → List A
unfoldable replicate : ℕ → A → List A
length-eq-zero_iff : (l : List A) → (length l ≡ 0) ↔ (l ≡ [])
length-append : (s t : List A) → length (s ++ t) ≡ length s + length t
length-take : (i : ℕ) (l : List A) → length (take i l) ≡ min i (length l)
length-take_of_le : (i : ℕ) (l : List A) → i ≤ length l → length (take i l) ≡ i
length-drop : (i : ℕ) (l : List A) → length (drop i l) ≡ length l - i
length-set : (l : List A) (i : ℕ) (a : A) → length (set l i a) ≡ length l
length-replicate : (n : ℕ) (a : A) → length (replicate n a) ≡ n
length-reverse : (l : List A) → length (reverse l) ≡ length l
take-nil : (n : ℕ) → Path (List A) (take n []) []
drop-nil : (n : ℕ) → Path (List A) (drop n []) []
take-append-drop : (i : ℕ) (l : List A) → take i l ++ drop i l ≡ l
take_of_length-le : (l : List A) {i : ℕ} → length l ≤ i → take i l ≡ l
drop_of_length-le : (l : List A) {i : ℕ} → length l ≤ i → drop i l ≡ []
take-length : (l : List A) → take (length l) l ≡ l
drop-length : (l : List A) → drop (length l) l ≡ []
take-take : (m n : ℕ) (l : List A) → take m (take n l) ≡ take (min m n) l
drop-drop : (m n : ℕ) (l : List A) → drop m (drop n l) ≡ drop (n + m) l
take-add : (n m : ℕ) (l : List A) → take (n + m) l ≡ take n l ++ take m (drop n l)
drop-take : (m n : ℕ) (l : List A) → drop m (take n l) ≡ take (n - m) (drop m l)
take-append : (n : ℕ) (s t : List A) → take n (s ++ t) ≡ take n s ++ take (n - length s) t
drop-append : (n : ℕ) (s t : List A) → drop n (s ++ t) ≡ drop n s ++ drop (n - length s) t
take-append_of_le : (n : ℕ) (s t : List A) → n ≤ length s → take n (s ++ t) ≡ take n s
drop-append_of_le : (n : ℕ) (s t : List A) → n ≤ length s → drop n (s ++ t) ≡ drop n s ++ t
take_left : (s t : List A) → take (length s) (s ++ t) ≡ s
drop_left : (s t : List A) → drop (length s) (s ++ t) ≡ t
take-suc : (l : List A) (j : ℕ) (d : A) → j < length l → take (suc j) l ≡ take j l ++ [ get_or l j d ]
drop-eq-get_or-cons : (l : List A) (j : ℕ) (d : A) → j < length l → drop j l ≡ get_or l j d ∷ drop (suc j) l
get_or-eq_default : (l : List A) (d : A) {n : ℕ} → length l ≤ n → get_or l n d ≡ d
get_or_irrel : (l : List A) (d e : A) {n : ℕ} → n < length l → get_or l n d ≡ get_or l n e
get_elem?-eq-get_or : (l : List A) (d : A) {n : ℕ} → n < length l → get_elem? l n ≡ some (get_or l n d)
get_elem?-eq-none : (l : List A) {n : ℕ} → length l ≤ n → get_elem? l n ≡ none
get_or-append : (s t : List A) (d : A) (n : ℕ) → n < length s → get_or (s ++ t) n d ≡ get_or s n d
get_or-append_right : (s t : List A) (d : A) (n : ℕ) → length s ≤ n → get_or (s ++ t) n d ≡ get_or t (n - length s) d
get_or-take : (n : ℕ) (l : List A) (i : ℕ) (d : A) → i < n → get_or (take n l) i d ≡ get_or l i d
get_or-drop : (n : ℕ) (l : List A) (i : ℕ) (d : A) → get_or (drop n l) i d ≡ get_or l (n + i) d
get_or-replicate : (a d : A) {i : ℕ} (n : ℕ) → i < n → get_or (replicate n a) i d ≡ a
get_or-reverse : (l : List A) (i : ℕ) (d : A) → i < length l → get_or (reverse l) i d ≡ get_or l (length l - 1 - i) d
get_or-mem : (l : List A) (d : A) {n : ℕ} → n < length l → Mem (get_or l n d) l
mem_of_mem-take : {a : A} (n : ℕ) (l : List A) → Mem a (take n l) → Mem a l
mem_of_mem-drop : {a : A} (n : ℕ) (l : List A) → Mem a (drop n l) → Mem a l
ext_get_or : (d : A) (s t : List A) → length s ≡ length t → ((i : ℕ) → i < length s → get_or s i d ≡ get_or t i d) → s ≡ t
get_or-set_same : (l : List A) (i : ℕ) (a d : A) → i < length l → get_or (set l i a) i d ≡ a
get_or-set-ne : (l : List A) (i j : ℕ) (a d : A) → i ≢ j → get_or (set l i a) j d ≡ get_or l j d
set-get_or : (l : List A) (i : ℕ) (d : A) → set l i (get_or l i d) ≡ l
set-set : (l : List A) (i : ℕ) (a b : A) → set (set l i a) i b ≡ set l i b
set_comm : (l : List A) (i j : ℕ) (a b : A) → i ≢ j → set (set l i a) j b ≡ set (set l j b) i a
set_of_length-le : (l : List A) (i : ℕ) (a : A) → length l ≤ i → set l i a ≡ l
set-eq-take-append-cons-drop : (l : List A) (i : ℕ) (a : A) → i < length l → set l i a ≡ take i l ++ a ∷ drop (suc i) l
take-set : (n : ℕ) (l : List A) (i : ℕ) (a : A) → take n (set l i a) ≡ set (take n l) i a
take-set_of_le : (n : ℕ) (l : List A) (i : ℕ) (a : A) → n ≤ i → take n (set l i a) ≡ take n l
drop-set_of_lt : (n : ℕ) (l : List A) (i : ℕ) (a : A) → i < n → drop n (set l i a) ≡ drop n l
drop-set-add : (n : ℕ) (l : List A) (i : ℕ) (a : A) → drop n (set l (n + i) a) ≡ set (drop n l) i a
replicate-append-replicate : (n m : ℕ) (a : A) → replicate n a ++ replicate m a ≡ replicate (n + m) a
take-replicate : (m n : ℕ) (a : A) → take m (replicate n a) ≡ replicate (min m n) a
drop-replicate : (m n : ℕ) (a : A) → drop m (replicate n a) ≡ replicate (n - m) a
length-map : (l : List A) (f : A → B) → length (map f l) ≡ length l
get_or-map : (l : List A) (d : A) (n : ℕ) (f : A → B) → get_or (map f l) n (f d) ≡ f (get_or l n d)
get_or-map_of_lt : (l : List A) (d : A) (e : B) (n : ℕ) (f : A → B) → n < length l → get_or (map f l) n e ≡ f (get_or l n d)
map-take : (f : A → B) (n : ℕ) (l : List A) → map f (take n l) ≡ take n (map f l)
map-drop : (f : A → B) (n : ℕ) (l : List A) → map f (drop n l) ≡ drop n (map f l)
map-set : (f : A → B) (l : List A) (i : ℕ) (a : A) → map f (set l i a) ≡ set (map f l) i (f a)
get_or-map_same {ℓ} : {A : Type ℓ} (l : List A) (d : A) (n : ℕ) (f : A → A) → n < length l → get_or (map f l) n d ≡ f (get_or l n d)
length-zip_with {ℓ κ μ} : {A : Type ℓ} {B : Type κ} {C : Type μ} (f : A → B → C) (s : List A) (t : List B) → length (zip_with f s t) ≡ min (length s) (length t)
```

