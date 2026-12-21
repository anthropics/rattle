-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- agda2antt, Agda side: render reflected definitions as S-expressions and walk the
-- definition-level dependency closure of a seed list, printing one record per name through
-- debugPrint (verbosity key "agda2antt", level 10). Driven by a generated Dump module; see
-- tools/agda2antt/README.md in antt. Runs inside Agda 2.8.0's type checker (no GHC needed);
-- nothing here is --safe (TERMINATING pragmas on the walker) and nothing here is imported by
-- library code.
-- No OPTIONS pragma: the driver (src/agda.rs) writes this file, as Agda2anttWork/Quote.agda (a name
-- space no library is expected to use), beside its Dump module, and the
-- 'flags:' line of the library they share sets the flags of both.
module Agda2anttWork.Quote where

open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_; _-_)
open import Agda.Builtin.List
open import Agda.Builtin.String
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.Float using (Float; primShowFloat)
open import Agda.Builtin.Word using (Word64; primWord64ToNat)
open import Agda.Builtin.Sigma
open import Agda.Primitive using (Level; lzero; lsuc)

infixl 1 _>>=_ _>>_
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC
_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
m >> k = bindTC m (λ _ → k)

------------------------------------------------------------------------
-- Output: difference lists of strings, so rendering is linear.

Out : Set
Out = List String → List String

ε : Out
ε k = k

infixr 5 _◇_
_◇_ : Out → Out → Out
(f ◇ g) k = f (g k)

s : String → Out
s x k = x ∷ k

num : Nat → Out
num n = s (primShowNat n)


str : String → Out
str x = s (primShowString x)

-- (tag a b c)
node : String → Out → Out
node t body = s "(" ◇ s t ◇ body ◇ s ")"

sp : Out → Out
sp o = s " " ◇ o

-- A name prints as ["Q.name" i m]: the qualified name and the two words of its NameId, the
-- name's index within its file first and the hash of the file's top-level module name second,
-- because distinct internal names can print alike (every pattern lambda of a module is
-- "M..extendedlambda0" to primShowQName).
qn : Name → Out
qn n = s "[" ◇ s (primShowString (primShowQName n)) ◇ sp (num (primWord64ToNat (fst (primQNameToWord64s n)))) ◇ sp (num (primWord64ToNat (snd (primQNameToWord64s n)))) ◇ s "]"

------------------------------------------------------------------------
-- Rendering reflected syntax.

vis : Visibility → Out
vis visible = s "v"
vis hidden = s "h"
vis instance′ = s "i"

rel : Relevance → Out
rel relevant = s "r"
rel irrelevant = s "i"

qty : Quantity → Out
qty quantity-0 = s "0"
qty quantity-ω = s "w"

ainfo : ArgInfo → Out
ainfo (arg-info v (modality r q)) = vis v ◇ rel r ◇ qty q

rlit : Literal → Out
rlit (nat n) = node "nat" (sp (num n))
rlit (word64 n) = node "w64" (sp (num (primWord64ToNat n)))
rlit (float x) = node "float" (sp (str (primShowFloat x)))
rlit (char c) = node "char" (sp (s (primShowChar c)))
rlit (string x) = node "string" (sp (str x))
rlit (name x) = node "qname" (sp (qn x))
rlit (meta x) = node "lmeta" (sp (str (primShowMeta x)))

mutual
  {-# TERMINATING #-}
  rterm : Term → Out
  rterm (var x args) = node "var" (sp (num x) ◇ rargs args)
  rterm (con c args) = node "con" (sp (qn c) ◇ rargs args)
  rterm (def f args) = node "def" (sp (qn f) ◇ rargs args)
  rterm (lam v (abs x t)) = node "lam" (sp (vis v) ◇ sp (str x) ◇ sp (rterm t))
  rterm (pat-lam cs args) = node "plam" (sp (node "clauses" (rclauses cs)) ◇ rargs args)
  rterm (pi (arg i a) (abs x b)) = node "pi" (sp (ainfo i) ◇ sp (str x) ◇ sp (rterm a) ◇ sp (rterm b))
  rterm (agda-sort so) = node "sort" (sp (rsort so))
  rterm (lit l) = node "lit" (sp (rlit l))
  rterm (meta x args) = node "meta" (sp (str (primShowMeta x)) ◇ rargs args)
  rterm unknown = s "(unknown)"

  rargs : List (Arg Term) → Out
  rargs [] = ε
  rargs (arg i t ∷ as) = sp (node "arg" (sp (ainfo i) ◇ sp (rterm t))) ◇ rargs as

  rsort : Sort → Out
  rsort (set t) = node "set" (sp (rterm t))
  rsort (lit n) = node "slit" (sp (num n))
  rsort (prop t) = node "prop" (sp (rterm t))
  rsort (propLit n) = node "plit" (sp (num n))
  rsort (inf n) = node "inf" (sp (num n))
  rsort unknown = s "(sunknown)"

  rpat : Pattern → Out
  rpat (con c ps) = node "pcon" (sp (qn c) ◇ rpats ps)
  rpat (dot t) = node "pdot" (sp (rterm t))
  rpat (var x) = node "pvar" (sp (num x))
  rpat (lit l) = node "plit" (sp (rlit l))
  rpat (proj f) = node "pproj" (sp (qn f))
  rpat (absurd x) = node "pabsurd" (sp (num x))

  rpats : List (Arg Pattern) → Out
  rpats [] = ε
  rpats (arg i p ∷ ps) = sp (node "arg" (sp (ainfo i) ◇ sp (rpat p))) ◇ rpats ps

  rtel : Telescope → Out
  rtel [] = ε
  rtel ((x , arg i t) ∷ tel) = sp (node "b" (sp (str x) ◇ sp (ainfo i) ◇ sp (rterm t))) ◇ rtel tel

  rclause : Clause → Out
  rclause (clause tel ps t) = node "clause" (sp (node "tel" (rtel tel)) ◇ sp (node "pats" (rpats ps)) ◇ sp (rterm t))
  rclause (absurd-clause tel ps) = node "absurd-clause" (sp (node "tel" (rtel tel)) ◇ sp (node "pats" (rpats ps)))

  rclauses : List Clause → Out
  rclauses [] = ε
  rclauses (c ∷ cs) = sp (rclause c) ◇ rclauses cs

rnames : List Name → Out
rnames [] = ε
rnames (n ∷ ns) = sp (qn n) ◇ rnames ns

rfields : List (Arg Name) → Out
rfields [] = ε
rfields (arg i n ∷ fs) = sp (node "field" (sp (ainfo i) ◇ sp (qn n))) ◇ rfields fs

rdefn : Definition → Out
rdefn (function cs) = node "function" (rclauses cs)
rdefn (data-type pars cs) = node "data" (sp (num pars) ◇ rnames cs)
rdefn (record-type c fs) = node "record" (sp (qn c) ◇ rfields fs)
rdefn (data-cons d q) = node "data-cons" (sp (qn d) ◇ sp (qty q))
rdefn axiom = s "(axiom)"
rdefn prim-fun = s "(prim)"

rassoc : Associativity → Out
rassoc left-assoc = s "left"
rassoc right-assoc = s "right"
rassoc non-assoc = s "non"

rfixity : Fixity → Out
rfixity (fixity a (related x)) = node "fixity" (sp (rassoc a) ◇ sp (str (primShowFloat x)))
rfixity (fixity a unrelated) = node "fixity" (sp (rassoc a) ◇ sp (s "unrelated"))

------------------------------------------------------------------------
-- Collecting the names a definition mentions (heads of def/con, pattern constructors,
-- projections, dotted terms, literals naming things).

mutual
  {-# TERMINATING #-}
  namesT : Term → List Name → List Name
  namesT (var x args) acc = namesA args acc
  namesT (con c args) acc = namesA args (c ∷ acc)
  namesT (def f args) acc = namesA args (f ∷ acc)
  namesT (lam v (abs x t)) acc = namesT t acc
  namesT (pat-lam cs args) acc = namesA args (namesCs cs acc)
  namesT (pi (arg i a) (abs x b)) acc = namesT b (namesT a acc)
  namesT (agda-sort (set t)) acc = namesT t acc
  namesT (agda-sort (prop t)) acc = namesT t acc
  namesT (agda-sort _) acc = acc
  namesT (lit (name x)) acc = x ∷ acc
  namesT (lit _) acc = acc
  namesT (meta x args) acc = namesA args acc
  namesT unknown acc = acc

  namesA : List (Arg Term) → List Name → List Name
  namesA [] acc = acc
  namesA (arg i t ∷ as) acc = namesA as (namesT t acc)

  namesP : Pattern → List Name → List Name
  namesP (con c ps) acc = namesPs ps (c ∷ acc)
  namesP (dot t) acc = namesT t acc
  namesP (proj f) acc = f ∷ acc
  namesP _ acc = acc

  namesPs : List (Arg Pattern) → List Name → List Name
  namesPs [] acc = acc
  namesPs (arg i p ∷ ps) acc = namesPs ps (namesP p acc)

  namesTel : Telescope → List Name → List Name
  namesTel [] acc = acc
  namesTel ((x , arg i t) ∷ tel) acc = namesTel tel (namesT t acc)

  namesCs : List Clause → List Name → List Name
  namesCs [] acc = acc
  namesCs (clause tel ps t ∷ cs) acc = namesCs cs (namesT t (namesPs ps (namesTel tel acc)))
  namesCs (absurd-clause tel ps ∷ cs) acc = namesCs cs (namesPs ps (namesTel tel acc))

appendN : List Name → List Name → List Name
appendN [] ys = ys
appendN (x ∷ xs) ys = x ∷ appendN xs ys

fieldNames : List (Arg Name) → List Name
fieldNames [] = []
fieldNames (arg i n ∷ fs) = n ∷ fieldNames fs

namesD : Definition → List Name
namesD (function cs) = namesCs cs []
namesD (data-type pars cs) = cs
namesD (record-type c fs) = c ∷ fieldNames fs
namesD (data-cons d q) = d ∷ []
