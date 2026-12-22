








































































               walkIn own (appendN more ns) (insert n seen) (suc k)
              walk (appendN more ns) (insert n seen) (suc k)
          (returnTC (s "?"))
      (data-cons d _) → emit (node "ctor" (sp (qn c) ◇ sp (qn d)))
      _ → returnTC tt)
     emit (node "entry" (sp (qn n) ◇ sp (node "type" (sp (rterm ty))) ◇ sp (rdefn d) ◇ sp (rfixity (primQNameFixity n)) ◇ principal)) >>
     getType n >>= λ ty →
     returnTC (appendN (namesD d) (namesT ty [])))
     rprincipal d n >>= λ principal →
    (emit (node "entry" (sp (qn n) ◇ sp (s "(error)"))) >> returnTC [])
    (getDefinition c >>= λ where
    (getDefinition n >>= λ d →
    (returnTC tt)
    ctorsOf (namesT v []) >>
    elsewhere (ownMods (primStringToList root) seeds []) seeds >>
    emit (node "end" (sp (num k))) >>
    emit (node "end" (sp (num k))) >>
    emit (node "value" (sp (num k) ◇ sp (rterm v))) >>
    emit (s "(begin)") >>
    emit (s "(begin)") >>
    normalise t >>= λ v →
    unify hole (quoteTerm tt)
    unify hole (quoteTerm tt)
    unify hole (quoteTerm tt)
    walk seeds leaf 0 >>= λ k →
    walkIn (ownMods (primStringToList root) seeds []) seeds leaf 0 >>= λ k →
  br : NameSet → Name → NameSet → NameSet
  catchTC
  catchTC
  catchTC (workOnTypes (onlyReduceDefs [] (reduce (def n []))) >>= λ t → returnTC (principalIn 0 t))
  go : List Name → Term → TC ⊤
  go seeds hole =
  goOwn : String → List Name → Term → TC ⊤
  goOwn root seeds hole =
  isMacro n >>= λ macro? → principalOf macro? n >>= λ k → returnTC (sp (node "principal" (sp k)))
  leaf : NameSet
  namesA (arg i t ∷ as) acc = namesA as (namesT t acc)
  namesA : List (Arg Term) → List Name → List Name
  namesA [] acc = acc
  namesCs (absurd-clause tel ps ∷ cs) acc = namesCs cs (namesPs ps (namesTel tel acc))
  namesCs (clause tel ps t ∷ cs) acc = namesCs cs (namesT t (namesPs ps (namesTel tel acc)))
  namesCs : List Clause → List Name → List Name
  namesCs [] acc = acc
  namesP (con c ps) acc = namesPs ps (c ∷ acc)
  namesP (dot t) acc = namesT t acc
  namesP (proj f) acc = f ∷ acc
  namesP : Pattern → List Name → List Name
  namesP _ acc = acc
  namesPs (arg i p ∷ ps) acc = namesPs ps (namesP p acc)
  namesPs : List (Arg Pattern) → List Name → List Name
  namesPs [] acc = acc
  namesT (agda-sort (prop t)) acc = namesT t acc
  namesT (agda-sort (set t)) acc = namesT t acc
  namesT (agda-sort _) acc = acc
  namesT (con c args) acc = namesA args (c ∷ acc)
  namesT (def f args) acc = namesA args (f ∷ acc)
  namesT (lam v (abs x t)) acc = namesT t acc
  namesT (lit (name x)) acc = x ∷ acc
  namesT (lit _) acc = acc
  namesT (meta x args) acc = namesA args acc
  namesT (pat-lam cs args) acc = namesA args (namesCs cs acc)
  namesT (pi (arg i a) (abs x b)) acc = namesT b (namesT a acc)
  namesT (var x args) acc = namesA args acc
  namesT : Term → List Name → List Name
  namesT unknown acc = acc
  namesTel ((x , arg i t) ∷ tel) acc = namesTel tel (namesT t acc)
  namesTel : Telescope → List Name → List Name
  namesTel [] acc = acc
  rargs (arg i t ∷ as) = sp (node "arg" (sp (ainfo i) ◇ sp (rterm t))) ◇ rargs as
  rargs : List (Arg Term) → Out
  rargs [] = ε
  rclause (absurd-clause tel ps) = node "absurd-clause" (sp (node "tel" (rtel tel)) ◇ sp (node "pats" (rpats ps)))
  rclause (clause tel ps t) = node "clause" (sp (node "tel" (rtel tel)) ◇ sp (node "pats" (rpats ps)) ◇ sp (rterm t))
  rclause : Clause → Out
  rclauses (c ∷ cs) = sp (rclause c) ◇ rclauses cs
  rclauses : List Clause → Out
  rclauses [] = ε
  rpat (absurd x) = node "pabsurd" (sp (num x))
  rpat (con c ps) = node "pcon" (sp (qn c) ◇ rpats ps)
  rpat (dot t) = node "pdot" (sp (rterm t))
  rpat (lit l) = node "plit" (sp (rlit l))
  rpat (proj f) = node "pproj" (sp (qn f))
  rpat (var x) = node "pvar" (sp (num x))
  rpat : Pattern → Out
  rpats (arg i p ∷ ps) = sp (node "arg" (sp (ainfo i) ◇ sp (rpat p))) ◇ rpats ps
  rpats : List (Arg Pattern) → Out
  rpats [] = ε
  rsort (inf n) = node "inf" (sp (num n))
  rsort (lit n) = node "slit" (sp (num n))
  rsort (prop t) = node "prop" (sp (rterm t))
  rsort (propLit n) = node "plit" (sp (num n))
  rsort (set t) = node "set" (sp (rterm t))
  rsort : Sort → Out
  rsort unknown = s "(sunknown)"
  rtel ((x , arg i t) ∷ tel) = sp (node "b" (sp (str x) ◇ sp (ainfo i) ◇ sp (rterm t))) ◇ rtel tel
  rtel : Telescope → Out
  rtel [] = ε
  rterm (agda-sort so) = node "sort" (sp (rsort so))
  rterm (con c args) = node "con" (sp (qn c) ◇ rargs args)
  rterm (def f args) = node "def" (sp (qn f) ◇ rargs args)
  rterm (lam v (abs x t)) = node "lam" (sp (vis v) ◇ sp (str x) ◇ sp (rterm t))
  rterm (lit l) = node "lit" (sp (rlit l))
  rterm (meta x args) = node "meta" (sp (str (primShowMeta x)) ◇ rargs args)
  rterm (pat-lam cs args) = node "plam" (sp (node "clauses" (rclauses cs)) ◇ rargs args)
  rterm (pi (arg i a) (abs x b)) = node "pi" (sp (ainfo i) ◇ sp (str x) ◇ sp (rterm a) ◇ sp (rterm b))
  rterm (var x args) = node "var" (sp (num x) ◇ rargs args)
  rterm : Term → Out
  rterm unknown = s "(unknown)"
  value : Nat → Term → Term → TC ⊤
  value k t hole =
  {-# TERMINATING #-}
  {-# TERMINATING #-}
(f ◇ g) k = f (g k)
--   (entry "Q.name" (type T) (defn D) (fixity …)), a function's with (principal …) after the fixity,
-- "M..extendedlambda0" to primShowQName).
-- '(elsewhere ["Q.name" I H])', so that the driver can dump that file too: nothing that the
-- 'dumpOne' computes its list only as it is read, and the unread rest keeps the whole definition
-- 'flags:' line of the library they share sets the flags of both.
-- 'go' with the walk cut at the root's own file(s): 'goOwn "M." seeds' (the root's name with
-- 'value K (TERM)' through the same interaction command as 'go'.
-- (principal K): the function's K-th argument, from 0, is the principal one; (principal -): none
-- (tag a b c)
-- A name prints as ["Q.name" i m]: the qualified name and the two words of its NameId, the
-- A record is printed as ONE string: the memory a walk needs grows with the number of parts that
-- A seed of another file (the root re-exports it) is not rendered here: one record says so,
-- A set of names as an unbalanced search tree on primQNameLess.
-- Agda leaves out are 'unknown', and the next one is the principal argument.
-- Agda treats some functions like record fields: it leaves the arguments before one principal
-- agda2antt, Agda side: render reflected definitions as S-expressions and walk the
-- and anonymous modules and the names that a module application copies into it. 'own' below
-- and the reader writes the latter.
-- and type in memory, for every ancestor at once in this depth-first walk. So the unseen names are
-- argument out of their clauses and calls. It elaborates the bare name of such a function, and of
-- because distinct internal names can print alike (every pattern lambda of a module is
-- Before the value, one record (ctor C D) for each constructor C in it, D its data or record
-- Collecting the names a definition mentions (heads of def/con, pattern constructors,
-- computed to the end first. 'forced' passes on the list it computed: a new copy would not be.
-- Copyright 2026 Anthropic PBC
-- debugPrint (verbosity key "agda2antt", level 10). Driven by a generated Dump module; see
-- debugPrint is given. Each pair of neighbors is forced as it is joined. If the joins were left
-- declares it, so the root's own seeds are those that print with the root's name and a dot in
-- definition-level dependency closure of a seed list, printing one record per name through
-- Does the first list begin the second?
-- dump. A file is recognized by the SECOND word of a name's id (the first is the name's index
-- Entry point: the driver writes  seeds = (quote M.a) ∷ (quote M.b) ∷ … ∷ []  into the generated Dump
-- file's own dump, and 'emit' keeps one copy. A root none of whose seeds is its own (it only
-- front. A FILE whose name extends the root's (Q.Base under the root Q) then counts as the
-- IgnoreAbstract (agda.rs), so that getDefinition sees abstract and opaque bodies.
-- in its file): the hash of the top-level module's name, which every name declared in one file
-- is the list of those second words for the files that count as the root's.
-- is; (principal ?): Agda did not say. 'workOnTypes' keeps Agda from inlining the function and lets
-- it elaborate an erased name. Elaborating a macro's name would run the macro.
-- its dot).
-- lazy, they would hold every part of a record in memory at once.
-- library code.
-- Like 'unseen', and also drops each name of a file that is not in 'own'.
-- module and evaluates  go seeds  through the interaction protocol's Cmd_compute_toplevel
-- name's index within its file first and the hash of the file's top-level module name second,
-- No OPTIONS pragma: the driver (src/agda.rs) writes this file, as Agda2anttWork/Quote.agda (a name
-- no other, to λs over the arguments around a call of the original. In that call the arguments
-- nothing here is --safe (TERMINATING pragmas on the walker) and nothing here is imported by
-- Output: difference lists of strings, so rendering is linear.
-- printed at -v agda2antt:10. Errors from getType/getDefinition on odd names (e.g. pattern
-- projections, dotted terms, literals naming things).
-- re-exported ('open import X public'); primShowQName prints a name by the module that
-- re-exports) has no own file, and its dump holds no definition.
-- record (value K T), T rendered like every other term here. The driver evaluates
-- recursion on 'suc' counts down from it and so does not end in practice.
-- rendered and followed; a name of another file is dropped and left to that file's own
-- Rendering reflected syntax.
-- root's own definitions mention need lead there.
-- root's too when the root re-exports it: its definitions are kept here as well as in that
-- shares: its private and where-bound definitions, its with-functions, the names in its nested
-- space no library is expected to use), beside its Dump module, and the
-- SPDX-License-Identifier: Apache-2.0
-- synonyms) are caught and reported as (entry "Q.name" (error)).
-- The built-in equality: a file's hash is a number of twenty digits, and an equality by
-- The root's OWN files, as their hashes, each once: an exported name may be another module's,
-- The sampler's entry point (agda.rs 'sample'): the normal form of a closed term, printed as one
-- The walk cut at FILE boundaries (the driver's 'dump --own'): only names of the given files are
-- The walk. One record per name:
-- tools/agda2antt/README.md in antt. Runs inside Agda 2.8.0's type checker (no GHC needed);
-- type: a constructor prints under its type's name ("M.D.c") where Agda's source says "M.c",
------------------------------------------------------------------------
------------------------------------------------------------------------
------------------------------------------------------------------------
------------------------------------------------------------------------
------------------------------------------------------------------------
...   | false = ownMods root ns (modOf n ∷ acc)
...   | false = walkIn own ns (insert n seen) k
...   | false = x ∷ ownUnseen own (insert x seen) xs
...   | true = dumpOne n >>= λ more → forced (ownUnseen own seen more) λ more →
...   | true = ownMods root ns acc
...   | true = ownUnseen own seen xs
... | false = dumpOne n >>= λ more → forced (unseen seen more) λ more →
... | false = elemNat n ms
... | false = emit (node "elsewhere" (sp (qn n))) >> elsewhere own ns
... | false = false
... | false = ownMods root ns acc
... | false = ownUnseen own seen xs
... | false = x ∷ unseen (insert x seen) xs
... | false with elemNat (modOf n) own
... | false | false = t
... | false | false = true
... | false | true = br l m (insert n r)
... | false | true = member n r
... | true = elsewhere own ns
... | true = prefixOf cs ds
... | true = true
... | true = unseen seen xs
... | true = walk ns seen k
... | true = walkIn own ns seen k
... | true with elemNat (modOf n) acc
... | true with member x seen
... | true | _ = br (insert n l) m r
... | true | _ = member n l
_>>=_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B
_>>=_ = bindTC
_>>_ : ∀ {a b} {A : Set a} {B : Set b} → TC A → TC B → TC B
_◇_ : Out → Out → Out
ainfo (arg-info v (modality r q)) = vis v ◇ rel r ◇ qty q
ainfo : ArgInfo → Out
appendN (x ∷ xs) ys = x ∷ appendN xs ys
appendN : List Name → List Name → List Name
appendN [] ys = ys
ctorOf : Name → TC ⊤
ctorOf c =
ctorsOf (c ∷ cs) = ctorOf c >> ctorsOf cs
ctorsOf : List Name → TC ⊤
ctorsOf [] = returnTC tt
data NameSet : Set where
dumpOne : Name → TC (List Name)
dumpOne n =
elemNat : Nat → List Nat → Bool
elemNat n (m ∷ ms) with n == m
elemNat n [] = false
elsewhere : List Nat → List Name → TC ⊤
elsewhere own (n ∷ ns) with elemNat (modOf n) own
elsewhere own [] = returnTC tt
emit : Out → TC ⊤
emit o = primForce (joined (o [])) (λ text → debugPrint "agda2antt" 10 (strErr text ∷ []))
fieldNames (arg i n ∷ fs) = n ∷ fieldNames fs
fieldNames : List (Arg Name) → List Name
fieldNames [] = []
forced : ∀ {a} {A : Set a} → List Name → (List Name → TC A) → TC A
forced xs k = primForce (lengthForcing xs 0) (λ _ → k xs)
infixl 1 _>>=_ _>>_
infixr 5 _◇_
insert : Name → NameSet → NameSet
insert n leaf = br leaf n leaf
insert n t@(br l m r) with primQNameLess n m | primQNameLess m n
joined (x ∷ []) = x
joined : List String → String
joined [] = ""
joined xs = joined (joinedInTwos xs)
joinedInTwos (x ∷ []) = x ∷ []
joinedInTwos (x ∷ y ∷ r) = primForce (primStringAppend x y) (λ z → z ∷ joinedInTwos r)
joinedInTwos : List String → List String
joinedInTwos [] = []
lengthForcing (x ∷ xs) k = primForce x (λ _ → lengthForcing xs (suc k))
lengthForcing : List Name → Nat → Nat
lengthForcing [] k = k
m >> k = bindTC m (λ _ → k)
macro
macro
macro
member : Name → NameSet → Bool
member n (br l m r) with primQNameLess n m | primQNameLess m n
member n leaf = false
modOf : Name → Nat
modOf n = primWord64ToNat (snd (primQNameToWord64s n))
module Agda2anttWork.Quote where
mutual
mutual
namesD (data-cons d q) = d ∷ []
namesD (data-type pars cs) = cs
namesD (function cs) = namesCs cs []
namesD (record-type c fs) = c ∷ fieldNames fs
namesD : Definition → List Name
namesD _ = []
node : String → Out → Out
node t body = s "(" ◇ s t ◇ body ◇ s ")"
num : Nat → Out
num n = s (primShowNat n)
open import Agda.Builtin.Bool
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.Float using (Float; primShowFloat)
open import Agda.Builtin.List
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_; _-_)
open import Agda.Builtin.Reflection
open import Agda.Builtin.Sigma
open import Agda.Builtin.Strict using (primForce)
open import Agda.Builtin.String
open import Agda.Builtin.Unit
open import Agda.Builtin.Word using (Word64; primWord64ToNat)
open import Agda.Primitive using (Level; lzero; lsuc)
orUnknown : Bool → Out → Out
orUnknown false _ = s "?"
orUnknown true o = o
Out : Set
Out = List String → List String
ownMods : List Char → List Name → List Nat → List Nat
ownMods root (n ∷ ns) acc with prefixOf root (primStringToList (primShowQName n))
ownMods root [] acc = acc
ownUnseen : List Nat → NameSet → List Name → List Name
ownUnseen own seen (x ∷ xs) with elemNat (modOf x) own
ownUnseen own seen [] = []
prefixOf (_ ∷ _) [] = false
prefixOf (c ∷ cs) (d ∷ ds) with primCharEquality c d
prefixOf : List Char → List Char → Bool
prefixOf [] _ = true
principalAfter : Nat → List (Arg Term) → Out
principalAfter _ _ = s "?"
principalAfter l (arg _ (var j []) ∷ _) = orUnknown (j < l) (num (l - suc j))
principalAfter l (arg _ unknown ∷ as) = principalAfter l as
principalAfter l [] = num l
principalIn : Nat → Term → Out
principalIn _ _ = s "?"
principalIn l (def _ as) = principalAfter l as
principalIn l (lam _ (abs _ t)) = principalIn (suc l) t
principalIn zero _ = s "-"
principalOf : Bool → Name → TC Out
principalOf false n =
principalOf true _ = returnTC (s "-")
qn : Name → Out
qn n = s "[" ◇ s (primShowString (primShowQName n)) ◇ sp (num (primWord64ToNat (fst (primQNameToWord64s n)))) ◇ sp (num (primWord64ToNat (snd (primQNameToWord64s n)))) ◇ s "]"
qty : Quantity → Out
qty quantity-0 = s "0"
qty quantity-ω = s "w"
rassoc : Associativity → Out
rassoc left-assoc = s "left"
rassoc non-assoc = s "non"
rassoc right-assoc = s "right"
rdefn (data-cons d q) = node "data-cons" (sp (qn d) ◇ sp (qty q))
rdefn (data-type pars cs) = node "data" (sp (num pars) ◇ rnames cs)
rdefn (function cs) = node "function" (rclauses cs)
rdefn (record-type c fs) = node "record" (sp (qn c) ◇ rfields fs)
rdefn : Definition → Out
rdefn axiom = s "(axiom)"
rdefn prim-fun = s "(prim)"
rel : Relevance → Out
rel irrelevant = s "i"
rel relevant = s "r"
rfields (arg i n ∷ fs) = sp (node "field" (sp (ainfo i) ◇ sp (qn n))) ◇ rfields fs
rfields : List (Arg Name) → Out
rfields [] = ε
rfixity (fixity a (related x)) = node "fixity" (sp (rassoc a) ◇ sp (str (primShowFloat x)))
rfixity (fixity a unrelated) = node "fixity" (sp (rassoc a) ◇ sp (s "unrelated"))
rfixity : Fixity → Out
rlit (char c) = node "char" (sp (s (primShowChar c)))
rlit (float x) = node "float" (sp (str (primShowFloat x)))
rlit (meta x) = node "lmeta" (sp (str (primShowMeta x)))
rlit (name x) = node "qname" (sp (qn x))
rlit (nat n) = node "nat" (sp (num n))
rlit (string x) = node "string" (sp (str x))
rlit (word64 n) = node "w64" (sp (num (primWord64ToNat n)))
rlit : Literal → Out
rnames (n ∷ ns) = sp (qn n) ◇ rnames ns
rnames : List Name → Out
rnames [] = ε
rprincipal (function _) n =
rprincipal : Definition → Name → TC Out
rprincipal _ _ = returnTC ε
s : String → Out
s x k = x ∷ k
sp : Out → Out
sp o = s " " ◇ o
str : String → Out
str x = s (primShowString x)
unseen : NameSet → List Name → List Name
unseen seen (x ∷ xs) with member x seen
unseen seen [] = []
vis : Visibility → Out
vis hidden = s "h"
vis instance′ = s "i"
vis visible = s "v"
walk (n ∷ ns) seen k with member n seen
walk : List Name → NameSet → Nat → TC Nat
walk [] seen k = returnTC k
walkIn : List Nat → List Name → NameSet → Nat → TC Nat
walkIn own (n ∷ ns) seen k with member n seen
walkIn own [] seen k = returnTC k
{-# TERMINATING #-}
{-# TERMINATING #-}
{-# TERMINATING #-}
ε : Out
ε k = k
