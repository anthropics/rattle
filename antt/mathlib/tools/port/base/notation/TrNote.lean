-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts follow Lean, Mathlib or other projects, whose authors NOTICE.md names.

import Mathlib
/-! The notation of the readable layer (src/note.rs reads this text and TrNote.dump; tables.sh makes the dump).
note NAME "MAIN FORM FIXITY FLAGS" x y := term     an abbrev MAIN with the explicit arguments x y; where the term stands, MAIN is written.
  FORM: for a proposition, MAIN is its code and FORM its type; else -. FIXITY: l70, r80, n50 or -.
  FLAGS: @MODULE (base has it there: no slot), num=x (only if x is made of numerals), lit=x (only if x is a numeral), also (a further pattern of MAIN),
  head=x,C,D (only if x begins with C or D), late=x (x is implicit, and is written behind the first argument, whose type names it),
  var=x (only if x is a variable), levels (only at the levels of the row), wrap=x,y (a category that is no variable is written ⌜ C ⌝),
  pattern (a constructor: it serves in patterns too), soft (the instance alone decides, the types may be spelled otherwise), cat (only where a category is written), shown (only where the instance has to be written), el (FORM is El of the code), twin=C and alone=C (where C is, or is not, one of antt's own), first (before all other rows), novar=x (x is no variable), never (a lemma under an operator's name; nothing is matched), keep (instances keep the names of their holes).
rule NAME "FLAGS" := lhs ⇒ rhs                     lhs is written as rhs; FLAGS: -, checked (only where the type is known), after (its last argument is in notation), lit=x.
Holes ?x are the variables; what Lean leaves open becomes an implicit or instance binder. The first row that fits is taken. -/
open Lean Elab Command Term Meta
namespace TrMeta
partial def order (ms : Array MVarId) (xs : Array MVarId) : MetaM (Array MVarId) := do
  let deps (m : MVarId) : MetaM (Array MVarId) := do getMVars (← instantiateMVars (← m.getType))
  let mut out : Array MVarId := #[]
  let mut rest := ms.filter (!xs.contains ·)
  let mut ex := xs.toList
  for _ in [0:ms.size + 2] do
    let mut more := true
    while more do
      more := false
      for m in rest do
        if !out.contains m && (← deps m).all out.contains then out := out.push m; more := true
    match ex with
    | x :: r => unless (← deps x).all out.contains do throwError "the type of an argument names a later one"
                out := out.push x; ex := r
    | [] => pure ()
  unless out.size == ms.size do throwError "no order"
  return out
partial def close (es : Array Expr) : MetaM (Array MVarId) := do
  let mut out : Array MVarId := #[]
  let mut todo : List MVarId := []
  for e in es do todo := todo ++ (← getMVars (← instantiateMVars e)).toList
  while !todo.isEmpty do
    let m := todo.head!; todo := todo.tail!
    if out.contains m then continue
    out := out.push m
    todo := todo ++ (← getMVars (← instantiateMVars (← m.getType))).toList
  return out
def finish (n : Name) (xs : Array Name) (ty val : Expr) (thm : Bool) (keep := true) : TermElabM Unit := do
  let ms ← close #[val, ty]
  let ex ← xs.mapM fun x => do
    let some m ← ms.findM? (fun m => return (← m.getDecl).userName == x) | throwError "no hole {x}"
    pure m
  let ms ← order ms ex
  let names := (← get).mvarArgNames
  let mut info : Array (Name × BinderInfo) := #[]
  let mut rigid : Array MVarId := #[]
  for m in ex do
    let t ← instantiateMVars (← m.getType)
    let t ← whnfR t
    if let .const c _ := t.getAppFn then if isStructure (← getEnv) c && !isClass (← getEnv) c || isClass (← getEnv) c then
      for a in t.getAppArgs do if let .mvar x := a then rigid := rigid.push x
  for m in ms do
    let d ← m.getDecl
    let cls := (← isClass? (← instantiateMVars d.type)).isSome
    let mut nm := if d.userName.isAnonymous || d.userName.hasMacroScopes || !d.userName.isAtomic then (names.get? m).getD `x else d.userName
    if nm.hasMacroScopes || nm == `self || nm.isAnonymous then nm := if cls then `inst else nm.eraseMacroScopes
    if !keep && cls && !ex.contains m && !rigid.contains m then nm := `inst
    if nm != `inst then while info.any (·.1 == nm) do nm := nm.appendAfter "'"
    info := info.push (nm, if ex.contains m then .default else if cls && !rigid.contains m then .instImplicit else .implicit)
  let go (e : Expr) (lam : Bool) : MetaM Expr := do
    let mut r ← instantiateMVars e
    let mut i := ms.size
    while i > 0 do
      i := i - 1
      let t ← instantiateMVars (← ms[i]!.getType)
      let b := r.abstract #[.mvar ms[i]!]
      r := if lam then .lam info[i]!.1 t b info[i]!.2 else .forallE info[i]!.1 t b info[i]!.2
    return r
  let ty ← levelMVarToParam (← go ty false)
  let val ← levelMVarToParam (← go val true)
  let ty ← instantiateMVars ty; let val ← instantiateMVars val
  let ls := (collectLevelParams (collectLevelParams {} ty) val).params.toList
  if thm then addDecl (.thmDecl { name := n, levelParams := ls, type := ty, value := val })
  else
    addDecl (.defnDecl { name := n, levelParams := ls, type := ty, value := val, hints := .abbrev, safety := .safe })
    setReducibleAttribute n
  (do modify fun s => { s with syntheticMVars := {}, pendingMVars := [], mvarErrorInfos := {} } : TermElabM Unit)
/-- The application of a bundled map takes the instance that fits the map's type. -/
partial def funLike (e : Expr) : MetaM Unit := do
  for m in ← close #[e] do
    let t ← instantiateMVars (← m.getType)
    unless (t.isAppOf ``DFunLike || t.isAppOf ``EquivLike) && t.getAppArgs[0]!.getAppFn.isConst && (← m.getDecl).userName.isAnonymous do continue
    let cs := (← SynthInstance.getInstances t).map (·.val)
    for c in cs.reverse.filter (!·.isConstOf ``EquivLike.toFunLike) ++ cs.filter (·.isConstOf ``EquivLike.toFunLike) do
      let (xs, _, r) ← forallMetaTelescopeReducing (← inferType c)
      if ← isDefEq r t then m.assign (mkAppN c xs); return ← funLike e
def term (t : Syntax) : TermElabM Expr := do
  let e ← withoutErrToSorry (elabTerm t none)
  synthesizeSyntheticMVars (postpone := .yes)
  funLike e
  return (← instantiateMVars e).headBeta.replace fun x => if x.isAppOfArity ``inferInstance 2 && !x.hasExprMVar then some x.appArg! else none
syntax "note " ident str (ppSpace ident)* " := " term : command
syntax "rule " ident str " := " term " ⇒ " term : command
elab_rules : command
| `(note $n $s:str $xs* := $t) => liftTermElabM do
  let e ← term t
  let ty ← Core.betaReduce (← instantiateMVars (← inferType e))
  let e := if e.isAppOfArity ``id 2 then e.appArg! else e
  finish (`TrNote ++ n.getId) (xs.map (·.getId)) ty e (← isProp ty) (s.getString.contains '@' || s.getString.endsWith "keep")
| `(rule $n $_:str := $a ⇒ $b) => liftTermElabM do
  let a ← term a
  let b ← term b
  unless ← isDefEq (← inferType a) (← inferType b) do throwError "other types"
  synthesizeSyntheticMVars (postpone := .yes)
  discard <| isDefEq a b
  finish (`TrRw ++ n.getId) #[] (← mkEq a b) (← mkEqRefl a) true
end TrMeta
open TrMeta
set_option autoImplicit false
set_option linter.unusedVariables false

/-! Logic -/
note imp "◌→ᵖ◌ - r25 @ml.Base.Logic" p q := ((?p : Prop) → (?q : Prop))
note all "∀ᵖ - - @ml.Base.Logic" p := (fun q : ?α → Prop => ∀ x, q x) ?p
note ex "∃ᵖ - - @ml.Base.Logic" p := @Exists ?α ?p
note ne "◌≢ᵖ◌ ◌≢◌ n50/n4 @ml.Base.Logic/std.Logic" a b := @Ne ?A ?a ?b
note ne' "◌≢ᵖ◌ - n50 @ml.Base.Logic also" a b := ¬ @Eq ?A ?a ?b
note eq "◌≡ᵖ◌ ◌≡◌ n50/n4 @ml.Base.Logic/std.Path" a b := @Eq ?A ?a ?b
note and "◌∧ᵖ◌ - r35 @ml.Base.Logic" p q := And ?p ?q
note or "◌∨ᵖ◌ - r30 @ml.Base.Logic" p q := Or ?p ?q
note iff "◌↔ᵖ◌ - n20 @ml.Base.Logic" p q := Iff ?p ?q
note nmem "◌∉ᵖ◌ ◌∉◌ n50 @ml.Base.Notation" a s := ¬ @Membership.mem ?α ?γ ?i ?s ?a
note not "¬ᵖ◌ - n40 @ml.Base.Logic" p := Not ?p
note tru "⊤ᵖ - - @ml.Base.Logic" := True
note fals "⊥ᵖ - - @ml.Base.Logic" := False
note mem "◌∈ᵖ◌ ◌∈◌ n50 @ml.Base.Notation" a s := @Membership.mem ?α ?γ ?i ?s ?a
note nonempty "Nonemptyᵖ Nonempty - @ml.Base.Logic el" α := Nonempty ?α
note acc "Accᵖ Acc - @ml.Base.Primitives el" r x := @Acc ?α ?r ?x
note heq' "◌≍ᵖ◌ ◌≍◌ n50/n4 el" a b := (fun (α β : Sort _) (a : α) (b : β) => HEq a b) ?α ?β ?a ?b
note cite "ifᶜ◌then◌else◌ - r0" c t e := @ite ?α ?c (Classical.propDecidable ?c) ?t ?e
note cdite "diteᶜ - -" c t e := @dite ?α ?c (Classical.propDecidable ?c) ?t ?e
rule cite "-" := @ite ?α ?c (Classical.dec ?c) ?t ?e ⇒ @TrNote.cite ?α ?c ?t ?e
rule cdite "-" := @dite ?α ?c (Classical.dec ?c) ?t ?e ⇒ @TrNote.cdite ?α ?c ?t ?e
rule citeE "soft" := @ite ?α (@Eq ?β ?a ?b) (Classical.decEq ?β ?a ?b) ?t ?e ⇒ @TrNote.cite ?α (@Eq ?β ?a ?b) ?t ?e
note ite "if◌then◌else◌ - r0" c t e := @ite ?α ?c ?h ?t ?e
note cdeq "classical_eq - -" := (fun (α : Sort _) => @id (DecidableEq α) fun a b => Classical.propDecidable (a = b)) ?α
note cdrel "classical_rel - -" := (fun (α : Sort _) (β : Sort _) (r : α → β → Prop) => @id (DecidableRel r) fun a b => Classical.propDecidable (r a b)) ?α ?β ?r
note cdpred "classical_pred - -" := (fun (α : Sort _) (p : α → Prop) => @id (DecidablePred p) fun a => Classical.propDecidable (p a)) ?α ?p
note cdec "classical - -" := Classical.propDecidable ?p
rule cdec "-" := Classical.dec ?p ⇒ @TrNote.cdec ?p
rule cdeq "-" := Classical.decEq ?α ⇒ @TrNote.cdeq ?α
rule cdpred "-" := Classical.decPred ?p ⇒ @TrNote.cdpred _ ?p
rule cdrel "-" := Classical.decRel ?p ⇒ @TrNote.cdrel _ _ ?p
note exu "∃!ᵖ ∃! -" p := @ExistsUnique ?α ?p
rule id "-" := @id ?α ?a ⇒ ?a
rule inf "-" := @inferInstance ?α ?i ⇒ ?i
rule infas "-" := @_root_.inferInstanceAs ?α ?i ⇒ ?i

/-! Arithmetic -/
note castZ "↑ℤ◌ - r1000" n := @Nat.cast Int instNatCastInt ?n
note cast "ℕ↑ - -" n := @Nat.cast ?R ?i ?n
note num "#◌ - n1000" n := @Nat.cast ?R ?i ?n
note zeroR "𝟘ℝ - -" := @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)
note oneR "𝟙ℝ - -" := @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)
note zeroC "𝟘ℂ - -" := @OfNat.ofNat Complex (nat_lit 0) (@Zero.toOfNat0 Complex Complex.instZero)
note oneC "𝟙ℂ - -" := @OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne)
note zobj "𝟘ᶜ - - wrap=𝒞" 𝒞 := @OfNat.ofNat ?C (nat_lit 0) (@Zero.toOfNat0 ?C (@CategoryTheory.Limits.HasZeroObject.zero' ?C ?𝒞 ?h))
note zero "𝟘 - - @ml.Base.Notation" := @OfNat.ofNat ?α (nat_lit 0) (@Zero.toOfNat0 ?α ?i)
note zero' "𝟘 - - @ml.Base.Notation also" := @Zero.zero ?α ?i
note one "𝟙 - - @ml.Base.Notation" := @OfNat.ofNat ?α (nat_lit 1) (@One.toOfNat1 ?α ?i)
note one' "𝟙 - - @ml.Base.Notation also" := @One.one ?α ?i
rule zeroR "checked" := @OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero) ⇒ @TrNote.zero Real Real.instZero
rule oneR "checked" := @OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne) ⇒ @TrNote.one Real Real.instOne
rule zeroC "checked" := @OfNat.ofNat Complex (nat_lit 0) (@Zero.toOfNat0 Complex Complex.instZero) ⇒ @TrNote.zero Complex Complex.instZero
rule oneC "checked" := @OfNat.ofNat Complex (nat_lit 1) (@One.toOfNat1 Complex Complex.instOne) ⇒ @TrNote.one Complex Complex.instOne
rule nat "lit=n" := @OfNat.ofNat Nat ?n (instOfNatNat ?n) ⇒ ?n
note numR "ℝ# - -" n := @Nat.cast Real Real.instNatCast ?n
rule numR "-" := @OfNat.ofNat Real ?n (@instOfNatAtLeastTwo Real ?n Real.instNatCast ?h) ⇒ TrNote.numR ?n
rule numR' "checked" := @OfNat.ofNat Real ?n (@instOfNatAtLeastTwo Real ?n Real.instNatCast ?h) ⇒ @TrNote.num Real Real.instNatCast ?n
note numC "ℂ# - -" n := @Nat.cast Complex Complex.instNatCast ?n
rule numC "-" := @OfNat.ofNat Complex ?n (@instOfNatAtLeastTwo Complex ?n Complex.instNatCast ?h) ⇒ TrNote.numC ?n
rule numC' "checked" := @OfNat.ofNat Complex ?n (@instOfNatAtLeastTwo Complex ?n Complex.instNatCast ?h) ⇒ @TrNote.num Complex Complex.instNatCast ?n
note numN "ℝ≥0# - -" n := @Nat.cast NNReal (inferInstance : NatCast NNReal) ?n
rule numN "-" := @OfNat.ofNat NNReal ?n (@instOfNatAtLeastTwo NNReal ?n (inferInstance : NatCast NNReal) ?h) ⇒ TrNote.numN ?n
rule numN' "checked" := @OfNat.ofNat NNReal ?n (@instOfNatAtLeastTwo NNReal ?n (inferInstance : NatCast NNReal) ?h) ⇒ @TrNote.num NNReal (inferInstance : NatCast NNReal) ?n
note numE "ℝ≥0∞# - -" n := @Nat.cast ENNReal (inferInstance : NatCast ENNReal) ?n
rule numE "-" := @OfNat.ofNat ENNReal ?n (@instOfNatAtLeastTwo ENNReal ?n (inferInstance : NatCast ENNReal) ?h) ⇒ TrNote.numE ?n
rule numE' "checked" := @OfNat.ofNat ENNReal ?n (@instOfNatAtLeastTwo ENNReal ?n (inferInstance : NatCast ENNReal) ?h) ⇒ @TrNote.num ENNReal (inferInstance : NatCast ENNReal) ?n
note numT "#⟨◌⟩ - -" R n := @Nat.cast ?R ?i ?n
rule numT "-" := @OfNat.ofNat ?R ?n (@instOfNatAtLeastTwo ?R ?n ?i ?h) ⇒ @TrNote.numT ?R ?i ?n
rule numT' "checked" := @OfNat.ofNat ?R ?n (@instOfNatAtLeastTwo ?R ?n ?i ?h) ⇒ @TrNote.num ?R ?i ?n
rule num "-" := @OfNat.ofNat ?R ?n (@instOfNatAtLeastTwo ?R ?n ?i ?h) ⇒ @TrNote.num ?R ?i ?n
note numZ "ℤ# - -" n := @Nat.cast Int instNatCastInt ?n
rule numZ "-" := @OfNat.ofNat Int ?n (@instOfNat ?n) ⇒ TrNote.numZ ?n
rule numZ' "checked" := @OfNat.ofNat Int ?n (@instOfNat ?n) ⇒ @TrNote.num Int instNatCastInt ?n
note numQ "ℚ# - -" n := @Nat.cast Rat Rat.instNatCast ?n
rule numQ "-" := @OfNat.ofNat Rat ?n (@Rat.instOfNat ?n) ⇒ TrNote.numQ ?n
rule numQ' "checked" := @OfNat.ofNat Rat ?n (@Rat.instOfNat ?n) ⇒ @TrNote.num Rat Rat.instNatCast ?n
note negnum "-#◌ - n1000 lit=n" n := @Neg.neg ?R ?i (@Nat.cast ?R ?j ?n)
rule negnum "after" := @Neg.neg ?R ?i (@TrNote.num ?R ?j ?n) ⇒ @TrNote.negnum ?R ?i ?j ?n
note lit "#' - - @ml.Base.Notation" n := @OfNat.ofNat ?α ?n ?i
note pown "◌^ₙ◌ - r80 @ml.Base.Notation num=n" x n := @HPow.hPow ?α Nat ?α (@instHPow ?α Nat ?i) ?x ?n
note powz "◌^ℤ◌ - r80 num=n" x n := @HPow.hPow ?α Int ?α (@instHPow ?α Int ?i) ?x ?n
note powr "◌^ℝ◌ - r80 num=n" x n := @HPow.hPow ?α Real ?α (@instHPow ?α Real ?i) ?x ?n
note powc "◌^ℂ◌ - r80 num=n" x n := @HPow.hPow ?α Complex ?α (@instHPow ?α Complex ?i) ?x ?n
note pow "◌^◌ - r80 @ml.Base.Notation" x n := @HPow.hPow ?α ?β ?α (@instHPow ?α ?β ?i) ?x ?n
note pow' "◌^◌ - r80 @ml.Base.Notation also" x n := @Pow.pow ?α ?β ?i ?x ?n
note rsmul "◌<•◌ - l73" m r := HSMul.hSMul (self := instHSMul) (MulOpposite.op ?r) ?m
note smulz "◌•ℤ◌ - r73 num=n" n x := @HSMul.hSMul Int ?α ?α (@instHSMul Int ?α ?i) ?n ?x
note smulr "◌•ℝ◌ - r73 num=n" n x := @HSMul.hSMul Real ?α ?α (@instHSMul Real ?α ?i) ?n ?x
note smulc "◌•ℂ◌ - r73 num=n" n x := @HSMul.hSMul Complex ?α ?α (@instHSMul Complex ?α ?i) ?n ?x
note smul "◌•◌ - r73 @ml.Base.Notation" a b := @HSMul.hSMul ?M ?α ?α (@instHSMul ?M ?α ?i) ?a ?b
note smul' "◌•◌ - r73 @ml.Base.Notation also" a b := @SMul.smul ?M ?α ?i ?a ?b
note vadd "◌+ᵥ◌ - r65 @ml.Base.Notation" a b := @HVAdd.hVAdd ?G ?P ?P (@instHVAdd ?G ?P ?i) ?a ?b
note vadd' "◌+ᵥ◌ - r65 @ml.Base.Notation also" a b := @VAdd.vadd ?G ?P ?i ?a ?b
note add "◌+◌ - l65 @ml.Base.Notation" a b := @HAdd.hAdd ?α ?α ?α (@instHAdd ?α ?i) ?a ?b
note add' "◌+◌ - l65 @ml.Base.Notation also" a b := @Add.add ?α ?i ?a ?b
note mul "◌*◌ - l70 @ml.Base.Notation" a b := @HMul.hMul ?α ?α ?α (@instHMul ?α ?i) ?a ?b
note mul' "◌*◌ - l70 @ml.Base.Notation also" a b := @Mul.mul ?α ?i ?a ?b
note sub "◌-◌ - l65 @ml.Base.Notation" a b := @HSub.hSub ?α ?α ?α (@instHSub ?α ?i) ?a ?b
note sub' "◌-◌ - l65 @ml.Base.Notation also" a b := @Sub.sub ?α ?i ?a ?b
note div "◌/◌ - l70 @ml.Base.Notation" a b := @HDiv.hDiv ?α ?α ?α (@instHDiv ?α ?i) ?a ?b
note div' "◌/◌ - l70 @ml.Base.Notation also" a b := @Div.div ?α ?i ?a ?b
note mod "◌%◌ - l70 @ml.Base.Notation" a b := @HMod.hMod ?α ?α ?α (@instHMod ?α ?i) ?a ?b
note mod' "◌%◌ - l70 @ml.Base.Notation also" a b := @Mod.mod ?α ?i ?a ?b
note append "◌++◌ - l65 @ml.Base.Notation" a b := @HAppend.hAppend ?α ?α ?α (@instHAppendOfAppend ?α ?i) ?a ?b
note append' "◌++◌ - l65 @ml.Base.Notation also" a b := @Append.append ?α ?i ?a ?b
note neg "-◌ - n75 @ml.Base.Notation" a := @Neg.neg ?α ?i ?a
note inv "◌⁻¹ - n95 @ml.Base.Notation" a := @Inv.inv ?α ?i ?a
note union "◌∪◌ - l65 @ml.Base.Notation" a b := @Union.union ?α ?i ?a ?b
note inter "◌∩◌ - l70 @ml.Base.Notation" a b := @Inter.inter ?α ?i ?a ?b
note sdiff "◌∖◌ - n70 @ml.Base.Notation" a b := @SDiff.sdiff ?α ?i ?a ?b
note empty "∅ - - @ml.Base.Notation" := @EmptyCollection.emptyCollection ?α ?i
note maxN "max - - @ml.Base.Notation head=α,Nat,Int,Rat,Real,NNReal,Fin,Cardinal,Ordinal" a b := @Max.max ?α ?i ?a ?b
note minN "min - - @ml.Base.Notation head=α,Nat,Int,Rat,Real,NNReal,Fin,Cardinal,Ordinal" a b := @Min.min ?α ?i ?a ?b
rule maxL "-" := @Max.max ?α (@LinearOrder.toMax ?α ?i) ⇒ @TrNote.maxN ?α (@LinearOrder.toMax ?α ?i)
rule minL "-" := @Min.min ?α (@LinearOrder.toMin ?α ?i) ⇒ @TrNote.minN ?α (@LinearOrder.toMin ?α ?i)
note land "◌&&&◌ - l60" a b := @HAnd.hAnd ?α ?α ?α (@instHAndOfAndOp ?α ?i) ?a ?b
note lor "◌|||◌ - l55" a b := @HOr.hOr ?α ?α ?α (@instHOrOfOrOp ?α ?i) ?a ?b
note lxor "◌^^^◌ - l58" a b := @HXor.hXor ?α ?α ?α (@instHXorOfXorOp ?α ?i) ?a ?b
note shl "◌<<<◌ - l75" a b := @HShiftLeft.hShiftLeft ?α ?α ?α (@instHShiftLeftOfShiftLeft ?α ?i) ?a ?b
note shr "◌>>>◌ - l75" a b := @HShiftRight.hShiftRight ?α ?α ?α (@instHShiftRightOfShiftRight ?α ?i) ?a ?b
note nth "◌⟬◌⟭'◌ - l1024 soft" l i h := @GetElem.getElem (List ?α) Nat ?α _ List.instGetElemNatLtLength ?l ?i ?h
note nth? "◌⟬◌⟭? - l1024 soft" l i := @GetElem?.getElem? (List ?α) Nat ?α _ List.instGetElem?NatLtLength ?l ?i
note anth "◌⟬◌⟭ᵃ'◌ - l1024 soft" a i h := @GetElem.getElem (Array ?α) Nat ?α _ Array.instGetElemNatLtSize ?a ?i ?h
note anth? "◌⟬◌⟭ᵃ? - l1024 soft" a i := @GetElem?.getElem? (Array ?α) Nat ?α _ Array.instGetElem?NatLtSize ?a ?i
note beq "◌==◌ - n50" a b := @BEq.beq ?α ?i ?a ?b
note band "◌&&◌ - l35 alone=Bool.and" a b := Bool.and ?a ?b
note band' "◌&&◌ - l35 @std.Bool twin=Bool.and" a b := Bool.and ?a ?b
note bor "◌||◌ - l30 alone=Bool.or" a b := Bool.or ?a ?b
note bor' "◌||◌ - l30 @std.Bool twin=Bool.or" a b := Bool.or ?a ?b
note sup "◌⊔◌ - l68 @ml.Base.Notation" a b := @Max.max ?α ?i ?a ?b
note inf "◌⊓◌ - l69 @ml.Base.Notation" a b := @Min.min ?α ?i ?a ?b
note natCast "nat_cast - - @ml.Base.Notation" a := @NatCast.natCast ?α ?i ?a
note intCast "int_cast - - @ml.Base.Notation" a := @IntCast.intCast ?α ?i ?a
note setLit6 "｛◌，◌，◌，◌，◌，◌｝ˢ - - soft" a b c d e f := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Insert.insert ?α (Set ?α) Set.instInsert ?c (@Insert.insert ?α (Set ?α) Set.instInsert ?d (@Insert.insert ?α (Set ?α) Set.instInsert ?e (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?f)))))
note setLit5 "｛◌，◌，◌，◌，◌｝ˢ - - soft" a b c d e := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Insert.insert ?α (Set ?α) Set.instInsert ?c (@Insert.insert ?α (Set ?α) Set.instInsert ?d (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?e))))
note finLit6 "｛◌，◌，◌，◌，◌，◌｝ᶠ - - soft" a b c d e f := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?c (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?d (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?e (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?f)))))
note finLit5 "｛◌，◌，◌，◌，◌｝ᶠ - - soft" a b c d e := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?c (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?d (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?e))))
note setLit4 "｛◌，◌，◌，◌｝ˢ - - soft" a b c d := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Insert.insert ?α (Set ?α) Set.instInsert ?c (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?d)))
note setLit3 "｛◌，◌，◌｝ˢ - - soft" a b c := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Insert.insert ?α (Set ?α) Set.instInsert ?b (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?c))
note setLit2 "｛◌，◌｝ˢ - - soft" a b := @Insert.insert ?α (Set ?α) Set.instInsert ?a (@Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?b)
note finLit4 "｛◌，◌，◌，◌｝ᶠ - - soft" a b c d := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?c (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?d)))
note finLit3 "｛◌，◌，◌｝ᶠ - - soft" a b c := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?b (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?c))
note finLit2 "｛◌，◌｝ᶠ - - soft" a b := @Insert.insert ?α (Finset ?α) (@Finset.instInsert ?α ?i) ?a (@Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?b)
note insert "insert - - @ml.Base.Notation" a s := @Insert.insert ?α ?γ ?i ?a ?s
note singleS "｛◌｝ˢ - - soft" a := @Singleton.singleton ?α (Set ?α) Set.instSingletonSet ?a
note singleF "｛◌｝ᶠ - - soft" a := @Singleton.singleton ?α (Finset ?α) Finset.instSingleton ?a
note single "｛◌｝ - - @ml.Base.Notation" a := @Singleton.singleton ?α ?β ?i ?a

/-! Types, constants and casts -/
note real "ℝ - -" := Real
note complex "ℂ - -" := Complex
note rat "ℚ - -" := Rat
note nnreal "ℝ≥0 - -" := NNReal
note ennreal "ℝ≥0∞ - -" := ENNReal
note enat "ℕ∞ - -" := ENat
note nnrat "ℚ≥0 - -" := NNRat
note pnat "ℕ+ - -" := PNat
note uhp "ℍ - -" := UpperHalfPlane
note pi "π - -" := Real.pi
note infty "∞ - -" := (⊤ : ENNReal)
note top "⊤ - -" := @Top.top ?α ?i
note bot "⊥ₒ - -" := @Bot.bot ?α ?i
note nil "[] - - pattern alone=List" := @List.nil ?α
note nil' "[] - - @std.List pattern twin=List" := @List.nil ?α
note vnil "[]ᵥ - -" := @Matrix.vecEmpty ?α
note castz "ℤ↑ - -" a := @Int.cast ?R ?i ?a
note castq "ℚ↑ - -" a := @Rat.cast ?R ?i ?a
note castnq "ℚ≥0↑ - -" a := @NNRat.cast ?R ?i ?a
note ofReal_p "↑ℂ◌ - r1000" x := Complex.ofReal ?x
note toReal_p "↑ℝ◌ - r1000" x := NNReal.toReal ?x
note ofNNReal_p "↑ℝ≥0∞◌ - r1000" x := ENNReal.ofNNReal ?x
note rclike "ℝ↑ - -" x := @RCLike.ofReal ?K ?i ?x
note units "◌ˣ - l1024" α := @Units ?α ?i
note opp "◌ᵒᵖ - l1024" α := Opposite ?α
note mop "◌ᵐᵒᵖ - l1024" α := MulOpposite ?α
note aop "◌ᵃᵒᵖ - l1024" α := AddOpposite ?α
note dual "◌ᵒᵈ - l1024" α := OrderDual ?α
note poly "◌[X] - l1024" R := @Polynomial ?R ?i
note pser "◌⟦X⟧ - l1024" R := PowerSeries ?R
note ratf "◌⟮X⟯ - l1024" K := @RatFunc ?K ?i
note nzd "◌⁰ - l1024" M := @nonZeroDivisors ?M ?i
note wzm "◌ᵐ⁰ - l1024" α := WithZero (Multiplicative ?α)
note compl "◌ᶜ - l1024" a := @Compl.compl ?α ?i ?a
note transp "◌ᵀ - l1024" M := Matrix.transpose ?M
note conjT "◌ᴴ - l1024" M := Matrix.conjTranspose ?M
note orth "◌ᗮ - l1024" K := Submodule.orthogonal ?K
note fact "◌! - l1024" n := Nat.factorial ?n
note norm "‖◌‖ - -" x := @Norm.norm ?E ?i ?x
note nnnorm "‖◌‖₊ - -" x := @NNNorm.nnnorm ?E ?i ?x
note enorm "‖◌‖ₑ - -" x := @ENorm.enorm ?E ?i ?x
note abs "∣◌∣ - -" a := abs ?a
note floor "⌊◌⌋ - -" a := Int.floor ?a
note ceil "⌈◌⌉ - -" a := Int.ceil ?a
note nfloor "⌊◌⌋₊ - -" a := Nat.floor ?a
note nceil "⌈◌⌉₊ - -" a := Nat.ceil ?a
note padic "ℚ_⟨◌⟩ - -" p := @Padic ?p ?i
note padicInt "ℤ_⟨◌⟩ - -" p := @PadicInt ?p ?i
note padicC "ℂ_⟨◌⟩ - -" p := @PadicComplex ?p ?i
note integers_p "𝓞◌ - r1000" K := @NumberField.RingOfIntegers ?K ?i
note sqrt_p "√◌ - r1000" x := Real.sqrt ?x
note invOf' "⅟◌ - r1000" a := @Invertible.invOf ?α ?i ?j ?a ?k
note conj "conj - -" R := @starRingEnd ?R ?i ?j
note setOf "set_of - -" p := @Set.ofPred ?α ?p
note sUnion_p "⋃₀◌ - r1000" S := Set.sUnion ?S
note sInter_p "⋂₀◌ - r1000" S := Set.sInter ?S
note nhdsNE_p "𝓝≠◌ - r1000" x := nhdsWithin ?x (Compl.compl (Singleton.singleton ?x : Set _))
note nhdsGT_p "𝓝>◌ - r1000" x := nhdsWithin ?x (Set.Ioi ?x)
note nhdsGE_p "𝓝≥◌ - r1000" x := nhdsWithin ?x (Set.Ici ?x)
note nhdsLT_p "𝓝<◌ - r1000" x := nhdsWithin ?x (Set.Iio ?x)
note nhdsLE_p "𝓝≤◌ - r1000" x := nhdsWithin ?x (Set.Iic ?x)
note nhds_p "𝓝◌ - r1000" x := nhds ?x
note nhdsSet_p "𝓝ˢ◌ - r1000" s := nhdsSet ?s
note principal_p "𝓟◌ - r1000" s := Filter.principal ?s
note uniformity_p "𝓤◌ - r1000" α := @uniformity ?α ?i
note nhdsW "𝓝⟨◌⟩ - -" s x := nhdsWithin ?x ?s
note iter "◌^⟨◌⟩ - l1024" f n := Nat.iterate ?f ?n
note gl "GL - -" n R := @Matrix.GeneralLinearGroup ?n ?R ?i ?j ?k
note sl' "SL - -" n R := @Matrix.SpecialLinearGroup ?n ?i ?j ?R ?k

/-! Maps -/
note pair "（◌，◌） - -" a b := @Prod.mk ?α ?β ?a ?b
note smk "⟮◌，◌⟯ - -" a h := @Subtype.mk ?α ?p ?a ?h
note bracket "⁅◌，◌⁆ - -" a b := @Bracket.bracket ?L ?M ?i ?a ?b
note affine "⟦◌⟧ᵃ - -" f := @DFunLike.coe (AffineMap ?k ?P ?Q) _ _ (AffineMap.instFunLike ?k ?P ?Q) ?f
note onb "⟦◌⟧ᵒ - -" b := @DFunLike.coe (OrthonormalBasis ?ι ?𝕜 ?E) _ _ OrthonormalBasis.instFunLike ?b
note aefun "⟦◌⟧ᵐ - -" f := MeasureTheory.AEEqFun.cast ?f
note ophfun "⟦◌⟧ʰ - -" e := OpenPartialHomeomorph.toFun' ?e
note wtop_p "↑⊤◌ - r1000" a := @WithTop.some ?α ?a
note wbot_p "↑⊥◌ - r1000" a := @WithBot.some ?α ?a
note basis "⟦◌⟧ᵇ - -" b := @DFunLike.coe (@Module.Basis ?ι ?R ?M ?i ?j ?k) _ _ Module.Basis.instFunLike ?b
note rep "⟦◌⟧ʳ - - soft" ρ g v := @DFunLike.coe (LinearMap (RingHom.id ?k) ?V ?V) _ _ LinearMap.instFunLike (@DFunLike.coe (MonoidHom ?G (LinearMap (RingHom.id ?k) ?V ?V)) _ _ (@MonoidHom.instFunLike ?G _ ?i ?j) ?ρ ?g) ?v
note bilin "⟦◌⟧₂ - - soft" B x y := @DFunLike.coe (LinearMap ?σ₂ ?N ?P) _ _ LinearMap.instFunLike (@DFunLike.coe (LinearMap ?σ₁ ?M (LinearMap ?σ₂ ?N ?P)) _ _ LinearMap.instFunLike ?B ?x) ?y
note polyC_p "𝐂◌ - r1000" a := @DFunLike.coe (RingHom ?R (Polynomial ?R)) _ _ RingHom.instFunLike (@Polynomial.C ?R ?i) ?a
note polyX "𝐗 - -" := @Polynomial.X ?R ?i
note app "⟦◌⟧⟨◌⟩ - - var=i" f i := @DFunLike.coe ?F ?α ?β ?i ?f
note appE "⟦◌⟧ᵉ⟨◌⟩ - - var=i" f i := (fun (F : Sort _) (α : Sort _) (β : Sort _) (i : EquivLike F α β) (f : F) => @DFunLike.coe F α (fun _ => β) (@EquivLike.toFunLike F α β i) f) ?F ?α ?β ?i ?f
note setc "⟦◌⟧ˢ⟨◌⟩ - - var=i" s i := @SetLike.coe ?A ?B ?i ?s
note comp "◌∘◌ - r90" f g := Function.comp ?f ?g
note sum "◌⊕◌ - r30 alone=Sum" α β := Sum ?α ?β
note sum' "◌⊎◌ - r1 @std.Logic twin=Sum" α β := Sum ?α ?β
note equiv "◌≃◌ - n25 alone=Equiv" α β := Equiv ?α ?β
note equiv' "◌≃◌ - n0 @std.Equiv twin=Equiv" α β := Equiv ?α ?β
note emb "◌↪◌ - n0" α β := Function.Embedding ?α ?β
note ringHom "◌→+*◌ - r0" α β := RingHom ?α ?β
note monoidHom "◌→*◌ - r0" M N := MonoidHom ?M ?N
note addMonoidHom "◌→+◌ - r0" M N := AddMonoidHom ?M ?N
note mwzHom "◌→*₀◌ - r0" α β := MonoidWithZeroHom ?α ?β
note mulHom "◌→ₙ*◌ - r0" M N := MulHom ?M ?N
note addHom "◌→ₙ+◌ - r0" M N := AddHom ?M ?N
note nuRingHom "◌→ₙ+*◌ - r0" α β := NonUnitalRingHom ?α ?β
note finsupp "◌→₀◌ - r0" α β := Finsupp ?α ?β
note mulEquiv "◌≃*◌ - n0" M N := MulEquiv ?M ?N
note addEquiv "◌≃+◌ - n0" M N := AddEquiv ?M ?N
note ringEquiv "◌≃+*◌ - n0" R S := RingEquiv ?R ?S
note orderHom "◌→o◌ - r0" α β := OrderHom ?α ?β
note orderEmb "◌↪o◌ - n0" α β := OrderEmbedding ?α ?β
note orderIso "◌≃o◌ - n0" α β := OrderIso ?α ?β
note relEmb "◌↪r◌ - n25" r s := RelEmbedding ?r ?s
note relHom "◌→r◌ - n25" r s := RelHom ?r ?s
note relIso "◌≃r◌ - n25" r s := RelIso ?r ?s
note homeo "◌≃ₜ◌ - n0" X Y := Homeomorph ?X ?Y
note mequiv "◌≃ᵐ◌ - n0" α β := MeasurableEquiv ?α ?β
note uequiv "◌≃ᵤ◌ - n0" α β := UniformEquiv ?α ?β
note isom "◌≃ᵢ◌ - n0" α β := IsometryEquiv ?α ?β
note cmh "◌→ₜ*◌ - r0" A B := ContinuousMonoidHom ?A ?B
note camh "◌→ₜ+◌ - r0" A B := ContinuousAddMonoidHom ?A ?B
note cme "◌≃ₜ*◌ - n0" M N := ContinuousMulEquiv ?M ?N
note cae "◌≃ₜ+◌ - n0" M N := ContinuousAddEquiv ?M ?N
note bcf "◌→ᵇ◌ - r0" α β := BoundedContinuousFunction ?α ?β
note cmap "◌→ᶜ◌ - r0" X Y := ContinuousMap ?X ?Y
note omh "◌→*o◌ - r0" α β := OrderMonoidHom ?α ?β
note omi "◌≃*o◌ - n0" α β := OrderMonoidIso ?α ?β
note oamh "◌→+o◌ - r0" α β := OrderAddMonoidHom ?α ?β
note oami "◌≃+o◌ - n0" α β := OrderAddMonoidIso ?α ?β
note omwz "◌→*₀o◌ - r0" α β := OrderMonoidWithZeroHom ?α ?β
note orh "◌→+*o◌ - n0" α β := OrderRingHom ?α ?β
note ori "◌≃+*o◌ - n0" α β := OrderRingIso ?α ?β
note quot "◌⧸◌ - n35" A s := @HasQuotient.Quotient ?A ?B ?i ?s
note image "◌''◌ - r80" f s := Set.image ?f ?s
note preimage "◌⁻¹'◌ - r80" f s := Set.preimage ?f ?s
note sprod "◌×ˢ◌ - r82 soft" s t := @SProd.sprod (Set ?α) (Set ?β) _ Set.instSProd ?s ?t
note fsprod "◌×ˢᶠ◌ - r82 soft" s t := @SProd.sprod (Finset ?α) (Finset ?β) _ Finset.instSProd ?s ?t
note fprod "◌×ᶠ◌ - r82 soft" f g := @SProd.sprod (Filter ?α) (Filter ?β) _ Filter.instSProd ?f ?g
note symmDiff "◌∆◌ - l100" a b := symmDiff ?a ?b
note himp "◌⇨◌ - r60" a b := @HImp.himp ?α ?i ?a ?b
note vsubV "◌-ᵥ⟨◌⟩◌ - l65" a G b := @VSub.vsub ?G ?P ?i ?a ?b
note vsub "◌-ᵥ◌ - l65" a b := @VSub.vsub ?G ?P ?i ?a ?b
rule vsub "checked" := @VSub.vsub ?G ?P ?i ?a ?b ⇒ @TrNote.vsub ?G ?P ?i ?a ?b
note cons "◌::◌ - r67 pattern alone=List" a l := List.cons ?a ?l
note cons' "◌∷◌ - r67 @std.List pattern twin=List" a l := List.cons ?a ?l
note mcons "◌::ₘ◌ - r67" a s := Multiset.cons ?a ?s
note vec6 "!⟨◌，◌，◌，◌，◌，◌⟩ - -" a b c d e f := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecCons ?α _ ?d (@Matrix.vecCons ?α _ ?e (@Matrix.vecCons ?α _ ?f (@Matrix.vecEmpty ?α))))))
note vec5 "!⟨◌，◌，◌，◌，◌⟩ - -" a b c d e := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecCons ?α _ ?d (@Matrix.vecCons ?α _ ?e (@Matrix.vecEmpty ?α)))))
note vec4 "!⟨◌，◌，◌，◌⟩ - -" a b c d := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecCons ?α _ ?d (@Matrix.vecEmpty ?α))))
note vec3 "!⟨◌，◌，◌⟩ - -" a b c := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecCons ?α _ ?c (@Matrix.vecEmpty ?α)))
note vec2 "!⟨◌，◌⟩ - -" a b := @Matrix.vecCons ?α _ ?a (@Matrix.vecCons ?α _ ?b (@Matrix.vecEmpty ?α))
note vec1 "!⟨◌⟩ - -" a := @Matrix.vecCons ?α _ ?a (@Matrix.vecEmpty ?α)
note vcons "◌::ᵥ◌ - r67" a v := Matrix.vecCons ?a ?v
note mulVec "◌*ᵥ◌ - r73" M v := Matrix.mulVec ?M ?v
note vecMul "◌ᵥ*◌ - l73" v M := Matrix.vecMul ?v ?M
note dot "◌⬝ᵥ◌ - l72" v w := dotProduct ?v ?w
note mmul "◌*ₘ◌ - l70 soft" M N := @HMul.hMul (Matrix ?l ?m ?α) (Matrix ?m ?n ?α) (Matrix ?l ?n ?α) Matrix.instHMulOfFintypeOfMulOfAddCommMonoid ?M ?N
note divM "◌/ₘ◌ - l70" p q := Polynomial.divByMonic ?p ?q
note modM "◌%ₘ◌ - l70" p q := Polynomial.modByMonic ?p ?q
note divp "◌/ₚ◌ - l70" a b := divp ?a ?b
note lcomp "◌∘ₗ◌ - r80" f g := @LinearMap.comp ?R ?R ?R _ _ _ _ _ _ _ _ _ _ _ _ (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) RingHomCompTriple.ids ?f ?g
note slcomp "◌∘ₛₗ◌ - r90" f g := LinearMap.comp ?f ?g
note clcomp "◌∘L◌ - r80" f g := @ContinuousLinearMap.comp ?R ?R ?R _ _ _ (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) _ _ _ _ _ _ _ _ _ _ _ _ RingHomCompTriple.ids ?f ?g
note lin "◌→ₗ⟨◌⟩◌ - r0" M R N := LinearMap (RingHom.id ?R) ?M ?N
note slin "◌→ₛₗ⟨◌⟩◌ - r0" M σ N := LinearMap ?σ ?M ?N
note lequiv "◌≃ₗ⟨◌⟩◌ - n0" M R N := LinearEquiv (RingHom.id ?R) ?M ?N
note clin "◌→L⟨◌⟩◌ - r0" M R N := ContinuousLinearMap (RingHom.id ?R) ?M ?N
note sclin "◌→SL⟨◌⟩◌ - r0" M σ N := ContinuousLinearMap ?σ ?M ?N
note clequiv "◌≃L⟨◌⟩◌ - n0" M R N := ContinuousLinearEquiv (RingHom.id ?R) ?M ?N
note lisom "◌→ₗᵢ⟨◌⟩◌ - r0" E R F := LinearIsometry (RingHom.id ?R) ?E ?F
note lisomE "◌≃ₗᵢ⟨◌⟩◌ - n0" E R F := LinearIsometryEquiv (RingHom.id ?R) ?E ?F
note alg "◌→ₐ⟨◌⟩◌ - r0" A R B := AlgHom ?R ?A ?B
note algE "◌≃ₐ⟨◌⟩◌ - n0" A R B := AlgEquiv ?R ?A ?B
note calg "◌→A⟨◌⟩◌ - r0" A R B := ContinuousAlgHom ?R ?A ?B
note salg "◌→⋆ₐ⟨◌⟩◌ - r0" A R B := StarAlgHom ?R ?A ?B
note salgE "◌≃⋆ₐ⟨◌⟩◌ - n0" A R B := StarAlgEquiv ?R ?A ?B
note nusalg "◌→⋆ₙₐ⟨◌⟩◌ - r0" A R B := NonUnitalStarAlgHom ?R ?A ?B
note nualg "◌→ₙₐ⟨◌⟩◌ - r0" A R B := NonUnitalAlgHom (MonoidHom.id ?R) ?A ?B
note aff' "◌→ᵃ⟨◌，◌，◌⟩◌ - r0" P k V W Q := @AffineMap ?k ?V ?P ?W ?Q _ _ _ _ _ _ _
note affE' "◌≃ᵃ⟨◌，◌，◌⟩◌ - n0" P k V W Q := AffineEquiv ?k ?P ?Q (V₁ := ?V) (V₂ := ?W)
note lie "◌→ₗ⁅⁆⟨◌⟩◌ - r0" L R L' := LieHom ?R ?L ?L'
note tensor "◌⊗⟨◌⟩◌ - l100" M R N := TensorProduct ?R ?M ?N
note tmul "◌⊗ₜ⟨◌⟩◌ - l100" x R y := TensorProduct.tmul ?R ?x ?y
note aeeq "◌→ₘ⟨◌⟩◌ - r0" α μ β := MeasureTheory.AEEqFun ?α ?β ?μ

/-! Relations -/
note subset "◌⊆ᵖ◌ ◌⊆◌ n50 head=α,Set,Finset" s t := @LE.le ?α ?i ?s ?t
note supset "◌⊇ᵖ◌ - n50 head=α,Set,Finset" s t := @GE.ge ?α ?i ?s ?t
note ssupset "◌⊃ᵖ◌ - n50 head=α,Set,Finset" s t := @GT.gt ?α ?i ?s ?t
note aeeqS "◌=ᵐˢᵖ⟨◌⟩◌ ◌=ᵐˢ⟨◌⟩◌ n50" s μ t := Filter.EventuallyEqSet (MeasureTheory.ae ?μ) ?s ?t
note aesub "◌⊆ᵐᵖ⟨◌⟩◌ ◌⊆ᵐ⟨◌⟩◌ n50" s μ t := Filter.EventuallySubset (MeasureTheory.ae ?μ) ?s ?t
note eveqS "◌=ᶠˢᵖ⟨◌⟩◌ ◌=ᶠˢ⟨◌⟩◌ n50" s l t := Filter.EventuallyEqSet ?l ?s ?t
note evsub "◌⊆ᶠᵖ⟨◌⟩◌ ◌⊆ᶠ⟨◌⟩◌ n50" s l t := Filter.EventuallySubset ?l ?s ?t
note ssubset "◌⊂ᵖ◌ ◌⊂◌ n50 head=α,Set,Finset" s t := @LT.lt ?α ?i ?s ?t
note perm "◌~ᵖ◌ ◌~◌ n50" l₁ l₂ := List.Perm ?l₁ ?l₂
note sublist "◌<+ᵖ◌ ◌<+◌ n50" l₁ l₂ := List.Sublist ?l₁ ?l₂
note covby "◌⋖ᵖ◌ ◌⋖◌ n50" a b := CovBy ?a ?b
note wcovby "◌⩿ᵖ◌ ◌⩿◌ n50" a b := WCovBy ?a ?b
note heq "◌≈ᵖ◌ ◌≈◌ n50" a b := (@HasEquiv.Equiv ?α (?i : HasEquiv.{_, 0} ?α) ?a ?b : Prop)
note spec "◌⤳ᵖ◌ ◌⤳◌ n50" x b := Specializes ?x ?b
note ac "◌≪ᵖ◌ ◌≪◌ n50" μ ν := MeasureTheory.Measure.AbsolutelyContinuous ?μ ?ν
note assoc "◌~ᵤᵖ◌ ◌~ᵤ◌ n50" a b := Associated ?a ?b
note aeeq' "◌=ᵐᵖ⟨◌⟩◌ ◌=ᵐ⟨◌⟩◌ n50" f μ g := Filter.EventuallyEq (MeasureTheory.ae ?μ) ?f ?g
note aele "◌≤ᵐᵖ⟨◌⟩◌ ◌≤ᵐ⟨◌⟩◌ n50" f μ g := Filter.EventuallyLE (MeasureTheory.ae ?μ) ?f ?g
note eveq "◌=ᶠᵖ⟨◌⟩◌ ◌=ᶠ⟨◌⟩◌ n50" f l g := Filter.EventuallyEq ?l ?f ?g
note evle "◌≤ᶠᵖ⟨◌⟩◌ ◌≤ᶠ⟨◌⟩◌ n50" f l g := Filter.EventuallyLE ?l ?f ?g
note bigO "◌=Oᵖ⟨◌⟩◌ ◌=O⟨◌⟩◌ n100" f l g := Asymptotics.IsBigO ?l ?f ?g
note littleO "◌=oᵖ⟨◌⟩◌ ◌=o⟨◌⟩◌ n100" f l g := Asymptotics.IsLittleO ?l ?f ?g
note theta "◌=Θᵖ⟨◌⟩◌ ◌=Θ⟨◌⟩◌ n100" f l g := Asymptotics.IsTheta ?l ?f ?g
note asym "◌~ᵖ⟨◌⟩◌ ◌~⟨◌⟩◌ n50" f l g := Asymptotics.IsEquivalent ?l ?f ?g
note modeq "◌≡modᵖ⟨◌⟩◌ ◌≡mod⟨◌⟩◌ n50" a n b := Nat.ModEq ?n ?a ?b
note zmodeq "◌≡zmodᵖ⟨◌⟩◌ ◌≡zmod⟨◌⟩◌ n50" a n b := Int.ModEq ?n ?a ?b
note smodeq "◌≡smodᵖ⟨◌⟩◌ ◌≡smod⟨◌⟩◌ n50" x U y := SModEq ?U ?x ?y

/-! Binders -/
note summable "Summableᵘᵖ Summableᵘ -" f := Summable ?f (SummationFilter.unconditional _)
note hassum "HasSumᵘᵖ HasSumᵘ -" f a := HasSum ?f ?a (SummationFilter.unconditional _)
note multipliable "Multipliableᵘᵖ Multipliableᵘ -" f := Multipliable ?f (SummationFilter.unconditional _)
note hasprod "HasProdᵘᵖ HasProdᵘ -" f a := HasProd ?f ?a (SummationFilter.unconditional _)
note sumU_p "∑◌ - r1000" f := Finset.sum (@Finset.univ ?ι ?i) ?f
note sumS "∑∈ - -" s f := Finset.sum ?s ?f
note prodU_p "∏◌ - r1000" f := Finset.prod (@Finset.univ ?ι ?i) ?f
note prodS "∏∈ - -" s f := Finset.prod ?s ?f
note tsum_p "∑'◌ - r1000" f := tsum ?f (SummationFilter.unconditional _)
note tprod_p "∏'◌ - r1000" f := tprod ?f (SummationFilter.unconditional _)
note finsumM "∑ᶠ∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : AddCommMonoid β) (s : γ) (f : α → β) => @finsum β α i fun x => @finsum β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note finprodM "∏ᶠ∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : CommMonoid β) (s : γ) (f : α → β) => @finprod β α i fun x => @finprod β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note finsum_p "∑ᶠ◌ - r1000" f := finsum ?f
note finprod_p "∏ᶠ◌ - r1000" f := finprod ?f
note biUnion "⋃∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (s : γ) (f : α → Set β) => @Set.iUnion β α fun x => @Set.iUnion β (@Membership.mem α γ m s x) fun _ => f x) ?α ?β ?γ ?m ?s ?f
note biUnion'_p "⋃◌ - r1000" f := Set.iUnion ?f
note biInter "⋂∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (s : γ) (f : α → Set β) => @Set.iInter β α fun x => @Set.iInter β (@Membership.mem α γ m s x) fun _ => f x) ?α ?β ?γ ?m ?s ?f
note biInter'_p "⋂◌ - r1000" f := Set.iInter ?f
note biSup "⨆∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : SupSet β) (s : γ) (f : α → β) => @iSup β α i fun x => @iSup β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note biSup'_p "⨆◌ - r1000" f := iSup ?f
note biInf "⨅∈ - -" s f := (fun (α : Type _) (β : Type _) (γ : Type _) (m : Membership α γ) (i : InfSet β) (s : γ) (f : α → β) => @iInf β α i fun x => @iInf β (@Membership.mem α γ m s x) i fun _ => f x) ?α ?β ?γ ?m ?i ?s ?f
note biInf'_p "⨅◌ - r1000" f := iInf ?f
note ae "∀ᵐᵖ ∀ᵐ -" μ p := Filter.Eventually ?p (MeasureTheory.ae ?μ)
note ev "∀ᶠᵖ ∀ᶠ -" l p := Filter.Eventually ?p ?l
note fr "∃ᶠᵖ ∃ᶠ -" l p := Filter.Frequently ?p ?l
note intSV "∫∈ - -" s f := MeasureTheory.integral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume ?s) ?f
note intS "∫∈∂ - -" s μ f := MeasureTheory.integral (MeasureTheory.Measure.restrict ?μ ?s) ?f
note intV_p "∫◌ - r1000" f := MeasureTheory.integral MeasureTheory.MeasureSpace.volume ?f
note int "∫∂ - -" μ f := MeasureTheory.integral ?μ ?f
note lintSV "∫⁻∈ - -" s f := MeasureTheory.lintegral (MeasureTheory.Measure.restrict MeasureTheory.MeasureSpace.volume ?s) ?f
note lintS "∫⁻∈∂ - -" s μ f := MeasureTheory.lintegral (MeasureTheory.Measure.restrict ?μ ?s) ?f
note lintV_p "∫⁻◌ - r1000" f := MeasureTheory.lintegral MeasureTheory.MeasureSpace.volume ?f
note lint "∫⁻∂ - -" μ f := MeasureTheory.lintegral ?μ ?f
note ival "∫⟨◌⋯◌⟩ - -" a b f := intervalIntegral ?f ?a ?b MeasureTheory.MeasureSpace.volume
note ival' "∫⟨◌⋯◌⟩∂ - -" a b μ f := intervalIntegral ?f ?a ?b ?μ
note dfinsupp_p "Π₀◌ - r1000" β := @DFinsupp ?ι ?β ?i
note dsum_p "⨁◌ - r1000" β := @DirectSum ?ι ?β ?i

/-! Further notation of Mathlib -/
note pprod "◌×'◌ - r35 alone=PProd" α β := PProd ?α ?β
note lexp "◌×ₗ◌ - r2" α β := Lex (?α × ?β)
note lexs "◌⊕ₗ◌ - r1" α β := Lex (?α ⊕ ?β)
note onf "◌on◌ - l2" f g := Function.onFun ?f ?g
note ltrans' "◌≪≫ₗ◌ - l80" e₁ e₂ := @LinearEquiv.trans ?R ?R ?R _ _ _ _ _ _ _ _ _ _ _ _ (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) (RingHom.id ?R) RingHomCompTriple.ids RingHomCompTriple.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids RingHomInvPair.ids ?e₁ ?e₂
note pfun "◌→∙◌ - r0" α β := PFun ?α ?β
note ccs "◌→C_c◌ - r0" α β := CompactlySupportedContinuousMap ?α ?β
note zai "◌→C₀◌ - r0" α β := ZeroAtInftyContinuousMap ?α ?β
note cmz "◌→ᶜ₀◌ - r0" X R := ContinuousMapZero ?X ?R
note ufun "◌→ᵤ◌ - r0" α β := UniformFun ?α ?β
note ghom "◌→g◌ - l50" G G' := SimpleGraph.Hom ?G ?G'
note giso "◌≃g◌ - l50" G G' := SimpleGraph.Iso ?G ?G'
