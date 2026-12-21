











        if !isMeta m c && (!tool || c.isTheorem && m.ranges.contains c.name) then discard <| dNeed c.name
        if keep.any (·.isPrefixOf n) && !(usesMeta && !(opt "-t").isEmpty) then for h in list do h.putStrLn (← dShow c)
        let usesMeta ← dVisit c
      -- In the modules of tactics, only the theorems with a source range (written by hand, not generated) are roots.
      discard <| dNeed n
      for c in d.constants do
      for c in d.constants do unless c.isUnsafe || c.isPartial do discard <| dNeed c.name
      for f in s.fieldInfo do discard <| dNeed f.projFn
      for x in b, y in b.tail do dLink x y; discard <| dNeed y
      idents s.fieldNames.toList
      if !only && cs[c]!.2 == i && (← dHas c) then
      if let .global (n, s) := e then { m with reducibility := m.reducibility.insert n s } else m,
      let b := block cs v.all
      let some n := byText[r]? | throw <| IO.userError s!"the root {r} isn't in the imported modules"
      let tool := [`Mathlib.Tactic, `Mathlib.Util, `Mathlib.Lean, `Mathlib.Testing].any (·.isPrefixOf n)
      | .const k _ => metaName k
      | .global i | .«scoped» _ i => { m with instances := m.instances.insertMany i.globalName?.toList },
      | _ => false).isSome
    + bit (m.auxRecs.contains n || n == ``Eq.ndrec || n == ``Eq.ndrec_symm || n == ``Eq.ndrecOn) 7
    + bit (m.noConfusions.contains n) 8 + bit (m.wellFounded.contains n) 9 + bit prj.isSome 10 + bit rng.isSome 11 + bit str.isSome 12)
    dWord (match v.hints with | .opaque => 0 | .abbrev => 1 | .regular h => h + 2)
    emit cs m n
    for (n, _) in cs do byText := byText.insert (← dShow n) n
    for c in d.constants do cs := cs.insertIfNew c.name (c, i)
    for c in d.constNames do
    for i in is do num i
    for r in roots do
    for r in v.rules do ident r.ctor; num r.nfields; dWord (← dTerm r.rhs)
    ident n
    if (opt "-a").contains n.toString then
    if k % 50000 == 0 then IO.println s!"{k} constants, {← dNodes ()} nodes"; (← IO.getStdout).flush
    if let some (c, i) := cs[n]? then if metaSeed c mods[i]! then dMeta ()
    if let some s := st then
    if let some step := table[privateToUserName ext]? then es.foldl step m else m
    if n == first then
    if n.isAnonymous then break
    if only && !(opt "-a").contains mods[cs[n]!.2]!.toString then continue
    if only then break
    if whole.contains n || under.any (·.isPrefixOf n) && (n.getRoot == `Mathlib || !n.components.any (parts.contains ·)) then
    k := k + 1
    let is := (d.imports.toList.map (index[·.module]!)).eraseDups
    let mut byText : Std.HashMap String Name := {}
    let n ← dNext ()
    let st := m.structures[n]?
    num (bit v.isRec 0 + bit v.isReflexive 1 + bit st.isSome 2)
    num 4; dWord (← dTerm v.value)
    num 5; num v.numParams; num v.numIndices; idents v.all; idents v.ctors; num v.numNested
    num 7; idents v.all; num v.numParams; num v.numIndices; num v.numMotives; num v.numMinors; num (bit v.k 0); ident v.getMajorInduct
    num is.length
    num v.rules.length
    row `Lean.auxRecExt aux, row `Lean.sparseCasesOnExt aux,
    row `Lean.classExtension fun m (c : ClassEntry) => { m with classes := m.classes.insert c.name },
    row `Lean.declRangeExt fun m ((n, r) : Name × DeclarationRanges) => { m with ranges := m.ranges.insertIfNew n (r.range.pos.line, r.range.endPos.line) },
    row `Lean.Elab.Structural.eqnInfoExt fun m ((n, i) : Name × Elab.Structural.EqnInfo) => { m with structural := m.structural.insert n i.recArgPos },
    row `Lean.Elab.WF.eqnInfoExt fun m ((n, _) : Name × Elab.WF.EqnInfo) => { m with wellFounded := m.wellFounded.insert n }]
    row `Lean.Meta.instanceExtension fun m (e : ScopedEnvExtension.Entry InstanceEntry) => match e with
    row `Lean.Meta.Match.Extension.extension fun m (e : Match.Extension.Entry) => { m with matchers := m.matchers.insert e.name },
    row `Lean.metaExt fun m n => { m with metas := m.metas.insert n },
    row `Lean.noConfusionExt fun m ((n, _) : Name × NoConfusionInfo) => { m with noConfusions := m.noConfusions.insert n },
    row `Lean.projectionFnInfoExt fun m (n, p) => { m with projections := m.projections.insert n p },
    row `Lean.structureExt fun m (s : StructureInfo) => { m with structures := m.structures.insert s.structName s },
    row `reducibilityCore fun m (n, s) => { m with reducibility := m.reducibility.insertIfNew n s },
    row `reducibilityExtra fun m (e : ScopedEnvExtension.Entry _) =>
    | .ctorInfo v => match cs[v.induct]? with | some (.inductInfo w, _) => w.all.head! | _ => n
    | .inductInfo v => v.all.head!
    | .recInfo v => v.all.head!
    | .reducible => 0 | .instanceReducible => 1 | .implicitReducible => 2 | .semireducible => 3 | .irreducible => 4
    | _ => []
    | _ => n
    | x :: y :: r => (x, y) :: pairs r
    || !(c.isTheorem && m.ranges.contains c.name) && (c.type.find? fun
    || [`IO, `EIO, `BaseIO, `ST, `EST, `Task].contains root
    || root == `Lean && [`Init.Prelude, `Init.Notation, `Init.Tactics, `Init.Meta, `Init.MetaTypes, `Init.Syntax].any (·.isPrefixOf mod)
  -- Several modules may each have an auxiliary constant of the same name; the first counts.
  -a MODULE   import it; its constants are roots, except for unsafe and partial ones
  -f FILE     roots, one on each line
  -i MODULE   import it
  -k PREFIX   a prefix for -l
  -l FILE     list in FILE the dumped constants of the modules under the -k prefixes
  -m MODULE   import it; its constants are roots, except for meta code
  -o 1        write the constants of the -a modules alone, with no modules and no order -/
  -p PREFIX   as -m, for each imported module under the prefix
  -r NAME     a root
  -t 1        leave out of the list what uses meta code
  -x PART     for -p, leave out the modules outside Mathlib that have a part of this name
  all ++ ctors ++ recs.filter cs.contains
  auxRecs : NSet := {}
  c.isUnsafe || c.isPartial || [`Lean, `Qq, `ProofWidgets].contains mod.getRoot
  c.isUnsafe || c.isPartial || c.name == ``sorryAx || m.metas.contains c.name || metaName c.name
  classes : NSet := {}
  dBegin n mod.toUInt32 first (c.isTheorem || n == ``autoParam)
  dEnd ()
  discard <| dNeed first
  dOpen out (.const ``PUnit [1]) (.const ``PUnit.unit [1])
  env.header.moduleData.foldl (init := {}) fun m d => d.entries.foldl (init := m) fun m (ext, es) =>
  for d in data, i in [0:data.size] do
  for d in data, n in mods do
  for d in data, n in mods do
  for d in data, n in mods do
  for d in data, n in mods, i in [0:data.size] do
  for f in opt "-f" do roots := roots ++ (← IO.FS.lines f).toList
  for n in always do discard <| dNeed n
  ident n; num mod; idents c.levelParams; dWord (← dTerm c.type)
  if !roots.isEmpty then
  if let some (a, b) := rng then num a; num b
  if let some k := str then num k
  if let some p := prj then ident p.ctorName; num p.numParams; num p.i; num (bit p.fromClass 0)
  initSearchPath (← findSysroot)
  instances : NSet := {}
  IO.println s!"{k} constants, {← dNodes ()} nodes, {late} uses of a constant from a later module"
  IO.println s!"{mods.size} modules, {cs.size} constants"
  let aux (m : Marks) (n : Name) := { m with auxRecs := m.auxRecs.insert n }
  let ctors := all.flatMap fun (i : Name) => match cs[i]? with | some (.inductInfo v, _) => v.ctors | _ => []
  let env ← importModules (((opt "-i" ++ opt "-m" ++ opt "-a").map fun s => {module := s.toName}).toArray) {} (level := .private)
  let first := match c with
  let index : NMap Nat := mods.zipIdx.foldl (fun s (n, i) => s.insert n i) {}
  let keep := (opt "-k").map String.toName
  let late ← dClose ()
  let list ← (opt "-l").mapM fun (f : String) => IO.FS.Handle.mk f .write
  let m := marks env
  let mods := env.header.moduleNames; let data := env.header.moduleData
  let mut cs : Consts := Std.HashMap.emptyWithCapacity (data.foldl (· + ·.constants.size) 0)
  let mut k := 0
  let mut roots := opt "-r"
  let n := privateToUserName n
  let nested := match cs[all.head!]? with | some (.inductInfo v, _) => v.numNested | _ => 0
  let only := !(opt "-o").isEmpty
  let opt (k : String) := (pairs a).filterMap fun (x, y) => if x == k then some y else none
  let out :: a := a | throw <| IO.userError "usage: dump OUT OPTION..."
  let parts := (opt "-x").map String.toName
  let prj := m.projections[n]?; let rng := m.ranges[n]?; let str := m.structural[n]?
  let rec pairs : List String → List (String × String)
  let recs := all.map (·.str "rec") ++ (List.range nested).map fun k => all.head!.str s!"rec_{k + 1}"
  let red := match m.reducibility.getD n .semireducible with
  let root := (privateToUserName c.name).getRoot
  let row {α : Type} (ext : Name) (step : Marks → α → Marks) := (ext, fun m (e : EnvExtensionEntry) => step m (unsafeCast e))
  let some (c, mod) := cs[n]? | throw <| IO.userError s!"{n} isn't in the imported modules"
  let table : NMap (Marks → EnvExtensionEntry → Marks) := .ofList [
  let whole := (opt "-m").map String.toName; let under := (opt "-p").map String.toName
  list.forM (·.flush)
  match c with
  matchers : NSet := {}
  metaRoots.contains n.getRoot || (`Std.Format).isPrefixOf n || (`Std.ToFormat).isPrefixOf n
  metas : NSet := {}
  noConfusions : NSet := {}
  num (if only then 0 else mods.size)
  num (red + bit (m.instances.contains n) 4 + bit (m.classes.contains n) 5 + bit (m.matchers.contains n) 6
  num 0
  projections : NMap ProjectionFunctionInfo := {}
  ranges : NMap (Nat × Nat) := {}
  reducibility : NMap ReducibilityStatus := {}
  repeat
  structural : NMap Nat := {}
  structures : NMap StructureInfo := {}
  wellFounded : NSet := {}
  | .axiomInfo _ => num 0
  | .ctorInfo v => num 6; ident v.induct; num v.cidx; num v.numParams; num v.numFields
  | .defnInfo v =>
  | .inductInfo v =>
  | .opaqueInfo v => num 3; dWord (← dTerm v.value)
  | .quotInfo _ => num 1
  | .recInfo v =>
  | .thmInfo v => num 2; dWord (← dTerm v.value)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! `dump OUT OPTION...` loads compiled Lean modules and writes the roots, with all the constants that they use, to the file OUT.
/-- Each constant, with the index of its module. -/
/-- Gathers the marks from the extension entries that the compiled modules store, in import order.
/-- Meta code as -t sees it: a constant that uses one of these, directly or not, is left out of the list. -/
/-- Not a root for -m and -p. A theorem written by hand may name meta code in its statement. -/
/-- Roots of every dump. -/
/-- The types that are declared together, their constructors and their recursors. -/
/-- What Lean's environment extensions record about constants. -/
/-- Writes one declaration, in the order in which `Env::read` in src/env.rs reads it. -/
@[extern "d_begin"] opaque dBegin (n : @& Name) (module : UInt32) (first : @& Name) (proof : Bool) : BaseIO Unit
@[extern "d_close"] opaque dClose (u : Unit) : BaseIO UInt32
@[extern "d_end"] opaque dEnd (u : Unit) : BaseIO Unit
@[extern "d_has"] opaque dHas (n : @& Name) : BaseIO Bool
@[extern "d_link"] opaque dLink (a b : @& Name) : BaseIO Unit
@[extern "d_meta"] opaque dMeta (u : Unit) : BaseIO Unit
@[extern "d_name"] opaque dName (n : @& Name) : BaseIO UInt32
@[extern "d_need"] opaque dNeed (n : @& Name) : BaseIO UInt32
@[extern "d_next"] opaque dNext (u : Unit) : BaseIO Name
@[extern "d_nodes"] opaque dNodes (u : Unit) : BaseIO UInt64
@[extern "d_open"] opaque dOpen (path : @& String) (unit star : Expr) : BaseIO Unit
@[extern "d_show"] opaque dShow (n : @& Name) : BaseIO String
@[extern "d_term"] opaque dTerm (e : @& Expr) : BaseIO UInt32
@[extern "d_visit"] opaque dVisit (n : @& Name) : BaseIO Bool
@[extern "d_word"] opaque dWord (x : UInt32) : BaseIO Unit
abbrev Consts := NMap (ConstantInfo × Nat)
abbrev NMap := Std.HashMap Name
abbrev NSet := Std.HashSet Name
def always : List Name := [``Nat, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.gcd, ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.pow, ``Nat.log2, ``Nat.pred, ``Bool, ``String, ``String.ofList, ``Char, ``Char.ofNat, ``List, ``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind, ``Quot.sound, ``propext, ``Classical.choice, ``Eq, ``HEq, ``And, ``Or, ``Iff, ``Exists, ``Not, ``True, ``False, ``Nonempty, ``Acc, ``WellFounded, ``Decidable, ``PUnit, ``PProd, ``eagerReduce]
def bit (b : Bool) (k : Nat) : Nat := if b then 1 <<< k else 0
def block (cs : Consts) (all : List Name) : List Name :=
def emit (cs : Consts) (m : Marks) (n : Name) : IO Unit := do
def ident (n : Name) : BaseIO Unit := do dWord (← dName n)
def idents (ns : List Name) : BaseIO Unit := do num ns.length; ns.forM ident
def isMeta (m : Marks) (c : ConstantInfo) : Bool :=
def metaName (n : Name) : Bool :=
def metaRoots : List Name := [`Lean, `IO, `EIO, `BaseIO, `ST, `EST, `Task, `Repr, `ReprAtom, `ToString, `Qq, `Aesop, `ProofWidgets, `Plausible, `System]
def metaSeed (c : ConstantInfo) (mod : Name) : Bool :=
def num (n : Nat) : BaseIO Unit := dWord n.toUInt32
import Lean
open Lean Meta
structure Marks where
The entries are untyped, so each row of the table casts them to the type that its step takes. -/
The translator reads that file (src/env.rs has the format). run.sh builds this program together with dump.c.
unsafe def main (a : List String) : IO Unit := do
unsafe def marks (env : Environment) : Marks :=
