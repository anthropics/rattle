-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Lean
open Lean Meta
/-! `dump OUT OPTION...` loads compiled Lean modules and writes the roots, with all the constants that they use, to the file OUT.
The translator reads that file (src/env.rs has the format). run.sh builds this program together with dump.c.
  -i MODULE   import it
  -m MODULE   import it; its constants are roots, except for meta code
  -a MODULE   import it; its constants are roots, except for unsafe and partial ones
  -p PREFIX   as -m, for each imported module under the prefix
  -x PART     for -p, leave out the modules outside Mathlib that have a part of this name
  -r NAME     a root
  -f FILE     roots, one on each line
  -l FILE     list in FILE the dumped constants of the modules under the -k prefixes
  -k PREFIX   a prefix for -l
  -t 1        leave out of the list what uses meta code
  -o 1        write the constants of the -a modules alone, with no modules and no order -/

@[extern "d_open"] opaque dOpen (path : @& String) (unit star : Expr) : BaseIO Unit
@[extern "d_term"] opaque dTerm (e : @& Expr) : BaseIO UInt32
@[extern "d_name"] opaque dName (n : @& Name) : BaseIO UInt32
@[extern "d_need"] opaque dNeed (n : @& Name) : BaseIO UInt32
@[extern "d_next"] opaque dNext (u : Unit) : BaseIO Name
@[extern "d_begin"] opaque dBegin (n : @& Name) (module : UInt32) (first : @& Name) (proof : Bool) : BaseIO Unit
@[extern "d_end"] opaque dEnd (u : Unit) : BaseIO Unit
@[extern "d_link"] opaque dLink (a b : @& Name) : BaseIO Unit
@[extern "d_word"] opaque dWord (x : UInt32) : BaseIO Unit
@[extern "d_has"] opaque dHas (n : @& Name) : BaseIO Bool
@[extern "d_nodes"] opaque dNodes (u : Unit) : BaseIO UInt64
@[extern "d_visit"] opaque dVisit (n : @& Name) : BaseIO Bool
@[extern "d_meta"] opaque dMeta (u : Unit) : BaseIO Unit
@[extern "d_show"] opaque dShow (n : @& Name) : BaseIO String
@[extern "d_close"] opaque dClose (u : Unit) : BaseIO UInt32

abbrev NSet := Std.HashSet Name
abbrev NMap := Std.HashMap Name
/-- What Lean's environment extensions record about constants. -/
structure Marks where
  ranges : NMap (Nat × Nat) := {}
  instances : NSet := {}
  classes : NSet := {}
  structures : NMap StructureInfo := {}
  projections : NMap ProjectionFunctionInfo := {}
  matchers : NSet := {}
  auxRecs : NSet := {}
  noConfusions : NSet := {}
  reducibility : NMap ReducibilityStatus := {}
  structural : NMap Nat := {}
  wellFounded : NSet := {}
  metas : NSet := {}

/-- Gathers the marks from the extension entries that the compiled modules store, in import order.
The entries are untyped, so each row of the table casts them to the type that its step takes. -/
unsafe def marks (env : Environment) : Marks :=
  let row {α : Type} (ext : Name) (step : Marks → α → Marks) := (ext, fun m (e : EnvExtensionEntry) => step m (unsafeCast e))
  let aux (m : Marks) (n : Name) := { m with auxRecs := m.auxRecs.insert n }
  let table : NMap (Marks → EnvExtensionEntry → Marks) := .ofList [
    row `Lean.declRangeExt fun m ((n, r) : Name × DeclarationRanges) => { m with ranges := m.ranges.insertIfNew n (r.range.pos.line, r.range.endPos.line) },
    row `Lean.projectionFnInfoExt fun m (n, p) => { m with projections := m.projections.insert n p },
    row `Lean.classExtension fun m (c : ClassEntry) => { m with classes := m.classes.insert c.name },
    row `Lean.structureExt fun m (s : StructureInfo) => { m with structures := m.structures.insert s.structName s },
    row `Lean.Meta.instanceExtension fun m (e : ScopedEnvExtension.Entry InstanceEntry) => match e with
      | .global i | .«scoped» _ i => { m with instances := m.instances.insertMany i.globalName?.toList },
    row `Lean.Meta.Match.Extension.extension fun m (e : Match.Extension.Entry) => { m with matchers := m.matchers.insert e.name },
    row `Lean.auxRecExt aux, row `Lean.sparseCasesOnExt aux,
    row `Lean.noConfusionExt fun m ((n, _) : Name × NoConfusionInfo) => { m with noConfusions := m.noConfusions.insert n },
    row `Lean.metaExt fun m n => { m with metas := m.metas.insert n },
    row `reducibilityCore fun m (n, s) => { m with reducibility := m.reducibility.insertIfNew n s },
    row `reducibilityExtra fun m (e : ScopedEnvExtension.Entry _) =>
      if let .global (n, s) := e then { m with reducibility := m.reducibility.insert n s } else m,
    row `Lean.Elab.Structural.eqnInfoExt fun m ((n, i) : Name × Elab.Structural.EqnInfo) => { m with structural := m.structural.insert n i.recArgPos },
    row `Lean.Elab.WF.eqnInfoExt fun m ((n, _) : Name × Elab.WF.EqnInfo) => { m with wellFounded := m.wellFounded.insert n }]
  env.header.moduleData.foldl (init := {}) fun m d => d.entries.foldl (init := m) fun m (ext, es) =>
    if let some step := table[privateToUserName ext]? then es.foldl step m else m

/-- Each constant, with the index of its module. -/
abbrev Consts := NMap (ConstantInfo × Nat)

/-- The types that are declared together, their constructors and their recursors. -/
def block (cs : Consts) (all : List Name) : List Name :=
  let ctors := all.flatMap fun (i : Name) => match cs[i]? with | some (.inductInfo v, _) => v.ctors | _ => []
  let nested := match cs[all.head!]? with | some (.inductInfo v, _) => v.numNested | _ => 0
  let recs := all.map (·.str "rec") ++ (List.range nested).map fun k => all.head!.str s!"rec_{k + 1}"
  all ++ ctors ++ recs.filter cs.contains

def num (n : Nat) : BaseIO Unit := dWord n.toUInt32
def ident (n : Name) : BaseIO Unit := do dWord (← dName n)
def idents (ns : List Name) : BaseIO Unit := do num ns.length; ns.forM ident
def bit (b : Bool) (k : Nat) : Nat := if b then 1 <<< k else 0

/-- Writes one declaration, in the order in which `Env::read` in src/env.rs reads it. -/
def emit (cs : Consts) (m : Marks) (n : Name) : IO Unit := do
  let some (c, mod) := cs[n]? | throw <| IO.userError s!"{n} isn't in the imported modules"
  let first := match c with
    | .inductInfo v => v.all.head!
    | .recInfo v => v.all.head!
    | .ctorInfo v => match cs[v.induct]? with | some (.inductInfo w, _) => w.all.head! | _ => n
    | _ => n
  dBegin n mod.toUInt32 first (c.isTheorem || n == ``autoParam)
  discard <| dNeed first
  ident n; num mod; idents c.levelParams; dWord (← dTerm c.type)
  let prj := m.projections[n]?; let rng := m.ranges[n]?; let str := m.structural[n]?
  let red := match m.reducibility.getD n .semireducible with
    | .reducible => 0 | .instanceReducible => 1 | .implicitReducible => 2 | .semireducible => 3 | .irreducible => 4
  num (red + bit (m.instances.contains n) 4 + bit (m.classes.contains n) 5 + bit (m.matchers.contains n) 6
    + bit (m.auxRecs.contains n || n == ``Eq.ndrec || n == ``Eq.ndrec_symm || n == ``Eq.ndrecOn) 7
    + bit (m.noConfusions.contains n) 8 + bit (m.wellFounded.contains n) 9 + bit prj.isSome 10 + bit rng.isSome 11 + bit str.isSome 12)
  if let some p := prj then ident p.ctorName; num p.numParams; num p.i; num (bit p.fromClass 0)
  if let some (a, b) := rng then num a; num b
  if let some k := str then num k
