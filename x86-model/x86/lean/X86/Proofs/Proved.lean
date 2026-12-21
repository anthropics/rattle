




          (← Elab.Command.liftCoreM (Meta.isRecursiveDefinition f)) do
          p.isTheorem && p.type == mkConst c.name && !isPrivateName p.name do
        (← Elab.Command.liftTermElabM (Meta.isProp c.type))) then
        ``builtinInitAttr]
        throwError "{c.name} depends on {a}, which is not one of Lean's standard axioms"
        throwError "{c.name} has no proof"
        throwError "{c.name} replaces compiled code"
        throwError "{name} replaces compiled code"
      fun xs body => return body.isProp && (deep || xs.isEmpty)
      if replaces.contains ext && !entries.isEmpty && name != `X86Run.Run.Host.Outside then
      let below := (file.withExtension "").components.drop folder.components.length
      let name := below.foldl Name.mkStr library
      let replaces := [``Compiler.implementedByAttr, ``externAttr, ``exportAttr, ``regularInitAttr,
      throwError "{c.name} is not checked"
      unless (← getConstInfo f) matches .opaqueInfo _ ||
      unless c.isUnsafe || [``propext, ``Classical.choice, ``Quot.sound].contains a do
      unless constants.any fun p =>
      unless name == here || header.moduleNames.contains name do throwError "{name} is not imported"
    for (ext, entries) in data.entries do
    for a in ← collectAxioms c.name do
    if c.isUnsafe && ((← findDeclarationRanges? c.name).isSome ||
    if file.extension == some "lean" then
    if let some f := Compiler.isUnsafeRecName? c.name then
    if ← pure (!c.isTheorem && (stated || !c.type.isForall)) <&&> isProp c.type stated then
    let stated := c.name.getPrefix.components.contains `Theorems && !c.isTheorem
    Meta.withTransparency .all <| Meta.forallTelescopeReducing type (whnfType := true)
  for (name, data) in modules do
  for c in constants do
  for file in ← folder.walkDir do
  let constants := modules.flatMap (·.2.constants)
  let folder := root / library.toString
  let header := (← getEnv).header
  let here ← getMainModule
  let isProp (type : Expr) (deep : Bool) := Elab.Command.liftTermElabM do
  let modules := (header.moduleNames.zip header.moduleData).filter (library.isPrefixOf ·.1)
  let root := here.components.foldl (fun (p : System.FilePath) _ => p.parent.getD p) (← getFileName)
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! The build fails here if a statement has no proof, the library uses extra axioms, a file is not
/-- Fails unless, in the modules under `library`, each statement under `Theorems` is a closed
`Classical.choice` and `Quot.sound`, and no module but `X86Run.Run.Host.Outside` replaces compiled
`Prop`, each closed `Prop` has a public proof, the only axioms used are `propext`,
code. Every file of the library must be imported, and no definition written there `isUnsafe`. -/
def checkProved (library : Name) : Elab.Command.CommandElabM Unit := do
end X86
import Lean
import X86
imported or compiled code is replaced. This catches slips, not hostile code. -/
namespace X86
open Lean
run_cmd checkProved `X86
