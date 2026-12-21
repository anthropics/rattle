-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lean
import X86

/-! The build fails here if a statement has no proof, the library uses extra axioms, a file is not
imported or compiled code is replaced. This catches slips, not hostile code. -/

namespace X86
open Lean

/-- Fails unless, in the modules under `library`, each statement under `Theorems` is a closed
`Prop`, each closed `Prop` has a public proof, the only axioms used are `propext`,
`Classical.choice` and `Quot.sound`, and no module but `X86Run.Run.Host.Outside` replaces compiled
code. Every file of the library must be imported, and no definition written there `isUnsafe`. -/
def checkProved (library : Name) : Elab.Command.CommandElabM Unit := do
  let header := (← getEnv).header
  let modules := (header.moduleNames.zip header.moduleData).filter (library.isPrefixOf ·.1)
  let constants := modules.flatMap (·.2.constants)
  let here ← getMainModule
  let root := here.components.foldl (fun (p : System.FilePath) _ => p.parent.getD p) (← getFileName)
  let folder := root / library.toString
  for file in ← folder.walkDir do
    if file.extension == some "lean" then
      let below := (file.withExtension "").components.drop folder.components.length
      let name := below.foldl Name.mkStr library
      unless name == here || header.moduleNames.contains name do throwError "{name} is not imported"
  for (name, data) in modules do
