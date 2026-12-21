


  buildSpecs (← specs.toIO (IO.userError ·.toString))
  let packages := ["@x86", "@x86-user", "@x86-demo"] ++ if runner then ["@x86-run"] else []
  let platform := System.Platform.target
  let runner := platform.startsWith "x86_64" && platform.contains "linux"
  let specs := parseTargetSpecs (← getWorkspace) packages
  unless runner do logInfo "Leaving out x86-run, which needs x86-64 Linux."
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-- Builds what `lake build` builds in each of the four packages. The runner needs x86-64 Linux. -/
@[default_target]
import Lake
import Lake.CLI.Build
open Lake DSL
package «x86-model»
require x86 from "x86/lean"
require «x86-demo» from "x86-demo"
require «x86-run» from "x86-run"
require «x86-user» from "x86-user/lean"
target all : Unit := do
