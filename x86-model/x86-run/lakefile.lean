








    getLeanTrace
    inputTextFile (pkg.dir / h)
  buildO (pkg.buildDir / s!"{name}.o") (source.zipWith (fun s _ => s) header) paths flags "cc"
  globs := #[.submodules `X86Run]
  let flags := #["-O2", "-fPIC", "-Wall", "-Wextra", "-Werror"]
  let header := Job.collectArray headers
  let headers ← #["confine.h", "maps.h", "timers.h"].mapM fun (h : String) =>
  let paths := #["-isystem", (← getLeanIncludeDir).toString]
  let source ← inputTextFile (pkg.dir / s!"{name}.c")
  moreLinkObjs := #[host.o, confine.o, maps.o, timers.o]
  root := `X86Run
-- avoid `atoi`, `strtol` and `scanf`, which newer headers redirect to newer functions.
-- Copyright 2026 Anthropic PBC
-- Lean links these files against the glibc 2.26 that it ships, so they call nothing newer. They also
-- SPDX-License-Identifier: Apache-2.0
@[default_target]
@[default_target]
def compile (pkg : Package) (name : String) : FetchM (Job System.FilePath) := do
import Lake
lean_exe «x86-run» where
lean_lib X86Run where
open Lake DSL
package «x86-run»
require «x86-user» from "../x86-user/lean"
target confine.o pkg : System.FilePath := compile pkg "confine"
target host.o pkg : System.FilePath := compile pkg "host"
target maps.o pkg : System.FilePath := compile pkg "maps"
target timers.o pkg : System.FilePath := compile pkg "timers"
