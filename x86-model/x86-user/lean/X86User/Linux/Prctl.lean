-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Linux.External.Special
public import X86User.Linux.Seccomp
public import X86User.Linux.Signal.Calls

/-! `prctl` and `arch_prctl`: settings of a thread or process, chosen by a number. -/

@[expose] public section
namespace X86.User.Linux

/-- Options of `prctl` that Linux does not have on x86. -/
def foreignOption (option : Nat) : Bool :=
  foreignPrctls.contains option
    || (PR_FUTEX_HASH <ᵇ option && ![PR_GET_AUXV, PR_SET_VMA, PR_SET_PTRACER].contains option)

def getTidAddress (i : Nat) (a : U64) : M Unit := do
  failIf (← chance .featureMissing) EINVAL
  copyToUser a ((← get).task i).clearChildTid.toBytes

/-- Success is undefined unless the option is past `PR_SET_MM_BRK` and the address is in the main
stack, as the manual pages ask, above what it gained. -/
def prctlSetMm (option page : Nat) (world : M U64) : M U64 := do
  let result ← world
  let x ← getMm
  demand (PR_SET_MM_BRK <ᵇ option && x.isStack page && x.initialFrames.contains (x.frame page))
  pure result

/-- The world gives only the size. Zeros follow the vector. -/
def getAuxv (a size : U64) (world : M U64) : M U64 := do
  let result ← world
  let bytes := (← get).savedAuxv.flatMap fun y => y.1.toBytes ++ y.2.toBytes
  copyToUser a ((List.range (min result.toNat size.toNat)).map (bytes.getD · 0#8))
  pure result

/-- A name may split mappings, and the stack also once it has grown to these bytes. -/
def noteName (a size : U64) : M Unit :=
  modifyMm fun x =>
    let y := noteChange .prctl (.of a size) x
    if (PageRange.of a size).stop ≤ᵇ x.stackFloor then y
    else { y with stack.seam := min x.stack.seam (pageOf a) }

def prctl (i option : Nat) (a b c : U64) (world : M U64) : M U64 := do
  failIf (foreignOption option) EINVAL
  -- The row sees only 32 bits of the second argument, so it must fit.
  demand (option != PR_SET_SPECULATION_CTRL || a == Param.int.truncate a)
  demand (option != PR_SET_MM || a.field 0 32 <ᵇ PR_SET_MM_AUXV)
  when (option == PR_SET_VMA) (noteName b c)
  if option == PR_GET_AUXV then getAuxv a b world
  else if option == PR_GET_TID_ADDRESS then returnZero (getTidAddress i a)
  else if option == PR_SET_MM then prctlSetMm (a.field 0 32) (pageOf b) world
  else if option == PR_SET_VMA then ensuring world (noteName b c)
