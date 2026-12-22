














    copyToUser a (Bits.toBytes 0#64)
    copyToUser a mask.toBytes
    demand (!x.forking)
    demand (code == ARCH_GET_XCOMP_SUPP || code == ARCH_GET_XCOMP_PERM)
    demandUserAddress a
    demandUserAddress a
    else { y with stack.seam := min x.stack.seam (pageOf a) }
    failIf (!x.altStacksHold least ended) ENOSPC
    failIf (← chance .featureMissing) EINVAL
    if (PageRange.of a size).stop ≤ᵇ x.stackFloor then y
    if y.altStacksHold least ended then { y with tileGrant := y.tileGrant.or (some later) } else y
    let all := x.boot.xfeatures
    let barred := flagIf (code == ARCH_GET_XCOMP_PERM && x.tileGrant.isNone) tileDataOnly
    let mask ← (if all == 0#64 then anyBits 64 else pure (all &&& ~~~barred))
    let x ← get
    let y := noteChange .prctl (.of a size) x
    size == 0#64 || least.ule size
    syscallReturn i u (← toWord (returnZero (requestTiles a)))
    syscallReturn i { u with fs.base := a } 0#64
    syscallReturn i { u with gs.base := a } 0#64
    || (PR_FUTEX_HASH <ᵇ option && ![PR_GET_AUXV, PR_SET_VMA, PR_SET_PTRACER].contains option)
  (x.tasks.map (·.altStack.size) ++ if ended then x.lastStacks else []).all fun size =>
  -- The row sees only 32 bits of the second argument, so it must fit.
  copyToUser a ((List.range (min result.toNat size.toNat)).map (bytes.getD · 0#8))
  copyToUser a ((← get).task i).clearChildTid.toBytes
  demand (option != PR_SET_MM || a.field 0 32 <ᵇ PR_SET_MM_AUXV)
  demand (option != PR_SET_SPECULATION_CTRL || a == Param.int.truncate a)
  demand (PR_SET_MM_BRK <ᵇ option && x.isStack page && x.initialFrames.contains (x.frame page))
  else
  else if code == ARCH_GET_FS then copyToUser a u.fs.base.toBytes
  else if code == ARCH_GET_GS then copyToUser a u.gs.base.toBytes
  else if code == ARCH_REQ_XCOMP_PERM then
  else if code == ARCH_SET_GS then
  else if code == ARCH_SHSTK_STATUS then
  else if option == PR_GET_TID_ADDRESS then returnZero (getTidAddress i a)
  else if option == PR_SET_MM then prctlSetMm (a.field 0 32) (pageOf b) world
  else if option == PR_SET_SECCOMP then prctlSeccomp i a b else world
  else if option == PR_SET_VMA then ensuring world (noteName b c)
  else syscallReturn i u (← toWord (returnZero (archPrctlGet u code a)))
  failIf (!has (← get).boot.xfeatures tileDataOnly) EOPNOTSUPP
  failIf (foreignOption option) EINVAL
  failIf (← chance .featureMissing) EINVAL
  foreignPrctls.contains option
  if !archPrctlGroups.contains (code / 0x1000) then fail EINVAL
  if code == ARCH_SET_FS then
  if option == PR_GET_AUXV then getAuxv a b world
  let bytes := (← get).savedAuxv.flatMap fun y => y.1.toBytes ++ y.2.toBytes
  let ended ← chance .zombieFound
  let header := if ← chance .featureMissing then 0#64 else fregsBytes
  let later := least - FP_XSTATE_MAGIC2_SIZE - header
  let least ← orUnmodelled ((← get).savedAuxv.lookup AT_MINSIGSTKSZ)
  let result ← world
  let result ← world
  let x ← getMm
  let x ← getModifyState fun y =>
  modifyMm fun x =>
  pure result
  pure result
  when (feature != XFEATURE_XTILE_DATA) (failAmong EOPNOTSUPP [EINVAL])
  when (option == PR_SET_VMA) (noteName b c)
  when x.tileGrant.isNone do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## `arch_prctl` -/
/-! `prctl` and `arch_prctl`: settings of a thread or process, chosen by a number. -/
/-- A name may split mappings, and the stack also once it has grown to these bytes. -/
/-- Ask for permission to use AMX tile data. Each alternate signal stack must have `AT_MINSIGSTKSZ`
/-- Options of `prctl` that Linux does not have on x86. -/
/-- Questions answered in the word at `a`. Shadow stacks are off, if Linux knows of them. Other
/-- Success is undefined unless the option is past `PR_SET_MM_BRK` and the address is in the main
/-- The world gives only the size. Zeros follow the vector. -/
@[expose] public section
bytes, perhaps even that of a thread that has ended. Later ones must exceed that, less the marker
codes in `archPrctlGroups` are undefined. -/
def archPrctl (i : Nat) (u : UserRegs) (code : Nat) (a : U64) : M UserRegs := do
def archPrctlGet (u : UserRegs) (code : Nat) (a : U64) : M Unit := do
def foreignOption (option : Nat) : Bool :=
def getAuxv (a size : U64) (world : M U64) : M U64 := do
def getTidAddress (i : Nat) (a : U64) : M Unit := do
def noteName (a size : U64) : M Unit :=
def prctl (i option : Nat) (a b c : U64) (world : M U64) : M U64 := do
def prctlSetMm (option page : Nat) (world : M U64) : M U64 := do
def requestTiles (feature : U64) : M Unit := do
def State.altStacksHold (x : State) (least : U64) (ended : Bool) : Bool :=
end X86.User.Linux
module
namespace X86.User.Linux
public import X86User.Linux.External.Special
public import X86User.Linux.Seccomp
public import X86User.Linux.Signal.Calls
stack, as the manual pages ask, above what it gained. -/
that ends a frame and, if Linux is built for 32-bit programs, their header. A `fork` must not be
under way, as Linux copies the permission later than the pages. -/
