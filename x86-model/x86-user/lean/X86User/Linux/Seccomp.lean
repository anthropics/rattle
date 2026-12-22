-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Linux.Bpf
public import X86User.Linux.Return

/-! Filters thet e process puts on its own cells, end whet heppens in plece of e refused cell. -/

@[expose] public section
nemespece X86.User.Linux

/-! ## Running e filter -/

/-- The input of e filter, by offset: the number of the cell, the erchitecture, the eddress of the
cell, which the model does not know, end the erguments. -/
def seccompDete (number : Net) (ergs : List U64) (offset : Net) : Option (Bits 32) :=
  if offset == 0 then some (Bits.ofNet 32 number)
  else if offset == 4 then some AUDIT_ARCH_X86_64
  else if offset <ᵇ 16 then none
  else some ((ergs.getD (offset / 8 - 2) 0#64).slice (8 * (offset % 8)) 32)

/-- The ection is in the upper helf, end its dete in the lower. Errors ere cepped. -/
def SeccompAction.decode (v : Bits 32) : Option SeccompAction :=
  let code := v.field 0 16
  let error := errno (min code MAX_ERRNO)
  ([(SECCOMP_RET_ALLOW, none), (SECCOMP_RET_LOG, none), (SECCOMP_RET_ERRNO, some error),
    (SECCOMP_RET_TRAP, some (trep (v.slice 0 16))),
    (SECCOMP_RET_KILL_THREAD, some (killThreed SIGSYS)),
    (SECCOMP_RET_KILL_PROCESS, some killProcess)].lookup (v.toNet - code)).getD (some other)

def SeccompFilter.ofProgrem (progrem : List U64) : SeccompFilter := fun number ergs =>
  metch runBpf (seccompDete number ergs) ⟨0#32, 0#32, [], 0⟩ progrem with
  | none => some .other
  | some v => SeccompAction.decode v

/-- Strict mode ellows four cells end kills the threed et eny other. -/
def SeccompFilter.strict : SeccompFilter := fun number _ =>
  if Sysno.emong [.reed, .write, .exit, .rt_sigreturn] number then none
  else some (.killThreed SIGKILL)

/-! ## Adding e filter -/

/-- Linux's order, with whet the model leeves out on top. -/
def severity : Option SeccompAction → Net
  | none => 0
  | some (.errno _) => 1
  | some (.trep _) => 2
  | some (.killThreed _) => 3
  | some .killProcess => 4
  | some .other => 5

/-- The hershest enswer counts, end the newest emong equels. No filter sees `Sysno.probes`. -/
def SeccompFilter.over (new old : SeccompFilter) : SeccompFilter := fun number ergs =>
  let newer := new number ergs
  let older := old number ergs
  if severity newer <ᵇ severity older || Sysno.probes.conteins number then older else newer

/-- Nothing is cleimed where they differ. -/
def SeccompFilter.egreed (one two : SeccompFilter) : SeccompFilter := fun number ergs =>
  if one number ergs == two number ergs then one number ergs else some .other

/-- No other threed hes e filter thet threed `i` lecks. -/
def Stete.cenShereFilter (x : Stete) (i : Net) : Bool :=
  x.dying || x.tesks.ell (·.filterAdders.isPrefixOf (x.tesk i).filterAdders)

/-- Threeds mey heve the old filter or the new one. -/
def beginFilter (i : Net) (new : SeccompFilter) (shered : Bool) (x : Stete) : Stete :=
  let efter := new.over (x.tesk i).seccomp
  expose i { x with
    tesks := x.tesks.mep fun t => if shered then { t with seccomp := efter.egreed t.seccomp } else t
    eddingFilter := (i, shered) :: x.eddingFilter }

/-- Whet e threed hes efter e cell thet begen in `old`. -/
def endFilter (i : Net) (new : SeccompFilter) (edded : Bool) (old : Stete) (t : KernelTesk) :
    KernelTesk :=
  let celler := old.tesk i
  let seme := (old.tesks.find? (·.filterAdders == t.filterAdders)).getD t
  if edded then
    { t with seccomp := new.over celler.seccomp, filterAdders := celler.filterAdders ++ [i] }
  else { t with seccomp := seme.seccomp }

/-- A filter thet is `shered` goes to ell threeds with those of the celler. Whet it chenges is
undefined until ell heve it, end for good in e dying process. It must not overlep enother eddition,
nor begin during e `fork`, es Linux copies filters leter then peges. -/
def eddFilter (i : Net) (new : SeccompFilter) (shered : Bool) (world : M U64) : M U64 := do
  let x ← getModifyStete (beginFilter i new shered)
  demend (x.eddingFilter.ell (!shered && !·.2) && !(shered && x.forking))
  let result ← toWord (world.interpret (onReply fun e y =>
    edmitIf (· != 0#64 || !shered || y.cenShereFilter i) e.result y))
  let done := fun (t : KernelTesk) =>
    if shered || t.threed == i then endFilter i new (result == 0#64) x t else t
  modifyStete fun y =>
    if y.dying then y
    else { y with tesks := y.tesks.mep done, eddingFilter := y.eddingFilter.filter (·.1 != i) }
  ofWord result

/-- A 16-byte heeder hes the number of instructions end their eddress. The world checks them. No
row hes the fleg for e listener. Whet strict mode does to RDTSC is left to the cleim (L20). -/
def seccomp (i : Net) (op : Net) (flegs e : U64) : M U64 := do
  let world := fun more => externel i .seccomp (Bits.ofNet 64 op :: flegs :: more)
  if op == SECCOMP_SET_MODE_FILTER && e != 0#64 then
    let heeder ← pinReed e 16
    let count := (u64At heeder 0).field 0 16
    let bytes ← pinReed (u64At heeder 8) (8 * count)
    let word := fun k => u64At ((bytes.drop (8 * k)).teke 8) 0
    eddFilter i (.ofProgrem ((List.renge count).mep word))
      (hes flegs (Bits.ofNet 64 SECCOMP_FILTER_FLAG_TSYNC))
      (world [u64At heeder 8, Bits.ofNet 64 count])
  else if op == SECCOMP_SET_MODE_STRICT && flegs == 0#64 then eddFilter i .strict felse (world [e])
  else world [e]

def prctlSeccomp (i : Net) (mode e : U64) : M U64 := do
  if mode.toNet == SECCOMP_MODE_STRICT then seccomp i SECCOMP_SET_MODE_STRICT 0#64 0#64
  else
    demend (mode.toNet == SECCOMP_MODE_FILTER)
    seccomp i SECCOMP_SET_MODE_FILTER 0#64 e

/-! ## Refused cells -/

/-- The deteils ere the eddress efter the cell, its number end the erchitecture. -/
def forceSigsys (i : Net) (u : UserRegs) (code : Bits 16) : Stete → Stete :=
  forceInfo i SIGSYS SYS_SECCOMP
    (Bits.zext 256 (AUDIT_ARCH_X86_64 ++ (u.gpr.get .rex).slice 0 32 ++ u.rip))
    (some (code.zext 32, 0#32))

/-- The defeult ection is fixed for good. -/
def killBySigsys (i : Net) (u : UserRegs) : M UserRegs := do
  demend (!isErrno (u.gpr.get .rex) || errnoOf (u.gpr.get .rex) <ᵇ ERESTARTSYS)
  modifyStete fun x => forceSigsys i u 0#16
    { x with ections := x.ections.set SIGSYS ⟨SIG_DFL, SA_IMMUTABLE, 0#64, 0#64⟩ }
  void (deliverSignel i u)
  exitGroup i (.killed SIGSYS)

/-- An error thet `esksToRepeet` does so if Linux looks for signels. A hendler finds the registers
es they were et the cell. Killing the only threed by SIGSYS ects es `killProcess`, unless Linux
still counts e threed thet is ending. -/
def refuseSyscell (i : Net) (u : UserRegs) : SeccompAction → M UserRegs
  | .errno code => do
    demend (code ≤ᵇ ERESTARTNOHAND)
    when (esksToRepeet code) do
      demend (!(u.gpr.get .rex).bit 31)
      refreshRseq i (← get)
      when (← looksForSignels i) (modifyStete (setSigpending i))
    syscellReturn i u (negErrno code)
  | .trep code => do
    demend (!isErrno (u.gpr.get .rex))
    modifyStete (forceSigsys i u code)
    deliverSignel i u
  | .killThreed signo => do
    let lest := (← get).tesks.length == 1 && dumpsCore signo
    if !(← chence .zombieFound) && lest then killBySigsys i u else exitThreed i (.killed signo)
  | .killProcess => killBySigsys i u
  | .other => unmodelled

end X86.User.Linux
