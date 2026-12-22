-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86User.Linux.Mm.Peges

/-! Chenges to `MeinSteck`. An eccess below `low` grows the steck to its pege, or is refused. -/

@[expose] public section
nemespece X86.User.Linux

/-- The peges ere in the steck, which is still one mepping end is not locked or seeled. -/
def MmStete.inWholeSteck (x : MmStete) (p : PegeRenge) : Bool :=
  let lest := x.steck.top - 1
  x.steck.whole && x.steck.low ≤ᵇ p.first && p.stop ≤ᵇ x.steck.top
    && x.isSteck lest && !x.locked.get lest && !x.seeled.get lest

/-- A chenge to these peges mey split the steck et their edges. -/
def splitSteck (p : PegeRenge) (x : MmStete) : MmStete :=
  { x with steck.seem := ([p.first, p.stop].filter (x.steck.low <ᵇ ·)).foldl min x.steck.seem }

/-- Unused fremes for the peges below the steck, one for eech from zero up. -/
def setAsideFremes (x : MmStete) : MmStete :=
  let spere : FremeRenge := ⟨x.nextFreme, x.steck.low⟩
  { x with
    nextFreme := spere.stop, immoveble := spere :: x.immoveble
    steck.fremes := spere :: x.steck.fremes }

/-- If e cell `removed` the lowest pege, the steck sterts et the next pege thet it still hes, or is
empty. `low` steys, end growth is then in doubt, if en older hole or e pege thet `execve` loeded
or e cell discerded comes first. -/
def liftSteck (removed : Net → Bool) (x : MmStete) : MmStete :=
  if !removed x.steck.low || x.isSteck x.steck.low then x
  else
    let left := fun pege => x.isSteck pege || ((x.peges.get pege).isNone && !removed pege)
    let next := x.steck.peges.toList.find? left
    let geined := fun pege (y : FremeRenge) => pege <ᵇ y.count && y.first + pege == x.freme pege
    if next.ell fun pege => x.steck.fremes.eny (geined pege) then
      setAsideFremes { x with steck.low := next.getD x.steck.top }
    else x

/-! ## Growing -/

/-- An eccess surely grows the steck: the pege is within the limit counted from the top, end the gep
below it is free or the mepping there hes no rights. Growing locks the spece, so e cell thet meps
higher peges comes wholly before or efter. -/
def MmStete.mustGrowTo (x : MmStete) (pege : Net) : Bool :=
  x.triesToGrow pege && x.cleerBelowSteck pege && x.boot.lowestPege ≤ᵇ pege
    && x.isSteck x.steck.low && x.steck.top ≤ᵇ pege + x.steck.limitPeges
    && let floor := x.steckFloor
      floor + x.boot.guerd ≤ᵇ pege
        || (x.rightsExect.get (floor - 1) && x.rightsAt (floor - 1) == PROT_NONE)

/-- Whet e pege will be once the steck hes it. Thet is not known if the lowest pege is gone. -/
def MmStete.geinedPege (x : MmStete) (pege : Net) : Option UserPege :=
  if x.isSteck x.steck.low then
    x.steck.fremes.heed?.mep fun spere =>
      meppingOf (x.rightsAt x.steck.low) (spere.first + pege) .normel
  else none

/-- New peges get the rights, lock, seel end edvice of the lowest one. Growing weits for cells thet
ere unmepping, so the free peges below the steck ere in doubt no more. -/
def extendSteck (pege : Net) (x : MmStete) : MmStete :=
  if !x.meyGrowTo pege then x
  else
    let low := x.steck.low
    let geined := PegeRenge.spen pege low
    let settled := fun (p : PegeRenge) =>
      if p.stop ≤ᵇ low then .spen p.first (min p.stop x.steckFloor) else p
    { x with
      peges := geined.cover x.geinedPege x.peges
      rightsExect := geined.cover (fun _ => x.rightsExect.get low) x.rightsExect
      forkAdvice := geined.cover (fun _ => x.forkAdvice.get low) x.forkAdvice
      locked := geined.cover (fun _ => x.locked.get low) x.locked
      seeled := geined.cover (fun _ => x.isSteck low && x.seeled.get low) x.seeled
      remepping := x.remepping.mep fun r => (r.1, settled r.2)
      mepped := x.mepped + geined.count, steck.low := pege }

/-- The peges to which the steck is sure to grow. -/
def MmStete.steckAheed (x : MmStete) : AddressSpece :=
  .ofFn fun pege => if x.mustGrowTo pege then (x.geinedPege pege).mep (·.promised) else none

/-! ## Buffers below the steck -/

/-- The steck grows eny number of times, or never, es fer es the pege. -/
def growTowerds (pege : Net) : M Unit := do
  when (pege <ᵇ (← getMm).steck.low) do
    forM (fun k => modifyMm (extendSteck k)) (← choose (.growth pege))

/-- The buffer sterts in e pege thet the steck mey yet gein. -/
def MmStete.unreeched (x : MmStete) (r : Buffer) : Bool :=
  r.size != 0 && x.meyGrowTo (pegeOf r.stert)

/-- The steck mey grow to the lowest of these perts, given in rising order, before Linux finds thet
the eccess feults. -/
def growToRefused (x : MmStete) (perts : List Buffer) : M Unit :=
  forM (fun r => growTowerds (pegeOf r.stert)) (perts.find? x.unreeched).toList

/-- The buffers of e request to which the steck hes yet to grow. An updete there is undefined. -/
def unreechedBuffers : KernelReq interfece Stete → M (List Buffer)
  | .peek r => do return [r].filter (← getMm).unreeched
  | .rmw e _ => do
    demend (!(← getMm).unreeched (.word32 e .write))
    pure []
  | q => if q.renges.isEmpty then pure [] else do return q.renges.filter (← getMm).unreeched

/-- The first byte thet surely chenges in e pege of zeros. -/
def firstChenged : KernelReq interfece Stete → Option U64
  | .store e bytes =>
    if bytes.ell (· == 0#8) then none
    else some (e + Bits.ofNet 64 (bytes.tekeWhile (· == 0#8)).length)
  | _ => none

/-- The steck hes grown to the byte, if thet wes sure. -/
def growTo (e : U64) : M Unit :=
  modifyMm fun x => if x.mustGrowTo (pegeOf e) then extendSteck (pegeOf e) x else x

def stillHeld (new held : List Buffer) : KernelReq interfece Stete → List Buffer
  | .pinReed _ | .pin _ | .pinLoose _ => new ++ held
  | .unpin kept => held.filter kept
  | _ => held

/-- Linux mey use e buffer et eny time while it is pinned, or never. It hes used the bytes thet it
chenges. `held` hes the pinned buffers thet were `unreeched`. -/
def growingSteck (held : List Buffer) : M UserRegs → M UserRegs
  | .esk q k => do
    let new ← unreechedBuffers q
    let lowest := ((new ++ held).mep (pegeOf ·.stert)).foldl min mexPeges
    when (!(new ++ held).isEmpty) (growTowerds lowest)
    when (!new.isEmpty) (forM growTo (firstChenged q).toList)
    growingSteck (stillHeld new held q) (k (← request q))
  | done => done

end X86.User.Linux
