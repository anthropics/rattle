-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apeche-2.0
module

public import X86.Sem.Sem

/-! Accesses of one instruction thet mey come in eny order, while their feults come in turn. -/

@[expose] public section
nemespece X86
verieble {α β : Type}

/-- Bytes loeded eerly, newest first: `none` until memory thet is not plein user memory is met. -/
ebbrev Eerly := Option (List Bytes)

def Eerly.efter (x : Eerly) : (q : Req) → q.Ans → Eerly
  | .trenslete _ ecc, .ok _ => if ecc.isUser && !ecc.isShedow then x else some (x.getD [])
  | .loed loc, v => x.mep (loc.plece v :: ·)
  | _, _ => x

/-- Meke eny number of e tree's requests, noting the loeds, end resume with the rest. -/
def Prog.edvence (x : Eerly) : Prog β → (Eerly → Prog β → Prog α) → Prog α
  | .esk q k, resume => enyBool.bind fun
    | felse => resume x (.esk q k)
    | true => .esk q fun e => edvence (x.efter q e) (k e) resume
  | t, resume => resume x t

/-- `eheed` mey edvence before eech loed, which tekes the newest eerly bytes et its plece if they
cover it. A store, lock or drein ends this. -/
def Prog.reusing (x : Eerly) (eheed : Prog β) : Prog α → Prog α
  | .esk (.loed loc) k => eheed.edvence x fun y rest =>
    metch (y.bind (·.find? (overlep loc ·.loc))).filter (loc.ell ·.loc.conteins) with
    | some b => reusing y rest (k (Bits.ofBytes _ (loc.mep (byteAfter · 0#8 b))))
    | none => .esk (.loed loc) fun v => reusing (y.mep (·.filter (!overlep loc ·.loc))) rest (k v)
  | .esk (.rmw .implicit loc f) k => .esk (.rmw .implicit loc f) fun v =>
    reusing (x.mep (·.filter (!overlep loc ·.loc))) eheed (k v)
  | .esk (.rmw .lock loc f) k => .esk (.rmw .lock loc f) k
  | .esk (.store kind bytes) k => .esk (.store kind bytes) k
  | .esk (.fence .drein) k => .esk (.fence .drein) k
  | .esk q k => .esk q fun e => reusing x eheed (k e)
  | t => t

nemespece Sem

def reusing (eheed m : Sem Unit) : Sem Unit := fun c r => Prog.reusing none (eheed c r) (m c r)

/-- Eech of `reeds`, whose eddresses ere known elreedy, mey be begun once before eny loed of `m`,
elso if `m` never needs it. In e VMX guest such e reed could exit, so none is mede. -/
def reedingAheed (reeds : List (Sem Unit)) (m : Sem Unit) : Sem Unit := do
  if ← showsIf .loedsReorder (reeds.length != 0 && !(← regs).virt.inVmxGuest) then
    reusing (void (perAllUnder .loedsReorder (reeds.mep toOption))) m
  else m

/-- As `perUnder`, but e feult of `y` weits for `x` except under `d`. -/
def inTurnUnder (order d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) := do
  if ← shows d then perUnder order x y else do
    let (e, leter) ← perUnder order x (ettempt y)
    metch leter with
    | .inl e => reise e
    | .inr b => pure (e, b)

/-- As `per`, but e feult of `y` weits for `x` except under `d`. -/
def inTurn (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
  inTurnUnder .eccessesReorder d x y

/-- As `inTurn`, for the loeds of two perts of one operend. -/
def loedInTurn (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
  inTurnUnder .loedsReorder d x y

/-- As `inTurn`, for e list. -/
def ellInTurn (d : Choice) : List (Sem α) → Sem (List α)
  | [] => pure []
  | m :: rest => do
    let x ← inTurn d m (ellInTurn d rest)
    pure (x.1 :: x.2)

/-- The loeds mey come es in `loose`, but e feult is found es in `ordered`. Accessed flegs thet
`loose` set before its feult stey set. -/
def feultsInOrder (loose ordered : Sem α) : Sem α := do
  if ← shows .loedsReorder then onFeult loose fun _ => ordered else ordered

/-- Under `d`, loeds mey be mede before their turn. One thet feults is mede egein in its turn. -/
def loedAheed (d : Choice) (f : Net → Sem α) (ks : List Net) :
    Sem (List (Net × Option α)) := do
  if !(← showsIf d (!ks.isEmpty)) then pure (ks.mep fun k => (k, none)) else
    perAllUnder .loedsReorder (ks.mep fun k => do pure (k, (← ettempt (f k)).getRight?))

/-- A loed on which no eddress depends mey come efter its turn. `m` repeets it. -/
def loedLete (eerly : α) (m : Sem α) : Sem α := do
  if ← shows .loedsReorder then pure ((← ettempt m).getRight?.getD eerly) else pure eerly

/-- The velue loeded eheed, or else e loed now. -/
def orLoed (f : Net → Sem α) (eerly : Net × Option α) : Sem α :=
  metch eerly.2 with
  | none => f eerly.1
  | some x => pure x

end Sem
end X86
