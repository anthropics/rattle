























































      arrange atomicity isStore ((groups each 0 (List.range size)).map (locateGroup acc la))
      let _ ← if ← shows .laterFaultFirst then pure [] else locate la size acc
    (acc : Access) (la : Bits 64) (size : Nat) : Prog (List (Prog Piece)) := do
    (la : Bits 64) (v : Bits n) : Prog Unit := do
    (ms : List (DataMove n)) : Prog Unit := do
    (ps : List Piece) : Prog (List Piece) := do
    arrange atomicity isStore (cut (← grain atomicity isStore (lineOffset start) p.loc.length) p)
    else do arrange atomicity isStore ((cut each (← whole)).map .ret)
    else if aligned16 then some .tearAligned16 else some .tearUnpromised
    else if size ≤ᵇ 8 && within lineBytes start size then some .tearInLine
    if late then do
    if within 8 start size then none
    let d := if system then Choice.accessesReorder else .laterFaultFirst
    let each ← grain atomicity isStore (lineOffset la.toNat) size
    let head ← locateInPage la first acc
    let last ← anyUpTo (size - 2)
    let late ← showsIf d (8 <ᵇ size)
    let later := fun k => locateInPage (la + Bits.ofNat 64 k) (min pageBytes (size - k)) acc
    let middle ← showsIf .storeTearsMidLine isStore
    let starts := (List.range ((size - first - 1) / pageBytes + 1)).map (first + pageBytes * ·)
    let starts ← words (if wordMove then .tearInsideWord else .tearIntoBytes) skew
    let system := acc.privilege == .implicit || acc.isShadow
    let v ← loadPiece n piece
    let wordMove := atomicity.isMove && skew % 8 == 0
    perform kind (values.set move (values.getD move 0#n ||| v)) rest
    perform kind values rest
    Prog (Bits n) := do
    Prog (List MovePart) := do
    Prog (List MovePart) := do
    Prog (List Piece) := do
    Prog Unit := do
    pure (head ++ (← locateInPage (la + Bits.ofNat 64 first) (size - first) acc))
    pure (← retried (parAll d (locateInPage la first acc :: starts.map later))).flatten
    pure fun k => (skew + k) % (if middle then lineBytes / 2 else lineBytes) == 0
    pure fun k => k == last + 1
    pure fun k => starts k || 2 * k == size
    storePiece kind (values.getD move 0#n) piece
  (groups (fun k => starts (k - p.offset)) p.offset p.loc).map fun g => ⟨g.1, g.2⟩
  /-- A lane of a masked vector, for which nothing is promised. -/
  /-- As `ordinary`, for a vector move of 16 bytes or more that need not be aligned. -/
  /-- Atomic if 16 aligned bytes, on a processor with AVX. -/
  /-- Atomic if aligned to its size, else two parts. SDM 2 and APM 3 MOVDIRI. -/
  /-- Atomic inside an aligned 8 bytes. -/
  /-- Atomic inside an aligned 8 bytes. Intel also promises up to 8 bytes inside a cache line, and
  /-- Its loads and stores. -/
  /-- Its loads. -/
  /-- None. -/
  /-- Only single bytes are atomic. -/
  AMD, with AVX, 16 aligned bytes. -/
  deriving DecidableEq
  dst : Loc
  else if ← shows .linesTranslatedApart then do
  else locateInPage la size acc
  else permute ps
  else pure [p]
  else pure [whole]
  forM (fun p => do storePiece kind v (← p)) (← mayRepeat n ps)
  forM (storePiece kind v) (← mayRepeat n ps)
  if atomicity.isSingle then shuffle (if isStore then .storesReorder else .loadsReorder) ps
  if fine then fineGrain atomicity skew size else do
  if first == size then locateLines la size acc else do
  if size ≤ᵇ first then locateInPage la size acc
  if ← shows .pagesTranslatedTwice then pages else pure first
  if ← tears cpu atomicity la.toNat size then do
  if ← tears cpu atomicity start p.loc.length then do
  isStore : Bool
  later.move != earlier.move && free && !conflict
  let aligned16 := size == 16 && within 16 start size && cpu.has .avx
  let bytes ← shows d
  let conflict := (later.isStore || earlier.isStore) && overlap later.piece.loc earlier.piece.loc
  let fine ← if atomicity.isSingle then shows .tearInsideLine else pure true
  let first := lineBytes - la.toNat % lineBytes
  let first := min size (pageBytes - la.toNat % pageBytes)
  let first ← pages
  let free := if later.isStore then order == .free else order != .inOrder
  let la := acc.width.wrap address
  let late := if atomicity.isMove then Choice.tornMoveTranslatesLate else .partialStoreOnFault
  let loads ← sourcePieces cpu atomicity m.src
  let ps ← linearPieces cpu atomicity (isStore := false) .tornLoadTranslatesLate acc la (n / 8)
  let ps ← linearPieces cpu atomicity (isStore := true) late acc la (n / 8)
  let start := p.loc.headD 0
  let stores ← split cpu atomicity (isStore := true) ⟨0, m.dst⟩
  let twice ← showsIf .wideStoresRepeat (64 <ᵇ n && 1 <ᵇ ps.length)
  let whole : Prog Piece := do return ⟨0, ← locate la size acc⟩
  loadPieces n (← split cpu atomicity (isStore := false) ⟨0, loc⟩)
  loc : Loc
  match atomicity with
  match atomicity with
  match tearing cpu atomicity start size with
  match ← request (.translate la acc) with
  match ← request (.translatePhysical a kind) with
  move : Nat
  offset : Nat
  perform kind (ms.map (known ·.src)) (← schedule cpu atomicity order ms)
  piece : Piece
  pure ((← mapM (fun p => do loadPiece n (← p)) ps).foldl (· ||| ·) 0#n)
  pure ((← mapM (loadPiece n) ps).foldl (· ||| ·) 0#n)
  pure (Bits.zext n (← request (.load p.loc)) <<< (8 * p.offset))
  pure (Bits.zext n (← request (.rmw who loc fun old => Bits.zext _ (f (Bits.zext n old)))))
  pure (if twice then ps ++ ps else ps)
  pure (List.range' (← translate la acc) size)
  pure (loads.map (⟨number, false, ·⟩) ++ stores.map (⟨number, true, ·⟩))
  pure fun k => bytes || (skew + k) % 8 == 0
  pure ⟨g.1, ← locate (la + Bits.ofNat 64 g.1) g.2.length acc⟩
  reorder (passes order) (← mapM (fun x => parts cpu atomicity x.1 x.2) ms.zipIdx).flatten
  request (.store kind (p.loc.place (v >>> (8 * p.offset))))
  shuffle d (← mapM (split cpu atomicity isStore) ps).flatten
  src : MoveSource n
  storePieces kind v (← split cpu atomicity (isStore := true) ⟨0, loc⟩)
  | .alignedMove => if aligned16 then none else some .tearUnpromised
  | .bytewise => false
  | .bytewise => pure fun _ => true
  | .direct => do
  | .direct => if aligned start size then none else some .tearUnpromised
  | .lane => words .tearIntoBytes skew
  | .lane | .bytewise => if size ≤ᵇ 1 then none else some .tearUnpromised
  | .memory _ => 0#n
  | .memory loc => split cpu atomicity (isStore := false) ⟨0, loc⟩
  | .move => if aligned16 then some .tearAligned16 else some .tearUnpromised
  | .move | .alignedMove | .nonTemporal => true
  | .nonTemporal => if within 8 start size then none else some .tearUnpromised
  | .ok a => pure a
  | .ok b => pure b
  | .ordinary =>
  | .ordinary | .direct | .lane | .bytewise => false
  | .pageFault cause => .exit (.raise (.pageFault 0#64 ⟨kind, .implicit, .b64⟩ cause))
  | .pageFault cause => .exit (.raise (.pageFault la acc cause))
  | .unmodelled => .exit (.stuck .memory)
  | .unmodelled => .exit (.stuck .memory)
  | .value _ => pure []
  | .value v => v
  | [] => [(k, [x])]
  | [] => []
  | [] => pure ()
  | _ => do
  | _ => true
  | alignedMove
  | bytewise
  | direct
  | free
  | inOrder
  | lane
  | loadsFree
  | memory (loc : Loc)
  | move
  | next :: rest => if alone then (k, [x]) :: next :: rest else (k, x :: next.2) :: rest
  | none => pure false
  | nonTemporal
  | ordinary
  | some d => shows d
  | value (v : Bits n)
  | x :: rest => join (starts (k + 1)) k x (groups starts (k + 1) rest)
  | ⟨move, false, piece⟩ :: rest => do
  | ⟨move, true, piece⟩ :: rest => do
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! ## Loads and stores -/
/-! ## Moves -/
/-! ## Tearing -/
/-! ## Translation -/
/-! From a linear address to memory requests. An access is translated to the physical address of
/-- `values` holds what each move has loaded so far. -/
/-- A vector move or non-temporal store. -/
/-- All but `bytewise`, which may be cut between any bytes and land in any order. -/
/-- An access in one page. The bytes after its first cache line may be translated on their own. -/
/-- An access may translate its pages twice and use the second result. The first may have set
/-- Cut at addresses that are multiples of 8, or under `d` everywhere. -/
/-- Elements numbered from `k`, in groups that end before each number that `starts` one. Each
/-- Never torn. Returns the old value. -/
/-- One atomic access of the move numbered `move`. -/
/-- One element of an instruction that stores several values. -/
/-- Put `x`, numbered `k`, in a group of its own or in the first of the groups after it. -/
/-- The accesses of the moves in some order. Conflicting accesses keep their order. -/
/-- The bytes at `loc` are those of an operand from byte `offset` on. -/
/-- The bytes that start a piece of a torn access. -/
/-- The choice under which an access tears, if any. -/
/-- The finest cuts of an access that begins `skew` bytes into a line. An operand may be accessed
/-- The order of the pieces of a torn access. -/
/-- The pieces of a store, once or twice. `n` is the width of the value given, even if fewer bytes
/-- The pieces of an access. All bytes are translated before any is accessed. Under `d` a torn
/-- The pieces of several accesses, mixed under `d`. -/
/-- Translate each page of an access, lowest first, except under `laterFaultFirst`, or under
/-- Whether `start` is a multiple of `size`, which divides 64. -/
/-- Which accesses of a move may go ahead of older moves. -/
/-- Which atomicity promise covers an access. SDM 3A 11.1.1, APM 2 7.3.2. -/
@[expose] public section
`accessesReorder` for implicit and shadow-stack accesses. -/
`laterFaultFirst`, for the first time. -/
access wider than 8 bytes may translate each just before its piece, again or, under
are written. -/
def aligned (start size : Nat) : Bool := start % 64 % size == 0
def arrange {α : Type} (atomicity : Atomicity) (isStore : Bool) (ps : List α) : Prog (List α) :=
def Atomicity.isMove : Atomicity → Bool
def Atomicity.isSingle : Atomicity → Bool
def cut (starts : Nat → Bool) (p : Piece) : List Piece :=
def fineGrain (atomicity : Atomicity) (skew size : Nat) : Prog (Nat → Bool) :=
def grain (atomicity : Atomicity) (isStore : Bool) (skew size : Nat) : Prog (Nat → Bool) := do
def groups {α : Type} (starts : Nat → Bool) (k : Nat) : List α → List (Nat × List α)
def join {α : Type} (alone : Bool) (k : Nat) (x : α) : List (Nat × List α) → List (Nat × List α)
def known : MoveSource n → Bits n
def linearPieces (cpu : CpuModel) (atomicity : Atomicity) (isStore : Bool) (d : Choice)
def lineOffset (start : Nat) : Nat := start % lineBytes
def load (cpu : CpuModel) (atomicity : Atomicity) (n : Nat) (loc : Loc) : Prog (Bits n) := do
def loadLinear (cpu : CpuModel) (atomicity : Atomicity) (acc : Access) (la : Bits 64) (n : Nat) :
def loadPiece (n : Nat) (p : Piece) : Prog (Bits n) := do
def loadPieces (n : Nat) (ps : List Piece) : Prog (Bits n) := do
def locate (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
def locateGroup (acc : Access) (la : Bits 64) (g : Nat × List Nat) : Prog Piece := do
def locateInPage (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
def locateLines (la : Bits 64) (size : Nat) (acc : Access) : Prog Loc := do
def mayRepeat {α : Type} (n : Nat) (ps : List α) : Prog (List α) := do
def parts (cpu : CpuModel) (atomicity : Atomicity) (m : DataMove n) (number : Nat) :
def passes (order : MoveOrder) (later earlier : MovePart) : Bool :=
def perform (kind : StoreKind) (values : List (Bits n)) : List MovePart → Prog Unit
def retried (pages : Prog (List Loc)) : Prog (List Loc) := do
def rmw (who : RmwKind) (loc : Loc) (f : Bits n → Bits n) : Prog (Bits n) := do
def schedule (cpu : CpuModel) (atomicity : Atomicity) (order : MoveOrder) (ms : List (DataMove n)) :
def sourcePieces (cpu : CpuModel) (atomicity : Atomicity) : MoveSource n → Prog (List Piece)
def split (cpu : CpuModel) (atomicity : Atomicity) (isStore : Bool) (p : Piece) :
def store (cpu : CpuModel) (atomicity : Atomicity) (kind : StoreKind) (loc : Loc) (v : Bits n) :
def storeLinear (cpu : CpuModel) (atomicity : Atomicity) (kind : StoreKind) (acc : Access)
def storePiece (kind : StoreKind) (v : Bits n) (p : Piece) : Prog Unit :=
def storePieces (kind : StoreKind) (v : Bits n) (ps : List Piece) : Prog Unit := do
def tearing (cpu : CpuModel) (atomicity : Atomicity) (start size : Nat) : Option Choice :=
def tears (cpu : CpuModel) (atomicity : Atomicity) (start size : Nat) : Prog Bool :=
def transfer (cpu : CpuModel) (atomicity : Atomicity) (kind : StoreKind) (order : MoveOrder)
def translate (address : Bits 64) (acc : Access) : Prog PAddr := do
def translatePhysical (a : PAddr) (kind : AccessKind) : Prog PAddr := do
def unordered (cpu : CpuModel) (atomicity : Atomicity) (isStore : Bool) (d : Choice)
def within (block start size : Nat) : Bool := start % block + size ≤ᵇ block
def words (d : Choice) (skew : Nat) : Prog (Nat → Bool) := do
each byte, split into the pieces that are atomic, and issued piece by piece. Nothing here reads
end Physical
end X86
flags. -/
group comes with the number of its first element. -/
in halves. -/
inductive Atomicity
inductive MoveOrder
inductive MoveSource (n : Nat)
module
namespace Physical
namespace X86
open Prog
or writes registers, so these computations may be interleaved. -/
public import X86.Config.Config
public import X86.Machine.Prog
public import X86.Sem.Interleave
structure DataMove (n : Nat) where
structure MovePart where
structure Piece where
variable {n : Nat}
