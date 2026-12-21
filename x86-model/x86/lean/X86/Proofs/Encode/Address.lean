-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Proofs.Encode.Head

/-! Constants and addresses, written and read. -/

@[expose] public section
namespace X86.Encode
open Insn Decode DecodeM
variable {α β : Type} {s : DecodeState} {bs : List Byte}

def run (m : DecodeM α) (s : DecodeState) (bs : List Byte) :
    Option ((α × DecodeState) × List Byte) :=
  (m s).feed bs

theorem run_bind (m : DecodeM α) (f : α → DecodeM β) :
    run (m >>= f) s bs = (run m s bs).bind fun x => run (f x.1.1) x.1.2 x.2 := Parser.feed_bind ..
theorem run_pure (a : α) : run (pure a) s bs = some ((a, s), bs) := Parser.feed_ret ..
theorem run_state : run state s bs = some ((s, s), bs) := Parser.feed_ret ..
theorem run_change (f) : run (change f) s bs = some (((), f s), bs) := Parser.feed_ret ..
theorem run_parse (p : Parser α) :
    run (parse p) s bs = (p.feed bs).map fun x => ((x.1, s), x.2) := by
  simp only [run, parse, Parser.feed_bind, Parser.feed_ret]; cases p.feed bs <;> rfl
theorem run_invalid : run (DecodeM.invalid : DecodeM α) s bs = none := by cases bs <;> rfl
theorem run_mayReject (c) : run (mayReject c) s bs = none := by cases bs <;> rfl
theorem run_ite (c : Prop) [Decidable c] (p q : DecodeM α) :
    run (if c then p else q) s bs = if c then run p s bs else run q s bs := by split <;> rfl
theorem run_require (b) :
    run (DecodeM.require b) s bs = if b then some (((), s), bs) else none := by
  cases b <;> cases bs <;> rfl
theorem run_head : run head s bs = some ((s.head, s), bs) := Parser.feed_ret ..
theorem run_dialect : run dialect s bs = some ((s.dialect, s), bs) := Parser.feed_ret ..
theorem run_long : run in64BitMode s bs = some ((s.dialect.is64Bit, s), bs) := Parser.feed_ret ..
theorem run_modrm {m} (e : s.head.modrm = some m) : run modrm s bs = some ((m, s), bs) := by
  simp [modrm, run_bind, run_head, e, run_pure]

def addressSizeOf (d : Dialect) (p67 : Bool) : Size16Up :=
  if p67 then (if d.mode.codeSize == .b32 then .b16 else .b32) else d.mode.codeSize

theorem run_addressSize :
    run DecodeM.addressSize s bs = some ((addressSizeOf s.dialect s.head.prefix67, s), bs) := by
  simp only [DecodeM.addressSize, run_bind, run_head, run_dialect, Option.bind_some, addressSizeOf]
  cases s.head.prefix67 <;> cases s.dialect.mode.codeSize <;> exact run_pure ..

def Width (n : Nat) : Prop := n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64

def valueOf (xs : List Byte) : Nat := xs.foldr (fun x v => x.toNat + 2 ^ 8 * v) 0

theorem valueOf_lt (xs) : valueOf xs < 2 ^ (8 * xs.length) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have : x.toNat < 256 := x.isLt
    show x.toNat + 256 * valueOf xs < 2 ^ (8 * xs.length + 8)
    rw [Nat.pow_add]; omega

theorem valueOf_lanes {n} (x : Bits n) (k j) :
    valueOf ((List.range' j k).map (x.lane 8)) = x.toNat / 2 ^ (8 * j) % 2 ^ (8 * k) := by
  induction k generalizing j with
  | zero => exact (Nat.mod_one _).symm
  | succ k ih =>
    have : (x.lane 8 j).toNat = x.toNat / 2 ^ (8 * j) % 2 ^ 8 := by
      simp [Bits.lane, Bits.slice, Bits.zext, Nat.shiftRight_eq_div_pow]
    show (x.lane 8 j).toNat + 2 ^ 8 * valueOf ((List.range' (j + 1) k).map _) = _
    rw [ih, this, Nat.mul_succ 8 k, Nat.add_comm (8 * k), Nat.pow_add, Nat.mod_mul,
      Nat.div_div_eq_div_mul, Nat.mul_succ 8 j, Nat.pow_add]

theorem valueOf_toBytes {n} (w : n % 8 = 0) (x : Bits n) : valueOf x.toBytes = x.toNat := by
  rw [Bits.toBytes, List.range_eq_range', valueOf_lanes, show 8 * (n / 8) = n by omega]
  simp

theorem ofBytes_toBytes {n} (w : n % 8 = 0) (m) (x : Bits n) :
    Bits.ofBytes m x.toBytes = x.zext m := by
  show Bits.ofNat m (valueOf _) = _
  rw [valueOf_toBytes w]; exact BitVec.ofNat_toNat ..

theorem length_toBytes {n} (x : Bits n) : x.toBytes.length = n / 8 := by simp [Bits.toBytes]
theorem zext_self {n} (x : Bits n) : x.zext n = x := BitVec.setWidth_eq x

theorem signed_sound {n bits} {v : Bits n} {xs} (w : Width bits)
    (e : signedBytes bits v = some xs) :
    ∃ y, (Parser.signed bits).feed (xs ++ bs) = some (y, bs) ∧ y.zext n = v := by
  simp [signedBytes] at e
  refine ⟨_, ?_, e.1⟩
  have : bits / 8 = xs.length := by simp [← e.2, Bits.toBytes]
  simp only [Parser.signed, Parser.feed_bind', this, Parser.feed_bytes, Option.bind_some,
    Parser.feed_pure]
  rw [← e.2, ofBytes_toBytes (by unfold Width at w; omega), zext_self]

theorem signed_complete {n bits x} (le : bits ≤ n) (le' : n ≤ 64)
    (e : (Parser.signed bits).feed bs = some x) :
    ∃ xs, signedBytes bits (x.1.zext n) = some xs ∧ bs.length = xs.length + x.2.length := by
  simp [Parser.signed, Parser.feed_bind', Parser.feed_pure, Option.bind_eq_some_iff] at e
  obtain ⟨a, b, e, rfl⟩ := e
  have : ((Bits.sext 64 (Bits.ofBytes bits a)).zext n).zext bits = Bits.ofBytes bits a := by
    ext i hi
    simp [Bits.zext, Bits.sext, BitVec.getElem_signExtend, hi, show i < n by omega,
      show i < 64 by omega]
  simp [signedBytes, this, Bits.toBytes, Parser.feed_bytes_eq e]

theorem unsigned_sound {n} (w : n % 8 = 0) (v : Bits n) :
    (Parser.unsigned n).feed (v.toBytes ++ bs) = some (v.zext 64, bs) := by
  simp only [Parser.unsigned, Parser.feed_bind', ← length_toBytes v, Parser.feed_bytes,
    Option.bind_some, Parser.feed_pure, ofBytes_toBytes w]

theorem zext_zext {n} (le : n ≤ 64) (v : Bits n) : (v.zext 64).zext n = v := by
  ext i hi
  simp [Bits.zext, show i < 64 by omega, hi]

theorem unsigned_complete {n x} (e : (Parser.unsigned n).feed bs = some x) :
    (x.1.zext n).zext 64 = x.1 ∧ bs.length = (x.1.zext n).toBytes.length + x.2.length := by
  simp [Parser.unsigned, Parser.feed_bind', Parser.feed_pure, Option.bind_eq_some_iff] at e
  obtain ⟨a, b, e, rfl⟩ := e
  refine ⟨BitVec.eq_of_toNat_eq ?_, by rw [length_toBytes]; exact Parser.feed_bytes_eq e⟩
  have lt : valueOf a < 2 ^ n := Nat.lt_of_lt_of_le (valueOf_lt a) (Nat.pow_le_pow_right (by decide)
    (by have := Parser.feed_bytes_length e; simp only at this; omega))
  have : BitVec.toNat (Bits.ofBytes 64 a) = valueOf a % 2 ^ 64 := BitVec.toNat_ofNat ..
  simp only [Bits.zext, BitVec.toNat_setWidth, this]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) lt), Nat.mod_mod]

theorem ofBytes_one (b : Byte) : Bits.ofBytes 8 [b] = b := by simp [Bits.ofBytes, Bits.ofList]
theorem signed8 (b) : (Parser.signed 8).feed (b :: bs) = some (Bits.sext 64 b, bs) := by
  simp [Parser.signed, Parser.bytes, Parser.feed_bind', Parser.feed_pure, Parser.feed_byte,
    ofBytes_one]
theorem signed0 : (Parser.signed 0).feed bs = some (0#64, bs) := by
  simp [Parser.signed, Parser.bytes, Parser.feed_bind', Parser.feed_pure]; rfl

theorem run_displacement {m} (e : s.head.modrm = some m) (noBase bits) :
    run (displacement noBase bits) s bs =
      if m.field 6 2 = 1 then ((Parser.signed 8).feed bs).map fun x =>
        ((x.1 * Bits.ofNat 64 (dispScale s.head s.tuple), s), x.2)
      else ((Parser.signed (if noBase || m.field 6 2 == 2 then bits else 0)).feed bs).map fun x =>
        ((x.1, s), x.2) := by
  simp [displacement, run_bind, run_state, run_modrm e, run_ite, run_parse, run_pure, dispScale]
  split
  · cases (Parser.signed 8).feed bs <;> rfl
  · rfl

/-- What a written displacement reads as. -/
def Displaces (scale bits : Nat) (noBase : Bool) (rb : RmBytes) (rm : Nat) (sib : List Byte)
    (disp : Bits 64) : Prop :=
  rb.rm = rm ∧ rb.modBits < 3 ∧ ∃ tail, rb.rest = sib ++ tail ∧ ∀ s m bs, s.head.modrm = some m →
    m.field 6 2 = rb.modBits → dispScale s.head s.tuple = scale →
    run (displacement noBase bits) s (tail ++ bs) = some ((disp, s), bs)

theorem displaced_sound {rm sib form scale bits disp rb} (w : Width bits)
    (e : displaced rm sib form scale bits disp = some rb) :
    (form ≠ 0 → rb.modBits ≠ 0) ∧ Displaces scale bits false rb rm sib disp := by
  simp only [displaced] at e
  split at e
  · cases e
    refine ⟨by simp_all, rfl, by simp, [], by simp, fun s m bs e f _ => ?_⟩
    simp_all [run_displacement e, signed0]
  split at e
  · cases e
    refine ⟨by simp, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
    simp_all [run_displacement e, signed8]
  · obtain ⟨xs, e', rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨by simp, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
    obtain ⟨y, a, b⟩ := signed_sound (bs := bs) w e'
    simp_all [run_displacement e, zext_self]

theorem baseless_sound {rm sib scale bits disp rb} (w : Width bits)
    (e : baseless rm sib bits disp = some rb) :
    rb.modBits = 0 ∧ Displaces scale bits true rb rm sib disp := by
  obtain ⟨xs, e', rfl⟩ := Option.map_eq_some_iff.1 e
  refine ⟨rfl, rfl, by simp, _, rfl, fun s m bs e f _ => ?_⟩
  obtain ⟨y, a, b⟩ := signed_sound (bs := bs) w e'
  simp_all [run_displacement e, zext_self]

theorem gpr_lt (r) : Gpr.number r < 32 := by cases r <;> decide
theorem ofNumber_number (r) : Gpr.ofNumber (Gpr.number r) = r := by cases r <;> rfl
theorem number_ofNumber : ∀ n < 32, Gpr.number (Gpr.ofNumber n) = n := by decide
theorem scale_lt (c) : Scale.shift c < 4 := by cases c <;> decide
theorem scale_code (c) : [Scale.x1, .x2, .x4][Scale.shift c]?.getD .x8 = c := by cases c <;> rfl

def originOf (x4 : Nat) (m : ModrmAddress) : AddrOrigin :=
  if m.ripRelative then .rip else .regs m.base (m.index.bind fun n =>
    if Gpr.ofNumber (n + x4) == .rsp then none else some (Index.mk (Gpr.ofNumber (n + x4)) m.scale))

def addressParser (sz : Size16Up) : DecodeM ModrmAddress :=
  if sz == .b16 then modrmAddress16 else modrmAddress32

theorem width16 : Width 16 := by simp [Width]
theorem width32 : Width 32 := by simp [Width]

/-- These bytes read as the address. -/
def Spells (d : Dialect) (h : Head) (scale : Nat) (p : DecodeM ModrmAddress) (xs : List Byte)
    (A : ModrmAddress) : Prop :=
  ∀ t o u bs, dispScale h t = scale →
    run p ⟨d, h, t, o, u⟩ (xs ++ bs) = some ((A, ⟨d, h, t, o, u⟩), bs)

/-- The ModRM byte holds the fields, if they fit. -/
def Holds (m : Byte) (rb : RmBytes) : Prop :=
  rb.modBits < 4 → rb.rm < 8 → m.field 6 2 = rb.modBits ∧ m.field 0 3 = rb.rm

theorem has_base {form low k f : Nat} (n : max form (flag (low == k)) ≠ 0 → f ≠ 0) :
    (f == 0 && low == k) = false := by
  cases e : low == k <;> simp_all [flag]

theorem ofNumber_low (r) : Gpr.ofNumber (Gpr.number r % 8 + upper (Gpr.number r)) = r := by
  cases r <;> rfl

theorem sib_fields (c) (index) {low} (_ : low < 8) :
    let b := byte (64 * Scale.shift c + 8 * (index % 8) + low)
    b.field 0 3 = low ∧ b.field 3 3 = index % 8 ∧ b.field 6 2 = Scale.shift c := by
  have := scale_lt c
  simp only [field_byte]; omega

section
variable {d : Dialect} {h : Head} {m : Byte} {how : Writing} {disp : Bits 64} {rb : RmBytes}
  (hm : h.modrm = some m) (mod : Holds m rb)
include hm mod

theorem withSib_sound {scale index base} (e : withSib how scale index disp base = some rb)
    (b : h.b = upper ((base.map Gpr.number).getD 0)) :
    rb.rm = 4 ∧ rb.modBits < 3 ∧
      Spells d h how.dispUnit modrmAddress32 rb.rest
        ⟨false, base, some (index % 8 + h.x), scale, disp⟩ := by
  cases base with
  | none =>
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width32 e
    have := mod (by omega) (by omega)
    refine ⟨rm, lt, fun t o u bs sc => ?_⟩
    simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, run_parse,
      Parser.feed_byte, sib_fields scale index (low := 5), scale_code, hm, this, rm, m0, rest, sc]
  | some base =>
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width32 e
    have := mod (by omega) (by omega)
    have nb := has_base m0
    refine ⟨rm, lt, fun t o u bs sc => ?_⟩
    simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, run_parse,
      Parser.feed_byte, sib_fields scale index (Nat.mod_lt (Gpr.number base) (by decide)),
      scale_code, hm, this, rm, nb, b, ofNumber_low, rest, sc]
    simpa using nb

theorem absolute_sound (e : baseless 5 [] 32 disp = some rb) :
    rb.rm = 5 ∧ rb.modBits < 3 ∧
      Spells d h how.dispUnit modrmAddress32 rb.rest ⟨d.is64Bit, none, none, .x1, disp⟩ := by
  obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width32 e
  have := mod (by omega) (by omega)
  refine ⟨rm, lt, fun t o u bs sc => ?_⟩
  simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, *]

theorem based_sound {base low} (l : low = Gpr.number base % 8) (n : low ≠ 4)
    (e : displaced low [] (max how.least (flag (low == 5))) how.dispUnit 32 disp = some rb)
    (b : h.b = upper (Gpr.number base)) :
    rb.rm = low ∧ rb.modBits < 3 ∧ Spells d h how.dispUnit modrmAddress32 rb.rest
      ⟨false, some base, none, byTwoBits m 6 .x1 .x2 .x4 .x8, disp⟩ := by
  obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width32 e
  have := mod (by omega) (by omega)
  have nb := has_base m0
  have hb : Gpr.ofNumber (low + h.b) = base := by rw [l, b, ofNumber_low]
  refine ⟨rm, lt, fun t o u bs sc => ?_⟩
  simp [modrmAddress32, run_bind, run_modrm, run_pure, run_head, run_long, run _ m, hm, this, rm,
    nb, hb, rest, sc, n]
  simpa using nb

omit hm mod in
theorem rm16_sound {base n} {index : Option Index}
    (one : ¬index.any fun i => Scale.shift i.scale != 0)
    (e : rm16 base (index.map (·.reg)) = some n) :
    n < 8 ∧ bit4 (((index.map (·.reg)).map Gpr.number).getD 0) = 0 ∧
      originOf 0 ⟨false, some base, [6, 7, 6, 7][n]?, .x1, disp⟩ = .regs (some base) index ∧
      [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][n]? = some base := by
  unfold rm16 at e
  rcases index with _ | ⟨i, _ | _ | _ | _⟩ <;> simp [Scale.shift] at one <;>
    split at e <;> cases e <;> cases ‹Option.map _ _ = _› <;> exact ⟨by decide, rfl, rfl, rfl⟩

theorem address16_sound {origin} (e : address16 how disp origin = some rb)
    (x4 : h.x4 = 16 * bit4 (((indexOf origin).map Gpr.number).getD 0)) :
    rb.rm < 8 ∧ rb.modBits < 3 ∧ ∃ A, originOf h.x4 A = origin ∧ A.base = baseOf origin ∧
      A.disp = disp ∧ Spells d h how.dispUnit modrmAddress16 rb.rest A := by
  simp only [address16] at e
  split at e
  · obtain ⟨m0, rm, lt, tail, rest, run⟩ := baseless_sound (scale := how.dispUnit) width16 e
    have := mod (by omega) (by omega)
    refine ⟨by omega, lt, ⟨false, none, none, .x1, disp⟩, rfl, rfl, rfl, fun t o u bs sc => ?_⟩
    simp [modrmAddress16, run_bind, run_modrm, run_pure, run _ m, *]
  · split at e; · cases e
    obtain ⟨n, hn, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨m0, rm, lt, tail, rest, run⟩ := displaced_sound width16 e
    obtain ⟨n8, low, origin, base⟩ := rm16_sound (disp := disp) ‹_› hn
    have := mod (by omega) (by omega)
    have nb := has_base m0
    rw [x4, indexOf, low]
    refine ⟨by omega, lt, _, origin, rfl, rfl, fun t o u bs sc => ?_⟩
    simp only [modrmAddress16, run_bind, run_modrm (s := ⟨d, h, t, o, u⟩) hm, Option.bind_some,
      this, rm, nb, base, rest]
    simp [run_pure, run _ m, hm, this, sc]
  · cases e

theorem address32_sound {origin} (e : address32 d.is64Bit how disp origin = some rb)
    (b : h.b = upper (((baseOf origin).map Gpr.number).getD 0))
    (x : h.x + h.x4 = upper (((indexOf origin).map Gpr.number).getD 0)) :
    rb.rm < 8 ∧ rb.modBits < 3 ∧ (how.sib → rb.rm = 4) ∧ ∃ A, originOf h.x4 A = origin ∧
      A.base = baseOf origin ∧ A.disp = disp ∧
      Spells d h how.dispUnit modrmAddress32 rb.rest A := by
  have rsp : Gpr.ofNumber (4 + upper 0) = .rsp := rfl
  simp only [address32] at e
  split at e <;> split at e <;> rename_i c <;> simp at c
  · obtain ⟨rm, lt, r⟩ := absolute_sound (d := d) (how := how) hm mod e
    exact ⟨by omega, lt, by simp [c], _, by simp [originOf, c], rfl, rfl, r⟩
  · cases e
  · cases e
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
    exact ⟨by omega, lt, fun _ => rm, _,
      by simp [originOf, Nat.add_assoc, x, indexOf, ofNumber_low, c], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
    exact ⟨by omega, lt, fun _ => rm, _,
      by simp [originOf, Nat.add_assoc, x, indexOf, rsp], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := absolute_sound (d := d) (how := how) hm mod e
    exact ⟨by omega, lt, by simp [c], _, by simp [originOf, c], rfl, rfl, r⟩
  · obtain ⟨rm, lt, r⟩ := withSib_sound (d := d) hm mod e b
    exact ⟨by omega, lt, fun _ => rm, _,
