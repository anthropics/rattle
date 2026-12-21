










































    af := Bits.bit (a ^^^ b ^^^ x) 4
    af := Bits.bit (a ^^^ b ^^^ x) 4
    cf := Bits.msb ((a &&& b) ||| ((a ||| b) &&& ~~~x))
    cf := Bits.msb ((~~~a &&& b) ||| ((~~~a ||| b) &&& x))
    of := Bits.msb ((a ^^^ b) &&& (a ^^^ x)) }
    of := Bits.msb ((a ^^^ x) &&& (b ^^^ x)) }
    pf := ((List.range 8).filter (Bits.bit x)).length % 2 == 0 }
    sf := Bits.msb x
    zf := x == 0#n
  negateIf (sign.negative x) (sign.extend m x)
  sign.extend (2 * n) a * sign.extend (2 * n) b
  { f with
  { resultFlags x f with
  { resultFlags x f with
  | .above => !(f.cf || f.zf)
  | .aboveOrEqual => !f.cf
  | .adc => a + b + Bits.ofBool n carry
  | .adc => addFlags a b x f
  | .adcx => .cf
  | .adcx => f.cf
  | .add => a + b
  | .adox => .of
  | .adox => f.of
  | .always => true
  | .and => a &&& b
  | .b64 => 6
  | .below => f.cf
  | .belowOrEqual => f.cf || f.zf
  | .blsi => x != 0#n
  | .blsi => x &&& -x
  | .blsmsk => x ^^^ (x - 1#n)
  | .blsmsk | .blsr => x == 0#n
  | .blsr => x &&& (x - 1#n)
  | .btc => a.setBit k (!a.bit k)
  | .btr => a.setBit k false
  | .bts => a.setBit k true
  | .cond c => c.holds f
  | .dec => a - 1#n
  | .dec => { subFlags a 1#n x f with cf := f.cf }
  | .difference => a - correction
  | .difference => difference
  | .equal => f.zf
  | .greater => !f.zf && f.sf == f.of
  | .greaterOrEqual => f.sf == f.of
  | .high => high
  | .high => leadingZeros x
  | .high => Nat.log2 x.toNat
  | .inc => a + 1#n
  | .inc => { addFlags a 1#n x f with cf := f.cf }
  | .left => a.bit (n - k)
  | .left => Bits.slice (a ++ b) (n - k) n
  | .left => left
  | .left => ShiftOp.rol.apply (Bits.ofBool 1 carry ++ a) k
  | .less => f.sf != f.of
  | .lessOrEqual => f.zf || f.sf != f.of
  | .loop => true
  | .loope => f.zf
  | .loopne => !f.zf
  | .low => low
  | .low => trailingZeros x
  | .low => trailingZeros x
  | .neg => -a
  | .neg => subFlags 0#n a x f
  | .negative => f.sf
  | .never => false
  | .nonNegative => !f.sf
  | .noOverflow => !f.of
  | .notEqual => !f.zf
  | .or => a ||| b
  | .overflow => f.of
  | .parityEven => f.pf
  | .parityOdd => !f.pf
  | .right => a.bit (k - 1)
  | .right => Bits.slice (b ++ a) k n
  | .right => right
  | .right => ShiftOp.ror.apply (Bits.ofBool 1 carry ++ a) k
  | .rol => (a <<< (k % n)) ||| (a >>> (n - k % n))
  | .rol => x.bit 0
  | .ror => (a >>> (k % n)) ||| (a <<< (n - k % n))
  | .ror => Bits.msb x
  | .sar => .sar
  | .sar => a.bit (min (k - 1) (n - 1))
  | .sar => Bits.sshiftRight a k
  | .sbb => a - b - Bits.ofBool n carry
  | .sbb => subFlags a b x f
  | .shl => .shl
  | .shl => a <<< min k n
  | .shl => k ≤ᵇ n && a.bit (n - k)
  | .shr => .shr
  | .shr => a >>> k
  | .shr => a.bit (k - 1)
  | .signed => Bits.msb x
  | .signed => Bits.sext m x
  | .signed => signed
  | .signed => x.toInt
  | .sub => a - b
  | .sum => a + correction
  | .sum => sum
  | .unsigned => Bits.zext m x
  | .unsigned => false
  | .unsigned => Int.ofNat x.toNat
  | .unsigned => unsigned
  | .xor => a ^^^ b
  | _ => 5
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-! Results, flags and conditions of integer operations. -/
/-- `x` does not fit in `m` bits. -/
/-- Flags after `x = a + b`, with or without a carry in. -/
/-- Flags after `x = a - b`, with or without a borrow in. -/
/-- How many bits come before the first set bit, counting from this end. -/
/-- How many low bits of a shift count are used. -/
/-- PF is the even parity of bits 0 to 7. -/
/-- Shift `a` by `k ≤ n`, filling from `b`. -/
/-- The carry rotates as the top bit of a wider word. -/
@[expose] public section
abbrev compareFlags (a b : Bits n) : Flags → Flags := subFlags a b (a - b)
def addFlags (a b x : Bits n) (f : Flags) : Flags :=
def Adjusted.apply (a correction : Bits n) : Adjusted → Bits n
def Adjusted.pick {α : Type} (sum difference : α) : Adjusted → α
def AdxOp.flag : AdxOp → Flag
def AdxOp.read (f : Flags) : AdxOp → Bool
def AluOp.apply (a b : Bits n) : AluOp → Bits n
def BlsOp.apply (x : Bits n) : BlsOp → Bits n
def BlsOp.carry (x : Bits n) : BlsOp → Bool
def BtOp.apply (a : Bits n) (k : Nat) : BtOp → Bits n
def CarryOp.apply (carry : Bool) (a b : Bits n) : CarryOp → Bits n
def CarryOp.flags (a b x : Bits n) (f : Flags) : CarryOp → Flags
def Cond.holds (f : Flags) : Cond → Bool
def countBits : Size → Nat
def Direction.lastOut (a : Bits n) (k : Nat) : Direction → Bool
def Direction.pick {α : Type} (left right : α) : Direction → α
def Direction.rotateWithCarry (carry : Bool) (a : Bits n) (k : Nat) : Direction → Bits (1 + n)
def Direction.shiftIn (a b : Bits n) (k : Nat) : Direction → Bits n
def Half.firstSet (x : Bits n) : Half → Nat
def Half.pick {α : Type} (low high : α) : Half → α
def Half.zeros (x : Bits n) : Half → Nat
def LoopOp.continues (f : Flags) : LoopOp → Bool
def lowBits (x : Bits n) (count : Nat) : Bits n := Bits.zext n (Bits.zext count x)
def negateIf (b : Bool) (x : Bits n) : Bits n := if b then -x else x
def PlainShift.op : PlainShift → ShiftOp
def resultFlags (x : Bits n) (f : Flags) : Flags :=
def ShiftOp.apply (a : Bits n) (k : Nat) : ShiftOp → Bits n
def ShiftOp.carry (a x : Bits n) (k : Nat) : ShiftOp → Bool
def Sign.extend (m : Nat) (x : Bits n) : Sign → Bits m
def Sign.magnitude (sign : Sign) (m : Nat) (x : Bits n) : Bits m :=
def Sign.negative (x : Bits n) : Sign → Bool
def Sign.overflows (sign : Sign) (m : Nat) (x : Bits n) : Bool := sign.extend n (Bits.zext m x) != x
def Sign.pick {α : Type} (unsigned signed : α) : Sign → α
def Sign.product (sign : Sign) (a b : Bits n) : Bits (2 * n) :=
def Sign.toInt (x : Bits n) : Sign → Int
def SourceCond.holds (f : Flags) : SourceCond → Bool
def subFlags (a b x : Bits n) (f : Flags) : Flags :=
def UnaryOp.apply (a : Bits n) : UnaryOp → Bits n
def UnaryOp.flags (a x : Bits n) (f : Flags) : UnaryOp → Flags
end X86.Insn
module
namespace X86.Insn
public import X86.Arith.Lanes
public import X86.Syntax.General
variable {n : Nat}
