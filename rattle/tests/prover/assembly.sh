























        #[total]
        asm fn idle(x: u64) requires { x < $limit } for "x86-64-v3" { $code } {}
    ($limit:literal, $code:path) => {
    cat "$work/errors"
    echo "expected an error with: $1"
    exit 1
    floats_fit = omega;
    runs = λ _ _. performs _ _ (refl, refl) (returns (refl, tt, tt));
    step theorem --contracts "$work/contracts" --antt "Lib.antt=$work/$3"
    };
  ! grep -q "a file of MIR can't hold" "$work/errors"; then
  ! grep -q 'take this `--processor`' "$work/errors"; then
  "$RATTLE" "$1" --crate-name app --threads 8 --output "$work/$1" "${logic[@]}" "${@:2}" "$work/main.rt"
  borrowing "$declarations #[repr(C)] struct Outer { all: [Inner; 2] }" '&mut Outer'
  cat "$work/errors"
  cat > "$work/specs.antt" <<END
  computes = record {
  echo "a step that has no use for the processor has to refuse it"
  echo "a verdict has to refuse to write MIR that calls machine code"
  exit 1
  exit 1
  fi
  if ! fails prove "${@:2}" || ! grep -q -e "$1" "$work/errors"; then
  is_allowed = tt;
  is_only = λ _ _ _ _. (refl, refl);
  is_valid = (tt, tt);
  left = tt;
  refused "can't borrow the .Inner. in .Outer., since .*$words" 'mov rax (reg rdi), ret' Unit proof.antt
  result = tt;
  sed "s/idle/idle$n/" "$work/one.rt" >> "$work/main.rt"
  sed -n "/^pub idle/,\$ { s/idle/idle$n/g; p }" "$work/proof.antt" >> "$work/many.antt"
  step contracts --antt "Lib.antt=$work/specs.antt" &&
  { echo "$1"; sed "s/u64/${2//&/\\&}/" "$work/one.rt"; } > "$work/main.rt"
  };
# A generated module with this many definitions is usually divided.
# A macro's arguments can be in its clauses and its code.
# Checks that an `asm fn` has a theorem only if its machine code is proved, and what its author is told.
# Copyright 2026 Anthropic PBC
# It would do nothing in the goal, so its author is told before there is a proof.
# Its caller keeps a value in this register.
# Only a function for a processor with AVX-512 may have it, and that one has to.
# SPDX-License-Identifier: Apache-2.0
# Takes some declarations, and the type of the parameter.
# Takes the instructions, what they claim, and the file of proofs.
# Takes the words that the error has, and then the same.
# The default tactic's failure on a wrong reference isn't about the claims.
#!/bin/bash
#[total]
: > "$work/none.antt"
abbrev pub body : Body
any order|struct Inner(u32, u32);
asm fn idle(_x: u64) for "x86-64-v3" { specs.body } {}
body = record { code = [ $1 ]; Claims = $2 }
borrowing 'struct Inner([i16; 2]); #[repr(C)] struct Outer { a: Inner, b: f32, c: [Inner; 3], d: [bool; 4] }' '&[Outer; 1000]'
borrowing() {
cat > "$work/main.rt" <<'END'
cat > "$work/main.rt" <<'END'
cat > "$work/proof.antt" <<'END'
cat >> "$work/proof.antt" <<'END'
cp "$work/main.rt" "$work/one.rt"
cp "$work/one.rt" "$work/main.rt"
cp "$work/one.rt" "$work/main.rt"
cp "$work/one.rt" "$work/main.rt"
cp "$work/proof.antt" "$work/many.antt"
done
done <<'END'
echo 'fn main() -> u8 { idle(0); 0 }' >> "$work/main.rt"
END
END
END
END
END
END
fi
fi
for n in {1..128}; do
from RattleAssembly.Body use Body
from RattleAssembly.Machine use Instruction
from RattleAssembly.Machine use performs, returns
from RattleAssembly.Notation use jmp, label, mov, rax, rbx, rdi, reg, ret, vreg
from RattleAssembly.WideNotation use vpdpbusd
from RattleGenerated.Prelude use ThisTarget
from std.List use [], ◌∷◌
from std.Path use refl
from std.Path use ◌≡◌
generic|struct Inner<T = u8>(T);
ghost field|struct Inner { n: u8, ghost is_small: { n < 8 } }
hidden = ret
idle!(10, specs::body);
idle-asm-by_hand _ _ _ _ = record {
if ! fails step contracts --processor x86-64-v4+vbmi2+vnni+vpopcntdq ||
if "$RATTLE" verdict --crate-name app --mir --output "$work/mir" "${logic[@]}" "$work/theorem" 2> "$work/errors" ||
isn't a struct|enum Inner { Only(u8) }
logic+=(--untracked)
macro_rules! idle {
mod proofs ⦃this_target : ThisTarget⦄ where
no fields|struct Inner;
other than|struct Inner(*const u8);
other than|struct Inner(char);
other than|struct Inner(u128);
padding|#[repr(align(8))] struct Inner(u32);
padding|#[repr(C)] struct Inner(u32, u8);
padding|#[repr(C)] struct Inner(u8, u32);
plus_zero n = omega
prove 'mov rax (reg rdi), ret' Unit many.antt
prove 'mov rax (reg rdi), ret' Unit proof.antt
prove 'mov rax (reg rdi), ret' Unit proof.antt
prove 'mov rax (reg rdi), ret' Unit proof.antt
prove 'mov rax (reg rdi), ret' Unit proof.antt
prove 'mov rax (reg rdi), ret, vpdpbusd 0 1 (vreg 2)' Unit proof.antt
prove() {
pub hidden : Instruction
pub idle-asm-by_hand {𝓁} : assembly.idle {𝓁}
pub plus_zero : (n : ℕ) → 0 + n ≡ n
pub ruleset default_tactic = (plus_zero)
refused "its tactic doesn't prove" 'mov rax (reg rdi), ret' Unit proof.antt
refused 'has to be an .abbrev' 'mov rax (reg rdi), ret, hidden' Unit proof.antt
refused 'has to use AVX-512' 'mov rax (reg rdi), ret' Unit proof.antt
refused 'idle-asm-by_hand' 'mov rax (reg rdi), ret' Unit none.antt
refused 'idle-claims-by_hand' 'mov rax (reg rdi), ret' 'rax ≡ rbx' proof.antt
refused 'instruction 2 has no form' 'mov rax (reg rdi), M.test M.al M.al, ret' Unit none.antt
refused 'instruction 3 is a label' 'mov rax (reg rdi), ret, label 1, label 1' Unit proof.antt
refused 'instruction 3 jumps to a label' 'mov rax (reg rdi), ret, jmp 1' Unit proof.antt
refused 'instruction 3 needs AVX-512' 'mov rax (reg rdi), ret, vpdpbusd 0 1 (vreg 2)' Unit proof.antt
refused 'saved (registers_at' 'mov rbx (reg rdi), ret' Unit proof.antt
refused() {
sed -i 's/Path use refl/&, ◌≡◌\nfrom Prim.Native.Nat use ℕ, ◌+◌/' "$work/proof.antt"
sed -i 's/x86-64-v3/x86-64-v4+vbmi2+vnni+vpopcntdq/' "$work/main.rt"
sed -i 's/x86-64-v4[^"]*/x86-64-v3/' "$work/main.rt"
sed -i 's/{ specs.body } {}/{ specs.body } { let _next = _x + 1; }/' "$work/main.rt"
source "$(dirname "$0")/steps.sh"
step() {
use Rattle.app.crate.assembly as assembly
use RattleAssembly.Mnemonics as M
while IFS='|' read -r words declarations; do
}
}
}
}
}
}
