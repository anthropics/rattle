#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that an `asm fn` has a theorem only if its machine code is proved, and what its author is told.
source "$(dirname "$0")/steps.sh"
logic+=(--untracked)

step() {
  "$RATTLE" "$1" --crate-name app --threads 8 --output "$work/$1" "${logic[@]}" "${@:2}" "$work/main.rt"
}

# Takes the instructions, what they claim, and the file of proofs.
prove() {
  cat > "$work/specs.antt" <<END
from RattleAssembly.Body use Body
from RattleAssembly.Machine use Instruction
use RattleAssembly.Mnemonics as M
from RattleAssembly.Notation use jmp, label, mov, rax, rbx, rdi, reg, ret, vreg
from RattleAssembly.WideNotation use vpdpbusd
from std.List use [], ◌∷◌
from std.Path use ◌≡◌

pub hidden : Instruction
hidden = ret

abbrev pub body : Body
body = record { code = [ $1 ]; Claims = $2 }
END
  step contracts --antt "Lib.antt=$work/specs.antt" &&
    step theorem --contracts "$work/contracts" --antt "Lib.antt=$work/$3"
}

# Takes the words that the error has, and then the same.
refused() {
  if ! fails prove "${@:2}" || ! grep -q -e "$1" "$work/errors"; then
    echo "expected an error with: $1"
    cat "$work/errors"
    exit 1
  fi
}

cat > "$work/main.rt" <<'END'
#[total]
asm fn idle(_x: u64) for "x86-64-v3" { specs.body } {}
END

: > "$work/none.antt"
cat > "$work/proof.antt" <<'END'
from RattleGenerated.Prelude use ThisTarget
mod proofs ⦃this_target : ThisTarget⦄ where
use Rattle.app.crate.assembly as assembly
from RattleAssembly.Machine use performs, returns
from std.Path use refl

pub idle-asm-by_hand {𝓁} : assembly.idle {𝓁}
idle-asm-by_hand _ _ _ _ = record {
  result = tt;
  left = tt;
  is_valid = (tt, tt);
  is_allowed = tt;
  is_only = λ _ _ _ _. (refl, refl);
  computes = record {
    floats_fit = omega;
    runs = λ _ _. performs _ _ (refl, refl) (returns (refl, tt, tt));
  };
}
END

prove 'mov rax (reg rdi), ret' Unit proof.antt
refused 'idle-asm-by_hand' 'mov rax (reg rdi), ret' Unit none.antt
refused 'idle-claims-by_hand' 'mov rax (reg rdi), ret' 'rax ≡ rbx' proof.antt
refused 'instruction 3 jumps to a label' 'mov rax (reg rdi), ret, jmp 1' Unit proof.antt
refused 'instruction 3 is a label' 'mov rax (reg rdi), ret, label 1, label 1' Unit proof.antt
refused 'has to be an .abbrev' 'mov rax (reg rdi), ret, hidden' Unit proof.antt

# It would do nothing in the goal, so its author is told before there is a proof.
refused 'instruction 2 has no form' 'mov rax (reg rdi), M.test M.al M.al, ret' Unit none.antt

# Only a function for a processor with AVX-512 may have it, and that one has to.
refused 'instruction 3 needs AVX-512' 'mov rax (reg rdi), ret, vpdpbusd 0 1 (vreg 2)' Unit proof.antt
sed -i 's/x86-64-v3/x86-64-v4+vbmi2+vnni+vpopcntdq/' "$work/main.rt"
prove 'mov rax (reg rdi), ret, vpdpbusd 0 1 (vreg 2)' Unit proof.antt
