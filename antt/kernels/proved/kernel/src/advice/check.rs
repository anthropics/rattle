// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use super::*;

#[derive(Default)]
pub struct State {
    /// the large texts that this task has met
    seen: Jotter<()>,
}

impl State {
    pub fn begin_task(&mut self) {
        self.seen.clear()
    }
}

/// Whether the judgment on a text is looked up and kept.
#[inline(always)]
pub fn worth(a: &mut Advice, t: T) -> bool {
    tick(a, 1);
    !(LEVELED..=ELIM).contains(&tag(t))
        && weight(t) >= 40
        && a.check.seen.replace(store::word(t), ()).is_some()
}

#[inline(always)]
pub fn is_constant(t: T) -> bool {
    (DEF..=ELIM).contains(&tag(t))
}

#[inline(always)]
pub fn is_form(t: T) -> bool {
    matches!(tag(t), PI | SUB | SPLIT | LET | DATA1)
}

/// Whether the text is checked and not inferred. No `let` or system stands for a dimension, a cofibration or a proof.
#[inline(always)]
pub fn is_checked(t: T, ty: T) -> bool {
    if matches!(tag(t), LET | SPLIT) {
        match former(ty) {
            DIMT => refuse(EXPECTED_DIMENSION),
            COFT => refuse(EXPECTED_COFIBRATION),
            PRF => refuse(TYPE_MISMATCH),
            _ => {}
        }
    }
    matches!(
        tag(t),
        LAM | LAMP | LET | CON | REC | TUPLE | STAR | ELAM | INS | SPLIT | ABORT | VIN | BOX
    )
}

/// A λ writes the class of its type's domain.
#[inline(always)]
pub fn binder_fits(lam: T, dom: u8) {
    let class = if matches!(dom, DIMT | COFT | PRF) {
        dom
    } else {
        0
    };
    want(
        class
            == if tag(lam) == LAMP {
                PRF
            } else {
                aux(lam) as u8
            },
        EXPECTED_FUNCTION,
    )
}

/// All the dimensions of an extension type are bound at once.
pub fn cube_whole(lam: T, ext: T) {
    want(aux(ext) == 0 || tag(kid(lam, 0)) == ELAM, EXPECTED_PATH)
}

/// The bound on written levels reaches the universe of what a `box` or a `cap` carries.
pub fn writable(univ: T) {
    want(aux(kid(kid(univ, 0), 0)) <= 1 << 24, LEVEL_TOO_LARGE)
}

/// The places of the labels, the least label first.
