// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A derived `Hash` and a match on two values have proofs, though their enums have many variants.

use std::collections::HashSet;

#[derive(Hash, PartialEq, Eq)]
enum Named {
    V0(u32, String),
    V1(u32, String),
    V2(u32, String),
    V3(u32, String),
    V4(u32, String),
    V5(u32, String),
    V6(u32, String),
    V7(u32, String),
    V8(u32, String),
    V9(u32, String),
    V10(u32, String),
    V11(u32, String),
    V12(u32, String),
    V13(u32, String),
    V14(u32, String),
    V15(u32, String),
    V16(u32, String),
    V17(u32, String),
    V18(u32, String),
    V19(u32, String),
    V20(u32, String),
    V21(u32, String),
    V22(u32, String),
    V23(u32, String),
    V24(u32, String),
    V25(u32, String),
    V26(u32, String),
    V27(u32, String),
    V28(u32, String),
    V29(u32, String),
    V30(u32, String),
    V31(u32, String),
    V32(u32, String),
    V33(u32, String),
    V34(u32, String),
    V35(u32, String),
    V36(u32, String),
    V37(u32, String),
    V38(u32, String),
    V39(u32, String),
}

#[derive(Clone, Copy)]
enum Step {
    S0, S1, S2, S3, S4, S5, S6, S7, S8, S9,
    S10, S11, S12, S13, S14, S15, S16, S17, S18, S19,
    S20, S21, S22, S23, S24, S25, S26, S27, S28, S29,
    S30, S31, S32, S33, S34, S35, S36, S37, S38, S39,
    S40, S41, S42, S43, S44, S45, S46, S47, S48, S49,
    S50, S51, S52, S53, S54, S55, S56, S57, S58, S59,
    S60, S61, S62, S63, S64, S65, S66, S67, S68, S69,
    S70, S71, S72, S73, S74, S75, S76, S77, S78, S79,
}

fn follows(one: Step, other: Step) -> Option<u32> {
    match (one, other) {
        (Step::S0, Step::S1) => Some(0),
        (Step::S1, Step::S2) => Some(1),
        (Step::S2, Step::S3) => Some(2),
        (Step::S3, Step::S4) => Some(3),
        (Step::S4, Step::S5) => Some(4),
        (Step::S5, Step::S6) => Some(5),
        (Step::S6, Step::S7) => Some(6),
        (Step::S7, Step::S8) => Some(7),
        (Step::S8, Step::S9) => Some(8),
        (Step::S9, Step::S10) => Some(9),
        (Step::S10, Step::S11) => Some(10),
        (Step::S11, Step::S12) => Some(11),
        (Step::S12, Step::S13) => Some(12),
        (Step::S13, Step::S14) => Some(13),
