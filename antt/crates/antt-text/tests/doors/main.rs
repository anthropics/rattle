// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The doors of a session (`antt_terms::Globals`) with antt-judge behind it: ids, names, groups, loads, promises and trust,
//! and what a caller that misuses them is told.

#![allow(
    clippy::disallowed_types,
    reason = "the ban is for what is printed or saved"
)]

use antt_text::door;

mod build;
mod common;
#[path = "../common/judged.rs"]
mod judged;

mod a_group_goes_in_whole_or_not_at_all;
mod a_hand_apart_is_seen_by_nobody;
mod a_judged_is_the_kernels_own_word;
