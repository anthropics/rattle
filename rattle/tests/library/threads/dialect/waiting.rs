// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No proof says how long a timed wait takes. It neither spins nor sleeps on.

use std::thread;
use std::time::{Duration, Instant};

fn main() {
