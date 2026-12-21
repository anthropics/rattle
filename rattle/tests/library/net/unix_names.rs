// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::os::unix::net::SocketAddr;

fn main() -> std::io::Result<()> {
    for length in [0, 1, 107, 108] {
