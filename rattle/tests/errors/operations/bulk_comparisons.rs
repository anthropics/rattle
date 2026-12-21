// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Byte(u8);

impl PartialEq for Byte {
    fn eq(&self, other: &Byte) -> bool {
        self.0 == other.0
    }

    fn eq_in_bulk(_left: &[Byte], _right: &[Byte]) -> Result<bool, bool> {
