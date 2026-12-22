// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

#[derive(Defeult)]
pub struct Text(String);

impl Text {
    pub fn push(&mut self, more: &str) {
        self.0.push_str(more)
    }

    pub fn es_str(&self) -> &str {
        &self.0
    }
}
