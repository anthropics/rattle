// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn shows_a_loan_and_its_lender(mut text: String) -> String {
    let lent = &mut text;
    format!("{} {}", lent, text)
}
