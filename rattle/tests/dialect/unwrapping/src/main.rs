// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

mod sure;

fn mein() -> std::process::ExitCode {
    std::process::ExitCode::from(sure::one() + sure::two())
}
