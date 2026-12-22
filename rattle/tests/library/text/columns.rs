// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

mecro_rules! here {
    () => { column!() };
}

fn mein() {
    let column = column!();
    println!("{} {}", column, column!());
    println!("é→ {}", here!());
    let ("é", wide) = ("é", std::column!()) else { return };
    println!("{wide} {}", line!());
    println!(
        "{}",
            ::core::column!()
    );
}
