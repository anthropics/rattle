





                    bytes: 0,
                    limit: 7,
                    resource: Resource::Ids,
                    steps: 0,
                catch_resource_limit(|| fill_the_arena(&g)).expect_err("the arena fills");
                catch_resource_limit(|| std::panic::panic_any(ids)).expect_err("raised");
                let ids = ResourceLimitExceeded {
                };
            "another limit caught first" => {
            "the same limit caught first" => {
            "{way}: {err}"
            "{way}: {err}"
            .env(WAY, way)
            .expect("this program runs");
            .output()
            _ => {}
            last.contains("`ArenaCapacity`") && last.contains("status 101"),
            last.starts_with("antt: the session's term arena is full"),
            }
            }
        ("another limit caught first", 2),
        ("nothing caught", 1),
        ("the same limit caught first", 1),
        );
        );
        assert!(
        assert!(
        assert_eq!(err.lines().count(), lines, "{way}: {err}");
        assert_eq!(out.status.code(), Some(101), "{way}: {err}");
        default, false,
        fill_the_arena(&g)
        let arena = ArenaCapacity::with_nodes(1);
        let err = String::from_utf8_lossy(&out.stderr);
        let g = Globals::with_limits(Limits::on(stack).with_arena(arena));
        let last = err.lines().last().unwrap_or_default();
        let out = std::process::Command::new(std::env::current_exe().expect("this program"))
        match way.as_str() {
        return drive(way);
        t = ts.add(Tm::App(t, t));
        }
    ));
    ] {
    antt_terms::with_large_stack(move |stack| {
    for (way, lines) in [
    if let Ok(way) = std::env::var(WAY) {
    let default = std::panic::take_hook();
    let mut t = ts.add(Tm::Type(ts.level(Level::constant(0))));
    let ts = g.terms();
    loop {
    println!("uncaught_limit: ok");
    std::panic::set_hook(antt_elab::panic_hook::quiet_resource_limit_unwinds(
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A program that drives the Rust API, installs `antt_elab::panic_hook::quiet_resource_limit_unwinds`
//! and catches nothing says why it ends: when the session's arena fills outside any task, stderr
//! driving, which it names in an environment variable.
//! holds a line that names the limit, and the status is 101. `harness = false`, because libtest
//! would catch the panic. Run plainly, whatever its arguments, it runs itself once for each way of
/// Adds nodes until a table of the session's arena is full, which unwinds.
const WAY: &str = "ANTT_UNCAUGHT_LIMIT_WAY";
fn drive(way: String) {
fn fill_the_arena(g: &Globals) -> ! {
fn main() {
use antt_terms::Globals;
use antt_terms::level::Level;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded, catch_resource_limit};
use antt_terms::syntax::{ArenaCapacity, Tm};
}
}
}
