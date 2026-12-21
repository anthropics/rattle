// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The test runs again in a process of its own, under a limit of 1 GiB.
#![cfg(not(miri))]

fn is_limited(test: &str) -> bool {
    let inner = std::env::var("LIMITED").is_ok();
    for flag in ["-v", "-d"].into_iter().filter(|_| !inner) {
        let mut sh = std::process::Command::new("sh");
        sh.args([
            "-c",
            &format!("ulimit {flag} 1048576 && LIMITED=1 exec \"$0\" --exact {test}"),
        ]);
        let said = sh.arg(std::env::current_exe().unwrap()).output().unwrap();
        let said = String::from_utf8_lossy(&said.stdout);
        assert!(said.contains("ok. 1 passed"), "{said}");
    }
    inner
}

#[test]
fn a_door_with_no_room_answers_the_limit() {
    if is_limited("a_door_with_no_room_answers_the_limit") {
        let (kernel, mut answer) = (antt_proved::Kernel::open(), Vec::with_capacity(1024));
        let mut ask = |door: &mut antt_proved::Door| {
            answer.clear();
            assert!(door.exchange(b"\0\0\0\0\x0aPrim.Fiber", 0, &mut answer));
            [answer[0], answer[1]]
        };
        let (mut door, mut taken) = (kernel.connect(), Vec::<Vec<u8>>::with_capacity(1 << 14));
        let spare = Vec::from_iter((0..64).map(|_| vec![1u8; 1 << 14]));
        for size in (12..30).rev().map(|k| 1 << k) {
            taken.extend(std::iter::from_fn(|| {
                Some(Vec::new()).and_then(|mut v| v.try_reserve(size).ok().map(|()| v))
            }));
        }
        drop(std::hint::black_box(spare));
        let first = ask(&mut door);
