













                Poll::Pending => waiting.push(task),
                Poll::Ready(value) => println!("ready {value}"),
            has_paused = true;
            match task.as_mut().poll(&mut context) {
            Poll::Pending
            Poll::Ready(())
            }
        *sum += step;
        // The boxes move in each round, and their futures don't.
        if has_paused {
        let mut waiting: Vec<Task> = Vec::new();
        pause().await;
        println!("drop {}", self.0);
        rounds += 1;
        step += 1;
        tasks = waiting;
        while let Some(mut task) = tasks.pop() {
        }
        }
        } else {
    .await
    drop(tasks);
    fn drop(&mut self) {
    job.await
    let _noisy = Noisy(name);
    let mut context = Context::from_waker(Waker::noop());
    let mut has_paused = false;
    let mut rounds = 0;
    let mut step = 0;
    let mut tasks: Vec<Task> = Vec::new();
    let mut total = 0;
    let noisy = Noisy(value);
    let own = &noisy;
    let sum = &mut total;
    own.0 * 2
    pause().await;
    println!("canceling {}", tasks.len());
    println!("done");
    std::future::poll_fn(move |_| {
    tasks.push(Box::pin(count(1, 3)));
    tasks.push(Box::pin(count(2, 100)));
    tasks.push(Box::pin(double(21)));
    tasks.push(Box::pin(run(Box::pin(ready(7)))));
    total
    while rounds < 5 {
    while step < steps {
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! An executor of boxed futures. Each borrows its own variable across an `await`.
async fn count(name: u32, steps: u32) -> u32 {
async fn double(value: u32) -> u32 {
async fn pause() {
async fn run(job: Pin<Box<dyn Job>>) -> u32 {
fn main() {
impl Drop for Noisy {
impl Job for Ready<u32> {}
struct Noisy(u32);
trait Job: Future<Output = u32> {}
type Task = Pin<Box<dyn Future<Output = u32>>>;
use std::future::{Future, Ready, ready};
use std::pin::Pin;
use std::task::{Context, Poll, Waker};
}
}
}
}
}
}
