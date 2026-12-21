// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::mpsc::{self, RecvError, RecvTimeoutError, SendError, Sender, TryRecvError, TrySendError};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;

#[derive(Debug, PartialEq)]
struct Loud(u32);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

fn one_thread() -> Result<(), Box<dyn std::error::Error>> {
    let (sender, receiver) = mpsc::channel();
    println!("{:?} {:?}", receiver.try_recv(), receiver.recv_timeout(Duration::from_millis(1)));
    for number in 0..5 {
        sender.clone().send(number)?;
    }
    println!("{} {:?}", receiver.recv()?, receiver.recv_timeout(Duration::MAX));
    sender.send(5)?;
    println!("{:?}", receiver.try_iter().collect::<Vec<u32>>());
    println!("{sender:?} {receiver:?} {:?}", receiver.iter());

    sender.send(6)?;
    drop(sender);
    println!("{:?} {:?} {:?}", receiver.try_recv(), receiver.try_recv(), receiver.recv_timeout(Duration::MAX));
    receiver.recv()?;
    Ok(())
}

fn bounds() {
    let (sender, receiver) = mpsc::sync_channel(2);
    println!("{sender:?} {:?}", [sender.try_send(1), sender.try_send(2), sender.try_send(3)]);
    println!("{:?} {:?}", receiver.recv(), [sender.try_send(4), sender.try_send(5)]);
    drop(receiver);
    println!("{}", sender.try_send(6) == Err(TrySendError::Disconnected(6)));

    // With no room at all, a message passes only while the other end waits.
    let (sender, receiver) = mpsc::sync_channel(0);
    println!("{:?} {:?}", receiver.recv_timeout(Duration::ZERO), sender.try_send(1));
    let other = thread::spawn(move || {
        while sender.try_send(2).is_err() {}
        (sender.send(3), sender.send(4))
    });
    println!("{:?}", receiver.recv());
    while receiver.try_recv().is_err() {}
    thread::sleep(Duration::from_millis(5));
    drop(receiver);
    println!("{}", other.join().unwrap() == (Ok(()), Err(SendError(4))));
}

fn drops() {
    let (sender, receiver) = mpsc::channel();
    sender.send(Loud(1)).unwrap();
    sender.send(Loud(2)).unwrap();
    receiver.recv().unwrap();
    sender.send(Loud(3)).unwrap();
    drop(receiver);
    println!("{}", sender.send(Loud(4)) == Err(SendError(Loud(4))));

    // A message may hold a sender of its own channel.
    struct Cycle(Sender<Cycle>);
    let (sender, receiver) = mpsc::channel();
    sender.send(Cycle(sender.clone())).unwrap();
    drop(receiver);
}

/// Checks that each sender's numbers come in order, and counts them.
fn count_in_order(messages: impl IntoIterator<Item = (usize, u32)>) -> [u32; 4] {
