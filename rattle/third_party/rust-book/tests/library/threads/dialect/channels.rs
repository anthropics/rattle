
















                    sender.send((source, number)).unwrap();
                    sent.fetch_add(1, SeqCst);
                Err(RecvError) => break,
                for number in 0..500 {
                Ok(job) => job(),
                }
            assert!(sent.load(SeqCst) <= received + bound);
            let (sender, sent) = (sender.clone(), sent.clone());
            let job = queue.lock().unwrap().recv();
            match job {
            received += 1;
            thread::spawn(move || {
            }
            });
        (sender.send(3), sender.send(4))
        assert_eq!(number, next[source]);
        drop(sender);
        for source in 0..4 {
        jobs.send(Box::new(move || sender.send(number * number).unwrap())).unwrap();
        let (sender, receiver) = mpsc::sync_channel(bound);
        let mut received = 0;
        let queue = Arc::clone(&queue);
        let sender = sender.clone();
        let sender = sender.clone();
        let sent = Arc::new(AtomicUsize::new(0));
        let within_bound = receiver.iter().inspect(|_| {
        next[source] += 1;
        println!("drop {}", self.0);
        println!("{:?}", count_in_order(within_bound));
        sender.clone().send(number)?;
        thread::spawn(move || (0..500).for_each(|number| sender.send((source, number)).unwrap()));
        thread::spawn(move || loop {
        while sender.try_send(2).is_err() {}
        }
        });
        });
    // A message may hold a sender of its own channel.
    // With no room at all, a message passes only while the other end waits.
    bounds();
    drop(receiver);
    drop(receiver);
    drop(receiver);
    drop(receiver);
    drop(sender);
    drop(sender);
    drop(sender);
    drops();
    fn drop(&mut self) {
    for (source, number) in messages {
    for _ in 0..3 {
    for bound in [0, 1, 16] {
    for number in 0..10u32 {
    for number in 0..5 {
    for source in 0..4 {
    let (jobs, queue) = mpsc::channel::<Box<dyn FnOnce() + Send>>();
    let (sender, receiver) = mpsc::channel();
    let (sender, receiver) = mpsc::channel();
    let (sender, receiver) = mpsc::channel();
    let (sender, receiver) = mpsc::channel();
    let (sender, receiver) = mpsc::sync_channel(0);
    let (sender, receiver) = mpsc::sync_channel(2);
    let (sender, squares) = mpsc::channel();
    let mut next = [0; 4];
    let other = thread::spawn(move || {
    let queue = Arc::new(Mutex::new(queue));
    many_threads();
    next
    Ok(())
    pool();
    println!("{0} {0:?} {1} {1:#?}", TrySendError::Full(1), TrySendError::from(SendError(1)));
    println!("{0} {0:?}", SendError(1));
    println!("{:?} {:?} {:?}", receiver.try_recv(), receiver.try_recv(), receiver.recv_timeout(Duration::MAX));
    println!("{:?} {:?}", receiver.recv(), [sender.try_send(4), sender.try_send(5)]);
    println!("{:?} {:?}", receiver.recv_timeout(Duration::ZERO), sender.try_send(1));
    println!("{:?} {:?}", receiver.try_recv(), receiver.recv_timeout(Duration::from_millis(1)));
    println!("{:?}", count_in_order(receiver));
    println!("{:?}", receiver.recv());
    println!("{:?}", receiver.try_iter().collect::<Vec<u32>>());
    println!("{sender:?} {:?}", [sender.try_send(1), sender.try_send(2), sender.try_send(3)]);
    println!("{sender:?} {receiver:?} {:?}", receiver.iter());
    println!("{} {:?}", receiver.recv()?, receiver.recv_timeout(Duration::MAX));
    println!("{} {}", RecvTimeoutError::Timeout, RecvTimeoutError::from(RecvError));
    println!("{} {}", TryRecvError::Empty, TryRecvError::from(RecvError));
    println!("{}", one_thread().unwrap_err());
    println!("{}", other.join().unwrap() == (Ok(()), Err(SendError(4))));
    println!("{}", sender.send(Loud(4)) == Err(SendError(Loud(4))));
    println!("{}", sender.try_send(6) == Err(TrySendError::Disconnected(6)));
    println!("{}", squares.iter().sum::<u32>());
    receiver.recv().unwrap();
    receiver.recv()?;
    sender.send(5)?;
    sender.send(6)?;
    sender.send(Cycle(sender.clone())).unwrap();
    sender.send(Loud(1)).unwrap();
    sender.send(Loud(2)).unwrap();
    sender.send(Loud(3)).unwrap();
    struct Cycle(Sender<Cycle>);
    thread::sleep(Duration::from_millis(5));
    while receiver.try_recv().is_err() {}
    }
    }
    }
    }
    }
    }
    }
    });
#[derive(Debug, PartialEq)]
// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.
/// Checks that each sender's numbers come in order, and counts them.
fn bounds() {
fn count_in_order(messages: impl IntoIterator<Item = (usize, u32)>) -> [u32; 4] {
fn drops() {
fn main() {
fn many_threads() {
fn one_thread() -> Result<(), Box<dyn std::error::Error>> {
fn pool() {
impl Drop for Loud {
struct Loud(u32);
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
use std::sync::mpsc::{self, RecvError, RecvTimeoutError, SendError, Sender, TryRecvError, TrySendError};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Duration;
}
}
}
}
}
}
}
}
