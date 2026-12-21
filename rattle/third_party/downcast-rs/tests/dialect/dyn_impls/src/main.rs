



















































            "not imported"
        "dyn and Send"
        "in scope"
        "plain dyn"
        "trait for Sync"
        "trait for the subtrait"
        "trait"
        (it.clone(), it)
        1
        2
        4
        <dyn Any>::downcast_ref(self.as_any())
        [self.label(), (&1u8).label()]
        Box::new(Plain(start))
        fn label(&self) -> &'static str {
        if other.get() > Self::get(self) { other } else { self }
        let it = self.held();
        Rc::strong_count(self)
        self
        self
        self.0
        self.0
        self.0 += amount;
        self.0 as u8
        self.add(Self::STEP);
        self.as_any().is::<T>()
        self.get()
        self.get()
        self.get()
        self.get() * 2
        self.view().len()
        }
    boxed.step();
    const STEP: u32 = 2;
    fn add(&mut self, amount: u32) {
    fn add(&mut self, amount: u32);
    fn as_any(&self) -> &dyn Any {
    fn as_any(&self) -> &dyn Any;
    fn boxed(start: u32) -> Box<Self> {
    fn doubled(&self) -> u32 {
    fn downcast_ref<T: Any>(&self) -> Option<&T> {
    fn get(&self) -> u32 {
    fn get(&self) -> u32;
    fn held(&self) -> T;
    fn held(&self) -> u8 {
    fn into_count(self: Box<Self>) -> u32 {
    fn is<T: Any>(&self) -> bool {
    fn label(&self) -> &'static str {
    fn labels(&self) -> [&'static str; 2] {
    fn larger<'a>(&'a self, other: &'a Self) -> &'a Self {
    fn len(&self) -> usize {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str;
    fn owners(self: &Rc<Self>) -> usize {
    fn pinned_count(self: Pin<&mut Self>) -> u32 {
    fn read(&mut self) -> u8 {
    fn read(&self) -> u8 {
    fn read(&self) -> u8;
    fn shared_count(self: Arc<Self>) -> u32 {
    fn sides(&self) -> u32 {
    fn step(&mut self) -> &mut Self {
    fn twice(&self) -> (T, T) {
    fn view(&self) -> &str {
    fn view(&self) -> &str;
    impl Labeled for u8 {}
    let (own, send): (&dyn Counter, &(dyn Counter + Send)) = (&plain, &plain);
    let (sync, wider): (&(dyn Counter + Sync), &dyn Wider) = (&plain, &plain);
    let again = counted.clone();
    let counted: Rc<dyn Counter> = Rc::new(Plain(3));
    let first = reads.read();
    let holds: &dyn Holds<u8> = &plain;
    let labeled: &dyn hidden::Labeled = &1u8;
    let lent: &dyn Views = &Lent(&text);
    let mut boxed = <dyn Counter>::boxed(10);
    let mut pinned: Pin<Box<dyn Counter>> = Box::pin(Plain(5));
    let mut plain = Plain(1);
    let reads: &dyn Reads = reads;
    let reads: &mut dyn Reads = &mut Plain(0);
    let shape: &dyn shapes::Shape = &Square;
    let shared: Arc<dyn Counter> = Arc::new(Plain(4));
    let text = String::from("borrowed");
    let unique: &mut dyn Counter = &mut plain;
    let value: Box<dyn Value> = Box::new(Plain(6));
    println!("{:?}", holds.twice());
    println!("{:?}", labeled.labels());
    println!("{:?}", value.downcast_ref::<Plain>().map(|it| it.0));
    println!("{first} {}", reads.read());
    println!("{} {}", boxed.doubled(), <dyn Counter>::doubled(&*boxed));
    println!("{} {}", counted.owners(), again.doubled());
    println!("{} {}", shared.doubled(), shared.shared_count());
    println!("{} {}", unique.step().step().doubled(), unique.get());
    println!("{} {}", value.is::<Plain>(), value.is::<u8>());
    println!("{}", boxed.into_count());
    println!("{}", boxed.larger(&plain).get());
    println!("{}", lent.len());
    println!("{}", pinned.as_mut().pinned_count());
    println!("{}", shape.is_closed());
    println!("{}, {}, {}, {}", own.name(), send.name(), sync.name(), wider.name());
    pub trait Labeled {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.
//! Methods of a `dyn` itself.
fn main() {
impl Counter for Plain {
impl dyn Counter + Send {
impl dyn Counter {
impl dyn hidden::Labeled {
impl dyn Reads {
impl dyn Value {
impl dyn Views + '_ {
impl Holds<u8> for Plain {
impl Named for &(dyn Counter + 'static) {
impl Named for &(dyn Counter + Sync) {
impl Named for &dyn Wider {
impl Reads for Plain {
impl shapes::Shape for Square {
impl Tagged for &u8 {}
impl Value for Plain {
impl Views for Lent<'_> {
impl Wider for Plain {}
impl<T: Clone> dyn Holds<T> {
mod hidden {
struct Lent<'a>(&'a str);
struct Plain(u32);
struct Square;
trait Counter {
trait Holds<T> {
trait Named {
trait Reads {
trait Tagged {
trait Value: Any {
trait Views {
trait Wider: Counter {}
use std::any::Any;
use std::pin::Pin;
use std::rc::Rc;
use std::sync::Arc;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
