






















            () => { break 'exit 1 };
            2
            dial.read()
            leave!();
        'exit: loop {
        ($extra:expr) => { total += step + $extra };
        ($value:expr) => { const LIMIT: u8 = $value; };
        ($value:expr) => { const LIMIT: u8 = 9; };
        () => { BASE + step };
        1
        const PART: u8 = 3;
        const PART: u8 = 4;
        fn inner(dial: &Dial) -> u8 {
        fn nested(&self) -> u8;
        fn read(&self) -> u8 {
        inner(self)
        LIMIT
        limit!(7);
        macro_rules! leave {
        PART
        PART
        return 2;
        use self::others as writers;
        }
        }
        }
        };
    'exit: loop {
    ($name:ident = $value:expr) => { const $name: u8 = $value; };
    ($name:ident) => { $name!(6); };
    add!(step);
    assert!(imported() == 4 && renamed() == 5 && passed() == 6);
    assert!(imported_outside_a_block() == 7);
    assert!(labels() == 1);
    assert!(next!() + step == 14 && shelf::count!(A B) == LIMIT);
    assert!(PAIR[0] == 3 && PAIR[1] == 4);
    assert!(total == 11);
    assert!(unimported::Far::nested(&Dial) == 2);
    bound!(5);
    call!(bound);
    const LIMIT: u8 = 2;
    constant!(BASE = 3);
    fn nested(&self) -> u8 {
    fn read(&self) -> u8 {
    items();
    let mut total: u8 = 0;
    let step: u8 = 10;
    let step: u8 = 10;
    let step: u8 = 1;
    let step: u8 = 1;
    LIMIT
    LIMIT
    LIMIT
    LIMIT
    limit!(4);
    macro_rules! add {
    macro_rules! limit {
    macro_rules! limit {
    macro_rules! next {
    pub trait Far {
    pub(crate) use limit;
    pub(crate) use limit;
    use all::limit;
    use self::writers as all;
    use writers::limit;
    variables();
    {
    {
    {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
    },
// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.
/// Its blocks are numbered apart from those of `LIMIT`.
];
const LIMIT: u8 = {
const PAIR: [u8; 2] = [
fn imported() -> u8 {
fn imported_outside_a_block() -> u8 {
fn items() {
fn labels() -> u8 {
fn passed() -> u8 {
fn renamed() -> u8 {
fn variables() {
impl Near for &Dial {}
impl unimported::Far for Dial {
macro_rules! call {
macro_rules! constant {
mod others {
mod unimported {
mod writers {
pub fn check() {
struct Dial;
trait Near {
use writers::limit as bound;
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
};
