// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

const LIMIT: u8 = {
    const LIMIT: u8 = 2;
    LIMIT
};

/// Its blocks are numbered apart from those of `LIMIT`.
const PAIR: [u8; 2] = [
    {
        const PART: u8 = 3;
        PART
    },
    {
        const PART: u8 = 4;
        PART
    },
];

macro_rules! constant {
    ($name:ident = $value:expr) => { const $name: u8 = $value; };
}

fn variables() {
    let step: u8 = 1;
    let mut total: u8 = 0;
    macro_rules! add {
        ($extra:expr) => { total += step + $extra };
    }

    let step: u8 = 10;
    add!(step);
    assert!(total == 11);
}

fn labels() -> u8 {
    'exit: loop {
        macro_rules! leave {
            () => { break 'exit 1 };
        }
        'exit: loop {
            leave!();
        };
        return 2;
    }
}

fn items() {
    constant!(BASE = 3);
    let step: u8 = 1;
    macro_rules! next {
        () => { BASE + step };
    }

    let step: u8 = 10;
    assert!(next!() + step == 14 && shelf::count!(A B) == LIMIT);
}

struct Dial;

trait Near {
    fn read(&self) -> u8 {
        1
    }
}

impl Near for &Dial {}

mod unimported {
    pub trait Far {
        fn read(&self) -> u8 {
