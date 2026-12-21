// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! When things overlap at random, some of their faces round to the same place and would z-fight.

use crate::tools::props::at;
use optics::{Shape, Thing};
use std::collections::HashSet;

/// Where two blocks share a face and look different, cuts the earlier out of the later.
/// Also drops repeated balls and flat blocks. The same volume stays filled.
pub fn untie(things: Vec<Thing>) -> Vec<Thing> {
    let (mut kept, mut pieces) = (Vec::new(), Vec::new());
    let (mut balls, mut blocks) = (HashSet::new(), Tree::new(EVERYWHERE));
    for thing in things {
        match thing.shape {
            Shape::Ball { center, radius } => {
                if balls.insert([center.x, center.y, center.z, radius]) {
                    kept.push(thing);
                }
            }
            Shape::Block { low, high } => pieces.push(Block {
                low: [low.x, low.y, low.z],
                high: [high.x, high.y, high.z],
                look: look(thing),
            }),
        }
        while let Some(piece) = pieces.pop() {
            if let Some(rival) = blocks.rival(piece) {
                piece.cut(rival, &mut pieces);
            } else if (0..3).all(|i| piece.low[i] < piece.high[i]) {
                blocks.insert(piece);
                let shape = piece.shape();
                kept.push(Thing { shape, ..thing });
            }
        }
    }
    kept
}

fn look(thing: Thing) -> [u8; 7] {
    let (a, b) = (thing.color, thing.glow);
    [a.red, a.green, a.blue, thing.gloss, b.red, b.green, b.blue]
}

#[derive(Clone, Copy)]
struct Block {
    low: [i16; 3],
    high: [i16; 3],
    look: [u8; 7],
}

const EVERYWHERE: Block = Block {
    low: [i16::MIN; 3],
    high: [i16::MAX; 3],
    look: [0; 7],
};

impl Block {
    fn shape(self) -> Shape {
        let [low, high] = [self.low, self.high].map(|[x, y, z]| at(x, y, z));
        Shape::Block { low, high }
    }

    fn overlaps(self, other: Block) -> bool {
        let on = |i: usize| self.low[i] < other.high[i] && other.low[i] < self.high[i];
        on(0) && on(1) && on(2)
    }

    fn ties(self, other: Block) -> bool {
        self.overlaps(other)
            && self.look != other.look
            && (0..3).any(|i| self.low[i] == other.low[i] || self.high[i] == other.high[i])
    }

