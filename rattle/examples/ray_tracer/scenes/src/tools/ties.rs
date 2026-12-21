















                    kept.push(thing);
                blocks.insert(piece);
                high: [high.x, high.y, high.z],
                if balls.insert([center.x, center.y, center.z, radius]) {
                kept.push(Thing { shape, ..thing });
                let (piece, rest) = self.split(axis, hole.low[axis]);
                let (rest, piece) = self.split(axis, hole.high[axis]);
                let shape = piece.shape();
                look: look(thing),
                low: [low.x, low.y, low.z],
                piece.cut(rival, &mut pieces);
                pieces.push(piece);
                pieces.push(piece);
                self = rest;
                self = rest;
                self.insert(block);
                }
            && (0..3).any(|i| self.low[i] == other.low[i] || self.high[i] == other.high[i])
            && self.look != other.look
            blocks: Vec::new(),
            for block in std::mem::take(&mut self.blocks) {
            half.insert(block);
            halves: Vec::new(),
            if hole.high[axis] < self.high[axis] {
            if let Some(rival) = blocks.rival(piece) {
            if self.low[axis] < hole.low[axis] {
            let (below, above) = self.space.split(axis, low[axis] / 2 + high[axis] / 2);
            return None;
            return;
            self.blocks.push(block);
            self.divide();
            self.halves = vec![Tree::new(below), Tree::new(above)];
            Shape::Ball { center, radius } => {
            Shape::Block { low, high } => pieces.push(Block {
            space,
            }
            }
            }
            }
            }
            } else if (0..3).all(|i| piece.low[i] < piece.high[i]) {
            }),
        (below, above)
        (below.high[axis], above.low[axis]) = (place, place);
        for axis in [0, 2, 1] {
        for half in &mut self.halves {
        here.or_else(|| self.halves.iter().find_map(|half| half.rival(block)))
        if !self.space.overlaps(block) {
        if !self.space.overlaps(block) {
        if self.blocks.len() == 64 {
        if self.halves.is_empty() {
        if width(&axis) > 16 {
        let (mut below, mut above) = (self, self);
        let [low, high] = [self.low, self.high].map(|[x, y, z]| at(x, y, z));
        let axis = (0..3).max_by_key(width).unwrap();
        let Block { low, high, .. } = self.space;
        let here = self.blocks.iter().copied().find(|it| it.ties(block));
        let on = |i: usize| self.low[i] < other.high[i] && other.low[i] < self.high[i];
        let width = |axis: &usize| high[*axis].abs_diff(low[*axis]);
        match thing.shape {
        on(0) && on(1) && on(2)
        self.overlaps(other)
        Shape::Block { low, high }
        Tree {
        while let Some(piece) = pieces.pop() {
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
    /// Adds the pieces that lie outside the hole.
    [a.red, a.green, a.blue, thing.gloss, b.red, b.green, b.blue]
    blocks: Vec<Block>,
    fn cut(mut self, hole: Block, pieces: &mut Vec<Block>) {
    fn divide(&mut self) {
    fn insert(&mut self, block: Block) {
    fn new(space: Block) -> Tree {
    fn overlaps(self, other: Block) -> bool {
    fn rival(&self, block: Block) -> Option<Block> {
    fn shape(self) -> Shape {
    fn split(self, axis: usize, place: i16) -> (Block, Block) {
    fn ties(self, other: Block) -> bool {
    for thing in things {
    halves: Vec<Tree>,
    high: [i16::MAX; 3],
    high: [i16; 3],
    kept
    let (a, b) = (thing.color, thing.glow);
    let (mut balls, mut blocks) = (HashSet::new(), Tree::new(EVERYWHERE));
    let (mut kept, mut pieces) = (Vec::new(), Vec::new());
    look: [0; 7],
    look: [u8; 7],
    low: [i16::MIN; 3],
    low: [i16; 3],
    space: Block,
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
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! When things overlap at random, some of their faces round to the same place and would z-fight.
/// Also drops repeated balls and flat blocks. The same volume stays filled.
/// The blocks in a space. Once it is crowded, its halves hold them.
/// Where two blocks share a face and look different, cuts the earlier out of the later.
const EVERYWHERE: Block = Block {
fn look(thing: Thing) -> [u8; 7] {
impl Block {
impl Tree {
pub fn untie(things: Vec<Thing>) -> Vec<Thing> {
struct Block {
struct Tree {
use crate::tools::props::at;
use optics::{Shape, Thing};
use std::collections::HashSet;
}
}
}
}
}
}
};
