








            file.word(die);
            self.word(number as u16);
            Shape::Ball { center, radius: x } => (0, center, Point { x, y: 0, z: 0 }),
            Shape::Block { low, high } => (1, low, high),
        file.point(point);
        file.thing(*thing);
        for die in *throw {
        for number in [point.x, point.y, point.z] {
        let (kind, first, second) = match thing.shape {
        self.0.extend_from_slice(&(count as u32).to_le_bytes());
        self.0.extend_from_slice(&[it.red, it.green, it.blue]);
        self.0.extend_from_slice(&word.to_le_bytes());
        self.0.push(kind);
        self.0.push(thing.gloss);
        self.color(thing.color);
        self.color(thing.glow);
        self.point(first);
        self.point(second);
        }
        }
        };
    file.0
    file.color(scene.sky);
    file.color(scene.sun.color);
    file.count(scene.noise.len());
    file.count(scene.things.len());
    file.point(scene.sun.center);
    file.word(scene.height);
    file.word(scene.sun.radius as u16);
    file.word(scene.width);
    fn color(&mut self, it: Color) {
    fn count(&mut self, count: usize) {
    fn point(&mut self, point: Point) {
    fn thing(&mut self, thing: Thing) {
    fn word(&mut self, word: u16) {
    for point in [camera.eye, camera.corner, camera.right, camera.down] {
    for thing in &scene.things {
    for throw in &scene.noise {
    let (mut file, camera) = (File(Vec::new()), scene.camera);
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Writes a scene in the format that `claim` reads.
impl File {
pub fn file(scene: &Scene) -> Vec<u8> {
struct File(Vec<u8>);
use optics::{Color, Point, Scene, Shape, Thing};
}
}
