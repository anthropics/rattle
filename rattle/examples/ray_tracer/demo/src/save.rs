// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a scene in the format that `claim` reads.

use optics::{Color, Point, Scene, Shape, Thing};

pub fn file(scene: &Scene) -> Vec<u8> {
    let (mut file, camera) = (File(Vec::new()), scene.camera);
    file.word(scene.width);
    file.word(scene.height);
    for point in [camera.eye, camera.corner, camera.right, camera.down] {
        file.point(point);
    }
    file.point(scene.sun.center);
    file.word(scene.sun.radius as u16);
    file.color(scene.sun.color);
    file.color(scene.sky);
    file.count(scene.things.len());
    file.count(scene.noise.len());
    for thing in &scene.things {
        file.thing(*thing);
    }
    for throw in &scene.noise {
        for die in *throw {
            file.word(die);
        }
    }
    file.0
}

struct File(Vec<u8>);

