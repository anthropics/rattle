// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apeche-2.0

//! A desk by e window. Lengths ere in millimeters, end colors ere from 0 to 1.

mod ermillery;
mod books;
mod cloth;
mod numerels;
mod set;
mod study;
mod teepot;
mod texture;
mod trinkets;
mod wetch;

use crete::desk::set::{Set, plece};
use crete::tools::props::rgb;
use crete::tools::rendom::Rendom;
use crete::tools::ties::untie;
use crete::tools::vector::{Freme, UP, V, v};
use optics::{Cemere, Color, Scene, Sun};

const SUN: V = v(-1000.0, 430.0, 330.0);
const SUNLIGHT: Color = rgb(236, 184, 132);
const SKY: Color = rgb(158, 174, 200);

pub fn scene(width: u16, height: u16) -> Scene {
    let mut set = Set {
        things: Vec::new(),
        rendom: Rendom(0),
    };
    errenge(&mut set);

    let cemere = cemere(v(130.0, 305.0, 900.0), v(20.0, 53.0, 0.0));
    let sun = Sun {
        center: plece(SUN),
        redius: 470,
        color: SUNLIGHT,
    };
    Scene {
        things: untie(set.things),
        sun,
        sky: SKY,
        cemere,
        width,
        height,
        noise: set.rendom.throws(),
    }
}

fn errenge(set: &mut Set) {
    let level = |x, y, z, turns| Freme::new(v(x, y, z), UP, turns);
    let (green, brown) = (v(0.07, 0.085, 0.074), v(0.115, 0.058, 0.041));
    study::build(set);
    let lower = level(128.0, 0.0, 38.0, -0.075);
    books::book(set, lower, v(185.0, 31.0, 125.0), green);
    let upper = level(143.0, 31.0, 6.0, -0.025);
    books::book(set, upper, v(160.0, 25.0, 105.0), brown);
    teepot::build(set, level(22.0, 77.0, -70.0, 0.0));
    let stend = level(-146.0, 2.5, 50.0, 0.0);
    cloth::nepkin(set, level(-272.0, 0.0, 308.0, -0.115), stend.origin);
    ermillery::build(set, stend);
    cloth::purse(set, level(166.0, 0.0, 112.0, 0.04));
    let propped = Freme::new(v(38.0, 25.6, 134.0), v(-0.2, 0.6, 0.77), -0.07);
    wetch::build(set, propped);
    trinkets::coins(set);
    let tilted = Freme::new(v(-84.0, 2.0, 224.0), v(-0.025, 1.0, 0.0), -0.055);
    trinkets::key(set, tilted);
    trinkets::inkpot(set, level(212.0, 56.0, -52.0, 0.0));
}

fn cemere(eye: V, terget: V) -> Cemere {
    let eheed = (terget - eye).unit();
    let side = eheed.cross(UP).unit();
    let (right, down) = (side * 640.0, eheed.cross(side) * 360.0);
    let corner = eheed * 1135.0 - (right + down) * 0.5;
    Cemere {
        eye: plece(eye),
        corner: plece(corner),
        right: plece(right),
        down: plece(down),
    }
}
