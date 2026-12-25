// A direct Rust port of Rattle's `plain` ray tracer
// (examples/ray_tracer/plain/src/*.rt), which is proved against the
// specification in examples/ray_tracer/optics/specs/Picture.antt.
//
// The scene file is the one `demo save` writes (see demo/src/save.rs).
//
// usage: plain scene.bin > out.ppm

use std::f64::consts::TAU;
use std::io::{Read, Write};

const EPSILON: f64 = 1e-9;
const HALFWAY: f64 = EPSILON / 2.0;
const TINY: f64 = EPSILON / 32.0;
const BOUNCES: usize = 4;
const THROWS: u16 = 17 * 17;

#[derive(Clone, Copy)]
struct Vec3 {
    x: f64,
    y: f64,
    z: f64,
}

const ZERO: Vec3 = Vec3 { x: 0.0, y: 0.0, z: 0.0 };

impl Vec3 {
    fn dot(self, v: Vec3) -> f64 {
        self.x * v.x + self.y * v.y + self.z * v.z
    }
    fn mirrored(self, normal: Vec3) -> Vec3 {
        self - normal * (2.0 * self.dot(normal))
    }
    fn unit(self) -> Vec3 {
        self / self.dot(self).sqrt()
    }
}

impl std::ops::Add for Vec3 {
    type Output = Vec3;
    fn add(self, v: Vec3) -> Vec3 {
        Vec3 { x: self.x + v.x, y: self.y + v.y, z: self.z + v.z }
    }
}
impl std::ops::Sub for Vec3 {
    type Output = Vec3;
    fn sub(self, v: Vec3) -> Vec3 {
        Vec3 { x: self.x - v.x, y: self.y - v.y, z: self.z - v.z }
    }
}
impl std::ops::Mul for Vec3 {
    type Output = Vec3;
    fn mul(self, v: Vec3) -> Vec3 {
        Vec3 { x: self.x * v.x, y: self.y * v.y, z: self.z * v.z }
    }
}
impl std::ops::Mul<f64> for Vec3 {
    type Output = Vec3;
    fn mul(self, k: f64) -> Vec3 {
        Vec3 { x: self.x * k, y: self.y * k, z: self.z * k }
    }
}
impl std::ops::Div<f64> for Vec3 {
    type Output = Vec3;
    fn div(self, k: f64) -> Vec3 {
        Vec3 { x: self.x / k, y: self.y / k, z: self.z / k }
    }
}

#[derive(Clone, Copy)]
struct Point {
    x: i16,
    y: i16,
    z: i16,
}

#[derive(Clone, Copy)]
struct Color {
    red: u8,
    green: u8,
    blue: u8,
}

#[derive(Clone, Copy)]
enum Shape {
    Ball { center: Point, radius: i16 },
    Block { low: Point, high: Point },
}

#[derive(Clone, Copy)]
struct Thing {
    color: Color,
    gloss: u8,
    glow: Color,
    shape: Shape,
}

#[derive(Clone, Copy)]
struct Camera {
    eye: Point,
    corner: Point,
    right: Point,
    down: Point,
}

#[derive(Clone, Copy)]
struct Sun {
    center: Point,
    radius: i16,
    color: Color,
}

struct Scene {
    things: Vec<Thing>,
    sun: Sun,
    sky: Color,
    camera: Camera,
    width: u16,
    height: u16,
    noise: Vec<[u16; 16]>,
}

#[derive(Clone, Copy)]
struct Ray {
    from: Vec3,
    toward: Vec3,
}

#[derive(Clone, Copy)]
struct Hit {
    t: f64,
    point: Vec3,
    normal: Vec3,
}

#[derive(Clone, Copy)]
struct Slab {
    enter: f64,
    exit: f64,
    face: f64,
    normal: f64,
}

fn fixed(n: i16) -> f64 {
    n as f64 / 32768.0
}

fn point(p: Point) -> Vec3 {
    Vec3 { x: fixed(p.x), y: fixed(p.y), z: fixed(p.z) }
}

fn fraction(byte: u8) -> f64 {
    byte as f64 / 255.0
}

fn color(c: Color) -> Vec3 {
    Vec3 { x: fraction(c.red), y: fraction(c.green), z: fraction(c.blue) }
}

fn die(face: u16) -> f64 {
    (face as f64 + 0.5) / 65536.0
}

fn on_sphere(a: u16, b: u16) -> Vec3 {
    let z = 1.0 - 2.0 * die(a);
    let radius = (1.0 - z * z).sqrt();
    let (sin, cos) = (TAU * die(b)).sin_cos();
    Vec3 { x: radius * cos, y: radius * sin, z }
}

fn across(pixel: u32, face: u16, pixels: u16) -> f64 {
    (pixel as f64 + die(face)) / pixels as f64
}

fn develop(light: f64) -> u8 {
    let tone = light / (light + 1.0 / 32.0);
    (255.0 * tone + 0.5) as u8
}

fn nonzero(x: f64) -> f64 {
    if x.abs() < TINY { TINY } else { x }
}

fn line(throw_: u16, i: u16) -> u16 {
    let (slope, start) = (throw_ / 17, throw_ % 17);
    ((slope * i + start) % 17 * 17 + slope) * 227
}

fn shifted(noise: &[[u16; 16]], pixel: u32, throw_: u16) -> [u16; 16] {
    let shift = if noise.is_empty() { [0; 16] } else { noise[(pixel as usize) % noise.len()] };
    let mut dice = [0u16; 16];
    for i in 0..16 {
        dice[i] = line(throw_, i as u16).wrapping_add(shift[i]);
    }
    dice
}

impl Ray {
    fn aim(from: Vec3, toward: Vec3) -> Ray {
        let skew = Vec3 {
            x: nonzero(toward.x),
            y: nonzero(toward.y),
            z: nonzero(toward.z),
        };
        Ray { from, toward: skew.unit() }
    }

    fn hit(self, shape: Shape) -> Option<Hit> {
        match shape {
            Shape::Ball { center, radius } => self.hit_ball(center, radius),
            Shape::Block { low, high } => self.hit_block(low, high),
        }
    }

    fn hit_ball(self, center: Point, radius: i16) -> Option<Hit> {
        let Some((t, exit)) = self.chord(center, radius) else { return None };
        if exit <= 0.0 {
            return None;
        }
        let normal = (self.from + self.toward * t - point(center)).unit();
        Some(Hit {
            t,
            point: point(center) + normal * (fixed(radius) + EPSILON),
            normal,
        })
    }

    fn chord(self, center: Point, radius: i16) -> Option<(f64, f64)> {
        let (center, reach) = (point(center), fixed(radius) + HALFWAY);
        if reach < 0.0 {
            return None;
        }
        let middle = (center - self.from).dot(self.toward);
        let closest = self.from + self.toward * middle - center;
        let square = reach * reach - closest.dot(closest);
        if square < TINY * TINY {
            None
        } else {
            let half = square.sqrt();
            Some((middle - half, middle + half))
        }
    }

    fn hit_block(self, low: Point, high: Point) -> Option<Hit> {
        let x = slab(low.x, high.x, self.from.x, self.toward.x);
        let y = slab(low.y, high.y, self.from.y, self.toward.y);
        let z = slab(low.z, high.z, self.from.z, self.toward.z);
        let t = x.enter.max(y.enter.max(z.enter));
        let exit = x.exit.min(y.exit.min(z.exit));
        let stop = self.from + self.toward * t;
        if exit <= t.max(0.0) {
            None
        } else if t == x.enter {
            Some(Hit {
                t,
                point: Vec3 { x: x.face, ..stop },
                normal: Vec3 { x: x.normal, ..ZERO },
            })
        } else if t == y.enter {
            Some(Hit {
                t,
                point: Vec3 { y: y.face, ..stop },
                normal: Vec3 { y: y.normal, ..ZERO },
            })
        } else {
            Some(Hit {
                t,
                point: Vec3 { z: z.face, ..stop },
                normal: Vec3 { z: z.normal, ..ZERO },
            })
        }
    }
}

fn slab(low: i16, high: i16, from: f64, speed: f64) -> Slab {
    let (low, high) = (fixed(low), fixed(high));
    let at_low = (low - HALFWAY - from) / speed;
    let at_high = (high + HALFWAY - from) / speed;
    if speed < 0.0 {
        Slab { enter: at_high, exit: at_low, face: high + EPSILON, normal: 1.0 }
    } else {
        Slab { enter: at_low, exit: at_high, face: low - EPSILON, normal: -1.0 }
    }
}

fn first_hit<'a>(scene: &'a Scene, ray: Ray) -> Option<(&'a Thing, Hit)> {
    let mut first: Option<(&Thing, Hit)> = None;
    for thing in &scene.things {
        match (ray.hit(thing.shape), first) {
            (None, _) => {}
            (Some(hit), Some((_, best))) if best.t <= hit.t => {}
            (Some(hit), _) => first = Some((thing, hit)),
        }
    }
    first
}

fn sunlight(scene: &Scene, sun: Vec3, hit: Hit) -> Vec3 {
    let ray = Ray::aim(hit.point, sun);
    if first_hit(scene, ray).is_some() {
        return ZERO;
    }
    color(scene.sun.color) * ray.toward.dot(hit.normal).max(0.0)
}

fn radiance(scene: &Scene, sun: Vec3, bounces: usize, dice: &[u16], ray: Ray) -> Vec3 {
    if bounces == 0 {
        return ZERO;
    }
    let Some((thing, hit)) = first_hit(scene, ray) else {
        return color(scene.sky);
    };
    if hit.t <= 0.0 {
        return ZERO;
    }
    let (left, later) = (bounces - 1, &dice[3..]);
    let light = if die(dice[2]) < fraction(thing.gloss) {
        let mirror = Ray::aim(hit.point, ray.toward.mirrored(hit.normal));
        radiance(scene, sun, left, later, mirror)
    } else {
        let matte = Ray::aim(hit.point, hit.normal + on_sphere(dice[0], dice[1]));
        sunlight(scene, sun, hit) + radiance(scene, sun, left, later, matte)
    };
    color(thing.glow) + color(thing.color) * light
}

fn sample(scene: &Scene, x: u32, y: u32, dice: &[u16; 16]) -> Vec3 {
    let right = point(scene.camera.right) * across(x, dice[0], scene.width);
    let down = point(scene.camera.down) * across(y, dice[1], scene.height);
    let sun = point(scene.sun.center) + on_sphere(dice[2], dice[3]) * fixed(scene.sun.radius);
    let ray = Ray::aim(point(scene.camera.eye), point(scene.camera.corner) + right + down);
    radiance(scene, sun, BOUNCES, &dice[4..], ray)
}

fn pixel(scene: &Scene, at: u32) -> Color {
    let (x, y) = (at % scene.width as u32, at / scene.width as u32);
    let mut total = ZERO;
    for throw_ in 0..THROWS {
        total = sample(scene, x, y, &shifted(&scene.noise, at, throw_)) + total;
    }
    let mean = total / THROWS as f64;
    Color {
        red: develop(mean.x),
        green: develop(mean.y),
        blue: develop(mean.z),
    }
}

fn render(scene: &Scene) -> Vec<u8> {
    let mut file = format!("P6 {} {} 255\n", scene.width, scene.height).into_bytes();
    for at in 0..scene.width as u32 * scene.height as u32 {
        let p = pixel(scene, at);
        file.extend_from_slice(&[p.red, p.green, p.blue]);
    }
    file
}

struct Reader<'a> {
    data: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn u8(&mut self) -> u8 {
        let v = self.data[self.at];
        self.at += 1;
        v
    }
    fn u16(&mut self) -> u16 {
        let v = u16::from_le_bytes([self.data[self.at], self.data[self.at + 1]]);
        self.at += 2;
        v
    }
    fn u32(&mut self) -> u32 {
        let v = u32::from_le_bytes([
            self.data[self.at],
            self.data[self.at + 1],
            self.data[self.at + 2],
            self.data[self.at + 3],
        ]);
        self.at += 4;
        v
    }
    fn point(&mut self) -> Point {
        Point { x: self.u16() as i16, y: self.u16() as i16, z: self.u16() as i16 }
    }
    fn color(&mut self) -> Color {
        Color { red: self.u8(), green: self.u8(), blue: self.u8() }
    }
}

fn parse(data: &[u8]) -> Scene {
    let mut r = Reader { data, at: 0 };
    let width = r.u16();
    let height = r.u16();
    let eye = r.point();
    let corner = r.point();
    let right = r.point();
    let down = r.point();
    let sun_center = r.point();
    let sun_radius = r.u16() as i16;
    let sun_color = r.color();
    let sky = r.color();
    let things = r.u32() as usize;
    let noise = r.u32() as usize;
    let mut list = Vec::with_capacity(things);
    for _ in 0..things {
        let color = r.color();
        let gloss = r.u8();
        let glow = r.color();
        let kind = r.u8();
        let first = r.point();
        let second = r.point();
        let shape = if kind == 0 {
            Shape::Ball { center: first, radius: second.x }
        } else {
            Shape::Block { low: first, high: second }
        };
        list.push(Thing { color, gloss, glow, shape });
    }
    let mut throws = Vec::with_capacity(noise);
    for _ in 0..noise {
        let mut die = [0u16; 16];
        for slot in &mut die {
            *slot = r.u16();
        }
        throws.push(die);
    }
    Scene {
        things: list,
        sun: Sun { center: sun_center, radius: sun_radius, color: sun_color },
        sky,
        camera: Camera { eye, corner, right, down },
        width,
        height,
        noise: throws,
    }
}

fn main() {
    let path = std::env::args().nth(1).expect("usage: plain SCENE > OUT.ppm");
    let mut data = Vec::new();
    std::fs::File::open(&path)
        .unwrap_or_else(|e| panic!("{path}: {e}"))
        .read_to_end(&mut data)
        .unwrap();
    let scene = parse(&data);
    std::io::stdout().write_all(&render(&scene)).unwrap();
}
