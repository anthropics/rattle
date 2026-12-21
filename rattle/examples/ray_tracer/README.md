# A Verified Ray Tracer

This example application is a ray-tracer written in Rattle and proven correct against a specification that describes the rendering equation over the real numbers. The goal is not to release a production renderer, but to show that Rattle can both verify floating-point code against a small specification and achieve a high performance implementation that is also verified. We provide two implementations: a direct translation of the specification, and a fast one that uses SIMD, a bounding volume hierarchy (BVH) and threads. The performance of the fast one is in the ballpark of Intel's [Embree](https://www.embree.org). To build and try the renderer, run the below code to generate the visualization, which took around 2 minutes on a 12-core Intel Ice Lake Xeon processor.

```sh
bazel build //examples/ray_tracer/demo
bazel-bin/examples/ray_tracer/demo/demo fast room 1920 1080 > room.ppm  # or stairs, town, hall, desk
```

The `demo` binary is a driver with no contract around the verified renderer; [`claim`](claim/src/main.rt) is the same renderer as a whole program, whose `main` carries the contract on the picture it writes.

![The room scene](room.jpg)

## The Top-Level Theorems

Defining correctness of a ray-tracer requires defining a mathematical model of what a [`Scene`](optics/src/lib.rt) (a collection of spheres and boxes, along with a sun, a sky and a camera) looks like. To this end, we structure the verification in three layers:

1. **The rendering equation** (`solution`) models the physics of light transport and defines the value of each pixel as an integral.
2. **The specification** (`picture`) is an idealized ray-tracer over the real numbers, which estimates this integral through random sampling and permits geometric error up to a tolerance ε.
3. **The implementations** (`render`) are Rattle programs that compute with floating-point numbers.

Two theorems connect these layers: the specification converges to the rendering equation, and each implementation refines the specification. We first describe the rendering equation and the specification, and then state each theorem.

## The Rendering Equation

The rendering equation ([Kajiya 1986](https://doi.org/10.1145/15922.15902)) is the standard model of light transport in computer graphics. It states that the light leaving a surface is the sum of the light that the surface emits and the light that it reflects from every incoming direction.

```text
L = Lₑ + ∫ f Lᵢ cos θ dω
```

At a given point on a surface:

- `L` is the light leaving the point towards the viewer.
- `Lₑ` is the light that the surface itself emits towards the viewer.
- `ω` is an incoming direction, and the integral ranges over the hemisphere of directions above the surface.
- `Lᵢ` is the light arriving from `ω`. This is `L` at the next surface in that direction, which makes the equation recursive.
- `f` describes how strongly the material reflects light from `ω` towards the viewer.
- `θ` is the angle between `ω` and the surface normal, so `cos θ` dims light that arrives at a grazing angle.

We formalize this equation in [`equation/specs/Equation.antt`](equation/specs/Equation.antt), using exact rays and an unbounded number of bounces. Our formalization models each surface as a mixture of a mirror and a diffuse (matte) material, where only the diffuse component is lit by the sun.

Given a `scene` and a color channel `c`, the function `gather` computes the right-hand side for a ray that sees the sky, starts inside an object, or hits the object `it` at a point `p` with normal `n`. Here, `May ℝ` is a set of real numbers (described in the next section), `∫Ω` integrates over the hemisphere and `! c` selects the channel. The object's `glow` is `Lₑ`, its `color` and `gloss` determine `f`, and `ω · n` is `cos θ`.

```antt
unfoldable pub gather : (sun : Vec) (L : Ray → May ℝ) → Ray → May ℝ
gather sun L ray =
    (do Escapes scene ray; only (color scene.sky ! c))
    or (do it ← things scene; StartsIn 𝟘 ray it.shape; only 𝟘)
    or do
      it ← things scene
      (t, p, n) ← any (ℝ × Vec × Vec)
      Reaches scene ray t × Strikes 𝟘 ray it.shape t p n
      let Lᵢ = λ (ω : Vec). L (record { from = p; toward = ω })
      mirror ← Lᵢ (ray.toward ⊖ n ⊛ (whole 2 * (ray.toward · n)))
      irradiance ← ∫Ω n λ ω. do only ((← Lᵢ ω) * (ω · n))
      let matte = (← sunlight 𝟘 scene sun p n) ! c + 1/π * irradiance
      let gloss = whole it.gloss / 255
      only (color it.glow ! c + color it.color ! c * (gloss * mirror + (𝟙 - gloss) * matte))
```

A function `L` solves the equation (`Solves`) if it is bounded and agrees with `gather` on every ray. Finally, `solution` defines the value of a pixel by averaging such solutions over the pixel's area and the sun's surface (`over_pixel`).

```antt
abbrev pub Solves : (sun : Vec) (L : Ray → ℝ) → Type 1
Solves sun L =
    (bound : ℝ) × ((ray : Ray)
      → length ray.toward ≡ 𝟙
      → (abs (L ray) ≤ bound) × (L ray ∈ gather sun (λ next. only (L next)) ray))

abbrev pub solution : Scene → Channel → (x y : ℕ) → May ℝ
solution scene c x y = over_pixel scene x y λ sun ray. do L ← Solves scene c sun; only (L ray)
```

## The Specification

The specification describes what an algorithm solving the rendering equation may compute, while leaving implementations as much freedom as possible in how they compute it. To this end, the specification is structured as a non-deterministic path tracer over the real numbers and consists of about 170 lines of AnTT. Unlike in our other examples, the specification is not an executable Rattle program, as it manipulates exact real numbers and infinite sets.

We express non-determinism through the [`May`](optics/specs/May.antt) monad, where each computation describes the set of results that it is allowed to produce. Within a `do` block, `x ← set` chooses any element of a set, a proposition constrains the choices made so far, `or` chooses between two computations, and `only` returns a value. The specification defines [each pixel](optics/specs/Picture.antt) as the average of many randomly sampled light paths, and `radiance` in [`optics/specs/Light.antt`](optics/specs/Light.antt) computes the contribution of a single path. Here, `dice` contains the random numbers for the path, and the circled operators perform vector arithmetic.

```antt
-- A ray sees the sky, or starts inside a thing, or strikes one at p, where the normal is n.
-- A die then picks a mirror bounce or a matte one, which goes a random way, most often near n.
unfoldable pub radiance : (sun : Vec) (bounces : ℕ) → Dice → Ray → May Vec
radiance sun zero dice ray = only black
radiance sun (suc left) dice ray =
    (do Escapes scene ray; only (color scene.sky))
    or (do it ← things scene; StartsIn ε ray it.shape; only black)
    or do
      it ← things scene
      (t, p, n) ← any (ℝ × Vec × Vec)
      Reaches scene ray t × Strikes ε ray it.shape t p n
      let look = λ (v : Vec). aim ε p v >>= radiance sun left (after 3 dice)
      let mirror = look (ray.toward ⊖ n ⊛ (whole 2 * (ray.toward · n)))
      let matte = do only ((← sunlight sun p n) ⊕ (← look (n ⊕ on_sphere (dice 0) (dice 1))))
      let gloss = whole it.gloss / 255
      light ← (do dice 2 < gloss; mirror) or (do gloss < dice 2; matte)
      only (color it.glow ⊕ color it.color ⊙ light)
```

Importantly, the specification does not contain an algorithm for intersecting rays with the scene. Instead, it non-deterministically chooses an intersection and then requires that no object blocks the ray before that point. This formulation also lets us account for floating-point error. Concretely, [`optics/specs/Solids.antt`](optics/specs/Solids.antt) models shapes as sets of points, where a ray may continue as long as it has not entered a shape (`Passes`) and may stop once it enters the shape expanded by ε (`Touches`). This means that a ray that narrowly misses a shape may be treated as either a hit or a miss, so a sufficiently accurate implementation is correct regardless of which way it rounds.

```antt
unfoldable pub Passes : Ray → Shape → (t : ℝ) → Type 1
Passes ray shape t = (s : ℝ) → (𝟘 < s) × (s < t) → ¬ (along ray s ∈ grown shape 𝟘)

unfoldable pub Touches : Ray → Shape → (t : ℝ) → Type 0
Touches ray shape t = (𝟘 < t) × (along ray t ∈ grown shape ε)
```

Finally, `picture` is the top level of the specification and defines the set of acceptable images of a scene. It chooses any ε between zero and `tolerance` and then computes `each` pixel of the image. Here, `pixel` averages `radiance` over one four-bounce path for each sample in the sampling `pattern` and converts the result to an 8-bit color.

```antt
unfoldable pub picture : (tolerance : ℝ) → Pattern → Scene → May (List Color)
picture tolerance pattern scene = do
  ε ← In 𝟘 tolerance
  each (scene.width Nat.* scene.height) (pixel ε scene pattern.throws)
```

In total, the specification allows implementations to deviate from an exact ray-tracer in four ways:

1. A ray may stop anywhere in the ε-thick margin around a shape (for a block, each face moved out by ε) and bounce from up to ε away, and a ray that starts within this margin may return black.
2. The tip of the vector along which each ray is aimed may be perturbed by up to ε (ε/4 for camera rays).
3. An implementation may choose any [sampling pattern](optics/specs/Throws.antt) with at least 256 samples per pixel that is stratified in every dimension and every pair of dimensions. The pattern is shifted by random numbers from the caller, which prevents an implementation from biasing the estimated light through its choice of samples, provided that those numbers are random (our demo scenes use a fixed seed).
4. Each output byte may be rounded in either direction.

## From the Rendering Equation to the Specification

The first theorem, `SpecConverges` ([`equation/specs/Limit.antt`](equation/specs/Limit.antt)), states that the specification converges to the rendering equation. Concretely, for any non-degenerate scene, the rendering equation assigns a unique value to each pixel, and the expected value computed by the specification approaches this value as we increase the number of bounces, increase the precision of the random samples, and decrease ε.

We build up to this statement with three definitions. First, `estimate` is the light that the specification may compute for channel `c` of pixel `(x, y)`, given one choice of the random numbers (`noise`). A `Throw` is a list of dice rolls, where the number of `sides` sets their precision. Each throw in the `pattern` is shifted by the noise, and `sample` computes the `radiance` of the resulting path.

```antt
mod _ (scene : Scene) (c : Channel) (x y bounces sides : ℕ) (tolerance : ℝ) where
  unfoldable pub estimate : (pattern : List Throw) (noise : Throw) → May ℝ
  estimate pattern noise = do
    ε ← In 𝟘 tolerance
    total ← sum pattern λ throw.
        sample ε scene bounces x y
          λ i. (whole ((get_or throw i 0 Nat.+ get_or noise i 0) Nat.% sides) + 𝟙 / 2) / sides
    only (total ! c / length pattern)
```

Next, `expected` takes the same module parameters and averages `estimate` over the noise, for any non-empty pattern. Here, `𝔼` is the mean over every possible throw, and `dice_for bounces` is the number of dice that a path needs.

```antt
  unfoldable pub expected : May ℝ
  expected = do
    (pattern, light) ← any (List Throw × (Throw → ℝ))
    (0 Nat.< length pattern) × ((noise : Throw) → light noise ∈ estimate pattern noise)
    only (𝔼 sides (dice_for bounces) light)
```

This makes `expected scene c x y` a function of `bounces`, `sides` and `tolerance`.

Finally, `TendsTo` defines the limit of such a function: for any positive δ, every allowed value is within δ of `limit`, given enough bounces, enough sides and a small enough tolerance. Here, `∥ … ∥₁` reads as "there exists".

```antt
abbrev pub TendsTo : ((bounces sides : ℕ) (tolerance : ℝ) → May ℝ) → (limit : ℝ) → Type 1
