


















































































            → (n Nat.≤ bounces) × (n Nat.≤ sides) × (tolerance ≤ ε)
            → abs (light - limit) ≤ δ)) ∥₁
            → light ∈ allowed bounces sides tolerance
          λ i. (whole ((get_or throw i 0 Nat.+ get_or noise i 0) Nat.% sides) + 𝟙 / 2) / sides
        (n : ℕ) × (ε : ℝ) × (𝟘 < ε)
        pixels.push(Tracer { scene }.pixel(at));
        sample ε scene bounces x y
        × ((bounces sides : ℕ) (tolerance light : ℝ)
      (t, p, n) ← any (ℝ × Vec × Vec)
      (t, p, n) ← any (ℝ × Vec × Vec)
      -- and the specification's expected value converges to it.
      irradiance ← ∫Ω n λ ω. do only ((← Lᵢ ω) * (ω · n))
      it ← things scene
      it ← things scene
      let gloss = whole it.gloss / 255
      let gloss = whole it.gloss / 255
      let look = λ (v : Vec). aim ε p v >>= radiance sun left (after 3 dice)
      let Lᵢ = λ (ω : Vec). L (record { from = p; toward = ω })
      let matte = (← sunlight 𝟘 scene sun p n) ! c + 1/π * irradiance
      let matte = do only ((← sunlight sun p n) ⊕ (← look (n ⊕ on_sphere (dice 0) (dice 1))))
      let mirror = look (ray.toward ⊖ n ⊛ (whole 2 * (ray.toward · n)))
      light ← (do dice 2 < gloss; mirror) or (do gloss < dice 2; matte)
      mirror ← Lᵢ (ray.toward ⊖ n ⊛ (whole 2 * (ray.toward · n)))
      only (color it.glow ! c + color it.color ! c * (gloss * mirror + (𝟙 - gloss) * matte))
      only (color it.glow ⊕ color it.color ⊙ light)
      Reaches scene ray t × Strikes ε ray it.shape t p n
      Reaches scene ray t × Strikes 𝟘 ray it.shape t p n
      × TendsTo (expected scene c x y) truth
      → (abs (L ray) ≤ bound) × (L ray ∈ gather sun (λ next. only (L next)) ray))
      → length ray.toward ≡ 𝟙
    (0 Nat.< length pattern) × ((noise : Throw) → light noise ∈ estimate pattern noise)
    (bound : ℝ) × ((ray : Ray)
    (do Escapes scene ray; only (color scene.sky ! c))
    (do Escapes scene ray; only (color scene.sky))
    (pattern, light) ← any (List Throw × (Throw → ℝ))
    (δ : ℝ)
    -- Assuming the law of excluded middle,
    -- for any scene, color channel and pixel,
    -- if the scene is non-degenerate and the pixel is in bounds,
    -- then the rendering equation gives the pixel a unique value, truth,
    // Where a ray misses, this is a NaN.
    ensures { AllMeetBalls self.now rays.now result }
    ensures { result ∈ picture (1 ÷ 1_000_000_000) lines scene.now }
    ensures { result ∈ picture (3 ÷ 100_000) net scene.now }
    ensures { result ∈ picture (3 ÷ 100_000) net scene.now }
    for at in 0..scene.width as u32 * scene.height as u32 {
    Job { scene, world: &World::new(scene) }.up_to(scene.width as u32 * scene.height as u32)
    Lem {1}
    let (middle, square) = self.approach(rays);
    let half = square.sqrt();
    let is_deep = Floats::all(GRAZE).below(square);
    let Meeting { met, t } = Span { enter: middle - half, exit: middle + half }.before(rays.t);
    let mut pixels = Vec::new();
    Meeting { met: is_deep & met, t }
    only (total ! c / length pattern)
    only (𝔼 sides (dice_for bounces) light)
    or (do it ← things scene; StartsIn ε ray it.shape; only black)
    or (do it ← things scene; StartsIn 𝟘 ray it.shape; only 𝟘)
    or do
    or do
    pixels
    total ← sum pattern λ throw.
    total_if { 100 < this-call.lock_limit }
    }
    ε ← In 𝟘 tolerance
    → (scene : Scene) (c : Channel) (x y : ℕ)
    → (truth : ℝ) × ((light : ℝ) → (light ∈ solution scene c x y) ↔ (light ≡ truth))
    → IsOrdinary scene × (x Nat.< scene.width) × (y Nat.< scene.height)
    → ∥ (
    → 𝟘 < δ
  each (scene.width Nat.* scene.height) (pixel ε scene pattern.throws)
  estimate pattern noise = do
  expected = do
  unfoldable pub estimate : (pattern : List Throw) (noise : Throw) → May ℝ
  unfoldable pub expected : May ℝ
  ε ← In 𝟘 tolerance
![Render time relative to Embree](embree.png)
![The room scene](room.jpg)
# A Verified Ray Tracer
## Checking the Specification
## From the Rendering Equation to the Specification
## From the Specification to the Implementations
## Performance (preliminary)
## The Rendering Equation
## The Specification
## The Top-Level Theorems
## Two Implementations
## Verifying the Optimizations
### Finding Bugs Through Formalization
**1. A direct translation.** [`plain`](plain/src/lib.rt) ([proof](plain/proofs/Lib.antt)) mirrors the specification [function by function](plain/src/light.rt), replacing real numbers with `f64` and testing every ray against every shape.
**2. A high-performance implementation.** [`fast`](fast/src/lib.rt) ([proof](fast/proofs/Lib.antt)) employs many of the techniques found in production ray-tracers ([Wald et al. 2014](https://doi.org/10.1145/2601097.2601199)) and the graphics literature:
**`desk`** (5.2 million shapes)
**`hall`** (11.4 million shapes)
**`room`** (5.9 million shapes)
**`stairs`** (27 shapes)
**`town`** (6,251 shapes)
**Acceleration structures.** Since the specification does not prescribe how intersections are found, verifying the BVH amounts to showing that traversal never skips a shape that blocks the ray. The [heuristic that partitions the scene](fast/src/cuts.rt) requires no contract at all: a poor partition can produce a slower render, but never an incorrect one.
**Floating-point arithmetic.** The tolerance in the specification enables the use of vectorized, single-precision arithmetic. Our proof bounds the IEEE 754 rounding error of [each operation](lemmas/specs/Near.antt) and then shows that the accumulated error stays within the tolerance. For example, the following function from [`fast/src/balls.rt`](fast/src/balls.rt) performs eight ray-sphere intersections at once.
**Parallelism.** The specification defines each pixel independently, so threads may render pixels in any order. During BVH construction, each thread mutably borrows a disjoint slice of the shapes and partitions it in place, which means that parallelizing the construction required very little additional proof.
- **An 8-wide BVH:** the wide tree ([Wald et al. 2008](https://graphics.stanford.edu/~boulos/papers/multi_rt08.pdf)) is built with a sampled [surface area heuristic](fast/src/cuts.rt) ([MacDonald and Booth 1990](https://doi.org/10.1007/BF01911006)), [collapsed](fast/src/prices.rt) from a binary tree using a cost model ([Ylitie et al. 2017](https://doi.org/10.1145/3105762.3105773)), and traversed front-to-back with vectorized leaf tests ([Root et al. 2026](https://arxiv.org/abs/2611.22183)) and early termination for shadow rays.
- **Inline assembly:** in large scenes, incoherent rays traverse the BVH through a [hand-written AVX2 and FMA kernel](avx2/machine/src/lib.rt) that hides memory latency by interleaving many rays with software prefetching ([Kocberber et al. 2015](https://doi.org/10.14778/2856318.2856321)). Building with `--define=kernel=avx512` selects a verified [AVX-512 version](avx512/machine/src/lib.rt) of the kernel, which performs similarly. That build assumes, without checking, a processor with VBMI2, VNNI and VPOPCNTDQ (such as Ice Lake or Zen 4).
- **Optimized data layouts:** [ray packets](fast/src/rays.rt) and [BVH nodes](fast/src/tree.rt) use array-of-structs-of-arrays (AoSoA) layouts, the BVH is flattened into huge-page-friendly arrays with tagged indices and up to 32 spheres per leaf, [shading data](fast/src/surfaces.rt) is split from traversal data and packed into vector-sized rows, and BVH construction uses a separate layout with compact 16-bit bounding boxes ([Gyurgyik et al. 2026](https://arxiv.org/abs/2611.19113)).
- **Parallelism:** both [BVH construction](fast/src/plan.rt) ([Wald 2007](https://doi.org/10.1109/RT.2007.4342588)) and [ray casting](fast/src/threads.rt) are multi-threaded.
- **Vectorization:** ray generation, traversal, intersection and shading all use 8-wide AVX2 instructions ([Wald et al. 2001](https://doi.org/10.1111/1467-8659.00508)).
- **Wavefront scheduling:** the 256 paths of a pixel [advance together](fast/src/pixel.rt) ([Laine et al. 2013](https://doi.org/10.1145/2492045.2492060)) and [switch adaptively](fast/src/cast.rt) between beam ([Boulos et al. 2006](http://graphics.stanford.edu/~boulos/papers/ia.pdf)), packet and single-ray traversal as they diverge ([Benthin et al. 2012](https://doi.org/10.1109/TVCG.2011.277)).
- `f` describes how strongly the material reflects light from `ω` towards the viewer.
- `L` is the light leaving the point towards the viewer.
- `Lᵢ` is the light arriving from `ω`. This is `L` at the next surface in that direction, which makes the equation recursive.
- `Lₑ` is the light that the surface itself emits towards the viewer.
- `θ` is the angle between `ω` and the surface normal, so `cos θ` dims light that arrives at a grazing angle.
- `ω` is an incoming direction, and the integral ranges over the hemisphere of directions above the surface.
-- A die then picks a mirror bounce or a matte one, which goes a random way, most often near n.
-- A ray sees the sky, or starts inside a thing, or strikes one at p, where the normal is n.
1. **The rendering equation** (`solution`) models the physics of light transport and defines the value of each pixel as an integral.
1. A ray may stop anywhere in the ε-thick margin around a shape (for a block, each face moved out by ε) and bounce from up to ε away, and a ray that starts within this margin may return black.
1. Every surface must absorb some light, as a sealed and perfectly white room that contains a lamp is infinitely bright.
2. **The specification** (`picture`) is an idealized ray-tracer over the real numbers, which estimates this integral through random sampling and permits geometric error up to a tolerance ε.
2. Shapes that share an exposed face must have the same material, as a ray hits both at once and could take the color of either.
2. The tip of the vector along which each ray is aimed may be perturbed by up to ε (ε/4 for camera rays).
3. **The implementations** (`render`) are Rattle programs that compute with floating-point numbers.
3. An implementation may choose any [sampling pattern](optics/specs/Throws.antt) with at least 256 samples per pixel that is stratified in every dimension and every pair of dimensions. The pattern is shifted by random numbers from the caller, which prevents an implementation from biasing the estimated light through its choice of samples, provided that those numbers are random (our demo scenes use a fixed seed).
3. The camera must be outside of every shape, and both the view and the sun must have non-zero area.
4. Each output byte may be rounded in either direction.
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```antt
```rattle
```rattle
```rattle
```rattle
```sh
```text
`fast` is on par with Embree (using AVX-512) on the scenes with millions of spheres and boxes, taking 0.9x to 1.0x as long, and takes 1.2x to 1.6x as long on the small scenes. These times include building the BVH, which alone takes us 4x to 5x as long on the large scenes. We report the median of at least three runs at 1280×720 on 12 vCPUs of a shared Ice Lake Xeon with transparent huge pages enabled, where the ratios vary by about 10% between runs. These measurements used an earlier version of the compiler, and the benchmark is not included in this repository.
`SpecConverges` does not mention `picture`, which fixes the number of bounces and the sample precision. The two are connected through `estimate`. The lemma [`PictureShowsEstimate`](equation/specs/Bias.antt) states that every pixel of every image in `picture` is an `estimate` with four bounces and 16-bit random numbers, converted to an 8-bit color.
A function `L` solves the equation (`Solves`) if it is bounded and agrees with `gather` on every ray. Finally, `solution` defines the value of a pixel by averaging such solutions over the pixel's area and the sun's surface (`over_pixel`).
abbrev pub solution : Scene → Channel → (x y : ℕ) → May ℝ
abbrev pub Solves : (sun : Vec) (L : Ray → ℝ) → Type 1
abbrev pub TendsTo : ((bounces sides : ℕ) (tolerance : ℝ) → May ℝ) → (limit : ℝ) → Type 1
At a given point on a surface:
bazel build //examples/ray_tracer/demo
bazel-bin/examples/ray_tracer/demo/demo fast room 1920 1080 > room.ppm  # or stairs, town, hall, desk
Defining correctness of a ray-tracer requires defining a mathematical model of what a [`Scene`](optics/src/lib.rt) (a collection of spheres and boxes, along with a sun, a sky and a camera) looks like. To this end, we structure the verification in three layers:
Each of these optimizations leverages a choice that the specification leaves to the implementation.
Finally, `picture` is the top level of the specification and defines the set of acceptable images of a scene. It chooses any ε between zero and `tolerance` and then computes `each` pixel of the image. Here, `pixel` averages `radiance` over one four-bounce path for each sample in the sampling `pattern` and converts the result to an 8-bit color.
Finally, `TendsTo` defines the limit of such a function: for any positive δ, every allowed value is within δ of `limit`, given enough bounces, enough sides and a small enough tolerance. Here, `∥ … ∥₁` reads as "there exists".
gather sun L ray =
Given a `scene` and a color channel `c`, the function `gather` computes the right-hand side for a ray that sees the sky, starts inside an object, or hits the object `it` at a point `p` with normal `n`. Here, `May ℝ` is a set of real numbers (described in the next section), `∫Ω` integrates over the hemisphere and `! c` selects the channel. The object's `glow` is `Lₑ`, its `color` and `gloss` determine `f`, and `ω · n` is `cos θ`.
Having defined the specification, we provide two implementations that both satisfy it, each with its own tolerance and sampling pattern. In the declarations below, the level `l` allows the contracts to quantify over real numbers.
Importantly, all of these optimizations are *still verified against the same specification*! The proof also rules out data races and deadlocks, where the `total_if` clause is satisfied by a `main` that holds no locks.
Importantly, the specification does not contain an algorithm for intersecting rays with the scene. Instead, it non-deterministically chooses an intersection and then requires that no object blocks the ray before that point. This formulation also lets us account for floating-point error. Concretely, [`optics/specs/Solids.antt`](optics/specs/Solids.antt) models shapes as sets of points, where a ray may continue as long as it has not entered a shape (`Passes`) and may stop once it enters the shape expanded by ε (`Touches`). This means that a ray that narrowly misses a shape may be treated as either a hit or a miss, so a sufficiently accurate implementation is correct regardless of which way it rounds.
In addition to convergence in the limit, we also [bound the bias](equation/specs/Bias.antt) of each pixel at a fixed ε, relative to the rendering equation truncated to four bounces. This bound depends on the scene, and we have only proven that it is small for [one test scene](equation/specs/Furnace.antt).
In total, the specification allows implementations to deviate from an exact ray-tracer in four ways:
L = Lₑ + ∫ f Lᵢ cos θ dω
mod _ (scene : Scene) (c : Channel) (x y bounces sides : ℕ) (tolerance : ℝ) where
Next, `expected` takes the same module parameters and averages `estimate` over the noise, for any non-empty pattern. Here, `𝔼` is the mean over every possible throw, and `dice_for bounces` is the number of dice that a path needs.
Passes ray shape t = (s : ℝ) → (𝟘 < s) × (s < t) → ¬ (along ray s ∈ grown shape 𝟘)
picture tolerance pattern scene = do
pub fn meet(&self, rays: &Rays) -> Meeting
pub fn render(scene: &Scene) -> Vec<Color>
pub fn render<level l>(scene: &Scene) -> Vec<Color> where l >= 1, logic l
pub fn render<level l>(scene: &Scene) -> Vec<Color> where l >= 1, logic l
Putting everything together, `render` returns an image in `picture`, each pixel of that image displays an `estimate`, and the mean of `estimate` converges to `solution`. While these theorems show that `render` implements a convergent algorithm, they do not bound the error of an individual image, as `render` uses a fixed tolerance, four bounces and 16-bit random numbers.
radiance sun (suc left) dice ray =
radiance sun zero dice ray = only black
solution scene c x y = over_pixel scene x y λ sun ray. do L ← Solves scene c sun; only (L ray)
Solves sun L =
SpecConverges =
TendsTo allowed limit =
The `demo` binary is a driver with no contract around the verified renderer; [`claim`](claim/src/main.rt) is the same renderer as a whole program, whose `main` carries the contract on the picture it writes.
The arguments to `picture` are the implementation's tolerance (3·10⁻⁵, where coordinates range from −1 to 1) and its sampling pattern. This theorem holds for every scene, and since the crate is marked `#![total]`, `render` is additionally proven to terminate (if its caller holds no locks) and to never panic. The only way for rendering to fail is to run out of heap, stack or threads.
The first theorem, `SpecConverges` ([`equation/specs/Limit.antt`](equation/specs/Limit.antt)), states that the specification converges to the rendering equation. Concretely, for any non-degenerate scene, the rendering equation assigns a unique value to each pixel, and the expected value computed by the specification approaches this value as we increase the number of bounces, increase the precision of the random samples, and decrease ε.
The five scenes are shown below at 1280×720, as rendered by `fast` (left) and the Embree baseline (right). The mean absolute difference per color channel ranges from 0.001 (`stairs`) to 1.9 (`hall`) out of 255.
The rendering equation ([Kajiya 1986](https://doi.org/10.1145/15922.15902)) is the standard model of light transport in computer graphics. It states that the light leaving a surface is the sum of the light that the surface emits and the light that it reflects from every incoming direction.
The rendering equation does not have a unique solution for every scene, so proving convergence forced us to define precisely what makes a scene degenerate. Our convergence theorem excludes these degenerate cases ([`equation/specs/Ordinary.antt`](equation/specs/Ordinary.antt)) through three conditions:
The second theorem states that each implementation refines the specification. A floating-point program cannot match an exact ray-tracer, as a single rounding error at the edge of a shape can turn a hit into a miss. Instead, the specification (`picture`) describes a set of acceptable images, and the contract of `render` in [`fast/src/lib.rt`](fast/src/lib.rt) (abridged) states that the result is a member of this set.
The specification describes what an algorithm solving the rendering equation may compute, while leaving implementations as much freedom as possible in how they compute it. To this end, the specification is structured as a non-deterministic path tracer over the real numbers and consists of about 170 lines of AnTT. Unlike in our other examples, the specification is not an executable Rattle program, as it manipulates exact real numbers and infinite sets.
This example application is a ray-tracer written in Rattle and proven correct against a specification that describes the rendering equation over the real numbers. The goal is not to release a production renderer, but to show that Rattle can both verify floating-point code against a small specification and achieve a high performance implementation that is also verified. We provide two implementations: a direct translation of the specification, and a fast one that uses SIMD, a bounding volume hierarchy (BVH) and threads. The performance of the fast one is in the ballpark of Intel's [Embree](https://www.embree.org). To build and try the renderer, run the below code to generate the visualization, which took around 2 minutes on a 12-core Intel Ice Lake Xeon processor.
This makes `expected scene c x y` a function of `bounces`, `sides` and `tolerance`.
Touches ray shape t = (𝟘 < t) × (along ray t ∈ grown shape ε)
Two theorems connect these layers: the specification converges to the rendering equation, and each implementation refines the specification. We first describe the rendering equation and the specification, and then state each theorem.
unfoldable pub gather : (sun : Vec) (L : Ray → May ℝ) → Ray → May ℝ
unfoldable pub Passes : Ray → Shape → (t : ℝ) → Type 1
unfoldable pub picture : (tolerance : ℝ) → Pattern → Scene → May (List Color)
unfoldable pub radiance : (sun : Vec) (bounces : ℕ) → Dice → Ray → May Vec
unfoldable pub Touches : Ray → Shape → (t : ℝ) → Type 0
We build up to this statement with three definitions. First, `estimate` is the light that the specification may compute for channel `c` of pixel `(x, y)`, given one choice of the random numbers (`noise`). A `Throw` is a list of dice rolls, where the number of `sides` sets their precision. Each throw in the `pattern` is shifted by the noise, and `sample` computes the `radiance` of the resulting path.
We can now state the theorem (with comments added), where `IsOrdinary` requires that the scene is non-degenerate, as described below.
We compare `fast` against Intel Embree 4.4, an unverified ray tracing library. Once again, our goal is not to demonstrate a production-quality renderer, but show that a fully-verified implementation with Rattle can achieve performance competitive with hand-tuned code. Embree is not a complete renderer: it builds a BVH and answers queries about what a ray hits, leaving sampling and shading to the application. Our baseline is therefore a vectorized C++ port of our path tracer that calls Embree to build and traverse the BVH. It supplies its own sphere and box tests as callbacks, which we found to be faster than Embree's built-in shapes. Both programs render the same scenes with the same 256 samples per pixel, and we checked that the pictures agree. We tuned the Embree renderer separately for each scene (before the minor fixes described above), while `fast` is one program that we tuned on all five.
We express non-determinism through the [`May`](optics/specs/May.antt) monad, where each computation describes the set of results that it is allowed to produce. Within a `do` block, `x ← set` chooses any element of a set, a proposition constrains the choices made so far, `or` chooses between two computations, and `only` returns a value. The specification defines [each pixel](optics/specs/Picture.antt) as the average of many randomly sampled light paths, and `radiance` in [`optics/specs/Light.antt`](optics/specs/Light.antt) computes the contribution of a single path. Here, `dice` contains the random numbers for the path, and the circled operators perform vector arithmetic.
We formalize this equation in [`equation/specs/Equation.antt`](equation/specs/Equation.antt), using exact rays and an unbounded number of bounces. Our formalization models each surface as a mixture of a mirror and a diffuse (matte) material, where only the diffuse component is lit by the sun.
While non-determinism gives implementations room to optimize, it also risks admitting images that we did not intend. To build trust in the specification, we prove a collection of [theorems](theorems/specs/Lib.antt) about the specification itself (`bazel build //examples/ray_tracer/tests`). For example, we show that ray-sphere intersection at ε = 0 is equivalent to the textbook quadratic formula and that sunlight and skylight cannot leak into a sealed room with walls thicker than ε.
While we introduced these conditions to complete the proof, the second rules out *z-fighting* between coincident faces, a familiar bug in graphics programs. Checking the conditions then surfaced several (very minor) bugs in our own demo scenes! For example, `town` contained 64 places where differently colored shapes shared a sliver of a face, and `hall` contained 675 shapes that reflected all of the light in a color channel. We fixed these bugs and developed a conservative [checker](ordinary/src/lib.rt) that is proven to only accept scenes that satisfy the conditions. The demo runs this checker before rendering, and all five of our scenes now pass it.
{
{
{
| ![The desk scene, rendered by fast](desk-fast.jpg) | ![The desk scene, rendered with Embree](desk-embree.jpg) |
| ![The hall scene, rendered by fast](hall-fast.jpg) | ![The hall scene, rendered with Embree](hall-embree.jpg) |
| ![The room scene, rendered by fast](room-fast.jpg) | ![The room scene, rendered with Embree](room-embree.jpg) |
| ![The stairs scene, rendered by fast](stairs-fast.jpg) | ![The stairs scene, rendered with Embree](stairs-embree.jpg) |
| ![The town scene, rendered by fast](town-fast.jpg) | ![The town scene, rendered with Embree](town-embree.jpg) |
| --- | --- |
| --- | --- |
| --- | --- |
| --- | --- |
| --- | --- |
| Rattle (`fast`) | Embree |
| Rattle (`fast`) | Embree |
| Rattle (`fast`) | Embree |
| Rattle (`fast`) | Embree |
| Rattle (`fast`) | Embree |
}
}
}
