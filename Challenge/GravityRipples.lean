module
public import Mathlib
@[expose] public section
noncomputable section

namespace GravityRipples

open scoped ContDiff

/-- Null coordinates u,v, a boost coordinate b, and a translational coordinate Z. -/
abbrev Point := Fin 4 → ℝ

/-- A scalar field of the two null coordinates. -/
abbrev Profile := ℝ × ℝ → ℝ

/-- The four possibly nonzero metric entries, in order uv, vu, bb, ZZ. -/
abbrev MetricData := Point → Point

/-- The other index of the nonzero entry in each row of the metric. -/
def mate : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-- The coordinate derivative in direction i. -/
def dCoord (i : Fin 4) (f : Point → ℝ) (p : Point) : ℝ :=
  deriv (fun x : ℝ => f (fun j => p j + (if j = i then x else 0))) 0

/-- The first null derivative of a profile. -/
def du (f : Profile) : Profile := fun p => deriv (fun x => f (x, p.2)) p.1

/-- The second null derivative of a profile. -/
def dv (f : Profile) : Profile := fun p => deriv (fun y => f (p.1, y)) p.2

/-- The location of the wave onset in each null coordinate. -/
def onset (B : ℝ) : ℝ := Real.exp (-3 * B) / 8

/-- The left endpoint for the characteristic data. -/
def edge (B : ℝ) : ℝ := -(onset B) / 4

/-- The closed interval used for constructing the two-variable fields. -/
def domain (B : ℝ) : Set ℝ := Set.Icc (edge B) (4 * Real.exp B)

/-- The common open wave chart. Its flat end overlaps the observer's Cartesian chart. -/
def slab (B : ℝ) : Set Point :=
  {p | p 0 ∈ Set.Ioo (edge B) (4 * Real.exp B) ∧
       p 1 ∈ Set.Ioo (edge B) (4 * Real.exp B) ∧
       0 < p 0 + p 1 ∧ |p 2| < B + 8 / onset B ∧ |p 3| < 3}

/-- The flat chart coordinates T,X,Y,Z expressed in the wave chart near the observer.
The observer is at the Cartesian origin and its future vector is minus the T axis. -/
def cartesian (p : Point) : Point :=
  ![(p 0 + p 1) / 2 * Real.cosh (p 2), (p 0 - p 1) / 2,
    (p 0 + p 1) / 2 * Real.sinh (p 2), p 3]

/-- The Minkowski metric in the wave chart, obtained from the displayed Cartesian map. -/
def flat : MetricData := fun p => ![-1 / 2, -1 / 2, ((p 0 + p 1) / 2) ^ 2, 1]

/-- Equality with the flat metric on the common initial region. -/
def FlatStart (B : ℝ) (g : MetricData) : Prop :=
  ∀ p ∈ slab B, p 0 < onset B → p 1 < onset B → g p = flat p

/-- The full matrix entry represented by the sparse metric data. -/
def entry (g : MetricData) (i j : Fin 4) (p : Point) : ℝ :=
  if j = mate i then g p i else 0

/-- Pairing of two vectors in the coordinate metric. -/
def pairing (g : MetricData) (p v w : Point) : ℝ :=
  ∑ i : Fin 4, g p i * v i * w (mate i)

/-- Smoothness, symmetry and Lorentz signature in the wave chart. -/
def Lorentz (B : ℝ) (g : MetricData) : Prop :=
  (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun p => g p i) (slab B)) ∧
  ∀ p ∈ slab B, g p 0 = g p 1 ∧ g p 0 < 0 ∧ 0 < g p 2 ∧ 0 < g p 3

/-- The Levi-Civita coefficient with upper index k and lower indices i,j. -/
def christoffel (g : MetricData) (k i j : Fin 4) (p : Point) : ℝ :=
  (g p (mate k))⁻¹ / 2 *
    (dCoord i (entry g j (mate k)) p + dCoord j (entry g i (mate k)) p -
      dCoord (mate k) (entry g i j) p)

/-- Coordinate Ricci tensor obtained by contracting the curvature of the connection. -/
def ricci (g : MetricData) (i j : Fin 4) (p : Point) : ℝ :=
  ∑ k : Fin 4,
    (dCoord k (christoffel g k i j) p - dCoord j (christoffel g k i k) p +
      ∑ l : Fin 4,
        (christoffel g k k l p * christoffel g l i j p -
         christoffel g k j l p * christoffel g l k i p))

/-- The one-sided smooth exponential used to switch on the waves. -/
def rise (x : ℝ) : ℝ := if 0 < x then Real.exp (-(1 / x)) else 0

/-- A smooth envelope, zero up to the onset and one from twice the onset onwards. -/
def envelope (B x : ℝ) : ℝ :=
  let y := x / onset B - 1
  rise y / (rise y + rise (1 - y))

/-- The null-coordinate scale function obtained by integrating the averaged wave energy. -/
def lineScale (B ε x : ℝ) : ℝ :=
  x - 2 * ε ^ 2 * (∫ y in (0 : ℝ)..x, ∫ z in (0 : ℝ)..y, envelope B z ^ 2)

/-- The product of the two spatial orbit scale factors. -/
def radius (B ε u v : ℝ) : ℝ := (lineScale B ε u + lineScale B ε v) / 2

/-- Oscillatory characteristic data for the rescaled wave field. -/
def signal (B ε h x : ℝ) : ℝ :=
  if onset B < x then ε * h * x * envelope B x * Real.sin (Real.log x / h) else 0

/-- The polarized wave equation, its two metric constraints, the flat initial corner,
and incoming characteristic data. P is the polarization and G the base exponent. -/
def Wave (B ε h : ℝ) (P G : Profile) : Prop :=
  0 < h ∧
  (∀ u ∈ domain B, ∀ v ∈ domain B,
    ContDiffAt ℝ ∞ P (u, v) ∧ ContDiffAt ℝ ∞ G (u, v) ∧
    (u ≤ onset B → v ≤ onset B → P (u, v) = 0 ∧ G (u, v) = 0) ∧
    4 * radius B ε u v * du (dv P) (u, v) +
      deriv (lineScale B ε) v * du P (u, v) +
      deriv (lineScale B ε) u * dv P (u, v) = 0 ∧
    deriv (lineScale B ε) u * du G (u, v) =
      2 * radius B ε u v * du P (u, v) ^ 2 - ε ^ 2 * envelope B u ^ 2 ∧
    deriv (lineScale B ε) v * dv G (u, v) =
      2 * radius B ε u v * dv P (u, v) ^ 2 - ε ^ 2 * envelope B v ^ 2) ∧
  ∀ x ∈ domain B, onset B < x →
    Real.sqrt (radius B ε x (edge B)) * P (x, edge B) = signal B ε h x ∧
    Real.sqrt (radius B ε (edge B) x) * P (edge B, x) = signal B ε h x

/-- The metric with a boost symmetry and a translation symmetry. -/
def ripple (B ε : ℝ) (P G : Profile) : MetricData := fun p =>
  let w := P (p 0, p 1)
  let A := G (p 0, p 1) + w
  let R := radius B ε (p 0) (p 1)
  ![-Real.exp (2 * A) / 2, -Real.exp (2 * A) / 2,
    R ^ 2 * Real.exp (2 * w), Real.exp (-2 * w)]

/-- The smooth comparison metric, retaining the averaged orbit scale. -/
def background (B ε : ℝ) : MetricData := ripple B ε (fun _ => 0) (fun _ => 0)

/-- Uniform component error and first and second coordinate derivative bounds. -/
def MetricBounds (B h C : ℝ) (g g₀ : MetricData) : Prop :=
  ∀ p ∈ slab B, ∀ i : Fin 4,
    |g p i - g₀ p i| ≤ C * h ∧
    (∀ j : Fin 4, |dCoord j (fun x => g x i) p| ≤ C) ∧
    ∀ j k : Fin 4, |dCoord k (dCoord j (fun x => g x i)) p| ≤ C / h

/-- The acceleration in the affine geodesic equation. -/
def acceleration (g : MetricData) (p v : Point) : Point := fun k =>
  -(∑ i : Fin 4, ∑ j : Fin 4, christoffel g k i j p * v i * v j)

/-- Two open sky patches, using the two signs of the translational velocity. -/
def Direction (B σ a b : ℝ) : Prop := (σ = 1 ∨ σ = -1) ∧ |a| < B ∧ |b| < B

/-- The initial Cartesian time derivative with respect to the parameter z = |Z|. -/
def frequency (a b : ℝ) : ℝ := Real.cosh a * Real.cosh b

/-- The initial ray in the flat part of the wave chart, with its limiting label at z = 0. -/
def initialPath (σ a b z : ℝ) : Point :=
  ![Real.exp a * z, Real.exp (-a) * z, b, σ * z]

/-- Its affine velocity at unit observed frequency, in wave coordinates. -/
def launch (σ a b : ℝ) : Point :=
  (frequency a b)⁻¹ • ![Real.exp a, Real.exp (-a), 0, σ]

/-- Ray positions, affine velocities and elapsed affine lengths indexed by σ,a,b,z. -/
structure Fan where
  pos : ℝ → ℝ → ℝ → ℝ → Point
  vel : ℝ → ℝ → ℝ → ℝ → Point
  clock : ℝ → ℝ → ℝ → ℝ → ℝ

/-- The cut at affine length s, with z restricted to the interval of construction. -/
def AtLength (F : Fan) (σ a b s z : ℝ) : Prop :=
  z ∈ Set.Icc (0 : ℝ) 2 ∧ F.clock σ a b z = s

/-- Affine null geodesics using z = |Z| as independent variable, with genuine angle
derivatives. The common flat segment fixes the observer, launch and normalization. -/
def Rays (B : ℝ) (g : MetricData) (F : Fan) : Prop :=
  ∀ σ a b : ℝ, Direction B σ a b →
    (∀ z ∈ Set.Icc (0 : ℝ) 2, z * Real.exp B ≤ onset B / 2 →
      F.pos σ a b z = initialPath σ a b z ∧ F.vel σ a b z = launch σ a b ∧
      F.clock σ a b z = frequency a b * z) ∧
    (∀ z ∈ Set.Ioc (0 : ℝ) 2,
      F.pos σ a b z ∈ slab B ∧ F.pos σ a b z 3 = σ * z ∧
      0 < F.vel σ a b z 0 ∧ 0 < F.vel σ a b z 1 ∧ 0 < σ * F.vel σ a b z 3 ∧
      pairing g (F.pos σ a b z) (F.vel σ a b z) (F.vel σ a b z) = 0 ∧
      HasDerivAt (F.clock σ a b) (σ * F.vel σ a b z 3)⁻¹ z ∧
      HasDerivAt (F.pos σ a b) ((σ * F.vel σ a b z 3)⁻¹ • F.vel σ a b z) z ∧
      HasDerivAt (F.vel σ a b)
        ((σ * F.vel σ a b z 3)⁻¹ • acceleration g (F.pos σ a b z) (F.vel σ a b z)) z ∧
      DifferentiableAt ℝ (fun x => F.pos σ x b z) a ∧
      DifferentiableAt ℝ (fun y => F.pos σ a y z) b) ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃! z : ℝ, AtLength F σ a b s z

/-- The first angular variation on the cut of constant z. -/
def firstVariation (F : Fan) (σ a b z : ℝ) : Point :=
  deriv (fun x => F.pos σ x b z) a

/-- The second angular variation on the cut of constant z. -/
def secondVariation (F : Fan) (σ a b z : ℝ) : Point :=
  deriv (fun y => F.pos σ a y z) b

/-- Gram area divided by solid angle. The sky density in a,b is 1/(cosh a cosh² b). -/
def distanceSq (g : MetricData) (F : Fan) (σ a b z : ℝ) : ℝ :=
  if z = 0 then 0 else
    let p := F.pos σ a b z
    let v := firstVariation F σ a b z
    let w := secondVariation F σ a b z
    Real.cosh a * Real.cosh b ^ 2 *
      Real.sqrt (pairing g p v v * pairing g p w w - pairing g p v w ^ 2)

/-- The characteristic waves exist, give exact smooth vacuum metrics and have uniform
bounds in the fixed chart. The common smooth limit has nonzero Ricci curvature. -/
theorem crossing_vacua (B : ℝ) (hB : 0 < B) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      Lorentz B (background B ε) ∧ FlatStart B (background B ε) ∧
      (∀ p ∈ slab B, ricci (background B ε) 0 0 p =
        ε ^ 2 * envelope B (p 0) ^ 2 / radius B ε (p 0) (p 1)) ∧
      0 < ricci (background B ε) 0 0 ![1, 1, 0, 0] ∧
      ∀ h ∈ Set.Ioc (0 : ℝ) 1,
        (∃ P G : Profile, Wave B ε h P G) ∧
        ∀ P G : Profile, Wave B ε h P G →
          Lorentz B (ripple B ε P G) ∧ FlatStart B (ripple B ε P G) ∧
          (∀ p ∈ slab B, ∀ i j : Fin 4, ricci (ripple B ε P G) i j p = 0) ∧
          MetricBounds B h C (ripple B ε P G) (background B ε) := by
  sorry

/-- Exact vacuum examples on arbitrarily large fixed sky patches. Rays and velocities
converge at rate h, while opposite distance errors persist on explicit stripes of scale h
simultaneously throughout the second half of the affine interval. -/
theorem crossing_distance_stripes (B η : ℝ) (hB : 0 < B) (hη : 0 < η) (hη' : η < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∃ d : ℝ, 0 < d ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
    Lorentz B (background B ε) ∧ FlatStart B (background B ε) ∧
    0 < ricci (background B ε) 0 0 ![1, 1, 0, 0] ∧
    ∃ F : Fan, Rays B (background B ε) F ∧
      (∀ σ a b : ℝ, Direction B σ a b → ∀ z ∈ Set.Icc (0 : ℝ) 2,
        (F.clock σ a b z / 2) ^ 2 ≤ distanceSq (background B ε) F σ a b z) ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) h₀,
        ∃ P G : Profile, Wave B ε h P G ∧
          Lorentz B (ripple B ε P G) ∧ FlatStart B (ripple B ε P G) ∧
          (∀ p ∈ slab B, ∀ i j : Fin 4, ricci (ripple B ε P G) i j p = 0) ∧
          MetricBounds B h C (ripple B ε P G) (background B ε) ∧
          ∃ H : Fan, Rays B (ripple B ε P G) H ∧
            (∀ σ a b : ℝ, Direction B σ a b → ∀ z ∈ Set.Icc (0 : ℝ) 2,
              (H.clock σ a b z / 2) ^ 2 ≤ distanceSq (ripple B ε P G) H σ a b z) ∧
            ∀ σ a b : ℝ, Direction B σ a b →
              ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z r : ℝ,
                AtLength H σ a b s z → AtLength F σ a b s r →
                  ‖H.pos σ a b z - F.pos σ a b r‖ +
                    ‖H.vel σ a b z - F.vel σ a b r‖ ≤ C * h ∧
                  (1 / 2 ≤ s → η ≤ Real.cos (2 * a / h) →
                    Real.sqrt (distanceSq (ripple B ε P G) H σ a b z) + d <
                      Real.sqrt (distanceSq (background B ε) F σ a b r)) ∧
                  (1 / 2 ≤ s → Real.cos (2 * a / h) ≤ -η →
                    Real.sqrt (distanceSq (background B ε) F σ a b r) + d <
                      Real.sqrt (distanceSq (ripple B ε P G) H σ a b z)) := by
  sorry

end GravityRipples
