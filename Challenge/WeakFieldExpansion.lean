module
public import Mathlib
@[expose] public section
noncomputable section

namespace WeakFieldExpansion

open MeasureTheory

/-- Cartesian coordinates on the covering space of the unit spatial torus. -/
abbrev Space := Fin 3 → ℝ

/-- Time and the three Cartesian space coordinates. -/
abbrev Event := ℝ × Space

/-- A real scalar on spacetime. -/
abbrev ScalarField := Event → ℝ

/-- The time index is `none` and the three spatial indices are `some i`. -/
abbrev Axis := Option (Fin 3)

/-- Coordinate components of a covariant two-tensor. -/
abbrev Form := Matrix Axis Axis ℝ

/-- The coordinate tangent vector for a spacetime index. -/
def axisVector : Axis → Event
  | none => (1, 0)
  | some i => (0, Pi.single i 1)

/-- Coordinate differentiation of a scalar. -/
def coordD (i : Axis) (F : ScalarField) (p : Event) : ℝ :=
  fderiv ℝ F p (axisVector i)

/-- A half-open fundamental cube, counted once with ordinary Lebesgue measure. -/
def cell : Set Space := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- A smooth lifted field of period one separately in each spatial coordinate. -/
def SmoothPeriodic (F : ScalarField) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k F) ∧
    ∀ (t : ℝ) (x : Space) (i : Fin 3), F (t, x + Pi.single i 1) = F (t, x)

/-- A nondegenerate closed comparison interval and a positive C² scale factor there.
The function is given on the real line so its derivatives at the ends are defined. -/
def Background (l r : ℝ) (a : ℝ → ℝ) : Prop :=
  l < r ∧ ∀ t ∈ Set.Icc l r, 0 < a t ∧ ContDiffAt ℝ 2 a t

/-- The prescribed flat FLRW expansion rate in the fixed time coordinate. -/
def hubble (a : ℝ → ℝ) (t : ℝ) : ℝ := deriv a t / a t

/-- The positive lapse in the scalar chart. -/
def lapse (Φ : ScalarField) (p : Event) : ℝ := Real.sqrt (1 + 2 * Φ p)

/-- The common spatial length factor in the scalar chart. -/
def spatialScale (a : ℝ → ℝ) (Ψ : ScalarField) (p : Event) : ℝ :=
  a p.1 * Real.sqrt (1 - 2 * Ψ p)

/-- The metric with zero shift, time entry −(1+2Φ) and spatial block a²(1−2Ψ) Id
on the admissible slab. -/
def metric (a : ℝ → ℝ) (Φ Ψ : ScalarField) (p : Event) : Form :=
  Matrix.diagonal (fun i : Axis =>
    if i = none then -(lapse Φ p ^ 2) else spatialScale a Ψ p ^ 2)

/-- The Levi-Civita formula for Γᵏᵢⱼ of a diagonal metric, using its diagonal inverse. -/
def christoffel (g : Event → Form) (k i j : Axis) (p : Event) : ℝ :=
  (coordD i (fun q => g q j k) p + coordD j (fun q => g q i k) p -
    coordD k (fun q => g q i j) p) / (2 * g p k k)

/-- The Ricci contraction of the coordinate curvature formula. -/
def ricci (g : Event → Form) (p : Event) : Form :=
  Matrix.of fun i j =>
    ∑ k : Axis, (coordD k (christoffel g k i j) p -
      coordD j (christoffel g k i k) p +
      ∑ m : Axis, (christoffel g k k m p * christoffel g m i j p -
        christoffel g k j m p * christoffel g m i k p))

/-- The matter tensor G + Λg of a diagonal metric in units 8πG_Newton = 1. -/
def matter (Λ : ℝ) (g : Event → Form) (p : Event) : Form :=
  let R := ricci g p
  let scal := ∑ k : Axis, R k k / g p k k
  Matrix.of fun i j => R i j + (Λ - scal / 2) * g p i j

/-- Evaluation of a covariant two-tensor on two coordinate vectors. -/
def pairing (A : Form) (X Y : Axis → ℝ) : ℝ :=
  ∑ i : Axis, ∑ j : Axis, A i j * X i * Y j

/-- Future causal vectors in the zero-shift chart, including the zero vector. -/
def FutureCausal (g : Form) (X : Axis → ℝ) : Prop :=
  0 ≤ X none ∧ pairing g X X ≤ 0

/-- The dominant energy condition on the Einstein source, excluding Λ from matter. -/
def Dominant (Λ : ℝ) (g : Event → Form) (p : Event) : Prop :=
  ∀ X Y : Axis → ℝ, FutureCausal (g p) X → FutureCausal (g p) Y →
    0 ≤ pairing (matter Λ g p) X Y

/-- Smooth periodic potentials, their amplitude cap and the pointwise energy condition
throughout the closed slab. The theorems restrict the cap to [0,1/4]. -/
def Admissible (l r Λ h : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) : Prop :=
  SmoothPeriodic Φ ∧ SmoothPeriodic Ψ ∧
    ∀ t ∈ Set.Icc l r, ∀ x : Space,
      |Φ (t, x)| ≤ h ∧ |Ψ (t, x)| ≤ h ∧ Dominant Λ (metric a Φ Ψ) (t, x)

/-- One third of the expansion of the future unit normal, b_t/(Nb), where b is
the spatial length factor. -/
def localRate (a : ℝ → ℝ) (Φ Ψ : ScalarField) (p : Event) : ℝ :=
  coordD none (spatialScale a Ψ) p / (lapse Φ p * spatialScale a Ψ p)

/-- Integral on a whole slice with the induced proper-volume element b³ dx. -/
def sliceIntegral (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) (F : ScalarField) : ℝ :=
  ∫ x in cell, F (t, x) * spatialScale a Ψ (t, x) ^ 3

/-- Total proper volume of one torus slice. -/
def sliceVolume (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (fun _ => 1)

/-- Proper-volume mean of the local normal expansion divided by three. -/
def normalMean (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (localRate a Φ Ψ) / sliceVolume a Ψ t

/-- One third of the logarithmic derivative of the actual proper volume. -/
def volumeRate (a : ℝ → ℝ) (Ψ : ScalarField) (t : ℝ) : ℝ :=
  deriv (fun s => Real.log (sliceVolume a Ψ s)) t / 3

/-- Matter energy density measured by the future unit normal N⁻¹ ∂ₜ. -/
def normalDensity (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (p : Event) : ℝ :=
  matter Λ (metric a Φ Ψ) p none none / lapse Φ p ^ 2

/-- Total normal-frame energy on a slice. -/
def totalEnergy (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (normalDensity Λ a Φ Ψ)

/-- Proper-volume mean of the normal-frame matter density. -/
def meanDensity (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  totalEnergy Λ a Φ Ψ t / sliceVolume a Ψ t

/-- Proper-volume integral of the spatial trace of the matter tensor. -/
def totalStress (Λ : ℝ) (a : ℝ → ℝ) (Φ Ψ : ScalarField) (t : ℝ) : ℝ :=
  sliceIntegral a Ψ t (fun p =>
    (∑ i : Fin 3, matter Λ (metric a Φ Ψ) p (some i) (some i)) /
      spatialScale a Ψ p ^ 2)

/-- Vanishing pressure of the spatially flat comparison universe. -/
def DustBackground (l r Λ : ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc l r, Λ - 2 * deriv (hubble a) t - 3 * hubble a t ^ 2 = 0

/-- A nonnegative smooth single-stream dust source. The velocity is future unit
and may have spatial components. The covariant velocity is obtained by lowering
its index with the metric. -/
def IsDust (l r Λ : ℝ) (g : Event → Form) : Prop :=
  ∃ (μ : ScalarField) (U : Event → Axis → ℝ),
    SmoothPeriodic μ ∧ (∀ i : Axis, SmoothPeriodic (fun p => U p i)) ∧
    ∀ t ∈ Set.Icc l r, ∀ x : Space,
      let p : Event := (t, x)
      0 ≤ μ p ∧ 0 < U p none ∧ pairing (g p) (U p) (U p) = -1 ∧
      ∀ i j : Axis, matter Λ g p i j =
        μ p * (∑ k : Axis, g p i k * U p k) * (∑ k : Axis, g p j k * U p k)

/-- A. The all-slice mean-square estimate without an energy, density or derivative cap. -/
theorem mean_square (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → ∀ t ∈ Set.Icc l r,
          sliceIntegral a Ψ t (fun p => (localRate a Φ Ψ p - hubble a t) ^ 2) ≤ C * h := by
  sorry

/-- B. Both averaged rates track the background. Their mutual discrepancy and the
Friedmann discrepancy from the mean density are linear in h. The last bound gives
the signed density comparison wherever the background rate is bounded away from zero. -/
theorem averaged_rates (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → ∀ t ∈ Set.Icc l r,
          let H := hubble a t
          let n := normalMean a Φ Ψ t
          let d := volumeRate a Ψ t
          let z := (meanDensity Λ a Φ Ψ t + Λ) / 3
          let q := if H < 0 then -Real.sqrt z else Real.sqrt z
          0 < sliceVolume a Ψ t ∧
          max |n - H| |d - H| ≤ C * Real.sqrt h ∧
          |n - d| ≤ C * h ∧
          z - n ^ 2 ∈ Set.Icc 0 (C * h) ∧
          |H| * max |n - q| |d - q| ≤ C * h := by
  sorry

/-- The flat dust comparison a(t) = t^(2/3) on the positive time axis. -/
def dustScale (t : ℝ) : ℝ := Real.exp ((2 / 3) * Real.log t)

/-- A spatially uniform oscillation of the spatial metric about the fixed comparison. -/
def ripple (h : ℝ) (p : Event) : ℝ :=
  (1 - Real.exp ((h / 50) * Real.sin ((p.1 - 3 / 2) / Real.sqrt h))) / 2

/-- C. An explicit admissible family attaining a square-root error in both rates. -/
theorem sharpness :
    Background 1 2 dustScale ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 / 4 →
      Admissible 1 2 0 h dustScale (fun _ => 0) (ripple h) ∧
      normalMean dustScale (fun _ => 0) (ripple h) (3 / 2) - hubble dustScale (3 / 2) =
        Real.sqrt h / 100 ∧
      volumeRate dustScale (ripple h) (3 / 2) - hubble dustScale (3 / 2) =
        Real.sqrt h / 100 := by
  sorry

/-- D. For a dust comparison and smooth single-stream dust, both rates, the total
energy error and the integrated spatial stress have linear bounds through the ends.
There is no prescribed rest-mass match or restriction to comoving dust. -/
theorem dust_linear (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a)
    (hp : DustBackground l r Λ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → IsDust l r Λ (metric a Φ Ψ) →
          ∀ t ∈ Set.Icc l r,
            let H := hubble a t
            max |normalMean a Φ Ψ t - H| |volumeRate a Ψ t - H| ≤ C * h ∧
            |totalEnergy Λ a Φ Ψ t - (3 * H ^ 2 - Λ) * a t ^ 3| ≤ C * h ∧
            totalStress Λ a Φ Ψ t ∈ Set.Icc 0 (C * h) := by
  sorry

/-- A smooth periodic spatial profile with a narrow region of large negative
second derivative near zero when h is small and positive. -/
def spatialProfile (h z : ℝ) : ℝ :=
  -(h / 100) * Real.sqrt ((h ^ 3) ^ 2 + Real.sin (2 * Real.pi * z) ^ 2)

/-- The oscillation with a static inhomogeneous spatial factor, still with unit lapse. -/
def clumpedRipple (h : ℝ) (p : Event) : ℝ :=
  (1 - Real.exp ((h / 50) * Real.sin ((p.1 - 3 / 2) / Real.sqrt h) +
    2 * spatialProfile h (p.2 0))) / 2

/-- E. Sharpness with bounded total energy and diverging density contrast.
The density at the spatial origin alone is at least m² times the positive slice
mean. Both scaled rate errors are exactly 1/100. -/
theorem concentrated_sharpness :
    ∀ m : ℕ, 100 ≤ m →
      let h : ℝ := 1 / (m : ℝ) ^ 2
      let Ψ := clumpedRipple h
      Admissible 1 2 0 h dustScale (fun _ => 0) Ψ ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2,
        totalEnergy 0 dustScale (fun _ => 0) Ψ t ≤ 67 / 50 ∧
        0 < meanDensity 0 dustScale (fun _ => 0) Ψ t ∧
        (m : ℝ) ^ 2 * meanDensity 0 dustScale (fun _ => 0) Ψ t ≤
          normalDensity 0 dustScale (fun _ => 0) Ψ (t, 0)) ∧
      (m : ℝ) * (normalMean dustScale (fun _ => 0) Ψ (3 / 2) -
        hubble dustScale (3 / 2)) = 1 / 100 ∧
      (m : ℝ) * (volumeRate dustScale Ψ (3 / 2) -
        hubble dustScale (3 / 2)) = 1 / 100 := by
  sorry

end WeakFieldExpansion
