module
public import Mathlib
public import WeakFieldExpansion
@[expose] public section
noncomputable section

namespace WeakFieldMeans

open WeakFieldExpansion MeasureTheory

/-- The plain coordinate mean of a scalar over the unit torus at one time. The
fundamental cube has volume one, so no division is needed. -/
def coordinateMean (F : ScalarField) (t : ℝ) : ℝ := ∫ x in cell, F (t, x)

/-- A. Up to an error of order h^(3/2), both averaged rates differ from the background
rate only through the coordinate means of the two potentials. No mean is assumed to
vanish, and there is no cap on energy, density or derivatives. -/
theorem uniform_part (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ → ∀ t ∈ Set.Icc l r,
          |volumeRate a Ψ t - hubble a t + deriv (coordinateMean Ψ) t| ≤
            C * (h * Real.sqrt h) ∧
          |normalMean a Φ Ψ t - hubble a t + deriv (coordinateMean Ψ) t +
            hubble a t * coordinateMean Φ t| ≤ C * (h * Real.sqrt h) := by
  sorry

/-- B. If both potentials have zero coordinate mean on every slice of the closed
interval, both averaged rates are within a constant times h^(3/2) of the background. -/
theorem zero_mean_rates (l r Λ : ℝ) (a : ℝ → ℝ) (ha : Background l r a) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ δ → ∀ Φ Ψ : ScalarField,
        Admissible l r Λ h a Φ Ψ →
        (∀ t ∈ Set.Icc l r, coordinateMean Φ t = 0 ∧ coordinateMean Ψ t = 0) →
        ∀ t ∈ Set.Icc l r,
          max |normalMean a Φ Ψ t - hubble a t| |volumeRate a Ψ t - hubble a t| ≤
            C * (h * Real.sqrt h) := by
  sorry

/-- The static part of the example: a smooth version of |sin(2πz)|, with a very
sharp minimum at zero when h is small. -/
def corner (h z : ℝ) : ℝ :=
  Real.sqrt ((h ^ 3) ^ 2 + Real.sin (2 * Real.pi * z) ^ 2)

/-- A standing wave of zero mean plus a static part of zero mean, both along the
first coordinate. -/
def standingWave (h : ℝ) (p : Event) : ℝ :=
  (h / 100) * (Real.sin ((p.1 - 3 / 2) / Real.sqrt h) * Real.cos (2 * Real.pi * p.2 0) +
    (corner h (p.2 0) - ∫ z in (0 : ℝ)..1, corner h z))

/-- C. The power 3/2 in B is best possible, also with bounded total energy and
diverging density contrast. With h = 1/m², both means vanish at all times, and shortly
after t = 3/2 both rate errors are at least h^(3/2)/50000. At t = 3/2 itself both averaged
rates equal the background rate, while the proper-volume variance of the local rate is
still at least h/25000. -/
theorem zero_mean_sharpness :
    ∀ m : ℕ, 100 ≤ m →
      let h : ℝ := 1 / (m : ℝ) ^ 2
      let Ψ := standingWave h
      let s : ℝ := 3 / 2 + Real.pi / (4 * m)
      Admissible 1 2 0 h dustScale (fun _ => 0) Ψ ∧
      (∀ t : ℝ, coordinateMean Ψ t = 0) ∧
      (∀ t ∈ Set.Icc (1 : ℝ) 2,
        totalEnergy 0 dustScale (fun _ => 0) Ψ t ≤ 67 / 50 ∧
        0 < meanDensity 0 dustScale (fun _ => 0) Ψ t ∧
        (m : ℝ) ^ 2 * meanDensity 0 dustScale (fun _ => 0) Ψ t ≤
          normalDensity 0 dustScale (fun _ => 0) Ψ (t, 0)) ∧
      s ∈ Set.Icc (1 : ℝ) 2 ∧
      1 / 50000 ≤ (m : ℝ) ^ 3 * (normalMean dustScale (fun _ => 0) Ψ s - hubble dustScale s) ∧
      1 / 50000 ≤ (m : ℝ) ^ 3 * (volumeRate dustScale Ψ s - hubble dustScale s) ∧
      normalMean dustScale (fun _ => 0) Ψ (3 / 2) = hubble dustScale (3 / 2) ∧
      volumeRate dustScale Ψ (3 / 2) = hubble dustScale (3 / 2) ∧
      1 / 25000 ≤ (m : ℝ) ^ 2 *
        (sliceIntegral dustScale Ψ (3 / 2) (fun p =>
          (localRate dustScale (fun _ => 0) Ψ p -
            normalMean dustScale (fun _ => 0) Ψ (3 / 2)) ^ 2) /
          sliceVolume dustScale Ψ (3 / 2)) := by
  sorry

end WeakFieldMeans
