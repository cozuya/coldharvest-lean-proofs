module
public import Mathlib
public import QuakeTiming
@[expose] public section
noncomputable section

namespace QuakeMoments

open QuakeTiming MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}

/-- For reversible stationary backgrounds, a finite 256th rate moment in
    either model suffices to identify the triggering curve, its area and the
    background interval laws from the timing law. -/
theorem identify [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hmoment :
      (∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B ω s) ^ (256 : ℕ)) P) ∨
      (∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B' ω s) ^ (256 : ℕ)) P')) :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  sorry

end QuakeMoments
