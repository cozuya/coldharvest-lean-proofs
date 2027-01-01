module
public import Mathlib
public import LatticePaths.Gaps
@[expose] public section
noncomputable section

namespace LatticePaths

open Filter MeasureTheory ProbabilityTheory
open scoped Classical CompactlySupported NNReal

/-- Joint convergence in law of all complete-path test integrals to the Poisson subset sums. -/
theorem spectrum (d : ℕ) (f : Fin d → C_c(ℝ≥0, ℝ)) :
    let K := windowEnd f
    TendstoInDistribution (Ω := fun n : ℕ => Vertex n → ℝ) (E := Fin d → ℝ)
      (gridSums f) atTop (poissonSums K f)
      (fun n => (weightLaw n).toMeasure) (windowLaw K).toMeasure := by
  exact spectrum_of_gaps gaps_law d f

/-- The same convergence on every Borel set of values, not only on continuity sets. -/
theorem spectrum_borel (d : ℕ) (f : Fin d → C_c(ℝ≥0, ℝ)) (s : Set (Fin d → ℝ))
    (hs : MeasurableSet s) :
    let K := windowEnd f
    Tendsto (fun n : ℕ => (weightLaw n).toMeasure (gridSums f n ⁻¹' s)) atTop
      (nhds ((windowLaw K).toMeasure (poissonSums K f ⁻¹' s))) := by
  have h := Spectrum.TestData.law_limit gaps_law f hs
  simp only [measureReal_def, Measure.map_apply (Spectrum.TestData.grid_meas f _) hs,
    Measure.map_apply (Spectrum.TestData.poisson_meas _ f) hs] at h
  exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) (measure_ne_top _ _)).mp h

end LatticePaths
