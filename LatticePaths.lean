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

end LatticePaths
