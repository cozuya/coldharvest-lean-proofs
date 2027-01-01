module
public import Mathlib
@[expose] public section
noncomputable section

namespace LatticePaths

open Filter MeasureTheory ProbabilityTheory
open scoped Classical CompactlySupported NNReal

/-- The vertices of the square, including its boundary. -/
abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- A candidate vertex sequence indexed by level. -/
abbrev Route (n : ℕ) := Fin (2 * n + 1) → Vertex n

/-- One unit step right or up, with no wraparound. -/
def IsStep {n : ℕ} (u v : Vertex n) : Prop :=
  (v.1.val = u.1.val + 1 ∧ v.2 = u.2) ∨
  (v.1 = u.1 ∧ v.2.val = u.2.val + 1)

/-- All complete paths between the two corners. -/
def paths (n : ℕ) : Finset (Route n) :=
  (Finset.univ : Finset (Route n)).filter fun p =>
    p 0 = (0, 0) ∧ p (Fin.last (2 * n)) = (Fin.last n, Fin.last n) ∧
      ∀ j : Fin (2 * n), IsStep (p j.castSucc) (p j.succ)

/-- Independent rate-one exponential weights at all vertices. -/
def weightLaw (n : ℕ) : ProbabilityMeasure (Vertex n → ℝ) :=
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  (Measure.pi (fun _ : Vertex n => expMeasure 1)).toProbabilityMeasure

/-- Total reward, including both endpoints. -/
def score {n : ℕ} (w : Vertex n → ℝ) (p : Route n) : ℝ :=
  ∑ j, w (p j)

/-- First maximizer in a fixed enumeration. The empty-list default is unreachable. -/
def winner {n : ℕ} (w : Vertex n → ℝ) : Route n :=
  (List.argmax (score w) (paths n).toList).getD (fun _ => (0, 0))

/-- Paths agreeing through level j and taking a different next step. -/
def alternatives {n : ℕ} (p : Route n) (j : Fin (2 * n)) : Finset (Route n) :=
  (paths n).filter fun q =>
    (∀ k : Fin (2 * n + 1), k ≤ j.castSucc → q k = p k) ∧ q j.succ ≠ p j.succ

/-- The loss from taking the best alternative, absent at a forced step. -/
def successorGap {n : ℕ} (w : Vertex n → ℝ) (j : Fin (2 * n)) : Option ℝ :=
  let p := winner w
  let a := alternatives p j
  if h : a.Nonempty then some (score w p - a.sup' h (score w)) else none

/-- Number of gaps at most t divided by 2nt, extended by zero for n = 0 or t ≤ 0. -/
def gapDensity {n : ℕ} (w : Vertex n → ℝ) (t : ℝ) : ℝ :=
  if n = 0 ∨ t ≤ 0 then 0 else
    let hits := (Finset.univ : Finset (Fin (2 * n))).filter fun j =>
      ∃ g : ℝ, successorGap w j = some g ∧ g ≤ t
    (hits.card : ℝ) / (2 * (n : ℝ) * t)

/-- Hypothesis (H) in its equivalent small fixed window formulation. -/
def FiniteGridGapLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ t : ℝ, 0 < t ∧ t < min 1 ε ∧
      ∀ᶠ (n : ℕ) in atTop,
        (∫ w, |gapDensity (n := n) w t - (1 : ℝ) / 4| ∂((weightLaw n).toMeasure)) < ε

/-- Joint test integrals of the scaled losses, with one term per complete path. -/
def gridSums {d : ℕ} (f : Fin d → C_c(ℝ≥0, ℝ)) (n : ℕ) (w : Vertex n → ℝ)
    (i : Fin d) : ℝ :=
  ∑ p ∈ paths n, f i (Real.toNNReal ((n : ℝ) * (score w (winner w) - score w p)))

/-- A common window ending strictly above every point where any test is nonzero. -/
def windowEnd {d : ℕ} (f : Fin d → C_c(ℝ≥0, ℝ)) : ℝ≥0 :=
  sSup {x : ℝ≥0 | x = 0 ∨ ∃ i : Fin d, f i x ≠ 0} + 1

/-- A Poisson count of mean K/2 and an independent sequence of unit uniforms. -/
def windowLaw (K : ℝ≥0) : ProbabilityMeasure (ℕ × (ℕ → unitInterval)) :=
  ((poissonMeasure (K / 2)).prod
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).toProbabilityMeasure

/-- Scale the first q uniforms by K and sum each test over all index subsets. -/
def poissonSums {d : ℕ} (K : ℝ≥0) (f : Fin d → C_c(ℝ≥0, ℝ))
    (z : ℕ × (ℕ → unitInterval)) (i : Fin d) : ℝ :=
  ∑ s ∈ (Finset.range z.1).powerset,
    f i (∑ j ∈ s, K * Real.toNNReal (z.2 j).val)

/-- Under the exponential grid law, (H) implies joint convergence of the test integrals. -/
theorem spectrum_of_gaps (h : FiniteGridGapLaw) (d : ℕ) (f : Fin d → C_c(ℝ≥0, ℝ)) :
    let K := windowEnd f
    TendstoInDistribution (Ω := fun n : ℕ => Vertex n → ℝ) (E := Fin d → ℝ)
      (gridSums f) atTop (poissonSums K f)
      (fun n => (weightLaw n).toMeasure) (windowLaw K).toMeasure := by
  sorry

/-- The independent exponential grids satisfy (H). -/
theorem gaps_law : FiniteGridGapLaw := by
  sorry

/-- Joint convergence in law of all complete-path test integrals to the Poisson subset sums. -/
theorem spectrum (d : ℕ) (f : Fin d → C_c(ℝ≥0, ℝ)) :
    let K := windowEnd f
    TendstoInDistribution (Ω := fun n : ℕ => Vertex n → ℝ) (E := Fin d → ℝ)
      (gridSums f) atTop (poissonSums K f)
      (fun n => (weightLaw n).toMeasure) (windowLaw K).toMeasure := by
  sorry

/-- The same convergence on every Borel set of values, not only on continuity sets. -/
theorem spectrum_borel (d : ℕ) (f : Fin d → C_c(ℝ≥0, ℝ)) (s : Set (Fin d → ℝ))
    (hs : MeasurableSet s) :
    let K := windowEnd f
    Tendsto (fun n : ℕ => (weightLaw n).toMeasure (gridSums f n ⁻¹' s)) atTop
      (nhds ((windowLaw K).toMeasure (poissonSums K f ⁻¹' s))) := by
  sorry

end LatticePaths
