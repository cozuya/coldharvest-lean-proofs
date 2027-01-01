module
public import Mathlib
public import LatticePaths
@[expose] public section
noncomputable section

namespace LatticeHidden

open Filter MeasureTheory ProbabilityTheory LatticePaths
open scoped Classical NNReal Topology

/-- A deterministic choice of hidden vertices from the entire reward array. -/
abbrev HiddenRule (n : ℕ) := (Vertex n → ℝ) → Finset (Vertex n)

/-- The choice is Borel measurable and respects the budget on every array. -/
def WithinBudget {n : ℕ} (k : ℕ) (S : HiddenRule n) : Prop :=
  Measurable S ∧ ∀ w, (S w).card ≤ k

/-- Winner, score field, hidden mask and masked reward array, in that order. -/
abbrev Disclosure (n : ℕ) :=
  Route n × ℝ × Finset (Vertex n) × (Vertex n → ℝ)

/-- Hidden entries are replaced by zero. The score field is constant zero when omitted. -/
def readout {n : ℕ} (showScore : Bool) (S : HiddenRule n)
    (w : Vertex n → ℝ) : Disclosure n :=
  (winner w, if showScore then score w (winner w) else 0,
    S w, fun v => if v ∈ S w then 0 else w v)

/-- A finite cost multiset encoded by its counts on all rational open intervals. -/
abbrev CostList := (ℚ × ℚ) → ℝ

/-- Contribution of one occurrence to an interval count in the closed window. -/
def windowAtom (K : ℝ≥0) (a : ℚ × ℚ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) (K : ℝ) ∩ Set.Ioo (a.1 : ℝ) (a.2 : ℝ) then 1 else 0

/-- One occurrence per complete path, at its scaled loss from the first maximizer. -/
def gridCosts {n : ℕ} (K : ℝ≥0) (w : Vertex n → ℝ) : CostList :=
  fun a => ∑ p ∈ paths n,
    windowAtom K a ((n : ℝ) * (score w (winner w) - score w p))

/-- One occurrence per index subset, including the empty subset, under windowLaw. -/
def poissonCosts (K : ℝ≥0) (z : ℕ × (ℕ → unitInterval)) : CostList :=
  fun a => ∑ s ∈ (Finset.range z.1).powerset,
    windowAtom K a (∑ i ∈ s, (K : ℝ) * (z.2 i).val)

/-- The limiting probability law of the cost multiset in the window. -/
def targetLaw (K : ℝ≥0) : Measure CostList :=
  (windowLaw K).toMeasure.map (poissonCosts K)

/-- Event-supremum total variation between the joint law and the independent product. -/
def tvGap {n : ℕ} (showScore : Bool) (K : ℝ≥0) (S : HiddenRule n) : ℝ :=
  let μ := (weightLaw n).toMeasure
  let T := readout showScore S
  let joint := μ.map (fun w => (T w, gridCosts K w))
  let independent := (μ.map T).prod (targetLaw K)
  ⨆ A : {s : Set (Disclosure n × CostList) // MeasurableSet s},
    |joint.real A.1 - independent.real A.1|

/-- A diverging budget suffices with one sequence of off-winner rules for every window. -/
theorem diverging_budget_suffices (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    ∃ S : (n : ℕ) → HiddenRule n,
      (∀ n, WithinBudget (k n) (S n)) ∧
      (∀ n (w : Vertex n → ℝ) (i : Fin (2 * n + 1)), winner w i ∉ S n w) ∧
      ∀ K : ℝ≥0, 0 < K →
        Tendsto (fun n => tvGap true K (S n)) atTop (𝓝 0) := by
  sorry

/-- The Poisson tail obstructs every rule, with or without disclosure of the score. -/
theorem poisson_tail_le {n k : ℕ} (hn : 1 ≤ n) {K : ℝ≥0} (hK : 0 < K)
    (S : HiddenRule n) (hS : WithinBudget k S) (showScore : Bool) :
    (poissonMeasure (K / 2)).real (Set.Ioi k) ≤ tvGap showScore K S := by
  sorry

/-- Even convergence in a single positive window forces the budgets to diverge. -/
theorem one_window_forces_divergence (k : ℕ → ℕ)
    (S : (n : ℕ) → HiddenRule n) (hS : ∀ n, WithinBudget (k n) (S n))
    (showScore : Bool) {K : ℝ≥0} (hK : 0 < K)
    (h : Tendsto (fun n => tvGap showScore K (S n)) atTop (𝓝 0)) :
    Tendsto k atTop atTop := by
  sorry

/-- Concealment with the full disclosure succeeds exactly for diverging budgets. -/
theorem concealment_iff (k : ℕ → ℕ) :
    (∃ S : (n : ℕ) → HiddenRule n,
      (∀ n, WithinBudget (k n) (S n)) ∧
      ∀ K : ℝ≥0, 0 < K →
        Tendsto (fun n => tvGap true K (S n)) atTop (𝓝 0)) ↔
    Tendsto k atTop atTop := by
  sorry

end LatticeHidden
