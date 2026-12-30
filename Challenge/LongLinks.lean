module
public import Mathlib
@[expose] public section
noncomputable section

namespace LongLinks

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The integer lattice in dimension `d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- An undirected edge with two distinct endpoints. -/
abbrev Bond (d : ℕ) := {e : Finset (Site d) // e.card = 2}

/-- A configuration records the closed or open state of every bond. -/
abbrev Config (d : ℕ) := Bond d → Fin 2

/-- A nonnegative symmetric summable interaction, zero on the diagonal. -/
def Interaction {d : ℕ} (J : Site d → ℝ) : Prop :=
  J 0 = 0 ∧ (∀ x, 0 ≤ J x) ∧ (∀ x, J (-x) = J x) ∧ Summable J

/-- The interaction of the two endpoints, averaging over the two orientations. -/
def bondWeight {d : ℕ} (J : Site d → ℝ) (e : Bond d) : ℝ :=
  (∑ x ∈ e.val, ∑ y ∈ e.val, J (x - y)) / 2

/-- The independent bond laws, specified by all their finite joint opening probabilities. -/
def Percolation {d : ℕ} (J : Site d → ℝ) (P : ℝ → Measure (Config d)) : Prop :=
  ∀ a : ℝ, 0 ≤ a → IsProbabilityMeasure (P a) ∧
    ∀ F : Finset (Bond d),
      (P a).real {ω | ∀ e ∈ F, ω e = 1} =
        ∏ e ∈ F, (1 - Real.exp (-(a * bondWeight J e)))

/-- The open neighbours of a vertex. -/
def neighbours {d : ℕ} (ω : Config d) (x : Site d) : Set (Site d) :=
  {y | y ≠ x ∧ ∃ e : Bond d, x ∈ e.val ∧ y ∈ e.val ∧ ω e = 1}

/-- The closed ball for open-edge distance, including its centre. -/
def ball {d : ℕ} (ω : Config d) (x : Site d) : ℕ → Set (Site d)
  | 0 => {x}
  | n + 1 => ball ω x n ∪ {y | ∃ z ∈ ball ω x n, y ∈ neighbours ω z}

/-- The open cluster of a vertex. -/
def cluster {d : ℕ} (ω : Config d) (x : Site d) : Set (Site d) :=
  ⋃ n : ℕ, ball ω x n

/-- All vertices have finite open degree. -/
def FiniteDegrees {d : ℕ} (ω : Config d) : Prop :=
  ∀ x, (neighbours ω x).Finite

/-- A positive real percolation threshold, defined as a greatest lower bound. -/
def Critical {d : ℕ} (P : ℝ → Measure (Config d)) (b : ℝ) : Prop :=
  0 < b ∧ IsGLB {a : ℝ | 0 ≤ a ∧ 0 < P a {ω | (cluster ω 0).Infinite}} b

/-- Weight a law by the number of vertices in the origin cluster. -/
def sizeWeighted {d : ℕ} (p : Measure (Config d)) : Measure (Config d) :=
  Measure.sum fun x : Site d => p.restrict {ω | x ∈ cluster ω 0}

/-- Expected cluster size, allowing infinity. -/
def susceptibility {d : ℕ} (p : Measure (Config d)) : ℝ≥0∞ :=
  sizeWeighted p Set.univ

/-- The normalized size-biased law, used at positive finite susceptibility. -/
def biased {d : ℕ} (p : Measure (Config d)) : Measure (Config d) :=
  (susceptibility p)⁻¹ • sizeWeighted p

/-- A sequence of nonnegative parameters tending to the threshold from below. -/
def FromBelow (u : ℕ → ℝ) (b : ℝ) : Prop :=
  (∀ n, 0 ≤ u n ∧ u n < b) ∧ Tendsto u atTop (𝓝 b)

/-- Convergence on finite patterns, equivalent here to weak convergence of probability laws. -/
def BiasConverges {d : ℕ} (P : ℝ → Measure (Config d)) (u : ℕ → ℝ)
    (μ : Measure (Config d)) : Prop :=
  ∀ (F : Finset (Bond d)) (η : Config d),
    Tendsto (fun n => biased (P (u n)) {ω | ∀ e ∈ F, ω e = η e})
      atTop (𝓝 (μ {ω | ∀ e ∈ F, ω e = η e}))

/-- A subsequential susceptibility limit, with no support condition imposed. -/
def BiasLimit {d : ℕ} (P : ℝ → Measure (Config d)) (b : ℝ)
    (μ : Measure (Config d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ u : ℕ → ℝ, FromBelow u b ∧ BiasConverges P u μ

/-- An event observable by inspecting all bonds incident to the ball of radius `r`. -/
def Observable {d : ℕ} (r : ℕ) (E : Set (Config d)) : Prop :=
  MeasurableSet E ∧ ∀ ω η : Config d, FiniteDegrees ω → FiniteDegrees η →
    (∀ x ∈ ball ω 0 r, neighbours ω x = neighbours η x) → (ω ∈ E ↔ η ∈ E)

/-- The mean-field upper bound on the cluster-size tail, counting infinite clusters too. -/
def SquareRootTail {d : ℕ} (p : Measure (Config d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    p.real {ω | (n : ENat) ≤ (cluster ω 0).encard} ≤ C / Real.sqrt n

/-- Degree-volume of the ball on a locally finite configuration, counting oriented edges. -/
def degreeVolume {d : ℕ} (ω : Config d) (r : ℕ) : ℕ :=
  Set.ncard {z : Site d × Site d | z.1 ∈ ball ω 0 r ∧ z.2 ∈ neighbours ω z.1}

/-- Unit-conductance Dirichlet energy, used for finitely supported functions on locally finite graphs. -/
def energy {d : ℕ} (ω : Config d) (f : Site d → ℝ) : ℝ :=
  (∑' x : Site d, ∑' y : Site d,
    (neighbours ω x).indicator (fun z => (f x - f z) ^ 2) y) / 2

/-- One step of simple random walk acting on functions, with holding at isolated vertices. -/
def walkStep {d : ℕ} (ω : Config d) (f : Site d → ℝ) (x : Site d) : ℝ :=
  if (neighbours ω x).ncard = 0 then f x
  else (∑' y : Site d, (neighbours ω x).indicator f y) / (neighbours ω x).ncard

/-- Probability of being at the origin after `n` jumps when starting at `x`. -/
def jumpReturn {d : ℕ} (ω : Config d) : ℕ → Site d → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => walkStep ω (jumpReturn ω n)

/-- Return probability for the rate-one walk, by the Poisson mixture of its jump chain. -/
def returnProb {d : ℕ} (ω : Config d) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * jumpReturn ω n 0

/-- The exact power-law interaction for the Euclidean norm on the lattice. -/
def exactKernel (d : ℕ) (α : ℝ) (x : Site d) : ℝ :=
  if x = 0 then 0
  else (Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2)) ^ (-(d : ℝ) - α)

/-- Subcritical normalization, existence of limits, their almost-sure support and the sharp
exploration-record comparison with the ordinary critical law. -/
theorem susceptibility_limits {d : ℕ} (hd : 1 ≤ d) (J : Site d → ℝ)
    (P : ℝ → Measure (Config d)) (b : ℝ)
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) :
    (∀ a : ℝ, 0 ≤ a → a < b →
      0 < susceptibility (P a) ∧ susceptibility (P a) < ⊤ ∧
        IsProbabilityMeasure (biased (P a))) ∧
    (∀ u : ℕ → ℝ, FromBelow u b →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (Config d),
        IsProbabilityMeasure μ ∧ BiasConverges P (u ∘ φ) μ) ∧
    (∃ μ : Measure (Config d), BiasLimit P b μ) ∧
    ∀ μ : Measure (Config d), BiasLimit P b μ →
      (∀ᵐ ω ∂μ, FiniteDegrees ω ∧ (cluster ω 0).Infinite) ∧
      ∀ (r : ℕ) (E : Set (Config d)), Observable r E →
        μ E ≤ ∑' x : Site d, P b (E ∩ {ω | x ∈ ball ω 0 (r + 1) ∧ x ∉ ball ω 0 r}) := by
  sorry

/-- From the critical size tail alone, every limit has quadratic degree-volume and linear
resistance to the complement, with uniform polynomial error probabilities. The resistance
bound is expressed by the existence of a low-energy voltage supported in the ball. -/
theorem volume_and_resistance {d : ℕ} (hd : 1 ≤ d) (J : Site d → ℝ)
    (P : ℝ → Measure (Config d)) (b : ℝ)
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    (ht : SquareRootTail (P b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Config d), BiasLimit P b μ →
      ∀ r : ℕ, 1 ≤ r → ∀ L : ℝ, 1 ≤ L →
        μ.real {ω | FiniteDegrees ω ∧
          ((degreeVolume ω r : ℝ) < (r : ℝ) ^ 2 / L ∨
           L * (r : ℝ) ^ 2 < (degreeVolume ω r : ℝ))} ≤ C / L ∧
        μ.real {ω | FiniteDegrees ω ∧
          ¬ ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 r → f x = 0) ∧
            energy ω f ≤ L / (r : ℝ)} ≤ C / Real.sqrt L := by
  sorry

/-- Every susceptibility limit under the critical size-tail hypothesis has quenched
rate-one return exponent -2/3, with explicit powers of logarithms in both bounds. -/
theorem alexander_orbach {d : ℕ} (hd : 1 ≤ d) (J : Site d → ℝ)
    (P : ℝ → Measure (Config d)) (b : ℝ)
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    (ht : SquareRootTail (P b)) (μ : Measure (Config d)) (hμ : BiasLimit P b μ) :
    ∀ᵐ ω ∂μ,
      (∀ t : ℝ, 0 ≤ t → 0 < returnProb ω t ∧ returnProb ω t ≤ 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 1 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        t ^ (-(2 : ℝ) / 3) / (C * (Real.log t) ^ 17) ≤ returnProb ω t ∧
        returnProb ω t ≤ C * t ^ (-(2 : ℝ) / 3) * (Real.log t) ^ 3) ∧
      Tendsto (fun t : ℝ => Real.log (returnProb ω t) / Real.log t)
        atTop (𝓝 (-(2 : ℝ) / 3)) := by
  sorry

/-- The exact kernel realizes the hypotheses throughout d > 3α. Its susceptibility limits
exist and all have spectral dimension 4/3. Every finite collection of bonds can be open
with positive limiting probability, so the all-open configuration lies in closed support. -/
theorem exact_long_range {d : ℕ} (hd : 1 ≤ d) (α : ℝ)
    (ha : 0 < α) (hda : 3 * α < (d : ℝ)) :
    Interaction (exactKernel d α) ∧
    (∃ P : ℝ → Measure (Config d), Percolation (exactKernel d α) P) ∧
    ∀ P : ℝ → Measure (Config d), Percolation (exactKernel d α) P →
      ∃ b : ℝ, Critical P b ∧ SquareRootTail (P b) ∧
        (∃ μ : Measure (Config d), BiasLimit P b μ) ∧
        ∀ μ : Measure (Config d), BiasLimit P b μ →
          (∀ᵐ ω ∂μ, FiniteDegrees ω ∧ (cluster ω 0).Infinite ∧
            Tendsto (fun t : ℝ => Real.log (returnProb ω t) / Real.log t)
              atTop (𝓝 (-(2 : ℝ) / 3))) ∧
          ∀ F : Finset (Bond d), 0 < μ {ω | ∀ e ∈ F, ω e = 1} := by
  sorry

end LongLinks
