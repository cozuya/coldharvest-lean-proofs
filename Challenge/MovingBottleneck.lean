module
public import Mathlib
@[expose] public section
noncomputable section

namespace MovingBottleneck

open MeasureTheory Filter Topology
open scoped Classical

/-- The particle counts and the current bottleneck vertex. -/
abbrev State (n : ℕ) := (Fin n → ℕ) × Fin n

/-- All states with exactly `⌊ρ n⌋` particles. -/
def states (ρ : ℝ) (n : ℕ) : Finset (State n) :=
  let m := ⌊ρ * (n : ℝ)⌋₊
  let rows : Finset (Fin n → ℕ) :=
    (Finset.univ : Finset (Fin n → Fin (m + 1))).image (fun u i => (u i).val)
  (rows.filter (fun η => (∑ i, η i) = m)) ×ˢ (Finset.univ : Finset (Fin n))

/-- A transfer attempt from `i` to `j`. An empty source or a self-pair does nothing. -/
def transfer {n : ℕ} (η : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  if η i = 0 ∨ i = j then η else
    fun k => if k = i then η k - 1 else if k = j then η k + 1 else η k

/-- The continuous-time generator, including uniform bottleneck replacement. -/
def generator {n : ℕ} (r μ : ℝ) (f : State n → ℝ) (s : State n) : ℝ :=
  (∑ i : Fin n, ((if i = s.2 then r else 1) / ((n : ℝ) - 1)) *
    (∑ j : Fin n, (f (transfer s.1 i j, s.2) - f s))) +
  μ / (n : ℝ) * (∑ j : Fin n, (f (s.1, j) - f s))

/-- A probability row supported on the required particle number and annihilating the generator. -/
def FiniteStationary {n : ℕ} (ρ r μ : ℝ) (w : State n → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧
  (∀ s, s ∉ states ρ n → w s = 0) ∧
  (∑ s ∈ states ρ n, w s) = 1 ∧
  ∀ f : State n → ℝ, (∑ s ∈ states ρ n, w s * generator r μ f s) = 0

/-- Scaled descending order statistics, indexed from zero, with zero padding. -/
def ranked {n : ℕ} (η : Fin n → ℕ) (k : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {t : ℝ |
    k < (Finset.univ.filter (fun i : Fin n => t ≤ (η i : ℝ) / n)).card})

/-- A separate active mass and a sequence of abandoned masses. -/
abbrev Marked := ℝ × (ℕ → ℝ)

/-- The finite observation with the active vertex removed from the ordinary ranking. -/
def observe {n : ℕ} (s : State n) : Marked :=
  ((s.1 s.2 : ℝ) / n, ranked (fun i => if i = s.2 then 0 else s.1 i))

/-- Nonnegative marked profiles with decreasing ordinary masses and total mass at most `ρ`. -/
def markedSpace (ρ : ℝ) : Set Marked :=
  {z | 0 ≤ z.1 ∧ Antitone z.2 ∧ (∀ i, 0 ≤ z.2 i) ∧
    ∀ k : ℕ, z.1 + (∑ i ∈ Finset.range k, z.2 i) ≤ ρ}

/-- Insert the active mass into the descending ordinary list. -/
def ranks (z : Marked) : ℕ → ℝ
  | 0 => max z.1 (z.2 0)
  | k + 1 => max (z.2 (k + 1)) (min z.1 (z.2 k))

/-- Mass left in the old queues after a common amount `u` of drainage. -/
def oldMass (z : Marked) (u : ℝ) : ℝ :=
  ∑' k : ℕ, max (ranks z k - u) 0

/-- Mass built at a fresh bottleneck, as a function of the common drainage amount. -/
def activeAt (ρ r : ℝ) (z : Marked) (u : ℝ) : ℝ :=
  let b := 1 - r
  b * Real.exp (-(b * u)) *
    (∫ v in (0 : ℝ)..u, Real.exp (b * v) * max (ρ - r / b - oldMass z v) 0)

/-- Elapsed macroscopic time in the drainage parametrization. -/
def elapsed (ρ r : ℝ) (z : Marked) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, (1 + ρ - oldMass z v - activeAt ρ r z v)

/-- Drainage amount at elapsed time `t`, by inversion on the nonnegative half-line. -/
def drain (ρ r : ℝ) (z : Marked) (t : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ t ≤ elapsed ρ r z u}

/-- Abandon the current active queue, start a fresh one at zero, and run for time `t`. -/
def epoch (ρ r : ℝ) (z : Marked) (t : ℝ) : Marked :=
  let u := drain ρ r z t
  (activeAt ρ r z u, fun k => max (ranks z k - u) 0)

/-- Invariance under one reset followed by an independent exponential waiting time of rate `L`. -/
def Equilibrium (ρ r L : ℝ) (ν : Measure Marked) : Prop :=
  IsProbabilityMeasure ν ∧ ν (markedSpace ρ) = 1 ∧
  ∀ f : Marked → ℝ, Continuous f →
    (∫ z, f z ∂ν) =
      ∫ z, (∫ t in Set.Ici (0 : ℝ),
        L * Real.exp (-(L * t)) * f (epoch ρ r z t) ∂volume) ∂ν

/-- The finite generator has exactly one stationary probability row. -/
theorem finite_stationary_exists_unique (n : ℕ) (hn : 2 ≤ n)
    (ρ r μ : ℝ) (hρ : 0 ≤ ρ) (hr : 0 < r) (hr' : r < 1) (hμ : 0 < μ) :
    ∃! w : State n → ℝ, FiniteStationary ρ r μ w := by
  sorry

/-- The drainage clock has a genuine unique inverse, and the epoch is a continuous map into the profile space. -/
theorem epoch_regular (ρ r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) :
    (∀ z ∈ markedSpace ρ, ∀ t : ℝ, 0 ≤ t →
      0 ≤ drain ρ r z t ∧
      elapsed ρ r z (drain ρ r z t) = t ∧
      (∀ u : ℝ, 0 ≤ u → elapsed ρ r z u = t → u = drain ρ r z t) ∧
      epoch ρ r z t ∈ markedSpace ρ) ∧
    ContinuousOn (fun p : Marked × ℝ => epoch ρ r p.1 p.2)
      (markedSpace ρ ×ˢ Set.Ici (0 : ℝ)) := by
  sorry

/-- The exponential reset-interval equation determines a unique probability law. -/
theorem equilibrium_exists_unique (ρ r L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) (hL : 0 < L) :
    ∃! ν : Measure Marked, Equilibrium ρ r L ν := by
  sorry

/-- Stationary scaled occupancies converge on all continuous tests, both ranked and with the bottleneck marked. -/
theorem stationary_limit (ρ r L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (μ : ℕ → ℝ) (hμ : ∀ n : ℕ, 2 ≤ n → 0 < μ n)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 L))
    (w : (n : ℕ) → State n → ℝ)
    (hw : ∀ n : ℕ, 2 ≤ n → FiniteStationary ρ r (μ n) (w n))
    (ν : Measure Marked) (hν : Equilibrium ρ r L ν) :
    (∀ f : (ℕ → ℝ) → ℝ, Continuous f →
      Tendsto (fun n : ℕ => ∑ s ∈ states ρ n, w n s * f (ranked s.1))
        atTop (𝓝 (∫ z, f (ranks z) ∂ν))) ∧
    (∀ g : Marked → ℝ, Continuous g →
      Tendsto (fun n : ℕ => ∑ s ∈ states ρ n, w n s * g (observe s))
        atTop (𝓝 (∫ z, g z ∂ν))) := by
  sorry

/-- The active queue is positive, the number of positive masses is finite, and every positive count occurs. -/
theorem persistent_condensates (ρ r L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (ν : Measure Marked) (hν : Equilibrium ρ r L ν) :
    (∀ᵐ z ∂ν, 0 < z.1 ∧ ∃ k : ℕ, ranks z k = 0) ∧
    (∀ k : ℕ, 0 < ν {z | 0 < ranks z k ∧ ranks z (k + 1) = 0}) ∧
    0 < ν {z | 0 < ranks z 1} ∧ ν {z | 0 < ranks z 1} < 1 := by
  sorry

end MovingBottleneck
