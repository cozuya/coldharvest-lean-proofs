module
public import Mathlib
@[expose] public section
noncomputable section

namespace PilotStudies

open MeasureTheory ProbabilityTheory

/-- `n` independent rounds. Each round gives one reading of each of `d` effects:
the true size `μ i` plus standard normal noise, all independent. -/
def rounds {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ => Measure.pi fun i => gaussianReal (μ i) 1

/-- The average reading of effect `i`. -/
def average {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin d) : ℝ := (∑ k, x k i) / n

/-- The chance that after `n` rounds the averages have the right sign for every effect. -/
def signChance {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) : ℝ :=
  (rounds μ n).real {x | ∀ i, SignType.sign (average x i) = SignType.sign (μ i)}

/-- The study size that is needed: the least `n ≥ 1` such that the chance of success is at least
90% after `n` rounds and after every larger number of rounds. -/
def needed (chance : ℕ → ℝ) : ℕ := sInf {n | 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ chance k}

/-- A pilot of `m` rounds can forecast the needed size within a factor `C`: some rule, which may use
extra randomness, turns the pilot's readings into a number `b` such that for every truth `μ` in `S`,
with probability at least 90%, `b` is at least the needed size and at most `C` times it. -/
def Forecastable {d : ℕ} (C : ℝ) (chance : (Fin d → ℝ) → ℕ → ℝ) (S : Set (Fin d → ℝ)) (m : ℕ) :
    Prop :=
  ∃ κ : Kernel (Fin m → Fin d → ℝ) ℕ, IsMarkovKernel κ ∧ ∀ μ ∈ S,
    9 / 10 ≤ ((rounds μ m).bind κ).real
      {b | needed (chance μ) ≤ b ∧ (b : ℝ) ≤ C * needed (chance μ)}

/-- The allowed truths: every effect has size between `r` and `B * r` (with either sign), and within
one truth the largest size is at most `H` times the smallest. -/
def Effects (d : ℕ) (r B H : ℝ) : Set (Fin d → ℝ) :=
  {μ | (∀ i, r ≤ |μ i| ∧ |μ i| ≤ B * r) ∧ ∀ i j, |μ i| ≤ H * |μ j|}

/-- Hard thresholding: keep an average if it is larger than `√(2 log d / n)`, else report zero. -/
def thresholded {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin d) : ℝ :=
  if √(2 * Real.log d / n) < |average x i| then average x i else 0

/-- The chance that the thresholded averages are within Euclidean distance 1 of the truth. -/
def thresholdChance {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) : ℝ :=
  (rounds μ n).real {x | ∑ i, (thresholded x i - μ i) ^ 2 ≤ 1}

/-- Five effects of size `log d`, all others zero. -/
def fiveLarge (d : ℕ) : Fin d → ℝ := fun i => if (i : ℕ) < 5 then Real.log d else 0

/-- The same five large effects, and every other effect of size `√(2 / (d - 5))` with the sign given
by `s`. -/
def withSmall (d : ℕ) (s : Fin d → Bool) : Fin d → ℝ :=
  fun i => if (i : ℕ) < 5 then Real.log d else (if s i then 1 else -1) * √(2 / ((d : ℝ) - 5))

/-- The two scenarios: only the five large effects, or also the small ones, with any signs. -/
def scenarios (d : ℕ) : Set (Fin d → ℝ) := insert (fiveLarge d) (Set.range (withSmall d))

/-- For nonzero effects a needed size exists (so `needed` is not a default value). -/
theorem signs_needed_exists {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) :
    ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ signChance μ k := by
  sorry

/-- The study itself needs about `log d / r²` rounds, for every allowed truth. -/
theorem signs_needed_size (B H : ℝ) (hB : 1 ≤ B) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ μ ∈ Effects d r B H,
      c₁ * (Real.log d / r ^ 2) ≤ needed (signChance μ) ∧
        (needed (signChance μ) : ℝ) ≤ c₂ * (Real.log d / r ^ 2) := by
  sorry

/-- Below the line `H² = C` a pilot of order `max(1, 1/(r²√d))` is enough. -/
theorem below_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 < C) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (1 / (r ^ 2 * √d)) ≤ m → Forecastable C signChance (Effects d r B H) m := by
  sorry

/-- No smaller order is possible, whatever the spread `H`. -/
theorem below_line_sharp (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : 0 < B) (hCB : C < B ^ 2) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m → 1 ≤ m ∧ c * (1 / (r ^ 2 * √d)) ≤ m := by
  sorry

/-- Above the line a pilot needs as many rounds, up to a constant, as the study itself. -/
theorem above_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : C < H ^ 2) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m → c * (Real.log d / r ^ 2) ≤ m := by
  sorry

/-- That many rounds are always enough. -/
theorem above_line_enough (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K * (Real.log d / r ^ 2) ≤ m → Forecastable C signChance (Effects d r B H) m := by
  sorry

/-- Exactly on the line the pilot costs an extra factor `log d / log log d`. -/
theorem on_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 = C) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤ m →
        Forecastable C signChance (Effects d r B H) m := by
  sorry

/-- That extra factor is needed. -/
theorem on_line_sharp (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H < B) (hHC : H ^ 2 = C) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m →
        c * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤ m := by
  sorry

/-- The dividing line. A pilot that costs a vanishing share of the study can forecast the study's
size within a factor `C` if and only if the spread within one truth satisfies `H² ≤ C`. -/
theorem dividing_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) :
    (∀ η > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ m : ℕ,
      (∀ μ ∈ Effects d r B H, (m : ℝ) ≤ η * needed (signChance μ)) ∧
        Forecastable C signChance (Effects d r B H) m) ↔ H ^ 2 ≤ C := by
  sorry

/-- For thresholded averages a needed size always exists. -/
theorem threshold_needed_exists {d : ℕ} (μ : Fin d → ℝ) :
    ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ thresholdChance μ k := by
  sorry

/-- A forecast can cost far more than the study. If there are only the five large effects, 16 rounds
are enough for the estimate. But a pilot that forecasts reliably in both scenarios needs a constant
times `√d` rounds, and a constant times `√d` rounds are enough for it. -/
theorem forecast_dearer (C : ℝ) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, needed (thresholdChance (fiveLarge d)) ≤ 16 ∧
      (∀ m : ℕ, Forecastable C (thresholdChance (d := d)) (scenarios d) m → c * √d ≤ m) ∧
      ∀ m : ℕ, K * √d ≤ m → Forecastable C (thresholdChance (d := d)) (scenarios d) m := by
  sorry

end PilotStudies
