module
public import Mathlib
@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ClippingCycles

abbrev E (n : ℕ) :=
  EuclideanSpace ℝ (Fin n)

def clip {n : ℕ} (v : E n) : E n :=
  (max (1 : ℝ) ‖v‖)⁻¹ • v

def drift {n N : ℕ}
    (f : Fin N → E n → ℝ)
    (z : E n) : E n :=
  -((N : ℝ)⁻¹ •
    (∑ i : Fin N, clip (gradient (f i) z)))

def Smooth {n N : ℕ}
    (f : Fin N → E n → ℝ) : Prop :=
  ∀ i : Fin N, ∀ m : ℕ, ContDiff ℝ m (f i)

def Admissible {n N : ℕ}
    (ρ : ℝ) (f : Fin N → E n → ℝ) : Prop :=
  0 < N ∧
  Smooth f ∧
  (∀ z : E n,
    (∑ i : Fin N, f i z) =
      (N : ℝ) * (‖z‖ ^ 2 / 2)) ∧
  (∀ (i : Fin N) (z : E n),
    ‖fderiv ℝ (gradient (f i)) z -
      ContinuousLinearMap.id ℝ (E n)‖ ≤ ρ)

def ConditionBound {n N : ℕ}
    (μ κ : ℝ) (f : Fin N → E n → ℝ) : Prop :=
  0 < μ ∧
  ∀ (i : Fin N) (z : E n),
    ∃ l : ℝ, μ ≤ l ∧
      ∀ v : E n,
        l * ‖v‖ ^ 2 ≤
          ⟪v, fderiv ℝ (gradient (f i)) z v⟫ ∧
        ⟪v, fderiv ℝ (gradient (f i)) z v⟫ ≤
          κ * l * ‖v‖ ^ 2

def PeriodicSolution {n N : ℕ}
    (f : Fin N → E n → ℝ)
    (T : ℝ) (γ : ℝ → E n) : Prop :=
  0 < T ∧
  (∀ t : ℝ, HasDerivAt γ (drift f (γ t)) t) ∧
  (∀ t : ℝ, γ (t + T) = γ t)

theorem no_cycles_below_threshold
    (n N : ℕ) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h : n ≤ 2 ∨ ρ ≤ 2 * Real.sqrt 2 - 2)
    (f : Fin N → E n → ℝ) (hf : Admissible ρ f)
    (T : ℝ) (γ : ℝ → E n)
    (hγ : PeriodicSolution f T γ) :
    ∀ t : ℝ, γ t = γ 0 := by
  sorry

theorem no_cycles_condition_number
    (n N : ℕ) (μ κ : ℝ)
    (h : n ≤ 2 ∨ κ < 5 + 4 * Real.sqrt 2)
    (f : Fin N → E n → ℝ) (hs : Smooth f)
    (hf : ConditionBound μ κ f)
    (T : ℝ) (γ : ℝ → E n)
    (hγ : PeriodicSolution f T γ) :
    ∀ t : ℝ, γ t = γ 0 := by
  sorry

end ClippingCycles

end
