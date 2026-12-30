module
public import Mathlib
@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ClippingUniversality

abbrev X (d : ℕ) :=
  EuclideanSpace ℝ (Fin d)

abbrev Y (d k : ℕ) :=
  EuclideanSpace ℝ (Fin d ⊕ Fin k)

def pad {d : ℕ} (k : ℕ) (x : X d) : Y d k :=
  WithLp.toLp 2
    (fun j : Fin d ⊕ Fin k =>
      Sum.elim (fun i : Fin d => x i)
        (fun _ : Fin k => (0 : ℝ)) j)

def clip {d k : ℕ} (v : Y d k) : Y d k :=
  (max (1 : ℝ) ‖v‖)⁻¹ • v

def drift {d k n : ℕ}
    (f : Fin n → Y d k → ℝ)
    (z : Y d k) : Y d k :=
  -((n : ℝ)⁻¹ •
    (∑ i : Fin n, clip (gradient (f i) z)))

def Admissible {d k n : ℕ}
    (ρ : ℝ) (f : Fin n → Y d k → ℝ) : Prop :=
  0 < n ∧
  (∀ i : Fin n, ∀ m : ℕ, ContDiff ℝ m (f i)) ∧
  (∀ z : Y d k,
    (∑ i : Fin n, f i z) =
      (n : ℝ) * (‖z‖ ^ 2 / 2)) ∧
  (∀ (i : Fin n) (z : Y d k),
    ‖fderiv ℝ (gradient (f i)) z -
      ContinuousLinearMap.id ℝ (Y d k)‖ ≤ ρ)

def QuadraticFamily {d k n : ℕ}
    (f : Fin n → Y d k → ℝ) : Prop :=
  ∀ (i : Fin n) (z z' : Y d k),
    fderiv ℝ (gradient (f i)) z =
    fderiv ℝ (gradient (f i)) z'

def Realizes {d k n : ℕ}
    (ρ M : ℝ) (f : Fin n → Y d k → ℝ)
    (W : X d → X d) : Prop :=
  Admissible ρ f ∧
  (∀ (i : Fin n) (x : X d), ‖x‖ ≤ 1 →
    1 < ‖gradient (f i) (pad k x)‖) ∧
  ∃ c : ℝ, 0 < c ∧ M < c ∧
    (∀ x : X d,
      c • drift f (pad k x) = pad k (W x)) ∧
    (∀ (x : X d), ‖x‖ ≤ 1 →
      ∀ w : Y d k,
        (∀ i : Fin d, w (Sum.inl i) = 0) →
        ⟪w, c • (fderiv ℝ (drift f) (pad k x) w)⟫
          ≤ -M * ‖w‖ ^ 2)

theorem sharp_clipping_universality
    (d k : ℕ) (hd : 0 < d)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    let good : Prop :=
      0 < k ∧
      4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2
    (good →
      ∀ M : ℝ, 0 < M →
      ∀ V : X d → X d,
        (∀ m : ℕ, ContDiff ℝ m V) →
        ((∃ f : Fin (8 * d) → Y d k → ℝ,
          ∃ W : X d → X d,
            Realizes ρ M f W ∧
            ∀ x : X d, ‖x‖ ≤ 1 → W x = V x) ∧
         (∀ ε : ℝ, 0 < ε →
          ∃ n : ℕ,
          ∃ f : Fin n → Y d k → ℝ,
          ∃ W : X d → X d,
            Realizes ρ M f W ∧
            QuadraticFamily f ∧
            ∀ x : X d, ‖x‖ ≤ 1 →
              ‖W x - V x‖ +
              ‖fderiv ℝ W x - fderiv ℝ V x‖ < ε))) ∧
    (¬ good →
      ∀ n : ℕ,
      ∀ f : Fin n → Y d k → ℝ,
        Admissible ρ f →
        ∃ x : X d,
          ‖x‖ = 1 ∧
          ⟪pad k x, drift f (pad k x)⟫ ≤ 0) := by
  sorry

end ClippingUniversality
