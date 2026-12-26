/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Green56

/-!
# Green's Problem 56

The definitions through `phaseCorrelation` and the statement negated below come from
google-deepmind/formal-conjectures, FormalConjectures/GreensOpenProblems/56.lean
at commit 280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6.
That file imports the definitions of `𝔽` and `multiplicativeDerivative` from its utilities.
The digit example comes from ColdHarvest run 254.
-/

@[expose] public section

namespace ColdHarvest.Green56

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/--
The multiplicative derivative $\Delta_h f(x) = f(x) \overline{f(x+h)}$.
-/
noncomputable def multiplicativeDerivative {G : Type*} [AddGroup G] (h : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f x * star (f (x + h))

/--
`iterDeriv k h f` is the iterated multiplicative derivative
$\Delta_{h_1} \Delta_{h_2} \cdots \Delta_{h_k} f$ of $f : G \to \mathbb{C}$, where
$\Delta_h f(x) = f(x) \overline{f(x + h)}$ (`multiplicativeDerivative`) and `h : Fin k → G`.
The derivatives commute, so the order of the steps is immaterial.
-/
noncomputable def iterDeriv {G : Type*} [AddCommGroup G] :
    (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | k + 1, h, f => multiplicativeDerivative (h 0) (iterDeriv k (Fin.tail h) f)

/--
`gowersNormPow k f` is $\lVert f \rVert_{U^k}^{2^k}$ for $f : G \to \mathbb{C}$ on a finite
abelian group $G$, namely
$\mathbb{E}_{x, h_1, \dots, h_k \in G} \Delta_{h_1} \cdots \Delta_{h_k} f(x)$
(the real part of this average, which is a non-negative real number). We work with the
$2^k$-th power so that no roots are needed: $\lVert f \rVert_{U^k} \ge \delta$ for
$\delta \ge 0$ is the same as `δ ^ 2 ^ k ≤ gowersNormPow k f`.
-/
noncomputable def gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℂ) :
    ℝ :=
  (((Fintype.card G : ℂ) ^ (k + 1))⁻¹ * ∑ x : G, ∑ h : Fin k → G, iterDeriv k h f x).re

/--
`phaseCorrelation p n f ψ` is $\left|\mathbb{E}_{x \in \mathbb{F}_p^n} f(x) e(-\psi(x)/p)\right|$
for a polynomial $\psi \in \mathbb{F}_p[x_1, \dots, x_n]$ evaluated at $x$, where
$e(t/p) = \exp(2 \pi i t / p)$ (`ZMod.stdAddChar`).
-/
noncomputable def phaseCorrelation (p n : ℕ) [Fact p.Prime] (f : 𝔽 p n → ℂ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ‖(1 / (p ^ n : ℂ)) * ∑ x : 𝔽 p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

/-- The example of run 254: on `(x, y)`, the character of `y` whose frequency is the upper base-`L` digit of `x`,
with `L = ⌊√p⌋`, on the `x` whose coordinates are all below `L ^ 2`; zero elsewhere. -/
noncomputable def digitFun (p m : ℕ) [Fact p.Prime] (x : 𝔽 p (m + m)) : ℂ :=
  if ∀ i : Fin m, (x (Fin.castAdd m i)).val < p.sqrt ^ 2 then
    ZMod.stdAddChar (∑ i : Fin m,
      (((x (Fin.castAdd m i)).val / p.sqrt : ℕ) : ZMod p) * x (Fin.natAdd m i))
  else 0

-- Compare the two recursive definitions at a variable order.
private theorem gowersNormPow_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (f : G → ℂ) :
    gowersNormPow k f = _root_.Green56.gowersNormPow k f := by
  have h (j : ℕ) : @iterDeriv G _ j = @_root_.Green56.iterDeriv G _ j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      funext steps g
      rw [iterDeriv, _root_.Green56.iterDeriv, ih]
      rfl
  unfold gowersNormPow _root_.Green56.gowersNormPow
  rw [h]

/-- The negation of `Green56.green_56` in Formal Conjectures. The exponent cannot
depend on the degree alone. -/
theorem green_56_false :
    ¬ (∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (s + 1) ≤ gowersNormPow (s + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) := by
  simp only [gowersNormPow_eq]
  exact _root_.Green56.green_56_claim.2.2

/-- Already for degree two, no exponent works for every odd prime, even when the
positive constant in front may depend on the prime. -/
theorem green_56_s_two_false :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (2 + 1) ≤ gowersNormPow (2 + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ := by
  exact _root_.Green56.green_56_claim.2.1

/-- The digit function is bounded by one. The formulas give the eighth power of its
Gowers U³ norm and its maximum correlation with a quadratic phase. -/
theorem green_56_example :
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, 1 ≤ m →
      (∀ x, ‖digitFun p m x‖ ≤ 1) ∧
      gowersNormPow 3 (digitFun p m) =
        ((p.sqrt : ℝ) ^ 2 * ((p.sqrt : ℝ) ^ 2 + 2) / (3 * (p : ℝ) ^ 2)) ^ (2 * m) ∧
      IsGreatest {r : ℝ | ∃ ψ : MvPolynomial (Fin (m + m)) (ZMod p), ψ.totalDegree ≤ 2 ∧
        r = phaseCorrelation p (m + m) (digitFun p m) ψ} (((p.sqrt : ℝ) / p) ^ m) := by
  exact _root_.Green56.green_56_claim.1

end ColdHarvest.Green56
