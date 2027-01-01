module
public import Mathlib
public import FamilyLines
@[expose] public section
noncomputable section

namespace LinesLower

open FamilyLines

/-- All merger and movement rates are constant on the history's time domain. -/
def ConstantRates {d : ℕ} (H : History d) : Prop :=
  (∀ i (t : ℝ), 0 ≤ t → H.c i t = H.c i 0) ∧
  (∀ i j (t : ℝ), 0 ≤ t → H.m i j t = H.m i j 0)

/-- There is no movement from any community other than the sampled community. -/
def NoLeafMoves {d : ℕ} [NeZero d] (H : History d) : Prop :=
  ∀ i : Fin d, i ≠ 0 → ∀ (j : Fin d) (t : ℝ), 0 ≤ t → H.m i j t = 0

/-- Theorem lower (a). One pair of unit-size stars with different community
counts has identical tree laws simultaneously for every sample size up to D - 2. -/
theorem lower_a (D : ℕ) (hD : 3 ≤ D) :
    letI : NeZero (D - 1) := ⟨Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (Nat.lt_of_sub_pos (Nat.succ_pos 1)) hD)⟩
    letI : NeZero D := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 2) hD)⟩
    ∃ (A : History (D - 1)) (B : History D),
      ConstantRates A ∧ ConstantRates B ∧
      Direct A ∧ Direct B ∧
      NoLeafMoves A ∧ NoLeafMoves B ∧
      (∀ i (t : ℝ), 0 ≤ t → A.c i t = 1) ∧
      (∀ i (t : ℝ), 0 ≤ t → B.c i t = 1) ∧
      (∀ n : ℕ, n ≤ D - 2 → SameTreeLaw n A B) ∧
      (∀ t : ℝ, 0 < t →
        (reached A t).card = D - 1 ∧
        (reached B t).card = D ∧
        sizeSum A t (reached A t) = ((D - 1 : ℕ) : ℝ) ∧
        sizeSum B t (reached B t) = (D : ℝ) ∧
        sizeSum A t Finset.univ = ((D - 1 : ℕ) : ℝ) ∧
        sizeSum B t Finset.univ = (D : ℝ)) := by
  sorry

/-- Theorem lower (b). Two constant stars with the same community count and
movement rates have identical laws through floor(d/2) lines and unequal totals. -/
theorem lower_b (d : ℕ) (hd : 4 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 3) hd)⟩
    ∃ A B : History d,
      ConstantRates A ∧ ConstantRates B ∧
      Direct A ∧ Direct B ∧
      NoLeafMoves A ∧ NoLeafMoves B ∧
      (∀ i j (t : ℝ), 0 ≤ t → A.m i j t = B.m i j t) ∧
      (∀ n : ℕ, n ≤ d / 2 → SameTreeLaw n A B) ∧
      (∀ t : ℝ, 0 ≤ t →
        sizeSum A t Finset.univ ≠ sizeSum B t Finset.univ) := by
  sorry

end LinesLower
