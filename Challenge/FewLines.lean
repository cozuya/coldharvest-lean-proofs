module
public import Mathlib
public import FamilyLines
@[expose] public section
noncomputable section

namespace FewLines

open FamilyLines

/-- All merger and movement rates are constant in time. -/
def ConstantRates {d : ℕ} (H : History d) : Prop :=
  (∀ (i : Fin d) (t : ℝ), H.c i t = H.c i 0) ∧
  (∀ (i j : Fin d) (t : ℝ), H.m i j t = H.m i j 0)

/-- E. With 2n+2 known communities, even identical movement rates and direct
access allow equal n-line tree laws with total sizes one unit apart. -/
theorem known_count_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : History (2 * n + 2),
      Direct A ∧ Direct B ∧ ConstantRates A ∧ ConstantRates B ∧
      A.m = B.m ∧ SameTreeLaw n A B ∧
      ∀ t : ℝ, 0 ≤ t →
        sizeSum A t Finset.univ = sizeSum B t Finset.univ + 1 := by
  sorry

/-- F. With at most n+2 communities, n lines can fail to identify both the
reached count and the reached total, even with unit merger rates and direct access. -/
theorem bounded_count_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : History (n + 1)) (B : History (n + 2)),
      Direct A ∧ Direct B ∧ ConstantRates A ∧ ConstantRates B ∧
      (∀ (i : Fin (n + 1)) (t : ℝ), A.c i t = 1) ∧
      (∀ (i : Fin (n + 2)) (t : ℝ), B.c i t = 1) ∧
      SameTreeLaw n A B ∧
      ∀ t : ℝ, 0 < t →
        reached A t = Finset.univ ∧ reached B t = Finset.univ ∧
        (reached A t).card = n + 1 ∧ (reached B t).card = n + 2 ∧
        sizeSum B t (reached B t) = sizeSum A t (reached A t) + 1 := by
  sorry

end FewLines
