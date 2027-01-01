module
public import Mathlib
public import ManyTraces
@[expose] public section
noncomputable section

namespace TracesSupremum

open ManyTraces

/-- All absolute event errors of a fixed record, over every question and preparation. -/
def eventErrors {I Q Y : Type} [Fintype I] [Fintype Y] {a : ℕ}
    (P : Q → Fin a → Matrix I I ℂ) (M : Y → Matrix I I ℂ)
    (d : Y → Q → Fin a → ℝ) : Set ℝ :=
  {x | ∃ (q : Q) (ρ : Matrix I I ℂ) (s : Finset (Fin a)),
    IsPreparation ρ ∧
    x = |recordProb M d ρ q s - eventProb ρ (P q) s|}

/-- The worst-case errors of all finite records for the given list of questions. -/
def recordValues {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (P : Q → Fin a → Matrix I I ℂ) : Set ℝ :=
  {x | ∃ (Y : Type) (fY : Fintype Y),
    letI := fY
    ∃ (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ),
      IsRecord M d ∧ x = sSup (eventErrors P M d)}

/-- The infimum of the worst-case error over all finite advance records. -/
def bestError {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (P : Q → Fin a → Matrix I I ℂ) : ℝ :=
  sInf (recordValues P)

/-- One isometric encoding for which each question has accurate projective
readouts on at least r distinct traces. The traces and readouts may depend
on the question, and the total number of traces may exceed r. -/
def HasReadouts {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (r : ℕ) (ε : ℝ) (P : Q → Fin a → Matrix I I ℂ) : Prop :=
  ∃ n : ℕ, r ≤ n ∧
    ∃ (B : Type) (fB : Fintype B) (dB : DecidableEq B),
      letI := fB
      letI := dB
      Nonempty B ∧
      ∃ V : Matrix (Fin n → B) I ℂ,
        V.conjTranspose * V = 1 ∧
        ∀ q : Q, ∃ t : Finset (Fin n), r ≤ t.card ∧
          ∀ i ∈ t, ∃ T : Fin a → Matrix B B ℂ,
            IsQuestion T ∧
            ∀ ρ : Matrix I I ℂ, IsPreparation ρ → ∀ s : Finset (Fin a),
              |readProb V ρ i T s - eventProb ρ (P q) s| ≤ ε

/-- The optimal record errors of all admissible finite examples, with no
fixed dimension, list length, or total number of traces. -/
def exampleValues (r a : ℕ) (ε : ℝ) : Set ℝ :=
  {x | ∃ (I Q : Type) (fI : Fintype I) (dI : DecidableEq I),
    letI := fI
    letI := dI
    Nonempty I ∧ Finite Q ∧ Nonempty Q ∧
    ∃ P : Q → Fin a → Matrix I I ℂ,
      (∀ q, IsQuestion (P q)) ∧ HasReadouts r ε P ∧ x = bestError P}

/-- Corollary cor:sup. The guessing bound is the least upper bound of the
optimal record errors, and every individual example lies strictly below it. -/
theorem traces_supremum (r a : ℕ) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (ε : ℝ) (hε : 0 < ε) :
    IsLUB (exampleValues r a ε) (1 - 1 / (a : ℝ)) ∧
    ∀ x ∈ exampleValues r a ε, x < 1 - 1 / (a : ℝ) := by
  sorry

end TracesSupremum
