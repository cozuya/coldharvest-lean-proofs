module
public import Mathlib
public import LinkedAncestry
@[expose] public section
noncomputable section

namespace AncestrySteps

open LinkedAncestry

/-- The original history `h` and its representative `c` on half-open
constant pieces. The finite set B contains the possible exceptional times
and the right endpoints of the pieces. No value at L affects the law. -/
def StepRates (L : ℝ) (h c : ℝ → Rates) : Prop :=
  ∃ B : Set ℝ, B.Finite ∧
    (∀ t ∈ Set.Ico 0 L, t ∉ B → h t = c t) ∧
    (∀ s ∈ Set.Ico 0 L, ∃ b ∈ B, s < b ∧ b ≤ L ∧
      ∀ t ∈ Set.Ico s b, c t = c s)

/-- A piecewise constant history with the continuous solutions of the
forward and backward equations at the observed spacing. The equations
use the rates of the piece immediately to the right of each time. -/
structure StepModel (L r : ℝ) (h : ℝ → Rates) where
  rate : ℝ → Rates
  steps : StepRates L h rate
  positive : ∀ t ∈ Set.Ico 0 L, 0 < (rate t).a ∧ 0 < (rate t).d ∧
    0 < (rate t).m ∧ 0 < (rate t).n ∧ 0 < (rate t).q
  U : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  V : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  P : ℝ → Fin 15 → ℝ
  U_cont : ∀ i j, Continuous (fun t => U t i j)
  V_cont : ∀ i j, Continuous (fun t => V t i j)
  P_cont : ∀ i, Continuous (fun t => P t i)
  U_zero : U 0 = 1
  V_zero : V 0 = 1
  P_zero : P 0 = fun i => if i = 0 then 1 else 0
  U_eq : ∀ t ∈ Set.Ico 0 L, ∀ i j,
    HasDerivWithinAt (fun s => U s i j) ((U t * pairQ (rate t)) i j)
      (Set.Ici t) t
  V_eq : ∀ t ∈ Set.Ico 0 L, ∀ i j,
    HasDerivWithinAt (fun s => V s i j) (-(pairQ (rate t) * V t) i j)
      (Set.Ici t) t
  P_eq : ∀ t ∈ Set.Ico 0 L, ∀ y : Fin 15 → ℝ,
    HasDerivWithinAt (fun s => dotProduct (P s) y)
      (dotProduct (P t) (linkedQ (rate t) r y)) (Set.Ici t) t

/-- The three single-position densities for a step history. -/
def stepPairDensity {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (t : ℝ) :=
  (M.U t).mulVec (hazard (M.rate t))

/-- Density for both positions resolving simultaneously. -/
def stepSimultaneous {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (t : ℝ) : ℝ :=
  M.P t 0 * (M.rate t).a + M.P t 2 * (M.rate t).d

/-- Density for resolution at s and t, for either specified order, s < t. -/
def stepOrdered {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (s t : ℝ) : ℝ :=
  dotProduct (M.P s) (firstExit (M.rate s)
    ((M.V s).mulVec (stepPairDensity M t)))

/-- Density for one specified position resolving at s and the other later than L. -/
def stepOneLater {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (s : ℝ) : ℝ :=
  dotProduct (M.P s) (firstExit (M.rate s)
    (Matrix.mulVec (M.V s * M.U L) (fun _ => 1)))

/-- Probability that both positions resolve later than L. -/
def stepBothLater {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) : ℝ :=
  ∑ i : Fin 15, M.P L i

/-- Equality of the four components of the censored joint law, using the
right-continuous versions of the densities on their open domains. -/
def SameStepLaw {L r : ℝ} {h k : ℝ → Rates}
    (M : StepModel L r h) (N : StepModel L r k) : Prop :=
  (∀ t ∈ Set.Ioo 0 L, stepSimultaneous M t = stepSimultaneous N t) ∧
  (∀ s t : ℝ, 0 < s → s < t → t < L → stepOrdered M s t = stepOrdered N s t) ∧
  (∀ s ∈ Set.Ioo 0 L, stepOneLater M s = stepOneLater N s) ∧
  stepBothLater M = stepBothLater N

/-- A. Every sufficiently small smooth uniform perturbation of the movement
rate from A can be realized while preserving all three one-position densities. -/
theorem single_position {L : ℝ} (hL : 0 < L) (M : Model L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ mStar : ℝ → ℝ, SmoothCurve mStar →
      (∀ t ∈ Set.Icc 0 L, |mStar t - (M.rate t).m| < ε) →
      ∃ N : Model L, (∀ t : ℝ, (N.rate t).m = mStar t) ∧
        (∀ t : ℝ, (N.rate t).q = (M.rate t).q) ∧
        Set.EqOn (pairDensity N) (pairDensity M) (Set.Icc 0 L) := by
  sorry

/-- B. At one known positive spacing, equal censored joint laws identify
all five piecewise constant rates except at finitely many times. -/
theorem steps_identification {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {h k : ℝ → Rates} (M : StepModel L r h) (N : StepModel L r k)
    (hdata : SameStepLaw M N) :
    {t : ℝ | t ∈ Set.Icc 0 L ∧ h t ≠ k t}.Finite := by
  sorry

end AncestrySteps
