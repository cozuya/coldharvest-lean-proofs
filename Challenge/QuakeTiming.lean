module
public import Mathlib
@[expose] public section
noncomputable section

namespace QuakeTiming

open MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The area of the triggering curve. In the subcritical branching model this
    is the fraction of the mean event rate contributed by descendants. -/
def area (h : ℝ → ℝ) : ℝ := ∫ r in Set.Ioi (0 : ℝ), h r

/-- A bounded nonnegative triggering density of mass below one, extended by
    zero to nonpositive delays. Continuity is required at positive delays. -/
def IsCurve (h : ℝ → ℝ) : Prop :=
  Measurable h ∧ (∀ r, 0 ≤ h r) ∧ (∀ r, r ≤ 0 → h r = 0) ∧
  (∃ M : ℝ, ∀ r, h r ≤ M) ∧ ContinuousOn h (Set.Ioi 0) ∧
  Integrable h volume ∧ area h < 1

/-- The background mass of the bounded interval (l,r]. -/
def intervalMass (B : Ω → ℝ → ℝ) (l r : ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Ioc l r, B ω s

/-- The joint distribution of the background masses of a finite list of
    intervals. Overlapping, repeated and empty intervals are allowed. -/
def intervalLaw (P : Measure Ω) (B : Ω → ℝ → ℝ) {k : ℕ}
    (l r : Fin k → ℝ) : Measure (Fin k → ℝ) :=
  P.map (fun ω i => intervalMass B (l i) (r i) ω)

/-- A jointly measurable nonnegative rate with the same finite positive mean
    at Lebesgue-almost every time. The joint laws of its interval masses are
    invariant under every common time translation. -/
def IsStationaryBackground (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry B) ∧ (∀ ω s, 0 ≤ B ω s) ∧
  (∃ β : ℝ, 0 < β ∧ ∀ᵐ s ∂(volume : Measure ℝ),
    Integrable (fun ω => B ω s) P ∧ (∫ ω, B ω s ∂P) = β) ∧
  ∀ (k : ℕ) (l r : Fin k → ℝ) (a : ℝ),
    intervalLaw P B (fun i => l i + a) (fun i => r i + a) =
      intervalLaw P B l r

/-- A stationary background whose joint interval-mass laws are also invariant
    under time reversal. Changes to the rate on a time-null set are immaterial. -/
def IsBackground (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  IsStationaryBackground P B ∧
  ∀ (k : ℕ) (l r : Fin k → ℝ),
    intervalLaw P B (fun i => -r i) (fun i => -l i) = intervalLaw P B l r

/-- Equality of all finite joint interval-mass laws of the two backgrounds. -/
def SameBackground (P : Measure Ω) (B : Ω → ℝ → ℝ)
    (P' : Measure Ω') (B' : Ω' → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (l r : Fin k → ℝ), intervalLaw P B l r = intervalLaw P' B' l r

/-- A bounded-window test for the probability generating functional of the
    unlabelled event times. -/
def IsTest (z : ℝ → ℝ) : Prop :=
  Measurable z ∧ (∀ s, z s ∈ Set.Icc (0 : ℝ) 1) ∧
  ∃ R : ℝ, 0 < R ∧ ∀ s, R < |s| → z s = 1

/-- The Hawkes–Oakes family equation. F(s) is the expected product of z over
    one family rooted at s, including its root. Independent Poisson reproduction
    gives the exponential factor. Solutions must take values in [0,1]. -/
def IsFamily (h z F : ℝ → ℝ) : Prop :=
  Measurable F ∧ (∀ s, F s ∈ Set.Icc (0 : ℝ) 1) ∧
  ∀ s, F s = z s * Real.exp
    (∫ r in Set.Ioi (0 : ℝ), h r * (F (s + r) - 1))

/-- The exponential weight of one background history under a test v. -/
def weight (B : Ω → ℝ → ℝ) (v : ℝ → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(∫ s, B ω s * v s))

/-- Conditional Poisson immigration with rate B, followed by averaging over B,
    gives this probability generating functional when F is the family solution. -/
def generatingValue (P : Measure Ω) (B : Ω → ℝ → ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ ω, weight B (fun s => 1 - F s) ω ∂P

/-- Equality of the timing laws through their probability generating
    functionals on all bounded-window tests. These functionals determine the
    laws of locally finite point processes. The family solutions exist uniquely
    by family_well_defined below. -/
def SameTiming (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ)
    (P' : Measure Ω') (B' : Ω' → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ z : ℝ → ℝ, IsTest z → ∀ F G : ℝ → ℝ,
    IsFamily h z F → IsFamily g z G →
    generatingValue P B F = generatingValue P' B' G

/-- Almost every history has the same strictly positive lower bound on its
    background rate at almost every time. -/
def PositiveFloor (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume : Measure ℝ), c ≤ B ω s

/-- A fixed interval retains a fixed chance of positive background activity
    under every indicated exponential reweighting. The inequality is multiplied
    by the positive normalizing integral to avoid any division convention. -/
def Persistent (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  ∃ D b d : ℝ, 0 < D ∧ 0 < b ∧ 0 < d ∧
    ∀ v : ℝ → ℝ, Measurable v → Integrable v volume →
      (∀ s, 0 ≤ v s ∧ v s < 1) →
      d * (∫ ω, weight B v ω ∂P) ≤
        ∫ ω, ({ω | b ≤ intervalMass B 0 D ω} : Set Ω).indicator (weight B v) ω ∂P

variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}

/-- A. A positive floor in either model suffices to recover the whole
    triggering curve, its area and the background interval laws. -/
theorem identify_of_positive_floor [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hfloor : PositiveFloor P B ∨ PositiveFloor P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  sorry

/-- B. The same identification holds if either background retains the
    specified chance of activity under every integrable quiet-period weight. -/
theorem identify_of_persistent [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hactive : Persistent P B ∨ Persistent P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  sorry

/-- C. Without either activity condition, equality of timing laws still
    determines whether triggering occurs at any positive delay. -/
theorem triggering_iff [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g) :
    (∃ t : ℝ, 0 < t ∧ 0 < h t) ↔ (∃ t : ℝ, 0 < t ∧ 0 < g t) := by
  sorry

/-- D. Every bounded-window test has exactly one measurable family solution
    taking values in [0,1], and its deficit from one is integrable. -/
theorem family_well_defined {z : ℝ → ℝ} (hh : IsCurve h) (hz : IsTest z) :
    (∃! F : ℝ → ℝ, IsFamily h z F) ∧
    (∀ F : ℝ → ℝ, IsFamily h z F → Integrable (fun s => 1 - F s) volume) := by
  sorry

/-- E. Two nonzero curves giving the same timing law are positive multiples
    of each other, even without reversal invariance of either background. -/
theorem proportional_of_same_timing [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hne : ∃ t : ℝ, 0 < t ∧ 0 < h t)
    (gne : ∃ t : ℝ, 0 < t ∧ 0 < g t) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 < t → g t = p * h t := by
  sorry

end QuakeTiming
