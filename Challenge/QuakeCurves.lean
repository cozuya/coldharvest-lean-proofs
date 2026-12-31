module
public import Mathlib
public import QuakeTiming
public import QuakeMoments
@[expose] public section
noncomputable section

namespace QuakeCurves

open QuakeTiming MeasureTheory

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- At almost every time the background rate has a finite moment of order m. -/
def FiniteMoment (m : ℕ) (P : Measure Ω) (B : Ω → ℝ → ℝ) : Prop :=
  ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B ω s) ^ m) P

/-- The curve is positive at every positive delay and its logarithm is convex
    there. -/
def IsLogConvex (h : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → 0 < h t) ∧
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t => Real.log (h t))

/-- Exponential triggering with area n and decay rate b. -/
def exponentialCurve (n b t : ℝ) : ℝ :=
  if 0 < t then n * (b * Real.exp (-(b * t))) else 0

/-- Modified Omori triggering with area n, exponent a and time offset c. For
    positive delays this is a constant multiple of (c + t)^(-a). -/
def omoriCurve (n a c t : ℝ) : ℝ :=
  if 0 < t then n * ((a - 1) / c * (1 + t / c) ^ (-a)) else 0

/-- The average of the curve over the delays from zero to l is as small as we
    like for suitable arbitrarily small l. This holds if the curve tends to
    zero at zero delay, in particular if there is a positive minimum delay. -/
def StartsFromZero (h : ℝ → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ →
    ∃ l : ℝ, 0 < l ∧ l ≤ δ ∧ (∫ r in Set.Ioc (0 : ℝ) l, h r) ≤ ε * l

variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}

/-- A. If one of the two curves has bounded variation, a finite eleventh rate
    moment in either model suffices for identification. -/
theorem identify_of_bounded_variation [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hvar : BoundedVariationOn h Set.univ ∨ BoundedVariationOn g Set.univ)
    (hmoment : FiniteMoment 11 P B ∨ FiniteMoment 11 P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  sorry

/-- B. Every curve that never increases at positive delays has bounded
    variation, so the previous theorem applies to it. -/
theorem bounded_variation_of_antitone (hh : IsCurve h)
    (hd : AntitoneOn h (Set.Ioi (0 : ℝ))) :
    BoundedVariationOn h Set.univ := by
  sorry

/-- C. If one of the two curves is log-convex, a finite third rate moment in
    either model suffices for identification. -/
theorem identify_of_log_convex [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hconvex : IsLogConvex h ∨ IsLogConvex g)
    (hmoment : FiniteMoment 3 P B ∨ FiniteMoment 3 P' B') :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  sorry

/-- D. Exponential and modified Omori triggering satisfy the assumptions on
    the curve in the previous theorem, and n is the triggered share. -/
theorem standard_curves :
    (∀ n b : ℝ, 0 < n → n < 1 → 0 < b →
      IsCurve (exponentialCurve n b) ∧ area (exponentialCurve n b) = n ∧
        IsLogConvex (exponentialCurve n b)) ∧
    (∀ n a c : ℝ, 0 < n → n < 1 → 1 < a → 0 < c →
      IsCurve (omoriCurve n a c) ∧ area (omoriCurve n a c) = n ∧
        IsLogConvex (omoriCurve n a c)) := by
  sorry

/-- E. If one curve is nonzero and starts from zero, stationarity of the two
    backgrounds suffices. Neither reversal invariance nor a moment beyond the
    finite mean is assumed. -/
theorem identify_of_starts_from_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hstart : StartsFromZero h) (hn : ∃ t : ℝ, 0 < t ∧ 0 < h t) :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  sorry

/-- F. A curve that tends to zero as the delay decreases to zero satisfies the
    condition of the previous theorem. -/
theorem starts_from_zero_of_limit (hh : IsCurve h)
    (hlimit : Filter.Tendsto h (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)) :
    StartsFromZero h := by
  sorry

end QuakeCurves
