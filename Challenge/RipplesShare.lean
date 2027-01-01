module
public import Mathlib
public import GravityRipples
@[expose] public section
noncomputable section

namespace RipplesShare

open Filter MeasureTheory GravityRipples
open scoped Topology

/-- Sky coordinates in the order σ, a, b. The solid angle is supported on σ = ±1. -/
abbrev Sky := ℝ × ℝ × ℝ

/-- The two open direction patches from the ray theorem. -/
def patches (B : ℝ) : Set Sky :=
  {p | Direction B p.1 p.2.1 p.2.2}

/-- Counting the two signs, with solid-angle density 1/(cosh a cosh² b). -/
def solidAngle : Measure Sky :=
  (Measure.dirac (1 : ℝ) + Measure.dirac (-1 : ℝ)).prod
    (((volume : Measure ℝ).withDensity (fun a => ENNReal.ofReal (1 / Real.cosh a))).prod
      ((volume : Measure ℝ).withDensity (fun b => ENNReal.ofReal (1 / Real.cosh b ^ 2))))

/-- Fraction of the whole sky, whose solid angle is 4π. -/
def skyFraction (E : Set Sky) : ℝ :=
  solidAngle.real E / (4 * Real.pi)

/-- The cosine stripes. True selects smaller distances and false larger distances. -/
def stripe (B η h : ℝ) (smaller : Bool) : Set Sky :=
  {p | p ∈ patches B ∧
    (if smaller then η ≤ Real.cos (2 * p.2.1 / h)
     else Real.cos (2 * p.2.1 / h) ≤ -η)}

/-- Both kinds of stripes at the same wavelength. -/
def bothStripes (B η h : ℝ) : Set Sky :=
  stripe B η h true ∪ stripe B η h false

/-- A distance as a function of affine length and sky direction. -/
abbrev DistanceMap := ℝ → Sky → ℝ

/-- Agreement with the angular diameter distance on every constructed affine cut. -/
def DistancesOf (B : ℝ) (g : MetricData) (F : Fan) (D : DistanceMap) : Prop :=
  ∀ σ a b : ℝ, Direction B σ a b →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℝ, AtLength F σ a b s z →
      D s (σ, a, b) = Real.sqrt (distanceSq g F σ a b z)

/-- The hypotheses supplied by crossing_distance_stripes, with its distances named.
The comparison fan, amplitude, bounds and positive distance gap are fixed across h. -/
def IsStripeFamily (B η d : ℝ) (D₀ : DistanceMap) (D : ℝ → DistanceMap) : Prop :=
  0 < d ∧
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
    Lorentz B (background B ε) ∧ FlatStart B (background B ε) ∧
    0 < ricci (background B ε) 0 0 ![1, 1, 0, 0] ∧
    ∃ F : Fan, Rays B (background B ε) F ∧
      DistancesOf B (background B ε) F D₀ ∧
      (∀ σ a b : ℝ, Direction B σ a b → ∀ z ∈ Set.Icc (0 : ℝ) 2,
        (F.clock σ a b z / 2) ^ 2 ≤ distanceSq (background B ε) F σ a b z) ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) h₀,
        ∃ P G : Profile, Wave B ε h P G ∧
          Lorentz B (ripple B ε P G) ∧ FlatStart B (ripple B ε P G) ∧
          (∀ p ∈ slab B, ∀ i j : Fin 4, ricci (ripple B ε P G) i j p = 0) ∧
          MetricBounds B h C (ripple B ε P G) (background B ε) ∧
          ∃ H : Fan, Rays B (ripple B ε P G) H ∧
            DistancesOf B (ripple B ε P G) H (D h) ∧
            (∀ σ a b : ℝ, Direction B σ a b → ∀ z ∈ Set.Icc (0 : ℝ) 2,
              (H.clock σ a b z / 2) ^ 2 ≤ distanceSq (ripple B ε P G) H σ a b z) ∧
            ∀ σ a b : ℝ, Direction B σ a b →
              ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ z r : ℝ,
                AtLength H σ a b s z → AtLength F σ a b s r →
                  ‖H.pos σ a b z - F.pos σ a b r‖ +
                    ‖H.vel σ a b z - F.vel σ a b r‖ ≤ C * h ∧
                  (1 / 2 ≤ s → η ≤ Real.cos (2 * a / h) →
                    Real.sqrt (distanceSq (ripple B ε P G) H σ a b z) + d <
                      Real.sqrt (distanceSq (background B ε) F σ a b r)) ∧
                  (1 / 2 ≤ s → Real.cos (2 * a / h) ≤ -η →
                    Real.sqrt (distanceSq (background B ε) F σ a b r) + d <
                      Real.sqrt (distanceSq (ripple B ε P G) H σ a b z))

/-- A. Exact solid angle of the two patches together. -/
theorem patches_solidAngle (B : ℝ) (hB : 0 < B) :
    solidAngle (patches B) =
      ENNReal.ofReal (8 * Real.arctan (Real.sinh B) * Real.tanh B) := by
  sorry

/-- B. Each sign of the stripes has the stated limiting fraction of the whole sky. -/
theorem stripe_fraction_tendsto (B η : ℝ) (hB : 0 < B)
    (hη : 0 < η) (hη' : η < 1) (smaller : Bool) :
    Tendsto (fun h : ℝ => skyFraction (stripe B η h smaller)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.arccos η / Real.pi * (2 / Real.pi) *
        Real.tanh B * Real.arctan (Real.sinh B))) := by
  sorry

/-- C. One choice of patch and threshold gives the requested share for every
stripe family there, simultaneously at all the stated affine lengths. -/
theorem almost_whole_sky (f : ℝ) (hf : f < 1) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ η < 1 ∧
      (∃ (d : ℝ) (D₀ : DistanceMap) (D : ℝ → DistanceMap),
        IsStripeFamily B η d D₀ D) ∧
      ∀ (d : ℝ) (D₀ : DistanceMap) (D : ℝ → DistanceMap),
        IsStripeFamily B η d D₀ D →
        ∀ᶠ h in 𝓝[>] (0 : ℝ),
          MeasurableSet (bothStripes B η h) ∧
          bothStripes B η h ⊆ patches B ∧
          f < skyFraction (bothStripes B η h) ∧
          ∀ p ∈ bothStripes B η h, ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
            d < |D h s p - D₀ s p| := by
  sorry

/-- D. At each late affine length there is no convergence in solid-angle
measure on the two patches, for any family from the stripe theorem. -/
theorem distance_not_tendstoInMeasure (B η d : ℝ) (hB : 0 < B)
    (hη : 0 < η) (hη' : η < 1)
    (D₀ : DistanceMap) (D : ℝ → DistanceMap)
    (hfamily : IsStripeFamily B η d D₀ D)
    (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ¬ TendstoInMeasure (solidAngle.restrict (patches B))
      (fun h : ℝ => D h s) (𝓝[>] (0 : ℝ)) (D₀ s) := by
  sorry

end RipplesShare
