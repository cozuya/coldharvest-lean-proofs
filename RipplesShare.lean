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

open Real Set

def weight (x : ℝ) := 1 / cosh x

lemma weight_smooth : ContDiff ℝ 1 weight :=
  contDiff_const.div Real.contDiff_cosh fun x => (cosh_pos x).ne'

lemma weight_nn (x : ℝ) : 0 ≤ weight x := (one_div_pos.mpr (cosh_pos x)).le

lemma int_weight (B : ℝ) :
    ∫ x in -B..B, weight x = 2 * arctan (sinh B) := by
  have hd (x : ℝ) : HasDerivAt (fun t => arctan (sinh t)) (weight x) x := by
    have h := (hasDerivAt_arctan (sinh x)).comp x (hasDerivAt_sinh x)
    rw [← cosh_sq', show 1 / cosh x ^ 2 * cosh x = weight x by
      unfold weight
      have := cosh_pos x
      field_simp] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (weight_smooth.continuous.intervalIntegrable _ _), sinh_neg, arctan_neg]
  ring

lemma density_apply {f : ℝ → ℝ} {s : Set ℝ} {B : ℝ}
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (hs : MeasurableSet s) (h : s ⊆ Ioo (-B) B) :
    volume.withDensity (fun x => ENNReal.ofReal (f x)) s =
      ENNReal.ofReal (∫ x in s, f x) := by
  rw [withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc).mono_set (h.trans Ioo_subset_Icc_self)
  · exact Eventually.of_forall hn

lemma tanh_mass {B : ℝ} (hB : 0 < B) :
    volume.withDensity (fun x => ENNReal.ofReal (1 / cosh x ^ 2)) (Ioo (-B) B) =
      ENNReal.ofReal (2 * tanh B) := by
  have hc : Continuous (fun x : ℝ => 1 / cosh x ^ 2) :=
    continuous_const.div (continuous_cosh.pow 2) (fun x => pow_ne_zero _ (cosh_pos x).ne')
  have hd (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
    have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
    rw [← sq, ← sq, cosh_sq_sub_sinh_sq] at h
    rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
    exact h
  rw [density_apply hc (fun x => by have := cosh_pos x; positivity) measurableSet_Ioo
    (Subset.refl _), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (neg_le_self hB.le), intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _), tanh_neg, sub_neg_eq_add, ← two_mul]

/-- The stripes and the full patches differ only in the allowed set of first coordinates. -/
lemma rectangle {B : ℝ} (hB : 0 < B) {s : Set ℝ} (hs : MeasurableSet s)
    (h : s ⊆ Ioo (-B) B) :
    solidAngle ({1, -1} ×ˢ (s ×ˢ Ioo (-B) B)) =
      ENNReal.ofReal (2 * ((∫ x in s, weight x) * (2 * tanh B))) := by
  rw [solidAngle, Measure.prod_prod, Measure.prod_prod, Measure.add_apply,
    Measure.dirac_apply_of_mem (by simp), Measure.dirac_apply_of_mem (by simp),
    tanh_mass hB]
  erw [density_apply weight_smooth.continuous weight_nn hs h,
    ← ENNReal.ofReal_mul
      (integral_nonneg weight_nn), ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  norm_num

/-- A. Exact solid angle of the two patches together. -/
theorem patches_solidAngle (B : ℝ) (hB : 0 < B) :
    solidAngle (patches B) =
      ENNReal.ofReal (8 * Real.arctan (Real.sinh B) * Real.tanh B) := by
  have he : patches B = {1, -1} ×ˢ (Ioo (-B) B ×ˢ Ioo (-B) B) := by
    ext p
    simp [patches, Direction, abs_lt]
  rw [he, rectangle hB measurableSet_Ioo (Subset.refl _), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (neg_le_self hB.le), int_weight]
  congr 1
  ring

/-- A phase shift of π exchanges the two cosine tests. -/
def pulse (η : ℝ) : ℝ → ℝ := {x | η ≤ cos x}.indicator 1

lemma pulse_periodic (η : ℝ) : Function.Periodic (pulse η) (2 * π) := by
  intro x
  simp [pulse, indicator, cos_periodic x]

lemma pulse_int (η c t a b : ℝ) :
    IntervalIntegrable (fun x => pulse η (c * x + t)) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
  · have hm : Measurable (pulse η) :=
      measurable_const.indicator (measurableSet_le measurable_const continuous_cos.measurable)
    exact (hm.comp (show Continuous (fun x => c * x + t) by fun_prop).measurable).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    simp [pulse, indicator]
    split <;> simp

lemma pulse_area {η : ℝ} (hη : 0 < η) (hη' : η < 1) (t : ℝ) :
    ∫ x in (0 : ℝ)..2 * π, pulse η (x + t) = 2 * arccos η := by
  have ha := arccos_nonneg η
  have hb := arccos_le_pi η
  have he : EqOn (pulse η) ((Icc (-arccos η) (arccos η)).indicator (1 : ℝ → ℝ))
      (uIcc (-π) π) := by
    rw [uIcc_of_le (neg_le_self pi_pos.le)]
    intro x hx
    have hx' : |x| ≤ π := abs_le.mpr hx
    have hi := strictAntiOn_cos.le_iff_ge ⟨ha, hb⟩ ⟨abs_nonneg x, hx'⟩
    rw [cos_arccos (by linarith) hη'.le, cos_abs, abs_le] at hi
    simp only [pulse, indicator, mem_ofPred_eq, mem_Icc, hi]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * π) t,
    (pulse_periodic η).intervalIntegral_add_eq t (-π), show -π + 2 * π = π by ring,
    intervalIntegral.integral_congr he, intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← integral_Icc_eq_integral_Ioc, integral_indicator_one measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Icc (neg_le_neg hb) hb),
    volume_real_Icc_of_le (neg_le_self ha)]
  ring

/-- Full periods contribute zero, leaving only the integral over part of one period. -/
lemma primitive_bound {q : ℝ → ℝ} (hp : Function.Periodic q (2 * π))
    (hi : IntervalIntegrable q volume 0 (2 * π)) (hz : ∫ x in (0 : ℝ)..2 * π, q x = 0) :
    ∃ K : ℝ, ∀ t : ℝ, ‖∫ x in (0 : ℝ)..t, q x‖ ≤ K := by
  let s := (fun t => ∫ x in (0 : ℝ)..t, q x) '' Icc 0 (2 * π)
  refine ⟨max (-sInf s) (sSup s), fun t => ?_⟩
  have lo := hp.sInf_add_zsmul_le_integral_of_pos hi (by positivity) t
  have up := hp.integral_le_sSup_add_zsmul_of_pos hi (by positivity) t
  simp only [hz, smul_zero, add_zero] at lo up
  rw [Real.norm_eq_abs, abs_le, neg_le]
  exact ⟨(neg_le_neg lo).trans (le_max_left _ _), up.trans (le_max_right _ _)⟩

/-- A bounded primitive gives a uniform O(h) bound after rescaling. Integration by parts
transfers this bound to the integral against any continuously differentiable weight. -/
lemma weighted_zero {w q : ℝ → ℝ} {B K : ℝ} (hB : 0 < B) (hw : ContDiff ℝ 1 w)
    (hi : ∀ c : ℝ, IntervalIntegrable (fun x => q (c * x)) volume (-B) B)
    (hk : ∀ t : ℝ, ‖∫ x in (0 : ℝ)..t, q x‖ ≤ K) :
    Tendsto (fun h : ℝ => ∫ x in -B..B, w x * q (2 / h * x)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : (0 : ℝ) ∈ uIcc (-B) B := by
    rw [uIcc_of_le (neg_le_self hB.le)]
    exact ⟨neg_nonpos.mpr hB.le, hB.le⟩
  obtain ⟨M, hm⟩ := (isCompact_uIcc (a := -B) (b := B)).exists_bound_of_continuousOn
    (hw.continuous_deriv le_rfl).continuousOn
  let C := ‖w B‖ + ‖w (-B)‖ + M * |B - -B|
  refine squeeze_zero_norm' (a := fun h => C * (h / 2 * K)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    let c := 2 / h
    let R := fun x => ∫ t in (0 : ℝ)..x, q (c * t)
    have hb (x : ℝ) : ‖R x‖ ≤ h / 2 * K := by
      have hc : c ≠ 0 := div_ne_zero (by norm_num) hh.ne'
      unfold R
      rw [intervalIntegral.integral_comp_mul_left q hc, mul_zero, norm_smul,
        show c⁻¹ = h / 2 by simp [c], Real.norm_of_nonneg (by positivity : 0 ≤ h / 2)]
      exact mul_le_mul_of_nonneg_left (hk _) (by positivity)
    have hac : AbsolutelyContinuousOnInterval R (-B) B :=
      (hi c).absolutelyContinuousOnInterval_intervalIntegral h0
    have he : (∫ x in -B..B, w x * q (c * x)) = ∫ x in -B..B, w x * deriv R x := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(hi c).ae_hasDerivAt_integral] with x hx hx'
      exact congrArg (w x * ·) (hx (uIoc_subset_uIcc hx') 0 h0).deriv.symm
    have hi' : ‖∫ x in -B..B, deriv w x * R x‖ ≤ M * (h / 2 * K) * |B - -B| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [norm_mul]
      exact mul_le_mul (hm x (uIoc_subset_uIcc hx)) (hb x) (norm_nonneg _)
        ((norm_nonneg _).trans (hm 0 h0))
    have hw' : AbsolutelyContinuousOnInterval w (-B) B :=
      hw.contDiffOn.absolutelyContinuousOnInterval
    change ‖∫ x in -B..B, w x * q (c * x)‖ ≤ _
    rw [he, hw'.integral_mul_deriv_eq_deriv_mul hac]
    have hp (x : ℝ) : ‖w x * R x‖ ≤ ‖w x‖ * (h / 2 * K) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hp B) (hp (-B)))) hi').trans ?_)
    unfold C
    exact le_of_eq (by ring)
  · have ht : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((ht.div_const 2).mul_const K).const_mul C)

lemma pulse_limit {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (hη' : η < 1) (t : ℝ) :
    Tendsto (fun h : ℝ => ∫ x in -B..B, weight x * pulse η (2 / h * x + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * arctan (sinh B) * (arccos η / π))) := by
  let m := arccos η / π
  let q := fun x => pulse η (x + t) - m
  have hp : Function.Periodic q (2 * π) := by
    intro x
    unfold q
    rw [add_right_comm x, pulse_periodic η (x + t)]
  have hi : IntervalIntegrable (fun x => pulse η (x + t)) volume 0 (2 * π) := by
    simpa using pulse_int η 1 t 0 (2 * π)
  have hz : ∫ x in (0 : ℝ)..2 * π, q x = 0 := by
    unfold q
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const, pulse_area hη hη',
      intervalIntegral.integral_const, smul_eq_mul]
    unfold m
    field_simp
    ring
  obtain ⟨K, hk⟩ := primitive_bound hp (hi.sub intervalIntegrable_const) hz
  have hw := weighted_zero hB weight_smooth (q := q)
    (fun c => (pulse_int η c t (-B) B).sub intervalIntegrable_const) hk
  rw [← tendsto_sub_nhds_zero_iff]
  apply hw.congr'
  filter_upwards with h
  unfold q
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub
    ((pulse_int η (2 / h) t (-B) B).continuousOn_mul weight_smooth.continuous.continuousOn)
    ((show Continuous (fun x => weight x * m) from
      weight_smooth.continuous.mul continuous_const).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, int_weight]

def shift (b : Bool) : ℝ := if b then 0 else π

def band (η h : ℝ) (b : Bool) : Set ℝ :=
  {x | η ≤ cos (2 / h * x + shift b)}

lemma band_meas (η h : ℝ) (b : Bool) : MeasurableSet (band η h b) :=
  measurableSet_le measurable_const (show Continuous (fun x => cos (2 / h * x + shift b))
    by fun_prop).measurable

lemma stripe_eq (B η h : ℝ) (b : Bool) :
    stripe B η h b = {1, -1} ×ˢ ((Ioo (-B) B ∩ band η h b) ×ˢ Ioo (-B) B) := by
  ext ⟨σ, x, y⟩
  have hc : η ≤ -cos (2 * x / h) ↔ cos (2 * x / h) ≤ -η := by constructor <;> intro <;> linarith
  cases b <;> simp [stripe, patches, Direction, abs_lt, band, shift, cos_add_pi,
    show 2 / h * x = 2 * x / h by ring, hc] <;> tauto

lemma stripe_meas (B η h : ℝ) (b : Bool) : MeasurableSet (stripe B η h b) := by
  rw [stripe_eq]
  exact (measurableSet_singleton (-1 : ℝ) |>.insert 1).prod
    ((measurableSet_Ioo.inter (band_meas _ _ _)).prod measurableSet_Ioo)

lemma tanh_positive {B : ℝ} (hB : 0 < B) : 0 < tanh B := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hB) (cosh_pos _)

lemma stripe_real {B : ℝ} (hB : 0 < B) (η h : ℝ) (b : Bool) :
    solidAngle.real (stripe B η h b) =
    2 * ((∫ x in -B..B, weight x * pulse η (2 / h * x + shift b)) * (2 * tanh B)) := by
  have hm := band_meas η h b
  have ht := tanh_positive hB
  rw [Measure.real, stripe_eq, rectangle hB (measurableSet_Ioo.inter hm) inter_subset_left,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num)
      (mul_nonneg (integral_nonneg weight_nn) (by positivity))),
    intervalIntegral.integral_of_le (neg_le_self hB.le), integral_Ioc_eq_integral_Ioo,
    ← setIntegral_indicator hm]
  have he : (band η h b).indicator weight =
      fun x => weight x * pulse η (2 / h * x + shift b) := by
    funext x
    by_cases hx : η ≤ cos (2 / h * x + shift b) <;> simp [band, pulse, indicator, hx]
  rw [he]

/-- B. Each sign of the stripes has the stated limiting fraction of the whole sky. -/
theorem stripe_fraction_tendsto (B η : ℝ) (hB : 0 < B)
    (hη : 0 < η) (hη' : η < 1) (smaller : Bool) :
    Tendsto (fun h : ℝ => skyFraction (stripe B η h smaller)) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.arccos η / Real.pi * (2 / Real.pi) *
        Real.tanh B * Real.arctan (Real.sinh B))) := by
  have ht := (((pulse_limit hB hη hη' (shift smaller)).mul_const
    (2 * tanh B)).const_mul 2).div_const (4 * π)
  simp only [skyFraction, stripe_real hB]
  convert ht using 2
  ring

/-- Choose a cut at each length. Uniqueness determines its value on the required domain. -/
def cutDistance (g : MetricData) (F : Fan) : DistanceMap := fun s p =>
  Real.sqrt (distanceSq g F p.1 p.2.1 p.2.2
    (Classical.epsilon (AtLength F p.1 p.2.1 p.2.2 s)))

lemma cut_agrees {B : ℝ} {g : MetricData} {F : Fan} (hr : Rays B g F) :
    DistancesOf B g F (cutDistance g F) := by
  intro σ a b hp s hs z hz
  have hu := (hr σ a b hp).2.2 s hs
  have he := hu.unique (Classical.epsilon_spec hu.exists) hz
  simp only [cutDistance, he]

lemma family_exists {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (hη' : η < 1) :
    ∃ d D₀ D, IsStripeFamily B η d D₀ D := by
  obtain ⟨ε, he, C, hC, d, hd, h₀, hpos, hle, hl, hf, hr, F, hF, hsq, hw⟩ :=
    crossing_distance_stripes B η hB hη hη'
  let _ : Nonempty Fan := ⟨F⟩
  choose! P G wave lor flat vac bound H rays rest using hw
  refine ⟨d, cutDistance (background B ε) F,
    (fun h => cutDistance (ripple B ε (P h) (G h)) (H h)), hd, ε, he, C, hC, h₀,
    hpos, hle, hl, hf, hr, F, hF, cut_agrees hF, hsq, ?_⟩
  intro h hh
  exact ⟨P h, G h, wave h hh, lor h hh, flat h hh, vac h hh, bound h hh,
    H h, rays h hh, cut_agrees (rays h hh), rest h hh⟩

lemma both_subset (B η h : ℝ) : bothStripes B η h ⊆ patches B := by
  rintro p (hp|hp) <;> exact hp.1

/-- The same wavelength threshold works for every direction in either stripe and every late cut. -/
lemma family_gap {B η d : ℝ} {D₀ : DistanceMap} {D : ℝ → DistanceMap}
    (hfam : IsStripeFamily B η d D₀ D) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ p ∈ bothStripes B η h, ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1,
      d < |D h s p - D₀ s p| := by
  obtain ⟨_, ε, _, C, _, h₀, hpos, _, _, _, _, F, hF, hD₀, _, hw⟩ := hfam
  filter_upwards [Ioo_mem_nhdsGT hpos] with h hh
  obtain ⟨P, G, _, _, _, _, _, H, hH, hD, _, hgap⟩ := hw h hh
  rintro ⟨σ, a, b⟩ hp s hs
  have hdir : Direction B σ a b := both_subset B η h hp
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hs.1, hs.2⟩
  obtain ⟨z, hz⟩ := ((hH σ a b hdir).2.2 s hs').exists
  obtain ⟨r, hr⟩ := ((hF σ a b hdir).2.2 s hs').exists
  obtain ⟨_, hsmall, hlarge⟩ := hgap σ a b hdir s hs' z r hz hr
  rw [hD σ a b hdir s hs' z hz, hD₀ σ a b hdir s hs' r hr]
  rcases hp with hp | hp
  · exact lt_of_lt_of_le (by linarith only [hsmall hs.1 hp.2]) (neg_le_abs _)
  · exact lt_of_lt_of_le (by linarith only [hlarge hs.1 hp.2]) (le_abs_self _)

lemma tanh_limit : Tendsto tanh atTop (𝓝 1) := by
  have hz := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  have ht := (hz.const_sub 1).div (hz.const_add 1) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards with x
  rw [Pi.div_apply, tanh_eq, ← mul_div_mul_right (exp x - exp (-x)) (exp x + exp (-x))
    (exp_pos (-x)).ne', sub_mul, add_mul, ← exp_add, add_neg_cancel, exp_zero, sq]

/-- First enlarge the patch, then decrease the cosine threshold inside that fixed patch. -/
lemma parameters {f : ℝ} (hf : f < 1) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ η < 1 ∧
      f < 2 * (arccos η / π * (2 / π) * tanh B * arctan (sinh B)) := by
  have hs : Tendsto sinh atTop atTop := sinhOrderIso.tendsto_atTop
  have ha := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hs
  have ht : Tendsto (fun B => 2 / π * tanh B * arctan (sinh B)) atTop (𝓝 1) := by
    convert (tanh_limit.const_mul (2 / π)).mul ha using 2
    · rfl
    field_simp
  obtain ⟨B, hB, hfB⟩ := ((eventually_gt_atTop 0).and (ht.eventually (lt_mem_nhds hf))).exists
  let L := 2 / π * tanh B * arctan (sinh B)
  have hu : Tendsto (fun η => 2 * (arccos η / π * (2 / π) * tanh B * arctan (sinh B)))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have hc : Tendsto arccos (𝓝[>] (0 : ℝ)) (𝓝 (arccos 0)) :=
      continuous_arccos.continuousWithinAt
    convert ((((hc.div_const π).mul_const (2 / π)).mul_const (tanh B)).mul_const
      (arctan (sinh B))).const_mul 2 using 2
    unfold L
    rw [arccos_zero]
    field_simp
  obtain ⟨η, hη, hfη⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).and
    (hu.eventually (lt_mem_nhds (show f < L from hfB)))).exists
  exact ⟨B, η, hB, hη.1, hη.2, hfη⟩

lemma patch_finite {B : ℝ} (hB : 0 < B) : solidAngle (patches B) ≠ ⊤ := by
  rw [patches_solidAngle B hB]
  exact ENNReal.ofReal_ne_top

lemma both_limit {B η : ℝ} (hB : 0 < B) (hη : 0 < η) (hη' : η < 1) :
    Tendsto (fun h => skyFraction (bothStripes B η h)) (𝓝[>] (0 : ℝ))
      (𝓝 (2 * (arccos η / π * (2 / π) * tanh B * arctan (sinh B)))) := by
  rw [two_mul]
  apply ((stripe_fraction_tendsto B η hB hη hη' true).add
    (stripe_fraction_tendsto B η hB hη hη' false)).congr'
  filter_upwards with h
  have hd : Disjoint (stripe B η h true) (stripe B η h false) := by
    apply disjoint_left.mpr
    intro p hp hn
    have ht : η ≤ cos (2 * p.2.1 / h) := hp.2
    have hf : cos (2 * p.2.1 / h) ≤ -η := hn.2
    linarith
  have fin (b : Bool) : solidAngle (stripe B η h b) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hp => hp.1) (patch_finite hB)
  unfold skyFraction bothStripes
  rw [measureReal_union hd (stripe_meas _ _ _ _) (fin true) (fin false), add_div]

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
  obtain ⟨B, η, hB, hη, hη', hshare⟩ := parameters hf
  refine ⟨B, η, hB, hη, hη', family_exists hB hη hη', ?_⟩
  intro d D₀ D hfam
  filter_upwards [(both_limit hB hη hη').eventually (lt_mem_nhds hshare),
    family_gap hfam] with h hh hg
  exact ⟨(stripe_meas _ _ _ _).union (stripe_meas _ _ _ _), both_subset _ _ _, hh, hg⟩

/-- D. At each late affine length there is no convergence in solid-angle
measure on the two patches, for any family from the stripe theorem. -/
theorem distance_not_tendstoInMeasure (B η d : ℝ) (hB : 0 < B)
    (hη : 0 < η) (hη' : η < 1)
    (D₀ : DistanceMap) (D : ℝ → DistanceMap)
    (hfamily : IsStripeFamily B η d D₀ D)
    (s : ℝ) (hs : s ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ¬ TendstoInMeasure (solidAngle.restrict (patches B))
      (fun h : ℝ => D h s) (𝓝[>] (0 : ℝ)) (D₀ s) := by
  intro hc
  let μ := solidAngle.restrict (patches B)
  have : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (patch_finite hB)
  have hzero := ((tendstoInMeasure_iff_measureReal_dist.mp hc) d hfamily.1).div_const (4 * π)
  have hpos : 0 < arccos η / π * (2 / π) * tanh B * arctan (sinh B) :=
    mul_pos (mul_pos (mul_pos (div_pos (arccos_pos.mpr hη') pi_pos) (by positivity))
      (tanh_positive hB)) (arctan_pos.mpr (sinh_pos_iff.mpr hB))
  rw [zero_div] at hzero
  apply hpos.not_ge
  refine le_of_tendsto_of_tendsto (stripe_fraction_tendsto B η hB hη hη' true) hzero ?_
  filter_upwards [family_gap hfamily] with h hg
  have hsub : stripe B η h true ⊆ patches B := fun _ hp => hp.1
  unfold skyFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← inter_eq_left.mpr hsub, ← measureReal_restrict_apply (stripe_meas _ _ _ _)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro p hp
  change d ≤ dist (D h s p) (D₀ s p)
  rw [Real.dist_eq]
  exact (hg p (Or.inl hp) s hs).le

end RipplesShare
