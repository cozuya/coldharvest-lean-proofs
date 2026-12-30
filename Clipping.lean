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

open Filter Topology MeasureTheory
variable {d k n : ℕ}

/-! ### Tangential divergence and the obstruction -/

def J (d k : ℕ) : X d →ₗᵢ[ℝ] Y d k where
  toFun := pad k
  map_add' x y := by ext i; cases i <;> simp [pad]
  map_smul' r x := by ext i; cases i <;> simp [pad]
  norm_map' x := by
    change ‖pad k x‖ = ‖x‖
    rw [← Real.sqrt_sq (norm_nonneg (pad k x)), ← Real.sqrt_sq (norm_nonneg x)]
    congr 1
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, pad]

def P (v : Y d k) : X d := WithLp.toLp 2 fun i => v (.inl i)

lemma pad_inner (x : X d) (v : Y d k) : ⟪pad k x, v⟫ = ⟪x, P v⟫ := by
  simp [PiLp.inner_apply, Fintype.sum_sum_type, pad, P]

lemma clip_continuous : Continuous (clip (d := d) (k := k)) := by
  unfold clip
  exact (continuous_const.max continuous_norm).inv₀
    (fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne') |>.smul continuous_id

abbrev std (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

lemma clip_inside {g : Y d k} (hg : ‖g‖ < 1) :
    HasFDerivAt clip (ContinuousLinearMap.id ℝ _) g := by
  apply (hasFDerivAt_id _).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hg)] with x hx
  simp [clip, max_eq_left (show ‖x‖ ≤ 1 from le_of_lt hx)]

lemma radial_deriv {p : ℝ → ℝ} {q : ℝ} {g : Y d k}
    (hp : HasDerivAt p q (‖g‖ ^ 2)) (w : Y d k) :
    fderiv ℝ (fun z : Y d k => p (‖z‖ ^ 2) • z) g w =
      p (‖g‖ ^ 2) • w + (2 * q * ⟪g, w⟫) • g := by
  have h := (hp.comp_hasFDerivAt g (hasStrictFDerivAt_norm_sq g).hasFDerivAt).smul
    (hasFDerivAt_id (𝕜 := ℝ) g)
  change HasFDerivAt (fun z : Y d k => p (‖z‖ ^ 2) • z) _ g at h
  rw [h.fderiv]
  simp [mul_assoc, mul_left_comm]

lemma clip_outside {g : Y d k} (hg : 1 < ‖g‖) (w : Y d k) :
    fderiv ℝ clip g w = ‖g‖⁻¹ • w - (⟪g, w⟫ / ‖g‖ ^ 3) • g := by
  have h0 := zero_lt_one.trans hg
  have he : clip =ᶠ[𝓝 g] (fun z => (Real.sqrt (‖z‖ ^ 2))⁻¹ • z) := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hg)] with x hx
    simp [clip, max_eq_right (show 1 ≤ ‖x‖ from le_of_lt hx), Real.sqrt_sq (norm_nonneg x)]
  have hp := ((hasDerivAt_id' (‖g‖ ^ 2)).sqrt (by positivity)).inv
    (by simp [Real.sqrt_sq (norm_nonneg g), h0.ne'])
  rw [he.fderiv_eq, radial_deriv (p := fun r => (Real.sqrt r)⁻¹) hp, Real.sqrt_sq (norm_nonneg g), sub_eq_add_neg,
    ← neg_smul]
  congr 2
  field_simp

/-- The trace of a quadratic form dominates its value in one direction
when the form is nonnegative on the orthogonal complement. -/
lemma trace_split (B : X d →L[ℝ] Y d k) (w : X d) (hw : ‖w‖ = 1)
    (hB : ∀ v : X d, ⟪v, w⟫ = 0 → 0 ≤ ⟪J d k v, B v⟫) :
    ⟪J d k w, B w⟫ ≤ ∑ i, ⟪J d k (std d i), B (std d i)⟫ := by
  let a := fun i => ⟪std d i, w⟫
  have ha : (∑ i, a i • std d i) = w := (std d).sum_repr' w
  have hb : (∑ i, a i * a i) = 1 := by
    simpa only [a, real_inner_comm w, real_inner_self_eq_norm_sq, hw, one_pow] using
      (std d).sum_inner_mul_inner w w
  have hc : (∑ i, a i * ⟪J d k (std d i), B w⟫) = ⟪J d k w, B w⟫ := by
    simp_rw [← real_inner_smul_left, ← map_smul, ← sum_inner, ← map_sum, ha]
  have he : (∑ i, a i * ⟪J d k w, B (std d i)⟫) = ⟪J d k w, B w⟫ := by
    simp_rw [← real_inner_smul_right, ← map_smul, ← inner_sum, ← map_sum, ha]
  have h (i : Fin d) : 0 ≤ ⟪J d k (std d i), B (std d i)⟫ -
      a i * ⟪J d k (std d i), B w⟫ - a i * ⟪J d k w, B (std d i)⟫ +
      a i * a i * ⟪J d k w, B w⟫ := by
    have ht := hB (std d i - a i • w) (by
      simp [inner_sub_left, real_inner_smul_left, hw, a])
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right] at ht
    linarith
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hb, hc, he] at hs
  linarith

variable {ρ : ℝ}

lemma curvature_lower {A : Y d k →L[ℝ] Y d k}
    (hA : ‖A - ContinuousLinearMap.id ℝ _‖ ≤ ρ) (v w : Y d k) :
    ⟪v, w⟫ - ρ * ‖v‖ * ‖w‖ ≤ ⟪v, A w⟫ := by
  let B := A - ContinuousLinearMap.id ℝ _
  have h : |⟪v, B w⟫| ≤ ‖v‖ * (ρ * ‖w‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((B.le_opNorm w).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _))
  simp only [B, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_right] at h
  linarith [(abs_le.mp h).1]

lemma distinguished_bound {A : Y d k →L[ℝ] Y d k}
    (hA : ‖A - ContinuousLinearMap.id ℝ _‖ ≤ ρ)
    (w g : Y d k) (hw : ‖w‖ = 1) {b : ℝ} (hb : 0 ≤ b) (hb' : b * ‖g‖ ^ 2 ≤ 1) :
    -(ρ ^ 2 / 4) ≤ ⟪w - (b * ⟪w, g⟫) • g, A w⟫ := by
  let v := w - (b * ⟪w, g⟫) • g
  have hv : ‖v‖ ^ 2 ≤ ⟪v, w⟫ := by
    unfold v
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      real_inner_comm w g]
    nlinarith only [mul_le_mul_of_nonneg_left hb' (show 0 ≤ b * ⟪w, g⟫ ^ 2 by positivity)]
  apply le_trans _ (curvature_lower hA v w)
  rw [hw]
  nlinarith [sq_nonneg (‖v‖ - ρ / 2)]

lemma projected_unit (hd : 0 < d) (g : Y d k) :
    ∃ w : X d, ‖w‖ = 1 ∧ P g = ‖P g‖ • w := by
  by_cases h : P g = 0
  · exact ⟨std d ⟨0,hd⟩, (std d).norm_eq_one _, by simp [h]⟩
  exact ⟨‖P g‖⁻¹ • P g, by simp [norm_smul, h], (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _).symm⟩

lemma J_P_of_zero (g : Y d 0) : J d 0 (P g) = g := by
  change pad 0 _ = _
  ext i
  cases i with
  | inl => rfl
  | inr i => exact Fin.elim0 i

lemma trace_lower (T : X d →L[ℝ] Y d k) (w : X d) (hw : ‖w‖ = 1)
    (r : ℝ) (h : ∀ v : X d, ⟪v, w⟫ = 0 → r * ‖v‖ ^ 2 ≤ ⟪J d k v, T v⟫) :
    ⟪J d k w, T w⟫ + ((d : ℝ) - 1) * r ≤ ∑ i, ⟪J d k (std d i), T (std d i)⟫ := by
  have aux (v : X d) :
      ⟪J d k v, (T - r • (J d k).toContinuousLinearMap) v⟫ =
        ⟪J d k v, T v⟫ - r * ‖v‖ ^ 2 := by
    rw [sub_apply, smul_apply,
      LinearIsometry.coe_toContinuousLinearMap, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, LinearIsometry.norm_map]
  have ht := trace_split (T - r • (J d k).toContinuousLinearMap) w hw
    (fun v hv => by rw [aux]; exact sub_nonneg.mpr (h v hv))
  simp only [aux, hw, OrthonormalBasis.norm_eq_one, one_pow, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  linarith

lemma sharp_trace (hd : 0 < d) (hρ : ρ < 1)
    (bad : ¬ (0 < k ∧ 4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2))
    (T : X d →L[ℝ] Y d k) (A : Y d k →L[ℝ] Y d k)
    (hA : ‖A - ContinuousLinearMap.id ℝ _‖ ≤ ρ)
    (g : Y d k) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b * ‖g‖ ^ 2 ≤ 1)
    (hT : ∀ v, T v = a • (A (J d k v) - (b * ⟪g, A (J d k v)⟫) • g)) :
    0 ≤ ∑ i, ⟪J d k (std d i), T (std d i)⟫ := by
  obtain ⟨w, hw, hp⟩ := projected_unit hd g
  have eq (v : X d) : ⟪J d k v, T v⟫ =
      a * ⟪J d k v - (b * ⟪J d k v, g⟫) • g, A (J d k v)⟫ := by
    rw [hT, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left]
    ring
  have low (u : Y d k) : (1 - ρ) * ‖u‖ ^ 2 ≤ ⟪u, A u⟫ := by
    have := curvature_lower hA u u
    rw [real_inner_self_eq_norm_sq] at this
    linarith
  refine le_trans ?_ (trace_lower T w hw (a * (1 - ρ)) ?_)
  · rw [eq]
    by_cases hk : 0 < k
    · have hh := distinguished_bound hA (J d k w) g (by simp [hw]) hb hb'
      have hl := le_of_not_gt (fun h => bad ⟨hk, h⟩)
      have hpos := mul_nonneg ha (show 0 ≤
          ⟪J d k w - (b * ⟪J d k w, g⟫) • g, A (J d k w)⟫ +
          ((d : ℝ) - 1) * (1 - ρ) by linarith)
      linarith
    · have : k = 0 := by omega
      subst k
      have hg : g = ‖g‖ • J d 0 w := by
        have he := congrArg (J d 0) hp
        rw [J_P_of_zero, map_smul] at he
        have hn := (J d 0).norm_map (P g)
        rw [J_P_of_zero] at hn
        rwa [hn]
      have hh : J d 0 w - (b * ⟪J d 0 w, g⟫) • g =
          (1 - b * ‖g‖ ^ 2) • J d 0 w := by
        conv_lhs => rw [hg]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, LinearIsometry.norm_map, hw,
          smul_smul, sub_smul, one_smul]
        ring_nf
      rw [hh, real_inner_smul_left]
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hl := (show 0 ≤ (1 - ρ) * ‖J d 0 w‖ ^ 2 from
        mul_nonneg (sub_nonneg.mpr hρ.le) (sq_nonneg _)).trans (low _)
      exact add_nonneg (mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hb') hl))
        (mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg ha (sub_nonneg.mpr hρ.le)))
  · intro v hv
    have hz : ⟪J d k v, g⟫ = 0 := by
      change ⟪pad k v, g⟫ = 0
      rw [pad_inner, hp, real_inner_smul_right, hv, mul_zero]
    rw [eq, hz, mul_zero, zero_smul, sub_zero, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    simpa using low (J d k v)

/-- Smooth the maximum in the squared radius. At parameter zero this is
exactly the squared clipping denominator. -/
def denomSq (t r : ℝ) := (1 + r + Real.sqrt ((r - 1) ^ 2 + t ^ 2)) / 2

def soft (t : ℝ) (g : Y d k) : Y d k :=
  (Real.sqrt (denomSq t (‖g‖ ^ 2)))⁻¹ • g

lemma denom_pos (t r : ℝ) (hr : 0 ≤ r) : 0 < denomSq t r := by
  unfold denomSq
  positivity

lemma soft_zero (g : Y d k) : soft 0 g = clip g := by
  have he : denomSq 0 (‖g‖ ^ 2) = max 1 ‖g‖ ^ 2 := by
    simp only [denomSq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq_eq_abs]
    rcases le_total ‖g‖ 1 with h|h
    · rw [max_eq_left h, abs_of_nonpos (by nlinarith [norm_nonneg g])]
      ring
    · rw [max_eq_right h, abs_of_nonneg (by nlinarith)]
      ring
  rw [soft, clip, he, Real.sqrt_sq (by positivity)]

lemma soft_cont : Continuous (fun p : ℝ × Y d k => soft p.1 p.2) := by
  have h : Continuous (fun p : ℝ × Y d k => Real.sqrt (denomSq p.1 (‖p.2‖ ^ 2))) := by
    unfold denomSq
    fun_prop
  exact (h.inv₀ (fun p => (Real.sqrt_pos.mpr (denom_pos _ _ (sq_nonneg _))).ne')).smul
    continuous_snd

lemma soft_smooth {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 1 (soft (d := d) (k := k) t) := by
  have h : ContDiff ℝ 1 (fun g : Y d k => ‖g‖ ^ 2) := contDiff_id.norm_sq ℝ
  have he : ContDiff ℝ 1 (fun g : Y d k => denomSq t (‖g‖ ^ 2)) :=
    ((contDiff_const.add h).add ((((h.sub contDiff_const).pow 2).add
      contDiff_const).sqrt (by intro g; dsimp; positivity))).div_const 2
  have hp (g : Y d k) := denom_pos t _ (sq_nonneg ‖g‖)
  exact ((he.sqrt (fun g => (hp g).ne')).inv
    (fun g => (Real.sqrt_pos.mpr (hp g)).ne')).smul contDiff_id

lemma denom_slope {t : ℝ} (ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    ∃ q : ℝ, HasDerivAt (denomSq t) q r ∧ 0 ≤ q ∧ q * r ≤ denomSq t r := by
  let s := Real.sqrt ((r - 1) ^ 2 + t ^ 2)
  have hs : 0 < s := by unfold s; positivity
  have hs' : |r - 1| ≤ s := by
    unfold s
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1 : HasDerivAt (denomSq t) ((1 + (r - 1) / s) / 2) r := by
    have h := ((((hasDerivAt_id' r).sub_const 1).pow 2).add_const (t ^ 2)).sqrt
      (by dsimp; positivity)
    convert (((hasDerivAt_id' r).const_add 1).add h).div_const 2 using 1
    · rfl
    · norm_num [s]
      ring
  refine ⟨_, h1, ?_, ?_⟩
  · have : -1 ≤ (r - 1) / s := (le_div_iff₀ hs).mpr (by linarith [(abs_le.mp hs').1])
    linarith
  · have : (r - 1) / s ≤ 1 := (div_le_iff₀ hs).mpr (by linarith [(abs_le.mp hs').2])
    change _ ≤ (1 + r + s) / 2
    nlinarith [mul_le_mul_of_nonneg_right this hr, (abs_le.mp hs').2]

lemma soft_deriv {t : ℝ} (ht : 0 < t) (g : Y d k) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ b * ‖g‖ ^ 2 ≤ 1 ∧
      ∀ u, fderiv ℝ (soft t) g u = a • (u - (b * ⟪g, u⟫) • g) := by
  obtain ⟨q, hq, hq0, hq1⟩ := denom_slope ht _ (sq_nonneg ‖g‖)
  have hp := denom_pos t _ (sq_nonneg ‖g‖)
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨(Real.sqrt (denomSq t (‖g‖ ^ 2)))⁻¹, q / denomSq t (‖g‖ ^ 2),
    by positivity, by positivity, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul]
    exact hq1
  intro u
  have h := (hq.sqrt hp.ne').inv hs.ne'
  unfold soft
  rw [radial_deriv (p := fun r => (Real.sqrt (denomSq t r))⁻¹) h,
    smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, Real.sq_sqrt hp.le]
  congr 2
  field_simp

lemma grad_smooth {f : Y d k → ℝ} (h : ∀ m : ℕ, ContDiff ℝ m f) :
    ContDiff ℝ 1 (gradient f) :=
  (InnerProductSpace.toDual ℝ (Y d k)).symm.toContinuousLinearEquiv.contDiff.comp
    ((h 2).fderiv_right (by norm_num))

def tangDiv (U : X d → Y d k) (x : X d) : ℝ :=
  ∑ i, ⟪J d k (std d i), fderiv ℝ U x (std d i)⟫

lemma tangDiv_sum (U : Fin n → X d → Y d k) (h : ∀ i, ContDiff ℝ 1 (U i)) (x : X d) :
    tangDiv (fun y => ∑ i, U i y) x = ∑ i, tangDiv (U i) x := by
  unfold tangDiv
  rw [fderiv_fun_sum (fun i _ => (h i).differentiable one_ne_zero x)]
  simp_rw [sum_apply, inner_sum]
  rw [Finset.sum_comm]

lemma div_soft (hd : 0 < d) (hρ : ρ < 1)
    (bad : ¬ (0 < k ∧ 4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2))
    {f : Y d k → ℝ} (hf : ∀ m : ℕ, ContDiff ℝ m f)
    (hA : ∀ z, ‖fderiv ℝ (gradient f) z - ContinuousLinearMap.id ℝ _‖ ≤ ρ)
    {t : ℝ} (ht : 0 < t) (x : X d) :
    0 ≤ tangDiv (soft t ∘ gradient f ∘ J d k) x := by
  obtain ⟨a, b, ha, hb, hb', he⟩ := soft_deriv ht (gradient f (J d k x))
  apply sharp_trace hd hρ bad _ _ (hA (J d k x)) _ a b ha hb hb'
  intro v
  have hg := ((grad_smooth hf).differentiable one_ne_zero (J d k x)).hasFDerivAt.comp x
    ((J d k).toContinuousLinearMap.hasFDerivAt (x := x))
  have hs := ((soft_smooth ht).differentiable one_ne_zero (gradient f (J d k x))).hasFDerivAt
  have hh := (hs.comp x hg).fderiv
  rw [hh, ContinuousLinearMap.comp_apply, he]
  rfl

lemma compact_div (U : X d → Y d k) (hu : ContDiff ℝ 1 U)
    (hs : HasCompactSupport U) :
    Continuous (tangDiv U) ∧ Integrable (tangDiv U) ∧ (∫ x, tangDiv U x) = 0 := by
  have hc (v : X d) : Continuous (fun x => fderiv ℝ U x v) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi (v : X d) : Integrable (fun x => fderiv ℝ U x v) :=
    (hc v).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v)
  have hz (v : X d) : (∫ x, fderiv ℝ U x v) = 0 := by
    have hh := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := volume) (v := v) (f := fun _ => (1 : ℝ)) (g := U)
      (by simp) (by simpa using hi v)
      (by simpa using (hu.continuous.integrable_of_hasCompactSupport (μ := volume) hs))
      (fun _ _ => differentiableAt_const _) (fun x _ => hu.differentiable one_ne_zero x)
    simpa using hh
  have he (i : Fin d) : Integrable
      (fun x => ⟪J d k (std d i), fderiv ℝ U x (std d i)⟫) :=
    (innerSL ℝ (J d k (std d i))).integrable_comp (hi _)
  unfold tangDiv
  refine ⟨continuous_finsetSum _ (fun i _ => continuous_const.inner (hc _)),
    integrable_finsetSum _ (fun i _ => he i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => he i)]
  apply Finset.sum_eq_zero
  intro i _
  exact ((innerSL ℝ (J d k (std d i))).integral_comp_comm (hi (std d i))).trans
    (by rw [hz, map_zero])

lemma radial_div (U : X d → Y d k) (hu : ContDiff ℝ 1 U) (x : X d)
    {p : ℝ → ℝ} {q : ℝ} (hp : HasDerivAt p q (‖x‖ ^ 2)) :
    tangDiv (fun z => p (‖z‖ ^ 2) • U z) x =
      p (‖x‖ ^ 2) * tangDiv U x + 2 * q * ⟪J d k x, U x⟫ := by
  have h := (hp.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul
    (hu.differentiable one_ne_zero x).hasFDerivAt
  change HasFDerivAt (fun z : X d => p (‖z‖ ^ 2) • U z) _ x at h
  have he : ⟪J d k x, U x⟫ = ∑ i, ⟪x, std d i⟫ * ⟪J d k (std d i), U x⟫ := by
    change ⟪pad k x, U x⟫ = ∑ i, ⟪x, std d i⟫ * ⟪pad k (std d i), U x⟫
    simp_rw [pad_inner, (std d).sum_inner_mul_inner]
  unfold tangDiv
  rw [h.fderiv, he, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [inner_add_right, real_inner_smul_right]
  ring

lemma radial_cutoff {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ → ℝ, ContDiff ℝ 1 p ∧ (∀ r, 0 ≤ p r) ∧
      (∀ r, 1 + δ ≤ r → p r = 0) ∧ (∀ r, deriv p r ≤ 0) ∧
      deriv p 1 < 0 ∧ (∀ r, δ ≤ |r - 1| → deriv p r = 0) := by
  have ht : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hd := ht.differentiable one_ne_zero
  obtain ⟨c, ⟨hc, hc'⟩, he⟩ := exists_hasDerivAt_eq_slope Real.smoothTransition
    (deriv Real.smoothTransition) zero_lt_one ht.continuous.continuousOn
      (fun x _ => (hd x).hasDerivAt)
  simp at he
  let a (r : ℝ) := c + (1 - r) / δ
  let p := Real.smoothTransition ∘ a
  have ha (r : ℝ) : HasDerivAt a (-1 / δ) r := by
    simpa [a] using (((hasDerivAt_id' r).const_sub 1).div_const δ).const_add c
  have hp (r : ℝ) : deriv p r = deriv Real.smoothTransition (a r) * (-1 / δ) :=
    ((hd _).hasDerivAt.comp r (ha r)).deriv
  refine ⟨p, ht.comp (by unfold a; fun_prop), fun _ => Real.smoothTransition.nonneg _,
    ?_, ?_, ?_, ?_⟩
  · intro r hr
    apply Real.smoothTransition.zero_of_nonpos
    have : (1 - r) / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
    unfold a
    linarith
  · intro r
    rw [hp]
    exact mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le)
  · rw [hp, show a 1 = c by simp [a], he]
    simpa using (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hδ)
  · intro r hr
    have hac : Continuous a := by unfold a; fun_prop
    rcases le_abs.mp hr with h|h
    · have h0 : a r < 0 := by
        have : (1 - r) / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by linarith)
        unfold a
        linarith
      have heq : p =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [hac.continuousAt.eventually (gt_mem_nhds h0)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [heq.deriv_eq, deriv_const]
    · have h1 : 1 < a r := by
        have : 1 ≤ (1 - r) / δ := (le_div_iff₀ hδ).mpr (by linarith)
        unfold a
        linarith
      have heq : p =ᶠ[𝓝 r] fun _ => 1 := by
        filter_upwards [hac.continuousAt.eventually (lt_mem_nhds h1)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [heq.deriv_eq, deriv_const]

lemma annulus (U : X d → Y d k) (hu : Continuous U)
    (h : ∀ x : X d, ‖x‖ = 1 → ⟪J d k x, U x⟫ < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X d, |‖x‖ ^ 2 - 1| < δ → ⟪J d k x, U x⟫ < 0 := by
  let K := Metric.closedBall (0 : X d) 2 ∩ {x | 0 ≤ ⟪J d k x, U x⟫}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const ((J d k).continuous.inner hu))
  have hi := (hK.image (show Continuous (fun x => ‖x‖ ^ 2) by fun_prop)).isClosed
  have hn : 1 ∈ ((fun x => ‖x‖ ^ 2) '' K)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact (h x (by dsimp at he; nlinarith [norm_nonneg x])).not_ge hx.2
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hi.isOpen_compl 1 hn
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun x hx => ?_⟩
  by_contra! hh
  rw [lt_min_iff] at hx
  have hxK : x ∈ K := ⟨by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [(abs_lt.mp hx.2).2], hh⟩
  exact hsub (show ‖x‖ ^ 2 ∈ Metric.ball (1 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq]; exact hx.1) ⟨x, hxK, rfl⟩

/-- A field with nonnegative tangential divergence cannot be strictly
inward on the entire sphere. -/
lemma flux_obstruction (hd : 0 < d) (U : X d → Y d k) (hu : ContDiff ℝ 1 U)
    (hdiv : ∀ x, 0 ≤ tangDiv U x) :
    ∃ x : X d, ‖x‖ = 1 ∧ 0 ≤ ⟪J d k x, U x⟫ := by
  by_contra! h
  obtain ⟨δ, hδ, hneg⟩ := annulus U hu.continuous h
  obtain ⟨p, hp, hpos, hout, hdec, hstrict, hoff⟩ := radial_cutoff hδ
  let V := fun x : X d => p (‖x‖ ^ 2) • U x
  have hv : ContDiff ℝ 1 V := (hp.comp (contDiff_id.norm_sq ℝ)).smul hu
  have hs : HasCompactSupport V := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (1 + δ))
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [V, hout _ (show 1 + δ ≤ ‖x‖ ^ 2 by nlinarith)]
  obtain ⟨hc, hi, hz⟩ := compact_div V hv hs
  have eq (x : X d) : tangDiv V x = p (‖x‖ ^ 2) * tangDiv U x +
      2 * deriv p (‖x‖ ^ 2) * ⟪J d k x, U x⟫ :=
    radial_div U hu x (hp.differentiable one_ne_zero _).hasDerivAt
  have hnn : 0 ≤ tangDiv V := by
    intro x
    rw [Pi.zero_apply, eq]
    apply add_nonneg (mul_nonneg (hpos _) (hdiv _))
    rcases lt_or_ge |‖x‖ ^ 2 - 1| δ with hx|hx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hdec _)) (hneg x hx).le
    simp [hoff _ hx]
  let y := std d ⟨0, hd⟩
  have hy : ‖y‖ = 1 := (std d).norm_eq_one _
  have hgt : 0 < tangDiv V y := by
    rw [eq, hy, one_pow]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hpos _) (hdiv _))
      (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hstrict) (h y hy))
  exact (integral_pos_of_integrable_nonneg_nonzero hc hi hnn hgt.ne').ne' hz

lemma flux_limit (hd : 0 < d) (U : ℝ → X d → Y d k)
    (hc : Continuous (fun p : ℝ × X d => U p.1 p.2))
    (hu : ∀ t, 0 < t → ContDiff ℝ 1 (U t))
    (hv : ∀ t, 0 < t → ∀ x, 0 ≤ tangDiv (U t) x) :
    ∃ x : X d, ‖x‖ = 1 ∧ 0 ≤ ⟪J d k x, U 0 x⟫ := by
  by_contra! h
  have ho : IsOpen {p : ℝ × X d | ⟪J d k p.2, U p.1 p.2⟫ < 0} :=
    isOpen_lt (((J d k).continuous.comp continuous_snd).inner hc) continuous_const
  have hsp := isCompact_sphere (0 : X d) 1
  obtain ⟨s, v, hs, _, hs0, hv0, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hsp ho (by
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      change t = 0 at ht
      subst t
      exact h x (by simpa [Metric.mem_sphere] using hx))
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ s :=
    mem_nhdsWithin_of_mem_nhds (hs.mem_nhds (hs0 (Set.mem_singleton 0)))
  obtain ⟨t, hts, ht⟩ := (hh.and self_mem_nhdsWithin).exists
  obtain ⟨x, hx, he⟩ := flux_obstruction hd (U t) (hu t ht) (hv t ht)
  exact he.not_gt (hsub (show (t, x) ∈ s ×ˢ v from
    ⟨hts, hv0 (by simpa [Metric.mem_sphere] using hx)⟩))

theorem obstruction (hd : 0 < d) (hρ : ρ < 1)
    (bad : ¬ (0 < k ∧ 4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2))
    (f : Fin n → Y d k → ℝ) (hf : Admissible ρ f) :
    ∃ x : X d, ‖x‖ = 1 ∧ ⟪pad k x, drift f (pad k x)⟫ ≤ 0 := by
  let G := fun (t : ℝ) (i : Fin n) => soft t ∘ gradient (f i) ∘ J d k
  have hg (t : ℝ) (ht : 0 < t) (i : Fin n) : ContDiff ℝ 1 (G t i) :=
    (soft_smooth ht).comp ((grad_smooth (hf.2.1 i)).comp (J d k).toContinuousLinearMap.contDiff)
  let U := fun t (x : X d) => ∑ i, G t i x
  have hc : Continuous (fun p : ℝ × X d => U p.1 p.2) := by
    unfold U
    apply continuous_finsetSum
    intro i _
    have h' : Continuous (fun p : ℝ × X d => (p.1, gradient (f i) (J d k p.2))) :=
      continuous_fst.prodMk
        ((grad_smooth (hf.2.1 i)).continuous.comp ((J d k).continuous.comp continuous_snd))
    have hh := (soft_cont (d := d) (k := k)).comp h'
    simp only [Function.comp_def] at hh
    simp only [G, Function.comp_apply]
    exact hh
  have hu (t : ℝ) (ht : 0 < t) : ContDiff ℝ 1 (U t) :=
    ContDiff.sum (f := G t) (fun i _ => hg t ht i)
  have hv (t : ℝ) (ht : 0 < t) (x : X d) : 0 ≤ tangDiv (U t) x := by
    unfold U
    rw [tangDiv_sum _ (hg t ht)]
    exact Finset.sum_nonneg (fun i _ =>
      div_soft hd hρ bad (hf.2.1 i) (hf.2.2.2 i) ht x)
  obtain ⟨x, hx, he⟩ := flux_limit hd U hc hu hv
  refine ⟨x, hx, ?_⟩
  simp only [U, G, Function.comp_apply, soft_zero] at he
  rw [drift, inner_neg_right, real_inner_smul_right]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) he)

/-! ### Quadratic losses and the symmetry of the coordinate plane -/

def plane (d k : ℕ) : Submodule ℝ (Y d k) :=
  LinearMap.range (J d k).toLinearMap

def S (d k : ℕ) : Y d k ≃ₗᵢ[ℝ] Y d k := (plane d k).reflection

@[simp] lemma S_S (z : Y d k) : S d k (S d k z) = z :=
  (plane d k).reflection_reflection z

@[simp] lemma S_pad (x : X d) : S d k (pad k x) = pad k x :=
  (plane d k).reflection_mem_subspace_eq_self ⟨x, rfl⟩

lemma S_normal (w : Y d k) (hw : ∀ i : Fin d, w (.inl i) = 0) :
    S d k w = -w := by
  apply Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨x, rfl⟩
  change ⟪pad k x, w⟫ = 0
  rw [pad_inner, show P w = 0 by ext i; exact hw i, inner_zero_right]

lemma S_inner (v w : Y d k) : ⟪S d k v, w⟫ = ⟪v, S d k w⟫ := by
  rw [← (S d k).inner_map_map v (S d k w), S_S]

lemma S_fixed (z : Y d k) (h : S d k z = z) : pad k (P z) = z := by
  obtain ⟨x, rfl⟩ := ((plane d k).reflection_eq_self_iff z).mp h
  rfl

lemma S_clip (z : Y d k) : S d k (clip z) = clip (S d k z) := by
  simp [clip]

abbrev EndY (d k : ℕ) := Y d k →L[ℝ] Y d k

def SymmOp (E : EndY d k) : Prop := ∀ z w, ⟪E z, w⟫ = ⟪z, E w⟫

def quad (E : EndY d k) (b z : Y d k) : ℝ :=
  (2 : ℝ)⁻¹ * (‖z‖ ^ 2 + ⟪E z, z⟫) + ⟪b, z⟫

lemma quad_smooth (E : EndY d k) (b : Y d k) (m : ℕ) : ContDiff ℝ m (quad E b) := by
  exact (contDiff_const.mul ((contDiff_id.norm_sq ℝ).add
    (E.contDiff.inner ℝ contDiff_id))).add (contDiff_const.inner ℝ contDiff_id)

lemma quad_gradient {E : EndY d k} (he : SymmOp E) (b z : Y d k) :
    gradient (quad E b) z = z + E z + b := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hi := hasFDerivAt_id (𝕜 := ℝ) z
  have hh := ((hasFDerivAt_const (2 : ℝ)⁻¹ z).mul
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add (E.hasFDerivAt.inner ℝ hi))).add
    ((hasFDerivAt_const b z (𝕜 := ℝ)).inner ℝ hi)
  convert hh using 1 <;> try rfl
  ext w
  simp [fderivInnerCLM_apply, he z w, real_inner_comm (E z) w, he w z]
  ring

lemma quad_hessian {E : EndY d k} (he : SymmOp E) (b z : Y d k) :
    fderiv ℝ (gradient (quad E b)) z = ContinuousLinearMap.id ℝ _ + E := by
  rw [show gradient (quad E b) = fun z => z + E z + b from funext (quad_gradient he b)]
  exact (((hasFDerivAt_id z).add E.hasFDerivAt).add_const b).fderiv

def mirror (E : EndY d k) : EndY d k :=
  (S d k).toLinearIsometry.toContinuousLinearMap.comp (E.comp (S d k).toLinearIsometry.toContinuousLinearMap)

lemma mirror_apply (E : EndY d k) (z : Y d k) :
    mirror E z = S d k (E (S d k z)) := rfl

lemma mirror_bound {E : EndY d k} (h : ‖E‖ ≤ ρ) : ‖mirror E‖ ≤ ρ := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans h) ?_
  intro z
  rw [mirror_apply, LinearIsometryEquiv.norm_map]
  simpa using (E.le_opNorm (S d k z)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))

lemma SymmOp.mirror_op {E : EndY d k} (h : SymmOp E) : SymmOp (mirror E) := by
  intro v w
  rw [mirror_apply, mirror_apply, S_inner, h, ← S_inner v]

lemma SymmOp.neg {E : EndY d k} (h : SymmOp E) : SymmOp (-E) := by
  intro v w
  simp [inner_neg_left, inner_neg_right, h v w]

lemma mirror_quad (E : EndY d k) (b z : Y d k) :
    quad (mirror E) (S d k b) z = quad E b (S d k z) := by
  simp only [quad, mirror_apply, S_inner, LinearIsometryEquiv.norm_map]

lemma mirror_gradient {E : EndY d k} (he : SymmOp E) (b : Y d k) (x : X d) :
    gradient (quad (mirror E) (S d k b)) (pad k x) =
      S d k (gradient (quad E b) (pad k x)) := by
  rw [quad_gradient he.mirror_op, quad_gradient he]
  simp [mirror_apply]

/-- Pair opposite Hessian perturbations and reflect both across the coordinate plane. -/
def four (E : EndY d k) (b c : Y d k) : Fin 4 → Y d k → ℝ :=
  ![quad E b, quad (mirror E) (S d k b), quad (-E) c, quad (mirror (-E)) (S d k c)]

lemma four_total (E : EndY d k) (b c z : Y d k) :
    (∑ i, four E b c i z) = 4 * (‖z‖ ^ 2 / 2) + ⟪b + c, z + S d k z⟫ := by
  rw [Fin.sum_univ_four]
  change quad E b z + quad (mirror E) (S d k b) z + quad (-E) c z +
    quad (mirror (-E)) (S d k c) z = _
  rw [mirror_quad, mirror_quad]
  simp [quad, inner_neg_left, inner_add_left, inner_add_right]
  ring

lemma four_field {E : EndY d k} (he : SymmOp E) (b c : Y d k) (x : X d) :
    drift (four E b c) (pad k x) =
      let u := clip (pad k x + E (pad k x) + b)
      let v := clip (pad k x + (-E) (pad k x) + c);
      -((4 : ℝ)⁻¹ • (u + S d k u + v + S d k v)) := by
  unfold drift
  rw [Fin.sum_univ_four]
  simp only [four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mirror_gradient he, mirror_gradient he.neg, quad_gradient he, quad_gradient he.neg, S_clip]
  norm_num

lemma four_tangent {E : EndY d k} (he : SymmOp E) (b c : Y d k) (x : X d) :
    S d k (drift (four E b c) (pad k x)) = drift (four E b c) (pad k x) := by
  rw [four_field he]
  simp only [map_neg, map_smul, map_add, S_S]
  congr 2
  abel

lemma four_properties {E : EndY d k} (he : SymmOp E) (hE : ‖E‖ ≤ ρ)
    (b c : Y d k) (i : Fin 4) :
    (∀ m : ℕ, ContDiff ℝ m (four E b c i)) ∧
    (∀ z, ‖fderiv ℝ (gradient (four E b c i)) z - ContinuousLinearMap.id ℝ _‖ ≤ ρ) ∧
    (∀ z z', fderiv ℝ (gradient (four E b c i)) z =
      fderiv ℝ (gradient (four E b c i)) z') := by
  have aux (A : EndY d k) (v : Y d k) (h : SymmOp A) (ha : ‖A‖ ≤ ρ) :
      (∀ m : ℕ, ContDiff ℝ m (quad A v)) ∧
      (∀ z, ‖fderiv ℝ (gradient (quad A v)) z - ContinuousLinearMap.id ℝ _‖ ≤ ρ) ∧
      (∀ z z', fderiv ℝ (gradient (quad A v)) z =
        fderiv ℝ (gradient (quad A v)) z') := by
    exact ⟨quad_smooth A v, fun z => by rw [quad_hessian h, add_sub_cancel_left]; exact ha,
      fun z z' => by rw [quad_hessian h, quad_hessian h]⟩
  have hn : ‖-E‖ ≤ ρ := by rwa [norm_neg]
  fin_cases i
  · exact aux _ b he hE
  · exact aux _ (S d k b) he.mirror_op (mirror_bound hE)
  · exact aux _ c he.neg hn
  · exact aux _ (S d k c) he.neg.mirror_op (mirror_bound hn)

theorem four_admissible {E : EndY d k} (he : SymmOp E) (hE : ‖E‖ ≤ ρ)
    (b c : Y d k) (hbc : S d k (b + c) = -(b + c)) :
    Admissible ρ (four E b c) ∧ QuadraticFamily (four E b c) := by
  refine ⟨⟨by decide, fun i => (four_properties he hE b c i).1, ?_,
    fun i => (four_properties he hE b c i).2.1⟩,
    fun i => (four_properties he hE b c i).2.2⟩
  intro z
  rw [four_total, inner_add_right, ← S_inner, hbc, inner_neg_left]
  norm_num

lemma large_bias (E : EndY d k) (b : Y d k) (hb : 2 + ‖E‖ < ‖b‖)
    (x : X d) (hx : ‖x‖ ≤ 1) : 1 < ‖pad k x + E (pad k x) + b‖ := by
  have hx' : ‖pad k x‖ ≤ 1 := ((J d k).norm_map x).le.trans hx
  have h1 : ‖E (pad k x)‖ ≤ ‖E‖ := (E.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx')
  have h2 := norm_add_le (pad k x) (E (pad k x))
  have h3 := norm_sub_le (pad k x + E (pad k x) + b) (pad k x + E (pad k x))
  rw [add_sub_cancel_left] at h3
  linarith

lemma four_strict {E : EndY d k} (he : SymmOp E) (b c : Y d k)
    (hb : ∀ x : X d, ‖x‖ ≤ 1 → 1 < ‖pad k x + E (pad k x) + b‖)
    (hc : 2 + ‖E‖ < ‖c‖) (i : Fin 4) (x : X d) (hx : ‖x‖ ≤ 1) :
    1 < ‖gradient (four E b c i) (pad k x)‖ := by
  have hc' := large_bias (-E) c (by rwa [norm_neg]) x hx
  fin_cases i
  · change 1 < ‖gradient (quad E b) _‖
    rw [quad_gradient he]
    exact hb x hx
  · change 1 < ‖gradient (quad (mirror E) (S d k b)) _‖
    rw [mirror_gradient he, LinearIsometryEquiv.norm_map, quad_gradient he]
    exact hb x hx
  · change 1 < ‖gradient (quad (-E) c) _‖
    rw [quad_gradient he.neg]
    exact hc'
  · change 1 < ‖gradient (quad (mirror (-E)) (S d k c)) _‖
    rw [mirror_gradient he.neg, LinearIsometryEquiv.norm_map, quad_gradient he.neg]
    exact hc'

lemma normal_unit (hk : 0 < k) (d : ℕ) :
    ∃ h : Y d k, ‖h‖ = 1 ∧ S d k h = -h := by
  let h : Y d k := EuclideanSpace.basisFun _ ℝ (.inr ⟨0, hk⟩)
  refine ⟨h, OrthonormalBasis.norm_eq_one _ _, S_normal _ ?_⟩
  intro i
  simp [h, EuclideanSpace.basisFun_apply]

lemma S_orthogonal {h : Y d k} (hh : S d k h = -h) (x : X d) :
    ⟪pad k x, h⟫ = 0 := by
  have he := S_inner (pad k x) h
  rw [S_pad, hh, inner_neg_right] at he
  linarith

lemma four_large_offset {E : EndY d k} (he : SymmOp E) (hE : ‖E‖ ≤ ρ)
    (b : Y d k) (hb : ∀ x : X d, ‖x‖ ≤ 1 → 1 < ‖pad k x + E (pad k x) + b‖)
    (h : Y d k) (hn : ‖h‖ = 1) (hs : S d k h = -h)
    {R : ℝ} (hR : 2 + ‖E‖ + ‖b‖ < R) :
    let f := four E b (R • h - b)
    Admissible ρ f ∧ QuadraticFamily f ∧
    (∀ i x, ‖x‖ ≤ 1 → 1 < ‖gradient (f i) (pad k x)‖) ∧
    (∀ x, pad k (P (drift f (pad k x))) = drift f (pad k x)) := by
  have hbc : S d k (b + (R • h - b)) = -(b + (R • h - b)) := by
    rw [add_sub_cancel, map_smul, hs, smul_neg]
  have hc : 2 + ‖E‖ < ‖R • h - b‖ := by
    have hi := norm_sub_norm_le (R • h) b
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs] at hi
    linarith [le_abs_self R]
  exact ⟨(four_admissible he hE _ _ hbc).1, (four_admissible he hE _ _ hbc).2,
    four_strict he b _ hb hc, fun x => S_fixed _ (four_tangent he _ _ x)⟩

/-- Each coordinate contributes two four-loss blocks, with opposite
offsets on the first two losses in the two blocks. -/
def blockEquiv (d : ℕ) : Fin (8 * d) ≃ Fin d × Fin 2 × Fin 4 :=
  Fintype.equivOfCardEq (by simp; omega)

def signOffset (b : Y d k) (j : Fin 2) : Y d k := ![b, -b] j

def blocks (E : Fin d → EndY d k) (b : Fin d → Y d k) (c : Y d k)
    (i : Fin (8 * d)) : Y d k → ℝ :=
  let p := blockEquiv d i
  four (E p.1) (signOffset (b p.1) p.2.1) c p.2.2

lemma sum_blocks {G : Type*} [AddCommMonoid G]
    (E : Fin d → EndY d k) (b : Fin d → Y d k) (c : Y d k)
    (g : (Y d k → ℝ) → G) :
    (∑ i, g (blocks E b c i)) =
      ∑ j, ∑ u : Fin 2, ∑ v, g (four (E j) (signOffset (b j) u) c v) := by
  unfold blocks
  rw [(blockEquiv d).sum_comp (fun p => g (four (E p.1) (signOffset (b p.1) p.2.1) c p.2.2))]
  simp_rw [Fintype.sum_prod_type]

theorem blocks_admissible (hd : 0 < d)
    (E : Fin d → EndY d k) (b : Fin d → Y d k) (c : Y d k)
    (he : ∀ i, SymmOp (E i)) (hE : ∀ i, ‖E i‖ ≤ ρ) (hc : S d k c = -c) :
    Admissible ρ (blocks E b c) ∧ QuadraticFamily (blocks E b c) := by
  have aux (i : Fin (8 * d)) := four_properties (he (blockEquiv d i).1)
    (hE (blockEquiv d i).1) (signOffset (b (blockEquiv d i).1) (blockEquiv d i).2.1)
    c (blockEquiv d i).2.2
  refine ⟨⟨by omega, fun i => (aux i).1, ?_, fun i => (aux i).2.1⟩, fun i => (aux i).2.2⟩
  intro z
  have hh : ⟪c, z + S d k z⟫ = 0 := by
    rw [inner_add_right, ← S_inner, hc, inner_neg_left, add_neg_cancel]
  rw [sum_blocks E b c (fun f => f z)]
  simp only [four_total, Fin.sum_univ_two, signOffset, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_add_left, inner_neg_left, hh, add_zero]
  simp [Finset.sum_add_distrib]
  ring

lemma blocks_tangent (E : Fin d → EndY d k) (b : Fin d → Y d k) (c : Y d k)
    (he : ∀ i, SymmOp (E i)) (x : X d) :
    S d k (drift (blocks E b c) (pad k x)) = drift (blocks E b c) (pad k x) := by
  have aux (j : Fin d) (u : Fin 2) :
      S d k (∑ v, clip (gradient (four (E j) (signOffset (b j) u) c v) (pad k x))) =
        ∑ v, clip (gradient (four (E j) (signOffset (b j) u) c v) (pad k x)) := by
    have h := four_tangent (he j) (signOffset (b j) u) c x
    rw [drift, map_neg, map_smul, neg_inj] at h
    exact (smul_right_inj (by norm_num : ((↑(4 : ℕ) : ℝ)⁻¹) ≠ 0)).mp h
  rw [drift, sum_blocks E b c (fun f => clip (gradient f (pad k x))), map_neg, map_smul]
  congr 2
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum]
  exact Finset.sum_congr rfl (fun u _ => aux j u)

lemma blocks_strict (E : Fin d → EndY d k) (b : Fin d → Y d k) (c : Y d k)
    (he : ∀ i, SymmOp (E i))
    (hb : ∀ i, 2 + ‖E i‖ < ‖b i‖) (hc : ∀ i, 2 + ‖E i‖ < ‖c‖)
    (i : Fin (8 * d)) (x : X d) (hx : ‖x‖ ≤ 1) :
    1 < ‖gradient (blocks E b c i) (pad k x)‖ := by
  have h (j : Fin d) (u : Fin 2) : 2 + ‖E j‖ < ‖signOffset (b j) u‖ := by
    fin_cases u <;> simpa [signOffset] using hb j
  let p := blockEquiv d i
  exact four_strict (he p.1) _ _ (large_bias _ _ (h p.1 p.2.1)) (hc p.1) p.2.2 x hx

/-! ### Choosing the curvatures and offsets -/

structure Tuning (d : ℕ) (ρ : ℝ) where
  a : ℝ
  s : ℝ
  t : ℝ
  L : ℝ
  ha : 0 < a
  slack : a < ρ
  ha1 : a < 1
  hs : 0 < s
  hs1 : s < 1
  ht : 0 < t
  hL : 0 < L
  half : s = a / 2
  unit : t ^ 2 + s ^ 2 = 1
  balance : (d : ℝ) * (1 - a) + (a * (1 - s) - t ^ 2) +
    L⁻¹ * ((d : ℝ) * (1 + a) - a * (1 - s)) = 0

theorem tuning_exists (hd : 0 < d) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h : 4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2) : Nonempty (Tuning d ρ) := by
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hρ : 0 < ρ := by
    have : 0 ≤ ((d : ℝ) - 1) * (1 - ρ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have ho : IsOpen {r : ℝ | 0 < r ∧ 4 * ((d : ℝ) - 1) * (1 - r) < r ^ 2} :=
    (isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt (f := fun r : ℝ => 4 * ((d : ℝ) - 1) * (1 - r))
        (g := fun r => r ^ 2) (by fun_prop) (by fun_prop))
  have hh : ∀ᶠ r in 𝓝[<] ρ, 0 < r ∧ 4 * ((d : ℝ) - 1) * (1 - r) < r ^ 2 :=
    mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ⟨hρ, h⟩)
  obtain ⟨a, ⟨ha, hneg⟩, hal⟩ := (hh.and self_mem_nhdsWithin).exists
  change a < ρ at hal
  let s := a / 2
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s < 1 := by unfold s; linarith
  let t := Real.sqrt (1 - s ^ 2)
  have ht : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
  have he : t ^ 2 + s ^ 2 = 1 := by
    rw [show t ^ 2 = 1 - s ^ 2 from Real.sq_sqrt (by nlinarith)]
    ring
  let D := t ^ 2 - a * (1 - s) - (d : ℝ) * (1 - a)
  let B := (d : ℝ) * (1 + a) - a * (1 - s)
  have hD : 0 < D := by unfold D; unfold s at *; nlinarith
  have hB : 0 < B := by unfold B; nlinarith
  refine ⟨⟨a, s, t, B / D, ha, hal, hal.trans hρ₁, hs, hs1, ht, by positivity, rfl, he, ?_⟩⟩
  rw [show (d : ℝ) * (1 - a) + (a * (1 - s) - t ^ 2) = -D by unfold D; ring]
  change -D + (B / D)⁻¹ * B = 0
  field_simp
  ring

def tilt (p : Tuning d ρ) (e h : Y d k) : EndY d k :=
  p.a • (Submodule.reflection (ℝ ∙ ((1 - p.s) • e + p.t • h))).toLinearIsometry.toContinuousLinearMap

def offset (p : Tuning d ρ) (e h : Y d k) : Y d k :=
  p.t • e + p.s • h

lemma tilt_bound (p : Tuning d ρ) (e h : Y d k) : ‖tilt p e h‖ ≤ p.a := by
  refine ContinuousLinearMap.opNorm_le_bound _ p.ha.le (fun z => ?_)
  simp [tilt, norm_smul, abs_of_pos p.ha]

lemma tilt_symm (p : Tuning d ρ) (e h : Y d k) : SymmOp (tilt p e h) := by
  let K := ℝ ∙ ((1 - p.s) • e + p.t • h)
  intro v w
  change ⟪p.a • K.reflection v, w⟫ = ⟪v, p.a • K.reflection w⟫
  rw [real_inner_smul_left, real_inner_smul_right,
    ← K.reflection.inner_map_map v (K.reflection w), K.reflection_reflection]

lemma two_axis_norm {e h : Y d k} (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (u v : ℝ) : ‖u • e + v • h‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, ho]
  simp [norm_smul, he, hh]

lemma offset_norm (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0) :
    ‖offset p e h‖ = 1 := by
  have heq : ‖offset p e h‖ ^ 2 = 1 := (two_axis_norm he hh ho p.t p.s).trans p.unit
  nlinarith [norm_nonneg (offset p e h)]

lemma tilt_tangent (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (v : Y d k) (hv : ⟪h, v⟫ = 0) :
    tilt p e h v = p.a • (⟪e, v⟫ • ((1 - p.s) • e + p.t • h) - v) := by
  let u := (1 - p.s) • e + p.t • h
  have hu : ‖u‖ ^ 2 = 2 * (1 - p.s) := by
    unfold u
    rw [two_axis_norm he hh ho]
    linarith [p.unit]
  have hi : ⟪u, v⟫ = (1 - p.s) * ⟪e, v⟫ := by
    simp [u, inner_add_left, real_inner_smul_left, hv]
  change p.a • (Submodule.reflection (ℝ ∙ u) v) = p.a • (⟪e, v⟫ • u - v)
  rw [Submodule.reflection_singleton_apply, hi, RCLike.ofReal_real_eq_id, id_eq,
    hu, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h0 := sub_pos.mpr p.hs1
  congr 3
  push_cast
  field_simp

lemma tilt_normal (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (v : Y d k) (hv : ⟪e, v⟫ = 0) :
    ⟪v, tilt p e h v⟫ = p.a * ((1 + p.s) * ⟪h, v⟫ ^ 2 - ‖v‖ ^ 2) := by
  let u := (1 - p.s) • e + p.t • h
  have hu : ‖u‖ ^ 2 = 2 * (1 - p.s) := by
    unfold u
    rw [two_axis_norm he hh ho]
    linarith [p.unit]
  have hi : ⟪u, v⟫ = p.t * ⟪h, v⟫ := by
    simp [u, inner_add_left, real_inner_smul_left, hv]
  change ⟪v, p.a • (Submodule.reflection (ℝ ∙ u) v)⟫ = _
  rw [Submodule.reflection_singleton_apply, ← Nat.cast_smul_eq_nsmul ℝ,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm u v, hi, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq, hu]
  have h0 := sub_pos.mpr p.hs1
  push_cast
  field_simp
  ring_nf
  nlinarith only [congrArg (fun x => p.a * ⟪h, v⟫ ^ 2 * x) p.unit]

lemma tilt_offset (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0) :
    tilt p e h (offset p e h) = p.a • h := by
  let u := (1 - p.s) • e + p.t • h
  have hu : ‖u‖ ^ 2 = 2 * (1 - p.s) := by
    unfold u
    rw [two_axis_norm he hh ho]
    linarith [p.unit]
  have hi : ⟪u, offset p e h⟫ = p.t := by
    have oh : ⟪h, e⟫ = 0 := by rw [real_inner_comm, ho]
    simp [u, offset, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he, hh, ho, oh]
    ring
  change p.a • (Submodule.reflection (ℝ ∙ u) (offset p e h)) = _
  rw [Submodule.reflection_singleton_apply, hi, RCLike.ofReal_real_eq_id, id_eq, hu,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have h0 := sub_pos.mpr p.hs1
  have ha : (↑(2 : ℕ) : ℝ) * (p.t / (2 * (1 - p.s))) * (1 - p.s) = p.t := by
    push_cast
    field_simp
  have hb : (↑(2 : ℕ) : ℝ) * (p.t / (2 * (1 - p.s))) * p.t = 1 + p.s := by
    push_cast
    field_simp
    nlinarith [p.unit]
  unfold u offset
  rw [smul_add, smul_smul, ha, smul_smul, hb, add_smul, one_smul]
  abel_nf

lemma tilt_h (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0) :
    tilt p e h h = p.a • offset p e h := by
  let K := ℝ ∙ ((1 - p.s) • e + p.t • h)
  have hi : p.a • (K.reflection (offset p e h)) = p.a • h := tilt_offset p he hh ho
  have hj := congrArg K.reflection hi
  rw [map_smul, K.reflection_reflection, map_smul] at hj
  exact hj.symm

def direction (g : Y d k) := ‖g‖⁻¹ • g

lemma direction_smooth {g : Y d k} (hg : g ≠ 0) (m : WithTop ℕ∞) :
    ContDiffAt ℝ m direction g := by
  unfold direction
  exact ((contDiffAt_id.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg)).smul contDiffAt_id

lemma direction_deriv {g : Y d k} (hg : g ≠ 0) (v : Y d k) :
    fderiv ℝ direction g v = ‖g‖⁻¹ • v - (⟪g, v⟫ / ‖g‖ ^ 3) • g := by
  have h0 := norm_pos_iff.mpr hg
  have hp := ((hasDerivAt_id' (‖g‖ ^ 2)).sqrt (by positivity)).inv
    (by simp [Real.sqrt_sq (norm_nonneg g), h0.ne'])
  have he : direction (d := d) (k := k) =
      fun z => (Real.sqrt (‖z‖ ^ 2))⁻¹ • z := by
    funext z
    simp [direction, Real.sqrt_sq (norm_nonneg z)]
  rw [he, radial_deriv (p := fun r => (Real.sqrt r)⁻¹) hp, Real.sqrt_sq (norm_nonneg g),
    sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

lemma direction_unit {g : Y d k} (hg : ‖g‖ = 1) (v : Y d k) :
    fderiv ℝ direction g v = v - ⟪g, v⟫ • g := by
  have hn := norm_ne_zero_iff.mp (by rw [hg]; norm_num : ‖g‖ ≠ 0)
  simp [direction_deriv hn, hg]

lemma direction_scaled {g : Y d k} (hg : ‖g‖ = 1) {L : ℝ} (hL : 0 < L) (v : Y d k) :
    fderiv ℝ direction (L • g) v = L⁻¹ • (v - ⟪g, v⟫ • g) := by
  have hn := norm_ne_zero_iff.mp (by rw [hg]; norm_num : ‖g‖ ≠ 0)
  rw [direction_deriv (smul_ne_zero hL.ne' hn), norm_smul, Real.norm_eq_abs,
    abs_of_pos hL, hg, mul_one, real_inner_smul_left, smul_sub, smul_smul, smul_smul]
  congr 2
  field_simp

lemma tangent_first (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (v w : Y d k) (hv : ⟪h, v⟫ = 0) (hw : ⟪w, h⟫ = 0) :
    ⟪w, fderiv ℝ direction (offset p e h) (v + tilt p e h v)⟫ =
      (1 - p.a) * ⟪w, v⟫ + (p.a * (1 - p.s) - p.t ^ 2) * ⟪w, e⟫ * ⟪e, v⟫ := by
  rw [direction_unit (offset_norm p he hh ho), inner_add_right (x := offset p e h),
    ← tilt_symm p e h, tilt_offset p he hh ho, real_inner_smul_left, hv,
    tilt_tangent p he hh ho v hv]
  simp only [offset, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hv, hw]
  ring

lemma tangent_second (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (v w : Y d k) (hv : ⟪h, v⟫ = 0) (hw : ⟪w, h⟫ = 0) :
    ⟪w, fderiv ℝ direction (p.L • h) (v - tilt p e h v)⟫ =
      p.L⁻¹ * ((1 + p.a) * ⟪w, v⟫ - p.a * (1 - p.s) * ⟪w, e⟫ * ⟪e, v⟫) := by
  rw [direction_scaled hh p.hL, tilt_tangent p he hh ho v hv]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hw]
  ring

lemma control_first (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (w : Y d k) (hw : ⟪w, h⟫ = 0) :
    ⟪w, fderiv ℝ direction (offset p e h) h⟫ = -(p.s * p.t) * ⟪w, e⟫ := by
  rw [direction_unit (offset_norm p he hh ho)]
  simp only [offset, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hh, ho, hw]
  ring

lemma normal_first (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (v : Y d k) (hv : ⟪e, v⟫ = 0) :
    (1 - p.a) * ‖v‖ ^ 2 ≤
      ⟪v, fderiv ℝ direction (offset p e h) (v + tilt p e h v)⟫ := by
  rw [direction_unit (offset_norm p he hh ho), inner_add_right (x := offset p e h),
    ← tilt_symm p e h, tilt_offset p he hh ho, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, tilt_normal p he hh ho v hv,
    real_inner_comm (offset p e h) v]
  have hi : ⟪offset p e h, v⟫ = p.s * ⟪h, v⟫ := by
    simp [offset, inner_add_left, real_inner_smul_left, hv]
  rw [hi, real_inner_smul_left]
  have hpos : 0 ≤ p.a - p.s ^ 2 := by rw [p.half]; nlinarith [p.ha, p.ha1]
  linarith only [mul_nonneg hpos (sq_nonneg ⟪h, v⟫)]

lemma normal_second (p : Tuning d ρ) {e h : Y d k}
    (he : ‖e‖ = 1) (hh : ‖h‖ = 1) (ho : ⟪e, h⟫ = 0)
    (v : Y d k) (hv : ⟪e, v⟫ = 0) :
    0 ≤ ⟪v, fderiv ℝ direction (p.L • h) (v - tilt p e h v)⟫ := by
  rw [direction_scaled hh p.hL, real_inner_smul_right]
  apply mul_nonneg (inv_nonneg.mpr p.hL.le)
  rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    inner_sub_right, ← tilt_symm p e h h, tilt_h p he hh ho, tilt_normal p he hh ho v hv,
    real_inner_comm h v, real_inner_smul_left]
  have hi : ⟪offset p e h, v⟫ = p.s * ⟪h, v⟫ := by
    simp [offset, inner_add_left, real_inner_smul_left, hv]
  rw [hi]
  have hsq : ⟪h, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    have hi := abs_real_inner_le_norm h v
    rw [hh, one_mul] at hi
    simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  linarith only [mul_nonneg (show 0 ≤ 1 + p.a by linarith [p.ha]) (sub_nonneg.mpr hsq)]

def axis (k : ℕ) (i : Fin d) : Y d k := J d k (std d i)

@[simp] lemma axis_norm (i : Fin d) : ‖axis k i‖ = 1 := by
  simp [axis]

lemma axis_orthogonal {h : Y d k} (hs : S d k h = -h) (i : Fin d) :
    ⟪axis k i, h⟫ = 0 := S_orthogonal hs _

lemma frame (x y : X d) :
    ∑ i, ⟪pad k x, axis k i⟫ * ⟪axis k i, pad k y⟫ = ⟪pad k x, pad k y⟫ := by
  change ∑ i, ⟪J d k x, J d k (std d i)⟫ * ⟪J d k (std d i), J d k y⟫ =
    ⟪J d k x, J d k y⟫
  simp_rw [LinearIsometry.inner_map_map, (std d).sum_inner_mul_inner]

lemma tangent_balance (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (x y : X d) :
    (∑ i : Fin d,
      (⟪pad k x, fderiv ℝ direction (offset p (axis k i) h)
        (pad k y + tilt p (axis k i) h (pad k y))⟫ +
       ⟪pad k x, fderiv ℝ direction (p.L • h)
        (pad k y - tilt p (axis k i) h (pad k y))⟫)) = 0 := by
  have hy : ⟪h, pad k y⟫ = 0 := by rw [real_inner_comm, S_orthogonal hs]
  have hn (i : Fin d) := tangent_first p (axis_norm i) hh (axis_orthogonal hs i)
    (pad k y) (pad k x) hy (S_orthogonal hs x)
  have hm (i : Fin d) := tangent_second p (axis_norm i) hh (axis_orthogonal hs i)
    (pad k y) (pad k x) hy (S_orthogonal hs x)
  simp only [hn, hm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [mul_assoc, ← Finset.mul_sum, frame, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith only [congrArg (fun a => a * ⟪pad k x, pad k y⟫) p.balance]

lemma control_balance (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (x y : X d) :
    (∑ i : Fin d, ⟪std d i, y⟫ *
      ⟪pad k x, fderiv ℝ direction (offset p (axis k i) h) h⟫) =
      -(p.s * p.t) * ⟪x, y⟫ := by
  have hn (i : Fin d) := control_first p (axis_norm i) hh (axis_orthogonal hs i)
    (pad k x) (S_orthogonal hs x)
  simp_rw [hn, axis, show pad k x = J d k x from rfl, LinearIsometry.inner_map_map]
  rw [← (std d).sum_inner_mul_inner x y, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma normal_balance (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (v : Y d k) (hv : ∀ i : Fin d, v (.inl i) = 0) :
    (d : ℝ) * ((1 - p.a) * ‖v‖ ^ 2) ≤
      ∑ i : Fin d,
        (⟪v, fderiv ℝ direction (offset p (axis k i) h) (v + tilt p (axis k i) h v)⟫ +
         ⟪v, fderiv ℝ direction (p.L • h) (v - tilt p (axis k i) h v)⟫) := by
  rw [show (d : ℝ) * ((1 - p.a) * ‖v‖ ^ 2) =
    ∑ _i : Fin d, (1 - p.a) * ‖v‖ ^ 2 by simp]
  apply Finset.sum_le_sum
  intro i _
  have h0 : ⟪axis k i, v⟫ = 0 := axis_orthogonal (S_normal v hv) _
  exact le_add_of_le_of_nonneg (normal_first p (axis_norm i) hh (axis_orthogonal hs i) v h0)
    (normal_second p (axis_norm i) hh (axis_orthogonal hs i) v h0)

def proj (d k : ℕ) : Y d k →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap
    { toFun := P
      map_add' := by intro x y; rfl
      map_smul' := by intro a x; rfl }

lemma proj_inner (x : X d) (y : Y d k) : ⟪x, proj d k y⟫ = ⟪pad k x, y⟫ :=
  (pad_inner x y).symm

abbrev Input (d k : ℕ) := Y d k × X d

def argPlus (E : EndY d k) (b h : Y d k) (i : Fin d) (z : Input d k) :=
  b + (z.1 + E z.1 + ⟪std d i, z.2⟫ • h)

def argPlain (E : EndY d k) (b : Y d k) (z : Input d k) :=
  b + (z.1 + E z.1)

def branch (E : EndY d k) (b c h : Y d k) (i : Fin d) (z : Input d k) :=
  direction (argPlus E b h i z) + direction (argPlain E (-b) z) +
    (2 : ℝ) • direction (argPlain (-E) c z)

lemma args_zero (E : EndY d k) (b h : Y d k) (i : Fin d) :
    argPlus E b h i 0 = b ∧ argPlain E b 0 = b := by simp [argPlus, argPlain]

lemma branch_smooth (E : EndY d k) {b c : Y d k} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Y d k) (i : Fin d) (m : WithTop ℕ∞) : ContDiffAt ℝ m (branch E b c h i) 0 := by
  have h1 : ContDiff ℝ m (argPlus E b h i) :=
    contDiff_const.add ((contDiff_fst.add (E.contDiff.comp contDiff_fst)).add
      ((contDiff_const.inner ℝ contDiff_snd).smul contDiff_const))
  have h2 (F : EndY d k) (v : Y d k) : ContDiff ℝ m (argPlain F v) :=
    contDiff_const.add (contDiff_fst.add (F.contDiff.comp contDiff_fst))
  have hp : argPlus E b h i 0 ≠ 0 := by simpa [argPlus] using hb
  have hn : argPlain E (-b) 0 ≠ 0 := by simpa [argPlain] using hb
  have hm : argPlain (-E) c 0 ≠ 0 := by simpa [argPlain] using hc
  exact (((direction_smooth hp m).comp 0 h1.contDiffAt).add
    ((direction_smooth hn m).comp 0 (h2 _ _).contDiffAt)).add
    (((direction_smooth hm m).comp 0 (h2 _ _).contDiffAt).const_smul (2 : ℝ))

lemma direction_neg {b : Y d k} (hb : b ≠ 0) (v : Y d k) :
    fderiv ℝ direction (-b) v = fderiv ℝ direction b v := by
  rw [direction_deriv (neg_ne_zero.mpr hb), direction_deriv hb, norm_neg, inner_neg_left,
    neg_div, neg_smul, smul_neg, neg_neg]

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
lemma branch_deriv (E : EndY d k) {b c : Y d k} (hb : b ≠ 0) (hc : c ≠ 0)
    (h : Y d k) (i : Fin d) (z : Input d k) :
    fderiv ℝ (branch E b c h i) 0 z =
      (2 : ℝ) • (fderiv ℝ direction b (z.1 + E z.1) +
        fderiv ℝ direction c (z.1 - E z.1)) +
      ⟪std d i, z.2⟫ • fderiv ℝ direction b h := by
  let F := ContinuousLinearMap.fst ℝ (Y d k) (X d)
  let G := ContinuousLinearMap.snd ℝ (Y d k) (X d)
  let A := F + E.comp F
  let B := F + (-E).comp F
  let C := ((innerSL ℝ (std d i)).comp G).smulRight h
  have aux (v : Y d k) (hv : v ≠ 0) (L : Input d k →L[ℝ] Y d k) :
      HasFDerivAt (fun x => direction (v + L x)) ((fderiv ℝ direction v).comp L) 0 := by
    have h1 := ((direction_smooth hv 1).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt direction (fderiv ℝ direction v) (v + L 0) := by simpa using h1
    exact h2.comp 0 (L.hasFDerivAt.const_add v)
  have hd := ((aux b hb (A + C)).fun_add (aux (-b) (neg_ne_zero.mpr hb) A)).fun_add
    ((aux c hc B).const_smul (2 : ℝ))
  change HasFDerivAt (branch E b c h i) _ 0 at hd
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, direction_neg hb]
  change fderiv ℝ direction b ((z.1 + E z.1) + ⟪std d i, z.2⟫ • h) +
    fderiv ℝ direction b (z.1 + E z.1) +
      (2 : ℝ) • fderiv ℝ direction c (z.1 + -(E z.1)) = _
  rw [map_add, map_smul, sub_eq_add_neg, smul_add, two_smul, two_smul]
  abel

/-- The sum before reflection and averaging. -/
def response (p : Tuning d ρ) (h : Y d k) (z : Input d k) : Y d k :=
  ∑ i : Fin d, branch (tilt p (axis k i) h) (offset p (axis k i) h) (p.L • h) h i z

lemma offsets_ne (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (i : Fin d) : offset p (axis k i) h ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [offset_norm p (axis_norm i) hh (axis_orthogonal hs i)]
  norm_num

lemma comp_ne (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) : p.L • h ≠ 0 :=
  smul_ne_zero p.hL.ne' (norm_ne_zero_iff.mp (by rw [hh]; norm_num))

lemma response_smooth (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (m : WithTop ℕ∞) : ContDiffAt ℝ m (response p h) 0 := by
  unfold response
  apply ContDiffAt.sum
  exact fun i _ => branch_smooth _ (offsets_ne p hh hs i) (comp_ne p hh) h i m

lemma response_deriv (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (z : Input d k) (w : Y d k) :
    ⟪w, fderiv ℝ (response p h) 0 z⟫ =
      2 * (∑ i : Fin d,
        (⟪w, fderiv ℝ direction (offset p (axis k i) h) (z.1 + tilt p (axis k i) h z.1)⟫ +
        ⟪w, fderiv ℝ direction (p.L • h) (z.1 - tilt p (axis k i) h z.1)⟫)) +
      ∑ i : Fin d, ⟪std d i, z.2⟫ * ⟪w, fderiv ℝ direction (offset p (axis k i) h) h⟫ := by
  unfold response
  rw [fderiv_fun_sum (fun i _ => (branch_smooth (tilt p (axis k i) h) (offsets_ne p hh hs i)
      (comp_ne p hh) h i 1).differentiableAt one_ne_zero),
    sum_apply, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [branch_deriv _ (offsets_ne p hh hs i) (comp_ne p hh), inner_add_right,
    real_inner_smul_right, real_inner_smul_right, inner_add_right]

lemma response_normal (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (v : Y d k) (hv : ∀ i : Fin d, v (.inl i) = 0) :
    2 * ((d : ℝ) * ((1 - p.a) * ‖v‖ ^ 2)) ≤
      ⟪v, fderiv ℝ (response p h) 0 (v, 0)⟫ := by
  rw [response_deriv p hh hs]
  simpa using mul_le_mul_of_nonneg_left (normal_balance p hh hs v hv) (by norm_num : (0 : ℝ) ≤ 2)

lemma response_projection (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (x y : X d) :
    proj d k (fderiv ℝ (response p h) 0 (pad k x, y)) = (-(p.s * p.t)) • y := by
  apply ext_inner_left ℝ
  intro w
  rw [proj_inner, response_deriv p hh hs, real_inner_smul_right]
  simp only [tangent_balance p hh hs, control_balance p hh hs, mul_zero, zero_add]

lemma response_origin (p : Tuning d ρ) {h : Y d k} (hs : S d k h = -h) :
    proj d k (response p h 0) = 0 := by
  apply ext_inner_left ℝ
  intro w
  rw [proj_inner, response, inner_sum, inner_zero_right]
  apply Finset.sum_eq_zero
  intro i _
  simp [branch, argPlus, argPlain, direction, real_inner_smul_right, S_orthogonal hs w]

abbrev XX (d : ℕ) := X d × X d

def insertPlane (d k : ℕ) : XX d →L[ℝ] Input d k :=
  ((J d k).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (X d) (X d))).prod
    (ContinuousLinearMap.snd ℝ (X d) (X d))

/-- A change of coordinates for the balanced response. The control variable
is the second coordinate, scaled so the derivative at zero is the identity. -/
def chart (p : Tuning d ρ) (h : Y d k) (z : XX d) : XX d :=
  (z.1, (-(p.s * p.t))⁻¹ • proj d k (response p h (insertPlane d k z)))

lemma chart_origin (p : Tuning d ρ) {h : Y d k} (hs : S d k h = -h) : chart p h 0 = 0 := by
  simp [chart, response_origin p hs]

lemma chart_smooth (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h) :
    ContDiffAt ℝ ⊤ (chart p h) 0 := by
  have hu : ContDiffAt ℝ ⊤ (response p h) (insertPlane d k 0) := by
    rw [map_zero]
    exact response_smooth p hh hs _
  exact contDiffAt_fst.prodMk ((((proj d k).contDiff.contDiffAt).comp 0
    (hu.comp 0 (insertPlane d k).contDiff.contDiffAt)).const_smul _)

lemma chart_deriv (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h) :
    HasFDerivAt (chart p h) (ContinuousLinearMap.id ℝ _) 0 := by
  have hu : HasFDerivAt (response p h) (fderiv ℝ (response p h) 0) (insertPlane d k 0) := by
    rw [map_zero]
    exact ((response_smooth p hh hs 1).differentiableAt one_ne_zero).hasFDerivAt
  have hv := ((proj d k).hasFDerivAt.comp 0
    (hu.comp 0 (insertPlane d k).hasFDerivAt)).const_smul (-(p.s * p.t))⁻¹
  have hf := ((ContinuousLinearMap.fst ℝ (X d) (X d)).hasFDerivAt).prodMk hv
  change HasFDerivAt (chart p h) _ 0 at hf
  have he : fderiv ℝ (chart p h) 0 = ContinuousLinearMap.id ℝ _ := by
    rw [hf.fderiv]
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    change (-(p.s * p.t))⁻¹ • proj d k
      (fderiv ℝ (response p h) 0 (pad k z.1, z.2)) = z.2
    rw [response_projection p hh hs, inv_smul_smul₀ (neg_ne_zero.mpr (mul_pos p.hs p.ht).ne')]
  rw [← he]
  exact hf.differentiableAt.hasFDerivAt

lemma inverse_at_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} (hf : ContDiffAt ℝ ⊤ f 0) (h0 : f 0 = 0)
    (hd : HasFDerivAt f (ContinuousLinearMap.id ℝ _) 0) :
    ∃ g : E → E, g 0 = 0 ∧ HasFDerivAt g (ContinuousLinearMap.id ℝ _) 0 ∧
      ContDiffAt ℝ ⊤ g 0 ∧ ∀ᶠ z in 𝓝 0, f (g z) = z := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have he : HasFDerivAt f (I : E →L[ℝ] E) 0 := hd
  have hn : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have h := hf.hasStrictFDerivAt' he hn
  let g := hf.localInverse he hn
  have ha : g (f 0) = 0 := hf.localInverse_apply_image he hn
  have hb : HasFDerivAt g (ContinuousLinearMap.id ℝ E) (f 0) := h.to_localInverse.hasFDerivAt
  have hc : ContDiffAt ℝ ⊤ g (f 0) := hf.to_localInverse he hn
  have hr : ∀ᶠ z in 𝓝 (f 0), f (g z) = z := h.eventually_right_inverse
  rw [h0] at ha hb hc hr
  exact ⟨g, ha, hb, hc, hr⟩

theorem local_control (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h) :
    ∃ Q : XX d → X d, Q 0 = 0 ∧
      HasFDerivAt Q (ContinuousLinearMap.snd ℝ _ _) 0 ∧
      ContDiffAt ℝ ⊤ Q 0 ∧
      ∀ᶠ z in 𝓝 0, proj d k (response p h (pad k z.1, Q z)) = (-(p.s * p.t)) • z.2 := by
  obtain ⟨g, h0, hd, hc, hi⟩ := inverse_at_id (chart_smooth p hh hs)
    (chart_origin p hs) (chart_deriv p hh hs)
  refine ⟨fun z => (g z).2, by simp [h0], hd.snd, hc.snd, ?_⟩
  filter_upwards [hi] with z hz
  have hy := congrArg Prod.fst hz
  change (g z).1 = z.1 at hy
  have hw := congrArg Prod.snd hz
  change (-(p.s * p.t))⁻¹ • proj d k (response p h (pad k (g z).1, (g z).2)) = z.2 at hw
  rw [hy] at hw
  rw [← hw, smul_inv_smul₀ (neg_ne_zero.mpr (mul_pos p.hs p.ht).ne')]

lemma global_control (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h) :
    ∃ Q : XX d → X d, Q 0 = 0 ∧
      HasFDerivAt Q (ContinuousLinearMap.snd ℝ _ _) 0 ∧
      (∀ m : ℕ, ContDiff ℝ m Q) ∧
      ∀ᶠ z in 𝓝 0, proj d k (response p h (pad k z.1, Q z)) = (-(p.s * p.t)) • z.2 := by
  obtain ⟨Q, h0, hd, hc, he⟩ := local_control p hh hs
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hc.eventually (by simp))
  let χ : ContDiffBump (0 : XX d) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let R (z : XX d) := χ z • z
  have hr (z : XX d) : R z ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, dist_zero_right]
    by_cases hz : ‖z‖ < δ
    · rw [show R z = χ z • z from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) hz
    · have hz' : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hz)
      simpa [R, hz'] using hδ
  have heq : Q ∘ R =ᶠ[𝓝 0] Q := by
    filter_upwards [χ.eventuallyEq_one] with z hz
    simp [R, show χ z = 1 from hz]
  refine ⟨Q ∘ R, heq.eq_of_nhds.trans h0, hd.congr_of_eventuallyEq heq, ?_, ?_⟩
  · intro m
    rw [contDiff_iff_contDiffAt]
    intro z
    have hq : ContDiffAt ℝ ⊤ Q (R z) := hsub (hr z)
    have hR : ContDiff ℝ m R := χ.contDiff.smul contDiff_id
    exact (hq.of_le le_top).comp z hR.contDiffAt
  · filter_upwards [he, heq] with z hz hz'
    rw [hz']
    exact hz

/-! ### Uniform estimates for a correction vanishing to first order -/

section Parameter
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def spatial (f : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E)

structure Flat (f : ℝ × E → F) : Prop where
  smooth : ∀ m : ℕ, ContDiff ℝ m f
  vanish : ∀ x, f (0, x) = 0
  slope : ∀ x, fderiv ℝ f (0, x) (1, 0) = 0

lemma slice_spatial {f : ℝ × E → F} {r : ℝ} {x : E} (hf : DifferentiableAt ℝ f (r,x)) :
    HasFDerivAt (fun z => f (r,z)) (spatial f (r,x)) x :=
  hf.hasFDerivAt.comp x ((hasFDerivAt_const r x).prodMk (hasFDerivAt_id x))

lemma slice_time {f : ℝ × E → F} {r : ℝ} {x : E} (hf : DifferentiableAt ℝ f (r,x)) :
    HasDerivAt (fun t => f (t,x)) (fderiv ℝ f (r,x) (1,0)) r :=
  hf.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r x))

lemma Flat.diff {f : ℝ × E → F} (hf : Flat f) (p : ℝ × E) : DifferentiableAt ℝ f p :=
  (hf.smooth 1).differentiable (by simp) p

lemma Flat.spatial_flat {f : ℝ × E → F} (hf : Flat f) : Flat (spatial f) := by
  constructor
  · intro m
    exact ((hf.smooth (m+1)).fderiv_right (m := m) (by simp)).clm_comp contDiff_const
  · intro x
    have he := (slice_spatial (hf.diff (0,x))).fderiv
    simp_rw [hf.vanish] at he
    exact he.symm.trans (fderiv_const_apply _)
  · intro x
    have hd : DifferentiableAt ℝ (fderiv ℝ f) (0,x) :=
      ((hf.smooth 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _
    have hs : IsSymmSndFDerivAt ℝ f (0,x) :=
      (hf.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)
    have hzero := ((slice_spatial hd).clm_apply (hasFDerivAt_const (1, (0 : E)) x)).fderiv
    simp_rw [hf.slope] at hzero
    have hsp := (hd.hasFDerivAt.clm_comp
      (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ E) (0,x))).fderiv
    unfold spatial
    rw [hsp]
    apply ContinuousLinearMap.ext
    intro v
    have hv := congrArg (fun L : E →L[ℝ] F => L v) hzero
    simp [spatial] at hv
    simp [hs (1, 0) (0, v), hv]

lemma Flat.linear {f : ℝ × E → F} (hf : Flat f) (L : F →L[ℝ] G) : Flat (L ∘ f) where
  smooth m := L.contDiff.comp (hf.smooth m)
  vanish x := by simp [hf.vanish]
  slope x := by
    rw [(L.hasFDerivAt.comp _ (hf.diff (0,x)).hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, hf.slope, map_zero]

lemma Flat.smul {f : ℝ × E → F} (hf : Flat f) {a : ℝ × E → ℝ}
    (ha : ∀ m : ℕ, ContDiff ℝ m a) : Flat (fun p => a p • f p) where
  smooth m := (ha m).smul (hf.smooth m)
  vanish x := by simp [hf.vanish]
  slope x := by
    rw [(((ha 1).differentiable (by simp) (0,x)).hasFDerivAt.fun_smul
      (hf.diff (0,x)).hasFDerivAt).fderiv]
    simp [hf.vanish, hf.slope]

omit [NormedSpace ℝ E] in
lemma uniform_near {K : Set E} (hK : IsCompact K) {P : ℝ × E → Prop}
    (ho : ∀ x ∈ K, ∀ᶠ p in 𝓝 ((0 : ℝ),x), P p) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, P (r,x) := by
  obtain ⟨s,v,hs,_,h0,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hK (isOpen_interior (s := {p | P p})) (by
      rintro ⟨r,x⟩ ⟨hr,hx⟩
      change r = 0 at hr
      subst r
      exact mem_interior_iff_mem_nhds.mpr (ho x hx))
  filter_upwards [hs.mem_nhds (h0 (Set.mem_singleton 0))] with r hr x hx
  exact interior_subset (hsub (show (r,x) ∈ s ×ˢ v from ⟨hr, hv hx⟩))

lemma Flat.uniform_ne {f : ℝ × E → F} (hf : Flat f) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ x ∈ K, ‖r⁻¹ • f (r,x)‖ ≤ ε := by
  have hc : Continuous (fun p => ‖fderiv ℝ f p (1,0)‖) :=
    (((hf.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const).norm
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ K, ‖fderiv ℝ f (r,x) (1,0)‖ < ε :=
    uniform_near (P := fun p => ‖fderiv ℝ f p (1,0)‖ < ε) hK (fun x _ =>
      hc.continuousAt.eventually (gt_mem_nhds (by simpa [hf.slope] using hε)))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)]
    with r hr hr' x hx
  change r ≠ 0 at hr
  have bound (t : ℝ) (ht : t ∈ Metric.ball 0 δ) : ‖deriv (fun s => f (s,x)) t‖ ≤ ε := by
    rw [(slice_time (hf.diff (t,x))).deriv]
    exact (hsub ht x hx).le
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (slice_time (hf.diff (t,x))).differentiableAt) bound (convex_ball 0 δ)
    (Metric.mem_ball_self hδ) hr'
  simp only [hf.vanish, sub_zero] at h
  rw [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hr), mul_comm]
  exact h

lemma Flat.uniform {f : ℝ × E → F} (hf : Flat f) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ‖r⁻¹ • f (r,x)‖ ≤ ε :=
  (hf.uniform_ne hK hε).filter_mono (nhdsWithin_mono _ (fun _ h => ne_of_gt h))

end Parameter

def jointGrad (f : ℝ × Y d k → ℝ) (z : ℝ × Y d k) : Y d k :=
  gradient (fun x => f (z.1,x)) z.2

lemma Flat.grad {f : ℝ × Y d k → ℝ} (hf : Flat f) : Flat (jointGrad f) := by
  let L := (InnerProductSpace.toDual ℝ (Y d k)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : jointGrad f = L ∘ spatial f := by
    funext z
    rw [jointGrad, gradient, (slice_spatial (hf.diff (z.1,z.2))).fderiv]
    rfl
  rw [he]
  exact hf.spatial_flat.linear L

lemma Flat.hessian_small {f : ℝ × Y d k → ℝ} (hf : Flat f)
    (hout : ∀ r x, 2 ≤ ‖x‖ → f (r,x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, ‖r⁻¹ • fderiv ℝ (gradient (fun z => f (r,z))) x‖ ≤ ε := by
  filter_upwards [hf.grad.spatial_flat.uniform (isCompact_closedBall 0 2) hε] with r hr x
  by_cases hx : ‖x‖ ≤ 2
  · have hh := hr x (by simpa [Metric.mem_closedBall] using hx)
    rw [← (slice_spatial (hf.grad.diff (r,x))).fderiv] at hh
    exact hh
  have he : (fun z => f (r,z)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds (lt_of_not_ge hx))]
      with z hz
    exact hout r z (le_of_lt hz)
  have hge : gradient (fun z => f (r,z)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [he.eventuallyEq_nhds] with z hz
    rw [gradient, hz.fderiv_eq, fderiv_const_apply, map_zero]
  rw [hge.fderiv_eq, fderiv_const_apply]
  have he0 : r⁻¹ • (0 : EndY d k) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change r⁻¹ • (0 : Y d k) = 0
    exact smul_zero _
  exact (congrArg norm he0).le.trans (by rw [norm_zero]; exact hε.le)

def targetArg (V : X d → X d) (r : ℝ) (x : X d) : XX d :=
  (r • x, r ^ 2 • V x)

def controlField (Q : XX d → X d) (V : X d → X d) (z : ℝ × Y d k) : X d :=
  Q (targetArg V z.1 (proj d k z.2))

lemma control_flat {Q : XX d → X d} (h0 : Q 0 = 0)
    (hd : HasFDerivAt Q (ContinuousLinearMap.snd ℝ _ _) 0)
    (hc : ∀ m : ℕ, ContDiff ℝ m Q) {V : X d → X d}
    (hv : ∀ m : ℕ, ContDiff ℝ m V) (k : ℕ) :
    Flat (controlField (k := k) Q V) := by
  have he (m : ℕ) : ContDiff ℝ m (controlField (k := k) Q V) := by
    have hp : ContDiff ℝ m (fun z : ℝ × Y d k => proj d k z.2) :=
      (proj d k).contDiff.comp contDiff_snd
    exact (hc m).comp ((contDiff_fst.smul hp).prodMk
      ((contDiff_fst.pow 2).smul ((hv m).comp hp)))
  refine ⟨he, fun x => by simp [controlField, targetArg]; exact h0, fun x => ?_⟩
  let y := proj d k x
  have ht : HasDerivAt (fun r => targetArg V r y) (y,0) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    simpa [targetArg] using (h.smul_const y).prodMk ((h.pow 2).smul_const (V y))
  have hq := hd.comp_hasDerivAt_of_eq 0 ht (by simp [targetArg]; rfl)
  exact (slice_time ((he 1).differentiable (by simp) (0,x))).unique hq

def cutoff (d k : ℕ) : ContDiffBump (0 : Y d k) := ⟨1, 2, by norm_num, by norm_num⟩

def correction (h : Y d k) (U : ℝ × Y d k → X d) (i : Fin d) (z : ℝ × Y d k) : ℝ :=
  ⟪h, z.2⟫ * (cutoff d k z.2 * ⟪std d i, U z⟫)

lemma correction_flat (h : Y d k) {U : ℝ × Y d k → X d} (hu : Flat U) (i : Fin d) :
    Flat (correction h U i) :=
  ((hu.linear (innerSL ℝ (std d i))).smul
    (fun _ => (cutoff d k).contDiff.comp contDiff_snd)).smul
      (fun _ => contDiff_const.inner ℝ contDiff_snd)

lemma correction_out (h : Y d k) (U : ℝ × Y d k → X d) (i : Fin d) (r : ℝ)
    (z : Y d k) (hz : 2 ≤ ‖z‖) : correction h U i (r,z) = 0 := by
  have hc : cutoff d k z = 0 := (cutoff d k).zero_of_le_dist (by rwa [dist_zero_right])
  simp [correction, hc]

lemma correction_plane {h : Y d k} (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (i : Fin d) (r : ℝ) (x : X d) :
    jointGrad (correction h U i) (r, pad k x) =
      (cutoff d k (pad k x) * ⟪std d i, U (r,pad k x)⟫) • h := by
  let a := fun z : Y d k => cutoff d k z * ⟪std d i, U (r,z)⟫
  have ha : DifferentiableAt ℝ a (pad k x) :=
    ((cutoff d k).contDiffAt (n := 1) |>.differentiableAt one_ne_zero).mul
      ((innerSL ℝ (std d i)).differentiableAt.comp _
        (slice_spatial (hu.diff (r,pad k x))).differentiableAt)
  have hd := (innerSL ℝ h).hasFDerivAt.mul ha.hasFDerivAt
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt ((innerSL ℝ h : Y d k → ℝ) * a)
    (InnerProductSpace.toDual ℝ _ (a (pad k x) • h)) (pad k x)
  rw [← show fderiv ℝ ((innerSL ℝ h : Y d k → ℝ) * a) (pad k x) =
      InnerProductSpace.toDual ℝ _ (a (pad k x) • h) by
        rw [hd.fderiv]
        apply ContinuousLinearMap.ext
        intro w
        have hz : ⟪h, pad k x⟫ = 0 := by rw [real_inner_comm, S_orthogonal hs]
        simp [hz, mul_comm]]
  exact hd.differentiableAt.hasFDerivAt

abbrev Corr (d k : ℕ) := ℝ × Y d k → ℝ

structure Small (C : Corr d k)  : Prop extends Flat C where
  outside : ∀ r x, 2 ≤ ‖x‖ → C (r,x) = 0

lemma small_correction (h : Y d k) {U : ℝ × Y d k → X d} (hu : Flat U) (i : Fin d) :
    Small (correction h U i) :=
  ⟨correction_flat h hu i, correction_out h U i⟩

lemma small_zero : Small (fun _ : ℝ × Y d k => (0 : ℝ)) :=
  ⟨⟨fun _ => contDiff_const, fun _ => rfl, fun _ => by simp⟩, fun _ _ _ => rfl⟩

lemma Small.neg {C : Corr d k} (hc : Small C) : Small (-C) := by
  have hh := hc.toFlat.smul (a := fun _ => (-1 : ℝ)) (fun _ => contDiff_const)
  simp only [neg_one_smul] at hh
  exact ⟨hh, fun r x hx => by simp [hc.outside r x hx]⟩

def loss (E : EndY d k) (b : Y d k) (C : Corr d k) (r : ℝ) (z : Y d k) :=
  quad E (r⁻¹ • b) z + r⁻¹ * C (r,z)

lemma loss_smooth (E : EndY d k) (b : Y d k) {C : Corr d k} (hc : Small C)
    (r : ℝ) (m : ℕ) : ContDiff ℝ m (loss E b C r) :=
  (quad_smooth _ _ _).add (contDiff_const.mul
    ((hc.smooth m).comp (contDiff_const.prodMk contDiff_id)))

lemma loss_grad {E : EndY d k} (he : SymmOp E) (b : Y d k) {C : Corr d k}
    (hc : Small C) (r : ℝ) (z : Y d k) :
    gradient (loss E b C r) z = z + E z + r⁻¹ • b + r⁻¹ • jointGrad C (r,z) := by
  rw [← quad_gradient he]
  have hq := ((quad_smooth E (r⁻¹ • b) 1).differentiable (by simp) z).hasFDerivAt
  have hC := (slice_spatial (hc.toFlat.diff (r,z))).differentiableAt.hasFDerivAt
  have hj := hq.fun_add (hC.const_smul r⁻¹)
  change HasFDerivAt (loss E b C r) _ z at hj
  unfold jointGrad gradient
  rw [hj.fderiv, map_add, map_smul]

lemma loss_hessian {E : EndY d k} (he : SymmOp E) (b : Y d k)
    {C : Corr d k} (hc : Small C) (r : ℝ) (z : Y d k) :
    fderiv ℝ (gradient (loss E b C r)) z = ContinuousLinearMap.id ℝ _ + E +
      r⁻¹ • fderiv ℝ (gradient (fun x => C (r,x))) z := by
  rw [show gradient (loss E b C r) = fun x => x + E x + r⁻¹ • b + r⁻¹ • jointGrad C (r,x)
        from funext (loss_grad he b hc r)]
  exact ((((hasFDerivAt_id z).add E.hasFDerivAt).add_const _).add
    ((slice_spatial (hc.toFlat.grad.diff (r,z))).differentiableAt.hasFDerivAt.const_smul
      r⁻¹)).fderiv

lemma loss_curvature {E : EndY d k} (he : SymmOp E) (hE : ‖E‖ < ρ)
    (b : Y d k) {C : Corr d k} (hc : Small C) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z, ‖fderiv ℝ (gradient (loss E b C r)) z -
      ContinuousLinearMap.id ℝ _‖ ≤ ρ := by
  filter_upwards [hc.toFlat.hessian_small hc.outside (sub_pos.mpr hE)] with r hr z
  rw [loss_hessian he b hc, add_assoc, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (by linarith [hr z])

def nearPos {E : Type*} [TopologicalSpace E] (z : E) : Filter (ℝ × E) :=
  𝓝[{p : ℝ × E | 0 < p.1}] (0,z)

lemma nearPos_fst {E : Type*} [TopologicalSpace E] (z : E) :
    Tendsto Prod.fst (nearPos z) (𝓝[>] (0 : ℝ)) :=
  (continuousAt_fst.continuousWithinAt).tendsto_nhdsWithin (fun _ h => h)

lemma nearPos_pos {E : Type*} [TopologicalSpace E] (z : E) :
    ∀ᶠ p in nearPos z, 0 < p.1 := self_mem_nhdsWithin

lemma uniform_pos {E : Type*} [NormedAddCommGroup E] {K : Set E} (hK : IsCompact K)
    {P : ℝ × E → Prop} (ho : ∀ x ∈ K, ∀ᶠ p in nearPos x, P p) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ K, P (r,x) := by
  have he := uniform_near (P := fun p => 0 < p.1 → P p) hK
    (fun x hx => eventually_nhdsWithin_iff.mp (ho x hx))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hpos x hx
  exact hr x hx hpos

structure Atom (d k : ℕ) where
  E : EndY d k
  b : Y d k
  C : Corr d k

def Atom.fn (u : Atom d k) := loss u.E u.b u.C

structure Valid (ρ : ℝ) (u : Atom d k) : Prop where
  sym : SymmOp u.E
  bound : ‖u.E‖ < ρ
  bias : u.b ≠ 0
  small : Small u.C

def Atom.vec (u : Atom d k) (p : ℝ × Y d k) :=
  u.b + p.1 • (p.2 + u.E p.2) + jointGrad u.C p

def Atom.D (u : Atom d k) : EndY d k :=
  (fderiv ℝ direction u.b).comp (ContinuousLinearMap.id ℝ _ + u.E)

lemma Valid.scaled {u : Atom d k} (hu : Valid ρ u) {r : ℝ} (hr : 0 < r) (z : Y d k) :
    r • gradient (u.fn r) z = u.vec (r,z) := by
  rw [Atom.fn, loss_grad hu.sym u.b hu.small]
  simp only [Atom.vec, smul_add, smul_inv_smul₀ hr.ne']
  abel

lemma Valid.vec_limit {u : Atom d k} (hu : Valid ρ u) (z : Y d k) :
    Tendsto u.vec (nearPos z) (𝓝 u.b) := by
  have hc : Continuous u.vec :=
    (continuous_const.add (continuous_fst.smul (continuous_snd.add
      (u.E.continuous.comp continuous_snd)))).add (hu.small.toFlat.grad.smooth 1).continuous
  have he : u.vec (0,z) = u.b := by simp [Atom.vec, hu.small.toFlat.grad.vanish]
  exact he ▸ (show Tendsto u.vec (nearPos z) (𝓝 (u.vec (0,z))) from
    hc.continuousAt.continuousWithinAt)

lemma Valid.strict {u : Atom d k} (hu : Valid ρ u) (z : Y d k) :
    ∀ᶠ p in nearPos z, 1 < ‖gradient (u.fn p.1) p.2‖ := by
  have hr : Tendsto Prod.fst (nearPos z) (𝓝 (0 : ℝ)) := (nearPos_fst z).mono_right nhdsWithin_le_nhds
  filter_upwards [nearPos_pos z, hr.eventually_lt (hu.vec_limit z).norm
    (norm_pos_iff.mpr hu.bias)] with p hp h
  change p.1 < ‖u.vec (p.1,p.2)‖ at h
  rw [← hu.scaled hp, norm_smul, Real.norm_eq_abs, abs_of_pos hp] at h
  exact lt_of_mul_lt_mul_left (by simpa using h : p.1 * 1 < p.1 * _) hp.le

lemma Valid.hessian_limit {u : Atom d k} (hu : Valid ρ u) (z : Y d k) :
    Tendsto (fun p => fderiv ℝ (gradient (u.fn p.1)) p.2) (nearPos z)
      (𝓝 (ContinuousLinearMap.id ℝ _ + u.E)) := by
  have hz : Tendsto (fun p : ℝ × Y d k =>
      p.1⁻¹ • fderiv ℝ (gradient (fun x => u.C (p.1,x))) p.2) (nearPos z) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(nearPos_fst z).eventually
      (hu.small.toFlat.hessian_small hu.small.outside (half_pos hε))] with p hp
    rw [dist_zero_right]
    exact (hp p.2).trans_lt (half_lt_self hε)
  simp only [Atom.fn, loss_hessian hu.sym _ hu.small]
  simpa using (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ _ + u.E)).add hz

lemma clip_scaled {r : ℝ} (hr : 0 < r) (v : Y d k) (hv : 1 < ‖v‖) :
    clip v = direction (r • v) := by
  rw [clip, max_eq_right hv.le, direction, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

def Atom.out (u : Atom d k) (r : ℝ) := clip ∘ gradient (u.fn r)

lemma Valid.out_diff {u : Atom d k} (hu : Valid ρ u) {r : ℝ} (hr : 0 < r)
    {z : Y d k} (hz : 1 < ‖gradient (u.fn r) z‖) :
    DifferentiableAt ℝ (u.out r) z ∧
    r⁻¹ • fderiv ℝ (u.out r) z =
      (fderiv ℝ direction (u.vec (r,z))).comp (fderiv ℝ (gradient (u.fn r)) z) := by
  let g := gradient (u.fn r)
  have hd : DifferentiableAt ℝ g z :=
    (grad_smooth (loss_smooth _ _ hu.small r)).differentiable one_ne_zero z
  have he : u.out r =ᶠ[𝓝 z] direction ∘ (r • g) := by
    filter_upwards [hd.continuousAt.norm.eventually (lt_mem_nhds hz)] with y hy
    exact clip_scaled hr (g y) hy
  have hn : (r • g) z ≠ 0 :=
    smul_ne_zero hr.ne' (norm_pos_iff.mp (zero_lt_one.trans hz))
  have hf := ((direction_smooth hn 1).differentiableAt one_ne_zero).hasFDerivAt.comp z
    (hd.hasFDerivAt.const_smul r)
  refine ⟨(hf.congr_of_eventuallyEq he).differentiableAt, ?_⟩
  rw [he.fderiv_eq, hf.fderiv, ← hu.scaled hr]
  apply ContinuousLinearMap.ext
  intro v
  rw [smul_apply, ContinuousLinearMap.comp_apply, smul_apply, map_smul, inv_smul_smul₀ hr.ne']
  rfl

lemma Valid.out_limit {u : Atom d k} (hu : Valid ρ u) (z : Y d k) :
    Tendsto (fun p => p.1⁻¹ • fderiv ℝ (u.out p.1) p.2) (nearPos z) (𝓝 u.D) := by
  have h := ((direction_smooth hu.bias 1).continuousAt_fderiv one_ne_zero).tendsto.comp
    (hu.vec_limit z)
  have hc : Continuous (fun p : EndY d k × EndY d k => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  have hl := hc.continuousAt.tendsto.comp (h.prodMk_nhds (hu.hessian_limit z))
  apply hl.congr'
  filter_upwards [nearPos_pos z, hu.strict z] with p hp hz
  exact (hu.out_diff hp hz).2.symm

def collect (u : Fin n → Atom d k) (r : ℝ) (i : Fin n) := (u i).fn r

lemma collect_limit (u : Fin n → Atom d k) (hu : ∀ i, Valid ρ (u i)) (z : Y d k) :
    Tendsto (fun p => p.1⁻¹ • fderiv ℝ (drift (collect u p.1)) p.2) (nearPos z)
      (𝓝 (-((n : ℝ)⁻¹ • ∑ i, (u i).D))) := by
  have hs := tendsto_finsetSum Finset.univ (fun i _ => (hu i).out_limit z)
  apply (hs.const_smul (n : ℝ)⁻¹).neg.congr'
  have ht : ∀ᶠ p in nearPos z, ∀ i, 1 < ‖gradient ((u i).fn p.1) p.2‖ :=
    eventually_all.mpr fun i => (hu i).strict z
  filter_upwards [nearPos_pos z, ht] with p hp h
  have hd := (((HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((hu i).out_diff hp (h i)).1.hasFDerivAt)).const_smul (n : ℝ)⁻¹).neg)
  change HasFDerivAt (drift (collect u p.1)) _ p.2 at hd
  rw [hd.fderiv, smul_neg, smul_comm p.1⁻¹]
  simp only [Finset.smul_sum]

def normal (w : Y d k) : Prop := ∀ i : Fin d, w (.inl i) = 0

lemma scaled_contraction {A T : EndY d k} {r B M μ : ℝ}
    (hr : 0 < r) (hb : 0 < B) (hm : M * r ≤ B * (μ / 2))
    (h : ‖r⁻¹ • T - A‖ < μ / 2) (w : Y d k) (ha : ⟪w, A w⟫ ≤ -μ * ‖w‖ ^ 2) :
    ⟪w, (B / r ^ 2) • T w⟫ ≤ -M * ‖w‖ ^ 2 := by
  let D := r⁻¹ • T - A
  have hd := (D.le_opNorm w).trans (mul_le_mul_of_nonneg_right h.le (norm_nonneg _))
  have hi := (le_abs_self _).trans ((abs_real_inner_le_norm w (D w)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
  simp only [D, sub_apply, smul_apply, inner_sub_right, real_inner_smul_right] at hi
  have hl : r⁻¹ * ⟪w, T w⟫ ≤ -(μ / 2) * ‖w‖ ^ 2 := by linarith
  rw [real_inner_smul_right, show B / r ^ 2 * ⟪w, T w⟫ =
    B / r * (r⁻¹ * ⟪w, T w⟫) by field_simp]
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B / r)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr]
  linarith

theorem collect_realizes (u : Fin n → Atom d k) (hu : ∀ i, Valid ρ (u i)) (hn : 0 < n)
    (hmean : ∀ r z, (∑ i, collect u r i z) = (n : ℝ) * (‖z‖ ^ 2 / 2))
    (htan : ∀ r x, S d k (drift (collect u r) (pad k x)) = drift (collect u r) (pad k x))
    {μ B : ℝ} (hμ : 0 < μ) (hb : 0 < B)
    (hD : ∀ w : Y d k, normal w →
      ⟪w, (-((n : ℝ)⁻¹ • ∑ i, (u i).D) : EndY d k) w⟫ ≤ -μ * ‖w‖ ^ 2) (M : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Realizes ρ M (collect u r)
      (fun x => (B / r ^ 2) • proj d k (drift (collect u r) (pad k x))) := by
  let A : EndY d k := -((n : ℝ)⁻¹ • ∑ i, (u i).D)
  let K := Metric.closedBall (0 : Y d k) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hdiff : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
      ‖r⁻¹ • fderiv ℝ (drift (collect u r)) z - A‖ < μ / 2 :=
    uniform_pos (P := fun p => ‖p.1⁻¹ • fderiv ℝ (drift (collect u p.1)) p.2 - A‖ < μ / 2)
      hK (fun z _ => by
        simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp
          (collect_limit u hu z) _ (half_pos hμ)))
  have hstrict : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ K, 1 < ‖gradient ((u i).fn r) z‖ :=
    eventually_all.mpr (fun i => uniform_pos
      (P := fun p => 1 < ‖gradient ((u i).fn p.1) p.2‖) hK (fun z _ => (hu i).strict z))
  have hcurv : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i z,
      ‖fderiv ℝ (gradient ((u i).fn r)) z - ContinuousLinearMap.id ℝ _‖ ≤ ρ :=
    eventually_all.mpr (fun i => loss_curvature (hu i).sym (hu i).bound _ (hu i).small)
  have hmr : ∀ᶠ r in 𝓝 (0 : ℝ), M * r < B * (μ / 2) :=
    (show Continuous (fun r : ℝ => M * r) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp; positivity))
  have hbr : ∀ᶠ r in 𝓝 (0 : ℝ), M * r ^ 2 < B :=
    (show Continuous (fun r : ℝ => M * r ^ 2) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  have mem (x : X d) (hx : ‖x‖ ≤ 1) : pad k x ∈ K := by
    unfold K
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((J d k).norm_map x).le.trans hx
  filter_upwards [self_mem_nhdsWithin, hdiff, hstrict, hcurv, hmr.filter_mono nhdsWithin_le_nhds,
    hbr.filter_mono nhdsWithin_le_nhds] with r hr hd hs hc hm hB
  change 0 < r at hr
  refine ⟨⟨hn, fun i => loss_smooth _ _ (hu i).small r, hmean r, hc⟩,
    fun i x hx => hs i _ (mem x hx), B / r ^ 2, by positivity,
    (lt_div_iff₀ (by positivity)).mpr hB, ?_, ?_⟩
  · intro x
    change _ = J d k ((B / r ^ 2) • proj d k _)
    rw [map_smul]
    exact congrArg (fun y => (B / r ^ 2) • y) (S_fixed _ (htan r x)).symm
  · exact fun x hx w hw => scaled_contraction hr hb hm.le (hd _ (mem x hx)) w (hD w hw)

def Atom.reflect (u : Atom d k) : Atom d k := ⟨mirror u.E, S d k u.b, -u.C⟩

lemma Valid.reflect {u : Atom d k} (hu : Valid ρ u) : Valid ρ u.reflect :=
  ⟨hu.sym.mirror_op, lt_of_le_of_lt (mirror_bound le_rfl) hu.bound,
    (map_ne_zero_iff _ (S d k).injective).mpr hu.bias, hu.small.neg⟩

lemma jointGrad_neg {C : Corr d k} (hc : Small C) (p : ℝ × Y d k) :
    jointGrad (-C) p = -jointGrad C p := by
  have hd := (slice_spatial (hc.toFlat.diff (p.1,p.2))).differentiableAt.hasFDerivAt
  change gradient (-(fun z => C (p.1,z))) p.2 = -gradient (fun z => C (p.1,z)) p.2
  rw [gradient, hd.neg.fderiv, map_neg, gradient]

lemma Valid.reflect_grad {u : Atom d k} (hu : Valid ρ u) (r : ℝ) (x : X d)
    (hc : S d k (jointGrad u.C (r, pad k x)) = -jointGrad u.C (r, pad k x)) :
    gradient (u.reflect.fn r) (pad k x) = S d k (gradient (u.fn r) (pad k x)) := by
  simp only [Atom.fn, Atom.reflect, loss_grad hu.sym.mirror_op _ hu.small.neg,
    loss_grad hu.sym _ hu.small, mirror_apply, S_pad, map_add, map_smul, hc,
    jointGrad_neg hu.small]

lemma Valid.reflect_D {u : Atom d k} (hu : Valid ρ u) (w : Y d k) (hw : normal w) :
    ⟪w, u.reflect.D w⟫ = ⟪w, u.D w⟫ := by
  have hs := S_normal w hw
  have he : u.reflect.D w = -(S d k (u.D w)) := by
    have hb : S d k u.b ≠ 0 := hu.reflect.bias
    have hm : w + mirror u.E w = -(S d k (w + u.E w)) := by
      simp [mirror_apply, hs, add_comm]
    change fderiv ℝ direction (S d k u.b) (w + mirror u.E w) =
      -(S d k (fderiv ℝ direction u.b (w + u.E w)))
    rw [hm, map_neg, direction_deriv hb, direction_deriv hu.bias,
      LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map, map_sub, map_smul, map_smul]
  rw [he, inner_neg_right, ← S_inner, hs, inner_neg_left, neg_neg]

def core (E : EndY d k) (b c : Y d k) (C : Corr d k) : Fin 4 → Atom d k :=
  ![⟨E,b,C⟩, ⟨E,-b,0⟩, ⟨-E,c,0⟩, ⟨-E,c,0⟩]

lemma core_valid {E : EndY d k} {b c : Y d k} {C : Corr d k}
    (he : SymmOp E) (hE : ‖E‖ < ρ) (hb : b ≠ 0) (hc : c ≠ 0) (hC : Small C)
    (j : Fin 4) : Valid ρ (core E b c C j) := by
  have hd : Valid ρ (⟨-E,c,0⟩ : Atom d k) :=
    ⟨he.neg, by simpa using hE, hc, small_zero⟩
  fin_cases j
  · exact ⟨he, hE, hb, hC⟩
  · exact ⟨he, hE, neg_ne_zero.mpr hb, small_zero⟩
  · exact hd
  · exact hd

def base (p : Tuning d ρ) (h : Y d k) (U : ℝ × Y d k → X d)
    (i : Fin d) : Fin 4 → Atom d k :=
  core (tilt p (axis k i) h) (offset p (axis k i) h) (p.L • h) (correction h U i)

def pack (p : Tuning d ρ) (h : Y d k) (U : ℝ × Y d k → X d)
    (l : Fin (8*d)) : Atom d k :=
  let a := blockEquiv d l
  let u := base p h U a.1 a.2.2
  ![u, u.reflect] a.2.1

lemma base_valid (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (i : Fin d) (j : Fin 4) :
    Valid ρ (base p h U i j) :=
  core_valid (tilt_symm _ _ _) ((tilt_bound _ _ _).trans_lt p.slack)
    (offsets_ne p hh hs i) (comp_ne p hh) (small_correction h hu i) j

lemma pack_valid (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (l : Fin (8*d)) : Valid ρ (pack p h U l) := by
  have aux (u : Atom d k) (h : Valid ρ u) (j : Fin 2) : Valid ρ (![u,u.reflect] j) := by
    fin_cases j
    · exact h
    · exact h.reflect
  exact aux _ (base_valid p hh hs hu _ _) _

lemma sum_pack {G : Type*} [AddCommMonoid G] (p : Tuning d ρ) (h : Y d k)
    (U : ℝ × Y d k → X d) (g : Atom d k → G) :
    (∑ l, g (pack p h U l)) =
      ∑ i, ∑ j, (g (base p h U i j) + g (base p h U i j).reflect) := by
  let f := fun a : Fin d × Fin 2 × Fin 4 =>
    g (![base p h U a.1 a.2.2, (base p h U a.1 a.2.2).reflect] a.2.1)
  change (∑ l, f (blockEquiv d l)) = _
  rw [(blockEquiv d).sum_comp f]
  simp [Fintype.sum_prod_type, f, Fin.sum_univ_two, Finset.sum_add_distrib]

lemma core_mean (E : EndY d k) (b c : Y d k) (C : Corr d k)
    (hc : S d k c = -c) (r : ℝ) (z : Y d k) :
    (∑ j, ((core E b c C j).fn r z + (core E b c C j).reflect.fn r z)) =
      8 * (‖z‖ ^ 2 / 2) := by
  have hm : mirror (-E) = -mirror E := by
    apply ContinuousLinearMap.ext
    intro v
    simp [mirror_apply]
  rw [Fin.sum_univ_four]
  norm_num [core, Atom.fn, Atom.reflect, loss, quad, hc, hm, inner_neg_left, smul_neg]
  ring

lemma pack_mean (p : Tuning d ρ) {h : Y d k} (hs : S d k h = -h)
    (U : ℝ × Y d k → X d) (r : ℝ) (z : Y d k) :
    (∑ i, collect (pack p h U) r i z) = ((8*d : ℕ) : ℝ) * (‖z‖ ^ 2 / 2) := by
  have hc : S d k (p.L • h) = -(p.L • h) := by rw [map_smul, hs, smul_neg]
  unfold collect
  rw [sum_pack p h U (fun u => u.fn r z)]
  simp only [base, core_mean _ _ _ _ hc, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

lemma base_symmetric (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (i : Fin d) (j : Fin 4) (r : ℝ) (x : X d) :
    (base p h U i j).reflect.out r (pad k x) = S d k ((base p h U i j).out r (pad k x)) := by
  have h0 : jointGrad (0 : Corr d k) (r, pad k x) = 0 := by
    simp [jointGrad, gradient]
  unfold Atom.out
  rw [Function.comp_apply, Function.comp_apply, S_clip,
    (base_valid p hh hs hu i j).reflect_grad]
  fin_cases j
  · change S d k (jointGrad (correction h U i) _) = -jointGrad (correction h U i) _
    rw [correction_plane hs hu, map_smul, hs, smul_neg]
  all_goals
    change S d k (jointGrad (0 : Corr d k) _) = -jointGrad (0 : Corr d k) _
    rw [h0, map_zero, neg_zero]

lemma pack_drift (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (r : ℝ) (x : X d) :
    drift (collect (pack p h U) r) (pad k x) =
      let w := ∑ i, ∑ j, (base p h U i j).out r (pad k x);
      -(((8*d : ℕ) : ℝ)⁻¹ • (w + S d k w)) := by
  change -(((8*d : ℕ) : ℝ)⁻¹ • ∑ i, (pack p h U i).out r (pad k x)) = _
  rw [sum_pack p h U (fun u => u.out r (pad k x))]
  simp only [base_symmetric p hh hs hu, Finset.sum_add_distrib, map_sum]

lemma pack_tangent (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (r : ℝ) (x : X d) :
    S d k (drift (collect (pack p h U) r) (pad k x)) =
      drift (collect (pack p h U) r) (pad k x) := by
  rw [pack_drift p hh hs hu]
  simp only [map_neg, map_smul, map_add, S_S, add_comm]

lemma core_D (E : EndY d k) {b : Y d k} (hb : b ≠ 0) (c : Y d k) (C : Corr d k)
    (w : Y d k) :
    (∑ j, ⟪w, (core E b c C j).D w⟫) =
      2 * (⟪w, fderiv ℝ direction b (w + E w)⟫ +
        ⟪w, fderiv ℝ direction c (w - E w)⟫) := by
  rw [Fin.sum_univ_four]
  simp [core, Atom.D, direction_neg hb, sub_eq_add_neg]
  ring

lemma pack_D (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) (w : Y d k) (hw : normal w) :
    4 * ((d : ℝ) * ((1 - p.a) * ‖w‖ ^ 2)) ≤ ∑ i, ⟪w, (pack p h U i).D w⟫ := by
  rw [sum_pack p h U (fun u => ⟪w, u.D w⟫)]
  have hr (i : Fin d) (j : Fin 4) := (base_valid p hh hs hu i j).reflect_D w hw
  have hD (i : Fin d) := core_D (tilt p (axis k i) h) (offsets_ne p hh hs i)
    (p.L • h) (correction h U i) w
  simp only [hr, Finset.sum_add_distrib]
  simp only [base, hD, ← Finset.mul_sum]
  linarith only [normal_balance p hh hs w hw]

def field (p : Tuning d ρ) (h : Y d k) (U : ℝ × Y d k → X d) (B r : ℝ) (x : X d) :=
  (B / r ^ 2) • proj d k (drift (collect (pack p h U) r) (pad k x))

lemma pack_realizes (hd : 0 < d) (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1)
    (hs : S d k h = -h) {U : ℝ × Y d k → X d} (hu : Flat U)
    {B : ℝ} (hb : 0 < B) (M : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Realizes ρ M (collect (pack p h U) r) (field p h U B r) := by
  refine collect_realizes _ (pack_valid p hh hs hu) (by omega) (pack_mean p hs U)
    (pack_tangent p hh hs hu) (half_pos (sub_pos.mpr p.ha1)) hb ?_ M
  intro w hw
  rw [neg_apply, smul_apply, inner_neg_right, real_inner_smul_right, sum_apply, inner_sum]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  push_cast
  have ht := pack_D p hh hs hu w hw
  rw [neg_le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

lemma base_strict {p : Tuning d ρ} {h : Y d k} {U : ℝ × Y d k → X d}
    {M r : ℝ} {W : X d → X d}
    (hf : Realizes ρ M (collect (pack p h U) r) W) (i : Fin d) (j : Fin 4)
    (x : X d) (hx : ‖x‖ ≤ 1) :
    1 < ‖gradient ((base p h U i j).fn r) (pad k x)‖ := by
  have ht := hf.2.1 ((blockEquiv d).symm (i,0,j)) x hx
  simpa [collect, pack] using ht

@[simp] lemma jointGrad_zero (p : ℝ × Y d k) :
    jointGrad (0 : Corr d k) p = 0 := by simp [jointGrad, gradient]

lemma base_out (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) {r : ℝ} (hr : 0 < r)
    (i : Fin d) (x : X d) (hx : ‖x‖ ≤ 1)
    (hf : ∀ j, 1 < ‖gradient ((base p h U i j).fn r) (pad k x)‖) :
    (∑ j, (base p h U i j).out r (pad k x)) =
      branch (tilt p (axis k i) h) (offset p (axis k i) h) (p.L • h) h i
        (pad k (r • x), U (r, pad k x)) := by
  have he (j : Fin 4) : (base p h U i j).out r (pad k x) =
      direction ((base p h U i j).vec (r,pad k x)) := by
    rw [Atom.out, Function.comp_apply, clip_scaled hr _ (hf j),
      (base_valid p hh hs hu i j).scaled hr]
  have hc : cutoff d k (pad k x) = 1 :=
    (cutoff d k).one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((J d k).norm_map x).le.trans hx)
  have hpad : pad k (r • x) = r • pad k x := (J d k).map_smul r x
  simp_rw [he, Fin.sum_univ_four]
  simp [base, core, Atom.vec, correction_plane hs hu, hc, branch, argPlus, argPlain,
    hpad, smul_add, two_smul, add_assoc]

lemma proj_S (v : Y d k) : proj d k (S d k v) = proj d k v := by
  apply ext_inner_left ℝ
  intro x
  rw [proj_inner, proj_inner, ← S_inner, S_pad]

lemma field_response (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {U : ℝ × Y d k → X d} (hu : Flat U) {M B r : ℝ} (hr : 0 < r)
    (hf : Realizes ρ M (collect (pack p h U) r) (field p h U B r))
    (x : X d) (hx : ‖x‖ ≤ 1) :
    field p h U B r x =
      (B / r ^ 2) • (-(((8*d : ℕ) : ℝ)⁻¹ •
        ((2 : ℝ) • proj d k (response p h (pad k (r • x), U (r,pad k x)))))) := by
  have he (i : Fin d) := base_out p hh hs hu hr i x hx (fun j => base_strict hf i j x hx)
  unfold field
  rw [pack_drift p hh hs hu]
  simp only [he, map_neg, map_smul, map_add, proj_S, response, two_smul]

theorem exact_realization (hd : 0 < d) (hk : 0 < k) (p : Tuning d ρ) (M : ℝ)
    (V : X d → X d) (hv : ∀ m : ℕ, ContDiff ℝ m V) :
    ∃ f : Fin (8 * d) → Y d k → ℝ, ∃ W : X d → X d,
      Realizes ρ M f W ∧ ∀ x : X d, ‖x‖ ≤ 1 → W x = V x := by
  obtain ⟨h, hh, hs⟩ := normal_unit hk d
  obtain ⟨Q, h0, hdQ, hc, he⟩ := global_control p hh hs
  let U : ℝ × Y d k → X d := controlField Q V
  have hu : Flat U := control_flat h0 hdQ hc hv k
  let B := 4 * (d : ℝ) / (p.s * p.t)
  have hp := mul_pos p.hs p.ht
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : 0 < B := div_pos (by positivity) hp
  have heq : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : X d) 1,
      proj d k (response p h (pad k (r • x), U (r,pad k x))) =
        (-(p.s * p.t)) • (r ^ 2 • V x) := by
    let P' (z : ℝ × X d) := proj d k (response p h (pad k (z.1 • z.2),
      U (z.1,pad k z.2))) = (-(p.s * p.t)) • (z.1 ^ 2 • V z.2)
    apply uniform_near (P := P') (isCompact_closedBall _ _)
    intro x _
    have hv' := (hv 1).continuous
    have ht : Continuous (fun z : ℝ × X d => targetArg V z.1 z.2) := by
      unfold targetArg
      fun_prop
    have ht' : Tendsto (fun z : ℝ × X d => targetArg V z.1 z.2) (𝓝 (0,x)) (𝓝 0) := by
      have hg : targetArg V 0 x = 0 := by simp [targetArg]
      simpa only [hg] using ht.continuousAt (x := (0,x)) |>.tendsto
    exact ht'.eventually he
  obtain ⟨r, hr, hf, ht⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    ((pack_realizes hd p hh hs hu hb M).and (heq.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨_, _, hf, fun x hx => ?_⟩
  rw [field_response p hh hs hu hr hf x hx, ht x (by simpa [Metric.mem_closedBall] using hx)]
  simp only [← neg_smul, smul_smul]
  have he' : B / r ^ 2 * -((↑(8*d : ℕ) : ℝ)⁻¹ * (2 * (-(p.s * p.t) * r ^ 2))) = 1 := by
    unfold B
    push_cast
    field_simp [p.hs.ne', p.ht.ne']
    ring
  rw [he', one_smul]

/-! ### Quadratic approximation and the cone of first derivatives -/

abbrev Ball (d : ℕ) := {x : X d // x ∈ Metric.closedBall 0 1}
abbrev EndX (d : ℕ) := X d →L[ℝ] X d
abbrev Jet (d : ℕ) := C(Ball d, X d × EndX d)
abbrev State (d k : ℕ) := Jet d × C(Ball d, EndY d k) × ℝ

lemma ball_bound (x : Ball d) : ‖x.val‖ ≤ 1 := by
  exact (Metric.mem_closedBall.mp x.property).trans' (dist_zero_right x.val).ge

def jet (W : X d → X d) (hw : ∀ x : Ball d, ContDiffAt ℝ 1 W x.val) : Jet d where
  toFun x := (W x.val, fderiv ℝ W x.val)
  continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
    ((hw x).continuousAt.comp continuous_subtype_val.continuousAt).prodMk_nhds
      (((hw x).continuousAt_fderiv one_ne_zero).comp continuous_subtype_val.continuousAt)

lemma jet_apply (W : X d → X d) (hw : ∀ x : Ball d, ContDiffAt ℝ 1 W x.val)
    (x : Ball d) : jet W hw x = (W x.val, fderiv ℝ W x.val) := rfl

lemma jet_estimate {W V : X d → X d} (hw : ∀ x : Ball d, ContDiffAt ℝ 1 W x.val)
    (hv : ∀ x : Ball d, ContDiffAt ℝ 1 V x.val) {ε : ℝ}
    (h : ‖jet W hw - jet V hv‖ < ε / 2) (x : X d) (hx : ‖x‖ ≤ 1) :
    ‖W x - V x‖ + ‖fderiv ℝ W x - fderiv ℝ V x‖ < ε := by
  let y : Ball d := ⟨x, by simpa [Metric.mem_closedBall] using hx⟩
  have hh := ((jet W hw - jet V hv).norm_coe_le_norm y).trans_lt h
  rw [Prod.norm_def] at hh
  change max ‖W x - V x‖ ‖fderiv ℝ W x - fderiv ℝ V x‖ < ε / 2 at hh
  rw [max_lt_iff] at hh
  linarith

lemma clip_smooth {g : Y d k} (hg : 1 < ‖g‖) : ContDiffAt ℝ 1 clip g := by
  refine (direction_smooth (norm_pos_iff.mp (zero_lt_one.trans hg)) 1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds hg)] with x hx
  rw [clip, direction, max_eq_right (show 1 ≤ ‖x‖ from le_of_lt hx)]

structure Data (ρ : ℝ) (d k : ℕ) where
  n : ℕ
  f : Fin n → Y d k → ℝ
  adm : Admissible ρ f
  quad : QuadraticFamily f
  strict : ∀ i x, ‖x‖ ≤ 1 → 1 < ‖gradient (f i) (pad k x)‖
  fixed : ∀ x, S d k (drift f (pad k x)) = drift f (pad k x)

namespace Data

def view (a : Data ρ d k) := proj d k ∘ drift a.f ∘ J d k

lemma smooth (a : Data ρ d k) (x : Ball d) : ContDiffAt ℝ 1 (drift a.f) (pad k x.val) := by
  unfold drift
  apply ContDiffAt.neg
  apply ContDiffAt.const_smul
  apply ContDiffAt.sum
  intro i _
  exact (clip_smooth (a.strict i _ (ball_bound x))).comp _
    (grad_smooth (a.adm.2.1 i)).contDiffAt

lemma view_smooth (a : Data ρ d k) (x : Ball d) : ContDiffAt ℝ 1 a.view x.val :=
  (proj d k).contDiff.contDiffAt.comp _ ((a.smooth x).comp _
    (J d k).toContinuousLinearMap.contDiff.contDiffAt)

def state (a : Data ρ d k) : State d k :=
  (jet a.view a.view_smooth,
   ⟨fun x => fderiv ℝ (drift a.f) (pad k x.val),
    continuous_iff_continuousAt.mpr fun x =>
      ((a.smooth x).continuousAt_fderiv one_ne_zero).comp (f := fun y : Ball d => pad k y.val)
        ((J d k).continuous.comp continuous_subtype_val).continuousAt⟩, 1)

def append (a b : Data ρ d k) (i : Fin (a.n + b.n)) : Y d k → ℝ :=
  Sum.elim a.f b.f (finSumFinEquiv.symm i)

lemma append_sum (a b : Data ρ d k) {G : Type*} [AddCommMonoid G] (g : (Y d k → ℝ) → G) :
    (∑ i, g (a.append b i)) = (∑ i, g (a.f i)) + ∑ j, g (b.f j) := by
  exact (finSumFinEquiv.symm.sum_comp (fun i => g (Sum.elim a.f b.f i))).trans
    (Fintype.sum_sum_type _)

lemma append_all (a b : Data ρ d k) {P : (Y d k → ℝ) → Prop}
    (ha : ∀ i, P (a.f i)) (hb : ∀ i, P (b.f i)) (i : Fin (a.n + b.n)) :
    P (a.append b i) := by
  unfold append
  cases finSumFinEquiv.symm i with
  | inl j => exact ha j
  | inr j => exact hb j

lemma rescale_drift {m : ℕ} (hm : 0 < m) (f : Fin m → Y d k → ℝ) (z : Y d k) :
    (m : ℝ) • drift f z = -(∑ i, clip (gradient (f i) z)) := by
  rw [drift, smul_neg, smul_inv_smul₀ (by positivity)]

lemma append_drift (a b : Data ρ d k) (z : Y d k) :
    ((↑(a.n + b.n) : ℝ)) • drift (a.append b) z =
      (a.n : ℝ) • drift a.f z + (b.n : ℝ) • drift b.f z := by
  rw [rescale_drift (Nat.add_pos_left a.adm.1 _), rescale_drift a.adm.1, rescale_drift b.adm.1,
    append_sum _ _ (fun f => clip (gradient f z)), neg_add]

end Data

namespace Data

def merge (a b : Data ρ d k) : Data ρ d k where
  n := a.n + b.n
  f := a.append b
  adm := by
    refine ⟨Nat.add_pos_left a.adm.1 _, ?_, ?_, ?_⟩
    · exact a.append_all b (P := fun f => ∀ m : ℕ, ContDiff ℝ m f) a.adm.2.1 b.adm.2.1
    · intro z
      rw [append_sum _ _ (fun f => f z), a.adm.2.2.1, b.adm.2.2.1, Nat.cast_add, add_mul]
    · exact a.append_all b (P := fun f => ∀ z,
        ‖fderiv ℝ (gradient f) z - ContinuousLinearMap.id ℝ _‖ ≤ ρ) a.adm.2.2.2 b.adm.2.2.2
  quad := a.append_all b (P := fun f => ∀ z z', fderiv ℝ (gradient f) z =
    fderiv ℝ (gradient f) z') a.quad b.quad
  strict := a.append_all b (P := fun f => ∀ x : X d, ‖x‖ ≤ 1 →
    1 < ‖gradient f (pad k x)‖) a.strict b.strict
  fixed x := by
    have hn : (↑(a.n + b.n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_pos_left a.adm.1 _).ne'
    apply (smul_right_inj hn).mp
    rw [← map_smul, append_drift, map_add, map_smul, map_smul, a.fixed, b.fixed]

lemma merge_eq (a b : Data ρ d k) :
    ((a.merge b).n : ℝ) • drift (a.merge b).f =
      (a.n : ℝ) • drift a.f + (b.n : ℝ) • drift b.f :=
  funext (a.append_drift b)

lemma merge_view (a b : Data ρ d k) :
    ((a.merge b).n : ℝ) • (a.merge b).view =
      (a.n : ℝ) • a.view + (b.n : ℝ) • b.view := by
  funext x
  have he := congrArg (proj d k) (a.append_drift b (pad k x))
  rw [map_smul, map_add, map_smul, map_smul] at he
  exact he

lemma merge_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : E → F} {x : E}
    {a b c : ℝ} (he : a • f = b • g + c • h)
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x) :
    a • fderiv ℝ f x = b • fderiv ℝ g x + c • fderiv ℝ h x := by
  have h1 := ((hf.differentiableAt one_ne_zero).hasFDerivAt.const_smul a)
  rw [he] at h1
  exact h1.unique (((hg.differentiableAt one_ne_zero).hasFDerivAt.const_smul b).add
    ((hh.differentiableAt one_ne_zero).hasFDerivAt.const_smul c))

lemma merge_state (a b : Data ρ d k) :
    ((a.merge b).n : ℝ) • (a.merge b).state =
      (a.n : ℝ) • a.state + (b.n : ℝ) • b.state := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply ContinuousMap.ext
    intro x
    exact Prod.ext (congrFun (a.merge_view b) x.val)
      (merge_deriv (a.merge_view b) ((a.merge b).view_smooth x) (a.view_smooth x) (b.view_smooth x))
  · apply ContinuousMap.ext
    intro x
    exact merge_deriv (a.merge_eq b) ((a.merge b).smooth x) (a.smooth x) (b.smooth x)
  · change (↑(a.n + b.n) : ℝ) * 1 = (a.n : ℝ) * 1 + (b.n : ℝ) * 1
    rw [Nat.cast_add, add_mul]

end Data

def rays (ρ : ℝ) (d k : ℕ) : Set (State d k) :=
  {x | ∃ (a : Data ρ d k) (r : ℝ), 0 < r ∧ r • a.state = x}

def cone (ρ : ℝ) (d k : ℕ) : Set (Jet d) :=
  closure (Prod.fst '' rays ρ d k)

section Cone
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000

lemma real_smul_continuous (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ContinuousSMul ℝ E := inferInstance

lemma replicate_state (a : Data ρ d k) (i : ℕ) :
    ∃ b : Data ρ d k, (b.n : ℝ) • b.state = ((i : ℝ) + 1) • ((a.n : ℝ) • a.state) := by
  induction i with
  | zero => exact ⟨a, by simp⟩
  | succ i ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b.merge a, ?_⟩
    rw [Data.merge_state, hb, Nat.cast_succ]
    exact (show ((i : ℝ) + 1 + 1) • ((a.n : ℝ) • a.state) = _ from
      (add_smul ((i : ℝ)+1) 1 ((a.n : ℝ) • a.state)).trans (congrArg _ (one_smul ℝ _))).symm

lemma rays_sum {x y : State d k} (hx : x ∈ rays ρ d k) (hy : y ∈ rays ρ d k) :
    x + y ∈ closure (rays ρ d k) := by
  let _ : ContinuousSMul ℝ (State d k) := real_smul_continuous (State d k)
  obtain ⟨a, r, hr, rfl⟩ := hx
  obtain ⟨b, s, hs, rfl⟩ := hy
  let w (c t : ℝ) := (↑⌊c * t⌋₊ + 1 : ℝ) / t
  have hw (c : ℝ) (hc : 0 ≤ c) : Tendsto (w c) atTop (𝓝 c) := by
    simpa [w, add_div] using (tendsto_nat_floor_mul_div_atTop hc).add
      (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop (tendsto_id (α := ℝ)))
  have ha (a : Data ρ d k) (r : ℝ) (hr : 0 < r) :
      Tendsto (fun t => w (r / a.n) t • ((a.n : ℝ) • a.state)) atTop (𝓝 (r • a.state)) := by
    have hn : (a.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.adm.1.ne'
    simpa only [smul_smul, div_mul_cancel₀ _ hn] using
      (hw (r / a.n) (by positivity)).smul_const ((a.n : ℝ) • a.state)
  apply mem_closure_of_tendsto ((ha a r hr).add (ha b s hs))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  obtain ⟨a',ha'⟩ := replicate_state a ⌊r / a.n * t⌋₊
  obtain ⟨b',hb'⟩ := replicate_state b ⌊s / b.n * t⌋₊
  have hn := (a'.merge b').adm.1
  refine ⟨a'.merge b', t⁻¹ * (a'.merge b').n, by positivity, ?_⟩
  rw [mul_smul, Data.merge_state, ha', hb', smul_add, ← mul_smul, ← mul_smul]
  simp only [w, div_eq_inv_mul, smul_smul, mul_assoc]

lemma cone_add {x y : Jet d} (hx : x ∈ cone ρ d k) (hy : y ∈ cone ρ d k) :
    x + y ∈ cone ρ d k := by
  have he : closure (cone ρ d k) = cone ρ d k := closure_closure
  rw [← he]
  refine map_mem_closure₂ (f := (· + ·)) continuous_add hx hy ?_
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  exact mem_closure_image continuousAt_fst (rays_sum hu hv)

lemma cone_smul {x : Jet d} (hx : x ∈ cone ρ d k) {r : ℝ} (hr : 0 < r) :
    r • x ∈ cone ρ d k := by
  refine map_mem_closure (continuous_const_smul r) hx ?_
  rintro _ ⟨u,⟨a,t,ht,rfl⟩,rfl⟩
  exact ⟨_,⟨a,r*t,mul_pos hr ht, rfl⟩, by rw [mul_smul]; rfl⟩

lemma data_cone (a : Data ρ d k) : a.state.1 ∈ cone ρ d k :=
  subset_closure ⟨a.state,⟨a,1,one_pos,one_smul _ _⟩,rfl⟩

def contracts (M : ℝ) (s : State d k) : Prop :=
  M < s.2.2 ∧ ∀ x : Ball d, ∀ w : Y d k, normal w →
    ⟪w, s.2.1 x w⟫ ≤ -M * ‖w‖ ^ 2

lemma perturb_contracts {s t : State d k} {M ε : ℝ}
    (h : contracts (M + ε) s) (he : ‖t - s‖ < ε) : contracts M t := by
  rw [Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at he
  constructor
  · have hh : |t.2.2 - s.2.2| < ε := he.2.2
    linarith [h.1, (abs_lt.mp hh).1]
  intro x w hw
  have hl : ‖(t.2.1 - s.2.1) x‖ < ε :=
    ((t.2.1 - s.2.1).norm_coe_le_norm x).trans_lt he.2.1
  let D := t.2.1 x - s.2.1 x
  have hd := (D.le_opNorm w).trans (mul_le_mul_of_nonneg_right hl.le (norm_nonneg w))
  have hi := (le_abs_self _).trans ((abs_real_inner_le_norm w (D w)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
  simp only [D, sub_apply, inner_sub_right] at hi
  linarith [h.2 x w hw]

/-- A quadratic family can provide any required margin of normal contraction
while contributing arbitrarily little to the tangential jet. -/
def Stabilizes (ρ : ℝ) (d k : ℕ) : Prop :=
  ∀ M ε : ℝ, 0 < ε → ∃ t ∈ rays ρ d k, contracts M t ∧ ‖t.1‖ < ε

lemma add_stabilizer (s t : State d k) {M : ℝ}
    (hs : 0 < s.2.2) (ht : contracts (M + ‖s.2.1‖) t) :
    contracts M (s + t) := by
  constructor
  · change M < s.2.2 + t.2.2
    linarith [ht.1, norm_nonneg s.2.1]
  intro x w hw
  have hh := ((s.2.1 x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (s.2.1.norm_coe_le_norm x) (norm_nonneg w))
  have hi := (le_abs_self _).trans ((abs_real_inner_le_norm w (s.2.1 x w)).trans
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _)))
  change ⟪w, s.2.1 x w + t.2.1 x w⟫ ≤ _
  rw [inner_add_right]
  linarith [ht.2 x w hw]

lemma approximate_closure {E : Type*} [NormedAddCommGroup E] {s : Set E} {x : E}
    (hx : x ∈ closure s) {δ : ℝ} (hd : 0 < δ) : ∃ u ∈ s, ‖u - x‖ < δ := by
  obtain ⟨u,hu,he⟩ := Metric.mem_closure_iff.mp hx δ hd
  rw [dist_comm, dist_eq_norm] at he
  exact ⟨u,hu,he⟩

lemma cone_with_attraction (hs : Stabilizes ρ d k) {x : Jet d} (hx : x ∈ cone ρ d k)
    (M : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ u ∈ rays ρ d k, contracts M u ∧ ‖u.1 - x‖ < δ := by
  obtain ⟨_, ⟨s, hsr, rfl⟩, hclose⟩ := @approximate_closure (Jet d) (inferInstance : NormedAddCommGroup (Jet d)) (Prod.fst '' rays ρ d k) x hx _ (by positivity : 0 < δ / 3)
  have hp : 0 < s.2.2 := by
    obtain ⟨a,c,hc,rfl⟩ := hsr
    change 0 < c * 1
    simpa using hc
  obtain ⟨t, ht, hc, hsmall⟩ := hs (M + δ / 3 + ‖s.2.1‖) (δ / 3) (by positivity)
  obtain ⟨u, hu, hdist⟩ := @approximate_closure (State d k) (inferInstance : NormedAddCommGroup (State d k)) (rays ρ d k) (s+t) (rays_sum hsr ht) _ (by positivity : 0 < δ / 3)
  refine ⟨u,hu,perturb_contracts (add_stabilizer s t hp hc) hdist, ?_⟩
  have hh : ‖u.1 - (s.1 + t.1)‖ < δ / 3 := (le_max_left _ _).trans_lt hdist
  have he : u.1 - x = (u.1 - (s.1 + t.1)) + (s.1 - x) + t.1 := by abel
  rw [he]
  have htri {F : Type} [NormedAddCommGroup F] {a b c : F} (ha : ‖a‖ < δ/3)
      (hb : ‖b‖ < δ/3) (hc : ‖c‖ < δ/3) : ‖a+b+c‖ < δ := by
    linarith [norm_add_le a b, norm_add_le (a+b) c]
  exact htri (F := Jet d) hh hclose hsmall

lemma jet_scale {V : X d → X d} (h : ∀ x : Ball d, ContDiffAt ℝ 1 V x.val) (r : ℝ) :
    jet (fun x => r • V x) (fun x => (h x).const_smul r) = r • jet V h := by
  apply ContinuousMap.ext
  intro x
  apply Prod.ext
  · rfl
  · exact ((h x).differentiableAt one_ne_zero).hasFDerivAt.const_smul r |>.fderiv

lemma realization_of_cone (hs : Stabilizes ρ d k) (M : ℝ) {V : X d → X d}
    (hv : ∀ x : Ball d, ContDiffAt ℝ 1 V x.val) (hx : jet V hv ∈ cone ρ d k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ f : Fin n → Y d k → ℝ, ∃ W : X d → X d,
      Realizes ρ M f W ∧ QuadraticFamily f ∧ ∀ x, ‖x‖ ≤ 1 →
        ‖W x - V x‖ + ‖fderiv ℝ W x - fderiv ℝ V x‖ < ε := by
  obtain ⟨_,⟨a,c,hc,rfl⟩, hctr, he⟩ := cone_with_attraction hs hx M (half_pos hε)
  have hm : M < c * 1 := hctr.1
  rw [mul_one] at hm
  refine ⟨a.n, a.f, (fun x => c • a.view x), ⟨a.adm, a.strict, c, hc, hm, ?_, ?_⟩, a.quad, ?_⟩
  · intro x
    change _ = J d k (c • a.view x)
    rw [map_smul]
    exact congrArg (fun y => c • y) (S_fixed _ (a.fixed x)).symm
  · exact fun x hh w hw => hctr.2 ⟨x,by simpa [Metric.mem_closedBall] using hh⟩ w hw
  · apply jet_estimate (fun x => (a.view_smooth x).const_smul c) hv
    rw [jet_scale a.view_smooth]
    exact he

end Cone

lemma flat_zero : Flat (0 : ℝ × Y d k → X d) :=
  ⟨fun _ => contDiff_const, fun _ => rfl, fun _ => by simp⟩

lemma pack_C_zero (p : Tuning d ρ) (h : Y d k) (i : Fin (8*d)) :
    (pack p h 0 i).C = 0 := by
  have he (j : Fin d) : correction h 0 j = 0 := by
    funext z
    simp [correction]
  have aux (a : Fin d × Fin 2 × Fin 4) :
      (![base p h 0 a.1 a.2.2, (base p h 0 a.1 a.2.2).reflect] a.2.1).C = 0 := by
    rcases a with ⟨j,l,m⟩
    fin_cases l <;> fin_cases m <;> simp [base, core, Atom.reflect, he]
  exact aux (blockEquiv d i)

lemma pack_quad (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1)
    (hs : S d k h = -h) (r : ℝ) : QuadraticFamily (collect (pack p h 0) r) := by
  intro i z z'
  have hv := pack_valid p hh hs flat_zero i
  unfold collect Atom.fn
  rw [loss_hessian hv.sym _ hv.small, loss_hessian hv.sym _ hv.small, pack_C_zero]
  simp

def stabilizingData (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {r : ℝ} (hf : Realizes ρ 0 (collect (pack p h 0) r) (field p h 0 1 r)) :
    Data ρ d k :=
  ⟨_, _, hf.1, pack_quad p hh hs r, hf.2.1, pack_tangent p hh hs flat_zero r⟩

def zeroResponse (p : Tuning d ρ) (h : Y d k) (x : X d) :=
  proj d k (response p h (pad k x, 0))

lemma zeroResponse_flat (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h) :
    zeroResponse p h 0 = 0 ∧ ContDiffAt ℝ 1 (zeroResponse p h) 0 ∧
      fderiv ℝ (zeroResponse p h) 0 = 0 := by
  let L := (J d k).toContinuousLinearMap.prod (0 : X d →L[ℝ] X d)
  have hu : ContDiffAt ℝ 1 (response p h) (L 0) := by
    rw [map_zero]
    exact response_smooth p hh hs _
  have hv := (proj d k).contDiff.contDiffAt.comp 0 (hu.comp 0 L.contDiff.contDiffAt)
  have hd := (proj d k).hasFDerivAt.comp 0
    (((hu.differentiableAt one_ne_zero).hasFDerivAt).comp 0 L.hasFDerivAt)
  change HasFDerivAt (zeroResponse p h) _ 0 at hd
  refine ⟨?_, hv, ?_⟩
  · change proj d k (response p h (L 0)) = _
    rw [map_zero, response_origin p hs]
  · rw [hd.fderiv, map_zero]
    apply ContinuousLinearMap.ext
    intro v
    change proj d k (fderiv ℝ (response p h) 0 (pad k v,0)) = 0
    rw [response_projection p hh hs, smul_zero]

lemma base_out_zero (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {r : ℝ} (hr : 0 < r) (i : Fin d) (x : X d)
    (hf : ∀ j, 1 < ‖gradient ((base p h 0 i j).fn r) (pad k x)‖) :
    (∑ j, (base p h 0 i j).out r (pad k x)) =
      branch (tilt p (axis k i) h) (offset p (axis k i) h) (p.L • h) h i
        (pad k (r • x), 0) := by
  have he (j : Fin 4) : (base p h 0 i j).out r (pad k x) =
      direction ((base p h 0 i j).vec (r,pad k x)) := by
    rw [Atom.out, Function.comp_apply, clip_scaled hr _ (hf j),
      (base_valid p hh hs flat_zero i j).scaled hr]
  have hpad : pad k (r • x) = r • pad k x := (J d k).map_smul r x
  have hc : correction h 0 i = 0 := by funext z; simp [correction]
  simp_rw [he, Fin.sum_univ_four]
  simp [base, core, Atom.vec, hc, branch, argPlus, argPlain, hpad, smul_add, two_smul, add_assoc]

lemma stabilizer_view (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {r : ℝ} (hr : 0 < r)
    (hf : Realizes ρ 0 (collect (pack p h 0) r) (field p h 0 1 r)) (x : Ball d) :
    (stabilizingData p hh hs hf).view =ᶠ[𝓝 x.val]
      fun y => (-((↑(8*d : ℕ) : ℝ)⁻¹) * 2) • zeroResponse p h (r • y) := by
  have ht : ∀ᶠ y in 𝓝 x.val, ∀ i j,
      1 < ‖gradient ((base p h 0 i j).fn r) (pad k y)‖ := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hv := base_valid p hh hs flat_zero i j
    have hc : Continuous (fun y => ‖gradient ((base p h 0 i j).fn r) (pad k y)‖) :=
      ((grad_smooth (loss_smooth _ _ hv.small r)).continuous.comp (J d k).continuous).norm
    exact hc.continuousAt.eventually (lt_mem_nhds (base_strict hf i j _ (ball_bound x)))
  filter_upwards [ht] with y hy
  have he (i : Fin d) := base_out_zero p hh hs hr i y (hy i)
  change proj d k (drift (collect (pack p h 0) r) (pad k y)) = _
  rw [pack_drift p hh hs flat_zero]
  simp only [he, map_neg, map_smul, map_add, proj_S, zeroResponse, response,
    mul_smul, neg_smul, two_smul]

lemma shrinking_jet {H : X d → X d} (h0 : H 0 = 0) (hc : ContDiffAt ℝ 1 H 0)
    (hd : fderiv ℝ H 0 = 0) (a B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (W : X d → X d)
      (hw : ∀ x : Ball d, ContDiffAt ℝ 1 W x.val),
      (∀ x : Ball d, W =ᶠ[𝓝 x.val] (fun y => a • H (r • y))) →
      ‖(B / r) • jet W hw‖ < ε := by
  have h1 : Tendsto (fun y => (B * a) • fderiv ℝ H y) (𝓝 0) (𝓝 0) := by
    simpa [hd] using (hc.continuousAt_fderiv one_ne_zero).tendsto.const_smul (B*a)
  have hu : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : X d) 1,
      DifferentiableAt ℝ H (r • x) ∧ ‖(B * a) • fderiv ℝ H (r • x)‖ < ε / 2 := by
    apply uniform_near (P := fun z => DifferentiableAt ℝ H (z.1 • z.2) ∧
      ‖(B * a) • fderiv ℝ H (z.1 • z.2)‖ < ε / 2) (isCompact_closedBall _ _)
    intro x _
    have ht : Tendsto (fun z : ℝ × X d => z.1 • z.2) (𝓝 (0,x)) (𝓝 0) := by
      have hh : Continuous (fun z : ℝ × X d => z.1 • z.2) := by fun_prop
      simpa only [zero_smul] using (hh.continuousAt (x := (0,x))).tendsto
    exact ht.eventually (((hc.eventually (by simp)).mono
      (fun _ h => h.differentiableAt one_ne_zero)).and
      (h1.norm.eventually (gt_mem_nhds (by simpa using half_pos hε))))
  filter_upwards [self_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds] with r hr hu W hw he
  change 0 < r at hr
  let G := (B / r) • W
  have hdG (x : Ball d) : HasFDerivAt G ((B / r) • fderiv ℝ W x.val) x.val :=
    ((hw x).differentiableAt one_ne_zero).hasFDerivAt.const_smul _
  have hbound (x : Ball d) : ‖fderiv ℝ G x.val‖ ≤ ε / 2 := by
    have hdx := hu x.val x.property
    have hg := ((hdx.1.hasFDerivAt.comp x.val
      ((hasFDerivAt_id x.val).const_smul r)).const_smul a)
    rw [(hdG x).fderiv, (he x).fderiv_eq]
    change HasFDerivAt (fun y => a • H (r • y)) _ x.val at hg
    rw [hg.fderiv]
    convert hdx.2.le using 2
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_smul]
    congr 1
    field_simp
  have hzero : G 0 = 0 := by
    have he0 : W 0 = a • H (r • 0) := (he ⟨0, by simp⟩).eq_of_nhds
    simp [G, he0, h0]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro x
  have hv := (convex_closedBall (0 : X d) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hdG ⟨y,hy⟩).differentiableAt) (fun y hy => hbound ⟨y,hy⟩)
    (show (0 : X d) ∈ Metric.closedBall (0 : X d) 1 by simp) x.property
  rw [hzero, sub_zero, sub_zero] at hv
  have hval := hv.trans (mul_le_of_le_one_right (half_pos hε).le (ball_bound x))
  rw [Prod.norm_def, max_le_iff]
  have hd' := hbound x
  rw [(hdG x).fderiv] at hd'
  exact ⟨hval, hd'⟩

lemma pack_contraction (hd : 0 < d) (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1)
    (hs : S d k h = -h) (M B : ℝ) (hb : 0 < B) (hm : M ≤ B * ((1 - p.a) / 4)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : Y d k) 1,
      ∀ w : Y d k, normal w →
        ⟪w, (B / r) • fderiv ℝ (drift (collect (pack p h 0) r)) z w⟫ ≤ -M * ‖w‖ ^ 2 := by
  let u := pack p h 0
  let A : EndY d k := -(((↑(8*d : ℕ) : ℝ))⁻¹ • ∑ i, (u i).D)
  let μ := (1 - p.a) / 2
  have hμ : 0 < μ := half_pos (sub_pos.mpr p.ha1)
  have ha (w : Y d k) (hw : normal w) : ⟪w, A w⟫ ≤ -μ * ‖w‖ ^ 2 := by
    unfold A u μ
    rw [neg_apply, smul_apply, inner_neg_right, real_inner_smul_right, sum_apply, inner_sum]
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    push_cast
    rw [neg_le, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith [pack_D p hh hs flat_zero w hw]
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ Metric.closedBall (0 : Y d k) 1,
      ‖r⁻¹ • fderiv ℝ (drift (collect u r)) z - A‖ < μ / 2 :=
    uniform_pos (P := fun z => ‖z.1⁻¹ • fderiv ℝ (drift (collect u z.1)) z.2 - A‖ < μ / 2)
      (isCompact_closedBall _ _) (fun z _ => by
        simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
          (collect_limit u (pack_valid p hh hs flat_zero) z) _ (half_pos hμ))
  filter_upwards [self_mem_nhdsWithin, he] with r hr he z hz w hw
  change 0 < r at hr
  have hm' : M * r ≤ B * r * (μ / 2) := by
    unfold μ
    linarith [mul_le_mul_of_nonneg_right hm hr.le]
  have h := scaled_contraction hr (mul_pos hb hr) hm' (he z hz) w (ha w hw)
  rwa [show B * r / r ^ 2 = B / r by field_simp] at h

theorem stabilizes (hd : 0 < d) (hk : 0 < k) (p : Tuning d ρ) : Stabilizes ρ d k := by
  intro M ε hε
  obtain ⟨h,hh,hs⟩ := normal_unit hk d
  let B := (|M| + 1) / ((1 - p.a) / 4)
  have ha : 0 < (1 - p.a) / 4 := by linarith [p.ha1]
  have hb : 0 < B := div_pos (by positivity) ha
  have hm : M ≤ B * ((1 - p.a) / 4) := by
    unfold B
    rw [div_mul_cancel₀ _ ha.ne']
    linarith [le_abs_self M]
  have hscale : ∀ᶠ r in 𝓝 (0 : ℝ), M * r < B :=
    (show Continuous (fun r : ℝ => M * r) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hb))
  obtain ⟨h0,hc,hd0⟩ := zeroResponse_flat p hh hs
  have hj := shrinking_jet h0 hc hd0 (-((↑(8*d : ℕ) : ℝ)⁻¹) * 2) B hε
  have hf := pack_realizes hd p hh hs flat_zero one_pos 0
  have ht := pack_contraction hd p hh hs M B hb hm
  obtain ⟨r,hr,hf,ht,hj,hmr⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin).and
    (hf.and (ht.and (hj.and (hscale.filter_mono nhdsWithin_le_nhds))))).exists
  let a := stabilizingData p hh hs hf
  refine ⟨(B / r) • a.state, ⟨a,B/r,div_pos hb hr,rfl⟩, ⟨?_,?_⟩, ?_⟩
  · change M < B / r * 1
    rw [mul_one]
    exact (lt_div_iff₀ hr).mpr hmr
  · intro x w hw
    have hx : pad k x.val ∈ Metric.closedBall (0 : Y d k) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((J d k).norm_map _).le.trans (ball_bound x)
    exact ht _ hx w hw
  · exact hj a.view a.view_smooth (stabilizer_view p hh hs hr hf)

def smoothJet (V : X d → X d) (hv : ∀ m : ℕ, ContDiff ℝ m V) :=
  jet V (fun _ => (hv 1).contDiffAt)

lemma cone_of_family {H : ℝ × X d → X d}
    (hc : ∀ x : Ball d, ContDiffAt ℝ 1 H (0,x.val))
    (ht : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ u ∈ cone ρ d k, ∀ x : Ball d,
      u x = (H (r,x.val), spatial H (r,x.val)))
    {u : Jet d} (h0 : ∀ x : Ball d, u x = (H (0,x.val), spatial H (0,x.val))) :
    u ∈ cone ρ d k := by
  let JH := fun p => (H p, spatial H p)
  have hc' (x : Ball d) : ContinuousAt JH (0,x.val) :=
    (hc x).continuousAt.prodMk (((hc x).continuousAt_fderiv one_ne_zero).clm_comp
      continuousAt_const)
  have hcl : IsClosed (cone ρ d k) := isClosed_closure
  rw [← hcl.closure_eq]
  apply (Metric.mem_closure_iff (s := cone ρ d k) (a := u)).mpr
  intro ε hε
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : X d) 1,
      ‖JH (r,x) - JH (0,x)‖ < ε / 2 := by
    apply uniform_near (P := fun z => ‖JH z - JH (0,z.2)‖ < ε / 2) (isCompact_closedBall _ _)
    intro x hx
    have ha := hc' ⟨x,hx⟩
    have hb : ContinuousAt (fun z : ℝ × X d => JH (0,z.2)) (0,x) :=
      ContinuousAt.comp (g := JH) (f := fun z : ℝ × X d => ((0 : ℝ),z.2)) (x := (0,x)) ha
        (continuousAt_const.prodMk continuousAt_snd)
    exact (ha.sub hb).norm.eventually (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨r,⟨v,hv,heq⟩,hr⟩ := (ht.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨v,hv,?_⟩
  rw [dist_comm]
  have hi : ‖v - u‖ ≤ ε / 2 := by
    apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
    intro x
    rw [ContinuousMap.sub_apply, heq x, h0 x]
    exact (hr _ x.property).le
  exact (@dist_eq_norm (Jet d) (inferInstance : NormedAddCommGroup (Jet d)).toSeminormedAddCommGroup v u).le.trans_lt (hi.trans_lt (half_lt_self hε))

def gen (E : EndY d k) (b : Y d k) (x : X d) :=
  -(proj d k (direction (b + (pad k x + E (pad k x)))))

lemma gen_smooth (E : EndY d k) (b : Y d k)
    (hb : ∀ x : X d, ‖x‖ ≤ 1 → 1 < ‖pad k x + E (pad k x) + b‖) (x : Ball d) :
    ContDiffAt ℝ 1 (gen E b) x.val := by
  have hc : ContDiff ℝ 1 (fun y => b + (pad k y + E (pad k y))) :=
    contDiff_const.add ((J d k).toContinuousLinearMap.contDiff.add
      (E.contDiff.comp (J d k).toContinuousLinearMap.contDiff))
  have hn : b + (pad k x.val + E (pad k x.val)) ≠ 0 := by
    rw [add_comm]
    exact norm_pos_iff.mp (zero_lt_one.trans (hb _ (ball_bound x)))
  exact ((proj d k).contDiff.contDiffAt.comp _ ((direction_smooth hn 1).comp (f := fun y => b + (pad k y + E (pad k y))) x.val
    hc.contDiffAt)).neg

def genFamily (E : EndY d k) (b h : Y d k) (z : ℝ × X d) :=
  gen E b z.2 - proj d k (direction (h + z.1 • (pad k z.2 - E (pad k z.2) - b)))

lemma genFamily_smooth {E : EndY d k} (b h : Y d k) (hn : ‖h‖ = 1)
    (hb : ∀ x : X d, ‖x‖ ≤ 1 → 1 < ‖pad k x + E (pad k x) + b‖) (x : Ball d) :
    ContDiffAt ℝ 1 (genFamily E b h) (0, x.val) := by
  have hp : ContDiff ℝ 1 (fun z : ℝ × X d => pad k z.2) :=
    (J d k).toContinuousLinearMap.contDiff.comp contDiff_snd
  let F := fun z : ℝ × X d => h + z.1 • (pad k z.2 - E (pad k z.2) - b)
  have hc : ContDiff ℝ 1 F :=
    contDiff_const.add (contDiff_fst.smul ((hp.sub (E.contDiff.comp hp)).sub contDiff_const))
  have hf : F (0,x.val) ≠ 0 := norm_ne_zero_iff.mp (by simp [F,hn])
  exact ((gen_smooth E b hb x).comp (f := Prod.snd) (0,x.val) contDiffAt_snd).sub
    ((proj d k).contDiff.contDiffAt.comp _ ((direction_smooth hf 1).comp _ hc.contDiffAt))

lemma genFamily_zero (E : EndY d k) (b h : Y d k) (hs : S d k h = -h) :
    (fun x => genFamily E b h (0,x)) = gen E b := by
  have hp : proj d k h = 0 := by
    apply ext_inner_left ℝ
    intro y
    rw [proj_inner, S_orthogonal hs, inner_zero_right]
  funext x
  simp [genFamily, direction, hp]

lemma genFamily_value {E : EndY d k} (he : SymmOp E) (b h : Y d k)
    {r : ℝ} (hr : 0 < r) (x : X d)
    (hb : 1 < ‖pad k x + E (pad k x) + b‖)
    (hc : 1 < ‖pad k x + (-E) (pad k x) + (r⁻¹ • h - b)‖) :
    (2 : ℝ) • proj d k (drift (four E b (r⁻¹ • h - b)) (pad k x)) =
      genFamily E b h (r,x) := by
  have h1 := clip_scaled one_pos _ hb
  rw [one_smul, add_comm (pad k x + E (pad k x)) b] at h1
  have h2 := clip_scaled hr _ hc
  rw [show r • (pad k x + (-E) (pad k x) + (r⁻¹ • h - b)) =
    h + r • (pad k x - E (pad k x) - b) by
      simp only [neg_apply, smul_add, smul_sub, smul_neg, smul_inv_smul₀ hr.ne']
      abel] at h2
  rw [four_field he]
  simp only [map_neg, map_smul, map_add, proj_S, genFamily, gen]
  rw [add_comm (pad k x + E (pad k x)) b, h1, h2]
  module

theorem generator_mem (hk : 0 < k) {E : EndY d k} (he : SymmOp E) (hE : ‖E‖ ≤ ρ)
    (b : Y d k) (hb : ∀ x : X d, ‖x‖ ≤ 1 → 1 < ‖pad k x + E (pad k x) + b‖) :
    jet (gen E b) (gen_smooth E b hb) ∈ cone ρ d k := by
  obtain ⟨h,hn,hs⟩ := normal_unit hk d
  apply cone_of_family (genFamily_smooth b h hn hb)
  · have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 + ‖E‖ + ‖b‖ < r⁻¹ :=
      tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop _)
    filter_upwards [self_mem_nhdsWithin, hr] with r hpos hr
    change 0 < r at hpos
    obtain ⟨ha,hq,hc,ht⟩ := four_large_offset he hE b hb h hn hs hr
    let a : Data ρ d k := ⟨4, four E b (r⁻¹ • h - b), ha, hq, hc, four_tangent he _ _⟩
    refine ⟨(2 : ℝ) • a.state.1, cone_smul (data_cone a) (by norm_num), ?_⟩
    intro x
    have hc' : 1 < ‖pad k x.val + (-E) (pad k x.val) + (r⁻¹ • h - b)‖ := by
      have hj : 1 < ‖gradient (quad (-E) (r⁻¹ • h - b)) (pad k x.val)‖ :=
        hc 2 x.val (ball_bound x)
      rwa [quad_gradient he.neg] at hj
    let D := fun y : X d => pad k y + E (pad k y) + b
    let F := fun z : ℝ × X d => pad k z.2 + (-E) (pad k z.2) + (z.1⁻¹ • h - b)
    have hp : Continuous (pad (d := d) k) := (J d k).continuous
    have hD : Continuous D := by unfold D; fun_prop
    have hF : ContinuousAt F (r,x.val) := by
      unfold F
      fun_prop (disch := exact hpos.ne')
    have hq' : ContDiffAt ℝ 1 (genFamily E b h) (r,x.val) := by
      have hm : h + r • (pad k x.val - E (pad k x.val) - b) ≠ 0 := by
        have hn' := smul_ne_zero hpos.ne' (norm_pos_iff.mp (zero_lt_one.trans hc'))
        rw [show h + r • (pad k x.val - E (pad k x.val) - b) =
          r • (pad k x.val + (-E) (pad k x.val) + (r⁻¹ • h - b)) by
            simp only [neg_apply, smul_add, smul_sub, smul_neg, smul_inv_smul₀ hpos.ne']
            abel]
        exact hn'
      have hpad : ContDiff ℝ 1 (fun z : ℝ × X d => pad k z.2) :=
        (J d k).toContinuousLinearMap.contDiff.comp contDiff_snd
      exact ((gen_smooth E b hb x).comp (f := Prod.snd) (r,x.val) contDiffAt_snd).sub
        ((proj d k).contDiff.contDiffAt.comp _ ((direction_smooth hm 1).comp (f := fun z : ℝ × X d => h + z.1 • (pad k z.2 - E (pad k z.2) - b)) (r,x.val)
          (contDiffAt_const.add (contDiffAt_fst.smul
            ((hpad.contDiffAt.sub (E.contDiff.comp hpad).contDiffAt).sub contDiffAt_const)))))
    have hcv : ContinuousAt (fun y => F (r,y)) x.val :=
      hF.comp (f := fun y => (r,y)) (by fun_prop)
    have heq : (2 : ℝ) • a.view =ᶠ[𝓝 x.val] fun y => genFamily E b h (r,y) := by
      filter_upwards [hD.continuousAt.norm.eventually (lt_mem_nhds (hb _ (ball_bound x))),
        hcv.norm.eventually (lt_mem_nhds hc')] with y hy hy'
      exact genFamily_value he b h hpos y hy hy'
    apply Prod.ext
    · exact heq.eq_of_nhds
    · exact (((a.view_smooth x).differentiableAt one_ne_zero).hasFDerivAt.const_smul
        (2 : ℝ)).unique ((slice_spatial (hq'.differentiableAt one_ne_zero)).congr_of_eventuallyEq heq)
  · intro x
    have hh := slice_spatial ((genFamily_smooth b h hn hb x).differentiableAt one_ne_zero)
    rw [genFamily_zero E b h hs] at hh
    exact Prod.ext (congrFun (genFamily_zero E b h hs) x.val).symm hh.fderiv

/-! ### Reducing smooth density to polynomial tests -/

inductive Test : (X d → ℝ) → Prop
  | const (a : ℝ) : Test (fun _ => a)
  | linear (L : X d →L[ℝ] ℝ) : Test L
  | add {f g : X d → ℝ} : Test f → Test g → Test (fun x => f x + g x)
  | mul {f g : X d → ℝ} : Test f → Test g → Test (fun x => f x * g x)

lemma Test.smooth {f : X d → ℝ} (hf : Test f) : ContDiff ℝ 1 f := by
  induction hf with
  | const => exact contDiff_const
  | linear L => exact L.contDiff
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

lemma Test.shift {f : X d → ℝ} (hf : Test f) (y : X d) : Test (fun x => f (x-y)) := by
  induction hf with
  | const => exact Test.const _
  | linear L =>
    simp only [map_sub]
    exact (Test.linear L).add (Test.const (-L y))
  | add _ _ hf hg => exact hf.add hg
  | mul _ _ hf hg => exact hf.mul hg

def testAlgebra (d : ℕ) : Subalgebra ℝ C(X d, ℝ) where
  carrier := {f | Test (d := d) f}
  mul_mem' := fun hf hg => Test.mul hf hg
  add_mem' := fun hf hg => Test.add hf hg
  zero_mem' := Test.const 0
  one_mem' := Test.const 1
  algebraMap_mem' := fun r => Test.const r

lemma test_separates (d : ℕ) : (testAlgebra d).SeparatesPoints := by
  intro x y hxy
  let L := innerSL ℝ (x-y)
  refine ⟨_, ⟨⟨L, L.continuous⟩, Test.linear L, rfl⟩, ?_⟩
  change L x ≠ L y
  intro h
  have he : ⟪x-y,x-y⟫ = 0 := by
    change L (x-y) = 0
    rw [map_sub,h,sub_self]
  exact hxy (sub_eq_zero.mp (inner_self_eq_zero.mp he))

lemma moments_determine {g : X d → ℝ} (hc : Continuous g) (hs : HasCompactSupport g)
    (hz : ∀ f : X d → ℝ, Test f → (∫ x, f x * g x) = 0) : g 0 = 0 := by
  by_contra h0
  have hi : Integrable (fun x => g x * g x) :=
    (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right
  have hp := integral_pos_of_integrable_nonneg_nonzero (hc.mul hc) hi
    (fun x => mul_self_nonneg _) (mul_ne_zero h0 h0)
  let A := ∫ x, g x * g x
  let B := ∫ x, ‖g x‖
  have hB : 0 ≤ B := integral_nonneg (fun x => norm_nonneg _)
  let δ := A / (B + 1)
  have hd : 0 < δ := div_pos hp (by positivity)
  obtain ⟨f,hf,he⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    (test_separates d) ⟨g,hc⟩ hs hd
  have hi' : Integrable (fun x => f x * g x) :=
    (f.continuous.mul hc).integrable_of_hasCompactSupport hs.mul_left
  have hg := hc.integrable_of_hasCompactSupport (μ := volume) hs
  have hle : A ≤ δ * B := by
    unfold A B
    rw [← integral_const_mul, ← sub_zero (∫ x, g x * g x), ← hz f hf,
      ← integral_sub hi hi']
    apply integral_mono (hi.sub hi') (hg.norm.const_mul δ)
    intro x
    change g x * g x - f x * g x ≤ δ * ‖g x‖
    by_cases hx : g x = 0
    · simp [hx]
    have hh : ‖f x - g x‖ < δ := he x (subset_tsupport g hx)
    rw [norm_sub_rev] at hh
    rw [← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hh.le (abs_nonneg _))
  have he' : δ * (B+1) = A := div_mul_cancel₀ _ (by positivity)
  linarith

def transJet (V : X d → X d) (hv : ContDiff ℝ 1 V) (z : X d) : Jet d where
  toFun x := (V (x.val - z), fderiv ℝ V (x.val - z))
  continuous_toFun := (hv.continuous.comp (continuous_subtype_val.sub continuous_const)).prodMk
    ((hv.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.sub continuous_const))

lemma transJet_cont (V : X d → X d) (hv : ContDiff ℝ 1 V) : Continuous (transJet V hv) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun z : X d × Ball d => z.2.val - z.1) := by fun_prop
  exact (hv.continuous.comp h).prodMk ((hv.continuous_fderiv one_ne_zero).comp h)

lemma transJet_support (V : X d → X d) (hv : ContDiff ℝ 1 V) (hs : HasCompactSupport V) :
    HasCompactSupport (transJet V hv) := by
  have hk : IsCompact (Metric.closedBall (0 : X d) 1 ×ˢ tsupport V) :=
    (isCompact_closedBall _ _).prod hs
  apply HasCompactSupport.intro (hk.image (show Continuous (fun p : X d × X d => p.1 - p.2)
    from continuous_fst.sub continuous_snd))
  intro z hz
  apply ContinuousMap.ext
  intro x
  have hn : x.val - z ∉ tsupport V := fun h => hz
    ⟨(x.val,x.val-z), ⟨x.property,h⟩, sub_sub_cancel _ _⟩
  have he := notMem_tsupport_iff_eventuallyEq.mp hn
  change (V (x.val-z), fderiv ℝ V (x.val-z)) = (0,0)
  rw [he.eq_of_nhds, he.fderiv_eq]
  simp

def testJet {f : X d → ℝ} (hf : Test f) (v : X d) :=
  jet (fun x => f x • v) (fun _ => hf.smooth.contDiffAt.smul contDiffAt_const)

lemma testJet_value {f : X d → ℝ} (hf : Test f) (v : X d) (x : Ball d) :
    testJet hf v x = (f x.val • v, (fderiv ℝ f x.val).smulRight v) := by
  apply Prod.ext
  · rfl
  · exact ((hf.smooth.differentiable one_ne_zero x.val).hasFDerivAt.smul_const v).fderiv

lemma shifted_testJet {f : X d → ℝ} (hf : Test f) (v y : X d) (x : Ball d) :
    testJet (hf.shift y) v x =
      (f (x.val-y) • v, (fderiv ℝ f (x.val-y)).smulRight v) := by
  rw [testJet_value]
  have he : fderiv ℝ (fun z => f (z - y)) x.val = fderiv ℝ f (x.val-y) := by
    have h := (hf.smooth.differentiable one_ne_zero (x.val-y)).hasFDerivAt.comp x.val
      ((hasFDerivAt_id x.val).sub_const y)
    exact h.fderiv
  rw [he]

lemma kernel_cont {f : X d → ℝ} (hf : Test f) {V : X d → X d} (hv : ContDiff ℝ 1 V) :
    Continuous (fun z => testJet (hf.shift z) (V z)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [shifted_testJet hf]
  have h : Continuous (fun z : X d × Ball d => z.2.val - z.1) := by fun_prop
  exact ((hf.smooth.continuous.comp h).smul (hv.continuous.comp continuous_fst)).prodMk
    ((ContinuousLinearMap.smulRightL ℝ (X d) (X d)).continuous₂.comp
      (((hf.smooth.continuous_fderiv one_ne_zero).comp h).prodMk (hv.continuous.comp continuous_fst)))

lemma kernel_support {f : X d → ℝ} (hf : Test f) {V : X d → X d}
    (hs : HasCompactSupport V) : HasCompactSupport (fun z => testJet (hf.shift z) (V z)) := by
  apply HasCompactSupport.intro hs
  intro z hz
  apply ContinuousMap.ext
  intro x
  rw [shifted_testJet hf, image_eq_zero_of_notMem_tsupport hz]
  simp

lemma kernel_parts {f : X d → ℝ} (hf : Test f) {V : X d → X d}
    (hv : ContDiff ℝ 1 V) (hs : HasCompactSupport V) (x w : X d) :
    (∫ y, f (x-y) • fderiv ℝ V y w) = ∫ y, fderiv ℝ f (x-y) w • V y := by
  let g (y : X d) := f (x-y)
  have hg (y : X d) : HasFDerivAt g (-(fderiv ℝ f (x-y))) y := by
    have ht := (hf.smooth.differentiable one_ne_zero (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)
    convert ht using 1
    · rfl
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hc : ContDiff ℝ 1 g := hf.smooth.comp (contDiff_const.sub contDiff_id)
  have h1 : Integrable (fun y => fderiv ℝ g y w • V y) :=
    (((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul
      hv.continuous).integrable_of_hasCompactSupport hs.smul_left
  have h2 : Integrable (fun y => g y • fderiv ℝ V y w) :=
    (hc.continuous.smul ((hv.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ w).smul_left
  have h3 : Integrable (fun y => g y • V y) :=
    (hc.continuous.smul hv.continuous).integrable_of_hasCompactSupport hs.smul_left
  have hi := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h1 h2 h3
    (fun y _ => (hg y).differentiableAt) (fun y _ => hv.differentiable one_ne_zero y)
  simp_rw [fun y => (hg y).fderiv, neg_apply, neg_smul, integral_neg, neg_neg] at hi
  exact hi

section JetIntegration
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 900000

lemma integrate_compact {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : X d → F} (hc : Continuous U) (hs : HasCompactSupport U) :
    ∃ u : F, (∀ L : F →L[ℝ] ℝ, L u = ∫ z, L (U z)) ∧
      (∀ L : F →L[ℝ] X d, L u = ∫ z, L (U z)) := by
  have hi : Integrable U := hc.integrable_of_hasCompactSupport hs
  exact ⟨∫ z, U z, fun L => (L.integral_comp_comm hi).symm,
    fun L => (L.integral_comp_comm hi).symm⟩

lemma integrate_continuous_map {K F : Type} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : X d → C(K,F)} (hc : Continuous U) (hs : HasCompactSupport U) :
    ∃ u : C(K,F), (∀ L : C(K,F) →L[ℝ] ℝ, L u = ∫ z, L (U z)) ∧
      (∀ L : C(K,F) →L[ℝ] X d, L u = ∫ z, L (U z)) :=
  @integrate_compact d C(K,F) inferInstance inferInstance inferInstance U hc hs

lemma jet_integral_eq {U W : X d → Jet d} (hu : Continuous U) (hu' : HasCompactSupport U)
    (hw : Continuous W) (hw' : HasCompactSupport W)
    (h0 : ∀ x : Ball d, (∫ z, (U z x).1) = ∫ z, (W z x).1)
    (h1 : ∀ (x : Ball d) (v : X d), (∫ z, (U z x).2 v) = ∫ z, (W z x).2 v)
    (L : Jet d →L[ℝ] ℝ) : (∫ z, L (U z)) = ∫ z, L (W z) := by
  obtain ⟨u,hu₀,hu₁⟩ := integrate_continuous_map hu hu'
  obtain ⟨w,hw₀,hw₁⟩ := integrate_continuous_map hw hw'
  rw [← hu₀ L, ← hw₀ L]
  apply congrArg L
  apply ContinuousMap.ext
  intro x
  let A : Jet d →L[ℝ] X d := (ContinuousLinearMap.fst ℝ (X d) (EndX d)).comp
    (ContinuousMap.evalCLM ℝ x)
  apply Prod.ext
  · change A u = A w
    rw [hu₁, hw₁]
    exact h0 x
  apply ContinuousLinearMap.ext
  intro v
  let B : Jet d →L[ℝ] X d := ((ContinuousLinearMap.apply ℝ (X d) v).comp
    (ContinuousLinearMap.snd ℝ (X d) (EndX d))).comp (ContinuousMap.evalCLM ℝ x)
  change B u = B w
  rw [hu₁, hw₁]
  exact h1 x v

lemma jet_convolution {f : X d → ℝ} (hf : Test f) {V : X d → X d}
    (hv : ContDiff ℝ 1 V) (hs : HasCompactSupport V) (L : Jet d →L[ℝ] ℝ) :
    (∫ z, L (f z • transJet V hv z)) = ∫ y, L (testJet (hf.shift y) (V y)) := by
  have h1 : Continuous (fun z => f z • transJet V hv z) :=
    hf.smooth.continuous.smul (transJet_cont V hv)
  have h2 : HasCompactSupport (fun z => f z • transJet V hv z) :=
    HasCompactSupport.intro (transJet_support V hv hs) (fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz]
      exact smul_zero (A := Jet d) (f z))
  apply jet_integral_eq h1 h2 (kernel_cont hf hv) (kernel_support hf hs)
  · intro x
    simp only [shifted_testJet hf]
    change (∫ z, f z • V (x.val-z)) = ∫ y, f (x.val-y) • V y
    rw [← integral_sub_left_eq_self (fun z => f z • V (x.val-z)) volume x.val]
    simp
  · intro x v
    simp only [shifted_testJet hf]
    change (∫ z, f z • fderiv ℝ V (x.val-z) v) = ∫ y, fderiv ℝ f (x.val-y) v • V y
    rw [← integral_sub_left_eq_self (fun z => f z • fderiv ℝ V (x.val-z) v) volume x.val]
    simp_rw [sub_sub_cancel]
    exact kernel_parts hf hv hs _ _

/-- Test the functional on translates of a compactly supported field.
Integration by parts transfers spatial derivatives to the test polynomial.
Stone–Weierstrass then detects the value at the zero translation. -/
lemma annihilate_compact (L : Jet d →L[ℝ] ℝ)
    (hl : ∀ {f : X d → ℝ} (hf : Test f) (v : X d), L (testJet hf v) = 0)
    {V : X d → X d} (hv : ContDiff ℝ 1 V) (hs : HasCompactSupport V) :
    L (transJet V hv 0) = 0 := by
  apply moments_determine (g := L ∘ transJet V hv)
    (L.continuous.comp (transJet_cont V hv)) ((transJet_support V hv hs).comp_left L.map_zero)
  intro f hf
  simpa [hl] using jet_convolution hf hv hs L

lemma annihilate_smooth (L : Jet d →L[ℝ] ℝ)
    (hl : ∀ {f : X d → ℝ} (hf : Test f) (v : X d), L (testJet hf v) = 0)
    (V : X d → X d) (hv : ∀ m : ℕ, ContDiff ℝ m V) :
    L (smoothJet V hv) = 0 := by
  let χ : ContDiffBump (0 : X d) := ⟨2, 3, by norm_num, by norm_num⟩
  let W : X d → X d := (χ : X d → ℝ) • V
  have hw : ContDiff ℝ 1 W := χ.contDiff.smul (hv 1)
  have hs : HasCompactSupport W := χ.hasCompactSupport.smul_right
  have he : smoothJet V hv = transJet W hw 0 := by
    apply ContinuousMap.ext
    intro x
    have hx : x.val ∈ Metric.ball (0 : X d) χ.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (ball_bound x).trans_lt (by change (1 : ℝ) < 2; norm_num)
    have hh : W =ᶠ[𝓝 x.val] V := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with z hz
      simp [W, show χ z = 1 from hz]
    change (V x.val, fderiv ℝ V x.val) = (W (x.val-0), fderiv ℝ W (x.val-0))
    rw [sub_zero, hh.eq_of_nhds, hh.fderiv_eq]
  rw [he]
  exact annihilate_compact L hl hw hs

lemma cone_convex (ρ : ℝ) (d k : ℕ) : Convex ℝ (cone ρ d k) := by
  intro x hx y hy a b ha hb hab
  rcases ha.eq_or_lt with h|h
  · subst a
    rw [zero_add] at hab
    rw [hab, one_smul, show (0 : ℝ) • x = 0 from zero_smul ℝ x, zero_add]
    exact hy
  rcases hb.eq_or_lt with h'|h'
  · subst b
    rw [add_zero] at hab
    rw [hab, one_smul, show (0 : ℝ) • y = 0 from zero_smul ℝ y, add_zero]
    exact hx
  exact cone_add (cone_smul hx h) (cone_smul hy h')

def Polar (ρ : ℝ) (k : ℕ) (L : Jet d →L[ℝ] ℝ) : Prop := ∀ x ∈ cone ρ d k, L x ≤ 0

lemma cone_separation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hconv : Convex ℝ s) (hcl : IsClosed s) (hne : s.Nonempty)
    (hsc : ∀ x ∈ s, ∀ r : ℝ, 0 < r → r • x ∈ s)
    {v : E} (h : ∀ L : E →L[ℝ] ℝ, (∀ x ∈ s, L x ≤ 0) → L v = 0) : v ∈ s := by
  by_contra hn
  obtain ⟨L,u,hu,hv⟩ := geometric_hahn_banach_closed_point hconv hcl hn
  have hp : ∀ x ∈ s, L x ≤ 0 := by
    intro x hx
    by_contra! hx'
    have hm := hu _ (hsc x hx _ (show 0 < (|u| + 1) / L x from div_pos (by positivity) hx'))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx'.ne'] at hm
    linarith [le_abs_self u]
  rw [h L hp] at hv
  obtain ⟨x,hx⟩ := hne
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).smul_const x
  have hz : (0 : E) ∈ s := hcl.mem_of_tendsto ht
    (eventually_mem_nhdsWithin.mono (fun _ hr => hsc x hx _ hr))
  exact (hu 0 hz).not_ge (by rw [map_zero]; exact hv.le)

lemma polynomial_suffices (hs : Stabilizes ρ d k)
    (ht : ∀ L : Jet d →L[ℝ] ℝ, Polar ρ k L →
      ∀ {f : X d → ℝ} (hf : Test f) (v : X d), L (testJet hf v) = 0)
    (V : X d → X d) (hv : ∀ m : ℕ, ContDiff ℝ m V) :
    smoothJet V hv ∈ cone ρ d k := by
  obtain ⟨s,hs',_,_⟩ := hs 0 1 one_pos
  have hx : s.1 ∈ cone ρ d k := subset_closure ⟨s,hs',rfl⟩
  exact cone_separation (E := Jet d) (s := cone ρ d k) (cone_convex ρ d k)
    (show IsClosed (cone ρ d k) from isClosed_closure) ⟨_,hx⟩ (fun _ hy _ hr => cone_smul hy hr)
    (fun L hl => annihilate_smooth L (ht L hl) V hv)

end JetIntegration

/-- Extend the action on C¹ fields linearly, so that polynomial identities
can be manipulated without smoothness proofs at every operation. -/
abbrev FieldDual (d : ℕ) := (X d → X d) →ₗ[ℝ] ℝ

def regular (d : ℕ) : Submodule ℝ (X d → X d) where
  carrier := {f | ∀ x : Ball d, ContDiffAt ℝ 1 f x.val}
  add_mem' hf hg x := (hf x).add (hg x)
  smul_mem' a _f hf x := (hf x).const_smul a
  zero_mem' _x := contDiffAt_const

def jetLinear (d : ℕ) : regular d →ₗ[ℝ] Jet d where
  toFun f := jet f.val f.property
  map_smul' a f := jet_scale f.property a
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    exact Prod.ext rfl (((f.property x).differentiableAt one_ne_zero).hasFDerivAt.add
      ((g.property x).differentiableAt one_ne_zero).hasFDerivAt).fderiv

def ExtendsJet (L : Jet d →L[ℝ] ℝ) (D : FieldDual d) :=
  ∀ (f : X d → X d) (h : ∀ x : Ball d, ContDiffAt ℝ 1 f x.val), D f = L (jet f h)

lemma extend_jet (L : Jet d →L[ℝ] ℝ) : ∃ D : FieldDual d, ExtendsJet L D := by
  obtain ⟨D,hD⟩ := (L.toLinearMap.comp (jetLinear d)).exists_extend
  exact ⟨D, fun f hf => DFunLike.congr_fun hD (⟨f,hf⟩ : regular d)⟩

def MomentZero (D : FieldDual d) (n : ℕ) : Prop :=
  ∀ (l : X d →L[ℝ] ℝ) (v : X d), D (fun x => l x ^ n • v) = 0

lemma coeff_vanish (c : ℕ → ℝ) {n : ℕ} (h : ∀ t : ℝ, ∑ i ∈ Finset.range n, c i * t ^ i = 0)
    {j : ℕ} (hj : j < n) : c j = 0 := by
  let p := ∑ i ∈ Finset.range n, Polynomial.C (c i) * Polynomial.X ^ i
  have he : p = 0 := by
    apply Polynomial.funext
    intro t
    simp [p, Polynomial.eval_finsetSum, h]
  have hc := congrArg (fun q : Polynomial ℝ => q.coeff j) he
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hj] using hc

def Kills (D : FieldDual d) (v : X d) (g : X d → ℝ) : Prop :=
  ∀ (l : X d →L[ℝ] ℝ) (n : ℕ), D (fun x => (g x * l x ^ n) • v) = 0

lemma kill_step {D : FieldDual d} {v : X d} {g : X d → ℝ} {n : ℕ}
    (hg : ∀ l : X d →L[ℝ] ℝ, D (fun x => (g x * l x ^ (n+1)) • v) = 0)
    (m l : X d →L[ℝ] ℝ) : D (fun x => (g x * m x * l x ^ n) • v) = 0 := by
  let F := fun i : ℕ => fun x : X d =>
    (g x * (m x ^ i * l x ^ (n+1-i) * ((n+1).choose i : ℝ))) • v
  have he (t : ℝ) :
      (fun x => (g x * (t • m + l) x ^ (n+1)) • v) =
        ∑ i ∈ Finset.range (n+2), t ^ i • F i := by
    funext x
    simp only [add_apply, smul_apply, smul_eq_mul, add_pow, mul_pow, Finset.mul_sum,
      Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, F, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ring
  have hc (t : ℝ) : ∑ i ∈ Finset.range (n+2), D (F i) * t ^ i = 0 := by
    have hh := hg (t • m + l)
    rw [he, map_sum] at hh
    simpa only [map_smul, smul_eq_mul, mul_comm (D _)] using hh
  have h1 := coeff_vanish _ hc (show 1 < n+2 by omega)
  have hf : F 1 = ((n+1 : ℕ) : ℝ) • (fun x => (g x * m x * l x ^ n) • v) := by
    funext x
    simp only [F, Pi.smul_apply, smul_smul, Nat.choose_one_right, pow_one, Nat.add_sub_cancel]
    congr 1
    ring
  rw [hf, map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

lemma Kills.mul_linear {D : FieldDual d} {v : X d} {g : X d → ℝ} (hg : Kills D v g)
    (m : X d →L[ℝ] ℝ) : Kills D v (fun x => g x * m x) :=
  fun l n => kill_step (fun t => hg t (n+1)) m l

lemma Test.kills {f : X d → ℝ} (hf : Test f) {D : FieldDual d} {v : X d}
    {g : X d → ℝ} (hg : Kills D v g) : Kills D v (fun x => g x * f x) := by
  induction hf generalizing g with
  | const a =>
    intro l n
    have he : (fun x => (g x * a * l x ^ n) • v) = a • (fun x => (g x * l x ^ n) • v) := by
      funext x
      simp only [Pi.smul_apply, smul_smul]
      congr 1
      ring
    rw [he, map_smul, hg l n, smul_zero]
  | linear m => exact hg.mul_linear m
  | @add a b h1 h2 ih1 ih2 =>
    intro l n
    have he : (fun x => (g x * (a x + b x) * l x ^ n) • v) =
        (fun x => (g x * a x * l x ^ n) • v) + (fun x => (g x * b x * l x ^ n) • v) := by
      funext x
      simp only [mul_add, add_mul, add_smul, Pi.add_apply]
    rw [he, map_add, ih1 hg l n, ih2 hg l n, add_zero]
  | mul h1 h2 ih1 ih2 =>
    simpa only [mul_assoc] using ih2 (ih1 hg)

lemma moments_to_tests {D : FieldDual d} (h : ∀ n, MomentZero D n)
    {f : X d → ℝ} (hf : Test f) (v : X d) : D (fun x => f x • v) = 0 := by
  have h1 : Kills D v (fun _ => 1) := fun l n => by simpa using h n l v
  simpa using hf.kills h1 0 0

/-! ### Differentiation of a smooth parameter family in the first-jet norm -/

def timeD (F : ℝ × X d → X d) (z : ℝ × X d) := fderiv ℝ F z (1,0)

def Smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) := ∀ n : ℕ, ContDiff ℝ n f

lemma Smooth.time {F : ℝ × X d → X d} (hf : Smooth F) : Smooth (timeD F) := by
  intro m
  exact ((hf (m+1)).fderiv_right (m := m) (by simp)).clm_apply contDiff_const

lemma Smooth.slice {F : ℝ × X d → X d} (hf : Smooth F) (t : ℝ) :
    Smooth (fun x => F (t,x)) :=
  fun m => (hf m).comp (contDiff_const.prodMk contDiff_id)

def remainder (F : ℝ × X d → X d) (t : ℝ) (z : ℝ × X d) :=
  F (t + z.1,z.2) - F (t,z.2) - z.1 • timeD F (t,z.2)

lemma remainder_flat {F : ℝ × X d → X d} (hf : Smooth F) (t : ℝ) :
    Flat (remainder F t) := by
  have hc : Smooth (remainder F t) := fun m =>
    (((hf m).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)).sub
      ((hf.slice t m).comp contDiff_snd)).sub (contDiff_fst.smul
        ((hf.time.slice t m).comp contDiff_snd))
  refine ⟨hc, fun x => by simp [remainder], ?_⟩
  intro x
  have hd := slice_time ((hc 1).differentiable (by simp) (0,x))
  have hi := hasDerivAt_id' (0 : ℝ)
  have hg := ((hf 1).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hi.const_add t).prodMk (hasDerivAt_const 0 x)) (by simp)
  have hh := (hg.sub_const (F (t,x))).sub (hi.smul_const (timeD F (t,x)))
  exact hd.unique (show HasDerivAt (fun r => remainder F t (r,x)) 0 0 from by
    simpa only [one_smul, timeD, sub_self] using! hh)

lemma norm_limit_zero {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[≠] (0 : ℝ), ‖f r‖ < ε) :
    Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  simpa only [Metric.tendsto_nhds, dist_zero_right] using h

lemma flat_jet_limit {F : ℝ × X d → X d} (hf : Flat F) :
    Tendsto (fun r => r⁻¹ • smoothJet (fun x => F (r,x)) ((show Smooth F from hf.smooth).slice r))
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  apply norm_limit_zero (E := Jet d)
  intro ε hε
  have hk := isCompact_closedBall (0 : X d) 1
  filter_upwards [hf.uniform_ne hk (half_pos hε), hf.spatial_flat.uniform_ne hk (half_pos hε)]
    with r hr hs
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
  intro x
  rw [Prod.norm_def, max_le_iff]
  have hh := hs x.val x.property
  rw [← (slice_spatial (hf.diff (r,x.val))).fderiv] at hh
  exact ⟨hr x.val x.property, hh⟩

lemma ExtendsJet.smooth_eq {L : Jet d →L[ℝ] ℝ} {D : FieldDual d} (he : ExtendsJet L D)
    {f : X d → X d} (hf : Smooth f) : D f = L (smoothJet f hf) :=
  he _ _

lemma ExtendsJet.derivative {L : Jet d →L[ℝ] ℝ} {D : FieldDual d} (he : ExtendsJet L D)
    {F : ℝ × X d → X d} (hf : Smooth F) (t : ℝ) :
    HasDerivAt (fun s => D (fun x => F (s,x))) (D (fun x => timeD F (t,x))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hr := remainder_flat hf t
  have ht := (L.continuous.continuousAt.tendsto.comp (flat_jet_limit hr))
  rw [map_zero] at ht
  rw [← tendsto_sub_nhds_zero_iff]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change r ≠ 0 at hr'
  rw [Function.comp_apply, map_smul, ← he.smooth_eq]
  have eq : (fun x => remainder F t (r,x)) = (fun x => F (t+r,x)) - (fun x => F (t,x)) -
      r • (fun x => timeD F (t,x)) := rfl
  rw [eq, map_sub, map_sub, map_smul, smul_sub, inv_smul_smul₀ hr']

def timeIter (F : ℝ × X d → X d) (n : ℕ) := timeD^[n] F

lemma Smooth.iter {F : ℝ × X d → X d} (hf : Smooth F) (n : ℕ) : Smooth (timeIter F n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [timeIter, Function.iterate_succ_apply']
    exact ih.time

lemma timeIter_eq {F : ℝ × X d → X d} (hf : Smooth F) (n : ℕ) (t : ℝ) (x : X d) :
    timeIter F n (t,x) = iteratedDeriv n (fun s => F (s,x)) t := by
  induction n generalizing t with
  | zero => simp [timeIter]
  | succ n ih =>
    rw [iteratedDeriv_succ, ← show (fun r => timeIter F n (r,x)) =
      iteratedDeriv n (fun s => F (s,x)) from funext ih,
      (slice_time (((hf.iter n) 1).differentiable (by simp) (t,x))).deriv]
    rw [timeIter, Function.iterate_succ_apply']
    rfl

lemma first_nonzero_sign (f : ℕ → ℝ → ℝ)
    (hd : ∀ n t, HasDerivAt (f n) (f (n+1) t) t) (n : ℕ)
    (hz : ∀ m < n, f m 0 = 0)
    (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f 0 t) : 0 ≤ f n 0 := by
  have hc (i : ℕ) : Continuous (f i) := continuous_iff_continuousAt.mpr
    (fun t => (hd i t).continuousAt)
  by_contra! hn
  have hdown (m : ℕ) (hm : m < n)
      (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (m+1) t < 0) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), f m t < 0 := by
    obtain ⟨δ,hδ,hneg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
      with t ht ht'
    change 0 < t at ht
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (f m) (f (m+1)) ht
      (hc _).continuousOn (fun s _ => hd m s)
    have hlt : f (m+1) s < 0 := hneg ⟨hs.1,hs.2.trans ht'⟩
    rw [he, hz m hm, sub_zero, sub_zero] at hlt
    exact (div_neg_iff.mp hlt).resolve_left (by intro h; linarith [h.2]) |>.1
  have hnext (m : ℕ) (hm : m ≤ n) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f m t < 0 := by
    induction hm using Nat.decreasingInduction with
    | self => exact ((hc n).continuousAt.eventually (gt_mem_nhds hn)).filter_mono nhdsWithin_le_nhds
    | of_succ m h ih => exact hdown m h ih
  obtain ⟨_,h1,h2⟩ := (hp.and (hnext 0 (Nat.zero_le _))).exists
  exact h2.not_ge h1

lemma smooth_inverse {b : Y d k} (hb : b ≠ 0) :
    ∃ G : Y d k → ℝ, Smooth G ∧ G =ᶠ[𝓝 0] fun z => ‖b + z‖⁻¹ := by
  have h0 := norm_pos_iff.mpr hb
  let χ : ContDiffBump (0 : Y d k) := ⟨‖b‖ / 2, ‖b‖, by linarith, by linarith⟩
  let G := fun z => ‖b + χ z • z‖⁻¹
  have hn (z : Y d k) : b + χ z • z ≠ 0 := by
    by_cases hz : ‖z‖ < ‖b‖
    · have hl : ‖χ z • z‖ < ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) hz
      intro he
      rw [eq_neg_of_add_eq_zero_left he, norm_neg] at hl
      exact hl.false
    · have he : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt hz)
      simpa [he] using hb
  refine ⟨G, fun m => ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    have h : ContDiff ℝ m (fun z => b + χ z • z) :=
      contDiff_const.add (χ.contDiff.smul contDiff_id)
    exact (h.contDiffAt.norm ℝ (hn z)).inv (norm_ne_zero_iff.mpr (hn z))
  · filter_upwards [χ.eventuallyEq_one] with z hz
    simp [G, show χ z = 1 from hz]

lemma smooth_direction {b : Y d k} (hb : b ≠ 0) :
    ∃ G : Y d k → X d, Smooth G ∧ G =ᶠ[𝓝 0] fun z => proj d k (direction (b + z)) := by
  obtain ⟨B,hB,he⟩ := smooth_inverse hb
  refine ⟨fun z => B z • proj d k (b + z), fun m => (hB m).smul
    ((proj d k).contDiff.comp (contDiff_const.add contDiff_id)), ?_⟩
  filter_upwards [he] with z hz
  simp only [direction,hz,map_smul]

lemma dir_scale {r : ℝ} (hr : 0 < r) (z : Y d k) :
    direction (r • z) = direction z := by
  rw [direction, direction, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]

/-! ### Taylor coefficients of the normalized affine generators

The sign of the first coefficient detected by a separating functional follows
from the sign of the generator at small positive scales. The definition below
includes the factorial, which does not affect that sign. -/

def term (n : ℕ) (b : Y d k) (T : X d →L[ℝ] Y d k) (x : X d) :=
  iteratedDeriv n (fun t : ℝ => proj d k (direction (b + t • T x))) 0

def planeMap (E : EndY d k) :=
  (ContinuousLinearMap.id ℝ _ + E).comp (J d k).toContinuousLinearMap

lemma term_sign (hk : 0 < k) {L : Jet d →L[ℝ] ℝ} {D : FieldDual d} (he : ExtendsJet L D)
    (hL : Polar ρ k L) {E : EndY d k} (hs : SymmOp E) (hE : ‖E‖ ≤ ρ)
    {b : Y d k} (hb : b ≠ 0) (n : ℕ)
    (hz : ∀ m < n, D (term m b (planeMap E)) = 0) :
    0 ≤ D (term n b (planeMap E)) := by
  let T := planeMap E
  obtain ⟨G, hG, heq⟩ := smooth_direction hb
  let F := fun z : ℝ × X d => G (z.1 • T z.2)
  have hf : Smooth F := fun m => (hG m).comp
    (contDiff_fst.smul (T.contDiff.comp contDiff_snd))
  let f := fun (m : ℕ) (t : ℝ) => D (fun x => timeIter F m (t,x))
  have ht (m : ℕ) : f m 0 = D (term m b T) := by
    apply congrArg D
    funext x
    rw [timeIter_eq hf, term]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hh : Tendsto (fun t : ℝ => t • T x) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_id.smul continuous_const :
        Continuous (fun t : ℝ => t • T x)).tendsto 0)
    exact hh.eventually heq
  have hd (m : ℕ) (s : ℝ) : HasDerivAt (f m) (f (m+1) s) s := by
    have hnext : timeIter F (m+1) = timeD (timeIter F m) := Function.iterate_succ_apply' _ _ _
    unfold f
    rw [hnext]
    exact he.derivative (hf.iter m) s
  rw [show planeMap E = T from rfl, ← ht]
  apply first_nonzero_sign f hd n (fun m hm => (ht m).trans (hz m hm))

  have ha : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ Metric.closedBall (0 : X d) 2,
      G (r • T x) = proj d k (direction (b + r • T x)) := by
    apply uniform_near (P := fun z => G (z.1 • T z.2) =
      proj d k (direction (b + z.1 • T z.2))) (isCompact_closedBall _ _)
    intro x _
    have hc : Continuous (fun z : ℝ × X d => z.1 • T z.2) := by fun_prop
    have hj : Tendsto (fun z : ℝ × X d => z.1 • T z.2) (𝓝 (0,x)) (𝓝 0) := by
      simpa only [zero_smul] using hc.tendsto (0,x)
    exact hj.eventually heq
  have hbig : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 + ‖E‖ < ‖t⁻¹ • b‖ := by
    have h := tendsto_inv_nhdsGT_zero.eventually
      (eventually_gt_atTop ((2 + ‖E‖) / ‖b‖))
    filter_upwards [self_mem_nhdsWithin, h] with t ht ht'
    change 0 < t at ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hb)).mp ht'
  filter_upwards [self_mem_nhdsWithin, ha.filter_mono nhdsWithin_le_nhds, hbig]
    with t ht ht' htb
  change 0 < t at ht
  have hg := large_bias E _ htb
  have hj : jet (gen E (t⁻¹ • b)) (gen_smooth E _ hg) =
      -smoothJet (fun x => F (t,x)) (hf.slice t) := by
    apply ContinuousMap.ext
    intro x
    have hh : gen E (t⁻¹ • b) =ᶠ[𝓝 x.val] -(fun y => F (t,y)) := by
      filter_upwards [continuousAt_id.norm.eventually
        (gt_mem_nhds (show ‖x.val‖ < 2 from (ball_bound x).trans_lt (by norm_num)))]
        with y hy
      change -(proj d k (direction (t⁻¹ • b + T y))) = -G (t • T y)
      rw [ht' y (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_of_lt hy),
        ← dir_scale ht (t⁻¹ • b + T y), smul_add, smul_inv_smul₀ ht.ne']
    apply Prod.ext
    · exact hh.eq_of_nhds
    · exact hh.fderiv_eq.trans (((hf.slice t 1).differentiable (by simp)
        x.val).hasFDerivAt.neg.fderiv)
  have hn := hL _ (generator_mem (k := k) hk hs hE _ hg)
  rw [hj, map_neg, neg_nonpos] at hn
  rw [← he.smooth_eq (hf.slice t)] at hn
  exact hn

def ZeroTerms (ρ : ℝ) (k n : ℕ) (D : FieldDual d) :=
  ∀ E : EndY d k, SymmOp E → ‖E‖ ≤ ρ → ∀ b, b ≠ 0 → D (term n b (planeMap E)) = 0

def PosTerms (ρ : ℝ) (k n : ℕ) (D : FieldDual d) :=
  ∀ E : EndY d k, SymmOp E → ‖E‖ ≤ ρ → ∀ b, b ≠ 0 → 0 ≤ D (term n b (planeMap E))

lemma even_terms {n : ℕ} {D : FieldDual d} (hn : Even n)
    (h : PosTerms ρ k n D) : ZeroTerms ρ k n D := by
  intro E hs hE b hb
  refine le_antisymm ?_ (h E hs hE b hb)
  have hp := h E hs hE (-b) (neg_ne_zero.mpr hb)
  have he : term n (-b) (planeMap E) = -term n b (planeMap E) := by
    funext x
    let f := fun t : ℝ => proj d k (direction (b + t • planeMap E x))
    have hf : (fun t : ℝ => proj d k (direction (-b + t • planeMap E x))) =
        fun t => -f (-t) := by
      funext t
      have e : -b + t • planeMap E x = -(b + (-t) • planeMap E x) := by
        rw [neg_smul]; abel
      rw [e]
      simp only [f,direction,norm_neg,smul_neg,map_neg]
    rw [term,hf]
    change iteratedDeriv n (-(fun t => f (-t))) 0 = _
    rw [iteratedDeriv_neg,iteratedDeriv_comp_neg,hn.neg_one_pow,one_smul,neg_zero]
    rfl
  rwa [he,map_neg,neg_nonneg] at hp

lemma term_multilinear (n : ℕ) {b : Y d k} (hb : b ≠ 0) :
    ∃ M : MultilinearMap ℝ (fun _ : Fin n => Y d k) (X d),
      ∀ T x, term n b T x = M (fun _ => T x) := by
  obtain ⟨G,hG,heq⟩ := smooth_direction hb
  refine ⟨(iteratedFDeriv ℝ n G 0).toMultilinearMap, fun T x => ?_⟩
  let g : ℝ →L[ℝ] Y d k := (ContinuousLinearMap.id ℝ ℝ).smulRight (T x)
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa using g.continuous.tendsto 0
  have he : (G ∘ g) =ᶠ[𝓝 0] (fun t : ℝ => proj d k (direction (b + t • T x))) :=
    ht.eventually heq
  rw [term, ← he.iteratedDeriv_eq n, iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_right (hG n) 0 (i := n) le_rfl, map_zero]
  simp [g]

abbrev Tensor (d k n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => Y d k) (X d)

def deal {n : ℕ} (D : FieldDual d) (T : X d → Y d k) : Tensor d k n →ₗ[ℝ] ℝ where
  toFun M := D (fun x => M (fun _ => T x))
  map_add' M N := map_add D (fun x => M (fun _ => T x)) (fun x => N (fun _ => T x))
  map_smul' r M := map_smul D r (fun x => M (fun _ => T x))

lemma along {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (n : ℕ)
    {G : Y d k → Z} (hG : Smooth G) (u v : Y d k) :
    iteratedFDeriv ℝ n G u (fun _ => v) =
    iteratedDeriv n (fun t : ℝ => G (u + t • v)) 0 := by
  let g : ℝ →L[ℝ] Y d k := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let H := fun z => G (u + z)
  have hH : ContDiff ℝ n H := (hG n).comp (contDiff_const.add contDiff_id)
  change _ = iteratedDeriv n (H ∘ g) 0
  rw [iteratedDeriv_eq_iteratedFDeriv, g.iteratedFDeriv_comp_right hH 0 (i := n) le_rfl,
    map_zero]
  simp [g, H, iteratedFDeriv_comp_add_left]

lemma tensor_interpolate {n : ℕ} {D : FieldDual d} {M : Tensor d k n}
    (U V : X d → Y d k)
    (h : ∀ᶠ t : ℝ in atTop, deal D (fun x => t • U x + V x) M = 0) :
    deal D V M = 0 := by
  classical
  let f := M.toMultilinearMap
  let A := fun (s : Finset (Fin n)) (x : X d) =>
    f (s.piecewise (fun _ => U x) (fun _ => V x))
  let p : Polynomial ℝ := ∑ s : Finset (Fin n),
    Polynomial.C (D (A s)) * ∏ i : Fin n, if i ∈ s then Polynomial.X else 1
  have he (t : ℝ) : deal D (fun x => t • U x + V x) M = Polynomial.eval t p := by
    have hh : (fun x => f (fun _ => t • U x + V x)) =
        ∑ s : Finset (Fin n), (∏ i : Fin n, if i ∈ s then t else 1) • A s := by
      funext x
      change f ((fun _ => t • U x) + (fun _ => V x)) = _
      rw [f.map_add_univ]
      simp only [Finset.sum_apply, Pi.smul_apply, A]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← f.map_smul_univ]
      congr 1
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    change D (fun x => f (fun _ => t • U x + V x)) = _
    rw [hh, map_sum]
    simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_prod,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    split <;> simp
  obtain ⟨r,hr⟩ := eventually_atTop.1 h
  have hp : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ici_infinite r).mono
    intro t ht
    change Polynomial.eval t p = Polynomial.eval t 0
    rw [← he, hr t ht, Polynomial.eval_zero]
  simpa [hp] using he 0

instance tensor_finite (d k n : ℕ) : FiniteDimensional ℝ (Tensor d k n) := by
  let A : Tensor d k n →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => Y d k) (X d) :=
    { toFun := fun M => M.toMultilinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective A (fun _ _ h =>
    ContinuousMultilinearMap.ext (fun m => DFunLike.congr_fun h m))

lemma proj_normal {h : Y d k} (hs : S d k h = -h) : proj d k h = 0 := by
  apply ext_inner_left ℝ
  intro x
  rw [proj_inner, S_orthogonal hs, inner_zero_right]

lemma proj_pad (x : X d) (k : ℕ) : proj d k (pad k x) = x := rfl

lemma tensor_curve {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Y d k → Z} (hG : Smooth G) (n : ℕ) (v : Y d k) :
    DifferentiableAt ℝ (fun t : ℝ => iteratedFDeriv ℝ n G (t • v)) 0 :=
  ((hG (n+1)).differentiable_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self n) _).comp (𝕜 := ℝ) 0
    ((hasDerivAt_id' (0 : ℝ)).smul_const v).differentiableAt

lemma tensor_rank {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {B : Y d k → ℝ} (hB : Smooth B) (he : B =ᶠ[𝓝 0] fun z => ‖h + z‖⁻¹)
    (v : X d) (n : ℕ) :
    let G := fun z => B z • proj d k z
    let M := fun q : ℝ => iteratedFDeriv ℝ n G (q • pad k v)
    deriv M 0 (fun _ => h) = ((-1 : ℝ) ^ n * n.factorial) • v := by
  intro G M
  have hG : Smooth G := fun m => (hB m).smul (proj d k).contDiff
  let a := pad k v
  let H := fun q : ℝ => iteratedFDeriv ℝ n B (q • a) (fun _ => h)
  have hd : DifferentiableAt ℝ H 0 :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Y d k) ℝ (fun _ => h)).differentiableAt.comp
      0 (tensor_curve hB n a)
  have hz : H 0 = (-1 : ℝ) ^ n * n.factorial := by
    unfold H
    rw [zero_smul,along n hB, show (fun t : ℝ => B (0 + t • h)) = (fun t => B (t • h))
      from by simp]
    have ht : Tendsto (fun t : ℝ => t • h) (𝓝 0) (𝓝 0) := by
      simpa using! ((continuous_id.smul continuous_const :
        Continuous (fun t : ℝ => t • h)).tendsto 0)
    have hq : (fun t : ℝ => B (t • h)) =ᶠ[𝓝 0] (fun t => (1 + t)⁻¹) := by
      filter_upwards [ht.eventually he, lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht' ht''
      change B (t • h) = ‖h + t • h‖⁻¹ at ht'
      rw [ht', show h + t • h = (1+t) • h by rw [add_smul,one_smul], norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hh, mul_one]
    rw [hq.iteratedDeriv_eq, iteratedDeriv_comp_const_add n Inv.inv]
    simp only [add_zero,iteratedDeriv_eq_iterate,iter_deriv_inv,one_zpow,mul_one]
  have heq : (fun q => M q (fun _ => h)) = (fun q => q * H q) • (fun _ => v) := by
    funext q
    change iteratedFDeriv ℝ n G (q • a) _ = (q * H q) • v
    unfold H
    rw [along n hG, along n hB]
    let g := fun t : ℝ => B (q • a + t • h)
    have hg : ContDiff ℝ n g := (hB n).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
    have eq : (fun t : ℝ => G (q • a + t • h)) = (fun t => g t • (q • v)) := by
      funext t
      simp [G,g,a,map_add,map_smul,proj_normal hs,proj_pad]
    rw [eq, iteratedDeriv_smul_const hg.contDiffAt,smul_smul,mul_comm]
  have hm := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Y d k) (X d)
    (fun _ => h)).hasFDerivAt.comp_hasDerivAt 0 (tensor_curve hG n a).hasDerivAt
  change HasDerivAt (fun q => M q (fun _ => h)) (deriv M 0 (fun _ => h)) 0 at hm
  rw [heq] at hm
  apply hm.unique
  simpa only [hz,one_mul,zero_mul,add_zero,zero_add] using!
    (((hasDerivAt_id' (0 : ℝ)).mul hd.hasDerivAt).smul_const v)

lemma kill_prod {ι : Type} {D : FieldDual d} (v : X d) (l : ι → X d →L[ℝ] ℝ)
    (s : Finset ι) {g : X d → ℝ}
    (hg : ∀ m : X d →L[ℝ] ℝ, D (fun x => (g x * m x ^ s.card) • v) = 0) :
    D (fun x => (g x * ∏ i ∈ s, l i x) • v) = 0 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty => simpa using hg 0
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hg
    simp only [Finset.prod_insert hi, ← mul_assoc]
    exact ih (fun m => kill_step hg (l i) m)

lemma MomentZero.term_zero {n : ℕ} {D : FieldDual d} (hm : MomentZero D n)
    {b : Y d k} (hb : b ≠ 0) (T : X d →L[ℝ] Y d k) : D (term n b T) = 0 := by
  obtain ⟨M,hM⟩ := term_multilinear n hb
  let l := fun i : Fin d => innerSL ℝ (std d i)
  let A := fun _ : Fin n => (Finset.univ : Finset (Fin d))
  let F := fun (r : Fin n → Fin d) (x : X d) =>
    (∏ i, l (r i) x) • M (fun i => T (std d (r i)))
  have he : term n b T = ∑ r ∈ Fintype.piFinset A, F r := by
    funext x
    have hh : T x = ∑ i, l i x • T (std d i) := by
      simp_rw [← map_smul, ← map_sum]
      exact congrArg T ((std d).sum_repr' x).symm
    rw [hM, hh, Finset.sum_apply]
    exact (M.map_sum_finset (α := fun _ => Fin d)
      (fun _ i => l i x • T (std d i)) A).trans
      (Finset.sum_congr rfl fun r _ => M.map_smul_univ _ _)
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro r _
  let v := M (fun i => T (std d (r i)))
  have hg : ∀ m : X d →L[ℝ] ℝ,
      D (fun x => (1 * m x ^ (Finset.univ : Finset (Fin n)).card) • v) = 0 :=
    fun m => by simpa using hm m v
  simpa only [one_mul] using kill_prod (g := fun _ => 1) v (fun i => l (r i)) Finset.univ hg

/-! ### Extracting powers of linear forms

For a unit normal h, vary the normal component of the linear map by a form
represented by w. If the functional vanishes for bias h, varying the bias in
a tangent direction has zero derivative. Interpolation in w then isolates
the pure normal input. The resulting derivative is computed in tensor_rank. -/

def crossPlane (h : Y d k) (w : X d) : X d →L[ℝ] Y d k :=
  (J d k).toContinuousLinearMap + (innerSL ℝ w).smulRight h

lemma cross_apply (h : Y d k) (w x : X d) :
    crossPlane h w x = pad k x + ⟪w,x⟫ • h := rfl

lemma cross_moment {n : ℕ} {D : FieldDual d} {h : Y d k}
    (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (hz : ∀ᶠ w in 𝓝 (0 : X d), D (term n h (crossPlane h w)) = 0 ∧
      ∀ b, b ≠ 0 → 0 ≤ D (term n b (crossPlane h w))) : MomentZero D n := by
  intro l v
  have hn : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hh]; norm_num)
  obtain ⟨B,hB,he⟩ := smooth_inverse hn
  let G := fun z => B z • proj d k z
  let M := fun q : ℝ => iteratedFDeriv ℝ n G (q • pad k v)
  have hG : Smooth G := fun m => (hB m).smul (proj d k).contDiff
  have hm : DifferentiableAt ℝ M 0 := tensor_curve hG n _
  have hz' : ∀ᶠ w in 𝓝 (0 : X d), deal D (crossPlane h w) (deriv M 0) = 0 := by
    filter_upwards [hz] with w hw
    let T := crossPlane h w
    let L : Tensor d k n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (deal D T)
    let a := pad k v
    have hq : ∀ᶠ q : ℝ in 𝓝 0, L (M q) = D (term n (h + q • a) T) := by
      have hu : Tendsto (fun q : ℝ => q • a) (𝓝 0) (𝓝 0) := by
        simpa using! ((continuous_id.smul continuous_const :
          Continuous (fun q : ℝ => q • a)).tendsto 0)
      filter_upwards [hu.eventually (eventually_eventually_nhds.mpr he)] with q hq
      apply congrArg D
      funext x
      change iteratedFDeriv ℝ n G (q • a) _ = _
      rw [along n hG, term]
      apply Filter.EventuallyEq.iteratedDeriv_eq
      have ht : Tendsto (fun t : ℝ => q • a + t • T x) (𝓝 0) (𝓝 (q • a)) := by
        simpa using! ((show Continuous (fun t : ℝ => q • a + t • T x) by fun_prop).tendsto 0)
      filter_upwards [ht.eventually hq] with t ht'
      simp only [G, ht', direction, add_assoc, map_smul, map_add, proj_normal hs,zero_add]
    have hmin : IsLocalMin (L ∘ M) 0 := by
      have h0 : L (M 0) = 0 := by simpa [hw.1,T] using hq.self_of_nhds
      have hu : Continuous (fun q : ℝ => h + q • a) := by fun_prop
      filter_upwards [hq, (hu.continuousAt (x := 0)).eventually_ne
        (show h + (0 : ℝ) • a ≠ 0 by simpa)] with q heq hne
      change L (M 0) ≤ L (M q)
      rw [h0,heq]
      exact hw.2 _ hne
    exact hmin.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt 0 hm.hasDerivAt)
  let w := (InnerProductSpace.toDual ℝ (X d)).symm l
  let V := fun x => l x • h
  have hr : deal D V (deriv M 0) = 0 := by
    apply tensor_interpolate (pad k)
    have ht : Tendsto (fun t : ℝ => t⁻¹ • w) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const w
    filter_upwards [ht.eventually hz', eventually_gt_atTop 0] with t hzt ht'
    have eq : (fun x => t • pad k x + V x) = fun x => t • crossPlane h (t⁻¹ • w) x := by
      funext x
      simp [V,cross_apply,real_inner_smul_left,smul_add,smul_smul,ht'.ne',w,
        InnerProductSpace.toDual_symm_apply]
    rw [eq]
    change D (fun x => (deriv M 0).toMultilinearMap (fun _ => t • crossPlane h (t⁻¹ • w) x)) = 0
    simp_rw [show ∀ x, (deriv M 0).toMultilinearMap (fun _ => t • crossPlane h (t⁻¹ • w) x) =
      t ^ n • deriv M 0 (fun _ => crossPlane h (t⁻¹ • w) x) from fun x => by
        simpa using (deriv M 0).toMultilinearMap.map_smul_univ (fun _ => t)
          (fun _ => crossPlane h (t⁻¹ • w) x)]
    exact (map_smul D (t ^ n) _).trans (by rw [show D _ = 0 from hzt,smul_zero])
  let c := (-1 : ℝ) ^ n * n.factorial
  have hv : deriv M 0 (fun _ => h) = c • v := tensor_rank hh hs hB he v n
  have heq : (fun x => deriv M 0 (fun _ => V x)) = c • (fun x => l x ^ n • v) := by
    funext x
    have h1 : deriv M 0 (fun _ => V x) = l x ^ n • deriv M 0 (fun _ => h) := by
      simpa [V] using (deriv M 0).toMultilinearMap.map_smul_univ (fun _ => l x) (fun _ => h)
    rw [h1,hv,Pi.smul_apply,smul_comm]
  change D (fun x => deriv M 0 (fun _ => V x)) = 0 at hr
  rw [heq,map_smul,smul_eq_mul] at hr
  exact (mul_eq_zero.mp hr).resolve_left (by unfold c; exact mul_ne_zero (by simp) (by positivity))

lemma cross_matrix (hr : 0 ≤ ρ) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {w : X d} (hw : (1-ρ^2) * ‖w‖^2 ≤ ρ^2) (hr' : ρ < 1) :
    ∃ E : EndY d k, SymmOp E ∧ ‖E‖ ≤ ρ ∧ planeMap E = (1-ρ^2) • crossPlane h w := by
  let u := pad k w
  let C := (innerSL ℝ u).smulRight h + (innerSL ℝ h).smulRight u
  let E := (-(ρ^2)) • (S d k).toLinearIsometry.toContinuousLinearMap + (1-ρ^2) • C
  have he (z : Y d k) : E z = (-(ρ^2)) • S d k z +
      (1-ρ^2) • (⟪u,z⟫ • h + ⟪h,z⟫ • u) := rfl
  have hu : ‖u‖ = ‖w‖ := (J d k).norm_map w
  have ho : ⟪u,h⟫ = 0 := S_orthogonal hs w
  have ho' : ⟪h,u⟫ = 0 := by rw [real_inner_comm,ho]
  refine ⟨E, ?_, ContinuousLinearMap.opNorm_le_bound _ hr ?_, ?_⟩
  · intro z y
    simp only [he,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      S_inner,real_inner_comm h z,real_inner_comm u z]
    ring
  · intro z
    have h1 : ⟪u,z⟫ ^ 2 + ⟪h,z⟫ ^ 2 * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖z‖ ^ 2 := by
      have ha := real_inner_mul_inner_self_le u (z - ⟪h,z⟫ • h)
      rw [inner_sub_right,real_inner_smul_right,ho, mul_zero,sub_zero,
        real_inner_self_eq_norm_sq,hu, real_inner_self_eq_norm_sq,norm_sub_sq_real,
        real_inner_smul_right,real_inner_comm z h,norm_smul,hh,Real.norm_eq_abs] at ha
      rw [mul_one,sq_abs] at ha
      rw [real_inner_comm h z] at ha
      linarith
    have h2 : ⟪S d k z, ⟪u,z⟫ • h + ⟪h,z⟫ • u⟫ = 0 := by
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,S_inner,S_inner,
        hs,show S d k u = u from S_pad w,inner_neg_right,real_inner_comm z h,real_inner_comm z u]
      ring
    have h3 : ‖E z‖ ^ 2 ≤ (ρ * ‖z‖) ^ 2 := by
      rw [he,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h2]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_add_sq_real,
        real_inner_smul_left,real_inner_smul_right,ho',hu,hh,LinearIsometryEquiv.norm_map]
      have h4 : 0 ≤ 1-ρ^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (1-ρ^2)),
        mul_le_mul_of_nonneg_right hw (mul_nonneg h4 (sq_nonneg ‖z‖))]
    exact le_of_sq_le_sq h3 (by positivity)
  · apply ContinuousLinearMap.ext
    intro x
    have hx : ⟪h,pad k x⟫ = 0 := by rw [real_inner_comm,S_orthogonal hs]
    have hy : ⟪u,pad k x⟫ = ⟪w,x⟫ := (J d k).inner_map_map w x
    change pad k x + E (pad k x) = (1-ρ^2) • crossPlane h w x
    rw [he,S_pad,hx,hy,cross_apply,zero_smul,add_zero]
    module

lemma cross_sign {n : ℕ} {D : FieldDual d} (hp : PosTerms ρ k n D)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {w : X d} (hw : (1-ρ^2) * ‖w‖^2 ≤ ρ^2) {b : Y d k} (hb : b ≠ 0) :
    0 ≤ D (term n b (crossPlane h w)) := by
  obtain ⟨E,hE,hE',he⟩ := cross_matrix hr hh hs hw hr'
  have hn := hp E hE hE' b hb
  obtain ⟨M,hM⟩ := term_multilinear n hb
  have hu : term n b (planeMap E) = (1-ρ^2)^n • term n b (crossPlane h w) := by
    funext x
    rw [he,hM,Pi.smul_apply,hM]
    have H (c : ℝ) : M (fun _ => c • crossPlane h w x) = c ^ n • M (fun _ => crossPlane h w x) := by
      simpa using M.map_smul_univ (fun _ => c) (fun _ => crossPlane h w x)
    exact H _
  rw [hu,map_smul,smul_eq_mul] at hn
  exact nonneg_of_mul_nonneg_right hn (pow_pos (by nlinarith) n)

lemma first_term {b : Y d k} (hb : b ≠ 0) (T : X d →L[ℝ] Y d k) (x : X d) :
    term 1 b T x = proj d k (fderiv ℝ direction b (T x)) := by
  have hd := ((direction_smooth hb 1).differentiableAt one_ne_zero).hasFDerivAt
  have ht := ((hasDerivAt_id' (0 : ℝ)).smul_const (T x)).const_add b
  rw [term,iteratedDeriv_one]
  have hu := (proj d k).hasFDerivAt.comp_hasDerivAt 0
    (hd.comp_hasDerivAt_of_eq 0 ht (by simp))
  simpa only [one_smul] using! hu.deriv

lemma first_zero (hd : 0 < d) (p : Tuning d ρ) {h : Y d k} (hh : ‖h‖ = 1)
    (hs : S d k h = -h) {D : FieldDual d} (hp : PosTerms ρ k 1 D) :
    D (fun x => x) = 0 := by
  let c := (d : ℝ) * (1-p.a) + (p.a*(1-p.s)-p.t^2)
  have hc : c < 0 := by
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hpos : 0 < (d : ℝ)*(1+p.a) - p.a*(1-p.s) := by
      nlinarith [p.ha,p.hs]
    unfold c
    linarith only [p.balance,mul_pos (inv_pos.mpr p.hL) hpos]
  let F := fun i : Fin d => term 1 (offset p (axis k i) h) (planeMap (tilt p (axis k i) h))
  have hn (i : Fin d) : offset p (axis k i) h ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [offset_norm p (axis_norm i) hh (axis_orthogonal hs i)]; simp)
  have he : ∑ i, F i = c • (fun x => x) := by
    funext y
    apply ext_inner_left ℝ
    intro x
    have hy : ⟪h, pad k y⟫ = 0 := by rw [real_inner_comm, S_orthogonal hs]
    have hf (i : Fin d) : ⟪x,F i y⟫ = (1-p.a) * ⟪pad k x,pad k y⟫ +
        (p.a*(1-p.s)-p.t^2) * ⟪pad k x,axis k i⟫ * ⟪axis k i,pad k y⟫ := by
      rw [show F i y = _ from first_term (hn i) (planeMap (tilt p (axis k i) h)) y,proj_inner]
      exact tangent_first p (axis_norm i) hh (axis_orthogonal hs i) _ _ hy (S_orthogonal hs x)
    rw [Finset.sum_apply, inner_sum,Pi.smul_apply,real_inner_smul_right]
    simp only [hf, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, frame,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ⟪pad k x,pad k y⟫ = ⟪x,y⟫ from (J d k).inner_map_map x y]
    unfold c
    ring
  have ha : 0 ≤ D (∑ i, F i) := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ =>
      hp _ (tilt_symm _ _ _) ((tilt_bound _ _ _).trans p.slack.le) _ (hn i)
  rw [he,map_smul,smul_eq_mul] at ha
  have hn' : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hh];simp)
  have hid : term 1 h (planeMap 0) = (fun x => x) := by
    funext x
    rw [first_term hn',direction_unit hh,map_sub,map_smul,proj_normal hs]
    simp [planeMap, show ∀ y : X d, proj d k (J d k y) = y from fun y => rfl]
  have h0 := hp 0 (by intro x y; simp) (by rw [norm_zero]; exact p.ha.le.trans p.slack.le) h hn'
  rw [hid] at h0
  exact le_antisymm (le_of_not_gt fun h => ha.not_gt (mul_neg_of_neg_of_pos hc h)) h0

lemma iter_mul_id (n : ℕ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f 0) :
    iteratedDeriv (n+1) (fun t => t * f t) 0 = (n+1 : ℝ) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_fun_mul (f := fun t : ℝ => t) contDiffAt_id hf,Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero,hi]
  · simp

/-- Unnormalized Taylor coefficients of the inverse distance. -/
def kernel (r s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -s
  | n+2 => -(2*(n:ℝ)+3)*s*kernel r s (n+1) -
      ((n:ℝ)+1)^2*(r+s^2)*kernel r s n

lemma kernel_recurrence {r s : ℝ} {f : ℝ → ℝ}
    (hf : ∀ n : ℕ, ContDiffAt ℝ n f 0)
    (h0 : f 0 = 1) (h1 : deriv f 0 = -s)
    (he : (fun t => deriv f t + 2*s*(t * deriv f t) + (r+s^2)*(t*(t*deriv f t))) =ᶠ[𝓝 0]
      fun t => (-s)*f t + (-(r+s^2))*(t*f t)) (n : ℕ) :
    iteratedDeriv n f 0 = kernel r s n := by
  have hd (n : ℕ) : ContDiffAt ℝ n (deriv f) 0 := (hf (n+1)).derivWithin (by simp)
  induction n using Nat.twoStepInduction with
  | zero => simpa [kernel] using h0
  | one => simpa [kernel,iteratedDeriv_one] using h1
  | more n ih ih' =>
    have hc := he.iteratedDeriv_eq (n+1)
    have hd' := hd (n+1)
    have hf' := hf (n+1)
    have hi : ContDiffAt ℝ (↑(n+1 : ℕ)) (fun t : ℝ => t) 0 := contDiffAt_id
    have ht := hi.mul hd'
    rw [iteratedDeriv_fun_add (hd'.add (contDiffAt_const.mul ht))
          (contDiffAt_const.mul (hi.mul ht)),
      iteratedDeriv_fun_add hd' (contDiffAt_const.mul ht),
      iteratedDeriv_fun_add (contDiffAt_const.mul hf')
        (contDiffAt_const.mul (hi.mul hf')),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field,iter_mul_id n hd',iter_mul_id n ht,iter_mul_id n hf',
      ← iteratedDeriv_succ', ← iteratedDeriv_succ'] at hc
    have ha : iteratedDeriv n (fun t => t * deriv f t) 0 = (n:ℝ)*iteratedDeriv n f 0 := by
      cases n with
      | zero => simp
      | succ m => rw [iter_mul_id m (hd _), ← iteratedDeriv_succ']; simp
    rw [ha,ih,ih'] at hc
    rw [kernel]
    linarith

def invDist (r s t : ℝ) := (Real.sqrt (1 + 2*s*t + (r+s^2)*t^2))⁻¹

lemma invDist_smooth (r s : ℝ) (n : ℕ) : ContDiffAt ℝ n (invDist r s) 0 := by
  unfold invDist
  exact ((show ContDiffAt ℝ n (fun t : ℝ => 1 + 2*s*t + (r+s^2)*t^2) 0 from by
    fun_prop).sqrt (by simp)).inv (by simp)

lemma invDist_kernel (r s : ℝ) (n : ℕ) :
    iteratedDeriv n (invDist r s) 0 = kernel r s n := by
  let a := r + s^2
  let g := fun t : ℝ => 1 + 2*s*t + a*t^2
  have hd (t : ℝ) (ht : 0 < g t) :
      deriv (invDist r s) t = -((2*s+a*(2*t))/(2*Real.sqrt (g t))) / (Real.sqrt (g t))^2 := by
    have hi := hasDerivAt_id' t
    have hg : HasDerivAt g (2*s+a*(2*t)) t := by
      simpa [g] using! ((((hi.const_mul (2*s)).const_add 1).add ((hi.pow 2).const_mul a)))
    exact ((hg.sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne').deriv
  apply kernel_recurrence (invDist_smooth r s) (by simp [invDist]) _ _ n
  · rw [hd 0 (by simp [g])]
    simp [g]
  · have hg : Continuous g := by unfold g; fun_prop
    filter_upwards [hg.continuousAt.eventually (lt_mem_nhds (show 0 < g 0 by simp [g]))]
      with t ht
    change deriv (invDist r s) t + 2*s*(t*deriv (invDist r s) t) + a*(t*(t*deriv (invDist r s) t))
      = (-s)*(Real.sqrt (g t))⁻¹ + (-a)*(t*(Real.sqrt (g t))⁻¹)
    rw [hd _ ht]
    have hh := Real.sqrt_pos.mpr ht
    field_simp
    have he : (Real.sqrt (g t))^2 = 1 + 2*s*t + a*t^2 := Real.sq_sqrt ht.le
    linear_combination (s + a*t) * he

lemma cross_kernel {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h) (n : ℕ) (w x : X d) :
    term (n+1) h (crossPlane h w) x =
      (n+1 : ℝ) • (kernel (‖x‖^2) ⟪w,x⟫ n • x) := by
  let r := ‖x‖^2
  let s := ⟪w,x⟫
  have ht (t : ℝ) : ‖h + t • crossPlane h w x‖^2 = 1 + 2*s*t + (r+s^2)*t^2 := by
    have hx : ⟪h,pad k x⟫ = 0 := by rw [real_inner_comm,S_orthogonal hs]
    rw [cross_apply, norm_add_sq_real, real_inner_smul_right, inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,hx,norm_smul,mul_pow,norm_add_sq_real,
      real_inner_smul_right,S_orthogonal hs,norm_smul,hh,show ‖pad k x‖ = ‖x‖ from (J d k).norm_map x]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs,s,r]
    ring
  have he : (fun t : ℝ => proj d k (direction (h + t • crossPlane h w x))) =
      fun t => (t*invDist r s t) • x := by
    funext t
    rw [direction,map_smul, invDist, ← ht,Real.sqrt_sq (norm_nonneg _)]
    simp [cross_apply,map_add,map_smul,proj_normal hs,proj_pad,smul_smul,mul_comm]
  have hf := invDist_smooth r s (n+1)
  have hi : ContDiffAt ℝ (↑(n+1 : ℕ)) (fun t : ℝ => t * invDist r s t) 0 :=
    contDiffAt_id.mul hf
  rw [term,he,iteratedDeriv_smul_const hi,iter_mul_id n hf,invDist_kernel,smul_smul]

def kd (r s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => -((n:ℝ)+1)^2 * kernel r s n

def kdd (r s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => -((n:ℝ)+1)^2 * kd r s n

lemma kernel_d (r s : ℝ) (n : ℕ) :
    HasDerivAt (fun u => kernel r u n) (kd r s n) s := by
  induction n using Nat.twoStepInduction with
  | zero => exact hasDerivAt_const _ _
  | one => simpa [kernel,kd] using! (hasDerivAt_id' s).neg
  | more n ih ih' =>
    have ha := (((hasDerivAt_id' s).const_mul (-(2*(n:ℝ)+3))).mul ih').sub
      (((((hasDerivAt_id' s).pow 2).const_add r).const_mul (((n:ℝ)+1)^2)).mul ih)
    convert ha using 1
    · rfl
    · rw [kd,kd]
      cases n with
      | zero => norm_num [kd,kernel,Pi.pow_apply]; ring
      | succ m =>
        rw [kd,kernel,Pi.pow_apply]
        push_cast
        ring

lemma kernel_dd (r s : ℝ) (n : ℕ) :
    HasDerivAt (fun u => kd r u n) (kdd r s n) s := by
  cases n with
  | zero => exact hasDerivAt_const _ _
  | succ n => exact (kernel_d r s n).const_mul _

lemma kernel_ode (r s : ℝ) (n : ℕ) :
    (r+s^2)*kdd r s n + (1-2*(n:ℝ))*s*kd r s n + (n:ℝ)^2*kernel r s n = 0 := by
  match n with
  | 0 => simp [kdd,kd]
  | 1 => simp [kdd,kd,kernel]; ring
  | m+2 =>
    rw [kernel,kdd,kd,kd]
    push_cast
    ring

lemma ramp_d (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max y 0 ^ (n+2))
      (((n:ℝ)+2) * max x 0 ^ (n+1)) x := by
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ (n+2))
      (((n:ℝ)+2) * x ^ (n+1)) x := by
    simpa using! ((hasDerivAt_id' x).pow (n+2))
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [max_eq_right hx.le,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    apply (hasDerivAt_const x 0).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [max_eq_right (le_of_lt hy)]
  · subst x
    simp only [max_self,zero_pow (by omega : n+1 ≠ 0),mul_zero]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr
      · intro y hy; simp [max_eq_right (show y ≤ 0 from hy)]
      · simp
    · have hh := hp 0
      rw [zero_pow (by omega : n+1 ≠ 0),mul_zero] at hh
      apply hh.hasDerivWithinAt.congr
      · intro y hy; rw [max_eq_left (show 0 ≤ y from hy)]
      · simp
  · rw [max_eq_left hx.le]
    apply (hp x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [max_eq_left (le_of_lt hy)]

lemma ramp_c (n : ℕ) : ContDiff ℝ 1 (fun y : ℝ => max y 0 ^ (n+2)) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (ramp_d n x).differentiableAt, ?_⟩
  simp_rw [funext (fun x => (ramp_d n x).deriv)]
  fun_prop

lemma kernel_c (r : ℝ) (n : ℕ) : ContDiff ℝ 1 (fun u => kernel r u n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact contDiff_const
  | one => exact contDiff_id.neg
  | more n ih ih' =>
    exact ((contDiff_const.mul contDiff_id).mul ih').sub
      ((contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2))).mul ih)
lemma kd_c (r : ℝ) (n : ℕ) : ContDiff ℝ 1 (fun u => kd r u n) := by
  cases n with
  | zero => exact contDiff_const
  | succ n => exact contDiff_const.mul (kernel_c r n)

lemma trace_linear (u : X d) (L : X d →L[ℝ] ℝ) :
    ∑ i, L (std d i) * ⟪std d i, u⟫ = L u := by
  simp_rw [mul_comm (L _), ← smul_eq_mul, ← map_smul, ← map_sum]
  exact congrArg L ((std d).sum_repr' u)

lemma trace_pair (x w : X d) {a b : X d → ℝ} {A B : X d →L[ℝ] ℝ}
    (ha : HasFDerivAt a A w) (hb : HasFDerivAt b B w) :
    tangDiv (fun z => J d 0 (a z • x + b z • z)) w = A x + B w + d * b w := by
  have ht := (J d 0).toContinuousLinearMap.hasFDerivAt.comp w
    ((ha.smul_const x).add (hb.smul (hasFDerivAt_id (𝕜 := ℝ) w)))
  have he (i : Fin d) :
      ⟪J d 0 (std d i), fderiv ℝ (fun z => J d 0 (a z • x + b z • z)) w (std d i)⟫ =
      A (std d i) * ⟪std d i,x⟫ + B (std d i) * ⟪std d i,w⟫ + b w := by
    simp only [Function.comp_def,Pi.smul_apply',Pi.add_apply,id_eq,
      LinearIsometry.coe_toContinuousLinearMap] at ht
    rw [ht.fderiv]
    change ⟪J d 0 (std d i), J d 0 (A (std d i) • x + (b w • std d i + B (std d i) • w))⟫ = _
    rw [LinearIsometry.inner_map_map,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,one_pow,mul_one]
    ring
  simp only [tangDiv, he, Finset.sum_add_distrib, trace_linear,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

/-! ### A positive weight with vanishing kernel integral

Put r = ‖w‖² and g(r) = max(d-r,0)³. In the variable w the scalar kernel p
satisfies Δp + (n - w·∇)²p = 0 by kernel_ode. With W = fluxWeight and
A = I + w wᵀ, the field W A (p ∇g - g ∇p) has divergence p times fluxTest.
This field has compact support. The weight is positive inside r < d for
n ≥ 3, so a nonnegative continuous function with zero weighted integral
vanishes there. -/

def fluxWeight (d n : ℕ) (r : ℝ) := (1+r)^(-(n:ℝ) - d/2)

def fluxTest (d n : ℕ) (r : ℝ) : ℝ :=
  let t := max ((d:ℝ)-r) 0
  fluxWeight d n r * ((n:ℝ)^2*t^3 + (2*d + (4-4*(n:ℝ))*r)*(-3*t^2) +
    4*r*(1+r)*(6*t))

def fluxField (n : ℕ) (x w : X d) :=
  let r := ‖w‖^2
  let s := ⟪x,w⟫
  let t := max ((d:ℝ)-r) 0
  let p := kernel (‖x‖^2) s n
  let q := kd (‖x‖^2) s n
  let a := fluxWeight d n r
  J d 0 ((-(a*t^3*q)) • x + (a*((-6*t^2)*(1+r)*p - t^3*s*q)) • w)

lemma fluxWeight_d (d n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fluxWeight d n) ((-(n:ℝ) - d/2) * (fluxWeight d n r / (1+r))) r := by
  have hp : 1+r ≠ 0 := by positivity
  have hd := ((hasDerivAt_id' r).const_add 1).rpow_const (p := -(n:ℝ) - d/2)
    (Or.inl hp)
  rw [Real.rpow_sub_one hp,one_mul] at hd
  exact hd

lemma fluxWeight_c (d n : ℕ) : ContDiff ℝ 1 (fun w : X d => fluxWeight d n (‖w‖^2)) := by
  rw [contDiff_iff_contDiffAt]
  intro w
  have hh : ContDiffAt ℝ 1 (fun v : X d => 1 + ‖v‖^2) w :=
    contDiffAt_const.add (contDiffAt_id.norm_sq ℝ)
  exact (Real.contDiffAt_rpow_const_of_ne (p := -(n:ℝ) - d/2)
    (show 1+‖w‖^2 ≠ 0 by positivity)).comp w hh

lemma fluxField_c (n : ℕ) (x : X d) : ContDiff ℝ 1 (fluxField n x) := by
  have hr : ContDiff ℝ 1 (fun w : X d => ‖w‖^2) := contDiff_id.norm_sq ℝ
  have ht : ContDiff ℝ 1 (fun w : X d => (d:ℝ)-‖w‖^2) := contDiff_const.sub hr
  have hs : ContDiff ℝ 1 (fun w : X d => ⟪x,w⟫) := (innerSL ℝ x).contDiff
  have h2 := (ramp_c 0).comp ht
  have h3 := (ramp_c 1).comp ht
  have hp := (kernel_c (‖x‖^2) n).comp hs
  have hq := (kd_c (‖x‖^2) n).comp hs
  have ha := fluxWeight_c d n
  exact (J d 0).toContinuousLinearMap.contDiff.comp
    (((ha.mul h3).mul hq).neg.smul contDiff_const |>.add
      ((ha.mul ((((contDiff_const.mul h2).mul (contDiff_const.add hr)).mul hp).sub
        ((h3.mul hs).mul hq))).smul contDiff_id))

set_option maxHeartbeats 1500000 in
lemma flux_trace (n : ℕ) (x w : X d) :
    tangDiv (fluxField n x) w =
    fluxTest d n (‖w‖^2) * kernel (‖x‖^2) ⟪x,w⟫ n := by
  have hr := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have ht := hr.const_sub (d:ℝ)
  have hs := (innerSL ℝ x).hasFDerivAt (x := w)
  have h2 := (ramp_d 0 ((d:ℝ)-‖w‖^2)).comp_hasFDerivAt w ht
  have h3 := (ramp_d 1 ((d:ℝ)-‖w‖^2)).comp_hasFDerivAt w ht
  have hp := (kernel_d (‖x‖^2) ⟪x,w⟫ n).comp_hasFDerivAt w hs
  have hq := (kernel_dd (‖x‖^2) ⟪x,w⟫ n).comp_hasFDerivAt w hs
  have ha := (fluxWeight_d d n (sq_nonneg ‖w‖)).comp_hasFDerivAt w hr
  have hh := trace_pair x w (((ha.mul h3).mul hq).neg)
    (ha.mul ((((h2.const_mul (-6)).mul (hr.const_add 1)).mul hp).sub ((h3.mul hs).mul hq)))
  refine hh.trans ?_
  simp only [fluxTest, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, neg_apply,
    add_apply, sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    real_inner_comm x w, Nat.cast_zero,Nat.cast_one,zero_add,one_add_one_eq_two, pow_one, two_smul]
  have h0 : 1 + ‖w‖^2 ≠ 0 := by positivity
  field_simp
  linear_combination -(fluxWeight d n (‖w‖^2)) * (max ((d:ℝ)-‖w‖^2) 0)^3 *
    (1+‖w‖^2) * 2 * kernel_ode (‖x‖^2) ⟪x,w⟫ n

/-- Finite sums of products in separate variables allow integration to
commute with an algebraic linear functional on fields. -/
inductive Separated (d : ℕ) : (X d → X d → ℝ) → Prop where
  | pure (a b : X d → ℝ) (ha : Continuous a) : Separated d (fun w x => a w * b x)
  | add {f g} : Separated d f → Separated d g → Separated d (fun w x => f w x + g w x)

lemma Separated.mul {f g : X d → X d → ℝ} (hf : Separated d f) (hg : Separated d g) :
    Separated d (fun w x => f w x * g w x) := by
  induction hf with
  | pure a b ha =>
    induction hg with
    | pure u v hu =>
      simp_rw [mul_mul_mul_comm (a _) (b _) (u _) (v _)]
      exact .pure _ _ (ha.mul hu)
    | add _ _ h i => simp_rw [mul_add]; exact .add h i
  | add _ _ h i => simp_rw [add_mul]; exact .add h i

lemma separated_const (a : ℝ) : Separated d (fun _ _ => a) := by
  simpa using Separated.pure (d := d) (fun _ => (1:ℝ)) (fun _ => a) continuous_const

lemma separated_inner : Separated d (fun w x => ⟪x,w⟫) := by
  have hh (s : Finset (Fin d)) :
      Separated d (fun w x => ∑ i ∈ s, ⟪x,std d i⟫ * ⟪std d i,w⟫) := by
    induction s using Finset.induction_on with
    | empty => simpa using (separated_const (d := d) 0)
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi,mul_comm ⟪_,std d i⟫]
      exact .add (.pure _ _ (continuous_const.inner continuous_id)) ih
  simpa only [(std d).sum_inner_mul_inner] using hh Finset.univ

lemma kernel_separated (n : ℕ) :
    Separated d (fun w x => kernel (‖x‖^2) ⟪x,w⟫ n) := by
  have hs := separated_inner (d := d)
  have hr : Separated d (fun _ x => ‖x‖^2) := by
    simpa using Separated.pure (d := d) (fun _ => (1:ℝ)) (fun x => ‖x‖^2) continuous_const
  induction n using Nat.twoStepInduction with
  | zero => exact separated_const 1
  | one => simpa [kernel] using (separated_const (-1)).mul hs
  | more n ih ih' =>
    have ha := ((separated_const (-(2*(n:ℝ)+3))).mul hs).mul ih'
    have hb := ((separated_const (-(((n:ℝ)+1)^2))).mul (hr.add (hs.mul hs))).mul ih
    simp only [kernel,sub_eq_add_neg,sq]
    simpa only [neg_mul,sq] using ha.add hb

lemma outside_square {w : X d} (hw : w ∉ Metric.closedBall 0 (Real.sqrt d)) :
    max ((d:ℝ)-‖w‖^2) 0 = 0 := by
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hw
  exact max_eq_right (by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d), Real.sqrt_nonneg (d:ℝ)])

lemma flux_integral (n : ℕ) (x : X d) :
    (∫ w : X d, fluxTest d n (‖w‖^2) * kernel (‖x‖^2) ⟪x,w⟫ n) = 0 := by
  have hs : HasCompactSupport (fluxField n x) := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (Real.sqrt d))
    intro w hw
    simp [fluxField, outside_square hw]
  simpa only [funext (flux_trace n x)] using (compact_div _ (fluxField_c n x) hs).2.2

def acted (D : FieldDual d) (f : X d → X d → ℝ) (w : X d) :=
  D (fun x => f w x • x)

lemma Separated.swap {f : X d → X d → ℝ} (hf : Separated d f) (D : FieldDual d)
    {g : X d → ℝ} (hc : Continuous g) (hs : HasCompactSupport g) :
    Continuous (acted D f) ∧ (∀ x, Continuous (fun w => f w x)) ∧
      (∫ w, g w * acted D f w) = D (fun x => (∫ w, g w * f w x) • x) := by
  have hi (a : X d → ℝ) (ha : Continuous a) : Integrable (fun w => g w * a w) :=
    (hc.mul ha).integrable_of_hasCompactSupport hs.mul_right
  induction hf with
  | pure a b ha =>
    have he : acted D (fun w x => a w * b x) = fun w => a w * D (fun x => b x • x) := by
      funext w
      unfold acted
      simp_rw [mul_smul]
      exact map_smul D (a w) (fun x => b x • x)
    rw [he]
    refine ⟨ha.mul continuous_const, fun _ => ha.mul continuous_const, ?_⟩
    simp_rw [← mul_assoc,integral_mul_const,mul_smul]
    exact (map_smul D (∫ w, g w * a w) (fun x => b x • x)).symm
  | @add a b _ _ h h' =>
    have he : acted D (fun w x => a w x + b w x) = fun w => acted D a w + acted D b w := by
      funext w
      unfold acted
      simp_rw [add_smul]
      exact map_add D (fun x => a w x • x) (fun x => b w x • x)
    rw [he]
    refine ⟨h.1.add h'.1, fun x => (h.2.1 x).add (h'.2.1 x), ?_⟩
    simp_rw [mul_add,integral_add (hi _ h.1) (hi _ h'.1),h.2.2,h'.2.2,
      fun x => integral_add (hi _ (h.2.1 x)) (hi _ (h'.2.1 x)), add_smul]
    exact (map_add D (fun x => (∫ w, g w * a w x) • x)
      (fun x => (∫ w, g w * b w x) • x)).symm

lemma flux_pos (hn : 3 ≤ n) {r : ℝ} (hr : 0 ≤ r) (hr' : r < d) :
    0 < fluxTest d n r := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold fluxTest
  rw [max_eq_left (by linarith : 0 ≤ (d:ℝ)-r)]
  apply mul_pos (Real.rpow_pos_of_pos (by linarith) _)
  have ht : 0 < (d:ℝ)-r := by linarith
  have h1 : 0 < (n:ℝ)^2*((d:ℝ)-r) - 3*(2*d+(4-4*(n:ℝ))*r) := by
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^2-9 by nlinarith) ht.le]
  linarith only [mul_pos h1 (pow_pos ht 2),show 0 ≤ 4*r*(1+r)*(6*((d:ℝ)-r)) by positivity]

def score (D : FieldDual d) (n : ℕ) := acted D (fun w x => kernel (‖x‖^2) ⟪x,w⟫ n)

lemma high_score (D : FieldDual d) (hn : 3 ≤ n)
    (hp : ∀ w : X d, ‖w‖^2 ≤ d → 0 ≤ score D n w)
    (w : X d) (hw : ‖w‖^2 < d) : score D n w = 0 := by
  let g := fun z : X d => fluxTest d n (‖z‖^2)
  have hc : Continuous g := by
    have ha := (fluxWeight_c d n).continuous
    unfold g fluxTest
    exact ha.mul (by fun_prop)
  have hs : HasCompactSupport g := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 (Real.sqrt d))
    intro z hz
    simp [g,fluxTest,outside_square hz]
  obtain ⟨ha,_,he⟩ := (kernel_separated n).swap D hc hs
  have hz : (∫ z, g z * score D n z) = 0 := by
    rw [score,he]
    change D (fun x => (∫ z : X d, fluxTest d n (‖z‖^2) * kernel (‖x‖^2) ⟪x,z⟫ n) • x) = 0
    simp only [flux_integral,zero_smul]
    exact D.map_zero
  have hnn (z : X d) : 0 ≤ g z * score D n z := by
    by_cases h : ‖z‖^2 < d
    · exact mul_nonneg (flux_pos hn (sq_nonneg _) h).le (hp z h.le)
    · simp [g,fluxTest,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  by_contra he'
  exact (integral_pos_of_integrable_nonneg_nonzero (hc.mul ha)
    ((hc.mul ha).integrable_of_hasCompactSupport hs.mul_right) hnn
    (mul_ne_zero (flux_pos hn (sq_nonneg _) hw).ne' he')).ne' hz

lemma score_frame (D : FieldDual d) (R : X d ≃ₗᵢ[ℝ] X d) (a : ℝ) :
    (∑ i, score D 2 (R (a • std d i))) = (2*a^2 - d) * D (fun x => ‖x‖^2 • x) := by
  let F := fun i (x : X d) => kernel (‖x‖^2) ⟪x,R (a • std d i)⟫ 2 • x
  change (∑ i, D (F i)) = _
  rw [← map_sum, ← smul_eq_mul, ← map_smul]
  apply congrArg D
  funext x
  rw [Finset.sum_apply, Pi.smul_apply,smul_smul]
  unfold F
  rw [← Finset.sum_smul]
  congr 1
  have he (i : Fin d) : kernel (‖x‖^2) ⟪x,R (a • std d i)⟫ 2 =
      2*a^2 * (⟪R.symm x,std d i⟫ * ⟪std d i,R.symm x⟫) - ‖x‖^2 := by
    have h : ⟪x,R (a • std d i)⟫ = a*⟪R.symm x,std d i⟫ := by
      rw [← R.symm.inner_map_map x, R.symm_apply_apply,real_inner_smul_right]
    rw [h, real_inner_comm (R.symm x) (std d i)]
    norm_num [kernel]
    ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,(std d).sum_inner_mul_inner,
    real_inner_self_eq_norm_sq,LinearIsometryEquiv.norm_map,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

lemma second_score (hd : 0 < d) (D : FieldDual d)
    (hp : ∀ w : X d, ‖w‖^2 ≤ d → 0 ≤ score D 2 w) (w : X d) (hw : ‖w‖^2 < d) :
    score D 2 w = 0 := by
  have hr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl (R : X d ≃ₗᵢ[ℝ] X d) (a : ℝ) (ha : a^2 ≤ d) (i : Fin d) :
      0 ≤ score D 2 (R (a • std d i)) :=
    hp _ (by simpa [norm_smul,OrthonormalBasis.norm_eq_one] using ha)
  let I := LinearIsometryEquiv.refl ℝ (X d)
  have h0 := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => hl I 0 (by simp) i)
  have h1 := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => hl I (Real.sqrt d) (Real.sq_sqrt hr.le).le i)
  rw [score_frame] at h0
  rw [score_frame,Real.sq_sqrt hr.le] at h1
  have hz : D (fun x => ‖x‖^2 • x) = 0 := by
    apply (mul_eq_zero.mp (show (d:ℝ) * D (fun x => ‖x‖^2 • x) = 0 by linarith)).resolve_left hr.ne'
  let i : Fin d := ⟨0,hd⟩
  let R := (ℝ ∙ (‖w‖ • std d i - w))ᗮ.reflection
  have he : R (‖w‖ • std d i) = w :=
    Submodule.reflection_sub (by simp [norm_smul])
  have hh := score_frame D R ‖w‖
  rw [hz,mul_zero] at hh
  simpa only [he] using (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => hl R ‖w‖ hw.le j)).mp hh i (Finset.mem_univ i)

/-! ### Dimension one

The radius available for the cross family may be small in dimension one.
Instead vary the tangent component of the bias. A bounded smooth function
whose derivative of some order at least two is nonnegative is constant. -/

lemma bounded_slope {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hm : Monotone (deriv f)) {C : ℝ} (hc : ∀ x, f x ≤ C) (x : ℝ) : deriv f x = 0 := by
  have ha (y : ℝ) : f x + (y-x)*deriv f x ≤ f y := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h hf.continuous.continuousOn
        (fun z _ => (hf z).hasDerivAt)
      have hh := hm hs.1.le
      rw [he] at hh
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hh]
    · simp [h]
    · obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) h hf.continuous.continuousOn
        (fun z _ => (hf z).hasDerivAt)
      have hh := hm hs.2.le
      rw [he] at hh
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hh]
  by_contra hne
  have hb := (ha (x+(C+1-f x)/deriv f x)).trans (hc _)
  rw [add_sub_cancel_left,div_mul_cancel₀ _ hne] at hb
  linarith

lemma bounded_higher (n : ℕ) {f : ℝ → ℝ} (hf : Smooth f)
    {C : ℝ} (hc : ∀ x, |f x| ≤ C)
    (hp : ∀ x, 0 ≤ iteratedDeriv (n+2) f x) : ∀ x, deriv f x = 0 := by
  induction n generalizing f C with
  | zero =>
    apply bounded_slope ((hf 1).differentiable (by simp)) _ (fun x => (le_abs_self _).trans (hc x))
    apply monotone_of_deriv_nonneg
    · simpa only [iteratedDeriv_one] using
        ((hf 2).differentiable_iteratedDeriv 1 (by norm_num))
    · simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hp
  | succ n ih =>
    apply bounded_slope ((hf 1).differentiable (by simp)) _ (fun x => (le_abs_self _).trans (hc x))
    have hm : Monotone (iteratedDeriv (n+2) f) :=
      monotone_of_deriv_nonneg ((hf (n+2+1)).differentiable_iteratedDeriv (n+2)
        (by exact_mod_cast Nat.lt_succ_self _)) (by simpa only [iteratedDeriv_succ (f := f) (n := n+2)] using hp)
    intro x y hxy
    let a := y-x
    let g := fun t => f (a+t)
    have hg : Smooth g := fun i => (hf i).comp (contDiff_const.add contDiff_id)
    have hh : ∀ t, |(g - f) t| ≤ C+C := fun t =>
      (abs_sub _ _).trans (add_le_add (hc (a+t)) (hc t))
    have hz := ih (f := g-f) (fun i => (hg i).sub (hf i)) hh (by
      intro t
      rw [iteratedDeriv_sub (hg _).contDiffAt (hf _).contDiffAt]
      unfold g
      rw [iteratedDeriv_comp_const_add]
      exact sub_nonneg.mpr (hm (by unfold a; linarith))) x
    rw [deriv_sub ((hg 1).differentiable (by simp) x)
      ((hf 1).differentiable (by simp) x),sub_eq_zero] at hz
    unfold g at hz
    rw [deriv_comp_const_add,show a+x = y by unfold a;ring] at hz
    exact hz.ge

def sig (s : ℝ) := s * (Real.sqrt (1+s^2))⁻¹

lemma sig_smooth : Smooth sig := by
  intro m
  unfold sig
  exact contDiff_id.mul (((contDiff_const.add (contDiff_id.pow 2)).sqrt
    (fun x => by dsimp; positivity)).inv (fun x => by dsimp; positivity))

lemma sign_sig (a : ℝ) (n : ℕ)
    (h : ∀ q : ℝ, 0 ≤ iteratedDeriv (n+2) sig q * a) : a = 0 := by
  let f := fun q => a * sig q
  have hc (q : ℝ) : |f q| ≤ |a| := by
    have hq : |q| ≤ Real.sqrt (1+q^2) := by
      simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (show q^2 ≤ 1+q^2 by linarith)
    unfold f sig
    rw [abs_mul,abs_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr hq)
  have hf : Smooth f := fun i => contDiff_const.mul (sig_smooth i)
  have hd := bounded_higher n hf hc (by
    intro q
    unfold f
    rw [iteratedDeriv_const_mul_field,mul_comm]
    exact h q)
  have hz := is_const_of_deriv_eq_zero ((hf 1).differentiable (by simp)) hd 1 0
  simpa [f,sig] using hz

lemma dim_one_repr (x : X 1) : ⟪std 1 0,x⟫ • std 1 0 = x := by
  have he := (std 1).sum_repr' x
  rw [Fin.sum_univ_one] at he
  exact he

lemma dim_one_moment (hr : 0 ≤ ρ) {D : FieldDual 1} {h : Y 1 k}
    (hh : ‖h‖ = 1) (hs : S 1 k h = -h) (n : ℕ)
    (hp : PosTerms ρ k (n+2) D) : MomentZero D (n+2) := by
  let e := std 1 0
  let u := pad k e
  let m := fun x : X 1 => ⟪e,x⟫
  let F := fun x => (m x)^(n+2) • e
  have hu : ‖u‖ = 1 := axis_norm 0
  have ho : ⟪u,h⟫ = 0 := S_orthogonal hs e
  have hq (q : ℝ) : ‖h + q • u‖ = Real.sqrt (1+q^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (h+q • u)),add_comm h]
    simpa [add_comm] using congrArg Real.sqrt (two_axis_norm hu hh ho q 1)
  have heq (q : ℝ) :
      term (n+2) (h + q • u) (planeMap 0) = iteratedDeriv (n+2) sig q • F := by
    funext x
    have hx : planeMap (0 : EndY 1 k) x = m x • u := by
      change J 1 k x + 0 = m x • J 1 k e
      rw [add_zero, ← map_smul, show m x • e = x from dim_one_repr x]
    have he : (fun t : ℝ => proj 1 k (direction (h + q • u + t • planeMap 0 x))) =
        fun t => sig (q + m x * t) • e := by
      funext t
      rw [hx,smul_smul,mul_comm t,add_assoc, ← add_smul,direction,hq,map_smul,map_add,
        proj_normal hs,zero_add,map_smul,show proj 1 k u = e from rfl, smul_smul,sig,mul_comm]
    have hg : ContDiff ℝ (↑(n+2 : ℕ)) (fun t => sig (q + t)) :=
      (sig_smooth _).comp (contDiff_const.add contDiff_id)
    have hg' : ContDiff ℝ (↑(n+2 : ℕ)) (fun t => sig (q + m x * t)) :=
      hg.comp (contDiff_const.mul contDiff_id)
    rw [term,he,iteratedDeriv_smul_const hg'.contDiffAt]
    have h1 := congrFun (iteratedDeriv_comp_const_mul hg (m x)) 0
    simp only [iteratedDeriv_comp_const_add,mul_zero,add_zero] at h1
    rw [h1,Pi.smul_apply,show F x = (m x)^(n+2) • e from rfl,smul_smul,mul_comm]
  have hz : D F = 0 := by
    apply sign_sig _ n
    intro q
    have hn : h + q • u ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; positivity)
    have ha := hp 0 (by intro x y; simp) (by rwa [norm_zero]) _ hn
    rwa [heq,map_smul,smul_eq_mul] at ha
  intro l v
  have he : (fun x => l x ^ (n+2) • v) = (l e ^ (n+2) * m v) • F := by
    funext x
    have hl : l x = m x * l e := by
      rw [← smul_eq_mul,← map_smul,show m x • e = x from dim_one_repr x]
    rw [hl,mul_pow,Pi.smul_apply,show F x = (m x)^(n+2) • e from rfl,
      show v = m v • e from (dim_one_repr v).symm]
    simp only [smul_smul]
    rw [show m (m v • e) = m v by rw [show m v • e = v from dim_one_repr v]]
    congr 1
    ring
  rw [he,map_smul,hz,smul_zero]

/-! ### Induction on the homogeneous degree -/

lemma score_eq (D : FieldDual d) {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    (n : ℕ) (w : X d) :
    D (term (n+1) h (crossPlane h w)) = ((n:ℝ)+1) * score D n w := by
  have he : term (n+1) h (crossPlane h w) =
      ((n:ℝ)+1) • (fun x => kernel (‖x‖^2) ⟪x,w⟫ n • x) := by
    funext x
    rw [cross_kernel hh hs,Pi.smul_apply,real_inner_comm w x]
  rw [he,map_smul]
  rfl

lemma zero_moment (hr : 0 ≤ ρ) {D : FieldDual d} (hp : PosTerms ρ k 0 D) :
    MomentZero D 0 := by
  intro l v
  by_cases hv : v = 0
  · subst v
    simp only [smul_zero]
    exact D.map_zero
  have hu : pad k v ≠ 0 := by
    change J d k v ≠ 0
    exact (map_ne_zero_iff _ (J d k).injective).mpr hv
  have hz := even_terms (by simp) hp 0 (by intro x y; simp) (by rwa [norm_zero]) _ hu
  have he : (fun x => l x ^ 0 • v) = ‖pad k v‖ • term 0 (pad k v) (planeMap 0) := by
    funext x
    simp only [term,iteratedDeriv_zero,Pi.smul_apply,zero_smul,add_zero,direction,map_smul,
      proj_pad,pow_zero,one_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hu)]
  rw [he,map_smul,hz,smul_zero]

lemma first_moment (hd : 0 < d) (hr : 0 ≤ ρ) (hr' : ρ < 1) (p : Tuning d ρ)
    {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {D : FieldDual d} (hp : PosTerms ρ k 1 D) : MomentZero D 1 := by
  have ht : Continuous (fun w : X d => (1-ρ^2)*‖w‖^2) := by fun_prop
  have hu : (1-ρ^2)*‖(0 : X d)‖^2 < ρ^2 := by
    have := p.ha.trans p.slack
    simpa using (sq_pos_of_pos this)
  apply cross_moment hh hs
  filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hu)] with w hw
  refine ⟨?_, fun _ hb => cross_sign hp hr hr' hh hs (le_of_lt hw) hb⟩
  rw [score_eq D hh hs 0]
  simp only [score,acted,kernel,one_smul,first_zero hd p hh hs hp,mul_zero]

lemma score_one (D : FieldDual d)
    (hp : ∀ w : X d, ‖w‖^2 ≤ d → 0 ≤ score D 1 w) (w : X d) (hw : ‖w‖^2 < d) :
    score D 1 w = 0 := by
  have hn := hp (-w) (by rw [norm_neg]; exact hw.le)
  have he : score D 1 (-w) = -score D 1 w := by
    unfold score acted
    rw [← map_neg]
    apply congrArg D
    funext x
    simp [kernel,inner_neg_right]
  rw [he,neg_nonneg] at hn
  exact le_antisymm hn (hp w hw.le)

lemma higher_moment (hd : 2 ≤ d) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (ht : 4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2)
    {h : Y d k} (hh : ‖h‖ = 1) (hs : S d k h = -h)
    {D : FieldDual d} (n : ℕ) (hn : 1 ≤ n) (hp : PosTerms ρ k (n+1) D) :
    MomentZero D (n+1) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hbound : (1-ρ^2)*d ≤ ρ^2 := calc
    _ = (1-ρ)*((1+ρ)*d) := by ring
    _ ≤ (1-ρ)*(4*((d:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ ≤ ρ^2 := by linarith
  have hsign (w : X d) (hw : ‖w‖^2 ≤ d) (b : Y d k) (hb : b ≠ 0) :
      0 ≤ D (term (n+1) b (crossPlane h w)) :=
    cross_sign hp hr hr' hh hs ((mul_le_mul_of_nonneg_left hw (by nlinarith)).trans hbound) hb
  have hnonneg (w : X d) (hw : ‖w‖^2 ≤ d) : 0 ≤ score D n w := by
    have ha := hsign w hw h (norm_ne_zero_iff.mp (by rw [hh]; simp))
    rw [score_eq D hh hs] at ha
    exact nonneg_of_mul_nonneg_right ha (by positivity)
  have hz : ∀ w : X d, ‖w‖^2 < d → score D n w = 0 := by
    rcases show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega with h1|h2|h3
    · subst n; exact score_one D hnonneg
    · subst n; exact second_score (by omega) D hnonneg
    · exact high_score D h3 hnonneg
  have hc : Continuous (fun w : X d => ‖w‖^2) := by fun_prop
  apply cross_moment hh hs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show ‖(0:X d)‖^2 < d by
    rw [norm_zero]; linarith))] with w hw
  refine ⟨?_, hsign w (le_of_lt hw)⟩
  rw [score_eq D hh hs,hz w hw,mul_zero]

theorem polar_moments (hd : 0 < d) (hr : 0 ≤ ρ) (hr' : ρ < 1)
    (ht : 4 * ((d : ℝ) - 1) * (1 - ρ) < ρ ^ 2)
    (hk : 0 < k) (p : Tuning d ρ) {L : Jet d →L[ℝ] ℝ} {D : FieldDual d}
    (he : ExtendsJet L D) (hl : Polar ρ k L) (n : ℕ) : MomentZero D n := by
  obtain ⟨h,hh,hs⟩ := normal_unit hk d
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hp : PosTerms ρ k n D := by
      intro E hE hE' b hb
      exact term_sign hk he hl hE hE' hb n (fun m hm => (ih m hm).term_zero hb _)
    match n with
    | 0 => exact zero_moment hr hp
    | 1 => exact first_moment hd hr hr' p hh hs hp
    | m+2 =>
      by_cases hd' : d = 1
      · subst d
        exact dim_one_moment hr hh hs m hp
      exact higher_moment (by omega) hr hr' ht hh hs (m+1) (by omega) hp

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
  intro good
  constructor
  · intro hg M hM V hv
    obtain ⟨p⟩ := tuning_exists hd hρ₀ hρ₁ hg.2
    refine ⟨exact_realization hd hg.1 p M V hv, ?_⟩
    apply realization_of_cone (stabilizes hd hg.1 p) M (fun _ => (hv 1).contDiffAt)
    refine polynomial_suffices (stabilizes hd hg.1 p) ?_ V hv
    intro L hL f hf v
    obtain ⟨D,he⟩ := extend_jet L
    rw [testJet, ← he]
    exact moments_to_tests (polar_moments hd hρ₀ hρ₁ hg.2 hg.1 p he hL) hf v
  · intro bad n f hf
    exact obstruction hd hρ₁ bad f hf

end ClippingUniversality
