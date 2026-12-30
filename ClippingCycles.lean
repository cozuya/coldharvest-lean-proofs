module
public import Mathlib
@[expose] public section

noncomputable section

open scoped BigOperators RealInnerProductSpace

namespace ClippingCycles

abbrev E (n : ℕ) :=
  EuclideanSpace ℝ (Fin n)

def clip {n : ℕ} (v : E n) : E n :=
  (max (1 : ℝ) ‖v‖)⁻¹ • v

def drift {n N : ℕ}
    (f : Fin N → E n → ℝ)
    (z : E n) : E n :=
  -((N : ℝ)⁻¹ •
    (∑ i : Fin N, clip (gradient (f i) z)))

def Smooth {n N : ℕ}
    (f : Fin N → E n → ℝ) : Prop :=
  ∀ i : Fin N, ∀ m : ℕ, ContDiff ℝ m (f i)

def Admissible {n N : ℕ}
    (ρ : ℝ) (f : Fin N → E n → ℝ) : Prop :=
  0 < N ∧
  Smooth f ∧
  (∀ z : E n,
    (∑ i : Fin N, f i z) =
      (N : ℝ) * (‖z‖ ^ 2 / 2)) ∧
  (∀ (i : Fin N) (z : E n),
    ‖fderiv ℝ (gradient (f i)) z -
      ContinuousLinearMap.id ℝ (E n)‖ ≤ ρ)

def ConditionBound {n N : ℕ}
    (μ κ : ℝ) (f : Fin N → E n → ℝ) : Prop :=
  0 < μ ∧
  ∀ (i : Fin N) (z : E n),
    ∃ l : ℝ, μ ≤ l ∧
      ∀ v : E n,
        l * ‖v‖ ^ 2 ≤
          ⟪v, fderiv ℝ (gradient (f i)) z v⟫ ∧
        ⟪v, fderiv ℝ (gradient (f i)) z v⟫ ≤
          κ * l * ‖v‖ ^ 2

def PeriodicSolution {n N : ℕ}
    (f : Fin N → E n → ℝ)
    (T : ℝ) (γ : ℝ → E n) : Prop :=
  0 < T ∧
  (∀ t : ℝ, HasDerivAt γ (drift f (γ t)) t) ∧
  (∀ t : ℝ, γ (t + T) = γ t)

open Set Filter Topology MeasureTheory Metric
variable {n N : ℕ}
abbrev Form (n : ℕ) := E n → E n →L[ℝ] ℝ

def curl (W : E n → E n →L[ℝ] ℝ) (z u v : E n) : ℝ :=
  fderiv ℝ W z u v - fderiv ℝ W z v u

def work (T : ℝ) (x a : ℝ → E n) (W : E n → E n →L[ℝ] ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, W (x t) (a t)

/-! ### Line integrals along closed curves -/

lemma intDiff {P D : ℝ → ℝ → ℝ}
    (hp : ∀ s, Continuous (P s)) (hd : Continuous (Function.uncurry D))
    (h : ∀ s t, HasDerivAt (fun r => P r t) (D s t) s) (s T : ℝ) :
    HasDerivAt (fun r => ∫ t in (0 : ℝ)..T, P r t) (∫ t in (0 : ℝ)..T, D s t) s := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn hd.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (F' := D) (bound := fun _ => C)
    (closedBall_mem_nhds s one_pos) (.of_forall fun r => (hp r).aestronglyMeasurable)
    ((hp s).intervalIntegrable _ _) (show Continuous (D s) from hd.comp (show Continuous (fun t : ℝ => (s,t)) by fun_prop)).aestronglyMeasurable
    (.of_forall fun t ht r hr => hC (r,t) ⟨hr, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (.of_forall fun t _ r _ => h r t)).2

/-- Differentiate along a straight homotopy. Subtracting the integral of the total
 time derivative of `W (X s t) (y t)` leaves the alternating part of the derivative. -/
lemma variation {x y a b : ℝ → E n} {T : ℝ} {W : E n → E n →L[ℝ] ℝ}
    (hw : ContDiff ℝ 1 W) (hx : ∀ t, HasDerivAt x (a t) t)
    (hy : ∀ t, HasDerivAt y (b t) t) (ha : Continuous a) (hb : Continuous b)
    (px : x T = x 0) (py : y T = y 0) (s : ℝ) :
    HasDerivAt (fun r => work T (fun t => x t + r • y t) (fun t => a t + r • b t) W)
      (∫ t in (0 : ℝ)..T, curl W (x t + s • y t) (y t) (a t + s • b t)) s := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have cw := hw.continuous
  have cd := hw.continuous_fderiv one_ne_zero
  let X := fun (r t : ℝ) => x t + r • y t
  let A := fun (r t : ℝ) => a t + r • b t
  let D := fun r t => fderiv ℝ W (X r t) (y t) (A r t) + W (X r t) (b t)
  let H := fun t => fderiv ℝ W (X s t) (A s t) (y t) + W (X s t) (b t)
  have cD : Continuous (Function.uncurry D) := by
    unfold Function.uncurry D X A
    fun_prop
  have cH : Continuous H := by unfold H X A; fun_prop
  have dW := fun z => (hw.differentiable one_ne_zero z).hasFDerivAt
  have dH : ∀ t, HasDerivAt (fun u => W (X s u) (y u)) (H t) t :=
    fun t => ((dW _).comp_hasDerivAt t ((hx t).add ((hy t).const_smul s))).clm_apply (hy t)
  have iH := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dH t)
    (cH.intervalIntegrable 0 T)
  simp only [X, px, py, sub_self] at iH
  have eq : (fun t => curl W (x t + s • y t) (y t) (a t + s • b t)) =
      fun t => D s t - H t := by
    funext t
    unfold curl D H X A
    ring
  have cDs : Continuous (D s) := by unfold D X A; fun_prop
  rw [eq, intervalIntegral.integral_sub (cDs.intervalIntegrable _ _)
    (cH.intervalIntegrable _ _), iH, sub_zero]
  apply intDiff (P := fun r t => W (X r t) (A r t)) (D := D) _ cD
  · intro r t
    have dr (u v : E n) : HasDerivAt (fun q : ℝ => u + q • v) v r := by
      simpa using ((hasDerivAt_id' r).smul_const v).const_add u
    exact ((dW _).comp_hasDerivAt r (dr (x t) (y t))).clm_apply (dr (a t) (b t))
  · intro r; unfold X A; fun_prop

lemma changeBound {x y a b : ℝ → E n} {T h C : ℝ} {W : Form n}
    (hw : ContDiff ℝ 1 W) (hx : ∀ t, HasDerivAt x (a t) t)
    (hy : ∀ t, HasDerivAt y (b t) t) (ha : Continuous a) (hb : Continuous b)
    (px : x T = x 0) (py : y T = y 0) (ht : 0 < T) (hh : 0 < h)
    (hc : ∀ s ∈ Ioo 0 h, ∀ t ∈ Icc 0 T,
      |curl W (x t + s • y t) (y t) (a t + s • b t)| ≤ C) :
    |work T (fun t => x t + h • y t) (fun t => a t + h • b t) W - work T x a W| ≤
      C * T * h := by
  have d := variation hw hx hy ha hb px py
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope _ _ hh
    (fun r _ => (d r).continuousAt.continuousWithinAt) (fun r _ => d r)
  have bnd := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => curl W (x t + s • y t) (y t) (a t + s • b t)) (a := 0) (b := T)
    (fun t ht' => (Real.norm_eq_abs _).le.trans
      (hc s hs t (uIcc_of_le ht.le ▸ uIoc_subset_uIcc ht')))
  rw [he] at bnd
  simp only [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_of_pos hh, zero_smul,
    add_zero] at bnd
  exact (div_le_iff₀ hh).mp bnd

def pull (G : E n → E n) (W : Form n) : Form n :=
  fun z => (W (G z)).comp (fderiv ℝ G z)

lemma pull_spec {G : E n → E n} {W : Form n} (hg : ContDiff ℝ 2 G)
    (hw : ContDiff ℝ 1 W) :
    ContDiff ℝ 1 (pull G W) ∧ ∀ z u v, curl (pull G W) z u v =
      curl W (G z) (fderiv ℝ G z u) (fderiv ℝ G z v) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ G) := hg.fderiv_right (by norm_num)
  refine ⟨(hw.comp (hg.of_le (by norm_num))).clm_comp hd, ?_⟩
  intro z u v
  have h := (((hw.differentiable one_ne_zero (G z)).hasFDerivAt.comp z
    (hg.differentiable (by norm_num) z).hasFDerivAt).clm_comp
    (hd.differentiable one_ne_zero z).hasFDerivAt).fderiv
  have hs := (hg.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  unfold curl pull
  simp only [Function.comp_apply] at h
  rw [h]
  simp [hs.eq u v]

def Good (K : Set (E n)) (c : ℝ) (W : Form n) : Prop :=
  ContDiff ℝ 1 W ∧ ∀ z ∈ K, ∀ u v, |curl W z u v| ≤ c * ‖u‖ * ‖v‖

/-- Values of the line integral with the exterior derivative bounded by one. -/
def scores (K : Set (E n)) (T : ℝ) (x a : ℝ → E n) : Set ℝ :=
  {r | ∃ W, Good K 1 W ∧ work T x a W = r}

lemma work_le {K : Set (E n)} {T c : ℝ} {x a : ℝ → E n} {W : Form n}
    (hb : BddAbove (scores K T x a)) (hc : 0 < c) (hw : Good K c W) :
    work T x a W ≤ c * sSup (scores K T x a) := by
  have hg : Good K 1 (fun z => c⁻¹ • W z) := by
    refine ⟨(contDiff_const (c := c⁻¹)).smul hw.1, ?_⟩
    intro z hz u v
    have d := ((hw.1.differentiable one_ne_zero z).hasFDerivAt.const_smul c⁻¹).fderiv
    unfold curl
    change |fderiv ℝ (c⁻¹ • W) z u v - fderiv ℝ (c⁻¹ • W) z v u| ≤ _
    rw [d]
    simp only [smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_inv,
      abs_of_pos hc, one_mul]
    rw [inv_mul_le_iff₀ hc, ← mul_assoc]
    exact hw.2 z hz u v
  have h := le_csSup hb (show work T x a (fun z => c⁻¹ • W z) ∈ scores K T x a from
    ⟨_,hg,rfl⟩)
  simp only [work, smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul] at h
  exact (inv_mul_le_iff₀ hc).mp h

lemma boundedScores {x a : ℝ → E n} {T R : ℝ}
    (hx : ∀ t, HasDerivAt x (a t) t) (ha : Continuous a)
    (px : x T = x 0) (ht : 0 < T) (hr : 0 < R)
    (hK : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R) :
    BddAbove (scores (closedBall 0 R) T x a) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨R * B * T, ?_⟩
  rintro _ ⟨W,hw,rfl⟩
  have h := changeBound (C := R * B) hw.1 (fun t => hasDerivAt_const t (0 : E n))
    hx continuous_const ha rfl px ht one_pos
  have hs : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ‖s • x t‖ ≤ R ∧ ‖s • a t‖ ≤ B := by
    intro s hs t ht'
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hK t ht'),
      (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hB t ht')⟩
  specialize h (by
    intro s hs' t ht'
    obtain ⟨u,v⟩ := hs s hs' t ht'
    simp only [zero_add]
    apply (hw.2 _ (by simpa using u) _ _).trans
    rw [one_mul]
    exact mul_le_mul (hK t ht') v (norm_nonneg _) hr.le)
  simp [work] at h
  exact le_trans (le_abs_self _) h

/-! ### Contraction of the curl bound by one Euler step -/

def Pair (u v : E n) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫ = 0

lemma curlBound {W : Form n} {z : E n} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u v, Pair u v → |curl W z u v| ≤ c) (u v : E n) :
    |curl W z u v| ≤ c * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp [hu, curl]
  let e := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := norm_smul_inv_norm hu
  have eu : ‖u‖ • e = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) _
  let w := v - ⟪e,v⟫ • e
  have ew : ⟪e,w⟫ = 0 := by simp [w,inner_sub_right,real_inner_smul_right,he]
  have wv : ‖w‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    unfold w
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v e, norm_smul,
      Real.norm_eq_abs, he, mul_one, sq_abs]
    nlinarith
  have eq : curl W z u v = ‖u‖ * curl W z e w := by
    conv => lhs; rw [← eu]
    simp [curl, w, map_sub, map_smul]
    ring
  rw [eq, abs_mul, abs_norm]
  by_cases hw : w = 0
  · simp only [hw,curl,map_zero,zero_apply,sub_self,abs_zero,mul_zero]
    positivity
  have hh := h e (‖w‖⁻¹ • w) ⟨he,norm_smul_inv_norm hw, by rw [real_inner_smul_right,ew,mul_zero]⟩
  have eq' : curl W z e w = ‖w‖ * curl W z e (‖w‖⁻¹ • w) := by
    simp only [curl, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_sub, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_mul]
  rw [eq', abs_mul, abs_norm]
  calc
    _ ≤ ‖u‖ * (‖v‖ * c) := by gcongr
    _ = _ := by ring

lemma tube {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    {P : ℝ → X → Prop} (ho : IsOpen {p : ℝ × X | P p.1 p.2})
    (hp : ∀ x ∈ K, P 0 x) : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, P s x := by
  obtain ⟨U,V,hu,_,h0,hv,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) hk ho (by
      rintro ⟨s,x⟩ ⟨hs,hx⟩
      change s = 0 at hs
      subst s
      exact hp x hx)
  filter_upwards [hu.mem_nhds (h0 (mem_singleton _))] with s hs x hx
  exact h (show (s,x) ∈ U ×ˢ V from ⟨hs,hv hx⟩)

def Inward (R : ℝ) (V : E n → E n) : Prop :=
  ∀ z, ‖z‖ = R → ⟪z,V z⟫ < 0

lemma stays {R : ℝ} (hr : 0 < R) {V : E n → E n} (hv : Continuous V)
    (hi : Inward R V) :
    ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → MapsTo (fun z => z + s • V z)
      (closedBall 0 R) (closedBall 0 R) := by
  have ev := tube (isCompact_closedBall (0 : E n) R)
    (P := fun s z => ‖z + s • V z‖ < R ∨ 2 * ⟪z,V z⟫ + s * ‖V z‖ ^ 2 < 0)
    (by
      change IsOpen ({p : ℝ × E n | ‖p.2 + p.1 • V p.2‖ < R} ∪
        {p : ℝ × E n | 2 * ⟪p.2,V p.2⟫ + p.1 * ‖V p.2‖ ^ 2 < 0})
      exact (isOpen_lt (by fun_prop) continuous_const).union (isOpen_lt (by fun_prop) continuous_const)) (by
        intro z hz
        rw [mem_closedBall,dist_zero_right] at hz
        rcases hz.lt_or_eq with h|h
        · left; simpa using h
        · right; linarith [hi z h])
  filter_upwards [ev] with s hs hpos z hz
  simp only [mem_closedBall,dist_zero_right]
  rcases hs z hz with h|h
  · exact h.le
  rw [mem_closedBall,dist_zero_right] at hz
  apply le_of_sq_le_sq _ hr.le
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  nlinarith [mul_neg_of_pos_of_neg hpos h, pow_le_pow_left₀ (norm_nonneg z) hz 2]

def trace2 (A : E n →L[ℝ] E n) (u v : E n) := ⟪u,A u⟫ + ⟪v,A v⟫

def Shrinks (K : Set (E n)) (σ : ℝ) (V : E n → E n) : Prop :=
  ∀ z ∈ K, ∀ u v, Pair u v → trace2 (fderiv ℝ V z) u v ≤ -σ

lemma lenStep {u : E n} (hu : ‖u‖ = 1) {A : E n →L[ℝ] E n} {L : ℝ} (ha : ‖A‖ ≤ L)
    {s : ℝ} (hs : 0 < s) :
    ‖u + s • A u‖ ^ 2 ≤ 1 + 2 * s * ⟪u,A u⟫ + s ^ 2 * L ^ 2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    hu,one_pow,mul_pow,← mul_assoc]
  have h := A.le_of_opNorm_le ha u
  rw [hu,mul_one] at h
  gcongr

/-- On an orthonormal pair the product of the new lengths is at most the mean of
 their squares. The linear term of this mean is the two-plane trace. -/
lemma stepGood {V : E n → E n} {K : Set (E n)} {σ L h : ℝ}
    (hv : ContDiff ℝ 2 V) (ht : Shrinks K σ V)
    (hl : ∀ z ∈ K, ‖fderiv ℝ V z‖ ≤ L) (hh : 0 < h)
    (hc : 0 < 1 - σ / 2 * h) (hs : h * L ^ 2 ≤ σ / 2)
    (hm : MapsTo (fun z => z + h • V z) K K) {W : Form n} (hw : Good K 1 W) :
    Good K (1 - σ / 2 * h) (pull (fun z => z + h • V z) W) := by
  obtain ⟨hd,hcurl⟩ := pull_spec (G := fun z => z + h • V z) (by fun_prop) hw.1
  refine ⟨hd, fun z hz => curlBound hc.le ?_⟩
  intro u v p
  rw [hcurl]
  apply (hw.2 _ (hm hz) _ _).trans
  have d : ∀ z, HasFDerivAt (fun z => z + h • V z)
      (ContinuousLinearMap.id ℝ _ + h • fderiv ℝ V z) z :=
    fun z => (hasFDerivAt_id z).add ((hv.differentiable (by norm_num) z).hasFDerivAt.const_smul h)
  rw [(d z).fderiv]
  simp only [one_mul, add_apply, ContinuousLinearMap.id_apply,smul_apply]
  have htr := ht z hz u v p
  unfold trace2 at htr
  have h1 := lenStep p.1 (hl z hz) hh
  have h2 := lenStep p.2.1 (hl z hz) hh
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hs hh.le,
    mul_le_mul_of_nonneg_left htr hh.le,
    sq_nonneg (‖u + h • fderiv ℝ V z u‖ - ‖v + h • fderiv ℝ V z v‖)]

/-- Compare each integral to the integral of the pulled-back form. The error from the
 homotopy is uniform over all test forms, so the same estimate holds for the supremum. -/
lemma approxBound {x a : ℝ → E n} {T R σ ε : ℝ}
    (hx : ∀ t, HasDerivAt x (a t) t) (ha : Continuous a)
    (px : x T = x 0) (ht : 0 < T) (hr : 0 < R)
    (hK : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R)
    (hs : 0 < σ) {V : E n → E n} (hv : ContDiff ℝ 2 V)
    (hi : Inward R V) (htr : Shrinks (closedBall 0 R) σ V)
    (he : ∀ t ∈ Icc 0 T, ‖V (x t) - a t‖ * ‖a t‖ < ε) :
    σ / 2 * sSup (scores (closedBall 0 R) T x a) ≤ ε * T := by
  let K := closedBall (0 : E n) R
  let S := scores K T x a
  have hb := boundedScores hx ha px ht hr hK
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  let y := fun t => V (x t)
  let b := fun t => fderiv ℝ V (x t) (a t)
  have cy : Continuous y := hv.continuous.comp cx
  have cd := hv.continuous_fderiv (by norm_num)
  have cb : Continuous b := by unfold b; fun_prop
  have dy : ∀ t, HasDerivAt y (b t) t :=
    fun t => (hv.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hx t)
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn cd.continuousOn
  have small := tube (isCompact_Icc (a := 0) (b := T))
    (P := fun s t => ‖y t - (a t + s • b t)‖ * ‖a t + s • b t‖ < ε)
    (by apply isOpen_lt _ continuous_const; fun_prop)
    (fun t ht' => by simpa [y] using he t ht')
  have ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 - σ / 2 * s ∧ s * L ^ 2 < σ / 2 :=
    by
      apply Filter.Eventually.and
      · apply (isOpen_lt continuous_const (show Continuous (fun s : ℝ => 1 - σ / 2 * s) by fun_prop)).mem_nhds
        simp
      · apply (isOpen_lt (show Continuous (fun s : ℝ => s * L ^ 2) by fun_prop) continuous_const).mem_nhds
        simpa using half_pos hs
  obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp ((small.and (stays hr hv.continuous hi)).and ev)
  let h := r / 2
  have hp : 0 < h := half_pos rp
  have inr : ∀ s ∈ Ioc 0 h, s ∈ ball (0 : ℝ) r := fun s p => by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos p.1]
    exact p.2.trans_lt (half_lt_self rp)
  obtain ⟨⟨_,hm⟩,hc,hl⟩ := rs (inr h ⟨hp,le_rfl⟩)
  have bound : sSup S ≤ (1 - σ / 2 * h) * sSup S + ε * T * h := by
    apply csSup_le
    · refine ⟨_, (fun _ => 0), ⟨contDiff_const, ?_⟩,rfl⟩
      intro z _ u v
      simp [curl]
      positivity
    rintro _ ⟨W,hw,rfl⟩
    have score := work_le hb hc (stepGood hv htr hL hp hc hl.le (hm hp) hw)
    have eq : work T x a (pull (fun z => z + h • V z) W) =
        work T (fun t => x t + h • y t) (fun t => a t + h • b t) W := by
      have d : ∀ z, HasFDerivAt (fun z => z + h • V z)
          (ContinuousLinearMap.id ℝ _ + h • fderiv ℝ V z) z :=
        fun z => (hasFDerivAt_id z).add ((hv.differentiable (by norm_num) z).hasFDerivAt.const_smul h)
      simp [work,pull,fun z => (d z).fderiv,y,b]
    rw [eq] at score
    have bd := changeBound (C := ε) hw.1 hx dy ha cb px (by simp [y,px]) ht hp (by
      intro s ps t pt
      obtain ⟨⟨hs',hm'⟩,_⟩ := rs (inr s ⟨ps.1,ps.2.le⟩)
      have hz : x t + s • y t ∈ K := hm' ps.1 (by simpa using hK t pt)
      have sub (z u v : E n) : curl W z u v = curl W z (u-v) v := by
        simp [curl,map_sub]
      rw [sub]
      apply (hw.2 _ hz _ _).trans
      rw [one_mul]
      exact (hs' t pt).le)
    exact (sub_le_iff_le_add'.mp (by linarith only [(abs_le.mp bd).1] :
      work T x a W - work T (fun t => x t + h • y t) (fun t => a t + h • b t) W ≤ ε*T*h)).trans
        (add_le_add_left score _)
  apply le_of_mul_le_mul_right _ hp
  change σ / 2 * sSup S * h ≤ _
  linarith only [bound]

lemma someGood {W : Form n} (hw : ContDiff ℝ 1 W) (R : ℝ) :
    ∃ c > 0, Good (closedBall 0 R) c W := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : E n) R).exists_bound_of_continuousOn
    (hw.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨2 * |B| + 1, by positivity, hw, fun z hz => curlBound (by positivity) ?_⟩
  intro u v p
  have aux : ∀ x y : E n, ‖x‖ = 1 → ‖y‖ = 1 → |fderiv ℝ W z x y| ≤ B := by
    intro x y hx hy
    rw [← Real.norm_eq_abs]
    have h := (fderiv ℝ W z x).le_opNorm y
    have h' := (fderiv ℝ W z).le_of_opNorm_le (hB z hz) x
    rw [hy,mul_one] at h
    rw [hx,mul_one] at h'
    exact h.trans h'
  unfold curl
  apply (abs_sub _ _).trans
  linarith [aux u v p.1 p.2.1,aux v u p.2.1 p.1,le_abs_self B]

/-- A uniform negative two-plane trace for inward pointing approximations rules out
 periodic motion. The approximations need only converge along the curve. -/
lemma generalCycle {x : ℝ → E n} {F : E n → E n} {T R σ : ℝ}
    (hx : ∀ t, HasDerivAt x (F (x t)) t) (hf : Continuous F)
    (px : Function.Periodic x T) (ht : 0 < T) (hr : 0 < R)
    (hK : ∀ t ∈ Icc 0 T, ‖x t‖ ≤ R)
    (hs : 0 < σ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ V : E n → E n, ContDiff ℝ 2 V ∧ Inward R V ∧
      Shrinks (closedBall 0 R) σ V ∧ ∀ t ∈ Icc 0 T, ‖V (x t) - F (x t)‖ * ‖F (x t)‖ < ε) :
    ∀ t, x t = x 0 := by
  let a := fun t => F (x t)
  have cx : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have ca : Continuous a := hf.comp cx
  have p : x T = x 0 := by simpa using px 0
  let S := scores (closedBall 0 R) T x a
  have hsup : sSup S ≤ 0 := by
    by_contra! h
    let ε := σ / 2 * sSup S / T / 2
    obtain ⟨V,hv,hi,hd,he⟩ := approx ε (by unfold ε; positivity)
    have b : σ / 2 * sSup S ≤ ε * T := approxBound hx ca p ht hr hK hs hv hi hd he
    unfold ε at b
    field_simp at b
    nlinarith
  have zero : ∀ t, a t = 0 := by
    intro t
    by_contra h
    obtain ⟨u,hu,he⟩ := px.exists_mem_Ico ht t 0
    rw [zero_add] at hu
    have hne : a u ≠ 0 := by simpa [a,he] using h
    let I := ∫ t in (0 : ℝ)..T, ‖a t‖ ^ 2
    have hI : 0 < I := by
      have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (f := fun _ => 0) (g := fun t => ‖a t‖ ^ 2) ht continuousOn_const
        (ca.norm.pow 2).continuousOn (fun _ _ => sq_nonneg _) ⟨u,⟨hu.1,hu.2.le⟩,by
          exact pow_pos (norm_pos_iff.mpr hne) _⟩
      simpa [I] using hi
    let ε := I / T / 2
    obtain ⟨V,hv,_,_,hv'⟩ := approx ε (by unfold ε; positivity)
    let W : Form n := fun z => innerSL ℝ (V z)
    have cw : ContDiff ℝ 1 W :=
      (innerSL ℝ (E := E n)).contDiff.comp (hv.of_le (by norm_num))
    obtain ⟨c,hc,hw⟩ := someGood cw R
    have hw0 : work T x a W ≤ 0 := (work_le (boundedScores hx ca p ht hr hK) hc hw).trans
      (mul_nonpos_of_nonneg_of_nonpos hc.le hsup)
    have hi := intervalIntegral.integral_mono_on (μ := volume) (f := fun t => ‖a t‖ ^ 2)
      (g := fun t => W (x t) (a t) + ε) ht.le ((ca.norm.pow 2).intervalIntegrable _ _)
      ((((cw.continuous.comp cx).clm_apply ca).add continuous_const).intervalIntegrable _ _) (by
        intro t ht'
        have hh : |⟪V (x t) - a t,a t⟫| < ε :=
          (abs_real_inner_le_norm _ _).trans_lt (hv' t ht')
        rw [inner_sub_left,real_inner_self_eq_norm_sq] at hh
        change _ ≤ ⟪V (x t),a t⟫ + ε
        linarith [(abs_lt.mp hh).1])
    rw [intervalIntegral.integral_add (f := fun t => W (x t) (a t)) (g := fun _ => ε)
      (((cw.continuous.comp cx).clm_apply ca).intervalIntegrable _ _)
      intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
    change I ≤ work T x a W + T * ε at hi
    have heq : T * ε = I / 2 := by unfold ε; field_simp
    linarith
  exact fun t => is_const_of_deriv_eq_zero (fun s => (hx s).differentiableAt)
    (fun s => (hx s).deriv.trans (zero s)) t 0

/-! ### Two-plane estimates for the Hessians -/

/-- Trace on the pair of the operator sending `x` to `A x - ⟪w,A x⟫ • w`. -/
def plane (A : E n →L[ℝ] E n) (w u v : E n) : ℝ :=
  trace2 A u v - (⟪u,w⟫ * ⟪w,A u⟫ + ⟪v,w⟫ * ⟪w,A v⟫)

lemma rotCoeff (x y : ℝ) : ∃ a b : ℝ, a^2 + b^2 = 1 ∧ a*y - b*x = 0 := by
  by_cases h : x^2 + y^2 = 0
  · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg x,sq_nonneg (y-1),sq_nonneg (y+1)]⟩
  have hpos : 0 < x^2+y^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  refine ⟨x / √(x^2+y^2),y / √(x^2+y^2),?_,by ring⟩
  rw [div_pow,div_pow,← add_div,Real.sq_sqrt hpos.le,div_self h]

lemma rotatePair {u v : E n} (hu : Pair u v) (w : E n) (A : E n →L[ℝ] E n) :
    ∃ e p, Pair e p ∧ ⟪p,w⟫ = 0 ∧ trace2 A u v = trace2 A e p ∧
      plane A w u v = ⟪e - ⟪e,w⟫ • w,A e⟫ + ⟪p,A p⟫ := by
  obtain ⟨a,b,h,h'⟩ := rotCoeff ⟪u,w⟫ ⟪v,w⟫
  obtain ⟨h1,h2,h3⟩ := hu
  have h4 := (real_inner_comm u v).trans h3
  let e := a • u + b • v
  let p := a • v - b • u
  have pe : Pair e p := by
    unfold Pair e p
    refine ⟨?_,?_,?_⟩
    · have hsq : ‖a • u + b • v‖^2 = 1 := by
        simpa [norm_add_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
          h1,h2,h3] using h
      nlinarith [norm_nonneg (a • u + b • v)]
    · have hsq : ‖a • v - b • u‖^2 = 1 := by
        simpa [norm_sub_sq_real,norm_smul,real_inner_smul_left,real_inner_smul_right,
          h1,h2,h4] using h
      nlinarith [norm_nonneg (a • v - b • u)]
    · simp [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,h1,h2,h3,h4]
      ring
  have pw : ⟪p,w⟫ = 0 := by simpa [p,inner_sub_left,real_inner_smul_left] using h'
  have tr : trace2 A u v = trace2 A e p := by
    unfold trace2 e p
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    linear_combination -(⟪u,A u⟫ + ⟪v,A v⟫) * h
  have off : ⟪u,w⟫ * ⟪w,A u⟫ + ⟪v,w⟫ * ⟪w,A v⟫ =
      ⟪e,w⟫ * ⟪w,A e⟫ + ⟪p,w⟫ * ⟪w,A p⟫ := by
    unfold e p
    simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    linear_combination -(⟪u,w⟫ * ⟪w,A u⟫ + ⟪v,w⟫ * ⟪w,A v⟫) * h
  refine ⟨e,p,pe,pw,tr,?_⟩
  rw [plane,tr,off,pw,inner_sub_left,real_inner_smul_left,trace2]
  ring

lemma lowDim {e p w : E n} (hn : n ≤ 2) (hp : Pair e p) (pw : ⟪p,w⟫ = 0) :
    w = ⟪e,w⟫ • e := by
  by_contra h
  let d := w - ⟪e,w⟫ • e
  have hd : d ≠ 0 := sub_ne_zero.mpr h
  let r := ‖d‖⁻¹ • d
  have hr : ‖r‖ = 1 := norm_smul_inv_norm hd
  obtain ⟨he,hh,ep⟩ := hp
  have pe := (real_inner_comm e p).trans ep
  have er : ⟪e,r⟫ = 0 := by simp [r,d,real_inner_smul_right,inner_sub_right,he]
  have pr : ⟪p,r⟫ = 0 := by simp [r,d,real_inner_smul_right,inner_sub_right,pw,pe]
  have re := (real_inner_comm e r).trans er
  have rp := (real_inner_comm p r).trans pr
  have hon : Orthonormal ℝ (![e,p,r] : Fin 3 → E n) := by
    constructor
    · intro i; fin_cases i <;> simp [he,hh,hr]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [ep,pe,er,pr,re,rp] at hij ⊢
  have hc := hon.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin,finrank_euclideanSpace_fin] at hc
  omega

def Sector (A : E n →L[ℝ] E n) (c r : ℝ) : Prop :=
  ∀ x, c * (1-r) * ‖x‖^2 ≤ ⟪x,A x⟫ ∧ ⟪x,A x⟫ ≤ c * (1+r) * ‖x‖^2

/-- Polarize the two quadratic bounds at `d ± ‖d‖ • e`. -/
lemma cross {A : E n →L[ℝ] E n} {c r : ℝ} (ha : Sector A c r)
    (hs : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫) (d e : E n) (he : ‖e‖ = 1) :
    c * (⟪d,e⟫ - r * ‖d‖) ≤ ⟪d,A e⟫ := by
  by_cases hz : d = 0
  · simp [hz]
  have h1 := (ha (d + ‖d‖ • e)).1
  have h2 := (ha (d - ‖d‖ • e)).2
  rw [norm_add_sq_real] at h1
  rw [norm_sub_sq_real] at h2
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    abs_norm,he,hs e d] at h1 h2
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖d‖ by positivity)
  linarith only [h1,h2]

lemma plane_lower {A : E n →L[ℝ] E n} {c r b : ℝ} (hc : 0 < c) (ha : Sector A c r)
    (hs : ∀ x y, ⟪x,A y⟫ = ⟪y,A x⟫)
    (hb : n ≤ 2 ∧ r ≤ 1 ∧ b ≤ c * (1-r) ∨ b ≤ c * (1-r-r^2/4))
    {u v w : E n} (hu : Pair u v) (hw : ‖w‖ ≤ 1) : b ≤ plane A w u v := by
  obtain ⟨e,p,pe,pw,_,h⟩ := rotatePair hu w A
  rw [h]
  have pp := (ha p).1
  rw [pe.2.1, one_pow, mul_one] at pp
  rcases hb with ⟨hn,hr,hb⟩|hb
  · have he := lowDim hn pe pw
    have ht : |⟪e,w⟫| ≤ 1 := (abs_real_inner_le_norm e w).trans (by rw [pe.1,one_mul]; exact hw)
    have ee := (ha e).1
    have en : 0 ≤ ⟪e,A e⟫ := le_trans (by have := sub_nonneg.mpr hr; positivity) ee
    rw [inner_sub_left, real_inner_smul_left]
    conv => rhs; lhs; rhs; rhs; lhs; rw [he]
    rw [real_inner_smul_left]
    have hsq : ⟪e,w⟫ ^ 2 ≤ 1 := by nlinarith [sq_abs ⟪e,w⟫, abs_nonneg ⟪e,w⟫]
    nlinarith [mul_le_mul_of_nonneg_right hsq en]
  · let d := e - ⟪e,w⟫ • w
    have hd : ‖d‖^2 ≤ ⟪d,e⟫ := by
      unfold d
      rw [norm_sub_sq_real,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,real_inner_comm e w,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      nlinarith [mul_le_mul_of_nonneg_left
        (show ‖w‖^2 ≤ 1 by nlinarith [norm_nonneg w]) (sq_nonneg ⟪e,w⟫)]
    have lo : -(r^2/4) ≤ ⟪d,e⟫ - r * ‖d‖ := by nlinarith [sq_nonneg (‖d‖ - r/2)]
    have hd' := (mul_le_mul_of_nonneg_left lo hc.le).trans (cross ha hs d e pe.1)
    change b ≤ ⟪d,A e⟫ + _
    linarith

abbrev Hess (g : E n → ℝ) := fderiv ℝ (gradient g)

lemma smoothGrad {f : Fin N → E n → ℝ} (hf : Smooth f) (i : Fin N) :
    ContDiff ℝ 2 (gradient (f i)) := by
  have h : ContDiff ℝ 2 (fderiv ℝ (f i)) := (hf i 3).fderiv_right (by norm_num)
  exact (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.comp h

lemma symHess {f : Fin N → E n → ℝ} (hf : Smooth f) (i : Fin N) (z x y : E n) :
    ⟪x,Hess (f i) z y⟫ = ⟪y,Hess (f i) z x⟫ := by
  have eq (u v : E n) : ⟪u,Hess (f i) z v⟫ = fderiv ℝ (fderiv ℝ (f i)) z v u := by
    have d := ((smoothGrad hf i).differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt v
    have h : ContDiff ℝ 1 (fderiv ℝ (f i)) := (hf i 2).fderiv_right (by norm_num)
    have d' := (h.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt v
    unfold HasLineDerivAt at d d'
    have h1 := d.inner ℝ (hasDerivAt_const _ u)
    have h2 := d'.clm_apply (hasDerivAt_const _ u)
    simp only [inner_zero_right,zero_add,inner_gradient_left] at h1
    simp only [map_zero,add_zero] at h2
    rw [real_inner_comm]
    exact h1.unique h2
  rw [eq,eq]
  exact ((hf i 2).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq y x

lemma sumHess {f : Fin N → E n → ℝ} (hf : Smooth f)
    (h : ∀ z : E n, ∑ i, f i z = (N : ℝ) * (‖z‖ ^ 2 / 2)) (z v : E n) :
    ∑ i, Hess (f i) z v = (N : ℝ) • v := by
  have hg (x : E n) : ∑ i, gradient (f i) x = (N : ℝ) • x := by
    apply ext_inner_right ℝ
    intro y
    rw [sum_inner,real_inner_smul_left]
    have d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (((hf i 1).differentiable (by norm_num) x).hasFDerivAt.hasLineDerivAt y :
        HasDerivAt (fun t : ℝ => f i (x + t • y)) (fderiv ℝ (f i) x y) 0)
    have d' := (((((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x).norm_sq).div_const 2).const_mul (N : ℝ)
    simp only [h] at d
    simpa [inner_gradient_left,mul_div_cancel_left₀] using d.unique d'
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((smoothGrad hf i).differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt v :
      HasDerivAt (fun t : ℝ => gradient (f i) (z + t • v)) (Hess (f i) z v) 0)
  simp only [hg] at d
  have d' := (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z).const_smul (N : ℝ)
  simpa using d.unique d'

def Lower (f : Fin N → E n → ℝ) (μ : ℝ) : Prop :=
  ∀ i z v, μ * ‖v‖^2 ≤ ⟪v,Hess (f i) z v⟫

def Planes (f : Fin N → E n → ℝ) (δ : ℝ) : Prop :=
  ∀ z u v, Pair u v → ∀ w : Fin N → E n, (∀ i, ‖w i‖ ≤ 1) →
    (∀ i, 0 ≤ plane (Hess (f i) z) (w i) u v) ∧
    δ ≤ ∑ i, plane (Hess (f i) z) (w i) u v

lemma nearId {A : E n →L[ℝ] E n} {ρ : ℝ}
    (ha : ‖A - ContinuousLinearMap.id ℝ (E n)‖ ≤ ρ) :
    Sector A 1 ρ ∧ ∀ e, ‖e‖ = 1 → ‖A e‖ ≤ 1 + ρ := by
  have h (e : E n) : ‖A e - e‖ ≤ ρ * ‖e‖ :=
    (A - ContinuousLinearMap.id ℝ _).le_of_opNorm_le ha e
  constructor
  · intro x
    have hh := (abs_real_inner_le_norm x (A x - x)).trans
      (mul_le_mul_of_nonneg_left (h x) (norm_nonneg x))
    rw [inner_sub_right,real_inner_self_eq_norm_sq] at hh
    constructor <;> nlinarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  · intro e he
    have hh := norm_sub_norm_le (A e) e
    have hh' := h e
    rw [he] at hh hh'
    linarith

/-- At the threshold the individual bounds can vanish. The Hessian sum still gives
 a strictly positive bound for the sum of the traces when the family is nonempty. -/
lemma admissEst {ρ : ℝ} (hρ : ρ < 1)
    (h : n ≤ 2 ∨ ρ ≤ 2 * Real.sqrt 2 - 2) (hρ₀ : 0 ≤ ρ)
    {f : Fin N → E n → ℝ} (hf : Admissible ρ f) :
    Lower f (1-ρ) ∧ Planes f ((N : ℝ) * (1-ρ)) := by
  obtain ⟨_,hs,ha,hb⟩ := hf
  constructor
  · intro i z v
    simpa using ((nearId (hb i z)).1 v).1
  intro z u v p w hw
  constructor
  · intro i
    apply plane_lower one_pos (nearId (hb i z)).1 (symHess hs i z) _ p (hw i)
    rcases h with hn|hr
    · exact .inl ⟨hn,hρ.le,by linarith⟩
    right
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have bound (i : Fin N) : trace2 (Hess (f i) z) u v - (1+ρ) ≤
      plane (Hess (f i) z) (w i) u v := by
    obtain ⟨e,q,he,_,tr,eq⟩ := rotatePair p (w i) (Hess (f i) z)
    rw [tr,eq,trace2,inner_sub_left,real_inner_smul_left]
    have h1 : |⟪e,w i⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans (by
      rw [he.1,one_mul]; exact hw i)
    have h2 : |⟪w i,Hess (f i) z e⟫| ≤ 1+ρ :=
      (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans
        ((nearId (hb i z)).2 e he.1))
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) one_pos.le
    rw [← abs_mul] at h3
    linarith [(abs_le.mp h3).2]
  apply le_trans _ (Finset.sum_le_sum (fun i _ => bound i))
  simp only [trace2,Finset.sum_sub_distrib,Finset.sum_add_distrib,← inner_sum,
    sumHess hs ha,real_inner_smul_right,real_inner_self_eq_norm_sq,p.1,p.2.1,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma condEst {μ κ : ℝ} (h : n ≤ 2 ∨ κ < 5 + 4 * Real.sqrt 2)
    (hn : 0 < N) {f : Fin N → E n → ℝ} (hs : Smooth f) (hf : ConditionBound μ κ f) :
    Lower f μ ∧ ∃ δ > 0, Planes f δ := by
  obtain ⟨hm,hf⟩ := hf
  constructor
  · intro i z v
    obtain ⟨l,hl,ha⟩ := hf i z
    exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (ha v).1
  let k := max 1 κ
  have hk : 1 ≤ k := le_max_left _ _
  have hk' : 0 < k+1 := by linarith
  let r := (k-1)/(k+1)
  have hr : r < 1 := (div_lt_iff₀ hk').mpr (by linarith)
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hk'.le
  obtain ⟨b,hb,hb'⟩ : ∃ b : ℝ, 0 < b ∧ (n ≤ 2 ∧ b ≤ 1-r ∨ b ≤ 1-r-r^2/4) := by
    rcases h with h|h
    · exact ⟨1-r,by linarith,.inl ⟨h,le_rfl⟩⟩
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h3 : k < 5 + 4 * √2 := max_lt (by linarith [Real.sqrt_nonneg 2]) h
    have h4 : r < 2 * √2 - 2 := by
      apply (div_lt_iff₀ hk').mpr
      nlinarith [mul_pos (show 0 < 3 - 2 * √2 by nlinarith) (sub_pos.mpr h3)]
    exact ⟨1-r-r^2/4,by nlinarith,.inr le_rfl⟩
  refine ⟨(N : ℝ) * (μ * b),by positivity,?_⟩
  intro z u v hp w hw
  have bound (i : Fin N) : μ * b ≤ plane (Hess (f i) z) (w i) u v := by
    obtain ⟨l,hl,ha⟩ := hf i z
    let c := l * (k+1)/2
    have hc : μ ≤ c := by unfold c; nlinarith
    have hc1 : c * (1-r) = l := by unfold c r; field_simp; ring
    have hc2 : c * (1+r) = k*l := by unfold c r; field_simp; ring
    have sec : Sector (Hess (f i) z) c r := by
      intro x
      rw [hc1,hc2]
      exact ⟨(ha x).1,(ha x).2.trans (by
        have : κ ≤ k := le_max_right _ _
        have : 0 ≤ l := hm.le.trans hl
        gcongr)⟩
    apply plane_lower (hm.trans_le hc) sec (symHess hs i z) _ hp (hw i)
    have hmb := mul_le_mul_of_nonneg_right hc hb.le
    rcases hb' with ⟨h1,h2⟩|h2
    · exact .inl ⟨h1,hr.le,hmb.trans (mul_le_mul_of_nonneg_left h2 (hm.le.trans hc))⟩
    exact .inr (hmb.trans (mul_le_mul_of_nonneg_left h2 (hm.le.trans hc)))
  refine ⟨fun i => (mul_pos hm hb).le.trans (bound i), ?_⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)

/-! ### Smoothing the clipped field -/

/-- Smooth maximum of one and the squared radius for a nonzero parameter. -/
def cap (s t : ℝ) : ℝ := (1+t+√((t-1)^2 + s^2))/2

def weight (s t : ℝ) : ℝ := (√(cap s t))⁻¹

lemma cap_le (s t : ℝ) : 1 ≤ cap s t ∧ t ≤ cap s t := by
  have h := Real.sqrt_le_sqrt (show (t-1)^2 ≤ (t-1)^2 + s^2 by nlinarith)
  rw [Real.sqrt_sq_eq_abs] at h
  unfold cap
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

lemma cap_pos (s t : ℝ) : 0 < cap s t := lt_of_lt_of_le one_pos (cap_le s t).1

lemma weight_pos (s t : ℝ) : 0 < weight s t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (cap_pos s t))

lemma weight_zero (r : ℝ) (hr : 0 ≤ r) : weight 0 (r^2) = (max 1 r)⁻¹ := by
  unfold weight cap
  rw [zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
  rcases le_total r 1 with h|h
  · rw [max_eq_left h,abs_of_nonpos (by nlinarith),
      show (1+r^2+ -(r^2-1))/2 = 1 by ring, Real.sqrt_one]
  · rw [max_eq_right h,abs_of_nonneg (by nlinarith),
      show (1+r^2+(r^2-1))/2 = r^2 by ring,Real.sqrt_sq hr]

lemma weight_cont : Continuous (fun p : ℝ × ℝ => weight p.1 p.2) := by
  unfold weight
  apply Continuous.inv₀
  · unfold cap; fun_prop
  · intro x; exact (Real.sqrt_pos.mpr (cap_pos _ _)).ne'

lemma weight_smooth {s : ℝ} (hs : 0 < s) : ContDiff ℝ 2 (weight s) := by
  have h : ContDiff ℝ 2 (cap s) := by
    unfold cap
    have hg : ContDiff ℝ 2 (fun t : ℝ => √((t-1)^2+s^2)) :=
      ContDiff.sqrt (by fun_prop) (fun t => by positivity)
    exact ((contDiff_const.add contDiff_id).add hg).div_const 2
  exact (h.sqrt (fun t => (cap_pos s t).ne')).inv (fun t => (Real.sqrt_pos.mpr (cap_pos s t)).ne')

lemma weight_diff {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∃ k : ℝ, 0 ≤ k ∧ k*t ≤ 1 ∧ HasDerivAt (weight s) (-(weight s t)*k/2) t := by
  let q := √((t-1)^2 + s^2)
  have hq : 0 < q := by unfold q; positivity
  have hq' : |t-1| ≤ q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  let d := (1 + (t-1)/q)/2
  have hd : 0 ≤ d := by
    have : -1 ≤ (t-1)/q := (le_div_iff₀ hq).mpr (by linarith [(abs_le.mp hq').1])
    unfold d; linarith
  have hd' : d ≤ 1 := by
    have : (t-1)/q ≤ 1 := (div_le_iff₀ hq).mpr (by linarith [(abs_le.mp hq').2])
    unfold d; linarith
  have h : HasDerivAt (cap s) d t := by
    have ds := ((((hasDerivAt_id' t).sub_const 1).pow 2).add_const (s^2)).sqrt (by change (t-1)^2+s^2 ≠ 0; positivity)
    convert ((((hasDerivAt_id' t).const_add 1).add ds).div_const 2) using 1
    · rfl
    unfold d q
    norm_num
    ring
  have hc := cap_pos s t
  refine ⟨d / cap s t,div_nonneg hd hc.le,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hc,one_mul]
    exact (mul_le_mul_of_nonneg_left (cap_le s t).2 hd).trans (mul_le_of_le_one_left hc.le hd')
  · have hp := Real.sqrt_pos.mpr hc
    convert (h.sqrt hc.ne').fun_inv hp.ne' using 1
    · rfl
    unfold weight
    rw [Real.sq_sqrt hc.le]
    ring

def soft (g : E n → E n) (s : ℝ) (z : E n) : E n :=
  weight s (‖g z‖^2) • g z

lemma soft_smooth {g : E n → E n} (hg : ContDiff ℝ 2 g) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 2 (soft g s) :=
  ((weight_smooth hs).comp (hg.norm_sq ℝ)).smul hg

/-- Absorb the square root of the radial coefficient into `w`. This also works at
 zero without choosing a unit direction. -/
lemma soft_trace {g : E n → E n} (hg : ContDiff ℝ 2 g) {s : ℝ} (hs : 0 < s)
    (z u v : E n) : ∃ w : E n, ‖w‖ ≤ 1 ∧
      trace2 (fderiv ℝ (soft g s) z) u v =
        weight s (‖g z‖^2) * plane (fderiv ℝ g z) w u v := by
  obtain ⟨k,hk,hk',hd⟩ := weight_diff hs (‖g z‖^2)
  refine ⟨√k • g z,?_,?_⟩
  · apply le_of_sq_le_sq _ one_pos.le
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,
      Real.sq_sqrt hk,one_pow]
    exact hk'
  have d (x : E n) : fderiv ℝ (soft g s) z x =
      weight s (‖g z‖^2) • fderiv ℝ g z x +
        (-(weight s (‖g z‖^2))*k/2 * (2*⟪g z,fderiv ℝ g z x⟫)) • g z := by
    have dg := (hg.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt x
    have ds := ((soft_smooth hg hs).differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt x
    unfold HasLineDerivAt at dg ds
    have hd' : HasDerivAt (weight s) (-(weight s (‖g z‖^2))*k/2) (‖g (z + (0:ℝ) • x)‖^2) :=
      by simpa using hd
    have dd := (hd'.comp 0 dg.norm_sq).smul dg
    simp only [zero_smul,add_zero,Function.comp_apply] at dd
    exact ds.unique dd
  unfold trace2 plane
  rw [d,d,trace2]
  simp only [inner_add_right,real_inner_smul_right,real_inner_smul_left]
  linear_combination (weight s (‖g z‖^2) * (⟪u,g z⟫ * ⟪g z,fderiv ℝ g z u⟫ +
    ⟪v,g z⟫ * ⟪g z,fderiv ℝ g z v⟫)) * (Real.sq_sqrt hk)

def field (f : Fin N → E n → ℝ) (s : ℝ) (z : E n) :=
  -((N : ℝ)⁻¹ • ∑ i, soft (gradient (f i)) s z)

lemma field_zero (f : Fin N → E n → ℝ) : field f 0 = drift f := by
  funext z
  simp [field,drift,soft,clip,weight_zero _ (norm_nonneg _)]

lemma field_smooth {f : Fin N → E n → ℝ} (hf : Smooth f) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ 2 (field f s) := by
  have h : ContDiff ℝ 2 (fun z => ∑ i, soft (gradient (f i)) s z) :=
    ContDiff.sum (fun i _ => soft_smooth (smoothGrad hf i) hs)
  exact ((contDiff_const (c := (N : ℝ)⁻¹)).smul h).neg

lemma field_cont {f : Fin N → E n → ℝ} (hf : Smooth f) :
    Continuous (fun p : ℝ × E n => field f p.1 p.2) := by
  unfold field
  apply Continuous.neg
  refine Continuous.const_smul (g := fun p : ℝ × E n => ∑ i, soft (gradient (f i)) p.1 p.2) ?_ (N : ℝ)⁻¹
  apply continuous_finsetSum
  intro i _
  have hg := (smoothGrad hf i).continuous
  exact (weight_cont.comp (continuous_fst.prodMk
    ((hg.comp continuous_snd).norm.pow 2))).smul (hg.comp continuous_snd)

lemma field_trace {f : Fin N → E n → ℝ} (hf : Smooth f) {s : ℝ} (hs : 0 < s)
    (z u v : E n) :
    trace2 (fderiv ℝ (field f s) z) u v =
      -((N : ℝ)⁻¹ * ∑ i, trace2 (fderiv ℝ (soft (gradient (f i)) s) z) u v) := by
  have d : HasFDerivAt (field f s)
      (-((N : ℝ)⁻¹ • ∑ i, fderiv ℝ (soft (gradient (f i)) s) z)) z :=
    ((HasFDerivAt.fun_sum (fun i _ =>
      ((soft_smooth (smoothGrad hf i) hs).differentiable (by norm_num) z).hasFDerivAt)).const_smul
        (N : ℝ)⁻¹).neg
  rw [d.fderiv]
  simp [trace2,real_inner_smul_right,inner_sum,Finset.sum_add_distrib]
  ring

lemma finiteMin {X : Type*} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (hne : K.Nonempty) (hn : 0 < N) (w : Fin N → X → ℝ)
    (cw : ∀ i, Continuous (w i)) (hw : ∀ i x, 0 < w i x) :
    ∃ m > 0, ∀ i, ∀ x ∈ K, m ≤ w i x := by
  choose p hp hmin using fun i => hc.exists_isMinOn hne (cw i).continuousOn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ (fun i => w i (p i))
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  refine ⟨w j (p j),hw _ _,?_⟩
  intro i x hx
  exact (hj i (Finset.mem_univ _)).trans (hmin i hx)

lemma weights_lower {f : Fin N → E n → ℝ} (hf : Smooth f) (hn : 0 < N)
    {R : ℝ} (hr : 0 < R) :
    ∃ m > 0, ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ closedBall (0 : E n) R, ∀ i,
      m ≤ weight s (‖gradient (f i) z‖^2) := by
  let B := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E n) R
  have hc : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hne : B.Nonempty := ⟨(0,0),⟨left_mem_Icc.mpr zero_le_one,mem_closedBall_self hr.le⟩⟩
  let w := fun i (p : ℝ × E n) => weight p.1 (‖gradient (f i) p.2‖^2)
  have cw (i) : Continuous (w i) :=
    weight_cont.comp (continuous_fst.prodMk
      (((smoothGrad hf i).continuous.comp continuous_snd).norm.pow 2))
  obtain ⟨m,hm,hmin⟩ := finiteMin hc hne hn w cw (fun i p => weight_pos _ _)
  exact ⟨m,hm,fun s hs z hz i => hmin i (s,z) ⟨hs,hz⟩⟩

lemma field_shrinks {f : Fin N → E n → ℝ} (hf : Smooth f) (hn : 0 < N)
    {R δ : ℝ} (hr : 0 < R) (hd : 0 < δ) (hpl : Planes f δ) :
    ∃ σ > 0, ∀ s ∈ Ioc (0:ℝ) 1, Shrinks (closedBall 0 R) σ (field f s) := by
  obtain ⟨m,hm,hmin⟩ := weights_lower hf hn hr
  refine ⟨(N : ℝ)⁻¹ * (m * δ),by positivity,?_⟩
  intro s hs z hz u v hp
  choose w hw he using fun i => soft_trace (smoothGrad hf i) hs.1 z u v
  obtain ⟨h0,h1⟩ := hpl z u v hp w hw
  rw [field_trace hf hs.1,neg_le_neg_iff]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul_of_nonneg_left h1 hm.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [he i]
  exact mul_le_mul_of_nonneg_right (hmin s ⟨hs.1.le,hs.2⟩ z hz i) (h0 i)

lemma radial {g : E n → E n} (hg : ContDiff ℝ 2 g)
    {μ : ℝ} (h : ∀ z v, μ * ‖v‖^2 ≤ ⟪v,fderiv ℝ g z v⟫) (z : E n) :
    μ * ‖z‖^2 ≤ ⟪z,g z⟫ - ⟪z,g 0⟫ := by
  let P := fun t : ℝ => ⟪z,g (t • z)⟫
  let D := fun t : ℝ => ⟪z,fderiv ℝ g (t • z) z⟫
  have d (t : ℝ) : HasDerivAt P (D t) t := by
    have dz : HasDerivAt (fun s : ℝ => s • z) z t := by
      simpa using (hasDerivAt_id' t).smul_const z
    have dg := (hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t dz
    simpa [P,D,Function.comp_def] using (hasDerivAt_const t z).inner ℝ dg
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope P D one_pos
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  simpa [P] using (show μ * ‖z‖^2 ≤ D t from h _ z).trans_eq ht

lemma field_inward {f : Fin N → E n → ℝ} (hf : Smooth f) (hn : 0 < N)
    {R μ : ℝ} (hr : 0 < R) (hl : Lower f μ)
    (hR : ∀ i, ‖gradient (f i) 0‖ < μ * R) (s : ℝ) : Inward R (field f s) := by
  intro z hz
  unfold field
  rw [inner_neg_right,real_inner_smul_right,inner_sum,neg_lt_zero]
  apply mul_pos (by positivity)
  apply Finset.sum_pos _ ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  intro i _
  rw [soft,real_inner_smul_right]
  apply mul_pos (weight_pos _ _)
  have hh := radial (smoothGrad hf i) (hl i) z
  have hh' := (abs_le.mp (abs_real_inner_le_norm z (gradient (f i) 0))).1
  rw [hz] at hh hh'
  nlinarith [mul_lt_mul_of_pos_left (hR i) hr]

/-! ### Application to periodic solutions -/

lemma clippedCycle {μ δ : ℝ} {f : Fin N → E n → ℝ} {T : ℝ} {γ : ℝ → E n}
    (hn : 0 < N) (hf : Smooth f) (hm : 0 < μ) (hl : Lower f μ)
    (hd : 0 < δ) (hpl : Planes f δ) (hγ : PeriodicSolution f T γ) :
    ∀ t, γ t = γ 0 := by
  obtain ⟨ht,hx,hp⟩ := hγ
  have cx : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have cf : Continuous (drift f) := by
    rw [← field_zero]
    have h := (field_cont hf).comp (show Continuous (fun z : E n => ((0:ℝ),z)) by fun_prop)
    simp only [Function.comp_def] at h
    exact h
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn cx.continuousOn
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i => ‖gradient (f i) 0‖ / μ)
  obtain ⟨R,hR⟩ := exists_gt (max 0 (max B D))
  obtain ⟨hr,hR'⟩ := max_lt_iff.mp hR
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hR'
  have hg (i : Fin N) : ‖gradient (f i) 0‖ < μ * R := by
    rw [mul_comm,← div_lt_iff₀ hm]
    exact lt_of_le_of_lt (hD (mem_range_self i)) h2
  obtain ⟨σ,hs,hσ⟩ := field_shrinks hf hn hr hd hpl
  apply generalCycle hx cf hp ht hr (fun t h => (hB t h).trans h1.le) hs
  intro ε he
  have ev := tube (isCompact_Icc (a := 0) (b := T))
    (P := fun s t => ‖field f s (γ t) - drift f (γ t)‖ * ‖drift f (γ t)‖ < ε)
    (by
      have h := (field_cont hf).comp (show Continuous (fun p : ℝ × ℝ => (p.1,γ p.2)) by fun_prop)
      simp only [Function.comp_def] at h
      exact isOpen_lt ((h.sub (cf.comp (cx.comp continuous_snd))).norm.mul
        (cf.comp (cx.comp continuous_snd)).norm) continuous_const)
    (fun t _ => by simpa [field_zero] using he)
  obtain ⟨r,rp,rs⟩ := Metric.mem_nhds_iff.mp ev
  let s := min (r/2) 1
  have sp : 0 < s := lt_min (half_pos rp) one_pos
  have sb : s ∈ ball (0 : ℝ) r := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos sp]
    exact (min_le_left _ _).trans_lt (half_lt_self rp)
  exact ⟨field f s,field_smooth hf sp,field_inward hf hn hr hl hg s,
    hσ s ⟨sp,min_le_right _ _⟩,rs sb⟩

theorem no_cycles_below_threshold
    (n N : ℕ) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (h : n ≤ 2 ∨ ρ ≤ 2 * Real.sqrt 2 - 2)
    (f : Fin N → E n → ℝ) (hf : Admissible ρ f)
    (T : ℝ) (γ : ℝ → E n)
    (hγ : PeriodicSolution f T γ) :
    ∀ t : ℝ, γ t = γ 0 := by
  obtain ⟨hl,hpl⟩ := admissEst hρ₁ h hρ₀ hf
  have hn := hf.1
  exact clippedCycle hn hf.2.1 (sub_pos.mpr hρ₁) hl
    (mul_pos (by exact_mod_cast hn) (sub_pos.mpr hρ₁)) hpl hγ

theorem no_cycles_condition_number
    (n N : ℕ) (μ κ : ℝ)
    (h : n ≤ 2 ∨ κ < 5 + 4 * Real.sqrt 2)
    (f : Fin N → E n → ℝ) (hs : Smooth f)
    (hf : ConditionBound μ κ f)
    (T : ℝ) (γ : ℝ → E n)
    (hγ : PeriodicSolution f T γ) :
    ∀ t : ℝ, γ t = γ 0 := by
  by_cases hn : 0 < N
  · obtain ⟨hl,δ,hd,hpl⟩ := condEst h hn hs hf
    exact clippedCycle hn hs hf.1 hl hd hpl hγ
  have h0 : N = 0 := by omega
  have hder (t : ℝ) : HasDerivAt γ 0 t := by
    simpa [drift, Nat.cast_eq_zero.mpr h0] using hγ.2.1 t
  exact fun t => is_const_of_deriv_eq_zero (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0

end ClippingCycles

end
