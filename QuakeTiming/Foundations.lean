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

open Filter Topology

/-- Deterministic upper and lower bounds are pointwise, even at discontinuities. -/
structure Box (K : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  ub : ∀ x, f x ≤ K

variable {K : ℝ} {f u v q : ℝ → ℝ}

def future (h f : ℝ → ℝ) (x : ℝ) :=
  ∫ r in Set.Ioi (0 : ℝ), h r * f (x+r)

lemma IsCurve.nn (hh : IsCurve h) : ∀ r, 0 ≤ h r := hh.2.1
lemma IsCurve.int (hh : IsCurve h) : Integrable h volume := hh.2.2.2.2.2.1
lemma IsCurve.subcrit (hh : IsCurve h) : area h < 1 := hh.2.2.2.2.2.2
lemma IsCurve.area_nn (hh : IsCurve h) : 0 ≤ area h := integral_nonneg hh.nn

lemma future_meas (hh : IsCurve h) (hf : Measurable f) : Measurable (future h f) :=
  (show Measurable (fun p : ℝ × ℝ => h p.2 * f (p.1 + p.2)) from
    (hh.1.comp measurable_snd).mul (hf.comp (measurable_fst.add measurable_snd))
    ).stronglyMeasurable.integral_prod_right'.measurable

lemma future_int (hh : IsCurve h) (hf : Box K f) (x : ℝ) :
    Integrable (fun r => h r * f (x+r)) (volume.restrict (Set.Ioi 0)) := by
  apply hh.int.restrict.mul_bdd (c := K)
    (hf.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  exact ae_of_all _ fun r => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf.nn _)] using hf.ub (x+r)

lemma future_nn (hh : IsCurve h) (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ future h f x :=
  integral_nonneg fun r => mul_nonneg (hh.nn r) (hf _)

lemma future_mono (hh : IsCurve h) (hu : Box K u) (hv : Box K v) (hle : u ≤ v) :
    future h u ≤ future h v :=
  fun x => integral_mono (future_int hh hu x) (future_int hh hv x)
    fun r => mul_le_mul_of_nonneg_left (hle _) (hh.nn r)

lemma future_bound (hh : IsCurve h) (hf : Box K f) (x : ℝ) :
    future h f x ≤ area h * K := by
  unfold area
  rw [← integral_mul_const]
  exact integral_mono (future_int hh hf x) (hh.int.restrict.mul_const K)
    fun r => mul_le_mul_of_nonneg_left (hf.ub _) (hh.nn r)

lemma future_mass (hh : IsCurve h) (hf : Measurable f) (hi : Integrable f volume) :
    Integrable (future h f) volume ∧ (∫ x, future h f x) = area h * ∫ x, f x := by
  have ip : Integrable (fun p : ℝ × ℝ => h p.2 * f (p.1 + p.2))
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    apply (integrable_prod_iff' (f := fun p : ℝ × ℝ => h p.2 * f (p.1 + p.2)) ((hh.1.comp measurable_snd).mul
      (hf.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun r => (hi.comp_add_right r).const_mul (h r), ?_⟩
    simp only [norm_mul, integral_const_mul]
    simp_rw [integral_add_right_eq_self (fun x => ‖f x‖)]
    exact hh.int.norm.restrict.mul_const _
  refine ⟨ip.integral_prod_left, ?_⟩
  unfold future area
  rw [integral_integral_swap (f := fun x r => h r * f (x+r)) ip]
  simp_rw [integral_const_mul, integral_add_right_eq_self f, integral_mul_const]

lemma future_lim {a : ℕ → ℝ → ℝ} (hh : IsCurve h) (ha : ∀ n, Box K (a n))
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) (x : ℝ) :
    Tendsto (fun n => future h (a n) x) atTop (𝓝 (future h f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun r => h r * K)
    (fun n => (future_int hh (ha n) x).aestronglyMeasurable) (hh.int.restrict.mul_const K)
  · exact fun n => ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh.nn _) ((ha n).nn _))]
      exact mul_le_mul_of_nonneg_left ((ha n).ub _) (hh.nn _)
  · exact ae_of_all _ fun r => tendsto_const_nhds.mul (hl _)

lemma int_of_inc {a : ℕ → ℝ → ℝ} (ha : ∀ n, Box K (a n))
    (hi : ∀ n, Integrable (a n) volume) (hm : Monotone a)
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)))
    {C : ℝ} (hb : ∀ n, (∫ x, a n x) ≤ C) : Integrable f volume := by
  have hf := measurable_of_tendsto_metrizable (fun n => (ha n).meas) (tendsto_pi_nhds.mpr hl)
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => le_of_tendsto_of_tendsto tendsto_const_nhds (hl x)
      (Eventually.of_forall fun n => (ha n).nn x))).2 ?_⟩
  have ht := lintegral_tendsto_of_tendsto_of_monotone (μ := (volume : Measure ℝ))
    (fun n => (ha n).meas.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun x _ _ hnm => ENNReal.ofReal_le_ofReal (hm hnm x))
    (ae_of_all _ fun x => ENNReal.tendsto_ofReal (hl x))
  refine lt_of_le_of_lt (le_of_tendsto ht (Eventually.of_forall fun n => ?_))
    (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (ha n).nn)]
  exact ENNReal.ofReal_le_ofReal (hb n)

lemma box_limit {a : ℕ → ℝ → ℝ} (ha : ∀ n, Box K (a n)) (hm : Monotone a) :
    ∃ f, Box K f ∧ ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
  let f := fun x => ⨆ n, a n x
  have hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)) := fun x =>
    tendsto_atTop_ciSup (fun _ _ hnm => hm hnm x)
      ⟨K, by rintro _ ⟨n, rfl⟩; exact (ha n).ub x⟩
  exact ⟨f, ⟨measurable_of_tendsto_metrizable (fun n => (ha n).meas) (tendsto_pi_nhds.mpr hl),
    fun x => ge_of_tendsto (hl x) (Eventually.of_forall fun n => (ha n).nn x),
    fun x => le_of_tendsto (hl x) (Eventually.of_forall fun n => (ha n).ub x)⟩, hl⟩

lemma inc_solution (hh : IsCurve h) (hk : 0 ≤ K) (hq : Integrable q volume)
    (qn : ∀ x, 0 ≤ q x) (T : (ℝ → ℝ) → ℝ → ℝ)
    (step : ∀ {u}, Box K u → Box K (T u))
    (inc : ∀ {u v}, Box K u → Box K v → u ≤ v → T u ≤ T v)
    (bound : ∀ {u}, Box K u → ∀ x, T u x ≤ q x + future h u x)
    (lim : ∀ {a : ℕ → ℝ → ℝ} {f}, (∀ n, Box K (a n)) →
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) →
      ∀ x, Tendsto (fun n => T (a n) x) atTop (𝓝 (T f x))) :
    ∃ u, Box K u ∧ Integrable u volume ∧ u = T u := by
  let a (n : ℕ) := T^[n] (fun _ => 0)
  have recu (n : ℕ) : a (n+1) = T (a n) := Function.iterate_succ_apply' _ _ _
  have ha (n : ℕ) : Box K (a n) := by
    induction n with
    | zero => exact ⟨measurable_const, fun _ => le_rfl, fun _ => hk⟩
    | succ n ih => rw [recu]; exact step ih
  have hm : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (ha 1).nn
    | succ n ih => simpa only [← recu] using inc (ha n) (ha (n+1)) ih
  let C := (∫ x, q x) / (1 - area h)
  have hp := sub_pos.mpr hh.subcrit
  have hi (n : ℕ) : Integrable (a n) volume ∧ (∫ x, a n x) ≤ C := by
    induction n with
    | zero =>
      change Integrable (fun _ : ℝ => (0 : ℝ)) volume ∧ (∫ _ : ℝ, (0 : ℝ)) ≤ C
      rw [integral_zero]
      exact ⟨integrable_zero _ _ _, div_nonneg (integral_nonneg qn) hp.le⟩
    | succ n ih =>
      obtain ⟨hj, he⟩ := future_mass hh (ha n).meas ih.1
      have hb : a (n+1) ≤ fun x => q x + future h (a n) x := by
        rw [recu]; exact bound (ha n)
      have hi' := (hq.add hj).mono' (ha (n+1)).meas.aestronglyMeasurable (ae_of_all _
        fun x => by rw [Real.norm_eq_abs, abs_of_nonneg ((ha _).nn x)]; exact hb x)
      refine ⟨hi', (integral_mono hi' (hq.add hj) hb).trans ?_⟩
      simp only [Pi.add_apply, integral_add hq hj, he]
      have eq : C * (1 - area h) = ∫ x, q x := div_mul_cancel₀ _ hp.ne'
      linarith [mul_le_mul_of_nonneg_left ih.2 hh.area_nn]
  obtain ⟨u, hu, ht⟩ := box_limit ha hm
  refine ⟨u, hu, int_of_inc ha (fun n => (hi n).1) hm ht (fun n => (hi n).2), ?_⟩
  funext x
  have ht' : Tendsto (fun n => T (a n) x) atTop (𝓝 (u x)) := by
    simp_rw [← recu]
    exact (ht x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht' (lim ha ht x)

variable {z w : ℝ → ℝ}

def update (h z u : ℝ → ℝ) (x : ℝ) := 1 - z x * Real.exp (-future h u x)

lemma product_le_unit {x y : ℝ} (hx : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) : x * y ≤ 1 :=
  (mul_le_mul_of_nonneg_right hx hy).trans (by simpa using hy')

lemma update_box (hh : IsCurve h) (hz : Box 1 z) (hu : Box 1 u) : Box 1 (update h z u) := by
  refine ⟨measurable_const.sub (hz.meas.mul (future_meas hh hu.meas).neg.exp), ?_, ?_⟩
  · intro x
    exact sub_nonneg.mpr (product_le_unit (hz.ub x)
      (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hu.nn x))))
  · exact fun x => sub_le_self _ (mul_nonneg (hz.nn x) (Real.exp_pos _).le)

lemma update_mono (hh : IsCurve h) (hz : Box 1 z) (hu : Box 1 u) (hv : Box 1 v)
    (hzw : w ≤ z) (huv : u ≤ v) : update h z u ≤ update h w v := by
  intro x
  apply sub_le_sub_left
  exact mul_le_mul (hzw x) (Real.exp_le_exp.mpr (neg_le_neg (future_mono hh hu hv huv x)))
    (Real.exp_pos _).le (hz.nn x)

lemma update_lim {a b : ℕ → ℝ → ℝ} (hh : IsCurve h) (ha : ∀ n, Box 1 (a n))
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (u x)))
    (hb : ∀ x, Tendsto (fun n => b n x) atTop (𝓝 (z x))) (x : ℝ) :
    Tendsto (fun n => update h (b n) (a n) x) atTop (𝓝 (update h z u x)) :=
  tendsto_const_nhds.sub ((hb x).mul (future_lim hh ha hl x).neg.rexp)

lemma solve (hh : IsCurve h) (hz : Box 1 z) (hi : Integrable (fun x => 1 - z x) volume) :
    ∃ u, Box 1 u ∧ Integrable u volume ∧ u = update h z u := by
  apply inc_solution hh zero_le_one hi (fun x => sub_nonneg.mpr (hz.ub x)) _
    (update_box hh hz) (fun hu hv => update_mono hh hz hu hv le_rfl)
  · intro u hu x
    unfold update
    have ht := future_nn hh hu.nn x
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-future h u x)) (hz.nn x),
      mul_le_mul_of_nonneg_right (hz.ub x) ht]
  · exact fun ha hl => update_lim (b := fun _ => z) hh ha hl (fun _ => tendsto_const_nhds)

lemma update_le (hh : IsCurve h) (hz : Box 1 z) (hu : Box K u) (hv : Box K v)
    {d : ℝ} (hd : 0 ≤ d) (hle : ∀ x, u x ≤ v x + d) (x : ℝ) :
    update h z u x ≤ update h z v x + area h * d := by
  have h0 := mul_nonneg hh.area_nn hd
  have hf : future h u x ≤ future h v x + area h * d := by
    unfold future area
    rw [← integral_mul_const, ← integral_add (future_int hh hv x) (hh.int.restrict.mul_const d)]
    refine integral_mono (future_int hh hu x)
      ((future_int hh hv x).add (hh.int.restrict.mul_const d)) (fun r => ?_)
    simp only [← mul_add]
    exact mul_le_mul_of_nonneg_left (hle _) (hh.nn _)
  have hb := product_le_unit (hz.ub x) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hv.nn x)))
  have he : Real.exp (-future h v x) * (-(area h * d) + 1) ≤ Real.exp (-future h u x) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold update
  nlinarith [mul_le_mul_of_nonneg_left he (hz.nn x), mul_le_mul_of_nonneg_right hb h0]

lemma solution_le (hh : IsCurve h) (hz : Box 1 z) (hu : Box 1 u) (hv : Box 1 v)
    (eu : u = update h z u) (ev : v = update h w v) (hwz : w ≤ z) : u ≤ v := by
  have hd (n : ℕ) : ∀ x, u x ≤ v x + area h ^ n := by
    induction n with
    | zero => intro x; rw [pow_zero]; linarith [hu.ub x, hv.nn x]
    | succ n ih =>
      intro x
      rw [pow_succ']
      calc
        u x = update h z u x := congrFun eu x
        _ ≤ update h z v x + area h * area h ^ n :=
          update_le hh hz hu hv (pow_nonneg hh.area_nn n) ih x
        _ ≤ v x + area h * area h ^ n := by
          apply add_le_add_left
          exact (update_mono hh hz hv hv hwz le_rfl x).trans_eq (congrFun ev x).symm
  intro x
  have ht := (tendsto_const_nhds (x := v x)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit)
  simpa using ge_of_tendsto ht (Eventually.of_forall fun n => hd n x)

def complTest (u : ℝ → ℝ) (x : ℝ) := 1 - u x

lemma Box.compl (hu : Box 1 u) : Box 1 (complTest u) :=
  ⟨measurable_const.sub hu.meas, fun x => sub_nonneg.mpr (hu.ub x),
    fun x => sub_le_self _ (hu.nn x)⟩

lemma double_compl (u : ℝ → ℝ) : complTest (complTest u) = u := by
  ext x
  simp [complTest]

lemma deficit_iff (F : ℝ → ℝ) :
    IsFamily h z F ↔ Box 1 (complTest F) ∧ complTest F = update h z (complTest F) := by
  have eq (x : ℝ) : (∫ r in Set.Ioi (0 : ℝ), h r * (F (x+r)-1)) = -future h (complTest F) x := by
    unfold future complTest
    rw [← integral_neg]
    simp_rw [← mul_neg, neg_sub]
  unfold IsFamily
  simp_rw [eq]
  constructor
  · rintro ⟨hm, hb, he⟩
    have hf : Box 1 F := ⟨hm, fun x => (hb x).1, fun x => (hb x).2⟩
    exact ⟨hf.compl, funext fun x => congrArg (fun y => 1 - y) (he x)⟩
  · rintro ⟨hb, he⟩
    have hf := hb.compl
    rw [double_compl] at hf
    refine ⟨hf.meas, fun x => ⟨hf.nn x, hf.ub x⟩, fun x => ?_⟩
    exact sub_right_inj.mp (show 1 - F x = 1 - _ from congrFun he x)

lemma IsTest.box (hz : IsTest z) : Box 1 z :=
  ⟨hz.1, fun x => (hz.2.1 x).1, fun x => (hz.2.1 x).2⟩

lemma IsTest.int (hz : IsTest z) : Integrable (complTest z) volume := by
  obtain ⟨R, _, hr⟩ := hz.2.2
  have hi : Integrable ((Set.Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)
  apply hi.mono' hz.box.compl.meas.aestronglyMeasurable
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hz.box.compl.nn _)]
  by_cases hx : x ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hx]; exact hz.box.compl.ub _
  · rw [Set.indicator_of_notMem hx]
    simp [complTest, hr x (lt_of_not_ge (fun h => hx (abs_le.mp h)))]

/-- D. Every bounded-window test has exactly one measurable family solution
    taking values in [0,1], and its deficit from one is integrable. -/
theorem family_well_defined {z : ℝ → ℝ} (hh : IsCurve h) (hz : IsTest z) :
    (∃! F : ℝ → ℝ, IsFamily h z F) ∧
    (∀ F : ℝ → ℝ, IsFamily h z F → Integrable (fun s => 1 - F s) volume) := by
  obtain ⟨u, hu, hi, he⟩ := solve hh hz.box hz.int
  have uniq (F : ℝ → ℝ) (hf : IsFamily h z F) : complTest F = u := by
    obtain ⟨hb, hd⟩ := (deficit_iff _).mp hf
    exact le_antisymm (solution_le hh hz.box hb hu hd he le_rfl)
      (solution_le hh hz.box hu hb he hd le_rfl)
  constructor
  · refine ⟨complTest u, (deficit_iff _).mpr ?_, fun F hf => ?_⟩
    · rw [double_compl]; exact ⟨hu, he⟩
    · rw [← uniq F hf, double_compl]
  · intro F hf
    change Integrable (complTest F) volume
    rwa [uniq F hf]

section Pairings

variable [IsProbabilityMeasure P]

lemma pair_int (hB : IsStationaryBackground P B) (hf : Measurable f)
    (hi : Integrable f volume) :
    Integrable (fun p : Ω × ℝ => B p.1 p.2 * f p.2) (P.prod volume) := by
  obtain ⟨β, _, hβ⟩ := hB.2.2.1
  refine (integrable_prod_iff' (hB.1.mul (hf.comp measurable_snd)).aestronglyMeasurable).mpr
    ⟨?_, ?_⟩
  · filter_upwards [hβ] with x hx
    exact hx.1.mul_const (f x)
  · apply (hi.norm.const_mul β).congr
    filter_upwards [hβ] with x hx
    change β * ‖f x‖ = ∫ ω, ‖B ω x * f x‖ ∂P
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hB.2.1 _ x), integral_mul_const, hx.2]

lemma pair_ae (hB : IsStationaryBackground P B) (hf : Measurable f)
    (hi : Integrable f volume) :
    ∀ᵐ ω ∂P, Integrable (fun x => B ω x * f x) volume :=
  (pair_int hB hf hi).prod_right_ae

def segment (l r : ℝ) : ℝ → ℝ := (Set.Ioc l r).indicator (fun _ => 1)

lemma segment_box (l r : ℝ) : Box 1 (segment l r) := by
  refine ⟨measurable_const.indicator measurableSet_Ioc, ?_, ?_⟩ <;>
    intro x <;> simp only [segment, Set.indicator] <;> split <;> simp

lemma segment_int (l r : ℝ) : Integrable (segment l r) volume :=
  (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)

omit [MeasurableSpace Ω] in
lemma segment_pair (B : Ω → ℝ → ℝ) (l r : ℝ) (ω : Ω) :
    (fun x => B ω x * segment l r x) = (Set.Ioc l r).indicator (B ω) := by
  funext x
  by_cases hx : x ∈ Set.Ioc l r <;> simp [segment, hx]

lemma mass_int (hB : IsStationaryBackground P B) (l r : ℝ) :
    ∀ᵐ ω ∂P, IntegrableOn (B ω) (Set.Ioc l r) volume := by
  filter_upwards [pair_ae hB (segment_box l r).meas (segment_int l r)] with ω hω
  rwa [segment_pair, integrable_indicator_iff measurableSet_Ioc] at hω

lemma PositiveFloor.persistent (hfl : PositiveFloor P B)
    (hB : IsStationaryBackground P B) : Persistent P B := by
  obtain ⟨c, hc, h⟩ := hfl
  refine ⟨1, c, 1, zero_lt_one, hc, zero_lt_one, fun v _ _ _ => ?_⟩
  rw [one_mul]
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [h, mass_int hB 0 1] with ω hw hi
  have hle : c ≤ intervalMass B 0 1 ω := by
    have hconst : IntegrableOn (fun _ => c) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hb := integral_mono_ae hconst hi (ae_restrict_of_ae hw)
    simpa [intervalMass, setIntegral_const, Real.volume_real_Ioc] using hb
  exact (Set.indicator_of_mem (s := {ω | c ≤ intervalMass B 0 1 ω}) hle _).symm

omit [IsProbabilityMeasure P] in
lemma pair_meas (hB : IsStationaryBackground P B) (hf : Measurable f) :
    Measurable (fun ω => ∫ x, B ω x * f x) :=
  (hB.1.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure P] in
lemma weight_meas (hB : IsStationaryBackground P B) (hf : Measurable f) :
    Measurable (weight B f) := (pair_meas hB hf).neg.exp

omit [IsProbabilityMeasure P] in
lemma weight_bound (hB : IsStationaryBackground P B) (hf : ∀ x, 0 ≤ f x) (ω : Ω) :
    ‖weight B f ω‖ ≤ 1 := by
  rw [weight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (integral_nonneg fun x => mul_nonneg (hB.2.1 ω x) (hf x))

lemma weight_lim (hB : IsStationaryBackground P B) (hu : Box 1 u)
    (hi : Integrable u volume) {a : ℕ → ℝ → ℝ} (ha : ∀ n, Box 1 (a n))
    (hle : ∀ n, a n ≤ u) (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (u x))) :
    Tendsto (fun n => ∫ ω, weight B (a n) ω ∂P) atTop (𝓝 (∫ ω, weight B u ω ∂P)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (weight_meas hB (ha n).meas).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (weight_bound hB (ha n).nn))
  filter_upwards [pair_ae hB hu.meas hi] with ω hw
  have hm : Measurable (B ω) := hB.1.comp (measurable_const.prodMk measurable_id)
  unfold weight
  apply Tendsto.rexp
  apply Tendsto.neg
  apply tendsto_integral_of_dominated_convergence _
    (fun n => (hm.mul (ha n).meas).aestronglyMeasurable) hw
  · exact fun n => ae_of_all _ fun x => by
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hB.2.1 ω x) ((ha n).nn x))]
      exact mul_le_mul_of_nonneg_left (hle n x) (hB.2.1 ω x)
  · exact ae_of_all _ fun x => tendsto_const_nhds.mul (hl x)

end Pairings

def windowed (z : ℝ → ℝ) (n : ℕ) (x : ℝ) := if |x| ≤ n then z x else 1

lemma window_test (hz : Box 1 z) (n : ℕ) : IsTest (windowed z n) := by
  refine ⟨hz.meas.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const, fun x => ?_, n + 1, by positivity, fun x hx => ?_⟩
  · unfold windowed
    split
    · exact ⟨hz.nn _, hz.ub _⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · exact ite_eq_right (by linarith)

lemma window_ge (hz : Box 1 z) (n : ℕ) : z ≤ windowed z n := by
  intro x
  unfold windowed
  split
  · exact le_rfl
  · exact hz.ub _

lemma window_anti (hz : Box 1 z) : Antitone (windowed z) := by
  intro m n hmn x
  by_cases hxm : |x| ≤ (m : ℝ)
  · simp [windowed, hxm, hxm.trans (Nat.cast_le.mpr hmn)]
  · unfold windowed; rw [ite_eq_right hxm]
    exact (window_test hz n).box.ub x

lemma window_limit [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) (hz : Box 1 z) (hu : Box 1 u) (hi : Integrable u volume)
    (he : u = update h z u) :
    ∃ a : ℕ → ℝ → ℝ, (∀ n, IsFamily h (windowed z n) (a n)) ∧
      Tendsto (fun n => generatingValue P B (a n)) atTop (𝓝 (∫ ω, weight B u ω ∂P)) := by
  choose a ha using fun n => (family_well_defined hh (window_test hz n)).1.exists
  let b (n : ℕ) := complTest (a n)
  have hb (n : ℕ) : Box 1 (b n) ∧ b n = update h (windowed z n) (b n) :=
    (deficit_iff _).mp (ha n)
  have hm : Monotone b := fun m n hmn =>
    solution_le hh (window_test hz m).box (hb m).1 (hb n).1 (hb m).2 (hb n).2
      (window_anti hz hmn)
  obtain ⟨v, hv, hl⟩ := box_limit (fun n => (hb n).1) hm
  have hw (x : ℝ) : Tendsto (fun n => windowed z n x) atTop (𝓝 (z x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)]
      with n hn using by simp [windowed, show |x| ≤ (n : ℝ) from hn]
  have ev : v = update h z v := by
    funext x
    apply tendsto_nhds_unique (hl x)
    exact (update_lim hh (fun n => (hb n).1) hl hw x).congr
      (fun n => (congrFun (hb n).2 x).symm)
  have eq := le_antisymm (solution_le hh hz hv hu ev he le_rfl)
    (solution_le hh hz hu hv he ev le_rfl)
  subst v
  exact ⟨a, ha, weight_lim hB hu hi (fun n => (hb n).1)
    (fun n => solution_le hh (window_test hz n).box (hb n).1 hu (hb n).2 he (window_ge hz n)) hl⟩

lemma SameTiming.extend [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hlaw : SameTiming P B h P' B' g)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hz : Box 1 z)
    (hu : Box 1 u) (hi : Integrable u volume) (he : u = update h z u)
    (hv : Box 1 v) (hj : Integrable v volume) (hf : v = update g z v) :
    (∫ ω, weight B u ω ∂P) = ∫ ω, weight B' v ω ∂P' := by
  obtain ⟨a, ha, ht⟩ := window_limit hB hh hz hu hi he
  obtain ⟨b, hb, ht'⟩ := window_limit hB' hg hz hv hj hf
  exact tendsto_nhds_unique
    (ht.congr fun n => hlaw _ (window_test hz n) _ _ (ha n) (hb n)) ht'

lemma SameTiming.invert [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hlaw : SameTiming P B h P' B' h)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hu : Box 1 u) (hi : Integrable u volume) (hle : future h u ≤ u) :
    (∫ ω, weight B u ω ∂P) = ∫ ω, weight B' u ω ∂P' := by
  let z := fun x => (1-u x) * Real.exp (future h u x)
  have hz : Box 1 z := by
    refine ⟨(measurable_const.sub hu.meas).mul (future_meas hh hu.meas).exp,
      fun x => mul_nonneg (sub_nonneg.mpr (hu.ub x)) (Real.exp_pos _).le, fun x => ?_⟩
    have he : 1 - u x ≤ Real.exp (-future h u x) := by
      linarith [Real.add_one_le_exp (-future h u x), hle x]
    exact (mul_le_mul_of_nonneg_right he (Real.exp_pos (future h u x)).le).trans
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have he : u = update h z u := by
    ext x
    simp [update, z, mul_assoc, ← Real.exp_add]
  exact hlaw.extend hB hB' hh hh hz hu hi he hu hi he

lemma resolvent (hh : IsCurve h) (hq : Box K q) (hi : Integrable q volume) :
    ∃ v, Box (K / (1-area h)) v ∧ Integrable v volume ∧ ∀ x, v x = q x + future h v x := by
  have hk := (hq.nn 0).trans (hq.ub 0)
  have hp := sub_pos.mpr hh.subcrit
  let C := K / (1-area h)
  let T := fun u x => q x + future h u x
  have step {u} (hu : Box C u) : Box C (T u) := by
    refine ⟨hq.meas.add (future_meas hh hu.meas),
      fun x => add_nonneg (hq.nn x) (future_nn hh hu.nn x), fun x => ?_⟩
    have eq : C * (1-area h) = K := div_mul_cancel₀ _ hp.ne'
    exact (add_le_add (hq.ub x) (future_bound hh hu x)).trans (by linarith)
  obtain ⟨u, hu, hj, he⟩ := inc_solution hh (div_nonneg hk hp.le) hi hq.nn T step
    (fun hu hv hle x => add_le_add_right (future_mono hh hu hv hle x) _)
    (fun _ _ => le_rfl) (fun ha hl x => tendsto_const_nhds.add (future_lim hh ha hl x))
  exact ⟨u, hu, hj, congrFun he⟩

lemma envelope (hh : IsCurve h) (hf : Box K (fun x => |f x|)) (hi : Integrable f volume) :
    ∃ C : ℝ, ∃ v, Box C v ∧ Integrable v volume ∧
      ∀ x, v x = |f x| + future h (fun y => |f y|) x + future h v x := by
  have hm := (future_mass hh hf.meas hi.abs).1
  have hb : Box (K + area h * K) (fun x => |f x| + future h (fun y => |f y|) x) :=
    ⟨hf.meas.add (future_meas hh hf.meas),
      fun x => add_nonneg (hf.nn x) (future_nn hh hf.nn x),
      fun x => add_le_add (hf.ub x) (future_bound hh hf x)⟩
  exact ⟨_, resolvent hh hb (hi.abs.add hm)⟩

def probe (v f : ℝ → ℝ) (t s x : ℝ) := t * v x - s * f x

lemma probe_bounds {C t s : ℝ} (hh : IsCurve h) (hf : Measurable f)
    (hb : Box K (fun x => |f x|)) (hv : Box C v)
    (he : ∀ x, v x = |f x| + future h (fun y => |f y|) x + future h v x)
    (hs : |s| < t) (ht : t * (C+K) ≤ 1) :
    Box 1 (probe v f t s) ∧ future h (probe v f t s) ≤ probe v f t s := by
  have hp := (abs_nonneg _).trans hs.le
  have hs' (x : ℝ) : |s * f x| ≤ t * |f x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
  have hlow (x : ℝ) : t * (future h v x + future h (fun y => |f y|) x) ≤ probe v f t s x := by
    unfold probe
    rw [he x]
    linarith [(abs_le.mp (hs' x)).2]
  have hupp (x : ℝ) : probe v f t s x ≤ t * (v x + |f x|) := by
    unfold probe
    linarith [(abs_le.mp (hs' x)).1]
  have hu : Box 1 (probe v f t s) :=
    ⟨(measurable_const.mul hv.meas).sub (measurable_const.mul hf),
      fun x => (mul_nonneg hp (add_nonneg (future_nn hh hv.nn x)
        (future_nn hh hb.nn x))).trans (hlow x),
      fun x => (hupp x).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (hv.ub x) (hb.ub x)) hp).trans ht)⟩
  refine ⟨hu, fun x => le_trans ?_ (hlow x)⟩
  unfold future
  rw [← integral_add (future_int hh hv x) (future_int hh hb x), ← integral_const_mul]
  refine integral_mono (future_int hh hu x)
    (((future_int hh hv x).add (future_int hh hb x)).const_mul t) fun r => ?_
  simp only [← mul_add, mul_left_comm t (h r)]
  exact mul_le_mul_of_nonneg_left (hupp _) (hh.nn _)

open ProbabilityTheory

/-- Local equality on the real axis determines the transform at i. -/
lemma mgf_at_I {X : Ω → ℝ} {Y : Ω' → ℝ} {t : ℝ} (ht : 0 < t)
    (he : ∀ s : ℝ, |s| < t → s ∈ integrableExpSet X P ∧ s ∈ integrableExpSet Y P' ∧
      mgf X P s = mgf Y P' s) :
    complexMGF X P Complex.I = complexMGF Y P' Complex.I := by
  let S := Complex.reLm ⁻¹' Set.Ioo (-t) t
  have hm {z : ℂ} (hz : z ∈ S) :
      z.re ∈ interior (integrableExpSet X P) ∧ z.re ∈ interior (integrableExpSet Y P') := by
    exact ⟨interior_maximal (fun x hx => (he x (abs_lt.mpr hx)).1) isOpen_Ioo hz,
      interior_maximal (fun x hx => (he x (abs_lt.mpr hx)).2.1) isOpen_Ioo hz⟩
  have hx : AnalyticOnNhd ℂ (complexMGF X P) S := fun _ hz => analyticAt_complexMGF (hm hz).1
  have hy : AnalyticOnNhd ℂ (complexMGF Y P') S := fun _ hz => analyticAt_complexMGF (hm hz).2
  have h0 : (0 : ℂ) ∈ S := by change (0 : ℂ).re ∈ Set.Ioo (-t) t; simp [ht]
  have hI : Complex.I ∈ S := by change Complex.I.re ∈ Set.Ioo (-t) t; simp [ht]
  refine hx.eqOn_of_preconnected_of_frequently_eq hy
    ((convex_Ioo ..).linear_preimage Complex.reLm).isPreconnected h0 ?_ hI
  have hc : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simpa using hx
  apply hc.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr ht) ht)] with s hs
  rw [complexMGF_ofReal, complexMGF_ofReal, (he s (abs_lt.mpr hs)).2.2]

def damp (P : Measure Ω) (Z : Ω → ℝ) (t : ℝ) :=
  P.withDensity (fun ω => ENNReal.ofReal (Real.exp (-(t * Z ω))))

variable {X Z : Ω → ℝ}

lemma damp_meas (hZ : Measurable Z) (t : ℝ) :
    Measurable (fun ω => ENNReal.ofReal (Real.exp (-(t * Z ω)))) :=
  (measurable_const.mul hZ).neg.exp.ennreal_ofReal

lemma damp_formula (hZ : Measurable Z) (X : Ω → ℝ) (P : Measure Ω) (t s : ℝ) :
    mgf X (damp P Z t) s = ∫ ω, Real.exp (-(t * Z ω) + s * X ω) ∂P := by
  unfold mgf damp
  rw [integral_withDensity_eq_integral_toReal_smul (damp_meas hZ t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, Real.exp_add]

lemma damp_int (hZ : Measurable Z) {t s : ℝ}
    (hi : Integrable (fun ω => Real.exp (-(t * Z ω) + s * X ω)) P) :
    s ∈ integrableExpSet X (damp P Z t) := by
  change Integrable (fun ω => Real.exp (s * X ω)) (damp P Z t)
  unfold damp
  rw [integrable_withDensity_iff_integrable_smul' (damp_meas hZ t)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
  exact hi

lemma damp_limit [IsProbabilityMeasure P] (hZ : Measurable Z) (hn : ∀ ω, 0 ≤ Z ω)
    (hX : Measurable X) :
    Tendsto (fun t => complexMGF X (damp P Z t) Complex.I) (𝓝[>] 0)
      (𝓝 (∫ ω, Complex.exp ((X ω : ℂ) * Complex.I) ∂P)) := by
  let a := fun ω => Complex.exp ((X ω : ℂ) * Complex.I)
  have hm : Measurable a := by unfold a; fun_prop
  have ha (ω) : ‖a ω‖ = 1 := by simp [a, Complex.norm_exp]
  have eq (t : ℝ) : complexMGF X (damp P Z t) Complex.I =
      ∫ ω, Real.exp (-(t * Z ω)) • a ω ∂P := by
    unfold complexMGF damp
    rw [integral_withDensity_eq_integral_toReal_smul (damp_meas hZ t)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm Complex.I]
    rfl
  simp_rw [eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun t =>
      ((measurable_const.mul hZ).neg.exp.smul hm).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ fun ω => ?_
    rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt ht) (hn _)))
  · refine ae_of_all _ fun ω => ?_
    have hc : Continuous (fun t : ℝ => Real.exp (-(t * Z ω)) • a ω) := by fun_prop
    simpa [a] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

def pairing (B : Ω → ℝ → ℝ) (f : ℝ → ℝ) (ω : Ω) := ∫ x, B ω x * f x

lemma probe_mgf [IsProbabilityMeasure P] {C s t : ℝ} (hB : IsStationaryBackground P B)
    (hf : Measurable f) (hi : Integrable f volume)
    (hv : Box C v) (hj : Integrable v volume) (hu : Box 1 (probe v f t s)) :
    s ∈ integrableExpSet (pairing B f) (damp P (pairing B v) t) ∧
    mgf (pairing B f) (damp P (pairing B v) t) s = ∫ ω, weight B (probe v f t s) ω ∂P := by
  have hz : Measurable (pairing B v) := pair_meas hB hv.meas
  have he : (fun ω => Real.exp (-(t * pairing B v ω) + s * pairing B f ω)) =ᵐ[P]
      weight B (probe v f t s) := by
    filter_upwards [pair_ae hB hf hi, pair_ae hB hv.meas hj] with ω hω hω'
    have he' : (fun x => B ω x * probe v f t s x) =
        (fun x => t * (B ω x * v x) - s * (B ω x * f x)) := by
      ext x; unfold probe; ring
    unfold pairing weight
    rw [he', integral_sub (hω'.const_mul t) (hω.const_mul s),
      integral_const_mul, integral_const_mul, neg_sub, neg_add_eq_sub]
  constructor
  · have hw : Integrable (weight B (probe v f t s)) P :=
      Integrable.of_bound (weight_meas hB hu.meas).aestronglyMeasurable 1
        (ae_of_all _ (weight_bound hB hu.nn))
    exact damp_int hz (hw.congr he.symm)
  · rw [damp_formula hz]; exact integral_congr_ae he

lemma SameTiming.projection [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hlaw : SameTiming P B h P' B' h)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hf : Measurable f) (hi : Integrable f volume)
    (hb : Box K (fun x => |f x|)) :
    (∫ ω, Complex.exp ((pairing B f ω : ℂ) * Complex.I) ∂P) =
    ∫ ω, Complex.exp ((pairing B' f ω : ℂ) * Complex.I) ∂P' := by
  obtain ⟨C, v, hv, hj, he⟩ := envelope hh hb hi
  have hn (ω : Ω) : 0 ≤ pairing B v ω :=
    integral_nonneg fun x => mul_nonneg (hB.2.1 ω x) (hv.nn x)
  have hn' (ω : Ω') : 0 ≤ pairing B' v ω :=
    integral_nonneg fun x => mul_nonneg (hB'.2.1 ω x) (hv.nn x)
  refine tendsto_nhds_unique_of_eventuallyEq
    (damp_limit (P := P) (pair_meas hB hv.meas) hn (pair_meas hB hf))
    (damp_limit (P := P') (pair_meas hB' hv.meas) hn' (pair_meas hB' hf)) ?_
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (C+K) < 1 :=
    have hc : Continuous (fun t : ℝ => t * (C+K)) := by fun_prop
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, small] with t ht ht'
  apply mgf_at_I (show 0 < t from ht)
  intro s hs
  obtain ⟨hu, hle⟩ := probe_bounds hh hf hb hv he hs ht'.le
  have hk : Integrable (probe v f t s) volume := (hj.const_mul t).sub (hi.const_mul s)
  obtain ⟨h1, e1⟩ := probe_mgf hB hf hi hv hj hu
  obtain ⟨h2, e2⟩ := probe_mgf hB' hf hi hv hj hu
  exact ⟨h1, h2, e1.trans ((hlaw.invert hB hB' hh hu hk hle).trans e2.symm)⟩

section Recovery
variable {k : ℕ}

def combination (l r c : Fin k → ℝ) (x : ℝ) := ∑ i, c i * segment (l i) (r i) x

lemma combination_meas (l r c : Fin k → ℝ) : Measurable (combination l r c) :=
  Finset.measurable_sum _ (fun i _ => measurable_const.mul (segment_box (l i) (r i)).meas)

lemma combination_int (l r c : Fin k → ℝ) : Integrable (combination l r c) volume :=
  integrable_finsetSum _ (fun i _ => (segment_int (l i) (r i)).const_mul (c i))

lemma combination_box (l r c : Fin k → ℝ) :
    Box (∑ i, |c i|) (fun x => |combination l r c x|) := by
  refine ⟨continuous_abs.measurable.comp (combination_meas l r c), fun _ => abs_nonneg _, ?_⟩
  intro x
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg ((segment_box _ _).nn x)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((segment_box _ _).ub x)

omit [MeasurableSpace Ω] in
lemma pairing_segment (B : Ω → ℝ → ℝ) (l r : ℝ) :
    pairing B (segment l r) = intervalMass B l r := by
  ext ω
  unfold pairing intervalMass
  rw [segment_pair, integral_indicator measurableSet_Ioc]

lemma pairing_combination [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (l r c : Fin k → ℝ) :
    ∀ᵐ ω ∂P, pairing B (combination l r c) ω = ∑ i, c i * intervalMass B (l i) (r i) ω := by
  have hseg (i : Fin k) := pair_ae hB (segment_box (l i) (r i)).meas (segment_int (l i) (r i))
  filter_upwards [ae_all_iff.mpr hseg] with ω hω
  have he : (fun x => B ω x * combination l r c x) =
      fun x => ∑ i, c i * (B ω x * segment (l i) (r i) x) := by
    ext x; simp [combination, Finset.mul_sum, mul_left_comm (B ω x)]
  unfold pairing
  rw [he, integral_finsetSum _ (fun i _ => (hω i).const_mul (c i))]
  simp_rw [integral_const_mul, segment_pair, integral_indicator measurableSet_Ioc]
  rfl

lemma char_intervals [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (l r c : Fin k → ℝ) (L : StrongDual ℝ (Fin k → ℝ))
    (he : ∀ v, L v = ∑ i, c i * v i) :
    charFunDual (intervalLaw P B l r) L =
      ∫ ω, Complex.exp ((pairing B (combination l r c) ω : ℂ) * Complex.I) ∂P := by
  have hm : Measurable (fun ω i => intervalMass B (l i) (r i) ω) := by
    apply Measurable.of_eval
    intro i
    rw [← pairing_segment]
    exact pair_meas hB (segment_box _ _).meas
  rw [charFunDual_apply, intervalLaw, integral_map hm.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [pairing_combination hB l r c] with ω hω
  rw [he, hω]

lemma SameTiming.recover [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hlaw : SameTiming P B h P' B' h)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) : SameBackground P B P' B' := by
  intro k l r
  have : IsFiniteMeasure (intervalLaw P B l r) := by unfold intervalLaw; infer_instance
  have : IsFiniteMeasure (intervalLaw P' B' l r) := by unfold intervalLaw; infer_instance
  apply Measure.ext_of_charFunDual
  funext L
  let A (i : Fin k) := L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin k => ℝ) i)
  let c := fun i => A i 1
  have he (v : Fin k → ℝ) : L v = ∑ i, c i * v i := by
    rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin k => ℝ) L v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha := (A i).map_smul (v i) (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at ha
    exact ha.trans (mul_comm _ _)
  rw [char_intervals hB l r c L he, char_intervals hB' l r c L he]
  exact hlaw.projection hB hB' hh (combination_meas l r c)
    (combination_int l r c) (combination_box l r c)

end Recovery

lemma SameTiming.swap (hlaw : SameTiming P B h P' B' g) : SameTiming P' B' g P B h :=
  fun z hz G F hg hh => (hlaw z hz F G hh hg).symm

lemma IsCurve.ext_pos (hh : IsCurve h) (hg : IsCurve g)
    (he : ∀ x : ℝ, 0 < x → h x = g x) : h = g := by
  funext x
  rcases le_or_gt x 0 with hx | hx
  · rw [hh.2.2.1 x hx, hg.2.2.1 x hx]
  · exact he x hx

lemma IsCurve.zero_of_inactive (hh : IsCurve h)
    (hn : ¬ ∃ t, 0 < t ∧ 0 < h t) : h = fun _ => 0 := by
  ext x
  rcases le_or_gt x 0 with hx | hx
  · exact hh.2.2.1 x hx
  · exact le_antisymm (le_of_not_gt (fun ht => hn ⟨x, hx, ht⟩)) (hh.nn x)

lemma IsCurve.area_pos (hh : IsCurve h) (hne : ∃ t, 0 < t ∧ 0 < h t) : 0 < area h := by
  obtain ⟨t, ht, hn⟩ := hne
  have hc : ContinuousAt h t := hh.2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds ht)
  refine (integral_pos_iff_support_of_nonneg hh.nn hh.int.restrict).mpr ?_
  rw [Measure.restrict_apply (measurableSet_support hh.1)]
  apply Measure.measure_pos_of_mem_nhds (volume : Measure ℝ) (x := t)
  exact inter_mem (Filter.mem_of_superset (hc (lt_mem_nhds hn))
    fun _ hx => (ne_of_gt hx)) (isOpen_Ioi.mem_nhds ht)

lemma scaled_area (p : ℝ) (he : ∀ t, 0 < t → g t = p * h t) : area g = p * area h := by
  unfold area
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi he

lemma IsCurve.eq_of_scaled_area (hh : IsCurve h) (hg : IsCurve g)
    (hne : ∃ t, 0 < t ∧ 0 < h t)
    (hp : ∃ p : ℝ, 0 < p ∧ ∀ t, 0 < t → g t = p * h t) (ha : area h = area g) :
    h = g := by
  obtain ⟨p, _, he⟩ := hp
  have ep : p = 1 := mul_right_cancel₀ (hh.area_pos hne).ne'
    ((scaled_area p he).symm.trans (ha.symm.trans (one_mul _).symm))
  exact hh.ext_pos hg fun x hx => by rw [he x hx, ep, one_mul]

lemma identify_of_eq [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hlaw : SameTiming P B h P' B' g) (he : h = g) :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  subst g
  exact ⟨fun _ _ => rfl, rfl, hlaw.recover hB hB' hh⟩

lemma zero_family {z : ℝ → ℝ} (hz : IsTest z) : IsFamily (fun _ => 0) z z := by
  refine ⟨hz.1, hz.2.1, ?_⟩
  simp

lemma interval_transform [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    {k : ℕ} (l r c : Fin k → ℝ) :
    (∫ ω, weight B (combination l r c) ω ∂P) =
      ∫ x, Real.exp (-(∑ i, c i * x i)) ∂intervalLaw P B l r := by
  have hm : Measurable (fun ω i => intervalMass B (l i) (r i) ω) := by
    apply Measurable.of_eval
    intro i
    rw [← pairing_segment]
    exact pair_meas hB (segment_box _ _).meas
  have hf : Measurable (fun x : Fin k → ℝ => Real.exp (-(∑ i, c i * x i))) :=
    (Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))).neg.exp
  rw [intervalLaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [pairing_combination hB l r c] with ω hω
  change Real.exp (-pairing B (combination l r c) ω) = _
  rw [hω]

lemma SameTiming.reflected [IsProbabilityMeasure P'] (hB' : IsBackground P' B')
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    {k : ℕ} {l r c : Fin k → ℝ} {z w F G : ℝ → ℝ} (a : ℝ)
    (hz : IsTest z) (hw : IsTest w)
    (eqz : complTest z = combination l r c)
    (eqw : complTest w = combination (fun i => -r i + a) (fun i => -l i + a) c)
    (hf : IsFamily h z F) (hg : IsFamily h w G) :
    generatingValue P B F = generatingValue P B G := by
  rw [hlaw z hz F z hf (zero_family hz), hlaw w hw G w hg (zero_family hw)]
  change (∫ ω, weight B' (complTest z) ω ∂P') = ∫ ω, weight B' (complTest w) ω ∂P'
  rw [eqz, eqw, interval_transform hB'.1, interval_transform hB'.1, hB'.1.2.2.2, hB'.2]

namespace Forward

def diff (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

def fd : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | m+1, f => diff (fd m f)

def Rising (N : ℕ) (f : ℕ → ℝ) := ∀ m i, i+m ≤ N → 0 ≤ fd m f i

variable {N m i : ℕ} {a b : ℕ → ℝ}

lemma next (m : ℕ) (a : ℕ → ℝ) : fd (m+1) a = fd m (diff a) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [fd, ih, ← fd]

lemma shift (m : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    fd m (fun j => a (j+1)) i = fd m a (i+1) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp only [fd, diff, ih]

lemma add (m : ℕ) (a b : ℕ → ℝ) (i : ℕ) :
    fd m (fun j => a j + b j) i = fd m a i + fd m b i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp only [fd, diff, ih]; ring

lemma const_mul (m : ℕ) (c : ℝ) (a : ℕ → ℝ) (i : ℕ) :
    fd m (fun j => c * a j) i = c * fd m a i := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp only [fd, diff, ih, mul_sub]

lemma constant (m : ℕ) (c : ℝ) (i : ℕ) : fd (m+1) (fun _ => c) i = 0 := by
  induction m generalizing i with
  | zero => simp [fd, diff]
  | succ m ih => rw [fd, diff, ih, ih, sub_self]

lemma Rising.const (N : ℕ) {c : ℝ} (hc : 0 ≤ c) : Rising N (fun _ => c) := by
  rintro (_ | m) i _
  · exact hc
  · rw [constant]

lemma Rising.step (ha : Rising (N+1) a) : Rising N (diff a) := by
  intro m i hi
  rw [← next]
  exact ha _ _ (by omega)

lemma Rising.tail (ha : Rising (N+1) a) : Rising N (fun j => a (j+1)) := by
  intro m i hi
  rw [shift]
  exact ha _ _ (by omega)

lemma Rising.restrict (ha : Rising (N+1) a) : Rising N a :=
  fun m i hi => ha m i (by omega)

lemma Rising.mono (ha : Rising N a) {i j m : ℕ} (hij : i ≤ j) (hj : j + m ≤ N) :
    fd m a i ≤ fd m a j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    apply le_trans (ih (by omega))
    exact sub_nonneg.mp (ha (m+1) j (by omega))

lemma prod_step (a b : ℕ → ℝ) :
    diff (fun j => a j * b j) =
    fun j => diff a j * b (j+1) + a j * diff b j := by
  ext i; simp only [diff]; ring

lemma Rising.mul (ha : Rising N a) (hb : Rising N b) : Rising N (fun i => a i * b i) := by
  induction N generalizing a b with
  | zero =>
    rintro (_ | m) i h
    · exact mul_nonneg (ha 0 i h) (hb 0 i h)
    · omega
  | succ n ih =>
    rintro (_ | m) i h
    · exact mul_nonneg (ha 0 i h) (hb 0 i h)
    · rw [next, prod_step, add]
      exact add_nonneg (ih ha.step hb.tail m i (by omega))
        (ih ha.restrict hb.step m i (by omega))

lemma Rising.exp_sub (ha : Rising N a) (c : ℝ) (hc : c ≤ 1) :
    Rising N (fun i => Real.exp (a i) - c) := by
  induction N generalizing a c with
  | zero =>
    rintro (_ | m) i h
    · exact sub_nonneg.mpr (hc.trans (Real.one_le_exp_iff.mpr (ha 0 i h)))
    · omega
  | succ n ih =>
    rintro (_ | m) i h
    · exact sub_nonneg.mpr (hc.trans (Real.one_le_exp_iff.mpr (ha 0 i h)))
    · have he : diff (fun i => Real.exp (a i) - c) =
          fun i => (Real.exp (a i) - 0) * (Real.exp (diff a i) - 1) := by
        ext i
        simp only [diff, sub_zero, mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
        ring
      rw [next, he]
      exact ((ih ha.restrict 0 zero_le_one).mul (ih ha.step 1 le_rfl)) m i (by omega)

lemma Rising.exp (ha : Rising N a) : Rising N (fun i => Real.exp (a i)) := by
  simpa using ha.exp_sub 0 zero_le_one

lemma Rising.scale (ha : Rising N a) {c : ℝ} (hc : 0 ≤ c) :
    Rising N (fun i => c * a i) :=
  (Rising.const N hc).mul ha

lemma Rising.index (N : ℕ) : Rising N (fun i => (i : ℝ)) := by
  rintro (_ | m) i h
  · exact Nat.cast_nonneg i
  · rw [next, show diff (fun i => (i : ℝ)) = fun _ => 1 by ext; simp [diff]]
    exact Rising.const N zero_le_one m i (by omega)

lemma Rising.prod_lower (ha : Rising N a) (hb : Rising N b) (h : i+m ≤ N) :
    fd m a i * b (i+m) ≤ fd m (fun j => a j * b j) i := by
  induction m generalizing i N a b with
  | zero => exact le_rfl
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [next, next, prod_step, add]
      exact le_add_of_le_of_nonneg (ih ha.step hb.tail (by omega))
        (ha.restrict.mul hb.step m i (by omega))

lemma Rising.exp_lower (ha : Rising N a) (h : m ≤ N) :
    Real.exp (a 0) * (diff a 0)^m ≤ fd m (fun i => Real.exp (a i)) 0 := by
  induction m with
  | zero => simp [fd]
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      have he : diff (fun i => Real.exp (a i)) =
          fun i => Real.exp (a i) * (Real.exp (diff a i) - 1) := by
        ext i
        simp only [diff, mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
      have hx : diff a 0 ≤ Real.exp (diff a (0+m)) - 1 := by
        have hm : diff a 0 ≤ diff a (0+m) :=
          ha.step.mono (m := 0) (Nat.zero_le _) (by omega)
        linarith [Real.add_one_le_exp (diff a (0+m))]
      rw [next, he, pow_succ, ← mul_assoc]
      refine le_trans ?_ (ha.restrict.exp.prod_lower (ha.step.exp_sub 1 le_rfl)
        (show 0+m ≤ N by omega))
      exact mul_le_mul (ih (by omega)) hx (ha.step 0 0 (by omega))
        (ha.exp _ _ (by omega))

lemma Rising.telescoping (ha : Rising N a) {k : ℕ} (hk : 0 < k) (h : i+k+m ≤ N) :
    k * fd (m+1) a i ≤ fd m a (i+k) - fd m a i := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k
      simp [fd, diff]
    have hm := ha.mono (i := i) (j := i+k) (m := m+1) (by omega) (by omega)
    have he : fd (m+1) a (i+k) = fd m a (i+k+1) - fd m a (i+k) := rfl
    rw [Nat.cast_succ, Nat.add_succ i k]
    linarith [ih (by omega) (by omega)]

lemma Rising.upper (ha : Rising N a) (hb : ∀ i, i ≤ N → a i ≤ 1)
    {k : ℕ} (hk : 0 < k) (h : i+k*m ≤ N) : (k : ℝ)^m * fd m a i ≤ 1 := by
  induction m generalizing i with
  | zero => simpa [fd] using hb i (by simpa using h)
  | succ m ih =>
    rw [Nat.mul_succ] at h
    have hm := Nat.mul_le_mul_right m (show 1 ≤ k from hk)
    rw [one_mul] at hm
    have ht := ha.telescoping (i := i) (m := m) hk (by omega)
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ht.trans (sub_le_self _ (ha _ _ (by omega))))
      (pow_nonneg (Nat.cast_nonneg _) m)).trans (ih (i := i+k) (by omega))

lemma congr {m i : ℕ} (he : ∀ j, i ≤ j → j ≤ i+m → a j = b j) :
    fd m a i = fd m b i := by
  induction m generalizing i with
  | zero => exact he _ le_rfl le_rfl
  | succ m ih =>
    simp only [fd, diff]
    rw [ih (i := i+1) (fun j hj hj' => he j (by omega) (by omega)),
      ih (i := i) (fun j hj hj' => he j hj (by omega))]

lemma limit {u : ℕ → ℕ → ℝ} (hl : ∀ j, i ≤ j → j ≤ i+m →
    Tendsto (fun n => u n j) atTop (𝓝 (a j))) :
    Tendsto (fun n => fd m (u n) i) atTop (𝓝 (fd m a i)) := by
  induction m generalizing i with
  | zero => exact hl _ le_rfl le_rfl
  | succ m ih =>
    exact (ih (i := i+1) fun j hj hj' => hl j (by omega) (by omega)).sub
      (ih (i := i) fun j hj hj' => hl j hj (by omega))

section Integration

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ℕ → α → ℝ}

lemma integrate (hu : ∀ j, j ≤ N → Integrable (u j) μ) (h : i+m ≤ N) :
    Integrable (fun x => fd m (fun j => u j x) i) μ ∧
    fd m (fun j => ∫ x, u j x ∂μ) i = ∫ x, fd m (fun j => u j x) i ∂μ := by
  induction m generalizing i with
  | zero => exact ⟨hu i h, rfl⟩
  | succ m ih =>
    obtain ⟨h1, e1⟩ := ih (i := i+1) (by omega)
    obtain ⟨h2, e2⟩ := ih (i := i) (by omega)
    exact ⟨h1.sub h2, by rw [fd, diff, e1, e2, ← integral_sub h1 h2]; rfl⟩

lemma Rising.integral (hu : ∀ j, j ≤ N → Integrable (u j) μ)
    (ha : ∀ᵐ x ∂μ, Rising N (fun j => u j x)) :
    Rising N (fun j => ∫ x, u j x ∂μ) := by
  intro m i h
  rw [(integrate hu h).2]
  exact integral_nonneg_of_ae (ha.mono fun x hx => hx m i h)

end Integration
end Forward

section Average
variable [IsProbabilityMeasure P]

lemma mean_pair (hB : IsStationaryBackground P B) :
    ∃ β : ℝ, 0 < β ∧ ∀ f : ℝ → ℝ, Measurable f → Integrable f volume →
      (∫ ω, pairing B f ω ∂P) = β * ∫ x, f x := by
  obtain ⟨β, hp, h⟩ := hB.2.2.1
  refine ⟨β, hp, fun f hf hi => ?_⟩
  unfold pairing
  rw [integral_integral_swap (f := fun ω x => B ω x * f x) (pair_int hB hf hi),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [integral_mul_const, hx.2]

lemma interval_event (hB : IsStationaryBackground P B) {l r : ℝ} (hl : l < r) :
    ∃ b : ℝ, 0 < b ∧ 0 < P.real {ω | b ≤ intervalMass B l r ω} := by
  obtain ⟨β, hp, h⟩ := mean_pair hB
  have he := h _ (segment_box l r).meas (segment_int l r)
  rw [pairing_segment, segment, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc, max_eq_left (sub_pos.mpr hl).le, smul_eq_mul, mul_one] at he
  let b := β * (r - l) / 2
  have hb : 0 < b := half_pos (mul_pos hp (sub_pos.mpr hl))
  refine ⟨b, hb, ?_⟩
  by_contra! hz
  have hnull : P {ω | b ≤ intervalMass B l r ω} = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hz measureReal_nonneg) |>.resolve_right
      (measure_ne_top _ _)
  have hae : intervalMass B l r ≤ᵐ[P] (fun _ => b) :=
    (ae_iff.mpr (by simpa using hnull) : ∀ᵐ ω ∂P, ¬ b ≤ intervalMass B l r ω).mono
      fun _ hx => (lt_of_not_ge hx).le
  have hm := integral_mono_of_nonneg (f := intervalMass B l r)
    (ae_of_all _ fun ω => integral_nonneg (hB.2.1 ω)) (integrable_const b) hae
  rw [he, integral_const, probReal_univ, one_smul] at hm
  unfold b at hm hb
  linarith

lemma event_exp_lower {Z : Ω → ℝ} (hi : Integrable Z P) (hn : ∀ ω, 0 ≤ Z ω)
    {E : Set Ω} (A : ℝ) (hb : (∫ ω, Z ω ∂P) ≤ A * P.real E) :
    P.real E * Real.exp (-A) ≤ ∫ ω in E, Real.exp (-Z ω) ∂P := by
  have he : Integrable (fun ω => Real.exp (-Z ω)) P :=
    Integrable.of_bound (hi.aemeasurable.neg.exp.aestronglyMeasurable) 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact neg_nonpos.mpr (hn _))
  have hs : (∫ ω in E, Z ω ∂P) ≤ A * P.real E :=
    (setIntegral_le_integral hi (ae_of_all _ hn)).trans hb
  have hi' : Integrable (fun ω => Real.exp (-A) * ((A+1) - Z ω)) (P.restrict E) :=
    ((integrable_const _).sub hi.restrict).const_mul _
  apply le_trans _ (integral_mono hi' he.restrict (fun ω => ?_))
  · rw [integral_const_mul, integral_sub (integrable_const _) hi.restrict,
      setIntegral_const, smul_eq_mul, mul_comm (P.real E)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · have h1 : A+1-Z ω ≤ Real.exp (A-Z ω) := by linarith [Real.add_one_le_exp (A-Z ω)]
    apply (mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-A)).le).trans
    rw [← Real.exp_add, neg_add_eq_sub]
    exact Real.exp_le_exp.mpr (by linarith)

end Average

namespace Forward

lemma sandwich [IsProbabilityMeasure P] {m k : ℕ} (hk : 0 < k)
    {Z : Ω → ℝ} (hi : Integrable Z P) (hn : ∀ ω, 0 ≤ Z ω)
    {E : Set Ω} (hE : MeasurableSet E) {A d : ℝ} (hb : (∫ ω, Z ω ∂P) ≤ A * P.real E)
    (hd : 0 ≤ d) {L : ℕ → Ω → ℝ}
    (hr : ∀ᵐ ω ∂P, Rising (k*m) (fun i => L i ω))
    (hl : ∀ᵐ ω ∂P, ω ∈ E → d ≤ L 1 ω - L 0 ω)
    (hu : ∀ᵐ ω ∂P, ∀ i, i ≤ k*m → L i ω ≤ Z ω)
    (hL : ∀ i, i ≤ k*m → Measurable (L i)) :
    let D := fd m (fun i => ∫ ω, Real.exp (-Z ω) * Real.exp (L i ω) ∂P) 0
    P.real E * Real.exp (-A) * d^m ≤ D ∧ (k : ℝ)^m * D ≤ 1 := by
  let W := fun i ω => Real.exp (-Z ω) * Real.exp (L i ω)
  have h1 (i : ℕ) (hi' : i ≤ k*m) : ∀ᵐ ω ∂P, W i ω ≤ 1 := by
    filter_upwards [hu] with ω hw
    unfold W
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith [hw i hi']
  have h2 (i : ℕ) (hi' : i ≤ k*m) : Integrable (W i) P := by
    apply Integrable.of_bound
      (hi.aemeasurable.neg.exp.mul (hL i hi').exp.aemeasurable).aestronglyMeasurable 1
    filter_upwards [h1 i hi'] with ω hw
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    exact hw
  have h3 : ∀ᵐ ω ∂P, Rising (k*m) (fun i => W i ω) :=
    hr.mono fun ω hw => hw.exp.scale (Real.exp_pos _).le
  have hm' : 0+m ≤ k*m := by simpa using Nat.mul_le_mul_right m (show 1 ≤ k from hk)
  constructor
  · change _ ≤ fd m (fun i => ∫ ω, W i ω ∂P) 0
    rw [(integrate h2 hm').2]
    apply (mul_le_mul_of_nonneg_right (event_exp_lower hi hn A hb) (pow_nonneg hd m)).trans
    rw [← integral_mul_const, ← integral_indicator hE]
    apply integral_mono_of_nonneg _ (integrate h2 hm').1
    · filter_upwards [hr, hl, h3] with ω hw hy hw'
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        dsimp [W]
        rw [const_mul]
        have h4 := hw.exp_lower (show m ≤ k*m by simpa using hm')
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply le_trans _ h4
        exact (one_mul (d^m)).symm.le.trans
          (mul_le_mul (Real.one_le_exp_iff.mpr (hw 0 0 (by omega)))
            (pow_le_pow_left₀ hd (hy hω) m) (pow_nonneg hd m) (Real.exp_pos _).le)
      · rw [Set.indicator_of_notMem hω]
        exact hw' _ _ hm'
    · exact ae_of_all _ fun ω => Set.indicator_nonneg (fun x _ =>
        mul_nonneg (Real.exp_pos _).le (pow_nonneg hd _)) ω
  · apply (Rising.integral h2 h3).upper _ hk (by omega)
    intro i hi'
    simpa using integral_mono_ae (h2 i hi') (integrable_const 1) (h1 i hi')

end Forward

namespace Forward

lemma Rising.sum {N : ℕ} {a b : ℕ → ℝ} (ha : Rising N a) (hb : Rising N b) :
    Rising N (fun i => a i + b i) := by
  intro m i hi
  rw [add]
  exact add_nonneg (ha _ _ hi) (hb _ _ hi)

end Forward

open Forward

/-- Iterate a simultaneous family of monotone maps on a finite parameter grid.
The second index of the iteration is the parameter, not the iteration count. -/
lemma grid_fixed {N : ℕ} {R : ℝ → ℝ} (hr : ∀ x, 0 ≤ R x)
    (hb : ∀ x, R x ≤ K) (T : ℕ → (ℝ → ℝ) → ℝ → ℝ)
    (h0 : T 0 (fun _ => 0) = fun _ => 0)
    (step : ∀ i, i ≤ N → ∀ u, Box K u → u ≤ R → Box K (T i u) ∧ T i u ≤ R)
    (mono : ∀ i, i ≤ N → ∀ u v, Box K u → Box K v → u ≤ v → T i u ≤ T i v)
    (pos : ∀ a : ℕ → ℝ → ℝ, (∀ i, i ≤ N → Box K (a i)) →
      (∀ x, Rising N (fun i => a i x)) → ∀ x, Rising N (fun i => T i (a i) x))
    (lim : ∀ i, i ≤ N → ∀ (a : ℕ → ℝ → ℝ) f, (∀ n, Box K (a n)) →
      (∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x))) →
      ∀ x, Tendsto (fun n => T i (a n) x) atTop (𝓝 (T i f x))) :
    ∃ D : ℕ → ℝ → ℝ, (∀ i, i ≤ N → Box K (D i) ∧ D i ≤ R ∧ D i = T i (D i)) ∧
      (∀ x, Rising N (fun i => D i x)) ∧ D 0 = fun _ => 0 := by
  let a := fun n i => (T i)^[n] (fun _ => 0)
  have ha (n i : ℕ) : a (n+1) i = T i (a n i) := Function.iterate_succ_apply' _ _ _
  have bd (i : ℕ) (hi : i ≤ N) (n : ℕ) : Box K (a n i) ∧ a n i ≤ R := by
    induction n with
    | zero => exact ⟨⟨measurable_const, fun _ => le_rfl, fun x => (hr x).trans (hb x)⟩, hr⟩
    | succ n ih => rw [ha]; exact step i hi _ ih.1 ih.2
  have inc (i : ℕ) (hi : i ≤ N) : Monotone (fun n => a n i) := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact (bd i hi 1).1.nn
    | succ n ih =>
      simpa only [← ha] using mono i hi _ _ (bd i hi n).1 (bd i hi (n+1)).1 ih
  have ris (n : ℕ) : ∀ x, Rising N (fun i => a n i x) := by
    induction n with
    | zero => exact fun x => Rising.const _ le_rfl
    | succ n ih =>
      intro x
      simp_rw [ha]
      exact pos (a n) (fun i hi => (bd i hi n).1) ih x
  let D := fun i x => ⨆ n, a n i x
  have ht (i : ℕ) (hi : i ≤ N) (x : ℝ) :
      Tendsto (fun n => a n i x) atTop (𝓝 (D i x)) :=
    tendsto_atTop_ciSup (fun _ _ hnm => inc i hi hnm x)
      ⟨R x, by rintro _ ⟨n,rfl⟩; exact (bd i hi n).2 x⟩
  refine ⟨D, fun i hi => ?_, fun x m j hj => ?_, ?_⟩
  · have hm := measurable_of_tendsto_metrizable (fun n => (bd i hi n).1.meas)
      (tendsto_pi_nhds.mpr (ht i hi))
    have hu (x) : D i x ≤ R x := le_of_tendsto (ht i hi x)
      (Eventually.of_forall fun n => (bd i hi n).2 x)
    refine ⟨⟨hm, fun x => ge_of_tendsto (ht i hi x)
      (Eventually.of_forall fun n => (bd i hi n).1.nn x), fun x => (hu x).trans (hb x)⟩, hu, ?_⟩
    funext x
    have ht' : Tendsto (fun n => T i (a n i) x) atTop (𝓝 (D i x)) := by
      simp_rw [← ha]
      exact (ht i hi x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique ht' (lim i hi _ _ (fun n => (bd i hi n).1) (ht i hi) x)
  · exact ge_of_tendsto (Forward.limit (u := fun n i => a n i x)
      (fun i _ hi => ht i (hi.trans hj) x)) (Eventually.of_forall fun n => ris n x m j hj)

  · funext x
    exact tendsto_nhds_unique (ht 0 (Nat.zero_le _) x) (tendsto_const_nhds.congr
      (fun n => (congrFun (Function.iterate_fixed h0 n) x).symm))

lemma future_rising {N : ℕ} {a : ℕ → ℝ → ℝ} (hh : IsCurve h)
    (hb : ∀ i, i ≤ N → Box K (a i)) (hr : ∀ x, Rising N (fun i => a i x)) (x : ℝ) :
    Rising N (fun i => future h (a i) x) :=
  Rising.integral (fun i hi => future_int hh (hb i hi) x)
    (ae_of_all _ fun r => (hr (x+r)).scale (hh.nn r))

lemma future_sub {J : ℝ} (hh : IsCurve h) (hu : Box K u) (hv : Box J v) (x : ℝ) :
    future h (fun y => u y - v y) x = future h u x - future h v x := by
  unfold future
  simp_rw [mul_sub]
  exact integral_sub (future_int hh hu x) (future_int hh hv x)

def increment (h u c b : ℝ → ℝ) (m i : ℕ) (D : ℝ → ℝ) (x : ℝ) :=
  Real.exp (-future h u x) *
    (c x * (Real.exp (future h D x) - 1) +
      (m : ℝ)⁻¹ * i * (b x * Real.exp (future h D x)))

lemma increment_eq (h u c b : ℝ → ℝ) (m i : ℕ) (D : ℝ → ℝ) (x : ℝ) :
    increment h u c b m i D x + c x * Real.exp (-future h u x) =
      (c x + (m : ℝ)⁻¹ * i * b x) * Real.exp (-(future h u x - future h D x)) := by
  rw [show -(future h u x - future h D x) = -future h u x + future h D x by ring,
    Real.exp_add]
  unfold increment; ring

lemma increment_grid {c b R p : ℝ → ℝ} {k m : ℕ} (hh : IsCurve h)
    (hu : Box K u) (hc : Box 1 c) (hb : Box 1 b) (hr : Box K R)
    (hp : Box K p) (he : ∀ x, u x = R x + p x)
    (hs : ∀ x, c x + b x ≤ 1)
    (hbase : ∀ x, 0 < c x + b x → R x = 1 - c x * Real.exp (-future h u x))
    (hk : ∀ x, 0 < b x → (k : ℝ) ≤ Real.exp (future h p x)) (hm : 0 < m) :
    ∃ D : ℕ → ℝ → ℝ,
      (∀ i, i ≤ k*m → Box K (D i) ∧ D i ≤ R ∧ D i = increment h u c b m i (D i)) ∧
      (∀ x, Rising (k*m) (fun i => D i x)) ∧ D 0 = fun _ => 0 := by
  apply grid_fixed hr.nn hr.ub
  · ext x; simp [increment, future]
  · intro i hi D hd hle
    have hn (x) : 0 ≤ increment h u c b m i D x := by
      have h1 := hc.nn x
      have h2 := hb.nn x
      have h3 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (future_nn hh hd.nn x))
      unfold increment
      positivity
    have hupp (x) : increment h u c b m i D x ≤ R x := by
      by_cases hx : 0 < c x + b x
      · rw [hbase x hx, le_sub_iff_add_le, increment_eq]
        have hD : Box K (fun y => u y - D y) :=
          ⟨hu.meas.sub hd.meas, fun y => sub_nonneg.mpr
            ((hle y).trans (by rw [he y]; exact le_add_of_nonneg_right (hp.nn y))),
            fun y => (sub_le_self _ (hd.nn y)).trans (hu.ub y)⟩
        have hmin := future_mono hh hp hD (fun y => by
          change p y ≤ u y - D y; rw [he y]; linarith [hle y]) x
        rw [future_sub hh hu hd] at hmin
        have h1 : (m : ℝ)⁻¹ * i ≤ k := by
          rw [inv_mul_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm]
          exact_mod_cast hi
        have h2 : c x + (m : ℝ)⁻¹ * i * b x ≤ Real.exp (future h p x) := by
          have h3 := Real.one_le_exp_iff.mpr (future_nn hh hp.nn x)
          have h4 : (m : ℝ)⁻¹ * i * b x ≤ Real.exp (future h p x) * b x := by
            rcases (hb.nn x).eq_or_lt with h0 | hpos
            · simp [← h0]
            · exact mul_le_mul_of_nonneg_right (h1.trans (hk x hpos)) hpos.le
          nlinarith [mul_le_mul_of_nonneg_left (hs x) (Real.exp_pos (future h p x)).le,
            mul_le_mul_of_nonneg_right h3 (hc.nn x)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact h2.trans (Real.exp_le_exp.mpr hmin)
      · have h0 : c x = 0 := by linarith [hc.nn x, hb.nn x]
        have h1 : b x = 0 := by linarith [hc.nn x, hb.nn x]
        simpa [increment, h0, h1] using hr.nn x
    refine ⟨⟨?_, hn, fun x => (hupp x).trans (hr.ub x)⟩, hupp⟩
    have hd' := (future_meas hh hd.meas).exp
    exact (future_meas hh hu.meas).neg.exp.mul
      ((hc.meas.mul (hd'.sub measurable_const)).add
        (measurable_const.mul (hb.meas.mul hd')))
  · intro i hi D E hd hE hle x
    apply le_of_add_le_add_right (a := c x * Real.exp (-future h u x))
    rw [increment_eq, increment_eq]
    have h1 := hc.nn x
    have h2 := hb.nn x
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (neg_le_neg (sub_le_sub_left (future_mono hh hd hE hle x) _))
  · intro a ha hr' x
    have hf := future_rising hh ha hr' x
    exact (((hf.exp_sub 1 le_rfl).scale (hc.nn x)).sum
      (((Rising.index _).scale (inv_nonneg.mpr (Nat.cast_nonneg m))).mul
        (hf.exp.scale (hb.nn x)))).scale (Real.exp_pos _).le
  · intro i _ a f ha hl x
    have ht := (future_lim hh ha hl x).rexp
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (ht.sub tendsto_const_nhds)).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)))

lemma increment_lower {c b D : ℝ → ℝ} {m : ℕ} {H : ℝ}
    (hh : IsCurve h) (hc : Box 1 c) (hb : Box 1 b) (hd : Box K D)
    (he : D = increment h u c b m 1 D)
    (hu : ∀ x, 0 < b x → future h u x ≤ H) (x : ℝ) :
    ((m : ℝ)⁻¹ * Real.exp (-H)) * b x ≤ D x := by
  rcases (hb.nn x).eq_or_lt with h0 | hx
  · rw [← h0, mul_zero]; exact hd.nn _
  calc
    _ = Real.exp (-H) * ((m : ℝ)⁻¹ * b x) := by ring
    _ ≤ Real.exp (-future h u x) * ((m : ℝ)⁻¹ * b x) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hu x hx))) (by positivity)
    _ ≤ increment h u c b m 1 D x := by
      unfold increment
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h1 := Real.one_le_exp_iff.mpr (future_nn hh hd.nn x)
      rw [Nat.cast_one, mul_one]
      exact le_add_of_nonneg_of_le (mul_nonneg (hc.nn _) (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hx.le h1) (by positivity))
    _ = D x := (congrFun he x).symm

section GridAverage
variable [IsProbabilityMeasure P]

lemma pair_mono_ae (hB : IsStationaryBackground P B)
    (hu : Measurable u) (hi : Integrable u volume) (hv : Measurable v)
    (hj : Integrable v volume) (hle : u ≤ v) :
    pairing B u ≤ᵐ[P] pairing B v := by
  filter_upwards [pair_ae hB hu hi, pair_ae hB hv hj] with ω hw hw'
  exact integral_mono hw hw' fun x => mul_le_mul_of_nonneg_left (hle x) (hB.2.1 ω x)

lemma pairing_linear_bound (hB : IsStationaryBackground P B) {l r d : ℝ}
    (hu : Measurable u) (hi : Integrable u volume)
    (hle : ∀ x, d * segment l r x ≤ u x) :
    ∀ᵐ ω ∂P, d * intervalMass B l r ω ≤ pairing B u ω := by
  filter_upwards [pair_mono_ae hB (measurable_const.mul (segment_box l r).meas)
    ((segment_int l r).const_mul d) hu hi hle] with ω hw
  rw [← pairing_segment]
  convert hw using 1
  unfold pairing
  simp only [Pi.mul_apply, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)

lemma pairing_sub (hB : IsStationaryBackground P B)
    (hu : Measurable u) (hi : Integrable u volume)
    (hv : Measurable v) (hj : Integrable v volume) :
    ∀ᵐ ω ∂P, pairing B (fun x => u x - v x) ω = pairing B u ω - pairing B v ω := by
  filter_upwards [pair_ae hB hu hi, pair_ae hB hv hj] with ω hw hw'
  unfold pairing
  simp_rw [mul_sub]
  exact integral_sub hw hw'

lemma grid_average (hB : IsStationaryBackground P B) {m k : ℕ}
    (hm : 0 < m) (hk : 0 < k)
    {l r b A d : ℝ} (hd : 0 ≤ d) (hu : Box K u) (hi : Integrable u volume)
    (hmean : (∫ ω, pairing B u ω ∂P) ≤ A * P.real {ω | b ≤ intervalMass B l r ω})
    {D : ℕ → ℝ → ℝ} (hb : ∀ i, i ≤ k*m → Box K (D i) ∧ D i ≤ u)
    (hr : ∀ x, Rising (k*m) (fun i => D i x))
    (h0 : D 0 = fun _ => 0) (h1 : ∀ x, d * segment l r x ≤ D 1 x) (hbp : 0 ≤ b) :
    let V := fd m (fun i => ∫ ω, weight B (fun x => u x - D i x) ω ∂P) 0
    P.real {ω | b ≤ intervalMass B l r ω} * Real.exp (-A) * (d*b)^m ≤ V ∧
      (k : ℝ)^m * V ≤ 1 := by
  have hkm := Nat.mul_pos hk hm
  have hj (i : ℕ) (h : i ≤ k*m) : Integrable (D i) volume := by
    obtain ⟨hf, hv⟩ := hb i h
    exact hi.mono' hf.meas.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf.nn x)]; exact hv x)
  let L := fun i => pairing B (D i)
  have e : fd m (fun i => ∫ ω, weight B (fun x => u x - D i x) ω ∂P) 0 =
      fd m (fun i => ∫ ω, Real.exp (-pairing B u ω) * Real.exp (L i ω) ∂P) 0 := by
    apply Forward.congr
    intro i _ hi'
    have hle : i ≤ k*m := hi'.trans (by simpa using Nat.mul_le_mul_right m (show 1 ≤ k from hk))
    apply integral_congr_ae
    filter_upwards [pairing_sub hB hu.meas hi (hb i hle).1.meas (hj i hle)] with ω hω
    change Real.exp (-pairing B _ ω) = _
    rw [hω, ← Real.exp_add, neg_sub, neg_add_eq_sub]
  dsimp only
  rw [e]
  have hmeas : Measurable (intervalMass B l r) := by
    rw [← pairing_segment]; exact pair_meas hB (segment_box _ _).meas
  have hnn (ω) : 0 ≤ pairing B u ω := integral_nonneg fun x => mul_nonneg (hB.2.1 ω x) (hu.nn x)
  apply Forward.sandwich hk (show Integrable (pairing B u) P from
    (pair_int hB hu.meas hi).integral_prod_left) hnn
    (measurableSet_le measurable_const hmeas) hmean (mul_nonneg hd hbp)
  · have hr' : ∀ᵐ ω ∂P, ∀ i, i ≤ k*m → Integrable (fun x => B ω x * D i x) volume := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases h : i ≤ k*m
      · exact (pair_ae hB (hb i h).1.meas (hj i h)).mono fun _ hw _ => hw
      · exact ae_of_all _ fun _ hi' => (h hi').elim
    filter_upwards [hr'] with ω hw
    exact Rising.integral hw (ae_of_all _ fun x => (hr x).scale (hB.2.1 ω x))
  · filter_upwards [pairing_linear_bound hB (hb 1 hkm).1.meas (hj 1 hkm) h1] with ω hw
    intro hω
    have hz : L 0 ω = 0 := by simp [L, h0, pairing]
    rw [hz, sub_zero]
    exact (mul_le_mul_of_nonneg_left hω hd).trans hw
  · apply ae_all_iff.mpr
    intro i
    by_cases h : i ≤ k*m
    · exact (pair_mono_ae hB (hb i h).1.meas (hj i h) hu.meas hi (hb i h).2).mono
        fun _ hw _ => hw
    · exact ae_of_all _ fun _ hi' => (h hi').elim
  · exact fun i h => pair_meas hB (hb i h).1.meas

end GridAverage

def before (T x : ℝ) : ℝ := if x ≤ -T then 1 else 0

lemma before_box (T : ℝ) : Box 1 (before T) := by
  refine ⟨measurable_const.piecewise measurableSet_Iic measurable_const, ?_, ?_⟩ <;>
    intro x <;> unfold before <;> split <;> simp

def joinPast (h p c v : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then update h c v x else p x

structure Past (h p c v : ℝ → ℝ) : Prop where
  box : ∃ K, Box K v
  int : Integrable v volume
  eqn : v = joinPast h p c v

variable {p c : ℝ → ℝ} {T : ℝ}

lemma past_bound (hh : IsCurve h) (hp : Box K p) (hv : Box K v) (x : ℝ) :
    joinPast h p (before T) v x ≤
      (segment (-T) 0 x + p x) + future h v x := by
  have h1 := future_nn hh hv.nn x
  have h2 := (segment_box (-T) 0).nn x
  have h3 := hp.nn x
  unfold joinPast
  split
  · rename_i hx
    unfold update before
    split
    · linarith [Real.add_one_le_exp (-future h v x)]
    · rename_i hlt
      have hs : segment (-T) 0 x = 1 := by simp [segment, hx, lt_of_not_ge hlt]
      linarith
  · linarith

lemma baseline (hh : IsCurve h) (ht : 0 < T) (hp : Box K p) (hi : Integrable p volume)
    (hk : 1 ≤ K) : ∃ u, Box K u ∧ Integrable u volume ∧ u = joinPast h p (before T) u ∧
      (∫ x, u x) ≤ (T + ∫ x, p x) / (1-area h) := by
  let q := fun x => segment (-T) 0 x + p x
  let c := before T
  have hc := before_box T
  have hq : Integrable q volume := (segment_int _ _).add hi
  have qn (x) : 0 ≤ q x := add_nonneg ((segment_box _ _).nn x) (hp.nn x)
  have step {v} (hv : Box K v) : Box K (joinPast h p c v) := by
    refine ⟨(measurable_const.sub (hc.meas.mul (future_meas hh hv.meas).neg.exp)).piecewise
      measurableSet_Iic hp.meas, ?_, ?_⟩
    · intro x
      unfold joinPast
      split
      · exact sub_nonneg.mpr (product_le_unit (hc.ub x) (Real.exp_pos _).le
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hv.nn x))))
      · exact hp.nn x
    · intro x
      unfold joinPast
      split
      · exact (sub_le_self _ (mul_nonneg (hc.nn x) (Real.exp_pos _).le)).trans hk
      · exact hp.ub x
  have hm {u v} (hu : Box K u) (hv : Box K v) (hl : u ≤ v) :
      joinPast h p c u ≤ joinPast h p c v := by
    intro x
    unfold joinPast
    split
    · exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (future_mono hh hu hv hl x))) (hc.nn _)) _
    · exact le_rfl
  have hl {a : ℕ → ℝ → ℝ} {v} (ha : ∀ n, Box K (a n))
      (he : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (v x))) (x : ℝ) :
      Tendsto (fun n => joinPast h p c (a n) x) atTop (𝓝 (joinPast h p c v x)) := by
    by_cases hx : x ≤ 0
    · simp only [joinPast, ite_eq_left hx, update]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (future_lim hh ha he x).neg.rexp)
    · simp only [joinPast, ite_eq_right hx]; exact tendsto_const_nhds
  obtain ⟨u, hu, hj, he⟩ := inc_solution hh (zero_le_one.trans hk) hq qn _ step hm
    (past_bound hh hp) hl
  refine ⟨u, hu, hj, he, (le_div_iff₀ (sub_pos.mpr hh.subcrit)).mpr ?_⟩
  have hm' : (∫ x, u x) ≤ ∫ x, q x + future h u x := by
    apply integral_mono hj (hq.add (future_mass hh hu.meas hj).1)
    intro x
    exact (congrFun he x).le.trans (past_bound hh hp hu x)
  rw [integral_add hq (future_mass hh hu.meas hj).1, (future_mass hh hu.meas hj).2] at hm'
  have eq : (∫ x, q x) = T + ∫ x, p x := by
    unfold q
    rw [integral_add (segment_int _ _) hi, segment, integral_indicator measurableSet_Ioc,
      setIntegral_const, Real.volume_real_Ioc, smul_eq_mul, mul_one, zero_sub, neg_neg,
      max_eq_left ht.le]
  rw [eq] at hm'
  linarith

lemma past_split (hp : ∀ x, x ≤ 0 → p x = 0)
    (hu : Box K u) (he : u = joinPast h p (before T) u) :
    ∃ R, Box K R ∧ (∀ x, u x = R x + p x) ∧ (∀ x, R x ≤ 1) ∧
      (∀ x, 0 < x → R x = 0) ∧
      ∀ x, x ≤ 0 → R x = 1 - before T x * Real.exp (-future h u x) := by
  let R := (Set.Iic (0 : ℝ)).indicator u
  have hR (x : ℝ) (hx : x ≤ 0) : R x = u x := Set.indicator_of_mem (show x ∈ Set.Iic (0 : ℝ) from hx) u
  have h0 (x : ℝ) (hx : 0 < x) : R x = 0 := Set.indicator_of_notMem (show x ∉ Set.Iic (0 : ℝ) from not_le.mpr hx) u
  have h1 (x : ℝ) (hx : x ≤ 0) : R x = 1 - before T x * Real.exp (-future h u x) := by
    rw [hR x hx]
    exact (congrFun he x).trans (ite_eq_left hx)
  refine ⟨R, ⟨hu.meas.indicator measurableSet_Iic, Set.indicator_nonneg (fun x _ => hu.nn x),
    fun x => ?_⟩, fun x => ?_, fun x => ?_, h0, h1⟩
  · rcases le_or_gt x 0 with h | h
    · rw [hR x h]; exact hu.ub x
    · rw [h0 x h]; exact (hu.nn x).trans (hu.ub x)
  · rcases le_or_gt x 0 with h | h
    · rw [hR x h, hp x h, add_zero]
    · rw [h0 x h, zero_add]; exact (congrFun he x).trans (ite_eq_right h.not_ge)
  · rcases le_or_gt x 0 with h | h
    · rw [h1 x h]
      exact sub_le_self _ (mul_nonneg ((before_box _).nn _) (Real.exp_pos _).le)
    · rw [h0 x h]; exact zero_le_one

def pastTest (T l r : ℝ) (m i : ℕ) (x : ℝ) :=
  before T x + (m : ℝ)⁻¹ * i * segment l r x

lemma grid_past {D R : ℝ → ℝ} {l r : ℝ} {m i : ℕ} (hh : IsCurve h)
    (hu : Box K u) (hj : Integrable u volume) (he : u = joinPast h p (before T) u)
    (hr : ∀ x, 0 < x → R x = 0)
    (hd : Box K D) (hle : D ≤ R) (hle' : D ≤ u)
    (hd' : D = increment h u (before T) (segment l r) m i D) :
    Past h p (pastTest T l r m i) (fun x => u x - D x) := by
  have hi : Integrable D volume := hj.mono' hd.meas.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hd.nn _)]; exact hle' x)
  refine ⟨⟨K, hu.meas.sub hd.meas, fun x => sub_nonneg.mpr (hle' x),
    fun x => (sub_le_self _ (hd.nn x)).trans (hu.ub x)⟩, hj.sub hi, ?_⟩
  funext x
  have e := congrFun he x
  by_cases hx : x ≤ 0
  · simp only [joinPast, ite_eq_left hx, update] at e ⊢
    rw [future_sub hh hu hd, pastTest]
    have e' := increment_eq h u (before T) (segment l r) m i D x
    linarith [congrFun hd' x]
  · have hz := le_antisymm ((hle x).trans_eq (hr x (lt_of_not_ge hx))) (hd.nn x)
    simp only [joinPast, ite_eq_right hx, hz, sub_zero] at e ⊢
    exact e

lemma pulse_grid [IsProbabilityMeasure P] (hB : IsStationaryBackground P B) (hh : IsCurve h)
    {l r : ℝ} (hl : -T ≤ l) (hr : r ≤ 0) (ht : 0 < T)
    {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hp : Box K p) (hk' : 1 ≤ K) (hi : Integrable p volume)
    (h0 : ∀ x, x ≤ 0 → p x = 0)
    (hlo : ∀ x, x ∈ Set.Ioc l r → (k : ℝ) ≤ Real.exp (future h p x))
    {H : ℝ} (hhi : ∀ x, x ∈ Set.Ioc l r → future h p x ≤ H)
    {b A : ℝ} (hb : 0 < b)
    (hmean : ∀ v, Measurable v → Integrable v volume →
      (∫ x, v x) ≤ (T + ∫ x, p x) / (1-area h) →
      (∫ ω, pairing B v ω ∂P) ≤ A * P.real {ω | b ≤ intervalMass B l r ω}) :
    ∃ V : ℕ → ℝ → ℝ, (∀ i, i ≤ m → Past h p (pastTest T l r m i) (V i)) ∧
      let F := fd m (fun i => ∫ ω, weight B (V i) ω ∂P) 0
      P.real {ω | b ≤ intervalMass B l r ω} * Real.exp (-A) *
        ((m : ℝ)⁻¹ * Real.exp (-(area h + H)) * b)^m ≤ F ∧ (k : ℝ)^m * F ≤ 1 := by
  obtain ⟨u, hu, hj, he, hi'⟩ := baseline hh ht hp hi hk'
  obtain ⟨R, hR, hsplit, hR1, hR0, hR'⟩ := past_split h0 hu he
  have hmem (x : ℝ) (hx : 0 < segment l r x) : x ∈ Set.Ioc l r := by
    by_contra hn
    simp [segment, hn] at hx
  have hs (x) : before T x + segment l r x ≤ 1 := by
    by_cases hx : x ∈ Set.Ioc l r
    · simp [before, segment, hx, (hl.trans_lt hx.1).not_ge]
    · simpa [segment, hx] using (before_box T).ub x
  have hbase (x) (hx : 0 < before T x + segment l r x) :
      R x = 1 - before T x * Real.exp (-future h u x) := by
    apply hR'
    by_contra hn
    have hn' : ¬ x ≤ -T := by linarith
    have hmem' : x ∉ Set.Ioc l r := fun hx => hn (hx.2.trans hr)
    simp [segment, before, hn', hmem'] at hx
  obtain ⟨D, hD, hris, hzero⟩ := increment_grid hh hu (before_box T) (segment_box l r) hR hp
    hsplit hs hbase (fun x hx => hlo x (hmem x hx)) hm
  have hle : R ≤ u := fun x => (le_add_of_nonneg_right (hp.nn x)).trans_eq (hsplit x).symm
  have hupper (x) (hx : 0 < segment l r x) : future h u x ≤ area h + H := by
    have hs' : (fun y => u y - p y) = R := by ext y; rw [hsplit y, add_sub_cancel_right]
    have eq := future_sub hh hu hp x
    rw [hs'] at eq
    have hR'' : Box 1 R := ⟨hR.meas, hR.nn, hR1⟩
    linarith [future_bound hh hR'' x, hhi x (hmem x hx)]
  have h1 := hD 1 (Nat.mul_pos hk hm)
  have hlow := increment_lower hh (before_box T) (segment_box l r) h1.1 h1.2.2 hupper
  refine ⟨fun i x => u x - D i x, fun i hi => ?_, ?_⟩
  · obtain ⟨hd, hd', he'⟩ := hD i (hi.trans (by simpa using Nat.mul_le_mul_right m (show 1 ≤ k from hk)))
    exact grid_past hh hu hj he hR0 hd hd' (hd'.trans hle) he'
  · exact grid_average hB hm hk (by positivity) hu hj (hmean u hu.meas hj hi')
      (fun i hi => ⟨(hD i hi).1, (hD i hi).2.1.trans hle⟩) hris hzero hlow hb.le
section Ratios

/-- The two estimates on a shared difference, with pulse masses indexed by n. -/
def PulseComparison (h g : ℝ → ℝ) (a b : ℕ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ, 0 < m →
    ∃ p d : ℝ, 0 < p ∧ 0 < d ∧ ∀ᶠ n in atTop,
      ∃ (k : ℕ) (D : ℝ),
        Real.exp ((g t - ε) * b n) ≤ 2 * k ∧
        p * Real.exp (-(C * a n)) * (d * Real.exp (-((h t + ε) * a n))) ^ m ≤ D ∧
        (k : ℝ) ^ m * D ≤ 1

lemma pulse_log {A B C d p D : ℝ} {k m : ℕ} (hp : 0 < p) (hd : 0 < d)
    (hk : Real.exp B ≤ 2 * k)
    (hl : p * Real.exp (-C) * (d * Real.exp (-A)) ^ m ≤ D)
    (hu : (k : ℝ) ^ m * D ≤ 1) :
    m * (B-A) ≤ C + (m * Real.log 2 - Real.log p - m * Real.log d) := by
  have hp' : 0 < (k : ℝ) := by linarith [Real.exp_pos B]
  have hk' := Real.log_le_log (Real.exp_pos _) hk
  rw [Real.log_exp, Real.log_mul (by norm_num) hp'.ne'] at hk'
  have he := (mul_le_mul_of_nonneg_left hl (pow_nonneg hp'.le m)).trans hu
  have ht := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at ht
  linarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℝ) m)]

variable {a b : ℕ → ℝ}

lemma PulseComparison.eventual (hc : PulseComparison h g a b) (ha : Tendsto a atTop atTop)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ n in atTop, (g t - ε) * b n ≤ (h t + 2*ε) * a n := by
  obtain ⟨C, hC⟩ := hc t ht ε he
  obtain ⟨m, hm⟩ := exists_nat_gt (max 0 (C/ε))
  have hm0 := (le_max_left _ _).trans_lt hm
  have hε := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hm)
  obtain ⟨p, d, hp, hd, hl⟩ := hC m (by exact_mod_cast hm0)
  let R := m * Real.log 2 - Real.log p - m * Real.log d
  filter_upwards [hl, ha.eventually (eventually_ge_atTop (R / (m * ε - C)))] with n h1 h2
  obtain ⟨k, D, hk, hL, hU⟩ := h1
  have hw := (div_le_iff₀ (sub_pos.mpr hε)).mp h2
  unfold R at hw
  apply le_of_mul_le_mul_left _ hm0
  linarith [pulse_log hp hd hk hL hU]

lemma pulse_cross (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ g x)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (h1 : PulseComparison h g a b) (h2 : PulseComparison g h b a)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) : g t * h s ≤ h t * g s := by
  by_cases ht' : 0 < g t
  · have hlim (ε : ℝ) (he : 0 < ε) (he' : ε < g t) :
        (g t - ε) * (h s - ε) ≤ (h t + 2*ε) * (g s + 2*ε) := by
      obtain ⟨n, hu, hv, hn⟩ := ((h1.eventual ha ht he).and
        ((h2.eventual hb hs he).and (ha.eventually (eventually_gt_atTop 0)))).exists
      have hm := mul_le_mul_of_nonneg_left hv (sub_pos.mpr he').le
      have hm' := mul_le_mul_of_nonneg_right hu
        (add_nonneg (hg s) (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) he.le))
      apply le_of_mul_le_mul_right _ hn
      linarith
    have hc : Continuous (fun ε => (g t - ε) * (h s - ε)) := by fun_prop
    have hd : Continuous (fun ε => (h t + 2*ε) * (g s + 2*ε)) := by fun_prop
    have hl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (g t - ε) * (h s - ε) ≤ (h t + 2*ε) * (g s + 2*ε) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')]
        with ε hε hε' using hlim ε hε hε'
    simpa using le_of_tendsto_of_tendsto (hc.continuousWithinAt (x := 0))
      (hd.continuousWithinAt (x := 0)) hl
  · rw [le_antisymm (le_of_not_gt ht') (hg _), zero_mul]
    exact mul_nonneg (hh _) (hg _)

lemma proportional_of_comparisons (hh : ∀ x, 0 ≤ h x) (hg : ∀ x, 0 ≤ g x)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (h1 : PulseComparison h g a b) (h2 : PulseComparison g h b a)
    (hne : ∃ t : ℝ, 0 < t ∧ 0 < h t) (gne : ∃ t : ℝ, 0 < t ∧ 0 < g t) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 < t → g t = p * h t := by
  obtain ⟨s, hs, hsp⟩ := hne
  obtain ⟨t, ht, htp⟩ := gne
  have hp := (mul_pos htp hsp).trans_le (pulse_cross hh hg ha hb h1 h2 ht hs)
  have hsg : 0 < g s := pos_of_mul_pos_right hp (hh _)
  refine ⟨g s / h s, div_pos hsg hsp, fun x hx => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hsp.ne', mul_comm (g s)]
  exact le_antisymm (pulse_cross hh hg ha hb h1 h2 hx hs)
    (pulse_cross hg hh hb ha h2 h1 hx hs)
end Ratios

def ShortPulses (a : ℕ → ℝ → ℝ) : Prop :=
  (∀ n, (∃ K, 1 ≤ K ∧ Box K (a n)) ∧ Integrable (a n) volume ∧
    ∀ x, x ≤ 0 → a n x = 0) ∧
  (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, δ < x → a n x = 0) ∧
  Tendsto (fun n => ∫ x, a n x) atTop atTop

def MatchedPulses (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (a : ℕ → ℝ → ℝ)
    (P' : Measure Ω') (B' : Ω' → ℝ → ℝ) (g : ℝ → ℝ) (b : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (T l r : ℝ), 0 < T → -T ≤ l → l < r → r ≤ 0 →
    ∀ m i : ℕ, 0 < m → i ≤ m → ∀ u v,
    Past h (a n) (pastTest T l r m i) u → Past g (b n) (pastTest T l r m i) v →
    (∫ ω, weight B u ω ∂P) = ∫ ω, weight B' v ω ∂P'

lemma future_translate (hh : IsCurve h) (p : ℝ → ℝ) (x : ℝ) :
    future h p x = ∫ y, h (y-x) * p y := by
  have he : (Set.Ioi (0 : ℝ)).indicator (fun r => h r * p (x+r)) =
      fun r => h r * p (x+r) := by
    ext r
    by_cases hr : 0 < r
    · simp [hr]
    · simp [hr, hh.2.2.1 r (le_of_not_gt hr)]
  rw [future, ← integral_indicator measurableSet_Ioi, he,
    ← integral_add_left_eq_self (fun y => h (y-x) * p y) x]
  simp

lemma pulse_local (hh : IsCurve h) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, x ∈ Set.Ioc (-(t+δ)) (-t) → 0 < y → y ≤ δ →
      h t - ε ≤ h (y-x) ∧ h (y-x) ≤ h t + ε := by
  have hc : ContinuousAt h t := hh.2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds ht)
  obtain ⟨d, hd, hd'⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨d/3, by positivity, fun x y hx hy hy' => ?_⟩
  obtain ⟨h1, h2⟩ := hx
  have h3 : dist (y-x) t < d := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have h4 := hd' h3
  rw [Real.dist_eq, abs_lt] at h4
  constructor <;> linarith

lemma pulse_integral_bounds (hh : IsCurve h) (hp : Box K p) (hi : Integrable p volume)
    {x L U : ℝ} (hle : ∀ y, 0 < p y → L ≤ h (y-x) ∧ h (y-x) ≤ U) :
    L * (∫ y, p y) ≤ future h p x ∧ future h p x ≤ U * (∫ y, p y) := by
  rw [future_translate hh, ← integral_const_mul, ← integral_const_mul]
  have hj : Integrable (fun y => h (y-x) * p y) volume := by
    apply (show Integrable (fun y => h (y-x)) volume by simpa [sub_eq_add_neg] using hh.int.comp_add_right (-x)).mul_bdd (c := K) hp.meas.aestronglyMeasurable
    exact ae_of_all _ fun y => by simpa [Real.norm_eq_abs, abs_of_nonneg (hp.nn y)] using hp.ub y
  constructor
  · refine integral_mono (hi.const_mul L) hj fun y => ?_
    rcases (hp.nn y).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_right (hle y hpos).1 hpos.le
  · refine integral_mono hj (hi.const_mul U) fun y => ?_
    rcases (hp.nn y).eq_or_lt with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_right (hle y hpos).2 hpos.le

variable {a b : ℕ → ℝ → ℝ}

lemma ShortPulses.local_bound (ha : ShortPulses a) (hh : IsCurve h)
    {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ x ∈ Set.Ioc (-(t+δ)) (-t),
      (h t - ε) * (∫ y, a n y) ≤ future h (a n) x ∧
      future h (a n) x ≤ (h t + ε) * (∫ y, a n y) := by
  obtain ⟨δ, hd, hl⟩ := pulse_local hh ht he
  refine ⟨δ, hd, ?_⟩
  filter_upwards [ha.2.1 δ hd] with n hn
  intro x hx
  obtain ⟨⟨K, _, hp⟩, hi, h0⟩ := ha.1 n
  apply pulse_integral_bounds hh hp hi
  intro y hy
  exact hl x y hx (lt_of_not_ge fun h => hy.ne' (h0 y h)) (le_of_not_gt fun h => hy.ne' (hn y h))

lemma grid_size (L : ℝ) : ∃ k : ℕ, 0 < k ∧ Real.exp L ≤ 2 * k ∧
    ∀ x : ℝ, 0 ≤ x → L ≤ x → (k : ℝ) ≤ Real.exp x := by
  let Y := Real.exp (max 0 L)
  have h1 : 1 ≤ Y := Real.one_le_exp_iff.mpr (le_max_left _ _)
  have hk := Nat.floor_pos.mpr h1
  refine ⟨⌊Y⌋₊, hk, ?_, fun x hx hl => (Nat.floor_le (zero_le_one.trans h1)).trans
    (Real.exp_le_exp.mpr (max_le hx hl))⟩
  have h2 : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hk
  have h3 : Real.exp L ≤ Y := Real.exp_le_exp.mpr (le_max_right _ _)
  linarith [Nat.lt_floor_add_one Y]

lemma pulse_rates [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) {l r : ℝ} (ht : 0 < T) (hl : -T ≤ l) (hlr : l < r) (hr : r ≤ 0) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → ∃ q d : ℝ, 0 < q ∧ 0 < d ∧
      ∀ p : ℝ → ℝ, (∃ K, 1 ≤ K ∧ Box K p) → Integrable p volume →
      (∀ x, x ≤ 0 → p x = 0) → 1 ≤ (∫ x, p x) →
      ∀ L U : ℝ, (∀ x ∈ Set.Ioc l r, L ≤ future h p x ∧ future h p x ≤ U) →
      ∃ (V : ℕ → ℝ → ℝ) (k : ℕ),
        (∀ i, i ≤ m → Past h p (pastTest T l r m i) (V i)) ∧
        Real.exp L ≤ 2 * k ∧
        let F := fd m (fun i => ∫ ω, weight B (V i) ω ∂P) 0
        q * Real.exp (-(C * ∫ x, p x)) * (d * Real.exp (-U))^m ≤ F ∧ (k : ℝ)^m * F ≤ 1 := by
  obtain ⟨β, hβ, hmean⟩ := mean_pair hB
  obtain ⟨b, hb, hq⟩ := interval_event hB hlr
  let q := P.real {ω | b ≤ intervalMass B l r ω}
  let C := β * (T+1) / (1-area h) / q
  refine ⟨C, fun m hm => ⟨q, (m : ℝ)⁻¹ * Real.exp (-area h) * b, hq, by positivity, ?_⟩⟩
  rintro p ⟨K, hk', hp⟩ hi h0 ha L U hu
  obtain ⟨k, hk, hlo, hlo'⟩ := grid_size L
  have hm' (v) (hv : Measurable v) (hj : Integrable v volume)
      (hb : (∫ x, v x) ≤ (T + ∫ x, p x) / (1-area h)) :
      (∫ ω, pairing B v ω ∂P) ≤ C * (∫ x, p x) * q := by
    have hn := sub_pos.mpr hh.subcrit
    rw [hmean v hv hj, mul_right_comm C, show C * q = β * (T+1) / (1-area h)
      from div_mul_cancel₀ _ hq.ne']
    apply (mul_le_mul_of_nonneg_left hb hβ.le).trans
    rw [← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha ht.le) hβ.le]
  obtain ⟨V, hv, h1, h2⟩ := pulse_grid hB hh hl hr ht hm hk hp hk' hi h0
    (fun x hx => hlo' _ (future_nn hh hp.nn x) (hu x hx).1) (fun x hx => (hu x hx).2) hb hm'
  refine ⟨V, k, hv, hlo, ?_, h2⟩
  rw [show (m : ℝ)⁻¹ * Real.exp (-area h) * b * Real.exp (-U) =
      (m : ℝ)⁻¹ * Real.exp (-(area h + U)) * b by rw [neg_add, Real.exp_add]; ring]
  exact h1

lemma MatchedPulses.swap (hl : MatchedPulses P B h a P' B' g b) :
    MatchedPulses P' B' g b P B h a :=
  fun n T l r ht hl' hlr hr m i hm hi u v hu hv =>
    (hl n T l r ht hl' hlr hr m i hm hi v u hv hu).symm

lemma MatchedPulses.compare [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hl : MatchedPulses P B h a P' B' g b)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (ha : ShortPulses a) (hb : ShortPulses b) :
    PulseComparison h g (fun n => ∫ x, a n x) (fun n => ∫ x, b n x) := by
  intro t ht ε he
  obtain ⟨δ, hd, h1⟩ := ha.local_bound hh ht he
  obtain ⟨η, hη, h2⟩ := hb.local_bound hg ht he
  let T := t + min δ η
  have hT : 0 < T := add_pos ht (lt_min hd hη)
  have hlr : -T < -t := neg_lt_neg (lt_add_of_pos_right _ (lt_min hd hη))
  have hr := neg_nonpos.mpr ht.le
  obtain ⟨C, hC⟩ := pulse_rates hB hh hT le_rfl hlr hr
  obtain ⟨C', hC'⟩ := pulse_rates hB' hg hT le_rfl hlr hr
  refine ⟨C, fun m hm => ?_⟩
  obtain ⟨q, d, hq, hd', he1⟩ := hC m hm
  obtain ⟨_, _, _, _, he2⟩ := hC' m hm
  refine ⟨q, d, hq, hd', ?_⟩
  filter_upwards [h1, h2, ha.2.2.eventually (eventually_ge_atTop 1),
    hb.2.2.eventually (eventually_ge_atTop 1)] with n hn hn' hA hB1
  obtain ⟨V, _, hv, _, hv1, _⟩ :=
    he1 (a n) (ha.1 n).1 (ha.1 n).2.1 (ha.1 n).2.2 hA _ _ (fun x hx =>
      hn x ⟨lt_of_le_of_lt (neg_le_neg (add_le_add_right (min_le_left δ η) t)) hx.1, hx.2⟩)
  obtain ⟨W, k, hw, hk, _, hw2⟩ :=
    he2 (b n) (hb.1 n).1 (hb.1 n).2.1 (hb.1 n).2.2 hB1 _ _ (fun x hx =>
      hn' x ⟨lt_of_le_of_lt (neg_le_neg (add_le_add_right (min_le_right δ η) t)) hx.1, hx.2⟩)
  refine ⟨k, _, hk, hv1, ?_⟩
  have eq : fd m (fun i => ∫ ω, weight B (V i) ω ∂P) 0 =
      fd m (fun i => ∫ ω, weight B' (W i) ω ∂P') 0 := by
    apply Forward.congr
    intro i _ hi
    rw [zero_add] at hi
    exact hl n T _ _ hT le_rfl hlr hr m i hm hi _ _ (hv i hi) (hw i hi)
  rw [eq]
  exact hw2

lemma MatchedPulses.proportional [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hl : MatchedPulses P B h a P' B' g b)
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (ha : ShortPulses a) (hb : ShortPulses b)
    (hne : ∃ t : ℝ, 0 < t ∧ 0 < h t) (gne : ∃ t : ℝ, 0 < t ∧ 0 < g t) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 < t → g t = p * h t :=
  proportional_of_comparisons hh.nn hg.nn ha.2.2 hb.2.2
    (hl.compare hB hB' hh hg ha hb) (hl.swap.compare hB' hB hg hh hb ha) hne gne

lemma hol_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set ℂ} (hs : IsOpen S) {F : ℂ → α → ℂ} {G : α → ℝ}
    (hm : ∀ z ∈ S, Measurable (F z)) (hi : Integrable G μ)
    (hb : ∀ᵐ x ∂μ, (∀ z ∈ S, ‖F z x‖ ≤ G x) ∧ DifferentiableOn ℂ (fun z => F z x) S) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x ∂μ) S := by
  classical
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  let s := Metric.ball z (r/2)
  have hsz : s ∈ 𝓝 z := Metric.ball_mem_nhds z (half_pos hr)
  have hS : s ⊆ S := (Metric.ball_subset_ball (half_le_self hr.le)).trans hsub
  let D := fun w x => deriv (fun ξ => F ξ x) w
  have hD : AEStronglyMeasurable (D z) μ := by
    let Q := fun w x => if z+w ∈ S then w⁻¹ • (F (z+w) x - F z x) else 0
    have hQ (w) : AEStronglyMeasurable (Q w) μ := by
      unfold Q
      by_cases h : z+w ∈ S
      · simp only [ite_eq_left h]
        exact ((measurable_const (a := w⁻¹)).smul ((hm _ h).sub (hm z hz))).aestronglyMeasurable
      · simp only [ite_eq_right h]; exact aestronglyMeasurable_const
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ)) hQ
    filter_upwards [hb] with x hx
    apply ((hx.2.differentiableAt (hs.mem_nhds hz)).hasDerivAt.tendsto_slope_zero).congr'
    have ht : Tendsto (fun w => z + w) (𝓝[≠] (0 : ℂ)) (𝓝 z) := by
      have ht : Tendsto (fun w => z + w) (𝓝 (0 : ℂ)) (𝓝 (z+0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (hs.eventually_mem hz)] with w hw
    simp [Q, hw]
  have hme : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    (hs.eventually_mem hz).mono fun w hw => (hm w hw).aestronglyMeasurable
  have hint := hi.mono' (hm z hz).aestronglyMeasurable (hb.mono fun _ hx => hx.1 z hz)
  have bound : ∀ᵐ x ∂μ, ∀ w ∈ s, ‖D w x‖ ≤ G x / (r/2) := by
    filter_upwards [hb] with x hx
    intro w hw
    have hcl : Metric.closedBall w (r/2) ⊆ S :=
      (Metric.closedBall_subset_ball' (by
        have hw' : dist w z < r/2 := hw
        linarith : r/2 + dist w z < r)).trans hsub
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
      (hx.2.diffContOnCl_ball hcl) fun y hy => hx.1 y (hcl (Metric.sphere_subset_closedBall hy))
  have hd : ∀ᵐ x ∂μ, ∀ w ∈ s, HasDerivAt (fun w => F w x) (D w x) w :=
    hb.mono fun x hx w hw => (hx.2.differentiableAt (hs.mem_nhds (hS hw))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hsz hme hint hD bound
    (hi.div_const _) hd).2.differentiableAt.differentiableWithinAt

lemma cexp_contraction {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖Complex.exp (-x) - Complex.exp (-y)‖ ≤ ‖x-y‖ := by
  have h : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_le Complex.reLm.isLinear 0
  have hb (z : ℂ) (hz : z.re ≤ 0) : ‖deriv Complex.exp z‖ ≤ 1 := by
    rw [Complex.deriv_exp, Complex.norm_exp, Real.exp_le_one_iff]
    exact hz
  have he := h.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => Complex.differentiable_exp (𝕜 := ℂ) z) hb
    (show -y ∈ _ from by change (-y).re ≤ 0; simpa using hy)
    (show -x ∈ _ from by change (-x).re ≤ 0; simpa using hx)
  simpa only [one_mul, neg_sub_neg, norm_sub_rev y x] using he

namespace Signed

def H (h : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :=
  ∫ r in Set.Ioi (0 : ℝ), (h r : ℂ) * f (x+r)

def step (h : ℝ → ℝ) (z f : ℝ → ℂ) (x : ℝ) :=
  1 - z x * Complex.exp (-H h f x)

variable {V W Z : ℝ → ℂ} {C : ℝ}

structure Good (C : ℝ) (V : ℝ → ℂ) : Prop where
  meas : Measurable V
  nn : ∀ x, 0 ≤ (V x).re
  ub : ∀ x, ‖V x‖ ≤ C

lemma hmeas (hh : IsCurve h) (hv : Measurable V) : Measurable (H h V) :=
  (show Measurable (fun p : ℝ × ℝ => (h p.2 : ℂ) * V (p.1+p.2)) from
    (Complex.measurable_ofReal.comp (hh.1.comp measurable_snd)).mul
      (hv.comp (measurable_fst.add measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

lemma step_meas (hh : IsCurve h) (hz : Measurable Z) (hv : Measurable V) :
    Measurable (step h Z V) :=
  measurable_const.sub (hz.mul (Complex.continuous_exp.measurable.comp (hmeas hh hv).neg))

lemma hint (hh : IsCurve h) (hv : Good C V) (x : ℝ) :
    Integrable (fun r => (h r : ℂ) * V (x+r)) (volume.restrict (Set.Ioi 0)) :=
  (hh.int.restrict.ofReal (𝕜 := ℂ)).mul_bdd
    (hv.meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => hv.ub _)

lemma hnn (hh : IsCurve h) (hv : Good C V) (x : ℝ) : 0 ≤ (H h V x).re := by
  change 0 ≤ Complex.reCLM (∫ r in Set.Ioi (0 : ℝ), (h r : ℂ) * V (x+r))
  rw [← Complex.reCLM.integral_comp_comm (hint hh hv x)]
  apply integral_nonneg
  intro r
  simpa using mul_nonneg (hh.nn r) (hv.nn (x+r))

lemma hexp (hh : IsCurve h) (hv : Good C V) (x : ℝ) : ‖Complex.exp (-H h V x)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re]
  exact neg_nonpos.mpr (hnn hh hv x)

lemma hbound (hh : IsCurve h) (hu : Box K u) (hv : ∀ x, ‖V x‖ ≤ u x) (x : ℝ) :
    ‖H h V x‖ ≤ future h u x := by
  apply norm_integral_le_of_norm_le (future_int hh hu x)
  refine ae_of_all _ fun r => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh.nn r)]
  exact mul_le_mul_of_nonneg_left (hv _) (hh.nn _)

lemma hdist (hh : IsCurve h) (hv : Good C V) (hw : Good C W)
    (hu : Box K u) {d : ℝ} (hd : ∀ x, ‖V x - W x‖ ≤ d * u x) (x : ℝ) :
    ‖H h V x - H h W x‖ ≤ d * future h u x := by
  unfold H future
  rw [← integral_sub (hint hh hv x) (hint hh hw x), ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((future_int hh hu x).const_mul d)
  refine ae_of_all _ fun r => ?_
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh.nn r),
    mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (hd _) (hh.nn _)

lemma step_bound (hh : IsCurve h) (hv : Good C V) (hu : Box K u)
    (hl : ∀ x, ‖V x‖ ≤ u x) (x : ℝ) :
    ‖step h Z V x‖ ≤ ‖1-Z x‖ + future h u x := by
  have he : ‖1 - Complex.exp (-H h V x)‖ ≤ future h u x := by
    apply le_trans _ (hbound hh hu hl x)
    simpa using cexp_contraction (x := 0) (y := H h V x) le_rfl (hnn hh hv x)
  unfold step
  rw [show 1 - Z x * Complex.exp (-H h V x) =
    (1-Z x) * Complex.exp (-H h V x) + (1-Complex.exp (-H h V x)) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hexp hh hv _)) he

lemma hlim {a : ℕ → ℝ → ℂ} (hh : IsCurve h) (ha : ∀ n, Good C (a n))
    (ht : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (V x))) (x : ℝ) :
    Tendsto (fun n => H h (a n) x) atTop (𝓝 (H h V x)) := by
  apply tendsto_integral_of_dominated_convergence (fun r => h r * C)
    (fun n => (hint hh (ha n) x).aestronglyMeasurable) (hh.int.restrict.mul_const C)
  · exact fun n => ae_of_all _ fun r => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hh.nn r)]
      exact mul_le_mul_of_nonneg_left ((ha n).ub _) (hh.nn _)
  · exact ae_of_all _ fun _ => tendsto_const_nhds.mul (ht _)

lemma hhol {S : Set ℂ} (hs : IsOpen S) (hh : IsCurve h) {F : ℂ → ℝ → ℂ}
    (hf : ∀ w ∈ S, Good C (F w)) (hd : ∀ x, DifferentiableOn ℂ (fun w => F w x) S)
    (x : ℝ) : DifferentiableOn ℂ (fun w => H h (F w) x) S := by
  refine hol_integral hs (fun w hw =>
    (Complex.measurable_ofReal.comp hh.1).mul
      ((hf w hw).meas.comp (measurable_const.add measurable_id))) (hh.int.restrict.mul_const C) ?_
  refine ae_of_all _ fun r => ⟨fun w hw => ?_, (hd (x+r)).const_mul _⟩
  simp only [norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hh.nn r)]
  exact mul_le_mul_of_nonneg_left ((hf w hw).ub _) (hh.nn _)

def decay (n : ℕ) (x : ℝ) := Real.exp (-(n * max x 0))

lemma decay_box (n : ℕ) : Box 1 (decay n) := by
  refine ⟨(show Continuous (decay n) by unfold decay; fun_prop).measurable,
    fun _ => (Real.exp_pos _).le, fun x => Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))

lemma decay_mass (hh : IsCurve h) : Tendsto (fun n => future h (decay n) 0) atTop (𝓝 0) := by
  have he : (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) := by simp
  apply he.symm ▸ (show Tendsto (fun n => future h (decay n) 0) atTop
    (𝓝 (∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ))) from ?_)
  apply tendsto_integral_of_dominated_convergence h
    (fun n => (future_int hh (decay_box n) 0).aestronglyMeasurable) hh.int.restrict
  · exact fun n => ae_of_all _ fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh.nn r) ((decay_box n).nn _))]
      exact mul_le_of_le_one_right (hh.nn _) ((decay_box n).ub _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 < r := hr
    have hx := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hp))
    simpa [decay, max_eq_left hp.le, Function.comp_def] using hx.const_mul (h r)

lemma decay_shift (h : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    future h (decay n) x = decay n x * future h (decay n) 0 := by
  unfold future
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  simp only [decay, zero_add, max_eq_left hx.le, max_eq_left hp.le,
    max_eq_left (add_pos hx hp).le, mul_add, neg_add, Real.exp_add]
  ring

structure Tilt (h : ℝ → ℝ) (C l : ℝ) where
  w : ℝ → ℝ
  α : ℝ
  δ : ℝ
  box : Box 1 w
  pos : 0 < δ
  lower : ∀ x, x ≤ l → δ ≤ w x
  nn : 0 ≤ α
  lt : α < 1
  bound : ∀ x, (if 0 < x then C else 1) * future h w x ≤ α * w x

lemma has_tilt (hh : IsCurve h) (C l : ℝ) : Nonempty (Tilt h C l) := by
  have ht : Tendsto (fun n => C * future h (decay n) 0) atTop (𝓝 0) := by
    simpa using (decay_mass hh).const_mul C
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  refine ⟨⟨decay n, max (area h) (C * future h (decay n) 0), decay n l,
    decay_box _, Real.exp_pos _, fun x hx => ?_, hh.area_nn.trans (le_max_left _ _),
    max_lt hh.subcrit hn, fun x => ?_⟩⟩
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (max_le_max hx le_rfl) (Nat.cast_nonneg _)))
  · split
    · rename_i hx
      rw [decay_shift h n hx, mul_left_comm C, mul_comm (decay n x)]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ((decay_box n).nn _)
    · rename_i hx
      rw [show decay n x = 1 by simp [decay, max_eq_right (le_of_not_gt hx)], one_mul, mul_one]
      exact (future_bound hh (decay_box n) x).trans (by rw [mul_one]; exact le_max_left _ _)

lemma step_dist {l : ℝ} (hh : IsCurve h) (t : Tilt h C l)
    {M d : ℝ} (hv : Good M V) (hw : Good M W)
    (hz : ∀ x, ‖Z x‖ ≤ if 0 < x then C else 1)
    (hd : 0 ≤ d) (he : ∀ x, ‖V x - W x‖ ≤ d * t.w x) (x : ℝ) :
    ‖step h Z V x - step h Z W x‖ ≤ (d * t.α) * t.w x := by
  unfold step
  rw [sub_sub_sub_cancel_left, ← mul_sub, norm_mul]
  have h1 := cexp_contraction (hnn hh hw x) (hnn hh hv x)
  rw [norm_sub_rev (H h W x)] at h1
  refine (mul_le_mul (hz x) (h1.trans (hdist hh hv hw t.box he x))
    (norm_nonneg _) ((norm_nonneg _).trans (hz x))).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (t.bound x) hd

variable {c : ℝ → ℝ} {l t : ℝ} {w : ℂ}

def wire (c : ℝ → ℝ) (l : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  if x ≤ 0 then c x else if x ≤ l then -w * c x else 1

lemma wire_meas (hc : Box 1 c) (l : ℝ) (w : ℂ) : Measurable (wire c l w) :=
  (Complex.measurable_ofReal.comp hc.meas).piecewise measurableSet_Iic
    ((measurable_const.mul (Complex.measurable_ofReal.comp hc.meas)).piecewise measurableSet_Iic measurable_const)

lemma wire_bound (hc : Box 1 c) (hw : ‖w‖ ≤ C) (hC : 1 ≤ C) (l x : ℝ) :
    ‖wire c l w x‖ ≤ if 0 < x then C else 1 := by
  rcases le_or_gt x 0 with hx | hx
  · simpa [wire, hx, hx.not_gt, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using hc.ub x
  · simp only [wire, ite_eq_right hx.not_ge, ite_eq_left hx]
    split
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hc.ub x)).trans hw
    · simpa using hC

lemma wire_pulse (hc : Box 1 c) (l : ℝ) (w : ℂ)
    (x : ℝ) (hx : x ∉ Set.Ioc 0 l) : ‖wire c l w x‖ ≤ 1 := by
  rcases le_or_gt x 0 with h0 | h0
  · simpa [wire, h0, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)] using hc.ub x
  · simp [wire, h0.not_ge, show ¬ x ≤ l from fun h => hx ⟨h0,h⟩]

lemma step_upper (hh : IsCurve h) (hc : Box 1 c) (hw : ‖w‖ ≤ C) (hC : 1 ≤ C)
    (hv : Good (1+C) V) (x : ℝ) :
    ‖step h (wire c l w) V x‖ ≤ 1+C := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  exact add_le_add_right ((mul_le_of_le_one_right (norm_nonneg _) (hexp hh hv x)).trans
    ((wire_bound hc hw hC l x).trans (by split <;> simp [hC]))) _

lemma step_outside (hh : IsCurve h) (hc : Box 1 c) (hv : Good C V)
    {x : ℝ} (hx : x ∉ Set.Ioc (0 : ℝ) l) : 0 ≤ (step h (wire c l w) V x).re := by
  rw [step, Complex.sub_re, Complex.one_re]
  apply sub_nonneg.mpr
  apply (Complex.re_le_norm _).trans
  rw [norm_mul]
  exact product_le_unit (wire_pulse hc l w x hx) (norm_nonneg _) (hexp hh hv x)

def iter (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) (n : ℕ) :=
  (step h (wire c l w))^[n] (fun _ => 0)

lemma iter_succ (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) (n : ℕ) :
    iter h c l w (n+1) = step h (wire c l w) (iter h c l w n) :=
  Function.iterate_succ_apply' _ _ _

lemma iter_meas (hh : IsCurve h) (hc : Box 1 c) (l : ℝ) (w : ℂ) (n : ℕ) :
    Measurable (iter h c l w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => rw [iter_succ]; exact step_meas hh (wire_meas hc _ _) ih

def realWire (c : ℝ → ℝ) (l t : ℝ) (x : ℝ) :=
  if x ≤ 0 then c x else if x ≤ l then -t * c x else 1

lemma H_real (h f : ℝ → ℝ) (x : ℝ) :
    H h (fun y => f y) x = (future h f x : ℂ) := by
  unfold H future
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal]

lemma step_real (h c f : ℝ → ℝ) (l t x : ℝ) :
    step h (wire c l t) (fun y => f y) x = (update h (realWire c l t) f x : ℂ) := by
  have hz : wire c l t x = (realWire c l t x : ℂ) := by unfold wire realWire; split_ifs <;> simp
  simp [step, H_real, hz, update, Complex.ofReal_exp]

lemma iter_real (h c : ℝ → ℝ) (l t : ℝ) (n : ℕ) :
    ∃ f : ℝ → ℝ, iter h c l t n = fun x => (f x : ℂ) := by
  induction n with
  | zero => exact ⟨fun _ => 0, by ext; simp [iter]⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    rw [iter_succ, hf]
    exact ⟨_, funext (step_real h c f l t)⟩

lemma real_good (hh : IsCurve h) (hc : Box 1 c) (ht : -(1/2 : ℝ) < t)
    (hw : ‖(t : ℂ)‖ ≤ C) (hC : 1 ≤ C) (l : ℝ) (n : ℕ) :
    Good (1+C) (iter h c l t n) ∧
    ∀ x ∈ Set.Ioc (0 : ℝ) l, 1/2 ≤ (iter h c l t (n+1) x).re := by
  have base (m : ℕ) (hv : Good (1+C) (iter h c l t m)) :
      ∀ x ∈ Set.Ioc (0 : ℝ) l, 1/2 ≤ (iter h c l t (m+1) x).re := by
    intro x hx
    obtain ⟨f, hf⟩ := iter_real h c l t m
    rw [hf] at hv
    rw [iter_succ, hf, step_real, Complex.ofReal_re, update, realWire,
      ite_eq_right hx.1.not_ge, ite_eq_left hx.2]
    have hn : ∀ x, 0 ≤ f x := hv.nn
    have hub := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hn x))
    have h1 := product_le_unit (hc.ub x) (Real.exp_pos _).le hub
    have h2 := mul_nonneg (hc.nn x) (Real.exp_pos (-future h f x)).le
    linarith [mul_le_mul_of_nonneg_right (by linarith : -t ≤ 1/2) h2]
  suffices hg : Good (1+C) (iter h c l t n) from ⟨hg, base n hg⟩
  induction n with
  | zero => exact ⟨measurable_const, fun _ => le_rfl, fun x => by simp [iter]; linarith⟩
  | succ n ih =>
    refine ⟨iter_meas hh hc _ _ _, fun x => ?_, ?_⟩
    · by_cases hx : x ∈ Set.Ioc (0 : ℝ) l
      · exact (by norm_num : (0:ℝ) ≤ 1/2).trans (base n ih x hx)
      · rw [iter_succ]; exact step_outside hh hc ih hx
    · rw [iter_succ]; exact step_upper hh hc hw hC ih

lemma step_variation (hh : IsCurve h) (θ : Tilt h C l) (hc : Box 1 c)
    (hv : Good (1+C) V) (hw : Good (1+C) W) (hw' : ‖w‖ ≤ C) (hC : 1 ≤ C)
    (he : ∀ x, ‖V x - W x‖ ≤ 1/2 * θ.w x)
    (hb : ‖w - t‖ ≤ (1 - θ.α)/2 * θ.δ) (x : ℝ) :
    ‖step h (wire c l w) V x - step h (wire c l t) W x‖ ≤ 1/2 * θ.w x := by
  have hdiff := step_dist hh θ hv hw (wire_bound hc hw' hC l) (by norm_num) he x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (step h (wire c l w) W x) _).trans
  have hnext : ‖step h (wire c l w) W x - step h (wire c l t) W x‖ ≤
      (1 - θ.α)/2 * θ.w x := by
    have hn := half_pos (sub_pos.mpr θ.lt)
    rw [step, step, sub_sub_sub_cancel_left, ← sub_mul, norm_mul]
    apply (mul_le_of_le_one_right (norm_nonneg _) (hexp hh hw x)).trans
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) l
    · rw [wire, wire, ite_eq_right hx.1.not_ge, ite_eq_right hx.1.not_ge,
        ite_eq_left hx.2, ite_eq_left hx.2, ← sub_mul, neg_sub_neg, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nn x)]
      apply (mul_le_of_le_one_right (norm_nonneg _) (hc.ub x)).trans
      exact hb.trans (mul_le_mul_of_nonneg_left (θ.lower x hx.2) hn.le)
    · have heq : wire c l t x = wire c l w x := by
        unfold wire
        split
        · rfl
        · rename_i h
          rw [ite_eq_right (show ¬ x ≤ l from fun h' => hx ⟨lt_of_not_ge h,h'⟩),
            ite_eq_right (show ¬ x ≤ l from fun h' => hx ⟨lt_of_not_ge h,h'⟩)]
      rw [heq, sub_self, norm_zero]
      exact mul_nonneg hn.le (θ.box.nn _)
  linarith

lemma disk_good (hh : IsCurve h) (θ : Tilt h C l) (hc : Box 1 c) (ht : -(1/2 : ℝ) < t)
    (hC : 1 ≤ C) (ht' : ‖(t : ℂ)‖ ≤ C) (hw : ‖w‖ ≤ C)
    (hb : ‖w - t‖ ≤ (1 - θ.α)/2 * θ.δ) (n : ℕ) :
    Good (1+C) (iter h c l w n) ∧
      ∀ x, ‖iter h c l w n x - iter h c l t n x‖ ≤ 1/2 * θ.w x := by
  induction n with
  | zero =>
    refine ⟨⟨measurable_const, fun _ => le_rfl, fun x => by simp [iter]; linarith⟩, fun x => ?_⟩
    simpa [iter] using mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (θ.box.nn x)
  | succ n ih =>
    have hr := real_good hh hc ht ht' hC l n
    have hd (x) : ‖iter h c l w (n+1) x - iter h c l t (n+1) x‖ ≤ 1/2 * θ.w x := by
      rw [iter_succ, iter_succ]
      exact step_variation hh θ hc ih.1 hr.1 hw hC ih.2 hb x
    refine ⟨⟨iter_meas hh hc _ _ _, fun x => ?_, ?_⟩, hd⟩
    · by_cases hx : x ∈ Set.Ioc (0 : ℝ) l
      · have hn := (Complex.abs_re_le_norm _).trans (hd x)
        rw [Complex.sub_re, abs_le] at hn
        linarith [hr.2 x hx, θ.box.ub x]
      · rw [iter_succ]; exact step_outside hh hc ih.1 hx
    · rw [iter_succ]; exact step_upper hh hc hw hC ih.1

def limitV (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) (x : ℝ) :=
  atTop.limUnder (fun n => iter h c l w n x)

structure Regular (h c : ℝ → ℝ) (l C : ℝ) (w : ℂ) : Prop where
  one : 1 ≤ C
  norm : ‖w‖ ≤ C
  good : ∀ n, Good (1+C) (iter h c l w n)

lemma regular_near (hh : IsCurve h) (hc : Box 1 c) (l : ℝ) (ht : -(1/2 : ℝ) < t) :
    ∃ C : ℝ, ∃ S : Set ℂ, IsOpen S ∧ (t : ℂ) ∈ S ∧ ∀ w ∈ S, Regular h c l C w := by
  let C := 1 + ‖(t : ℂ)‖
  obtain ⟨θ⟩ := has_tilt hh C l
  let R := (1 - θ.α)/2 * θ.δ
  have hp : 0 < R := mul_pos (half_pos (sub_pos.mpr θ.lt)) θ.pos
  refine ⟨C, Metric.ball t (min 1 R), Metric.isOpen_ball,
    Metric.mem_ball_self (lt_min zero_lt_one hp), fun w hw => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, lt_min_iff] at hw
  have h1 : ‖w‖ ≤ C := (norm_le_norm_sub_add w t).trans (add_le_add_left hw.1.le _)
  have h2 : 1 ≤ C := le_add_of_nonneg_right (norm_nonneg _)
  exact ⟨h2, h1, fun n => (disk_good hh θ hc ht h2 (le_add_of_nonneg_left zero_le_one)
    h1 hw.2.le n).1⟩

lemma iter_tail (h c : ℝ → ℝ) (w : ℂ) (hl : 0 < l) (n : ℕ) {x : ℝ} (hx : l < x) :
    iter h c l w n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have eq : H h (iter h c l w n) x = 0 := by
      unfold H
      rw [← integral_zero ℝ ℂ (μ := volume.restrict (Set.Ioi 0))]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [ih (hx.trans (lt_add_of_pos_right _ hr)), mul_zero]
    rw [iter_succ, step, eq]
    simp [wire, hx.not_ge, (hl.trans hx).not_ge]

lemma iter_dist (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (θ : Tilt h C l) (hr : Regular h c l C w) (n m : ℕ) (x : ℝ) :
    ‖iter h c l w (n+m) x - iter h c l w n x‖ ≤
      ((1+C)/θ.δ * θ.α^n) * θ.w x := by
  have h1 := hr.one
  have hp := θ.pos
  induction n generalizing x with
  | zero =>
    rw [zero_add, pow_zero, mul_one, show iter h c l w 0 x = 0 from rfl, sub_zero]
    rcases le_or_gt x l with hx | hx
    · apply ((hr.good m).ub x).trans
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (θ.lower x hx) (by linarith)
    · rw [iter_tail _ _ _ hl m hx, norm_zero]
      exact mul_nonneg (div_nonneg (by linarith) hp.le) (θ.box.nn x)
  | succ n ih =>
    rw [Nat.succ_add, iter_succ, iter_succ, pow_succ, ← mul_assoc]
    exact step_dist hh θ (hr.good _) (hr.good _) (wire_bound hc hr.norm hr.one _)
      (mul_nonneg (div_nonneg (by linarith) hp.le) (pow_nonneg θ.nn _)) ih x

lemma iter_tendsto (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (hr : Regular h c l C w) (x : ℝ) :
    Tendsto (fun n => iter h c l w n x) atTop (𝓝 (limitV h c l w x)) := by
  obtain ⟨θ⟩ := has_tilt hh C l
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε he
  have ht : Tendsto (fun n : ℕ => ((1+C)/θ.δ * θ.α^n) * θ.w x) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul
      ((1+C)/θ.δ)).mul_const (θ.w x)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [dist_eq_norm]
  exact (iter_dist hh hc hl θ hr n m x).trans_lt hn

lemma limit_good (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (hr : Regular h c l C w) : Good (1+C) (limitV h c l w) := by
  have ht := iter_tendsto hh hc hl hr
  exact ⟨measurable_of_tendsto_metrizable (fun n => (hr.good n).meas)
    (tendsto_pi_nhds.mpr ht), fun x => ge_of_tendsto
      ((Complex.continuous_re.tendsto _).comp (ht x)) (Eventually.of_forall fun n =>
        (hr.good n).nn x), fun x => le_of_tendsto (ht x).norm
      (Eventually.of_forall fun n => (hr.good n).ub x)⟩

lemma limit_eq (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (hr : Regular h c l C w) :
    limitV h c l w = step h (wire c l w) (limitV h c l w) := by
  have ht := iter_tendsto hh hc hl hr
  funext x
  have ht' : Tendsto (fun n => step h (wire c l w) (iter h c l w n) x)
      atTop (𝓝 (limitV h c l w x)) := by
    simp_rw [← iter_succ]
    exact (ht x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique ht' (tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hlim hh hr.good ht x).neg.cexp))

lemma limit_hol (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    {S : Set ℂ} (hs : IsOpen S) (hr : ∀ w ∈ S, Regular h c l C w) (x : ℝ) :
    DifferentiableOn ℂ (fun w => limitV h c l w x) S := by
  have hd (n : ℕ) (x : ℝ) : DifferentiableOn ℂ (fun w => iter h c l w n x) S := by
    induction n generalizing x with
    | zero => exact differentiableOn_const _
    | succ n ih =>
      have hz : DifferentiableOn ℂ (fun w => wire c l w x) S := by
        unfold wire
        by_cases hx : x ≤ 0
        · simp only [ite_eq_left hx]; exact differentiableOn_const _
        simp only [ite_eq_right hx]
        by_cases hx' : x ≤ l
        · simp only [ite_eq_left hx']; exact differentiableOn_id.neg.mul_const _
        · simp only [ite_eq_right hx']; exact differentiableOn_const _
      simp_rw [iter_succ, step]
      exact (differentiableOn_const _).sub
        (hz.mul (hhol hs hh (fun w hw => (hr w hw).good n) ih x).neg.cexp)
  obtain ⟨θ⟩ := has_tilt hh C l
  have ht : TendstoUniformlyOn (fun n w => iter h c l w n x)
      (fun w => limitV h c l w x) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    have hlim : Tendsto (fun n : ℕ => ((1+C)/θ.δ * θ.α^n) * θ.w x) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul
        ((1+C)/θ.δ)).mul_const (θ.w x)
    filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
    intro w hw
    have htn : Tendsto (fun m => iter h c l w (n+m) x) atTop (𝓝 (limitV h c l w x)) := by
      simp_rw [Nat.add_comm n]
      exact (iter_tendsto hh hc hl (hr w hw) x).comp (tendsto_add_atTop_nat n)
    rw [dist_eq_norm]
    exact (le_of_tendsto (htn.sub_const (iter h c l w n x)).norm
      (Eventually.of_forall fun m => iter_dist hh hc hl θ (hr w hw) n m x)).trans_lt hn
  exact ht.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => hd n x) hs

lemma limit_envelope (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (hpast : ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, x ≤ -T → c x = 1) (C : ℝ) (hC : 1 ≤ C) :
    ∃ v : ℝ → ℝ, Measurable v ∧ Integrable v volume ∧
      ∀ w, Regular h c l C w → ∀ x, ‖limitV h c l w x‖ ≤ v x := by
  obtain ⟨T, hT, ht⟩ := hpast
  let q := fun x => (1+C) * segment (-T) l x
  have hq : Box (1+C) q := by
    have hn : 0 ≤ 1+C := by linarith
    exact ⟨measurable_const.mul (segment_box _ _).meas,
      fun x => mul_nonneg hn ((segment_box _ _).nn x),
      fun x => mul_le_of_le_one_right hn ((segment_box _ _).ub x)⟩
  obtain ⟨v, hv, hi, he⟩ := resolvent hh hq ((segment_int _ _).const_mul _)
  refine ⟨v, hv.meas, hi, fun w hw => ?_⟩
  have h1 (x : ℝ) : ‖1-wire c l w x‖ ≤ q x := by
    by_cases hx : x ∈ Set.Ioc (-T) l
    · simp only [q, segment, Set.indicator_of_mem hx, mul_one]
      apply (norm_sub_le _ _).trans
      rw [norm_one]
      exact add_le_add_right ((wire_bound hc hw.norm hC l x).trans (by split <;> simp [hC])) _
    · have hz : wire c l w x = 1 := by
        unfold wire
        split
        · rename_i h
          rw [ht x (le_of_not_gt (fun h' => hx ⟨h',h.trans hl.le⟩)), Complex.ofReal_one]
        · rename_i h
          split
          · rename_i h'
            exact (hx ⟨by linarith, h'⟩).elim
          · rfl
      rw [hz, sub_self, norm_zero]
      exact hq.nn _
  have h2 (n : ℕ) (x : ℝ) : ‖iter h c l w n x‖ ≤ v x := by
    induction n generalizing x with
    | zero => simpa [iter] using hv.nn x
    | succ n ih =>
      rw [iter_succ]
      exact (step_bound hh (hw.good n) hv ih x).trans
        ((add_le_add_left (h1 x) _).trans_eq (he x).symm)
  exact fun x => le_of_tendsto (iter_tendsto hh hc hl hw x).norm
    (Eventually.of_forall fun n => h2 n x)

def transform (P : Measure Ω) (B : Ω → ℝ → ℝ) (h c : ℝ → ℝ) (l : ℝ) (w : ℂ) : ℂ :=
  ∫ ω, Complex.exp (-(∫ x, (B ω x : ℂ) * limitV h c l w x)) ∂P

lemma transform_analytic [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (hpas : ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, x ≤ -T → c x = 1) (ht : -(1/2 : ℝ) < t) :
    AnalyticAt ℂ (transform P B h c l) (t : ℂ) := by
  obtain ⟨C, S, hs, htS, hr⟩ := regular_near hh hc l ht
  have hg := fun w hw => limit_good hh hc hl (hr w hw)
  obtain ⟨v, hv, hi, hb⟩ := limit_envelope hh hc hl hpas C (hr t htS).one
  have hm (w) (hw : w ∈ S) :
      Measurable (fun ω => ∫ x, (B ω x : ℂ) * limitV h c l w x) :=
    (show Measurable (fun p : Ω × ℝ => (B p.1 p.2 : ℂ) * limitV h c l w p.2)
      from (Complex.measurable_ofReal.comp hB.1).mul
        ((hg w hw).meas.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  suffices hd : DifferentiableOn ℂ (transform P B h c l) S from hd.analyticOnNhd hs _ htS
  unfold transform
  apply hol_integral hs (fun w hw => Complex.continuous_exp.measurable.comp (hm w hw).neg)
    (integrable_const (1 : ℝ))
  filter_upwards [pair_ae hB hv hi] with ω hw
  have hf (w) (hw : w ∈ S) : Measurable (fun x => (B ω x : ℂ) * limitV h c l w x) :=
    (Complex.measurable_ofReal.comp (show Measurable (B ω) from
      hB.1.comp (measurable_const.prodMk measurable_id))).mul (hg w hw).meas
  have h1 (x : ℝ) (w : ℂ) (hw : w ∈ S) :
      ‖(B ω x : ℂ) * limitV h c l w x‖ ≤ B ω x * v x := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hB.2.1 _ _)]
    exact mul_le_mul_of_nonneg_left (hb _ (hr w hw) x) (hB.2.1 _ _)
  constructor
  · intro w hsw
    have hint := hw.mono' (hf w hsw).aestronglyMeasurable (ae_of_all _ fun x => h1 x w hsw)
    rw [Function.comp_apply, Pi.neg_apply, Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
    rw [← show Complex.reCLM (∫ x, (B ω x : ℂ) * limitV h c l w x) =
      (∫ x, (B ω x : ℂ) * limitV h c l w x).re from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    apply integral_nonneg
    intro x
    simpa using mul_nonneg (hB.2.1 ω x) ((hg w hsw).nn x)
  · exact (hol_integral hs hf hw (ae_of_all _ fun x =>
      ⟨h1 x, (limit_hol hh hc hl hs hr x).const_mul _⟩)).neg.cexp

def realV (h c : ℝ → ℝ) (l t x : ℝ) := (limitV h c l t x).re

lemma limit_real (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    limitV h c l t = fun x => (realV h c l t x : ℂ) := by
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  funext x
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    have ht' := (Complex.continuous_im.tendsto _).comp (iter_tendsto hh hc hl (hr _ hS) x)
    apply tendsto_nhds_unique ht'
    apply tendsto_const_nhds.congr
    intro n
    obtain ⟨f, hf⟩ := iter_real h c l t n
    simp [hf]

lemma real_eq (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    realV h c l t = update h (realWire c l t) (realV h c l t) := by
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  have he := limit_eq hh hc hl (hr _ hS)
  rw [limit_real hh hc hl ht] at he
  funext x
  exact Complex.ofReal_injective ((congrFun he x).trans (step_real _ _ _ _ _ _))

omit [MeasurableSpace Ω] in
lemma transform_real_aux (B : Ω → ℝ → ℝ) (v : ℝ → ℝ) (ω : Ω) :
    Complex.exp (-(∫ x, (B ω x : ℂ) * (v x : ℂ))) = (weight B v ω : ℂ) := by
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal, weight, Complex.ofReal_exp,
    Complex.ofReal_neg]

lemma transform_real (P : Measure Ω) (B : Ω → ℝ → ℝ) (hh : IsCurve h)
    (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    transform P B h c l t = Complex.ofReal (∫ ω, weight B (realV h c l t) ω ∂P) := by
  unfold transform
  rw [limit_real hh hc hl ht]
  simp only [transform_real_aux, integral_complex_ofReal]

lemma real_box (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    ∃ K : ℝ, 1 ≤ K ∧ Box K (realV h c l t) := by
  obtain ⟨C, _, _, hS, hr⟩ := regular_near hh hc l ht
  have hg := limit_good hh hc hl (hr _ hS)
  refine ⟨1+C, le_add_of_nonneg_right (zero_le_one.trans (hr _ hS).one),
    Complex.continuous_re.measurable.comp hg.meas, hg.nn, fun x => ?_⟩
  exact (Complex.re_le_norm _).trans (hg.ub x)

lemma real_test (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) (ht0 : t ≤ 0)
    (hpas : ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, x ≤ -T → c x = 1) :
    IsTest (realWire c l t) := by
  obtain ⟨T, hT, ht'⟩ := hpas
  refine ⟨hc.meas.piecewise measurableSet_Iic ((measurable_const.mul hc.meas).piecewise measurableSet_Iic
    measurable_const), fun x => ?_, l+T, by positivity, fun x hx => ?_⟩
  · unfold realWire
    split
    · exact ⟨hc.nn _,hc.ub _⟩
    · split
      · exact ⟨mul_nonneg (neg_nonneg.mpr ht0) (hc.nn x),
          product_le_unit (by linarith) (hc.nn x) (hc.ub x)⟩
      · exact ⟨zero_le_one,le_rfl⟩
  · unfold realWire
    rw [lt_abs] at hx
    split
    · exact ht' _ (by rcases hx with h | h <;> linarith)
    · rw [ite_eq_right (by rcases hx with h | h <;> linarith)]

lemma real_family (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) (hz : IsTest (realWire c l t)) :
    IsFamily h (realWire c l t) (complTest (realV h c l t)) := by
  rw [deficit_iff, double_compl]
  obtain ⟨_, _, hv⟩ := real_box hh hc hl ht
  have he := real_eq hh hc hl ht
  refine ⟨⟨hv.meas, hv.nn, fun x => ?_⟩, he⟩
  exact (congrFun he x).le.trans (sub_le_self _ (mul_nonneg (hz.box.nn x)
    (Real.exp_pos _).le))

lemma continue_real {f g : ℂ → ℂ}
    (hf : ∀ t : ℝ, -(1/2 : ℝ) < t → AnalyticAt ℂ f (t : ℂ))
    (hg : ∀ t : ℝ, -(1/2 : ℝ) < t → AnalyticAt ℂ g (t : ℂ))
    (he : ∀ t : ℝ, -(1/2 : ℝ) < t → t ≤ 0 → f t = g t)
    (ht : -(1/2 : ℝ) < t) : f t = g t := by
  let S := Complex.ofReal '' Set.Ioi (-(1/2 : ℝ))
  have h1 : AnalyticOnNhd ℂ f S := by rintro _ ⟨s,hs,rfl⟩; exact hf _ hs
  have h2 : AnalyticOnNhd ℂ g S := by rintro _ ⟨s,hs,rfl⟩; exact hg _ hs
  have h0 : (0 : ℂ) ∈ S := ⟨0, by norm_num, Complex.ofReal_zero⟩
  have h3 : IsPreconnected S := isPreconnected_Ioi.image _ Complex.continuous_ofReal.continuousOn
  apply h1.eqOn_of_preconnected_of_frequently_eq h2 h3 h0 _ (Set.mem_image_of_mem _ ht)
  have hc : Tendsto Complex.ofReal (𝓝[<] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Iio (0:ℝ))), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using (show x < 0 from hx).ne
  apply hc.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show -(1/2 : ℝ) < 0 by norm_num))] with s hs hs'
  exact he s hs' (show s < 0 from hs).le

lemma signed_equality [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t)
    (hpas : ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, x ≤ -T → c x = 1) :
    (∫ ω, weight B (realV h c l t) ω ∂P) = ∫ ω, weight B' (realV g c l t) ω ∂P' := by
  apply Complex.ofReal_injective
  rw [← transform_real P B hh hc hl ht, ← transform_real P' B' hg hc hl ht]
  refine continue_real (fun s hs => transform_analytic hB hh hc hl hpas hs)
    (fun s hs => transform_analytic hB' hg hc hl hpas hs) ?_ ht
  intro s hs hs0
  rw [transform_real P B hh hc hl hs, transform_real P' B' hg hc hl hs]
  have hz := real_test hc hl hs hs0 hpas
  have he := hlaw _ hz _ _ (real_family hh hc hl hs hz) (real_family hg hc hl hs hz)
  change (∫ ω, weight B (complTest (complTest (realV h c l s))) ω ∂P) =
    ∫ ω, weight B' (complTest (complTest (realV g c l s))) ω ∂P' at he
  rw [double_compl, double_compl] at he
  rw [he]

def pulse (h : ℝ → ℝ) (l t : ℝ) : ℝ → ℝ :=
  (Set.Ioc 0 l).indicator (realV h (fun _ => 1) l t)

lemma ones : Box 1 (fun _ => 1) :=
  ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

def ordinary (c : ℝ → ℝ) (x : ℝ) := if x ≤ 0 then c x else 1

lemma ordinary_box (hc : Box 1 c) : Box 1 (ordinary c) := by
  refine ⟨hc.meas.piecewise measurableSet_Iic measurable_const, fun x => ?_, fun x => ?_⟩
  · unfold ordinary; split; exact hc.nn _; exact zero_le_one
  · unfold ordinary; split; exact hc.ub _; exact le_rfl

lemma iter_positive (h c d : ℝ → ℝ) (heq : ∀ x, 0 < x → c x = d x) (l : ℝ) (w : ℂ) (n : ℕ)
    {x : ℝ} (hx : 0 < x) : iter h c l w n x = iter h d l w n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have he : H h (iter h c l w n) x = H h (iter h d l w n) x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      dsimp only
      rw [ih (add_pos hx hr)]
    rw [iter_succ, iter_succ, step, step, he]
    simp [wire, hx.not_ge, heq x hx]

lemma pulse_agree (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) {x : ℝ} (hx : 0 < x) :
    realV h (ordinary c) l t x = pulse h l t x := by
  by_cases hx' : x ≤ l
  · rw [pulse, Set.indicator_of_mem (show x ∈ Set.Ioc 0 l from ⟨hx,hx'⟩)]
    unfold realV limitV
    simp_rw [iter_positive h (ordinary c) (fun _ => 1)
      (fun y hy => by simp [ordinary, hy.not_ge]) l t _ hx]
  · obtain ⟨_, _, _, hS, hr⟩ := regular_near hh (ordinary_box hc) l ht
    have hm : limitV h (ordinary c) l t x = 0 := tendsto_nhds_unique
      (iter_tendsto hh (ordinary_box hc) hl (hr _ hS) x)
      (tendsto_const_nhds.congr fun n => (iter_tail _ _ _ hl n (lt_of_not_ge hx')).symm)
    simp [realV, hm, pulse, hx']

lemma pulse_basic (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t) :
    (∃ K, 1 ≤ K ∧ Box K (pulse h l t)) ∧ Integrable (pulse h l t) volume ∧
      ∀ x, x ≤ 0 → pulse h l t x = 0 := by
  obtain ⟨K, hk, hv⟩ := real_box hh ones hl (show -(1/2 : ℝ) < t by linarith)
  have hn : 0 ≤ K := zero_le_one.trans hk
  have hm := hv.meas.indicator (measurableSet_Ioc (a := (0:ℝ)) (b := l))
  refine ⟨⟨K,hk,hm,Set.indicator_nonneg (fun x _ => hv.nn x), ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Ioc 0 l
    · rw [pulse, Set.indicator_of_mem hx]; exact hv.ub x
    · rw [pulse, Set.indicator_of_notMem hx]; exact hn
  · apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact (integrableOn_const (C := K) measure_Ioc_lt_top.ne).mono'
      hv.meas.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hv.nn x)]; exact hv.ub x)
  · intro x hx
    simp [pulse, not_lt.mpr hx]

lemma pulse_point (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 l) :
    pulse h l t x = 1 + t * Real.exp (-future h (pulse h l t) x) := by
  have ht' : -(1/2 : ℝ) < t := by linarith
  have eq := congrFun (real_eq hh ones hl ht') x
  have ho : ordinary (fun _ => 1) = (fun _ => 1) := by ext; simp [ordinary]
  have ha := fun {y : ℝ} (hy : 0 < y) => pulse_agree hh ones hl ht' hy
  rw [ho] at ha
  have hf : future h (realV h (fun _ => 1) l t) x = future h (pulse h l t) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [ha (add_pos hx.1 hr)]
  rw [ha hx.1, update, hf, realWire, ite_eq_right hx.1.not_ge,
      ite_eq_left hx.2, mul_one, neg_mul, sub_neg_eq_add] at eq
  exact eq

lemma large_pulse (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t)
    {M R : ℝ} (hM : ∀ x, h x ≤ M)
    (hR : R < l * t * Real.exp (-(M * R))) : R < ∫ y, pulse h l t y := by
  by_contra! hm
  obtain ⟨⟨K,hk,hp⟩, hi, _⟩ := pulse_basic hh hl ht
  have hle (x) (hx : x ∈ Set.Ioc (0:ℝ) l) :
      t * Real.exp (-(M*R)) ≤ pulse h l t x := by
    have hb : future h (pulse h l t) x ≤ M * R :=
      (pulse_integral_bounds hh hp hi (L := 0) (x := x)
        (fun y _ => ⟨hh.nn _, hM _⟩)).2.trans
        (mul_le_mul_of_nonneg_left hm ((hh.nn 0).trans (hM 0)))
    rw [pulse_point hh hl ht hx]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hb)) ht.le).trans
      (le_add_of_nonneg_left zero_le_one)
  have hlow := integral_mono
    ((segment_int 0 l).const_mul (t * Real.exp (-(M*R)))) hi (fun x => by
      by_cases hx : x ∈ Set.Ioc 0 l
      · simpa only [segment, Set.indicator_of_mem hx, mul_one] using hle x hx
      · simpa [segment, hx] using hp.nn x)
  rw [integral_const_mul, segment, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left hl.le, smul_eq_mul, mul_one] at hlow
  linarith

def width (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
def height (n : ℕ) : ℝ := (n+1 : ℝ)^2

lemma short (hh : IsCurve h) : ShortPulses (fun n => pulse h (width n) (height n)) := by
  have hp (n) : 0 < width n := by unfold width; positivity
  have ht (n) : 0 < height n := by unfold height; positivity
  refine ⟨fun n => pulse_basic hh (hp n) (ht n), ?_, ?_⟩
  · intro δ hd
    have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [hw.eventually (gt_mem_nhds hd)] with n hn
    intro x hx
    have hxl : ¬ x ≤ width n := (lt_trans hn hx).not_ge
    simp [pulse, hxl]
  · obtain ⟨M,hM⟩ := hh.2.2.2.1
    apply tendsto_atTop.2
    intro R
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (R / Real.exp (-(M * R))))] with n hn
    apply (large_pulse hh (hp n) (ht n) hM _).le
    have he : width n * height n = (n+1 : ℝ) := by
      unfold width height
      field_simp
    rw [he, ← div_lt_iff₀ (Real.exp_pos _)]
    exact lt_trans hn (lt_add_one _)

lemma past_compare {p u v : ℝ → ℝ} (hh : IsCurve h) (hc : Box 1 c)
    (hu : Box K u) (hv : Box K v)
    (eu : u = joinPast h p c u) (ev : v = joinPast h p c v) : u ≤ v := by
  have hK := (hu.nn 0).trans (hu.ub 0)
  have hd (n : ℕ) : ∀ x, u x ≤ v x + K * area h ^ n := by
    induction n with
    | zero => intro x; rw [pow_zero, mul_one]; linarith [hu.ub x, hv.nn x]
    | succ n ih =>
      intro x
      have hd' := mul_nonneg hK (pow_nonneg hh.area_nn n)
      have h1 := congrFun eu x
      have h2 := congrFun ev x
      by_cases hx : x ≤ 0
      · simp only [joinPast, ite_eq_left hx] at h1 h2
        rw [h1, h2, pow_succ', mul_left_comm K]
        exact update_le hh hc hu hv hd' ih x
      · simp only [joinPast, ite_eq_right hx] at h1 h2
        rw [h1, h2]
        exact le_add_of_nonneg_right (mul_nonneg hK (pow_nonneg hh.area_nn _))
  intro x
  have ht := (tendsto_const_nhds (x := v x)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit).const_mul K)
  simpa using ge_of_tendsto ht (Eventually.of_forall fun n => hd n x)

lemma past_identify (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) (hu : Past h (pulse h l t) c u) : u = realV h (ordinary c) l t := by
  obtain ⟨K, hk⟩ := hu.box
  obtain ⟨L, _, hv⟩ := real_box hh (ordinary_box hc) hl ht
  have ev : realV h (ordinary c) l t = joinPast h (pulse h l t) c (realV h (ordinary c) l t) := by
    funext x
    unfold joinPast
    split
    · rename_i hx
      have he := congrFun (real_eq hh (ordinary_box hc) hl ht) x
      simpa only [update, realWire, ordinary, ite_eq_left hx] using he
    · rename_i hx
      exact pulse_agree hh hc hl ht (lt_of_not_ge hx)
  have h1 : Box (max K L) u := ⟨hk.meas, hk.nn, fun x => (hk.ub x).trans (le_max_left _ _)⟩
  have h2 : Box (max K L) (realV h (ordinary c) l t) :=
    ⟨hv.meas, hv.nn, fun x => (hv.ub x).trans (le_max_right _ _)⟩
  exact le_antisymm (past_compare hh hc h1 h2 hu.eqn ev) (past_compare hh hc h2 h1 ev hu.eqn)

lemma test_box {T a b : ℝ} {i m : ℕ} (ha : -T ≤ a) (hm : 0 < m) (hi : i ≤ m) :
    Box 1 (pastTest T a b m i) ∧ ∀ x, x ≤ -T → pastTest T a b m i x = 1 := by
  have hs (x : ℝ) (hx : x ≤ -T) : pastTest T a b m i x = 1 := by
    simp [pastTest, before, segment, hx, not_lt.mpr (hx.trans ha)]
  refine ⟨⟨(before_box _).meas.add (measurable_const.mul (segment_box _ _).meas),
    fun x => add_nonneg ((before_box _).nn _) (mul_nonneg (by positivity)
      ((segment_box _ _).nn _)), fun x => ?_⟩, hs⟩
  by_cases hx : x ≤ -T
  · exact (hs _ hx).le
  rw [pastTest, before, ite_eq_right hx, zero_add]
  have he : (m : ℝ)⁻¹ * i ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_one]
    exact_mod_cast hi
  exact product_le_unit he ((segment_box _ _).nn _) ((segment_box _ _).ub _)

lemma matched [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g) :
    MatchedPulses P B h (fun n => pulse h (width n) (height n))
      P' B' g (fun n => pulse g (width n) (height n)) := by
  intro n T a b hT ha _ _ m i hm hi u v hu hv
  have hl : 0 < width n := by unfold width; positivity
  have ht : -(1/2 : ℝ) < height n :=
    lt_trans (by norm_num : -(1/2 : ℝ) < 0) (by unfold height; positivity)
  obtain ⟨hc, hs⟩ := test_box (b := b) ha hm hi
  rw [past_identify hh hc hl ht hu, past_identify hg hc hl ht hv]
  exact signed_equality hB hB' hh hg hlaw (ordinary_box hc) hl ht
    ⟨T,hT,fun x hx => by simp [ordinary, show x ≤ 0 by linarith, hs x hx]⟩

end Signed
/-- E. Two nonzero curves giving the same timing law are positive multiples
    of each other, even without reversal invariance of either background. -/
theorem proportional_of_same_timing [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hne : ∃ t : ℝ, 0 < t ∧ 0 < h t)
    (gne : ∃ t : ℝ, 0 < t ∧ 0 < g t) :
    ∃ p : ℝ, 0 < p ∧ ∀ t : ℝ, 0 < t → g t = p * h t := by
  exact (Signed.matched hB hB' hh hg hlaw).proportional hB hB' hh hg
    (Signed.short hh) (Signed.short hg) hne gne

/-- Lower averages of the kernel on arbitrarily small initial intervals. -/
def SmallInitialAverage (h : ℝ → ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ l : ℝ, 0 < l ∧ l ≤ δ ∧ (∫ r in Set.Ioc (0:ℝ) l, h r) ≤ ε*l

lemma IsCurve.small_of_zero_limit (hh : IsCurve h) (hl : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    SmallInitialAverage h := by
  intro ε δ he hd
  obtain ⟨r, hr, hle⟩ := Metric.mem_nhdsWithin_iff.mp (hl.eventually (gt_mem_nhds he))
  let l := min (r/2) δ
  have hp : 0 < l := lt_min (half_pos hr) hd
  refine ⟨l, hp, min_le_right _ _, ?_⟩
  have hi : IntegrableOn (fun _ => ε) (Set.Ioc 0 l) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hm : ∀ x ∈ Set.Ioc 0 l, h x ≤ ε := by
    intro x hx
    have hx' : x < r := (hx.2.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
    have hm : x ∈ Metric.ball (0:ℝ) r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hx.1] using hx'
    exact (show h x < ε from hle ⟨hm, hx.1⟩).le
  apply (setIntegral_mono_on hh.int.integrableOn hi measurableSet_Ioc hm).trans
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hp.le, smul_eq_mul, mul_comm]

namespace Signed

variable {l t : ℝ}

lemma pulse_le (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t) (x : ℝ) :
    pulse h l t x ≤ 1+t := by
  by_cases hx : x ∈ Set.Ioc (0:ℝ) l
  · obtain ⟨⟨_, _, hp⟩,_⟩ := pulse_basic hh hl ht
    rw [pulse_point hh hl ht hx]
    exact add_le_add_right (mul_le_of_le_one_right ht.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn hh hp.nn x)))) _
  · simp [pulse, hx]; linarith

lemma pulse_integral_le (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t) :
    (∫ x, pulse h l t x) ≤ l + l*t := by
  have hi := (pulse_basic hh hl ht).2.1
  have hm := integral_mono hi ((segment_int 0 l).const_mul (1+t)) (fun x => by
    by_cases hx : x ∈ Set.Ioc (0:ℝ) l
    · simpa only [segment, Set.indicator_of_mem hx, mul_one] using pulse_le hh hl ht x
    · simp [pulse, segment, hx])
  rw [integral_const_mul, segment, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left hl.le, smul_eq_mul, mul_one] at hm
  linarith

lemma pulse_loss (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    future h (pulse h l t) x ≤ (1+t) * ∫ r in Set.Ioc (0 : ℝ) l, h r := by
  obtain ⟨⟨_, _, hp⟩,_⟩ := pulse_basic hh hl ht
  let f := (Set.Ioc (0 : ℝ) l).indicator h
  have he : (∫ r in Set.Ioc (0:ℝ) l, h r) = ∫ r in Set.Ioi (0:ℝ), f r := by
    unfold f; rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  rw [he, mul_comm, ← integral_mul_const]
  refine setIntegral_mono_on (future_int hh hp x)
    ((hh.int.indicator measurableSet_Ioc).restrict.mul_const _) measurableSet_Ioi ?_
  intro r hr
  change h r * pulse h l t (x+r) ≤ f r * (1+t)
  by_cases hr' : r ≤ l
  · rw [show f r = h r from Set.indicator_of_mem (show r ∈ Set.Ioc 0 l from ⟨hr,hr'⟩) _]
    exact mul_le_mul_of_nonneg_left (pulse_le hh hl ht _) (hh.nn _)
  · have hxr : ¬ x+r ≤ l := by linarith
    simp [f, pulse, hr', hxr]

lemma pulse_integral_ge (hh : IsCurve h) (hl : 0 < l) (ht : 0 < t)
    {R : ℝ} (hb : (1+t) * (∫ r in Set.Ioc (0:ℝ) l, h r) ≤ R) :
    l*t*(1-R) ≤ ∫ x, pulse h l t x := by
  obtain ⟨⟨_, _, hp⟩, hi, _⟩ := pulse_basic hh hl ht
  have hm := integral_mono ((segment_int 0 l).const_mul (t*(1-R))) hi (fun x => by
    by_cases hx : x ∈ Set.Ioc (0:ℝ) l
    · simp only [segment, Set.indicator_of_mem hx, mul_one]
      rw [pulse_point hh hl ht hx]
      apply le_trans _ (le_add_of_nonneg_left zero_le_one)
      apply mul_le_mul_of_nonneg_left _ ht.le
      linarith [Real.add_one_le_exp (-future h (pulse h l t) x), pulse_loss hh hl ht hx.1]
    · simpa [segment, hx] using hp.nn x)
  rw [integral_const_mul, segment, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc, sub_zero, max_eq_left hl.le, smul_eq_mul, mul_one] at hm
  linarith

lemma vary_short {L : ℕ → ℝ} (hh : IsCurve h) (hp : ∀ n, 0 < L n)
    (hl : Tendsto L atTop (𝓝 0)) :
    ShortPulses (fun n => pulse h (L n) ((n+1:ℝ)/L n)) := by
  have ht (n : ℕ) : 0 < (n+1:ℝ)/L n := div_pos (by positivity) (hp n)
  refine ⟨fun n => pulse_basic hh (hp n) (ht n), ?_, ?_⟩
  · intro δ hd
    filter_upwards [hl.eventually (gt_mem_nhds hd)] with n hn
    intro x hx
    have hxl : ¬ x ≤ L n := (lt_trans hn hx).not_ge
    simp [pulse, hxl]
  · obtain ⟨M,hM⟩ := hh.2.2.2.1
    apply tendsto_atTop.2
    intro R
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (R / Real.exp (-(M * R))))] with n hn
    apply (large_pulse hh (hp n) (ht n) hM _).le
    rw [mul_div_cancel₀ _ (hp n).ne', ← div_lt_iff₀ (Real.exp_pos _)]
    exact lt_trans hn (lt_add_one _)

lemma vary_matched [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    {L : ℕ → ℝ} (hp : ∀ n, 0 < L n) :
    MatchedPulses P B h (fun n => pulse h (L n) ((n+1:ℝ)/L n))
      P' B' g (fun n => pulse g (L n) ((n+1:ℝ)/L n)) := by
  intro n T a b hT ha _ _ m i hm hi u v hu hv
  have ht : -(1/2 : ℝ) < (n+1:ℝ)/L n :=
    lt_trans (by norm_num : -(1/2 : ℝ) < 0) (div_pos (by positivity) (hp n))
  obtain ⟨hc, hs⟩ := test_box (b := b) ha hm hi
  rw [past_identify hh hc (hp n) ht hu, past_identify hg hc (hp n) ht hv]
  exact signed_equality hB hB' hh hg hlaw (ordinary_box hc) (hp n) ht
    ⟨T,hT,fun x hx => by simp [ordinary, show x ≤ 0 by linarith, hs x hx]⟩

lemma small_mass (hh : IsCurve h) (hs : SmallInitialAverage h) :
    ∃ L : ℕ → ℝ, (∀ n, 0 < L n) ∧ Tendsto L atTop (𝓝 0) ∧
      ∀ n : ℕ, n - 1 ≤ (∫ x, pulse h (L n) ((n+1:ℝ)/L n) x) ∧
        ∀ g, IsCurve g → (∫ x, pulse g (L n) ((n+1:ℝ)/L n) x) ≤ n + 2 := by
  choose L hp hl hd using fun n : ℕ =>
    hs (1/(n+1:ℝ)^2) (1/(n+1:ℝ)) (by positivity) (by positivity)
  refine ⟨L, hp, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hp n).le) hl, fun n => ?_⟩
  have ht := div_pos (by positivity : 0 < (n+1:ℝ)) (hp n)
  have h1 := (hl n).trans (one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num)
    (show (1:ℝ) ≤ n+1 by simp))
  rw [one_div_one] at h1
  constructor
  · have hb : (1 + (n+1:ℝ)/L n) * (∫ r in Set.Ioc (0:ℝ) (L n), h r) ≤ 2/(n+1:ℝ) := by
      apply (mul_le_mul_of_nonneg_left (hd n) (by linarith : 0 ≤ 1 + (n+1:ℝ)/L n)).trans
      have hn := hp n
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    apply le_trans _ (pulse_integral_ge hh (hp n) ht hb)
    rw [mul_div_cancel₀ _ (hp n).ne', mul_sub, mul_one,
      mul_div_cancel₀ _ (by positivity : (n+1:ℝ) ≠ 0)]
    linarith
  · intro g hg
    apply (pulse_integral_le hg (hp n) ht).trans
    rw [mul_div_cancel₀ _ (hp n).ne']
    linarith

end Signed

lemma SmallInitialAverage.le [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hs : SmallInitialAverage h) (hB : IsStationaryBackground P B)
    (hB' : IsStationaryBackground P' B') (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g) {t : ℝ} (ht : 0 < t) : h t ≤ g t := by
  obtain ⟨L,hp,hl,hm⟩ := Signed.small_mass hh hs
  have ha := Signed.vary_short hh hp hl
  have hb := Signed.vary_short hg hp hl
  have hc := (Signed.vary_matched hB hB' hh hg hlaw hp).swap.compare hB' hB hg hh hb ha
  by_contra! hn
  let ε := (h t - g t)/4
  have he : 0 < ε := by unfold ε; linarith
  have he1 : 0 < h t - ε := by unfold ε; linarith [hg.nn t]
  have he2 : 0 < g t + 2*ε := by linarith [hg.nn t]
  have he3 : 0 < (h t - ε) - (g t + 2*ε) := by unfold ε; linarith
  obtain ⟨n, hn', hn''⟩ := ((hc.eventual hb.2.2 ht he).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      (((h t - ε) + 2*(g t + 2*ε)) / ((h t - ε) - (g t + 2*ε)))))).exists
  have h1 := (div_lt_iff₀ he3).mp hn''
  have h2 := (mul_le_mul_of_nonneg_left (hm n).1 he1.le).trans
    (hn'.trans (mul_le_mul_of_nonneg_left ((hm n).2 g hg) he2.le))
  linarith

lemma SmallInitialAverage.of_le {f : ℝ → ℝ} (hs : SmallInitialAverage h)
    (hh : IsCurve h) (hf : IsCurve f) (hle : ∀ x, 0 < x → f x ≤ h x) :
    SmallInitialAverage f := by
  intro ε δ he hd
  obtain ⟨l, hl, hδ, hi⟩ := hs ε δ he hd
  exact ⟨l, hl, hδ, (setIntegral_mono_on hf.int.integrableOn hh.int.integrableOn
    measurableSet_Ioc (fun x hx => hle x hx.1)).trans hi⟩

lemma SmallInitialAverage.scale {f : ℝ → ℝ} {p : ℝ} (hs : SmallInitialAverage h)
    (hp : 0 < p) (he : ∀ t, 0 < t → f t = p * h t) : SmallInitialAverage f := by
  intro ε δ hε hδ
  obtain ⟨l, hl, hδ', hi⟩ := hs (ε/p) δ (div_pos hε hp) hδ
  refine ⟨l, hl, hδ', ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x => p * h x)
    (fun x hx => he x hx.1), integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hi hp.le).trans
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']

lemma identify_of_small_initial_average [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hs : SmallInitialAverage h) (hn : ∃ t, 0 < t ∧ 0 < h t) :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧ SameBackground P B P' B' := by
  have hle {t} (ht : 0 < t) := hs.le hB hB' hh hg hlaw ht
  obtain ⟨t, ht, hp⟩ := hn
  obtain ⟨p, hpos, he⟩ := proportional_of_same_timing hB hB' hh hg hlaw
    ⟨t, ht, hp⟩ ⟨t, ht, hp.trans_le (hle ht)⟩
  have hs' := hs.scale hpos he
  exact identify_of_eq hB hB' hh hlaw (hh.ext_pos hg fun x hx =>
    le_antisymm (hle hx) (hs'.le hB' hB hg hh hlaw.swap hx))
lemma positive_initial_mass (hs : ¬ SmallInitialAverage h) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ l : ℝ, 0 < l → l ≤ δ →
      ε*l < ∫ r in Set.Ioc (0:ℝ) l, h r := by
  unfold SmallInitialAverage at hs
  push Not at hs
  exact hs

namespace Signed

/-- Solutions with one finite window on which the test can be negative. -/
structure Solution (h c : ℝ → ℝ) (l t : ℝ) (u : ℝ → ℝ) : Prop where
  box : ∃ M, Box M u
  tail : ∀ x, l < x → u x = 0
  eqn : u = update h (realWire c l t) u

variable {c : ℝ → ℝ} {l t : ℝ} {u v : ℝ → ℝ}

lemma real_solution (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t) :
    Solution h c l t (realV h c l t) := by
  obtain ⟨M, _, hb⟩ := real_box hh hc hl ht
  refine ⟨⟨M,hb⟩, fun x hx => ?_, real_eq hh hc hl ht⟩
  obtain ⟨_, _, _, hS, hr⟩ := regular_near hh hc l ht
  have hm : limitV h c l t x = 0 := tendsto_nhds_unique
    (iter_tendsto hh hc hl (hr _ hS) x)
    (tendsto_const_nhds.congr fun n => (iter_tail _ _ _ hl n hx).symm)
  simp [realV, hm]

lemma Solution.unique (hu : Solution h c l t u) (hv : Solution h c l t v)
    (hh : IsCurve h) (hc : Box 1 c) : u = v := by
  let C := max 1 ‖(t : ℂ)‖
  obtain ⟨θ⟩ := has_tilt hh C l
  obtain ⟨A, ha⟩ := hu.box
  obtain ⟨B, hb⟩ := hv.box
  let V := fun x => (u x : ℂ)
  let W := fun x => (v x : ℂ)
  have hg : Good (max A B) V :=
    ⟨Complex.measurable_ofReal.comp ha.meas, ha.nn, fun x => by
      simpa [V, Real.norm_eq_abs, abs_of_nonneg (ha.nn x)] using
        (ha.ub x).trans (le_max_left A B)⟩
  have hj : Good (max A B) W :=
    ⟨Complex.measurable_ofReal.comp hb.meas, hb.nn, fun x => by
      simpa [W, Real.norm_eq_abs, abs_of_nonneg (hb.nn x)] using
        (hb.ub x).trans (le_max_right A B)⟩
  have hz := wire_bound hc (show ‖(t : ℂ)‖ ≤ C from le_max_right _ _) (le_max_left _ _) l
  have ev : V = step h (wire c l t) V := by
    ext x : 1
    exact (congrArg Complex.ofReal (congrFun hu.eqn x)).trans (step_real _ _ _ _ _ _).symm
  have ew : W = step h (wire c l t) W := by
    ext x : 1
    exact (congrArg Complex.ofReal (congrFun hv.eqn x)).trans (step_real _ _ _ _ _ _).symm
  let K := 2 * max A B / θ.δ
  have hnn : 0 ≤ 2 * max A B :=
    mul_nonneg (by norm_num) ((norm_nonneg _).trans (hg.ub 0))
  have hK := div_nonneg hnn θ.pos.le
  have he (n : ℕ) (x : ℝ) : ‖V x - W x‖ ≤ K * θ.α^n * θ.w x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, mul_one]
      rcases le_or_gt x l with hx | hx
      · apply (norm_sub_le _ _).trans
        calc
          _ ≤ 2 * max A B := by linarith [hg.ub x, hj.ub x]
          _ ≤ K * θ.w x := by
            unfold K
            rw [div_mul_eq_mul_div, le_div_iff₀ θ.pos]
            exact mul_le_mul_of_nonneg_left (θ.lower x hx) hnn
      · simp only [V, W, hu.tail x hx, hv.tail x hx, sub_self, norm_zero]
        exact mul_nonneg hK (θ.box.nn x)
    | succ n ih =>
      rw [ev, ew, pow_succ, ← mul_assoc]
      exact step_dist hh θ hg hj hz (mul_nonneg hK (pow_nonneg θ.nn n)) ih x
  funext x
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one θ.nn θ.lt).const_mul K).mul_const (θ.w x)
  have h0 : ‖V x - W x‖ ≤ 0 := by
    simpa using ge_of_tendsto ht (Eventually.of_forall fun n => he n x)
  exact Complex.ofReal_injective (sub_eq_zero.mp (norm_le_zero_iff.mp h0))

lemma solution_int (hh : IsCurve h) (hc : Box 1 c) (hl : 0 < l)
    (ht : -(1/2 : ℝ) < t) (hpas : ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, x ≤ -T → c x = 1) :
    Integrable (realV h c l t) volume := by
  obtain ⟨C, _, _, hS, hr⟩ := regular_near hh hc l ht
  obtain ⟨v, _, hi, hb⟩ := limit_envelope hh hc hl hpas C (hr t hS).one
  obtain ⟨_, _, hv⟩ := real_box hh hc hl ht
  apply hi.mono' hv.meas.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hb t (hr t hS) x)

lemma zero_real (hc : Box 1 c) (hl : 0 < l) (ht : -(1/2 : ℝ) < t)
    (hz : IsCurve (fun _ => 0)) :
    realV (fun _ => 0) c l t = complTest (realWire c l t) := by
  funext x
  simpa [update, future, complTest] using congrFun (real_eq hz hc hl ht) x

end Signed

namespace Signed

/-- The affine interpolation is only needed on the two pulse intervals.
The gap is a zero test. -/
def two (l s u v : ℝ) (x : ℝ) :=
  if x ≤ 0 then (1 : ℝ) else if x ≤ l then u else if x ≤ s then 0 else v

variable {l s u v : ℝ}

lemma two_box (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    Box 1 (two l s u v) := by
  refine ⟨measurable_const.piecewise measurableSet_Iic (measurable_const.piecewise
    measurableSet_Iic (measurable_const.piecewise measurableSet_Iic measurable_const)), ?_, ?_⟩
  · intro x
    unfold two
    split_ifs <;> first | exact hu.1 | exact hv.1 | simp
  · intro x
    unfold two
    split_ifs <;> first | exact hu.2 | exact hv.2 | simp

lemma two_past (l s u v : ℝ) : ∃ T : ℝ, 0 < T ∧ ∀ x, x ≤ -T → two l s u v x = 1 := by
  exact ⟨1, zero_lt_one, fun x hx => by simp [two, show x ≤ 0 by linarith]⟩

lemma two_form (hl : 0 < l) (hs : l < s) (t u v : ℝ) :
    complTest (realWire (two l s u v) (s+l) t) =
      combination ![0,0,s] ![s+l,l,s+l] ![1,t*u,t*v] := by
  ext x
  have hsl : s < s+l := lt_add_of_pos_right _ hl
  have hls : l < s+l := hs.trans hsl
  simp only [complTest, realWire, two, combination, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, segment, Set.indicator, Set.mem_Ioc]
  rcases le_or_gt x 0 with h0|h0
  · simp [h0, h0.not_gt, (h0.trans (hl.trans hs).le).not_gt]
  rcases le_or_gt x l with h1|h1
  · have h2 := h1.trans hs.le
    simp [h0.not_ge, h0, h1, h2.not_gt, h2.trans hsl.le]
  rcases le_or_gt x s with h2|h2
  · simp [h0.not_ge, h0, h1.not_ge, h2, h2.not_gt, h2.trans hsl.le]
  rcases le_or_gt x (s+l) with h3|h3
  · simp [h0.not_ge, h0, h1.not_ge, h2.not_ge, h2, h3]
  · simp [h0.not_ge, h1.not_ge, h3.not_ge]

lemma two_reflection [IsProbabilityMeasure P] (hB : IsBackground P B)
    (hl : 0 < l) (hs : l < s) (t u v : ℝ) :
    (∫ ω, weight B (complTest (realWire (two l s u v) (s+l) t)) ω ∂P) =
      ∫ ω, weight B (complTest (realWire (two l s v u) (s+l) t)) ω ∂P := by
  let a : Fin 3 → ℝ := ![0,0,s]
  let b : Fin 3 → ℝ := ![s+l,l,s+l]
  let a' := fun i => -b i + (s+l)
  let b' := fun i => -a i + (s+l)
  have ha : a' = ![0,s,0] := by
    funext i; fin_cases i <;> simp [a',b]
  have hb : b' = ![s+l,s+l,l] := by
    funext i; fin_cases i <;> simp [b',a]
  have he : combination ![0,0,s] ![s+l,l,s+l] ![1,t*v,t*u] =
      combination a' b' ![1,t*u,t*v] := by
    rw [ha,hb]
    ext x
    simp [combination, Fin.sum_univ_succ]
    ring
  rw [two_form hl hs, two_form hl hs, he, interval_transform hB.1, interval_transform hB.1]
  have he' : intervalLaw P B a' b' = intervalLaw P B a b :=
    (hB.1.2.2.2 3 (fun i => -b i) (fun i => -a i) (s+l)).trans (hB.2 3 a b)
  rw [he']

lemma reflect_zero [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    (hl : 0 < l) (hs : l < s) {t : ℝ} (ht : 0 ≤ t)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    (∫ ω, weight B (realV h (two l s u v) (s+l) t) ω ∂P) =
      ∫ ω, weight B (realV h (two l s v u) (s+l) t) ω ∂P := by
  have hp := add_pos (hl.trans hs) hl
  have ht' : -(1/2:ℝ) < t := by linarith
  rw [signed_equality hB hB'.1 hh hg hlaw (two_box hu hv) hp ht' (two_past _ _ _ _),
    signed_equality hB hB'.1 hh hg hlaw (two_box hv hu) hp ht' (two_past _ _ _ _),
    zero_real (two_box hu hv) hp ht' hg, zero_real (two_box hv hu) hp ht' hg]
  exact two_reflection hB' hl hs t u v

end Signed

section LocalRates

variable [IsProbabilityMeasure P]

lemma local_paths (hB : IsStationaryBackground P B) :
    ∀ᵐ ω ∂P, LocallyIntegrable (B ω) volume := by
  have hp (n : ℕ) := mass_int hB (-n) n
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact ⟨Set.Ioc (-n) n, Ioc_mem_nhds (abs_lt.mp hn).1 (abs_lt.mp hn).2, hω n⟩

def oscillation (B : Ω → ℝ → ℝ) (d : ℝ) (p : Ω × ℝ) :=
  d⁻¹ * ∫ y in Set.Ioc p.2 (p.2+d), ‖B p.1 y - B p.1 p.2‖

omit [IsProbabilityMeasure P] in
lemma measurable_oscillation (hB : IsStationaryBackground P B) (d : ℝ) :
    Measurable (oscillation B d) := by
  let s : Set ((Ω × ℝ) × ℝ) := {z | z.1.2 < z.2 ∧ z.2 ≤ z.1.2+d}
  have hs : MeasurableSet s :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.snd.add measurable_const))
  let f := fun z : (Ω × ℝ) × ℝ => ‖B z.1.1 z.2 - B z.1.1 z.1.2‖
  have hf : Measurable f :=
    ((hB.1.comp (measurable_fst.fst.prodMk measurable_snd)).sub
      (hB.1.comp measurable_fst)).norm
  have hm : Measurable (fun p => ∫ y, s.indicator f (p,y)) :=
    (hf.indicator hs).stronglyMeasurable.integral_prod_right'.measurable
  have he : oscillation B d = fun p => d⁻¹ * ∫ y, s.indicator f (p,y) := by
    ext p
    unfold oscillation
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact measurable_const.mul hm

variable {d : ℕ → ℝ}

lemma regular_times (hB : IsStationaryBackground P B) (hd : ∀ n, 0 < d n)
    (ht : Tendsto d atTop (𝓝 0)) :
    ∀ᵐ x : ℝ, ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (d n) (ω,x)) atTop (𝓝 0) := by
  have hm := measurableSet_tendsto_fun (l := atTop)
    (fun n => measurable_oscillation hB (d n)) (measurable_const (a := (0:ℝ)))
  apply (Measure.ae_ae_comm (p := fun ω x =>
    Tendsto (fun n => oscillation B (d n) (ω,x)) atTop (𝓝 0)) hm).mp
  filter_upwards [local_paths hB] with ω hω
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 1).ae_tendsto_average_norm_sub hω]
    with x hx
  have hy : Tendsto (fun n => x + d n) atTop (𝓝[>] x) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using ht.const_add x, Eventually.of_forall fun n => lt_add_of_pos_right _ (hd n)⟩
  apply (hx.comp (x.tendsto_Icc_vitaliFamily_right.comp hy)).congr
  intro n
  simp [Function.comp, setAverage_eq, Real.volume_real_Icc, max_eq_left (hd n).le,
    smul_eq_mul, integral_Icc_eq_integral_Ioc, oscillation]

end LocalRates

section Concentration
variable {d : ℕ → ℝ} {s : ℝ} {ω : Ω}

omit [MeasurableSpace Ω] in
lemma concentrate (hω : LocallyIntegrable (B ω) volume)
    (hr : Tendsto (fun n => oscillation B (d n) (ω,s)) atTop (𝓝 0))
    {a : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (a n)) {K : ℝ}
    (hb : ∀ n x, x ∈ Set.Ioc s (s+d n) → ‖a n x‖ ≤ K * (d n)⁻¹) :
    Tendsto (fun n => (∫ x in Set.Ioc s (s+d n), B ω x * a n x) -
      B ω s * (∫ x in Set.Ioc s (s+d n), a n x)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => K * oscillation B (d n) (ω,s)) atTop (𝓝 0) := by
    simpa using hr.const_mul K
  apply squeeze_zero_norm _ ht
  intro n
  let S := Set.Ioc s (s+d n)
  have hi : IntegrableOn (B ω) S volume :=
    (hω.integrableOn_isCompact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ => B ω s) S volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hg : ∀ᵐ x ∂volume.restrict S, ‖a n x‖ ≤ K * (d n)⁻¹ :=
    (ae_restrict_mem measurableSet_Ioc).mono (hb n)
  rw [← integral_const_mul,
    ← integral_sub (hi.mul_bdd (hm n).aestronglyMeasurable hg)
      (hc.mul_bdd (hm n).aestronglyMeasurable hg)]
  unfold oscillation
  dsimp only
  rw [← mul_assoc, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi.sub hc).norm.const_mul _)
  filter_upwards [hg] with x hx
  rw [← sub_mul, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

omit [MeasurableSpace Ω] in
lemma concentrate_mass (hω : LocallyIntegrable (B ω) volume)
    (hr : Tendsto (fun n => oscillation B (d n) (ω,s)) atTop (𝓝 0))
    {a : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (a n)) {K : ℝ}
    (hb : ∀ n x, x ∈ Set.Ioc s (s+d n) → ‖a n x‖ ≤ K * (d n)⁻¹)
    {A : ℝ} (ha : Tendsto (fun n => ∫ x in Set.Ioc s (s+d n), a n x) atTop (𝓝 A)) :
    Tendsto (fun n => ∫ x in Set.Ioc s (s+d n), B ω x * a n x) atTop (𝓝 (B ω s * A)) := by
  simpa using (concentrate hω hr hm hb).add (ha.const_mul (B ω s))

omit [MeasurableSpace Ω] in
lemma mass_limit (hω : LocallyIntegrable (B ω) volume)
    (hr : Tendsto (fun n => oscillation B (d n) (ω,s)) atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) :
    Tendsto (fun n => intervalMass B s (s+d n) ω * (d n)⁻¹) atTop (𝓝 (B ω s)) := by
  have hm (n : ℕ) : Measurable (fun _ : ℝ => (d n)⁻¹) := measurable_const
  have hb (n : ℕ) (x : ℝ) (_ : x ∈ Set.Ioc s (s+d n)) : ‖(d n)⁻¹‖ ≤ 1 * (d n)⁻¹ := by
    simp [Real.norm_eq_abs, abs_of_pos (hd n)]
  have he : Tendsto (fun n => ∫ _ in Set.Ioc s (s+d n), (d n)⁻¹) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro n
    rw [setIntegral_const, Real.volume_real_Ioc, add_sub_cancel_left, max_eq_left (hd n).le,
      smul_eq_mul, mul_inv_cancel₀ (hd n).ne']
  simpa only [integral_mul_const, mul_one, intervalMass] using concentrate_mass hω hr hm hb he

end Concentration

def RateTime (P : Measure Ω) (B : Ω → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (Signed.width n) (ω,x)) atTop (𝓝 0)

lemma ae_rate_time [IsProbabilityMeasure P] (hB : IsStationaryBackground P B) :
    ∀ᵐ x : ℝ, RateTime P B x :=
  regular_times hB (fun n => by unfold Signed.width; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat

lemma mass_meas (hB : IsStationaryBackground P B) (l r : ℝ) :
    Measurable (intervalMass B l r) := by
  rw [← pairing_segment]
  exact pair_meas hB (segment_box l r).meas

lemma rate_meas (hB : IsStationaryBackground P B) (x : ℝ) :
    Measurable (fun ω => B ω x) := hB.1.comp (measurable_id.prodMk measurable_const)

section RateLaws

variable [IsProbabilityMeasure P] {k : ℕ}

lemma rate_law_limit (hB : IsStationaryBackground P B) {x : Fin k → ℝ}
    (hx : ∀ i, RateTime P B (x i)) (f : BoundedContinuousFunction (Fin k → ℝ) ℝ) :
    Tendsto (fun n =>
      ∫ z, f (fun i => z i * (Signed.width n)⁻¹)
      ∂intervalLaw P B x (fun i => x i + Signed.width n))
      atTop (𝓝 (∫ ω, f (fun i => B ω (x i)) ∂P)) := by
  let A := fun n ω i => intervalMass B (x i) (x i + Signed.width n) ω * (Signed.width n)⁻¹
  have hm (n) : Measurable (A n) :=
    Measurable.of_eval fun i => (mass_meas hB _ _).mul measurable_const
  have hE (n : ℕ) :
      (∫ z, f (fun i => z i * (Signed.width n)⁻¹)
        ∂intervalLaw P B x (fun i => x i + Signed.width n)) = ∫ ω, f (A n ω) ∂P := by
    have hM : Measurable (fun ω i => intervalMass B (x i) (x i + Signed.width n) ω) :=
      Measurable.of_eval fun _ => mass_meas hB _ _
    have hf : Measurable (fun z : Fin k → ℝ => f (fun i => z i * (Signed.width n)⁻¹)) :=
      f.continuous.measurable.comp (Measurable.of_eval fun i =>
        (measurable_pi_apply i).mul measurable_const)
    exact integral_map hM.aemeasurable hf.aestronglyMeasurable
  simp_rw [hE]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun n => (f.continuous.measurable.comp (hm n)).aestronglyMeasurable) (integrable_const _)
  · exact fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _
  · have h1 := ae_all_iff.mpr (fun i => show ∀ᵐ ω ∂P,
        Tendsto (fun n => oscillation B (Signed.width n) (ω,x i)) atTop (𝓝 0) from hx i)
    filter_upwards [h1, local_paths hB] with ω hω hw
    have ht : Tendsto (fun n => A n ω) atTop (𝓝 (fun i => B ω (x i))) :=
      tendsto_pi_nhds.mpr fun i => mass_limit hw (hω i)
        (fun n => by unfold Signed.width; positivity)
    exact (f.continuous.tendsto _).comp ht

lemma rate_law (hB : IsStationaryBackground P B) {x y : Fin k → ℝ}
    (hx : ∀ i, RateTime P B (x i)) (hy : ∀ i, RateTime P B (y i))
    (he : ∀ w : ℝ, intervalLaw P B x (fun i => x i + w) =
      intervalLaw P B y (fun i => y i + w)) :
    P.map (fun ω i => B ω (x i)) = P.map (fun ω i => B ω (y i)) := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hm (z : Fin k → ℝ) : Measurable (fun ω i => B ω (z i)) :=
    Measurable.of_eval fun i => rate_meas hB (z i)
  rw [integral_map (hm x).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map (hm y).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  apply tendsto_nhds_unique (rate_law_limit hB hx f)
  simp_rw [he]
  exact rate_law_limit hB hy f

lemma rate_reflected (hB : IsBackground P B) {x y : Fin k → ℝ} {a : ℝ}
    (hx : ∀ i, RateTime P B (x i)) (hy : ∀ i, RateTime P B (y i))
    (he : ∀ i, y i = a - x i) :
    P.map (fun ω i => B ω (x i)) = P.map (fun ω i => B ω (y i)) := by
  apply rate_law hB.1 hx hy
  intro w
  have h1 := hB.1.2.2.2 k (fun i => -(x i + w)) (fun i => -x i) (a+w)
  rw [hB.2 k x (fun i => x i + w)] at h1
  have h2 : (fun i => -(x i + w) + (a+w)) = y := by ext i; rw [he]; ring
  have h3 : (fun i => -x i + (a+w)) = (fun i => y i + w) := by ext i; rw [he]; ring
  rw [h2,h3] at h1
  exact h1.symm

end RateLaws

def translate (B : Ω → ℝ → ℝ) (a : ℝ) (ω : Ω) (s : ℝ) := B ω (s+a)

omit [MeasurableSpace Ω] in
lemma translate_mass (B : Ω → ℝ → ℝ) (a l r : ℝ) :
    intervalMass (translate B a) l r = intervalMass B (l+a) (r+a) := by
  ext ω
  unfold intervalMass
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self ((Set.Ioc (l+a) (r+a)).indicator (B ω)) a]
  simp [Set.indicator, translate]

lemma translate_law (hB : IsStationaryBackground P B) (a : ℝ) (k : ℕ) (l r : Fin k → ℝ) :
    intervalLaw P (translate B a) l r = intervalLaw P B l r := by
  unfold intervalLaw
  simp_rw [translate_mass]
  exact hB.2.2.2 k l r a

lemma IsStationaryBackground.translate_by (hB : IsStationaryBackground P B) (a : ℝ) :
    IsStationaryBackground P (translate B a) := by
  refine ⟨hB.1.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)),
    fun ω x => hB.2.1 ω (x+a), ?_, fun k l r b => ?_⟩
  · obtain ⟨β, hp, he⟩ := hB.2.2.1
    exact ⟨β, hp, (measurePreserving_add_right volume a).quasiMeasurePreserving.ae he⟩
  · rw [translate_law hB, translate_law hB, hB.2.2.2 k l r b]

lemma IsBackground.translate_by (hB : IsBackground P B) (a : ℝ) :
    IsBackground P (translate B a) := by
  refine ⟨hB.1.translate_by a, fun k l r => ?_⟩
  rw [translate_law hB.1, translate_law hB.1, hB.2 k l r]

omit [MeasurableSpace Ω] in
lemma translate_weight (B : Ω → ℝ → ℝ) (v : ℝ → ℝ) (a : ℝ) :
    weight (translate B a) v = weight B (fun x => v (x-a)) := by
  ext ω
  unfold weight
  rw [← integral_add_right_eq_self (fun x => B ω x * v (x-a)) a]
  simp [translate]

lemma shift_family {z F : ℝ → ℝ} (hf : IsFamily h z F) (a : ℝ) :
    IsFamily h (fun x => z (x-a)) (fun x => F (x-a)) := by
  refine ⟨hf.1.comp (measurable_id.sub measurable_const), fun x => hf.2.1 (x-a), fun x => ?_⟩
  change F (x-a) = z (x-a) * _
  simpa only [show ∀ r, x-a+r = x+r-a by intro r; ring] using hf.2.2 (x-a)

lemma SameTiming.translate_by (hlaw : SameTiming P B h P' B' g) (a : ℝ) :
    SameTiming P (translate B a) h P' (translate B' a) g := by
  intro z hz F G hf hg
  obtain ⟨R, hp, hw⟩ := hz.2.2
  have hzt : IsTest (fun x => z (x-a)) := by
    refine ⟨hz.1.comp (measurable_id.sub measurable_const), fun x => hz.2.1 (x-a),
      R+|a|, add_pos_of_pos_of_nonneg hp (abs_nonneg _), fun x hx => hw _ ?_⟩
    linarith [abs_sub_abs_le_abs_sub x a]
  unfold generatingValue
  rw [translate_weight, translate_weight]
  exact hlaw _ hzt _ _ (shift_family hf a) (shift_family hg a)

namespace PastMap

variable {f g u v : ℝ → ℝ}

structure Source (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  int : Integrable f volume

lemma Source.add (hf : Source f) (hg : Source g) : Source (fun x => f x + g x) :=
  ⟨hf.meas.add hg.meas, fun x => add_nonneg (hf.nn x) (hg.nn x), hf.int.add hg.int⟩

lemma Source.scale (hf : Source f) {a : ℝ} (ha : 0 ≤ a) : Source (fun x => a * f x) :=
  ⟨measurable_const.mul hf.meas, fun x => mul_nonneg ha (hf.nn x), hf.int.const_mul _⟩

lemma Source.future (hf : Source f) (hh : IsCurve h) : Source (QuakeTiming.future h f) :=
  ⟨future_meas hh hf.meas, future_nn hh hf.nn, (future_mass hh hf.meas hf.int).1⟩

lemma Source.atom (hh : IsCurve h) (s : ℝ) : Source (fun x => h (s-x)) := by
  refine ⟨hh.1.comp (measurable_const.sub measurable_id), fun _ => hh.nn _, ?_⟩
  simpa [sub_eq_add_neg] using (hh.int.comp_add_left s).comp_neg

def loss (x : ℝ) := 1 - Real.exp (-x)

lemma loss_nn {x} (hx : 0 ≤ x) : 0 ≤ loss x :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

lemma loss_upper (x : ℝ) : loss x ≤ x := by
  unfold loss; linarith [Real.add_one_le_exp (-x)]

lemma loss_inc : Monotone loss :=
  fun _ _ h => sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _

lemma loss_dist {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (hle : x ≤ y+d) :
    loss x ≤ loss y+d := by
  apply (loss_inc hle).trans
  unfold loss
  rw [neg_add, Real.exp_add]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-d)) (Real.exp_pos (-y)).le,
    mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)) hd]

def pastStep (h f u : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then loss (f x + future h u x) else 0

structure Sol (h f u : ℝ → ℝ) : Prop where
  box : Box 1 u
  int : Integrable u volume
  eqn : u = pastStep h f u

lemma exists_sol (hh : IsCurve h) (hf : Source f) : ∃ u, Sol h f u := by
  have step {u} (hu : Box 1 u) : Box 1 (pastStep h f u) := by
    refine ⟨(measurable_const.sub (hf.meas.add (future_meas hh hu.meas)).neg.exp).piecewise
      measurableSet_Iic measurable_const, fun x => ?_, fun x => ?_⟩
    · unfold pastStep; split
      · exact loss_nn (add_nonneg (hf.nn x) (future_nn hh hu.nn _))
      · exact le_rfl
    · unfold pastStep; split
      · exact sub_le_self _ (Real.exp_pos _).le
      · exact zero_le_one
  have mono {u v} (hu : Box 1 u) (hv : Box 1 v) (hl : u ≤ v) : pastStep h f u ≤ pastStep h f v := by
    intro x; unfold pastStep; split
    · exact loss_inc (add_le_add_right (future_mono hh hu hv hl x) _)
    · exact le_rfl
  have bd {u} (hu : Box 1 u) (x) : pastStep h f u x ≤ f x + future h u x := by
    unfold pastStep; split
    · exact loss_upper _
    · exact add_nonneg (hf.nn x) (future_nn hh hu.nn _)
  have ht {a : ℕ → ℝ → ℝ} {u} (ha : ∀ n, Box 1 (a n))
      (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (u x))) (x) :
      Tendsto (fun n => pastStep h f (a n) x) atTop (𝓝 (pastStep h f u x)) := by
    by_cases hx : x ≤ 0
    · simp only [pastStep, ite_eq_left hx, loss]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.add (future_lim hh ha hl x)).neg.rexp
    · simp only [pastStep, ite_eq_right hx]; exact tendsto_const_nhds
  obtain ⟨u,hu,hi,he⟩ := inc_solution hh zero_le_one hf.int hf.nn _ step mono bd ht
  exact ⟨u, hu, hi, he⟩

lemma future_error (hh : IsCurve h) (hu : Box 1 u) (hv : Box 1 v)
    {d : ℝ → ℝ} {K : ℝ} (hd : Box K d) (he : ∀ x, u x ≤ v x + d x) (x : ℝ) :
    future h u x ≤ future h v x + future h d x := by
  unfold future
  rw [← integral_add (future_int hh hv x) (future_int hh hd x)]
  apply integral_mono (future_int hh hu x) ((future_int hh hv x).add (future_int hh hd x))
  intro r
  simp only [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (he _) (hh.nn _)

lemma T_error (hh : IsCurve h) (hg : Source g) (hu : Box 1 u) (hv : Box 1 v)
    {d : ℝ → ℝ} {K : ℝ} (hd : Box K d) (he : ∀ x, u x ≤ v x + d x)
    (x : ℝ) {e : ℝ} (hn : 0 ≤ e) (hl : f x ≤ g x + e) :
    pastStep h f u x ≤ pastStep h g v x + (e + future h d x) := by
  have h1 := add_nonneg hn (future_nn hh hd.nn x)
  unfold pastStep
  split
  · exact loss_dist (add_nonneg (hg.nn x) (future_nn hh hv.nn x)) h1
      (by linarith [future_error hh hu hv hd he x])
  · simpa using h1

lemma compare (hh : IsCurve h) (hg : Source g) (hu : Box 1 u) (hv : Box 1 v)
    (he : u ≤ pastStep h g u) (he' : pastStep h g v ≤ v) : u ≤ v := by
  have hm (n : ℕ) (x) : u x ≤ v x + area h ^ n := by
    induction n generalizing x with
    | zero => rw [pow_zero]; linarith [hu.ub x, hv.nn x]
    | succ n ih =>
      have hd : Box (area h ^ n) (fun _ => area h ^ n) :=
        ⟨measurable_const, fun _ => pow_nonneg hh.area_nn n, fun _ => le_rfl⟩
      have h1 := T_error (f := g) hh hg hu hv hd ih x (le_refl 0) (by simp)
      rw [pow_succ']
      linarith [he x, he' x, future_bound hh hd x]
  intro x
  have ht := (tendsto_const_nhds (x := v x)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hh.area_nn hh.subcrit)
  simpa using ge_of_tendsto ht (Eventually.of_forall fun n => hm n x)

lemma Sol.mono (hh : IsCurve h) (hg : Source g)
    (hu : Sol h f u) (hv : Sol h g v) (hl : f ≤ g) : u ≤ v := by
  apply compare hh hg hu.box hv.box _ hv.eqn.ge
  intro x
  apply (congrFun hu.eqn x).le.trans
  unfold pastStep
  split
  · exact loss_inc (add_le_add_left (hl x) _)
  · exact le_rfl

lemma Sol.stability (hh : IsCurve h) (hf : Source f) (hg : Source g)
    (hu : Sol h f u) (hv : Sol h g v) :
    (∫ x, |u x - v x|) ≤ (∫ x, |f x - g x|) / (1-area h) := by
  let d := fun x => |u x - v x|
  have hd : Box 1 d := by
    refine ⟨continuous_abs.measurable.comp (hu.box.meas.sub hv.box.meas),
      fun _ => abs_nonneg _, fun x => abs_le.mpr ?_⟩
    constructor <;> linarith [hu.box.ub x, hu.box.nn x, hv.box.ub x, hv.box.nn x]
  have hi : Integrable d volume := (hu.int.sub hv.int).abs
  have he (x) : d x ≤ |f x - g x| + future h d x := by
    have h1 := T_error (f := f) hh hg hu.box hv.box hd
      (fun y => by unfold d; linarith [le_abs_self (u y - v y)]) x (abs_nonneg (f x-g x))
      (by linarith [le_abs_self (f x-g x)])
    have h2 := T_error (f := g) hh hf hv.box hu.box hd
      (fun y => by unfold d; linarith [neg_le_abs (u y - v y)]) x (abs_nonneg (f x-g x))
      (by linarith [neg_le_abs (f x-g x)])
    rw [← hu.eqn, ← hv.eqn] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨h1,h2⟩ := future_mass hh hd.meas hi
  have h3 := (hf.int.sub hg.int).abs
  have h4 := integral_mono hi (h3.add h1) he
  rw [integral_add' h3 h1, h2] at h4
  rw [le_div_iff₀ (sub_pos.mpr hh.subcrit)]
  change (∫ x, d x) * _ ≤ (∫ x, |(f-g) x|)
  linarith

lemma loss_concave (x y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    a * loss x + b * loss y ≤ loss (a*x+b*y) := by
  have h1 := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hs
  simp only [smul_eq_mul, mul_neg, ← neg_add] at h1
  unfold loss
  linarith

lemma Sol.mix {w q : ℝ → ℝ} {a b : ℝ} (hh : IsCurve h) (hq : Source q)
    (hu : Sol h f u) (hv : Sol h g v) (hw : Sol h q w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1)
    (he : ∀ x, a*f x + b*g x ≤ q x) :
    ∀ x, a*u x + b*v x ≤ w x := by
  let d := fun x => a*u x + b*v x
  have hd : Box 1 d := by
    refine ⟨(measurable_const.mul hu.box.meas).add (measurable_const.mul hv.box.meas),
      fun x => add_nonneg (mul_nonneg ha (hu.box.nn x)) (mul_nonneg hb (hv.box.nn x)), fun x => ?_⟩
    exact (add_le_add (mul_le_of_le_one_right ha (hu.box.ub x))
      (mul_le_of_le_one_right hb (hv.box.ub x))).trans_eq hs
  have hd' (x) : future h d x = a * future h u x + b * future h v x := by
    unfold future d
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((future_int hh hu.box x).const_mul a) ((future_int hh hv.box x).const_mul b)]
    apply integral_congr_ae
    exact ae_of_all _ fun r => by ring
  apply compare hh hq hd hw.box _ hw.eqn.ge
  intro x
  change a * u x + b * v x ≤ pastStep h q d x
  rw [congrFun hu.eqn x, congrFun hv.eqn x]
  unfold pastStep
  split
  · rw [hd']
    apply (loss_concave _ _ ha hb hs).trans
    exact loss_inc (by linarith [he x])
  · simp

def value (h f : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if he : ∃ u, Sol h f u then he.choose else fun _ => 0

lemma value_sol (hh : IsCurve h) (hf : Source f) : Sol h f (value h f) := by
  have he := exists_sol hh hf
  rw [value, dite_eq_left he]
  exact he.choose_spec

end PastMap

namespace PastMap

variable {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

/-- L¹ convergence for nonnegative functions is reduced to convergence of their masses. -/
lemma converge_of_mass (hf : ∀ n, Source (f n)) (hg : Source g)
    (ht : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hi : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (∫ x, g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x|) atTop (𝓝 0) := by
  let v := fun n x => min (f n x) (g x)
  have hm (n) : Measurable (v n) := (hf n).meas.min hg.meas
  have hb (n) : ∀ᵐ x, ‖v n x‖ ≤ g x := ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min ((hf n).nn x) (hg.nn x))]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ x, v n x) atTop (𝓝 (∫ x, g x)) := by
    apply tendsto_integral_of_dominated_convergence g (fun n => (hm n).aestronglyMeasurable)
      hg.int hb
    filter_upwards [ht] with x hx
    simpa using hx.min (tendsto_const_nhds (x := g x))
  have he (n) : (∫ x, |f n x - g x|) =
      (∫ x, f n x) + (∫ x, g x) - 2 * (∫ x, v n x) := by
    have hnn := hg.int.mono' (hm n).aestronglyMeasurable (hb n)
    rw [← integral_add' (hf n).int hg.int, ← integral_const_mul,
      ← integral_sub ((hf n).int.add hg.int) (hnn.const_mul 2)]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [Pi.add_apply, v]
    rcases le_total (f n x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp_rw [he]
  simpa [two_mul] using (hi.add_const (∫ x, g x)).sub (hlim.const_mul 2)

lemma value_limit (hh : IsCurve h) (hf : ∀ n, Source (f n)) (hg : Source g)
    (ht : Tendsto (fun n => ∫ x, |f n x - g x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |value h (f n) x - value h g x|) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun n => integral_nonneg fun x => abs_nonneg _)
    (fun n => Sol.stability hh (hf n) hg (value_sol hh (hf n)) (value_sol hh hg))
  simpa using ht.div_const (1-area h)

lemma curve_total (hh : IsCurve h) : (∫ x, h x) = area h := by
  unfold area
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    rcases le_or_gt x 0 with hx | hx
    · simp [hx.not_gt, hh.2.2.1 x hx]
    · simp [hx]

lemma atom_total (hh : IsCurve h) (s : ℝ) : (∫ x, h (s-x)) = area h := by
  simp_rw [sub_eq_add_neg]
  rw [integral_neg_eq_self (fun x => h (s+x)), integral_add_left_eq_self, curve_total hh]

structure Spike (f : ℕ → ℝ → ℝ) (s a : ℝ) : Prop where
  src : ∀ n, Source (f n)
  support : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, 0 < f n x → dist x s < δ
  mass : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 a)

variable {s a : ℝ}

lemma Spike.nn (hf : Spike f s a) : 0 ≤ a :=
  ge_of_tendsto hf.mass (Eventually.of_forall fun n => integral_nonneg (hf.src n).nn)

lemma Spike.test (hf : Spike f s a) {q : ℝ → ℝ} (hc : ContinuousAt q s)
    (hi : ∀ n, Integrable (fun x => q x * f n x) volume) :
    Tendsto (fun n => ∫ x, q x * f n x) atTop (𝓝 (q s * a)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε / (2 * (a+1)) :=
    div_pos he (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos hf.nn zero_lt_one))
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp hc _ hp
  filter_upwards [hf.support δ hd, hf.mass.eventually (gt_mem_nhds (lt_add_one a)),
    (hf.mass.const_mul (q s)).eventually (Metric.ball_mem_nhds _ (half_pos he))] with n hn h1 h2
  let b := ε / (2 * (a+1))
  have h3 : dist (∫ x, q x * f n x) (q s * ∫ x, f n x) ≤ b * (∫ x, f n x) := by
    rw [dist_eq_norm, ← integral_const_mul, ← integral_sub (hi n) ((hf.src n).int.const_mul _),
      ← integral_const_mul]
    apply norm_integral_le_of_norm_le ((hf.src n).int.const_mul b)
    refine ae_of_all _ fun x => ?_
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (f n x), abs_of_nonneg ((hf.src n).nn x)]
    rcases ((hf.src n).nn x).eq_or_lt with h0 | hx
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact (hδ (hn x hx)).le) hx.le
  apply (dist_triangle _ (q s * ∫ x, f n x) _).trans_lt
  have h4 : b * (a+1) = ε/2 := by
    have hpos := add_pos_of_nonneg_of_pos hf.nn zero_lt_one
    unfold b; field_simp
  have h5 : dist (q s * ∫ x, f n x) (q s * a) < ε/2 := h2
  linarith [mul_lt_mul_of_pos_left h1 hp]

lemma Spike.future_limit (hh : IsCurve h) (hf : Spike f s a) :
    Tendsto (fun n => ∫ x, |future h (f n) x - a*h (s-x)|) atTop (𝓝 0) := by
  apply converge_of_mass (fun n => (hf.src n).future hh) ((Source.atom hh s).scale hf.nn)
  · have hne : ∀ᵐ x : ℝ, x ≠ s := by simp [ae_iff]
    filter_upwards [hne] with x hx
    have hc : ContinuousAt (fun y => h (y-x)) s := by
      rcases lt_or_gt_of_ne hx with h1|h1
      · have h2 : ContinuousAt h (s-x) :=
          hh.2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr h1))
        exact h2.comp (f := fun y => y-x) (x := s) (continuousAt_id.sub continuousAt_const)
      · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
        filter_upwards [gt_mem_nhds h1] with y hy
        exact (hh.2.2.1 _ (sub_nonpos.mpr (le_of_lt hy))).symm
    have hi (n) : Integrable (fun y => h (y-x) * f n y) volume := by
      obtain ⟨M, hM⟩ := hh.2.2.2.1
      exact (hf.src n).int.bdd_mul (hh.1.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun y => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hh.nn _)] using hM (y-x))
    simp_rw [future_translate hh]
    rw [mul_comm a]
    exact hf.test hc hi
  · simp only [integral_const_mul, atom_total hh]
    have he (n) := (future_mass hh (hf.src n).meas (hf.src n).int).2
    simp_rw [he]
    rw [mul_comm a]
    exact hf.mass.const_mul _

lemma Spike.atom_limit (hh : IsCurve h) (hf : Spike f s a) :
    Tendsto (fun n => ∫ x, |value h (future h (f n)) x - value h (fun y => a*h (s-y)) x|)
      atTop (𝓝 0) :=
  value_limit hh (fun n => (hf.src n).future hh) ((Source.atom hh s).scale hf.nn)
    (hf.future_limit hh)

end PastMap

namespace PastMap

section Values
variable [IsProbabilityMeasure P] {f g : ℝ → ℝ}

lemma pair_bound (hB : IsStationaryBackground P B)
    (hf : Source f) (hg : Source g) :
    ∀ᵐ ω ∂P, |pairing B f ω - pairing B g ω| ≤ pairing B (fun x => |f x-g x|) ω := by
  filter_upwards [pairing_sub hB hf.meas hf.int hg.meas hg.int,
    pair_ae hB (hf.meas.sub hg.meas) (hf.int.sub hg.int)] with ω he hi
  rw [← he]
  have hm := norm_integral_le_integral_norm (fun x => B ω x * (f x-g x)) (μ := volume)
  simp_rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB.2.1 ω _)] at hm
  exact hm

lemma Source.weighted (hB : IsStationaryBackground P B) (hf : Source f) :
    Integrable (pairing B f) P := (pair_int hB hf.meas hf.int).integral_prod_left

lemma Sol.source (hu : Sol h f g) : Source g := ⟨hu.box.meas, hu.box.nn, hu.int⟩

omit [IsProbabilityMeasure P] in
lemma Source.pair_nn (hB : IsStationaryBackground P B) (hf : Source f) (ω : Ω) :
    0 ≤ pairing B f ω := integral_nonneg fun x => mul_nonneg (hB.2.1 ω x) (hf.nn x)

lemma Source.pair_add (hB : IsStationaryBackground P B) (hf : Source f) (hg : Source g) :
    ∀ᵐ ω ∂P, pairing B (fun x => f x+g x) ω = pairing B f ω + pairing B g ω := by
  filter_upwards [pair_ae hB hf.meas hf.int, pair_ae hB hg.meas hg.int] with ω h1 h2
  unfold pairing
  simp_rw [mul_add]
  exact integral_add h1 h2

lemma pair_limit (hB : IsStationaryBackground P B) {a : ℕ → ℝ → ℝ}
    (ha : ∀ n, Source (a n)) (hg : Source g)
    (ht : Tendsto (fun n => ∫ x, |a n x - g x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |pairing B (a n) ω - pairing B g ω| ∂P) atTop (𝓝 0) := by
  obtain ⟨β, _, hβ⟩ := mean_pair hB
  have hlim : Tendsto (fun n => β * ∫ x, |a n x - g x|) atTop (𝓝 0) := by
    simpa using ht.const_mul β
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => integral_nonneg fun x => abs_nonneg _)
  intro n
  have hf : Source (fun x => |a n x-g x|) :=
    ⟨continuous_abs.measurable.comp ((ha n).meas.sub hg.meas), fun _ => abs_nonneg _,
      ((ha n).int.sub hg.int).abs⟩
  exact (integral_mono_ae (((ha n).weighted hB).sub (hg.weighted hB)).abs
    (hf.weighted hB) (pair_bound hB (ha n) hg)).trans_eq (hβ _ hf.meas hf.int)

lemma exp_dist {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  have h1 := loss_dist hy (abs_nonneg (x-y)) (show x ≤ y+|x-y| by linarith [le_abs_self (x-y)])
  have h2 := loss_dist hx (abs_nonneg (x-y)) (show y ≤ x+|x-y| by linarith [neg_le_abs (x-y)])
  unfold loss at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma exp_int {Z : Ω → ℝ} (hz : Measurable Z) (hn : ∀ ω, 0 ≤ Z ω) :
    Integrable (fun ω => Real.exp (-Z ω)) P := by
  apply Integrable.of_bound hz.neg.exp.aestronglyMeasurable 1
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hn ω)

lemma average_limit (hB : IsStationaryBackground P B) {a : ℕ → ℝ → ℝ}
    (ha : ∀ n, Source (a n)) (hg : Source g)
    (ht : Tendsto (fun n => ∫ x, |a n x - g x|) atTop (𝓝 0))
    {Z : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hz : ∀ n, Measurable (Z n)) (hn : ∀ n ω, 0 ≤ Z n ω)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω))) :
    Tendsto (fun n => ∫ ω, Real.exp (-(Z n ω + pairing B (a n) ω)) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(Y ω + pairing B g ω)) ∂P)) := by
  have hm : Measurable (pairing B g) := pair_meas hB hg.meas
  have h1 : Tendsto (fun n => ∫ ω, Real.exp (-(Z n ω + pairing B g ω)) ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-(Y ω + pairing B g ω)) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hz n).add hm).neg.exp.aestronglyMeasurable) (integrable_const _)
    · exact fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact neg_nonpos.mpr (add_nonneg (hn n ω) (hg.pair_nn hB ω))
    · filter_upwards [hl] with ω hω
      exact (hω.add_const _).neg.rexp
  apply (tendsto_iff_dist_tendsto_zero.mpr _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ atTop (𝓝 (0:ℝ)) from by
      simpa only [zero_add] using (pair_limit hB ha hg ht).add
        (tendsto_iff_dist_tendsto_zero.mp h1)) (fun _ => dist_nonneg)
  intro n
  apply (dist_triangle _ (∫ ω, Real.exp (-(Z n ω + pairing B g ω)) ∂P) _).trans
  apply add_le_add_left
  have i1 := exp_int (P := P) ((hz n).add (show Measurable (pairing B (a n)) from
    pair_meas hB (ha n).meas)) (fun ω => add_nonneg (hn n ω) ((ha n).pair_nn hB ω))
  have i2 := exp_int (P := P) ((hz n).add hm) (fun ω => add_nonneg (hn n ω) (hg.pair_nn hB ω))
  simp only [Pi.add_apply] at i1 i2
  rw [dist_eq_norm, ← integral_sub i1 i2]
  apply norm_integral_le_of_norm_le (((ha n).weighted hB).sub (hg.weighted hB)).abs
  refine ae_of_all _ fun ω => ?_
  simpa [Real.norm_eq_abs] using exp_dist (add_nonneg (hn n ω) ((ha n).pair_nn hB ω))
    (add_nonneg (hn n ω) (hg.pair_nn hB ω))

end Values
end PastMap

namespace PastMap

variable {u v p q : ℝ → ℝ} {s a b : ℝ}

lemma Source.seg (l r : ℝ) : Source (segment l r) :=
  ⟨(segment_box l r).meas, (segment_box l r).nn, segment_int l r⟩

lemma Source.bound (hu : Box K u) (hi : Integrable u volume) : Source u :=
  ⟨hu.meas, hu.nn, hi⟩

lemma future_add (hh : IsCurve h) {J : ℝ} (hp : Box K p) (hq : Box J q) :
    future h (fun y => p y + q y) = fun x => future h p x + future h q x := by
  ext x
  unfold future
  simp_rw [mul_add]
  exact integral_add (future_int hh hp x) (future_int hh hq x)

lemma past_decompose (hh : IsCurve h) (hp : Box K p) (hi : Integrable p volume)
    (hzero : ∀ x, x ≤ 0 → p x = 0) {M : ℝ} (hu : Box M u) (hui : Integrable u volume)
    (he : u = joinPast h p (fun _ => 1) u) :
    u = fun x => p x + value h (future h p) x := by
  obtain ⟨R, hR, eq, hupp, h0, h1⟩ := past_split (T := 0) hzero hu (by
    apply he.trans
    funext x
    simp only [joinPast, before, neg_zero, update]
    split <;> rfl)
  have hbox : Box 1 R := ⟨hR.meas, hR.nn, hupp⟩
  have hsub : R = fun x => u x - p x := by ext x; rw [eq, add_sub_cancel_right]
  have hs : Sol h (future h p) R := by
    refine ⟨hbox, by rw [hsub]; exact hui.sub hi, ?_⟩
    funext x
    unfold pastStep
    split
    · rename_i hx
      have hf : future h u x = future h R x + future h p x := by
        rw [show u = _ from funext eq, future_add hh hbox hp]
      simpa [before, hx, loss, hf, add_comm] using h1 x hx
    · rename_i hx
      exact h0 x (lt_of_not_ge hx)
  have hf := (Source.bound hp hi).future hh
  have hv := value_sol hh hf
  have heq := le_antisymm (Sol.mono hh hf hs hv le_rfl) (Sol.mono hh hf hv hs le_rfl)
  ext x
  rw [eq, heq, add_comm]

def forcing (h : ℝ → ℝ) (s a b x : ℝ) :=
  future h (segment 0 s) x + a * h (0-x) + b * h (s-x)

def response (h : ℝ → ℝ) (s a b : ℝ) := value h (forcing h s a b)

lemma forcing_source (hh : IsCurve h) (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Source (forcing h s a b) :=
  (((Source.seg 0 s).future hh).add ((Source.atom hh 0).scale ha)).add
    ((Source.atom hh s).scale hb)

lemma response_sol (hh : IsCurve h) (s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Sol h (forcing h s a b) (response h s a b) :=
  value_sol hh (forcing_source hh s ha hb)

def cost (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (s a b : ℝ) (ω : Ω) :=
  intervalMass B 0 s ω + B ω 0 * a + B ω s * b + pairing B (response h s a b) ω

def phi (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (s a b : ℝ) :=
  ∫ ω, Real.exp (-cost B h s a b ω) ∂P

lemma source_limit (hh : IsCurve h) {f g : ℕ → ℝ → ℝ}
    (hf : Spike f 0 a) (hg : Spike g s b) :
    Tendsto (fun n => ∫ x, |value h (fun y =>
      future h (segment 0 s) y + future h (f n) y + future h (g n) y) x -
      response h s a b x|) atTop (𝓝 0) := by
  apply value_limit hh (fun n =>
    (((Source.seg _ _).future hh).add ((hf.src n).future hh)).add ((hg.src n).future hh))
    (forcing_source hh s hf.nn hg.nn)
  have he := (hf.future_limit hh).add (hg.future_limit hh)
  rw [zero_add] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun n => integral_nonneg fun x => abs_nonneg _)
  intro n
  have i1 := (((hf.src n).future hh).int.sub ((Source.atom hh 0).scale hf.nn).int).abs
  have i2 := (((hg.src n).future hh).int.sub ((Source.atom hh s).scale hg.nn).int).abs
  simp only [Pi.sub_apply] at i1 i2
  dsimp only
  rw [← integral_add i1 i2]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (i1.add i2)
  apply ae_of_all
  intro x
  simp only [Pi.add_apply, forcing]
  rw [show future h (segment 0 s) x + future h (f n) x + future h (g n) x -
    (future h (segment 0 s) x + a * h (0-x) + b * h (s-x)) =
    (future h (f n) x - a*h (0-x)) + (future h (g n) x - b*h (s-x)) by ring]
  exact abs_add_le _ _

structure Narrow (f : ℕ → ℝ → ℝ) (s : ℝ) (d : ℕ → ℝ) : Prop where
  box : ∀ n, ∃ K, Box K (f n)
  int : ∀ n, Integrable (f n) volume
  off : ∀ n x, x ∉ Set.Ioc s (s+d n) → f n x = 0
  ub : ∃ K, ∀ n x, f n x ≤ K * (d n)⁻¹

variable {f g : ℕ → ℝ → ℝ} {d : ℕ → ℝ}

lemma Narrow.src (hf : Narrow f s d) (n : ℕ) : Source (f n) := by
  obtain ⟨_, hb⟩ := hf.box n
  exact Source.bound hb (hf.int n)

lemma Narrow.spike (hf : Narrow f s d) (hd : Tendsto d atTop (𝓝 0))
    (hm : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 a)) : Spike f s a := by
  refine ⟨hf.src, fun δ hδ => ?_, hm⟩
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  have hx' : x ∈ Set.Ioc s (s+d n) := by
    by_contra h
    exact hx.ne' (hf.off n x h)
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx'.1)]
  linarith [hx'.2, show d n < δ from hn]

omit [MeasurableSpace Ω] in
lemma Narrow.pairing_limit (hf : Narrow f s d) {ω : Ω} (hω : LocallyIntegrable (B ω) volume)
    (hr : Tendsto (fun n => oscillation B (d n) (ω,s)) atTop (𝓝 0))
    (hm : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 a)) :
    Tendsto (fun n => pairing B (f n) ω) atTop (𝓝 (B ω s * a)) := by
  obtain ⟨K,hK⟩ := hf.ub
  have hei (n : ℕ) (q : ℝ → ℝ) :
      (∫ x in Set.Ioc s (s+d n), q x * f n x) = ∫ x, q x * f n x := by
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ Set.Ioc s (s+d n)
    · rw [Set.indicator_of_mem hx]
    · simp [hx, hf.off n x hx]
  have hm' : Tendsto (fun n => ∫ x in Set.Ioc s (s+d n), f n x) atTop (𝓝 a) := by
    exact hm.congr fun n => by simpa using (hei n (fun _ => 1)).symm
  have hb (n x) (_ : x ∈ Set.Ioc s (s+d n)) : ‖f n x‖ ≤ K * (d n)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((hf.src _).nn x)]
    exact hK n x
  exact (concentrate_mass hω hr (fun n => (hf.src n).meas) hb hm').congr fun n => hei n (B ω)

def sumPulse (s : ℝ) (f g : ℝ → ℝ) (x : ℝ) := segment 0 s x + f x + g x

lemma double_limit [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hh : IsCurve h) (hs : 0 < s)
    (h0 : ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (d n) (ω,0)) atTop (𝓝 0))
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (d n) (ω,s)) atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) (hf : Narrow f 0 d) (hg : Narrow g s d)
    (ha : Tendsto (fun n => ∫ x, f n x) atTop (𝓝 a))
    (hb : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 b))
    {U : ℕ → ℝ → ℝ} (hu : ∀ n, Past h (sumPulse s (f n) (g n)) (fun _ => 1) (U n)) :
    Tendsto (fun n => ∫ ω, weight B (U n) ω ∂P) atTop (𝓝 (phi P B h s a b)) := by
  let p := fun n => sumPulse s (f n) (g n)
  let R := fun n => value h (future h (p n))
  have hp (n) : Source (p n) := ((Source.seg 0 s).add (hf.src n)).add (hg.src n)
  have hr (n) : Source (R n) := (value_sol hh ((hp n).future hh)).source
  have he (n) : U n = fun x => p n x + R n x := by
    obtain ⟨K, hK⟩ := hf.box n
    obtain ⟨L, hL⟩ := hg.box n
    obtain ⟨M, hM⟩ := (hu n).box
    have hbd : Box (1+K+L) (p n) :=
      ⟨(hp n).meas, (hp n).nn, fun x =>
        add_le_add (add_le_add ((segment_box _ _).ub x) (hK.ub x)) (hL.ub x)⟩
    apply past_decompose hh hbd (hp n).int _ hM (hu n).int (hu n).eqn
    intro x hx
    simp [p, sumPulse, segment, hx.not_gt, hf.off n x
      (fun h => hx.not_gt h.1), hg.off n x (fun h => (hx.trans hs.le).not_gt h.1)]
  have he' (n) : future h (p n) = fun y =>
      future h (segment 0 s) y + future h (f n) y + future h (g n) y := by
    obtain ⟨K,hK⟩ := hf.box n
    obtain ⟨L,hL⟩ := hg.box n
    have hx : Box (1+K) (fun x => segment 0 s x + f n x) :=
      ⟨((Source.seg 0 s).add (hf.src n)).meas, ((Source.seg 0 s).add (hf.src n)).nn,
        fun x => add_le_add ((segment_box _ _).ub x) (hK.ub x)⟩
    unfold p sumPulse
    rw [future_add hh hx hL, future_add hh (segment_box _ _) hK]
  have hf' := hf.spike hd ha
  have hg' := hg.spike hd hb
  have ht : Tendsto (fun n => ∫ x, |R n x - response h s a b x|) atTop (𝓝 0) := by
    unfold R; simp_rw [he']; exact source_limit hh hf' hg'
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => pairing B (p n) ω) atTop
      (𝓝 (intervalMass B 0 s ω + B ω 0 * a + B ω s * b)) := by
    filter_upwards [local_paths hB, h0, h1,
      ae_all_iff.mpr (fun n => ((Source.seg 0 s).add (hf.src n)).pair_add hB (hg.src n)),
      ae_all_iff.mpr (fun n => (Source.seg 0 s).pair_add hB (hf.src n))] with ω hw hω hω' e1 e2
    apply ((tendsto_const_nhds.add (hf.pairing_limit hw hω ha)).add
      (hg.pairing_limit hw hω' hb)).congr
    intro n
    unfold p sumPulse
    rw [e1 n, e2 n, pairing_segment]
  apply (average_limit hB hr (response_sol hh s hf'.nn hg'.nn).source ht
    (fun n => pair_meas hB (hp n).meas) (fun n => (hp n).pair_nn hB) hl).congr
  intro n
  apply integral_congr_ae
  filter_upwards [(hp n).pair_add hB (hr n)] with ω hw
  change Real.exp (-(pairing B (p n) ω + pairing B (R n) ω)) = _
  rw [← hw, he]
  rfl

end PastMap

namespace PastMap

def tail (f : ℝ → ℝ) (r x : ℝ) := ∫ y in Set.Ioc x r, f y

lemma exp_tail {f : ℝ → ℝ} {s r : ℝ} (h : s ≤ r) (hi : Integrable f volume) (e : ℝ) :
    IntegrableOn (fun x => e*f x * Real.exp (e*tail f r x)) (Set.Ioc s r) volume ∧
    (∫ x in Set.Ioc s r, e*f x * Real.exp (e*tail f r x)) =
      Real.exp (e * (∫ x in Set.Ioc s r, f x)) - 1 := by
  let g := fun x => ∫ y in r..x, -e * f y
  have hj : IntervalIntegrable (fun y => -e * f y) volume s r :=
    (hi.const_mul _).intervalIntegrable
  have hg : AbsolutelyContinuousOnInterval g s r :=
    hj.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  obtain ⟨C,hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hg.continuousOn
  have hm : Set.MapsTo g (Set.uIcc s r) (Set.Icc (-C) C) :=
    fun x hx => abs_le.mp (by simpa using hC x hx)
  obtain ⟨K,hK⟩ := (Real.contDiff_exp (n := 1)).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (-C) C) isCompact_Icc
  have hc := hK.comp_absolutelyContinuousOnInterval hm hg
  have he (x : ℝ) (hx : x ≤ r) : g x = e * tail f r x := by
    unfold g tail
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
      integral_const_mul, neg_mul, neg_neg]
  have hd : (fun x => e*f x * Real.exp (e * tail f r x)) =ᵐ[volume.restrict (Set.Ioc s r)]
      fun x => -deriv (Real.exp ∘ g) x := by
    filter_upwards [ae_restrict_of_ae hj.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioc] with x hx hx'
    have h1 : HasDerivAt g (-e * f x) x :=
      hx (by rw [Set.uIcc_of_le h]; exact Set.Ioc_subset_Icc_self hx') r (by simp)
    have h2 := (Real.hasDerivAt_exp (g x)).comp x h1
    rw [h2.deriv, he x hx'.2]
    ring
  have hder : IntegrableOn (deriv (Real.exp ∘ g)) (Set.Ioc s r) volume :=
    hc.intervalIntegrable_deriv.1
  refine ⟨hder.neg.congr hd.symm, ?_⟩
  rw [integral_congr_ae hd, integral_neg, ← intervalIntegral.integral_of_le h,
    hc.integral_deriv_eq_sub]
  simp [Function.comp_apply, he s h, show g r = 0 by simp [g], tail]

lemma mass_on {s r : ℝ} {f : ℝ → ℝ} (hf : ∀ x, x ∉ Set.Ioc s r → f x = 0) :
    (∫ x in Set.Ioc s r, f x) = ∫ x, f x := by
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ Set.Ioc s r
  · rw [Set.indicator_of_mem hx]
  · simp [hx, hf _ hx]

lemma tail_le {f : ℝ → ℝ} (hf : Source f) (r x : ℝ) : tail f r x ≤ ∫ y, f y :=
  setIntegral_le_integral hf.int (ae_of_all _ hf.nn)

lemma tail_nn {f : ℝ → ℝ} (hf : Source f) (r x : ℝ) : 0 ≤ tail f r x :=
  integral_nonneg hf.nn

lemma tail_sandwich {s d e u Q ε M : ℝ} {f H : ℝ → ℝ} (hf : Source f)
    (hoff : ∀ x, x ∉ Set.Ioc s (s+d) → f x = 0)
    (hM : (∫ x, f x) ≤ M) (hd : 0 < d) (he : 0 < e) (hu : 0 ≤ u)
    (hl : ∀ x ∈ Set.Ioc s (s+d), u/d * Real.exp (-H x) ≤ f x ∧
      f x ≤ 1 + u/d * Real.exp (-H x))
    (hc : ∀ x ∈ Set.Ioc s (s+d), |H x - (e*tail f (s+d) x + Q)| ≤ ε) :
    e*u * Real.exp (-Q-ε) ≤ Real.exp (e*(∫ x, f x)) - 1 ∧
    Real.exp (e*(∫ x, f x)) - 1 ≤ e*u * Real.exp (-Q+ε) + d*e*Real.exp (e*M) := by
  obtain ⟨hi, h1⟩ := exp_tail (show s ≤ s+d by linarith) hf.int e
  rw [mass_on hoff] at h1
  have pair (x) (hx : x ∈ Set.Ioc s (s+d)) :
      e*(u/d)*Real.exp (-Q-ε) ≤ e*f x * Real.exp (e*tail f (s+d) x) ∧
      e*f x * Real.exp (e*tail f (s+d) x) ≤ e*(u/d)*Real.exp (-Q+ε) + e*Real.exp (e*M) := by
    obtain ⟨hmin,hmax⟩ := abs_le.mp (hc x hx)
    obtain ⟨h2,h3⟩ := hl x hx
    let T := e*tail f (s+d) x
    have hc' : e*(u/d)*Real.exp (-Q-ε) ≤ e*(u/d)*Real.exp (-H x + T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold T; linarith)) (by positivity)
    have hd' : e*(u/d)*Real.exp (-H x + T) ≤ e*(u/d)*Real.exp (-Q+ε) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold T; linarith)) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((tail_le hf (s+d) x).trans hM) he.le)) he.le
    rw [Real.exp_add (-H x)] at hc' hd'
    unfold T at *
    have hnn := mul_nonneg he.le (Real.exp_pos (e*tail f (s+d) x)).le
    constructor
    · linarith [mul_le_mul_of_nonneg_left h2 hnn]
    · linarith [mul_le_mul_of_nonneg_left h3 hnn]
  have hconst (A : ℝ) : IntegrableOn (fun _ => A) (Set.Ioc s (s+d)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have h2 := setIntegral_mono_on (hconst _) hi measurableSet_Ioc fun x hx => (pair x hx).1
  have h3 := setIntegral_mono_on hi (hconst _) measurableSet_Ioc fun x hx => (pair x hx).2
  rw [h1, setIntegral_const, Real.volume_real_Ioc, add_sub_cancel_left,
    max_eq_left hd.le, smul_eq_mul] at h2 h3
  constructor
  · exact le_trans (by field_simp; exact le_rfl) h2
  · exact le_trans h3 (by field_simp; linarith)

def amplitude (e u : ℝ) := Real.log (1 + e*u) / e

lemma mass_squeeze {s e u Q M : ℝ} {f H : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
    (hf : Narrow f s d) (hM : ∀ n, (∫ x, f n x) ≤ M)
    (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0)) (he : 0 < e) (hu : 0 ≤ u)
    (hl : ∀ n x, x ∈ Set.Ioc s (s+d n) → u/d n * Real.exp (-H n x) ≤ f n x ∧
      f n x ≤ 1 + u/d n * Real.exp (-H n x))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Set.Ioc s (s+d n),
      |H n x - (e*tail (f n) (s+d n) x + Q)| ≤ ε) :
    Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (amplitude e (u * Real.exp (-Q)))) := by
  have hbound (ε) (hp : 0 < ε) := (hc ε hp).mono fun n hn =>
    tail_sandwich (hf.src n) (hf.off n) (hM n) (hd n) he hu (hl n) hn
  have ht : Tendsto (fun n => Real.exp (e*(∫ x, f n x)) - 1) atTop
      (𝓝 (e*u * Real.exp (-Q))) := by
    apply tendsto_order.mpr
    constructor
    · intro y hy
      have h1 : Continuous (fun δ => e*u * Real.exp (-Q-δ)) := by fun_prop
      have h2 : y < e*u * Real.exp (-Q-0) := by simpa using hy
      obtain ⟨ε, hp, hε⟩ := (eventually_mem_nhdsWithin.and
        ((h1.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (lt_mem_nhds h2))).exists
      exact (hbound ε hp).mono fun n hn => lt_of_lt_of_le hε hn.1
    · intro y hy
      have h1 : Continuous (fun δ => e*u * Real.exp (-Q+δ)) := by fun_prop
      have h2 : e*u * Real.exp (-Q+0) < y := by simpa using hy
      obtain ⟨ε, hp, hε⟩ := (eventually_mem_nhdsWithin.and
        ((h1.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually (gt_mem_nhds h2))).exists
      have ht' : Tendsto (fun n => e*u * Real.exp (-Q+ε) + d n * e * Real.exp (e*M))
          atTop (𝓝 (e*u * Real.exp (-Q+ε))) := by
        simpa using ((hd0.mul_const e).mul_const (Real.exp (e*M))).const_add
          (e*u * Real.exp (-Q+ε))
      filter_upwards [hbound ε hp, ht'.eventually (gt_mem_nhds hε)] with n hn h
      exact hn.2.trans_lt h
  have ht' := ((ht.const_add 1).log (by positivity)).div_const e
  simpa only [add_sub_cancel, Real.log_exp, mul_div_cancel_left₀ _ he.ne',
    mul_assoc, amplitude] using ht'

lemma future_tail {f : ℝ → ℝ} {x r : ℝ} (hh : IsCurve h) (hoff : ∀ y, r < y → f y = 0) :
    future h f x = ∫ y in Set.Ioc x r, h (y-x) * f y := by
  rw [future_translate hh, mass_on]
  intro y hy
  rcases le_or_gt y x with h1|h1
  · rw [hh.2.2.1 _ (sub_nonpos.mpr h1), zero_mul]
  · rw [hoff y (lt_of_not_ge fun h2 => hy ⟨h1,h2⟩), mul_zero]

lemma tail_error {s d e ε : ℝ} {f : ℝ → ℝ} (hh : IsCurve h) (hf : Source f)
    (hoff : ∀ y, y ∉ Set.Ioc s (s+d) → f y = 0)
    (he : ∀ y, 0 < y → y ≤ d → |h y-e| ≤ ε) (hp : 0 ≤ ε)
    {x : ℝ} (hx : x ∈ Set.Ioc s (s+d)) :
    |future h f x - e*tail f (s+d) x| ≤ ε*(∫ y, f y) := by
  rw [future_tail (r := s+d) hh (fun y hy => hoff y (fun h => hy.not_ge h.2))]
  have hj : Integrable (fun y => h (y-x) * f y) volume := by
    obtain ⟨M, hM⟩ := hh.2.2.2.1
    exact hf.int.bdd_mul (hh.1.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hh.nn _)] using hM (y-x))
  apply le_trans _ (mul_le_mul_of_nonneg_left (tail_le hf (s+d) x) hp)
  unfold tail
  rw [← integral_const_mul, ← integral_sub hj.restrict (hf.int.restrict.const_mul _),
    ← Real.norm_eq_abs, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hf.int.restrict.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nn _)]
  exact mul_le_mul_of_nonneg_right (he _ (sub_pos.mpr hy.1)
    (by linarith [hy.2,hx.1])) (hf.nn _)

lemma narrow_mass {s e u Q M : ℝ} {f F : ℕ → ℝ → ℝ} {d : ℕ → ℝ} (hh : IsCurve h)
    (hf : Narrow f s d) (hM : ∀ n, (∫ x, f n x) ≤ M)
    (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0)) (he : 0 < e) (hu : 0 ≤ u)
    (he' : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hl : ∀ n x, x ∈ Set.Ioc s (s+d n) →
      u/d n * Real.exp (-(future h (f n) x + F n x)) ≤ f n x ∧
      f n x ≤ 1 + u/d n * Real.exp (-(future h (f n) x + F n x)))
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ Set.Ioc s (s+d n),
      |F n x - Q| ≤ ε) :
    Tendsto (fun n => ∫ x, f n x) atTop (𝓝 (amplitude e (u * Real.exp (-Q)))) := by
  refine mass_squeeze (H := fun n x => future h (f n) x + F n x)
    hf hM hd hd0 he hu hl ?_
  intro ε hp
  have hm := (integral_nonneg (hf.src 0).nn).trans (hM 0)
  let η := ε/2 / (M+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhdsWithin_iff.mp
    (he'.eventually (Metric.ball_mem_nhds e hη))
  filter_upwards [hc (ε/2) (half_pos hp), hd0.eventually (gt_mem_nhds hδ)] with n hn hn'
  intro x hx
  have hb (y) (hy : 0 < y) (hy' : y ≤ d n) : |h y-e| ≤ η := by
    rw [← Real.dist_eq]
    exact (show dist (h y) e < η from hsmall ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy]; exact hy'.trans_lt hn', hy⟩).le
  have h1 := tail_error hh (hf.src n) (hf.off n) hb hη.le hx
  have h2 : η*(M+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith [hn x hx, mul_le_mul_of_nonneg_left (hM n) hη.le]

end PastMap

namespace PastMap

open Signed

/-- The two amplitudes are expressed as multiples of a common scale t. -/
def profile (h : ℝ → ℝ) (s t u v d : ℝ) := realV h (two d s u v) (s+d) (t/d)

def early (h : ℝ → ℝ) (s t u v d : ℝ) :=
  (Set.Ioc 0 d).indicator (fun x => profile h s t u v d x - 1)

def late (h : ℝ → ℝ) (s t u v d : ℝ) :=
  (Set.Ioc s (s+d)).indicator (profile h s t u v d)

variable {s t u v d : ℝ}

structure Params (h : ℝ → ℝ) (s t u v d : ℝ) : Prop where
  curve : IsCurve h
  width : 0 < d
  sep : d < s
  scale : 0 ≤ t
  first : u ∈ Set.Icc (0:ℝ) 1
  second : v ∈ Set.Icc (0:ℝ) 1

namespace Params
variable (pack : Params h s t u v d)
include pack

lemma sol : Solution h (two d s u v) (s+d) (t/d) (profile h s t u v d) :=
  real_solution pack.curve (two_box pack.first pack.second) (add_pos (pack.width.trans pack.sep) pack.width)
    (lt_of_lt_of_le (by norm_num) (div_nonneg pack.scale pack.width.le))

lemma int : Integrable (profile h s t u v d) volume :=
  solution_int pack.curve (two_box pack.first pack.second) (add_pos (pack.width.trans pack.sep) pack.width)
    (lt_of_lt_of_le (by norm_num) (div_nonneg pack.scale pack.width.le)) (two_past _ _ _ _)

lemma equation {x : ℝ} (hx : x ∈ Set.Ioc 0 (s+d)) :
    profile h s t u v d x =
      1 + (t * two d s u v x)/d * Real.exp (-future h (profile h s t u v d) x) := by
  have he := congrFun pack.sol.eqn x
  rw [update, realWire, ite_eq_right hx.1.not_ge, ite_eq_left hx.2] at he
  apply he.trans; ring

lemma early_formula {x : ℝ} (hx : x ∈ Set.Ioc 0 d) :
    early h s t u v d x = t*u/d * Real.exp (-future h (profile h s t u v d) x) := by
  have h1 := hx.2.trans (le_add_of_nonneg_left (pack.width.trans pack.sep).le)
  rw [early, Set.indicator_of_mem hx, pack.equation ⟨hx.1,h1⟩, add_sub_cancel_left]
  simp [two, hx.1.not_ge, hx.2]

lemma late_formula {x : ℝ} (hx : x ∈ Set.Ioc s (s+d)) :
    late h s t u v d x = 1 + t*v/d * Real.exp (-future h (profile h s t u v d) x) := by
  have h1 := pack.sep.trans hx.1
  have h2 := pack.width.trans h1
  rw [late, Set.indicator_of_mem hx, pack.equation ⟨h2,hx.2⟩]
  simp [two, h2.not_ge, h1.not_ge, hx.1.not_ge]

lemma exp_le (x : ℝ) : Real.exp (-future h (profile h s t u v d) x) ≤ 1 := by
  obtain ⟨_, hq⟩ := pack.sol.box
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (future_nn pack.curve hq.nn x))

lemma upper {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    t*a/d * Real.exp (-future h (profile h s t u v d) x) ≤ t/d := by
  have hn := mul_nonneg pack.scale ha.1
  exact (mul_le_of_le_one_right (div_nonneg hn pack.width.le) (pack.exp_le x)).trans
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right pack.scale ha.2) pack.width.le)

lemma early_box : Box (t/d) (early h s t u v d) := by
  obtain ⟨_, hq⟩ := pack.sol.box
  refine ⟨(hq.meas.sub measurable_const).indicator measurableSet_Ioc, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Set.Ioc 0 d
    · rw [pack.early_formula hx]
      exact mul_nonneg (div_nonneg (mul_nonneg pack.scale pack.first.1) pack.width.le) (Real.exp_pos _).le
    · simp [early, hx]
  · by_cases hx : x ∈ Set.Ioc 0 d
    · rw [pack.early_formula hx]; exact pack.upper pack.first x
    · simpa [early, hx] using div_nonneg pack.scale pack.width.le

lemma late_box : Box (1+t/d) (late h s t u v d) := by
  obtain ⟨_, hq⟩ := pack.sol.box
  refine ⟨hq.meas.indicator measurableSet_Ioc, Set.indicator_nonneg (fun x _ => hq.nn x), fun x => ?_⟩
  by_cases hx : x ∈ Set.Ioc s (s+d)
  · rw [pack.late_formula hx]; exact add_le_add_right (pack.upper pack.second x) _
  · simpa [late, hx] using add_nonneg zero_le_one (div_nonneg pack.scale pack.width.le)

lemma as_past : Past h (sumPulse s (early h s t u v d) (late h s t u v d))
    (fun _ => 1) (profile h s t u v d) := by
  refine ⟨pack.sol.box, pack.int, ?_⟩
  funext x
  rw [joinPast]
  split
  · rename_i hx
    have he := congrFun pack.sol.eqn x
    simpa only [update, realWire, two, ite_eq_left hx] using he
  · rename_i hx
    have h0 := lt_of_not_ge hx
    rcases le_or_gt x d with hd | hd
    · have hs := hd.trans pack.sep.le
      simp [sumPulse, segment, early, late, h0, hd, hs, hs.not_gt]
    rcases le_or_gt x s with hs | hs
    · have he := pack.equation (x := x) ⟨h0, hs.trans (le_add_of_nonneg_right pack.width.le)⟩
      simpa [sumPulse, segment, early, late, h0, hd.not_ge, hs, hs.not_gt,
        two, hx] using he
    rcases le_or_gt x (s+d) with hx' | hx'
    · simp [sumPulse, segment, early, late, hd.not_ge, hs.not_ge, hs, hx']
    · simp [sumPulse, segment, early, late, hd.not_ge, hs.not_ge, hx'.not_ge, pack.sol.tail x hx']

lemma split_future {x : ℝ} (hx : 0 < x) :
    future h (profile h s t u v d) x = future h (segment 0 s) x +
      future h (early h s t u v d) x + future h (late h s t u v d) x := by
  have h1 : Box (1+t/d) (fun x => segment 0 s x + early h s t u v d x) :=
    ⟨(segment_box _ _).meas.add pack.early_box.meas,
      fun x => add_nonneg ((segment_box _ _).nn _) (pack.early_box.nn _),
      fun x => add_le_add ((segment_box _ _).ub x) (pack.early_box.ub x)⟩
  rw [← congrFun (future_add pack.curve (segment_box 0 s) pack.early_box) x,
    ← congrFun (future_add pack.curve h1 pack.late_box) x]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he := congrFun pack.as_past.eqn (x+r)
  rw [joinPast, ite_eq_right (add_pos hx hr).not_ge] at he
  dsimp only
  rw [he]
  rfl

lemma late_self {x : ℝ} (hx : x ∈ Set.Ioc s (s+d)) :
    future h (profile h s t u v d) x = future h (late h s t u v d) x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have h1 := hx.1.trans (lt_add_of_pos_right _ hr)
  by_cases h2 : x+r ≤ s+d
  · simp [late, h1, h2]
  · simp [late, h2, pack.sol.tail _ (lt_of_not_ge h2)]

end Params

lemma box_supported {f : ℝ → ℝ} {L : ℝ} (hf : Box L f) (hd : 0 < d)
    (hoff : ∀ x, x ∉ Set.Ioc s (s+d) → f x = 0) :
    Integrable f volume ∧ (∫ x, f x) ≤ d*L := by
  have hi := (segment_int s (s+d)).const_mul L
  have hu (x : ℝ) : f x ≤ L * segment s (s+d) x := by
    by_cases hx : x ∈ Set.Ioc s (s+d)
    · simpa [segment, hx] using hf.ub x
    · simp [segment, hx, hoff x hx]
  have hj := hi.mono_nonneg hf.meas.aestronglyMeasurable (ae_of_all _ hf.nn) (ae_of_all _ hu)
  refine ⟨hj, (integral_mono hj hi hu).trans ?_⟩
  simp [integral_const_mul, segment, integral_indicator measurableSet_Ioc,
    Real.volume_real_Ioc, max_eq_left hd.le, mul_comm]

structure Packet (h : ℝ → ℝ) (s t u v : ℝ) (w : ℕ → ℝ) : Prop where
  par : ∀ n, Params h s t u v (w n)
  lim : Tendsto w atTop (𝓝 0)

variable {w : ℕ → ℝ} {e a b : ℝ}

namespace Packet

variable (pack : Packet h s t u v w)
include pack

lemma fstN : Narrow (fun n => early h s t u v (w n)) 0 w ∧
    ∀ n, (∫ x, early h s t u v (w n) x) ≤ t := by
  have ho (n x) (hx : x ∉ Set.Ioc 0 (0+w n)) : early h s t u v (w n) x = 0 := by
    simp only [zero_add] at hx
    exact Set.indicator_of_notMem hx _
  have hi (n) := box_supported (pack.par n).early_box (pack.par n).width (ho n)
  refine ⟨⟨fun n => ⟨_, (pack.par n).early_box⟩, fun n => (hi n).1, ho, t,
    fun n x => by simpa [div_eq_mul_inv] using (pack.par n).early_box.ub x⟩,
    fun n => (hi n).2.trans ?_⟩
  rw [mul_div_cancel₀ _ (pack.par n).width.ne']

lemma sndN : Narrow (fun n => late h s t u v (w n)) s w ∧
    ∀ n, (∫ x, late h s t u v (w n) x) ≤ s+t := by
  have ho (n x) (hx : x ∉ Set.Ioc s (s+w n)) : late h s t u v (w n) x = 0 :=
    Set.indicator_of_notMem hx _
  have hi (n) := box_supported (pack.par n).late_box (pack.par n).width (ho n)
  have hb (n) : w n * (1 + t / w n) ≤ s+t := by
    rw [mul_add, mul_one, mul_div_cancel₀ _ (pack.par n).width.ne']
    exact add_le_add_left (pack.par n).sep.le _
  refine ⟨⟨fun n => ⟨_, (pack.par n).late_box⟩, fun n => (hi n).1, ho, s+t,
    fun n x => ((pack.par n).late_box.ub x).trans ?_⟩, fun n => (hi n).2.trans (hb n)⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (pack.par n).width, mul_comm]
  exact hb n

lemma late_mass (he : 0 < e) (he' : Tendsto h (𝓝[>] 0) (𝓝 e)) :
    Tendsto (fun n => ∫ x, late h s t u v (w n) x) atTop (𝓝 (amplitude e (t*v))) := by
  have q := pack.par 0
  have ht := narrow_mass (F := fun _ _ => 0) (Q := 0) q.curve pack.sndN.1 pack.sndN.2
    (fun n => (pack.par n).width) pack.lim he (mul_nonneg q.scale q.second.1) he' (by
      intro n x hx
      rw [(pack.par n).late_formula hx, (pack.par n).late_self hx, add_zero]
      constructor <;> linarith) (fun ε hp => Eventually.of_forall (by simp [hp.le]))
  simpa using ht

end Packet

lemma Narrow.uniform_future {f : ℕ → ℝ → ℝ} (hf : Narrow f s w)
    (hh : IsCurve h) (hs : 0 < s) (hw : Tendsto w atTop (𝓝 0))
    (hb : Tendsto (fun n => ∫ y, f n y) atTop (𝓝 b)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Ioc 0 (w n), |future h (f n) x - h s*b| ≤ ε := by
  have hc : ContinuousAt h s := hh.2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds hs)
  have hb' := (hf.spike hw hb).nn
  let η := ε/2 / (b+1)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc η hp
  have hi : η*(b+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hw.eventually (gt_mem_nhds hδ), hb.eventually (gt_mem_nhds (lt_add_one b)),
    (hb.const_mul (h s)).eventually (Metric.ball_mem_nhds _ (half_pos he))] with n hn hm hm'
  intro x hx
  obtain ⟨K,hK⟩ := hf.box n
  have h1 (y : ℝ) (hy : 0 < f n y) : h s-η ≤ h (y-x) ∧ h (y-x) ≤ h s+η := by
    have hy' : y ∈ Set.Ioc s (s+w n) := by
      by_contra h
      exact hy.ne' (hf.off n _ h)
    have h2 := hc' (show dist (y-x) s < δ by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1,hx.2,hy'.1,hy'.2,show w n < δ from hn])
    rw [Real.dist_eq, abs_lt] at h2
    constructor <;> linarith
  obtain ⟨h3,h4⟩ := pulse_integral_bounds hh hK (hf.int n) h1
  have h5 : dist (h s * (∫ y, f n y)) (h s*b) < ε/2 := hm'
  rw [Real.dist_eq, abs_lt] at h5
  rw [abs_le]
  constructor <;> linarith [mul_lt_mul_of_pos_left hm hp]

def gap (h : ℝ → ℝ) (s : ℝ) := ∫ r in (0:ℝ)..s, h r

lemma gap_cont (hh : IsCurve h) : Continuous (gap h) :=
  intervalIntegral.continuous_primitive (fun _ _ => hh.int.intervalIntegrable) 0

lemma gap_eq (hh : IsCurve h) {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) :
    future h (segment 0 s) x = gap h (s-x) := by
  rw [future_tail (r := s) hh (by intro y hy; simp [segment, hy.not_ge])]
  unfold gap
  rw [← intervalIntegral.integral_of_le hs, ← sub_self x, ← intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_of_le hs, intervalIntegral.integral_of_le hs]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y hy
  simp [segment, hx.trans_lt hy.1, hy.2]

namespace Packet
variable (pack : Packet h s t u v w)
include pack

lemma external (hb : Tendsto (fun n => ∫ x, late h s t u v (w n) x) atTop (𝓝 b))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Set.Ioc 0 (w n),
      |future h (segment 0 s) x + future h (late h s t u v (w n)) x -
        (gap h s + h s*b)| ≤ ε := by
  have hh := (pack.par 0).curve
  have hs := (pack.par 0).width.trans (pack.par 0).sep
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp ((gap_cont hh).continuousAt (x := s))
    _ (half_pos he)
  filter_upwards [pack.sndN.1.uniform_future hh hs pack.lim hb _ (half_pos he),
    pack.lim.eventually (gt_mem_nhds hδ)] with n hn hn'
  intro x hx
  rw [gap_eq hh hx.1.le (hx.2.trans (pack.par n).sep.le), add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have hg := hc (show dist (s-x) s < δ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1,hx.2,show w n < δ from hn'])
  rw [Real.dist_eq] at hg
  linarith [hn x hx]

lemma early_mass (he : 0 < e) (he' : Tendsto h (𝓝[>] 0) (𝓝 e))
    (hb : Tendsto (fun n => ∫ x, late h s t u v (w n) x) atTop (𝓝 b)) :
    Tendsto (fun n => ∫ x, early h s t u v (w n) x) atTop
      (𝓝 (amplitude e (t*u * Real.exp (-(gap h s + h s*b))))) := by
  have q := pack.par 0
  refine narrow_mass (F := fun n x => future h (segment 0 s) x +
    future h (late h s t u v (w n)) x) q.curve pack.fstN.1 pack.fstN.2 (fun n => (pack.par n).width)
    pack.lim he (mul_nonneg q.scale q.first.1) he' ?_ ?_
  · intro n x hx
    rw [zero_add] at hx
    rw [(pack.par n).early_formula hx, (pack.par n).split_future hx.1, add_comm
      (future h (segment 0 s) x) (future h (early h s t u v (w n)) x), add_assoc]
    constructor <;> linarith
  · simpa only [zero_add] using pack.external hb

lemma limit [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (h0 : ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (w n) (ω,0)) atTop (𝓝 0))
    (h1 : ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (w n) (ω,s)) atTop (𝓝 0))
    (ha : Tendsto (fun n => ∫ x, early h s t u v (w n) x) atTop (𝓝 a))
    (hb : Tendsto (fun n => ∫ x, late h s t u v (w n) x) atTop (𝓝 b)) :
    Tendsto (fun n => ∫ ω, weight B (profile h s t u v (w n)) ω ∂P)
      atTop (𝓝 (phi P B h s a b)) :=
  double_limit hB (pack.par 0).curve ((pack.par 0).width.trans (pack.par 0).sep)
    h0 h1 pack.lim pack.fstN.1 pack.sndN.1 ha hb (fun n => (pack.par n).as_past)

end Packet

def probe (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (s e U V : ℝ) :=
  phi P B h s (amplitude e (U * Real.exp (-(gap h s + h s*amplitude e V)))) (amplitude e V)

lemma probe_symm [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    (hs : 0 < s) (h0 : RateTime P B 0) (h1 : RateTime P B s)
    (he : 0 < e) (he' : Tendsto h (𝓝[>] 0) (𝓝 e)) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    probe P B h s e u v = probe P B h s e v u := by
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.eventually (gt_mem_nhds hs))
  let w := fun n => width (n+N)
  let t := 1+u+v
  have ht : 0 < t := by unfold t; positivity
  have hd (n) : 0 < w n := by unfold w width; positivity
  have hu' : u/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hu ht.le, (div_le_one ht).mpr (by unfold t; linarith)⟩
  have hv' : v/t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv ht.le, (div_le_one ht).mpr (by unfold t; linarith)⟩
  have H {x} (hx : RateTime P B x) :
      ∀ᵐ ω ∂P, Tendsto (fun n => oscillation B (w n) (ω,x)) atTop (𝓝 0) :=
    hx.mono fun _ hω => hω.comp (tendsto_add_atTop_nat N)
  have L (a b) (ha : a/t ∈ Set.Icc (0:ℝ) 1) (hb : b/t ∈ Set.Icc (0:ℝ) 1) :
      Tendsto (fun n => ∫ ω, weight B (profile h s t (a/t) (b/t) (w n)) ω ∂P)
        atTop (𝓝 (probe P B h s e a b)) := by
    have pack : Packet h s t (a/t) (b/t) w := ⟨fun n => ⟨hh, hd n, hN _ (Nat.le_add_left _ _),
      ht.le, ha, hb⟩, hw.comp (tendsto_add_atTop_nat N)⟩
    have hm := pack.late_mass he he'
    simpa only [probe, mul_div_cancel₀ _ ht.ne'] using
      pack.limit hB (H h0) (H h1) (pack.early_mass he he' hm) hm
  apply tendsto_nhds_unique _ (L v u hv' hu')
  apply (L u v hu' hv').congr
  intro n
  exact reflect_zero hB hB' hh hg hlaw (hd n) (hN _ (Nat.le_add_left N n))
    (div_nonneg ht.le (hd n).le) hu' hv'

end PastMap

section Moving
variable {s : ℕ → ℝ}

lemma translation_l1 {f : ℝ → ℝ} (hf : Integrable f volume)
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ‖f (s n+x) - f x‖) atTop (𝓝 0) := by
  let g (a : ℝ) : C(ℝ, ℝ) := ⟨fun x => a+x, by fun_prop⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry g (continuous_fst.add continuous_snd)
  have hm (a) : MeasurePreserving (g a) volume volume := measurePreserving_add_left volume a
  let F := hf.toL1 f
  let L := fun a => Lp.compMeasurePreserving (g a) (hm a) F
  have hc : Continuous L :=
    (continuous_const (y := F)).compMeasurePreservingLp hg hm (by simp)
  have h0 : L 0 = F := by
    have eq : ⇑(g 0) = id := by ext x; simp [g]
    unfold L
    simp [eq]
  have ht := (hc.tendsto 0).comp hs
  rw [h0] at ht
  apply (tendsto_iff_dist_tendsto_zero.mp ht).congr
  intro n
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (L (s n)) F, Lp.coeFn_compMeasurePreserving F (hm (s n)),
    (hm (s n)).quasiMeasurePreserving.ae hf.coeFn_toL1, hf.coeFn_toL1] with x h1 h2 h3 h4
  change ‖⇑(L (s n) - F) x‖ = _
  rw [h1, Pi.sub_apply]
  exact congrArg norm (congrArg₂ (· - ·) (h2.trans h3) h4)

variable [IsProbabilityMeasure P]

lemma move_prod {F : ℝ × Ω → ℝ} (hi : Integrable F (volume.prod P))
    (hs : Tendsto s atTop (𝓝 0)) :
    TendstoInMeasure (volume.prod P) (fun n p => F (s n+p.1,p.2)) atTop F := by
  let D (n : ℕ) := (fun p : ℝ × Ω => F (s n+p.1,p.2)) - F
  have hd (n) : Integrable (D n) (volume.prod P) := by
    have hm := (measurePreserving_add_left volume (s n)).prod (MeasurePreserving.id P)
    exact ((hm.integrable_comp hi.aestronglyMeasurable).mpr hi).sub hi
  have hlim : Tendsto (fun n => ∫ p, ‖D n p‖ ∂volume.prod P) atTop (𝓝 0) := by
    simp_rw [fun n => integral_prod_symm _ (hd n).norm]
    rw [← integral_zero Ω ℝ (μ := P)]
    apply tendsto_integral_of_dominated_convergence (fun ω => 2 * ∫ x, ‖F (x,ω)‖)
      (fun n => (hd n).integral_norm_prod_right.aestronglyMeasurable)
      (hi.integral_norm_prod_right.const_mul _)
    · intro n
      filter_upwards [hi.prod_left_ae] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
      have hi' := hω.comp_add_left (s n)
      have hb := integral_mono (hi'.sub hω).norm (hi'.norm.add hω.norm)
        (fun x => norm_sub_le _ _)
      simp only [Pi.add_apply] at hb
      rw [integral_add hi'.norm hω.norm] at hb
      exact hb.trans_eq (by
        rw [integral_add_left_eq_self (fun x => ‖F (x,ω)‖), two_mul])
    · filter_upwards [hi.prod_left_ae] with ω hω
      exact translation_l1 hω hs
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
  have h := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at h
  apply h.congr
  intro n
  rw [ofReal_integral_norm_eq_lintegral_enorm (hd n),
    eLpNorm_one_eq_lintegral_enorm (hd n).aestronglyMeasurable]

lemma move_seq (hB : IsStationaryBackground P B) (hs : Tendsto s atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ x : ℝ, x ∈ Set.Ioo (-1:ℝ) 1 →
      ∀ᵐ ω ∂P, Tendsto (fun n => B ω (s (m n)+x)) atTop (𝓝 (B ω x)) := by
  have hi := (pair_int hB (segment_box (-1) 1).meas (segment_int _ _)).swap
  obtain ⟨m,hm,ht⟩ := (move_prod hi hs).exists_seq_tendsto_ae
  refine ⟨m,hm,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with x hx
  intro hx'
  have ht' : Tendsto (fun n => s (m n)+x) atTop (𝓝 x) := by
    simpa using (hs.comp hm.tendsto_atTop).add_const x
  have h1 : segment (-1) 1 x = 1 := Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hx') _
  filter_upwards [hx] with ω hω
  change Tendsto (fun n => B ω (s (m n)+x) * segment (-1) 1 (s (m n)+x)) atTop
    (𝓝 (B ω x * segment (-1) 1 x)) at hω
  rw [h1,mul_one] at hω
  apply hω.congr'
  filter_upwards [ht'.eventually (isOpen_Ioo.mem_nhds hx')] with n hn
  rw [segment, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hn), mul_one]

end Moving

namespace PastMap

variable {s a : ℕ → ℝ} {A b : ℝ}

def solo (h : ℝ → ℝ) (b : ℝ) := value h (fun x => b*h (0-x))

def psi (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ) (b : ℝ) :=
  ∫ ω, Real.exp (-(B ω 0 * b + pairing B (solo h b) ω)) ∂P

lemma solo_sol (hh : IsCurve h) (hb : 0 ≤ b) : Sol h (fun x => b*h (0-x)) (solo h b) :=
  value_sol hh ((Source.atom hh 0).scale hb)

lemma segment_total {t : ℝ} (ht : 0 ≤ t) : (∫ x, segment 0 t x) = t := by
  simp [segment, integral_indicator measurableSet_Ioc, Real.volume_real_Ioc, max_eq_left ht]

lemma forcing_total (hh : IsCurve h) {t : ℝ} (ht : 0 ≤ t) (A b : ℝ) :
    (∫ x, forcing h t A b x) = area h*t + A*area h + b*area h := by
  have hi := future_mass hh (segment_box 0 t).meas (segment_int _ _)
  have hj := (Source.atom hh 0).int.const_mul A
  have hk := (Source.atom hh t).int.const_mul b
  unfold forcing
  have hx : Integrable (fun x => future h (segment 0 t) x + A * h (0-x)) volume := hi.1.add hj
  rw [integral_add hx hk, integral_add hi.1 hj, hi.2,
    segment_total ht, integral_const_mul, integral_const_mul, atom_total hh, atom_total hh]

lemma merge_l1 (hh : IsCurve h) (hp : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (hn : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 A)) (hb : 0 ≤ b) :
    Tendsto (fun n => ∫ x, |response h (s n) (a n) b x - solo h (A+b) x|) atTop (𝓝 0) := by
  have hf (n) := forcing_source hh (s n) (hn n) hb
  have hg := (Source.atom hh 0).scale (add_nonneg (ge_of_tendsto' ha hn) hb)
  apply value_limit hh hf hg
  apply converge_of_mass hf hg
  · have hne : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with x hx
    have h1 : Tendsto (fun n => h (s n-x)) atTop (𝓝 (h (0-x))) := by
      rcases lt_or_gt_of_ne hx with h1 | h1
      · have hc : ContinuousAt h (0-x) :=
          hh.2.2.2.2.1.continuousAt (isOpen_Ioi.mem_nhds (sub_pos.mpr h1))
        exact hc.tendsto.comp (hs.sub_const _)
      · rw [hh.2.2.1 _ (by linarith)]
        apply tendsto_const_nhds.congr'
        filter_upwards [hs.eventually (gt_mem_nhds h1)] with n h
        exact (hh.2.2.1 _ (sub_nonpos.mpr (le_of_lt h))).symm
    obtain ⟨M,hM⟩ := hh.2.2.2.1
    have h2 : Tendsto (fun n => future h (segment 0 (s n)) x) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n => M*s n) atTop (𝓝 0) by simpa using hs.const_mul M)
        (fun n => future_nn hh (segment_box _ _).nn x)
      intro n
      have h3 := (pulse_integral_bounds hh (segment_box 0 (s n)) (segment_int _ _)
        (x := x) (L := 0) (U := M) (fun _ _ => ⟨hh.nn _, hM _⟩)).2
      rwa [segment_total (hp n).le] at h3
    simpa only [zero_add, add_mul, forcing] using
      (h2.add (ha.mul_const (h (0-x)))).add (h1.const_mul b)
  · simp_rw [fun n => forcing_total hh (hp n).le, integral_const_mul, atom_total hh]
    simpa [add_mul] using ((hs.const_mul (area h)).add (ha.mul_const (area h))).add_const
      (b*area h)

variable [IsProbabilityMeasure P]

lemma merge (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (hp : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (hr : ∀ᵐ ω ∂P, Tendsto (fun n => B ω (s n)) atTop (𝓝 (B ω 0)))
    (hn : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 A)) (hb : 0 ≤ b) :
    Tendsto (fun n => phi P B h (s n) (a n) b) atTop (𝓝 (psi P B h (A+b))) := by
  have hR := fun n => (response_sol hh (s n) (hn n) hb).source
  have hS := (solo_sol hh (add_nonneg (ge_of_tendsto' ha hn) hb)).source
  let Z := fun n ω => intervalMass B 0 (s n) ω + B ω 0 * a n + B ω (s n)*b
  refine average_limit hB hR hS (merge_l1 hh hp hs hn ha hb) (Z := Z)
    (Y := fun ω => B ω 0 * (A+b)) ?_ ?_ ?_
  · intro n
    exact ((mass_meas hB _ _).add ((rate_meas hB _).mul measurable_const)).add
      ((rate_meas hB _).mul measurable_const)
  · intro n ω
    exact add_nonneg (add_nonneg (integral_nonneg (hB.2.1 ω)) (mul_nonneg (hB.2.1 _ _) (hn n)))
      (mul_nonneg (hB.2.1 _ _) hb)
  · filter_upwards [hr,local_paths hB] with ω hω hw
    have hi (x y) : IntervalIntegrable (B ω) volume x y :=
      intervalIntegrable_iff.mpr ((hw.integrableOn_isCompact isCompact_uIcc).mono_set
        Set.uIoc_subset_uIcc)
    have ht := ((intervalIntegral.continuous_primitive hi 0).tendsto 0).comp hs
    have ht' : Tendsto (fun n => intervalMass B 0 (s n) ω) atTop (𝓝 0) := by
      rw [intervalIntegral.integral_same] at ht
      apply ht.congr
      exact fun n => intervalIntegral.integral_of_le (hp n).le
    simpa only [zero_add, mul_add, Z] using
      (ht'.add (ha.const_mul (B ω 0))).add (hω.mul_const b)

lemma psi_strict (hB : IsStationaryBackground P B) (hh : IsCurve h)
    (hp : 0 < ∫ ω, B ω 0 ∂P) (ha : 0 ≤ A) (hab : A < b) :
    psi P B h b < psi P B h A := by
  have hi {x : ℝ} (hx : 0 ≤ x) : Integrable
      (fun ω => Real.exp (-(B ω 0*x + pairing B (solo h x) ω))) P :=
    exp_int (((rate_meas hB 0).mul measurable_const).add
      (pair_meas hB (solo_sol hh hx).box.meas))
      (fun ω => add_nonneg (mul_nonneg (hB.2.1 _ _) hx) ((solo_sol hh hx).source.pair_nn hB ω))
  have hb := ha.trans hab.le
  have h1 := solo_sol hh ha
  have h2 := solo_sol hh hb
  have hm := pair_mono_ae hB h1.box.meas h1.int h2.box.meas h2.int
    (Sol.mono hh ((Source.atom hh 0).scale hb) h1 h2
      (fun x => mul_le_mul_of_nonneg_right hab.le (hh.nn _)))
  apply sub_pos.mp
  unfold psi
  rw [← integral_sub (hi ha) (hi hb)]
  have hn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (-(B ω 0*A + pairing B (solo h A) ω)) -
      Real.exp (-(B ω 0*b + pairing B (solo h b) ω)) := by
    filter_upwards [hm] with ω hw
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg
      (add_le_add (mul_le_mul_of_nonneg_left hab.le (hB.2.1 _ _)) hw)))
  apply (integral_nonneg_of_ae hn).lt_of_ne
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn ((hi ha).sub (hi hb))).mp he.symm
  have he' : (fun ω => B ω 0) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hm,hz] with ω hw hw'
    have heq := neg_injective (Real.exp_injective (sub_eq_zero.mp hw'))
    exact le_antisymm (le_of_not_gt (fun h => (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left hab h) hw).ne heq)) (hB.2.1 _ _)
  rw [integral_congr_ae he', integral_zero] at hp
  exact lt_irrefl _ hp

end PastMap

namespace PastMap
open Signed
variable {s u v d b a M : ℝ} {w : ℕ → ℝ}

def lastMass (h : ℝ → ℝ) (v d : ℝ) := ∫ y, pulse h d (v/d) y

lemma Params.late_eq (pack : Params h s 1 u v d) :
    (∫ y, late h s 1 u v d y) = lastMass h v d := by
  have h1 := pack.width.trans pack.sep
  have hi (n : ℕ) (x : ℝ) (hx : 0 < x) :
      iter h (two d s u v) (s+d) (↑(1/d:ℝ)) n (s+x) =
        iter h (fun _ => 1) d (↑(v/d:ℝ)) n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      have he : H h (iter h (two d s u v) (s+d) (↑(1/d:ℝ)) n) (s+x) =
          H h (iter h (fun _ => 1) d (↑(v/d:ℝ)) n) x := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [add_assoc, ih _ (add_pos hx hr)]
      rw [iter_succ, iter_succ, step, step, he]
      have hw : wire (two d s u v) (s+d) (↑(1/d:ℝ)) (s+x) =
          wire (fun _ => 1) d (↑(v/d:ℝ)) x := by
        have hd : d < s+x := pack.sep.trans (lt_add_of_pos_right _ hx)
        simp [wire, two, (add_pos h1 hx).not_ge, hx.not_ge, hd.not_ge,
          (lt_add_of_pos_right s hx).not_ge, div_eq_mul_inv, mul_comm]
      rw [hw]
  rw [← integral_add_left_eq_self (late h s 1 u v d) s]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  by_cases hx : x ∈ Set.Ioc 0 d
  · have hy : s+x ∈ Set.Ioc s (s+d) := ⟨lt_add_of_pos_right _ hx.1, add_le_add_right hx.2 _⟩
    simp only [late, pulse, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    unfold profile realV limitV
    simp_rw [fun n => hi n x hx.1]
  · have hy : s+x ∉ Set.Ioc s (s+d) := by simpa using hx
    simp only [late, pulse, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

def firstMass (h : ℝ → ℝ) (s u v d : ℝ) := ∫ y, early h s 1 u v d y

lemma Params.early_bounds (pack : Params h s 1 u v d) (hM : ∀ x, h x ≤ M) :
    0 ≤ firstMass h s u v d ∧ firstMass h s u v d ≤ u ∧
      ∀ x, 0 ≤ future h (early h s 1 u v d) x ∧ future h (early h s 1 u v d) x ≤ M*u := by
  have ho (x) (hx : x ∉ Set.Ioc 0 (0+d)) : early h s 1 u v d x = 0 := by
    rw [zero_add] at hx
    exact Set.indicator_of_notMem hx _
  have hu : Box (u/d) (early h s 1 u v d) := by
    refine ⟨pack.early_box.meas,pack.early_box.nn,fun x => ?_⟩
    by_cases hx : x ∈ Set.Ioc 0 d
    · rw [pack.early_formula hx, one_mul]
      exact mul_le_of_le_one_right (div_nonneg pack.first.1 pack.width.le) (pack.exp_le _)
    · rw [ho x (by rwa [zero_add])]
      exact div_nonneg pack.first.1 pack.width.le
  obtain ⟨hi,hl⟩ := box_supported hu pack.width ho
  rw [mul_div_cancel₀ _ pack.width.ne'] at hl
  refine ⟨integral_nonneg hu.nn,hl,fun x => ⟨future_nn pack.curve hu.nn x,?_⟩⟩
  exact (pulse_integral_bounds pack.curve hu hi (x := x) (L := 0)
    (fun _ _ => ⟨pack.curve.nn _,hM _⟩)).2.trans
      (mul_le_mul_of_nonneg_left hl ((pack.curve.nn 0).trans (hM 0)))

def Fits (M u Q a : ℝ) :=
  a ∈ Set.Icc (0:ℝ) u ∧ u*Real.exp (-(M*u+Q)) ≤ a ∧ a ≤ u*Real.exp (-Q)

lemma Packet.approx (pack : Packet h s 1 u v w) (hM : ∀ x, h x ≤ M)
    (hb : Tendsto (fun n => lastMass h v (w n)) atTop (𝓝 b))
    (ha : Tendsto (fun n => firstMass h s u v (w n)) atTop (𝓝 a)) :
    Fits M u (gap h s+h s*b) a := by
  have hl : Tendsto (fun n => ∫ y, late h s 1 u v (w n) y) atTop (𝓝 b) :=
    hb.congr fun n => (pack.par n).late_eq.symm
  let Q := gap h s + h s*b
  have hm (n) := (pack.par n).early_bounds hM
  have bound (ε : ℝ) (he : 0 < ε) :
      u*Real.exp (-(M*u+(Q+ε))) ≤ a ∧ a ≤ u*Real.exp (-(Q-ε)) := by
    have ht : ∀ᶠ n in atTop, u*Real.exp (-(M*u+(Q+ε))) ≤ firstMass h s u v (w n) ∧
        firstMass h s u v (w n) ≤ u*Real.exp (-(Q-ε)) := by
      filter_upwards [pack.external hl ε he] with n hn
      have hd := (pack.par n).width
      have h1 (x) (hx : x ∈ Set.Ioc 0 (w n)) :
          u/w n * Real.exp (-(M*u+(Q+ε))) ≤ early h s 1 u v (w n) x ∧
          early h s 1 u v (w n) x ≤ u/w n * Real.exp (-(Q-ε)) := by
        have h2 := abs_le.mp (hn x hx)
        have h3 := (hm n).2.2 x
        rw [(pack.par n).early_formula hx, one_mul, (pack.par n).split_future hx.1]
        constructor <;> apply mul_le_mul_of_nonneg_left _ (div_nonneg (pack.par n).first.1 hd.le)
          <;> apply Real.exp_le_exp.mpr <;> unfold Q <;> linarith
      have hc (c : ℝ) : IntegrableOn (fun _ => c) (Set.Ioc 0 (w n)) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hi := (pack.fstN.1.int n).integrableOn (s := Set.Ioc 0 (w n))
      have h2 := setIntegral_mono_on (hc _) hi measurableSet_Ioc (fun x hx => (h1 x hx).1)
      have h3 := setIntegral_mono_on hi (hc _) measurableSet_Ioc (fun x hx => (h1 x hx).2)
      have ho : ∀ x, x ∉ Set.Ioc 0 (w n) → early h s 1 u v (w n) x = 0 :=
        fun x hx => Set.indicator_of_notMem hx _
      rw [mass_on ho, setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hd.le,
        smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hd.ne'] at h2 h3
      exact ⟨h2,h3⟩
    exact ⟨ge_of_tendsto ha (ht.mono fun _ H => H.1),le_of_tendsto ha (ht.mono fun _ H => H.2)⟩
  have he : Tendsto (fun ε => u*Real.exp (-(M*u+(Q+ε)))) (𝓝[>] 0)
      (𝓝 (u*Real.exp (-(M*u+Q)))) := by
    simpa only [ContinuousWithinAt, add_zero, sub_zero] using (show Continuous (fun ε => u*Real.exp (-(M*u+(Q+ε)))) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
  have he' : Tendsto (fun ε => u*Real.exp (-(Q-ε))) (𝓝[>] 0) (𝓝 (u*Real.exp (-Q))) := by
    simpa only [ContinuousWithinAt, add_zero, sub_zero] using (show Continuous (fun ε => u*Real.exp (-(Q-ε))) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)
  exact ⟨⟨ge_of_tendsto' ha (fun n => (hm n).1), le_of_tendsto' ha (fun n => (hm n).2.1)⟩,
    le_of_tendsto he (eventually_mem_nhdsWithin.mono fun ε h => (bound ε h).1),
    ge_of_tendsto he' (eventually_mem_nhdsWithin.mono fun ε h => (bound ε h).2)⟩

end PastMap

namespace PastMap
open Signed

lemma extract_pair {L U : ℝ} {x y : ℕ → ℝ}
    (hx : ∀ n, x n ∈ Set.Icc L U) (hy : ∀ n, y n ∈ Set.Icc L U) :
    ∃ a ∈ Set.Icc L U, ∃ b ∈ Set.Icc L U, ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      Tendsto (fun n => x (m n)) atTop (𝓝 a) ∧ Tendsto (fun n => y (m n)) atTop (𝓝 b) := by
  obtain ⟨a,ha,i,hi,h1⟩ := isCompact_Icc.tendsto_subseq hx
  obtain ⟨b,hb,j,hj,h2⟩ := isCompact_Icc.tendsto_subseq (x := y ∘ i) (fun n => hy (i n))
  exact ⟨a,ha,b,hb,i ∘ j,hi.tendsto_atTop.comp hj.tendsto_atTop,h1.comp hj.tendsto_atTop,h2⟩

variable {v M p b c u s : ℝ} {m : ℕ → ℕ}

lemma lastMass_box (hh : IsCurve h) (hv : 0 < v) (n : ℕ) :
    lastMass h v (width n) ∈ Set.Icc 0 (1+v) := by
  have hd : 0 < width n := by unfold width; positivity
  have ht := div_pos hv hd
  obtain ⟨⟨_,_,hbox⟩,_⟩ := pulse_basic hh hd ht
  refine ⟨integral_nonneg hbox.nn, (pulse_integral_le hh hd ht).trans ?_⟩
  rw [mul_div_cancel₀ _ hd.ne']
  exact add_le_add_left (by unfold width; rw [div_le_one (by positivity)]; simp) _

lemma select_late (hh : IsCurve h) (hg : IsCurve g) (hM : ∀ x, h x ≤ M)
    (hp : 0 ≤ p) (hp' : p < 1) :
    ∃ v ∈ Set.Ioc (0:ℝ) 1, ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ p*c < b ∧
      ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
        Tendsto (fun n => lastMass h v (width (m n))) atTop (𝓝 b) ∧
        Tendsto (fun n => lastMass g v (width (m n))) atTop (𝓝 c) := by
  have hpos := (hh.nn 0).trans (hM 0)
  let v := (1-p)/(2*(M+1))
  have hv : 0 < v := by unfold v; have := sub_pos.mpr hp'; positivity
  have hv' : v ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hlt : p < 1 - M*v := by
    have he : v * (2*(M+1)) = 1-p := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨b,hb,c,hc,m,hm,h1,h2⟩ := extract_pair (lastMass_box hh hv) (lastMass_box hg hv)
  refine ⟨v,⟨hv,hv'⟩,b,c,hb.1,hc.1,?_,m,hm,h1,h2⟩
  have hub (k : ℝ → ℝ) (hk : IsCurve k) (n : ℕ) :
      lastMass k v (width (m n)) ≤ width (m n) + v := by
    have hd : 0 < width (m n) := by unfold width; positivity
    simpa only [mul_div_cancel₀ _ hd.ne', lastMass] using pulse_integral_le hk hd (div_pos hv hd)
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 : Tendsto (fun n => width (m n)+v) atTop (𝓝 v) := by
    simpa using (hw.comp hm).add_const v
  have hc' := le_of_tendsto_of_tendsto' h2 h3 (hub g hg)
  have hb' := le_of_tendsto_of_tendsto' h1 h3 (hub h hh)
  have hl : v*Real.exp (-(M*b)) ≤ b := by
    by_contra! hlt'
    have hh' : ∀ᶠ n in atTop, lastMass h v (width (m n)) < v*Real.exp
        (-(M*lastMass h v (width (m n)))) :=
      h1.eventually_lt ((h1.const_mul M).neg.rexp.const_mul v) hlt'
    obtain ⟨n,hn⟩ := hh'.exists
    have hd : 0 < width (m n) := by unfold width; positivity
    exact (lt_irrefl _) (large_pulse hh hd (div_pos hv hd) hM
      (R := lastMass h v (width (m n))) (by rwa [mul_div_cancel₀ _ hd.ne']))
  apply (mul_le_mul_of_nonneg_left hc' hp).trans_lt
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left (show p < Real.exp (-(M*b)) by
    linarith [Real.add_one_le_exp (-(M*b)), mul_le_mul_of_nonneg_left hb' hpos]) hv).trans_le hl

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma at_spacing (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hM : ∀ x, h x ≤ M) (hM' : ∀ x, g x ≤ M)
    (hm : Tendsto m atTop atTop)
    (hb : Tendsto (fun n => lastMass h v (width (m n))) atTop (𝓝 b))
    (hc : Tendsto (fun n => lastMass g v (width (m n))) atTop (𝓝 c))
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 < s) (h0 : RateTime P B 0) (h1 : RateTime P B s)
    (h0' : RateTime P' B' 0) (h1' : RateTime P' B' s) :
    ∃ a a', Fits M u (gap h s+h s*b) a ∧ Fits M u (gap g s+g s*c) a' ∧
      phi P B h s a b = phi P' B' g s a' c := by
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hw.comp hm).eventually (gt_mem_nhds hs))
  let w := fun n => width (m (n+N))
  have params {k} (hk : IsCurve k) (n) : Params k s 1 u v (w n) :=
    ⟨hk,by unfold w width; positivity,hN _ (Nat.le_add_left _ _),zero_le_one,hu,hv⟩
  have hfit {k} (hk : IsCurve k) (hK : ∀ x, k x ≤ M) (n) :
      firstMass k s u v (w n) ∈ Set.Icc 0 u :=
    ⟨((params hk n).early_bounds hK).1,((params hk n).early_bounds hK).2.1⟩
  obtain ⟨a,_,a',_,i,hi,h2,h3⟩ := extract_pair (hfit hh hM) (hfit hg hM')
  have hsub := (tendsto_add_atTop_nat N).comp hi
  have hidx := hm.comp hsub
  have packet {k} (hk : IsCurve k) : Packet k s 1 u v (w ∘ i) :=
    ⟨fun n => params hk (i n),hw.comp hidx⟩
  refine ⟨a,a',(packet hh).approx hM (hb.comp hsub) h2,
    (packet hg).approx hM' (hc.comp hsub) h3, ?_⟩
  have hh1 := (packet hh).limit hB (h0.mono fun ω h => h.comp hidx)
    (h1.mono fun ω h => h.comp hidx) h2
    ((hb.comp hsub).congr (fun n => ((packet hh).par n).late_eq.symm))
  have hh2 := (packet hg).limit hB' (h0'.mono fun ω h => h.comp hidx)
    (h1'.mono fun ω h => h.comp hidx) h3
    ((hc.comp hsub).congr (fun n => ((packet hg).par n).late_eq.symm))
  apply tendsto_nhds_unique _ hh2
  apply hh1.congr
  intro n
  have hd := ((packet hh).par n).width
  exact signed_equality hB hB' hh hg hlaw (two_box hu hv) (add_pos hs hd)
    (lt_trans (by norm_num) (div_pos zero_lt_one hd)) (two_past _ _ _ _)

end PastMap

namespace PastMap

def AtOrigin (h : ℝ → ℝ) (r : ℝ) :=
  ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧ Tendsto (h ∘ s) atTop (𝓝 r)

lemma origin_exists (hh : IsCurve h) :
    ∃ r, 0 ≤ r ∧ AtOrigin h r := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  have hw : Tendsto Signed.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨r,hr,m,hm,ht⟩ := isCompact_Icc.tendsto_subseq (x := h ∘ Signed.width)
    (fun n => show h (Signed.width n) ∈ Set.Icc 0 M from ⟨hh.nn _,hM _⟩)
  exact ⟨r,hr.1,Signed.width ∘ m, fun n => by simp [Signed.width]; positivity,
    hw.comp hm.tendsto_atTop,ht⟩

lemma origin_unique (hh : IsCurve h)
    (hu : ∀ r t, AtOrigin h r → AtOrigin h t → r < t → False) :
    ∃ e, 0 ≤ e ∧ Tendsto h (𝓝[>] 0) (𝓝 e) := by
  obtain ⟨e,he,he'⟩ := origin_exists hh
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  refine ⟨e,he,tendsto_iff_seq_tendsto.mpr ?_⟩
  intro s hs
  obtain ⟨hs',hp⟩ := tendsto_nhdsWithin_iff.mp hs
  apply Metric.tendsto_nhds.mpr
  intro ε heps
  by_contra hbad
  have hf : ∃ᶠ n in atTop, ε ≤ dist (h (s n)) e := by
    simpa only [not_eventually, not_lt, Function.comp_apply] using hbad
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := M)).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const) :
      IsClosed {x : ℝ | ε ≤ dist x e})
  obtain ⟨r,hr,m,hm,ht⟩ := hc.tendsto_subseq' (x := h ∘ s)
    (hf.mono fun n hn => ⟨⟨hh.nn _, hM _⟩,hn⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hm.tendsto_atTop.eventually hp)
  have h1 : AtOrigin h r :=
    ⟨fun n => s (m (n+N)), fun n => hN _ (Nat.le_add_left _ _),
      (hs'.comp hm.tendsto_atTop).comp (tendsto_add_atTop_nat N),
      ht.comp (tendsto_add_atTop_nat N)⟩
  have hre : r = e := le_antisymm (le_of_not_gt (hu _ _ he' h1))
    (le_of_not_gt (hu _ _ h1 he'))
  exact (heps.trans_le hr.2).ne (dist_eq_zero.mpr hre).symm

variable {M u b c v r p : ℝ} {m : ℕ → ℕ}

lemma Fits.closed {a q : ℕ → ℝ} {A Q : ℝ} (hf : ∀ n, Fits M u (q n) (a n))
    (ha : Tendsto a atTop (𝓝 A)) (hq : Tendsto q atTop (𝓝 Q)) : Fits M u Q A :=
  ⟨isClosed_Icc.mem_of_tendsto ha (Eventually.of_forall fun n => (hf n).1),
    le_of_tendsto_of_tendsto' ((hq.const_add (M*u)).neg.rexp.const_mul u) ha
      (fun n => (hf n).2.1),
    le_of_tendsto_of_tendsto' ha (hq.neg.rexp.const_mul u) (fun n => (hf n).2.2)⟩

def Joined (P : Measure Ω) (B : Ω → ℝ → ℝ) (h : ℝ → ℝ)
    (P' : Measure Ω') (B' : Ω' → ℝ → ℝ) (g : ℝ → ℝ) (M p b c r : ℝ) :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∃ a a', Fits M u (r*b) a ∧ Fits M u (p*r*c) a' ∧
    psi P B h (a+b) = psi P' B' g (a'+c)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma combine (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hM : ∀ x, h x ≤ M) (hM' : ∀ x, g x ≤ M) (hprop : ∀ x, 0 < x → g x = p*h x)
    (hm : Tendsto m atTop atTop)
    (hb : Tendsto (fun n => lastMass h v (Signed.width (m n))) atTop (𝓝 b))
    (hc : Tendsto (fun n => lastMass g v (Signed.width (m n))) atTop (𝓝 c))
    (hb' : 0 ≤ b) (hc' : 0 ≤ c) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    (hr : Tendsto (h ∘ s) atTop (𝓝 r))
    (h0 : RateTime P B 0) (h1 : ∀ n, RateTime P B (s n))
    (h0' : RateTime P' B' 0) (h1' : ∀ n, RateTime P' B' (s n))
    (hw : ∀ᵐ ω ∂P, Tendsto (fun n => B ω (s n)) atTop (𝓝 (B ω 0)))
    (hw' : ∀ᵐ ω ∂P', Tendsto (fun n => B' ω (s n)) atTop (𝓝 (B' ω 0))) :
    Joined P B h P' B' g M p b c r := by
  intro u hu
  choose a a' hfit hfit' he using fun n =>
    at_spacing hB hB' hh hg hlaw hM hM' hm hb hc hu hv (hs n) h0 (h1 n) h0' (h1' n)
  obtain ⟨A,_,A',_,i,hi,h2,h3⟩ := extract_pair (x := a) (y := a') (fun n => (hfit n).1)
    (fun n => (hfit' n).1)
  have hq {k : ℝ → ℝ} (hk : IsCurve k) {z : ℝ} (hz : Tendsto (k ∘ s) atTop (𝓝 z)) (d : ℝ) :
      Tendsto (fun n => gap k (s n)+k (s n)*d) atTop (𝓝 (z*d)) := by
    have hlim := ((gap_cont hk).tendsto 0).comp ht
    rw [show gap k 0 = 0 by simp [gap]] at hlim
    simpa only [zero_add,Function.comp_def] using hlim.add (hz.mul_const d)
  have hr' : Tendsto (g ∘ s) atTop (𝓝 (p*r)) :=
    (hr.const_mul p).congr fun n => (hprop _ (hs n)).symm
  refine ⟨A,A',Fits.closed (fun n => hfit (i n)) h2 ((hq hh hr b).comp hi),
    Fits.closed (fun n => hfit' (i n)) h3 ((hq hg hr' c).comp hi),?_⟩
  have hl := merge hB hh (fun n => hs (i n)) (ht.comp hi) (hw.mono fun _ h => h.comp hi)
    (fun n => (hfit (i n)).1.1) h2 hb'
  have hl' := merge hB' hg (fun n => hs (i n)) (ht.comp hi) (hw'.mono fun _ h => h.comp hi)
    (fun n => (hfit' (i n)).1.1) h3 hc'
  exact tendsto_nhds_unique (hl.congr fun n => he (i n)) hl'

end PastMap

lemma RateTime.shift {x s : ℝ} (hr : RateTime P B (s+x)) : RateTime P (translate B x) s := by
  filter_upwards [hr] with ω hω
  apply hω.congr
  intro n
  unfold oscillation
  dsimp only
  have he := congrFun (translate_mass (fun ω y => ‖B ω y - B ω (s+x)‖)
    x s (s+Signed.width n)) ω
  rw [add_right_comm s (Signed.width n) x] at he
  exact congrArg (fun a => (Signed.width n)⁻¹ * a) he.symm

namespace PastMap
variable {M b c v r p : ℝ} {m : ℕ → ℕ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma joined_ae (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hM : ∀ x, h x ≤ M) (hM' : ∀ x, g x ≤ M) (hprop : ∀ x, 0 < x → g x = p*h x)
    (hm : Tendsto m atTop atTop)
    (hb : Tendsto (fun n => lastMass h v (Signed.width (m n))) atTop (𝓝 b))
    (hc : Tendsto (fun n => lastMass g v (Signed.width (m n))) atTop (𝓝 c))
    (hb' : 0 ≤ b) (hc' : 0 ≤ c) (hv : v ∈ Set.Icc (0:ℝ) 1) (hr : AtOrigin h r) :
    ∀ᵐ x : ℝ, x ∈ Set.Ioo (-1:ℝ) 1 →
      Joined P (translate B x) h P' (translate B' x) g M p b c r := by
  obtain ⟨s,hs,ht,hr⟩ := hr
  obtain ⟨i,hi,hw⟩ := move_seq hB ht
  obtain ⟨j,hj,hw'⟩ := move_seq hB' (ht.comp hi.tendsto_atTop)
  have hgood := (ae_rate_time hB).and (ae_rate_time hB')
  have hgood' := ae_all_iff.mpr (fun n => (measurePreserving_add_left volume (s n)).quasiMeasurePreserving.ae hgood)
  filter_upwards [hgood,hgood',hw,hw'] with x hx hy hw hw'
  intro hmem
  have hij := hi.tendsto_atTop.comp hj.tendsto_atTop
  apply combine (hB.translate_by x) (hB'.translate_by x) hh hg (hlaw.translate_by x)
    hM hM' hprop hm hb hc hb' hc' hv (fun n => hs (i (j n))) (ht.comp hij) (hr.comp hij)
  · exact RateTime.shift (by simpa using hx.1)
  · exact fun n => RateTime.shift (hy _).1
  · exact RateTime.shift (by simpa using hx.2)
  · exact fun n => RateTime.shift (hy _).2
  · simpa only [translate,zero_add,Function.comp_def] using (hw hmem).mono
      (fun ω h => h.comp hj.tendsto_atTop)
  · simpa only [translate,zero_add,Function.comp_def] using hw' hmem

end PastMap

namespace PastMap
variable {M b c r t p : ℝ}

lemma choose_split (hM : 0 ≤ M) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hbc : p*c < b) (hrt : r < t) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
      y * Real.exp (-(t*b)) < x * Real.exp (-(M*x+r*b)) ∧
      x * Real.exp (-(p*r*c)) < y * Real.exp (-(M*y+p*t*c)) := by
  let D := (t-r) * (b+p*c)/2
  have h1 : (t-r)*(p*c) < D := by unfold D; linarith [mul_lt_mul_of_pos_left hbc (sub_pos.mpr hrt)]
  have h2 : D < (t-r)*b := by unfold D; linarith [mul_lt_mul_of_pos_left hbc (sub_pos.mpr hrt)]
  have hD : 0 < D := lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hrt.le) (mul_nonneg hp hc)) h1
  have h3 : D - (t-r)*(p*c) > 0 := sub_pos.mpr h1
  have h4 : (t-r)*b-D > 0 := sub_pos.mpr h2
  have hf : Tendsto (fun x : ℝ => M*x) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hlim.const_mul M
  obtain ⟨y,hy,h5,h6,h7⟩ := (eventually_mem_nhdsWithin.and
    ((hf.eventually (gt_mem_nhds h3)).and ((hf.eventually (gt_mem_nhds h4)).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))))).exists
  have hy' : 0 < y := hy
  have h8 := mul_le_of_le_one_right hy'.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hD.le))
  have h9 := (show y < 1 from h7).le
  refine ⟨y*Real.exp (-D),⟨by positivity,h8.trans h9⟩,y,⟨hy'.le,h9⟩,?_,?_⟩
  · rw [mul_assoc, ← Real.exp_add]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left h8 hM,show M*y < (t-r)*b-D from h6])) hy'
  · rw [mul_assoc, ← Real.exp_add]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by
      linarith [show M*y < D - (t-r)*(p*c) from h5])) hy'

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma incompatible (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (h0 : 0 < ∫ ω, B ω 0 ∂P) (h0' : 0 < ∫ ω, B' ω 0 ∂P')
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbc : p*c < b) (hrt : r < t)
    (hr : Joined P B h P' B' g M p b c r)
    (ht : Joined P B h P' B' g M p b c t) : False := by
  obtain ⟨x,hx,y,hy,h1,h2⟩ := choose_split hM hp hc hbc hrt
  obtain ⟨a,a',ha,ha',he⟩ := hr x hx
  obtain ⟨d,d',hd,hd',he'⟩ := ht y hy
  have ht1 := psi_strict hB hh h0 (add_nonneg hd.1.1 hb)
    (add_lt_add_left (hd.2.2.trans_lt (h1.trans_le ha.2.1)) b)
  have ht2 := psi_strict hB' hg h0' (add_nonneg ha'.1.1 hc)
    (add_lt_add_left (ha'.2.2.trans_lt (h2.trans_le hd'.2.1)) c)
  rw [he,he'] at ht1
  exact ht1.not_ge ht2.le

lemma scale_height (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hp : 0 ≤ p) (hp' : p < 1) (hprop : ∀ x, 0 < x → g x = p*h x) :
    ∃ e, 0 ≤ e ∧ Tendsto h (𝓝[>] 0) (𝓝 e) := by
  obtain ⟨M,hM⟩ := hh.2.2.2.1
  have hnn := (hh.nn 0).trans (hM 0)
  have hM' (x) : g x ≤ M := by
    rcases le_or_gt x 0 with hx|hx
    · rw [hg.2.2.1 x hx]; exact hnn
    · rw [hprop x hx]
      exact (mul_le_of_le_one_left (hh.nn _) hp'.le).trans (hM _)
  obtain ⟨v,hv,b,c,hb,hc,hbc,m,hm,h1,h2⟩ := select_late hh hg hM hp hp'
  obtain ⟨β,hβ,hmean⟩ := hB.2.2.1
  obtain ⟨β',hβ',hmean'⟩ := hB'.2.2.1
  apply origin_unique hh
  intro r t hr ht hrt
  have H {z} (hz : AtOrigin h z) := joined_ae hB hB' hh hg hlaw hM hM' hprop hm h1 h2 hb hc
    (Set.Ioc_subset_Icc_self hv) hz
  have ha : ∀ᵐ x : ℝ, x ∉ Set.Ioo (-1:ℝ) 1 := by
    filter_upwards [H hr,H ht,hmean,hmean'] with x hx hy h0 h0'
    intro hm'
    apply incompatible (hB.translate_by x) (hB'.translate_by x) hh hg _ _ hnn hp hb hc hbc hrt
      (hx hm') (hy hm')
    · simpa only [translate,zero_add,h0.2] using hβ
    · simpa only [translate,zero_add,h0'.2] using hβ'
  have hn : volume (Set.Ioo (-1:ℝ) 1) = 0 := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using ha
  norm_num [Real.volume_Ioo] at hn

end PastMap

lemma positive_height_of_scale [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsStationaryBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hne : ∃ t, 0 < t ∧ 0 < h t) {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hprop : ∀ x, 0 < x → g x = p*h x) :
    ∃ e, 0 < e ∧ Tendsto h (𝓝[>] 0) (𝓝 e) := by
  obtain ⟨e,he,ht⟩ := PastMap.scale_height hB hB' hh hg hlaw hp hp' hprop
  rcases he.eq_or_lt with hzero|hpos
  · subst e
    obtain ⟨t,h1,h2⟩ := hne
    have hl := (hh.small_of_zero_limit ht).le hB hB' hh hg hlaw h1
    rw [hprop t h1] at hl
    exact False.elim ((mul_lt_of_lt_one_left h2 hp').not_ge hl)
  · exact ⟨e,hpos,ht⟩

namespace PastMap
variable {e y r γ n z : ℝ}

def invAmp (e x : ℝ) := (Real.exp (e*x)-1)/e

lemma inv_nonneg (he : 0 < e) (hz : 0 ≤ z) : 0 ≤ invAmp e z :=
  div_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg he.le hz))) he.le

lemma amplitude_nonneg (he : 0 < e) (hz : 0 ≤ z) : 0 ≤ amplitude e z :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg he.le hz))) he.le

lemma amplitude_le (he : 0 < e) (hz : 0 ≤ z) : amplitude e z ≤ z := by
  unfold amplitude
  rw [div_le_iff₀ he]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+e*z by positivity)]

lemma amp_inv (he : 0 < e) (z : ℝ) : amplitude e (invAmp e z) = z := by
  rw [amplitude, invAmp, mul_div_cancel₀ _ he.ne', add_sub_cancel,
    Real.log_exp, mul_div_cancel_left₀ _ he.ne']

lemma inv_amp (he : 0 < e) (hz : 0 ≤ z) : invAmp e (amplitude e z) = z := by
  rw [invAmp, amplitude, mul_div_cancel₀ _ he.ne', Real.exp_log (by positivity),
    add_sub_cancel_left, mul_div_cancel_left₀ _ he.ne']

lemma inv_mono (he : 0 < e) : StrictMono (invAmp e) := by
  intro x y h
  exact div_lt_div_of_pos_right (sub_lt_sub_right
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h he)) _) he

def largeInput (e γ r n z : ℝ) :=
  invAmp e (n+(2-z)*r) * Real.exp (γ+e*r*z)

def back (e γ r n z : ℝ) := amplitude e (largeInput e γ r n z)
def front (e γ r n z : ℝ) :=
  amplitude e (invAmp e z * Real.exp (-(γ+e*r*back e γ r n z)))

structure Range (e γ r n : ℝ) : Prop where
  pos : 0 < e
  gap : 0 ≤ γ
  ratio : r ∈ Set.Ioo (0:ℝ) 1
  index : 0 ≤ n

namespace Range
variable (par : Range e γ r n)
include par

lemma input (hz : z ∈ Set.Icc (0:ℝ) 2) : 0 ≤ largeInput e γ r n z :=
  mul_nonneg (inv_nonneg par.pos (add_nonneg par.index
    (mul_nonneg (sub_nonneg.mpr hz.2) par.ratio.1.le))) (Real.exp_pos _).le

lemma boost (hz : z ∈ Set.Icc (0:ℝ) 2) : n ≤ back e γ r n z := by
  have h := par.pos
  apply (inv_mono h).le_iff_le.mp
  rw [back, inv_amp h (par.input hz)]
  exact ((inv_mono h).monotone (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hz.2) par.ratio.1.le))).trans
    (le_mul_of_one_le_right (inv_nonneg h (add_nonneg par.index
      (mul_nonneg (sub_nonneg.mpr hz.2) par.ratio.1.le)))
      (Real.one_le_exp_iff.mpr (add_nonneg par.gap
        (mul_nonneg (mul_nonneg h.le par.ratio.1.le) hz.1))))

lemma identity (hz : z ∈ Set.Icc (0:ℝ) 2) :
    Real.exp (e*back e γ r n z) =
      1 + Real.exp (γ+e*(n+2*r)) - Real.exp (γ+e*r*z) := by
  have hp := par.pos
  have hu := par.input hz
  rw [back, amplitude, mul_div_cancel₀ _ hp.ne', Real.exp_log (by positivity),
    largeInput, ← mul_assoc, invAmp, mul_div_cancel₀ _ hp.ne',
    sub_mul, one_mul, ← Real.exp_add]
  rw [show e*(n+(2-z)*r)+(γ+e*r*z) = γ+e*(n+2*r) by ring]
  ring

lemma close (hz : z ∈ Set.Icc (0:ℝ) 2) :
    0 ≤ back e γ r n z - back e γ r n 2 ∧
    back e γ r n z - back e γ r n 2 ≤
      (Real.exp (γ+e*r*2)/e) * Real.exp (-(e*r)*n) := by
  have h2 : (2:ℝ) ∈ Set.Icc (0:ℝ) 2 := ⟨by norm_num,le_rfl⟩
  have hp := par.pos
  have hr := par.ratio.1
  have h1 := Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_left hz.2 (mul_nonneg hp.le hr.le)) γ)
  have he := par.identity hz
  have he' := par.identity h2
  have hh : back e γ r n 2 ≤ back e γ r n z := by
    apply le_of_mul_le_mul_left _ hp
    apply Real.exp_le_exp.mp
    linarith
  refine ⟨sub_nonneg.mpr hh, ?_⟩
  let D := back e γ r n z - back e γ r n 2
  have hu : e*D*Real.exp (e*back e γ r n 2) ≤ Real.exp (γ+e*r*2) := by
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (e*D))
      (Real.exp_pos (e*back e γ r n 2)).le
    rw [← Real.exp_add, show e*D+e*back e γ r n 2 = e*back e γ r n z by unfold D; ring] at h3
    linarith [Real.exp_pos (γ+e*r*z)]
  have h4 : e*r*n ≤ e*back e γ r n 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le par.ratio.2.le) par.index).trans
      (mul_le_mul_of_nonneg_left (par.boost h2) hp.le)
  have h5 := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4)
    (mul_nonneg hp.le (sub_nonneg.mpr hh))).trans hu
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), le_div_iff₀ hp]
  unfold D at *
  linarith

lemma front_le (hz : z ∈ Set.Icc (0:ℝ) 2) :
    0 ≤ front e γ r n z ∧ front e γ r n z ≤ invAmp e 2 * Real.exp (-(e*r)*n) := by
  have he := par.pos
  have hn := mul_nonneg (inv_nonneg he hz.1) (Real.exp_pos (-(γ+e*r*back e γ r n z))).le
  refine ⟨amplitude_nonneg he hn, (amplitude_le he hn).trans ?_⟩
  exact mul_le_mul ((inv_mono he).monotone hz.2)
    (Real.exp_le_exp.mpr (by
      rw [neg_mul]
      exact neg_le_neg ((mul_le_mul_of_nonneg_left (par.boost hz) (mul_nonneg he.le par.ratio.1.le)).trans
        (le_add_of_nonneg_left par.gap)))) (Real.exp_pos _).le
      (inv_nonneg he (by norm_num))

end Range
end PastMap

namespace PastMap

lemma gap_nn (hh : IsCurve h) {s : ℝ} (hs : 0 < s) : 0 ≤ gap h s := by
  rw [gap,intervalIntegral.integral_of_le hs.le]
  exact integral_nonneg hh.nn

lemma reflected_masses [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsStationaryBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve (fun _ => 0))
    (hlaw : SameTiming P B h P' B' (fun _ => 0))
    {s e r n z : ℝ} (hs : 0 < s) (h0 : RateTime P B 0) (h1 : RateTime P B s)
    (hlim : Tendsto h (𝓝[>] 0) (𝓝 e)) (hr : h s = e*r)
    (par : Range e (gap h s) r n) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    phi P B h s (n+(2-z)*r) z =
      phi P B h s (front e (gap h s) r n z) (back e (gap h s) r n z) := by
  have he := par.pos
  have heq := probe_symm hB hB' hh hg hlaw hs h0 h1 he hlim (par.input hz) (inv_nonneg he hz.1)
  unfold probe at heq
  rw [amp_inv he, hr] at heq
  unfold front back
  change _ = phi P B h s _ _
  convert heq using 2
  rw [largeInput, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, amp_inv he]

end PastMap

end QuakeTiming
