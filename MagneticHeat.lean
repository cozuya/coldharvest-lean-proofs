module
public import Mathlib
@[expose] public section
noncomputable section

namespace MagneticHeat

open MeasureTheory Filter
open scoped Topology

/- Work on the real lift of the box of period 2π in each coordinate.
   Spatial averages are normalized to give the whole box mass one.
   The observation interval is [0,1]. For t > 1 the velocity and force
   are held at their terminal values. Euler is asserted for t ≤ 1. -/

/-- Temporal rate of wave n, starting at one. -/
def rate (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Positive integer spatial frequency of wave n. -/
def freq (n : ℕ) : ℝ := rate n ^ 4

/-- Amplitude scale for the induced magnetic coefficient. -/
def weight (n : ℕ) : ℝ := 1 / Real.sqrt (rate n)

/-- Sine coefficient of vertical velocity. The constant term makes the
integral of this coefficient over the observation interval zero. -/
def speedCoeff (n : ℕ) (t : ℝ) : ℝ :=
  let a := rate n
  let s := a * max (1 - t) 0
  weight n * a / freq n * ((s - 1) * Real.exp (-s) + Real.exp (-a))

/-- Sine coefficient of the imposed vertical acceleration. -/
def forceCoeff (n : ℕ) (t : ℝ) : ℝ :=
  let a := rate n
  let s := a * max (1 - t) 0
  weight n * a ^ 2 / freq n * ((s - 2) * Real.exp (-s))

/-- Vertical speed at horizontal coordinate x. -/
def speed (t x : ℝ) : ℝ :=
  ∑' n : ℕ, speedCoeff n t * Real.sin (freq n * x)

/-- Vertical drive at horizontal coordinate x. -/
def drive (t x : ℝ) : ℝ :=
  ∑' n : ℕ, forceCoeff n t * Real.sin (freq n * x)

/-- The prescribed fluid velocity at (x,y,z). -/
def velocity (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, speed t p.1)

/-- Body force per unit mass, with pressure identically zero. -/
def bodyForce (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, drive t p.1)

/-- Position at time t of the particle at p at time s. -/
def path (s : ℝ) (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 + ∫ r in s..t, speed r p.1)

/-- Vertical magnetic component in the indicated cosine modes. -/
def vertical (b : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' n : ℕ, b n t * Real.cos (freq n * x)

/-- Magnetic field with constant first component and zero second component. -/
def magnetic (b : ℕ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1, 0, vertical b t p.1)

/-- The second component of the current, given by the sine series for
minus the horizontal derivative of the vertical magnetic component. -/
def current (b : ℕ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∑' n : ℕ, freq n * b n t * Real.sin (freq n * x)

/-- Fourier form of induction for the solenoidal field B = (1,0,β).
The cross product u × B is (0,speed,0), so only the vertical equation
∂t β = ∂x speed + η ∂xx β remains. The initial field is (1,0,0). -/
def IsInduction (η : ℝ) (b : ℕ → ℝ → ℝ) : Prop :=
  ∀ n : ℕ, b n 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (b n) (freq n * speedCoeff n t - η * freq n ^ 2 * b n t)
      (Set.Icc 0 1) t

/-- Magnetic coefficients obtained by the integrating factor formula. -/
def induced (η : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let d := η * freq n ^ 2
  Real.exp (-d * t) * (∫ r in (0 : ℝ)..t,
    Real.exp (d * r) * (freq n * speedCoeff n r))

/-- Half the spatial mean of the squared magnetic magnitude in Fourier coordinates. -/
def energy (b : ℕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / 2 + (∑' n : ℕ, (b n t) ^ 2) / 4

/-- Contribution of one current mode to the heat on [0,1]. -/
def modeHeat (η : ℝ) (b : ℕ → ℝ → ℝ) (n : ℕ) : ℝ :=
  η * freq n ^ 2 / 2 * (∫ t in (0 : ℝ)..1, (b n t) ^ 2)

/-- Total resistive heat in Fourier coordinates. -/
def heat (η : ℝ) (b : ℕ → ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, modeHeat η b n

/-- Spatial mean square on a period, for a scalar depending only on x. -/
def meanSquare (f : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2) / (2 * Real.pi)

/-! ### Uniform estimates and integration of series -/

section

lemma one_le_rate (n : ℕ) : 1 ≤ rate n := by unfold rate; simp
lemma rate_pos (n : ℕ) : 0 < rate n := lt_of_lt_of_le zero_lt_one (one_le_rate n)
lemma freq_pos (n : ℕ) : 0 < freq n := pow_pos (rate_pos n) _
lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; have := rate_pos n; positivity
lemma weight_le_one (n : ℕ) : weight n ≤ 1 :=
  div_le_self zero_le_one (Real.one_le_sqrt.mpr (one_le_rate n))
lemma weight_sq (n : ℕ) : weight n ^ 2 = 1 / rate n := by
  rw [weight, div_pow, Real.sq_sqrt (rate_pos n).le, one_pow]

lemma telescope (f g : ℕ → ℝ) (B : ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (h0 : g 0 ≤ B) (h : ∀ n, f n ≤ g n - g (n+1)) :
    Summable f ∧ ∑' n, f n ≤ B := by
  have e (N : ℕ) : ∑ n ∈ Finset.range N, f n ≤ B := by
    refine (Finset.sum_le_sum (s := Finset.range N) (fun n _ => h n)).trans ?_
    rw [Finset.sum_range_sub']
    exact (sub_le_self _ (hg N)).trans h0
  exact ⟨summable_of_sum_range_le hf e, Real.tsum_le_of_sum_range_le hf e⟩

def cap (n : ℕ) := 3 / rate n ^ 2
lemma capSum : Summable cap ∧ ∑' n, cap n ≤ 6 := by
  apply telescope cap (fun n => 6 / rate n)
  · intro n; unfold cap; have := rate_pos n; positivity
  · intro n; have := rate_pos n; positivity
  · norm_num [rate]
  · intro n
    have h := one_le_rate n
    have := rate_pos n
    rw [show rate (n+1) = rate n + 1 by simp [rate], cap]
    field_simp
    linarith

lemma decay {x : ℝ} (h : 0 ≤ x) : Real.exp (-x) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

lemma xdecay (x : ℝ) : x * Real.exp (-x) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp x]

lemma polySum (j : ℕ) {δ : ℝ} (h : 0 < δ) :
    Summable (fun n => rate n ^ j * Real.exp (-(rate n * δ))) := by
  convert (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul j h) using 1
  ext n
  simp [rate, mul_comm δ]

@[fun_prop] lemma speedCoeff_continuous (n : ℕ) : Continuous (speedCoeff n) := by
  unfold speedCoeff; fun_prop
@[fun_prop] lemma forceCoeff_continuous (n : ℕ) : Continuous (forceCoeff n) := by
  unfold forceCoeff; fun_prop

lemma sourceBound (n : ℕ) (t : ℝ) :
    freq n * |speedCoeff n t| ≤ 3 * rate n := by
  have a := rate_pos n
  have k := freq_pos n
  have c := weight_pos n
  let s := rate n * max (1-t) 0
  have hs : 0 ≤ s := mul_nonneg a.le (le_max_right _ _)
  have e := Real.exp_pos (-s)
  have b : |(s-1)*Real.exp (-s) + Real.exp (-rate n)| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [xdecay s, decay hs, decay a.le,
      Real.exp_pos (-rate n), mul_nonneg hs e.le]
  unfold speedCoeff
  dsimp only
  rw [abs_mul, abs_of_pos (show 0 < weight n * rate n / freq n by positivity),
    ← mul_assoc, mul_div_cancel₀ _ k.ne']
  exact (mul_le_mul_of_nonneg_left b (by positivity)).trans (by nlinarith [weight_le_one n])

lemma speedCoeff_bound (n : ℕ) (t : ℝ) : |speedCoeff n t| ≤ cap n := by
  apply le_of_mul_le_mul_left _ (freq_pos n)
  refine (sourceBound n t).trans ?_
  have := rate_pos n
  unfold cap freq
  field_simp
  nlinarith [one_le_rate n]

lemma forceCoeff_bound (n : ℕ) (t : ℝ) : |forceCoeff n t| ≤ cap n := by
  have a := rate_pos n
  have c := weight_pos n
  let s := rate n * max (1-t) 0
  have hs : 0 ≤ s := mul_nonneg a.le (le_max_right _ _)
  have b : |(s-2)*Real.exp (-s)| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [xdecay s, decay hs, Real.exp_pos (-s),
      mul_nonneg hs (Real.exp_pos (-s)).le]
  unfold forceCoeff freq
  dsimp only
  rw [abs_mul, abs_of_pos (show 0 < weight n * rate n ^ 2 / rate n ^ 4 by positivity)]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  unfold cap
  field_simp
  linarith [weight_le_one n]

lemma trig_bound {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ 1) : ‖x*y‖ ≤ B := by
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

lemma speedCont : Continuous (fun w : ℝ × ℝ => speed w.1 w.2) :=
  continuous_tsum (f := fun n (w : ℝ × ℝ) => speedCoeff n w.1 * Real.sin (freq n * w.2))
    (by intro; fun_prop) capSum.1 fun n w => trig_bound (speedCoeff_bound n _) (Real.abs_sin_le_one _)

lemma speedTime (x : ℝ) : Continuous (fun t => speed t x) :=
  speedCont.comp (continuous_id.prodMk continuous_const)

lemma speed_bound (t x : ℝ) : ‖speed t x‖ ≤ 6 :=
  (tsum_of_norm_bounded capSum.1.hasSum (fun n => trig_bound (speedCoeff_bound n t)
    (Real.abs_sin_le_one (freq n * x)))).trans capSum.2

lemma primitive {f : ℝ → ℝ} (h : Continuous f) (s t : ℝ) :
    HasDerivAt (fun u => ∫ r in s..u, f r) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma integrateSeries {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hc : ∀ n, Continuous (f n)) (hs : Summable M)
    (h : ∀ n, ∀ x ∈ Set.Icc a b, ‖f n x‖ ≤ M n) :
    HasSum (fun n => ∫ x in a..b, f n x) (∫ x in a..b, ∑' n, f n x) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  apply hasSum_integral_of_summable_integral_norm (fun n => (hc n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  apply (hs.mul_right |b-a|).of_norm_bounded
  intro n
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [Set.uIoc_of_le hab] at hx
  rw [norm_norm]
  exact h n x (Set.Ioc_subset_Icc_self hx)

lemma flat {a b : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) {s t : ℝ}
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) : f t = f s := by
  have aux (x : ℝ) (hx : x ∈ Set.Icc a b) : f x = f a := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0)
      hx.1 (hc.mono (Set.Icc_subset_Icc_right hx.2))
      (fun y hy => hd y ⟨hy.1,hy.2.trans_le hx.2⟩) intervalIntegrable_const
    simpa [sub_eq_zero] using e.symm
  exact (aux t ht).trans (aux s hs).symm

end

/-! ### Particle motion -/

section

/-- Unique particle histories in both directions, with a uniform bound on
motion in time. The lifted maps preserve volume and have continuous
inverses obtained by reversing the times. -/
theorem particle_paths (s : ℝ) :
    (∀ p : ℝ × ℝ × ℝ, path s p s = p ∧
      (∀ t : ℝ, HasDerivAt (path s p) (velocity t (path s p t)) t) ∧
      ∀ t r : ℝ, dist (path s p t) (path s p r) ≤ 6 * |t - r|) ∧
    (∀ a b : ℝ, s ∈ Set.Icc a b → ∀ γ : ℝ → ℝ × ℝ × ℝ,
      ContinuousOn γ (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, HasDerivAt γ (velocity t (γ t)) t) →
      Set.EqOn γ (path s (γ s)) (Set.Icc a b)) ∧
    ∀ t : ℝ, Continuous (fun p => path s p t) ∧
      MeasurePreserving (fun p => path s p t) volume volume ∧
      ∀ p : ℝ × ℝ × ℝ, path t (path s p t) s = p := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨by simp [path], fun t => ?_, fun t r => ?_⟩
    · exact (hasDerivAt_const t p.1).prodMk
        ((hasDerivAt_const t p.2.1).prodMk ((primitive (speedTime p.1) s t).const_add p.2.2))
    · simp only [path, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left ((speedTime p.1).intervalIntegrable s t)
          ((speedTime p.1).intervalIntegrable s r), max_eq_right (abs_nonneg (_ : ℝ))]
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => speed_bound x p.1
  · intro a b hs γ hc hd t ht
    have xeq : ∀ u ∈ Set.Icc a b, (γ u).1 = (γ s).1 := by
      intro u hu
      refine flat hc.fst (fun v hv => ?_) hs hu
      simpa [velocity] using (hd v hv).hasFDerivAt.fst.hasDerivAt
    refine Prod.ext (xeq t ht) (Prod.ext ?_ ?_)
    · refine flat hc.snd.fst (fun v hv => ?_) hs ht
      simpa [velocity] using (hd v hv).hasFDerivAt.snd.fst.hasDerivAt
    · have e := flat (hc.snd.snd.sub (f := fun v => (γ v).2.2)
          (g := fun v => ∫ r in s..v, speed r (γ s).1)
          (fun v _ => (primitive (speedTime (γ s).1) s v).continuousAt.continuousWithinAt))
          (fun v hv => by
            simpa [velocity, xeq v (Set.Ioo_subset_Icc_self hv)] using
              (hd v hv).hasFDerivAt.snd.snd.hasDerivAt.sub (primitive (speedTime (γ s).1) s v))
          hs ht
      simp [path] at e ⊢
      linarith
  · intro t
    have c : Continuous (fun p => path s p t) := by
      have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun x r => speed r x) (speedCont.comp continuous_swap) s t
      exact continuous_fst.prodMk (continuous_snd.fst.prodMk
        (continuous_snd.snd.add (h.comp continuous_fst)))
    refine ⟨c, ⟨c.measurable, ?_⟩, fun p => ?_⟩
    · ext E hE
      rw [Measure.map_apply c.measurable hE, Measure.volume_eq_prod,
        Measure.prod_apply (c.measurable hE), Measure.prod_apply hE]
      apply lintegral_congr
      intro x
      have m : Measurable (Prod.mk x : ℝ × ℝ → ℝ × ℝ × ℝ) := measurable_const.prodMk measurable_id
      rw [Measure.volume_eq_prod, Measure.prod_apply (m (c.measurable hE)), Measure.prod_apply (m hE)]
      apply lintegral_congr
      intro y
      exact measure_preimage_add_right volume (∫ r in s..t, speed r x)
        (Prod.mk y ⁻¹' (Prod.mk x ⁻¹' E))
    · simp [path, intervalIntegral.integral_symm t s]

end

/-! ### Integrating factors and the explicit solution -/

section

def response (d : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  Real.exp (-d * t) * ∫ r in (0:ℝ)..t, Real.exp (d*r) * f r

lemma responseD (d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (response d f) (f t - d * response d f t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-d)).exp).fun_mul
    (primitive (f := fun r => Real.exp (d*r)* f r) (by fun_prop) 0 t)
  unfold response
  convert h using 1
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, show -d*t + d*t = 0 by ring,
    Real.exp_zero]
  ring

lemma inducedD (η : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (induced η n) (freq n * speedCoeff n t - η * freq n ^ 2 * induced η n t) t :=
  responseD _ (continuous_const.mul (speedCoeff_continuous n)) t

@[fun_prop] lemma inducedC (η : ℝ) (n : ℕ) : Continuous (induced η n) :=
  continuous_iff_continuousAt.mpr fun t => (inducedD η n t).continuousAt

lemma induced_solution (η : ℝ) : IsInduction η (induced η) :=
  fun n => ⟨by simp [induced], fun t _ => (inducedD η n t).hasDerivWithinAt⟩

lemma induced_unique (η : ℝ) {b : ℕ → ℝ → ℝ} (h : IsInduction η b) (n : ℕ) :
    Set.EqOn (b n) (induced η n) (Set.Icc 0 1) := by
  let d := η * freq n ^ 2
  let g := fun t => Real.exp (d*t)*(b n t - induced η n t)
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt g 0 (Set.Icc 0 1) t := by
    convert (((hasDerivAt_id' t).const_mul d).exp.hasDerivWithinAt.fun_mul
      (((h n).2 t ht).sub ((induced_solution η n).2 t ht))) using 1
    dsimp [d]; ring
  intro t ht
  have e := flat (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (Set.left_mem_Icc.mpr zero_le_one) ht
  simpa [g, (h n).1, (induced_solution η n).1, Real.exp_ne_zero, sub_eq_zero] using e

/-- The response to unit forcing. Its integral form also covers zero damping. -/
def J (d : ℝ) := response d (fun _ => 1)
lemma damp_mul_J (d t : ℝ) : d * J d t = 1 - Real.exp (-d*t) := by
  have e : (∫ x in (0:ℝ)..t, d * Real.exp (d*x)) = Real.exp (d*t) - Real.exp (d*0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (d*x))
      (fun x _ => by simpa [mul_comm d] using ((hasDerivAt_id' x).const_mul d).exp)
      (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at e
  simp only [J, response, mul_one, mul_left_comm d (Real.exp _), e, mul_zero, Real.exp_zero,
    mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel]

lemma Jbounds {d t : ℝ} (hd : 0 ≤ d) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ J d t ∧ J d t ≤ 1 := by
  simp only [J, response, mul_one, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_nonneg ht.1 (fun _ _ => by positivity), ?_⟩
  have e := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => Real.exp (-d*t) * Real.exp (d*x))
    (g := fun _ => 1) ht.1 (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const (fun x hx => by
      rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [hx.2])
  simpa using e.trans (by simpa using ht.2 : (∫ _ in (0:ℝ)..t, (1:ℝ)) ≤ 1)

def damp (η : ℝ) (n : ℕ) := η * freq n ^ 2
def q (η : ℝ) (n : ℕ) := η * rate n ^ 7
def ratio (η : ℝ) (n : ℕ) := 1 / (1 + q η n)
def shift (η : ℝ) (n : ℕ) := 1 - ratio η n
def mix (η : ℝ) (n : ℕ) := ratio η n * shift η n
def tailC (n : ℕ) := weight n * rate n * Real.exp (-rate n)
def pulse (η : ℝ) (n : ℕ) (t : ℝ) :=
  let s := rate n * (1-t)
  weight n * ratio η n * (s - shift η n) * Real.exp (-s)

variable {η t : ℝ}

lemma damp_nonneg (h : 0 ≤ η) (n : ℕ) : 0 ≤ damp η n := mul_nonneg h (sq_nonneg _)
lemma q_nonneg (h : 0 ≤ η) (n : ℕ) : 0 ≤ q η n := mul_nonneg h (pow_nonneg (rate_pos n).le _)
lemma ratio_mem (h : 0 ≤ η) (n : ℕ) : ratio η n ∈ Set.Icc (0:ℝ) 1 := by
  have := q_nonneg h n
  exact ⟨by unfold ratio; positivity, div_le_self zero_le_one (by linarith)⟩
lemma shift_mem (h : 0 ≤ η) (n : ℕ) : shift η n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (ratio_mem h n).2, sub_le_self _ (ratio_mem h n).1⟩
lemma mix_mem (h : 0 ≤ η) (n : ℕ) : mix η n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (ratio_mem h n).1 (shift_mem h n).1,
   (mul_le_of_le_one_right (ratio_mem h n).1 (shift_mem h n).2).trans (ratio_mem h n).2⟩
lemma damp_mul_ratio (h : 0 ≤ η) (n : ℕ) :
    damp η n * ratio η n = rate n * shift η n := by
  have := q_nonneg h n
  rw [show damp η n = rate n * q η n by unfold damp freq q; ring, shift, ratio]
  field_simp
  ring

/-- The second term enforces the initial value. The last term accounts for the constant in the speed coefficient. -/
def formula (η : ℝ) (n : ℕ) (t : ℝ) :=
  pulse η n t - pulse η n 0 * Real.exp (-damp η n * t) + tailC n * J (damp η n) t

lemma explicitSol (h : 0 ≤ η) : IsInduction η (formula η) := by
  intro n
  refine ⟨by simp [formula,J,response], fun t ht => ?_⟩
  have ds := ((hasDerivAt_id' t).const_sub 1).const_mul (rate n)
  have e := ((((ds.sub_const (shift η n)).const_mul (weight n * ratio η n)).fun_mul
    ds.neg.exp).sub ((((hasDerivAt_id' t).const_mul (-damp η n)).exp).const_mul (pulse η n 0))).add
    ((responseD (damp η n) (f := fun _ => 1) continuous_const t).const_mul (tailC n))
  apply HasDerivAt.hasDerivWithinAt
  convert e using 1 <;> try rfl
  change freq n * speedCoeff n t - damp η n * formula η n t = _
  unfold speedCoeff formula
  dsimp only
  rw [max_eq_left (sub_nonneg.mpr ht.2), ← mul_assoc (freq n), mul_div_cancel₀ _ (freq_pos n).ne']
  simp only [pulse, tailC, J, Pi.neg_apply]
  have hd := damp_mul_ratio h n
  unfold shift at hd ⊢
  linear_combination
    -weight n * (rate n * (1-t) - (1 - ratio η n)) * Real.exp (-(rate n * (1-t))) * hd

lemma reprInd (h : 0 ≤ η) (n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    induced η n t = formula η n t := (induced_unique η (explicitSol h) n ht).symm

end

/-! ### The ideal field -/

section

lemma idealFormula (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    induced 0 n t = weight n * (rate n * (1-t)) *
      (Real.exp (-(rate n * (1-t))) - Real.exp (-rate n)) := by
  rw [reprInd le_rfl n ht]
  simp [formula, pulse, tailC, J, response, damp, ratio, q, shift]
  ring

lemma idealEnd (n : ℕ) : induced 0 n 1 = 0 := by
  simp [idealFormula n (Set.right_mem_Icc.mpr zero_le_one)]

lemma zeroSpeed (x : ℝ) : (∫ t in (0:ℝ)..1, speed t x) = 0 := by
  have e := integrateSeries (f := fun n t => speedCoeff n t * Real.sin (freq n * x))
    zero_le_one (fun _ => by fun_prop) capSum.1
    (fun n t _ => trig_bound (speedCoeff_bound n t) (Real.abs_sin_le_one _))
  have z (n : ℕ) : (∫ t in (0:ℝ)..1, speedCoeff n t) = 0 := by
    have h := idealEnd n
    simpa [induced, intervalIntegral.integral_const_mul, (freq_pos n).ne'] using h
  simpa [speed, intervalIntegral.integral_mul_const,z] using e.tsum_eq.symm

/-- The entire motion returns every particle to its label and the ideal
induction field to its seed, with initial energy restored and zero heat. -/
theorem ideal_return :
    (∀ n : ℕ, induced 0 n 1 = 0) ∧
    (∀ p : ℝ × ℝ × ℝ, path 0 p 1 = p ∧ magnetic (induced 0) 1 p = (1, 0, 0)) ∧
    energy (induced 0) 1 = 1 / 2 ∧ heat 0 (induced 0) = 0 := by
  exact ⟨idealEnd, fun p => by simp [path, zeroSpeed, magnetic, vertical, idealEnd],
    by simp [energy, idealEnd], by simp [heat, modeHeat]⟩

end

/-! ### Uniform bounds for the magnetic modes -/

section

variable {η t : ℝ}
lemma tailC_bounds (n : ℕ) : tailC n ∈ Set.Icc 0 (weight n) := by
  have := weight_pos n
  have := rate_pos n
  unfold tailC
  rw [mul_assoc]
  exact ⟨by positivity, mul_le_of_le_one_right (weight_pos n).le (xdecay _)⟩

lemma pulse_bounds (h : 0 ≤ η) (n : ℕ) (ht : t ≤ 1) :
    |pulse η n t| ≤ weight n ∧
    |pulse η n t| ≤ weight n * (rate n * (1-t) * Real.exp (-(rate n * (1-t))) + mix η n) := by
  let s := rate n * (1-t)
  have hs : 0 ≤ s := mul_nonneg (rate_pos n).le (sub_nonneg.mpr ht)
  have e := Real.exp_pos (-s)
  have a := (ratio_mem h n).1
  have b := (mix_mem h n).1
  have c := weight_pos n
  have hr := mul_le_of_le_one_left (mul_nonneg hs e.le) (ratio_mem h n).2
  have hb := mul_le_of_le_one_right b (decay hs)
  rw [show pulse η n t = weight n * (ratio η n * (s * Real.exp (-s)) - mix η n * Real.exp (-s))
    by unfold pulse mix; dsimp [s]; ring, abs_mul, abs_of_pos c]
  have p := mul_nonneg a (mul_nonneg hs e.le)
  have m := mul_nonneg b e.le
  constructor
  · apply mul_le_of_le_one_right c.le
    rw [abs_le]; constructor <;> linarith [(mix_mem h n).2,xdecay s]
  · apply mul_le_mul_of_nonneg_left _ c.le
    change |_ - _| ≤ s * Real.exp (-s) + _
    rw [abs_le]; constructor <;> linarith

lemma correction_bounds (h : 0 ≤ η) (n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |induced η n t - pulse η n t| ≤ tailC n ∧
    damp η n * |induced η n t - pulse η n t| ≤
      tailC n * (damp η n * Real.exp (-damp η n * t) + 1) := by
  have a := one_le_rate n
  have c := weight_pos n
  have d := damp_nonneg h n
  have z : 0 ≤ pulse η n 0 ∧ pulse η n 0 ≤ tailC n := by
    simp only [pulse,sub_zero,mul_one,tailC]
    have u := (shift_mem h n).2.trans a
    have := (ratio_mem h n).1
    constructor
    · exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr u)) (by positivity)
    · gcongr
      · exact mul_le_of_le_one_right c.le (ratio_mem h n).2
      · exact sub_le_self _ (shift_mem h n).1
  have E := (Real.exp_pos (-damp η n * t)).le
  have E1 : Real.exp (-damp η n * t) ≤ 1 := by
    rw [neg_mul]; exact decay (mul_nonneg d ht.1)
  have v := Jbounds d ht
  have X := mul_nonneg z.1 E
  have Y := mul_nonneg (tailC_bounds n).1 v.1
  have X1 := (mul_le_of_le_one_right z.1 E1).trans z.2
  have Y1 := mul_le_of_le_one_right (tailC_bounds n).1 v.2
  rw [reprInd h n ht, formula]
  constructor
  · rw [abs_le]; constructor <;> linarith
  · have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z.2 E) d
    have j := mul_le_mul_of_nonneg_left (show damp η n * J (damp η n) t ≤ 1 by
      rw [damp_mul_J]; linarith) (tailC_bounds n).1
    rw [← abs_of_nonneg d, ← abs_mul, abs_of_nonneg d, abs_le]
    constructor <;> linarith [mul_nonneg d X, mul_nonneg d Y]

lemma induced_bound (h : 0 ≤ η) (n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |induced η n t| ≤ 2 * weight n := by
  linarith [(correction_bounds h n ht).1,(tailC_bounds n).2,(pulse_bounds h n ht.2).1,
    abs_sub_abs_le_abs_sub (induced η n t) (pulse η n t)]

lemma expSum {δ : ℝ} (h : 0 ≤ δ) :
    Summable (fun n => δ * Real.exp (-(rate n * δ))) ∧
    ∑' n, δ * Real.exp (-(rate n * δ)) ≤ 1 := by
  apply telescope _ (fun n => Real.exp (-(n * δ))) _ (fun _ => by positivity)
    (fun _ => by positivity) (by simp)
  intro n
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp δ)
    (Real.exp_pos (-(rate n * δ))).le
  rw [← Real.exp_add, show δ + -(rate n * δ) = -(n * δ) by unfold rate; ring] at e
  change _ ≤ _ - Real.exp (-(((n+1:ℕ):ℝ)*δ))
  rw [Nat.cast_add, Nat.cast_one]
  unfold rate at *
  linarith

def stepV (z : ℝ) := (1+z)^7 - 1

/-- Exact difference of adjacent ratios, with z = 1 / rate n. We use it twice, first for the energy bound and then for the heat asymptotic. -/
lemma stepEq (h : 0 ≤ η) (n : ℕ) :
    (ratio η n - ratio η (n+1)) * (1 + shift η n * stepV (1 / rate n)) =
    mix η n * stepV (1 / rate n) := by
  have a := rate_pos n
  have b := q_nonneg h n
  have c := q_nonneg h (n+1)
  have e : q η (n+1) = q η n * (1 + stepV (1 / rate n)) := by
    unfold q stepV
    rw [show rate (n+1) = rate n + 1 by simp [rate]]
    field_simp
    ring
  unfold mix shift ratio
  generalize stepV (1 / rate n) = v at *
  field_simp
  linear_combination (1 + q η n) * e

lemma stepLow {z : ℝ} (hz : 0 ≤ z) : z ≤ stepV z := by
  have e : 1+z ≤ (1+z)^7 := le_self_pow₀ (by linarith) (by decide)
  unfold stepV; linarith

lemma mixSum (h : 0 ≤ η) :
    Summable (fun n => mix η n / rate n) ∧ ∑' n, mix η n / rate n ≤ 2 := by
  apply telescope _ (fun n => 2 * ratio η n)
  · exact fun n => div_nonneg (mix_mem h n).1 (rate_pos n).le
  · exact fun n => mul_nonneg (by norm_num) (ratio_mem h n).1
  · linarith [(ratio_mem h 0).2]
  intro n
  let z := 1 / rate n
  have hz : 0 ≤ z := div_nonneg zero_le_one (rate_pos n).le
  have hz1 : z ≤ 1 := div_le_self zero_le_one (one_le_rate n)
  have v := stepLow hz
  have u := (shift_mem h n).1
  have p := hz.trans v
  have m := (mix_mem h n).1
  have e : z * (1 + shift η n * stepV z) ≤ 2 * stepV z := by
    have w := mul_le_of_le_one_left p (shift_mem h n).2
    nlinarith [mul_le_of_le_one_left (mul_nonneg u p) hz1]
  rw [← mul_one_div, ← mul_sub]
  apply le_of_mul_le_mul_right _ (show 0 < 1 + shift η n * stepV z by positivity)
  rw [mul_assoc, mul_assoc, show z = 1 / rate n from rfl, stepEq h]
  linarith [mul_le_mul_of_nonneg_left e m]

lemma square_bound (h : 0 ≤ η) (n : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    induced η n t ^ 2 ≤ 2 * ((1-t) * Real.exp (-(rate n * (1-t))) +
      mix η n / rate n + 1 * Real.exp (-(rate n * 1))) := by
  have w := weight_pos n
  have a := rate_pos n
  have e := mul_le_mul (induced_bound h n ht)
    (show |induced η n t| ≤ weight n * (rate n * (1-t) * Real.exp (-(rate n * (1-t))) +
      mix η n) + tailC n by linarith [(correction_bounds h n ht).1, (pulse_bounds h n ht.2).2,
        abs_sub_abs_le_abs_sub (induced η n t) (pulse η n t)]) (abs_nonneg _) (by positivity)
  rw [← sq, sq_abs] at e
  refine e.trans (le_of_eq ?_)
  unfold tailC
  simp only [mul_one, one_mul]
  field_simp
  have s := weight_sq n
  field_simp at s
  linear_combination (rate n * (1-t) * Real.exp (-(rate n * (1-t))) + mix η n +
    rate n * Real.exp (-rate n)) * s

lemma energy_bound (h : 0 ≤ η) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun n => induced η n t ^ 2) ∧ energy (induced η) t ≤ 5 / 2 := by
  obtain ⟨A,a⟩ := expSum (sub_nonneg.mpr ht.2)
  obtain ⟨B,b⟩ := mixSum h
  obtain ⟨C,c⟩ := expSum zero_le_one
  have S := ((A.add B).add C).mul_left 2
  have H := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => square_bound h n ht) S
  refine ⟨H, ?_⟩
  have e := H.tsum_le_tsum (fun n => square_bound h n ht) S
  rw [tsum_mul_left, (A.add B).tsum_add C, A.tsum_add B] at e
  unfold energy
  linarith

/-- Bounding the stretching source up to time t controls the damped solution at t. This gives both a global current bound and a stronger local estimate. -/
lemma dampBound (h : 0 ≤ η) (n : ℕ) (ht : 0 ≤ t) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ x ∈ Set.Icc 0 t, freq n * |speedCoeff n x| ≤ B) :
    damp η n * |induced η n t| ≤ B := by
  let d := damp η n
  have e : |induced η n t| ≤ B * J d t := by
    change |Real.exp (-d*t) * (∫ r in (0:ℝ)..t, Real.exp (d*r) * (freq n * speedCoeff n r))| ≤ _
    simp only [abs_mul, abs_of_pos (Real.exp_pos _), J,response,mul_one]
    rw [mul_left_comm B]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs ht).trans ?_
    apply intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    rw [abs_mul, abs_mul, abs_of_pos (freq_pos n), abs_of_pos (Real.exp_pos _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hf x hx) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left e (damp_nonneg h n)).trans ?_
  change d * (B * J d t) ≤ B
  rw [mul_left_comm, damp_mul_J]
  exact mul_le_of_le_one_right hb (sub_le_self _ (Real.exp_pos _).le)

lemma current_bound (h : 0 < η) (n : ℕ) (ht : 0 ≤ t) :
    freq n * |induced η n t| ≤ cap n / η := by
  have e := dampBound h.le n ht (mul_nonneg (by norm_num) (rate_pos n).le) (fun x _ => sourceBound n x)
  rw [le_div_iff₀ h]
  apply le_of_mul_le_mul_left _ (freq_pos n)
  calc
    _ = damp η n * |induced η n t| := by unfold damp; ring
    _ ≤ _ := e.trans (by
      have := rate_pos n
      unfold freq cap
      field_simp
      linarith [one_le_rate n])

lemma absSum (h : 0 ≤ η) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Summable (fun n => |induced η n t|) := by
  rcases h.eq_or_lt with h|h
  · subst η
    rcases ht.2.eq_or_lt with e|e
    · simp [e,idealEnd]
    apply Summable.of_nonneg_of_le (fun n => abs_nonneg _) _ (polySum 1 (sub_pos.mpr e))
    intro n
    have a := rate_pos n
    have u := sub_nonneg.mpr ht.2
    have b := Real.exp_le_exp.mpr (show -rate n ≤ -(rate n * (1-t)) by nlinarith [ht.1])
    rw [idealFormula n ht, abs_of_nonneg (mul_nonneg
      (mul_nonneg (weight_pos n).le (by positivity)) (sub_nonneg.mpr b)), pow_one]
    exact mul_le_mul ((mul_le_of_le_one_left (by positivity) (weight_le_one n)).trans
      (mul_le_of_le_one_right a.le (sub_le_self _ ht.1))) (sub_le_self _ (Real.exp_pos _).le)
        (sub_nonneg.mpr b) a.le
  · apply Summable.of_nonneg_of_le (fun n => abs_nonneg _) _ (capSum.1.div_const η)
    intro n
    exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (one_le_rate n) (n := 4))).trans
      (current_bound h n ht.1)

end

/-! ### Heat of a pulse and the endpoint error -/

section

def G (r : ℝ) := r^2 + (1-r)^2
def lead (η : ℝ) (n : ℕ) := mix η n / rate n * G (ratio η n) / 8
/-- A primitive of the heat density of the pulse alone. Its value at time one is lead. -/
def primH (η : ℝ) (n : ℕ) (t : ℝ) :=
  let s := rate n * (1-t)
  let y := s - shift η n
  mix η n / (4 * rate n) * Real.exp (-s)^2 * (y^2 + y + 1/2)

variable {η : ℝ}

lemma dweight (h : 0 ≤ η) (n : ℕ) :
    damp η n * weight n ^ 2 * ratio η n ^ 2 = mix η n := by
  rw [weight_sq, show damp η n * (1 / rate n) * ratio η n ^ 2 =
    damp η n * ratio η n * ratio η n / rate n by ring, damp_mul_ratio h, mix]
  field_simp [(rate_pos n).ne']

lemma primHD (h : 0 ≤ η) (n : ℕ) (t : ℝ) :
    HasDerivAt (primH η n) (damp η n / 2 * pulse η n t ^ 2) t := by
  have a := rate_pos n
  have ds := ((hasDerivAt_id' t).const_sub 1).const_mul (rate n)
  have dy := ds.sub_const (shift η n)
  have de := ((ds.neg.exp.pow 2).const_mul (mix η n / (4*rate n))).fun_mul
    (((dy.pow 2).add dy).add_const (1/2))
  convert de using 1 <;> try rfl
  simp only [Pi.pow_apply, Pi.neg_apply, Pi.add_apply, pulse, mul_pow, ← dweight h n]
  field_simp
  ring

lemma primH0 (h : 0 ≤ η) (n : ℕ) : |primH η n 0| ≤ Real.exp (-rate n) := by
  have a := one_le_rate n
  have a' := rate_pos n
  have m := (mix_mem h n).1
  have u := (shift_mem h n).1
  have y := sub_nonneg.mpr ((shift_mem h n).2.trans a)
  simp only [primH,sub_zero,mul_one]
  rw [abs_of_nonneg (by positivity)]
  have b : (rate n - shift η n)^2 + (rate n - shift η n) + 1/2 ≤ 4 * rate n ^ 2 := by
    nlinarith [sq_le_sq₀ y a'.le |>.mpr (sub_le_self (rate n) u)]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  have e := Real.exp_pos (-rate n)
  field_simp
  nlinarith [xdecay (rate n), (mix_mem h n).2, mul_le_of_le_one_left
    (mul_nonneg a'.le e.le) (mix_mem h n).2]

lemma pulseIntegral (h : 0 ≤ η) (n : ℕ) :
    (∫ t in (0:ℝ)..1, damp η n / 2 * pulse η n t ^ 2) = lead η n - primH η n 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primHD h n x)
    (Continuous.intervalIntegrable (by unfold pulse; fun_prop) _ _)]
  simp [primH, lead, G, shift]
  ring

lemma heatPoint (h : 0 ≤ η) (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |damp η n / 2 * induced η n t ^ 2 - damp η n / 2 * pulse η n t ^ 2| ≤
      (3 * Real.exp (-rate n) / 2) * (damp η n * Real.exp (-damp η n * t) + 1) := by
  have a := rate_pos n
  have b := weight_pos n
  have d := damp_nonneg h n
  have z := mul_le_mul (correction_bounds h n ht).2
    (show |induced η n t + pulse η n t| ≤ 3 * weight n by
      linarith [abs_add_le (induced η n t) (pulse η n t),induced_bound h n ht,(pulse_bounds h n ht.2).1])
    (abs_nonneg _) (mul_nonneg (tailC_bounds n).1 (by positivity))
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ damp η n / 2)]
  have eq : tailC n * weight n = Real.exp (-rate n) := by
    unfold tailC
    rw [show weight n * rate n * Real.exp (-rate n) * weight n =
      weight n ^ 2 * rate n * Real.exp (-rate n) by ring, weight_sq, one_div, inv_mul_cancel₀ a.ne', one_mul]
  nth_rw 1 [← eq]
  linarith

lemma heatError (h : 0 ≤ η) (n : ℕ) :
    |modeHeat η (induced η) n - lead η n| ≤ 4 * Real.exp (-rate n) := by
  let d := damp η n
  let A := 3 * Real.exp (-rate n) / 2
  have e : (∫ x in (0:ℝ)..1, d * Real.exp (-d*x) + 1) = (-Real.exp (-d*1)+1) - (-Real.exp (-d*0)+0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.exp (-d*x)+x)
    · intro x _
      convert (((hasDerivAt_id' x).const_mul (-d)).exp.neg.add (hasDerivAt_id' x)) using 1
      ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have z : |modeHeat η (induced η) n - (lead η n - primH η n 0)| ≤ A * 2 := by
    rw [← pulseIntegral h, modeHeat, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by unfold pulse; fun_prop) _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine (intervalIntegral.integral_mono_on (g := fun x => A * (d * Real.exp (-d*x) + 1))
      zero_le_one (Continuous.intervalIntegrable (by unfold pulse; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (heatPoint h n)).trans ?_
    rw [intervalIntegral.integral_const_mul, e]
    apply mul_le_mul_of_nonneg_left _ (by unfold A; positivity)
    simp only [mul_zero,Real.exp_zero,mul_one]
    linarith [Real.exp_pos (-d)]
  unfold A at z
  rw [abs_le] at z ⊢
  have b := abs_le.mp (primH0 h n)
  constructor <;> linarith

lemma heatPos (h : 0 ≤ η) (n : ℕ) : 0 ≤ modeHeat η (induced η) n :=
  mul_nonneg (div_nonneg (damp_nonneg h n) (by norm_num))
    (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _))

lemma G_bounds {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) : G r ∈ Set.Icc (0:ℝ) 1 := by
  unfold G
  exact ⟨by positivity, by nlinarith [hr.1,hr.2]⟩

lemma heat_bounds (h : 0 ≤ η) :
    Summable (modeHeat η (induced η)) ∧
    0 ≤ heat η (induced η) ∧ heat η (induced η) ≤ 17 / 4 := by
  obtain ⟨A,a⟩ := mixSum h
  obtain ⟨B,b⟩ := expSum zero_le_one
  have S := (A.div_const 8).add (B.mul_left 4)
  have H (n : ℕ) : modeHeat η (induced η) n ≤ mix η n / rate n / 8 +
      4 * (1 * Real.exp (-(rate n * 1))) := by
    have e := (abs_le.mp (heatError h n)).2
    unfold lead at e
    simp only [one_mul,mul_one]
    linarith [mul_le_of_le_one_right (div_nonneg (mix_mem h n).1 (rate_pos n).le) (G_bounds (ratio_mem h n)).2]
  have T := Summable.of_nonneg_of_le (heatPos h) H S
  refine ⟨T, tsum_nonneg (heatPos h), ?_⟩
  refine (T.tsum_le_tsum H S).trans ?_
  rw [(A.div_const 8).tsum_add (B.mul_left 4), tsum_div_const, tsum_mul_left]
  linarith

/-- The explicit induction solution is unique in these modes for every
nonnegative resistance. Its energy and heat have uniform bounds.
At positive resistance even the current has a summable majorant uniform in time. -/
theorem induction_bounds (η : ℝ) (hη : 0 ≤ η) :
    IsInduction η (induced η) ∧
    (∀ b : ℕ → ℝ → ℝ, IsInduction η b →
      ∀ n : ℕ, Set.EqOn (b n) (induced η n) (Set.Icc 0 1)) ∧
    (∀ p : ℝ × ℝ × ℝ, magnetic (induced η) 0 p = (1, 0, 0)) ∧
    (∀ n : ℕ, IntervalIntegrable (fun t => (induced η n t) ^ 2)
      volume (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Summable (fun n => |induced η n t|) ∧
      Summable (fun n => (induced η n t) ^ 2) ∧
      energy (induced η) t ≤ 5 / 2) ∧
    (0 < η → ∃ M : ℕ → ℝ, Summable M ∧ ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      freq n * |induced η n t| ≤ M n) ∧
    Summable (modeHeat η (induced η)) ∧
    0 ≤ heat η (induced η) ∧ heat η (induced η) ≤ 17 / 4 := by
  refine ⟨induced_solution η, fun b hb => induced_unique η hb, fun p => ?_, fun n =>
    ((inducedC η n).pow 2).intervalIntegrable _ _, fun t ht =>
    ⟨absSum hη ht, energy_bound hη ht⟩, fun h => ⟨_, capSum.1.div_const η,
      fun n _ ht => current_bound h n ht.1⟩, heat_bounds hη⟩
  have e (n : ℕ) := (induced_solution η n).1
  simp [magnetic,vertical,e]

end

/-! ### The cubic telescope and the limit -/

section

def cubic (r : ℝ) := (r-r^2+2/3*r^3)/56
/-- Consecutive differences sum to the first cubic value at positive resistance. Their discrepancy from lead is uniformly summable. -/
def jump (η : ℝ) (n : ℕ) := cubic (ratio η n) - cubic (ratio η (n+1))

lemma stepEst {z : ℝ} (p : 0 ≤ z) (l : z ≤ 1) :
    0 ≤ stepV z - 7*z ∧ stepV z - 7*z ≤ 120*z^2 ∧ stepV z ≤ 127*z := by
  have e : stepV z - 7*z = 21*z^2+35*z^3+35*z^4+21*z^5+7*z^6+z^7 := by
    unfold stepV; ring
  have b : stepV z - 7*z ≤ 120*z^2 := by
    rw [e]
    have w (m : ℕ) (h : 2 ≤ m) := pow_le_pow_of_le_one p l h
    linarith [w 3 (by decide), w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide)]
  exact ⟨by rw [e]; positivity, b, by nlinarith⟩

lemma diffEst {D b u z : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (p : 0 ≤ z) (l : z ≤ 1) (e : D * (1+u*stepV z) = b * stepV z) :
    0 ≤ D ∧ D ≤ 127*z ∧ |D-7*b*z| ≤ 1009*z^2 := by
  obtain ⟨A,B,C⟩ := stepEst p l
  have v := p.trans (stepLow p)
  have w := mul_nonneg hu.1 v
  have d := nonneg_of_mul_nonneg_left ((mul_nonneg hb.1 v).trans e.ge) (by linarith)
  have m := mul_nonneg d w
  have f := mul_le_of_le_one_left v hb.2
  have g : D ≤ 127*z := by linarith
  have i := (mul_le_of_le_one_left v hu.2).trans C
  have k := mul_le_mul g i w (by positivity)
  refine ⟨d,g, abs_le.mpr ⟨?_,?_⟩⟩
  · have y := mul_le_of_le_one_left (mul_nonneg d v) hu.2
    have x := mul_le_of_le_one_left (mul_nonneg hb.1 p) hu.2
    have W := mul_le_mul (show 7*b*z ≤ 7*z by nlinarith [hb.2]) i w (by positivity)
    apply le_of_mul_le_mul_right _ (show 0 < 1+u*stepV z by linarith)
    linarith [mul_nonneg hb.1 A, mul_nonneg (sq_nonneg z) w]
  · linarith [mul_le_of_le_one_left A hb.2]

lemma cubicEst {r s b z : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (p : 0 ≤ r-s) (d : r-s ≤ 127*z)
    (e : |r-s-7*b*z| ≤ 1009*z^2) :
    |cubic r - cubic s - b*z*G r/8| ≤ 600*z^2 := by
  have g := G_bounds hr
  have h := (mul_le_of_le_one_right (abs_nonneg (r-s-7*b*z)) g.2).trans e
  rw [← abs_of_nonneg g.1, ← abs_mul, abs_le] at h
  have a : (r-s)^2 ≤ (127*z)^2 := by gcongr
  have c : (r-s)^3 ≤ (r-s)^2 := by
    exact pow_le_pow_of_le_one p (by linarith [hr.2, hs.1]) (by decide)
  have u := mul_le_mul_of_nonneg_right hr.2 (sq_nonneg (r-s))
  have v := mul_nonneg hr.1 (sq_nonneg (r-s))
  unfold cubic G at *
  rw [abs_le]
  constructor <;> linarith [pow_nonneg p 3, sq_nonneg z]

variable {η : ℝ}
lemma jumpBounds (h : 0 ≤ η) (n : ℕ) :
    0 ≤ jump η n ∧ |jump η n - lead η n| ≤ 200 * cap n := by
  obtain ⟨p,d,e⟩ := diffEst (mix_mem h n) (shift_mem h n) (div_nonneg zero_le_one (rate_pos n).le)
    (div_le_self zero_le_one (one_le_rate n)) (stepEq h n)
  constructor
  · unfold jump
    generalize ratio η n = r, ratio η (n+1) = s at *
    have w : 0 ≤ (r-1/2)^2 + (s-1/2)^2 + (r+s-1)^2 := by positivity
    unfold cubic
    linarith [mul_nonneg p w]
  · unfold jump lead cap
    rw [← mul_one_div (mix η n)]
    refine (cubicEst (ratio_mem h n) (ratio_mem h (n+1)) p d e).trans (le_of_eq ?_)
    ring

lemma jumpSum (h : 0 < η) : HasSum (jump η) (cubic (ratio η 0)) := by
  have a : Tendsto rate atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have b : Tendsto (q η) atTop atTop :=
    ((tendsto_pow_atTop (n := 7) (by decide)).comp a).const_mul_atTop h
  have c : Tendsto (ratio η) atTop (𝓝 0) := by
    unfold ratio; simp only [one_div]
    exact (tendsto_atTop_mono (f := q η) (fun n => le_add_of_nonneg_left zero_le_one) b).inv_tendsto_atTop
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => (jumpBounds h.le n).1)]
  simp only [jump, Finset.sum_range_sub']
  have hc : Continuous cubic := by unfold cubic; fun_prop
  simpa [Function.comp_def, show cubic 0 = 0 by unfold cubic; norm_num] using
    (tendsto_const_nhds (x := cubic (ratio η 0))).sub ((hc.tendsto _).comp c)

lemma modeLimit (n : ℕ) :
    Tendsto (fun η => modeHeat η (induced η) n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have e : Tendsto (fun η => η * freq n ^ 2 / 2 * (2 * weight n)^2)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun η : ℝ => η * freq n ^ 2 / 2 * (2 * weight n)^2)
      by fun_prop).tendsto 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η h using heatPos (le_of_lt h) n
  filter_upwards [self_mem_nhdsWithin] with η h
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (damp_nonneg (le_of_lt h) n) (by norm_num))
  have z := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun t => induced η n t ^ 2) (g := fun _ => (2 * weight n)^2) zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
    (fun t ht => by
      rw [← sq_abs (induced η n t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (induced_bound (le_of_lt h) n ht) _)
  simpa using z

lemma cubicLimit (n : ℕ) :
    Tendsto (fun η => cubic (ratio η n)) (𝓝[>] (0:ℝ)) (𝓝 (1/84)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds
  have c : ContinuousAt (fun η => cubic (ratio η n)) 0 := by
    unfold cubic ratio q
    fun_prop (disch := norm_num)
  convert c.tendsto using 2
  norm_num [cubic, ratio,q]

/-- Through all positive resistances tending to zero, the integrated heat
converges to the strictly positive number 1/84. -/
theorem heat_limit :
    Tendsto (fun η : ℝ => heat η (induced η)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 84)) := by
  have E := tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝[>] (0:ℝ)) (f := fun η n => modeHeat η (induced η) n - jump η n)
    (g := fun _ => 0) (((expSum zero_le_one).1.mul_left 4).add (capSum.1.mul_left 200))
    (fun n => by simpa [jump] using (modeLimit n).sub ((cubicLimit n).sub (cubicLimit (n+1))))
    (by
      filter_upwards [self_mem_nhdsWithin] with η h
      intro n
      simp only [Real.norm_eq_abs, mul_one, one_mul]
      have u := abs_le.mp (heatError (le_of_lt h) n)
      have v := abs_le.mp (jumpBounds (le_of_lt h) n).2
      rw [abs_le]; constructor <;> linarith)
  simp only [tsum_zero] at E
  have L := E.add (cubicLimit 0)
  rw [zero_add] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η h
  rw [((heat_bounds (le_of_lt h)).1.tsum_sub (jumpSum h).summable), (jumpSum h).tsum_eq, sub_add_cancel]
  rfl

end

/-! ### Smoothness of the wave series -/

section

/-- A phase parameter lets one induction handle sine and cosine. Each spatial derivative adds π/2 to the phase. -/
def wave (A : ℕ → ℝ) (p : ℝ) (n : ℕ) (x : ℝ × ℝ) :=
  A n * Real.exp (rate n * (x.1-1)) * Real.sin (freq n * x.2 + p)
def waves (A : ℕ → ℝ) (p : ℝ) (x : ℝ × ℝ) := ∑' n, wave A p n x
def poly (A : ℕ → ℝ) := ∃ j : ℕ, ∀ n, |A n| ≤ rate n ^ j
def bump (A : ℕ → ℝ) (m : ℕ) (n : ℕ) := A n * rate n ^ m
def P₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
def P₂ := ContinuousLinearMap.snd ℝ ℝ ℝ

lemma bumpP {A : ℕ → ℝ} (h : poly A) (m : ℕ) : poly (bump A m) := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j+m, fun n => ?_⟩
  rw [bump,abs_mul, abs_of_pos (pow_pos (rate_pos n) _), pow_add]
  exact mul_le_mul_of_nonneg_right (hj n) (pow_pos (rate_pos n) _).le

lemma wave_bound {A : ℕ → ℝ} (h : poly A) (p : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n (x : ℝ × ℝ), x.1 < 1-δ → ‖wave A p n x‖ ≤ M n := by
  obtain ⟨j,hj⟩ := h
  refine ⟨_,polySum j hd,fun n x hx => trig_bound ?_ (Real.abs_sin_le_one _)⟩
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul (hj n) _ (Real.exp_pos _).le (pow_pos (rate_pos n) _).le
  rw [Real.exp_le_exp]; nlinarith [rate_pos n]

lemma waveSum {A : ℕ → ℝ} (h : poly A) (p : ℝ) {x : ℝ × ℝ} (hx : x.1 < 1) :
    Summable (fun n => wave A p n x) := by
  obtain ⟨M,s,m⟩ := wave_bound h p (show 0 < (1-x.1)/2 by linarith)
  exact s.of_norm_bounded fun n => m n x (by linarith)

lemma waveD (A : ℕ → ℝ) (p : ℝ) (n : ℕ) (x : ℝ × ℝ) :
    HasFDerivAt (wave A p n)
      (wave (bump A 4) (p+Real.pi/2) n x • P₂ + wave (bump A 1) p n x • P₁) x := by
  have t := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const 1).const_mul (rate n)).exp
  have u := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_mul (freq n)).add_const p
  convert (t.const_mul (A n)).mul ((Real.hasDerivAt_sin _).comp_hasFDerivAt x u) using 1
  · rfl
  · apply ContinuousLinearMap.ext; intro y
    simp [P₁, P₂,wave,bump, ← add_assoc,Real.sin_add_pi_div_two,freq]
    ring

lemma wavesD {A : ℕ → ℝ} (h : poly A) (p : ℝ) {x : ℝ × ℝ} (hx : x.1 < 1) :
    HasFDerivAt (waves A p)
      (waves (bump A 4) (p+Real.pi/2) x • P₂ + waves (bump A 1) p x • P₁) x := by
  let δ := (1-x.1)/2
  have hd : 0 < δ := by unfold δ; linarith
  let s := {y : ℝ × ℝ | y.1 < 1-δ}
  have o : IsOpen s := isOpen_lt continuous_fst continuous_const
  have c : Convex ℝ s := convex_halfSpace_lt (f := Prod.fst) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _
  have a : x ∈ s := by change x.1 < 1-δ; unfold δ; linarith
  obtain ⟨U,hu,bu⟩ := wave_bound (bumpP h 4) (p+Real.pi/2) hd
  obtain ⟨V,hv,bv⟩ := wave_bound (bumpP h 1) p hd
  have E := hasFDerivAt_tsum_of_isPreconnected
    ((hu.mul_right ‖P₂‖).add (hv.mul_right ‖P₁‖)) o c.isPreconnected
    (fun n y _ => waveD A p n y) (fun n y hy => by
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_right (bu n y hy) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (bv n y hy) (norm_nonneg _)))
    a (waveSum h p hx) a
  have e := ((waveSum (bumpP h 4) (p+Real.pi/2) hx).hasSum.smul_const P₂).add
    ((waveSum (bumpP h 1) p hx).hasSum.smul_const P₁)
  rw [e.tsum_eq] at E
  exact E

lemma smoothWaves (m : ℕ) {A : ℕ → ℝ} (h : poly A) (p : ℝ) :
    ContDiffOn ℝ m (waves A p) {x | x.1 < 1} := by
  induction m generalizing A p with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun x hx => (wavesD h p hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_lt continuous_fst continuous_const)]
    refine ⟨fun x hx => (wavesD h p hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    exact (((ih (bumpP h 4) (p+Real.pi/2)).smul (contDiffOn_const (c := P₂))).add
      ((ih (bumpP h 1) p).smul (contDiffOn_const (c := P₁)))).congr
      (fun x hx => (wavesD h p hx).fderiv)

def amp (n : ℕ) := weight n * rate n / freq n

lemma ampP : poly amp := by
  refine ⟨1, fun n => ?_⟩
  have a := rate_pos n
  have c := weight_pos n
  have k := freq_pos n
  unfold amp
  rw [abs_of_pos (by positivity),pow_one]
  exact (div_le_self (by positivity) (one_le_pow₀ (one_le_rate n) (n := 4))).trans
    (mul_le_of_le_one_left a.le (weight_le_one n))

lemma speedEq (x : ℝ × ℝ) (hx : x.1 < 1) :
    speed x.1 x.2 = (1-x.1) * waves (bump amp 1) 0 x - waves amp 0 x + waves amp 0 (0,x.2) := by
    have e := (((waveSum (bumpP ampP 1) 0 hx).hasSum.mul_left (1-x.1)).sub
      (waveSum ampP 0 hx).hasSum).add (waveSum ampP 0 (x := (0,x.2)) zero_lt_one).hasSum
    refine Eq.trans ?_ e.tsum_eq
    apply tsum_congr
    intro n
    simp only [speedCoeff, wave, bump, amp, max_eq_left (sub_nonneg.mpr hx.le), add_zero,
      pow_one, show x.1-1 = -(1-x.1) by ring, zero_sub,mul_neg, mul_one]
    ring

lemma driveEq (x : ℝ × ℝ) (hx : x.1 < 1) :
    drive x.1 x.2 = (1-x.1) * waves (bump amp 2) 0 x - 2 * waves (bump amp 1) 0 x := by
    have e := ((waveSum (bumpP ampP 2) 0 hx).hasSum.mul_left (1-x.1)).sub
      ((waveSum (bumpP ampP 1) 0 hx).hasSum.mul_left 2)
    refine Eq.trans ?_ e.tsum_eq
    apply tsum_congr
    intro n
    simp only [forceCoeff,wave,bump,amp,max_eq_left (sub_nonneg.mpr hx.le),add_zero,
      pow_one,show x.1-1 = -(1-x.1) by ring,mul_neg]
    ring

lemma smoothCombine (m : ℕ) (A B C S D : ℝ × ℝ → ℝ)
    (a : ContDiffOn ℝ m A {x | x.1 < 1}) (b : ContDiffOn ℝ m B {x | x.1 < 1})
    (c : ContDiffOn ℝ m C {x | x.1 < 1})
    (u : ∀ x : ℝ × ℝ, x.1 < 1 → S x = (1-x.1)*B x - A x + A (0,x.2))
    (v : ∀ x : ℝ × ℝ, x.1 < 1 → D x = (1-x.1)*C x - 2*B x) :
    ContDiffOn ℝ m S {x | x.1 < 1} ∧ ContDiffOn ℝ m D {x | x.1 < 1} := by
  have T : ContDiffOn ℝ m (fun x : ℝ × ℝ => 1-x.1) {x | x.1 < 1} :=
    contDiffOn_const.sub contDiffOn_fst
  have y : ContDiffOn ℝ m (fun x : ℝ × ℝ => ((0:ℝ),x.2)) {x | x.1 < 1} :=
    contDiffOn_const.prodMk contDiffOn_snd
  have d := a.comp y (fun _ _ => (zero_lt_one : (0:ℝ) < 1))
  have g : ContDiffOn ℝ m (fun _ : ℝ × ℝ => (2:ℝ)) {x | x.1 < 1} := contDiffOn_const
  exact ⟨(((T.mul b).sub a).add d).congr u, ((T.mul c).sub (g.mul b)).congr v⟩

lemma smoothPair (m : ℕ) :
    ContDiffOn ℝ m (fun x : ℝ × ℝ => speed x.1 x.2) {x | x.1 < 1} ∧
    ContDiffOn ℝ m (fun x : ℝ × ℝ => drive x.1 x.2) {x | x.1 < 1} := by
  exact smoothCombine m _ _ _ _ _ (smoothWaves m ampP 0) (smoothWaves m (bumpP ampP 1) 0)
    (smoothWaves m (bumpP ampP 2) 0) speedEq driveEq

set_option maxHeartbeats 800000 in
lemma smoothFluid (m : ℕ) :
    ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => velocity w.1 w.2) {w | w.1 < 1} ∧
    ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => bodyForce w.1 w.2) {w | w.1 < 1} := by
  have c : ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => (w.1,w.2.1)) {w | w.1 < 1} :=
    by fun_prop
  exact ⟨contDiffOn_const.prodMk (contDiffOn_const.prodMk ((smoothPair m).1.comp c (fun _ h => h))),
    contDiffOn_const.prodMk (contDiffOn_const.prodMk ((smoothPair m).2.comp c (fun _ h => h)))⟩

end

/-! ### Time derivative and terminal spatial increments -/

section

lemma driveCont : Continuous (fun w : ℝ × ℝ => drive w.1 w.2) :=
  continuous_tsum (f := fun n (w : ℝ × ℝ) => forceCoeff n w.1 * Real.sin (freq n * w.2))
    (by intro; fun_prop) capSum.1 fun n w => trig_bound (forceCoeff_bound n _) (Real.abs_sin_le_one _)

lemma coeffD (n : ℕ) {t : ℝ} (h : t < 1) :
    HasDerivAt (speedCoeff n) (forceCoeff n t) t := by
  have ds := ((hasDerivAt_id' t).const_sub 1).const_mul (rate n)
  have e := ((((ds.sub_const 1).fun_mul ds.neg.exp).add_const (Real.exp (-rate n))).const_mul
    (weight n * rate n / freq n))
  have z : speedCoeff n =ᶠ[𝓝 t] (fun r =>
      weight n * rate n / freq n * ((rate n*(1-r)-1)*Real.exp (-(rate n*(1-r))) +
        Real.exp (-rate n))) := by
    filter_upwards [gt_mem_nhds h] with r hr
    simp [speedCoeff,max_eq_left (sub_nonneg.mpr hr.le)]
  apply HasDerivAt.congr_of_eventuallyEq _ z
  convert e using 1
  simp only [forceCoeff,max_eq_left (sub_nonneg.mpr h.le),Pi.neg_apply]
  ring

lemma speedD (x t : ℝ) (h : t ≤ 1) :
    HasDerivWithinAt (fun r => speed r x) (drive t x) (Set.Iic 1) t := by
  have c : Continuous (fun u => drive u x) := driveCont.comp (continuous_id.prodMk continuous_const)
  have e (r : ℝ) (hr : r ≤ 1) :
      speed r x = speed 1 x + ∫ u in (1:ℝ)..r, drive u x := by
    have z := integrateSeries (f := fun n u => forceCoeff n u * Real.sin (freq n * x)) hr
      (fun _ => by fun_prop) capSum.1 (fun n u _ => trig_bound (forceCoeff_bound n u) (Real.abs_sin_le_one _))
    have y (u : ℝ) := capSum.1.of_norm_bounded (fun n => trig_bound (speedCoeff_bound n u)
      (Real.abs_sin_le_one (freq n * x)))
    have d : (∫ t in r..1, drive t x) = speed 1 x - speed r x := by
      unfold drive
      rw [← z.tsum_eq, speed,speed, ← (y 1).tsum_sub (y r)]
      apply tsum_congr
      intro n
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun t => speedCoeff n t * Real.sin (freq n * x)) hr
        (by fun_prop) (fun t ht => (coeffD n ht.2).mul_const _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_symm, d]; ring
  exact ((primitive c 1 t).const_add (speed 1 x)).hasDerivWithinAt.congr
    (fun r hr => e r hr) (e t h)

lemma natFreq (n : ℕ) : freq n = (((n+1)^4 : ℕ):ℝ) := by simp [freq,rate]
lemma periodicSum (A : ℕ → ℝ) :
    Function.Periodic (fun x => ∑' n, A n * Real.sin (freq n * x)) (2 * Real.pi) := by
  intro x
  apply tsum_congr
  intro n
  rw [mul_add,natFreq,Real.sin_add_nat_mul_two_pi]

def strength (n : ℕ) := weight n * rate n * (1 - Real.exp (-rate n))

lemma strong (n : ℕ) : Real.sqrt (rate n) / 2 ≤ strength n := by
  have a := one_le_rate n
  have p := rate_pos n
  have b : Real.exp (-rate n) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (rate n)])
  have eq : weight n * rate n = Real.sqrt (rate n) := by
    unfold weight
    have r := Real.sqrt_pos.mpr p
    field_simp
    nlinarith [Real.sq_sqrt p.le]
  unfold strength
  rw [eq]
  nlinarith [Real.sqrt_nonneg (rate n)]

/-- After integration every mode has the same sign, so a single mode gives a lower bound for the entire integral. -/
lemma terminal (n : ℕ) (h : ℝ) :
    (∫ x in (0:ℝ)..h, -(speedCoeff n 1 * Real.sin (freq n * x))) =
    strength n / freq n ^ 2 * (1-Real.cos (freq n*h)) := by
  have k := freq_pos n
  have d (x : ℝ) : HasDerivAt (fun y => strength n / freq n ^ 2 * (1-Real.cos (freq n*y)))
      (-(speedCoeff n 1 * Real.sin (freq n*x))) x := by
    convert ((((hasDerivAt_id' x).const_mul (freq n)).cos.const_sub 1).const_mul
      (strength n / freq n ^ 2)) using 1
    simp [speedCoeff,strength]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

lemma rough (L δ : ℝ) (hl : 0 < L) (hd : 0 < δ) :
    ∃ x ∈ Set.Ioo (0:ℝ) δ, L*x < |speed 1 x - speed 1 0| := by
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_nat_gt (max (Real.pi/δ) ((L*Real.pi^2)^2))
  have a : Real.pi / δ < rate n := by unfold rate; linarith [(le_max_left _ _).trans_lt hn]
  have b : (L*Real.pi^2)^2 < rate n := by unfold rate; linarith [(le_max_right _ _).trans_lt hn]
  have k := freq_pos n
  let H := Real.pi / freq n
  have p : 0 < H := div_pos Real.pi_pos k
  have l : H < δ := (div_lt_iff₀ k).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hd).mp (a.trans_le (le_self_pow₀ (one_le_rate n) (by decide : 4 ≠ 0))))
  have sm := integrateSeries (f := fun i x => -(speedCoeff i 1 * Real.sin (freq i*x))) p.le
    (by intro; fun_prop) capSum.1 (fun i x _ => by
      rw [norm_neg]; exact trig_bound (speedCoeff_bound i _) (Real.abs_sin_le_one _))
  simp only [terminal,tsum_neg] at sm
  have low := sm.summable.le_tsum n (fun i _ => mul_nonneg
    (div_nonneg ((show 0 ≤ Real.sqrt (rate i)/2 by positivity).trans (strong i)) (sq_nonneg _))
    (sub_nonneg.mpr (Real.cos_le_one _)))
  rw [sm.tsum_eq, show freq n*H = Real.pi by unfold H; field_simp,Real.cos_pi] at low
  have c : Continuous (speed 1) := speedCont.comp (continuous_const.prodMk continuous_id)
  have z : speed 1 0 = 0 := by simp [speed]
  have high := intervalIntegral.integral_mono_on (μ := volume) (f := fun x => -speed 1 x)
    (g := fun _ => L*H) p.le (c.neg.intervalIntegrable _ _) intervalIntegrable_const
    (fun x hx => by
      rcases hx.1.eq_or_lt with e|e
      · rw [← e,z,neg_zero]; exact (mul_pos hl p).le
      have w := bad x ⟨e, hx.2.trans_lt l⟩
      rw [z,sub_zero] at w
      exact (neg_le_abs _).trans (w.trans (mul_le_mul_of_nonneg_left hx.2 hl.le)))
  have y := low.trans high
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at y
  unfold H at y
  field_simp at y
  have m : L*Real.pi^2 < Real.sqrt (rate n) := Real.lt_sqrt_of_sq_lt b
  linarith [strong n]

end

/-! ### The shear equation -/

section

/-- Incompressible forced Euler in shear coordinates. The two horizontal
components vanish and the vertical derivative is zero, giving div u = 0
and (u · ∇)u = 0. Thus the time derivative equals the body force.
Both fields are smooth before time one and continuous through time one.
At time one the spatial difference quotients at zero are unbounded. -/
theorem forced_euler :
    Continuous (fun w : ℝ × ℝ => speed w.1 w.2) ∧
    Continuous (fun w : ℝ × ℝ => drive w.1 w.2) ∧
    (∀ m : ℕ,
      ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => velocity w.1 w.2)
        {w | w.1 < 1} ∧
      ContDiffOn ℝ m (fun w : ℝ × (ℝ × ℝ × ℝ) => bodyForce w.1 w.2)
        {w | w.1 < 1}) ∧
    (∀ t : ℝ, Function.Periodic (speed t) (2 * Real.pi) ∧
      Function.Periodic (drive t) (2 * Real.pi) ∧
      ∀ x : ℝ, Summable (fun n => speedCoeff n t * Real.sin (freq n * x)) ∧
        Summable (fun n => forceCoeff n t * Real.sin (freq n * x))) ∧
    (∀ t : ℝ, t ≤ 1 → ∀ p : ℝ × ℝ × ℝ,
      HasDerivWithinAt (fun r => velocity r p) (bodyForce t p) (Set.Iic 1) t ∧
      HasDerivAt (fun z : ℝ => velocity t (p.1, p.2.1, z)) 0 p.2.2) ∧
    ∀ L δ : ℝ, 0 < L → 0 < δ → ∃ x ∈ Set.Ioo (0 : ℝ) δ,
      L * x < |speed 1 x - speed 1 0| := by
  refine ⟨speedCont, driveCont, smoothFluid, fun t => ⟨periodicSum _, periodicSum _, fun x =>
    ⟨capSum.1.of_norm_bounded (fun n => trig_bound (speedCoeff_bound n _) (Real.abs_sin_le_one _)),
      capSum.1.of_norm_bounded (fun n => trig_bound (forceCoeff_bound n _) (Real.abs_sin_le_one _))⟩⟩,
      fun t ht p => ⟨?_, ?_⟩, rough⟩
  · have e := (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt (s := Set.Iic 1)
    exact e.prodMk (e.prodMk (speedD p.1 t ht))
  · exact hasDerivAt_const _ (velocity t p)

end

/-! ### Spatial orthogonality -/

section

def period := 2 * Real.pi
lemma periodP : 0 < period := by unfold period; positivity

lemma sinPeriod (n : ℕ) : Real.sin (freq n * period) = 0 := by
  rw [natFreq,period]
  simpa only [zero_add,Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 ((n+1)^4)

lemma cosIntegral (k : ℝ) (h : k ≠ 0) (hs : Real.sin (k*period) = 0) :
    (∫ x in (0:ℝ)..period, Real.cos (k*x)) = 0 := by
  have d (x : ℝ) : HasDerivAt (fun y => Real.sin (k*y)/k) (Real.cos (k*x)) x := by
    convert (((hasDerivAt_id' x).const_mul k).sin.div_const k) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [hs]

lemma ortho (n m : ℕ) :
    (∫ x in (0:ℝ)..period, Real.cos (freq n*x) * Real.cos (freq m*x)) =
      (if m = n then period/2 else 0) ∧
    (∫ x in (0:ℝ)..period, Real.sin (freq n*x) * Real.sin (freq m*x)) =
      (if m = n then period/2 else 0) := by
  have a := cosIntegral (freq n + freq m) (add_pos (freq_pos n) (freq_pos m)).ne'
    (by simp [add_mul,Real.sin_add,sinPeriod])
  have b : (∫ x in (0:ℝ)..period, Real.cos ((freq n - freq m)*x)) =
      if m = n then period else 0 := by
    split
    next e => simp [e]
    next e =>
      have w : StrictMono freq := by
        intro i j hij
        have r : rate i < rate j := by unfold rate; gcongr
        exact pow_lt_pow_left₀ r (rate_pos i).le (by decide)
      exact cosIntegral _ (sub_ne_zero.mpr (w.injective.ne (Ne.symm e)))
        (by simp [sub_mul,Real.sin_sub,sinPeriod])
  simp only [add_mul,Real.cos_add] at a
  simp only [sub_mul,Real.cos_sub] at b
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at a
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at b
  split_ifs at * <;> constructor <;> linarith

/-- Integrate the series against one mode first, then against its own sum. Both exchanges use absolute summability. -/
lemma parsevalReal (A : ℕ → ℝ) (hA : Summable (fun n => |A n|)) (Z : ℕ → ℝ → ℝ)
    (c : ∀ n, Continuous (Z n)) (b : ∀ n x, |Z n x| ≤ 1)
    (o : ∀ n m, (∫ x in (0:ℝ)..period, Z n x * Z m x) =
      (if m = n then period/2 else 0)) :
    meanSquare (fun x => ∑' n, A n * Z n x) = (∑' n, A n ^ 2) / 2 := by
  let F := fun x => ∑' n, A n * Z n x
  have w (n : ℕ) (x : ℝ) : ‖A n * Z n x‖ ≤ |A n| := trig_bound le_rfl (b n x)
  have cf : Continuous F := continuous_tsum (f := fun n x => A n * Z n x)
    (fun n => continuous_const.mul (c n)) hA w
  have pair (n : ℕ) : (∫ x in (0:ℝ)..period, Z n x * F x) = A n * (period/2) := by
    have e := integrateSeries (f := fun m x => A m * (Z n x * Z m x)) periodP.le
      (fun m => continuous_const.mul ((c n).mul (c m))) hA
      (fun m x _ => trig_bound le_rfl (by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (b m x)).trans (b n x)))
    calc
      _ = _ := intervalIntegral.integral_congr (g := fun x => ∑' m, A m * (Z n x * Z m x))
        (fun x _ => by unfold F; rw [← tsum_mul_left]; exact tsum_congr (fun m => mul_left_comm _ _ _))
      _ = _ := e.tsum_eq.symm
      _ = _ := by simp [intervalIntegral.integral_const_mul,o,mul_ite]
  have e := integrateSeries (f := fun n x => A n * (Z n x * F x)) periodP.le
    (fun n => continuous_const.mul ((c n).mul cf)) (hA.mul_right (∑' m, |A m|))
    (fun n x _ => by
      rw [← mul_assoc,norm_mul]
      exact mul_le_mul (w n x) (tsum_of_norm_bounded hA.hasSum (fun m => w m x))
        (norm_nonneg _) (abs_nonneg _))
  have eq : (∫ x in (0:ℝ)..period, F x ^ 2) = (∑' n, A n ^ 2) * (period/2) := by
    refine Eq.trans ?_ (e.tsum_eq.symm.trans ?_)
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [sq]
      conv => lhs; lhs; unfold F
      rw [← tsum_mul_right]
      exact tsum_congr fun n => mul_assoc _ _ _
    · simp_rw [intervalIntegral.integral_const_mul,pair,← mul_assoc,← sq]
      rw [tsum_mul_right]
  change (∫ x in (0:ℝ)..period, F x ^ 2) / period = _
  rw [eq]; field_simp [periodP.ne']

end

/-! ### Local differentiation in time -/

section

/-- Clamp the derivative series outside the local interval to get a continuous primitive, including at the left endpoint. -/
lemma timeSeries {t θ : ℝ} (ht : 0 ≤ t) (hlt : t < θ) (f g : ℕ → ℝ → ℝ)
    (hc : ∀ n, Continuous (g n)) (hd : ∀ n r, HasDerivAt (f n) (g n r) r)
    (hz : ∀ n, f n 0 = 0) {M : ℕ → ℝ} (hs : Summable M)
    (hb : ∀ n, ∀ r ∈ Set.Icc 0 θ, ‖g n r‖ ≤ M n) :
    HasDerivWithinAt (fun r => ∑' n, f n r) (∑' n, g n t) (Set.Icc 0 1) t := by
  let v := fun n (r : ℝ) => g n (max 0 (min θ r))
  have cv (n : ℕ) : Continuous (v n) := (hc n).comp (by fun_prop)
  have bv (n : ℕ) (r : ℝ) : ‖v n r‖ ≤ M n :=
    hb n _ ⟨le_max_left _ _,max_le (ht.trans hlt.le) (min_le_left _ _)⟩
  have eq (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) θ) :
      (∑' n, f n r) = ∫ u in (0:ℝ)..r, ∑' n, v n u := by
    have e := integrateSeries hr.1 cv hs (fun n x _ => bv n x)
    refine Eq.trans (tsum_congr ?_) e.tsum_eq
    intro n
    have y := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (fun x _ => hd n x) ((hc n).intervalIntegrable _ _)
    rw [hz,sub_zero] at y
    rw [← y]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hr.1] at hx
    simp [v,min_eq_right (hx.2.trans hr.2),max_eq_right hx.1]
  have a := (primitive (continuous_tsum cv hs bv) 0 t).hasDerivWithinAt (s := Set.Icc 0 1)
  have b := a.congr_of_eventuallyEq (f₁ := fun r => ∑' n, f n r) (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with r hr h
    exact eq r ⟨hr.1,le_of_lt h⟩) (eq t ⟨ht,hlt.le⟩)
  simpa [v,min_eq_right hlt.le,max_eq_right ht] using b

def localCap (θ : ℝ) (n : ℕ) := 3 * (rate n ^ 2 * Real.exp (-(rate n * (1-θ))))

lemma localSource {θ : ℝ} (n : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) θ) (hθ : θ < 1) :
    freq n * |speedCoeff n r| ≤ localCap θ n := by
  let s := rate n * (1-r)
  have a := rate_pos n
  have k := freq_pos n
  have c := weight_pos n
  have b := one_le_rate n
  have l := sub_nonneg.mpr (hr.2.trans hθ.le)
  have p : 0 ≤ s := mul_nonneg a.le l
  have e : s ≤ rate n := mul_le_of_le_one_right a.le (sub_le_self _ hr.1)
  have m : |s-1| ≤ rate n := abs_le.mpr ⟨by linarith, by linarith⟩
  have j : Real.exp (-s) ≤ Real.exp (-(rate n * (1-θ))) :=
    Real.exp_le_exp.mpr (by unfold s; nlinarith [hr.2])
  have w := Real.exp_le_exp.mpr (neg_le_neg e)
  have i := mul_le_mul m j (Real.exp_pos _).le a.le
  have v : |(s-1)*Real.exp (-s) + Real.exp (-rate n)| ≤
      3 * rate n * Real.exp (-(rate n*(1-θ))) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-(rate n*(1-θ)))]
  simp only [speedCoeff,max_eq_left l,abs_mul,abs_of_pos (show 0 < weight n * rate n / freq n by positivity)]
  rw [← mul_assoc, mul_div_cancel₀ _ k.ne']
  refine (mul_le_mul (mul_le_of_le_one_left a.le (weight_le_one n)) v (abs_nonneg _) a.le).trans ?_
  unfold localCap; exact le_of_eq (by ring)

end

/-! ### Pointwise induction -/

section

lemma sineD (A M : ℕ → ℝ) (hs : Summable M) (h : ∀ n, freq n * |A n| ≤ M n) (x : ℝ) :
    HasDerivAt (fun y => ∑' n, A n * Real.sin (freq n*y))
      (∑' n, freq n * A n * Real.cos (freq n*x)) x := by
  refine hasDerivAt_tsum (g := fun n y => A n * Real.sin (freq n*y))
    (g' := fun n y => freq n * A n * Real.cos (freq n*y)) (y₀ := 0) hs
    (fun n y => ?_) (fun n y => ?_) (by simp) x
  · convert (((hasDerivAt_id' y).const_mul (freq n)).sin.const_mul (A n)) using 1
    ring
  · exact trig_bound (by rw [abs_mul,abs_of_pos (freq_pos n)]; exact h n) (Real.abs_cos_le_one _)

lemma pointLaw {η t : ℝ} (h : 0 < η) (ht : t ∈ Set.Ico (0:ℝ) 1) (x : ℝ) :
    ∃ wx jx : ℝ, HasDerivAt (speed t) wx x ∧ HasDerivAt (current (induced η) t) jx x ∧
      HasDerivWithinAt (fun r => vertical (induced η) r x) (wx - η*jx) (Set.Icc 0 1) t := by
  obtain ⟨θ,u,v⟩ := exists_between ht.2
  have ht' : t ∈ Set.Icc (0:ℝ) θ := ⟨ht.1,u.le⟩
  have S : Summable (localCap θ) := (polySum 2 (sub_pos.mpr v)).mul_left 3
  have b (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) θ) :
      damp η n * |induced η n r| ≤ localCap θ n :=
    dampBound h.le n hr.1 (by unfold localCap; positivity)
      (fun y hy => localSource n ⟨hy.1, hy.2.trans hr.2⟩ v)
  have w (n : ℕ) : freq n * |freq n * induced η n t| ≤ localCap θ n / η := by
    rw [abs_mul, abs_of_pos (freq_pos n),le_div_iff₀ h]
    exact le_trans (le_of_eq (show _ = damp η n * |induced η n t| by unfold damp; ring)) (b n t ht')
  refine ⟨_,_,sineD (fun n => speedCoeff n t) _ S (fun n => localSource n ht' v) x,
    sineD (fun n => freq n * induced η n t) _ (S.div_const η) w x, ?_⟩
  let g := fun n r => (freq n * speedCoeff n r - damp η n * induced η n r) * Real.cos (freq n*x)
  have e := timeSeries ht.1 u (fun n r => induced η n r * Real.cos (freq n*x)) g
    (fun n => by unfold g; fun_prop) (fun n r => (inducedD η n r).mul_const _)
    (fun n => by simp [(induced_solution η n).1]) (S.add S) (fun n r hr => by
      refine trig_bound ((abs_sub _ _).trans ?_) (Real.abs_cos_le_one _)
      rw [abs_mul,abs_mul,abs_of_pos (freq_pos n),abs_of_nonneg (damp_nonneg h.le n)]
      exact add_le_add (localSource n hr v) (b n r hr))
  have a := S.of_norm_bounded (fun n => trig_bound
    (show |freq n * speedCoeff n t| ≤ localCap θ n by
      rw [abs_mul,abs_of_pos (freq_pos n)]; exact localSource n ht' v) (Real.abs_cos_le_one (freq n*x)))
  have c := (S.div_const η).of_norm_bounded (fun n => trig_bound
    (show |freq n * (freq n * induced η n t)| ≤ localCap θ n / η by
      rw [abs_mul,abs_of_pos (freq_pos n)]; exact w n) (Real.abs_cos_le_one (freq n*x)))
  rw [← tsum_mul_left, ← a.tsum_sub (c.mul_left η)]
  convert e using 1
  · rfl
  apply tsum_congr
  intro n
  unfold g damp; ring

end

/-! ### Spatial means and integrated heat -/

section

variable {η t : ℝ}

lemma curSum (h : 0 < η) (ht : 0 ≤ t) :
    Summable (fun n => |freq n * induced η n t|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (capSum.1.div_const η)
  intro n
  rw [abs_mul,abs_of_pos (freq_pos n)]
  exact current_bound h n ht

lemma curMean (h : 0 < η) (ht : 0 ≤ t) :
    meanSquare (current (induced η) t) = ∑' n, (freq n * induced η n t)^2 / 2 := by
  rw [tsum_div_const]
  exact parsevalReal _ (curSum h ht) (fun n x => Real.sin (freq n*x))
    (fun n => by fun_prop) (fun _ _ => Real.abs_sin_le_one _) (fun n m => (ortho n m).2)

lemma vertMean (h : 0 < η) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    meanSquare (vertical (induced η) t) = (∑' n, induced η n t ^ 2) / 2 :=
  parsevalReal _ (absSum h.le ht) (fun n x => Real.cos (freq n*x))
    (fun n => by fun_prop) (fun _ _ => Real.abs_cos_le_one _) (fun n m => (ortho n m).1)

lemma curHeat (h : 0 < η) :
    IntervalIntegrable (fun t => meanSquare (current (induced η) t)) volume (0:ℝ) 1 ∧
    heat η (induced η) = η * (∫ t in (0:ℝ)..1, meanSquare (current (induced η) t)) := by
  let M := fun n => cap n / η
  let f := fun n t => (freq n * induced η n t)^2 / 2
  have c (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
  have s : Summable M := capSum.1.div_const η
  have b (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
      ‖f n r‖ ≤ M n * (∑' i, M i) / 2 := by
    have a : |freq n * induced η n r| ≤ M n := by
      rw [abs_mul,abs_of_pos (freq_pos n)]; exact current_bound h n hr.1
    have u : M n ≤ ∑' i, M i := s.le_tsum n (fun i _ => by
      unfold M cap; have := rate_pos i; positivity)
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← sq_abs,sq]
    exact div_le_div_of_nonneg_right (mul_le_mul a (a.trans u) (abs_nonneg _)
      ((abs_nonneg _).trans a)) (by norm_num)
  have S := (s.mul_right (∑' i, M i)).div_const 2
  have y := continuousOn_tsum (fun n => (c n).continuousOn) S b
  have e : Set.EqOn (fun t => meanSquare (current (induced η) t))
      (fun t => ∑' n, f n t) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact fun t ht => curMean h ht.1
  constructor
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.congr _ e
    rw [Set.uIcc_of_le zero_le_one]
    exact y
  · rw [intervalIntegral.integral_congr e, ← (integrateSeries zero_le_one c S b).tsum_eq,
      ← tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [f,mul_pow, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, modeHeat]
    ring
/-- At positive resistance the series solve the shear induction equation
pointwise before time one. The current is the indicated spatial derivative,
and the spectral energy and heat equal the ordinary spatial integral formulas. -/
theorem physical_laws (η : ℝ) (hη : 0 < η) :
    let b := induced η
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      Continuous (vertical b t) ∧ Continuous (current b t) ∧
      (∀ x : ℝ, HasDerivAt (vertical b t) (-current b t x) x) ∧
      energy b t = (1 + meanSquare (vertical b t)) / 2) ∧
    (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : ℝ, ∃ wx jx : ℝ,
      HasDerivAt (speed t) wx x ∧ HasDerivAt (current b t) jx x ∧
      HasDerivWithinAt (fun r => vertical b r x) (wx - η * jx) (Set.Icc 0 1) t) ∧
    IntervalIntegrable (fun t => meanSquare (current b t)) volume (0 : ℝ) 1 ∧
    heat η b = η * (∫ t in (0 : ℝ)..1, meanSquare (current b t)) := by
  refine ⟨fun t ht => ?_, fun _ ht x => pointLaw hη ht x, curHeat hη⟩
  have a := absSum hη.le ht
  have b := curSum hη ht.1
  refine ⟨continuous_tsum (f := fun n x => induced η n t * Real.cos (freq n*x))
      (by intro; fun_prop) a (fun n x => trig_bound le_rfl (Real.abs_cos_le_one _)),
    continuous_tsum (f := fun n x => freq n * induced η n t * Real.sin (freq n*x))
      (by intro; fun_prop) b (fun n x => trig_bound le_rfl (Real.abs_sin_le_one _)),
      fun x => ?_, ?_⟩
  · unfold current
    rw [← tsum_neg]
    refine hasDerivAt_tsum (g := fun n y => induced η n t * Real.cos (freq n*y))
      (g' := fun n y => -(freq n * induced η n t * Real.sin (freq n*y))) (y₀ := 0)
      b (fun n y => ?_) (fun n y => ?_) ?_ x
    · convert (((hasDerivAt_id' y).const_mul (freq n)).cos.const_mul (induced η n t)) using 1
      ring
    · rw [norm_neg]; exact trig_bound le_rfl (Real.abs_sin_le_one _)
    · exact a.of_norm_bounded (fun n => trig_bound le_rfl (Real.abs_cos_le_one _))
  · rw [vertMean hη ht,energy]
    ring

end

end MagneticHeat
