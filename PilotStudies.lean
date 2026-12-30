module
public import Mathlib
@[expose] public section
noncomputable section

namespace PilotStudies

open MeasureTheory ProbabilityTheory

/-- `n` independent rounds. Each round gives one reading of each of `d` effects:
the true size `μ i` plus standard normal noise, all independent. -/
def rounds {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ => Measure.pi fun i => gaussianReal (μ i) 1

/-- The average reading of effect `i`. -/
def average {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin d) : ℝ := (∑ k, x k i) / n

/-- The chance that after `n` rounds the averages have the right sign for every effect. -/
def signChance {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) : ℝ :=
  (rounds μ n).real {x | ∀ i, SignType.sign (average x i) = SignType.sign (μ i)}

/-- The study size that is needed: the least `n ≥ 1` such that the chance of success is at least
90% after `n` rounds and after every larger number of rounds. -/
def needed (chance : ℕ → ℝ) : ℕ := sInf {n | 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ chance k}

/-- A pilot of `m` rounds can forecast the needed size within a factor `C`: some rule, which may use
extra randomness, turns the pilot's readings into a number `b` such that for every truth `μ` in `S`,
with probability at least 90%, `b` is at least the needed size and at most `C` times it. -/
def Forecastable {d : ℕ} (C : ℝ) (chance : (Fin d → ℝ) → ℕ → ℝ) (S : Set (Fin d → ℝ)) (m : ℕ) :
    Prop :=
  ∃ κ : Kernel (Fin m → Fin d → ℝ) ℕ, IsMarkovKernel κ ∧ ∀ μ ∈ S,
    9 / 10 ≤ ((rounds μ m).bind κ).real
      {b | needed (chance μ) ≤ b ∧ (b : ℝ) ≤ C * needed (chance μ)}

/-- The allowed truths: every effect has size between `r` and `B * r` (with either sign), and within
one truth the largest size is at most `H` times the smallest. -/
def Effects (d : ℕ) (r B H : ℝ) : Set (Fin d → ℝ) :=
  {μ | (∀ i, r ≤ |μ i| ∧ |μ i| ≤ B * r) ∧ ∀ i j, |μ i| ≤ H * |μ j|}

/-- Hard thresholding: keep an average if it is larger than `√(2 log d / n)`, else report zero. -/
def thresholded {n d : ℕ} (x : Fin n → Fin d → ℝ) (i : Fin d) : ℝ :=
  if √(2 * Real.log d / n) < |average x i| then average x i else 0

/-- The chance that the thresholded averages are within Euclidean distance 1 of the truth. -/
def thresholdChance {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) : ℝ :=
  (rounds μ n).real {x | ∑ i, (thresholded x i - μ i) ^ 2 ≤ 1}

/-- Five effects of size `log d`, all others zero. -/
def fiveLarge (d : ℕ) : Fin d → ℝ := fun i => if (i : ℕ) < 5 then Real.log d else 0

/-- The same five large effects, and every other effect of size `√(2 / (d - 5))` with the sign given
by `s`. -/
def withSmall (d : ℕ) (s : Fin d → Bool) : Fin d → ℝ :=
  fun i => if (i : ℕ) < 5 then Real.log d else (if s i then 1 else -1) * √(2 / ((d : ℝ) - 5))

/-- The two scenarios: only the five large effects, or also the small ones, with any signs. -/
def scenarios (d : ℕ) : Set (Fin d → ℝ) := insert (fiveLarge d) (Set.range (withSmall d))

section Lemmas
open Filter Topology

/-! ### The law of the column sums -/

/-- adding two independent product-normal vectors -/
theorem pi_add_law {d : ℕ} (a b : Fin d → ℝ) (u v : NNReal) :
    ((Measure.pi fun i => gaussianReal (a i) u).prod (Measure.pi fun i => gaussianReal (b i) v)).map
      (fun p i => p.1 i + p.2 i) = Measure.pi fun i => gaussianReal (a i + b i) (u + v) := by
  have h := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun i => gaussianReal (a i) u) (fun i => gaussianReal (b i) v)).map_eq
  rw [← h, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
  have : ((fun (p : (Fin d → ℝ) × (Fin d → ℝ)) i => p.1 i + p.2 i) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d))) = fun x i => (x i).1 + (x i).2 := by
    ext x i; rfl
  rw [this, Measure.pi_map_pi (f := fun _ (y : ℝ × ℝ) => y.1 + y.2)
    (fun i => by fun_prop)]
  congr 1
  ext1 i
  exact gaussianReal_conv_gaussianReal

theorem sum_law {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) :
    (Measure.pi fun _ : Fin n => Measure.pi fun i : Fin d => gaussianReal (μ i) 1).map
      (fun x i => ∑ k, x k i) = Measure.pi fun i => gaussianReal (n * μ i) n := by
  induction n with
  | zero =>
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul,
      gaussianReal_zero_var]
    by_cases h : ∀ i, (0 : ℝ) ∈ s i
    · have : ((fun (_ : Fin 0 → Fin d → ℝ) (_ : Fin d) => (0 : ℝ)) ⁻¹' Set.univ.pi s) = Set.univ := by
        ext x; simp [h]
      rw [this]
      simp [Measure.dirac_apply' _ (hs _), h]
    · have : ((fun (_ : Fin 0 → Fin d → ℝ) (_ : Fin d) => (0 : ℝ)) ⁻¹' Set.univ.pi s) = ∅ := by
        ext x; simpa using h
      rw [this]
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [measure_empty, Finset.prod_eq_zero (Finset.mem_univ i)]
      simp [Measure.dirac_apply' _ (hs _), hi]
  | succ n ih =>
    have h := (measurePreserving_piFinSuccAbove (n := n) (α := fun _ => Fin d → ℝ)
      (fun _ => Measure.pi fun i : Fin d => gaussianReal (μ i) 1) 0)
    have e : (fun (x : Fin (n+1) → Fin d → ℝ) i => ∑ k, x k i) =
        (fun (p : (Fin d → ℝ) × (Fin d → ℝ)) i => p.1 i + p.2 i) ∘
        (Prod.map id (fun (x : Fin n → Fin d → ℝ) i => ∑ k, x k i)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ => Fin d → ℝ) 0) := by
      ext x i
      simp [Fin.sum_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), h.map_eq,
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), ih, Measure.map_id, pi_add_law]
    congr 1
    ext1 i
    congr 1
    · push_cast; ring
    · push_cast; ring

/-! ### Normal facts -/

def Phi (z : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic z)
def dens (z : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2)

theorem dens_eq (z : ℝ) : gaussianPDFReal 0 1 z = dens z := by
  simp [gaussianPDFReal, dens]

theorem dens_pos (z : ℝ) : 0 < dens z := by unfold dens; positivity

theorem dens_cont : Continuous dens := by unfold dens; fun_prop

theorem dens_int : Integrable dens := by
  have := integrable_gaussianPDFReal 0 1
  simpa [funext dens_eq] using this

theorem Phi_eq (z : ℝ) : Phi z = ∫ x in Set.Iic z, dens x := by
  unfold Phi
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by simp),
    ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _)]
  simp [dens_eq]

theorem Phi_deriv (z : ℝ) : HasDerivAt Phi (dens z) z := by
  have h : Phi = fun z => Phi 0 + ∫ x in (0:ℝ)..z, dens x := by
    ext z
    rw [Phi_eq, Phi_eq, ← intervalIntegral.integral_Iic_sub_Iic dens_int.integrableOn
      dens_int.integrableOn]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (dens_cont.intervalIntegrable _ _)
    dens_cont.stronglyMeasurable.stronglyMeasurableAtFilter dens_cont.continuousAt).const_add _

theorem Phi_cont : Continuous Phi :=
  continuous_iff_continuousAt.2 fun z => (Phi_deriv z).continuousAt

theorem Phi_strictMono : StrictMono Phi := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(Phi_deriv z).deriv]
  exact dens_pos z

theorem Phi_le_one (z : ℝ) : Phi z ≤ 1 := measureReal_le_one
theorem Phi_nonneg (z : ℝ) : 0 ≤ Phi z := measureReal_nonneg
theorem Phi_pos (z : ℝ) : 0 < Phi z := lt_of_le_of_lt (Phi_nonneg _) (Phi_strictMono (sub_one_lt z))

/-- upper tail as a measure -/
theorem Phi_compl (z : ℝ) : 1 - Phi z = (gaussianReal 0 1).real (Set.Ioi z) := by
  unfold Phi
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic]
  simp

theorem Phi_neg (z : ℝ) : Phi (-z) = 1 - Phi z := by
  rw [Phi_compl]
  have h := gaussianReal_map_neg (μ := 0) (v := 1)
  rw [neg_zero] at h
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Phi]
  conv_lhs => rw [← h]
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have : (fun x : ℝ => -x) ⁻¹' Set.Iic (-z) = Set.Ici z := by ext; simp
  rw [this]
  exact measureReal_congr Ioi_ae_eq_Ici.symm

theorem Phi_zero : Phi 0 = 1 / 2 := by
  have := Phi_neg 0
  simp at this; linarith

theorem tail_le (z : ℝ) (hz : 0 ≤ z) : 1 - Phi z ≤ Real.exp (-z ^ 2 / 2) := by
  rw [Phi_compl]
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 1) (X := id) z hz
    (by simpa using integrable_exp_mul_gaussianReal z)
  rw [mgf_id_gaussianReal] at h
  refine (measureReal_mono (fun x hx => ?_)).trans (h.trans_eq ?_)
  · exact le_of_lt (Set.mem_Ioi.1 hx)
  · rw [← Real.exp_add]; congr 1; simp; ring

theorem dens_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : dens y ≤ dens x := by
  unfold dens; gcongr

theorem tail_ge_step (z h : ℝ) (hz : 0 ≤ z) (hh : 0 < h) : h * dens (z + h) ≤ 1 - Phi z := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope Phi dens (lt_add_of_pos_right z hh)
    Phi_cont.continuousOn (fun x _ => Phi_deriv x)
  have h1 := dens_anti (hz.trans hc.1.le) hc.2.le
  rw [he, le_div_iff₀ (by linarith)] at h1
  have := Phi_le_one (z + h)
  nlinarith

theorem dens_deriv (z : ℝ) : HasDerivAt dens (-z * dens z) z := by
  unfold dens
  have h : HasDerivAt (fun z : ℝ => -z ^ 2 / 2) (-z) z := by
    have := ((hasDerivAt_pow 2 z).neg).div_const 2
    convert this using 1; simp; ring
  convert (h.exp).const_mul ((√(2 * Real.pi))⁻¹) using 1; ring

theorem tail_mul_tendsto : Tendsto (fun z => dens z - z * (1 - Phi z)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => z * Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
    have := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact (a := 1/2) (by norm_num) 1
    have := this.mono_left atTop_le_cocompact
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with z hz
    rw [abs_of_nonneg hz, Real.rpow_one]; congr 2; ring
  have h2 : Tendsto dens atTop (𝓝 0) := by
    have h3 : Tendsto (fun z : ℝ => Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun z => (Real.exp_pos _).le) ?_ h1
      filter_upwards [eventually_ge_atTop 1] with z hz
      nlinarith [Real.exp_pos (-z ^ 2 / 2)]
    have h5 := h3.const_mul ((√(2 * Real.pi))⁻¹)
    rw [mul_zero] at h5
    exact h5
  have h4 : Tendsto (fun z => z * (1 - Phi z)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with z hz
      exact mul_nonneg hz (by linarith [Phi_le_one z])
    · filter_upwards [eventually_ge_atTop 0] with z hz
      exact mul_le_mul_of_nonneg_left (tail_le z hz) hz
  simpa using h2.sub h4

theorem mills_upper (z : ℝ) : z * (1 - Phi z) ≤ dens z := by
  have hanti : Antitone (fun z => dens z - z * (1 - Phi z)) := by
    apply antitone_of_hasDerivAt_nonpos (f' := fun z => -(1 - Phi z))
    · intro x
      have := (dens_deriv x).sub ((hasDerivAt_id x).mul ((Phi_deriv x).const_sub 1))
      exact this.congr_deriv (by simp only [id]; ring)
    · intro x; simp [Phi_le_one]
  have := hanti.le_of_tendsto tail_mul_tendsto z
  simp at this; linarith

theorem mills_lower (z : ℝ) (hz : 1 ≤ z) : dens z / (10 * z) ≤ 1 - Phi z := by
  refine le_trans ?_ (tail_ge_step z (1 / z) (by linarith) (by positivity))
  have h1 : Real.exp (-z ^ 2 / 2) * Real.exp (-3 / 2) ≤ Real.exp (-(z + 1 / z) ^ 2 / 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h2 : (1 / z) ^ 2 ≤ 1 := by
      rw [div_pow, one_pow]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h3 : z * (1 / z) = 1 := by field_simp
    nlinarith
  have h2 : (1 : ℝ) / 10 ≤ Real.exp (-3 / 2) := by
    have h5 : Real.exp (3 / 2) ≤ 10 := by
      have h6 := Real.exp_one_lt_d9
      have h7 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h8 : Real.exp 1 ^ 3 ≤ 2.72 ^ 3 := by gcongr; linarith
      nlinarith [Real.exp_pos (3 / 2)]
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) h5
  unfold dens
  have h3 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
  have h4 : 0 < Real.exp (-z ^ 2 / 2) := Real.exp_pos _
  have h5 : Real.exp (-z ^ 2 / 2) / 10 ≤ Real.exp (-(z + 1 / z) ^ 2 / 2) := by nlinarith
  calc (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) / (10 * z)
      = 1 / z * ((√(2 * Real.pi))⁻¹ * (Real.exp (-z ^ 2 / 2) / 10)) := by field_simp
    _ ≤ _ := by gcongr

/-! ### Densities and the comparison of two mixtures -/

theorem pi_withDensity' {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (ν : ∀ i, Measure (E i)) [∀ i, SigmaFinite (ν i)] (f : ∀ i, E i → ℝ)
    (hf0 : ∀ i x, 0 ≤ f i x) (hfi : ∀ i, Integrable (f i) (ν i)) :
    Measure.pi (fun i => (ν i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi ν).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  have hfin : ∀ i, IsFiniteMeasure ((ν i).withDensity fun x => ENNReal.ofReal (f i x)) :=
    fun i => isFiniteMeasure_withDensity_ofReal (hfi i).2
  apply Measure.pi_eq
  intro s hs
  have hbox := MeasurableSet.univ_pi hs
  have hprod : Integrable (fun x : ∀ i, E i => ∏ i, (s i).indicator (f i) (x i)) (Measure.pi ν) :=
    Integrable.fintype_prod_dep fun i => (hfi i).indicator (hs i)
  have hind : ∀ x : ∀ i, E i, (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, f i (x i))) x
      = ENNReal.ofReal (∏ i, (s i).indicator (f i) (x i)) := by
    intro x
    by_cases h : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (h i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)]
      simp
  rw [withDensity_apply _ hbox, ← lintegral_indicator hbox]
  simp_rw [hind]
  rw [← ofReal_integral_eq_lintegral_ofReal hprod
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun y _ => hf0 i y) _)]
  rw [integral_fintype_prod_eq_prod (fun i => (s i).indicator (f i)),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun y =>
      Set.indicator_nonneg (fun y _ => hf0 i y) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), integral_indicator (hs i),
    ofReal_integral_eq_lintegral_ofReal (hfi i).integrableOn
      (Filter.Eventually.of_forall fun y => hf0 i y)]

/-- likelihood ratio of size `y` against 0, as a function of the sum `s` of `m` readings -/
def ell (m y s : ℝ) : ℝ := Real.exp (y * s - m * y ^ 2 / 2)

theorem ell_pos (m y s : ℝ) : 0 < ell m y s := Real.exp_pos _

theorem ell_int (m : NNReal) (y : ℝ) : Integrable (ell m y) (gaussianReal 0 m) := by
  have := (integrable_exp_mul_gaussianReal (μ := 0) (v := m) y).mul_const
    (Real.exp (-(m * y ^ 2 / 2)))
  refine this.congr (Filter.Eventually.of_forall fun s => ?_)
  simp only [ell]; rw [← Real.exp_add]; congr 1

theorem ell_mul (m y z s : ℝ) : ell m y s * ell m z s = Real.exp (m * y * z) * ell m (y + z) s := by
  simp only [ell]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem ell_integral (m : NNReal) (y : ℝ) : ∫ s, ell m y s ∂(gaussianReal 0 m) = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := m)) y
  simp only [mgf, id] at h
  simp only [ell, sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, h, ← Real.exp_add]
  simp

theorem gauss_dens (y : ℝ) : gaussianReal y 1 =
    (gaussianReal 0 1).withDensity fun s => ENNReal.ofReal (ell 1 y s) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (by fun_prop) (by unfold ell; fun_prop)]
  congr 1
  ext s
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, ell]
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  congr 2
  simp; ring

theorem rounds_dens {d : ℕ} (μ : Fin d → ℝ) (m : ℕ) : rounds μ m =
    (rounds 0 m).withDensity fun x => ENNReal.ofReal (∏ i, ell m (μ i) (∑ k, x k i)) := by
  have hi : ∀ y, Integrable (ell 1 y) (gaussianReal 0 1) := fun y => by
    simpa using ell_int 1 y
  have h1 : (Measure.pi fun i => gaussianReal (μ i) 1) =
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).withDensity
        fun x => ENNReal.ofReal (∏ i, ell 1 (μ i) (x i)) := by
    rw [← pi_withDensity' (fun _ : Fin d => gaussianReal 0 1) (fun i x => ell 1 (μ i) x)
      (fun i x => (ell_pos _ _ _).le) (fun i => hi _)]
    congr 1; ext1 i; exact gauss_dens _
  have h2 : Integrable (fun x : Fin d → ℝ => ∏ i, ell 1 (μ i) (x i))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    Integrable.fintype_prod_dep fun i => hi (μ i)
  unfold rounds
  simp_rw [h1]
  rw [pi_withDensity' (fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1)
    (fun _ x => ∏ i, ell 1 (μ i) (x i))
    (fun _ x => Finset.prod_nonneg fun i _ => (ell_pos _ _ _).le) (fun _ => h2)]
  congr 1
  ext x
  congr 1
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [ell]
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  simp; ring

instance rounds_prob {d : ℕ} (μ : Fin d → ℝ) (m : ℕ) : IsProbabilityMeasure (rounds μ m) := by
  unfold rounds; infer_instance

theorem rounds_integral {d : ℕ} (μ : Fin d → ℝ) (m : ℕ) (g : (Fin m → Fin d → ℝ) → ℝ) :
    ∫ x, g x ∂(rounds μ m) = ∫ x, g x * ∏ i, ell m (μ i) (∑ k, x k i) ∂(rounds 0 m) := by
  rw [rounds_dens, integral_withDensity_eq_integral_toReal_smul (by unfold ell; fun_prop)
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => (ell_pos _ _ _).le), mul_comm]

section compare
variable {d : ℕ} {J : Type*} [Fintype J]

def mix (m : ℝ) (p y : J → ℝ) (s : ℝ) : ℝ := ∑ a, p a * ell m (y a) s

theorem mix_int (m : NNReal) (p y : J → ℝ) :
    Integrable (mix m p y) (gaussianReal 0 m) :=
  integrable_finsetSum _ fun a _ => (ell_int m (y a)).const_mul _

theorem mix_integral (m : NNReal) (p y : J → ℝ) :
    ∫ s, mix m p y s ∂(gaussianReal 0 m) = ∑ a, p a := by
  unfold mix
  rw [integral_finsetSum _ fun a _ => (ell_int m (y a)).const_mul _]
  simp [integral_const_mul, ell_integral]

theorem mix_sq (m : ℝ) (w y : J → ℝ) (s : ℝ) : mix m w y s ^ 2 =
    ∑ a, ∑ b, w a * w b * Real.exp (m * y a * y b) * ell m (y a + y b) s := by
  unfold mix
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ell_mul]; ring

theorem mix_sq_int (m : NNReal) (w y : J → ℝ) :
    Integrable (fun s => mix m w y s ^ 2) (gaussianReal 0 m) := by
  simp_rw [mix_sq]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (ell_int m _).const_mul _

theorem mix_sq_integral (m : NNReal) (w y : J → ℝ) :
    ∫ s, mix m w y s ^ 2 ∂(gaussianReal 0 m) =
      ∑ a, ∑ b, w a * w b * Real.exp (m * y a * y b) := by
  simp_rw [mix_sq]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (ell_int m _).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (ell_int m _).const_mul _]
  simp [integral_const_mul, ell_integral]

theorem mix_meas (m : ℝ) (p y : J → ℝ) : Measurable (mix m p y) := by
  unfold mix ell; fun_prop

theorem sum_mp (d m : ℕ) : MeasurePreserving (fun (x : Fin m → Fin d → ℝ) i => ∑ k, x k i)
    (rounds 0 m) (Measure.pi fun _ : Fin d => gaussianReal 0 m) := by
  refine ⟨by fun_prop, ?_⟩
  have := sum_law (0 : Fin d → ℝ) m
  simp only [Pi.zero_apply, mul_zero] at this
  exact this

/-- second moment of the likelihood ratio of one coordinate -/
theorem ratio_int (m : NNReal) (p q y : J → ℝ) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ s, c ≤ mix m q y s) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1) :
    Integrable (fun s => mix m p y s ^ 2 / mix m q y s) (gaussianReal 0 m) ∧
    ∫ s, mix m p y s ^ 2 / mix m q y s ∂(gaussianReal 0 m) ≤
      1 + c⁻¹ * ∑ a, ∑ b, (p a - q a) * (p b - q b) * Real.exp (m * y a * y b) := by
  have hw : ∀ s, mix m (fun a => p a - q a) y s = mix m p y s - mix m q y s := by
    intro s; simp [mix, sub_mul]
  have hle : ∀ s, mix m p y s ^ 2 / mix m q y s ≤
      c⁻¹ * mix m (fun a => p a - q a) y s ^ 2 + 2 * mix m p y s - mix m q y s := by
    intro s
    have hq0 : 0 < mix m q y s := hc.trans_le (hlow s)
    have h1 : (mix m p y s - mix m q y s) ^ 2 / mix m q y s ≤
        c⁻¹ * (mix m p y s - mix m q y s) ^ 2 := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hlow s)) (sq_nonneg _)
    have h2 : mix m p y s ^ 2 / mix m q y s = (mix m p y s - mix m q y s) ^ 2 / mix m q y s
        + 2 * mix m p y s - mix m q y s := by field_simp; ring
    rw [hw]; linarith
  have hI : Integrable (fun s => c⁻¹ * mix m (fun a => p a - q a) y s ^ 2 + 2 * mix m p y s
      - mix m q y s) (gaussianReal 0 m) :=
    (((mix_sq_int m _ y).const_mul _).add ((mix_int m p y).const_mul _)).sub (mix_int m q y)
  have hint : Integrable (fun s => mix m p y s ^ 2 / mix m q y s) (gaussianReal 0 m) := by
    refine hI.mono' (((mix_meas _ _ _).pow_const 2).div (mix_meas _ _ _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hc.trans_le (hlow s)).le)]
    exact hle s
  refine ⟨hint, (integral_mono hint hI hle).trans_eq ?_⟩
  have e1 := integral_sub (((mix_sq_int m (fun a => p a - q a) y).const_mul c⁻¹).add
    ((mix_int m p y).const_mul 2)) (mix_int m q y)
  have e2 := integral_add ((mix_sq_int m (fun a => p a - q a) y).const_mul c⁻¹)
    ((mix_int m p y).const_mul 2)
  rw [integral_const_mul, integral_const_mul, mix_sq_integral, mix_integral, hp] at e2
  rw [mix_integral, hq] at e1
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2]
  ring

theorem mix_expand (m : ℕ) (p y : Fin d → J → ℝ) (g : (Fin m → Fin d → ℝ) → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∑ f : Fin d → J, (∏ i, p i (f i)) * ∫ x, g x ∂(rounds (fun i => y i (f i)) m) =
      ∫ x, g x * ∏ i, mix m (p i) (y i) (∑ k, x k i) ∂(rounds 0 m) := by
  classical
  have hS := sum_mp d m
  have hint : ∀ f : Fin d → J, Integrable (fun x : Fin m → Fin d → ℝ =>
      ∏ i, ell m (y i (f i)) (∑ k, x k i)) (rounds 0 m) := fun f =>
    hS.integrable_comp_of_integrable (g := fun s : Fin d → ℝ => ∏ i, ell m (y i (f i)) (s i))
      (Integrable.fintype_prod_dep fun i => by simpa using ell_int (m : NNReal) (y i (f i)))
  have hint2 : ∀ f : Fin d → J, Integrable (fun x : Fin m → Fin d → ℝ =>
      g x * ∏ i, ell m (y i (f i)) (∑ k, x k i)) (rounds 0 m) := fun f =>
    (hint f).bdd_mul (c := 1) hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg0 x)]; exact hg1 x)
  simp_rw [rounds_integral (fun i => y i _) m g, ← integral_const_mul]
  rw [← integral_finsetSum _ fun f _ => (hint2 f).const_mul _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [mix]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- Comparison of two mixtures. -/
theorem compare_gen (m : ℕ) (p q y : Fin d → J → ℝ) (c : Fin d → ℝ) (hc : ∀ i, 0 < c i)
    (hlow : ∀ i s, c i ≤ mix m (q i) (y i) s) (hp : ∀ i, ∑ a, p i a = 1)
    (hq : ∀ i, ∑ a, q i a = 1)
    (hv : ∏ i, (1 + (c i)⁻¹ * ∑ a, ∑ b, (p i a - q i a) * (p i b - q i b) *
      Real.exp (m * y i a * y i b)) ≤ 5 / 4)
    (g : (Fin m → Fin d → ℝ) → ℝ)
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∑ f : Fin d → J, (∏ i, p i (f i)) * ∫ x, g x ∂(rounds (fun i => y i (f i)) m) ≤
    ∑ f : Fin d → J, (∏ i, q i (f i)) * ∫ x, g x ∂(rounds (fun i => y i (f i)) m) + 1 / 2 := by
  rw [mix_expand m p y g hg hg0 hg1, mix_expand m q y g hg hg0 hg1]
  have hS := sum_mp d m
  -- transfer of product integrals
  have key : ∀ F : Fin d → ℝ → ℝ, (∀ i, Integrable (F i) (gaussianReal 0 m)) →
      Integrable (fun x : Fin m → Fin d → ℝ => ∏ i, F i (∑ k, x k i)) (rounds 0 m) ∧
      ∫ x : Fin m → Fin d → ℝ, ∏ i, F i (∑ k, x k i) ∂(rounds 0 m) =
        ∏ i, ∫ s, F i s ∂(gaussianReal 0 m) := by
    intro F hF
    have h1 : Integrable (fun s : Fin d → ℝ => ∏ i, F i (s i))
        (Measure.pi fun _ : Fin d => gaussianReal 0 m) := Integrable.fintype_prod_dep hF
    refine ⟨hS.integrable_comp_of_integrable h1, ?_⟩
    rw [← integral_fintype_prod_eq_prod, ← hS.map_eq,
      integral_map hS.measurable.aemeasurable (by rw [hS.map_eq]; exact h1.aestronglyMeasurable)]
  have hA := key (fun i => mix m (p i) (y i)) fun i => by simpa using mix_int (m : NNReal) (p i) (y i)
  have hB := key (fun i => mix m (q i) (y i)) fun i => by simpa using mix_int (m : NNReal) (q i) (y i)
  have hr := fun i => ratio_int (m : NNReal) (p i) (q i) (y i) (c i) (hc i)
    (by simpa using hlow i) (hp i) (hq i)
  simp only [NNReal.coe_natCast] at hr
  have hR := key (fun i s => mix m (p i) (y i) s ^ 2 / mix m (q i) (y i) s) fun i => (hr i).1
  have hA1 : ∫ x : Fin m → Fin d → ℝ, ∏ i, mix m (p i) (y i) (∑ k, x k i) ∂(rounds 0 m) = 1 := by
    rw [hA.2]
    refine Finset.prod_eq_one fun i _ => ?_
    have := mix_integral (m : NNReal) (p i) (y i)
    rw [hp i] at this; simpa using this
  have hB1 : ∫ x : Fin m → Fin d → ℝ, ∏ i, mix m (q i) (y i) (∑ k, x k i) ∂(rounds 0 m) = 1 := by
    rw [hB.2]
    refine Finset.prod_eq_one fun i _ => ?_
    have := mix_integral (m : NNReal) (q i) (y i)
    rw [hq i] at this; simpa using this
  have hR1 : ∫ x : Fin m → Fin d → ℝ, ∏ i, (mix m (p i) (y i) (∑ k, x k i) ^ 2 /
      mix m (q i) (y i) (∑ k, x k i)) ∂(rounds 0 m) ≤ 5 / 4 := by
    rw [hR.2]
    refine le_trans (Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun s =>
      div_nonneg (sq_nonneg _) ((hc i).trans_le (hlow i s)).le) fun i _ => (hr i).2) hv
  have hgA : Integrable (fun x : Fin m → Fin d → ℝ => g x * ∏ i, mix m (p i) (y i) (∑ k, x k i))
      (rounds 0 m) := hA.1.bdd_mul (c := 1) hg.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hg0 x)]; exact hg1 x)
  have hgB : Integrable (fun x : Fin m → Fin d → ℝ => g x * ∏ i, mix m (q i) (y i) (∑ k, x k i))
      (rounds 0 m) := hB.1.bdd_mul (c := 1) hg.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hg0 x)]; exact hg1 x)
  have hpt : ∀ x : Fin m → Fin d → ℝ, g x * ∏ i, mix m (p i) (y i) (∑ k, x k i) ≤
      g x * ∏ i, mix m (q i) (y i) (∑ k, x k i) +
      (∏ i, (mix m (p i) (y i) (∑ k, x k i) ^ 2 / mix m (q i) (y i) (∑ k, x k i))
        - 2 * ∏ i, mix m (p i) (y i) (∑ k, x k i) +
        5 / 4 * ∏ i, mix m (q i) (y i) (∑ k, x k i)) := by
    intro x
    rw [Finset.prod_div_distrib, Finset.prod_pow]
    set A := ∏ i, mix m (p i) (y i) (∑ k, x k i)
    set B := ∏ i, mix m (q i) (y i) (∑ k, x k i) with hBdef
    have hB0 : 0 < B := Finset.prod_pos fun i _ => (hc i).trans_le (hlow i _)
    have h1 : A ^ 2 / B - 2 * A + 5 / 4 * B = ((A - B) ^ 2 + B ^ 2 / 4) / B := by
      field_simp; ring
    rw [h1]
    have h2 : g x * (A - B) ≤ ((A - B) ^ 2 + B ^ 2 / 4) / B := by
      rw [le_div_iff₀ hB0]
      nlinarith [sq_nonneg (A - B - g x * B / 2), hg0 x, hg1 x, sq_nonneg B,
        mul_nonneg (mul_nonneg (hg0 x) (sub_nonneg.2 (hg1 x))) (sq_nonneg B),
        mul_nonneg (sub_nonneg.2 (hg1 x)) (sq_nonneg B)]
    linarith
  have hI2 := (hR.1.sub (hA.1.const_mul 2)).add (hB.1.const_mul (5 / 4))
  refine (integral_mono hgA (hgB.add hI2) hpt).trans ?_
  have e1 := integral_add hgB hI2
  have e2 := integral_add (hR.1.sub (hA.1.const_mul 2)) (hB.1.const_mul (5 / 4))
  have e3 := integral_sub hR.1 (hA.1.const_mul 2)
  rw [integral_const_mul, hA1] at e3
  rw [integral_const_mul, hB1] at e2
  simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3 ⊢
  linarith

end compare

/-! ### The averages and the chance of the right signs -/

/-- standard normal vector -/
def stdG (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance stdG_prob (d : ℕ) : IsProbabilityMeasure (stdG d) := by unfold stdG; infer_instance

theorem average_meas {n d : ℕ} : Measurable (fun (x : Fin n → Fin d → ℝ) i => average x i) := by
  unfold average; fun_prop

theorem avg_std {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    MeasurePreserving (fun (x : Fin n → Fin d → ℝ) i => √n * (average x i - μ i))
      (rounds μ n) (stdG d) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn0.le
  have hm : Measurable (fun (x : Fin n → Fin d → ℝ) i => √n * (average x i - μ i)) := by
    unfold average; fun_prop
  refine ⟨hm, ?_⟩
  have e : (fun (x : Fin n → Fin d → ℝ) i => √n * (average x i - μ i)) =
      (fun (s : Fin d → ℝ) i => (s i - n * μ i) / √n) ∘ (fun x i => ∑ k, x k i) := by
    ext x i
    simp only [average, Function.comp]
    rw [eq_div_iff hs.ne']
    calc √(n : ℝ) * ((∑ k, x k i) / n - μ i) * √(n : ℝ)
        = (√(n : ℝ) * √(n : ℝ)) * ((∑ k, x k i) / n - μ i) := by ring
      _ = _ := by rw [hss]; field_simp
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), rounds, sum_law,
    Measure.pi_map_pi (f := fun i (y : ℝ) => (y - n * μ i) / √n) (fun i => by fun_prop)]
  unfold stdG
  congr 1
  ext1 i
  have e2 : (fun (y : ℝ) => (y - n * μ i) / √n) = (fun y => y / √n) ∘ (fun y => y - n * μ i) := rfl
  rw [e2, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const,
    gaussianReal_map_div_const]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hn0.le, hn0.ne']

/-- transfer of an event about the averages to a standard normal vector -/
theorem avg_event {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) (hn : 1 ≤ n) (A : Set (Fin d → ℝ))
    (hA : MeasurableSet A) :
    (rounds μ n).real {x | (fun i => average x i) ∈ A} =
      (stdG d).real {g | (fun i => μ i + g i / √n) ∈ A} := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have h := avg_std μ n hn
  have hA' : MeasurableSet {g : Fin d → ℝ | (fun i => μ i + g i / √n) ∈ A} :=
    (show Measurable (fun (g : Fin d → ℝ) i => μ i + g i / √n) by fun_prop) hA
  rw [← h.measureReal_preimage hA'.nullMeasurableSet]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have : (fun i => μ i + √n * (average x i - μ i) / √n) = fun i => average x i := by
    ext i; field_simp; ring
  rw [this]

theorem sign_coord (a : ℝ) (ha : a ≠ 0) (s : ℝ) (hs : 0 < s) :
    (gaussianReal 0 1).real {g | SignType.sign (a + g / s) = SignType.sign a} = Phi (s * |a|) := by
  rcases lt_or_gt_of_ne ha with h | h
  · have : {g | SignType.sign (a + g / s) = SignType.sign a} = Set.Iio (s * |a|) := by
      ext g
      rw [Set.mem_ofPred_eq, sign_neg h, sign_eq_neg_one_iff, abs_of_neg h, Set.mem_Iio]
      constructor
      · intro h1
        have : g / s < -a := by linarith
        rw [div_lt_iff₀ hs] at this; linarith
      · intro h1
        have : g / s < -a := by rw [div_lt_iff₀ hs]; linarith
        linarith
    rw [this, Phi]
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measureReal_congr Iio_ae_eq_Iic
  · have : {g | SignType.sign (a + g / s) = SignType.sign a} = Set.Ioi (-(s * |a|)) := by
      ext g
      rw [Set.mem_ofPred_eq, sign_pos h, sign_eq_one_iff, abs_of_pos h, Set.mem_Ioi]
      constructor
      · intro h1
        have : -a < g / s := by linarith
        rw [lt_div_iff₀ hs] at this; linarith
      · intro h1
        have : -a < g / s := by rw [lt_div_iff₀ hs]; linarith
        linarith
    rw [this, ← Phi_compl, Phi_neg]; ring

theorem signChance_eq {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    signChance μ n = ∏ i, Phi (√n * |μ i|) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hsm : ∀ i, MeasurableSet {y : ℝ | SignType.sign y = SignType.sign (μ i)} := fun i => by
    rcases lt_or_gt_of_ne (hμ i) with h | h
    · simp_rw [sign_neg h, sign_eq_neg_one_iff]; exact measurableSet_Iio
    · simp_rw [sign_pos h, sign_eq_one_iff]; exact measurableSet_Ioi
  have h := avg_event μ n hn (Set.univ.pi fun i => {y | SignType.sign y = SignType.sign (μ i)})
    (MeasurableSet.univ_pi hsm)
  have e1 : {x : Fin n → Fin d → ℝ | (fun i => average x i) ∈
      Set.univ.pi fun i => {y | SignType.sign y = SignType.sign (μ i)}} =
      {x | ∀ i, SignType.sign (average x i) = SignType.sign (μ i)} := by
    ext x; simp
  have e2 : {g : Fin d → ℝ | (fun i => μ i + g i / √n) ∈
      Set.univ.pi fun i => {y | SignType.sign y = SignType.sign (μ i)}} =
      Set.univ.pi fun i => {g | SignType.sign (μ i + g / √n) = SignType.sign (μ i)} := by
    ext x; simp
  rw [e1, e2] at h
  rw [signChance, h, stdG, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => sign_coord (μ i) (hμ i) _ hs

theorem needed_le (chance : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) (h : ∀ k, n ≤ k → 9 / 10 ≤ chance k) :
    needed chance ≤ n := Nat.sInf_le ⟨hn, h⟩

theorem needed_spec (chance : ℕ → ℝ) (h : ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ chance k) :
    1 ≤ needed chance ∧ ∀ k, needed chance ≤ k → 9 / 10 ≤ chance k := Nat.sInf_mem h

theorem Phi_tendsto : Tendsto Phi atTop (𝓝 1) := by
  have h1 : Tendsto (fun z : ℝ => Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    have : Tendsto (fun z : ℝ => z ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun z => ?_
    simp; ring
  have h2 : Tendsto (fun z : ℝ => 1 - Real.exp (-z ^ 2 / 2)) atTop (𝓝 1) := by
    simpa using h1.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
    (Eventually.of_forall Phi_le_one)
  filter_upwards [eventually_ge_atTop 0] with z hz
  linarith [tail_le z hz]

theorem sign_mono {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) :
    signChance μ n ≤ signChance μ k := by
  rw [signChance_eq μ hμ n hn, signChance_eq μ hμ k (hn.trans hk)]
  refine Finset.prod_le_prod₀ (fun i _ => Phi_nonneg _) fun i _ => Phi_strictMono.monotone ?_
  gcongr

theorem signs_needed_exists' {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) :
    ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ signChance μ k := by
  have h : Tendsto (fun n : ℕ => ∏ i, Phi (√n * |μ i|)) atTop (𝓝 (∏ _i : Fin d, 1)) := by
    refine tendsto_finsetProd _ fun i _ => Phi_tendsto.comp ?_
    exact (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (abs_pos.2 (hμ i))
  rw [Finset.prod_const_one] at h
  obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds (show (9 / 10 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  refine ⟨max n 1, le_max_right _ _, fun k hk => ?_⟩
  rw [signChance_eq μ hμ k ((le_max_right _ _).trans hk)]
  exact (hn k ((le_max_left _ _).trans hk)).le

theorem sneeded_le {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) (n : ℕ) (hn : 1 ≤ n)
    (h : 9 / 10 ≤ signChance μ n) : needed (signChance μ) ≤ n :=
  needed_le _ n hn fun _ hk => h.trans (sign_mono μ hμ hn hk)

theorem sneeded_spec {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) :
    1 ≤ needed (signChance μ) ∧ 9 / 10 ≤ signChance μ (needed (signChance μ)) :=
  let h := needed_spec _ (signs_needed_exists' μ hμ)
  ⟨h.1, h.2 _ le_rfl⟩

/-! ### Concavity, products and first-order sizes -/

theorem logPhi_concave : ConcaveOn ℝ (Set.Ici 0) (fun x => Real.log (Phi (√x))) := by
  have hd : ∀ x ∈ Set.Ioi (0:ℝ), HasDerivAt (fun x => Real.log (Phi (√x)))
      (dens (√x) * (1 / (2 * √x)) / Phi (√x)) x := by
    intro x hx
    exact ((Phi_deriv (√x)).comp x (Real.hasDerivAt_sqrt (ne_of_gt hx))).log (Phi_pos _).ne'
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
  · exact ((Phi_cont.comp Real.continuous_sqrt).log fun x => (Phi_pos _).ne').continuousOn
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hd x hx).deriv, (hd y hy).deriv]
    have hx0 : 0 < √x := Real.sqrt_pos.2 hx
    have hs : √x ≤ √y := Real.sqrt_le_sqrt hxy
    have h1 := dens_anti hx0.le hs
    have h2 : 1 / (2 * √y) ≤ 1 / (2 * √x) := by gcongr
    have h3 : Phi (√x) ≤ Phi (√y) := Phi_strictMono.monotone hs
    have h4 := dens_pos (√y)
    have h5 := Phi_pos (√x)
    have h6 := dens_pos (√x)
    gcongr

theorem prod_Phi_le {d : ℕ} (hd : 0 < d) (n : ℝ) (hn : 0 ≤ n) (a : Fin d → ℝ) :
    ∏ i, Phi (√n * |a i|) ≤ Phi (√(n * ((∑ i, a i ^ 2) / d))) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := logPhi_concave.le_map_sum (t := Finset.univ) (w := fun _ : Fin d => (1 / d : ℝ))
    (p := fun i => n * a i ^ 2) (fun i _ => by positivity)
    (by simp [hd0.ne']) (fun i _ => by simp only [Set.mem_Ici]; positivity)
  simp only [smul_eq_mul] at h
  have e : ∑ i, 1 / (d : ℝ) * (n * a i ^ 2) = n * ((∑ i, a i ^ 2) / d) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [e, ← Finset.mul_sum] at h
  have e2 : ∀ i, √n * |a i| = √(n * a i ^ 2) := fun i => by
    rw [Real.sqrt_mul hn, Real.sqrt_sq_eq_abs]
  rw [← Real.log_le_log_iff (Finset.prod_pos fun i _ => Phi_pos _) (pow_pos (Phi_pos _) _),
    Real.log_prod (fun i _ => (Phi_pos _).ne'), Real.log_pow]
  simp_rw [e2]
  rw [one_div, inv_mul_le_iff₀ hd0] at h
  exact h

theorem pow_Phi_le (z : ℝ) (d : ℕ) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 - w * (1 - Phi z)) ^ d ≤ Real.exp (-(d * (w * (1 - Phi z)))) := by
  have h0 : 0 ≤ 1 - w * (1 - Phi z) := by nlinarith [Phi_nonneg z, Phi_le_one z]
  calc (1 - w * (1 - Phi z)) ^ d ≤ (Real.exp (-(w * (1 - Phi z)))) ^ d := by
        apply pow_le_pow_left₀ h0
        have := Real.add_one_le_exp (-(w * (1 - Phi z))); linarith
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem pow_Phi_ge (z : ℝ) (d : ℕ) : 1 - d * (1 - Phi z) ≤ Phi z ^ d := by
  have := one_add_mul_le_pow (a := Phi z - 1) (by linarith [Phi_nonneg z]) d
  rw [add_sub_cancel] at this
  linarith

/-- first-order lower bound for the tail -/
theorem tail_big (θ' θ A K : ℝ) (h0 : 0 ≤ θ') (h : θ' < θ) : ∀ᶠ d : ℕ in atTop,
    ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ 2 * θ' * Real.log d + A → K ≤ (d : ℝ) ^ θ * (1 - Phi z) := by
  -- choose ε with ε θ' small
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * θ' ≤ (θ - θ') / 2 := by
    refine ⟨(θ - θ') / (2 * (θ' + 1)), by have := sub_pos.2 h; positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sub_pos.2 h]
  set c := (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + ε) * |A| + 1 / ε + 1) / 2) with hc
  have hc0 : 0 < c := by positivity
  clear_value c
  have hlog : Tendsto (fun d : ℕ => (θ - θ') / 2 * Real.log d) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by linarith)
  have hexp := Real.tendsto_exp_atTop.comp hlog
  filter_upwards [hexp.eventually_ge_atTop (K / c), eventually_ge_atTop 1] with d hK hd z hz hz2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have h1 := tail_ge_step z 1 hz one_pos
  rw [one_mul] at h1
  have h2 : (z + 1) ^ 2 ≤ (1 + ε) * z ^ 2 + 1 / ε + 1 := by
    have : 0 ≤ (ε * z - 1) ^ 2 / ε := by positivity
    have e : (ε * z - 1) ^ 2 / ε = ε * z ^ 2 - 2 * z + 1 / ε := by field_simp; ring
    nlinarith
  have h3 : (z + 1) ^ 2 ≤ 2 * (θ' + (θ - θ') / 2) * Real.log d + ((1 + ε) * |A| + 1 / ε + 1) := by
    have h4 : (1 + ε) * z ^ 2 ≤ (1 + ε) * (2 * θ' * Real.log d + |A|) := by
      gcongr; linarith [le_abs_self A]
    nlinarith [mul_le_mul_of_nonneg_right hε2 hL]
  have h5 : Real.exp (-((θ' + (θ - θ') / 2) * Real.log d)) * c ≤ dens (z + 1) := by
    unfold dens
    rw [hc, mul_left_comm, ← Real.exp_add]
    gcongr
    linarith
  rw [Real.rpow_def_of_pos hd0]
  simp only [Function.comp] at hK
  rw [div_le_iff₀ hc0] at hK
  calc K ≤ Real.exp ((θ - θ') / 2 * Real.log d) * c := hK
    _ = Real.exp (Real.log d * θ) * (Real.exp (-((θ' + (θ - θ') / 2) * Real.log d)) * c) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by gcongr; exact h5.trans h1

theorem Phi_pow_big (η : ℝ) (hη : 0 < η) : ∀ᶠ d : ℕ in atTop,
    ∀ z : ℝ, 0 ≤ z → 2 * (1 + η) * Real.log d ≤ z ^ 2 → 9 / 10 ≤ Phi z ^ d := by
  have hlog : Tendsto (fun d : ℕ => η * Real.log d) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hη
  have hexp := Real.tendsto_exp_atTop.comp hlog
  filter_upwards [hexp.eventually_ge_atTop 10, eventually_ge_atTop 1] with d hK hd z hz hz2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 := tail_le z hz
  have h2 : Real.exp (-z ^ 2 / 2) ≤ Real.exp (-((1 + η) * Real.log d)) := by
    gcongr; linarith
  have h3 : (d : ℝ) * Real.exp (-((1 + η) * Real.log d)) = (Real.exp (η * Real.log d))⁻¹ := by
    conv_lhs => rw [← Real.exp_log hd0]
    rw [Real.log_exp, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  have h4 : (Real.exp (η * Real.log d))⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hK
  have h5 := pow_Phi_ge z d
  have h6 : (d : ℝ) * (1 - Phi z) ≤ d * Real.exp (-((1 + η) * Real.log d)) := by
    gcongr; exact h1.trans h2
  linarith

theorem effects_ne {d : ℕ} {r B H : ℝ} (hr : 0 < r) {μ : Fin d → ℝ} (hμ : μ ∈ Effects d r B H)
    (i : Fin d) : μ i ≠ 0 := by
  have := (hμ.1 i).1
  intro h; rw [h, abs_zero] at this; linarith

theorem needed_upper (η : ℝ) (hη : 0 < η) : ∀ᶠ d : ℕ in atTop, ∀ μ : Fin d → ℝ, ∀ ρ : ℝ, 0 < ρ →
    (∀ i, ρ ≤ |μ i|) → ∀ n : ℕ, 1 ≤ n → 2 * (1 + η) * Real.log d ≤ n * ρ ^ 2 →
    needed (signChance μ) ≤ n := by
  filter_upwards [Phi_pow_big η hη] with d hd μ ρ hρ hμ n hn hnρ
  have hne : ∀ i, μ i ≠ 0 := fun i h => by have := hμ i; rw [h, abs_zero] at this; linarith
  apply sneeded_le μ hne n hn
  rw [signChance_eq μ hne n hn]
  have h1 := hd (√n * ρ) (by positivity) (by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hnρ)
  refine h1.trans ?_
  have : Phi (√n * ρ) ^ d = ∏ _i : Fin d, Phi (√n * ρ) := by simp
  rw [this]
  refine Finset.prod_le_prod₀ (fun i _ => Phi_nonneg _) fun i _ => Phi_strictMono.monotone ?_
  gcongr
  exact hμ i

theorem needed_lower (η : ℝ) (hη : 0 < η) (hη1 : η < 1) : ∀ᶠ d : ℕ in atTop, ∀ μ : Fin d → ℝ,
    (∀ i, μ i ≠ 0) →
    2 * (1 - η) * Real.log d ≤ needed (signChance μ) * ((∑ i, μ i ^ 2) / d) := by
  filter_upwards [tail_big (1 - η) 1 0 1 (by linarith) (by linarith), eventually_gt_atTop 0]
    with d hd hd0 μ hμ
  by_contra! hlt
  obtain ⟨h1, h2⟩ := sneeded_spec μ hμ
  rw [signChance_eq μ hμ _ h1] at h2
  set n := needed (signChance μ)
  have hM : 0 ≤ (n : ℝ) * ((∑ i, μ i ^ 2) / d) := by positivity
  have h3 := prod_Phi_le hd0 (n : ℝ) (by positivity) μ
  have h4 := hd _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hM, add_zero]; exact hlt.le)
  have h5 := pow_Phi_le (√((n : ℝ) * ((∑ i, μ i ^ 2) / d))) d 1 zero_le_one le_rfl
  rw [Real.rpow_one] at h4
  rw [one_mul, sub_sub_cancel] at h5
  have h6 : Real.exp (-(d * (1 - Phi (√((n : ℝ) * ((∑ i, μ i ^ 2) / d)))))) ≤ Real.exp (-1) := by
    gcongr
  have h7 : Real.exp (-1) < 9 / 10 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
  linarith

theorem effects_mean {d : ℕ} (hd : 0 < d) {r B H : ℝ} (hr : 0 < r) {μ : Fin d → ℝ}
    (hμ : μ ∈ Effects d r B H) : r ^ 2 ≤ (∑ i, μ i ^ 2) / d ∧ (∑ i, μ i ^ 2) / d ≤ (B * r) ^ 2 ∧
      ∀ j, (∑ i, μ i ^ 2) / d ≤ H ^ 2 * μ j ^ 2 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ∀ c : ℝ, ∑ _i : Fin d, c = c * d := fun c => by simp; ring
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [le_div_iff₀ hd0, ← e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (μ i)]
    have := (hμ.1 i).1
    gcongr
  · rw [div_le_iff₀ hd0, ← e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (μ i)]
    have := (hμ.1 i).2
    gcongr
  · rw [div_le_iff₀ hd0, ← e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (μ i), ← sq_abs (μ j), ← mul_pow]
    have := hμ.2 i j
    gcongr

theorem signs_needed_size' (B H : ℝ) (hB : 1 ≤ B) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ μ ∈ Effects d r B H,
      c₁ * (Real.log d / r ^ 2) ≤ needed (signChance μ) ∧
        (needed (signChance μ) : ℝ) ≤ c₂ * (Real.log d / r ^ 2) := by
  have hB0 : 0 < B := by linarith
  refine ⟨1 / B ^ 2, by positivity, 5, by norm_num, ?_⟩
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := (needed_upper 1 one_pos).and ((needed_lower (1/2) (by norm_num) (by norm_num)).and
    ((hlog.eventually_ge_atTop 1).and (eventually_gt_atTop 0)))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨d₀, fun d hd r hr hr1 μ hμ => ?_⟩
  obtain ⟨hU, hLo, hL, hd0⟩ := hd₀ d hd
  have hr2 : 0 < r ^ 2 := by positivity
  have hr21 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  have hLr : 1 ≤ Real.log d / r ^ 2 := by rw [le_div_iff₀ hr2]; linarith
  constructor
  · have h1 := hLo μ (effects_ne hr hμ)
    have h2 := (effects_mean hd0 hr hμ).2.1
    have h3 : Real.log d ≤ needed (signChance μ) * (B * r) ^ 2 := by
      calc Real.log d = 2 * (1 - 1 / 2) * Real.log d := by ring
        _ ≤ _ := h1
        _ ≤ _ := by gcongr
    calc 1 / B ^ 2 * (Real.log d / r ^ 2) = Real.log d / (B * r) ^ 2 := by field_simp
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact h3
  · have h1 := hU μ r hr (fun i => (hμ.1 i).1) ⌈4 * (Real.log d / r ^ 2)⌉₊
      (Nat.one_le_ceil_iff.2 (by linarith)) (by
        have h2 := Nat.le_ceil (4 * (Real.log d / r ^ 2))
        calc 2 * (1 + 1) * Real.log d = 4 * (Real.log d / r ^ 2) * r ^ 2 := by field_simp; ring
          _ ≤ _ := by gcongr)
    have h3 := Nat.ceil_lt_add_one (a := 4 * (Real.log d / r ^ 2)) (by linarith)
    have h4 : (needed (signChance μ) : ℝ) ≤ ⌈4 * (Real.log d / r ^ 2)⌉₊ := by exact_mod_cast h1
    linarith

/-! ### Forecast rules and the pilot statistic -/

/-- a rule that is a measurable function of the averages -/
theorem forecast_of {d m : ℕ} (C : ℝ) (chance : (Fin d → ℝ) → ℕ → ℝ) (S : Set (Fin d → ℝ))
    (f : (Fin d → ℝ) → ℕ) (hf : Measurable f)
    (h : ∀ μ ∈ S, 9 / 10 ≤ (rounds μ m).real {x | (fun i => average x i) ∈
      {a | needed (chance μ) ≤ f a ∧ (f a : ℝ) ≤ C * needed (chance μ)}}) :
    Forecastable C chance S m := by
  have hf' : Measurable fun x : Fin m → Fin d → ℝ => f fun i => average x i := hf.comp average_meas
  refine ⟨Kernel.deterministic _ hf', inferInstance, fun μ hμ => ?_⟩
  rw [Measure.deterministic_comp_eq_map hf', map_measureReal_apply hf' (MeasurableSet.of_discrete)]
  exact h μ hμ

theorem std_moments : (∀ p : ℕ, Integrable (fun y : ℝ => y ^ p) (gaussianReal 0 1)) ∧
    ∫ y, y ∂(gaussianReal 0 1) = 0 ∧ ∫ y, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
  refine ⟨fun p => ?_, integral_id_gaussianReal, ?_⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have h := memLp_id_gaussianReal (μ := 0) (v := 1) (p : NNReal)
      have h2 := h.integrable_norm_rpow (by simpa using hp.ne') (by simp)
      refine Integrable.mono' h2 (by fun_prop) (Eventually.of_forall fun y => ?_)
      simp
  · have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
    simpa using h

theorem eval_integral {d : ℕ} (i : Fin d) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ g, f (g i) ∂(stdG d) = ∫ y, f y ∂(gaussianReal 0 1) := by
  have h := measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i
  rw [← h.map_eq, integral_map (measurable_pi_apply i).aemeasurable hf.aestronglyMeasurable]
  rfl

/-- Chebyshev for a sum of centred functions of independent standard normals -/
theorem cheb {d : ℕ} (Y : Fin d → ℝ → ℝ) (hm : ∀ i, Measurable (Y i))
    (h2 : ∀ i, Integrable (fun y => Y i y ^ 2) (gaussianReal 0 1))
    (h0 : ∀ i, ∫ y, Y i y ∂(gaussianReal 0 1) = 0) (t : ℝ) (ht : 0 < t) :
    1 - (∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1)) / t ^ 2 ≤
      (stdG d).real {g | |∑ i, Y i (g i)| < t} := by
  have hL : ∀ i, MemLp (Y i) 2 (gaussianReal 0 1) := fun i =>
    (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).2 (h2 i)
  have hLe : ∀ i, MemLp (fun g : Fin d → ℝ => Y i (g i)) 2 (stdG d) := fun i =>
    (hL i).comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  have hLs : MemLp (∑ i, fun g : Fin d → ℝ => Y i (g i)) 2 (stdG d) :=
    memLp_finsetSum' _ fun i _ => hLe i
  have hmean : ∫ g, (∑ i, fun g : Fin d → ℝ => Y i (g i)) g ∂(stdG d) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hLe i).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun i _ => by rw [eval_integral i _ (hm i), h0 i]
  have hvar : Var[∑ i, fun g : Fin d → ℝ => Y i (g i); stdG d] =
      ∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1) := by
    unfold stdG
    rw [variance_sum_pi hL]
    exact Finset.sum_congr rfl fun i _ =>
      variance_of_integral_eq_zero (hm i).aemeasurable (h0 i)
  have hc := meas_ge_le_variance_div_sq hLs ht
  rw [hmean, hvar] at hc
  have hms : MeasurableSet {g : Fin d → ℝ | |∑ i, Y i (g i)| < t} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hcompl := probReal_compl_eq_one_sub (μ := stdG d) hms
  have hle : (stdG d).real {g : Fin d → ℝ | |∑ i, Y i (g i)| < t}ᶜ ≤
      (∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1)) / t ^ 2 := by
    have hnn : 0 ≤ (∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1)) / t ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun y => sq_nonneg _) (sq_nonneg _)
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hnn (le_trans (measure_mono fun g hg => ?_) hc)
    simpa using hg
  linarith

/-- the concentration of the pilot statistic -/
theorem stat_bound : ∃ V : ℝ, 0 < V ∧ ∀ d m : ℕ, 0 < d → 1 ≤ m → ∀ μ : Fin d → ℝ,
    ∀ M : ℝ, M = (∑ i, μ i ^ 2) / d → 0 < M → ∀ ε : ℝ, 0 < ε →
    1 - (8 / (m * M) + V / (m * M) ^ 2) / (d * ε ^ 2) ≤
      (rounds μ m).real {x | (fun i => average x i) ∈
        {a : Fin d → ℝ | |(∑ i, a i ^ 2) / d - 1 / m - M| < ε * M}} := by
  obtain ⟨hint, hm1, hm2⟩ := std_moments
  have hint4 : Integrable (fun y : ℝ => (y ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
    have : (fun y : ℝ => (y ^ 2 - 1) ^ 2) = fun y => y ^ 4 - 2 * y ^ 2 + 1 := by ext y; ring
    rw [this]
    exact ((hint 4).sub ((hint 2).const_mul 2)).add (integrable_const _)
  set W := ∫ y : ℝ, (y ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) with hW
  have hW0 : 0 ≤ W := integral_nonneg fun y => sq_nonneg _
  refine ⟨2 * W + 1, by linarith, fun d m hd hm μ M hM hM0 ε hε => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hss : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have hint1 : Integrable (fun y : ℝ => y) (gaussianReal 0 1) := by simpa using hint 1
  let Y : Fin d → ℝ → ℝ := fun i y => 2 * μ i / √m * y + 1 / m * (y ^ 2 - 1)
  have hYle : ∀ i y, Y i y ^ 2 ≤ 8 * μ i ^ 2 / m * y ^ 2 + 2 / m ^ 2 * (y ^ 2 - 1) ^ 2 := by
    intro i y
    have e : 8 * μ i ^ 2 / m * y ^ 2 = 2 * (2 * μ i / √m * y) ^ 2 := by
      rw [mul_pow, div_pow, hss]; ring
    have e2 : 2 / (m : ℝ) ^ 2 * (y ^ 2 - 1) ^ 2 = 2 * (1 / m * (y ^ 2 - 1)) ^ 2 := by
      rw [mul_pow, div_pow]; ring
    rw [e, e2]
    nlinarith [sq_nonneg (2 * μ i / √m * y - 1 / m * (y ^ 2 - 1))]
  have hIb : ∀ i, Integrable (fun y => 8 * μ i ^ 2 / m * y ^ 2 + 2 / m ^ 2 * (y ^ 2 - 1) ^ 2)
      (gaussianReal 0 1) := fun i => ((hint 2).const_mul _).add (hint4.const_mul _)
  have hYm : ∀ i, Measurable (Y i) := fun i => by fun_prop
  have hY2 : ∀ i, Integrable (fun y => Y i y ^ 2) (gaussianReal 0 1) := fun i =>
    (hIb i).mono' (by fun_prop) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hYle i y)
  have hY0 : ∀ i, ∫ y, Y i y ∂(gaussianReal 0 1) = 0 := fun i => by
    have h1 : Integrable (fun y : ℝ => y ^ 2 - 1) (gaussianReal 0 1) :=
      (hint 2).sub (integrable_const _)
    simp only [Y]
    rw [integral_add (hint1.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
      hm1, integral_sub (hint 2) (integrable_const _), hm2]
    simp
  have hsum : ∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1) ≤ 8 * (M * d) / m + 2 * W * d / m ^ 2 := by
    have h1 : ∀ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1) ≤ 8 * μ i ^ 2 / m + 2 / m ^ 2 * W := by
      intro i
      refine (integral_mono (hY2 i) (hIb i) (hYle i)).trans_eq ?_
      rw [integral_add ((hint 2).const_mul _) (hint4.const_mul _), integral_const_mul,
        integral_const_mul, hm2, mul_one]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
    have h2 : M * d = ∑ i, μ i ^ 2 := by rw [hM]; field_simp
    rw [h2, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div, ← Finset.mul_sum]
    simp; ring
  have hch := cheb Y hYm hY2 hY0 (ε * M * d) (by positivity)
  have hset : MeasurableSet {a : Fin d → ℝ | |(∑ i, a i ^ 2) / d - 1 / m - M| < ε * M} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [avg_event μ m hm _ hset]
  have hseteq : {g : Fin d → ℝ | (fun i => μ i + g i / √m) ∈
      {a : Fin d → ℝ | |(∑ i, a i ^ 2) / d - 1 / m - M| < ε * M}} =
      {g | |∑ i, Y i (g i)| < ε * M * d} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    have e : ∑ i, Y i (g i) = ((∑ i, (μ i + g i / √m) ^ 2) / d - 1 / m - M) * d := by
      have h2 : M * d = ∑ i, μ i ^ 2 := by rw [hM]; field_simp
      have h3 : ∀ i, (μ i + g i / √m) ^ 2 = μ i ^ 2 + Y i (g i) + 1 / m := by
        intro i
        simp only [Y]
        have : (g i / √m) ^ 2 = 1 / m * g i ^ 2 := by rw [div_pow, hss]; ring
        rw [add_sq, this]; ring
      have h4 : ∀ z : Fin d → ℝ, ∑ i, z i =
          ((∑ i, (μ i ^ 2 + z i + 1 / m)) / d - 1 / m - M) * d := by
        intro z
        have h5 : ∑ i, (μ i ^ 2 + z i + 1 / m) = M * d + ∑ i, z i + 1 / m * d := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h2, Finset.sum_const]
          simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [h5]; field_simp; ring
      rw [h4 fun i => Y i (g i)]
      simp_rw [h3]
    rw [e, abs_mul, abs_of_pos hd0]
    exact (mul_lt_mul_iff_left₀ hd0).symm
  rw [hseteq]
  refine le_trans ?_ hch
  have : (∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1)) / (ε * M * d) ^ 2 ≤
      (8 / (m * M) + (2 * W + 1) / (m * M) ^ 2) / (d * ε ^ 2) := by
    calc _ ≤ (8 * (M * d) / m + (2 * W + 1) * d / m ^ 2) / (ε * M * d) ^ 2 := by
          gcongr; refine hsum.trans ?_; gcongr; linarith
      _ = _ := by field_simp
  linarith

/-! ### below_line -/

theorem log_tendsto : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- the forecast that divides a constant by the unbiased estimate of the mean square -/
theorem ratio_forecast_meas {d : ℕ} (T s : ℝ) :
    Measurable (fun a : Fin d → ℝ => ⌈T / ((∑ i, a i ^ 2) / d - s)⌉₊) :=
  Nat.measurable_ceil.comp (by fun_prop)

theorem below_arith (C H B ε L M : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hgap : 0 < C * (1 - ε) ^ 2 - H ^ 2 * (1 + ε) ^ 2) (hM : 0 < M) (hMB : M ≤ B ^ 2)
    (hL : B ^ 2 / (2 * (C * (1 - ε) ^ 2 - H ^ 2 * (1 + ε) ^ 2)) ≤ L) :
    2 * (1 + ε) * L * (H ^ 2 * (1 + ε)) / ((1 - ε) * M) + 1 ≤ C * (2 * (1 - ε) * L / M) := by
  have h1ε : 0 < 1 - ε := by linarith
  have hp : 0 < (1 - ε) * M := mul_pos h1ε hM
  rw [div_le_iff₀ (by linarith)] at hL
  have e : C * (2 * (1 - ε) * L / M) = C * (2 * (1 - ε) * L) * (1 - ε) / ((1 - ε) * M) := by
    field_simp
  rw [e, div_add_one hp.ne']
  gcongr
  nlinarith

theorem below_line' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 < C) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (1 / (r ^ 2 * √d)) ≤ m → Forecastable C signChance (Effects d r B H) m := by
  obtain ⟨V, hV, hstat⟩ := stat_bound
  have hB0 : 0 < B := by linarith
  -- choose ε
  obtain ⟨ε, hε, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      H ^ 2 * (1 + ε) ^ 2 < C * (1 - ε) ^ 2 := by
    have hc : ContinuousAt (fun ε : ℝ => C * (1 - ε) ^ 2 - H ^ 2 * (1 + ε) ^ 2) 0 := by fun_prop
    have h0 : 0 < C * (1 - (0:ℝ)) ^ 2 - H ^ 2 * (1 + 0) ^ 2 := by simpa using hHC
    have h1 := (hc.eventually (lt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨ε, h5, h4, by linarith⟩
  set K : ℝ := 1 + (8 + V) * 10 / ε ^ 2 with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ (8 + V) * 10 / ε ^ 2 := by positivity
                         linarith
  have hKε : (8 / K + V / K ^ 2) / ε ^ 2 ≤ 1 / 10 := by
    have h1 : V / K ^ 2 ≤ V / K := by
      gcongr; nlinarith
    have h2 : (8 + V) * 10 / ε ^ 2 ≤ K := by linarith
    rw [div_le_iff₀ (by positivity)] at h2 ⊢
    have h3 : 8 / K + V / K = (8 + V) / K := by ring
    have h4 : (8 + V) / K ≤ 1 / 10 * ε ^ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  set gap := C * (1 - ε) ^ 2 - H ^ 2 * (1 + ε) ^ 2 with hgap
  have hgap0 : 0 < gap := by linarith
  have hev := (needed_upper ε hε).and ((needed_lower ε hε hε1).and
    ((log_tendsto.eventually_ge_atTop (B ^ 2 / (2 * gap) + 1)).and (eventually_gt_atTop 0)))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨K, d₀, fun d hd r hr hr1 m hKm hKm2 => ?_⟩
  obtain ⟨hU, hLo, hL, hd0⟩ := hd₀ d hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL0 : 0 < Real.log d := by
    have : 0 ≤ B ^ 2 / (2 * gap) := by positivity
    linarith
  have hm : 1 ≤ m := by exact_mod_cast hK1.trans hKm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set T := 2 * (1 + ε) * Real.log d * (H ^ 2 * (1 + ε)) with hT
  have hT0 : 0 < T := by positivity
  refine forecast_of C _ _ _ (ratio_forecast_meas T (1 / m)) fun μ hμ => ?_
  obtain ⟨hM1, hM2, hM3⟩ := effects_mean hd0 hr hμ
  set M := (∑ i, μ i ^ 2) / d with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0'
  -- the probability
  have hmM : K / √d ≤ m * M := by
    have h1 : K / √d = K * (1 / (r ^ 2 * √d)) * r ^ 2 := by field_simp
    rw [h1]; gcongr
  have hprob : (8 / (m * M) + V / (m * M) ^ 2) / (d * ε ^ 2) ≤ 1 / 10 := by
    refine le_trans ?_ hKε
    have hd1 : (1 : ℝ) ≤ √d := by
      rw [Real.one_le_sqrt]; exact_mod_cast hd0
    have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0'.le
    have hK0 : 0 < K := by linarith
    have gen : ∀ k s D : ℝ, 0 < k → 0 < s → s ^ 2 = D →
        (8 / (k / s) + V / (k / s) ^ 2) / (D * ε ^ 2) =
          (8 / k * (1 / s) + V / k ^ 2) / ε ^ 2 := by
      intro k s D hk hs h; rw [← h]; field_simp
    calc _ ≤ (8 / (K / √d) + V / (K / √d) ^ 2) / (d * ε ^ 2) := by gcongr
      _ = (8 / K * (1 / √d) + V / K ^ 2) / ε ^ 2 := gen _ _ _ hK0 hsd hss
      _ ≤ (8 / K * 1 + V / K ^ 2) / ε ^ 2 := by
          gcongr
          rw [div_le_one hsd]; exact hd1
      _ = _ := by rw [mul_one]
  have h9 := hstat d m hd0 hm μ M hM hM0 ε hε
  refine le_trans (by linarith) (h9.trans (measureReal_mono ?_))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  set U := (∑ i, average x i ^ 2) / d - 1 / m
  rw [abs_lt] at hx
  have hU1 : U ≤ (1 + ε) * M := by linarith [hx.2]
  have hU2 : (1 - ε) * M ≤ U := by linarith [hx.1]
  have hU0 : 0 < U := lt_of_lt_of_le (mul_pos (by linarith) hM0) hU2
  constructor
  · -- at least the needed size
    apply hU μ (√(M / H ^ 2)) (Real.sqrt_pos.2 (by positivity))
    · intro i
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ (by positivity)]
      linarith [hM3 i]
    · exact Nat.one_le_ceil_iff.2 (by positivity)
    · rw [Real.sq_sqrt (by positivity)]
      have h1 : T / ((1 + ε) * M) ≤ ⌈T / U⌉₊ := le_trans (by gcongr) (Nat.le_ceil _)
      calc 2 * (1 + ε) * Real.log d = T / ((1 + ε) * M) * (M / H ^ 2) := by
            rw [hT]; field_simp
        _ ≤ _ := by gcongr
  · have h1 := (Nat.ceil_lt_add_one (a := T / U) (by positivity)).le
    have h2 : T / U ≤ T / ((1 - ε) * M) := by
      have : 0 < (1 - ε) * M := mul_pos (by linarith) hM0
      gcongr
    have h3 := hLo μ (effects_ne hr hμ)
    have h4 : 2 * (1 - ε) * Real.log d / M ≤ needed (signChance μ) := by
      rw [div_le_iff₀ hM0]; exact h3
    have h5 : M ≤ B ^ 2 := by
      refine hM2.trans ?_
      rw [mul_pow]
      have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
      nlinarith [sq_nonneg B]
    have h6 : T / ((1 - ε) * M) + 1 ≤ C * (2 * (1 - ε) * Real.log d / M) :=
      below_arith C H B ε (Real.log d) M hε hε1 hgap0 hM0 h5 (by linarith)
    calc (⌈T / U⌉₊ : ℝ) ≤ C * (2 * (1 - ε) * Real.log d / M) := by linarith
      _ ≤ _ := by gcongr

/-! ### The general lower bound -/

/-- signed value -/
def sg (s : Bool) (x : ℝ) : ℝ := if s then x else -x

theorem abs_sg (s : Bool) (x : ℝ) : |sg s x| = |x| := by cases s <;> simp [sg]

/-- the quadratic form that measures the distance of two symmetric laws -/
def coshForm {ι : Type*} [Fintype ι] (m : ℝ) (w x : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, w a * w b * Real.cosh (m * x a * x b)

theorem sum_sg {ι : Type*} [Fintype ι] (F : ι → Bool → ℝ) :
    ∑ a : ι × Bool, F a.1 a.2 = ∑ a, (F a true + F a false) := by
  rw [Fintype.sum_prod_type]; simp

theorem coshForm_eq {ι : Type*} [Fintype ι] (m : ℝ) (w x : ι → ℝ) :
    ∑ a : ι × Bool, ∑ b : ι × Bool, (w a.1 / 2) * (w b.1 / 2) *
      Real.exp (m * sg a.2 (x a.1) * sg b.2 (x b.1)) = coshForm m w x := by
  unfold coshForm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool, Real.cosh_eq]
  simp only [sg, ite_true, Bool.false_eq_true, ite_false]
  have e1 : m * -x a * -x b = m * x a * x b := by ring
  have e2 : m * x a * -x b = -(m * x a * x b) := by ring
  have e3 : m * -x a * x b = -(m * x a * x b) := by ring
  rw [e1, e2, e3]; ring

theorem coshForm_nonneg {ι : Type*} [Fintype ι] (m : ℕ) (w x : ι → ℝ) : 0 ≤ coshForm m w x := by
  rw [← coshForm_eq]
  have h := mix_sq_integral (m : NNReal) (fun a : ι × Bool => w a.1 / 2) (fun a => sg a.2 (x a.1))
  rw [NNReal.coe_natCast] at h
  rw [← h]
  exact integral_nonneg fun s => sq_nonneg _

theorem mix_sg_low {ι : Type*} [Fintype ι] (m : ℕ) (q x : ι → ℝ) (β : ℝ) (hq0 : ∀ a, 0 ≤ q a)
    (hq : ∑ a, q a = 1) (hx : ∀ a, q a ≠ 0 → |x a| ≤ β) (s : ℝ) :
    Real.exp (-(m * β ^ 2 / 2)) ≤
      mix m (fun a : ι × Bool => q a.1 / 2) (fun a => sg a.2 (x a.1)) s := by
  unfold mix
  rw [sum_sg (fun a b => q a / 2 * ell m (sg b (x a)) s)]
  calc Real.exp (-(m * β ^ 2 / 2)) = ∑ a, q a * Real.exp (-(m * β ^ 2 / 2)) := by
        rw [← Finset.sum_mul, hq, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun a _ => ?_
        have e : q a / 2 * ell m (sg true (x a)) s + q a / 2 * ell m (sg false (x a)) s =
            q a * (Real.exp (-(m * x a ^ 2 / 2)) * Real.cosh (x a * s)) := by
          have h1 : ell m (sg true (x a)) s = Real.exp (-(m * x a ^ 2 / 2)) * Real.exp (x a * s) := by
            rw [← Real.exp_add]; simp only [ell, sg, ite_true]; congr 1; ring
          have h2 : ell m (sg false (x a)) s =
              Real.exp (-(m * x a ^ 2 / 2)) * Real.exp (-(x a * s)) := by
            rw [← Real.exp_add]; simp only [ell, sg, Bool.false_eq_true, ite_false]; congr 1; ring
          rw [h1, h2, Real.cosh_eq]; ring
        rw [e]
        by_cases h0 : q a = 0
        · simp [h0]
        have h3 : Real.exp (-(m * β ^ 2 / 2)) ≤ Real.exp (-(m * x a ^ 2 / 2)) := by
          have : x a ^ 2 ≤ β ^ 2 := by rw [← sq_abs (x a)]; have := hx a h0; gcongr
          gcongr
        have h4 := Real.one_le_cosh (x a * s)
        have h5 := Real.exp_pos (-(m * x a ^ 2 / 2))
        exact mul_le_mul_of_nonneg_left (h3.trans (le_mul_of_one_le_right h5.le h4)) (hq0 a)

theorem bind_real {d m : ℕ} (μ : Fin d → ℝ) (κ : Kernel (Fin m → Fin d → ℝ) ℕ) [IsMarkovKernel κ]
    (A : Set ℕ) : ((rounds μ m).bind κ).real A = ∫ x, (κ x).real A ∂(rounds μ m) := by
  rw [measureReal_def, Measure.bind_apply MeasurableSet.of_discrete κ.measurable.aemeasurable]
  simp only [measureReal_def]
  rw [integral_toReal (κ.measurable_coe MeasurableSet.of_discrete).aemeasurable
    (Eventually.of_forall fun x => measure_lt_top _ _)]

/-- The general lower bound: two product mixtures of truths, one with needed size at most `N₀`,
the other mostly with needed size above `C * N₀`, must be far apart. -/
theorem lower_master {d m : ℕ} {ι : Type*} [Fintype ι] (C : ℝ) (hC : 0 ≤ C)
    (chance : (Fin d → ℝ) → ℕ → ℝ) (S : Set (Fin d → ℝ)) (hF : Forecastable C chance S m)
    (x p q : Fin d → ι → ℝ) (β : Fin d → ℝ) (N₀ : ℕ)
    (hp0 : ∀ i a, 0 ≤ p i a) (hq0 : ∀ i a, 0 ≤ q i a)
    (hp : ∀ i, ∑ a, p i a = 1) (hq : ∀ i, ∑ a, q i a = 1)
    (hx : ∀ i a, q i a ≠ 0 → |x i a| ≤ β i)
    (hSp : ∀ f : Fin d → ι × Bool, (∀ i, p i (f i).1 ≠ 0) →
      (fun i => sg (f i).2 (x i (f i).1)) ∈ S ∧
      needed (chance fun i => sg (f i).2 (x i (f i).1)) ≤ N₀)
    (hSq : ∀ f : Fin d → ι × Bool, (∀ i, q i (f i).1 ≠ 0) →
      (fun i => sg (f i).2 (x i (f i).1)) ∈ S)
    (hY : ∑ f : Fin d → ι × Bool, (∏ i, q i (f i).1 / 2) *
      (if (needed (chance fun i => sg (f i).2 (x i (f i).1)) : ℝ) ≤ C * N₀ then 1 else 0) ≤ 1 / 5) :
    1 / 5 < ∑ i, Real.exp (m * β i ^ 2 / 2) * coshForm m (fun a => p i a - q i a) (x i) := by
  classical
  by_contra! hv
  obtain ⟨κ, hκ, hrel⟩ := hF
  set A : Set ℕ := {b | (b : ℝ) ≤ C * N₀} with hA
  set g : (Fin m → Fin d → ℝ) → ℝ := fun z => (κ z).real A with hg
  have hgm : Measurable g := (κ.measurable_coe MeasurableSet.of_discrete).ennreal_toReal
  have hhalf : ∀ w : Fin d → ι → ℝ, (∀ i, ∑ a, w i a = 1) → ∀ i,
      ∑ a : ι × Bool, w i a.1 / 2 = 1 := fun w hw i => by
    rw [sum_sg (fun a _ => w i a / 2)]; simp only [add_halves]; exact hw i
  have hcmp := compare_gen m (fun i (a : ι × Bool) => p i a.1 / 2) (fun i a => q i a.1 / 2)
    (fun i a => sg a.2 (x i a.1)) (fun i => Real.exp (-(m * β i ^ 2 / 2)))
    (fun i => Real.exp_pos _) (fun i s => mix_sg_low m (q i) (x i) (β i) (hq0 i) (hq i) (hx i) s)
    (hhalf p hp) (hhalf q hq) (by
      have e : ∀ i, 1 + (Real.exp (-(m * β i ^ 2 / 2)))⁻¹ * ∑ a : ι × Bool, ∑ b : ι × Bool,
          (p i a.1 / 2 - q i a.1 / 2) * (p i b.1 / 2 - q i b.1 / 2) *
          Real.exp (m * sg a.2 (x i a.1) * sg b.2 (x i b.1)) =
          1 + Real.exp (m * β i ^ 2 / 2) * coshForm m (fun a => p i a - q i a) (x i) := by
        intro i
        rw [← Real.exp_neg, neg_neg, ← coshForm_eq]
        simp only [sub_div]
      simp_rw [e]
      calc _ ≤ ∏ i, Real.exp (Real.exp (m * β i ^ 2 / 2) *
              coshForm m (fun a => p i a - q i a) (x i)) := by
            refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
            · have := coshForm_nonneg m (fun a => p i a - q i a) (x i); positivity
            · rw [add_comm]; exact Real.add_one_le_exp _
        _ ≤ Real.exp (1 / 5) := by rw [← Real.exp_sum]; gcongr
        _ ≤ 5 / 4 := by
            have h := Real.add_one_le_exp (-(1 / 5) : ℝ)
            rw [Real.exp_neg] at h
            have h2 := Real.exp_pos (1 / 5 : ℝ)
            have h3 := inv_anti₀ (by norm_num) h
            rw [inv_inv] at h3; norm_num at h3 ⊢; linarith)
    g hgm (fun z => measureReal_nonneg) (fun z => measureReal_le_one)
  have hsum1 : ∀ w : Fin d → ι → ℝ, (∀ i, ∑ a, w i a = 1) →
      ∑ f : Fin d → ι × Bool, ∏ i, w i (f i).1 / 2 = 1 := by
    intro w hw
    have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (ι × Bool)))
      (fun i a => w i a.1 / 2)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun i _ => hhalf w hw i
  have hprod0 : ∀ w : Fin d → ι → ℝ, ∀ f : Fin d → ι × Bool, ¬ (∀ i, w i (f i).1 ≠ 0) →
      ∏ i, w i (f i).1 / 2 = 0 := by
    intro w f h
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_div])
  -- the first mixture says yes
  have hX : 9 / 10 ≤ ∑ f : Fin d → ι × Bool, (∏ i, p i (f i).1 / 2) *
      ∫ z, g z ∂(rounds (fun i => sg (f i).2 (x i (f i).1)) m) := by
    calc (9 / 10 : ℝ) = ∑ f : Fin d → ι × Bool, (∏ i, p i (f i).1 / 2) * (9 / 10) := by
          rw [← Finset.sum_mul, hsum1 p hp, one_mul]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases h : ∀ i, p i (f i).1 ≠ 0
          · obtain ⟨h1, h2⟩ := hSp f h
            refine mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun i _ => div_nonneg (hp0 _ _) (by norm_num))
            rw [hg, ← bind_real]
            refine (hrel _ h1).trans (measureReal_mono ?_ (measure_ne_top _ _))
            rintro b ⟨-, hb⟩
            refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC)
            exact_mod_cast h2
          · rw [hprod0 p f h]; simp
  -- the second says no
  have hYs : ∑ f : Fin d → ι × Bool, (∏ i, q i (f i).1 / 2) *
      ∫ z, g z ∂(rounds (fun i => sg (f i).2 (x i (f i).1)) m) ≤ 1 / 10 + 1 / 5 := by
    calc _ ≤ ∑ f : Fin d → ι × Bool, ((∏ i, q i (f i).1 / 2) * (1 / 10) + (∏ i, q i (f i).1 / 2) *
          (if (needed (chance fun i => sg (f i).2 (x i (f i).1)) : ℝ) ≤ C * N₀ then 1 else 0)) := by
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases h : ∀ i, q i (f i).1 ≠ 0
          · have h1 := hSq f h
            rw [← mul_add]
            refine mul_le_mul_of_nonneg_left ?_
              (Finset.prod_nonneg fun i _ => div_nonneg (hq0 _ _) (by norm_num))
            rw [hg, ← bind_real]
            split_ifs with h2
            · refine measureReal_le_one.trans (by norm_num)
            · rw [add_zero]
              have h3 := hrel _ h1
              have h4 := probReal_compl_eq_one_sub
                (μ := (rounds (fun i => sg (f i).2 (x i (f i).1)) m).bind κ)
                (s := A) MeasurableSet.of_discrete
              have h5 : ((rounds (fun i => sg (f i).2 (x i (f i).1)) m).bind κ).real
                  {b | needed (chance fun i => sg (f i).2 (x i (f i).1)) ≤ b ∧
                    (b : ℝ) ≤ C * needed (chance fun i => sg (f i).2 (x i (f i).1))} ≤
                  ((rounds (fun i => sg (f i).2 (x i (f i).1)) m).bind κ).real Aᶜ := by
                refine measureReal_mono ?_ (measure_ne_top _ _)
                rintro b ⟨hb, -⟩ hb2
                have hb' : (needed (chance fun i => sg (f i).2 (x i (f i).1)) : ℝ) ≤ b := by
                  exact_mod_cast hb
                exact h2 (hb'.trans hb2)
              linarith
          · rw [hprod0 q f h]; simp
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1 q hq, one_mul]
          linarith
  linarith

/-- The lower bound for the sign study, the same law in every coordinate. -/
theorem lower_signs {d m : ℕ} {ι : Type*} [Fintype ι] (C : ℝ) (hC : 1 < C)
    (S : Set (Fin d → ℝ)) (hF : Forecastable C signChance S m)
    (x p q : ι → ℝ) (β : ℝ) (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (hx0 : ∀ a, 0 < x a) (hx : ∀ a, x a ≤ β)
    (hp0 : ∀ a, 0 ≤ p a) (hq0 : ∀ a, 0 ≤ q a) (hp : ∑ a, p a = 1) (hq : ∑ a, q a = 1)
    (hSp : ∀ μ : Fin d → ℝ, (∀ i, ∃ a, p a ≠ 0 ∧ |μ i| = x a) →
      μ ∈ S ∧ needed (signChance μ) ≤ N₀)
    (hSq : ∀ μ : Fin d → ℝ, (∀ i, ∃ a, q a ≠ 0 ∧ |μ i| = x a) → μ ∈ S)
    (a₀ : ι) (htail : 2 ≤ d * (q a₀ * (1 - Phi (√(⌊C * N₀⌋₊ : ℕ) * x a₀)))) :
    1 / 5 < d * (Real.exp (m * β ^ 2 / 2) * coshForm m (fun a => p a - q a) x) := by
  classical
  have habs : ∀ (s : Bool) a, |sg s (x a)| = x a := fun s a => by rw [abs_sg, abs_of_pos (hx0 a)]
  have hN0' : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
  set n₁ := ⌊C * N₀⌋₊ with hn₁
  have hn1 : 1 ≤ n₁ := Nat.one_le_floor_iff _ |>.2 (by nlinarith)
  have hmain := lower_master C (by linarith) signChance S hF (fun _ => x) (fun _ => p) (fun _ => q)
    (fun _ => β) N₀ (fun _ => hp0) (fun _ => hq0) (fun _ => hp) (fun _ => hq)
    (fun _ a _ => by rw [abs_of_pos (hx0 a)]; exact hx a)
    (fun f hf => hSp _ fun i => ⟨(f i).1, hf i, habs _ _⟩)
    (fun f hf => hSq _ fun i => ⟨(f i).1, hf i, habs _ _⟩) ?_
  · simpa using hmain
  -- Markov
  have hle : ∀ f : Fin d → ι × Bool,
      (if (needed (signChance fun i => sg (f i).2 (x (f i).1)) : ℝ) ≤ C * N₀ then (1 : ℝ) else 0) ≤
      10 / 9 * ∏ i, Phi (√n₁ * x (f i).1) := by
    intro f
    have hne : ∀ i, sg (f i).2 (x (f i).1) ≠ 0 := fun i h => by
      have := habs (f i).2 (f i).1
      rw [h, abs_zero] at this; exact absurd this (hx0 _).ne
    split_ifs with h
    · have h1 : needed (signChance fun i => sg (f i).2 (x (f i).1)) ≤ n₁ := Nat.le_floor h
      have h2 := (needed_spec _ (signs_needed_exists' _ hne)).2 _ h1
      rw [signChance_eq _ hne _ hn1] at h2
      simp only [habs] at h2
      linarith
    · exact mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ => Phi_nonneg _)
  calc _ ≤ ∑ f : Fin d → ι × Bool, (∏ i, q (f i).1 / 2) * (10 / 9 * ∏ i, Phi (√n₁ * x (f i).1)) := by
        refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hle f)
          (Finset.prod_nonneg fun i _ => div_nonneg (hq0 _) (by norm_num))
    _ = 10 / 9 * ∑ f : Fin d → ι × Bool, ∏ i, (q (f i).1 / 2 * Phi (√n₁ * x (f i).1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.prod_mul_distrib]; ring
    _ = 10 / 9 * (∑ a, q a * Phi (√n₁ * x a)) ^ d := by
        have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (ι × Bool)))
          (fun _ a => q a.1 / 2 * Phi (√n₁ * x a.1))
        rw [Fintype.piFinset_univ] at h
        rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sum_sg (fun a _ => q a / 2 * Phi (√n₁ * x a))]
        congr 2
        exact Finset.sum_congr rfl fun a _ => by ring
    _ ≤ 10 / 9 * (1 - q a₀ * (1 - Phi (√n₁ * x a₀))) ^ d := by
        have h0 : 0 ≤ ∑ a, q a * Phi (√n₁ * x a) :=
          Finset.sum_nonneg fun a _ => mul_nonneg (hq0 a) (Phi_nonneg _)
        have h1 : ∑ a, q a * Phi (√n₁ * x a) ≤ 1 - q a₀ * (1 - Phi (√n₁ * x a₀)) := by
          have h2 : q a₀ * (1 - Phi (√n₁ * x a₀)) ≤ ∑ a, q a * (1 - Phi (√n₁ * x a)) :=
            Finset.single_le_sum (f := fun a => q a * (1 - Phi (√n₁ * x a)))
              (fun a _ => mul_nonneg (hq0 a) (sub_nonneg.2 (Phi_le_one _))) (Finset.mem_univ a₀)
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hq] at h2
          linarith
        gcongr
    _ ≤ 10 / 9 * Real.exp (-2) := by
        have h1 : q a₀ ≤ 1 := by
          rw [← hq]; exact Finset.single_le_sum (fun a _ => hq0 a) (Finset.mem_univ a₀)
        have h2 := pow_Phi_le (√n₁ * x a₀) d (q a₀) (hq0 a₀) h1
        have h3 : Real.exp (-(d * (q a₀ * (1 - Phi (√n₁ * x a₀))))) ≤ Real.exp (-2) := by gcongr
        linarith
    _ ≤ 1 / 5 := by
        have h1 : (6 : ℝ) ≤ Real.exp 2 := by
          have h2 := Real.add_one_le_exp (1 : ℝ)
          have h3 := Real.quadratic_le_exp_of_nonneg (x := 1) (by norm_num)
          have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h4]; nlinarith
        rw [Real.exp_neg]
        have h5 := inv_anti₀ (by norm_num) h1
        linarith

/-! ### Moment matching and bounds for `coshForm` -/

theorem erase_prod (k i : ℕ) (hi : i ≤ k) :
    ∏ j ∈ Finset.range (k + 1), (if j = i then (1 : ℝ) else |(i : ℝ) - j|) =
      i.factorial * (k - i).factorial := by
  induction k, hi using Nat.le_induction with
  | base =>
    have e : (i.factorial : ℝ) = ∏ j ∈ Finset.range i, ((i - 1 - j + 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_prod, Finset.prod_range_reflect (fun x => x + 1) i,
        Finset.prod_range_add_one_eq_factorial]
    rw [Finset.prod_range_succ, ite_eq_left rfl, mul_one, Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one, e]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [ite_eq_right hj'.ne]
    have : i - 1 - j + 1 = i - j := by omega
    rw [this, Nat.cast_sub hj'.le, abs_of_nonneg]
    rw [sub_nonneg]; exact_mod_cast hj'.le
  | succ k hk ih =>
    rw [Finset.prod_range_succ, ih, ite_eq_right (by omega), Nat.succ_sub hk, Nat.factorial_succ]
    have h : |(i : ℝ) - ((k + 1 : ℕ) : ℝ)| = ((k - i + 1 : ℕ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg]
      · push_cast [Nat.cast_sub hk]; ring
      · rw [sub_nonneg]; exact_mod_cast (by omega : i ≤ k + 1)
    rw [h]; push_cast; ring

/-- Weights on points of `[b, H]` that extrapolate all polynomials of degree at most `k`
to the point 1, with exponentially bounded total mass. -/
theorem matching (b H : ℝ) (hb : 1 < b) (hbH : b < H) : ∃ L : ℝ, 2 ≤ L ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ x w : Fin (k + 1) → ℝ, (∀ i, b ≤ x i ∧ x i ≤ H) ∧ (∀ j ≤ k, ∑ i, w i * x i ^ j = 1) ∧
      ∑ i, |w i| ≤ L ^ k := by
  set A := (H - 1) / (H - b) with hA
  have hHb : 0 < H - b := by linarith
  have hA1 : 1 ≤ A := by rw [hA, le_div_iff₀ hHb]; linarith
  refine ⟨4 * A * Real.exp 1, ?_, fun k hk => ?_⟩
  · have := Real.add_one_le_exp (1 : ℝ); nlinarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  let x : Fin (k + 1) → ℝ := fun i => b + (H - b) * (i / k)
  have hxd : ∀ i j, x i - x j = (H - b) / k * ((i : ℝ) - j) := by
    intro i j; simp only [x]; field_simp; ring
  have hinj : Function.Injective x := by
    intro i j hij
    have h1 := hxd i j
    rw [hij, sub_self] at h1
    have h2 : (H - b) / k ≠ 0 := by positivity
    have h3 : ((i : ℕ) : ℝ) = (j : ℕ) := by
      have := (mul_eq_zero.1 h1.symm).resolve_left h2; linarith
    exact Fin.ext (by exact_mod_cast h3)
  have hxr : ∀ i, b ≤ x i ∧ x i ≤ H := by
    intro i
    have h1 : ((i : ℕ) : ℝ) / k ≤ 1 := by
      rw [div_le_one hk0]; exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h2 : 0 ≤ ((i : ℕ) : ℝ) / k := by positivity
    constructor
    · simp only [x]; nlinarith
    · simp only [x]; nlinarith
  let w : Fin (k + 1) → ℝ := fun i => (Lagrange.basis Finset.univ x i).eval 1
  refine ⟨x, w, hxr, fun j hj => ?_, ?_⟩
  · have hdeg : (Polynomial.X ^ j : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Polynomial.degree_X_pow]; simp; exact_mod_cast Nat.lt_succ_of_le hj
    have h := Lagrange.eq_interpolate (s := Finset.univ) (v := x) (hinj.injOn) hdeg
    have h2 := congrArg (Polynomial.eval 1) h
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h2
    simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_mul,
      Polynomial.eval_C] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · have hw : ∀ i, |w i| ≤ (A * k) ^ k * (2 ^ k / k.factorial) := by
      intro i
      have hi : (i : ℕ) ≤ k := Nat.lt_succ_iff.1 i.2
      have e1 : w i = ∏ j ∈ Finset.univ.erase i, ((x i - x j)⁻¹ * (1 - x j)) := by
        simp only [w, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      have e2 : |w i| = ∏ j, (if j = i then (1:ℝ) else |(x i - x j)⁻¹ * (1 - x j)|) := by
        rw [e1, Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ite_eq_left rfl, one_mul]
        exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
      have e3 : ∀ j : Fin (k + 1), (if j = i then (1:ℝ) else |(x i - x j)⁻¹ * (1 - x j)|) ≤
          (if j = i then (1 : ℝ) else A * k) *
            (if (j : ℕ) = i then (1 : ℝ) else |((i : ℕ) : ℝ) - (j : ℕ)|)⁻¹ := by
        intro j
        by_cases h : j = i
        · simp [h]
        · have h' : (j : ℕ) ≠ i := fun h2 => h (Fin.ext h2)
          rw [ite_eq_right h, ite_eq_right h, ite_eq_right h', hxd, abs_mul, abs_inv, abs_mul,
            abs_of_pos (by positivity : 0 < (H - b) / k), mul_inv]
          have h3 : |1 - x j| ≤ H - 1 := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith [(hxr j).1])]; linarith [(hxr j).2]
          have h4 : 0 ≤ |((i : ℕ) : ℝ) - (j : ℕ)|⁻¹ := by positivity
          calc ((H - b) / k)⁻¹ * |((i : ℕ) : ℝ) - (j : ℕ)|⁻¹ * |1 - x j|
              ≤ ((H - b) / k)⁻¹ * |((i : ℕ) : ℝ) - (j : ℕ)|⁻¹ * (H - 1) := by gcongr
            _ = _ := by rw [hA]; field_simp
      rw [e2]
      refine (Finset.prod_le_prod₀ (fun j _ => by split_ifs <;> positivity) fun j _ => e3 j).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        Fin.prod_univ_eq_prod_range (fun j => if j = (i : ℕ) then (1 : ℝ) else |((i : ℕ) : ℝ) - j|),
        erase_prod k i hi]
      have h5 : ∏ j, (if j = i then (1 : ℝ) else A * k) = (A * k) ^ k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl, one_mul,
          Finset.prod_congr rfl (g := fun _ => A * k)
            (fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
      rw [h5]
      gcongr
      have h6 : (k.factorial : ℝ) = k.choose i * (i : ℕ).factorial * (k - i).factorial := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
      have h7 : (k.choose i : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k i
      have hf1 : (0 : ℝ) < (i : ℕ).factorial := by exact_mod_cast Nat.factorial_pos _
      have hf2 : (0 : ℝ) < (k - i).factorial := by exact_mod_cast Nat.factorial_pos _
      have hf3 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity), h6]
      nlinarith [mul_pos hf1 hf2]
    calc ∑ i, |w i| ≤ ∑ _i : Fin (k + 1), (A * k) ^ k * (2 ^ k / k.factorial) :=
          Finset.sum_le_sum fun i _ => hw i
      _ = (k + 1) * ((2 * A) ^ k * ((k : ℝ) ^ k / k.factorial)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rw [mul_pow, mul_pow]; ring
      _ ≤ 2 ^ k * ((2 * A) ^ k * Real.exp k) := by
          have h1 : ((k : ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
          have h2 := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
          gcongr
      _ = _ := by
          have : Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
          rw [this, ← mul_pow, ← mul_pow]; congr 1; ring

theorem coshForm_hasSum {ι : Type*} [Fintype ι] (m : ℝ) (w x : ι → ℝ) :
    HasSum (fun j : ℕ => m ^ (2 * j) / (2 * j).factorial * (∑ a, w a * x a ^ (2 * j)) ^ 2)
      (coshForm m w x) := by
  unfold coshForm
  have h : HasSum (fun j : ℕ => ∑ a, ∑ b, w a * w b *
      ((m * x a * x b) ^ (2 * j) / (2 * j).factorial))
      (∑ a, ∑ b, w a * w b * Real.cosh (m * x a * x b)) :=
    hasSum_sum fun a _ => hasSum_sum fun b _ => (Real.hasSum_cosh _).mul_left _
  refine h.congr_fun ?_
  intro j
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_pow, mul_pow]; ring

theorem coshForm_le {ι : Type*} [Fintype ι] (m β s : ℝ) (w x : ι → ℝ) (k : ℕ) (hm : 0 ≤ m)
    (hs : 1 ≤ s) (h0 : ∀ j ≤ k, ∑ a, w a * x a ^ j = 0)
    (hb : ∀ j, |∑ a, w a * x a ^ j| ≤ β ^ j) :
    coshForm m w x ≤ (s ^ k)⁻¹ * Real.exp (s * (m * β ^ 2)) := by
  have hs0 : 0 < s := by linarith
  have h1 := coshForm_hasSum m w x
  have h2 := (Real.hasSum_cosh (s * (m * β ^ 2))).mul_left (s ^ k)⁻¹
  refine (hasSum_le (fun j => ?_) h1 h2).trans ?_
  · by_cases hj : 2 * j ≤ k
    · rw [h0 _ hj]
      have : 0 ≤ (s ^ k)⁻¹ * ((s * (m * β ^ 2)) ^ (2 * j) / (2 * j).factorial) := by positivity
      simpa using this
    · push Not at hj
      have h3 : (∑ a, w a * x a ^ (2 * j)) ^ 2 ≤ (β ^ (2 * j)) ^ 2 := by
        rw [← sq_abs]; gcongr; exact hb _
      have h4 : 1 ≤ (s ^ k)⁻¹ * s ^ (2 * j) := by
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        exact pow_le_pow_right₀ hs hj.le
      calc m ^ (2 * j) / (2 * j).factorial * (∑ a, w a * x a ^ (2 * j)) ^ 2
          ≤ m ^ (2 * j) / (2 * j).factorial * (β ^ (2 * j)) ^ 2 := by gcongr
        _ ≤ ((s ^ k)⁻¹ * s ^ (2 * j)) * (m ^ (2 * j) / (2 * j).factorial * (β ^ (2 * j)) ^ 2) :=
            le_mul_of_one_le_left (by positivity) h4
        _ = _ := by rw [mul_pow, mul_pow, ← pow_mul β 2, ← pow_mul β, mul_comm 2 (2 * j)]; ring
  · have h5 : 0 ≤ s * (m * β ^ 2) := by positivity
    gcongr
    rw [Real.cosh_eq]
    have : Real.exp (-(s * (m * β ^ 2))) ≤ Real.exp (s * (m * β ^ 2)) := by gcongr; linarith
    linarith

theorem cosh_small (x : ℝ) (hx : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h1 := Real.cosh_le_exp_half_sq x
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
  have h2 := Real.add_one_le_exp (-(x ^ 2 / 2))
  rw [Real.exp_neg] at h2
  have h3 := Real.exp_pos (x ^ 2 / 2)
  have h4 : (-(x ^ 2 / 2) + 1) * Real.exp (x ^ 2 / 2) ≤ 1 := by
    calc _ ≤ (Real.exp (x ^ 2 / 2))⁻¹ * Real.exp (x ^ 2 / 2) := by gcongr
      _ = 1 := inv_mul_cancel₀ h3.ne'
  nlinarith [sq_nonneg x]

/-! ### below_line_sharp -/

theorem floor_sq (C b T r : ℝ) (hC : 0 < C) (hb : 0 < b) (hT : 0 ≤ T) (hr : 0 < r) (hr1 : r ≤ 1) :
    (√(⌊C * (⌈T / (b * r) ^ 2⌉₊ : ℕ)⌋₊ : ℕ) * r) ^ 2 ≤ C * T / b ^ 2 + C := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := Nat.floor_le (a := C * (⌈T / (b * r) ^ 2⌉₊ : ℕ)) (by positivity)
  have h2 := (Nat.ceil_lt_add_one (a := T / (b * r) ^ 2) (by positivity)).le
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
  calc _ ≤ C * (T / (b * r) ^ 2 + 1) * r ^ 2 := by gcongr; exact h1.trans (by gcongr)
    _ = C * T / b ^ 2 + C * r ^ 2 := by field_simp
    _ ≤ _ := by nlinarith

/-- the first-order constants for `t₀ = C / b² < 1` -/
theorem first_order_consts (C b : ℝ) (hC : 0 < C) (hb : 0 < b) (h : C < b ^ 2) :
    ∃ θ' η : ℝ, 0 < θ' ∧ θ' < 1 ∧ 0 < η ∧ ∀ L : ℝ, C * (2 * (1 + η) * L) / b ^ 2 = 2 * θ' * L := by
  have hb2 : 0 < b ^ 2 := by positivity
  have ht0 : 0 < C / b ^ 2 := by positivity
  have ht1 : C / b ^ 2 < 1 := by rw [div_lt_one hb2]; exact h
  refine ⟨(1 + C / b ^ 2) / 2, (1 + C / b ^ 2) / 2 / (C / b ^ 2) - 1, by linarith, by linarith,
    ?_, fun L => ?_⟩
  · rw [sub_pos, one_lt_div ht0]; linarith
  · field_simp; ring

theorem mem_effects {d : ℕ} {r B H : ℝ} (hr : 0 < r) (hH : 0 ≤ H) (hB : H ≤ B) {μ : Fin d → ℝ}
    (h : ∀ i, r ≤ |μ i| ∧ |μ i| ≤ H * r) : μ ∈ Effects d r B H := by
  refine ⟨fun i => ⟨(h i).1, (h i).2.trans (by gcongr)⟩, fun i j => (h i).2.trans ?_⟩
  have := (h j).1
  gcongr

theorem below_line_sharp' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : 0 < B) (hCB : C < B ^ 2) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m → 1 ≤ m ∧ c * (1 / (r ^ 2 * √d)) ≤ m := by
  have hB1 : 1 < B := by nlinarith
  obtain ⟨θ', η, hθ0, hθ1, hη, hcon⟩ := first_order_consts C B (by linarith) hB hCB
  have hev := (needed_upper η hη).and ((tail_big θ' 1 C 2 hθ0.le hθ1).and
    ((log_tendsto.eventually_ge_atTop 1).and (eventually_gt_atTop 0)))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨1 / (5 * B ^ 2), by positivity, d₀, fun d hd r hr hr1 m hF => ?_⟩
  obtain ⟨hU, hT, hL, hd0⟩ := hd₀ d hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0'
  have hsd1 : 1 ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast hd0
  have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0'.le
  have hr2 : 0 < r ^ 2 := by positivity
  have hBr : 0 < B * r := by positivity
  have hrBr : r ≤ B * r := by nlinarith
  have claim : ¬ (m * r ^ 2 * B ^ 2 ≤ 1 / (5 * √d)) := by
    intro hu
    set N₀ := ⌈2 * (1 + η) * Real.log d / (B * r) ^ 2⌉₊ with hN₀
    have hN1 : 1 ≤ N₀ := Nat.one_le_ceil_iff.2 (by positivity)
    have habsp : ∀ μ : Fin d → ℝ, (∀ i, ∃ a : Bool, (if a then (1:ℝ) else 0) ≠ 0 ∧
        |μ i| = if a then B * r else r) → ∀ i, |μ i| = B * r := by
      intro μ h i
      obtain ⟨a, h1, h2⟩ := h i
      cases a <;> simp_all
    have habsq : ∀ μ : Fin d → ℝ, (∀ i, ∃ a : Bool, (if a then (0:ℝ) else 1) ≠ 0 ∧
        |μ i| = if a then B * r else r) → ∀ i, |μ i| = r := by
      intro μ h i
      obtain ⟨a, h1, h2⟩ := h i
      cases a <;> simp_all
    have h := lower_signs C hC _ hF (fun a : Bool => if a then B * r else r)
      (fun a => if a then 1 else 0) (fun a => if a then 0 else 1) (B * r) N₀ hN1
      (fun a => by cases a <;> simp [hr, hBr]) (fun a => by cases a <;> simp [hrBr])
      (fun a => by cases a <;> simp) (fun a => by cases a <;> simp) (by simp) (by simp)
      (fun μ h => by
        have h' := habsp μ h
        refine ⟨⟨fun i => by rw [h' i]; exact ⟨hrBr, le_rfl⟩,
          fun i j => by rw [h' i, h' j]; nlinarith⟩, ?_⟩
        apply hU μ (B * r) hBr (fun i => (h' i).ge) N₀ hN1
        have := Nat.le_ceil (2 * (1 + η) * Real.log d / (B * r) ^ 2)
        rwa [div_le_iff₀ (by positivity)] at this)
      (fun μ h => by
        have h' := habsq μ h
        exact ⟨fun i => by rw [h' i]; exact ⟨le_rfl, hrBr⟩,
          fun i j => by rw [h' i, h' j]; nlinarith⟩)
      false (by
        have h1 := floor_sq C B (2 * (1 + η) * Real.log d) r (by linarith) hB (by positivity) hr hr1
        rw [hcon] at h1
        have h2 := hT _ (by positivity) h1
        rw [Real.rpow_one] at h2
        simpa using h2)
    have hy0 : (0 : ℝ) ≤ m * r ^ 2 * B ^ 2 := by positivity
    have hle1 : m * r ^ 2 * B ^ 2 ≤ 1 / 5 := hu.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hform : coshForm m (fun a : Bool => (if a then (1:ℝ) else 0) - (if a then 0 else 1))
        (fun a => if a then B * r else r) ≤ 2 * (1 / (5 * √d)) ^ 2 := by
      have e : coshForm m (fun a : Bool => (if a then (1:ℝ) else 0) - (if a then 0 else 1))
          (fun a => if a then B * r else r) = Real.cosh (m * r ^ 2 * B ^ 2)
            - 2 * Real.cosh (m * (B * r) * r) + Real.cosh (m * r ^ 2) := by
        have e1 : (m : ℝ) * (B * r) * (B * r) = m * r ^ 2 * B ^ 2 := by ring
        have e2 : (m : ℝ) * r * (B * r) = m * (B * r) * r := by ring
        have e3 : (m : ℝ) * r * r = m * r ^ 2 := by ring
        simp [coshForm, e1, e2, e3]; ring
      rw [e]
      have h1 := cosh_small (m * r ^ 2 * B ^ 2) (by rw [abs_of_nonneg hy0]; linarith)
      have hle2 : (m : ℝ) * r ^ 2 ≤ m * r ^ 2 * B ^ 2 :=
        le_mul_of_one_le_right (by positivity) (by nlinarith)
      have h2 := cosh_small (m * r ^ 2) (by
        rw [abs_of_nonneg (by positivity)]; linarith)
      have h3 := Real.one_le_cosh (m * (B * r) * r)
      have h4 : (m * r ^ 2 * B ^ 2) ^ 2 ≤ (1 / (5 * √d)) ^ 2 := by gcongr
      have h5 : ((m : ℝ) * r ^ 2) ^ 2 ≤ (m * r ^ 2 * B ^ 2) ^ 2 := by gcongr
      linarith
    have hexp : Real.exp (m * (B * r) ^ 2 / 2) ≤ 2 := by
      have h1 : Real.exp (m * (B * r) ^ 2 / 2) ≤ Real.exp (1 / 2) := by
        gcongr
        have : (m : ℝ) * (B * r) ^ 2 = m * r ^ 2 * B ^ 2 := by ring
        rw [this]; linarith
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hnn := coshForm_nonneg m (fun a : Bool => (if a then (1:ℝ) else 0) - (if a then 0 else 1))
        (fun a => if a then B * r else r)
    have hfin : (d : ℝ) * (Real.exp (m * (B * r) ^ 2 / 2) * coshForm m
        (fun a : Bool => (if a then (1:ℝ) else 0) - (if a then 0 else 1))
        (fun a => if a then B * r else r)) ≤ d * (2 * (2 * (1 / (5 * √d)) ^ 2)) := by
      gcongr
    have e : (d : ℝ) * (2 * (2 * (1 / (5 * √d)) ^ 2)) = 4 / 25 := by
      rw [div_pow, mul_pow, hss]; field_simp; norm_num
    rw [e] at hfin
    linarith
  push Not at claim
  constructor
  · by_contra! h0
    have : m = 0 := by omega
    rw [this] at claim
    have : 0 < 1 / (5 * √(d : ℝ)) := by positivity
    rw [Nat.cast_zero, zero_mul, zero_mul] at claim
    linarith
  · have h1 : 1 / (5 * B ^ 2) * (1 / (r ^ 2 * √d)) = 1 / (5 * √d) / (r ^ 2 * B ^ 2) := by
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    linarith

/-! ### above_line -/

/-- The two laws with matching moments: magnitudes `x`, weights `p`, `q`; `p` lives on `[b, H]`,
`q` puts weight `P` on the magnitude 1. -/
theorem two_laws (b H : ℝ) (hb : 1 < b) (hbH : b < H) : ∃ L : ℝ, 2 ≤ L ∧ ∀ k : ℕ, 1 ≤ k →
    ∀ P : ℝ, 0 < P → P * (1 + L ^ k) ≤ 1 → ∀ r : ℝ, 0 < r →
    ∃ x p q : Fin (k + 1) ⊕ Bool → ℝ, (∀ a, 0 ≤ p a) ∧ (∀ a, 0 ≤ q a) ∧ ∑ a, p a = 1 ∧
      ∑ a, q a = 1 ∧ (∀ a, r ≤ x a ∧ x a ≤ H * r) ∧ (∀ a, p a ≠ 0 → b * r ≤ x a) ∧
      x (Sum.inr false) = r ∧ q (Sum.inr false) = P ∧
      (∀ j ≤ k, ∑ a, (p a - q a) * x a ^ j = 0) ∧
      ∀ j, |∑ a, (p a - q a) * x a ^ j| ≤ (H * r) ^ j := by
  obtain ⟨L, hL, hmatch⟩ := matching b H hb hbH
  refine ⟨L, hL, fun k hk P hP hPL r hr => ?_⟩
  obtain ⟨x, w, hx, hmom, habs⟩ := hmatch k hk
  have hsum : ∑ i, w i = 1 := by simpa using hmom 0 (Nat.zero_le _)
  have hpm : ∀ i, max (w i) 0 - max (-w i) 0 = w i := fun i => by
    rcases le_total 0 (w i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hple : ∀ i, max (w i) 0 ≤ |w i| := fun i => max_le (le_abs_self _) (abs_nonneg _)
  set Θ := ∑ i, max (w i) 0 with hΘ
  have hΘm : Θ = 1 + ∑ i, max (-w i) 0 := by
    rw [← hsum, hΘ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by linarith [hpm i]
  have hΘL : Θ ≤ L ^ k := (Finset.sum_le_sum fun i _ => hple i).trans habs
  have hPΘ : P * Θ ≤ 1 := by nlinarith
  have hbr : r ≤ b * r := by nlinarith
  have hHr : b * r ≤ H * r := by gcongr
  have hform : ∀ j, ∑ a : Fin (k + 1) ⊕ Bool,
      ((Sum.elim (fun i => P * max (w i) 0) (fun c => if c then 1 - P * Θ else 0) a : ℝ) -
        (Sum.elim (fun i => P * max (-w i) 0) (fun c => if c then 1 - P * Θ else P) a : ℝ)) *
        (Sum.elim (fun i => x i * r) (fun c => if c then H * r else r) a : ℝ) ^ j =
      P * r ^ j * (∑ i, w i * x i ^ j - 1) := by
    intro j
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ite_true, Bool.false_eq_true,
      ite_false, sub_self, zero_mul, zero_add, zero_sub]
    have : ∀ i, (P * max (w i) 0 - P * max (-w i) 0) * (x i * r) ^ j =
        P * r ^ j * (w i * x i ^ j) := fun i => by
      rw [← mul_sub, hpm, mul_pow]; ring
    simp_rw [this]
    rw [← Finset.mul_sum]; ring
  refine ⟨Sum.elim (fun i => x i * r) (fun c => if c then H * r else r),
    Sum.elim (fun i => P * max (w i) 0) (fun c => if c then 1 - P * Θ else 0),
    Sum.elim (fun i => P * max (-w i) 0) (fun c => if c then 1 - P * Θ else P),
    ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp, ?_, ?_⟩
  · rintro (i | c)
    · simp only [Sum.elim_inl]; positivity
    · cases c
      · simp
      · simpa using hPΘ
  · rintro (i | c)
    · simp only [Sum.elim_inl]; positivity
    · cases c
      · simpa using hP.le
      · simpa using hPΘ
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← Finset.mul_sum]; ring
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← Finset.mul_sum, hΘm]; ring
  · rintro (i | c)
    · have h1 : b * r ≤ x i * r := by have := (hx i).1; gcongr
      have h2 : x i * r ≤ H * r := by have := (hx i).2; gcongr
      simp only [Sum.elim_inl]; exact ⟨hbr.trans h1, h2⟩
    · cases c
      · simpa using hbr.trans hHr
      · simpa using hbr.trans hHr
  · rintro (i | c) h
    · have h1 : b * r ≤ x i * r := by have := (hx i).1; gcongr
      simpa using h1
    · cases c
      · simp at h
      · simpa using hHr
  · intro j hj
    rw [hform, hmom j hj]; ring
  · intro j
    rw [hform]
    have hH1 : 1 ≤ H ^ j := one_le_pow₀ (by linarith)
    have h1 : |∑ i, w i * x i ^ j - 1| ≤ (1 + L ^ k) * H ^ j := by
      have h2 : |∑ i, w i * x i ^ j| ≤ L ^ k * H ^ j := by
        calc _ ≤ ∑ i, |w i * x i ^ j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i, |w i| * H ^ j := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h3 : 0 ≤ x i := by linarith [(hx i).1]
              rw [abs_mul, abs_of_nonneg (pow_nonneg h3 j)]
              have := (hx i).2
              gcongr
          _ = (∑ i, |w i|) * H ^ j := by rw [Finset.sum_mul]
          _ ≤ _ := by gcongr
      calc _ ≤ |∑ i, w i * x i ^ j| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ _ := by rw [abs_one]; linarith
    rw [abs_mul, abs_of_pos (by positivity : 0 < P * r ^ j), mul_pow]
    calc P * r ^ j * |∑ i, w i * x i ^ j - 1| ≤ P * r ^ j * ((1 + L ^ k) * H ^ j) := by gcongr
      _ = P * (1 + L ^ k) * (H ^ j * r ^ j) := by ring
      _ ≤ 1 * (H ^ j * r ^ j) := by gcongr
      _ = _ := one_mul _

theorem above_line' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : C < H ^ 2) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m → c * (Real.log d / r ^ 2) ≤ m := by
  have hH0 : 0 < H := by linarith
  set b := √((C + H ^ 2) / 2) with hbdef
  have hb2 : b ^ 2 = (C + H ^ 2) / 2 := Real.sq_sqrt (by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : 1 < b := by nlinarith
  have hbH : b < H := by nlinarith
  have hCb : C < b ^ 2 := by rw [hb2]; linarith
  clear_value b
  obtain ⟨θ', η, hθ0, hθ1, hη, hcon⟩ := first_order_consts C b (by linarith) (by linarith) hCb
  obtain ⟨L, hL2, hlaws⟩ := two_laws b H hb1 hbH
  set θ := (1 + θ') / 2 with hθ
  have hθθ : θ' < θ := by linarith
  set γ := 1 - θ with hγ
  have hγ0 : 0 < γ := by linarith
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  set c₁ := γ / (2 * Real.log L) with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set s := Real.exp (4 / c₁) with hs
  have hs1 : 1 ≤ s := Real.one_le_exp (by positivity)
  have hs0 : 0 < s := by linarith
  have hev := (needed_upper η hη).and ((tail_big θ' θ C 2 hθ0.le hθθ).and
    ((log_tendsto.eventually_ge_atTop (4 / c₁ + 3 + 2 / γ)).and (eventually_gt_atTop 0)))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨1 / (s * H ^ 2), by positivity, d₀, fun d hd r hr hr1 m hF => ?_⟩
  obtain ⟨hU, hT, hLd, hd0⟩ := hd₀ d hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have h4c : 0 < 4 / c₁ := by positivity
  have h2γ : 0 < 2 / γ := by positivity
  have hl0 : 0 < Real.log d := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  by_contra! hlt
  -- the size `v = m β²`
  have hv : s * (m * (H * r) ^ 2) ≤ Real.log d := by
    have h1 : (m : ℝ) * (s * H ^ 2 * r ^ 2) < Real.log d := by
      have e : 1 / (s * H ^ 2) * (Real.log d / r ^ 2) = Real.log d / (s * H ^ 2 * r ^ 2) := by
        field_simp
      rw [e, lt_div_iff₀ (by positivity)] at hlt
      exact hlt
    calc s * (m * (H * r) ^ 2) = m * (s * H ^ 2 * r ^ 2) := by ring
      _ ≤ _ := h1.le
  set k := ⌊c₁ * Real.log d⌋₊ with hk
  have hk1 : 1 ≤ k := by
    apply Nat.one_le_floor_iff _ |>.2
    have h1 : 4 / c₁ ≤ Real.log d := by linarith
    rw [div_le_iff₀ hc₁0] at h1; linarith
  have hkle : (k : ℝ) ≤ c₁ * Real.log d := Nat.floor_le (by positivity)
  have hkge : c₁ * Real.log d - 1 ≤ k := by
    have := Nat.lt_floor_add_one (c₁ * Real.log d); linarith
  set P := (d : ℝ) ^ (-γ) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hd0' _
  have hPexp : P = (Real.exp (γ / 2 * Real.log d) ^ 2)⁻¹ := by
    rw [hP, Real.rpow_def_of_pos hd0', ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have hE2 : 2 ≤ Real.exp (γ / 2 * Real.log d) := by
    have h1 : 2 / γ ≤ Real.log d := by linarith
    rw [div_le_iff₀ hγ0] at h1
    have h2 := Real.add_one_le_exp (γ / 2 * Real.log d)
    linarith
  have hLk : L ^ k ≤ Real.exp (γ / 2 * Real.log d) := by
    have e : L ^ k = Real.exp (k * Real.log L) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [e]
    apply Real.exp_le_exp.2
    calc (k : ℝ) * Real.log L ≤ c₁ * Real.log d * Real.log L := by gcongr
      _ = _ := by rw [hc₁]; field_simp
  have hPL : P * (1 + L ^ k) ≤ 1 := by
    rw [hPexp, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨x, p, q, hp0, hq0, hp1, hq1, hx, hpx, hxa, hqa, hm0, hmb⟩ := hlaws k hk1 P hP0 hPL r hr
  set N₀ := ⌈2 * (1 + η) * Real.log d / (b * r) ^ 2⌉₊ with hN₀
  have hbr : 0 < b * r := mul_pos (by linarith) hr
  have hN1 : 1 ≤ N₀ := Nat.one_le_ceil_iff.2 (by positivity)
  have h := lower_signs C hC _ hF x p q (H * r) N₀ hN1 (fun a => hr.trans_le (hx a).1)
    (fun a => (hx a).2) hp0 hq0 hp1 hq1
    (fun μ h => by
      refine ⟨mem_effects hr hH0.le hB fun i => ?_, ?_⟩
      · obtain ⟨a, -, ha⟩ := h i; rw [ha]; exact hx a
      · apply hU μ (b * r) hbr (fun i => ?_) N₀ hN1
        · have := Nat.le_ceil (2 * (1 + η) * Real.log d / (b * r) ^ 2)
          rwa [div_le_iff₀ (by positivity)] at this
        · obtain ⟨a, ha0, ha⟩ := h i; rw [ha]; exact hpx a ha0)
    (fun μ h => mem_effects hr hH0.le hB fun i => by
      obtain ⟨a, -, ha⟩ := h i; rw [ha]; exact hx a)
    (Sum.inr false) (by
      rw [hxa, hqa]
      have h1 := floor_sq C b (2 * (1 + η) * Real.log d) r (by linarith) (by linarith)
        (by positivity) hr hr1
      rw [hcon] at h1
      have h2 := hT _ (by positivity) h1
      have e : (d : ℝ) * P = (d : ℝ) ^ θ := by
        rw [hP]
        nth_rewrite 1 [← Real.rpow_one (d : ℝ)]
        rw [← Real.rpow_add hd0']; congr 1; rw [hγ]; ring
      rw [← mul_assoc, e]
      exact h2)
  have hform := coshForm_le m (H * r) s (fun a => p a - q a) x k (by positivity) hs1 hm0 hmb
  have hvv : (m : ℝ) * (H * r) ^ 2 ≤ Real.log d := by
    have : (m : ℝ) * (H * r) ^ 2 ≤ s * (m * (H * r) ^ 2) := le_mul_of_one_le_left (by positivity) hs1
    linarith
  have hsk : (s ^ k)⁻¹ ≤ Real.exp (-(4 * Real.log d) + 4 / c₁) := by
    rw [hs, ← Real.exp_nat_mul, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have h1 : (c₁ * Real.log d - 1) * (4 / c₁) ≤ k * (4 / c₁) := by gcongr
    have h2 : (c₁ * Real.log d - 1) * (4 / c₁) = 4 * Real.log d - 4 / c₁ := by field_simp
    linarith
  have hfin : (d : ℝ) * (Real.exp (m * (H * r) ^ 2 / 2) * coshForm m (fun a => p a - q a) x) ≤
      1 / 5 := by
    have h0 := coshForm_nonneg m (fun a => p a - q a) x
    have h1 : coshForm m (fun a => p a - q a) x ≤
        Real.exp (-(4 * Real.log d) + 4 / c₁) * Real.exp (Real.log d) :=
      hform.trans (mul_le_mul hsk (Real.exp_le_exp.2 hv) (Real.exp_pos _).le (Real.exp_pos _).le)
    have h2 : Real.exp (m * (H * r) ^ 2 / 2) ≤ Real.exp (Real.log d / 2) :=
      Real.exp_le_exp.2 (by linarith)
    calc _ ≤ (d : ℝ) * (Real.exp (Real.log d / 2) *
          (Real.exp (-(4 * Real.log d) + 4 / c₁) * Real.exp (Real.log d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 h0 (Real.exp_pos _).le) hd0'.le
      _ = Real.exp (Real.log d) * (Real.exp (Real.log d / 2) *
          (Real.exp (-(4 * Real.log d) + 4 / c₁) * Real.exp (Real.log d))) := by
          rw [Real.exp_log hd0']
      _ = Real.exp (Real.log d + (Real.log d / 2 +
            (-(4 * Real.log d) + 4 / c₁ + Real.log d))) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(2 + 2)) := by gcongr; linarith
      _ ≤ 1 / 5 := by
          rw [Real.exp_neg, one_div]
          apply inv_anti₀ (by norm_num)
          have := Real.add_one_le_exp (2 + 2 : ℝ); linarith
  linarith

/-! ### above_line_enough -/

theorem gauss_Icc (t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 1).real (Set.Icc (-t) t) = 1 - 2 * (1 - Phi t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 : Set.Icc (-t) t = Set.Iic t \ Set.Iio (-t) := by
    ext y; simp only [Set.mem_Icc, Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt]; tauto
  rw [h1, measureReal_sdiff (fun y hy => by
    simp only [Set.mem_Iio, Set.mem_Iic] at *; linarith) measurableSet_Iio]
  have h2 : (gaussianReal 0 1).real (Set.Iio (-t)) = Phi (-t) := measureReal_congr Iio_ae_eq_Iic
  rw [h2, Phi_neg]
  change Phi t - _ = _
  ring

/-- all coordinates of a standard normal vector are small -/
theorem stdG_box (d : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    1 - d * (2 * (1 - Phi t)) ≤ (stdG d).real {g | ∀ i, |g i| ≤ t} := by
  have e : {g : Fin d → ℝ | ∀ i, |g i| ≤ t} = Set.univ.pi fun _ => Set.Icc (-t) t := by
    ext g; simp only [Set.mem_ofPred_eq, abs_le, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc]
  rw [e, stdG, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have h1 : ∀ i : Fin d, ((gaussianReal 0 1) (Set.Icc (-t) t)).toReal = 1 - 2 * (1 - Phi t) :=
    fun i => gauss_Icc t ht
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := one_add_mul_le_pow (a := -(2 * (1 - Phi t)))
    (by linarith [Phi_nonneg t]) d
  rw [← sub_eq_add_neg] at this
  linarith

theorem sc_mono {d : ℕ} (μ ν : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (h : ∀ i, √n * |μ i| ≤ √k * |ν i|) :
    signChance μ n ≤ signChance ν k := by
  rw [signChance_eq μ hμ n hn, signChance_eq ν hν k hk]
  exact Finset.prod_le_prod₀ (fun i _ => Phi_nonneg _) fun i _ => Phi_strictMono.monotone (h i)

theorem above_line_enough' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K * (Real.log d / r ^ 2) ≤ m → Forecastable C signChance (Effects d r B H) m := by
  obtain ⟨ε, hε, hε1, hεC⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 1 / (1 - 2 * ε) ^ 2 < C := by
    have hc : ContinuousAt (fun ε : ℝ => 1 / (1 - 2 * ε) ^ 2) 0 := by
      apply ContinuousAt.div continuousAt_const (by fun_prop); norm_num
    have h0 : (fun ε : ℝ => 1 / (1 - 2 * ε) ^ 2) 0 < C := by simpa using hC
    have h1 := (hc.eventually (gt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 / 4 :=
      (eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨ε, h5, h4, h3⟩
  set δ := 1 - 2 * ε with hδ
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  obtain ⟨c₁, hc₁, c₂, hc₂, d₁, hd₁⟩ := signs_needed_size' B H (hH.trans hB)
  have hgap : 0 < C - 1 / δ ^ 2 := by linarith
  have hev := (log_tendsto.eventually_ge_atTop (1 / (c₁ * (C - 1 / δ ^ 2)))).and
    ((log_tendsto.eventually_ge_atTop 1).and (eventually_ge_atTop 20))
  obtain ⟨d₂, hd₂⟩ := eventually_atTop.1 hev
  refine ⟨4 / ε ^ 2, max d₁ d₂, fun d hd r hr hr1 m hm => ?_⟩
  obtain ⟨hL1, hL2, hd20⟩ := hd₂ d ((le_max_right _ _).trans hd)
  have hsize := hd₁ d ((le_max_left _ _).trans hd) r hr hr1
  have hd0' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hr2 : 0 < r ^ 2 := by positivity
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm0
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  -- the shrunk averages
  let sh : (Fin d → ℝ) → Fin d → ℝ := fun a i => max (|a i| - ε * r) (δ * r)
  have hδr : 0 < δ * r := by positivity
  have hsh0 : ∀ a i, 0 < sh a i := fun a i => hδr.trans_le (le_max_right _ _)
  have hshne : ∀ a i, sh a i ≠ 0 := fun a i => (hsh0 a i).ne'
  have hfm : Measurable fun a => needed (signChance (sh a)) := by
    apply measurable_of_Iic
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (fun a => needed (signChance (sh a))) ⁻¹' Set.Iic 0 = ∅ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact (sneeded_spec _ (hshne a)).1
      rw [this]; exact MeasurableSet.empty
    · have : (fun a => needed (signChance (sh a))) ⁻¹' Set.Iic n =
          {a | 9 / 10 ≤ ∏ i, Phi (√n * |sh a i|)} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        rw [← signChance_eq _ (hshne a) n hn]
        constructor
        · intro h
          exact (needed_spec _ (signs_needed_exists' _ (hshne a))).2 n h
        · exact sneeded_le _ (hshne a) n hn
      rw [this]
      refine measurableSet_le measurable_const ?_
      refine Finset.measurable_prod _ fun i _ => Phi_cont.measurable.comp ?_
      simp only [sh]; fun_prop
  refine forecast_of C _ _ _ hfm fun μ hμ => ?_
  have hset : MeasurableSet {a : Fin d → ℝ | ∀ i, |a i - μ i| ≤ ε * r} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hprob : 9 / 10 ≤ (rounds μ m).real {x | (fun i => average x i) ∈
      {a : Fin d → ℝ | ∀ i, |a i - μ i| ≤ ε * r}} := by
    rw [avg_event μ m hm1 _ hset]
    have e : {g : Fin d → ℝ | (fun i => μ i + g i / √m) ∈
        {a : Fin d → ℝ | ∀ i, |a i - μ i| ≤ ε * r}} = {g | ∀ i, |g i| ≤ ε * r * √m} := by
      ext g
      simp only [Set.mem_ofPred_eq, add_sub_cancel_left, abs_div, abs_of_pos hsm]
      exact forall_congr' fun i => div_le_iff₀ hsm
    rw [e]
    have hbox := stdG_box d (ε * r * √m) (by positivity)
    have ht := tail_le (ε * r * √m) (by positivity)
    have h1 : 4 * Real.log d ≤ (ε * r * √m) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hm0.le, mul_pow]
      have h2 : 4 / ε ^ 2 * (Real.log d / r ^ 2) = 4 * Real.log d / (ε ^ 2 * r ^ 2) := by
        field_simp
      rw [h2, div_le_iff₀ (by positivity)] at hm
      linarith
    have h2 : Real.exp (-(ε * r * √m) ^ 2 / 2) ≤ ((d : ℝ) ^ 2)⁻¹ := by
      calc _ ≤ Real.exp (-(2 * Real.log d)) := by gcongr; linarith
        _ = _ := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hd0', sq]
    have h3 : (d : ℝ) * (2 * (1 - Phi (ε * r * √m))) ≤ d * (2 * ((d : ℝ) ^ 2)⁻¹) := by
      gcongr; exact ht.trans h2
    have h4 : (d : ℝ) * (2 * ((d : ℝ) ^ 2)⁻¹) = 2 / d := by field_simp
    have h5 : 2 / (d : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hd0' (by norm_num)]
      have : (20 : ℝ) ≤ d := by exact_mod_cast hd20
      linarith
    linarith
  refine hprob.trans (measureReal_mono ?_)
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  set a : Fin d → ℝ := fun i => average x i with ha
  have hμne := effects_ne hr hμ
  have hub : ∀ i, sh a i ≤ |μ i| := fun i => by
    have h1 := abs_sub_abs_le_abs_sub (a i) (μ i)
    have h2 := hx i
    have h3 := (hμ.1 i).1
    apply max_le
    · change |average x i| - ε * r ≤ |μ i|
      change |average x i| - |μ i| ≤ |average x i - μ i| at h1
      linarith
    · nlinarith
  have hlb : ∀ i, δ * |μ i| ≤ sh a i := fun i => by
    have h1 := abs_sub_abs_le_abs_sub (μ i) (a i)
    have h2 := hx i
    have h3 := (hμ.1 i).1
    rw [abs_sub_comm] at h2
    refine le_trans ?_ (le_max_left _ _)
    change δ * |μ i| ≤ |average x i| - ε * r
    change |μ i| - |average x i| ≤ |μ i - average x i| at h1
    rw [hδ]; nlinarith
  obtain ⟨hs1, hs2⟩ := sneeded_spec _ (hshne a)
  obtain ⟨hN1, hN2⟩ := sneeded_spec μ hμne
  constructor
  · apply sneeded_le μ hμne _ hs1
    refine hs2.trans (sc_mono _ _ (hshne a) hμne hs1 hs1 fun i => ?_)
    rw [abs_of_pos (hsh0 a i)]
    have := hub i
    gcongr
  · set N := needed (signChance μ) with hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hn' : 1 ≤ ⌈(N : ℝ) / δ ^ 2⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    have h1 : needed (signChance (sh a)) ≤ ⌈(N : ℝ) / δ ^ 2⌉₊ := by
      apply sneeded_le _ (hshne a) _ hn'
      refine hN2.trans (sc_mono _ _ hμne (hshne a) hN1 hn' fun i => ?_)
      rw [abs_of_pos (hsh0 a i)]
      have h2 : √(N : ℝ) / δ ≤ √(⌈(N : ℝ) / δ ^ 2⌉₊ : ℕ) := by
        rw [← Real.sqrt_sq hδ0.le, ← Real.sqrt_div hN0.le]
        apply Real.sqrt_le_sqrt
        rw [Real.sqrt_sq hδ0.le]
        exact Nat.le_ceil _
      calc √(N : ℝ) * |μ i| = √(N : ℝ) / δ * (δ * |μ i|) := by field_simp
        _ ≤ _ := by have := hlb i; gcongr
    have h2 : (needed (signChance (sh a)) : ℝ) ≤ ⌈(N : ℝ) / δ ^ 2⌉₊ := by exact_mod_cast h1
    have h3 := (Nat.ceil_lt_add_one (a := (N : ℝ) / δ ^ 2) (by positivity)).le
    have h4 : 1 ≤ (C - 1 / δ ^ 2) * N := by
      have h5 := (hsize μ hμ).1
      have h6 : Real.log d ≤ Real.log d / r ^ 2 := by
        rw [le_div_iff₀ hr2]
        have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
        nlinarith
      rw [div_le_iff₀ (by positivity)] at hL1
      calc 1 ≤ Real.log d * (c₁ * (C - 1 / δ ^ 2)) := hL1
        _ = (C - 1 / δ ^ 2) * (c₁ * Real.log d) := by ring
        _ ≤ (C - 1 / δ ^ 2) * N := by
            gcongr
            exact le_trans (by gcongr) h5
    have h5 : (N : ℝ) / δ ^ 2 = 1 / δ ^ 2 * N := by ring
    have h6 : (N : ℝ) / δ ^ 2 + 1 ≤ C * N := by rw [h5]; linarith
    exact h2.trans (h3.trans h6)

/-! ### Thresholded averages -/

/-- the threshold rule as a function of the averages -/
def thr (d n : ℕ) (a : ℝ) : ℝ := if √(2 * Real.log d / n) < |a| then a else 0

theorem thr_meas (d n : ℕ) : Measurable (thr d n) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_id measurable_const

theorem threshold_event {d : ℕ} (μ : Fin d → ℝ) (n : ℕ) (hn : 1 ≤ n) : thresholdChance μ n =
    (stdG d).real {g | ∑ i, (thr d n (μ i + g i / √n) - μ i) ^ 2 ≤ 1} := by
  have h := avg_event μ n hn {a | ∑ i, (thr d n (a i) - μ i) ^ 2 ≤ 1} (by
    refine measurableSet_le (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact (((thr_meas d n).comp (measurable_pi_apply i)).sub_const _).pow_const 2)
  exact h

theorem thr_err (d n : ℕ) (hn : 1 ≤ n) (μ g : ℝ) :
    |thr d n (μ + g / √n) - μ| ≤ (√(2 * Real.log d) + |g|) / √n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hg : |g / √n| = |g| / √n := by rw [abs_div, abs_of_pos hs]
  have hl : 0 ≤ √(2 * Real.log d) / √(n : ℝ) := by positivity
  unfold thr
  rw [add_div, ← hg]
  split_ifs with h
  · rw [add_sub_cancel_left]; linarith
  · rw [Real.sqrt_div' _ (by positivity)] at h
    push Not at h
    rw [zero_sub, abs_neg]
    have h1 := abs_sub_abs_le_abs_sub μ (-(g / √n))
    rw [abs_neg, sub_neg_eq_add] at h1
    linarith

theorem threshold_needed_exists' {d : ℕ} (μ : Fin d → ℝ) :
    ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ thresholdChance μ k := by
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, d * (2 * (1 - Phi t)) < 1 / 10 ∧ 0 ≤ t := by
    have h1 : Tendsto (fun t => (d : ℝ) * (2 * (1 - Phi t))) atTop (𝓝 (d * (2 * (1 - 1)))) :=
      ((Phi_tendsto.const_sub 1).const_mul 2).const_mul _
    rw [sub_self, mul_zero, mul_zero] at h1
    exact ((h1.eventually (gt_mem_nhds (by norm_num))).and (eventually_ge_atTop 0)).exists
  set R := d * (√(2 * Real.log d) + t) ^ 2 with hR
  refine ⟨⌈R⌉₊ + 1, by omega, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hRk : R ≤ k := (Nat.le_ceil R).trans (by exact_mod_cast (by omega : ⌈R⌉₊ ≤ k))
  rw [threshold_event μ k hk1]
  refine le_trans (by linarith) ((stdG_box d t ht0).trans (measureReal_mono ?_))
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg ⊢
  calc ∑ i, (thr d k (μ i + g i / √k) - μ i) ^ 2 ≤
      ∑ _i : Fin d, (√(2 * Real.log d) + t) ^ 2 / k := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs, ← Real.sq_sqrt hk0.le, ← div_pow, Real.sq_sqrt hk0.le]
        have h1 := thr_err d k hk1 (μ i) (g i)
        have h2 := hg i
        gcongr
        exact h1.trans (by gcongr)
    _ = R / k := by simp [hR]; ring
    _ ≤ 1 := by rw [div_le_one hk0]; exact hRk

theorem card_five (d : ℕ) : (Finset.univ.filter fun i : Fin d => (i : ℕ) < 5).card ≤ 5 := by
  calc _ ≤ (Finset.range 5).card :=
        Finset.card_le_card_of_injOn (fun i : Fin d => (i : ℕ))
          (fun i hi => by simpa using hi) (fun i _ j _ h => Fin.ext h)
    _ = 5 := by simp

theorem exp_sq_integral : Integrable (fun y : ℝ => Real.exp (3 / 8 * y ^ 2)) (gaussianReal 0 1) ∧
    ∫ y, Real.exp (3 / 8 * y ^ 2) ∂(gaussianReal 0 1) = 2 := by
  have e : ∀ y : ℝ, gaussianPDFReal 0 1 y * Real.exp (3 / 8 * y ^ 2) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 8) * y ^ 2) := by
    intro y
    rw [dens_eq, dens, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint : Integrable (fun y : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 8) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF _ _)
        (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    refine hint.congr (Eventually.of_forall fun y => ?_)
    simp only [toReal_gaussianPDF]
    rw [← e, mul_comm]
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← div_eq_inv_mul, ← Real.sqrt_div' _ (by positivity)]
    have : Real.pi / (1 / 8) / (2 * Real.pi) = 2 ^ 2 := by
      have := Real.pi_pos; field_simp; norm_num
    rw [this]; exact Real.sqrt_sq (by norm_num)

/-- the sum of the squares of five standard normals exceeds 16 with probability below 8% -/
theorem five_sq (d : ℕ) : (stdG d).real
    {g | 16 ≤ ∑ i : Fin d, if (i : ℕ) < 5 then g i ^ 2 else 0} ≤ 8 / 100 := by
  obtain ⟨hint, hval⟩ := exp_sq_integral
  let F : Fin d → ℝ → ℝ := fun i y => if (i : ℕ) < 5 then Real.exp (3 / 8 * y ^ 2) else 1
  have hFi : ∀ i, Integrable (F i) (gaussianReal 0 1) := fun i => by
    simp only [F]; split_ifs
    · exact hint
    · exact integrable_const _
  have hI : Integrable (fun g : Fin d → ℝ => ∏ i, F i (g i)) (stdG d) :=
    Integrable.fintype_prod_dep hFi
  have hv : ∫ g, ∏ i, F i (g i) ∂(stdG d) ≤ 32 := by
    unfold stdG
    rw [integral_fintype_prod_eq_prod]
    have h1 : ∀ i, ∫ y, F i y ∂(gaussianReal 0 1) = if (i : ℕ) < 5 then 2 else 1 := fun i => by
      simp only [F]; split_ifs
      · exact hval
      · simp
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    calc (2 : ℝ) ^ _ ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (card_five d)
      _ = 32 := by norm_num
  have hF : ∀ g : Fin d → ℝ, ∏ i, F i (g i) =
      Real.exp (3 / 8 * ∑ i : Fin d, if (i : ℕ) < 5 then g i ^ 2 else 0) := by
    intro g
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [F]; split_ifs <;> simp
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := stdG d)
    (Eventually.of_forall fun g => Finset.prod_nonneg fun i _ => by
      simp only [F]; split_ifs <;> positivity) hI (Real.exp 6)
  have hsub : (stdG d).real {g | 16 ≤ ∑ i : Fin d, if (i : ℕ) < 5 then g i ^ 2 else 0} ≤
      (stdG d).real {g | Real.exp 6 ≤ ∏ i, F i (g i)} := by
    refine measureReal_mono fun g hg => ?_
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [hF]
    apply Real.exp_le_exp.2; linarith
  have h400 : (400 : ℝ) ≤ Real.exp 6 := by
    have h1 := Real.exp_one_gt_d9
    have h2 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc (400 : ℝ) ≤ 2.718 ^ 6 := by norm_num
      _ ≤ _ := by gcongr; linarith
  have h5 : 400 * (stdG d).real {g | Real.exp 6 ≤ ∏ i, F i (g i)} ≤ 32 := by
    refine le_trans ?_ (hmk.trans hv)
    gcongr
  linarith

/-- with threshold about `√(2 log d)` all `d` noises are below it -/
theorem box_small : ∀ᶠ d : ℕ in atTop, 2 ≤ √(2 * Real.log d) ∧
    ∀ z : ℝ, √(2 * Real.log d) - 1 / √(2 * Real.log d) ≤ z →
      0 ≤ z ∧ d * (2 * (1 - Phi z)) ≤ 1 / 100 := by
  have h1 : Tendsto (fun d : ℕ => √(2 * Real.log d)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (log_tendsto.const_mul_atTop (by norm_num))
  filter_upwards [h1.eventually_ge_atTop 1200, eventually_gt_atTop 0] with d hd hd0
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  set l := √(2 * Real.log d) with hl
  have hlog : 0 < 2 * Real.log d := by
    by_contra! h
    rw [hl, Real.sqrt_eq_zero_of_nonpos h] at hd; norm_num at hd
  have hl2 : l ^ 2 = 2 * Real.log d := Real.sq_sqrt hlog.le
  have hl0 : 0 < l := by linarith
  refine ⟨by linarith, fun z hz => ?_⟩
  have h2 : 1 / l ≤ 1 := by rw [div_le_one hl0]; linarith
  set z₀ := l - 1 / l with hz₀
  have hz0 : l / 2 ≤ z₀ := by linarith
  have hz0' : 0 < z₀ := by linarith
  refine ⟨by linarith, ?_⟩
  have h3 : 1 - Phi z ≤ 1 - Phi z₀ := by linarith [Phi_strictMono.monotone hz]
  have h4 := mills_upper z₀
  have h5 : dens z₀ ≤ 3 / d := by
    have e : z₀ ^ 2 = l ^ 2 - 2 + (1 / l) ^ 2 := by rw [hz₀]; field_simp; ring
    have h6 : Real.exp (-z₀ ^ 2 / 2) ≤ Real.exp 1 * (d : ℝ)⁻¹ := by
      rw [← Real.exp_log hd0', ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith [sq_nonneg (1 / l)]
    have h7 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
      apply inv_le_one_of_one_le₀
      rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
    unfold dens
    calc _ ≤ 1 * (Real.exp 1 * (d : ℝ)⁻¹) := by gcongr
      _ ≤ 3 / d := by
          rw [one_mul, div_eq_mul_inv]
          have := Real.exp_one_lt_d9
          gcongr; linarith
  have h6 : z₀ * (d * (1 - Phi z₀)) ≤ 3 := by
    have h7 : (d : ℝ) * (z₀ * (1 - Phi z₀)) ≤ d * (3 / d) := by gcongr; exact h4.trans h5
    have h8 : (d : ℝ) * (3 / d) = 3 := by field_simp
    linarith
  have h7 : 0 ≤ (d : ℝ) * (1 - Phi z₀) := mul_nonneg hd0'.le (by linarith [Phi_le_one z₀])
  have h8 : (d : ℝ) * (1 - Phi z₀) ≤ 1 / 200 := by nlinarith
  have h9 : (d : ℝ) * (1 - Phi z) ≤ d * (1 - Phi z₀) := by gcongr
  linarith

theorem easy_truth : ∀ᶠ d : ℕ in atTop, ∀ μ : Fin d → ℝ,
    (∀ i : Fin d, (i : ℕ) < 5 → |μ i| = Real.log d) → (∀ i : Fin d, ¬ (i : ℕ) < 5 → μ i = 0) →
    needed (thresholdChance μ) ≤ 16 := by
  filter_upwards [box_small, eventually_gt_atTop 0] with d hd hd0 μ hμ1 hμ0
  obtain ⟨hl2, hbox⟩ := hd
  set l := √(2 * Real.log d) with hl
  have hl0 : 0 < l := by linarith
  have hlog : 0 < 2 * Real.log d := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h] at hl; linarith
  have hlsq : l ^ 2 = 2 * Real.log d := Real.sq_sqrt hlog.le
  obtain ⟨-, hb⟩ := hbox l (by have : 0 < 1 / l := by positivity
                               linarith)
  refine needed_le _ 16 (by norm_num) fun n hn => ?_
  have hn1 : 1 ≤ n := by omega
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hs4 : 4 ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  rw [threshold_event μ n hn1]
  set E := {g : Fin d → ℝ | ∀ i, |g i| ≤ l} with hE
  set Q := {g : Fin d → ℝ | 16 ≤ ∑ i : Fin d, if (i : ℕ) < 5 then g i ^ 2 else 0} with hQ
  set G := {g : Fin d → ℝ | ∑ i, (thr d n (μ i + g i / √n) - μ i) ^ 2 ≤ 1} with hG
  have hsub : E ⊆ G ∪ Q := by
    intro g hg
    by_cases hq : g ∈ Q
    · exact Or.inr hq
    left
    simp only [hQ, Set.mem_ofPred_eq, not_le] at hq
    simp only [hE, Set.mem_ofPred_eq] at hg
    have h1 : ∀ i, (thr d n (μ i + g i / √n) - μ i) ^ 2 =
        (if (i : ℕ) < 5 then g i ^ 2 else 0) / n := by
      intro i
      have hgi : |g i / √n| ≤ l / √n := by
        rw [abs_div, abs_of_pos hs]; have := hg i; gcongr
      have hth : √(2 * Real.log d / n) = l / √n := Real.sqrt_div' _ hn0.le
      by_cases h5 : (i : ℕ) < 5
      · rw [ite_eq_left h5]
        have h2 : l / √n < |μ i + g i / √n| := by
          have h3 := abs_sub_abs_le_abs_sub (μ i) (-(g i / √n))
          rw [abs_neg, sub_neg_eq_add, hμ1 i h5] at h3
          have h4 : 2 * (l / √n) < Real.log d := by
            have h6 : l / √n ≤ l / 4 := by gcongr
            nlinarith
          linarith
        rw [thr, hth, ite_eq_left h2, add_sub_cancel_left, div_pow, hss]
      · rw [ite_eq_right h5, hμ0 i h5, zero_add, thr, hth, ite_eq_right (not_lt.2 hgi)]
        simp
    simp only [hG, Set.mem_ofPred_eq]
    simp_rw [h1]
    rw [← Finset.sum_div, div_le_one hn0]
    linarith
  have h1 := stdG_box d l hl0.le
  have h2 := five_sq d
  have h3 : (stdG d).real E ≤ (stdG d).real G + (stdG d).real Q :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith

theorem hard_truth (n : ℕ) (hn : 1 ≤ n) : ∀ᶠ d : ℕ in atTop, ∀ μ : Fin d → ℝ,
    (∀ i : Fin d, ¬ (i : ℕ) < 5 → |μ i| = √(2 / (d - 5))) → thresholdChance μ n < 9 / 10 := by
  have hlim : Tendsto (fun d : ℕ => Real.log d / (d : ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  filter_upwards [box_small, eventually_ge_atTop 10,
    hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (8 * n) by positivity))]
    with d hd hd10 hdl μ hμ
  obtain ⟨hl2, hbox⟩ := hd
  have hd10' : (10 : ℝ) ≤ d := by exact_mod_cast hd10
  have hD : 0 < (d : ℝ) - 5 := by linarith
  set l := √(2 * Real.log d) with hl
  set t := √(2 / ((d : ℝ) - 5)) with ht
  have hl0 : 0 < l := by linarith
  have hlog : 0 < 2 * Real.log d := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h] at hl; linarith
  have hlsq : l ^ 2 = 2 * Real.log d := Real.sq_sqrt hlog.le
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = 2 / ((d : ℝ) - 5) := Real.sq_sqrt (by positivity)
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hsmall : √(n : ℝ) * t ≤ 1 / l := by
    rw [le_div_iff₀ hl0]
    have h1 : (√(n : ℝ) * t * l) ^ 2 ≤ 1 := by
      rw [mul_pow, mul_pow, hss, htsq, hlsq]
      rw [div_lt_div_iff₀ (by linarith) (by positivity)] at hdl
      have e : (n : ℝ) * (2 / (d - 5)) * (2 * Real.log d) = 4 * n * Real.log d / (d - 5) := by
        field_simp; ring
      rw [e, div_le_one hD]
      nlinarith
    exact (abs_le_one_iff_mul_self_le_one.2 (by nlinarith) |> abs_le.1).2
  obtain ⟨hz0, hb⟩ := hbox (l - √n * t) (by linarith)
  rw [threshold_event μ n hn]
  have hbx := stdG_box d (l - √n * t) hz0
  set E := {g : Fin d → ℝ | ∀ i, |g i| ≤ l - √n * t} with hE
  have hEm : MeasurableSet E := by
    rw [hE, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const
  have hsub : {g : Fin d → ℝ | ∑ i, (thr d n (μ i + g i / √n) - μ i) ^ 2 ≤ 1} ⊆ Eᶜ := by
    intro g hg hgE
    simp only [Set.mem_ofPred_eq] at hg
    simp only [hE, Set.mem_ofPred_eq] at hgE
    have hth : √(2 * Real.log d / n) = l / √n := Real.sqrt_div' _ hn0.le
    have h1 : ∀ i : Fin d, (if (i : ℕ) < 5 then 0 else t ^ 2) ≤
        (thr d n (μ i + g i / √n) - μ i) ^ 2 := by
      intro i
      split_ifs with h5
      · positivity
      · have h2 : |μ i + g i / √n| ≤ l / √n := by
          calc _ ≤ |μ i| + |g i / √n| := abs_add_le _ _
            _ ≤ t + (l - √n * t) / √n := by
                rw [hμ i h5, abs_div, abs_of_pos hs]; have := hgE i; gcongr
            _ = l / √n := by field_simp; ring
        rw [thr, hth, ite_eq_right (not_lt.2 h2), zero_sub, neg_sq, ← sq_abs (μ i), hμ i h5]
    have h2 := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i).trans hg
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul] at h2
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun i : Fin d => (i : ℕ) < 5)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have h4 := card_five d
    have h5 : (d : ℝ) - 5 ≤ (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card := by
      have h6 : d ≤ (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card + 5 := by omega
      have h7 : (d : ℝ) ≤ (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card + 5 := by
        exact_mod_cast h6
      linarith
    have h6 : ((d : ℝ) - 5) * t ^ 2 = 2 := by rw [htsq]; field_simp
    have h7 : ((d : ℝ) - 5) * t ^ 2 ≤
        (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card * t ^ 2 := by gcongr
    linarith
  have h1 := (measureReal_mono (μ := stdG d) hsub)
  rw [probReal_compl_eq_one_sub hEm] at h1
  linarith

/-- flipping signs does not change the law of the standard normal vector -/
theorem stdG_flip {d : ℕ} (e : Fin d → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    MeasurePreserving (fun (g : Fin d → ℝ) i => e i * g i) (stdG d) (stdG d) := by
  refine ⟨by fun_prop, ?_⟩
  unfold stdG
  rw [Measure.pi_map_pi (f := fun i (y : ℝ) => e i * y) (fun i => by fun_prop)]
  congr 1
  ext1 i
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    rcases he i with h | h <;> simp [h]

theorem thr_flip (d n : ℕ) (e a : ℝ) (he : e = 1 ∨ e = -1) : thr d n (e * a) = e * thr d n a := by
  unfold thr
  rcases he with rfl | rfl
  · simp
  · rw [neg_one_mul, abs_neg]; split_ifs <;> simp

theorem chance_flip {d : ℕ} (e μ : Fin d → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (n : ℕ) (hn : 1 ≤ n) :
    thresholdChance (fun i => e i * μ i) n = thresholdChance μ n := by
  rw [threshold_event _ n hn, threshold_event _ n hn]
  have hm : MeasurableSet {g : Fin d → ℝ |
      ∑ i, (thr d n (e i * μ i + g i / √n) - e i * μ i) ^ 2 ≤ 1} := by
    refine measurableSet_le (Finset.measurable_sum _ fun i _ => ?_) measurable_const
    exact (((thr_meas d n).comp (by fun_prop)).sub_const _).pow_const 2
  rw [← (stdG_flip e he).measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext g
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have h : ∀ i, (thr d n (e i * μ i + e i * g i / √n) - e i * μ i) ^ 2 =
      (thr d n (μ i + g i / √n) - μ i) ^ 2 := by
    intro i
    have h1 : e i * μ i + e i * g i / √n = e i * (μ i + g i / √n) := by ring
    rw [h1, thr_flip _ _ _ _ (he i), ← mul_sub, mul_pow]
    rcases he i with h | h <;> rw [h] <;> ring
  simp_rw [h]

/-- all the hard truths have the same needed size -/
theorem needed_small (d : ℕ) (s : Fin d → Bool) : needed (thresholdChance (withSmall d s)) =
    needed (thresholdChance (withSmall d fun _ => true)) := by
  have e : withSmall d s = fun i : Fin d => (if (i : ℕ) < 5 then 1 else if s i then 1 else -1) *
      withSmall d (fun _ => true) i := by
    ext i
    simp only [withSmall]
    by_cases h : (i : ℕ) < 5 <;> simp [h]
  unfold needed
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hn => forall_congr' fun k => imp_congr_right fun hk => ?_
  rw [e, chance_flip _ _ (fun i => by split_ifs <;> simp) k (hn.trans hk)]

/-- the test statistic for the small effects -/
def smallStat (d m : ℕ) (a : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, if (i : ℕ) < 5 then 0 else a i ^ 2 - 1 / m

theorem smallStat_meas (d m : ℕ) : Measurable (smallStat d m) := by
  unfold smallStat
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs <;> fun_prop

theorem test_bound : ∃ V : ℝ, 0 < V ∧ ∀ d m : ℕ, 1 ≤ m → ∀ μ : Fin d → ℝ, ∀ S : ℝ,
    S = (∑ i : Fin d, if (i : ℕ) < 5 then 0 else μ i ^ 2) →
    1 - (8 * S / m + V * d / m ^ 2) ≤
      (rounds μ m).real {x | (fun i => average x i) ∈ {a | |smallStat d m a - S| < 1}} := by
  obtain ⟨hint, hm1, hm2⟩ := std_moments
  have hint4 : Integrable (fun y : ℝ => (y ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
    have : (fun y : ℝ => (y ^ 2 - 1) ^ 2) = fun y => y ^ 4 - 2 * y ^ 2 + 1 := by ext y; ring
    rw [this]
    exact ((hint 4).sub ((hint 2).const_mul 2)).add (integrable_const _)
  set W := ∫ y : ℝ, (y ^ 2 - 1) ^ 2 ∂(gaussianReal 0 1) with hW
  have hW0 : 0 ≤ W := integral_nonneg fun y => sq_nonneg _
  refine ⟨2 * W + 1, by linarith, fun d m hm μ S hS => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hss : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm0.le
  have hint1 : Integrable (fun y : ℝ => y) (gaussianReal 0 1) := by simpa using hint 1
  set ν : Fin d → ℝ := fun i => if (i : ℕ) < 5 then 0 else μ i with hν
  set b : Fin d → ℝ := fun i => if (i : ℕ) < 5 then 0 else 1 / m with hb
  have hb2 : ∀ i, b i ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
    intro i; simp only [hb]; split_ifs
    · rw [zero_pow two_ne_zero]; positivity
    · rw [div_pow, one_pow]
  have hSν : S = ∑ i, ν i ^ 2 := by
    rw [hS]; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hν]; split_ifs <;> simp
  let Y : Fin d → ℝ → ℝ := fun i y => 2 * ν i / √m * y + b i * (y ^ 2 - 1)
  have hYle : ∀ i y, Y i y ^ 2 ≤ 8 * ν i ^ 2 / m * y ^ 2 + 2 / m ^ 2 * (y ^ 2 - 1) ^ 2 := by
    intro i y
    have e : 8 * ν i ^ 2 / m * y ^ 2 = 2 * (2 * ν i / √m * y) ^ 2 := by
      rw [mul_pow, div_pow, hss]; ring
    have e2 : 2 * (b i * (y ^ 2 - 1)) ^ 2 ≤ 2 / (m : ℝ) ^ 2 * (y ^ 2 - 1) ^ 2 := by
      calc _ = 2 * b i ^ 2 * (y ^ 2 - 1) ^ 2 := by ring
        _ ≤ 2 * (1 / (m : ℝ) ^ 2) * (y ^ 2 - 1) ^ 2 := by gcongr; exact hb2 i
        _ = _ := by ring
    rw [e]
    refine le_trans ?_ (add_le_add_right e2 _)
    simp only [Y]
    nlinarith [sq_nonneg (2 * ν i / √m * y - b i * (y ^ 2 - 1))]
  have hIb : ∀ i, Integrable (fun y => 8 * ν i ^ 2 / m * y ^ 2 + 2 / m ^ 2 * (y ^ 2 - 1) ^ 2)
      (gaussianReal 0 1) := fun i => ((hint 2).const_mul _).add (hint4.const_mul _)
  have hYm : ∀ i, Measurable (Y i) := fun i => by fun_prop
  have hY2 : ∀ i, Integrable (fun y => Y i y ^ 2) (gaussianReal 0 1) := fun i =>
    (hIb i).mono' (by fun_prop) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hYle i y)
  have hY0 : ∀ i, ∫ y, Y i y ∂(gaussianReal 0 1) = 0 := fun i => by
    have h1 : Integrable (fun y : ℝ => y ^ 2 - 1) (gaussianReal 0 1) :=
      (hint 2).sub (integrable_const _)
    simp only [Y]
    rw [integral_add (hint1.const_mul _) (h1.const_mul _), integral_const_mul, integral_const_mul,
      hm1, integral_sub (hint 2) (integrable_const _), hm2]
    simp
  have hsum : ∑ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1) ≤ 8 * S / m + (2 * W + 1) * d / m ^ 2 := by
    have h1 : ∀ i, ∫ y, Y i y ^ 2 ∂(gaussianReal 0 1) ≤ 8 * ν i ^ 2 / m + 2 / m ^ 2 * W := by
      intro i
      refine (integral_mono (hY2 i) (hIb i) (hYle i)).trans_eq ?_
      rw [integral_add ((hint 2).const_mul _) (hint4.const_mul _), integral_const_mul,
        integral_const_mul, hm2, mul_one]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    rw [hSν, Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_div, ← Finset.mul_sum,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (d : ℝ) * (2 / m ^ 2 * W) = 2 * W * d / m ^ 2 := by ring
    rw [h3]
    gcongr
    linarith
  have hch := cheb Y hYm hY2 hY0 1 one_pos
  have hset : MeasurableSet {a : Fin d → ℝ | |smallStat d m a - S| < 1} :=
    measurableSet_lt ((smallStat_meas d m).sub_const S).abs measurable_const
  rw [avg_event μ m hm _ hset]
  have hseteq : {g : Fin d → ℝ | (fun i => μ i + g i / √m) ∈
      {a : Fin d → ℝ | |smallStat d m a - S| < 1}} = {g | |∑ i, Y i (g i)| < 1} := by
    ext g
    simp only [Set.mem_ofPred_eq]
    have e : smallStat d m (fun i => μ i + g i / √m) - S = ∑ i, Y i (g i) := by
      rw [hSν, smallStat, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Y, hν, hb]
      split_ifs
      · simp
      · have : (g i / √m) ^ 2 = 1 / m * g i ^ 2 := by rw [div_pow, hss]; ring
        rw [add_sq, this]; ring
    rw [e]
  rw [hseteq]
  rw [one_pow, div_one] at hch
  linarith

/-- the small effects have total square about 2 -/
theorem small_sum (d : ℕ) (hd : 10 ≤ d) (s : Fin d → Bool) :
    2 ≤ (∑ i : Fin d, if (i : ℕ) < 5 then 0 else withSmall d s i ^ 2) ∧
      (∑ i : Fin d, if (i : ℕ) < 5 then 0 else withSmall d s i ^ 2) ≤ 4 := by
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hD : 0 < (d : ℝ) - 5 := by linarith
  set t := √(2 / ((d : ℝ) - 5)) with ht
  have htsq : t ^ 2 = 2 / ((d : ℝ) - 5) := Real.sq_sqrt (by positivity)
  have e : (∑ i : Fin d, if (i : ℕ) < 5 then 0 else withSmall d s i ^ 2) =
      ∑ i : Fin d, if (i : ℕ) < 5 then 0 else t ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : (i : ℕ) < 5
    · simp [h]
    · simp only [withSmall, h, ite_false]
      split_ifs <;> ring
  rw [e]
  constructor
  · rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun i : Fin d => (i : ℕ) < 5)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have h4 := card_five d
    have h5 : (d : ℝ) - 5 ≤ (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card := by
      have h6 : d ≤ (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card + 5 := by omega
      have h7 : (d : ℝ) ≤ (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card + 5 := by
        exact_mod_cast h6
      linarith
    have h6 : ((d : ℝ) - 5) * t ^ 2 = 2 := by rw [htsq]; field_simp
    have h7 : ((d : ℝ) - 5) * t ^ 2 ≤
        (Finset.univ.filter fun i : Fin d => ¬ (i : ℕ) < 5).card * t ^ 2 := by gcongr
    linarith
  · calc (∑ i : Fin d, if (i : ℕ) < 5 then 0 else t ^ 2) ≤ ∑ _i : Fin d, t ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · positivity
          · exact le_rfl
      _ = d * (2 / ((d : ℝ) - 5)) := by simp [htsq]
      _ ≤ 4 := by
          rw [mul_div_assoc', div_le_iff₀ hD]; linarith

/-- about `√d` rounds are enough to tell the two scenarios apart -/
theorem scenarios_enough : ∃ K : ℝ, ∀ C : ℝ, 1 ≤ C → ∀ d : ℕ, 10 ≤ d → ∀ m : ℕ, K * √d ≤ m →
    Forecastable C (thresholdChance (d := d)) (scenarios d) m := by
  classical
  obtain ⟨V, hV, hbd⟩ := test_bound
  refine ⟨640 + 20 * V, fun C hC d hd m hKm => ?_⟩
  have hd' : (10 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hsd1 : 1 ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; linarith
  have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0.le
  have hm640 : (640 : ℝ) ≤ m := by nlinarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hm : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  have hVm : V * d / (m : ℝ) ^ 2 ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((640 + 20 * V) * √d) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
    rw [mul_pow, hss] at h1
    have h2 : 20 * V ≤ (640 + 20 * V) ^ 2 := by nlinarith
    have h3 : 20 * V * d ≤ (640 + 20 * V) ^ 2 * d := by gcongr
    linarith
  have h8 : ∀ S : ℝ, S ≤ 4 → 8 * S / (m : ℝ) ≤ 1 / 20 := by
    intro S hS
    rw [div_le_iff₀ hm0]; linarith
  have hC' : ∀ N : ℕ, (N : ℝ) ≤ C * N := fun N => le_mul_of_one_le_left (Nat.cast_nonneg N) hC
  refine forecast_of C _ _ (fun a => if smallStat d m a ≤ 1 then
    needed (thresholdChance (fiveLarge d)) else
    needed (thresholdChance (withSmall d fun _ => true)))
    (Measurable.ite (measurableSet_le (smallStat_meas d m) measurable_const)
      measurable_const measurable_const) fun μ hμ => ?_
  rcases hμ with rfl | ⟨s, rfl⟩
  · have h1 := hbd d m hm (fiveLarge d) 0 (by
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : (i : ℕ) < 5 <;> simp [fiveLarge, h])
    refine le_trans ?_ (h1.trans (measureReal_mono ?_))
    · have := h8 0 (by norm_num); linarith
    · intro x hx
      simp only [Set.mem_ofPred_eq, sub_zero] at hx ⊢
      rw [ite_eq_left (abs_lt.1 hx).2.le]
      exact ⟨le_rfl, hC' _⟩
  · obtain ⟨hs1, hs2⟩ := small_sum d hd s
    have h1 := hbd d m hm (withSmall d s) _ rfl
    refine le_trans ?_ (h1.trans (measureReal_mono ?_))
    · have := h8 _ hs2; linarith
    · intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      have h2 := (abs_lt.1 hx).1
      rw [ite_eq_right (not_le.2 (by linarith)), needed_small d s]
      exact ⟨le_rfl, hC' _⟩

/-- a known shift of the truth can be added to the readings -/
theorem forecast_shift {d m : ℕ} (C : ℝ) (chance : (Fin d → ℝ) → ℕ → ℝ) (S : Set (Fin d → ℝ))
    (v : Fin d → ℝ) (hF : Forecastable C chance S m) :
    Forecastable C (fun μ => chance fun i => μ i + v i) {μ | (fun i => μ i + v i) ∈ S} m := by
  obtain ⟨κ, hκ, h⟩ := hF
  have hT : Measurable fun (x : Fin m → Fin d → ℝ) k i => x k i + v i := by fun_prop
  have hT1 : Measurable fun (y : Fin d → ℝ) i => y i + v i := by fun_prop
  refine ⟨κ.comap _ hT, inferInstance, fun μ hμ => ?_⟩
  refine (h _ hμ).trans_eq ?_
  have hlaw : rounds (fun i => μ i + v i) m =
      (rounds μ m).map fun (x : Fin m → Fin d → ℝ) k i => x k i + v i := by
    unfold rounds
    rw [Measure.pi_map_pi (f := fun (_ : Fin m) (y : Fin d → ℝ) i => y i + v i)
      (fun k => hT1.aemeasurable)]
    congr 1
    ext1 k
    rw [Measure.pi_map_pi (f := fun i (y : ℝ) => y + v i) (fun i => by fun_prop)]
    congr 1
    ext1 i
    rw [gaussianReal_map_add_const]
  rw [bind_real, bind_real, hlaw]
  refine integral_map hT.aemeasurable ?_
  exact (κ.measurable_coe MeasurableSet.of_discrete).ennreal_toReal.aestronglyMeasurable

/-- about `√d` rounds are needed to tell the two scenarios apart -/
theorem scenarios_lower (C : ℝ) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, needed (thresholdChance (fiveLarge d)) ≤ 16 ∧
      ∀ m : ℕ, Forecastable C (thresholdChance (d := d)) (scenarios d) m → c * √d ≤ m := by
  set n₁ := ⌊C * (16 : ℕ)⌋₊ with hn₁
  have hn1 : 1 ≤ n₁ := Nat.one_le_floor_iff _ |>.2 (by push_cast; linarith)
  have hev := easy_truth.and ((hard_truth n₁ hn1).and (eventually_ge_atTop 100))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨1 / 20, by norm_num, d₀, fun d hd => ?_⟩
  obtain ⟨heasy, hhard, hd100⟩ := hd₀ d hd
  have hd100' : (100 : ℝ) ≤ d := by exact_mod_cast hd100
  have hd0 : (0 : ℝ) < d := by linarith
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have h16 : needed (thresholdChance (fiveLarge d)) ≤ 16 :=
    heasy _ (fun i hi => by simp [fiveLarge, hi, abs_of_nonneg hlog])
      (fun i hi => by simp only [fiveLarge]; rw [ite_eq_right hi])
  refine ⟨h16, fun m hF => ?_⟩
  by_contra! hlt
  set t := √(2 / ((d : ℝ) - 5)) with ht
  have hD : 0 < (d : ℝ) - 5 := by linarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = 2 / ((d : ℝ) - 5) := Real.sq_sqrt (by positivity)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0.le
  -- the two kinds of truths, after the shift
  have hP : ∀ f : Fin d → Bool × Bool,
      (∀ i : Fin d, (if (i : ℕ) < 5 then (if (f i).1 then (1 : ℝ) else 0) else
        (if (f i).1 then 0 else 1)) ≠ 0) →
      (fun i : Fin d => sg (f i).2 (if (i : ℕ) < 5 then 0 else if (f i).1 then t else 0) +
        if (i : ℕ) < 5 then Real.log d else 0) = fiveLarge d := by
    intro f hf
    ext i
    have h1 := hf i
    by_cases hi : (i : ℕ) < 5
    · simp [fiveLarge, sg, hi]
    · cases h2 : (f i).1
      · simp [fiveLarge, sg, hi]
      · rw [h2] at h1; simp [hi] at h1
  have hQ : ∀ f : Fin d → Bool × Bool, (∀ i : Fin d, (if (f i).1 then (1 : ℝ) else 0) ≠ 0) →
      (fun i : Fin d => sg (f i).2 (if (i : ℕ) < 5 then 0 else if (f i).1 then t else 0) +
        if (i : ℕ) < 5 then Real.log d else 0) = withSmall d fun i => (f i).2 := by
    intro f hf
    ext i
    have h1 : (f i).1 = true := by
      by_contra h; exact hf i (by simp [h])
    by_cases hi : (i : ℕ) < 5
    · simp [withSmall, sg, hi]
    · have e : withSmall d (fun i => (f i).2) i = (if (f i).2 then 1 else -1) * t := by
        simp only [withSmall]
        rw [ite_eq_right hi, ht]
      rw [e, ite_eq_right hi, ite_eq_right hi, h1]
      cases (f i).2 <;> simp [sg]
  have h := lower_master C (by linarith) _ _
    (forecast_shift C _ _ (fun i : Fin d => if (i : ℕ) < 5 then Real.log d else 0) hF)
    (fun i a => if (i : ℕ) < 5 then 0 else if a then t else 0)
    (fun i (a : Bool) => if (i : ℕ) < 5 then (if a then 1 else 0) else (if a then 0 else 1))
    (fun i a => if a then 1 else 0)
    (fun _ => t) 16
    (fun i a => by split_ifs <;> norm_num) (fun i a => by split_ifs <;> norm_num)
    (fun i => by by_cases h : (i : ℕ) < 5 <;> simp [h]) (fun i => by simp)
    (fun i a _ => by
      split_ifs
      · simpa using ht0
      · rw [abs_of_nonneg ht0]
      · simpa using ht0)
    (fun f hf => by
      have e := hP f hf
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        rw [e]; exact Set.mem_insert _ _
      · beta_reduce
        rw [e]; exact h16)
    (fun f hf => by
      simp only [Set.mem_ofPred_eq]
      rw [hQ f hf]; exact Set.mem_insert_of_mem _ ⟨_, rfl⟩) (by
      refine le_trans (Finset.sum_nonpos fun f _ => ?_) (by norm_num)
      by_cases hf : ∀ i, (if (f i).1 then (1 : ℝ) else 0) ≠ 0
      · beta_reduce
        rw [hQ f hf, ite_eq_right, mul_zero]
        intro hle
        have h1 : needed (thresholdChance (withSmall d fun i => (f i).2)) ≤ n₁ := Nat.le_floor hle
        have h2 := (needed_spec _ (threshold_needed_exists' _)).2 _ h1
        have h3 := hhard (withSmall d fun i => (f i).2) (fun i hi => by
          simp only [withSmall, hi, ite_false]
          rw [abs_mul, abs_of_nonneg ht0]
          split_ifs <;> simp)
        linarith
      · push Not at hf
        obtain ⟨i, hi⟩ := hf
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_div]), zero_mul])
  -- the distance is small
  have hmt : (m : ℝ) * t ^ 2 ≤ 1 / (5 * √d) := by
    rw [htsq]
    have h1 : (d : ℝ) / 2 ≤ d - 5 := by linarith
    calc (m : ℝ) * (2 / (d - 5)) ≤ (1 / 20 * √d) * (2 / (d / 2)) := by gcongr
      _ = 1 / 5 * (√d / √d ^ 2) := by rw [hss]; field_simp; norm_num
      _ = _ := by field_simp
  have hmt0 : 0 ≤ (m : ℝ) * t ^ 2 := by positivity
  have hsd1 : 1 ≤ √(d : ℝ) := by rw [Real.one_le_sqrt]; linarith
  have hmt1 : (m : ℝ) * t ^ 2 ≤ 1 / 5 := hmt.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hexp : Real.exp (m * t ^ 2 / 2) ≤ 2 := by
    have h1 : Real.exp (m * t ^ 2 / 2) ≤ Real.exp (1 / 2) := by gcongr; linarith
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hterm : ∀ i : Fin d, Real.exp (m * t ^ 2 / 2) *
      coshForm m (fun a : Bool => (if (i : ℕ) < 5 then (if a then (1:ℝ) else 0) else
        (if a then 0 else 1)) - (if a then 1 else 0))
        (fun a => if (i : ℕ) < 5 then 0 else if a then t else 0) ≤
      2 * (1 / (5 * √d)) ^ 2 := by
    intro i
    by_cases hi : (i : ℕ) < 5
    · have : coshForm m (fun a : Bool => (if (i : ℕ) < 5 then (if a then (1:ℝ) else 0) else
        (if a then 0 else 1)) - (if a then 1 else 0))
        (fun a => if (i : ℕ) < 5 then 0 else if a then t else 0) = 0 := by
        simp [coshForm, hi]
      rw [this, mul_zero]; positivity
    · have e : coshForm m (fun a : Bool => (if (i : ℕ) < 5 then (if a then (1:ℝ) else 0) else
        (if a then 0 else 1)) - (if a then 1 else 0))
        (fun a => if (i : ℕ) < 5 then 0 else if a then t else 0) =
          Real.cosh (m * t ^ 2) - 1 := by
        have e1 : (m : ℝ) * t * t = m * t ^ 2 := by ring
        simp [coshForm, hi, e1]; ring
      rw [e]
      have h1 := cosh_small (m * t ^ 2) (by rw [abs_of_nonneg hmt0]; linarith)
      have h2 := Real.one_le_cosh (m * t ^ 2)
      have h3 : (m * t ^ 2) ^ 2 ≤ (1 / (5 * √d)) ^ 2 := by gcongr
      have h4 : 0 ≤ Real.cosh (m * t ^ 2) - 1 := by linarith
      calc _ ≤ 2 * (Real.cosh (m * t ^ 2) - 1) := mul_le_mul_of_nonneg_right hexp h4
        _ ≤ _ := by gcongr; linarith
  have hfin := h.trans_le (Finset.sum_le_sum fun i _ => hterm i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, mul_pow,
    hss] at hfin
  have e : (d : ℝ) * (2 * (1 ^ 2 / (5 ^ 2 * d))) = 2 / 25 := by field_simp; norm_num
  rw [e] at hfin
  norm_num at hfin

theorem forecast_dearer' (C : ℝ) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, needed (thresholdChance (fiveLarge d)) ≤ 16 ∧
      (∀ m : ℕ, Forecastable C (thresholdChance (d := d)) (scenarios d) m → c * √d ≤ m) ∧
      ∀ m : ℕ, K * √d ≤ m → Forecastable C (thresholdChance (d := d)) (scenarios d) m := by
  obtain ⟨K, hK⟩ := scenarios_enough
  obtain ⟨c, hc, d₀, h⟩ := scenarios_lower C hC
  refine ⟨c, hc, K, max d₀ 10, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := h d ((le_max_left _ _).trans hd)
  exact ⟨h1, h2, hK C hC d ((le_max_right _ _).trans hd)⟩

/-! ### The exact quantile and on_line -/

/-- The exact quantile: `Phi (√q) ^ d = 9 / 10`, with its first-order size and tail. -/
theorem quant (η : ℝ) (hη : 0 < η) (hη1 : η < 1) : ∀ᶠ d : ℕ in atTop, ∃ q : ℝ, 0 < q ∧
    Phi (√q) ^ d = 9 / 10 ∧ 2 * (1 - η) * Real.log d ≤ q ∧ q ≤ 3 * Real.log d ∧
    1 / 10 ≤ d * (1 - Phi (√q)) ∧ d * (1 - Phi (√q)) ≤ 1 := by
  filter_upwards [Phi_pow_big (1 / 2) (by norm_num),
    tail_big (1 - η) 1 0 1 (by linarith) (by linarith),
    log_tendsto.eventually_ge_atTop 1, eventually_ge_atTop 1] with d hU hT hL hd
  have hL0 : 0 ≤ 3 * Real.log d := by linarith
  have hcont : ContinuousOn (fun x : ℝ => Phi (√x) ^ d) (Set.Icc 0 (3 * Real.log d)) :=
    ((Phi_cont.comp Real.continuous_sqrt).pow d).continuousOn
  have h0 : Phi (√0) ^ d ≤ 9 / 10 := by
    rw [Real.sqrt_zero, Phi_zero]
    calc ((1 : ℝ) / 2) ^ d ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ ≤ _ := by norm_num
  have h1 : 9 / 10 ≤ Phi (√(3 * Real.log d)) ^ d :=
    hU _ (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hL0]; linarith)
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := intermediate_value_Icc hL0 hcont ⟨h0, h1⟩
  simp only at hq
  have hexp : Real.exp (-1) < 9 / 10 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
  have h2 := pow_Phi_le (√q) d 1 zero_le_one le_rfl
  rw [one_mul, sub_sub_cancel, hq] at h2
  have h3 : (d : ℝ) * (1 - Phi (√q)) ≤ 1 := by
    by_contra! h
    have : Real.exp (-(d * (1 - Phi (√q)))) ≤ Real.exp (-1) := by gcongr
    linarith
  have h4 := pow_Phi_ge (√q) d
  rw [hq] at h4
  have hlow : 2 * (1 - η) * Real.log d ≤ q := by
    by_contra! h
    have h5 := hT (√q) (Real.sqrt_nonneg _) (by rw [Real.sq_sqrt hq0]; linarith)
    rw [Real.rpow_one] at h5
    have h6 : (d : ℝ) * (1 - Phi (√q)) = 1 := le_antisymm h3 h5
    rw [h6] at h2; linarith
  have hqpos : 0 < q := by
    have : 0 < 2 * (1 - η) * Real.log d := by
      have : 0 < 1 - η := by linarith
      positivity
    linarith
  exact ⟨q, hqpos, hq, hlow, hq1, by linarith, h3⟩

theorem quant_le {d : ℕ} {q : ℝ} (hq : Phi (√q) ^ d = 9 / 10) {y : ℝ}
    (hy : 9 / 10 ≤ Phi (√y) ^ d) (hd : d ≠ 0) (hy0 : 0 ≤ y) : q ≤ y := by
  rw [← hq] at hy
  have h1 : Phi (√q) ≤ Phi (√y) := (pow_le_pow_iff_left₀ (Phi_nonneg _) (Phi_nonneg _) hd).1 hy
  exact (Real.sqrt_le_sqrt_iff hy0).1 (Phi_strictMono.le_iff_le.1 h1)

theorem needed_ge_quant {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : Phi (√q) ^ d = 9 / 10) (μ : Fin d → ℝ)
    (hμ : ∀ i, μ i ≠ 0) : q ≤ needed (signChance μ) * ((∑ i, μ i ^ 2) / d) := by
  obtain ⟨h1, h2⟩ := sneeded_spec μ hμ
  rw [signChance_eq μ hμ _ h1] at h2
  exact quant_le hq (h2.trans (prod_Phi_le hd _ (by positivity) μ)) hd.ne' (by positivity)

theorem prod_ge_one_sub_sum {ι : Type*} (s : Finset ι) (t : ι → ℝ) (h0 : ∀ i, 0 ≤ t i)
    (h1 : ∀ i, t i ≤ 1) : 1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h2 : ∏ i ∈ s, (1 - t i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => by linarith [h1 i]) fun i _ => by linarith [h0 i]
    have h3 : 0 ≤ ∏ i ∈ s, (1 - t i) := Finset.prod_nonneg fun i _ => by linarith [h1 i]
    nlinarith [h0 a, h1 a]

/-- the tail slightly below the quantile, compared with the tail at the quantile -/
theorem tail_ratio (q δ : ℝ) (hq : 1 ≤ q) (hl : Real.log q ≤ q) (hδ : 0 ≤ δ) :
    1 - Phi (√((1 + δ) * (q - Real.log q / 2))) ≤
      20 * Real.exp (Real.log q / 4 - δ * q / 4) * (1 - Phi (√q)) := by
  set Q := q - Real.log q / 2 with hQ
  have hQ2 : q / 2 ≤ Q := by linarith
  have hQ0 : 0 < Q := by linarith
  set y := (1 + δ) * Q with hy
  have hyQ : Q ≤ y := by nlinarith
  have hy0 : 0 < y := by linarith
  have hsy : 0 < √y := Real.sqrt_pos.2 hy0
  have hsq : 0 < √q := Real.sqrt_pos.2 (by linarith)
  have h1 := mills_upper (√y)
  have h2 := mills_lower (√q) (by rw [Real.one_le_sqrt]; exact hq)
  have h3 : √q ≤ 2 * √y := by
    rw [show (2 : ℝ) = √4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt; linarith
  have h4 : dens (√y) ≤ Real.exp (Real.log q / 4 - δ * q / 4) * dens (√q) := by
    unfold dens
    rw [mul_left_comm, ← Real.exp_add, Real.sq_sqrt hy0.le, Real.sq_sqrt (by linarith)]
    gcongr
    have : δ * (q / 2) ≤ δ * Q := by gcongr
    have e : y = Q + δ * Q := by rw [hy]; ring
    rw [e]; linarith
  set E := Real.exp (Real.log q / 4 - δ * q / 4)
  have hE : 0 < E := Real.exp_pos _
  rw [div_le_iff₀ (by positivity)] at h2
  have h5 : √y * (1 - Phi (√y)) ≤ √y * (20 * E * (1 - Phi (√q))) := by
    have h6 : 0 ≤ 1 - Phi (√q) := by linarith [Phi_le_one (√q)]
    calc _ ≤ E * dens (√q) := h1.trans h4
      _ ≤ E * ((1 - Phi (√q)) * (10 * √q)) := by gcongr
      _ ≤ E * ((1 - Phi (√q)) * (10 * (2 * √y))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h5 hsy

theorem claim_exponent (C η L q Q : ℝ) (hC : 1 < C) (hη : 0 < η) (hη2 : η < 1 / 2)
    (hκ0 : 0 < (C + 1) / 2 * (1 - η) ^ 2 - 1) (hq0 : 0 < q) (hqd : 2 * (1 - η) * L ≤ q)
    (hQ1 : (1 - η) * q ≤ Q) (hqκ : 3 * (20 / ((C + 1) / 2 * (1 - η) ^ 2 - 1)) ≤ q) :
    L + 19 ≤ (C + 1) * Q / 4 := by
  set κ := (C + 1) / 2 * (1 - η) ^ 2 - 1 with hκ
  have hη1 : 0 < 1 - η := by linarith
  have h6 : (1 + κ) * (q / (2 * (1 - η))) ≤ (C + 1) * Q / 4 := by
    calc (1 + κ) * (q / (2 * (1 - η))) = (C + 1) / 4 * ((1 - η) * q) := by
          rw [hκ]; field_simp; ring
      _ ≤ (C + 1) / 4 * Q := by gcongr
      _ = _ := by ring
  have h7 : L ≤ q / (2 * (1 - η)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h8 : q / 2 ≤ q / (2 * (1 - η)) := by
    apply div_le_div_of_nonneg_left hq0.le (by positivity); linarith
  have h9 : 20 ≤ κ * (q / 3) := by
    have : 20 / κ ≤ q / 3 := by linarith
    rw [div_le_iff₀ hκ0] at this; linarith
  have h10 : κ * (q / 3) ≤ κ * (q / (2 * (1 - η))) :=
    mul_le_mul_of_nonneg_left (by linarith) hκ0.le
  linarith

theorem claim_small (S d δ w q T : ℝ) (hδ0 : 0 ≤ δ) (hw : 0 < w) (hq1 : 1 ≤ q) (hT0 : 0 ≤ T)
    (hcount : S * w ≤ d * δ) (hqT : d * T ≤ 1) (hlq2 : 2 * (1600 / w) ≤ Real.log q) :
    S * (20 * Real.exp (Real.log q / 4 - δ * q / 4) * T) ≤ 1 / 20 := by
  have hq0 : 0 < q := by linarith
  have h1 : S ≤ d * δ / w := by rw [le_div_iff₀ hw]; exact hcount
  have h2 : δ * q / 4 * Real.exp (-(δ * q / 4)) ≤ 1 := by
    have h3 := Real.add_one_le_exp (δ * q / 4)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
  have h2' : 0 ≤ δ * q / 4 * Real.exp (-(δ * q / 4)) := by positivity
  have hEe : Real.exp (Real.log q / 4 - δ * q / 4) =
      Real.exp (Real.log q / 4) * Real.exp (-(δ * q / 4)) := by
    rw [← Real.exp_add]; congr 1
  rw [hEe]
  have h3 : Real.exp (Real.log q / 4) * (1600 / w) ≤ q := by
    have h4 : 1600 / w ≤ Real.exp (Real.log q / 2) := by
      have := Real.add_one_le_exp (Real.log q / 2); linarith
    calc _ ≤ Real.exp (Real.log q / 4) * Real.exp (Real.log q / 2) := by gcongr
      _ = Real.exp (Real.log q * (3 / 4)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Real.log q) := by
          apply Real.exp_le_exp.2
          have : 0 ≤ Real.log q := Real.log_nonneg hq1
          linarith
      _ = q := Real.exp_log hq0
  set e₁ := Real.exp (Real.log q / 4)
  set e₂ := Real.exp (-(δ * q / 4))
  have he₁ : 0 < e₁ := Real.exp_pos _
  have he₂ : 0 < e₂ := Real.exp_pos _
  calc S * (20 * (e₁ * e₂) * T) ≤ d * δ / w * (20 * (e₁ * e₂) * T) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 20 * δ / w * (e₁ * e₂) * (d * T) := by ring
    _ ≤ 20 * δ / w * (e₁ * e₂) * 1 := mul_le_mul_of_nonneg_left hqT (by positivity)
    _ = (δ * q / 4 * e₂) * (e₁ * (1600 / w)) / (20 * q) := by field_simp; ring
    _ ≤ 1 * q / (20 * q) := by gcongr
    _ = 1 / 20 := by field_simp

/-- On the line, `C (q - log q / 2) / M` rounds are enough. -/
theorem on_line_claim (C : ℝ) (hC : 1 < C) : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∃ q₀ : ℝ, ∀ d : ℕ, 0 < d →
    ∀ q : ℝ, q₀ ≤ q → 2 * (1 - η) * Real.log d ≤ q → d * (1 - Phi (√q)) ≤ 1 →
    ∀ μ : Fin d → ℝ, (∀ i, μ i ≠ 0) → (∀ i j, μ i ^ 2 ≤ C * μ j ^ 2) → ∀ n : ℕ, 1 ≤ n →
      C * (q - Real.log q / 2) ≤ n * ((∑ i, μ i ^ 2) / d) → 9 / 10 ≤ signChance μ n := by
  -- choice of η
  obtain ⟨η, hη, hη2, hηC⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ 1 < (C + 1) / 2 * (1 - η) ^ 2 := by
    have hc : ContinuousAt (fun η : ℝ => (C + 1) / 2 * (1 - η) ^ 2) 0 := by fun_prop
    have h0 : 1 < (fun η : ℝ => (C + 1) / 2 * (1 - η) ^ 2) 0 := by
      simp only [sub_zero, one_pow, mul_one]; linarith
    have h1 := (hc.eventually (lt_mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 / 2 :=
      (eventually_lt_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
    obtain ⟨η, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨η, h5, h4, h3⟩
  refine ⟨η, hη, hη2, ?_⟩
  have hη1 : 0 < 1 - η := by linarith
  set κ := (C + 1) / 2 * (1 - η) ^ 2 - 1 with hκ
  have hκ0 : 0 < κ := by linarith
  have hC0 : 0 < C := by linarith
  set z := (1 + 1 / C) / 2 with hz
  have h1C : 1 / C < 1 := by rw [div_lt_one hC0]; exact hC
  have hz1 : 0 < 1 - z := by linarith
  have hCz : C * z = (C + 1) / 2 := by rw [hz]; field_simp
  -- conditions on q
  have hlogo : ∀ᶠ q : ℝ in atTop, Real.log q ≤ 2 * η * q := by
    have := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 2 * η by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with q h1 h2
    simp only [id, Real.norm_eq_abs] at h1
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q)] at h1
    exact (le_abs_self _).trans h1
  have hev := hlogo.and ((eventually_ge_atTop (1 : ℝ)).and
    ((Real.tendsto_log_atTop.eventually_ge_atTop (2 * (1600 / (1 - z)))).and
      (eventually_ge_atTop (3 * (20 / κ)))))
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hev
  refine ⟨q₀, fun d hd q hqq hqd hqT μ hμ hratio n hn hnM => ?_⟩
  obtain ⟨hlq, hq1, hlq2, hqκ⟩ := hq₀ q hqq
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq0 : 0 < q := by linarith
  set M := (∑ i, μ i ^ 2) / d with hM
  have hsqpos : ∀ i, 0 < μ i ^ 2 := fun i => by have := hμ i; positivity
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsum : ∑ i, μ i ^ 2 = d * M := by rw [hM]; field_simp
  have hM0 : 0 < M := div_pos (Finset.sum_pos (fun i _ => hsqpos i) Finset.univ_nonempty) hd0
  set Q := q - Real.log q / 2 with hQ
  have hlq' : Real.log q ≤ q := by nlinarith
  have hQ1 : (1 - η) * q ≤ Q := by rw [hQ]; linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ1
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i => μ i ^ 2)
  -- normalised squares
  set y : Fin d → ℝ := fun i => μ i ^ 2 / M with hy
  have hysum : ∑ i, y i = d := by
    rw [hy, ← Finset.sum_div, hsum]; field_simp
  set δ := C * y i₀ - 1 with hδ
  have hymax : ∀ i, y i ≤ 1 + δ := fun i => by
    have := hratio i i₀
    rw [hδ, add_sub_cancel, hy]; simp only
    rw [← mul_div_assoc]; gcongr
  have hymin : ∀ i, 1 + δ ≤ C * y i := fun i => by
    rw [hδ, add_sub_cancel, hy]; simp only
    have := hi₀ i
    gcongr
  have hδ0 : 0 ≤ δ := by
    have h1 : (d : ℝ) ≤ ∑ _i : Fin d, (1 + δ) := by
      rw [← hysum]; exact Finset.sum_le_sum fun i _ => hymax i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith
  -- comparison of the arguments
  have harg : ∀ i, √(C * y i * Q) ≤ √n * |μ i| := fun i => by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc C * y i * Q = C * Q * (μ i ^ 2 / M) := by rw [hy]; ring
      _ ≤ n * M * (μ i ^ 2 / M) := by gcongr
      _ = _ := by field_simp
  -- bound for every coordinate
  set E := Real.exp (Real.log q / 4 - δ * q / 4) with hE
  set T := 1 - Phi (√q) with hT
  have hT0 : 0 ≤ T := by linarith [Phi_le_one (√q)]
  set F := Real.exp (-((C + 1) * Q / 4)) with hF
  have hcoord : ∀ i, 1 - Phi (√n * |μ i|) ≤ F + (if y i ≤ z then 20 * E * T else 0) := by
    intro i
    have h0 : 1 - Phi (√n * |μ i|) ≤ 1 - Phi (√(C * y i * Q)) := by
      linarith [Phi_strictMono.monotone (harg i)]
    split_ifs with h
    · have h1 : 1 - Phi (√(C * y i * Q)) ≤ 1 - Phi (√((1 + δ) * Q)) := by
        have : √((1 + δ) * Q) ≤ √(C * y i * Q) := by
          apply Real.sqrt_le_sqrt; have := hymin i; gcongr
        linarith [Phi_strictMono.monotone this]
      have h2 := tail_ratio q δ hq1 hlq' hδ0
      have h3 : 0 < F := Real.exp_pos _
      linarith
    · push Not at h
      have h1 : 0 ≤ C * y i * Q := by
        have : 0 ≤ z := by positivity
        have : 0 ≤ y i := by linarith
        positivity
      have h2 := tail_le (√(C * y i * Q)) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt h1] at h2
      have h3 : Real.exp (-(C * y i * Q) / 2) ≤ F := by
        apply Real.exp_le_exp.2
        have h4 : (C + 1) / 2 * Q ≤ C * y i * Q := by rw [← hCz]; gcongr
        linarith
      linarith
  -- the number of small coordinates
  set S := Finset.univ.filter fun i => y i ≤ z with hS
  have hcount : (S.card : ℝ) * (1 - z) ≤ d * δ := by
    calc (S.card : ℝ) * (1 - z) = ∑ _i ∈ S, (1 - z) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S, (1 + δ - y i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have := (Finset.mem_filter.1 hi).2
          linarith
      _ ≤ ∑ i, (1 + δ - y i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => by linarith [hymax i]
      _ = d * δ := by
          rw [Finset.sum_sub_distrib, hysum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
  -- the two sums
  have hpart1 : d * F ≤ 1 / 20 := by
    have h5 : Real.log d + 19 ≤ (C + 1) * Q / 4 :=
      claim_exponent C η (Real.log d) q Q hC hη hη2 hκ0 hq0 hqd hQ1 hqκ
    have h6 : (d : ℝ) * F ≤ Real.exp (-19) := by
      calc (d : ℝ) * F = Real.exp (Real.log d + -((C + 1) * Q / 4)) := by
            rw [Real.exp_add, Real.exp_log hd0]
        _ ≤ _ := by gcongr; linarith
    refine h6.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by have := Real.add_one_le_exp (19 : ℝ); linarith)
  have hpart2 : (S.card : ℝ) * (20 * E * T) ≤ 1 / 20 := by
    exact claim_small S.card d δ (1 - z) q T hδ0 hz1 hq1 hT0 hcount hqT hlq2
  rw [signChance_eq μ hμ n hn]
  have hfin := prod_ge_one_sub_sum Finset.univ (fun i => 1 - Phi (√n * |μ i|))
    (fun i => by linarith [Phi_le_one (√n * |μ i|)]) (fun i => by linarith [Phi_nonneg (√n * |μ i|)])
  simp only [sub_sub_cancel] at hfin
  have hs : ∑ i, (1 - Phi (√n * |μ i|)) ≤ d * F + S.card * (20 * E * T) := by
    refine (Finset.sum_le_sum fun i _ => hcoord i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem log_sq_le_sqrt : ∀ᶠ d : ℕ in atTop, 3 * Real.log d ≤ √(d : ℝ) := by
  have h : Tendsto (fun d : ℕ => Real.log d / (d : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
    eventually_gt_atTop 0] with d h1 h2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast h2
  rw [← Real.sqrt_eq_rpow, div_lt_iff₀ (Real.sqrt_pos.2 hd0)] at h1
  linarith

/-- the concentration bound with `ε = ℓ / (16 q)` -/
theorem on_line_prob (V K x s ℓ q : ℝ) (hV : 0 < V) (hK : 1 ≤ K) (hK2 : 10 * (2048 + 256 * V) ≤ K)
    (hs : 0 < s) (hℓ : 1 ≤ ℓ) (hq : 0 < q) (hqs : q ≤ s) (hx : K * (q / (s * ℓ)) ≤ x) :
    (8 / x + V / x ^ 2) / (s ^ 2 * (ℓ / (16 * q)) ^ 2) ≤ 1 / 10 := by
  have hℓ0 : 0 < ℓ := by linarith
  have hK0 : 0 < K := by linarith
  have hy0 : 0 < K * (q / (s * ℓ)) := by positivity
  calc _ ≤ (8 / (K * (q / (s * ℓ))) + V / (K * (q / (s * ℓ))) ^ 2) /
        (s ^ 2 * (ℓ / (16 * q)) ^ 2) := by gcongr
    _ = 2048 * (q / (s * ℓ)) / K + 256 * V / K ^ 2 := by field_simp; ring
    _ ≤ 2048 * 1 / K + 256 * V / K := by
        gcongr
        · rw [div_le_one (by positivity)]; nlinarith
        · nlinarith
    _ = (2048 + 256 * V) / K := by ring
    _ ≤ 1 / 10 := by rw [div_le_iff₀ hK0]; linarith

/-- the forecast is at most `C q / M` -/
theorem on_line_arith (C B M q ℓ : ℝ) (hC : 0 < C) (hM : 0 < M) (hMB : M ≤ B ^ 2) (hq : 0 < q)
    (hℓ0 : 0 < ℓ) (hℓq : ℓ ≤ q) (hℓB : 16 * B ^ 2 / (5 * C) ≤ ℓ) :
    C * (q - ℓ / 2) * (1 + ℓ / (16 * q)) / ((1 - ℓ / (16 * q)) * M) + 1 ≤ C * q / M := by
  set ε := ℓ / (16 * q) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 16 := by rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεq : ε * q = ℓ / 16 := by rw [hε]; field_simp
  have h1 : (1 + ε) / (1 - ε) ≤ 1 + 3 * ε := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : (q - ℓ / 2) * (1 + 3 * ε) ≤ q - 5 * ℓ / 16 := by nlinarith
  have hMC : M ≤ C * (5 * ℓ / 16) := by
    rw [div_le_iff₀ (by positivity)] at hℓB; linarith
  have hQ : 0 < q - ℓ / 2 := by linarith
  have e : C * (q - ℓ / 2) * (1 + ε) / ((1 - ε) * M) + 1 =
      (C * ((q - ℓ / 2) * ((1 + ε) / (1 - ε))) + M) / M := by
    have : 1 - ε ≠ 0 := by linarith
    field_simp
  rw [e]
  gcongr
  have h3 : (q - ℓ / 2) * ((1 + ε) / (1 - ε)) ≤ q - 5 * ℓ / 16 :=
    (mul_le_mul_of_nonneg_left h1 hQ.le).trans h2
  nlinarith

set_option maxHeartbeats 1000000 in
theorem on_line' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 = C) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤ m →
        Forecastable C signChance (Effects d r B H) m := by
  obtain ⟨V, hV, hstat⟩ := stat_bound
  obtain ⟨η, hη, hη2, q₀, hclaim⟩ := on_line_claim C hC
  have hC0 : 0 < C := by linarith
  have hB0 : 0 < B := by linarith
  set K' := 10 * (2048 + 256 * V) + 1 with hK'
  have hK'1 : 1 ≤ K' := by rw [hK']; nlinarith
  have hlogq : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L ∧ 16 * B ^ 2 / (5 * C) ≤ Real.log L ∧ q₀ ≤ L :=
    (Real.tendsto_log_atTop.eventually_ge_atTop _).and
      ((Real.tendsto_log_atTop.eventually_ge_atTop _).and (eventually_ge_atTop _))
  have hev := (quant η hη (by linarith)).and ((log_tendsto.eventually hlogq).and
    (log_sq_le_sqrt.and ((log_tendsto.eventually_ge_atTop 1).and (eventually_gt_atTop 0))))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨3 * K', d₀, fun d hd r hr hr1 m hKm hKm2 => ?_⟩
  obtain ⟨⟨q, hq0, hqd, hqlow, hq3, -, hqT⟩, ⟨hLL1, hLL2, hLL3⟩, hsqrt, hL1, hd0⟩ := hd₀ d hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL0 : 0 < Real.log d := by linarith
  have hLq : Real.log d ≤ q := by nlinarith
  set ℓ := Real.log q with hℓ
  have hLℓ : Real.log (Real.log d) ≤ ℓ := Real.log_le_log hL0 hLq
  have hℓ1 : 1 ≤ ℓ := hLL1.trans hLℓ
  have hℓq : ℓ ≤ q := by have := Real.log_le_sub_one_of_pos hq0; linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0'
  have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0'.le
  have hQ0 : 0 < q - ℓ / 2 := by linarith
  set ε := ℓ / (16 * q) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε, div_lt_one (by positivity)]; linarith
  set T := C * (q - ℓ / 2) * (1 + ε) with hT
  have hT0 : 0 < T := by positivity
  refine forecast_of C _ _ _ (ratio_forecast_meas T (1 / m)) fun μ hμ => ?_
  obtain ⟨hM1, hM2, -⟩ := effects_mean hd0 hr hμ
  have hne := effects_ne hr hμ
  have hge := needed_ge_quant hd0 hqd μ hne
  have hratio : ∀ i j, μ i ^ 2 ≤ C * μ j ^ 2 := fun i j => by
    rw [← hHC, ← sq_abs (μ i), ← sq_abs (μ j), ← mul_pow]
    have := hμ.2 i j; gcongr
  have hcl := hclaim d hd0 q (hLL3.trans hLq) hqlow hqT μ hne hratio
  set M := (∑ i, μ i ^ 2) / d with hM
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM1
  -- probability
  have hmM : K' * (q / (√d * ℓ)) ≤ m * M := by
    have hLL0 : 0 < Real.log (Real.log d) := by linarith
    calc K' * (q / (√d * ℓ)) ≤ K' * (3 * Real.log d / (√d * Real.log (Real.log d))) := by gcongr
      _ = 3 * K' * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) * r ^ 2 := by field_simp
      _ ≤ m * M := by gcongr
  have hprob := on_line_prob V K' (m * M) (√d) ℓ q hV hK'1 (by linarith) hs hℓ1 hq0
    (hq3.trans hsqrt) hmM
  rw [hss] at hprob
  have h9 := hstat d m hd0 hm1 μ M hM hM0 ε hε0
  refine le_trans (by linarith) (h9.trans (measureReal_mono ?_))
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  set U := (∑ i, average x i ^ 2) / d - 1 / m
  rw [abs_lt] at hx
  have hU1 : U ≤ (1 + ε) * M := by linarith [hx.2]
  have hU2 : (1 - ε) * M ≤ U := by linarith [hx.1]
  have h1ε : 0 < 1 - ε := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le (mul_pos h1ε hM0) hU2
  have hb1 : 1 ≤ ⌈T / U⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
  constructor
  · apply sneeded_le μ hne _ hb1
    apply hcl _ hb1
    have h1 : T / ((1 + ε) * M) ≤ ⌈T / U⌉₊ := le_trans (by gcongr) (Nat.le_ceil _)
    calc C * (q - ℓ / 2) = T / ((1 + ε) * M) * M := by rw [hT]; field_simp
      _ ≤ _ := by gcongr
  · have h1 := (Nat.ceil_lt_add_one (a := T / U) (by positivity)).le
    have h2 : T / U ≤ T / ((1 - ε) * M) := by
      have : 0 < (1 - ε) * M := mul_pos h1ε hM0
      gcongr
    have h5 : M ≤ B ^ 2 := by
      refine hM2.trans ?_
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg B) (pow_le_one₀ hr.le hr1)
    have h6 := on_line_arith C B M q ℓ hC0 hM0 h5 hq0 (by linarith) hℓq (hLL2.trans hLℓ)
    have h7 : C * q / M ≤ C * needed (signChance μ) := by
      rw [div_le_iff₀ hM0, mul_assoc]; gcongr
    exact (h1.trans (by linarith)).trans (h6.trans h7)

/-! ### on_line_sharp -/

/-- distance of the two laws used on the line -/
theorem line_form (m A' s q ℓ H : ℝ) (hm : 0 ≤ m) (hA : 0 ≤ A') (hs0 : 0 ≤ s) (hq : 1 ≤ q)
    (hℓ : 1 ≤ ℓ) (hH : 1 ≤ H) (hs : s ^ 2 = 1 - 4 * ℓ / q) (hv : m * A' ^ 2 ≤ 1) :
    coshForm m (fun a : Option Bool => (a.elim 1 fun _ => 0) -
        (a.elim 0 fun c => if c then 1 - 1 / q else 1 / q))
      (fun a : Option Bool => a.elim A' fun c => if c then A' * s else A' * s / H) ≤
      200 * (m * A' ^ 2) ^ 2 * (ℓ / q) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hH0 : 0 < H := by linarith
  have hs1 : s ^ 2 ≤ 1 := by rw [hs]; have : 0 ≤ 4 * ℓ / q := by positivity
                             linarith
  have h1q : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq
  have h1q0 : 0 < 1 / q := by positivity
  have hv0 : 0 ≤ m * A' ^ 2 := by positivity
  have h1 := coshForm_hasSum m (fun a : Option Bool => (a.elim 1 fun _ => 0) -
        (a.elim 0 fun c => if c then 1 - 1 / q else 1 / q))
      (fun a : Option Bool => a.elim A' fun c => if c then A' * s else A' * s / H)
  have h2 := (Real.hasSum_cosh 2).mul_left (25 * (m * A' ^ 2) ^ 2 * (ℓ / q) ^ 2)
  refine (hasSum_le (fun j => ?_) h1 h2).trans ?_
  · rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [Option.elim_none, Option.elim_some, ite_true, Bool.false_eq_true, ite_false]
    -- the moment difference
    set S := s ^ (2 * j) with hS
    have hS' : (A' * s / H) ^ (2 * j) = A' ^ (2 * j) * (S / H ^ (2 * j)) := by
      rw [div_pow, mul_pow]; ring
    have hS0 : 0 ≤ S := by positivity
    have hS1 : S ≤ 1 := by rw [hS, pow_mul]; exact pow_le_one₀ (by positivity) hs1
    have hSH : S / H ^ (2 * j) ≤ S := div_le_self hS0 (one_le_pow₀ hH)
    have hSH0 : 0 ≤ S / H ^ (2 * j) := by positivity
    have hSb : 1 - S ≤ 4 * j * (ℓ / q) := by
      have h3 := one_add_mul_le_pow (a := -(4 * ℓ / q)) (by
        have : 0 ≤ s ^ 2 := sq_nonneg s
        linarith) j
      rw [hS, pow_mul, hs]
      have e : (j : ℝ) * -(4 * ℓ / q) = -(4 * j * (ℓ / q)) := by ring
      have e2 : 1 + -(4 * ℓ / q) = 1 - 4 * ℓ / q := by ring
      rw [e, e2] at h3; linarith
    have hΔ : |(1 - 0) * A' ^ (2 * j) + ((0 - (1 - 1 / q)) * (A' * s) ^ (2 * j) +
        (0 - 1 / q) * (A' * s / H) ^ (2 * j))| ≤ A' ^ (2 * j) * (5 * j * (ℓ / q)) := by
      have e : (1 - 0) * A' ^ (2 * j) + ((0 - (1 - 1 / q)) * (A' * s) ^ (2 * j) +
        (0 - 1 / q) * (A' * s / H) ^ (2 * j)) =
          A' ^ (2 * j) * (1 - S + 1 / q * (S - S / H ^ (2 * j))) := by
        rw [hS', mul_pow, ← hS]; ring
      have h4 : 0 ≤ 1 / q * (S - S / H ^ (2 * j)) := mul_nonneg h1q0.le (by linarith)
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A' ^ (2 * j)),
        abs_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have : S = 1 := by rw [hS]; simp
        rw [this]; simp
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        have h5 : 1 / q * (S - S / H ^ (2 * j)) ≤ 1 / q * 1 := by gcongr; linarith
        have h6 : 1 / q ≤ j * (ℓ / q) := by
          rw [mul_div_assoc']; gcongr; nlinarith
        linarith
    calc _ ≤ m ^ (2 * j) / (2 * j).factorial * (A' ^ (2 * j) * (5 * j * (ℓ / q))) ^ 2 := by
          rw [← sq_abs]; gcongr
      _ = 25 * (m * A' ^ 2) ^ (2 * j) * (ℓ / q) ^ 2 * ((j : ℝ) ^ 2 / (2 * j).factorial) := by
          rw [mul_pow m, ← pow_mul A' 2, mul_comm 2 (2 * j), pow_mul A' (2 * j) 2]; ring
      _ ≤ 25 * (m * A' ^ 2) ^ 2 * (ℓ / q) ^ 2 * (2 ^ (2 * j) / (2 * j).factorial) := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp; positivity
          · have h5 : (m * A' ^ 2) ^ (2 * j) ≤ (m * A' ^ 2) ^ 2 :=
              pow_le_pow_of_le_one hv0 hv (by omega)
            have h6 : (j : ℝ) ^ 2 ≤ 2 ^ (2 * j) := by
              have h7 : (j : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self.le
              calc (j : ℝ) ^ 2 ≤ (2 ^ j) ^ 2 := by gcongr
                _ = _ := by rw [← pow_mul, mul_comm]
            gcongr
  · have h3 : Real.cosh 2 ≤ 8 := by
      have h4 := Real.exp_one_lt_d9
      have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h6 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have h7 := Real.exp_pos 1
      rw [Real.cosh_eq, h5]; nlinarith
    calc _ ≤ 25 * (m * A' ^ 2) ^ 2 * (ℓ / q) ^ 2 * 8 := by gcongr
      _ = _ := by ring

/-- the tail at `q - 4 log q + A²` is larger than at `q` by a factor of order `q²` -/
theorem line_tail (q a y : ℝ) (hy2 : y ^ 2 ≤ q - 4 * Real.log q + a)
    (hq : 1 ≤ q) (ha1 : 1 ≤ q - 4 * Real.log q + a) (ha : a ≤ 4 * Real.log q) :
    Real.exp (-(a / 2)) / 10 * q ^ 2 * (1 - Phi (√q)) ≤ 1 - Phi y := by
  have hq0 : 0 < q := by linarith
  set w := q - 4 * Real.log q + a with hw
  have hwq : w ≤ q := by linarith
  have hsw : 1 ≤ √w := by rw [Real.one_le_sqrt]; exact ha1
  have hsq : 0 < √q := Real.sqrt_pos.2 hq0
  have hswq : √w ≤ √q := Real.sqrt_le_sqrt hwq
  have h0 : 1 - Phi (√w) ≤ 1 - Phi y := by
    have : y ≤ √w := Real.le_sqrt_of_sq_le hy2
    linarith [Phi_strictMono.monotone this]
  have h1 := mills_lower (√w) hsw
  have h2 := mills_upper (√q)
  have h3 : dens (√w) = Real.exp (-(a / 2)) * q ^ 2 * dens (√q) := by
    unfold dens
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hq0.le]
    have e : -w / 2 = -(a / 2) + (Real.log q + Real.log q) + -q / 2 := by rw [hw]; ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hq0]; ring
  refine le_trans ?_ (h1.trans h0)
  rw [h3, le_div_iff₀ (by positivity)]
  have h4 : 0 ≤ 1 - Phi (√q) := by linarith [Phi_le_one (√q)]
  have hE : 0 < Real.exp (-(a / 2)) := Real.exp_pos _
  calc Real.exp (-(a / 2)) / 10 * q ^ 2 * (1 - Phi (√q)) * (10 * √w) =
        Real.exp (-(a / 2)) * q ^ 2 * (√w * (1 - Phi (√q))) := by ring
    _ ≤ Real.exp (-(a / 2)) * q ^ 2 * (√q * (1 - Phi (√q))) := by gcongr
    _ ≤ _ := by gcongr

set_option maxHeartbeats 1600000 in
theorem on_line_sharp' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H < B) (hHC : H ^ 2 = C) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m →
        c * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤ m := by
  have hB0 : 0 < B := by linarith
  have hH0 : 0 < H := by linarith
  have hB1 : 1 < B := by linarith
  have hHB : H ^ 2 / B ^ 2 < 1 := by rw [div_lt_one (by positivity)]; gcongr
  -- conditions on q
  have hlogo : ∀ᶠ q : ℝ in atTop, Real.log q ≤ (1 - H ^ 2 / B ^ 2) / 4 * q := by
    have := Real.isLittleO_log_id_atTop.bound
      (show (0 : ℝ) < (1 - H ^ 2 / B ^ 2) / 4 by linarith)
    filter_upwards [this, eventually_ge_atTop 1] with q h1 h2
    simp only [id, Real.norm_eq_abs] at h1
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q)] at h1
    exact (le_abs_self _).trans h1
  have hqev := hlogo.and ((Real.tendsto_log_atTop.eventually_ge_atTop (1 + B ^ 2)).and
    (eventually_ge_atTop (200 * Real.exp (B ^ 2 / 2) + 1)))
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hqev
  have hev := (quant (1 / 2) (by norm_num) (by norm_num)).and (log_sq_le_sqrt.and
    ((log_tendsto.eventually_ge_atTop (max q₀ 3)).and (eventually_gt_atTop 0)))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hev
  refine ⟨1 / (100 * B ^ 2), by positivity, d₀, fun d hd r hr hr1 m hF => ?_⟩
  obtain ⟨⟨q, hq0, hqd, hqlow, hq3, hqT, -⟩, hsqrt, hL, hd0⟩ := hd₀ d hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hL3 : 3 ≤ Real.log d := (le_max_right _ _).trans hL
  have hLq : Real.log d ≤ q := by linarith
  obtain ⟨hq1, hq2, hqe⟩ := hq₀ q (((le_max_left _ _).trans hL).trans hLq)
  set ℓ := Real.log q with hℓ
  have hB2 : 0 < B ^ 2 := by positivity
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hq1' : 1 ≤ q := by linarith
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0'
  have hss : √(d : ℝ) ^ 2 = d := Real.sq_sqrt hd0'.le
  have hr2 : 0 < r ^ 2 := by positivity
  have hBr : 0 < B * r := by positivity
  -- the shrink factor
  have hs2 : H ^ 2 / B ^ 2 ≤ 1 - 4 * ℓ / q := by
    have : 4 * ℓ / q ≤ 1 - H ^ 2 / B ^ 2 := by rw [div_le_iff₀ hq0]; linarith
    linarith
  set s := √(1 - 4 * ℓ / q) with hsdef
  have hHB0 : 0 < H ^ 2 / B ^ 2 := by positivity
  have hsq : s ^ 2 = 1 - 4 * ℓ / q := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hs1 : s ≤ 1 := by
    have : 0 ≤ 4 * ℓ / q := by positivity
    exact Real.sqrt_le_iff.2 ⟨zero_le_one, by rw [one_pow]; linarith⟩
  have hHs : H ≤ B * s := by
    have h1 : H / B ≤ s := by
      apply Real.le_sqrt_of_sq_le; rw [div_pow]; exact hs2
    rw [div_le_iff₀ hB0] at h1; linarith
  by_contra! hlt
  -- the size `v`
  have hv : m * (B * r) ^ 2 ≤ 1 / 50 * (q / (√d * ℓ)) := by
    have hLL0 : 0 < Real.log (Real.log d) := Real.log_pos (by linarith)
    have hℓL : ℓ ≤ 2 * Real.log (Real.log d) := by
      have h1 : q ≤ Real.log d * Real.log d := by nlinarith
      have h2 := Real.log_le_log hq0 h1
      rw [Real.log_mul (by linarith) (by linarith)] at h2
      linarith
    calc m * (B * r) ^ 2 ≤ 1 / (100 * B ^ 2) * (Real.log d /
          (r ^ 2 * √d * Real.log (Real.log d))) * (B * r) ^ 2 := by gcongr
      _ = 1 / 50 * (Real.log d / (√d * (2 * Real.log (Real.log d)))) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hqs : q / (√d * ℓ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := hq3.trans hsqrt
    nlinarith
  have hv1 : m * (B * r) ^ 2 ≤ 1 := by linarith
  set N₀ := ⌈q / (B * r) ^ 2⌉₊ with hN₀
  have hN1 : 1 ≤ N₀ := Nat.one_le_ceil_iff.2 (by positivity)
  have hbs : B * r * s ≤ B * r := mul_le_of_le_one_right hBr.le hs1
  have hbsH : B * r * s / H ≤ B * r * s := div_le_self (by positivity) hH
  have hrle : r ≤ B * r * s / H := by
    rw [le_div_iff₀ hH0]; nlinarith
  have h1q : 1 / q ≤ 1 := by rw [div_le_one hq0]; exact hq1'
  have h1q0 : 0 < 1 / q := by positivity
  let x : Option Bool → ℝ := fun a => a.elim (B * r) fun c => if c then B * r * s else B * r * s / H
  let p : Option Bool → ℝ := fun a => a.elim 1 fun _ => 0
  let q' : Option Bool → ℝ := fun a => a.elim 0 fun c => if c then 1 - 1 / q else 1 / q
  have hxr : ∀ a, r ≤ x a ∧ x a ≤ B * r := by
    rintro (_ | _ | _)
    · exact ⟨by change r ≤ B * r; linarith, le_rfl⟩
    · exact ⟨hrle, hbsH.trans hbs⟩
    · exact ⟨hrle.trans hbsH, hbs⟩
  have h := lower_signs C hC _ hF x p q' (B * r) N₀ hN1 (fun a => hr.trans_le (hxr a).1)
    (fun a => (hxr a).2)
    (by rintro (_ | _ | _) <;> simp [p])
    (by rintro (_ | _ | _)
        · simp [q']
        · simp only [q', Option.elim_some, Bool.false_eq_true, ite_false]; exact h1q0.le
        · simp only [q', Option.elim_some, ite_true]; linarith)
    (by simp [p]) (by simp [q'])
    (fun μ h => by
      have h' : ∀ i, |μ i| = B * r := fun i => by
        obtain ⟨a, h1, h2⟩ := h i
        rcases a with _ | c
        · exact h2
        · simp [p] at h1
      have hne : ∀ i, μ i ≠ 0 := fun i h0 => by
        have := h' i; rw [h0, abs_zero] at this; linarith
      refine ⟨⟨fun i => by rw [h' i]; exact hxr none, fun i j => by rw [h' i, h' j]; nlinarith⟩, ?_⟩
      apply sneeded_le μ hne N₀ hN1
      rw [signChance_eq μ hne N₀ hN1]
      simp_rw [h']
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hqd]
      have h3 : √q ≤ √N₀ * (B * r) := by
        apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity), ← div_le_iff₀ (by positivity)]
        exact Nat.le_ceil _
      exact pow_le_pow_left₀ (Phi_nonneg _) (Phi_strictMono.monotone h3) d)
    (fun μ h => by
      have h' : ∀ i, |μ i| ≤ B * r * s ∧ B * r * s / H ≤ |μ i| := fun i => by
        obtain ⟨a, h1, h2⟩ := h i
        rcases a with _ | _ | _
        · simp [q'] at h1
        · rw [h2]; exact ⟨hbsH, le_rfl⟩
        · rw [h2]; exact ⟨le_rfl, hbsH⟩
      refine ⟨fun i => ⟨hrle.trans (h' i).2, (h' i).1.trans hbs⟩, fun i j => ?_⟩
      calc |μ i| ≤ B * r * s := (h' i).1
        _ = H * (B * r * s / H) := by field_simp
        _ ≤ _ := by have := (h' j).2; gcongr)
    (some false) (by
      change 2 ≤ (d : ℝ) * (1 / q * (1 - Phi (√(⌊C * N₀⌋₊ : ℕ) * (B * r * s / H))))
      have h1 := floor_sq C B q r (by linarith) hB0 hq0.le hr hr1
      set y := √(⌊C * N₀⌋₊ : ℕ) with hy
      have hy0 : 0 ≤ y := Real.sqrt_nonneg _
      have h2 : (y * (B * r * s / H)) ^ 2 ≤ q - 4 * ℓ + B ^ 2 := by
        calc (y * (B * r * s / H)) ^ 2 = (y * r) ^ 2 * (B ^ 2 * s ^ 2 / C) := by
              rw [← hHC]; field_simp
          _ ≤ (C * q / B ^ 2 + C) * (B ^ 2 * s ^ 2 / C) := by gcongr
          _ = (q + B ^ 2) * s ^ 2 := by field_simp
          _ = q - 4 * ℓ + B ^ 2 * s ^ 2 := by rw [add_mul, hsq]; field_simp
          _ ≤ _ := by
              have : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
              nlinarith
      have h3 : 1 ≤ q - 4 * ℓ + B ^ 2 := by
        have : 0 ≤ (H ^ 2 / B ^ 2) * q := by positivity
        have : 1 < B ^ 2 := by nlinarith
        linarith
      have h4 := line_tail q (B ^ 2) _ h2 hq1' h3 (by linarith)
      have hE := Real.exp_pos (-(B ^ 2 / 2))
      calc (2 : ℝ) ≤ Real.exp (-(B ^ 2 / 2)) / 10 * q * (1 / 10) := by
            have h5 : 200 * Real.exp (B ^ 2 / 2) ≤ q := by linarith
            have h6 : Real.exp (-(B ^ 2 / 2)) * Real.exp (B ^ 2 / 2) = 1 := by
              rw [← Real.exp_add]; simp
            nlinarith
        _ ≤ Real.exp (-(B ^ 2 / 2)) / 10 * q * (d * (1 - Phi (√q))) := by gcongr
        _ = d * (1 / q * (Real.exp (-(B ^ 2 / 2)) / 10 * q ^ 2 * (1 - Phi (√q)))) := by
            field_simp
        _ ≤ _ := by gcongr)
  have hform := line_form m (B * r) s q ℓ H (by positivity) hBr.le hs0.le hq1' hℓ1 hH hsq hv1
  have hexp : Real.exp (m * (B * r) ^ 2 / 2) ≤ 2 := by
    have h1 : Real.exp (m * (B * r) ^ 2 / 2) ≤ Real.exp (1 / 2) := by gcongr
    have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hfin : (d : ℝ) * (Real.exp (m * (B * r) ^ 2 / 2) * coshForm m (fun a => p a - q' a) x) ≤
      1 / 5 := by
    calc _ ≤ (d : ℝ) * (2 * (200 * (m * (B * r) ^ 2) ^ 2 * (ℓ / q) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hexp hform (coshForm_nonneg _ _ _) (by norm_num))
            hd0'.le
      _ ≤ (d : ℝ) * (2 * (200 * (1 / 50 * (q / (√d * ℓ))) ^ 2 * (ℓ / q) ^ 2)) := by gcongr
      _ = √d ^ 2 * (2 * (200 * (1 / 50 * (q / (√d * ℓ))) ^ 2 * (ℓ / q) ^ 2)) := by rw [hss]
      _ = 4 / 25 := by field_simp; norm_num
      _ ≤ _ := by norm_num
  linarith

/-! ### dividing_line -/

/-- one weaker sufficient condition for both cases `H² < C` and `H² = C` -/
theorem on_or_below (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (Real.log d / (r ^ 2 * √d)) ≤ m →
        Forecastable C signChance (Effects d r B H) m := by
  have hlog2 : Tendsto (fun d : ℕ => Real.log (Real.log d)) atTop atTop :=
    Real.tendsto_log_atTop.comp log_tendsto
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.1 ((log_tendsto.eventually_ge_atTop 1).and
    ((hlog2.eventually_ge_atTop 1).and (eventually_gt_atTop 0)))
  rcases lt_or_eq_of_le hHC with h | h
  · obtain ⟨K, d₀, hK⟩ := below_line' C B H hC hH hB h
    refine ⟨max K 1, le_max_right _ _, max d₀ d₁, fun d hd r hr hr1 m hm hm2 => ?_⟩
    obtain ⟨hL, -, hd0⟩ := hd₁ d ((le_max_right _ _).trans hd)
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0'
    refine hK d ((le_max_left _ _).trans hd) r hr hr1 m ((le_max_left _ _).trans hm)
      (le_trans ?_ hm2)
    have h1 : 0 < r ^ 2 * √(d : ℝ) := by positivity
    calc K * (1 / (r ^ 2 * √d)) ≤ max K 1 * (1 / (r ^ 2 * √d)) := by
          gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  · obtain ⟨K, d₀, hK⟩ := on_line' C B H hC hH hB h
    refine ⟨max K 1, le_max_right _ _, max d₀ d₁, fun d hd r hr hr1 m hm hm2 => ?_⟩
    obtain ⟨hL, hLL, hd0⟩ := hd₁ d ((le_max_right _ _).trans hd)
    have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0'
    refine hK d ((le_max_left _ _).trans hd) r hr hr1 m ((le_max_left _ _).trans hm)
      (le_trans ?_ hm2)
    have h1 : 0 < r ^ 2 * √(d : ℝ) := by positivity
    have hL0 : 0 ≤ Real.log d := by linarith
    calc K * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤
          max K 1 * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) := by
          have : 0 ≤ Real.log d / (r ^ 2 * √d * Real.log (Real.log d)) := by positivity
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div_of_nonneg_left hL0 h1 (le_mul_of_one_le_right h1.le hLL)

theorem dividing_line' (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) :
    (∀ η > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ m : ℕ,
      (∀ μ ∈ Effects d r B H, (m : ℝ) ≤ η * needed (signChance μ)) ∧
        Forecastable C signChance (Effects d r B H) m) ↔ H ^ 2 ≤ C := by
  obtain ⟨c₁, hc₁, c₂, hc₂, d₁, hsize⟩ := signs_needed_size' B H (hH.trans hB)
  constructor
  · intro h
    by_contra! hlt
    obtain ⟨c, hc, d₂, habove⟩ := above_line' C B H hC hH hB hlt
    obtain ⟨d₃, h3⟩ := h (c / (2 * c₂)) (by positivity)
    set d := max (max d₁ d₂) (max d₃ 3) with hd
    have hdd1 : d₁ ≤ d := (le_max_left _ _).trans (le_max_left _ _)
    have hdd2 : d₂ ≤ d := (le_max_right _ _).trans (le_max_left _ _)
    have hdd3 : d₃ ≤ d := (le_max_left _ _).trans (le_max_right _ _)
    have hdd4 : 3 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨m, hm1, hm2⟩ := h3 d hdd3 1 one_pos le_rfl
    have hμ : (fun _ => 1 : Fin d → ℝ) ∈ Effects d 1 B H := by
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · simp only [abs_one, mul_one]; exact ⟨le_rfl, hH.trans hB⟩
      · simp only [abs_one, mul_one]; exact hH
    have h4 := habove d hdd2 1 one_pos le_rfl m hm2
    have h5 := hm1 _ hμ
    have h6 := (hsize d hdd1 1 one_pos le_rfl _ hμ).2
    have hL : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    rw [one_pow, div_one] at h4 h6
    have h7 : c / (2 * c₂) * (needed (signChance fun _ : Fin d => (1 : ℝ)) : ℝ) ≤
        c / (2 * c₂) * (c₂ * Real.log d) := by gcongr
    have h8 : c / (2 * c₂) * (c₂ * Real.log d) = c * Real.log d / 2 := by field_simp
    have h9 : 0 < c * Real.log d := by positivity
    linarith
  · intro hHC η hη
    obtain ⟨K, hK1, d₂, hK⟩ := on_or_below C B H hC hH hB hHC
    have hs : Tendsto (fun d : ℕ => √(d : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    obtain ⟨d₃, hd₃⟩ := eventually_atTop.1
      ((log_tendsto.eventually_ge_atTop (2 * (K + 1) / (η * c₁))).and
      ((hs.eventually_ge_atTop (2 * K / (η * c₁))).and (eventually_ge_atTop 3)))
    refine ⟨max d₁ (max d₂ d₃), fun d hd r hr hr1 => ?_⟩
    obtain ⟨hL, hsq, hd3⟩ := hd₃ d ((le_max_right _ _).trans ((le_max_right _ _).trans hd))
    have hηc : 0 < η * c₁ := by positivity
    have hL0 : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
    have hr2 : 0 < r ^ 2 := by positivity
    have hr21 : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    set t := K * (Real.log d / (r ^ 2 * √d)) with ht
    have ht0 : 0 ≤ t := by positivity
    have hce := Nat.le_ceil (K + t)
    refine ⟨⌈K + t⌉₊, fun μ hμ => ?_, hK d ((le_max_left _ _).trans ((le_max_right _ _).trans hd))
      r hr hr1 _ (by linarith) (by linarith)⟩
    have h1 := (hsize d ((le_max_left _ _).trans hd) r hr hr1 μ hμ).1
    have h2 := (Nat.ceil_lt_add_one (a := K + t) (by linarith)).le
    rw [div_le_iff₀ hηc] at hL hsq
    have h3 : (K + t + 1) * r ^ 2 ≤ η * c₁ * Real.log d := by
      have e : t * r ^ 2 = K * Real.log d / √d := by rw [ht]; field_simp
      have h4 : K * Real.log d / √d ≤ η * c₁ * Real.log d / 2 := by
        rw [div_le_div_iff₀ hsd (by norm_num)]; nlinarith
      nlinarith
    calc (⌈K + t⌉₊ : ℝ) ≤ K + t + 1 := h2
      _ ≤ η * c₁ * Real.log d / r ^ 2 := by rw [le_div_iff₀ hr2]; exact h3
      _ = η * (c₁ * (Real.log d / r ^ 2)) := by ring
      _ ≤ _ := by gcongr

end Lemmas

/-- For nonzero effects a needed size exists (so `needed` is not a default value). -/
theorem signs_needed_exists {d : ℕ} (μ : Fin d → ℝ) (hμ : ∀ i, μ i ≠ 0) :
    ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ signChance μ k :=
  signs_needed_exists' μ hμ

/-- The study itself needs about `log d / r²` rounds, for every allowed truth. -/
theorem signs_needed_size (B H : ℝ) (hB : 1 ≤ B) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ μ ∈ Effects d r B H,
      c₁ * (Real.log d / r ^ 2) ≤ needed (signChance μ) ∧
        (needed (signChance μ) : ℝ) ≤ c₂ * (Real.log d / r ^ 2) :=
  signs_needed_size' B H hB

/-- Below the line `H² = C` a pilot of order `max(1, 1/(r²√d))` is enough. -/
theorem below_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 < C) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (1 / (r ^ 2 * √d)) ≤ m → Forecastable C signChance (Effects d r B H) m :=
  below_line' C B H hC hH hB hHC

/-- No smaller order is possible, whatever the spread `H`. -/
theorem below_line_sharp (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : 0 < B) (hCB : C < B ^ 2) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m → 1 ≤ m ∧ c * (1 / (r ^ 2 * √d)) ≤ m :=
  below_line_sharp' C B H hC hH hB hCB

/-- Above the line a pilot needs as many rounds, up to a constant, as the study itself. -/
theorem above_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : C < H ^ 2) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m → c * (Real.log d / r ^ 2) ≤ m :=
  above_line' C B H hC hH hB hHC

/-- That many rounds are always enough. -/
theorem above_line_enough (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K * (Real.log d / r ^ 2) ≤ m → Forecastable C signChance (Effects d r B H) m :=
  above_line_enough' C B H hC hH hB

/-- Exactly on the line the pilot costs an extra factor `log d / log log d`. -/
theorem on_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) (hHC : H ^ 2 = C) :
    ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      K ≤ m → K * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤ m →
        Forecastable C signChance (Effects d r B H) m :=
  on_line' C B H hC hH hB hHC

/-- That extra factor is needed. -/
theorem on_line_sharp (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H < B) (hHC : H ^ 2 = C) :
    ∃ c > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ m : ℕ,
      Forecastable C signChance (Effects d r B H) m →
        c * (Real.log d / (r ^ 2 * √d * Real.log (Real.log d))) ≤ m :=
  on_line_sharp' C B H hC hH hB hHC

/-- The dividing line. A pilot that costs a vanishing share of the study can forecast the study's
size within a factor `C` if and only if the spread within one truth satisfies `H² ≤ C`. -/
theorem dividing_line (C B H : ℝ) (hC : 1 < C) (hH : 1 ≤ H) (hB : H ≤ B) :
    (∀ η > 0, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ m : ℕ,
      (∀ μ ∈ Effects d r B H, (m : ℝ) ≤ η * needed (signChance μ)) ∧
        Forecastable C signChance (Effects d r B H) m) ↔ H ^ 2 ≤ C :=
  dividing_line' C B H hC hH hB

/-- For thresholded averages a needed size always exists. -/
theorem threshold_needed_exists {d : ℕ} (μ : Fin d → ℝ) :
    ∃ n, 1 ≤ n ∧ ∀ k, n ≤ k → 9 / 10 ≤ thresholdChance μ k :=
  threshold_needed_exists' μ

/-- A forecast can cost far more than the study. If there are only the five large effects, 16 rounds
are enough for the estimate. But a pilot that forecasts reliably in both scenarios needs a constant
times `√d` rounds, and a constant times `√d` rounds are enough for it. -/
theorem forecast_dearer (C : ℝ) (hC : 1 ≤ C) :
    ∃ c > 0, ∃ K : ℝ, ∃ d₀ : ℕ, ∀ d ≥ d₀, needed (thresholdChance (fiveLarge d)) ≤ 16 ∧
      (∀ m : ℕ, Forecastable C (thresholdChance (d := d)) (scenarios d) m → c * √d ≤ m) ∧
      ∀ m : ℕ, K * √d ≤ m → Forecastable C (thresholdChance (d := d)) (scenarios d) m :=
  forecast_dearer' C hC

end PilotStudies
