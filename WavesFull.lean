module
public import Mathlib
public import WaveGroups
@[expose] public section
noncomputable section

namespace WavesFull

open MeasureTheory WaveGroups

/-- Spatial coordinates divided by the side length of the physical box. -/
abbrev Torus := UnitAddTorus (Fin 3)

/-- All integer Fourier indices, including the initially empty modes. -/
abbrev Mode := Fin 3 → ℤ

/-- Convert the library's integer triples to the indices of the torus Fourier basis. -/
def modeIndex (v : ℤ × ℤ × ℤ) : Mode := ![v.1, v.2.1, v.2.2]

/-- Squared physical frequency at an arbitrary Fourier index. -/
def omega (L : ℝ) (m : Mode) : ℝ := freqSq L (m 0, m 1, m 2)

/-- Normalized Haar measure on the three-dimensional torus. -/
def boxMeasure : Measure Torus :=
  Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))

/-- Fourier amplitudes of the rescaled field u(t,y) = L^(3/2) ψ(t,Ly). -/
def amplitude (f : C(Torus, ℂ)) : Mode → ℂ :=
  UnitAddTorus.mFourierCoeff (fun y : Torus => f y)

/-- The trigonometric polynomial with the prescribed finite list of amplitudes. -/
def polynomialWave {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (x : Fin d → ℂ) :
    C(Torus, ℂ) :=
  ∑ i, x i • UnitAddTorus.mFourier (modeIndex (k i))

/-- The pointwise cubic nonlinearity, with no projection. -/
def fullCubic (f : C(Torus, ℂ)) : C(Torus, ℂ) := f * star f * f

/-- Time regularity and locally summable bounds on the weighted Fourier squares
of the field and its time derivative. Every smooth space-time solution has these bounds. -/
def Regular (L : ℝ) (u : ℝ → C(Torus, ℂ)) : Prop :=
  ContDiff ℝ 1 u ∧
  ∀ t : ℝ, ∃ b : Mode → ℝ, Summable b ∧
    ∀ s ∈ Set.Ioo (t - 1) (t + 1), ∀ m : Mode,
      (1 + omega L m) *
        (‖amplitude (u s) m‖ ^ 2 + ‖amplitude (deriv u s) m‖ ^ 2) ≤ b m

/-- The global unprojected Schrödinger equation in spatial Fourier coordinates.
The equation is imposed at every lattice point, with the actual pointwise cubic. -/
def SolvesFull {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (x : Fin d → ℂ) (u : ℝ → C(Torus, ℂ)) : Prop :=
  u 0 = polynomialWave k x ∧ Regular L u ∧
  ∀ (t : ℝ) (m : Mode),
    amplitude (deriv u t) m =
      -Complex.I * ((omega L m : ℂ) * amplitude (u t) m +
        (coupling L lam : ℂ) * amplitude (fullCubic (u t)) m)

/-- One term of the squared H¹ distance from the free wave. -/
def errorTerm {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L : ℝ)
    (u : ℝ → C(Torus, ℂ)) (x : Fin d → ℂ) (t : ℝ) (m : Mode) : ℝ :=
  (1 + omega L m) *
    ‖amplitude (u t - polynomialWave k (freeWave k L t x)) m‖ ^ 2

/-- Comparison energy with the full Fourier sum and the spatial interaction integral. -/
def fullError {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (u : ℝ → C(Torus, ℂ)) (x : Fin d → ℂ) (t : ℝ) : ℝ :=
  (∑' m : Mode, errorTerm k L u x t m) +
    coupling L lam / 2 * ∫ y, ‖u t y‖ ^ 4 ∂boxMeasure

/-- Absolute intensity change at a single arbitrary lattice point. -/
def changeTerm (u : ℝ → C(Torus, ℂ)) (t : ℝ) (m : Mode) : ℝ :=
  |‖amplitude (u t) m‖ ^ 2 - ‖amplitude (u 0) m‖ ^ 2|

/-- Sum of absolute intensity changes over the entire lattice. -/
def fullChange (u : ℝ → C(Torus, ℂ)) (t : ℝ) : ℝ :=
  ∑' m : Mode, changeTerm u t m

/-- Maximum comparison energy on the observation interval. -/
def fullPeakError {d : ℕ} (k : Fin d → ℤ × ℤ × ℤ) (L lam : ℝ)
    (U : (Fin d → ℂ) → ℝ → C(Torus, ℂ)) (T : ℝ) (x : Fin d → ℂ) : ℝ :=
  sSup (fullError k L lam (U x) x '' Set.Icc (0 : ℝ) T)

/-- Maximum total absolute intensity change on the observation interval. -/
def fullPeakChange {d : ℕ} (U : (Fin d → ℂ) → ℝ → C(Torus, ℂ))
    (T : ℝ) (x : Fin d → ℂ) : ℝ :=
  sSup (fullChange (U x) '' Set.Icc (0 : ℝ) T)

/-! ## Gaussian reflection and the initial intensity flux -/

section
open ProbabilityTheory
variable {d : ℕ} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}
  {k : Fin d → Vec} {L lam : ℝ}

lemma reflect_law (n : Fin d → ℝ) :
    (gaussianLaw n).map (fun x i => star (x i)) = gaussianLaw n := by
  let R := Prod.map (id : ℝ → ℝ) (fun x : ℝ => -x)
  have hr : Measurable R := by unfold R; fun_prop
  have e (v : ℝ) : (pairLaw v).map R = pairLaw v := by
    unfold pairLaw R
    rw [← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
      gaussianReal_map_neg, neg_zero]
  let M := Measure.pi (fun i => pairLaw (n i))
  let f := fun (z : Fin d → ℝ × ℝ) i => pack (z i)
  let r := fun (z : Fin d → ℝ × ℝ) i => R (z i)
  have ef : (fun (x : Fin d → ℂ) i => star (x i)) ∘ f = f ∘ r := by
    funext z i
    simp [f,r,R,pack]
  have er : M.map r = M := by
    unfold r M
    rw [Measure.pi_map_pi (f := fun _ => R) (fun _ => hr.aemeasurable)]
    simp_rw [e]
  have hf : Measurable f := by unfold f pack; fun_prop
  change (M.map f).map _ = M.map f
  rw [Measure.map_map (by fun_prop) hf, ef, ← Measure.map_map hf (by unfold r; fun_prop), er]

lemma mass_sq_int (hn : ∀ i, 0 ≤ n i) (hm : Matches 4 n P) :
    Integrable (fun x => mass x ^ 2) P := by
  have hi (i : Fin d) : Integrable (fun x => ‖x i‖^4) P :=
    (hm.transfer {i} (by simp) (by fun_prop) (fun x y e => by rw [e i (by simp)])
      (single_moment hn i 2).1).1
  refine ((integrable_finsetSum Finset.univ (fun i _ => hi i)).const_mul (d : ℝ)).mono'
    (by apply Continuous.aestronglyMeasurable; unfold mass; fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin d => (1 : ℝ)) (fun i => ‖x i‖^2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    le_of_eq (by ring)) (Nat.cast_nonneg _))

def flux (k : Fin d → Vec) (i j l r : Fin d) (x : Fin d → ℂ) :=
  (star (x i) * (if k j - k l + k r = k i then x j * star (x l) * x r else 0)).im

lemma flux_ct (k : Fin d → Vec) (i j l r : Fin d) : Continuous (flux k i j l r) := by
  unfold flux
  split <;> fun_prop

lemma flux_bd (k : Fin d → Vec) (i j l r : Fin d) (x : Fin d → ℂ) :
    ‖flux k i j l r x‖ ≤ mass x ^ 2 := by
  have h (a) := (norm_le_pi_norm x a).trans (norm_mass x)
  have h0 : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans ?_
  split
  · simp only [norm_mul,norm_star]
    calc
      _ ≤ Real.sqrt (mass x) * (Real.sqrt (mass x) * Real.sqrt (mass x) * Real.sqrt (mass x)) := by
        gcongr <;> apply h
      _ = _ := by rw [Real.mul_self_sqrt h0, mul_left_comm, Real.mul_self_sqrt h0, sq]
  · simp [sq_nonneg]

lemma zero_sum {F : Fin d → (Fin d → ℂ) → ℝ}
    (h : ∀ i, Integrable (F i) P ∧ (∫ x, F i x ∂P) = 0) :
    Integrable (fun x => ∑ i, F i x) P ∧ (∫ x, ∑ i, F i x ∂P) = 0 := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  simp [fun i => (h i).2]

lemma flux_zero (hn : ∀ i, 0 ≤ n i) (hm : Matches 4 n P) (k : Fin d → Vec) (i j l r : Fin d) :
    Integrable (flux k i j l r) P ∧ (∫ x, flux k i j l r x ∂P) = 0 := by
  have hc := flux_ct k i j l r
  have hi := (mass_sq_int hn (P := gaussianLaw n) (fun _ _ => rfl)).mono'
    hc.aestronglyMeasurable (ae_of_all _ (flux_bd k i j l r))
  have hs : ({i,j,l,r} : Finset _).card ≤ 4 := by
    have := Finset.card_insert_le i {j,l,r}
    have := Finset.card_insert_le j {l,r}
    have := Finset.card_insert_le l {r}
    simp only [Finset.card_singleton] at *
    omega
  obtain ⟨hp,eq⟩ := hm.transfer _ hs hc (fun x y e => by
    unfold flux
    rw [e i (by simp), e j (by simp), e l (by simp), e r (by simp)]) hi
  refine ⟨hp, eq.trans ?_⟩
  have e (x : Fin d → ℂ) : flux k i j l r (fun a => star (x a)) = -flux k i j l r x := by
    unfold flux
    split <;> simp ; ring
  have h := congrArg (fun μ => ∫ x, flux k i j l r x ∂μ) (reflect_law n)
  rw [integral_map (by apply Continuous.aemeasurable; fun_prop) hc.aestronglyMeasurable] at h
  simp_rw [e, integral_neg] at h
  linarith

lemma flux_der {x : Fin d → ℂ} {a : ℝ → Fin d → ℂ} (h : Solves k L lam x a)
    (t : ℝ) (i : Fin d) :
    HasDerivAt (fun s => ‖a s i‖^2)
      (2 * coupling L lam * ∑ j, ∑ l, ∑ r, flux k i j l r (a t)) t := by
  convert der_sq (h.2 t i) using 1
  simp only [flux, ← Complex.im_sum, ← Finset.mul_sum, cubic]
  simp
  ring

lemma triple_bd_sum (k : Fin d → Vec) (i : Fin d) (x : Fin d → ℂ) :
    ‖∑ j, ∑ l, ∑ r, flux k i j l r x‖ ≤ (d : ℝ)^3 * mass x ^ 2 := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => flux_bd k i j l r x))).trans ?_)
  simp
  exact le_of_eq (by ring)
end

/-! ## Fourier coefficients and integration on the normalized torus -/

open UnitAddTorus Set

section
lemma box_probability : IsProbabilityMeasure boxMeasure := by
  unfold boxMeasure
  exact inferInstance

abbrev FieldSpace := C(Torus, ℂ)

lemma prod_sum (f h : FieldSpace) :
    HasSum (fun i => star (amplitude f i) * amplitude h i)
      (∫ y, star (f y) * h y ∂boxMeasure) := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : IsProbabilityMeasure (volume : Measure Torus) := box_probability
  have e := hasSum_prod_mFourierCoeff (f.toLp 2 volume ℂ) (h.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at e
  convert e using 1
  · rfl
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume, h.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with y hy hz
  rw [hy,hz]
  rfl

lemma sq_sum (f : FieldSpace) :
    HasSum (fun i => ‖amplitude f i‖ ^ 2) (∫ y, ‖f y‖^2 ∂boxMeasure) := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : IsProbabilityMeasure (volume : Measure Torus) := box_probability
  have e := hasSum_sq_mFourierCoeff (f.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at e
  convert e using 1
  · rfl
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := ℂ) volume] with y hy
  rw [hy]

lemma box_int {E : Type} [NormedAddCommGroup E] {f : Torus → E} (h : Continuous f) :
    Integrable f boxMeasure := by
  have : IsProbabilityMeasure boxMeasure := box_probability
  simpa using h.continuousOn.integrableOn_compact (μ := boxMeasure) isCompact_univ

def avgCLM (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : C(Torus,E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ y, f y ∂boxMeasure
      map_add' := fun f g => integral_add (box_int f.continuous) (box_int g.continuous)
      map_smul' := fun r f => integral_smul r (fun y => f y) }
    1 (fun f => by
      have : IsProbabilityMeasure boxMeasure := box_probability
      simpa using norm_integral_le_of_norm_le_const (μ := boxMeasure)
        (f := fun y => f y) (ae_of_all _ f.norm_coe_le_norm))

lemma avg_ct {X : Type} [TopologicalSpace X] {f : X → Torus → ℝ}
    (h : Continuous (Function.uncurry f)) : Continuous (fun x => ∫ y, f x y ∂boxMeasure) :=
  (avgCLM ℝ).continuous.comp (ContinuousMap.curry ⟨_,h⟩).continuous

lemma amp_eq (f : FieldSpace) (m : Mode) :
    amplitude f m = ∫ y, star (mFourier m y) * f y ∂boxMeasure := by
  simp only [amplitude, mFourierCoeff, mFourier_neg, smul_eq_mul]
  rfl

def ampCLM (m : Mode) : FieldSpace →L[ℝ] ℂ :=
  (avgCLM ℂ).comp (ContinuousLinearMap.mul ℝ FieldSpace (star (mFourier m)))

lemma amp_apply (m : Mode) (f : FieldSpace) : ampCLM m f = amplitude f m :=
  (amp_eq f m).symm

lemma amp_basis (m n : Mode) :
    amplitude (mFourier n) m = if m = n then 1 else 0 := by
  have h := orthonormal_iff_ite.mp orthonormal_mFourier m n
  rw [ContinuousMap.inner_toLp] at h
  rw [amp_eq]
  simpa only [mul_comm, Complex.star_def] using! h

variable {d : ℕ} {k : Fin d → Vec} {L lam T : ℝ} {x : Fin d → ℂ} {u : ℝ → FieldSpace}
def idx (k : Fin d → Vec) (i : Fin d) := modeIndex (k i)
lemma inj (hk : Function.Injective k) : Function.Injective (idx k) := by
  intro i j e
  exact hk (congrArg (fun m : Mode => (m 0,m 1,m 2)) e)

lemma amp_poly (k : Fin d → Vec) (x : Fin d → ℂ) (m : Mode) :
    amplitude (polynomialWave k x) m = ∑ i, if m = idx k i then x i else 0 := by
  rw [← amp_apply, polynomialWave, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [amp_apply, amp_eq]
  simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (star _), integral_const_mul,
    ← amp_eq, amp_basis,idx]
  split <;> simp_all

lemma amp_at (hk : Function.Injective k) (x : Fin d → ℂ) (i : Fin d) :
    amplitude (polynomialWave k x) (idx k i) = x i := by
  simp [amp_poly, (inj hk).eq_iff]
lemma amp_off (x : Fin d → ℂ) {m : Mode} (hm : m ∉ range (idx k)) :
    amplitude (polynomialWave k x) m = 0 := by
  rw [amp_poly]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hm ⟨i,h.symm⟩

lemma finite_sum {E : Type} [AddCommMonoid E] [TopologicalSpace E]
    (hk : Function.Injective k) {f : Mode → E} {b : Fin d → E}
    (h : ∀ m ∉ range (idx k), f m = 0) (e : ∀ i, f (idx k i) = b i) :
    HasSum f (∑ i, b i) := by
  rw [← (inj hk).hasSum_iff h, show f ∘ idx k = b from funext e]
  exact hasSum_fintype _

lemma poly_mass (hk : Function.Injective k) (x : Fin d → ℂ) :
    HasSum (fun m => ‖amplitude (polynomialWave k x) m‖^2) (mass x) :=
  finite_sum hk (fun m hm => by simp [amp_off x hm]) (fun i => by rw [amp_at hk])

lemma poly_pair (hk : Function.Injective k) (x : Fin d → ℂ) (h : FieldSpace) :
    (∑ i, star (x i) * amplitude h (idx k i)) =
      ∫ y, star (polynomialWave k x y) * h y ∂boxMeasure :=
  HasSum.unique (finite_sum hk (fun m hm => by simp [amp_off x hm])
    (fun i => by rw [amp_at hk])) (prod_sum _ _)

lemma amp_der (h : Regular L u) (t : ℝ) (m : Mode) :
    HasDerivAt (fun s => amplitude (u s) m) (amplitude (deriv u t) m) t := by
  simp_rw [← amp_apply]
  exact (ampCLM m).hasFDerivAt.comp_hasDerivAt t ((h.1.differentiable one_ne_zero t).hasDerivAt)

lemma amp_sub (f g : FieldSpace) (m : Mode) :
    amplitude (f-g) m = amplitude f m - amplitude g m := by
  simp_rw [← amp_apply, map_sub]
end

/-! ## Differentiation of the Fourier sums and conservation laws -/

section
variable {d : ℕ} {k : Fin d → Vec} {L lam T : ℝ} {x : Fin d → ℂ} {u : ℝ → FieldSpace}

def quart (f : FieldSpace) := ∫ y, ‖f y‖^4 ∂boxMeasure

lemma four_eq (f : FieldSpace) (y : Torus) :
    star (f y) * fullCubic f y = (‖f y‖^4 : ℝ) := by
  change star (f y) * (f y * star (f y) * f y) = _
  rw [show (4:ℕ) = 2+2 by decide, pow_add, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.conj_mul', Complex.star_def]
  ring

lemma quart_eq (f : FieldSpace) :
    (avgCLM ℂ) (star f * fullCubic f) = (quart f : ℂ) := by
  change (∫ y, star (f y) * fullCubic f y ∂boxMeasure) = _
  simp_rw [four_eq]
  rw [integral_complex_ofReal]
  rfl

def pairing (f h : FieldSpace) := (∫ y, star (f y) * h y ∂boxMeasure).re

lemma box_re {f : Torus → ℂ} (hf : Continuous f) :
    (∫ y, f y ∂boxMeasure).re = ∫ y, (f y).re ∂boxMeasure :=
  (integral_re (box_int hf)).symm

lemma quart_der (h : Regular L u) (t : ℝ) :
    HasDerivAt (fun s => quart (u s)) (4 * pairing (deriv u t) (fullCubic (u t))) t := by
  have a := (h.1.differentiable one_ne_zero t).hasDerivAt
  have b := a.star.mul ((a.mul a.star).mul a)
  have c := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((avgCLM ℂ).hasFDerivAt.comp_hasDerivAt t b)
  convert c using 1
  · funext s
    change _ = ((avgCLM ℂ) (star (u s) * fullCubic (u s))).re
    rw [quart_eq, Complex.ofReal_re]
  · let z := deriv u t
    let v := u t
    let w := star z * fullCubic v + star v *
      ((z * star v + v * star z) * v + v * star v * z)
    change 4 * (∫ y, star (z y) * fullCubic v y ∂boxMeasure).re =
      (∫ y, w y ∂boxMeasure).re
    rw [box_re (by fun_prop), box_re w.continuous,
      ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp [w,fullCubic]
    ring

def weight (L : ℝ) (m : Mode) := 1 + omega L m
lemma wt_one (L : ℝ) (m : Mode) : 1 ≤ weight L m :=
  le_add_of_nonneg_right (freq_nn _ _)
lemma wt_pos (L : ℝ) (m : Mode) : 0 ≤ weight L m := zero_le_one.trans (wt_one _ _)

def kinetic (L : ℝ) (f : FieldSpace) (m : Mode) := weight L m * ‖amplitude f m‖^2
def termD (u : ℝ → FieldSpace) (m : Mode) (t : ℝ) :=
  2 * (star (amplitude (deriv u t) m) * amplitude (u t) m).re

lemma kin_sum (h : Regular L u) (t : ℝ) : Summable (kinetic L (u t)) := by
  obtain ⟨b,hs,hb⟩ := h.2 t
  apply Summable.of_nonneg_of_le _ _ hs
  · exact fun m => mul_nonneg (wt_pos _ _) (sq_nonneg _)
  intro m
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (wt_pos L m)).trans (hb t ⟨by linarith, by linarith⟩ m)

lemma series_der (h : Regular L u) (t : ℝ) (w : Mode → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hw' : ∀ m, w m ≤ weight L m) :
    HasDerivAt (fun s => ∑' m, w m * ‖amplitude (u s) m‖^2)
      (∑' m, w m * termD u m t) t := by
  obtain ⟨b,hs,hb⟩ := h.2 t
  have ht : t ∈ Ioo (t-1) (t+1) := ⟨by linarith,by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := fun m s => w m * ‖amplitude (u s) m‖^2)
    (g' := fun m s => w m * termD u m s) hs isOpen_Ioo isPreconnected_Ioo
    (fun m s _ => (der_sq (amp_der h s m)).const_mul _) ?_ ht ?_ ht
  · intro m s hm
    rw [norm_mul, Real.norm_of_nonneg (hw m)]
    refine le_trans ?_ (hb s hm m)
    apply mul_le_mul (hw' m) _ (norm_nonneg _) (wt_pos _ _)
    rw [termD,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [norm_mul,norm_star]
    nlinarith [sq_nonneg (‖amplitude (u s) m‖ - ‖amplitude (deriv u s) m‖)]
  · exact Summable.of_nonneg_of_le (fun m => mul_nonneg (hw m) (sq_nonneg _))
      (fun m => mul_le_mul_of_nonneg_right (hw' m) (sq_nonneg _)) (kin_sum h t)

lemma massD (h : SolvesFull k L lam x u) (t : ℝ) :
    HasSum (fun m => termD u m t) 0 := by
  have a := prod_sum (u t) (fullCubic (u t))
  simp_rw [four_eq, integral_complex_ofReal] at a
  have b := (Complex.imCLM.hasSum a).mul_left (2 * coupling L lam)
  convert b using 1
  · funext m
    simp [termD,h.2.2]
    ring
  · simp

lemma full_mass (hk : Function.Injective k) (h : SolvesFull k L lam x u) (t : ℝ) :
    HasSum (fun m => ‖amplitude (u t) m‖^2) (mass x) := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑' m, ‖amplitude (u r) m‖^2) 0 s := by
    simpa only [one_mul,(massD h s).tsum_eq] using
      series_der h.2.1 s (fun _ => 1) (fun _ => zero_le_one) (wt_one L)
  have e := const_path hd t
  rw [h.1, (poly_mass hk x).tsum_eq] at e
  rw [← e]
  exact (sq_sum (u t)).summable.hasSum

def Htot (L lam : ℝ) (f : FieldSpace) :=
  (∑' m, kinetic L f m) + coupling L lam / 2 * quart f

lemma full_energy (h : SolvesFull k L lam x u) (t : ℝ) :
    Htot L lam (u t) = Htot L lam (u 0) := by
  apply const_path (f := fun s => Htot L lam (u s)) _ t
  intro s
  have e := (massD h s).sub ((Complex.reCLM.hasSum
    (prod_sum (deriv u s) (fullCubic (u s)))).mul_left (2 * coupling L lam))
  have a : HasSum (fun m => weight L m * termD u m s)
      (0 - 2 * coupling L lam * pairing (deriv u s) (fullCubic (u s))) := by
    convert e using 1
    · funext m
      simp [termD,weight,h.2.2]
      ring
    · rfl
  convert (series_der h.2.1 s (weight L) (wt_pos L) (fun _ => le_rfl)).add
    ((quart_der h.2.1 s).const_mul (coupling L lam / 2)) using 1
  · rfl
  rw [a.tsum_eq]
  ring
end

/-! ## Finite corrections to the conserved quantities and measurable maxima -/

section
variable {d : ℕ} {k : Fin d → Vec} {L lam T : ℝ} {x : Fin d → ℂ} {u : ℝ → FieldSpace}
  {U : (Fin d → ℂ) → ℝ → FieldSpace}

lemma omega_idx (L : ℝ) (k : Fin d → Vec) (i : Fin d) :
    omega L (idx k i) = freqSq L (k i) := rfl

def base (k : Fin d → Vec) (L lam : ℝ) (x : Fin d → ℂ) :=
  (∑ i, weight L (idx k i) * ‖x i‖^2) + coupling L lam / 2 * quart (polynomialWave k x)

lemma Hbase (hk : Function.Injective k) (h : SolvesFull k L lam x u) (t : ℝ) :
    Htot L lam (u t) = base k L lam x := by
  rw [full_energy h t,h.1,Htot,base]
  congr 1
  exact (finite_sum hk (fun m hm => by simp [kinetic,amp_off x hm])
    (fun i => by rw [kinetic,amp_at hk])).tsum_eq

def correction (k : Fin d → Vec) (L : ℝ) (u : ℝ → FieldSpace) (x : Fin d → ℂ)
    (t : ℝ) (i : Fin d) :=
  weight L (idx k i) * (‖x i‖^2 -
    2 * (star (freeWave k L t x i) * amplitude (u t) (idx k i)).re)

lemma sub_sq (a b : ℂ) : ‖a-b‖^2 = ‖a‖^2 + (‖b‖^2 - 2*(star b*a).re) := by
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

lemma error_repr (hk : Function.Injective k) (h : SolvesFull k L lam x u) (t : ℝ) :
    Summable (errorTerm k L u x t) ∧
    fullError k L lam u x t = base k L lam x + ∑ i, correction k L u x t i := by
  have e : HasSum (fun m => errorTerm k L u x t m - kinetic L (u t) m)
      (∑ i, correction k L u x t i) := by
    apply finite_sum hk
    · intro m hm
      simp [errorTerm,amp_sub,amp_off _ hm,kinetic,weight]
    intro i
    rw [errorTerm,amp_sub,amp_at hk,sub_sq,free_norm,kinetic,correction,weight]
    ring
  have a := e.add (kin_sum h.2.1 t).hasSum
  simp only [sub_add_cancel] at a
  refine ⟨a.summable, ?_⟩
  rw [fullError,a.tsum_eq,← Hbase hk h t,Htot,quart]
  ring

def changeCorr (k : Fin d → Vec) (u : ℝ → FieldSpace) (x : Fin d → ℂ) (t : ℝ) (i : Fin d) :=
  |‖amplitude (u t) (idx k i)‖^2 - ‖x i‖^2| - ‖amplitude (u t) (idx k i)‖^2

lemma change_repr (hk : Function.Injective k) (h : SolvesFull k L lam x u) (t : ℝ) :
    Summable (changeTerm u t) ∧ fullChange u t = (∑ i, changeCorr k u x t i) + mass x := by
  have e : HasSum (fun m => changeTerm u t m - ‖amplitude (u t) m‖^2)
      (∑ i, changeCorr k u x t i) := by
    apply finite_sum hk
    · intro m hm
      simp [changeTerm,h.1,amp_off x hm,abs_of_nonneg (sq_nonneg (‖amplitude (u t) m‖))]
    intro i
    rw [changeTerm,h.1,amp_at hk,changeCorr]
  have a := e.add (full_mass hk h t)
  simp only [sub_add_cancel] at a
  exact ⟨a.summable,a.tsum_eq⟩

def fullSlope (k : Fin d → Vec) (L lam t : ℝ) (x : Fin d → ℂ) (f : FieldSpace) :=
  -4 * coupling L lam *
    (∫ y, star (polynomialWave k (zfree k L t x) y) * fullCubic f y ∂boxMeasure).im

lemma error_der (hk : Function.Injective k) (h : SolvesFull k L lam x u) (t : ℝ) :
    HasDerivAt (fullError k L lam u x) (fullSlope k L lam t x (u t)) t := by
  have e : fullError k L lam u x = fun s => base k L lam x + ∑ i, correction k L u x s i :=
    funext fun s => (error_repr hk h s).2
  rw [e,fullSlope,← poly_pair hk,Complex.im_sum,Finset.mul_sum]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i _
  have a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((free_der k L t x i).star.mul (amp_der h.2.1 t (idx k i)))
  convert (((a.const_mul 2).const_sub (‖x i‖^2)).const_mul (weight L (idx k i))) using 1
  · rfl
  simp [h.2.2,weight,omega_idx,zfree,wt]
  ring

lemma change_ct (hk : Function.Injective k) (h : SolvesFull k L lam x u) :
    Continuous (fullChange u) := by
  rw [show fullChange u = _ from funext fun t => (change_repr hk h t).2]
  have c (i : Fin d) : Continuous (fun t => amplitude (u t) (idx k i)) :=
    continuous_iff_continuousAt.mpr fun t => (amp_der h.2.1 t _).continuousAt
  unfold changeCorr
  fun_prop

lemma error_ct (hk : Function.Injective k) (h : SolvesFull k L lam x u) :
    Continuous (fullError k L lam u x) :=
  continuous_iff_continuousAt.mpr fun t => (error_der hk h t).continuousAt

lemma max_meas {X : Type} [MeasurableSpace X] {F : X → ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ∀ x, Continuous (F x)) (hm : ∀ t, Measurable (fun x => F x t)) :
    Measurable (fun x => sSup (F x '' Icc 0 T)) := by
  let I := Icc (0:ℝ) T
  have : Nonempty I := ⟨⟨0,left_mem_Icc.mpr hT⟩⟩
  let a := TopologicalSpace.denseSeq I
  have e (x : X) : sSup (F x '' Icc 0 T) = ⨆ n, F x (a n) := by
    have b : BddAbove (F x '' I) := (isCompact_Icc.image (hc x)).bddAbove
    have bs : BddAbove (range fun n => F x (a n)) := b.mono (by
      rintro _ ⟨n,rfl⟩
      exact mem_image_of_mem _ (a n).2)
    refine le_antisymm (csSup_le ((nonempty_Icc.mpr hT).image _) ?_)
      (ciSup_le fun n => le_csSup b (mem_image_of_mem _ (a n).2))
    rintro _ ⟨t,ht,rfl⟩
    have cl : IsClosed {s : I | F x s ≤ ⨆ n, F x (a n)} :=
      isClosed_le ((hc x).comp continuous_subtype_val) continuous_const
    exact closure_minimal (s := range a) (by
      rintro _ ⟨n,rfl⟩
      exact le_ciSup bs n) cl (TopologicalSpace.denseRange_denseSeq I ⟨t,ht⟩)
  simp_rw [e]
  exact Measurable.iSup fun n => hm (a n)

lemma poly_ct (k : Fin d → Vec) : Continuous (polynomialWave k) := by
  unfold polynomialWave
  fun_prop

lemma base_ct (k : Fin d → Vec) (L lam : ℝ) : Continuous (base k L lam) := by
  have c : Continuous (fun x => quart (polynomialWave k x)) := by
    apply avg_ct
    have a := poly_ct k
    unfold Function.uncurry
    fun_prop
  unfold base
  fun_prop

variable (hk : Function.Injective k) (hu : ∀ x, SolvesFull k L lam x (U x))
  (hm : ∀ t i, Measurable (fun x => amplitude (U x t) (idx k i)))
include hk hu hm in
lemma max_err_meas (hT : 0 ≤ T) : Measurable (fullPeakError k L lam U T) := by
  apply max_meas hT (fun x => error_ct hk (hu x))
  intro t
  simp_rw [fun x => (error_repr hk (hu x) t).2]
  have a := (base_ct k L lam).measurable
  have b (i) : Measurable (fun x => star (freeWave k L t x i)) := by
    apply Continuous.measurable
    unfold freeWave
    fun_prop
  unfold correction
  fun_prop

include hk hu hm in
lemma max_ch_meas (hT : 0 ≤ T) : Measurable (fullPeakChange U T) := by
  apply max_meas hT (fun x => change_ct hk (hu x))
  intro t
  simp_rw [fun x => (change_repr hk (hu x) t).2]
  unfold changeCorr mass
  fun_prop
end

/-! ## Moments of the free field and the comparison inequalities -/

section
variable {d K m p : ℕ} {k : Fin d → Vec} {L lam T R : ℝ} {x : Fin d → ℂ} {u : ℝ → FieldSpace}
  {U : (Fin d → ℂ) → ℝ → FieldSpace} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

lemma space_bnd [IsProbabilityMeasure P] {F : Torus → (Fin d → ℂ) → ℝ} {a : ℝ}
    (hc : Continuous (Function.uncurry F)) (hn : ∀ y x, 0 ≤ F y x)
    (h : ∀ y, Bnd P (F y) a) : Bnd P (fun x => ∫ y, F y x ∂boxMeasure) a := by
  have : IsProbabilityMeasure boxMeasure := box_probability
  have hi : Integrable (Function.uncurry F) (boxMeasure.prod P) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun y => (h y).1, (integrable_const a).mono' ?_ ?_⟩
    · exact hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hn y _)]
      rw [abs_of_nonneg (integral_nonneg (hn y))]
      exact (h y).2
  refine ⟨hi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hi]
  exact (integral_mono hi.integral_prod_left (integrable_const a) (fun y => (h y).2)).trans
    (by simp)

lemma basis_norm (m : Mode) (y : Torus) : ‖mFourier m y‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

def momentAvg (k : Fin d → Vec) (L : ℝ) (w : Fin d → ℝ) (m : ℕ)
    (t : ℝ) (x : Fin d → ℂ) :=
  ∫ y, ‖polynomialWave k (fun i => w i * freeWave k L t x i) y‖ ^ (2*m) ∂boxMeasure

lemma avg_nn (k : Fin d → Vec) (L : ℝ) (w : Fin d → ℝ) (m : ℕ)
    (t : ℝ) (x : Fin d → ℂ) : 0 ≤ momentAvg k L w m t x :=
  integral_nonneg fun _ => by positivity

lemma avg_cont (k : Fin d → Vec) (L : ℝ) (w : Fin d → ℝ) (m : ℕ) :
    Continuous (Function.uncurry (momentAvg k L w m)) := by
  apply avg_ct
  have a := poly_ct k
  unfold Function.uncurry freeWave
  fun_prop

lemma avg_bnd [Nonempty (Fin d)] [IsProbabilityMeasure P]
    (h : Matches K n P) (hn : ∀ i, 0 ≤ n i)
    (k : Fin d → Vec) (L : ℝ) {w : Fin d → ℝ} (hw : ∀ i, |w i| ≤ 1)
    (hm : 2*m ≤ K) (t : ℝ) :
    Bnd P (momentAvg k L w m t) (m.factorial * varianceSum n ^ m) := by
  unfold momentAvg
  apply space_bnd _ (fun _ _ => by positivity)
  · intro y
    let c := fun i => (w i : ℂ) * freeWave k L t (fun _ => 1) i * mFourier (idx k i) y
    have e (x : Fin d → ℂ) :
        polynomialWave k (fun i => w i * freeWave k L t x i) y = form c x := by
      simp only [polynomialWave,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,form]
      apply Finset.sum_congr rfl
      intro i _
      simp [c, freeWave,idx]
      ring
    simp_rw [e]
    have hv : total n c ≤ varianceSum n := by
      apply Finset.sum_le_sum
      intro i _
      simp only [c, norm_mul, free_norm, basis_norm, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (hn i) (pow_le_one₀ (abs_nonneg _) (hw i))
    have ht : 0 ≤ total n c := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hn i)
    obtain ⟨hi,he⟩ := h.moment hn c hm
    exact ⟨hi, he.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hv _) (by positivity))⟩
  · have a := poly_ct k
    unfold Function.uncurry freeWave
    fun_prop

lemma init_bnd [Nonempty (Fin d)] [IsProbabilityMeasure P]
    (hg : 0 ≤ coupling L lam) (hm : Matches K n P)
    (hn : ∀ i, 0 ≤ n i) (hk : 4 ≤ K) :
    Bnd P (fun x => coupling L lam / 2 * quart (polynomialWave k x)) (coupling L lam * varianceSum n ^ 2) := by
  have a := avg_bnd hm hn k L (w := fun _ => 1) (by simp) (m := 2) hk 0
  have e : momentAvg k L (fun _ => 1) 2 0 = fun x => quart (polynomialWave k x) := by
    ext x
    simp [momentAvg,freeWave,quart]
  rw [e] at a
  convert a.scale (show 0 ≤ coupling L lam/2 by positivity) using 1
  norm_num [Nat.factorial]
  ring

lemma zero_err (h : SolvesFull k L lam x u) :
    fullError k L lam u x 0 = coupling L lam / 2 * quart (polynomialWave k x) := by
  have e : freeWave k L 0 x = x := by ext; simp [freeWave]
  simp [fullError,errorTerm,h.1,e,amplitude,mFourierCoeff,quart]

lemma err_positive (k : Fin d → Vec) (hg : 0 ≤ coupling L lam) (u : ℝ → FieldSpace)
    (x : Fin d → ℂ) (t : ℝ) : 0 ≤ fullError k L lam u x t :=
  add_nonneg (tsum_nonneg fun m => mul_nonneg (wt_pos L m) (sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))

lemma peak_bound (hk : Function.Injective k) (hu : ∀ x, SolvesFull k L lam x (U x))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Fin d → ℂ) :
    fullError k L lam (U x) x t ≤ fullPeakError k L lam U T x :=
  le_csSup (isCompact_Icc.image (error_ct hk (hu x))).bddAbove (mem_image_of_mem _ ht)

lemma err_lower (hk : Function.Injective k) (h : SolvesFull k L lam x u) (t : ℝ) :
    (∫ y, ‖(u t - polynomialWave k (freeWave k L t x)) y‖^2 ∂boxMeasure) +
      coupling L lam / 2 * quart (u t) ≤ fullError k L lam u x t := by
  apply add_le_add_left
  exact hasSum_le (fun m => le_mul_of_one_le_left (sq_nonneg _) (wt_one L m))
    (sq_sum _) (error_repr hk h t).1.hasSum

lemma slope_upper (hg : 0 ≤ coupling L lam) (k : Fin d → Vec) (t : ℝ) (x : Fin d → ℂ)
    (f : FieldSpace) :
    fullSlope k L lam t x f ≤
      ∫ y, 4 * coupling L lam * ‖f y‖^3 * ‖polynomialWave k (zfree k L t x) y‖ ∂boxMeasure := by
  let w := polynomialWave k (zfree k L t x)
  let F := fun y => star (w y) * fullCubic f y
  have e : fullSlope k L lam t x f ≤ 4 * coupling L lam * ‖∫ y, F y ∂boxMeasure‖ := by
    rw [fullSlope,neg_mul,neg_mul,neg_mul_eq_mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (by positivity)
  refine e.trans ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (by positivity : 0 ≤ 4 * coupling L lam)).trans ?_)
  rw [← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  simp [F,w,fullCubic]
  ring
end

/-! ## Four-mode and higher-moment bounds for the comparison energy -/

section
variable {d K m p : ℕ} {k : Fin d → Vec} {L lam T R : ℝ} {x : Fin d → ℂ} {u : ℝ → FieldSpace}
  {U : (Fin d → ℂ) → ℝ → FieldSpace} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

lemma box_add {f g : Torus → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ y, f y ∂boxMeasure) + (∫ y, g y ∂boxMeasure) = ∫ y, f y + g y ∂boxMeasure :=
  (integral_add (box_int hf) (box_int hg)).symm

lemma slope_four (hk : Function.Injective k) (hg : 0 ≤ coupling L lam)
    (hu : SolvesFull k L lam x u) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    h * fullSlope k L lam t x (u t) ≤ 6 * fullError k L lam u x t +
      coupling L lam * h^4 * momentAvg k L (wt k L) 2 t x := by
  have low : coupling L lam / 2 * quart (u t) ≤ fullError k L lam u x t :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)).trans (err_lower hk hu t)
  refine (mul_le_mul_of_nonneg_left (slope_upper hg k t x (u t)) hh.le).trans
    (le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ) ≤ 6)) _))
  unfold quart momentAvg
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    box_add (by fun_prop) (by fun_prop)]
  apply integral_mono (box_int (by fun_prop)) (box_int (by fun_prop))
  intro y
  have e := mul_le_mul_of_nonneg_left (young4 (‖u t y‖)
    (h * ‖polynomialWave k (zfree k L t x) y‖)) hg
  rw [show (fun i => (wt k L i : ℂ) * freeWave k L t x i) = zfree k L t x from rfl]
  norm_num at e ⊢
  linarith only [e]

lemma avg_time (k : Fin d → Vec) (L : ℝ) (w : Fin d → ℝ)
    (m : ℕ) (x : Fin d → ℂ) : Continuous (fun s => momentAvg k L w m s x) := by
  have h := (avg_cont k L w m).comp (show Continuous (fun s : ℝ => (s,x)) by fun_prop)
  simpa only [Function.comp_def,Function.uncurry_apply_pair] using h

lemma four_pointwise (hk : Function.Injective k) (hg : 0 ≤ coupling L lam)
    (x : Fin d → ℂ) (h : SolvesFull k L lam x (U x)) (hT : 0 ≤ T) :
    fullPeakError k L lam U T x ≤ (1+2*T)^3 * (coupling L lam / 2 * quart (polynomialWave k x) +
      coupling L lam * ∫ t in (0:ℝ)..T, momentAvg k L (wt k L) 2 t x) := by
  let E := fun t => fullError k L lam (U x) x t
  let b := fun t => momentAvg k L (wt k L) 2 t x
  apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
  rintro _ ⟨t,ht,rfl⟩
  have D (s) (hs : s ∈ Icc 0 T) : ∃ d, HasDerivAt (fun r => E r / (1+2*r)^3) d s ∧
      d ≤ coupling L lam * b s := by
    have hs' : 0 < 1+2*s := by linarith [hs.1]
    refine ⟨_,(error_der hk h s).fun_div ((((hasDerivAt_id' s).const_mul 2).const_add 1).fun_pow 3)
      (by positivity), ?_⟩
    have hh := slope_four hk hg h s hs'
    apply (div_le_iff₀ (by positivity)).mpr
    unfold b
    norm_num
    linear_combination (1+2*s)^2 * hh
  have he := integrate_le (g := fun s => coupling L lam * b s) ht (continuous_const.mul (avg_time k L (wt k L) 2 x))
    (fun s => mul_nonneg hg (avg_nn _ _ _ _ _ _)) D
  simp only [E, b, zero_err h, mul_zero, add_zero, one_pow, div_one,
    intervalIntegral.integral_const_mul] at he
  have ht' : 0 < 1+2*t := by linarith [ht.1]
  have hpos := (div_nonneg (err_positive k hg (U x) x t) (pow_nonneg ht'.le 3)).trans he
  rw [mul_comm ((1+2*T)^3)]
  exact ((div_le_iff₀ (by positivity)).mp he).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le (show 1 + 2*t ≤ 1 + 2*T by linarith [ht.2]) 3) hpos)

lemma four_bound [Nonempty (Fin d)] [IsProbabilityMeasure P] (hk : Function.Injective k)
    (hg : 0 ≤ coupling L lam) (hw : ∀ i, freqSq L (k i) ≤ 1)
    (hu : ∀ x, SolvesFull k L lam x (U x)) (hc : ∀ t i, Measurable (fun x => amplitude (U x t) (idx k i)))
    (hm : Matches 4 n P) (hn : ∀ i, 0 ≤ n i) (hT : 0 ≤ T) :
    Bnd P (fullPeakError k L lam U T) (varianceSum n * rate L lam n * (1+2*T)^4) := by
  have a := init_bnd (k := k) hg hm hn le_rfl
  have b := Bnd.time hT (avg_cont k L (wt k L) 2) (avg_nn _ _ _ _)
    (avg_bnd hm hn k L (wt_le hw) le_rfl)
  have h := ((a.plus (b.scale hg)).scale (show 0 ≤ (1+2*T)^3 by positivity)).dom
    (max_err_meas hk hu hc hT).aestronglyMeasurable
    (fun x => (err_positive k hg (U x) x 0).trans (peak_bound hk hu (left_mem_Icc.mpr hT) x))
    (fun x => four_pointwise hk hg x (hu x) hT)
  convert h using 1
  norm_num [rate, Nat.factorial]
  ring

def sourceTerm (k : Fin d → Vec) (L lam R : ℝ) (p : ℕ) (s : ℝ) (x : Fin d → ℂ) :=
  8 * coupling L lam * (3 * momentAvg k L (fun _ => 1) 2 s x + momentAvg k L (wt k L) 2 s x) +
  coef (coupling L lam) R p * momentAvg k L (wt k L) p s x

lemma slope_higher (hk : Function.Injective k) (hg : 0 ≤ coupling L lam)
    (hu : SolvesFull k L lam x u) (hR : 0 < R) (hp : 2 ≤ p) (t : ℝ) :
    fullSlope k L lam t x (u t) ≤ 8/R * fullError k L lam u x t + sourceTerm k L lam R p t x := by
  refine (slope_upper hg k t x (u t)).trans (le_trans ?_
    (add_le_add_left (mul_le_mul_of_nonneg_left (err_lower hk hu t) (by positivity : 0 ≤ 8/R)) _))
  unfold sourceTerm momentAvg quart
  simp only [Complex.ofReal_one, one_mul]
  repeat' first | rw [← integral_const_mul] | rw [box_add (by fun_prop) (by fun_prop)]
  apply integral_mono (box_int (by fun_prop)) (box_int (by fun_prop))
  intro y
  apply scalar_even hg hR (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) _ hp
  rw [ContinuousMap.sub_apply]
  exact le_add_of_sub_left_le (norm_sub_norm_le _ _)

lemma sourceTerm_nn (k : Fin d → Vec) (hg : 0 ≤ coupling L lam) (hR : 0 ≤ R)
    (p : ℕ) (t : ℝ) (x : Fin d → ℂ) : 0 ≤ sourceTerm k L lam R p t x := by
  unfold sourceTerm coef
  exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num)
    (avg_nn _ _ _ _ _ _)) (avg_nn _ _ _ _ _ _))) (mul_nonneg (by positivity)
      (avg_nn _ _ _ _ _ _))

lemma sourceTerm_ct (k : Fin d → Vec) (L lam R : ℝ) (p : ℕ) :
    Continuous (Function.uncurry (sourceTerm k L lam R p)) := by
  exact (continuous_const.mul ((continuous_const.mul (avg_cont k L (fun _ => 1) 2)).add
    (avg_cont k L (wt k L) 2))).add (continuous_const.mul (avg_cont k L (wt k L) p))

lemma even_pointwise (hk : Function.Injective k) (hg : 0 ≤ coupling L lam)
    (hp : 2 ≤ p) (x : Fin d → ℂ) (hu : ∀ z, SolvesFull k L lam z (U z)) (hT : 0 ≤ T) :
    fullPeakError k L lam U T x ≤ 2 * (coupling L lam / 2 * quart (polynomialWave k x) +
      ∫ s in (0:ℝ)..T, sourceTerm k L lam (16*T) p s x) := by
  let A := fullPeakError k L lam U T x
  have ha : 0 ≤ A := (err_positive k hg (U x) x 0).trans (peak_bound hk hu (left_mem_Icc.mpr hT) x)
  suffices A ≤ A/2 + (coupling L lam / 2 * quart (polynomialWave k x) +
      ∫ s in (0:ℝ)..T, sourceTerm k L lam (16*T) p s x) by unfold A at *; linarith
  apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
  rintro _ ⟨t,ht,rfl⟩
  rcases hT.eq_or_lt with h0 | h0
  · subst T
    have e : t = 0 := le_antisymm ht.2 ht.1
    simp only [e, zero_err (hu x), intervalIntegral.integral_same, add_zero]
    exact le_add_of_nonneg_left (by positivity)
  let f := fun s => sourceTerm k L lam (16*T) p s x
  have hf := (sourceTerm_ct k L lam (16*T) p).comp (show Continuous (fun s : ℝ => (s,x)) by fun_prop)
  change Continuous f at hf
  have D (s) (hs : s ∈ Icc 0 T) : ∃ y, HasDerivAt (fun u => fullError k L lam (U x) x u) y s ∧
      y ≤ 8/(16*T)*A + f s := by
    exact ⟨_, error_der hk (hu x) s, (slope_higher hk hg (hu x) (by positivity : 0 < 16*T) hp s).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (peak_bound hk hu hs x) (by positivity)) _)⟩
  have a := integrate_le (g := fun s => 8/(16*T)*A + f s) ht (continuous_const.add hf)
    (fun s => add_nonneg (by positivity) (sourceTerm_nn k hg (by positivity) p s x)) D
  rw [zero_err (hu x), intervalIntegral.integral_add intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show T * (8/(16*T)*A) = A/2 by field_simp; ring] at a
  unfold f at a
  linarith

lemma higher_bound [Nonempty (Fin d)] [IsProbabilityMeasure P] (hk : Function.Injective k)
    (hg : 0 ≤ coupling L lam) (hw : ∀ i, freqSq L (k i) ≤ 1) (hp : 2 ≤ p)
    (hu : ∀ x, SolvesFull k L lam x (U x)) (hc : ∀ t i, Measurable (fun x => amplitude (U x t) (idx k i)))
    (hm : Matches (2*p) n P) (hn : ∀ i, 0 ≤ n i) (hT : 0 ≤ T) :
    Bnd P (fullPeakError k L lam U T) (varianceSum n * evenBound p (rate L lam n) T) := by
  have a := init_bnd (k := k) hg hm hn (by omega)
  have b := Bnd.time hT (sourceTerm_ct k L lam (16*T) p) (sourceTerm_nn k hg (by positivity) p)
    (fun t => ((((avg_bnd hm hn k L (w := fun _ => 1) (by simp) (m := 2)
      (by omega) t).scale (show (0:ℝ) ≤ 3 by norm_num)).plus
        (avg_bnd hm hn k L (wt_le hw) (m := 2) (by omega) t)).scale
          (show 0 ≤ 8*coupling L lam by positivity)).plus
        ((avg_bnd hm hn k L (wt_le hw) le_rfl t).scale
          (show 0 ≤ coef (coupling L lam) (16*T) p by unfold coef; positivity)))
  have h := ((a.plus b).scale (show (0:ℝ) ≤ 2 by norm_num)).dom
    (max_err_meas hk hu hc hT).aestronglyMeasurable
    (fun x => (err_positive k hg (U x) x 0).trans (peak_bound hk hu (left_mem_Icc.mpr hT) x))
    (fun x => even_pointwise hk hg hp x hu hT)
  convert h using 1
  unfold evenBound rate
  rw [mul_add (varianceSum n), ← coef_eq _ _ _ hp]
  norm_num [show Nat.factorial 2 = 2 by decide]
  ring
end

/-! ## From comparison energy to total intensity change -/

section
variable {d K : ℕ} {k : Fin d → Vec} {L lam T r : ℝ} {x : Fin d → ℂ} {u : ℝ → FieldSpace}
  {U : (Fin d → ℂ) → ℝ → FieldSpace} {n : Fin d → ℝ} {P : Measure (Fin d → ℂ)}

lemma free_amp (hk : Function.Injective k) (h : SolvesFull k L lam x u)
    (t : ℝ) (m : Mode) :
    ‖amplitude (polynomialWave k (freeWave k L t x)) m‖ = ‖amplitude (u 0) m‖ := by
  rw [h.1]
  by_cases hm : m ∈ range (idx k)
  · obtain ⟨i,rfl⟩ := hm
    rw [amp_at hk,amp_at hk,free_norm]
  rw [amp_off _ hm,amp_off _ hm]

lemma change_point (hk : Function.Injective k) (h : SolvesFull k L lam x u)
    (hg : 0 ≤ coupling L lam) (hr : 0 < r) (t : ℝ) :
    r * fullChange u t ≤ fullError k L lam u x t + r^2 * mass x := by
  have e := (error_repr hk h t).1.hasSum
  have a := ((change_repr hk h t).1.hasSum).mul_left r
  have b := e.add (((full_mass hk h t).add (full_mass hk h 0)).mul_left (r^2/2))
  have hn : 0 ≤ coupling L lam / 2 * ∫ y, ‖u t y‖^4 ∂boxMeasure :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  rw [fullError,show r^2 * mass x = r^2 / 2 * (mass x + mass x) by ring]
  refine le_trans ?_ (add_le_add_left (le_add_of_nonneg_right hn) _)
  apply hasSum_le _ a b
  intro m
  have c := change_scalar (amplitude (u t) m)
    (amplitude (polynomialWave k (freeWave k L t x)) m) hr
  rw [free_amp hk h,← amp_sub] at c
  exact c.trans (add_le_add_left (le_mul_of_one_le_left (sq_nonneg _) (wt_one L m)) _)

lemma change_bound (hk : Function.Injective k) (hu : ∀ x, SolvesFull k L lam x (U x))
    (hc : ∀ t i, Measurable (fun x => amplitude (U x t) (idx k i)))
    (hg : 0 ≤ coupling L lam) (hm : Matches K n P) (hn : ∀ i, 0 ≤ n i) (hK : 1 ≤ K)
    (hT : 0 ≤ T) (hr : 0 < r) (hb : Bnd P (fullPeakError k L lam U T) (varianceSum n * r^2)) :
    Integrable (fullPeakChange U T) P ∧ (∫ x, fullPeakChange U T x ∂P) / (activeCount n : ℝ) ≤
      2 * (varianceSum n / (activeCount n : ℝ)) * r := by
  have hp := max_ch_meas hk hu hc hT
  have hn' (x) : 0 ≤ fullPeakChange U T x :=
    (tsum_nonneg (g := changeTerm (U x) 0) (fun _ => abs_nonneg _)).trans
      (le_csSup (isCompact_Icc.image (change_ct hk (hu x))).bddAbove
        (mem_image_of_mem _ (left_mem_Icc.mpr hT)))
  have a := (hb.plus ((hm.mass_int hn hK).scale (sq_nonneg r))).scale (inv_nonneg.mpr hr.le)
  have hle (x) : fullPeakChange U T x ≤ r⁻¹ * (fullPeakError k L lam U T x + r^2 * mass x) := by
    apply csSup_le (Set.Nonempty.image _ (nonempty_Icc.mpr hT))
    rintro _ ⟨t,ht,rfl⟩
    rw [le_inv_mul_iff₀ hr]
    exact (change_point hk (hu x) hg hr t).trans (add_le_add_left (peak_bound hk hu ht x) _)
  have A := a.dom hp.aestronglyMeasurable hn' hle
  refine ⟨A.1, (div_le_div_of_nonneg_right A.2 (Nat.cast_nonneg _)).trans ?_⟩
  rw [show r⁻¹ * (varianceSum n * r^2 + r^2 * varianceSum n) = 2*varianceSum n*r by field_simp; ring]
  exact le_of_eq (by ring)
end

/-! ## Main theorems -/

set_option linter.unusedVariables false in
/-- Proposition rate. Four matching modes force zero two-sided initial derivative
of each mean intensity for the projected dynamics. -/
theorem initial_mean_rate {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ × ℤ × ℤ)
    (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hk : Function.Injective k)
    (hw : ∀ i, freqSq L (k i) ≤ 1)
    (U : (Fin d → ℂ) → ℝ → Fin d → ℂ)
    (hu : ∀ x, Solves k L lam x (U x))
    (n : Fin d → ℝ) (P : Measure (Fin d → ℂ))
    (hn : ∀ i, 0 ≤ n i) (hS : 0 < varianceSum n)
    (hP : IsProbabilityMeasure P) (hm : Matches 4 n P) :
    ∀ i : Fin d,
      (∀ t : ℝ, Integrable (fun x => ‖U x t i‖ ^ 2) P) ∧
      HasDerivAt (fun t : ℝ => ∫ x, ‖U x t i‖ ^ 2 ∂P) 0 0 := by
  obtain ⟨V,_,uniq,hc⟩ := dynamics k L lam
  have e : U = V := funext fun x => uniq x _ (hu x)
  subst V
  intro i
  have hi (t : ℝ) : Integrable (fun x => ‖U x t i‖^2) P := by
    have c := flow_cont hc t
    refine (hm.mass_int hn (by decide)).1.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← ((hu x).cons t).1]
    exact Finset.single_le_sum (f := fun j => ‖U x t j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine ⟨hi, ?_⟩
  let D := fun t x => 2 * coupling L lam * ∑ j, ∑ l, ∑ r, flux k i j l r (U x t)
  have hd0 : AEStronglyMeasurable (D 0) P := by
    apply Continuous.aestronglyMeasurable
    have c := flow_cont hc 0
    have h (j l r) := flux_ct k i j l r
    unfold D
    fun_prop
  have b (x : Fin d → ℂ) (t : ℝ) (_ : t ∈ Set.univ) :
      ‖D t x‖ ≤ ‖2 * coupling L lam‖ * ((d:ℝ)^3 * mass x ^ 2) := by
    unfold D
    rw [norm_mul, ← ((hu x).cons t).1]
    exact mul_le_mul_of_nonneg_left (triple_bd_sum k i _) (norm_nonneg _)
  have a := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => ‖U x t i‖^2) (F' := D) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi 0) hd0
    (ae_of_all _ b) (((mass_sq_int hn hm).const_mul _).const_mul _)
    (ae_of_all _ fun x t _ => flux_der (hu x) t i)).2
  have hz := zero_sum (P := P) (fun j => zero_sum (fun l =>
    zero_sum (fun r => flux_zero hn hm k i j l r)))
  unfold D at a
  simp_rw [fun x => (hu x).1, integral_const_mul, hz.2, mul_zero] at a
  exact a

/-- Theorem full. Both protection estimates for any regular global solution family.
The fixed-time measurability hypothesis on the originally listed coefficients follows
from the H¹ continuous dependence cited in Burq–Gérard–Tzvetkov (2005), pp. 2–3. -/
theorem full_protection {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ × ℤ × ℤ)
    (L lam : ℝ) (hL : 0 < L) (hlam : 0 < lam) (hk : Function.Injective k)
    (hw : ∀ i, freqSq L (k i) ≤ 1)
    (U : (Fin d → ℂ) → ℝ → C(Torus, ℂ))
    (hu : ∀ x, SolvesFull k L lam x (U x))
    (hmeas : ∀ (t : ℝ) (i : Fin d),
      Measurable (fun x => amplitude (U x t) (modeIndex (k i))))
    (n : Fin d → ℝ) (P : Measure (Fin d → ℂ))
    (hn : ∀ i, 0 ≤ n i) (hS : 0 < varianceSum n)
    (hP : IsProbabilityMeasure P) (T : ℝ) (hT : 0 ≤ T) :
    (∀ x,
      (∀ t : ℝ, Summable (errorTerm k L (U x) x t) ∧
        Summable (changeTerm (U x) t)) ∧
      Continuous (fullError k L lam (U x) x) ∧
      Continuous (fullChange (U x))) ∧
    (Matches 4 n P →
      Integrable (fullPeakError k L lam U T) P ∧
      Integrable (fullPeakChange U T) P ∧
      (∫ x, fullPeakError k L lam U T x ∂P) ≤
        varianceSum n * rate L lam n * (1 + 2 * T) ^ 4 ∧
      (∫ x, fullPeakChange U T x ∂P) / (activeCount n : ℝ) ≤
        2 * (varianceSum n / (activeCount n : ℝ)) * Real.sqrt (rate L lam n) *
          (1 + 2 * T) ^ 2) ∧
    ∀ p : ℕ, 2 ≤ p → Matches (2 * p) n P →
      Integrable (fullPeakError k L lam U T) P ∧
      Integrable (fullPeakChange U T) P ∧
      (∫ x, fullPeakError k L lam U T x ∂P) ≤
        varianceSum n * evenBound p (rate L lam n) T ∧
      (∫ x, fullPeakChange U T x ∂P) / (activeCount n : ℝ) ≤
        2 * (varianceSum n / (activeCount n : ℝ)) *
          Real.sqrt (evenBound p (rate L lam n) T) := by
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hg : 0 < coupling L lam := by unfold coupling; positivity
  have hμ : 0 < rate L lam n := mul_pos hg hS
  refine ⟨fun x => ⟨fun t => ⟨(error_repr hk (hu x) t).1, (change_repr hk (hu x) t).1⟩,
    error_ct hk (hu x), change_ct hk (hu x)⟩, ?_, ?_⟩
  · intro hm
    have he := four_bound hk hg.le hw hu hmeas hm hn hT
    have h := change_bound hk hu hmeas hg.le hm hn (by decide) hT
      (show 0 < Real.sqrt (rate L lam n) * (1+2*T)^2 by positivity)
      (by rw [mul_pow, Real.sq_sqrt hμ.le, ← pow_mul]; convert he using 1; ring)
    exact ⟨he.1,h.1,he.2,by rw [mul_assoc _ (Real.sqrt _)]; exact h.2⟩
  · intro p hp hm
    have he := higher_bound hk hg.le hw hp hu hmeas hm hn hT
    have hb : 0 < evenBound p (rate L lam n) T := by unfold evenBound; positivity
    have h := change_bound hk hu hmeas hg.le hm hn (by omega) hT (Real.sqrt_pos.mpr hb)
      (by rw [Real.sq_sqrt hb.le]; exact he)
    exact ⟨he.1,h.1,he.2,h.2⟩

end WavesFull
