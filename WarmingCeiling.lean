module
public import Mathlib
@[expose] public section
noncomputable section

namespace WarmingCeiling

/-- The response of one decay mode to heating κ t^m, starting from zero. -/
def response (m : ℕ) (κ r t : ℝ) : ℝ :=
  κ * (∫ u in (0 : ℝ)..t, (t - u) ^ m * Real.exp (-(r * u)))

/-- A finite network in capacity coordinates. The capacity of box i is
`sqrtCap i ^ 2`. The columns of `mode` are the normal modes. -/
structure Network (n : ℕ) where
  area : Fin n → ℝ
  sqrtCap : Fin n → ℝ
  rate : Fin n → ℝ
  mode : Fin n → Fin n → ℝ

/-- The physical heat-loss matrix K, including exchange and local feedback. -/
def Network.loss {n : ℕ} (W : Network n) (i j : Fin n) : ℝ :=
  W.sqrtCap i * W.sqrtCap j *
    (∑ k, W.rate k * W.mode i k * W.mode j k)

/-- Positive capacities, normalized nonnegative areas, orthogonal modes,
positive decay rates, connected symmetric exchange, and zero feedback on
hidden boxes. Surface feedback may have either sign. -/
def Network.physical {n : ℕ} (W : Network n) : Prop :=
  (∀ i, 0 < W.sqrtCap i) ∧
  (∀ i, 0 ≤ W.area i) ∧
  (∑ i, W.area i) = 1 ∧
  (∀ k, 0 < W.rate k) ∧
  (∀ i j, (∑ k, W.mode i k * W.mode j k) = if i = j then 1 else 0) ∧
  (∀ k l, (∑ i, W.mode i k * W.mode i l) = if k = l then 1 else 0) ∧
  (∀ i j, i ≠ j → W.loss i j ≤ 0) ∧
  (∀ i, W.area i = 0 → (∑ j, W.loss i j) = 0) ∧
  (∀ E : Finset (Fin n), E.Nonempty → E ≠ Finset.univ →
    ∃ i ∈ E, ∃ j, j ∉ E ∧ W.loss i j < 0)

/-- The projection of area-distributed unit heating on mode k. -/
def Network.amplitude {n : ℕ} (W : Network n) (k : Fin n) : ℝ :=
  ∑ i, W.mode i k * (W.area i / W.sqrtCap i)

/-- Equilibrium temperature in box i under constant unit heating. -/
def Network.equilibrium {n : ℕ} (W : Network n) (i : Fin n) : ℝ :=
  (∑ k, W.mode i k * (W.amplitude k / W.rate k)) / W.sqrtCap i

/-- Eventual area-weighted mean warming per unit of constant heating. -/
def Network.sensitivity {n : ℕ} (W : Network n) : ℝ :=
  ∑ i, W.area i * W.equilibrium i

/-- Temperature in box i at time t under heating κ t^m from zero. -/
def Network.temperature {n : ℕ} (W : Network n) (m : ℕ) (κ t : ℝ)
    (i : Fin n) : ℝ :=
  (∑ k, W.mode i k * W.amplitude k * response m κ (W.rate k) t) /
    W.sqrtCap i

/-- The area-weighted mean temperature at a reading time. -/
def Network.warming {n : ℕ} (W : Network n) (m : ℕ) (κ t : ℝ) : ℝ :=
  ∑ i, W.area i * W.temperature m κ t i

/-- Total heat storage rate, summing capacity times the temperature
 derivative over all boxes. -/
def Network.storage {n : ℕ} (W : Network n) (m : ℕ) (κ t : ℝ) : ℝ :=
  ∑ i, W.sqrtCap i *
    (∑ k, W.mode i k * W.amplitude k *
      (κ * t ^ m - W.rate k * response m κ (W.rate k) t))

/-- Physical constraints, total capacity budget, regional cap, exact closed
warming intervals and storage upper limits. The two time lists may differ. -/
def Fits {J K n : ℕ} (m : ℕ) (κ C A : ℝ) (t lo hi : Fin J → ℝ)
    (s q : Fin K → ℝ) (W : Network n) : Prop :=
  W.physical ∧
  (∑ i, W.sqrtCap i ^ 2) ≤ C ∧
  (∀ i, W.equilibrium i ≤ A * W.sensitivity) ∧
  (∀ j, W.warming m κ (t j) ∈ Set.Icc (lo j) (hi j)) ∧
  (∀ i, W.storage m κ (s i) ≤ q i)

/-- All sensitivities attained by fitting finite networks of any size. -/
def attainable {J K : ℕ} (m : ℕ) (κ C A : ℝ) (t lo hi : Fin J → ℝ)
    (s q : Fin K → ℝ) : Set ℝ :=
  {S | ∃ (n : ℕ) (W : Network n), Fits m κ C A t lo hi s q W ∧
    W.sensitivity = S}

/-- Constant unit heating, one warming interval [a,b] at t and one storage
upper limit q at s. -/
def singleReading (C A t s a b q : ℝ) : Set ℝ :=
  attainable (J := 1) (K := 1) 0 1 C A (fun _ => t) (fun _ => a)
    (fun _ => b) (fun _ => s) (fun _ => q)

/-- The dimensionless capacity function used in the simultaneous-reading
sharpness criterion, evaluated for 0 < r < 1. -/
def sharpCost (r : ℝ) : ℝ :=
  if r ≤ Real.exp (-1) then Real.exp 1 * r * (1 - r)
  else (1 - r) / (-Real.log r)

/-- Nonnegative sums of J finite-rate response columns, allowing rate zero,
and the limiting fast column. Zero weights allow padding. -/
def responseCone {J : ℕ} (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) : Set (Fin J → ℝ) :=
  {y | ∃ (d : ℝ) (r w : Fin J → ℝ), 0 ≤ d ∧
    (∀ k, 0 ≤ r k ∧ 0 ≤ w k) ∧
    ∀ j, y j = d * (κ * (t j) ^ m) +
      ∑ k, w k * response m κ (r k) (t j)}

/-- The warming box meets the ordinary interior of the response cone
in the full J-dimensional space. -/
def InteriorFit {J : ℕ} (m : ℕ) (κ : ℝ) (t lo hi : Fin J → ℝ) : Prop :=
  ∃ y ∈ Set.Icc lo hi, y ∈ interior (responseCone m κ t)

/-- The nonnegative weights that can be reserved on the zero-decay record
while the residual record is in the cone and the total fits the box. -/
def zeroWeights {J : ℕ} (m : ℕ) (κ : ℝ) (t lo hi : Fin J → ℝ) : Set ℝ :=
  {β | 0 ≤ β ∧ ∃ y ∈ Set.Icc lo hi,
    y - β • (fun j => response m κ 0 (t j)) ∈ responseCone m κ t}

/-- The polynomial response column for a common time unit Δ and
observation times k j times Δ. -/
def polyColumn {J : ℕ} (Δ : ℝ) (k : Fin J → ℕ) (z : ℝ) : Fin J → ℝ :=
  fun j => Δ * (∑ i ∈ Finset.range (k j), z ^ i)

/-- Sums of at most J nonnegative multiples of polynomial columns with
parameters in [0,1], padded with zero weights if necessary. -/
def polyRemainders {J : ℕ} (Δ : ℝ) (k : Fin J → ℕ) : Set (Fin J → ℝ) :=
  {y | ∃ z w : Fin J → ℝ,
    (∀ i, z i ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ w i) ∧
    y = ∑ i, w i • polyColumn Δ k (z i)}

/-! ## Response derivatives and modal coordinates -/

lemma response_factor (m : ℕ) (κ r t : ℝ) :
    response m κ r t = κ * (Real.exp (-(r*t)) *
      ∫ v in (0:ℝ)..t, v^m * Real.exp (r*v)) := by
  let f := fun v : ℝ => v^m * Real.exp (r*v)
  have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) f t
  rw [sub_self, sub_zero] at e
  change _ = κ * (Real.exp _ * ∫ v in (0:ℝ)..t, f v)
  rw [← e, ← intervalIntegral.integral_const_mul]
  unfold response
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp [f]
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

lemma response_deriv (m : ℕ) (κ r t : ℝ) :
    HasDerivAt (response m κ r) (κ * t^m - r * response m κ r t) t := by
  have hc : Continuous (fun v : ℝ => v^m * Real.exp (r*v)) := by fun_prop
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 t) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he := (((hasDerivAt_id' t).const_mul r).neg).exp
  rw [show response m κ r = _ from funext (response_factor m κ r)]
  convert (he.mul hd).const_mul κ using 1
  have hh : Real.exp (-(r*t)) * Real.exp (r*t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination -κ * t^m * hh

lemma unit_zero (t : ℝ) : response 0 1 0 t = t := by
  simp [response]

lemma unit_eq (r t : ℝ) :
    r * response 0 1 r t = 1 - Real.exp (-(r*t)) := by
  have hd (x : ℝ) : HasDerivAt (fun y => -Real.exp (-(r*y)))
      (r * Real.exp (-(r*x))) x := by
    convert ((((hasDerivAt_id' x).const_mul r).neg).exp.neg) using 1
    simp only [Pi.neg_apply]
    ring
  simp only [response, pow_zero, one_mul]
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((by fun_prop : Continuous (fun x => r * Real.exp (-(r*x)))).intervalIntegrable _ _)]
  simp
  ring

lemma unit_mono (r : ℝ) : Monotone (response 0 1 r) := by
  apply monotone_of_hasDerivAt_nonneg (response_deriv 0 1 r)
  intro t
  change 0 ≤ 1 * t ^ 0 - r * response 0 1 r t
  rw [unit_eq, pow_zero, one_mul, sub_sub_cancel]
  exact (Real.exp_pos _).le

lemma response_pos {κ t : ℝ} (m : ℕ) (r : ℝ) (hk : 0 < κ) (ht : 0 < t) :
    0 < response m κ r t := by
  apply mul_pos hk
  apply intervalIntegral.integral_pos ht (by fun_prop)
  · intro x hx
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (Real.exp_pos _).le
  · exact ⟨0, ⟨le_rfl, ht.le⟩, mul_pos (pow_pos (by simpa using ht) _) (Real.exp_pos _)⟩

variable {n : ℕ}

def modal (U : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :=
  ∑ k, U i k * x k

lemma modal_inv {U : Fin n → Fin n → ℝ}
    (h : ∀ i j, (∑ k, U i k * U j k) = if i = j then 1 else 0)
    (x : Fin n → ℝ) (i : Fin n) :
    modal U (modal (fun k j => U j k) x) i = x i := by
  unfold modal
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, h]
  simp

lemma modal_area {W : Network n} (hw : W.physical) (i : Fin n) :
    modal W.mode W.amplitude i = W.area i / W.sqrtCap i :=
  modal_inv hw.2.2.2.2.1 (fun j => W.area j / W.sqrtCap j) i

lemma modal_loss {W : Network n} (hw : W.physical) (x : Fin n → ℝ) (i : Fin n) :
    (∑ j, W.loss i j * (modal W.mode x j / W.sqrtCap j)) =
      W.sqrtCap i * modal W.mode (fun k => W.rate k * x k) i := by
  calc
    _ = ∑ j, ∑ k, W.sqrtCap i * W.mode i k * W.rate k *
        (W.mode j k * modal W.mode x j) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold Network.loss
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      have := (hw.1 j).ne'
      field_simp
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => unfold modal
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      have e := modal_inv (U := fun k j => W.mode j k) hw.2.2.2.2.2.1 x k
      change (∑ j, W.mode j k * modal W.mode x j) = x k at e
      rw [e]
      ring

lemma modal_pair {U : Fin n → Fin n → ℝ}
    (h : ∀ k l, (∑ i, U i k * U i l) = if k = l then 1 else 0)
    (x y : Fin n → ℝ) :
    (∑ i, modal U x i * modal U y i) = ∑ k, x k * y k := by
  calc
    _ = ∑ i, ∑ k, x k * (U i k * modal U y i) := by
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => lhs; unfold modal
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      exact congrArg (x k * ·) (modal_inv (U := fun k i => U i k) h y k)

lemma mean_modal (W : Network n) (x : Fin n → ℝ) :
    (∑ i, W.area i * (modal W.mode x i / W.sqrtCap i)) =
      ∑ k, W.amplitude k * x k := by
  unfold modal Network.amplitude
  simp only [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sensitivity_sum (W : Network n) :
    W.sensitivity = ∑ k, W.amplitude k ^ 2 / W.rate k := by
  simpa [Network.sensitivity, Network.equilibrium, modal, sq, ← mul_div_assoc] using
    mean_modal W (fun k => W.amplitude k / W.rate k)

lemma warming_sum (W : Network n) (m : ℕ) (κ t : ℝ) :
    W.warming m κ t = ∑ k, W.amplitude k ^ 2 * response m κ (W.rate k) t := by
  unfold Network.warming Network.temperature
  have e := mean_modal W (fun k => W.amplitude k * response m κ (W.rate k) t)
  simpa [modal, sq, mul_assoc] using e

lemma some_amp {W : Network n} (h : W.physical) : ∃ k, W.amplitude k ≠ 0 := by
  by_contra! he
  have hz (i) : W.area i = 0 := by
    have e := modal_area h i
    simp only [modal, he, mul_zero, Finset.sum_const_zero] at e
    exact (div_eq_zero_iff.mp e.symm).resolve_right (h.1 i).ne'
  have := h.2.2.1
  simp [hz] at this

lemma sensitivity_pos {W : Network n} (h : W.physical) : 0 < W.sensitivity := by
  rw [sensitivity_sum]
  obtain ⟨k, hk⟩ := some_amp h
  exact Finset.sum_pos' (fun l _ => div_nonneg (sq_nonneg _) (h.2.2.2.1 l).le)
    ⟨k, Finset.mem_univ _, div_pos (sq_pos_of_ne_zero hk) (h.2.2.2.1 k)⟩

/-! ## Positivity from powers of the shifted loss matrix -/

variable {W : Network n}

lemma shifted_power_nonneg (hw : W.physical) {c : ℝ} (hc : ∀ k, W.rate k ≤ c)
    (d : ℕ) (i : Fin n) :
    0 ≤ ∑ k, W.mode i k * W.amplitude k * (c - W.rate k)^d := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero, mul_one]
    change 0 ≤ modal W.mode W.amplitude i
    rw [modal_area hw]
    exact div_nonneg (hw.2.1 i) (hw.1 i).le
  | succ d ih =>
    let x := fun k => W.amplitude k * (c - W.rate k)^d
    let u := fun k => W.mode i k * (c - W.rate k)
    have e := modal_pair hw.2.2.2.2.2.1 u x
    have hp (j) : 0 ≤ modal W.mode u j := by
      unfold modal u
      by_cases he : j = i
      · subst j
        exact Finset.sum_nonneg fun k _ => by
          rw [← mul_assoc]
          exact mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr (hc k))
      have hj := hw.2.2.2.2.2.2.1 i j (Ne.symm he)
      have hz := nonpos_of_mul_nonpos_right hj (mul_pos (hw.1 i) (hw.1 j))
      simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hw.2.2.2.2.1 j i, ite_eq_right he, zero_mul, zero_sub, neg_nonneg]
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hz
    have hx (j) : 0 ≤ modal W.mode x j := by
      simpa only [modal, x, mul_assoc] using ih j
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => mul_nonneg (hp j) (hx j))
    rw [e] at h
    simpa only [u, x, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h

lemma max_rate (hw : W.physical) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, W.rate k ≤ c := by
  obtain ⟨i, _⟩ := some_amp hw
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ W.rate ⟨i, Finset.mem_univ i⟩
  exact ⟨_, hw.2.2.2.1 k, fun j => hk j (Finset.mem_univ _)⟩

lemma impulse_nonneg (hw : W.physical) {t : ℝ} (ht : 0 ≤ t) (i : Fin n) :
    0 ≤ ∑ k, W.mode i k * W.amplitude k * Real.exp (-(W.rate k*t)) := by
  obtain ⟨c, _, hc⟩ := max_rate hw
  have hs (k : Fin n) : HasSum (fun d : ℕ =>
      W.mode i k * W.amplitude k * ((d.factorial : ℝ)⁻¹ * ((c-W.rate k)*t)^d))
      (W.mode i k * W.amplitude k * Real.exp ((c-W.rate k)*t)) := by
    apply HasSum.mul_left
    simpa only [NormedSpace.expSeries_apply_eq, smul_eq_mul, Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ((c-W.rate k)*t))
  have e := hasSum_sum (s := Finset.univ) (fun k _ => hs k)
  apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (c*t))
  have ee (k : Fin n) :
      Real.exp (c*t) * (W.mode i k * W.amplitude k * Real.exp (-(W.rate k*t))) =
      W.mode i k * W.amplitude k * Real.exp ((c-W.rate k)*t) := by
    rw [mul_left_comm, ← Real.exp_add, sub_mul, sub_eq_add_neg]
  simp only [Finset.mul_sum, ee]
  apply e.nonneg
  intro d
  have h := mul_nonneg (shifted_power_nonneg hw hc d i)
    (mul_nonneg (show 0 ≤ (d.factorial : ℝ)⁻¹ by positivity) (pow_nonneg ht d))
  rw [Finset.sum_mul] at h
  simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using h

lemma eq_num_nonneg (hw : W.physical) (i : Fin n) :
    0 ≤ modal W.mode (fun k => W.amplitude k / W.rate k) i := by
  obtain ⟨c, cp, hc⟩ := max_rate hw
  have hs (k : Fin n) : HasSum (fun d : ℕ =>
      W.mode i k * W.amplitude k * (((c-W.rate k)/c)^d / c))
      (W.mode i k * (W.amplitude k / W.rate k)) := by
    have h := hasSum_geometric_of_lt_one (div_nonneg (sub_nonneg.mpr (hc k)) cp.le)
      ((div_lt_iff₀ cp).mpr (by linarith [hw.2.2.2.1 k]))
    convert (h.div_const c).mul_left (W.mode i k * W.amplitude k) using 1
    have hr := hw.2.2.2.1 k
    rw [show 1 - (c-W.rate k)/c = W.rate k / c by field_simp; ring]
    field_simp
  apply (hasSum_sum (s := Finset.univ) (fun k _ => hs k)).nonneg
  intro d
  have h := div_nonneg (div_nonneg (shifted_power_nonneg hw hc d i)
    (pow_nonneg cp.le d)) cp.le
  simpa only [Finset.sum_div, div_pow, mul_div_assoc] using h

/-! ## Capacity, energy and the one-reading upper bound -/

lemma cap_one (hw : W.physical) {A : ℝ}
    (ha : ∀ i, W.equilibrium i ≤ A * W.sensitivity) : 1 ≤ A := by
  apply le_of_mul_le_mul_right _ (sensitivity_pos hw)
  rw [one_mul]
  calc
    W.sensitivity ≤ ∑ i, W.area i * (A * W.sensitivity) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hw.2.1 i)
    _ = _ := by rw [← Finset.sum_mul, hw.2.2.1, one_mul]

lemma moment_bound (hw : W.physical) {A C : ℝ}
    (hC : (∑ i, W.sqrtCap i ^ 2) ≤ C)
    (ha : ∀ i, W.equilibrium i ≤ A * W.sensitivity) :
    (∑ k, (W.amplitude k / W.rate k)^2) ≤ C * (A * W.sensitivity)^2 := by
  let x := fun k => W.amplitude k / W.rate k
  simp only [sq]
  rw [← modal_pair hw.2.2.2.2.2.1 x x]
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (mul_self_nonneg _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hi : modal W.mode x i ≤ A * W.sensitivity * W.sqrtCap i :=
    (div_le_iff₀ (hw.1 i)).mp (ha i)
  have e := mul_self_le_mul_self (eq_num_nonneg hw i) hi
  simpa only [sq, x, mul_assoc, mul_left_comm, mul_comm] using e

lemma unit_energy (hw : W.physical) {A t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i, W.equilibrium i ≤ A * W.sensitivity) :
    W.sensitivity - W.warming 0 1 t ≤ A * W.sensitivity * W.storage 0 1 t := by
  let x := fun k => W.amplitude k / W.rate k
  let y := fun k => W.amplitude k * Real.exp (-(W.rate k*t))
  have hs : W.storage 0 1 t = ∑ i, W.sqrtCap i * modal W.mode y i := by
    simp only [Network.storage, pow_zero, one_mul, unit_eq, sub_sub_cancel,
      modal, y, mul_assoc]
  rw [hs, Finset.mul_sum]
  calc
    _ = ∑ i, modal W.mode x i * modal W.mode y i := by
      rw [modal_pair hw.2.2.2.2.2.1, sensitivity_sum, warming_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [x, y]
      have h := hw.2.2.2.1 k
      field_simp
      linear_combination -(W.amplitude k)^2 * unit_eq (W.rate k) t
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      have hi : modal W.mode x i ≤ A * W.sensitivity * W.sqrtCap i :=
        (div_le_iff₀ (hw.1 i)).mp (ha i)
      apply mul_le_mul_of_nonneg_right hi
      simpa only [modal, y, mul_assoc] using impulse_nonneg hw ht i

lemma single_upper {C A t a b q : ℝ} (ht : 0 < t) (hr : A*q < 1) :
    ∀ S ∈ singleReading C A t t a b q, S ≤ b / (1-A*q) := by
  rintro _ ⟨n, W, ⟨hw, _, ha, hg, hn⟩, rfl⟩
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (cap_one hw ha)
  apply (le_div_iff₀ (sub_pos.mpr hr)).2
  have h := (unit_energy hw ht.le ha).trans
    (mul_le_mul_of_nonneg_left (hn 0) (mul_pos hA (sensitivity_pos hw)).le)
  have e : W.warming 0 1 t ≤ b := (hg 0).2
  linarith

/-! ## Necessary capacity for sharpness -/

lemma exp_envelope {z c : ℝ} (hz : 0 < z) (_hc : 0 < c) (hc1 : c ≤ 1) :
    Real.exp c * Real.exp (-z) ≤ 1-c+c^2/z := by
  rw [← Real.exp_add, show c + -z = -(z-c) by ring, Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-c))
    (add_nonneg (sub_nonneg.mpr hc1) (div_nonneg (sq_nonneg _) hz.le)))
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sq_nonneg (z-c))]

lemma sharp_mode {u t c : ℝ} (hr : 0 < u) (ht : 0 < t) (hc : 0 < c) (hc1 : c ≤ 1)
    (a : ℝ) :
    t * Real.exp c * (a^2/u - a^2 * response 0 1 u t) ≤
      t * (1-c) * (a^2/u) + c^2 * (a/u)^2 := by
  have e := exp_envelope (mul_pos hr ht) hc hc1
  have he : Real.exp (-(u*t)) = 1 - u * response 0 1 u t := by linarith [unit_eq u t]
  rw [he] at e
  convert mul_le_mul_of_nonneg_left e (show 0 ≤ t * a^2/u by positivity) using 1 <;>
    field_simp

lemma sharp_necessary {C A t a b q : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hA : 1 ≤ A) (hq : 0 < q) (hr : A*q < 1)
    (h : IsLUB (singleReading C A t t a b q) (b / (1-A*q))) :
    t * sharpCost (A*q) ≤ A^2*C*b := by
  let r := A*q
  have rp : 0 < r := mul_pos (by linarith) hq
  have hp : 0 < 1-r := sub_pos.mpr hr
  let S := b / (1-r)
  have sp : 0 < S := div_pos hb hp
  have he : S * (1-r) = b := div_mul_cancel₀ b hp.ne'
  have hn : (singleReading C A t t a b q).Nonempty := by
    by_contra hh
    have : S ≤ S-1 := h.2 (by intro x hx; exact (hh ⟨x,hx⟩).elim)
    linarith
  have aux (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
      t * Real.exp c * r * (1-r) ≤ t * (1-c) * (1-r) + c^2 * A^2*C*b := by
    have hl : t * Real.exp c * (S-b) ≤ t * (1-c) * S + c^2 * (C * (A*S)^2) := by
      let V := {x : ℝ | t * Real.exp c * (x-b) ≤ t * (1-c) * x + c^2 * (C * (A*x)^2)}
      have hv : IsClosed V := by apply isClosed_le <;> fun_prop
      refine closure_minimal ?_ hv (h.mem_closure hn)
      rintro _ ⟨n, W, ⟨hw, hcap, ha, hg, _⟩, rfl⟩
      have hg' : W.warming 0 1 t ≤ b := (hg 0).2
      apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hg' W.sensitivity)
        (mul_pos ht (Real.exp_pos c)).le)
      apply le_trans _ (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (moment_bound hw hcap ha) (sq_nonneg c)))
      rw [sensitivity_sum, warming_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => sharp_mode (hw.2.2.2.1 k) ht hc hc1 _
    rw [show S-b = S*r by linarith] at hl
    apply le_of_mul_le_mul_left _ sp
    rw [← he]
    convert mul_le_mul_of_nonneg_right hl hp.le using 1 <;> ring
  change t * sharpCost r ≤ _
  unfold sharpCost
  split_ifs with hr'
  · simpa only [sub_self, mul_zero, zero_mul, zero_add, one_pow, one_mul, mul_assoc]
      using aux 1 zero_lt_one le_rfl
  · let c := -Real.log r
    have cp : 0 < c := neg_pos.mpr (Real.log_neg rp hr)
    have hc : c ≤ 1 := by
      have H := Real.log_le_log (Real.exp_pos _) (le_of_not_ge hr')
      rw [Real.log_exp] at H
      dsimp [c]
      linarith
    have e := aux c cp hc
    rw [show Real.exp c = r⁻¹ by simp [c, Real.exp_neg, Real.exp_log rp],
      mul_assoc t _ r, inv_mul_cancel₀ rp.ne'] at e
    rw [← mul_div_assoc]
    apply (div_le_iff₀ cp).2
    apply le_of_mul_le_mul_left _ cp
    linarith

/-! ## Realization of spectral data with a prescribed mode matrix -/

open Filter Topology

def blend (A S : ℝ) (f : Fin n) (U : Fin n → Fin n → ℝ)
    (p r : Fin n → ℝ) (i : Fin n) :=
  modal U (fun k => p k / r k) i / (A*S) +
    if i = f then (1 - 1/A) / modal U p i else 0

lemma make_network {J K : ℕ} {m : ℕ} {κ C A S : ℝ}
    {t lo hi : Fin J → ℝ} {s q : Fin K → ℝ}
    (f : Fin n) (U : Fin n → Fin n → ℝ) (p r : Fin n → ℝ)
    (hA : 1 ≤ A) (hS : 0 < S) (hr : ∀ k, 0 < r k)
    (hsum : ∑ k, p k ^ 2 / r k = S)
    (hg : ∀ i, 0 < modal U p i)
    (hb : ∀ i, 0 < blend A S f U p r i)
    (hrow : ∀ i j, (∑ k, U i k * U j k) = if i = j then 1 else 0)
    (hcol : ∀ k l, (∑ i, U i k * U i l) = if k = l then 1 else 0)
    (hneg : ∀ i j, i ≠ j → (∑ k, r k * U i k * U j k) < 0)
    (hcap : (∑ i, blend A S f U p r i ^ 2) < C)
    (hw : ∀ j, (∑ k, p k ^ 2 * response m κ (r k) (t j)) ∈ Set.Icc (lo j) (hi j))
    (hn : ∀ j, (∑ i, blend A S f U p r i *
      (∑ k, U i k * p k * (κ * (s j)^m - r k * response m κ (r k) (s j)))) < q j) :
    ∃ W : Network n, (∀ i, 0 < W.area i) ∧
      (∀ i j, i ≠ j → W.loss i j < 0) ∧ Fits m κ C A t lo hi s q W ∧
      W.sensitivity = S := by
  let b := blend A S f U p r
  let W : Network n := ⟨fun i => b i * modal U p i, b, r, U⟩
  have ap : 0 < A := by linarith
  have hp (i) : 0 < W.area i := mul_pos (hb i) (hg i)
  have hL (i j) (h : i ≠ j) : W.loss i j < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (hb i) (hb j)) (hneg i j h)
  have ham : W.amplitude = p := by
    funext k
    change (∑ i, U i k * (b i * modal U p i / b i)) = p k
    have cancel (i) : b i * modal U p i / b i = modal U p i :=
      mul_div_cancel_left₀ _ (hb i).ne'
    simp_rw [cancel]
    exact modal_inv (U := fun k i => U i k) hcol p k
  have hsens : W.sensitivity = S := by rw [sensitivity_sum, ham]; exact hsum
  have harea : ∑ i, W.area i = 1 := by
    change ∑ i, blend A S f U p r i * modal U p i = 1
    simp only [blend, add_mul, div_mul_eq_mul_div, ite_mul, zero_mul,
      Finset.sum_add_distrib, ← Finset.sum_div, modal_pair hcol, ← sq, hsum,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have := hg f
    field_simp
    ring
  have hphys : W.physical := by
    refine ⟨hb, fun i => (hp i).le, harea, hr, hrow, hcol,
      fun i j hij => (hL i j hij).le, fun i hi => ((hp i).ne' hi).elim, ?_⟩
    rintro E ⟨i, hi⟩ hE
    obtain ⟨j, hj⟩ : ∃ j, j ∉ E := by
      by_contra! h
      exact hE (Finset.eq_univ_of_forall h)
    exact ⟨i, hi, j, hj, hL i j (by rintro rfl; contradiction)⟩
  refine ⟨W, hp, hL, ⟨hphys, hcap.le, ?_, ?_, ?_⟩, hsens⟩
  · intro i
    rw [hsens, Network.equilibrium, ham, div_le_iff₀ (hb i)]
    change modal U (fun k => p k / r k) i ≤ A * S * blend A S f U p r i
    rw [blend, mul_add, mul_div_cancel₀ _ (mul_pos ap hS).ne']
    have hl : 0 ≤ 1 - 1/A := sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith))
    exact le_add_of_nonneg_right (mul_nonneg (mul_pos ap hS).le
      (ite_nonneg (div_nonneg hl (hg i).le) le_rfl))
  · intro j
    rw [warming_sum, ham]
    exact hw j
  · intro j
    rw [Network.storage, ham]
    exact (hn j).le

/-! ## Two-box realizations and the limiting fast mode -/

def rot (x : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![Real.cos x, -Real.sin x], ![Real.sin x, Real.cos x]]

lemma rot_orth (x : ℝ) :
    (∀ i j, (∑ k, rot x i k * rot x j k) = if i = j then 1 else 0) ∧
    (∀ i j, (∑ k, rot x k i * rot x k j) = if i = j then 1 else 0) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [rot, Fin.sum_univ_two] <;> nlinarith [Real.sin_sq_add_cos_sq x]

lemma rot_neg {r : Fin 2 → ℝ} (hr : r 0 < r 1) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → (∑ k, r k * rot x i k * rot x j k) < 0 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos Real.pi_pos))] with x hx hx'
  change 0 < x at hx
  change x < Real.pi/2 at hx'
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo (x := x) ⟨by linarith, hx'⟩
  have he := mul_neg_of_neg_of_pos (sub_neg.mpr hr) (mul_pos hc hs)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [rot, Fin.sum_univ_two] at hij ⊢ <;> linarith

lemma rot_zero (p : Fin 2 → ℝ) (i : Fin 2) : modal (rot 0) p i = p i := by
  fin_cases i <;> simp [modal, rot, Fin.sum_univ_two]

lemma rot_cont (i j : Fin 2) : Continuous (fun x => rot x i j) := by
  fin_cases i <;> fin_cases j <;> simp [rot] <;> fun_prop

lemma rot_modal (v : Fin 2 → ℝ) (i : Fin 2) :
    Continuous (fun x => modal (rot x) v i) :=
  continuous_finsetSum _ fun k _ => (rot_cont i k).mul continuous_const

lemma two_modes {C A t s a b q S : ℝ} (p r : Fin 2 → ℝ)
    (hA : 1 ≤ A) (hS : 0 < S) (hp : ∀ i, 0 < p i) (hr : ∀ k, 0 < r k)
    (hlt : r 0 < r 1) (hsum : ∑ k, p k ^ 2 / r k = S)
    (hcap : (∑ i, blend A S 1 (rot 0) p r i ^ 2) < C)
    (hw : (∑ k, p k ^ 2 * response 0 1 (r k) t) ∈ Set.Icc a b)
    (hn : (∑ i, blend A S 1 (rot 0) p r i * (p i * Real.exp (-(r i*s)))) < q) :
    S ∈ singleReading C A t s a b q := by
  let B := fun x => blend A S 1 (rot x) p r
  have ap : 0 < A := by linarith
  have hB (i) : ContinuousAt (fun x => B x i) 0 := by
    unfold B blend
    apply ContinuousAt.add ((rot_modal _ _).continuousAt.div_const _)
    by_cases h : i = 1
    · simp only [h, ite_true]
      exact continuousAt_const.div (rot_modal _ _).continuousAt (by
        simpa only [rot_zero] using (hp 1).ne')
    · simp only [ite_eq_right h]
      exact continuousAt_const
  have hbp (i) : 0 < B 0 i := by
    simp only [B, blend, rot_zero]
    apply add_pos_of_pos_of_nonneg (div_pos (div_pos (hp i) (hr i)) (mul_pos ap hS))
    exact ite_nonneg (div_nonneg (sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith)))
      (hp i).le) le_rfl
  let v := fun i => p i * Real.exp (-(r i*s))
  have hc : ContinuousAt (fun x => ∑ i, B x i ^ 2) 0 :=
    tendsto_finsetSum _ fun i _ => (hB i).pow 2
  have he : ContinuousAt (fun x => ∑ i, B x i * modal (rot x) v i) 0 :=
    tendsto_finsetSum _ fun i _ => (hB i).mul (rot_modal v i).continuousAt
  have hg : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, 0 < modal (rot x) p i :=
    eventually_all.mpr fun i => (rot_modal p i).continuousWithinAt.tendsto.eventually_const_lt
      (by simpa only [rot_zero] using hp i)
  have hb : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, 0 < B x i :=
    eventually_all.mpr fun i => (hB i).continuousWithinAt.tendsto.eventually_const_lt (hbp i)
  have hn' : (∑ i, B 0 i * modal (rot 0) v i) < q := by simpa only [rot_zero] using hn
  obtain ⟨x, hx, gx, bx, cx, nx⟩ := ((rot_neg hlt).and (hg.and (hb.and
    ((hc.continuousWithinAt.tendsto.eventually_lt_const hcap).and
    (he.continuousWithinAt.tendsto.eventually_lt_const hn'))))).exists
  obtain ⟨W, _, _, hf, hs⟩ := make_network (J := 1) (K := 1) (m := 0) (κ := 1)
    (t := fun _ => t) (lo := fun _ => a) (hi := fun _ => b)
    (s := fun _ => s) (q := fun _ => q)
    1 (rot x) p r hA hS hr hsum gx bx (rot_orth x).1 (rot_orth x).2 hx cx
    (fun _ => hw) (fun _ => by simpa only [pow_zero, one_mul, unit_eq, sub_sub_cancel,
      modal, v, mul_assoc] using nx)
  exact ⟨2, W, hf, hs⟩

lemma two_probability {C A t s a b q S u R p : ℝ}
    (hA : 1 ≤ A) (hS : 0 < S) (hp : 0 < p) (hp' : p < 1)
    (hu : 0 < u) (hlt : u < R) (hab : a ≤ b)
    (hcap : p / (A^2 * S * u) + (1 - p/A)^2 / (S * (1-p) * R) < C)
    (hw : S * (1 - (p * Real.exp (-(u*t)) + (1-p) * Real.exp (-(R*t)))) = b)
    (hn : p/A * Real.exp (-(u*s)) + (1 - p/A) * Real.exp (-(R*s)) < q) :
    S ∈ singleReading C A t s a b q := by
  have ap : 0 < A := by linarith
  have hR := hu.trans hlt
  have hq' := sub_pos.mpr hp'
  let x := Real.sqrt (S*p*u)
  let y := Real.sqrt (S*(1-p)*R)
  have xp : 0 < x := by unfold x; positivity
  have yp : 0 < y := by unfold y; positivity
  have hx : x^2 = S*p*u := Real.sq_sqrt (by positivity)
  have hy : y^2 = S*(1-p)*R := Real.sq_sqrt (by positivity)
  have e₀ : x / u / (A*S) = (p/A)/x := by field_simp; nlinarith
  have e₁ : y / R / (A*S) + (1-1/A)/y = (1-p/A)/y := by
    field_simp
    nlinarith
  rw [one_div] at e₁
  apply two_modes ![x,y] ![u,R] hA hS (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) hlt
  · simp [Fin.sum_univ_two, hx, hy, hu.ne', hR.ne']
    ring
  · simp [Fin.sum_univ_two, blend, rot_zero, e₀, e₁]
    rw [div_pow, div_pow (1 - p/A), hx, hy]
    convert hcap using 1
    field_simp
  · suffices x^2 * response 0 1 u t + y^2 * response 0 1 R t = b by
      simpa [Fin.sum_univ_two] using (show x^2 * response 0 1 u t +
        y^2 * response 0 1 R t ∈ Set.Icc a b from this.symm ▸ ⟨hab, le_rfl⟩)
    rw [hx, hy, mul_assoc (S*p), mul_assoc (S*(1-p)), unit_eq, unit_eq]
    linarith
  · simp [Fin.sum_univ_two, blend, rot_zero, e₀, e₁, ← mul_assoc,
      div_mul_cancel₀ _ xp.ne', div_mul_cancel₀ _ yp.ne']
    exact hn

lemma exp_fast {t : ℝ} (ht : 0 < t) :
    Tendsto (fun R : ℝ => Real.exp (-(R*t))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_mul_const ht))

lemma realize_limit {C A t s a b q B u p : ℝ}
    (hA : 1 ≤ A) (ht : 0 < t) (hs : 0 < s) (hb : 0 < b)
    (hu : 0 < u) (hab : a ≤ b) (hp : 0 < p) (hp' : p < 1)
    (hcap : p * (1 - p * Real.exp (-(u*t))) < A^2 * C * b * u)
    (hB : B * (1 - p * Real.exp (-(u*t))) < b)
    (hn : p * Real.exp (-(u*s)) < A*q) :
    ∃ S ∈ singleReading C A t s a b q, B < S := by
  have ap : 0 < A := by linarith
  let d := 1 - p * Real.exp (-(u*t))
  have dp : 0 < d := sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right hp.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hu ht).le))) hp')
  let D := fun R => 1 - (p * Real.exp (-(u*t)) + (1-p) * Real.exp (-(R*t)))
  have hd : Tendsto D atTop (𝓝 d) := by
    simpa [D, d] using ((exp_fast ht).const_mul (1-p) |>.const_add
      (p * Real.exp (-(u*t))) |>.const_sub 1)
  let S := fun R => b / D R
  have hS : Tendsto S atTop (𝓝 (b/d)) := tendsto_const_nhds.div hd dp.ne'
  have sp := div_pos hb dp
  have hl : p / (A^2 * (b/d) * u) < C := by
    apply (div_lt_iff₀ (by positivity)).2
    change p*d < _ at hcap
    field_simp
    linarith
  have hm := (hS.mul_const (1-p)).pos_mul_atTop (mul_pos sp (sub_pos.mpr hp')) tendsto_id
  have hc := (tendsto_const_nhds (x := p) |>.div
    ((hS.const_mul (A^2)).mul_const u) (by positivity)).add
      ((tendsto_const_nhds (x := (1-p/A)^2)).div_atTop hm)
  have he := ((exp_fast hs).const_mul (1-p/A)).const_add (p/A * Real.exp (-(u*s)))
  obtain ⟨R, hR, hD, hSB, hC, hq⟩ := ((eventually_gt_atTop u).and
    ((hd.eventually_const_lt dp).and ((hS.eventually_const_lt ((lt_div_iff₀ dp).mpr hB)).and
    ((hc.eventually_lt_const (u := C) (by simpa using hl)).and
      (he.eventually_lt_const (u := q) (by
        rw [mul_zero, add_zero, div_mul_eq_mul_div]
        exact (div_lt_iff₀ ap).mpr (by linarith))))))).exists
  exact ⟨S R, two_probability hA (div_pos hb hD) hp hp' hu hR hab hC
    (div_mul_cancel₀ b hD.ne') hq, hSB⟩

/-! ## Perturbations for the inclusive cutoffs -/

lemma realize_decrease {C A t s a b q B u p : ℝ}
    (hA : 1 ≤ A) (ht : 0 < t) (hs : 0 < s) (hb : 0 < b)
    (hu : 0 < u) (hab : a ≤ b) (hp : 0 < p) (hp' : p ≤ 1)
    (hcap : p * (1 - p * Real.exp (-(u*t))) ≤ A^2 * C * b * u)
    (hstrict : p * (1 - p * Real.exp (-(u*t))) < A^2 * C * b * u ∨
      2 * p * Real.exp (-(u*t)) < 1)
    (hB : B * (1 - p * Real.exp (-(u*t))) < b)
    (hn : p * Real.exp (-(u*s)) ≤ A*q) :
    ∃ S ∈ singleReading C A t s a b q, B < S := by
  have hc : ∀ᶠ x in 𝓝[<] p, x * (1 - x * Real.exp (-(u*t))) < A^2*C*b*u := by
    rcases hstrict with hl | hl
    · exact (show Continuous (fun x : ℝ => x * (1 - x * Real.exp (-(u*t)))) by
        fun_prop).continuousWithinAt.tendsto.eventually_lt_const hl
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < p at hx
    have hh := mul_lt_mul_of_pos_right hx (Real.exp_pos (-(u*t)))
    have he : 0 < 1 - (p+x)*Real.exp (-(u*t)) := by linarith
    nlinarith [mul_pos (sub_pos.mpr hx) he]
  have hl : ∀ᶠ x in 𝓝[<] p, B * (1 - x * Real.exp (-(u*t))) < b :=
    (show Continuous (fun x : ℝ => B * (1 - x * Real.exp (-(u*t)))) by
        fun_prop).continuousWithinAt.tendsto.eventually_lt_const hB
  have h1 : ∀ᶠ x in 𝓝[<] p, 0 < x := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hp)
  have h2 : ∀ᶠ x in 𝓝[<] p, x < p := self_mem_nhdsWithin
  obtain ⟨x, hcx, hlx, hxp, hxp'⟩ := (hc.and (hl.and (h1.and h2))).exists
  exact realize_limit hA ht hs hb hu hab hxp (lt_of_lt_of_le hxp' hp') hcx hlx
    ((mul_lt_mul_of_pos_right hxp' (Real.exp_pos _)).trans_le hn)

lemma realize_increase {C A t s a b q B u : ℝ}
    (hA : 1 ≤ A) (ht : 0 < t) (hs : 0 < s) (hb : 0 < b)
    (hu : 0 ≤ u) (hab : a ≤ b)
    (hcap : 1 - Real.exp (-(u*t)) ≤ A^2 * C * b * u)
    (hsl : t * Real.exp (-(u*t)) ≤ A^2 * C * b)
    (hB : B * (1 - Real.exp (-(u*t))) < b)
    (hn : Real.exp (-(u*s)) ≤ A*q) :
    ∃ S ∈ singleReading C A t s a b q, B < S := by
  have hl : ∀ᶠ x in 𝓝[>] u, B * (1 - Real.exp (-(x*t))) < b :=
    (show Continuous (fun x : ℝ => B * (1 - Real.exp (-(x*t)))) by
        fun_prop).continuousWithinAt.tendsto.eventually_lt_const hB
  obtain ⟨x, hlx, hx⟩ := (hl.and (show ∀ᶠ x in 𝓝[>] u, u < x from self_mem_nhdsWithin)).exists
  have hcx : 1 - Real.exp (-(x*t)) < A^2 * C * b * x := by
    have e := mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (neg_ne_zero.mpr (mul_pos (sub_pos.mpr hx) ht).ne'))
      (Real.exp_pos (-(u*t)))
    rw [← Real.exp_add, show -(u*t) + -((x-u)*t) = -(x*t) by ring] at e
    linarith [mul_le_mul_of_nonneg_right hsl (sub_nonneg.mpr hx.le)]
  apply realize_decrease (p := 1) hA ht hs hb (hu.trans_lt hx) hab zero_lt_one le_rfl
  · simpa using hcx.le
  · exact Or.inl (by simpa using hcx)
  · simpa using hlx
  · rw [one_mul]
    exact le_trans (Real.exp_le_exp.mpr (by nlinarith)) hn

/-- B. For simultaneous readings the energy-budget ceiling holds when Aq < 1.
The capacity condition is necessary and sufficient for that ceiling to be
the least upper bound, even for an exact warming reading. -/
theorem single_sharp (C A t a b q : ℝ) (hC : 0 < C) (hA : 1 ≤ A)
    (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hq : 0 < q) (hr : A * q < 1) :
    (∀ S ∈ singleReading C A t t a b q, S ≤ b / (1 - A * q)) ∧
    (IsLUB (singleReading C A t t a b q) (b / (1 - A * q)) ↔
      t * sharpCost (A * q) ≤ A ^ 2 * C * b) := by
  have hup := single_upper (C := C) (a := a) (b := b) ht hr
  refine ⟨hup, sharp_necessary ht hb hA hq hr, ?_⟩
  intro hcap
  refine ⟨fun _ hx => hup _ hx, ?_⟩
  intro B hB
  by_contra! h
  let r := A*q
  have rp : 0 < r := mul_pos (by linarith) hq
  have hl : B * (1-r) < b := (lt_div_iff₀ (sub_pos.mpr hr)).mp h
  suffices ∃ S ∈ singleReading C A t t a b q, B < S by
    obtain ⟨S, hm, hs⟩ := this
    exact hs.not_ge (hB hm)
  change t * sharpCost r ≤ _ at hcap
  unfold sharpCost at hcap
  split_ifs at hcap with hsmall
  · let p := Real.exp 1 * r
    have hp : 0 < p := mul_pos (Real.exp_pos _) rp
    have he : Real.exp (-(1/t*t)) = (Real.exp 1)⁻¹ := by
      rw [div_mul_cancel₀ _ ht.ne', Real.exp_neg]
    rw [Real.exp_neg] at hsmall
    have h1 : p ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hsmall (Real.exp_pos 1).le
      rwa [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at this
    have h2 : p * Real.exp (-(1/t*t)) = r := by
      rw [he]
      dsimp [p]
      field_simp
    have h3 : p * (1 - p * Real.exp (-(1/t*t))) ≤ A^2*C*b*(1/t) := by
      rw [h2, ← mul_div_assoc, mul_one, le_div_iff₀ ht]
      unfold p
      linarith
    apply realize_decrease hA ht ht hb (one_div_pos.mpr ht) hab hp h1 h3
    · right
      rw [mul_assoc, h2]
      have h4 : (Real.exp 1)⁻¹ < 1/2 := by
        rw [← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
      linarith
    · rwa [h2]
    · exact h2.le
  · let u := -Real.log r / t
    have cp : 0 < -Real.log r := neg_pos.mpr (Real.log_neg rp hr)
    have up : 0 < u := div_pos cp ht
    have he : Real.exp (-(u*t)) = r := by
      rw [show u*t = -Real.log r from div_mul_cancel₀ _ ht.ne', neg_neg, Real.exp_log rp]
    have hc : 1-r ≤ A^2*C*b*u := by
      rw [← mul_div_assoc, div_le_iff₀ cp] at hcap
      unfold u
      rw [← mul_div_assoc, le_div_iff₀ ht]
      linarith
    apply realize_increase hA ht ht hb up.le hab
    · rwa [he]
    · apply le_of_mul_le_mul_right _ up
      have hh := Real.add_one_le_exp (u*t)
      have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(u*t))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, he] at hh'
      rw [he]
      linarith
    · rwa [he]
    · exact he.le

/-! ## One-reading comparison and capacity estimates -/

lemma unit_lower {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    t / (1+r*t) ≤ response 0 1 r t := by
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (r*t)) (Real.exp_pos (-(r*t))).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at e
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hr
  rw [← mul_assoc, unit_eq]
  linarith

lemma unit_compare {r t s : ℝ} (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) :
    t * response 0 1 r s ≤ (t+s) * response 0 1 r t := by
  have e : response 0 1 r s ≤ s := by
    apply le_of_mul_le_mul_left _ hr
    rw [unit_eq]
    linarith [Real.add_one_le_exp (-(r*s))]
  apply le_trans _ (mul_le_mul_of_nonneg_left (unit_lower hr ht) (by linarith))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hh : r * response 0 1 r s ≤ 1 := by
    rw [unit_eq]; linarith [Real.exp_pos (-(r*s))]
  nlinarith [mul_le_mul_of_nonneg_left e ht.le, mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

lemma single_capacity {t A C b : ℝ} (hw : W.physical) (ht : 0 < t)
    (hc : (∑ i, W.sqrtCap i ^ 2) ≤ C)
    (ha : ∀ i, W.equilibrium i ≤ A * W.sensitivity) (hg : W.warming 0 1 t ≤ b) :
    W.sensitivity * (t - A^2*C*b) ≤ b*t := by
  let d := fun k => Real.sqrt (1+W.rate k*t)
  have hr := hw.2.2.2.1
  have hd (k) : 0 < d k := Real.sqrt_pos.mpr (by have := hr k; positivity)
  have he (k) : d k ^ 2 = 1+W.rate k*t := Real.sq_sqrt (by have := hr k; positivity)
  let f := fun k => W.amplitude k / d k
  let g := fun k => W.amplitude k / W.rate k * d k
  have hfg : ∑ k, f k * g k = W.sensitivity := by
    rw [sensitivity_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [f,g]
    have := hd k
    field_simp
  have hf : t * (∑ k, f k ^ 2) ≤ b := by
    apply le_trans _ hg
    rw [warming_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    dsimp [f]
    rw [div_pow, he]
    convert mul_le_mul_of_nonneg_left (unit_lower (hr k) ht) (sq_nonneg (W.amplitude k))
      using 1
    ring
  have hg' : (∑ k, g k ^ 2) ≤ C * (A * W.sensitivity)^2 + t * W.sensitivity := by
    apply le_trans _ (add_le_add_left (moment_bound hw hc ha) _)
    rw [sensitivity_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    dsimp [g]
    rw [mul_pow, he]
    have := hr k
    field_simp
    exact le_of_eq (by ring)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [hfg] at hcs
  have h := mul_le_mul_of_nonneg_left hcs ht.le
  rw [← mul_assoc] at h
  have hb := (show 0 ≤ t * (∑ k, f k ^ 2) by positivity).trans hf
  have e := h.trans (mul_le_mul hf hg' (by positivity) hb)
  apply le_of_mul_le_mul_left _ (sensitivity_pos hw)
  linarith

/-- A. The inclusive cutoff for one warming interval and one storage limit,
including readings made at different positive times. -/
theorem single_threshold (C A t s a b q : ℝ) (hC : 0 < C)
    (ht : 0 < t) (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) :
    (¬ BddAbove (singleReading C A t s a b q)) ↔
      1 ≤ A ∧ 1 ≤ A * q ∧ t ≤ A ^ 2 * C * b := by
  rw [not_bddAbove_iff]
  constructor
  · intro h
    obtain ⟨_, ⟨_, W, ⟨hw, _, ha', _, _⟩, rfl⟩, _⟩ := h 0
    have hA := cap_one hw ha'
    refine ⟨hA, ?_, ?_⟩
    · by_contra! hl
      have hd := mul_pos ht (sub_pos.mpr hl)
      obtain ⟨_, ⟨_, V, ⟨hv, _, hav, hg, hn⟩, rfl⟩, hx⟩ := h ((t+s)*b / (t*(1-A*q)))
      have he := (unit_energy hv hs.le hav).trans
        (mul_le_mul_of_nonneg_left (hn 0)
          (mul_nonneg (by linarith : 0 ≤ A) (sensitivity_pos hv).le))
      have he' : V.sensitivity * (1-A*q) ≤ V.warming 0 1 s := by linarith
      have hu : t * V.warming 0 1 s ≤ (t+s)*V.warming 0 1 t := by
        rw [warming_sum, warming_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        rw [mul_left_comm, mul_left_comm (t+s)]
        exact mul_le_mul_of_nonneg_left (unit_compare (hv.2.2.2.1 k) ht hs) (sq_nonneg _)
      have hh : V.warming 0 1 t ≤ b := (hg 0).2
      linarith [(div_lt_iff₀ hd).mp hx, mul_le_mul_of_nonneg_left he' ht.le,
        mul_le_mul_of_nonneg_left hh (add_pos ht hs).le]
    · by_contra! hl
      obtain ⟨_, ⟨_, V, ⟨hv, hc, hav, hg, _⟩, rfl⟩, hx⟩ := h (b*t/(t-A^2*C*b))
      exact (not_lt.mpr (single_capacity hv ht hc hav (hg 0).2))
        ((div_lt_iff₀ (sub_pos.mpr hl)).mp hx)
  · rintro ⟨hA, hq', hc⟩ B
    have hb : 0 < b := lt_of_le_of_ne (ha.trans hab) (by
      rintro rfl
      rw [mul_zero] at hc
      exact ht.not_ge hc)
    exact realize_increase hA ht hs hb (le_refl 0) hab (by simp)
      (by simpa using hc) (by simpa using hb) (by simpa using hq')

/-! ## The heat equation and spectral representation -/

/-- G. The formulas above are the physics: box temperatures start at zero and
solve capacity * dT/dt = heating - exchange and feedback, and the equilibrium
temperatures balance constant unit heating. -/
theorem energy_balance {n : ℕ} (W : Network n) (hW : W.physical)
    (m : ℕ) (κ t : ℝ) (i : Fin n) :
    W.temperature m κ 0 i = 0 ∧
    HasDerivAt (fun x => W.temperature m κ x i)
      ((W.area i * (κ * t ^ m) - ∑ j, W.loss i j * W.temperature m κ t j) /
        W.sqrtCap i ^ 2) t ∧
    (∑ j, W.loss i j * W.equilibrium j) = W.area i := by
  have hb := (hW.1 i).ne'
  have ha := modal_area hW i
  unfold modal at ha
  refine ⟨by simp [Network.temperature, response], ?_, ?_⟩
  · have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (response_deriv m κ (W.rate k) t).const_mul (W.mode i k * W.amplitude k))
    unfold Network.temperature
    convert hd.div_const (W.sqrtCap i) using 1
    have hl := modal_loss hW (fun k => W.amplitude k * response m κ (W.rate k) t) i
    unfold modal at hl
    simp only [← mul_assoc] at hl
    rw [hl]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha]
    field_simp
    simp only [mul_comm, mul_left_comm]
  · unfold Network.equilibrium
    have hl := modal_loss hW (fun k => W.amplitude k / W.rate k) i
    have he : (fun k => W.rate k * (W.amplitude k / W.rate k)) = W.amplitude := by
      funext k
      exact mul_div_cancel₀ _ (hW.2.2.2.1 k).ne'
    rw [he, modal_area hW, mul_div_cancel₀ _ hb] at hl
    exact hl

open Matrix in
/-- H. Normal-mode coordinates lose nothing: any positive capacities c, any
areas p and any symmetric positive definite heat-loss matrix K come from a
network in the form used here. -/
theorem every_network {n : ℕ} (c p : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i, 0 < c i) (hK : K.PosDef) :
    ∃ W : Network n, W.area = p ∧ (∀ i, 0 < W.sqrtCap i) ∧
      (∀ i, W.sqrtCap i ^ 2 = c i) ∧ (∀ k, 0 < W.rate k) ∧
      (∀ i j, (∑ k, W.mode i k * W.mode j k) = if i = j then 1 else 0) ∧
      (∀ k l, (∑ i, W.mode i k * W.mode i l) = if k = l then 1 else 0) ∧
      ∀ i j, W.loss i j = K i j := by
  let b := fun i => Real.sqrt (c i)
  have hb (i) : 0 < b i := Real.sqrt_pos.2 (hc i)
  let D := diagonal (fun i => (b i)⁻¹)
  have hD : Function.Injective D.mulVec := by
    intro x y h
    funext i
    have e := congrFun h i
    simp only [D, mulVec_diagonal] at e
    exact mul_left_cancel₀ (inv_ne_zero (hb i).ne') e
  have hM := hK.conjTranspose_mul_mul_same hD
  let U := hM.isHermitian.eigenvectorUnitary
  refine ⟨⟨p, b, hM.isHermitian.eigenvalues, U.val⟩, rfl, hb,
    fun i => Real.sq_sqrt (hc i).le, hM.eigenvalues_pos, ?_, ?_, ?_⟩
  · intro i j
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) U.property.2
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] using e
  · intro k l
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k l) U.property.1
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] using e
  · intro i j
    have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
      hM.isHermitian.spectral_theorem
    change (Dᴴ * K * D) i j =
      (U.val * diagonal ((RCLike.ofReal : ℝ → ℝ) ∘ hM.isHermitian.eigenvalues) * U.valᴴ) i j at e
    conv_rhs at e => rw [Matrix.mul_apply]
    have hDt : Dᴴ = D := by
      ext a d
      by_cases e : a = d <;> simp [D, e, Ne.symm]
    conv_lhs at e => rw [hDt]
    simp only [D, star_trivial, mul_diagonal, diagonal_mul,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, conjTranspose_apply] at e
    dsimp [Network.loss]
    simp only [mul_comm (U.val i _) (hM.isHermitian.eigenvalues _)] at e
    rw [← e]
    have hi := (hb i).ne'
    have hj := (hb j).ne'
    field_simp

/-! ## Conic reduction in the space of records -/

variable {J : ℕ}

def mixtures (V : Set (Fin J → ℝ)) : Set (Fin J → ℝ) :=
  {y | ∃ (v : Fin J → Fin J → ℝ) (w : Fin J → ℝ),
    (∀ i, v i ∈ V) ∧ (∀ i, 0 ≤ w i) ∧ y = ∑ i, w i • v i}

lemma eliminate_weight {ι : Type} [Fintype ι]
    (v : ι → Fin J → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ¬LinearIndependent ℝ v) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∃ i, a i = 0) ∧
      ∑ i, w i • v i = ∑ i, a i • v i := by
  classical
  obtain ⟨b, he, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨z, hz, j, hj⟩ : ∃ z : ι → ℝ, (∑ i, z i • v i) = 0 ∧ ∃ j, 0 < z j := by
    rcases hk.lt_or_gt with hneg | hpos
    · exact ⟨fun i => -b i, by simp [Finset.sum_neg_distrib, he], k, neg_pos.mpr hneg⟩
    · exact ⟨b, he, k, hpos⟩
  obtain ⟨l, hl, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < z i)
    (fun i => w i / z i) ⟨j, by simp [hj]⟩
  have hp := (Finset.mem_filter.mp hl).2
  refine ⟨fun i => w i - (w l / z l) * z i, ?_, ⟨l, by dsimp; rw [div_mul_cancel₀ _ hp.ne', sub_self]⟩, ?_⟩
  · intro i
    apply sub_nonneg.mpr
    rcases le_or_gt (z i) 0 with hi | hi
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hw l) hp.le) hi).trans (hw i)
    · exact (le_div_iff₀ hi).mp (hm i (by simp [hi]))
  · simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hz,
      smul_zero, sub_zero]

lemma mixtures_sum {ι : Type} [Fintype ι] {V : Set (Fin J → ℝ)} (h : V.Nonempty)
    (v : ι → Fin J → ℝ) (w : ι → ℝ) (hv : ∀ i, v i ∈ V) (hw : ∀ i, 0 ≤ w i) :
    ∑ i, w i • v i ∈ mixtures V := by
  classical
  generalize he : Fintype.card ι = N
  induction N using Nat.strong_induction_on generalizing ι with
  | h N ih =>
    by_cases hn : Fintype.card ι ≤ J
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin J) (by simpa using hn)
      obtain ⟨x, hx⟩ := h
      refine ⟨Function.extend e v (fun _ => x), Function.extend e w (fun _ => 0), ?_, ?_, ?_⟩
      · intro j
        unfold Function.extend
        split <;> first | apply hv | exact hx
      · intro j
        unfold Function.extend
        split <;> first | apply hw | exact le_rfl
      · apply Fintype.sum_of_injective e e.injective
        · intro j hj
          simp [Function.extend, show ¬∃ i, e i = j from hj]
        · intro i
          simp [e.injective.extend_apply]
    have hl : ¬LinearIndependent ℝ v := fun hli => hn (by
      simpa using hli.fintype_card_le_finrank)
    obtain ⟨a, ha, ⟨k, hk⟩, hsum⟩ := eliminate_weight v w hw hl
    rw [hsum, ← Finset.sum_filter_of_ne (p := fun i => a i ≠ 0)
      (fun i _ hi hz => hi (by simp [hz]))]
    rw [Finset.sum_subtype _ (p := fun i => a i ≠ 0) (by simp)]
    subst N
    exact ih _ ( Fintype.card_subtype_lt (p := fun i => a i ≠ 0) (x := k) (not_not.mpr hk))
      (fun i => v i.val) (fun i => a i.val) (fun i => hv _) (fun i => ha _) rfl

variable {V : Set (Fin J → ℝ)} {x y : Fin J → ℝ}

lemma mixtures_single (hx : x ∈ V) : x ∈ mixtures V := by
  simpa using mixtures_sum (Set.nonempty_of_mem hx) (fun _ : Unit => x) (fun _ => 1)
    (fun _ => hx) (fun _ => zero_le_one)

lemma mixtures_zero (h : V.Nonempty) : 0 ∈ mixtures V := by
  obtain ⟨x,hx⟩ := h
  exact ⟨fun _ => x, fun _ => 0, fun _ => hx, fun _ => le_rfl, by simp⟩

lemma mixtures_smul {a : ℝ} (ha : 0 ≤ a) (hx : x ∈ mixtures V) : a • x ∈ mixtures V := by
  obtain ⟨v,w,hv,hw,rfl⟩ := hx
  exact ⟨v, fun i => a*w i, hv, fun i => mul_nonneg ha (hw i),
    by simp only [Finset.smul_sum, mul_smul]⟩

lemma mixtures_add (h : V.Nonempty) (hx : x ∈ mixtures V) (hy : y ∈ mixtures V) :
    x + y ∈ mixtures V := by
  obtain ⟨v,w,hv,hw,rfl⟩ := hx
  obtain ⟨u,z,hu,hz,rfl⟩ := hy
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    mixtures_sum h (Sum.elim v u) (Sum.elim w z)
      (by rintro (i|i); exact hv i; exact hu i) (by rintro (i|i); exact hw i; exact hz i)

lemma mixtures_total {ι : Type} (h : V.Nonempty) (s : Finset ι) (f : ι → Fin J → ℝ)
    (hf : ∀ i ∈ s, f i ∈ mixtures V) : ∑ i ∈ s, f i ∈ mixtures V :=
  Finset.sum_induction f (· ∈ mixtures V) (fun _ _ => mixtures_add h) (mixtures_zero h) hf

lemma mixtures_mono {U : Set (Fin J → ℝ)} (h : V.Nonempty) (hu : U ⊆ mixtures V) :
    mixtures U ⊆ mixtures V := by
  rintro _ ⟨v,w,hv,hw,rfl⟩
  exact mixtures_total h _ _ (fun i _ => mixtures_smul (hw i) (hu (hv i)))

def col (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) (r : ℝ) := fun j => response m κ r (t j)

def fast (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) := fun j => κ * (t j)^m

def rays (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) :=
  insert (fast m κ t) (col m κ t '' Set.Ici 0)

lemma cone_mixtures (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) :
    responseCone m κ t = mixtures (rays m κ t) := by
  let U := col m κ t '' Set.Ici 0
  let V := rays m κ t
  have hu : U.Nonempty := ⟨_, 0, le_rfl, rfl⟩
  have hv : fast m κ t ∈ V := Set.mem_insert _ _
  have hn := Set.nonempty_of_mem hv
  let Q := {x | ∃ d : ℝ, 0 ≤ d ∧ ∃ y ∈ mixtures U, x = d • fast m κ t + y}
  have eq : responseCone m κ t = Q := by
    ext x
    constructor
    · rintro ⟨d,r,w,hd,hr,he⟩
      refine ⟨d, hd, _, mixtures_sum hu (fun i => col m κ t (r i)) w
        (fun i => ⟨_,(hr i).1,rfl⟩) (fun i => (hr i).2), ?_⟩
      ext j
      simpa [Finset.sum_apply, col, fast] using he j
    · rintro ⟨d, hd, y, ⟨v,w,hv',hw,he⟩, rfl⟩
      choose r hr hh using hv'
      refine ⟨d,r,w,hd,fun i => ⟨hr i,hw i⟩, ?_⟩
      have ev : v = fun i => col m κ t (r i) := funext fun i => (hh i).symm
      intro j
      simp [he, ev, Finset.sum_apply, col, fast]
  rw [eq]
  apply Set.Subset.antisymm
  · rintro _ ⟨d,hd,y,hy,rfl⟩
    exact mixtures_add hn (mixtures_smul hd (mixtures_single hv))
      (mixtures_mono hn (fun _ hx => mixtures_single (Set.mem_insert_of_mem _ hx)) hy)
  · rintro _ ⟨v,w,hv',hw,rfl⟩
    apply Finset.sum_induction _ (· ∈ Q)
    · rintro _ _ ⟨a,ha,x,hx,rfl⟩ ⟨b,hb,y,hy,rfl⟩
      exact ⟨a+b,add_nonneg ha hb,x+y,mixtures_add hu hx hy,by rw [add_smul]; abel⟩
    · exact ⟨0,le_rfl,0,mixtures_zero hu,by simp⟩
    · intro i _
      rcases hv' i with h | h
      · exact ⟨w i,hw i,0,mixtures_zero hu,by rw [h,add_zero]⟩
      · exact ⟨0,le_rfl,_,mixtures_smul (hw i) (mixtures_single h),by simp⟩

/-! ## Polynomial columns and interior certificates -/

lemma poly_mix (Δ : ℝ) (k : Fin J → ℕ) :
    polyRemainders Δ k = mixtures (polyColumn Δ k '' Set.Icc 0 1) := by
  ext x
  constructor
  · rintro ⟨z,w,hz,he⟩
    exact ⟨fun i => polyColumn Δ k (z i), w, fun i => ⟨_,(hz i).1,rfl⟩,
      fun i => (hz i).2, he⟩
  · rintro ⟨v,w,hv,hw,he⟩
    choose z hz hh using hv
    exact ⟨z,w,fun i => ⟨hz i, hw i⟩, by simp_rw [hh]; exact he⟩

lemma poly_zero (Δ : ℝ) (k : Fin J → ℕ) (hk : ∀ j, 0 < k j) :
    polyColumn Δ k 0 = (Δ : ℝ) • fast 0 1 (fun j => (k j : ℝ) * Δ) := by
  ext j
  simp [polyColumn, fast, zero_pow_eq, hk j]

lemma poly_one (Δ : ℝ) (k : Fin J → ℕ) :
    polyColumn Δ k 1 = col 0 1 (fun j => (k j : ℝ) * Δ) 0 := by
  ext j
  simp [polyColumn, col, unit_zero, mul_comm]

lemma poly_exp {Δ r : ℝ} (k : Fin J → ℕ) (hΔ : 0 < Δ) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ polyColumn Δ k (Real.exp (-(r*Δ))) =
      c • col 0 1 (fun j => (k j : ℝ) * Δ) r := by
  let z := Real.exp (-(r*Δ))
  have hz : 0 < 1-z := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by exact neg_neg_of_pos (mul_pos hr hΔ)))
  refine ⟨Δ*r/(1-z), by positivity, ?_⟩
  ext j
  change Δ * (∑ i ∈ Finset.range (k j), z^i) =
    Δ*r/(1-z) * response 0 1 r ((k j:ℝ)*Δ)
  have he : z^(k j) = Real.exp (-(r*((k j:ℝ)*Δ))) := by
    unfold z
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [div_mul_eq_mul_div, eq_div_iff hz.ne', mul_assoc, geom_sum_mul_neg, he, mul_assoc, unit_eq]

lemma poly_cone {Δ : ℝ} (k : Fin J → ℕ) (hΔ : 0 < Δ) (hk : ∀ j, 0 < k j) :
    responseCone 0 1 (fun j => (k j : ℝ)*Δ) = polyRemainders Δ k := by
  rw [cone_mixtures, poly_mix]
  let t := fun j => (k j : ℝ)*Δ
  have h₀ : polyColumn Δ k 0 ∈ polyColumn Δ k '' Set.Icc 0 1 :=
    ⟨0, ⟨le_rfl,zero_le_one⟩,rfl⟩
  have hf : fast 0 1 t ∈ rays 0 1 t := Set.mem_insert _ _
  have hc (r) (hr : 0 ≤ r) : col 0 1 t r ∈ rays 0 1 t :=
    Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩
  apply Set.Subset.antisymm
  · apply mixtures_mono (Set.nonempty_of_mem h₀)
    rintro _ (rfl|⟨r,hr,rfl⟩)
    · rw [poly_zero Δ k hk] at h₀
      simpa [smul_smul, hΔ.ne'] using mixtures_smul (inv_nonneg.mpr hΔ.le) (mixtures_single h₀)
    rcases (show 0 ≤ r from hr).eq_or_lt with h|h
    · subst r
      rw [← poly_one]
      exact mixtures_single ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩
    obtain ⟨c,hc',he⟩ := poly_exp k hΔ h
    have hm : c • col 0 1 t r ∈ polyColumn Δ k '' Set.Icc 0 1 :=
      ⟨_, ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos h hΔ).le)⟩, he⟩
    simpa [smul_smul,hc'.ne'] using mixtures_smul (inv_nonneg.mpr hc'.le) (mixtures_single hm)
  · apply mixtures_mono (Set.nonempty_of_mem hf)
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    rcases hz.eq_or_lt with h|h
    · subst z
      rw [poly_zero Δ k hk]
      exact mixtures_smul hΔ.le (mixtures_single hf)
    rcases hz'.eq_or_lt with h'|h'
    · subst z
      rw [poly_one]
      exact mixtures_single (hc 0 le_rfl)
    let r := -Real.log z / Δ
    have hr : 0 < r := div_pos (neg_pos.mpr (Real.log_neg h h')) hΔ
    have he : Real.exp (-(r*Δ)) = z := by
      rw [show r*Δ = -Real.log z from div_mul_cancel₀ _ hΔ.ne', neg_neg, Real.exp_log h]
    obtain ⟨c,hc',e⟩ := poly_exp k hΔ hr
    rw [he] at e
    rw [e]
    exact mixtures_smul hc'.le (mixtures_single (hc r hr.le))

lemma functional_sum (L : (Fin J → ℝ) →ₗ[ℝ] ℝ) (x : Fin J → ℝ) :
    L x = ∑ i, L (Pi.basisFun ℝ (Fin J) i) * x i := by
  have e := congrArg L ((Pi.basisFun ℝ (Fin J)).sum_repr x)
  simpa [map_sum, mul_comm] using e.symm

open Polynomial in
lemma poly_span {Δ : ℝ} (k : Fin J → ℕ) (hΔ : 0 < Δ) (hk : ∀ j, 0 < k j)
    (hi : Function.Injective k) :
    Submodule.span ℝ (polyColumn Δ k '' Set.Ioo 0 1) = ⊤ := by
  by_contra h
  obtain ⟨L,hL,hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let b := fun i => L (Pi.basisFun ℝ (Fin J) i)
  let P : Polynomial ℝ := ∑ i, C (b i * Δ) * (1-X^(k i))
  have hp : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Ioo_infinite (zero_lt_one' ℝ)).mono
    intro z hz
    have h0 : L (polyColumn Δ k z) = 0 :=
      hl (Submodule.subset_span ⟨z,hz,rfl⟩)
    rw [functional_sum] at h0
    simp only [Set.mem_ofPred_eq, P, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_one,
      eval_pow, eval_X, eval_zero]
    rw [← zero_mul (1-z), ← h0, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold polyColumn b
    rw [mul_assoc _ (Δ * _), mul_assoc Δ, geom_sum_mul_neg, mul_assoc]
  apply hL
  have hb (j) : b j = 0 := by
    have he := congrArg (fun Q : Polynomial ℝ => Q.coeff (k j)) hp
    simp only [P, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_sub, coeff_one, coeff_X_pow,
      (hk j).ne', hi.eq_iff, coeff_zero] at he
    simp [hΔ.ne'] at he
    exact he
  apply LinearMap.ext
  intro x
  rw [functional_sum]
  simp only [show ∀ i, L (Pi.basisFun ℝ (Fin J) i) = 0 from hb, zero_mul,
    Finset.sum_const_zero, LinearMap.zero_apply]

lemma basis_in_set {U : Set (Fin J → ℝ)} (h : Submodule.span ℝ U = ⊤) :
    ∃ B : Module.Basis (Fin J) ℝ (Fin J → ℝ), ∀ i, B i ∈ U := by
  obtain ⟨s, hs, hsp, hi⟩ := exists_linearIndependent ℝ U
  have ht : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : s → Fin J → ℝ)) := by
    simp [hsp, h]
  let B := Module.Basis.mk hi ht
  let e := B.indexEquiv (Pi.basisFun ℝ (Fin J))
  refine ⟨B.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  simp only [B, Module.Basis.mk_apply]
  exact hs (e.symm i).property

lemma basis_matrix (B : Module.Basis (Fin J) ℝ (Fin J → ℝ)) :
    ∃ P : Fin J → Fin J → ℝ, ∀ i j,
      (∑ l, P i l * B j l) = if i = j then 1 else 0 := by
  refine ⟨fun i l => B.coord i (Pi.basisFun ℝ (Fin J) l), ?_⟩
  intro i j
  rw [← functional_sum]
  rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  simp only [eq_comm]

lemma matrix_independent (v P : Fin J → Fin J → ℝ)
    (h : ∀ i j, (∑ l, P i l * v j l) = if i = j then 1 else 0) :
    LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have e := congrArg (fun x : Fin J → ℝ => ∑ l, P i l * x l) ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Finset.mul_sum] at e
  rw [Finset.sum_comm] at e
  have hh (j l) : P i l * (a j * v j l) = a j * (P i l * v j l) := mul_left_comm _ _ _
  simpa only [hh, ← Finset.mul_sum, h, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] using e

open Filter Topology

lemma interior_sub_weight {U : Set (Fin J → ℝ)} (hx : x ∈ interior U) (v : Fin J → ℝ) :
    ∃ a : ℝ, 0 < a ∧ x - a • v ∈ U := by
  have h : Tendsto (fun a : ℝ => x - a • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun a : ℝ => x - a • v) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (h.eventually (mem_interior_iff_mem_nhds.mp hx))).exists

lemma basis_interior (B : Module.Basis (Fin J) ℝ (Fin J → ℝ)) (hV : V.Nonempty)
    (hv : ∀ i, B i ∈ V) (w : Fin J → ℝ) (hw : ∀ i, 0 < w i)
    (hy : y ∈ mixtures V) : (∑ i, w i • B i) + y ∈ interior (mixtures V) := by
  let U := {z : Fin J → ℝ | ∀ i, 0 < B.coord i (z-y)}
  have ho : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const ((B.coord i).continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const))
  refine interior_maximal (t := U) ?_ ho ?_
  · intro z hz
    have hp : z-y ∈ mixtures V := ⟨B, fun i => B.coord i (z-y), hv,
      fun i => (hz i).le, (B.sum_repr (z-y)).symm⟩
    simpa using mixtures_add hV hp hy
  · intro i
    simp only [add_sub_cancel_right, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact hw i

lemma poly_inside {Δ : ℝ} (k : Fin J → ℕ) (lo hi : Fin J → ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) (hk : ∀ j, 0 < k j) (hdist : Function.Injective k) :
    InteriorFit 0 1 (fun j => (k j:ℝ)*Δ) lo hi ↔
      ∃ x w : Fin J → ℝ,
        (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < w i) ∧
        (∃ P : Fin J → Fin J → ℝ, ∀ i j,
          (∑ l, P i l * polyColumn Δ k (x j) l) = if i = j then 1 else 0) ∧
        ∃ y ∈ polyRemainders Δ k,
          (∑ i, w i • polyColumn Δ k (x i)) + y ∈ Set.Icc lo hi := by
  unfold InteriorFit
  rw [poly_cone k hΔ hk]
  constructor
  · rintro ⟨z,hz,hint⟩
    obtain ⟨B,hB⟩ := basis_in_set (poly_span k hΔ hk hdist)
    choose x hx he using hB
    obtain ⟨a,ha,hy⟩ := interior_sub_weight hint (∑ i, B i)
    refine ⟨x,fun _ => a,fun i => ⟨hx i,ha⟩,?_,_,hy,?_⟩
    · simp_rw [he]
      exact basis_matrix B
    · simp_rw [he, ← Finset.smul_sum]
      rwa [add_sub_cancel]
  · rintro ⟨x,w,hx,⟨P,hp⟩,y,hy,hz⟩
    let : Nonempty (Fin J) := ⟨⟨0,hJ⟩⟩
    let v := fun i => polyColumn Δ k (x i)
    have hl := matrix_independent v P hp
    let B := Module.Basis.mk hl (hl.span_eq_top_of_card_eq_finrank (by simp)).ge
    have he : ∀ i, B i = v i := Module.Basis.mk_apply _ _
    refine ⟨_,hz,?_⟩
    rw [poly_mix] at hy ⊢
    have hv (i) : B i ∈ polyColumn Δ k '' Set.Icc 0 1 :=
      ⟨_,Set.Ioo_subset_Icc_self (hx i).1,(he i).symm⟩
    simpa only [he, v] using basis_interior B (Set.nonempty_of_mem (hv ⟨0,hJ⟩))
      hv w (fun i => (hx i).2) hy

/-! ## Compactification of the response curve -/

open Filter Topology

lemma response_const (κ r t : ℝ) :
    r * response 0 κ r t = κ * (1-Real.exp (-(r*t))) := by
  rw [← unit_eq]
  simp [response, mul_left_comm]

lemma response_succ (m : ℕ) (κ r t : ℝ) :
    r * response (m+1) κ r t = κ * t^(m+1) - (m+1:ℝ) * response m κ r t := by
  have hu (x : ℝ) : HasDerivAt (fun y => (t-y)^(m+1))
      ((-((m:ℝ)+1)) * (t-x)^m) x := by
    convert ((hasDerivAt_id' x).const_sub t).pow (m+1) using 1
    simp
    ring
  have hv (x : ℝ) : HasDerivAt (fun y => Real.exp (-(r*y)))
      (-r * Real.exp (-(r*x))) x := by
    convert (((hasDerivAt_id' x).const_mul r).neg).exp using 1
    simp [mul_comm]
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (fun x _ => hu x) (fun x _ => hv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [sub_self, zero_pow (Nat.succ_ne_zero m), zero_mul, sub_zero, mul_zero,
    neg_zero, Real.exp_zero, mul_one, mul_left_comm _ (-r), mul_assoc,
    intervalIntegral.integral_const_mul] at e
  unfold response
  linear_combination -κ * e

lemma response_cont (m : ℕ) (κ t : ℝ) : Continuous (fun r => response m κ r t) := by
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun r u => (t-u)^m * Real.exp (-(r*u))) _ continuous_const
  unfold Function.uncurry
  fun_prop

lemma response_limits (m : ℕ) (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => r * response m κ r t) atTop (𝓝 (κ*t^m)) ∧
    Tendsto (fun r => response m κ r t) atTop (𝓝 0) := by
  suffices h : Tendsto (fun r => r * response m κ r t) atTop (𝓝 (κ*t^m)) by
    refine ⟨h, (h.div_atTop tendsto_id).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact mul_div_cancel_left₀ _ hr.ne'
  induction m with
  | zero =>
    simp_rw [response_const]
    simpa using (((exp_fast ht).const_sub 1).const_mul κ)
  | succ m ih =>
    simp_rw [response_succ]
    have h : Tendsto (fun r => response m κ r t) atTop (𝓝 0) := by
      apply (ih.div_atTop tendsto_id).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact mul_div_cancel_left₀ _ hr.ne'
    simpa using ((h.const_mul ((m:ℝ)+1)).const_sub (κ*t^(m+1)))

lemma compact_tail (f : ℝ → Fin J → ℝ) (hf : Continuous f)
    (y : Fin J → ℝ) (hl : Tendsto f atTop (𝓝 y)) :
    IsCompact (insert y (f '' Set.Ici 0)) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hu
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hu (Set.mem_insert y _))
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hl.eventually ((ho i).mem_nhds hi))
  have h : f '' Set.Icc 0 R ⊆ ⋃ i, U i := fun _ hx =>
    hu (Set.mem_insert_of_mem _ (Set.image_mono Set.Icc_subset_Ici_self hx))
  obtain ⟨s,hs⟩ := isCompact_iff_finite_subcover.mp (isCompact_Icc.image hf) U ho h
  refine ⟨insert i s, ?_⟩
  rintro _ (rfl | ⟨x,hx,rfl⟩)
  · exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hi⟩
  rcases le_total R x with hxr|hxr
  · exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,hR x hxr⟩
  obtain ⟨j,hj,hfj⟩ := Set.mem_iUnion₂.mp (hs ⟨x,⟨hx,hxr⟩,rfl⟩)
  exact Set.mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hfj⟩

def curve (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) (r : ℝ) : Fin J → ℝ :=
  (1+r) • col m κ t r

def compactRays (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) :=
  insert (fast m κ t) (curve m κ t '' Set.Ici 0)

lemma compact_rays (m : ℕ) (κ : ℝ) {t : Fin J → ℝ} (ht : ∀ j, 0 < t j) :
    IsCompact (compactRays m κ t) := by
  apply compact_tail
  · exact continuous_pi fun j => (continuous_const.add continuous_id).mul (response_cont m κ (t j))
  · apply tendsto_pi_nhds.mpr
    intro j
    obtain ⟨h,h'⟩ := response_limits m κ (ht j)
    simpa only [curve, col, Pi.smul_apply, smul_eq_mul, add_mul, one_mul, zero_add, fast]
      using h'.add h

lemma compact_pos {m : ℕ} {κ : ℝ} {t : Fin J → ℝ} (hκ : 0 < κ) (ht : ∀ j, 0 < t j)
    {z} (hz : z ∈ compactRays m κ t) (j : Fin J) : 0 < z j := by
  rcases hz with rfl | ⟨r,hr,rfl⟩
  · exact mul_pos hκ (pow_pos (ht j) _)
  · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one hr) (response_pos m r hκ (ht j))

lemma compact_mix (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) :
    responseCone m κ t = mixtures (compactRays m κ t) := by
  rw [cone_mixtures]
  have hf : fast m κ t ∈ rays m κ t := Set.mem_insert _ _
  have hg : fast m κ t ∈ compactRays m κ t := Set.mem_insert _ _
  apply Set.Subset.antisymm
  · apply mixtures_mono (Set.nonempty_of_mem hg)
    rintro _ (rfl|⟨r,hr,rfl⟩)
    · exact mixtures_single hg
    have hc : curve m κ t r ∈ compactRays m κ t := Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩
    have hp : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one hr
    simpa [curve, smul_smul, hp.ne'] using
      mixtures_smul (inv_nonneg.mpr hp.le) (mixtures_single hc)
  · apply mixtures_mono (Set.nonempty_of_mem hf)
    rintro _ (rfl|⟨r,hr,rfl⟩)
    · exact mixtures_single hf
    exact mixtures_smul (add_nonneg zero_le_one hr)
      (mixtures_single (Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩))

/-! ## Closed mixtures and the maximum reserved weight -/

lemma mix_coord {V : Set (Fin J → ℝ)} (j : Fin J) (hv : ∀ v ∈ V, 0 < v j)
    {y} (hy : y ∈ mixtures V) : 0 ≤ y j := by
  obtain ⟨v,w,hv',hw,rfl⟩ := hy
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hv _ (hv' i)).le

lemma mix_closed (j : Fin J) {V : Set (Fin J → ℝ)} (hn : V.Nonempty) (hc : IsCompact V)
    (hv : ∀ v ∈ V, 0 < v j) : IsClosed (mixtures V) := by
  obtain ⟨v₀,h₀,hm⟩ := hc.exists_isMinOn hn (continuous_apply j).continuousOn
  have hpos := hv _ h₀
  apply isClosed_of_closure_subset
  intro x hx
  let B := (x j + 1)/v₀ j
  let S := Set.univ.pi (fun _ : Fin J => V)
  let T := Set.univ.pi (fun _ : Fin J => Set.Icc (0:ℝ) B)
  let f : ((Fin J → Fin J → ℝ) × (Fin J → ℝ)) → Fin J → ℝ :=
    fun p => ∑ i, p.2 i • p.1 i
  have hS : IsCompact S := isCompact_univ_pi fun _ => hc
  have hT : IsCompact T := isCompact_univ_pi fun _ => isCompact_Icc
  have hf : Continuous f := by unfold f; fun_prop
  have hc' := ((hS.prod hT).image hf).isClosed
  have hx' : x ∈ closure ({y : Fin J → ℝ | y j < x j + 1} ∩ mixtures V) :=
    (isOpen_lt (continuous_apply j) continuous_const).inter_closure
      ⟨(by linarith : x j < x j + 1),hx⟩
  have hi : {y : Fin J → ℝ | y j < x j + 1} ∩ mixtures V ⊆ f '' (S ×ˢ T) := by
    rintro _ ⟨hy, v,w,hv',hw,rfl⟩
    refine ⟨(v,w), ⟨fun i _ => hv' i,fun i _ => ⟨hw i,?_⟩⟩,rfl⟩
    change (∑ i, w i • v i) j < x j + 1 at hy
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hy
    apply (le_div_iff₀ hpos).mpr
    exact (mul_le_mul_of_nonneg_left (hm (hv' i)) (hw i)).trans
      ((Finset.single_le_sum (f := fun k => w k * v k j)
        (fun k _ => mul_nonneg (hw k) (hv _ (hv' k)).le) (Finset.mem_univ i)).trans hy.le)
  obtain ⟨⟨v,w⟩,⟨hv',hw⟩,he⟩ := closure_minimal hi hc' hx'
  exact ⟨v,w,fun i => hv' i trivial,fun i => (hw i trivial).1,he.symm⟩

lemma closed_cone {m : ℕ} {κ : ℝ} {t : Fin J → ℝ}
    (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j) :
    IsClosed (responseCone m κ t) := by
  rw [compact_mix]
  exact mix_closed ⟨0,hJ⟩ ⟨_,Set.mem_insert _ _⟩ (compact_rays m κ ht)
    (fun _ hv => compact_pos hκ ht hv _)

lemma compact_weights {m : ℕ} {κ : ℝ} {t lo hi : Fin J → ℝ}
    (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j) :
    IsCompact (zeroWeights m κ t lo hi) := by
  let j : Fin J := ⟨0,hJ⟩
  let z := col m κ t 0
  have hz : 0 < z j := response_pos m 0 hκ (ht j)
  let U := Set.Icc (0:ℝ) (hi j / z j) ×ˢ Set.Icc lo hi
  let f : ℝ × (Fin J → ℝ) → Fin J → ℝ := fun p => p.2 - p.1 • z
  have hf : Continuous f := by unfold f; fun_prop
  have hc : IsCompact U := isCompact_Icc.prod isCompact_Icc
  have he : zeroWeights m κ t lo hi = Prod.fst '' (U ∩ f ⁻¹' responseCone m κ t) := by
    ext β
    constructor
    · rintro ⟨hβ,y,hy,hr⟩
      refine ⟨(β,y),⟨⟨⟨hβ,?_⟩,hy⟩,hr⟩,rfl⟩
      rw [compact_mix] at hr
      have h := mix_coord j (fun _ hv => compact_pos hκ ht hv j) hr
      change 0 ≤ y j - β * z j at h
      exact (le_div_iff₀ hz).mpr ((sub_nonneg.mp h).trans (hy.2 j))
    · rintro ⟨⟨β,y⟩,⟨⟨hβ,hy⟩,hr⟩,rfl⟩
      exact ⟨hβ.1,y,hy,hr⟩
  rw [he]
  exact (hc.inter_right ((closed_cone hJ hκ ht).preimage hf)).image continuous_fst

lemma greatest_weight {m : ℕ} {κ : ℝ} {t lo hi : Fin J → ℝ}
    (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j) (h : InteriorFit m κ t lo hi) :
    ∃ β : ℝ, 0 < β ∧ IsGreatest (zeroWeights m κ t lo hi) β := by
  obtain ⟨y,hy,hint⟩ := h
  obtain ⟨a,ha,he⟩ := interior_sub_weight hint (col m κ t 0)
  have hm : a ∈ zeroWeights m κ t lo hi := ⟨ha.le,y,hy,he⟩
  obtain ⟨β,hβ⟩ := (compact_weights hJ hκ ht).exists_isGreatest ⟨a,hm⟩
  exact ⟨β,ha.trans_le (hβ.2 hm),hβ⟩

/-! ## Storage bounds for general heating powers -/

lemma rate_deriv_nonneg (hw : W.physical) (m : ℕ) {κ t : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) (i : Fin n) :
    0 ≤ ∑ k, W.mode i k * W.amplitude k *
      (κ*t^m - W.rate k * response m κ (W.rate k) t) := by
  cases m with
  | zero =>
    have he (r) : κ*t^0 - r * response 0 κ r t = κ * Real.exp (-(r*t)) := by
      rw [response_const, pow_zero]
      ring
    simp_rw [he, mul_left_comm (W.mode i _ * W.amplitude _) κ, ← Finset.mul_sum]
    exact mul_nonneg hκ.le (impulse_nonneg hw ht.le i)
  | succ m =>
    simp_rw [response_succ, sub_sub_cancel, response, mul_left_comm
      (W.mode i _ * W.amplitude _) ((m:ℝ)+1), ← Finset.mul_sum]
    apply mul_nonneg (by positivity)
    simp_rw [mul_left_comm (W.mode i _ * W.amplitude _) κ, ← Finset.mul_sum]
    apply mul_nonneg hκ.le
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum]
    · apply intervalIntegral.integral_nonneg ht.le
      intro u hu
      simp_rw [mul_left_comm (W.mode i _ * W.amplitude _) ((t-u)^m), ← Finset.mul_sum]
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) _) (impulse_nonneg hw hu.1 i)
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma energy_bound (hw : W.physical) {A κ t : ℝ} (m : ℕ) (hκ : 0 < κ) (ht : 0 < t)
    (ha : ∀ i, W.equilibrium i ≤ A * W.sensitivity) :
    W.sensitivity * (κ*t^m) - W.warming m κ t ≤ A * W.sensitivity * W.storage m κ t := by
  let x := fun k => W.amplitude k / W.rate k
  let y := fun k => W.amplitude k * (κ*t^m - W.rate k * response m κ (W.rate k) t)
  unfold Network.storage
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, modal W.mode x i * modal W.mode y i := by
      rw [modal_pair hw.2.2.2.2.2.1, sensitivity_sum, warming_sum,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [x, y]
      have h := hw.2.2.2.1 k
      field_simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_assoc]
      have hi : modal W.mode x i ≤ A * W.sensitivity * W.sqrtCap i :=
        (div_le_iff₀ (hw.1 i)).mp (ha i)
      simpa only [modal, y, mul_assoc] using
        mul_le_mul_of_nonneg_right hi (rate_deriv_nonneg hw m hκ ht i)

lemma response_bounds (m : ℕ) {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ r : ℝ, 0 ≤ r →
      a ≤ (1+r)*response m κ r t ∧ (1+r)*response m κ r t ≤ b := by
  let T : Fin 1 → ℝ := fun _ => t
  have h := compact_rays m κ (t := T) (fun _ => ht)
  have hn : (compactRays m κ T).Nonempty := ⟨_,Set.mem_insert _ _⟩
  obtain ⟨x,hx,hl⟩ := h.exists_isMinOn hn (continuous_apply 0).continuousOn
  obtain ⟨y,hy,hu⟩ := h.exists_isMaxOn hn (continuous_apply 0).continuousOn
  have pos {z} (hz : z ∈ compactRays m κ T) := compact_pos hκ (fun _ => ht) hz
  refine ⟨_,_,pos hx 0,pos hy 0, fun r hr => ?_⟩
  have hm : curve m κ T r ∈ compactRays m κ T := Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩
  exact ⟨hl hm,hu hm⟩

lemma warming_compare (m : ℕ) {κ t s : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n} (W : Network n), W.physical →
      W.warming m κ s ≤ D * W.warming m κ t := by
  obtain ⟨a,_,ha,_,hl⟩ := response_bounds m hκ ht
  obtain ⟨_,b,_,hb,hu⟩ := response_bounds m hκ hs
  refine ⟨b/a, div_pos hb ha, ?_⟩
  intro n W hw
  rw [warming_sum, warming_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [mul_left_comm (b/a)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hr := hw.2.2.2.1 k
  apply le_of_mul_le_mul_left _ (add_pos zero_lt_one hr)
  rw [mul_left_comm]
  exact (hu _ hr.le).2.trans (by
    simpa only [div_mul_cancel₀ _ ha.ne'] using
      mul_le_mul_of_nonneg_left (hl _ hr.le).1 (div_pos hb ha).le)

variable {K m : ℕ} {κ C A : ℝ} {t lo hi : Fin J → ℝ} {s q : Fin K → ℝ}

lemma necessary_storage (hJ : 0 < J) (hκ : 0 < κ)
    (ht : ∀ j, 0 < t j) (hs : ∀ i, 0 < s i)
    (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    1 ≤ A ∧ ∀ i, κ * (s i)^m ≤ A * q i := by
  rw [not_bddAbove_iff] at hu
  obtain ⟨_,⟨_,_,⟨hw,_,ha,_,_⟩,_⟩,_⟩ := hu 0
  have hA := cap_one hw ha
  refine ⟨hA,fun i => ?_⟩
  by_contra! h
  let j : Fin J := ⟨0,hJ⟩
  obtain ⟨D,hD,hcmp⟩ := warming_compare m hκ (ht j) (hs i)
  obtain ⟨_,⟨_,V,⟨hv,_,hcap,hg,hn⟩,rfl⟩,hl⟩ :=
    hu (D * hi j / (κ * (s i)^m - A*q i))
  have hb := (energy_bound hv m hκ (hs i) hcap).trans (mul_le_mul_of_nonneg_left (hn i)
    (mul_nonneg (by linarith : 0 ≤ A) (sensitivity_pos hv).le))
  have he := (hcmp V hv).trans (mul_le_mul_of_nonneg_left (hg j).2 hD.le)
  linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp hl]

/-! ## Separation and the necessary slow weight -/

lemma fast_bound (m : ℕ) {κ t δ : ℝ} (hκ : 0 < κ) (ht : 0 < t) (hd : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r, δ ≤ r → 1/r ≤ D * response m κ r t := by
  obtain ⟨a,_,ha,_,hb⟩ := response_bounds m hκ ht
  refine ⟨(1/δ+1)/a, by positivity, ?_⟩
  intro r hr
  have hp := hd.trans_le hr
  have h := (hb r hp.le).1
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  have e : 1/r * a ≤ (1/r + 1)*response m κ r t := by
    convert mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/r) using 1
    field_simp
  exact e.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (one_div_le_one_div_of_le hd hr) _) (response_pos m r hκ ht).le)

lemma slow_scalar {L M S g D H r a : ℝ}
    (hl : 0 < L) (hm : 0 < M) (hs : 0 < S) (hg : 0 ≤ g)
    (hd : 0 < D) (hh : 0 < H) (_hr : 0 < r) (he : L ≤ g ∨ 1/r ≤ D*H) :
    2*L*M*S*(a^2/r) ≤ L*(a/r)^2 + (M*S)^2*(a^2*g) + 2*L*M*S*D*(a^2*H) := by
  rcases he with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ (M*S)^2*a^2 by positivity)
    have h2 := mul_nonneg hl.le (sq_nonneg (a/r-M*S*a))
    simp only [div_eq_mul_inv] at h2 ⊢
    linarith
  · apply le_add_of_nonneg_of_le (by positivity)
    convert mul_le_mul_of_nonneg_left h (show 0 ≤ 2*L*M*S*a^2 by positivity)
      using 1 <;> ring

def record (W : Network n) (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) :=
  fun j => W.warming m κ (t j)

lemma record_sum (W : Network n) (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) :
    record W m κ t = ∑ k, W.amplitude k ^ 2 • col m κ t (W.rate k) := by
  ext j
  simp only [record, warming_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]

lemma slow_separation (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j)
    (hM : 0 < A^2*C) (hu : ¬ BddAbove (attainable m κ C A t lo hi s q))
    (f : (Fin J → ℝ) →L[ℝ] ℝ) (hf : ∀ r, 0 ≤ r → 0 ≤ f (col m κ t r))
    (u : ℝ) (hbound : ∀ y ∈ Set.Icc lo hi, f y < u) :
    f (col m κ t 0) ≤ A^2*C*u := by
  let M := A^2*C
  let g := fun r => f (col m κ t r)
  have hrec {n} (W : Network n) : f (record W m κ t) = ∑ k, W.amplitude k^2 * g (W.rate k) := by
    simp only [record_sum, map_sum, map_smul, smul_eq_mul, g]
  rw [not_bddAbove_iff] at hu
  have up : 0 < u := by
    obtain ⟨_,⟨_,V,⟨hv,_,_,hg,_⟩,_⟩,_⟩ := hu 0
    apply lt_of_le_of_lt _ (hbound (record V m κ t) ⟨fun j => (hg j).1,fun j => (hg j).2⟩)
    rw [hrec]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hf _ (hv.2.2.2.1 k).le)
  by_contra! h
  obtain ⟨L,hL,hg⟩ := exists_between h
  have lp : 0 < L := (mul_pos hM up).trans hL
  have cont : Continuous g := f.continuous.comp (continuous_pi fun j => response_cont m κ (t j))
  obtain ⟨δ,hd,he⟩ := Metric.eventually_nhds_iff.mp
    (cont.continuousAt.tendsto.eventually_const_lt hg)
  let j : Fin J := ⟨0,hJ⟩
  obtain ⟨D,hD,hfast⟩ := fast_bound m hκ (ht j) hd
  obtain ⟨_,⟨_,V,⟨hv,hc,ha,hvG,_⟩,rfl⟩,hS⟩ := hu (2*L*D*hi j / (L-M*u))
  let S := V.sensitivity
  have sp := sensitivity_pos hv
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    slow_scalar (a := V.amplitude k) lp hM sp (hf _ (hv.2.2.2.1 k).le) hD
      (response_pos m (V.rate k) hκ (ht j)) (hv.2.2.2.1 k) (by
        rcases lt_or_ge (V.rate k) δ with hk|hk
        · exact Or.inl (he (y := V.rate k) (by simpa [Real.dist_eq,abs_of_pos (hv.2.2.2.1 k)] using hk)).le
        · exact Or.inr (hfast _ hk))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← sensitivity_sum, ← warming_sum] at hsum
  have h1 := hbound (record V m κ t) ⟨fun i => (hvG i).1,fun i => (hvG i).2⟩
  rw [hrec] at h1
  have h2 := mul_le_mul_of_nonneg_left (moment_bound hv hc ha) lp.le
  have h3 := mul_le_mul_of_nonneg_left h1.le (sq_nonneg (M*S))
  have h4 := mul_le_mul_of_nonneg_left (hvG j).2
    (show 0 ≤ 2*L*M*S*D by dsimp [M,S]; positivity)
  have h5 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (sub_pos.mpr hL)).mp hS) (mul_pos hM sp)
  dsimp [M,S,g] at *
  linarith only [hsum,h2,h3,h4,h5]

lemma cone_convex (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) : Convex ℝ (responseCone m κ t) := by
  rw [cone_mixtures]
  intro x hx y hy a b ha hb _
  exact mixtures_add ⟨_,Set.mem_insert _ _⟩ (mixtures_smul ha hx) (mixtures_smul hb hy)

lemma necessary_weight (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C) (hA : 1 ≤ A)
    (ht : ∀ j, 0 < t j) (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    (A^2*C)⁻¹ ∈ zeroWeights m κ t lo hi := by
  have hap : 0 < A := by linarith
  have hM : 0 < A^2*C := by positivity
  let z := (A^2*C)⁻¹ • col m κ t 0
  have he : ¬Disjoint (Set.Icc (lo-z) (hi-z)) (responseCone m κ t) := by
    intro hd
    obtain ⟨f,u,v,hl,huv,hv⟩ := geometric_hahn_banach_compact_closed (convex_Icc _ _)
      isCompact_Icc (cone_convex m κ t) (closed_cone hJ hκ ht) hd
    rw [cone_mixtures] at hv
    have vn := hv 0 (mixtures_zero ⟨_,Set.mem_insert _ _⟩)
    rw [map_zero] at vn
    have hf (r) (hr : 0 ≤ r) : 0 ≤ f (col m κ t r) := by
      by_contra! hn
      have h := hv _ (mixtures_smul (div_nonneg_of_nonpos vn.le hn.le)
        (mixtures_single (x := col m κ t r) (Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩)))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn.ne] at h
      exact lt_irrefl _ h
    have h := slow_separation hJ hκ ht hM hu f hf (u + f z) (by
      intro y hy
      have h := hl (y-z) ⟨(sub_le_sub_iff_right z).mpr hy.1, (sub_le_sub_iff_right z).mpr hy.2⟩
      rw [map_sub] at h
      linarith)
    unfold z at h
    rw [map_smul, smul_eq_mul, mul_add, ← mul_assoc (A^2*C) _ (f _),
      mul_inv_cancel₀ hM.ne', one_mul] at h
    linarith [mul_neg_of_pos_of_neg hM (huv.trans vn)]
  obtain ⟨y,⟨hl,hh⟩,hy⟩ := Set.not_disjoint_iff.mp he
  exact ⟨(inv_pos.mpr hM).le, y+z, ⟨sub_le_iff_le_add.mp hl, le_sub_iff_add_le.mp hh⟩,
    by change y+z-z ∈ _; simpa using hy⟩

/-! ## Rolle counts for exponential sums and response columns -/

open Filter Topology

lemma rolle_family (f g : ℝ → ℝ) (a : ℝ) (hf : ∀ x, a ≤ x → HasDerivAt f (g x) x)
    (ha : f a = 0) (s : Finset ℝ) (hs : ∀ x ∈ s, a < x ∧ f x = 0) :
    ∃ d : Finset ℝ, d.card = s.card ∧ (∀ x ∈ d, a < x ∧ g x = 0) ∧
      ∀ x ∈ d, ∃ y ∈ s, x < y := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨∅,rfl,by simp,by simp⟩
  | insert b s hb ih =>
    have hh (x) (hx : x ∈ s) := hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨d,hd,hg,he⟩ := ih hh
    have hbn : b ∉ s := fun h => lt_irrefl b (hb b h)
    obtain ⟨hab,hfb⟩ := hs b (Finset.mem_insert_self _ _)
    let u := insert a s
    have hn : u.Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
    let c := u.max' hn
    have hc : c ∈ u := Finset.max'_mem u hn
    have hc' : c < b ∧ f c = 0 := by
      rcases Finset.mem_insert.mp hc with h|h
      · rw [h]; exact ⟨hab,ha⟩
      · exact ⟨hb c h,(hh c h).2⟩
    have hac := Finset.le_max' u a (Finset.mem_insert_self _ _)
    obtain ⟨z,⟨hcz,hzb⟩,hz⟩ := exists_hasDerivAt_eq_zero hc'.1
      (fun x hx => (hf x (hac.trans hx.1)).continuousAt.continuousWithinAt) (hc'.2.trans hfb.symm) (fun x hx => hf x (hac.trans hx.1.le))
    have hzn : z ∉ d := by
      intro h
      obtain ⟨y,hy,hyz⟩ := he z h
      exact (hcz.trans hyz).not_ge (Finset.le_max' u y (Finset.mem_insert_of_mem hy))
    refine ⟨insert z d,by simp [hzn,hbn,hd],?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact ⟨lt_of_le_of_lt (Finset.le_max' u a (Finset.mem_insert_self _ _)) hcz,hz⟩
      · exact hg x h
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact ⟨b,Finset.mem_insert_self _ _,hzb⟩
      obtain ⟨y,hy,hyx⟩ := he x h
      exact ⟨y,Finset.mem_insert_of_mem hy,hyx⟩

lemma exp_zeros {ι : Type} [DecidableEq ι] (t : ι → ℝ) (ht : Function.Injective t)
    (s : Finset ι) (hs : s.Nonempty) (b : ι → ℝ) (hb : ∀ i ∈ s, b i ≠ 0)
    (d : Finset ℝ) (hd : ∀ x ∈ d, (∑ i ∈ s, b i * Real.exp (-(t i*x))) = 0) :
    d.card < s.card := by
  induction s using Finset.induction_on generalizing t b d with
  | empty => simp at hs
  | @insert i s hi ih =>
    by_cases hn : d.Nonempty
    · let a := d.min' hn
      have ha : a ∈ d := d.min'_mem hn
      let u := fun j => t j - t i
      let c := fun j => -(u j) * b j
      let f := fun x => b i + ∑ j ∈ s, b j * Real.exp (-(u j*x))
      let g := fun x => ∑ j ∈ s, c j * Real.exp (-(u j*x))
      have hf (x) : HasDerivAt f (g x) x := by
        apply HasDerivAt.const_add
        apply HasDerivAt.fun_sum
        intro j _
        convert ((((hasDerivAt_id' x).const_mul (u j)).neg).exp.const_mul (b j)) using 1
        simp only [Pi.neg_apply,c]
        ring
      have hz (x) (hx : x ∈ d) : f x = 0 := by
        have h := congrArg (Real.exp (t i*x) * ·) (hd x hx)
        have he (j) : Real.exp (t i*x) * (b j * Real.exp (-(t j*x))) =
            b j * Real.exp (-(u j*x)) := by
          rw [mul_left_comm, ← Real.exp_add, show t i*x + -(t j*x) = -(u j*x) by unfold u; ring]
        simpa only [mul_add,Finset.mul_sum,he,Finset.sum_insert hi,show u i = 0 by simp [u],
          zero_mul,neg_zero,Real.exp_zero,mul_one,mul_zero] using h
      by_cases hne : s.Nonempty
      · obtain ⟨D,hD,hg,_⟩ := rolle_family f g a (fun x _ => hf x) (hz a ha) (d.erase a) (by
          intro x hx
          obtain ⟨hx',hm⟩ := Finset.mem_erase.mp hx
          exact ⟨lt_of_le_of_ne (Finset.min'_le _ _ hm) (Ne.symm hx'), hz x hm⟩)
        have hu : Function.Injective u := fun j k h => ht (sub_left_inj.mp h)
        have hc (j) (hj : j ∈ s) : c j ≠ 0 := mul_ne_zero
          (neg_ne_zero.mpr (sub_ne_zero.mpr (ht.ne (by rintro rfl; contradiction))))
          (hb j (Finset.mem_insert_of_mem hj))
        have hh := ih u hu hne c hc D (fun x hx => (hg x hx).2)
        rw [Finset.card_erase_of_mem ha] at hD
        rw [Finset.card_insert_of_notMem hi]
        omega
      · have h := hz a ha
        simp [f,Finset.not_nonempty_iff_eq_empty.mp hne] at h
        exact (hb i (Finset.mem_insert_self _ _) h).elim
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      exact Finset.card_pos.mpr hs

def scaled (m : ℕ) (κ t x : ℝ) := x^(m+1) * response m κ x t

lemma scaled_zero (κ t x : ℝ) :
    scaled 0 κ t x = κ * (1 - Real.exp (-(t*x))) := by
  simp [scaled, response_const, mul_comm x t]

lemma scaled_succ (m : ℕ) (κ t x : ℝ) :
    scaled (m+1) κ t x = x^(m+1) * (κ * t^(m+1)) - ((m:ℝ)+1)*scaled m κ t x := by
  unfold scaled
  rw [pow_succ x (m+1), mul_assoc, response_succ]
  ring

lemma scaled_deriv_zero (κ t x : ℝ) :
    HasDerivAt (scaled 0 κ t) (κ*t*Real.exp (-(t*x))) x := by
  rw [funext (scaled_zero κ t)]
  convert (((((hasDerivAt_id' x).const_mul t).neg).exp.const_sub 1).const_mul κ) using 1
  simp only [Pi.neg_apply]
  ring

lemma scaled_deriv_succ (m : ℕ) (κ t x : ℝ) :
    HasDerivAt (scaled (m+1) κ t) (((m:ℝ)+1) * t * scaled m κ t x) x := by
  rw [funext (scaled_succ m κ t)]
  have hd := ((hasDerivAt_id' x).pow (m+1)).mul_const (κ*t^(m+1))
  cases m with
  | zero =>
    convert hd.sub ((scaled_deriv_zero κ t x).const_mul (((0:ℕ):ℝ)+1)) using 1
    simp [scaled_zero]
    ring
  | succ m =>
    convert hd.sub ((scaled_deriv_succ m κ t x).const_mul (((m+1:ℕ):ℝ)+1)) using 1
    rw [scaled_succ]
    push_cast
    simp only [mul_one]
    ring

lemma scaled_zeros {J : ℕ} {κ : ℝ} (hκ : 0 < κ) (t : Fin J → ℝ)
    (ht : ∀ j, 0 < t j) (hi : Function.Injective t) (s : Finset (Fin J)) (hs : s.Nonempty)
    (m : ℕ) (b : Fin J → ℝ) (hb : ∀ i ∈ s, b i ≠ 0)
    (d : Finset ℝ) (hd : ∀ x ∈ d, 0 < x ∧ (∑ i ∈ s, b i * scaled m κ (t i) x) = 0) :
    d.card < s.card := by
  induction m generalizing b d with
  | zero =>
    let c := fun i => b i * (κ * t i)
    have hc (i) (h : i ∈ s) : c i ≠ 0 := mul_ne_zero (hb i h) (mul_pos hκ (ht i)).ne'
    have hf (x) : HasDerivAt (fun r => ∑ i ∈ s, b i * scaled 0 κ (t i) r)
        (∑ i ∈ s, c i * Real.exp (-(t i*x))) x := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [c, mul_assoc] using (scaled_deriv_zero κ (t i) x).const_mul (b i)
    obtain ⟨D,hD,hz,_⟩ := rolle_family _ _ 0 (fun x _ => hf x) (by simp [scaled]) d hd
    rw [← hD]
    exact exp_zeros t hi s hs c hc D (fun x hx => (hz x hx).2)
  | succ m ih =>
    let c := fun i => b i * (((m:ℝ)+1) * t i)
    have hc (i) (h : i ∈ s) : c i ≠ 0 :=
      mul_ne_zero (hb i h) (mul_pos (by positivity) (ht i)).ne'
    have hf (x) : HasDerivAt (fun r => ∑ i ∈ s, b i * scaled (m+1) κ (t i) r)
        (∑ i ∈ s, c i * scaled m κ (t i) x) x := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [c, mul_assoc] using (scaled_deriv_succ m κ (t i) x).const_mul (b i)
    obtain ⟨D,hD,hz,_⟩ := rolle_family _ _ 0 (fun x _ => hf x) (by simp [scaled]) d hd
    rw [← hD]
    exact ih c hc D hz

lemma col_zeros {J m : ℕ} {κ : ℝ} (hκ : 0 < κ) (t : Fin J → ℝ)
    (ht : ∀ j, 0 < t j) (hi : Function.Injective t)
    (f : (Fin J → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (d : Finset ℝ) (hd : ∀ x ∈ d, 0 < x ∧ f (col m κ t x) = 0) :
    d.card < J := by
  let b := fun i => f (Pi.basisFun ℝ (Fin J) i)
  let s := Finset.univ.filter (fun i => b i ≠ 0)
  have hn : s.Nonempty := by
    by_contra h
    have he (i) : b i = 0 := by
      by_contra hi'
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi'⟩⟩
    apply hf
    apply LinearMap.ext
    intro x
    rw [functional_sum]
    change ∑ i, b i * x i = 0
    simp [he]
  apply lt_of_lt_of_le _ (show s.card ≤ J by simpa using Finset.card_le_univ s)
  apply scaled_zeros hκ t ht hi s hn m b (fun i h => (Finset.mem_filter.mp h).2)
  intro x hx
  obtain ⟨hp,he⟩ := hd x hx
  refine ⟨hp,?_⟩
  rw [functional_sum] at he
  unfold s
  rw [Finset.sum_filter_of_ne (by intro i _ h h'; simp [h'] at h)]
  simp only [scaled,mul_left_comm (b _) (x^(m+1)),← Finset.mul_sum]
  exact mul_eq_zero_of_right _ he

/-! ## An interior record from infinitely many active rates -/

def activeRates (m : ℕ) (κ : ℝ) (t lo hi : Fin J → ℝ) :=
  {r : ℝ | 0 < r ∧ ∃ a : ℝ, 0 < a ∧ ∃ y ∈ responseCone m κ t,
    a • col m κ t r + y ∈ Set.Icc lo hi}

lemma active_mode (hw : W.physical)
    (hg : ∀ j, W.warming m κ (t j) ∈ Set.Icc (lo j) (hi j))
    (k : Fin n) (hk : W.amplitude k ≠ 0) :
    W.rate k ∈ activeRates m κ t lo hi := by
  let v := fun i => W.amplitude i ^ 2 • col m κ t (W.rate i)
  refine ⟨hw.2.2.2.1 k,_,sq_pos_of_ne_zero hk,∑ i ∈ Finset.univ.erase k, v i,?_,?_⟩
  · rw [cone_mixtures]
    apply mixtures_total ⟨_,Set.mem_insert _ _⟩
    intro i _
    exact mixtures_smul (sq_nonneg _)
      (mixtures_single (Set.mem_insert_of_mem _ ⟨_,(hw.2.2.2.1 i).le,rfl⟩))
  · change v k + _ ∈ _
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    have hr : record W m κ t ∈ Set.Icc lo hi := ⟨fun j => (hg j).1,fun j => (hg j).2⟩
    rw [record_sum] at hr
    exact hr

lemma infinitely_active (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j)
    (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    (activeRates m κ t lo hi).Infinite := by
  intro h
  obtain ⟨_,⟨_,W,⟨hw,_,_,hg,_⟩,_⟩,_⟩ := not_bddAbove_iff.mp hu 0
  obtain ⟨k,hk⟩ := some_amp hw
  obtain ⟨δ,hδ,hm⟩ := h.isCompact.exists_isLeast ⟨_,active_mode hw hg k hk⟩
  let j : Fin J := ⟨0,hJ⟩
  obtain ⟨D,hD,he⟩ := fast_bound m hκ (ht j) hδ.1
  apply hu
  refine ⟨D * hi j,?_⟩
  rintro _ ⟨_,V,⟨hv,_,_,hg',_⟩,rfl⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (hg' j).2 hD.le)
  rw [warming_sum,sensitivity_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : V.amplitude l = 0
  · simp [hl]
  rw [mul_left_comm D, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (he _ (hm (active_mode hv hg' l hl))) (sq_nonneg _)

lemma basis_rates (_hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j)
    (hi' : Function.Injective t) (U : Set ℝ) (hp : ∀ r ∈ U, 0 < r) (hu : U.Infinite)
    (m : ℕ) :
    ∃ B : Module.Basis (Fin J) ℝ (Fin J → ℝ), ∀ i, B i ∈ col m κ t '' U := by
  apply basis_in_set
  by_contra h
  obtain ⟨L,hL,hl⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨d,hd,hc⟩ := hu.exists_subset_card_eq J
  exact (col_zeros (m := m) hκ t ht hi' L hL d fun x hx =>
    ⟨hp x (hd hx), hl (Submodule.subset_span ⟨x,hd hx,rfl⟩)⟩).ne hc

lemma necessary_interior (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j)
    (hi' : Function.Injective t) (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    InteriorFit m κ t lo hi := by
  obtain ⟨B,hB⟩ := basis_rates hJ hκ ht hi' _ (fun _ h => h.1)
    (infinitely_active hJ hκ ht hu) m
  choose r hr he using hB
  have hr' (i) := (hr i).2
  choose a ha y hy hz using hr'
  have hv (i) : B i ∈ rays m κ t := Set.mem_insert_of_mem _ ⟨_,(hr i).1.le,he i⟩
  let w := (J:ℝ)⁻¹
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  have hw : 0 < w := inv_pos.mpr hj
  have hn : (rays m κ t).Nonempty := ⟨_,Set.mem_insert _ _⟩
  have hY : ∑ i, w • y i ∈ mixtures (rays m κ t) := by
    apply mixtures_total hn
    intro i _
    exact mixtures_smul hw.le (by rw [← cone_mixtures]; exact hy i)
  have h := basis_interior B hn hv
    (fun i => w*a i) (fun i => mul_pos hw (ha i)) hY
  rw [← cone_mixtures] at h
  refine ⟨_,?_,h⟩
  have hw' : ∑ _i : Fin J, w = 1 := by simp [w,hj.ne']
  have hx := (convex_Icc lo hi).sum_mem (fun i _ => hw.le) hw' (fun i _ => hz i)
  simp only [smul_add, smul_smul, he, Finset.sum_add_distrib] at hx
  exact hx

lemma needed_conditions (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C)
    (ht : ∀ j, 0 < t j) (hdist : Function.Injective t) (hs : ∀ i, 0 < s i)
    (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    InteriorFit m κ t lo hi ∧ 1 ≤ A ∧
      (∀ i, κ * (s i) ^ m ≤ A * q i) ∧
      ∃ β : ℝ, IsGreatest (zeroWeights m κ t lo hi) β ∧
        1 ≤ A ^ 2 * C * β := by
  have hI := necessary_interior hJ hκ ht hdist hu
  obtain ⟨hA,hq⟩ := necessary_storage hJ hκ ht hs hu
  obtain ⟨β,_,hb⟩ := greatest_weight hJ hκ ht hI
  have h := hb.2 (necessary_weight hJ hκ hC hA ht hu)
  have ha : 0 < A := by linarith
  have hp : 0 < A^2*C := by positivity
  exact ⟨hI,hA,hq,β,hb,by simpa only [mul_inv_cancel₀ hp.ne'] using mul_le_mul_of_nonneg_left h hp.le⟩

/-! ## Derivative zeros and the comparison at rate zero -/

lemma peak_zero (f g : ℝ → ℝ) (hc : Continuous f)
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x)
    {a b u : ℝ} (ha : 0 ≤ a) (hu : a < u) (hub : u < b)
    (h₁ : f a ≤ f u) (h₂ : f b ≤ f u) : ∃ x ∈ Set.Ioo a b, g x = 0 := by
  obtain ⟨x,⟨hx,hx'⟩,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hu.trans hub).le) hc.continuousOn
  rcases le_or_gt (f x) (f u) with h|h
  · have hu' : IsMaxOn f (Set.Icc a b) u := fun _ hy => (hm hy).trans h
    exact ⟨u,⟨hu,hub⟩,(hu'.isLocalMax (Icc_mem_nhds hu hub)).hasDerivAt_eq_zero
      (hd u (ha.trans_lt hu))⟩
  have hax := hx.lt_of_ne (fun e => (h₁.trans_lt h).ne (congrArg f e))
  have hxb := hx'.lt_of_ne (fun e => (h₂.trans_lt h).ne (congrArg f e.symm))
  exact ⟨x,⟨hax,hxb⟩,(hm.isLocalMax (Icc_mem_nhds hax hxb)).hasDerivAt_eq_zero
    (hd x (ha.trans_lt hax))⟩

lemma tail_zero (f g : ℝ → ℝ) (hc : Continuous f)
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x) (hl : Tendsto f atTop (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a) (hz : f a = 0) : ∃ x, a < x ∧ g x = 0 := by
  by_cases he : ∃ u, a < u ∧ f u ≠ 0
  · obtain ⟨u,hu,hne⟩ := he
    rcases hne.lt_or_gt with h|h
    · obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop u).and (hl.eventually_const_lt h)).exists
      obtain ⟨x,hx,hg⟩ := peak_zero (-f) (-g) hc.neg (fun x hp => (hd x hp).neg)
        ha hu hb (neg_le_neg (h.le.trans_eq hz.symm)) (neg_le_neg hb'.le)
      exact ⟨x,hx.1,neg_eq_zero.mp hg⟩
    · obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop u).and (hl.eventually_lt_const h)).exists
      obtain ⟨x,hx,hg⟩ := peak_zero f g hc hd ha hu hb (hz.trans_le h.le) hb'.le
      exact ⟨x,hx.1,hg⟩
  push Not at he
  obtain ⟨b,hb⟩ := exists_gt a
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_zero hb hc.continuousOn (hz.trans (he b hb).symm)
    (fun x h => hd x (ha.trans_lt h.1))
  exact ⟨x,hx.1,hg⟩

lemma rolle_extra (f g : ℝ → ℝ) (hc : Continuous f)
    (hd : ∀ x, 0 < x → HasDerivAt f (g x) x) (hl : Tendsto f atTop (𝓝 0))
    {u : ℝ} (hu : 0 < u) (hp : 0 < f u) (h0 : f 0 ≤ f u)
    (s : Finset ℝ) (hs : ∀ x ∈ s, u < x ∧ f x = 0) :
    ∃ d : Finset ℝ, d.card = s.card+1 ∧ ∀ x ∈ d, 0 < x ∧ g x = 0 := by
  by_cases hn : s.Nonempty
  · let a := s.min' hn
    let b := s.max' hn
    have ha : a ∈ s := s.min'_mem hn
    have hb : b ∈ s := s.max'_mem hn
    obtain ⟨x,⟨hx,hxa⟩,hg⟩ := peak_zero f g hc hd le_rfl hu (hs a ha).1 h0
      ((hs a ha).2.trans_le hp.le)
    obtain ⟨y,hy,hgy⟩ := tail_zero f g hc hd hl (hu.trans (hs b hb).1).le (hs b hb).2
    have hap := hu.trans (hs a ha).1
    obtain ⟨d,hD,hd',hm⟩ := rolle_family f g a (fun t ht => hd t (hap.trans_le ht))
      (hs a ha).2 (s.erase a) (by
        intro t ht
        obtain ⟨h,h'⟩ := Finset.mem_erase.mp ht
        exact ⟨lt_of_le_of_ne (s.min'_le _ h') (Ne.symm h),(hs t h').2⟩)
    have hxn : x ∉ d := fun h => hxa.not_ge (hd' x h).1.le
    have hyn : y ∉ insert x d := by
      intro h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hy.not_ge (hxa.le.trans (s.le_max' _ ha))
      obtain ⟨t,ht,hyt⟩ := hm _ h
      exact (hy.trans hyt).not_ge (s.le_max' _ (Finset.mem_of_mem_erase ht))
    refine ⟨insert y (insert x d),?_,?_⟩
    · rw [Finset.card_insert_of_notMem hyn,Finset.card_insert_of_notMem hxn,hD,
        Finset.card_erase_of_mem ha]
      have := Finset.card_pos.mpr hn
      omega
    · simp only [Finset.forall_mem_insert]
      exact And.intro ⟨hu.trans ((hs b hb).1.trans hy), hgy⟩
        ⟨⟨hx,hg⟩,fun t ht => ⟨hap.trans (hd' t ht).1,(hd' t ht).2⟩⟩
  · obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop u).and (hl.eventually_lt_const hp)).exists
    obtain ⟨x,hx,hg⟩ := peak_zero f g hc hd le_rfl hu hb h0 hb'.le
    exact ⟨{x},by simp [Finset.not_nonempty_iff_eq_empty.mp hn],by simp [hx.1,hg]⟩

def scaledD : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, κ,t,x => κ*t*Real.exp (-(t*x))
  | m+1, κ,t,x => ((m:ℝ)+1)*t*scaled m κ t x

def slopeNum (m : ℕ) (κ t x : ℝ) := x*scaledD m κ t x - ((m:ℝ)+1)*scaled m κ t x

lemma scaled_deriv (m : ℕ) (κ t x : ℝ) :
    HasDerivAt (scaled m κ t) (scaledD m κ t x) x := by
  cases m
  · exact scaled_deriv_zero _ _ _
  · exact scaled_deriv_succ _ _ _ _

lemma slope_zero (m : ℕ) (κ t : ℝ) : slopeNum m κ t 0 = 0 := by
  simp [slopeNum,scaled]

lemma slope_deriv (m : ℕ) (κ t x : ℝ) :
    HasDerivAt (slopeNum (m+1) κ t) (((m:ℝ)+1)*t*slopeNum m κ t x) x := by
  have he : HasDerivAt (scaledD (m+1) κ t) (((m:ℝ)+1)*t*scaledD m κ t x) x := by
    change HasDerivAt (fun y => ((m:ℝ)+1)*t*scaled m κ t y) _ _
    exact (scaled_deriv m κ t x).const_mul _
  unfold slopeNum
  convert ((hasDerivAt_id' x).mul he).sub ((scaled_deriv (m+1) κ t x).const_mul
    (((m+1:ℕ):ℝ)+1)) using 1
  simp only [scaledD, Nat.cast_add, Nat.cast_one]
  ring

lemma slope_base_deriv (κ t x : ℝ) :
    HasDerivAt (slopeNum 0 κ t) (-x * (κ*t^2*Real.exp (-(t*x)))) x := by
  have he : HasDerivAt (scaledD 0 κ t) (κ*t*(Real.exp (-(t*x)) * (-t))) x := by
    change HasDerivAt (fun y => κ*t*Real.exp (-(t*y))) _ _
    simpa only [Pi.neg_apply,mul_one] using
      ((((hasDerivAt_id' x).const_mul t).neg).exp.const_mul (κ*t))
  unfold slopeNum
  convert ((hasDerivAt_id' x).mul he).sub ((scaled_deriv 0 κ t x).const_mul
    (((0:ℕ):ℝ)+1)) using 1
  simp only [scaledD,Nat.cast_zero]
  ring

lemma response_rate_deriv (m : ℕ) (κ t : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r => response m κ r t) (slopeNum m κ t x / x^(m+2)) x := by
  have hd := (scaled_deriv m κ t x).div ((hasDerivAt_id' x).pow (m+1))
    (by simpa using pow_ne_zero (m+1) hx.ne')
  have hh : (fun r => response m κ r t) =ᶠ[𝓝 x]
      (fun r => scaled m κ t r / r^(m+1)) := by
    filter_upwards [lt_mem_nhds hx] with r hr
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_of_gt hr))).symm
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  convert hd using 1
  simp only [slopeNum, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
  rw [pow_succ x (m+1), pow_succ x m]
  field_simp


lemma slope_limit (κ t : ℝ) (ht : 0 < t) :
    Tendsto (slopeNum 0 κ t) atTop (𝓝 (-κ)) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop ht)
  have he : slopeNum 0 κ t = fun x => κ * ((t*x)^1 * Real.exp (-(t*x))) -
      κ * (1-Real.exp (-(x*t))) := by
    funext x
    simp only [slopeNum,scaledD,scaled_zero,Nat.cast_zero,mul_comm x t]
    ring
  rw [he]
  simpa [Function.comp_def] using (h.const_mul κ).sub (((exp_fast ht).const_sub 1).const_mul κ)

lemma slope_count {J : ℕ} {κ : ℝ} (hκ : 0 < κ) (t : Fin J → ℝ)
    (ht : ∀ j, 0 < t j) (hi : Function.Injective t) (s : Finset (Fin J)) (hs : s.Nonempty)
    (m : ℕ) (b : Fin J → ℝ) (hb : ∀ i ∈ s, b i ≠ 0)
    (d : Finset ℝ) (hd : ∀ x ∈ d, 0 < x ∧ (∑ i ∈ s, b i * slopeNum m κ (t i) x) = 0) :
    d.card + (if (∑ i ∈ s, b i * (κ * t i ^ m)) = 0 then 1 else 0) < s.card := by
  induction m generalizing b d with
  | zero =>
    let c := fun i => b i * (κ * t i ^ 2)
    let f := fun x => ∑ i ∈ s, b i * slopeNum 0 κ (t i) x
    let g := fun x => -x * ∑ i ∈ s, c i * Real.exp (-(t i*x))
    have hc (i) (h : i ∈ s) : c i ≠ 0 :=
      mul_ne_zero (hb i h) (mul_pos hκ (pow_pos (ht i) 2)).ne'
    have hf (x) : HasDerivAt f (g x) x := by
      unfold f g
      rw [Finset.mul_sum]
      apply HasDerivAt.fun_sum
      intro i _
      convert (slope_base_deriv κ (t i) x).const_mul (b i) using 1
      unfold c
      ring
    have hz : f 0 = 0 := by simp [f,slope_zero]
    obtain ⟨D,hD,hg,hm⟩ := rolle_family f g 0 (fun x _ => hf x) hz d hd
    have bound (T : Finset ℝ) (hT : ∀ x ∈ T, 0 < x ∧ g x = 0) : T.card < s.card :=
      exp_zeros t hi s hs c hc T fun x hx =>
        (mul_eq_zero.mp (hT x hx).2).resolve_left (neg_ne_zero.mpr (hT x hx).1.ne')
    split_ifs with h
    · have hl : Tendsto f atTop (𝓝 0) := by
        have e := tendsto_finsetSum s (fun i _ => (slope_limit κ (t i) (ht i)).const_mul (b i))
        simp only [pow_zero,mul_one] at h
        simpa only [mul_neg,Finset.sum_neg_distrib,h,neg_zero,f] using e
      let a := (insert 0 d).max' ⟨0,Finset.mem_insert_self _ _⟩
      have ha : 0 ≤ a := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      have he : f a = 0 := by
        rcases Finset.mem_insert.mp (show a ∈ insert 0 d from Finset.max'_mem _ _) with h|h
        · rwa [h]
        exact (hd _ h).2
      obtain ⟨x,hx,hgx⟩ := tail_zero f g (continuous_iff_continuousAt.mpr
        (fun x => (hf x).continuousAt)) (fun x _ => hf x) hl ha he
      have hx' : x ∉ D := by
        intro h'
        obtain ⟨y,hy,hxy⟩ := hm x h'
        exact (hx.trans hxy).not_ge (Finset.le_max' _ _ (Finset.mem_insert_of_mem hy))
      have he' := bound (insert x D) (by
        simp only [Finset.forall_mem_insert]
        exact ⟨⟨ha.trans_lt hx,hgx⟩,hg⟩)
      rwa [Finset.card_insert_of_notMem hx',hD] at he'
    · simpa [hD] using bound D hg
  | succ m ih =>
    let c := fun i => b i * (((m:ℝ)+1) * t i)
    have hc (i) (h : i ∈ s) : c i ≠ 0 :=
      mul_ne_zero (hb i h) (mul_pos (by positivity) (ht i)).ne'
    have hf (x) : HasDerivAt (fun r => ∑ i ∈ s, b i * slopeNum (m+1) κ (t i) r)
        (∑ i ∈ s, c i * slopeNum m κ (t i) x) x := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa only [c, mul_assoc] using (slope_deriv m κ (t i) x).const_mul (b i)
    obtain ⟨D,hD,hz,_⟩ := rolle_family _ _ 0 (fun x _ => hf x) (by simp [slope_zero]) d hd
    have e : ∑ i ∈ s, c i * (κ * t i ^ m) =
        ((m:ℝ)+1) * ∑ i ∈ s, b i * (κ * t i ^ (m+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold c
      ring
    have h := ih c hc D hz
    simpa only [e,hD,mul_eq_zero,show (m:ℝ)+1 ≠ 0 by positivity,false_or] using h

lemma endpoint_comparison {J m : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (t : Fin J → ℝ)
    (ht : ∀ j, 0 < t j) (hi : Function.Injective t) (hδ : 0 < δ)
    (s : Finset (Fin J)) (hs : s.Nonempty) (b : Fin J → ℝ) (hb : ∀ i ∈ s, b i ≠ 0)
    (d : Finset ℝ) (hd : ∀ x ∈ d, δ < x ∧ (∑ i ∈ s, b i * response m κ x (t i)) = 0)
    (hp : 0 < ∑ i ∈ s, b i * response m κ δ (t i))
    (hcard : s.card ≤ d.card + (if (∑ i ∈ s, b i * (κ * t i^m)) = 0 then 1 else 0) + 1) :
    (∑ i ∈ s, b i * response m κ δ (t i)) < ∑ i ∈ s, b i * response m κ 0 (t i) := by
  let f := fun x => ∑ i ∈ s, b i * response m κ x (t i)
  let g := fun x => (∑ i ∈ s, b i * slopeNum m κ (t i) x) / x^(m+2)
  have hc : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (response_cont m κ (t i))
  have hf (x) (hx : 0 < x) : HasDerivAt f (g x) x := by
    unfold f g
    rw [Finset.sum_div]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [mul_div_assoc] using (response_rate_deriv m κ (t i) hx).const_mul (b i)
  have hl : Tendsto f atTop (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun i _ =>
      ((response_limits m κ (ht i)).2.const_mul (b i)))
  by_contra! h
  obtain ⟨D,hD,hg⟩ := rolle_extra f g hc hf hl hδ hp h d hd
  have hz := slope_count hκ t ht hi s hs m b hb D (fun x hx =>
    ⟨(hg x hx).1, (div_eq_zero_iff.mp (hg x hx).2).resolve_right
      (pow_ne_zero _ (hg x hx).1.ne')⟩)
  omega

/-! ## Reduction of separating functionals to finitely many active constraints -/

lemma annihilate_list {ι : Type} [Fintype ι] (v : ι → Fin J → ℝ) (z w : Fin J → ℝ)
    (h : Fintype.card ι + 1 < J) :
    ∃ f : (Fin J → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ f z = 0 ∧ 0 ≤ f w ∧ ∀ i, f (v i) = 0 := by
  let V : Option ι → Fin J → ℝ := fun i => i.elim z v
  have hne : Submodule.span ℝ (Set.range V) ≠ ⊤ := by
    intro he
    have hc : Module.finrank ℝ (Submodule.span ℝ (Set.range V)) ≤ Fintype.card (Option ι) :=
      finrank_range_le_card V
    rw [he] at hc
    simp at hc
    omega
  obtain ⟨f,hf,he⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  have hv (i) : f (V i) = 0 := he (Submodule.subset_span (Set.mem_range_self i))
  rcases le_total 0 (f w) with h|h
  · exact ⟨f,hf,hv none,h,fun i => hv (some i)⟩
  · exact ⟨-f,neg_ne_zero.mpr hf,by change -f (V none) = 0; rw [hv,neg_zero],
      neg_nonneg.mpr h,fun i => by change -f (V (some i)) = 0; rw [hv,neg_zero]⟩

lemma sparse_dual {ι : Type} [Fintype ι] (v : ι → Fin J → ℝ) (z w : Fin J → ℝ)
    (hp : ∀ f : (Fin J → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 → (∀ i, 0 ≤ f (v i)) → 0 < f z)
    (b : (Fin J → ℝ) →ₗ[ℝ] ℝ) (hb : b ≠ 0) (hv : ∀ i, 0 ≤ b (v i)) (hw : b z ≤ b w) :
    ∃ f : (Fin J → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ i, 0 ≤ f (v i)) ∧ f z ≤ f w ∧
      J ≤ (Finset.univ.filter fun i => f (v i) = 0).card + 1 := by
  classical
  let P := fun f : (Fin J → ℝ) →ₗ[ℝ] ℝ => f ≠ 0 ∧ (∀ i, 0 ≤ f (v i)) ∧ f z ≤ f w
  let S := fun f : (Fin J → ℝ) →ₗ[ℝ] ℝ => Finset.univ.filter fun i => f (v i) ≠ 0
  have hex : ∃ n, ∃ f, P f ∧ (S f).card = n := ⟨_,b,⟨hb,hv,hw⟩,rfl⟩
  obtain ⟨f,⟨hf,hv',hw'⟩,he⟩ := Nat.find_spec hex
  refine ⟨f,hf,hv',hw',?_⟩
  by_contra! h
  let T := Finset.univ.filter fun i => f (v i) = 0
  obtain ⟨g,hg,hgz,hgw,ht⟩ := annihilate_list (fun i : T => v i.val) z w (by rw [Fintype.card_coe]; exact h)
  have he' (i) (hi : f (v i) = 0) : g (v i) = 0 := ht ⟨i,by simp [T,hi]⟩
  have hn : (Finset.univ.filter fun i => g (v i) < 0).Nonempty := by
    by_contra h'
    have hpos := hp g hg (fun i => le_of_not_gt (fun hi => h' ⟨i,by simp [hi]⟩))
    exact hpos.ne hgz.symm
  obtain ⟨k,hk,hm⟩ := Finset.exists_min_image _ (fun i => f (v i) / -g (v i)) hn
  have hkg := (Finset.mem_filter.mp hk).2
  let a := f (v k) / -g (v k)
  have ha : 0 ≤ a := div_nonneg (hv' k) (neg_nonneg.mpr hkg.le)
  let u := f + a • g
  have hu (x) : u x = f x + a * g x := rfl
  have huz : u z = f z := by rw [hu,hgz,mul_zero,add_zero]
  have hpu : P u := by
    refine ⟨fun h0 => (hp f hf hv').ne (by rw [← huz,h0]; rfl),?_,?_⟩
    · intro i
      rw [hu]
      rcases lt_or_ge (g (v i)) 0 with h'|h'
      · have hh : a ≤ f (v i) / -g (v i) := hm i (by simp [h'])
        linarith [(le_div_iff₀ (neg_pos.mpr h')).mp hh]
      · exact add_nonneg (hv' i) (mul_nonneg ha h')
    · rw [huz,hu]
      exact hw'.trans (le_add_of_nonneg_right (mul_nonneg ha hgw))
  have hsub : S u ⊂ S f := by
    simp only [Finset.ssubset_def]
    constructor
    · intro i hi
      have hfi : f (v i) ≠ 0 := by
        intro h0
        exact (Finset.mem_filter.mp hi).2 (by rw [hu,h0,he' _ h0,mul_zero,add_zero])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfi⟩
    · intro h'
      have hfk : f (v k) ≠ 0 := fun h0 => hkg.ne (he' _ h0)
      have hk' := (Finset.mem_filter.mp (h' (show k ∈ S f by simp [S,hfk]))).2
      apply hk'
      rw [hu]
      have heq : a * -g (v k) = f (v k) := div_mul_cancel₀ _ (neg_pos.mpr hkg).ne'
      linarith
  exact (Finset.card_lt_card hsub).not_ge (he.trans_le (Nat.find_min' hex ⟨u,hpu,rfl⟩))

def tip (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) (r : ℝ) :=
  if r = 0 then fast m κ t else col m κ t r

def signs (b : (Fin J → ℝ) →ₗ[ℝ] ℝ) (i : Fin J) :=
  if 0 ≤ b (Pi.basisFun ℝ (Fin J) i) then Pi.basisFun ℝ (Fin J) i
  else -Pi.basisFun ℝ (Fin J) i

def vertex (b : (Fin J → ℝ) →ₗ[ℝ] ℝ) (lo hi : Fin J → ℝ) (i : Fin J) :=
  if 0 ≤ b (Pi.basisFun ℝ (Fin J) i) then hi i else lo i

lemma vertex_mem (b : (Fin J → ℝ) →ₗ[ℝ] ℝ) {lo hi : Fin J → ℝ} (h : lo ≤ hi) :
    vertex b lo hi ∈ Set.Icc lo hi := by
  constructor <;> intro i <;> unfold vertex <;> split <;> first | exact le_rfl | exact h i

lemma sign_pos (b : (Fin J → ℝ) →ₗ[ℝ] ℝ) (i : Fin J) : 0 ≤ b (signs b i) := by
  unfold signs
  split
  · assumption
  · rw [map_neg]; exact neg_nonneg.mpr (le_of_not_ge ‹_›)

lemma sign_bound (b f : (Fin J → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ i, 0 ≤ f (signs b i))
    {lo hi y : Fin J → ℝ} (hy : y ∈ Set.Icc lo hi) :
    f y ≤ f (vertex b lo hi) := by
  rw [functional_sum, functional_sum f (vertex b lo hi)]
  apply Finset.sum_le_sum
  intro i _
  have h := hf i
  unfold signs at h
  unfold vertex
  split
  · rw [ite_eq_left (by assumption)] at h
    exact mul_le_mul_of_nonneg_left (hy.2 i) h
  · rw [ite_eq_right (by assumption),map_neg] at h
    exact mul_le_mul_of_nonpos_left (hy.1 i) (neg_nonneg.mp h)

lemma sign_count (b f : (Fin J → ℝ) →ₗ[ℝ] ℝ) (D : Finset ℝ)
    (v : ℝ → Fin J → ℝ) (h0 : 0 ∈ D)
    (h : J ≤ (Finset.univ.filter fun i => f (Sum.elim (signs b) (fun x : D => v x) i) = 0).card + 1) :
    (Finset.univ.filter fun i => f (Pi.basisFun ℝ (Fin J) i) ≠ 0).card ≤
      ((D.erase 0).filter fun r => f (v r) = 0).card + (if f (v 0) = 0 then 1 else 0) + 1 := by
  classical
  have he (i) : f (signs b i) = 0 ↔ f (Pi.basisFun ℝ (Fin J) i) = 0 := by
    unfold signs
    split <;> simp
  rw [Finset.card_filter, Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, he] at h
  have e := Finset.sum_subtype D (p := fun r => r ∈ D) (F := inferInstanceAs (Fintype ↥D)) (fun _ => Iff.rfl)
    (fun r => if f (v r) = 0 then 1 else 0 : ℝ → ℕ)
  change J ≤ ((∑ i, if f (Pi.basisFun ℝ (Fin J) i) = 0 then 1 else 0) +
    ∑ a : D, if f (v a) = 0 then 1 else 0) + 1 at h
  erw [← e, ← Finset.add_sum_erase D _ h0, ← Finset.card_filter, ← Finset.card_filter] at h
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => f (Pi.basisFun ℝ (Fin J) i) = 0)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  simp only [ne_eq] at *
  omega

lemma dual_endpoint {m : ℕ} {κ δ : ℝ} {t : Fin J → ℝ}
    (hκ : 0 < κ) (ht : ∀ j, 0 < t j) (hi : Function.Injective t) (hδ : 0 < δ)
    (D : Finset ℝ) (h0 : 0 ∈ D) (hD : ∀ r ∈ D, r ≠ 0 → δ < r)
    (b f : (Fin J → ℝ) →ₗ[ℝ] ℝ)
    (h : J ≤ (Finset.univ.filter fun i =>
      f (Sum.elim (signs b) (fun x : D => tip m κ t x) i) = 0).card + 1)
    (hp : 0 < f (col m κ t δ)) :
    f (col m κ t δ) < f (col m κ t 0) := by
  let a := fun i => f (Pi.basisFun ℝ (Fin J) i)
  let s := Finset.univ.filter fun i => a i ≠ 0
  have e (x : Fin J → ℝ) : (∑ i ∈ s, a i * x i) = f x := by
    unfold s
    rw [Finset.sum_filter_of_ne (by intro i _ h' hz; simp [hz] at h'),functional_sum f x]
  have ec (r) : (∑ i ∈ s, a i * response m κ r (t i)) = f (col m κ t r) := e _
  have ef : (∑ i ∈ s, a i * (κ*t i^m)) = f (tip m κ t 0) := by
    simpa only [tip,fast,ite_true] using e (fast m κ t)
  have hn : s.Nonempty := by
    by_contra h'
    rw [← ec, Finset.not_nonempty_iff_eq_empty.mp h', Finset.sum_empty] at hp
    exact lt_irrefl _ hp
  let d := (D.erase 0).filter fun r => f (tip m κ t r) = 0
  rw [← ec, ← ec]
  apply endpoint_comparison hκ t ht hi hδ s hn a (fun i hi => (Finset.mem_filter.mp hi).2) d
  · intro x hx
    obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx0,hxD⟩ := Finset.mem_erase.mp hmem
    rw [ec]
    exact ⟨hD x hxD hx0,by simpa [tip,hx0] using he⟩
  · rwa [ec]
  · rw [ef]
    exact sign_count b f D (tip m κ t) h0 h

/-! ## Moving the reserved weight to a positive rate -/

lemma mix_positive (V : Set (Fin J → ℝ)) (f : (Fin J → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ v ∈ V, 0 ≤ f v) {x} (hx : x ∈ mixtures V) : 0 ≤ f x := by
  obtain ⟨v,w,hv,hw,rfl⟩ := hx
  rw [map_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (hw i) (hf _ (hv i))

lemma mix_strict (V : Set (Fin J → ℝ)) (f : (Fin J → ℝ) →ₗ[ℝ] ℝ)
    (hn : f ≠ 0) (hf : ∀ v ∈ V, 0 ≤ f v) {x} (hx : x ∈ interior (mixtures V)) :
    0 < f x := by
  obtain ⟨y,hy⟩ : ∃ y, 0 < f y := by
    by_contra! he
    exact hn (LinearMap.ext fun z => le_antisymm (he z) (by
      have := he (-z)
      rw [map_neg] at this
      exact neg_nonpos.mp this))
  obtain ⟨a,ha,h⟩ := interior_sub_weight hx y
  have hh := mix_positive _ _ hf h
  rw [map_sub,map_smul,smul_eq_mul] at hh
  exact (mul_pos ha hy).trans_le (sub_nonneg.mp hh)

lemma mix_inside_add (h : V.Nonempty) (hx : x ∈ interior (mixtures V))
    (hy : y ∈ mixtures V) : x+y ∈ interior (mixtures V) := by
  have hc : Continuous (fun z => z - y) := continuous_id.sub continuous_const
  refine interior_maximal (t := (fun z => z-y) ⁻¹' interior (mixtures V))
    ?_ (isOpen_interior.preimage hc) (by simpa using hx)
  intro z hz
  simpa using mixtures_add h (interior_subset (show z-y ∈ interior _ from hz)) hy

lemma mix_separate (V : Set (Fin J → ℝ)) (hn : V.Nonempty)
    (lo hi w : Fin J → ℝ) (hbox : lo ≤ hi)
    (y : Fin J → ℝ) (hy : y ∈ interior (mixtures V))
    (h : ¬∃ x ∈ interior (mixtures V), w+x ∈ Set.Icc lo hi) :
    ∃ f : (Fin J → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 ∧ (∀ v ∈ V, 0 ≤ f v) ∧
      ∀ z ∈ Set.Icc lo hi, f z ≤ f w := by
  have hc : Convex ℝ (mixtures V) := fun _ hx _ hy _ _ ha hb _ =>
    mixtures_add hn (mixtures_smul ha hx) (mixtures_smul hb hy)
  have hd : Disjoint (interior (mixtures V)) (Set.Icc (lo-w) (hi-w)) := by
    rw [Set.disjoint_left]
    exact fun x hx he => h ⟨x,hx,by
      rw [add_comm]
      exact ⟨sub_le_iff_le_add.mp he.1,le_sub_iff_add_le.mp he.2⟩⟩
  obtain ⟨L,u,hl,hr⟩ := geometric_hahn_banach_open hc.interior isOpen_interior (convex_Icc _ _) hd
  let f := -L.toLinearMap
  have hm (x) (hx : x ∈ interior (mixtures V)) (z) (hz : z ∈ Set.Icc lo hi) :
      f z < f w + f x := by
    have h' := hr (z-w) ⟨(sub_le_sub_iff_right w).mpr hz.1,(sub_le_sub_iff_right w).mpr hz.2⟩
    rw [map_sub] at h'
    change -L z < -L w + -L x
    linarith [hl x hx]
  have hz : lo ∈ Set.Icc lo hi := ⟨le_rfl,hbox⟩
  refine ⟨f,?_,?_,?_⟩
  · intro hf
    have hh := hm y hy lo hz
    simp [hf] at hh
  · intro v hv
    by_contra! hv'
    have h' := hm (y+((f lo-f w-f y)/f v) • v) (mix_inside_add hn hy
      (mixtures_smul (div_nonneg_of_nonpos (by linarith [hm y hy lo hz]) hv'.le)
        (mixtures_single hv))) lo hz
    rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv'.ne] at h'
    linarith
  · intro z hz'
    have he (a : ℝ) (ha : 0 < a) : a • y ∈ interior (mixtures V) := by
      have hh : Continuous (fun x : Fin J → ℝ => a⁻¹ • x) := by fun_prop
      refine interior_maximal (t := (fun x => a⁻¹ • x) ⁻¹' interior (mixtures V))
        ?_ (isOpen_interior.preimage hh) (by simpa [smul_smul,ha.ne'] using hy)
      intro x hx
      simpa only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] using
        mixtures_smul ha.le (interior_subset (show a⁻¹ • x ∈ interior (mixtures V) from hx))
    have ht : Tendsto (fun a : ℝ => f w + a * f y) (𝓝[>] 0) (𝓝 (f w)) := by
      simpa using (show Continuous (fun a : ℝ => f w + a * f y) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0) |>.tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa using (hm _ (he a ha) z hz').le

lemma move_rate {m : ℕ} {κ δ d β : ℝ} {t lo hi : Fin J → ℝ}
    (hκ : 0 < κ) (ht : ∀ j, 0 < t j) (hi' : Function.Injective t) (hδ : 0 < δ)
    (D : Finset ℝ) (h0 : 0 ∈ D) (hD : ∀ r ∈ D, r ≠ 0 → δ < r)
    (hd : 0 < d) (hb : d ≤ β)
    (hbase : ∃ x ∈ mixtures (tip m κ t '' D), β • col m κ t 0 + x ∈ Set.Icc lo hi)
    (hinter : ∃ y ∈ Set.Icc lo hi, y ∈ interior (mixtures (tip m κ t '' D))) :
    ∃ x ∈ interior (mixtures (tip m κ t '' D)), d • col m κ t δ + x ∈ Set.Icc lo hi := by
  classical
  obtain ⟨x,hx,he⟩ := hbase
  obtain ⟨y,hy,hy'⟩ := hinter
  let V := tip m κ t '' (D : Set ℝ)
  have hn : V.Nonempty := ⟨_,0,h0,rfl⟩
  let w := d • col m κ t δ
  have hbox := hy.1.trans hy.2
  by_contra h
  obtain ⟨b,hb',hv,hw⟩ := mix_separate V hn lo hi w hbox y hy' h
  let z := vertex b lo hi
  let v := Sum.elim (signs b) (fun i : D => tip m κ t i)
  have hh (f : (Fin J → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ i, 0 ≤ f (v i)) : ∀ u ∈ V, 0 ≤ f u := by
    rintro _ ⟨r,hr,rfl⟩
    exact hf (.inr ⟨r,hr⟩)
  have hpos (f : (Fin J → ℝ) →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hp : ∀ i, 0 ≤ f (v i)) : 0 < f z :=
    (mix_strict V f hf (hh f hp) hy').trans_le (sign_bound b f (fun i => hp (.inl i)) hy)
  have hv' (i) : 0 ≤ b (v i) := by
    cases i with
    | inl j => exact sign_pos b j
    | inr r => exact hv _ ⟨r,r.property,rfl⟩
  obtain ⟨f,hf,hp,hl,hc⟩ := sparse_dual v z w hpos b hb' hv' (hw z (vertex_mem b hbox))
  unfold w at hl
  rw [map_smul,smul_eq_mul] at hl
  have hfd := pos_of_mul_pos_right ((hpos f hf hp).trans_le hl) hd.le
  have hf0 := dual_endpoint hκ ht hi' hδ D h0 hD b f hc hfd
  have hu := sign_bound b f (fun i => hp (.inl i)) he
  rw [map_add,map_smul,smul_eq_mul] at hu
  exact (mul_lt_mul_of_pos_left hf0 hd).not_ge
    ((mul_le_mul_of_nonneg_right hb (hfd.trans hf0).le).trans
      ((le_add_of_nonneg_right (mix_positive V f (hh f hp) hx)).trans (hu.trans hl)))

/-! ## Choosing a finite set of rates for the two records -/

lemma cone_split {m : ℕ} {κ : ℝ} {t x : Fin J → ℝ} (hx : x ∈ responseCone m κ t) :
    ∃ (D : Finset ℝ) (a : ℝ), (∀ r ∈ D, 0 ≤ r) ∧ 0 ∈ D ∧ 0 ≤ a ∧
      ∃ y ∈ mixtures (tip m κ t '' D), x = a • col m κ t 0 + y := by
  classical
  obtain ⟨d,r,w,hd,hr,he⟩ := hx
  let D := insert 0 (Finset.univ.image r)
  let V := tip m κ t '' (D : Set ℝ)
  have hf : fast m κ t ∈ V := ⟨0,Finset.mem_insert_self _ _,by simp [tip]⟩
  have hn := Set.nonempty_of_mem hf
  let a := fun i => if r i = 0 then w i else 0
  let u := fun i => if r i = 0 then 0 else w i
  let y := d • fast m κ t + ∑ i, u i • tip m κ t (r i)
  have hy : y ∈ mixtures V := by
    apply mixtures_add hn (mixtures_smul hd (mixtures_single hf))
    apply mixtures_total hn
    intro i _
    exact mixtures_smul (ite_nonneg le_rfl (hr i).2)
      (mixtures_single ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)),rfl⟩)
  refine ⟨D,∑ i, a i,?_,Finset.mem_insert_self _ _,
    Finset.sum_nonneg (fun i _ => ite_nonneg (hr i).2 le_rfl),y,hy,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · exact h.ge
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hr i).1
  · have e : x = d • fast m κ t + ∑ i, w i • col m κ t (r i) := by
      ext j; simpa [Finset.sum_apply,fast,col] using he j
    unfold y
    rw [e,add_left_comm,Finset.sum_smul,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : r i = 0 <;> simp [u,a,h,tip]

lemma extend_tips {m : ℕ} {κ : ℝ} {t : Fin J → ℝ} {D E : Finset ℝ}
    (h : D ⊆ E) (hn : 0 ∈ E) :
    mixtures (tip m κ t '' D) ⊆ mixtures (tip m κ t '' E) :=
  mixtures_mono ⟨_,0,hn,rfl⟩ (fun _ hx => mixtures_single (Set.image_mono h hx))

lemma interior_tips {m : ℕ} {κ : ℝ} {t x : Fin J → ℝ}
    (B : Module.Basis (Fin J) ℝ (Fin J → ℝ))
    (r : Fin J → ℝ) (hr : ∀ i, 0 < r i) (he : ∀ i, col m κ t (r i) = B i)
    (hx : x ∈ interior (responseCone m κ t)) :
    ∃ D : Finset ℝ, (∀ r ∈ D, 0 ≤ r) ∧ 0 ∈ D ∧
      x ∈ interior (mixtures (tip m κ t '' D)) := by
  classical
  obtain ⟨a,ha,hsub⟩ := interior_sub_weight hx (∑ i, B i)
  obtain ⟨D,b,hD,h0,hb,y,hy,heq⟩ := cone_split hsub
  let E := D ∪ Finset.univ.image r
  have hDE : D ⊆ E := Finset.subset_union_left
  have hE (z) (hz : z ∈ E) : 0 ≤ z := by
    rcases Finset.mem_union.mp hz with h|h
    · exact hD z h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hr i).le
  let V := tip m κ t '' (E : Set ℝ)
  have hn : V.Nonempty := ⟨_,0,hDE h0,rfl⟩
  have hv (i) : B i ∈ V :=
    ⟨r i,Finset.mem_union_right _ (Finset.mem_image_of_mem r (Finset.mem_univ i)),
      by simp [tip,(hr i).ne',he]⟩
  have hI : x - b • col m κ t 0 ∈ interior (mixtures V) := by
    have h' := basis_interior B hn hv (fun _ => a) (fun _ => ha) (extend_tips hDE (hDE h0) hy)
    rw [← Finset.smul_sum] at h'
    rw [show x - b • col m κ t 0 = a • (∑ i, B i) + y by
      linear_combination (norm := module) heq]
    exact h'
  have hc : Continuous (fun z => x - b • col m κ t z) := by
    have hcol : Continuous (col m κ t) := continuous_pi fun j => response_cont m κ (t j)
    fun_prop
  have ev : ∀ᶠ z in 𝓝[>] (0:ℝ), x - b • col m κ t z ∈ interior (mixtures V) :=
    hc.continuousWithinAt.tendsto.eventually (isOpen_interior.mem_nhds hI)
  obtain ⟨z,hz,hp⟩ := (ev.and (show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin)).exists
  have h0' : 0 ∈ insert z E := Finset.mem_insert_of_mem (hDE h0)
  refine ⟨insert z E,?_,h0',?_⟩
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl|h
    · exact hp.le
    · exact hE u h
  have hm : col m κ t z ∈ tip m κ t '' (insert z E : Finset ℝ) :=
    ⟨z,Finset.mem_insert_self _ _,by simp [tip,hp.ne']⟩
  have h' := mix_inside_add (Set.nonempty_of_mem hm)
    (interior_mono (extend_tips (Finset.subset_insert _ _) h0') hz)
    (mixtures_smul hb (mixtures_single hm))
  simpa using h'

lemma move_small {m : ℕ} {κ d : ℝ} {t lo hi : Fin J → ℝ}
    (hJ : 0 < J) (hκ : 0 < κ) (ht : ∀ j, 0 < t j) (hi' : Function.Injective t)
    (hI : InteriorFit m κ t lo hi) (hd : 0 < d)
    (hw : ∃ β ∈ zeroWeights m κ t lo hi, d ≤ β) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ M < d/δ ∧ ∃ D : Finset ℝ, 0 ∈ D ∧
      (∀ r ∈ D, r ≠ 0 → δ < r) ∧
      ∃ x ∈ interior (mixtures (tip m κ t '' D)), d • col m κ t δ + x ∈ Set.Icc lo hi := by
  classical
  obtain ⟨y,hy,hint⟩ := hI
  obtain ⟨B,hB⟩ := basis_rates hJ hκ ht hi' (Set.Ioi 0) (fun _ h => h) (Set.Ioi_infinite _) m
  choose r hr he using hB
  obtain ⟨E,hE,h0,hY⟩ := interior_tips B r hr he hint
  obtain ⟨β,⟨_,z,hz,hm⟩,hb⟩ := hw
  obtain ⟨F,a,hF,_,ha,x,hx,hz'⟩ := cone_split hm
  let D := E ∪ F
  have h0' : 0 ∈ D := Finset.mem_union_left _ h0
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ r ∈ D, r ≠ 0 → δ < r := by
    apply eventually_all_finite D.finite_toSet |>.mpr
    intro u hu
    by_cases hn : u = 0
    · exact Eventually.of_forall fun _ h => (h hn).elim
    have h : 0 < u := lt_of_le_of_ne (by
      rcases Finset.mem_union.mp hu with h|h
      · exact hE _ h
      · exact hF _ h) (Ne.symm hn)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with δ hδ
    exact fun _ => hδ
  have el : ∀ᶠ δ in 𝓝[>] (0:ℝ), M*δ < d :=
    (show Continuous (fun δ : ℝ => M*δ) by fun_prop).continuousWithinAt.tendsto.eventually_lt_const
      (by simpa using hd)
  obtain ⟨δ,hδ,he',hl⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (ev.and el)).exists
  refine ⟨δ,hδ,(lt_div_iff₀ hδ).mpr hl,D,h0',he',move_rate hκ ht hi' hδ D h0' he' hd
    (hb.trans (le_add_of_nonneg_right ha)) ?_ ?_⟩
  · refine ⟨x,extend_tips Finset.subset_union_right h0' hx,?_⟩
    change z - β • col m κ t 0 = _ at hz'
    rw [show (β+a) • col m κ t 0 + x = z by linear_combination (norm := module) -hz']
    exact hz
  · exact ⟨y,hy,interior_mono (extend_tips Finset.subset_union_left h0') hY⟩

/-! ## Orthogonal reflections near the identity -/

variable {n : ℕ}

def reflector (u : Fin n → ℝ) (i j : Fin n) :=
  (if i = j then (1:ℝ) else 0) - (2 / ∑ k, u k ^ 2) * u i * u j

lemma reflect_sum (u r : Fin n → ℝ) (i j : Fin n) :
    (∑ k, r k * reflector u i k * reflector u j k) =
    (if i = j then r i else 0) + (2 / ∑ k, u k ^ 2) * u i * u j *
      ((2 / ∑ k, u k ^ 2) * (∑ k, r k * u k ^ 2) - r i - r j) := by
  let c := 2 / ∑ k, u k ^ 2
  have h (k) : r k * reflector u i k * reflector u j k =
      (if i = k then if j = k then r k else 0 else 0) -
      (if i = k then c * u j * u k * r k else 0) -
      (if j = k then c * u i * u k * r k else 0) +
      c * u i * u j * c * (r k * u k ^ 2) := by
    unfold reflector c
    split_ifs <;> ring
  simp only [h,Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  by_cases he : i = j
  · subst j; simp only [ite_true]; unfold c; ring
  · simp only [ite_eq_right he, ite_eq_right (Ne.symm he)]
    unfold c
    ring

def flipSign (o k : Fin n) : ℝ := if k = o then -1 else 1

def direction (o : Fin n) (x : ℝ) (k : Fin n) : ℝ := if k = o then 1 else x

def turn (o : Fin n) (x : ℝ) (i j : Fin n) :=
  reflector (direction o x) i j * flipSign o j

lemma direction_sum (o : Fin n) (x : ℝ) : 0 < ∑ k, direction o x k ^ 2 :=
  Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨o,Finset.mem_univ _,by simp [direction]⟩

lemma turn_sum (o : Fin n) (x : ℝ) (r : Fin n → ℝ) (i j : Fin n) :
    (∑ k, r k * turn o x i k * turn o x j k) =
    ∑ k, r k * reflector (direction o x) i k * reflector (direction o x) j k := by
  apply Finset.sum_congr rfl
  intro k _
  unfold turn flipSign
  split <;> ring

lemma turn_orth (o : Fin n) (x : ℝ) :
    (∀ i j, (∑ k, turn o x i k * turn o x j k) = if i = j then 1 else 0) ∧
    (∀ i j, (∑ k, turn o x k i * turn o x k j) = if i = j then 1 else 0) := by
  let u := direction o x
  have h (i j) : (∑ k, reflector u i k * reflector u j k) =
      if i = j then 1 else 0 := by
    have e := reflect_sum u (fun _ => 1) i j
    have hn : (∑ k, u k ^ 2) ≠ 0 := (direction_sum o x).ne'
    simpa only [one_mul,div_mul_cancel₀ _ hn,show (2:ℝ)-1-1 = 0 by norm_num,
      mul_zero,add_zero] using e
  constructor
  · intro i j
    simpa only [one_mul] using (turn_sum o x (fun _ => 1) i j).trans
      (by simpa only [one_mul] using h i j)
  · intro i j
    have e (k) : turn o x k i * turn o x k j =
        (reflector u i k * reflector u j k) * (flipSign o i * flipSign o j) := by
      unfold turn reflector u
      simp only [eq_comm]
      ring
    simp_rw [e,← Finset.sum_mul,h]
    by_cases he : i = j
    · subst j; unfold flipSign; split_ifs <;> simp_all
    · simp [he]

lemma direction_zero (o : Fin n) (r : Fin n → ℝ) :
    (∑ k, r k * direction o 0 k ^ 2) = r o := by
  simp [direction,ite_pow]

lemma turn_zero (o i j : Fin n) : turn o 0 i j = if i = j then 1 else 0 := by
  have he : ∑ k, direction o 0 k ^ 2 = 1 := by simpa using direction_zero o (fun _ => 1)
  unfold turn reflector
  rw [he]
  by_cases hi : i = o <;> by_cases hj : j = o <;> subst_vars <;>
    simp_all [direction,flipSign,eq_comm]
  norm_num

lemma direction_cont (o i : Fin n) : Continuous (fun x => direction o x i) := by
  unfold direction
  split <;> fun_prop

lemma turn_cont (o i j : Fin n) : Continuous (fun x => turn o x i j) := by
  have hc := direction_cont o
  unfold turn reflector
  have hn (x : ℝ) := (direction_sum o x).ne'
  fun_prop

open Filter Topology

lemma turn_neg (o : Fin n) (r : Fin n → ℝ) (hr : ∀ i, i ≠ o → r o < r i) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → (∑ k, r k * turn o x i k * turn o x j k) < 0 := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  let f := fun x => (2 / ∑ k, direction o x k ^ 2) * (∑ k, r k * direction o x k ^ 2)
  have he : f 0 < r i + r j := by
    have h : ∑ k, direction o 0 k ^ 2 = 1 := by simpa using direction_zero o (fun _ => 1)
    unfold f
    rw [direction_zero,h,div_one]
    by_cases hi : i = o
    · subst i; linarith [hr j (Ne.symm hij)]
    by_cases hj : j = o
    · subst j; linarith [hr i hij]
    linarith [hr i hi,hr j hj]
  have hc : Continuous f := by
    have hd := direction_cont o
    have hn (x : ℝ) := (direction_sum o x).ne'
    unfold f
    fun_prop
  filter_upwards [self_mem_nhdsWithin, hc.continuousWithinAt.tendsto.eventually_lt_const he]
    with x hx h _
  have hp (k) : 0 < direction o x k := ite_pos zero_lt_one hx
  rw [turn_sum,reflect_sum,ite_eq_right hij,zero_add]
  apply mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (div_pos (by norm_num) (direction_sum o x)) (hp i)) (hp j))
  exact sub_neg.mpr (sub_lt_iff_lt_add'.mpr h)

/-! ## Stability of the physical constraints under a small rotation -/

lemma turn_modal (o : Fin n) (x : Fin n → ℝ) (i) : modal (turn o 0) x i = x i := by
  simp [modal,turn_zero]

lemma near_network {J K : ℕ} {m : ℕ} {κ C A S : ℝ}
    {t lo hi : Fin J → ℝ} {s q : Fin K → ℝ}
    (o f : Fin n) (p r : Fin n → ℝ)
    (hA : 1 ≤ A) (hS : 0 < S) (hr : ∀ k, 0 < r k) (hp : ∀ k, 0 < p k)
    (ho : ∀ i, i ≠ o → r o < r i)
    (hsum : ∑ k, p k ^ 2 / r k = S)
    (hcap : (∑ i, blend A S f (turn o 0) p r i ^ 2) < C)
    (hw : ∀ j, (∑ k, p k ^ 2 * response m κ (r k) (t j)) ∈ Set.Icc (lo j) (hi j))
    (hn : ∀ j, (∑ i, blend A S f (turn o 0) p r i *
      (p i * (κ * (s j)^m - r i * response m κ (r i) (s j)))) < q j) :
    ∃ W : Network n, (∀ i, 0 < W.area i) ∧
      (∀ i j, i ≠ j → W.loss i j < 0) ∧ Fits m κ C A t lo hi s q W ∧
      W.sensitivity = S := by
  let B := fun x => blend A S f (turn o x) p r
  let v := fun j i => p i * (κ*(s j)^m - r i * response m κ (r i) (s j))
  have hm (w : Fin n → ℝ) (i) : Continuous (fun x => modal (turn o x) w i) :=
    continuous_finsetSum _ fun k _ => (turn_cont o i k).mul continuous_const
  have ap : 0 < A := by linarith
  have hB (i) : ContinuousAt (fun x => B x i) 0 := by
    unfold B blend
    apply ContinuousAt.add ((hm _ _).continuousAt.div_const _)
    by_cases h : i = f
    · simp only [h, ite_true]
      exact continuousAt_const.div (hm _ _).continuousAt (by
        simpa only [turn_modal] using (hp f).ne')
    · simp only [ite_eq_right h]
      exact continuousAt_const
  have hbp (i) : 0 < B 0 i := by
    simp only [B, blend, turn_modal]
    apply add_pos_of_pos_of_nonneg (div_pos (div_pos (hp i) (hr i)) (mul_pos ap hS))
    exact ite_nonneg (div_nonneg (sub_nonneg.mpr ((div_le_iff₀ ap).mpr (by linarith)))
      (hp i).le) le_rfl
  have hc : ContinuousAt (fun x => ∑ i, B x i ^ 2) 0 :=
    tendsto_finsetSum _ fun i _ => (hB i).pow 2
  have hg : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, 0 < modal (turn o x) p i :=
    eventually_all.mpr fun i => (hm p i).continuousWithinAt.tendsto.eventually_const_lt
      (by simpa only [turn_modal] using hp i)
  have hb : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, 0 < B x i :=
    eventually_all.mpr fun i => (hB i).continuousWithinAt.tendsto.eventually_const_lt (hbp i)
  have hn' : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ j, (∑ i, B x i * modal (turn o x) (v j) i) < q j := by
    rw [eventually_all]
    intro j
    have he : ContinuousAt (fun x => ∑ i, B x i * modal (turn o x) (v j) i) 0 :=
      tendsto_finsetSum _ fun i _ => (hB i).mul (hm (v j) i).continuousAt
    exact he.continuousWithinAt.tendsto.eventually_lt_const (by simpa only [turn_modal] using hn j)
  obtain ⟨x,hx,gx,bx,cx,nx⟩ := ((turn_neg o r ho).and (hg.and (hb.and
    ((hc.continuousWithinAt.tendsto.eventually_lt_const hcap).and hn')))).exists
  exact make_network f (turn o x) p r hA hS hr hsum gx bx (turn_orth o x).1 (turn_orth o x).2
    hx cx hw (fun j => by simpa only [modal,v,mul_assoc] using nx j)

lemma blend_square {A S : ℝ} (hA : 0 < A) (o f : Fin n) (p r : Fin n → ℝ) (hr : ∀ i, 0 < r i) (hS : 0 < S)
    (hp : ∀ i, 0 < p i) :
    (∑ i, blend A S f (turn o 0) p r i ^ 2) =
      (∑ i, p i^2 / r i^2)/(A*S)^2 +
      (2*(1-1/A)/(A*S*r f) + (1-1/A)^2/p f^2) := by
  have e (i) : blend A S f (turn o 0) p r i ^ 2 =
      (p i^2 / r i^2)/(A*S)^2 +
      if i = f then 2*(1-1/A)/(A*S*r f) + (1-1/A)^2/p f^2 else 0 := by
    rw [blend,turn_modal,turn_modal]
    by_cases h : i = f
    · subst i
      simp only [ite_true,add_sq]
      have hf := hp f
      have hr' := hr f
      field_simp
      ring
    · simp only [ite_eq_right h,add_zero,div_pow]
  simp only [e,Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

lemma blend_flux {A S : ℝ} (hA : 0 < A) (o f : Fin n) (p r H : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (hS : 0 < S)
    (hsum : ∑ i, p i^2/r i = S) (F : ℝ) :
    (∑ i, blend A S f (turn o 0) p r i * (p i * (F-r i*H i))) =
      (F-(∑ i, p i^2 * H i)/S)/A + (1-1/A)*(F-r f*H f) := by
  have e (i) : blend A S f (turn o 0) p r i * (p i * (F-r i*H i)) =
      (p i^2/r i * F - p i^2*H i)/(A*S) +
      if i = f then (1-1/A)*(F-r f*H f) else 0 := by
    rw [blend,turn_modal,turn_modal,add_mul,div_mul_eq_mul_div]
    congr 1
    · congr 1
      have := hr i
      field_simp
    · by_cases h : i = f
      · subst i; simp only [ite_true,← mul_assoc,div_mul_cancel₀ _ (hp f).ne']
      · simp [h]
  simp only [e,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hsum,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  field_simp

def Witness {J K : ℕ} (m : ℕ) (κ C A : ℝ) (t lo hi : Fin J → ℝ)
    (s q : Fin K → ℝ) (B : ℝ) :=
  ∃ (n : ℕ) (W : Network n), n ≤ 2 * J + 2 ∧
    (∀ i, 0 < W.area i) ∧ (∀ i j, i ≠ j → W.loss i j < 0) ∧
    Fits m κ C A t lo hi s q W ∧ B < W.sensitivity

lemma spectral_witness {ι : Type} [Fintype ι] {J K m : ℕ} {κ C A S B : ℝ}
    {t lo hi : Fin J → ℝ} {s q : Fin K → ℝ}
    (o f : ι) (a r : ι → ℝ)
    (hsize : Fintype.card ι ≤ 2*J+2)
    (hA : 1 ≤ A) (hS : 0 < S) (hB : B < S) (hr : ∀ k, 0 < r k) (ha : ∀ k, 0 < a k)
    (ho : ∀ i, i ≠ o → r o < r i)
    (hsum : ∑ k, a k / r k = S)
    (hcap : (∑ i, a i / r i^2)/(A*S)^2 +
      (2*(1-1/A)/(A*S*r f) + (1-1/A)^2/a f) < C)
    (hw : ∀ j, (∑ k, a k * response m κ (r k) (t j)) ∈ Set.Icc (lo j) (hi j))
    (hn : ∀ j, (κ*(s j)^m-(∑ i, a i * response m κ (r i) (s j))/S)/A +
      (1-1/A)*(κ*(s j)^m-r f*response m κ (r f) (s j)) < q j) :
    Witness m κ C A t lo hi s q B := by
  let e := Fintype.equivFin ι
  let p := fun i => Real.sqrt (a (e.symm i))
  let r' := fun i => r (e.symm i)
  have hp (i) : 0 < p i := Real.sqrt_pos.mpr (ha _)
  have hs (i) : p i ^ 2 = a (e.symm i) := Real.sq_sqrt (ha _).le
  have hr' (i) : 0 < r' i := hr _
  have hap : 0 < A := by linarith
  have hsum' : ∑ i, p i ^ 2 / r' i = S := by
    simp only [hs,r']
    exact (e.symm.sum_comp (fun i => a i / r i)).trans hsum
  have he (u) : ∑ i, p i ^ 2 * response m κ (r' i) u =
      ∑ i, a i * response m κ (r i) u := by
    simp only [hs,r']
    exact e.symm.sum_comp (fun i => a i * response m κ (r i) u)
  have ht : ∀ i, i ≠ e o → r' (e o) < r' i := by
    intro i hi
    simp only [r',Equiv.symm_apply_apply]
    exact ho _ (fun h => hi (e.symm_apply_eq.mp h))
  have hc : (∑ i, blend A S (e f) (turn (e o) 0) p r' i ^ 2) < C := by
    rw [blend_square hap _ _ _ _ hr' hS hp]
    have h2 : ∑ i, p i ^ 2 / r' i ^ 2 = ∑ i, a i / r i ^ 2 := by
      simp only [hs,r']
      exact e.symm.sum_comp (fun i => a i / r i ^ 2)
    rw [h2]
    simpa only [hs,r',Equiv.symm_apply_apply] using hcap
  obtain ⟨W,hp',hl,hfit,hsens⟩ := near_network (t := t) (lo := lo) (hi := hi) (s := s)
    (q := q) (m := m) (κ := κ) (e o) (e f) p r' hA hS hr' hp ht hsum' hc
    (fun j => by rw [he]; exact hw j) (by
      intro j
      rw [blend_flux hap _ _ _ _ (fun i => response m κ (r' i) (s j)) hp hr' hS hsum',he]
      simpa only [r',Equiv.symm_apply_apply] using hn j)
  exact ⟨_,W,hsize,hp',hl,hfit,hsens.symm ▸ hB⟩

/-! ## A finite fast rate with strict budget and storage margins -/

lemma spectral_limit {ι : Type} [Fintype ι] {J K m : ℕ} {κ C A B γ : ℝ}
    {t lo hi : Fin J → ℝ} {s q : Fin K → ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hA : 1 ≤ A) (hs : ∀ i, 0 < s i)
    (hQ : ∀ i, κ*(s i)^m ≤ A*q i)
    (o : ι) (r l : ι → ℝ) (a : ℝ → ι → ℝ)
    (hsize : Fintype.card ι + 1 ≤ 2*J+2)
    (hg : 0 < γ) (hr : ∀ k, 0 < r k) (ho : ∀ i, i ≠ o → r o < r i)
    (hB : B < l o / r o) (hd : 1 ≤ A^2*C*l o)
    (hl : ∀ i, 0 ≤ l i) (ha : ∀ i, Tendsto (fun R => a R i) atTop (𝓝 (l i)))
    (hp : ∀ᶠ R in atTop, ∀ k, 0 < a R k)
    (hw : ∀ᶠ R in atTop, ∀ j, γ * R * response m κ R (t j) +
      (∑ k, a R k * response m κ (r k) (t j)) ∈ Set.Icc (lo j) (hi j)) :
    Witness m κ C A t lo hi s q B := by
  have ap : 0 < A := by linarith
  let S := fun R => γ + ∑ i, a R i / r i
  let S₀ := γ + ∑ i, l i / r i
  have hS : Tendsto S atTop (𝓝 S₀) :=
    (tendsto_finsetSum _ (fun i _ => (ha i).div_const (r i))).const_add γ
  have h₀ : l o / r o < S₀ := lt_add_of_pos_of_le hg
    (Finset.single_le_sum (f := fun i => l i / r i)
      (fun i _ => div_nonneg (hl i) (hr i).le) (Finset.mem_univ _))
  have sp := (div_nonneg (hl o) (hr o).le).trans_lt h₀
  let M := ∑ i, l i / r i ^ 2
  have hm : M ≤ S₀ / r o := by
    apply le_trans _ (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hg.le) (hr o).le)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [sq,← div_div]
    apply div_le_div_of_nonneg_left (div_nonneg (hl i) (hr i).le) (hr o)
    by_cases e : i = o
    · exact (congrArg r e).ge
    · exact (ho i e).le
  have hc : M / (A*S₀)^2 < C := by
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right hm (sq_nonneg _))
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ (hr o)).mp h₀) (mul_pos (sq_pos_of_pos ap) hC)
    have h' := hd.trans_lt h
    have := hr o
    field_simp
    linarith
  let L := 1-1/A
  have hcap : ∀ᶠ R in atTop, (γ/R + ∑ i, a R i / r i ^ 2) / (A*S R)^2 +
      (2*L/(A*S R*R) + L^2/(γ*R)) < C := by
    have h1 := (tendsto_const_nhds (x := γ)).div_atTop (show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id)
    have h2 : Tendsto (fun R => ∑ i, a R i / r i ^ 2) atTop (𝓝 M) :=
      tendsto_finsetSum _ fun i _ => (ha i).div_const _
    have h3 := hS.const_mul A
    have h4 := (tendsto_const_nhds (x := 2*L)).div_atTop
      (h3.pos_mul_atTop (mul_pos ap sp) tendsto_id)
    have h5 := (tendsto_const_nhds (x := L^2)).div_atTop
      (tendsto_id.const_mul_atTop hg)
    exact (((h1.add h2).div (h3.pow 2) (by positivity)).add (h4.add h5)).eventually_lt_const
      (by simpa using hc)

  have hn : ∀ᶠ R in atTop, ∀ j,
      (κ*(s j)^m - (γ*R*response m κ R (s j) +
        ∑ k, a R k * response m κ (r k) (s j))/S R)/A +
        L*(κ*(s j)^m - R*response m κ R (s j)) < q j := by
    rw [eventually_all]
    intro j
    let F := κ*(s j)^m
    let G := ∑ i, l i * response m κ (r i) (s j)
    have hG : 0 ≤ G := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hl i) (response_pos m (r i) hκ (hs j)).le
    have ef : 0 < F := mul_pos hκ (pow_pos (hs j) _)
    have he : (F - (γ*F+G)/S₀)/A + L*(F-F) < q j := by
      rw [sub_self,mul_zero,add_zero,div_lt_iff₀ ap]
      have h := div_pos (add_pos_of_pos_of_nonneg (mul_pos hg ef) hG) sp
      rw [mul_comm (q j)]
      exact (sub_lt_self F h).trans_le (hQ j)
    have h1 : Tendsto (fun R => R*response m κ R (s j)) atTop (𝓝 F) :=
      (response_limits m κ (hs j)).1
    have h2 : Tendsto (fun R => ∑ k, a R k * response m κ (r k) (s j)) atTop (𝓝 G) :=
      tendsto_finsetSum _ fun i _ => (ha i).mul_const _
    have h3 := (((((h1.const_mul γ).add h2).div hS sp.ne').const_sub F).div_const A).add
      ((h1.const_sub F).const_mul L)
    simpa only [F,mul_assoc,Pi.div_apply] using h3.eventually_lt_const he
  obtain ⟨R,hR,hp',hw',hc',hn',hs',hb'⟩ := ((eventually_gt_atTop (r o)).and (hp.and
    (hw.and (hcap.and (hn.and ((hS.eventually_const_lt sp).and
      (hS.eventually_const_lt (hB.trans h₀)))))))).exists
  have rp := (hr o).trans hR
  let v : Option ι → ℝ := fun i => i.elim (γ*R) (a R)
  let u : Option ι → ℝ := fun i => i.elim R r
  refine spectral_witness (S := S R) (some o) none v u (by simpa using hsize)
    hA hs' hb' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_|i)
    · exact rp
    · exact hr i
  · rintro (_|i)
    · exact mul_pos hg rp
    · exact hp' i
  · rintro (_|i) hi
    · exact hR
    · exact ho i (by simpa using hi)
  · simp [Fintype.sum_option,v,u,S,rp.ne']
  · simpa only [Fintype.sum_option,v,u,Option.elim_none,Option.elim_some,
      show γ*R/R^2 = γ/R by field_simp] using hc'
  · intro j
    rw [Fintype.sum_option]
    exact hw' j
  · intro j
    rw [Fintype.sum_option]
    exact hn' j

/-! ## Exact correction of the record by basis coordinates -/

lemma reserve_columns {m : ℕ} {κ δ : ℝ} {t x : Fin J → ℝ}
    (D : Finset ℝ) (hD : ∀ r ∈ D, r ≠ 0 → δ < r)
    (hx : x ∈ interior (mixtures (tip m κ t '' D)))
    (B : Module.Basis (Fin J) ℝ (Fin J → ℝ)) :
    ∃ (a γ : ℝ) (u w : Fin J → ℝ), 0 < a ∧ 0 < γ ∧
      (∀ i, δ < u i) ∧ (∀ i, 0 ≤ w i) ∧
      x = (∑ i, a • B i) + (∑ i, w i • col m κ t (u i)) + γ • fast m κ t := by
  obtain ⟨a,ha,v,w,hv,hw,he⟩ := interior_sub_weight hx ((∑ i, B i) + fast m κ t)
  choose r hr he' using hv
  let u := fun i => if r i = 0 then δ+1 else r i
  let p := fun i => if r i = 0 then 0 else w i
  let q := fun i => if r i = 0 then w i else 0
  have h (i) : w i • v i = p i • col m κ t (u i) + q i • fast m κ t := by
    rw [← he']
    by_cases hz : r i = 0 <;> simp [hz,p,u,q,tip]
  refine ⟨a,a+∑ i, q i,u,p,ha,add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg (fun i _ => ite_nonneg (hw i) le_rfl)),?_,
    fun i => ite_nonneg le_rfl (hw i),?_⟩
  · intro i
    unfold u
    split
    · linarith
    · exact hD _ (hr i) (by assumption)
  · simp_rw [h,Finset.sum_add_distrib,← Finset.sum_smul] at he
    rw [← Finset.smul_sum]
    linear_combination (norm := module) he

lemma correct_columns {m : ℕ} {κ a γ : ℝ} {t : Fin J → ℝ} (ht : ∀ j, 0 < t j)
    (B : Module.Basis (Fin J) ℝ (Fin J → ℝ)) (u w : Fin J → ℝ) :
    ∃ c : ℝ → Fin J → ℝ, (∀ i, Tendsto (fun R => c R i) atTop (𝓝 a)) ∧
      ∀ R : ℝ, (∑ i, c R i • B i) + (∑ i, (w i + 1/R) • col m κ t (u i)) +
        (γ*R) • col m κ t R =
        (∑ i, a • B i) + (∑ i, w i • col m κ t (u i)) + γ • fast m κ t := by
  let e := fun R : ℝ => γ • (fast m κ t - R • col m κ t R) -
    (1/R) • ∑ i, col m κ t (u i)
  have he : Tendsto e atTop (𝓝 0) := by
    have h : Tendsto (fun R => R • col m κ t R) atTop (𝓝 (fast m κ t)) :=
      tendsto_pi_nhds.mpr fun j => (response_limits m κ (ht j)).1
    have h1 := (h.const_sub (fast m κ t)).const_smul γ
    have h2 := (tendsto_id.const_div_atTop (1:ℝ)).smul_const (∑ i, col m κ t (u i))
    simpa only [sub_self,smul_zero,zero_smul,sub_zero,e,Pi.sub_apply,id_eq] using h1.sub h2
  refine ⟨fun R i => a + B.coord i (e R), ?_,?_⟩
  · intro i
    simpa using (((B.coord i).continuous_of_finiteDimensional.tendsto 0).comp he).const_add a
  · intro R
    have hh : (∑ i, B.coord i (e R) • B i) = e R := B.sum_repr _
    simp only [add_smul,Finset.sum_add_distrib,hh]
    rw [← Finset.smul_sum (s := Finset.univ) (r := 1/R)]
    unfold e
    module

lemma realize_record {J K m : ℕ} {κ C A B d δ : ℝ} {t lo hi x : Fin J → ℝ} {s q : Fin K → ℝ}
    (hκ : 0 < κ) (hC : 0 < C) (hA : 1 ≤ A) (ht : ∀ j, 0 < t j)
    (hs : ∀ i, 0 < s i) (hQ : ∀ i, κ*(s i)^m ≤ A*q i)
    (hd : 0 < d) (hδ : 0 < δ) (hB : B < d/δ) (hc : 1 ≤ A^2*C*d)
    (D : Finset ℝ) (hD : ∀ r ∈ D, r ≠ 0 → δ < r)
    (hx : x ∈ interior (mixtures (tip m κ t '' D)))
    (he : d • col m κ t δ + x ∈ Set.Icc lo hi)
    (P : Module.Basis (Fin J) ℝ (Fin J → ℝ))
    (v : Fin J → ℝ) (hv : ∀ i, δ < v i) (hP : ∀ i, col m κ t (v i) = P i) :
    Witness m κ C A t lo hi s q B := by
  obtain ⟨a,γ,u,w,ha,hγ,hu,hw,hx'⟩ := reserve_columns D hD hx P
  obtain ⟨c,hc',hfix⟩ := correct_columns (m := m) (κ := κ) (a := a) (γ := γ) ht P u w
  let r : Option (Fin J ⊕ Fin J) → ℝ := fun i => i.elim δ (Sum.elim v u)
  let l : Option (Fin J ⊕ Fin J) → ℝ := fun i => i.elim d (Sum.elim (fun _ => a) w)
  let z : ℝ → Option (Fin J ⊕ Fin J) → ℝ :=
    fun R i => i.elim d (Sum.elim (c R) (fun j => w j + 1/R))
  refine spectral_limit hκ hC hA hs hQ none r l z (by simp [two_mul, Nat.add_assoc]) hγ ?_ ?_ hB hc ?_ ?_ ?_ ?_
  · rintro (_|i)
    · exact hδ
    rcases i with i|i
    · exact hδ.trans (hv i)
    · exact hδ.trans (hu i)
  · rintro (_|i) h
    · contradiction
    rcases i with i|i
    · exact hv i
    · exact hu i
  · rintro (_|i)
    · exact hd.le
    rcases i with i|i
    · exact ha.le
    · exact hw i
  · rintro (_|i)
    · exact tendsto_const_nhds
    rcases i with i|i
    · exact hc' i
    · change Tendsto (fun R : ℝ => w i + 1/R) atTop (𝓝 (w i))
      simpa only [add_zero,id_eq] using (tendsto_id.const_div_atTop (1:ℝ)).const_add (w i)
  · have hp : ∀ᶠ R in atTop, ∀ i, 0 < c R i :=
      eventually_all.mpr fun i => (hc' i).eventually_const_lt ha
    filter_upwards [hp,eventually_gt_atTop (0:ℝ)] with R hR hpos
    rintro (_|i)
    · exact hd
    rcases i with i|i
    · exact hR i
    · exact add_pos_of_nonneg_of_pos (hw i) (one_div_pos.mpr hpos)
  · apply Eventually.of_forall
    intro R j
    have eq : (γ*R) • col m κ t R + (∑ k, z R k • col m κ t (r k)) =
        d • col m κ t δ + x := by
      rw [hx', ← hfix R, Fintype.sum_option, Fintype.sum_sum_type]
      simp only [z,r,Option.elim_none,Option.elim_some,Sum.elim_inl,Sum.elim_inr,hP]
      abel
    have e := congrFun eq j
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col] at e
    rw [e]
    exact ⟨he.1 j,he.2 j⟩

/-! ## Assembly of the finite-record theorems -/

lemma finite_realization (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C)
    (ht : ∀ j, 0 < t j) (hdist : Function.Injective t) (hs : ∀ i, 0 < s i)
    (hI : InteriorFit m κ t lo hi) (hA : 1 ≤ A)
    (hQ : ∀ i, κ * (s i) ^ m ≤ A * q i)
    (hw : ∃ β : ℝ, IsGreatest (zeroWeights m κ t lo hi) β ∧ 1 ≤ A ^ 2 * C * β) :
    ∀ B : ℝ, ∃ (n : ℕ) (W : Network n), n ≤ 2 * J + 2 ∧
      (∀ i, 0 < W.area i) ∧ (∀ i j, i ≠ j → W.loss i j < 0) ∧
      Fits m κ C A t lo hi s q W ∧ B < W.sensitivity := by
  have ap : 0 < A := by linarith
  have hM : 0 < A^2*C := by positivity
  let d := (A^2*C)⁻¹
  have hd : 0 < d := inv_pos.mpr hM
  obtain ⟨β,hβ,hc⟩ := hw
  have hb : d ≤ β := by
    apply le_of_mul_le_mul_left _ hM
    rwa [show A^2*C*d = 1 from mul_inv_cancel₀ hM.ne']
  intro B
  obtain ⟨δ,hδ,hB,D,_,hD,x,hx,he⟩ := move_small hJ hκ ht hdist hI hd ⟨β,hβ.1,hb⟩ B
  obtain ⟨P,hP⟩ := basis_rates hJ hκ ht hdist (Set.Ioi δ) (fun _ h => hδ.trans h)
    (Set.Ioi_infinite _) m
  choose v hv hv' using hP
  exact realize_record hκ hC hA ht hs hQ hd hδ hB (mul_inv_cancel₀ hM.ne').ge
    D hD hx he P v hv hv'

/-- C. The exact finite-record threshold. An interior fit guarantees a
positive attained maximum zero-rate weight. All inequalities on the cap
include equality and the readings are not widened. -/
theorem finite_threshold {J K : ℕ} (m : ℕ) (κ C A : ℝ)
    (t lo hi : Fin J → ℝ) (s q : Fin K → ℝ)
    (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C)
    (ht : ∀ j, 0 < t j) (hdist : Function.Injective t)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j, lo j ≤ hi j)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i) :
    (InteriorFit m κ t lo hi →
      ∃ β : ℝ, 0 < β ∧ IsGreatest (zeroWeights m κ t lo hi) β) ∧
    ((¬ BddAbove (attainable m κ C A t lo hi s q)) ↔
      InteriorFit m κ t lo hi ∧ 1 ≤ A ∧
      (∀ i, κ * (s i) ^ m ≤ A * q i) ∧
      ∃ β : ℝ, IsGreatest (zeroWeights m κ t lo hi) β ∧
        1 ≤ A ^ 2 * C * β) := by
  refine ⟨greatest_weight hJ hκ ht, ?_⟩
  refine ⟨needed_conditions hJ hκ hC ht hdist hs, ?_⟩
  rintro ⟨hI,hA,hQ,hw⟩
  rw [not_bddAbove_iff]
  intro B
  obtain ⟨n,W,_,_,_,hf,hb⟩ := finite_realization hJ hκ hC ht hdist hs hI hA hQ hw B
  exact ⟨_,⟨n,W,hf,rfl⟩,hb⟩

/-- E. A finite polynomial test for constant unit heating at integer
multiples of a common time unit. The matrix P certifies independence of
the J columns in the first record. The second record may be different. -/
theorem polynomial_threshold {J K : ℕ} (Δ C A : ℝ) (k : Fin J → ℕ)
    (lo hi : Fin J → ℝ) (s q : Fin K → ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) (hC : 0 < C)
    (hk : ∀ j, 0 < k j) (hdist : Function.Injective k)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j, lo j ≤ hi j)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i) :
    (¬ BddAbove (attainable 0 1 C A (fun j => (k j : ℝ) * Δ) lo hi s q)) ↔
      1 ≤ A ∧ (∀ i, 1 ≤ A * q i) ∧
      (∃ x w : Fin J → ℝ,
        (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < w i) ∧
        (∃ P : Fin J → Fin J → ℝ, ∀ i j,
          (∑ l, P i l * polyColumn Δ k (x j) l) = if i = j then 1 else 0) ∧
        ∃ y ∈ polyRemainders Δ k,
          (∑ i, w i • polyColumn Δ k (x i)) + y ∈ Set.Icc lo hi) ∧
      (∃ β : ℝ, 0 ≤ β ∧ 1 ≤ A ^ 2 * C * β ∧
        ∃ y ∈ polyRemainders Δ k,
          β • polyColumn Δ k 1 + y ∈ Set.Icc lo hi) := by
  let t := fun j => (k j : ℝ)*Δ
  have ht (j) : 0 < t j := mul_pos (by exact_mod_cast hk j) hΔ
  have hinj : Function.Injective t := by
    intro i j h
    apply hdist
    exact_mod_cast (mul_right_cancel₀ hΔ.ne' h : (k i : ℝ) = k j)
  obtain ⟨hmax,hu⟩ := finite_threshold 0 1 C A t lo hi s q hJ zero_lt_one hC ht hinj
    hlo hbox hs hq
  have hw (β : ℝ) : β ∈ zeroWeights 0 1 t lo hi ↔ 0 ≤ β ∧
      ∃ y ∈ polyRemainders Δ k, β • polyColumn Δ k 1 + y ∈ Set.Icc lo hi := by
    rw [poly_one, ← poly_cone k hΔ hk]
    constructor
    · rintro ⟨hβ,y,hy,h⟩
      exact ⟨hβ,_,h,by change β • col 0 1 t 0 + (y - β • col 0 1 t 0) ∈ _; simpa using hy⟩
    · rintro ⟨hβ,y,hy,h⟩
      exact ⟨hβ,_,h,by change β • col 0 1 t 0 + y - β • col 0 1 t 0 ∈ _; simpa using hy⟩
  rw [hu, ← poly_inside k lo hi hJ hΔ hk hdist]
  simp only [pow_zero, one_mul]
  constructor
  · rintro ⟨hI,hA,hq',β,hβ,hc⟩
    obtain ⟨h0,hy⟩ := (hw β).mp hβ.1
    exact ⟨hA,hq',hI,β,h0,hc,hy⟩
  · rintro ⟨hA,hq',hI,β,h0,hc,hy⟩
    obtain ⟨γ,_,hγ⟩ := hmax hI
    exact ⟨hI,hA,hq',γ,hγ,hc.trans (mul_le_mul_of_nonneg_left
      (hγ.2 ((hw β).mpr ⟨h0,hy⟩)) (by positivity))⟩

/-- D. Unbounded sensitivity can be witnessed using at most 2J+2 surface
boxes, no hidden boxes and positive exchange between every distinct pair. -/
theorem small_witnesses {J K : ℕ} (m : ℕ) (κ C A : ℝ)
    (t lo hi : Fin J → ℝ) (s q : Fin K → ℝ)
    (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C)
    (ht : ∀ j, 0 < t j) (hdist : Function.Injective t)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j, lo j ≤ hi j)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i)
    (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    ∀ B : ℝ, ∃ (n : ℕ) (W : Network n), n ≤ 2 * J + 2 ∧
      (∀ i, 0 < W.area i) ∧ (∀ i j, i ≠ j → W.loss i j < 0) ∧
      Fits m κ C A t lo hi s q W ∧ B < W.sensitivity := by
  obtain ⟨hI,hA,hQ,hw⟩ := needed_conditions hJ hκ hC ht hdist hs hu
  exact finite_realization hJ hκ hC ht hdist hs hI hA hQ hw

/-! ## The exact two-reading example -/

lemma two_interior :
    InteriorFit (J := 2) 0 1 ![1, 2] ![1, 3 / 2] ![1, 3 / 2] := by
  refine ⟨![1, 3 / 2], ⟨le_rfl, le_rfl⟩, ?_⟩
  let V := {y : Fin 2 → ℝ | y 0 < y 1} ∩ {y | y 1 < 2 * y 0}
  have ho : IsOpen V := by
    apply IsOpen.inter
    · exact isOpen_lt (continuous_apply 0) (continuous_apply 1)
    · exact isOpen_lt (continuous_apply 1)
        (show Continuous (fun y : Fin 2 → ℝ => 2 * y 0) by fun_prop)
  refine interior_maximal (t := V) ?_ ho ?_
  · intro y hy
    change y 0 < y 1 ∧ y 1 < 2 * y 0 at hy
    refine ⟨2 * y 0 - y 1, fun _ => 0, ![y 1 - y 0, 0],
      sub_nonneg.mpr hy.2.le, ?_, ?_⟩
    · intro k
      fin_cases k <;> simp [hy.1.le]
    · intro j
      fin_cases j <;> simp [Fin.sum_univ_two, unit_zero] <;> ring
  · norm_num [V]

lemma two_greatest :
    IsGreatest (zeroWeights (J := 2) 0 1 ![1, 2] ![1, 3 / 2] ![1, 3 / 2])
      (1 / 2) := by
  constructor
  · refine ⟨by norm_num, ![1, 3 / 2], ⟨le_rfl, le_rfl⟩,
      1/2, fun _ => 0, fun _ => 0, by norm_num, by simp, ?_⟩
    intro j
    fin_cases j <;> norm_num [unit_zero]
  · rintro β ⟨_, y, hy, d, r, w, _, hw, he⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at hy
    subst y
    have e₀ := he 0
    have e₁ := he 1
    simp [unit_zero] at e₀ e₁
    have h : (∑ k, w k * response 0 1 (r k) 1) ≤
        ∑ k, w k * response 0 1 (r k) 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (unit_mono _ (by norm_num)) (hw k).2
    simp only [Fin.sum_univ_two] at h
    linarith

/-- F. Exact warming of 1 and 3/2 at times 1 and 2 gives an interior
record with greatest zero-rate weight 1/2 and an explicit inclusive cutoff. -/
theorem two_exact_readings (C A s q : ℝ) (hC : 0 < C)
    (hs : 0 < s) (hq : 0 < q) :
    InteriorFit (J := 2) 0 1 ![1, 2] ![1, 3 / 2] ![1, 3 / 2] ∧
    IsGreatest (zeroWeights (J := 2) 0 1 ![1, 2] ![1, 3 / 2] ![1, 3 / 2])
      (1 / 2) ∧
    ((¬ BddAbove (attainable (J := 2) (K := 1) 0 1 C A
      ![1, 2] ![1, 3 / 2] ![1, 3 / 2] (fun _ => s) (fun _ => q))) ↔
      1 ≤ A ∧ 1 ≤ A * q ∧ 2 ≤ A ^ 2 * C) := by
  refine ⟨two_interior, two_greatest, ?_⟩
  have h := (finite_threshold (J := 2) (K := 1) 0 1 C A
    ![1, 2] ![1, 3 / 2] ![1, 3 / 2] (fun _ => s) (fun _ => q)
    (by decide) zero_lt_one hC (by intro j; fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro j; fin_cases j <;> norm_num) (fun _ => le_rfl)
    (fun _ => hs) (fun _ => hq)).2
  rw [h]
  constructor
  · rintro ⟨_, hA, hq', β, hβ, hc⟩
    rw [hβ.unique two_greatest] at hc
    exact ⟨hA, by simpa using hq' 0, by linarith⟩
  · rintro ⟨hA, hq', hc⟩
    exact ⟨two_interior, hA, fun _ => by simpa using hq',
      1/2, two_greatest, by linarith⟩

end WarmingCeiling

