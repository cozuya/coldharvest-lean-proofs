module
public import Mathlib
@[expose] public section
noncomputable section

namespace ReuseScores

open MeasureTheory Set

/-! ### The interval -/

/-- The observations with index in `s`, without their order. -/
def sample {X : Type*} {n : ℕ} (x : Fin n → X) (s : Finset (Fin n)) : Multiset X := s.val.map x

/-- No single deletion changes what the learner `A` chooses: all leave-one-out fits agree with the
fit on all observations. -/
def Unmoved {X ι : Type*} (A : Multiset X → ι) {n : ℕ} (x : Fin n → X) : Prop :=
  ∀ i, A (sample x (Finset.univ.erase i)) = A (sample x Finset.univ)

/-- A technical condition on a learner that chooses from finitely many rules. -/
def MeasurableLearner {X ι : Type*} [MeasurableSpace X] (A : Multiset X → ι) : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (i : ι), MeasurableSet {x : Fin n → X | A (sample x s) = i}

/-- One reference observation: the scores of the judges in `J`, and the trusted score. -/
abbrev Pair (J : Type*) := (J → ℝ) × ℝ

/-- The bounded experiment: all scores lie in `[0,1]`. -/
def Bounded {J : Type*} [Fintype J] (P : Measure (Pair J)) : Prop :=
  ∀ᵐ p ∂P, (∀ j, p.1 j ∈ Icc (0 : ℝ) 1) ∧ p.2 ∈ Icc (0 : ℝ) 1

/-- The total error of rule `f` on a sample. -/
def totalError {J : Type*} (f : (J → ℝ) → ℝ) (D : Multiset (Pair J)) : ℝ :=
  (D.map fun p => |p.2 - f p.1|).sum

/-- The learner picks a rule with the least total error; ties are broken in any way. -/
def IsBest {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) : Prop :=
  ∀ D i, totalError (g (A D)) D ≤ totalError (g i) D

/-- The cross-prediction estimate: the average of the reference scores minus the predictions made
without them, plus the average on the cheap sample `u` of the mean of these fits. -/
def crossEstimate {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (x : Fin n → Pair J) (u : Fin M → J → ℝ) : ℝ :=
  (∑ i, ((x i).2 - g (A (sample x (Finset.univ.erase i))) (x i).1)) / n +
    (∑ j, (∑ i, g (A (sample x (Finset.univ.erase i))) (u j)) / n) / M

def center {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (x : Fin n → Pair J) (u : Fin M → J → ℝ) : ℝ :=
  (∑ j, g (A (sample x Finset.univ)) (u j)) / M

def radius {J ι : Type*} (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n : ℕ} (M : ℕ)
    (x : Fin n → Pair J) : ℝ :=
  (totalError (g (A (sample x Finset.univ))) (sample x Finset.univ) + 1) / (α / 2 * (n + 1)) +
    √(Real.log (8 / α) / (2 * M))

open Classical in
/-- The interval. All reference observations choose the rule and all of them measure its errors. If
some deletion changes the fit, use the reference scores alone. The number of rules does not enter. -/
def reuseInterval {J ι : Type*} (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (x : Fin n → Pair J) (u : Fin M → J → ℝ) : ℝ × ℝ :=
  if Unmoved A x then
    (max 0 (center g A x u - radius α g A M x), min 1 (center g A x u + radius α g A M x))
  else
    (max 0 ((∑ i, (x i).2) / n - √(Real.log (8 / α) / (2 * n))),
      min 1 ((∑ i, (x i).2) / n + √(Real.log (8 / α) / (2 * n))))

def length (I : ℝ × ℝ) : ℝ := max 0 (I.2 - I.1)

/-! ### Proof of the deletion bound -/

lemma sample_comp {X : Type*} {n m : ℕ} (e : Fin m ↪ Fin n) (T : Fin n → X) (s : Finset (Fin m)) :
    sample (fun i => T (e i)) s = sample T (s.map e) := by
  simp [sample, Finset.map_val, Multiset.map_map]

lemma map_succAbove_univ {n : ℕ} (l : Fin (n + 1)) :
    (Finset.univ : Finset (Fin n)).map (Fin.succAboveEmb l) = Finset.univ.erase l := by
  ext j
  simp [Fin.exists_succAbove_eq_iff]

lemma sample_succAbove {X : Type*} {n : ℕ} (l : Fin (n + 1)) (T : Fin (n + 1) → X) :
    sample (fun i => T (l.succAbove i)) Finset.univ = sample T (Finset.univ.erase l) := by
  have := sample_comp (Fin.succAboveEmb l) T Finset.univ
  rw [map_succAbove_univ] at this
  exact this

lemma sample_succAbove_erase {X : Type*} {n : ℕ} (l : Fin (n + 1)) (T : Fin (n + 1) → X)
    (i : Fin n) : sample (fun i => T (l.succAbove i)) (Finset.univ.erase i) =
      sample T ((Finset.univ.erase l).erase (l.succAbove i)) := by
  have := sample_comp (Fin.succAboveEmb l) T (Finset.univ.erase i)
  rw [Finset.map_erase, map_succAbove_univ] at this
  exact this

lemma good_agree {X ι : Type*} (A : Multiset X → ι) {n : ℕ} (T : Fin (n + 1) → X)
    (l l' : Fin (n + 1)) (h : Unmoved A fun i => T (l.succAbove i))
    (h' : Unmoved A fun i => T (l'.succAbove i)) :
    A (sample T (Finset.univ.erase l)) = A (sample T (Finset.univ.erase l')) := by
  by_cases hl : l = l'
  · rw [hl]
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hl)
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hl
  have e := h i
  have e' := h' i'
  rw [sample_succAbove, sample_succAbove_erase] at e e'
  rw [← e, ← e', hi, hi', Finset.erase_right_comm]

open Classical in
/-- the normalised loss of one new point -/
def term {X ι : Type*} (A : Multiset X → ι) (loss : ι → X → ℝ) {n : ℕ} (p : X) (x : Fin n → X) : ℝ :=
  if Unmoved A x then loss (A (sample x Finset.univ)) p /
    (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) else 0

lemma term_mem {X ι : Type*} (A : Multiset X → ι) (loss : ι → X → ℝ)
    (h01 : ∀ i p, loss i p ∈ Icc (0 : ℝ) 1) {n : ℕ} (p : X) (x : Fin n → X) :
    term A loss p x ∈ Icc (0 : ℝ) 1 := by
  unfold term
  split_ifs
  · have h1 := h01 (A (sample x Finset.univ)) p
    have h2 : 0 ≤ ∑ i, loss (A (sample x Finset.univ)) (x i) :=
      Finset.sum_nonneg fun i _ => (h01 _ _).1
    refine ⟨div_nonneg h1.1 (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith [h1.2]
  · simp

lemma sum_term_le {X ι : Type*} (A : Multiset X → ι) (loss : ι → X → ℝ)
    (h01 : ∀ i p, loss i p ∈ Icc (0 : ℝ) 1) {n : ℕ} (T : Fin (n + 1) → X) :
    ∑ l, term A loss (T l) (fun i => T (l.succAbove i)) ≤ 1 := by
  by_cases hg : ∃ l₀ : Fin (n + 1), Unmoved A fun i => T (l₀.succAbove i)
  · obtain ⟨l₀, h₀⟩ := hg
    set f := A (sample T (Finset.univ.erase l₀)) with hf
    set L := ∑ l, loss f (T l) with hL
    have hL0 : ∀ l, loss f (T l) ≤ L := fun l =>
      Finset.single_le_sum (f := fun l => loss f (T l)) (fun i _ => (h01 _ _).1) (Finset.mem_univ l)
    have key : ∀ l, term A loss (T l) (fun i => T (l.succAbove i)) ≤ loss f (T l) / L := by
      intro l
      have hl0 := (h01 f (T l)).1
      have hl1 := (h01 f (T l)).2
      have hLn : 0 ≤ L := hl0.trans (hL0 l)
      unfold term
      split_ifs with h
      · rw [sample_succAbove, good_agree A T l l₀ h h₀, ← hf]
        have hs : L = loss f (T l) + ∑ i, loss f (T (l.succAbove i)) := by
          rw [hL, Fin.sum_univ_succAbove _ l]
        rcases hLn.eq_or_lt with h0 | h0
        · have : loss f (T l) = 0 := le_antisymm (h0 ▸ hL0 l) hl0
          simp [this]
        · apply div_le_div_of_nonneg_left hl0 h0
          linarith
      · positivity
    calc _ ≤ ∑ l, loss f (T l) / L := Finset.sum_le_sum fun l _ => key l
      _ = L / L := by rw [← Finset.sum_div]
      _ ≤ 1 := div_self_le_one L
  · push Not at hg
    have : ∀ l, term A loss (T l) (fun i => T (l.succAbove i)) = 0 := fun l => by
      unfold term
      simp [hg l]
    simp [this]

lemma measurableSet_unmoved {X ι : Type*} [MeasurableSpace X] [Fintype ι] (A : Multiset X → ι)
    (hA : MeasurableLearner A) (n : ℕ) : MeasurableSet {x : Fin n → X | Unmoved A x} := by
  have : {x : Fin n → X | Unmoved A x} = ⋂ i, ⋃ a, {x | A (sample x (Finset.univ.erase i)) = a} ∩
      {x | A (sample x Finset.univ) = a} := by
    ext x
    simp [Unmoved, eq_comm]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun a => (hA _ _ _).inter (hA _ _ _)

lemma measurable_term {X ι : Type*} [MeasurableSpace X] [Fintype ι] (A : Multiset X → ι)
    (hA : MeasurableLearner A) (loss : ι → X → ℝ) (hm : ∀ i, Measurable (loss i)) (n : ℕ) :
    Measurable fun q : X × (Fin n → X) => term A loss q.1 q.2 := by
  classical
  have : (fun q : X × (Fin n → X) => term A loss q.1 q.2) = fun q => ∑ a,
      ({x : Fin n → X | Unmoved A x} ∩ {x | A (sample x Finset.univ) = a}).indicator
        (fun _ => (1 : ℝ)) q.2 * (loss a q.1 / (∑ i, loss a (q.2 i) + 1)) := by
    funext q
    unfold term
    by_cases h : Unmoved A q.2
    · simp [h, Set.indicator_apply]
    · simp [h, Set.indicator_apply]
  rw [this]
  refine Finset.measurable_sum _ fun a _ => ?_
  refine Measurable.mul ?_ ?_
  · exact (measurable_const.indicator ((measurableSet_unmoved A hA n).inter (hA _ _ _))).comp
      measurable_snd
  · have := hm a
    fun_prop

/-- For any learner that chooses from finitely many rules, any loss in `[0,1]` and any law: except
with probability `δ`, if no single deletion changes the fit, then the true mean loss of the chosen
rule is at most (observed total loss + 1) / (δ (n + 1)). The number of rules does not enter. -/
theorem deletion_bound {X ι : Type*} [MeasurableSpace X] [Fintype ι] (P : Measure X)
    [IsProbabilityMeasure P] (A : Multiset X → ι) (hA : MeasurableLearner A) (loss : ι → X → ℝ)
    (hm : ∀ i, Measurable (loss i)) (h01 : ∀ i p, loss i p ∈ Icc (0 : ℝ) 1) (n : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => P).real {x | Unmoved A x ∧
      (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (δ * (n + 1)) <
        ∫ p, loss (A (sample x Finset.univ)) p ∂P} ≤ δ := by
  set μ := Measure.pi fun _ : Fin n => P
  set F : X × (Fin n → X) → ℝ := fun q => term A loss q.1 q.2
  have hF : Measurable F := measurable_term A hA loss hm n
  have hFi : Integrable F (P.prod μ) :=
    Integrable.of_mem_Icc 0 1 hF.aemeasurable (ae_of_all _ fun q => term_mem A loss h01 _ _)
  have mp : ∀ l : Fin (n + 1), MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) l)
      (Measure.pi fun _ : Fin (n + 1) => P) (P.prod μ) := fun l =>
    measurePreserving_piFinSuccAbove (fun _ => P) l
  have e1 : ∀ l : Fin (n + 1), ∫ T, term A loss (T l) (fun i => T (l.succAbove i))
      ∂(Measure.pi fun _ : Fin (n + 1) => P) = ∫ q, F q ∂(P.prod μ) := fun l =>
    (mp l).integral_comp' F
  have i1 : ∀ l : Fin (n + 1), Integrable (fun T : Fin (n + 1) → X =>
      term A loss (T l) (fun i => T (l.succAbove i))) (Measure.pi fun _ : Fin (n + 1) => P) :=
    fun l => (mp l).integrable_comp_of_integrable hFi
  have e2 : ((n : ℝ) + 1) * ∫ q, F q ∂(P.prod μ) ≤ 1 := by
    calc ((n : ℝ) + 1) * ∫ q, F q ∂(P.prod μ)
        = ∑ l : Fin (n + 1), ∫ T, term A loss (T l) (fun i => T (l.succAbove i))
            ∂(Measure.pi fun _ : Fin (n + 1) => P) := by simp [e1]
      _ = ∫ T, ∑ l : Fin (n + 1), term A loss (T l) (fun i => T (l.succAbove i))
            ∂(Measure.pi fun _ : Fin (n + 1) => P) := (integral_finsetSum _ fun l _ => i1 l).symm
      _ ≤ ∫ _T, (1 : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) => P) :=
          integral_mono (integrable_finsetSum _ fun l _ => i1 l) (integrable_const _)
            fun T => sum_term_le A loss h01 T
      _ = 1 := by simp
  set H : (Fin n → X) → ℝ := fun x => ∫ p, term A loss p x ∂P
  have e3 : ∫ x, H x ∂μ = ∫ q, F q ∂(P.prod μ) := (integral_prod_symm F hFi).symm
  have hH0 : ∀ x, 0 ≤ H x := fun x => integral_nonneg fun p => (term_mem A loss h01 _ _).1
  have hHi : Integrable H μ := hFi.integral_prod_right
  have hn : (0 : ℝ) < n + 1 := by positivity
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hH0) hHi (1 / (δ * (n + 1)))
  rw [e3] at mk
  have hsub : {x | Unmoved A x ∧
      (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (δ * (n + 1)) <
        ∫ p, loss (A (sample x Finset.univ)) p ∂P} ⊆ {x | 1 / (δ * (n + 1)) ≤ H x} := by
    rintro x ⟨hx, hlt⟩
    have hs : 0 ≤ ∑ i, loss (A (sample x Finset.univ)) (x i) :=
      Finset.sum_nonneg fun i _ => (h01 _ _).1
    have : H x = (∫ p, loss (A (sample x Finset.univ)) p ∂P) /
        (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) := by
      simp only [H, term, if_pos hx]
      exact integral_div _ _
    simp only [mem_setOf_eq, this]
    rw [le_div_iff₀ (by linarith)]
    refine le_trans (le_of_eq ?_) hlt.le
    ring
  have h5 : μ.real {x | Unmoved A x ∧
      (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (δ * (n + 1)) <
        ∫ p, loss (A (sample x Finset.univ)) p ∂P} ≤ μ.real {x | 1 / (δ * (n + 1)) ≤ H x} :=
    measureReal_mono hsub
  refine h5.trans ?_
  set m := μ.real {x | 1 / (δ * (n + 1)) ≤ H x}
  have h6 : ((n : ℝ) + 1) * (1 / (δ * (n + 1)) * m) ≤ 1 :=
    (mul_le_mul_of_nonneg_left mk hn.le).trans e2
  have h7 : ((n : ℝ) + 1) * (1 / (δ * (n + 1)) * m) = m / δ := by field_simp
  rw [h7, div_le_one hδ] at h6
  exact h6

/-! ### Proof of the coverage -/

lemma hoeff_upper {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q]
    (h : Z → ℝ) (hm : Measurable h) (hb : ∀ᵐ z ∂Q, h z ∈ Icc (0 : ℝ) 1) (M : ℕ) (t : ℝ)
    (ht : 0 ≤ t) : (Measure.pi fun _ : Fin M => Q).real {u | t ≤ ∑ j, (h (u j) - ∫ z, h z ∂Q)} ≤
      Real.exp (-(2 * t ^ 2 / M)) := by
  have ind : ProbabilityTheory.iIndepFun
      (fun (j : Fin M) (u : Fin M → Z) => h (u j) - ∫ z, h z ∂Q) (Measure.pi fun _ : Fin M => Q) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin M => Q)
      (X := fun _ z => h z - ∫ z, h z ∂Q) fun _ => (hm.sub_const _).aemeasurable
  have sub : ∀ j ∈ (Finset.univ : Finset (Fin M)), ProbabilityTheory.HasSubgaussianMGF
      (fun u : Fin M → Z => h (u j) - ∫ z, h z ∂Q) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
      (Measure.pi fun _ : Fin M => Q) := by
    intro j _
    have mp := measurePreserving_eval (fun _ : Fin M => Q) j
    have e : ∫ z, h z ∂Q = ∫ u, h (u j) ∂(Measure.pi fun _ : Fin M => Q) := by
      conv_lhs => rw [← mp.map_eq]
      rw [integral_map mp.measurable.aemeasurable hm.aestronglyMeasurable]
    rw [e]
    exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (hm.comp (measurable_pi_apply j)).aemeasurable (mp.quasiMeasurePreserving.ae hb)
  refine (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind sub ht).trans
    (le_of_eq ?_)
  congr 1
  simp
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have : (M : ℝ) ≠ 0 := by positivity
    field_simp

lemma hoeff_two {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsProbabilityMeasure Q]
    (h : Z → ℝ) (hm : Measurable h) (hb : ∀ᵐ z ∂Q, h z ∈ Icc (0 : ℝ) 1) (M : ℕ) (hM : 1 ≤ M)
    (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) : (Measure.pi fun _ : Fin M => Q).real
      {u | √(Real.log (8 / α) / (2 * M)) < |(∑ j, h (u j)) / M - ∫ z, h z ∂Q|} ≤ α / 4 := by
  obtain ⟨h0, h1⟩ := hα
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set r := √(Real.log (8 / α) / (2 * M)) with hr
  have hlog : 0 ≤ Real.log (8 / α) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = Real.log (8 / α) / (2 * M) := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(2 * (M * r) ^ 2 / M)) = α / 8 := by
    have : 2 * (M * r) ^ 2 / M = Real.log (8 / α) := by
      rw [mul_pow, hr2]; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hi : Integrable h Q := Integrable.of_mem_Icc 0 1 hm.aemeasurable hb
  have up := hoeff_upper Q h hm hb M (M * r) (by positivity)
  have lo := hoeff_upper Q (fun z => 1 - h z) (measurable_const.sub hm)
    (hb.mono fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩) M (M * r) (by positivity)
  rw [hexp] at up lo
  have e : ∫ z, (1 - h z) ∂Q = 1 - ∫ z, h z ∂Q := by
    rw [integral_sub (integrable_const _) hi]; simp
  rw [e] at lo
  have hsub : {u : Fin M → Z | r < |(∑ j, h (u j)) / M - ∫ z, h z ∂Q|} ⊆
      {u | M * r ≤ ∑ j, (h (u j) - ∫ z, h z ∂Q)} ∪
        {u | M * r ≤ ∑ j, ((1 - h (u j)) - (1 - ∫ z, h z ∂Q))} := by
    intro u hu
    simp only [mem_setOf_eq] at hu
    have e1 : ∑ j, (h (u j) - ∫ z, h z ∂Q) = M * ((∑ j, h (u j)) / M - ∫ z, h z ∂Q) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    have e2 : ∑ j, ((1 - h (u j)) - (1 - ∫ z, h z ∂Q)) =
        M * -((∑ j, h (u j)) / M - ∫ z, h z ∂Q) := by
      rw [mul_neg, ← e1, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rcases lt_abs.1 hu with h | h
    · left
      simp only [mem_setOf_eq]
      rw [e1]
      exact mul_le_mul_of_nonneg_left h.le hM'.le
    · right
      simp only [mem_setOf_eq]
      rw [e2]
      exact mul_le_mul_of_nonneg_left h.le hM'.le
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ α / 8 + α / 8 := add_le_add up lo
    _ = α / 4 := by ring

lemma prod_real_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : Set (X × Y))
    (hE : MeasurableSet E) (b : ℝ) (hb : 0 ≤ b) (h : ∀ x, ν.real (Prod.mk x ⁻¹' E) ≤ b) :
    (μ.prod ν).real E ≤ b := by
  rw [measureReal_def, Measure.prod_apply hE]
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  calc ∫⁻ x, ν (Prod.mk x ⁻¹' E) ∂μ ≤ ∫⁻ _x, ENNReal.ofReal b ∂μ := by
        refine lintegral_mono fun x => ?_
        rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb]
        exact h x
    _ = ENNReal.ofReal b := by simp

/-- The interval covers the mean reference score with probability at least `1 - α`, for every law in
the bounded experiment, every finite list of rules and every learner. -/
theorem coverage {J ι : Type*} [Fintype J] [Fintype ι] (P : Measure (Pair J))
    [IsProbabilityMeasure P] (hP : Bounded P) (g : ι → (J → ℝ) → ℝ) (hg : ∀ i, Measurable (g i))
    (h01 : ∀ i z, g i z ∈ Icc (0 : ℝ) 1) (A : Multiset (Pair J) → ι) (hA : MeasurableLearner A)
    (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤ ((Measure.pi fun _ : Fin n => P).prod
      (Measure.pi fun _ : Fin M => P.map Prod.fst)).real
      {q | (reuseInterval α g A q.1 q.2).1 ≤ ∫ p, p.2 ∂P ∧
        ∫ p, p.2 ∂P ≤ (reuseInterval α g A q.1 q.2).2} := by
  have h0 := hα.1
  set θ := ∫ p, p.2 ∂P with hθ
  set Q := P.map Prod.fst with hQ
  have : IsProbabilityMeasure Q := by rw [hQ]; infer_instance
  have hY : ∀ᵐ p ∂P, p.2 ∈ Icc (0 : ℝ) 1 := hP.mono fun p hp => hp.2
  have hYi : Integrable (fun p : Pair J => p.2) P :=
    Integrable.of_mem_Icc 0 1 measurable_snd.aemeasurable hY
  have hgm : ∀ i, Measurable fun p : Pair J => g i p.1 := fun i => (hg i).comp measurable_fst
  have hgi : ∀ i, Integrable (fun p : Pair J => g i p.1) P := fun i =>
    Integrable.of_mem_Icc 0 1 (hgm i).aemeasurable (ae_of_all _ fun p => h01 i p.1)
  have hθ0 : 0 ≤ θ := integral_nonneg_of_ae (hY.mono fun p hp => hp.1)
  have hθ1 : θ ≤ 1 := by
    calc θ ≤ ∫ _p, (1 : ℝ) ∂P := integral_mono_ae hYi (integrable_const _) (hY.mono fun p hp => hp.2)
      _ = 1 := by simp
  let loss : ι → Pair J → ℝ := fun i p => min 1 |p.2 - g i p.1|
  have hlm : ∀ i, Measurable (loss i) := fun i =>
    measurable_const.min ((measurable_snd.sub (hgm i)).abs)
  have hl01 : ∀ i p, loss i p ∈ Icc (0 : ℝ) 1 := fun i p =>
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hbias : ∀ i, |θ - ∫ z, g i z ∂Q| ≤ ∫ p, loss i p ∂P := by
    intro i
    have e1 : ∫ z, g i z ∂Q = ∫ p, g i p.1 ∂P :=
      integral_map measurable_fst.aemeasurable (hg i).aestronglyMeasurable
    rw [e1, hθ, ← integral_sub hYi (hgi i)]
    refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [hY] with p hp
    have h2 := h01 i p.1
    exact (min_eq_right (abs_le.2 ⟨by linarith [hp.1, h2.2], by linarith [hp.2, h2.1]⟩)).symm
  set μ := Measure.pi fun _ : Fin n => P
  set ν := Measure.pi fun _ : Fin M => Q
  let B1 : Set (Fin n → Pair J) := {x | Unmoved A x ∧
    (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (α / 2 * (n + 1)) <
      ∫ p, loss (A (sample x Finset.univ)) p ∂P}
  let B2 : Set ((Fin n → Pair J) × (Fin M → J → ℝ)) :=
    {q | √(Real.log (8 / α) / (2 * M)) < |center g A q.1 q.2 -
      ∫ z, g (A (sample q.1 Finset.univ)) z ∂Q|}
  let B3 : Set (Fin n → Pair J) :=
    {x | √(Real.log (8 / α) / (2 * n)) < |(∑ i, (x i).2) / n - θ|}
  have b1 : μ.real B1 ≤ α / 2 := deletion_bound P A hA loss hlm hl01 n (α / 2) (by positivity)
  have b3 : μ.real B3 ≤ α / 4 := hoeff_two P (fun p => p.2) measurable_snd hY n hn α hα
  have mB2 : MeasurableSet B2 := by
    have : B2 = ⋃ i, (Prod.fst ⁻¹' {x | A (sample x Finset.univ) = i}) ∩
        {q : (Fin n → Pair J) × (Fin M → J → ℝ) |
          √(Real.log (8 / α) / (2 * M)) < |(∑ j, g i (q.2 j)) / M - ∫ z, g i z ∂Q|} := by
      ext q
      simp [B2, center]
    rw [this]
    refine MeasurableSet.iUnion fun i => (measurable_fst (hA _ _ i)).inter ?_
    refine measurableSet_lt measurable_const ?_
    have := hg i
    fun_prop
  have b2 : (μ.prod ν).real B2 ≤ α / 4 := by
    refine prod_real_le μ ν B2 mB2 _ (by positivity) fun x => ?_
    exact hoeff_two Q (g (A (sample x Finset.univ))) (hg _) (ae_of_all _ fun z => h01 _ z) M hM α hα
  set G : Set ((Fin n → Pair J) × (Fin M → J → ℝ)) :=
    {q | (reuseInterval α g A q.1 q.2).1 ≤ θ ∧ θ ≤ (reuseInterval α g A q.1 q.2).2} with hG
  have cover : univ ⊆ G ∪ (B1 ×ˢ univ ∪ (B2 ∪ B3 ×ˢ univ)) := by
    rintro ⟨x, u⟩ -
    by_contra hcon
    simp only [mem_union, mem_prod, mem_univ, and_true, not_or] at hcon
    obtain ⟨hnG, hn1, hn2, hn3⟩ := hcon
    apply hnG
    simp only [hG, mem_setOf_eq, reuseInterval]
    split_ifs with hU
    · simp only [B1, mem_setOf_eq, not_and, not_lt] at hn1
      have k1 := hn1 hU
      simp only [B2, mem_setOf_eq, not_lt] at hn2
      have k2 := hbias (A (sample x Finset.univ))
      have k3 : (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (α / 2 * (n + 1)) ≤
          (totalError (g (A (sample x Finset.univ))) (sample x Finset.univ) + 1) /
            (α / 2 * (n + 1)) := by
        have : totalError (g (A (sample x Finset.univ))) (sample x Finset.univ) =
            ∑ i, |(x i).2 - g (A (sample x Finset.univ)) (x i).1| := by
          simp only [totalError, sample, Multiset.map_map]
          rfl
        rw [this]
        gcongr
        exact min_le_right _ _
      have k4 := abs_le.1 (k2.trans (k1.trans k3))
      have k5 := abs_le.1 hn2
      have k6 : radius α g A M x = (totalError (g (A (sample x Finset.univ)))
        (sample x Finset.univ) + 1) / (α / 2 * (n + 1)) + √(Real.log (8 / α) / (2 * M)) := rfl
      refine ⟨max_le hθ0 ?_, le_min hθ1 ?_⟩
      · linarith [k4.1, k4.2, k5.1, k5.2]
      · linarith [k4.1, k4.2, k5.1, k5.2]
    · simp only [B3, mem_setOf_eq, not_lt] at hn3
      have k5 := abs_le.1 hn3
      refine ⟨max_le hθ0 ?_, le_min hθ1 ?_⟩
      · linarith [k5.1, k5.2]
      · linarith [k5.1, k5.2]
  have t1 : (1 : ℝ) ≤ (μ.prod ν).real (G ∪ (B1 ×ˢ univ ∪ (B2 ∪ B3 ×ˢ univ))) := by
    calc (1 : ℝ) = (μ.prod ν).real univ := by simp
      _ ≤ _ := measureReal_mono cover
  have t2 := measureReal_union_le (μ := μ.prod ν) G (B1 ×ˢ univ ∪ (B2 ∪ B3 ×ˢ univ))
  have t3 := measureReal_union_le (μ := μ.prod ν) (B1 ×ˢ univ) (B2 ∪ B3 ×ˢ univ)
  have t4 := measureReal_union_le (μ := μ.prod ν) B2 (B3 ×ˢ univ)
  have t5 : (μ.prod ν).real (B1 ×ˢ univ) = μ.real B1 := by rw [measureReal_prod_prod]; simp
  have t6 : (μ.prod ν).real (B3 ×ˢ univ) = μ.real B3 := by rw [measureReal_prod_prod]; simp
  linarith

/-- The interval gives a weaker form of the promise that is asked of splits below, for the same target. Let the judges' scores in the cheap
sample follow any law `H`, which may differ from the law of the scores in the reference sample. Except
with probability `α`, if no deletion changes the fit, then the interval covers (mean of the reference
score minus the chosen rule) plus (mean of the chosen rule on the cheap sample), whenever this sum is
in `[0,1]`. -/
theorem coverage_two_laws {J ι : Type*} [Fintype J] [Fintype ι] (P : Measure (Pair J))
    (H : Measure (J → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure H] (hP : Bounded P)
    (g : ι → (J → ℝ) → ℝ) (hg : ∀ i, Measurable (g i)) (h01 : ∀ i z, g i z ∈ Icc (0 : ℝ) 1)
    (A : Multiset (Pair J) → ι) (hA : MeasurableLearner A) (n M : ℕ) (hM : 1 ≤ M) (α : ℝ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin M => H)).real
      {q | Unmoved A q.1 ∧
        ∫ p, (p.2 - g (A (sample q.1 Finset.univ)) p.1) ∂P +
          ∫ z, g (A (sample q.1 Finset.univ)) z ∂H ∈ Icc (0 : ℝ) 1 ∧
        ¬ ((reuseInterval α g A q.1 q.2).1 ≤
            ∫ p, (p.2 - g (A (sample q.1 Finset.univ)) p.1) ∂P +
              ∫ z, g (A (sample q.1 Finset.univ)) z ∂H ∧
          ∫ p, (p.2 - g (A (sample q.1 Finset.univ)) p.1) ∂P +
              ∫ z, g (A (sample q.1 Finset.univ)) z ∂H ≤ (reuseInterval α g A q.1 q.2).2)} ≤ α := by
  have h0 := hα.1
  have hY : ∀ᵐ p ∂P, p.2 ∈ Icc (0 : ℝ) 1 := hP.mono fun p hp => hp.2
  have hgm : ∀ i, Measurable fun p : Pair J => g i p.1 := fun i => (hg i).comp measurable_fst
  let loss : ι → Pair J → ℝ := fun i p => min 1 |p.2 - g i p.1|
  have hlm : ∀ i, Measurable (loss i) := fun i =>
    measurable_const.min ((measurable_snd.sub (hgm i)).abs)
  have hl01 : ∀ i p, loss i p ∈ Icc (0 : ℝ) 1 := fun i p =>
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hbias : ∀ i, |∫ p, (p.2 - g i p.1) ∂P| ≤ ∫ p, loss i p ∂P := by
    intro i
    refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae ?_))
    filter_upwards [hY] with p hp
    have h2 := h01 i p.1
    exact (min_eq_right (abs_le.2 ⟨by linarith [hp.1, h2.2], by linarith [hp.2, h2.1]⟩)).symm
  set μ := Measure.pi fun _ : Fin n => P
  set ν := Measure.pi fun _ : Fin M => H
  let B1 : Set (Fin n → Pair J) := {x | Unmoved A x ∧
    (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (α / 2 * (n + 1)) <
      ∫ p, loss (A (sample x Finset.univ)) p ∂P}
  let B2 : Set ((Fin n → Pair J) × (Fin M → J → ℝ)) :=
    {q | √(Real.log (8 / α) / (2 * M)) < |center g A q.1 q.2 -
      ∫ z, g (A (sample q.1 Finset.univ)) z ∂H|}
  have b1 : μ.real B1 ≤ α / 2 := deletion_bound P A hA loss hlm hl01 n (α / 2) (by positivity)
  have mB2 : MeasurableSet B2 := by
    have : B2 = ⋃ i, (Prod.fst ⁻¹' {x | A (sample x Finset.univ) = i}) ∩
        {q : (Fin n → Pair J) × (Fin M → J → ℝ) |
          √(Real.log (8 / α) / (2 * M)) < |(∑ j, g i (q.2 j)) / M - ∫ z, g i z ∂H|} := by
      ext q
      simp [B2, center]
    rw [this]
    refine MeasurableSet.iUnion fun i => (measurable_fst (hA _ _ i)).inter ?_
    refine measurableSet_lt measurable_const ?_
    have := hg i
    fun_prop
  have b2 : (μ.prod ν).real B2 ≤ α / 4 := by
    refine prod_real_le μ ν B2 mB2 _ (by positivity) fun x => ?_
    exact hoeff_two H (g (A (sample x Finset.univ))) (hg _) (ae_of_all _ fun z => h01 _ z) M hM α hα
  have t5 : (μ.prod ν).real (B1 ×ˢ univ) = μ.real B1 := by rw [measureReal_prod_prod]; simp
  refine (measureReal_mono (s₂ := B1 ×ˢ univ ∪ B2) ?_).trans
    ((measureReal_union_le _ _).trans (by linarith))
  rintro ⟨x, u⟩ ⟨hU, hτ, hmiss⟩
  by_contra hcon
  simp only [mem_union, mem_prod, mem_univ, and_true, not_or] at hcon
  obtain ⟨hn1, hn2⟩ := hcon
  apply hmiss
  simp only [B1, mem_setOf_eq, not_and, not_lt] at hn1
  have k1 := hn1 hU
  simp only [B2, mem_setOf_eq, not_lt] at hn2
  have k2 := hbias (A (sample x Finset.univ))
  have k3 : (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (α / 2 * (n + 1)) ≤
      (totalError (g (A (sample x Finset.univ))) (sample x Finset.univ) + 1) /
        (α / 2 * (n + 1)) := by
    have : totalError (g (A (sample x Finset.univ))) (sample x Finset.univ) =
        ∑ i, |(x i).2 - g (A (sample x Finset.univ)) (x i).1| := by
      simp only [totalError, sample, Multiset.map_map]
      rfl
    rw [this]
    gcongr
    exact min_le_right _ _
  have k4 := abs_le.1 (k2.trans (k1.trans k3))
  have k5 := abs_le.1 hn2
  have k6 : radius α g A M x = (totalError (g (A (sample x Finset.univ)))
    (sample x Finset.univ) + 1) / (α / 2 * (n + 1)) + √(Real.log (8 / α) / (2 * M)) := rfl
  simp only [reuseInterval, if_pos hU]
  refine ⟨max_le hτ.1 ?_, le_min hτ.2 ?_⟩
  · linarith [k4.1, k4.2, k5.1, k5.2]
  · linarith [k4.1, k4.2, k5.1, k5.2]

lemma totalError_sample {J : Type*} (f : (J → ℝ) → ℝ) {n : ℕ} (x : Fin n → Pair J)
    (s : Finset (Fin n)) : totalError f (sample x s) = ∑ i ∈ s, |(x i).2 - f (x i).1| := by
  simp only [totalError, sample, Multiset.map_map]
  rfl

/-- If no deletion changes the fit, the cross-prediction estimate lies in the interval before it is
cut to `[0,1]`. -/
theorem estimate_inside {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (hn : 1 ≤ n) (x : Fin n → Pair J) (u : Fin M → J → ℝ) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : Unmoved A x) : |crossEstimate g A x u - center g A x u| ≤ radius α g A M x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨h0, h1⟩ := hα
  unfold crossEstimate center radius
  rw [totalError_sample]
  simp only [h _]
  set f := g (A (sample x Finset.univ))
  have e1 : ∀ j, (∑ _i : Fin n, f (u j)) / (n : ℝ) = f (u j) := by
    intro j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp only [e1, add_sub_cancel_right]
  have h2 : |∑ i, ((x i).2 - f (x i).1)| ≤ ∑ i, |(x i).2 - f (x i).1| :=
    Finset.abs_sum_le_sum_abs _ _
  set a := ∑ i, |(x i).2 - f (x i).1|
  have ha : 0 ≤ a := Finset.sum_nonneg fun i _ => abs_nonneg _
  have h3 : a / n ≤ (a + 1) / (α / 2 * (n + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : α / 2 * (n + 1) ≤ n := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n)]
  have h4 := Real.sqrt_nonneg (Real.log (8 / α) / (2 * M))
  have h5 : |∑ i, ((x i).2 - f (x i).1)| / n ≤ a / n := by gcongr
  linarith

lemma measurable_totalError {J : Type*} [Fintype J] (f : (J → ℝ) → ℝ) (hf : Measurable f) {n : ℕ}
    (s : Finset (Fin n)) : Measurable fun x : Fin n → Pair J => totalError f (sample x s) := by
  simp only [totalError_sample]
  fun_prop

/-- Least-error learners exist for every finite list of measurable rules. -/
theorem best_learner_exists {J ι : Type*} [Fintype J] [Fintype ι] [Nonempty ι]
    (g : ι → (J → ℝ) → ℝ) (hg : ∀ i, Measurable (g i)) :
    ∃ A : Multiset (Pair J) → ι, IsBest g A ∧ MeasurableLearner A := by
  classical
  let F : (ι → ι → Prop) → ι := fun r => if h : ∃ a, ∀ i, r a i then h.choose
    else Classical.arbitrary ι
  let R : Multiset (Pair J) → ι → ι → Prop := fun D a b => totalError (g a) D ≤ totalError (g b) D
  refine ⟨fun D => F (R D), ?_, ?_⟩
  · intro D i
    have h : ∃ a, ∀ i, R D a i := Finite.exists_min fun a => totalError (g a) D
    have : F (R D) = h.choose := dif_pos h
    simp only [this]
    exact h.choose_spec i
  · intro n s i
    have hR : Measurable fun x : Fin n → Pair J => R (sample x s) := by
      refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
      refine measurableSet_setOf.1 ?_
      exact measurableSet_le (measurable_totalError _ (hg a) s) (measurable_totalError _ (hg b) s)
    exact hR (MeasurableSet.of_discrete (s := {r | F r = i}))

/-! ### Panels of nearly identical judges -/

/-- The judges: one plain judge `none`, and for each of `k + 1` hidden features a judge that comes in
`c + 1` identical copies. -/
abbrev Judges (k c : ℕ) := Option (Fin (k + 1) × Fin (c + 1))

/-- All judges give the same base score, 1/4 or 1/2; those of feature `i` add `ε` if it is present. -/
def scores {k c : ℕ} (ε : ℝ) (ω : Bool × (Fin (k + 1) → Bool)) : Judges k c → ℝ
  | none => if ω.1 then 1 / 2 else 1 / 4
  | some (i, _) => (if ω.1 then 1 / 2 else 1 / 4) + if ω.2 i then ε else 0

open Classical in
/-- The rule for a set `s` of features: compare judges with the plain judge, and answer 1 if an odd
number of the features `0` and `i + 1`, `i ∈ s`, is present. -/
def parityRule {k c : ℕ} (s : Finset (Fin k)) (z : Judges k c → ℝ) : ℝ :=
  if Odd ((insert 0 (s.image Fin.succ)).filter fun i => z none < z (some (i, 0))).card then 1 else 0

/-- The base score and the features are independent fair coins, and the reference score is given by
the rule for `s`. -/
def panel (k c : ℕ) (ε : ℝ) (s : Finset (Fin k)) : Measure (Pair (Judges k c)) :=
  ((Fintype.card (Bool × (Fin (k + 1) → Bool)) : ENNReal)⁻¹ • Measure.count).map
    fun ω : Bool × (Fin (k + 1) → Bool) => (scores ε ω, parityRule s (scores (c := c) ε ω))

/-- The number of features used with `n` reference observations. -/
def features (n : ℕ) : ℕ := n - 4 * Nat.clog 2 n

/-- Honest splitting: `m` reference observations train any rule `f`; the other `r` and `M` cheap
observations give an interval. After training it has to cover (mean of the reference score minus `f`)
plus (mean of `f` on the cheap sample) with probability at least `1 - α`, for all laws of the two
samples, whenever this sum is in `[0,1]`. Adding valid intervals for the two means, cut to `[0,1]`, is
of this form. -/
structure HonestSplit (J : Type*) [Fintype J] (m r M : ℕ) (α : ℝ) where
  train : (Fin m → Pair J) → (J → ℝ) → ℝ
  train_measurable : ∀ D, Measurable (train D)
  train_mem : ∀ D z, train D z ∈ Icc (0 : ℝ) 1
  interval : ((J → ℝ) → ℝ) → (Fin r → Pair J) → (Fin M → J → ℝ) → ℝ × ℝ
  honest : ∀ f : (J → ℝ) → ℝ, Measurable f → (∀ z, f z ∈ Icc (0 : ℝ) 1) →
    ∀ (P : Measure (Pair J)) (H : Measure (J → ℝ)) [IsProbabilityMeasure P]
      [IsProbabilityMeasure H], Bounded P → (∀ᵐ z ∂H, ∀ j, z j ∈ Icc (0 : ℝ) 1) →
      ∫ p, (p.2 - f p.1) ∂P + ∫ z, f z ∂H ∈ Icc (0 : ℝ) 1 →
      1 - α ≤ ((Measure.pi fun _ : Fin r => P).prod (Measure.pi fun _ : Fin M => H)).real
        {q | (interval f q.1 q.2).1 ≤ ∫ p, (p.2 - f p.1) ∂P + ∫ z, f z ∂H ∧
          ∫ p, (p.2 - f p.1) ∂P + ∫ z, f z ∂H ≤ (interval f q.1 q.2).2}

/-- The expected length of a split's interval under the law `P`. -/
def splitLength {J : Type*} [Fintype J] {m r M : ℕ} {α : ℝ} (S : HonestSplit J m r M α)
    (P : Measure (Pair J)) : ℝ :=
  ∫ q, length (S.interval (S.train q.1) q.2.1 q.2.2) ∂((Measure.pi fun _ : Fin m => P).prod
    ((Measure.pi fun _ : Fin r => P).prod (Measure.pi fun _ : Fin M => P.map Prod.fst)))

/-- The expected length of our interval under the law `P`. -/
def reuseLength {J ι : Type*} [Fintype J] (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι)
    (n M : ℕ) (P : Measure (Pair J)) : ℝ :=
  ∫ q, length (reuseInterval α g A q.1 q.2) ∂((Measure.pi fun _ : Fin n => P).prod
    (Measure.pi fun _ : Fin M => P.map Prod.fst))

/-! ### Finitely supported laws -/

lemma map_apply_fin {W Y : Type*} [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure W) (Φ : W → Y) (E : Set Y) :
    μ.map Φ E = μ (Φ ⁻¹' E) := by
  have hΦ : Measurable Φ := measurable_of_finite Φ
  refine le_antisymm ?_ (Measure.le_map_apply hΦ.aemeasurable E)
  have hf : (range Φ).Finite := finite_range Φ
  have m1 : MeasurableSet (E ∩ range Φ) := (hf.subset inter_subset_right).measurableSet
  have m2 : MeasurableSet (range Φ)ᶜ := hf.measurableSet.compl
  calc μ.map Φ E ≤ μ.map Φ ((E ∩ range Φ) ∪ (range Φ)ᶜ) := by
        refine measure_mono fun y hy => ?_
        by_cases h : y ∈ range Φ
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr h
    _ ≤ μ.map Φ (E ∩ range Φ) + μ.map Φ (range Φ)ᶜ := measure_union_le _ _
    _ = μ (Φ ⁻¹' (E ∩ range Φ)) + μ (Φ ⁻¹' (range Φ)ᶜ) := by
        rw [Measure.map_apply hΦ m1, Measure.map_apply hΦ m2]
    _ = μ (Φ ⁻¹' E) := by simp

lemma ae_map_fin {W Y : Type*} [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure W) (Φ : W → Y) (p : Y → Prop)
    (h : ∀ w, p (Φ w)) : ∀ᵐ y ∂(μ.map Φ), p y := by
  rw [ae_iff, map_apply_fin]
  have : Φ ⁻¹' {a | ¬p a} = ∅ := by
    ext w
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun h' => h' (h w)
  rw [this, measure_empty]

lemma integral_map_fin {W Y : Type*} [Finite W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure W) (Φ : W → Y) (g : Y → ℝ) :
    ∫ y, g y ∂(μ.map Φ) = ∫ w, g (Φ w) ∂μ := by
  have hΦ : Measurable Φ := measurable_of_finite Φ
  refine integral_map hΦ.aemeasurable ⟨(range Φ).indicator g, ?_, ?_⟩
  · refine Measurable.stronglyMeasurable ?_
    refine (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne ?_
    refine (finite_range Φ).countable.mono fun y hy => ?_
    by_contra h
    exact hy (by simp [indicator_of_notMem h])
  · have : ∀ᵐ y ∂(μ.map Φ), y ∈ range Φ := ae_map_fin μ Φ (· ∈ range Φ) fun w => mem_range_self w
    exact this.mono fun y hy => (indicator_of_mem hy g).symm

/-- The law on a finite type with the given weights. -/
def wm {W : Type*} [Fintype W] [MeasurableSpace W] (p : W → ℝ) : Measure W :=
  ∑ w, ENNReal.ofReal (p w) • Measure.dirac w

section wm
variable {W V : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

lemma wm_singleton (p : W → ℝ) (w : W) : wm p {w} = ENNReal.ofReal (p w) := by
  classical
  simp only [wm, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply, indicator_apply, mem_singleton_iff, Pi.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

instance wm_finite (p : W → ℝ) : IsFiniteMeasure (wm p) := by
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [wm_singleton]
  exact ENNReal.sum_lt_top.2 fun w _ => ENNReal.ofReal_lt_top

lemma integral_wm (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (g : W → ℝ) :
    ∫ w, g w ∂(wm p) = ∑ w, p w * g w := by
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [measureReal_def, wm_singleton, ENNReal.toReal_ofReal (hp w), smul_eq_mul]

lemma prob_wm (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (h1 : ∑ w, p w = 1) : IsProbabilityMeasure (wm p) := by
  refine ⟨?_⟩
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp only [wm_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => hp w, h1, ENNReal.ofReal_one]

lemma real_wm (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (E : Set W) [DecidablePred (· ∈ E)] :
    (wm p).real E = ∑ w, if w ∈ E then p w else 0 := by
  have : (wm p).real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂(wm p) := by
    rw [integral_indicator_const _ (toFinite E).measurableSet]; simp
  rw [this, integral_wm p hp]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w ∈ E <;> simp [h]

lemma pi_wm (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (r : ℕ) :
    (Measure.pi fun _ : Fin r => wm p) = wm fun x : Fin r → W => ∏ i, p (x i) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.pi_singleton, wm_singleton, ENNReal.ofReal_prod_of_nonneg fun i _ => hp _]
  simp only [wm_singleton]

lemma prod_wm (p : W → ℝ) (q : V → ℝ) (hp : ∀ w, 0 ≤ p w) :
    (wm p).prod (wm q) = wm fun x : W × V => p x.1 * q x.2 := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [← Prod.mk.eta (p := x), ← singleton_prod_singleton, Measure.prod_prod, singleton_prod_singleton,
    wm_singleton, wm_singleton, wm_singleton, ENNReal.ofReal_mul (hp _)]

omit [MeasurableSpace W] [MeasurableSingletonClass W] in
lemma sum_prod_pow (p : W → ℝ) (r : ℕ) : ∑ x : Fin r → W, ∏ i, p (x i) = (∑ w, p w) ^ r :=
  (Fintype.sum_pow p r).symm

lemma pi_map_wm {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y] (p : W → ℝ)
    (hp : ∀ w, 0 ≤ p w) (Φ : W → Y) (r : ℕ) :
    (Measure.pi fun _ : Fin r => (wm p).map Φ) =
      (wm fun x : Fin r → W => ∏ i, p (x i)).map fun x i => Φ (x i) := by
  rw [← pi_wm p hp r]
  exact (Measure.pi_map_pi (μ := fun _ : Fin r => wm p) (f := fun _ => Φ)
    fun _ => (measurable_of_finite Φ).aemeasurable).symm

/-- the law of the two samples -/
lemma samples_wm {Y Z : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w)
    (h : V → ℝ) (hh : ∀ v, 0 ≤ h v) (Φ : W → Y) (Ψ : V → Z) (r M : ℕ) :
    (Measure.pi fun _ : Fin r => (wm p).map Φ).prod (Measure.pi fun _ : Fin M => (wm h).map Ψ) =
      (wm fun x : (Fin r → W) × (Fin M → V) => (∏ i, p (x.1 i)) * ∏ j, h (x.2 j)).map
        fun x => (fun i => Φ (x.1 i), fun j => Ψ (x.2 j)) := by
  rw [pi_map_wm p hp Φ r, pi_map_wm h hh Ψ M, Measure.map_prod_map _ _ (measurable_of_finite _)
    (measurable_of_finite _), prod_wm _ _ fun x => Finset.prod_nonneg fun i _ => hp _]
  rfl

lemma uniform_eq_wm : ((Fintype.card W : ENNReal)⁻¹ • Measure.count : Measure W) =
    wm fun _ => (Fintype.card W : ℝ)⁻¹ := by
  refine Measure.ext_of_singleton fun w => ?_
  have : Nonempty W := ⟨w⟩
  have h : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  rw [wm_singleton, ENNReal.ofReal_inv_of_pos h]
  simp

end wm

lemma integral_prod_fin {W V Y Z : Type*} [Fintype W] [MeasurableSpace W]
    [MeasurableSingletonClass W] [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (p : W → ℝ) (hp : ∀ w, 0 ≤ p w) (h : V → ℝ) (hh : ∀ v, 0 ≤ h v)
    (Φ : W → Y) (Ψ : V → Z) (G : Y × Z → ℝ) :
    ∫ q, G q ∂(((wm p).map Φ).prod ((wm h).map Ψ)) =
      ∑ w, p w * ∫ z, G (Φ w, z) ∂((wm h).map Ψ) := by
  rw [Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _), integral_map_fin,
    prod_wm _ _ hp, integral_wm _ fun x => mul_nonneg (hp _) (hh _), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_map_fin, integral_wm _ hh, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by simp only [Prod.map]; ring

/-! ### Length is at least coverage times width -/

lemma length_ge {T : Type*} [Finite T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (ν : Measure T) [IsFiniteMeasure ν] (I : T → ℝ × ℝ) (a b c : ℝ) (hab : a ≤ b) (_hc : 0 ≤ c)
    (h : ∀ θ ∈ Icc a b, c ≤ ν.real {t | (I t).1 ≤ θ ∧ θ ≤ (I t).2}) :
    (b - a) * c ≤ ∫ t, length (I t) ∂ν := by
  have hI : Measurable I := measurable_of_finite I
  let E : Set (T × ℝ) := {q | (I q.1).1 ≤ q.2 ∧ q.2 ≤ (I q.1).2}
  have hE : MeasurableSet E :=
    (measurableSet_le (measurable_fst.comp (hI.comp measurable_fst)) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_snd.comp (hI.comp measurable_fst)))
  have h1 := Measure.prod_apply (μ := ν) (ν := volume.restrict (Icc a b)) hE
  have h2 := Measure.prod_apply_symm (μ := ν) (ν := volume.restrict (Icc a b)) hE
  have u : (ν.prod (volume.restrict (Icc a b))) E ≤ ENNReal.ofReal (∫ t, length (I t) ∂ν) := by
    have hlen : 0 ≤ᵐ[ν] fun t => length (I t) := ae_of_all _ fun t => le_max_left _ _
    rw [h1, ofReal_integral_eq_lintegral_ofReal Integrable.of_finite hlen]
    refine lintegral_mono fun t => ?_
    calc (volume.restrict (Icc a b)) (Prod.mk t ⁻¹' E) ≤ volume (Prod.mk t ⁻¹' E) :=
          Measure.restrict_apply_le _ _
      _ = volume (Icc (I t).1 (I t).2) := rfl
      _ = ENNReal.ofReal ((I t).2 - (I t).1) := Real.volume_Icc
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have l : ENNReal.ofReal ((b - a) * c) ≤ (ν.prod (volume.restrict (Icc a b))) E := by
    rw [h2]
    calc ENNReal.ofReal ((b - a) * c) = ∫⁻ _θ in Icc a b, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by linarith), mul_comm]
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Icc fun θ hθ => ?_
          rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
          exact h θ hθ
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun t => le_max_left _ _)).1 (l.trans u)

/-! ### Change of law -/

open Classical in
lemma miss_bound {W T : Type*} [Fintype W] [Fintype T] (p q : W → ℝ) (h : T → ℝ)
    (hq : ∀ w, 0 ≤ q w) (hh : ∀ t, 0 ≤ h t) (h1 : ∑ t, h t = 1)
    (hpq : ∀ w, q w = 0 → p w = 0) (K : ℝ) (hK : ∑ w, p w ^ 2 / q w ≤ K) (r : ℕ)
    (E : Set ((Fin r → W) × T)) (α : ℝ) (hα : 0 ≤ α)
    (hE : (∑ x, if x ∈ E then (∏ i, q (x.1 i)) * h x.2 else 0) ≤ α) :
    (∑ x, if x ∈ E then (∏ i, p (x.1 i)) * h x.2 else 0) ^ 2 ≤ α * K ^ r := by
  have hg : ∀ w, 0 ≤ p w ^ 2 / q w := fun w => div_nonneg (sq_nonneg _) (hq w)
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (Finset.univ : Finset ((Fin r → W) × T))
    (r := fun x => if x ∈ E then (∏ i, p (x.1 i)) * h x.2 else 0)
    (f := fun x => if x ∈ E then (∏ i, q (x.1 i)) * h x.2 else 0)
    (g := fun x => (∏ i, p (x.1 i) ^ 2 / q (x.1 i)) * h x.2)
    (fun x _ => by
      split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun i _ => hq _) (hh _)
      · exact le_rfl)
    (fun x _ => mul_nonneg (Finset.prod_nonneg fun i _ => hg _) (hh _))
    (fun x _ => by
      split_ifs
      · have : (∏ i, q (x.1 i)) * ∏ i, p (x.1 i) ^ 2 / q (x.1 i) = (∏ i, p (x.1 i)) ^ 2 := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases h0 : q (x.1 i) = 0
          · simp [h0, hpq _ h0]
          · field_simp
        rw [mul_pow, ← this]
        ring
      · simp)
  have hs : ∑ x : (Fin r → W) × T, (∏ i, p (x.1 i) ^ 2 / q (x.1 i)) * h x.2 =
      (∑ w, p w ^ 2 / q w) ^ r := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, h1, mul_one]
    exact (Fintype.sum_pow (fun w => p w ^ 2 / q w) r).symm
  rw [hs] at cs
  refine cs.trans (mul_le_mul hE ?_ (pow_nonneg (Finset.sum_nonneg fun w _ => hg w) _) hα)
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun w _ => hg w) hK r

/-! ### Signs -/

/-- the sign of a set of features -/
def sg {m : ℕ} (T : Finset (Fin m)) (w : Fin m → Bool) : ℝ := ∏ i ∈ T, if w i then -1 else 1

lemma sg_mul_self {m : ℕ} (T : Finset (Fin m)) (w : Fin m → Bool) : sg T w * sg T w = 1 := by
  unfold sg
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => by split_ifs <;> norm_num

/-- flip one feature -/
def flip {m : ℕ} (j : Fin m) (w : Fin m → Bool) : Fin m → Bool := Function.update w j (!w j)

lemma flip_flip {m : ℕ} (j : Fin m) (w : Fin m → Bool) : flip j (flip j w) = w := by
  simp [flip]

lemma sg_flip_mem {m : ℕ} (T : Finset (Fin m)) (j : Fin m) (hj : j ∈ T) (w : Fin m → Bool) :
    sg T (flip j w) = -sg T w := by
  unfold sg
  rw [← Finset.mul_prod_erase T _ hj, ← Finset.mul_prod_erase T _ hj, ← neg_mul]
  congr 1
  · simp only [flip, Function.update_self]
    cases w j <;> simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma sg_flip_notMem {m : ℕ} (T : Finset (Fin m)) (j : Fin m) (hj : j ∉ T) (w : Fin m → Bool) :
    sg T (flip j w) = sg T w := by
  unfold sg
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := by
    rintro rfl
    exact hj hi
  rw [flip, Function.update_of_ne hij]

lemma sum_eq_zero_of_flip {m : ℕ} (j : Fin m) (f : (Fin m → Bool) → ℝ)
    (h : ∀ w, f (flip j w) = -f w) : ∑ w, f w = 0 := by
  have h1 : ∑ w, f (flip j w) = ∑ w, f w :=
    Equiv.sum_comp (Function.Involutive.toPerm (flip j) (flip_flip j)) f
  have h2 : ∑ w, f (flip j w) = -∑ w, f w := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => h w
  linarith

lemma sum_sg_mul {m : ℕ} (T T' : Finset (Fin m)) (h : T ≠ T') : ∑ w, sg T w * sg T' w = 0 := by
  have : ∃ j, ¬(j ∈ T ↔ j ∈ T') := by
    by_contra hc
    push Not at hc
    exact h (Finset.ext hc)
  obtain ⟨j, hj⟩ := this
  refine sum_eq_zero_of_flip j _ fun w => ?_
  by_cases h1 : j ∈ T
  · have h2 : j ∉ T' := fun h2 => hj ⟨fun _ => h2, fun _ => h1⟩
    rw [sg_flip_mem T j h1, sg_flip_notMem T' j h2]; ring
  · have h2 : j ∈ T' := by
      by_contra h2
      exact hj ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    rw [sg_flip_mem T' j h2, sg_flip_notMem T j h1]; ring

/-- the features used by the rule `s` -/
def feat {k : ℕ} (s : Finset (Fin k)) : Finset (Fin (k + 1)) := insert 0 (s.image Fin.succ)

lemma feat_inj {k : ℕ} {s t : Finset (Fin k)} (h : feat s = feat t) : s = t := by
  ext i
  have := Finset.ext_iff.1 h i.succ
  simpa [feat, Fin.succ_ne_zero] using this

/-- the sign of the rule `s`: `1` when the rule answers 1 -/
def chi {k : ℕ} (s : Finset (Fin k)) (ω : Bool × (Fin (k + 1) → Bool)) : ℝ := -sg (feat s) ω.2

lemma chi_mul_self {k : ℕ} (s : Finset (Fin k)) (ω : Bool × (Fin (k + 1) → Bool)) :
    chi s ω * chi s ω = 1 := by
  simp [chi, sg_mul_self]

lemma chi_cases {k : ℕ} (s : Finset (Fin k)) (ω : Bool × (Fin (k + 1) → Bool)) :
    chi s ω = 1 ∨ chi s ω = -1 := mul_self_eq_one_iff.1 (chi_mul_self s ω)

lemma sum_chi {k : ℕ} (s : Finset (Fin k)) : ∑ ω, chi s ω = 0 := by
  have h := sum_sg_mul (feat s) ∅ (by simp [feat])
  simp only [sg, Finset.prod_empty, mul_one] at h
  simp only [Fintype.sum_prod_type, chi, sg, Finset.sum_neg_distrib, h]
  simp

lemma sum_chi_mul {k : ℕ} (s t : Finset (Fin k)) (hst : s ≠ t) : ∑ ω, chi s ω * chi t ω = 0 := by
  have h := sum_sg_mul (feat s) (feat t) (fun h => hst (feat_inj h))
  simp only [Fintype.sum_prod_type, chi, neg_mul_neg, h]
  simp

lemma parityRule_scores {k c : ℕ} (s : Finset (Fin k)) (ε : ℝ) (hε : 0 < ε)
    (ω : Bool × (Fin (k + 1) → Bool)) :
    parityRule s (scores (c := c) ε ω) = (1 + chi s ω) / 2 := by
  classical
  have h1 : ∀ i : Fin (k + 1), (scores (c := c) ε ω none < scores (c := c) ε ω (some (i, 0))) ↔
      ω.2 i = true := by
    intro i
    simp only [scores, lt_add_iff_pos_right]
    cases ω.2 i <;> simp [hε]
  have h2 : chi s ω = -(-1) ^ ((feat s).filter fun i => ω.2 i = true).card := by
    simp only [chi, sg]
    rw [Finset.prod_ite]
    simp
  have h3 : parityRule s (scores (c := c) ε ω) =
      if Odd ((feat s).filter fun i => ω.2 i = true).card then 1 else 0 := by
    unfold parityRule feat
    simp only [h1]
  rw [h3, h2]
  split_ifs with h
  · rw [h.neg_one_pow]; norm_num
  · rw [(Nat.not_odd_iff_even.1 h).neg_one_pow]; norm_num

lemma scores_mem {k c : ℕ} (ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (ω : Bool × (Fin (k + 1) → Bool))
    (j : Judges k c) : scores ε ω j ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hε
  rcases j with _ | ⟨i, _⟩
  · simp only [scores]; split_ifs <;> constructor <;> linarith
  · simp only [scores]; split_ifs <;> constructor <;> linarith

lemma parityRule_mem {k c : ℕ} (s : Finset (Fin k)) (z : Judges k c → ℝ) :
    parityRule s z ∈ Icc (0 : ℝ) 1 := by
  unfold parityRule
  split_ifs <;> simp

/-! ### Growth -/

lemma clog_le (n : ℕ) : Nat.clog 2 n ≤ 2 * Nat.sqrt n := by
  refine Nat.clog_le_of_le_pow ?_
  have h1 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h2 : Nat.sqrt n + 1 ≤ 2 ^ Nat.sqrt n := Nat.lt_two_pow_self
  calc n ≤ (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := h1.le
    _ ≤ 2 ^ Nat.sqrt n * 2 ^ Nat.sqrt n := Nat.mul_le_mul h2 h2
    _ = 2 ^ (2 * Nat.sqrt n) := by rw [two_mul, pow_add]

lemma features_add (n : ℕ) (hn : 64 ≤ n) : features n + 4 * Nat.clog 2 n = n := by
  have h1 := clog_le n
  have h2 : 8 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have h3 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h4 : 8 * Nat.sqrt n ≤ n := (Nat.mul_le_mul_right _ h2).trans h3
  unfold features
  omega

/-! ### The panel as a finite law -/

/-- the uniform weights -/
def unif (k : ℕ) : Bool × (Fin (k + 1) → Bool) → ℝ :=
  fun _ => (Fintype.card (Bool × (Fin (k + 1) → Bool)) : ℝ)⁻¹

lemma unif_pos (k : ℕ) (ω) : 0 < unif k ω := by
  unfold unif
  have : 0 < Fintype.card (Bool × (Fin (k + 1) → Bool)) := Fintype.card_pos
  positivity

lemma sum_unif (k : ℕ) : ∑ ω, unif k ω = 1 := by
  unfold unif
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

lemma sum_unif_chi {k : ℕ} (s : Finset (Fin k)) : ∑ ω, unif k ω * chi s ω = 0 := by
  unfold unif
  rw [← Finset.mul_sum, sum_chi, mul_zero]

lemma sum_unif_chi_mul {k : ℕ} (s t : Finset (Fin k)) :
    ∑ ω, unif k ω * (chi s ω * chi t ω) = if s = t then 1 else 0 := by
  split_ifs with h
  · subst h
    simp only [chi_mul_self, mul_one, sum_unif]
  · unfold unif
    rw [← Finset.mul_sum, sum_chi_mul s t h, mul_zero]

/-- one observation of the panel -/
def pt (k c : ℕ) (ε : ℝ) (s : Finset (Fin k)) (ω : Bool × (Fin (k + 1) → Bool)) :
    Pair (Judges k c) := (scores ε ω, parityRule s (scores (c := c) ε ω))

lemma panel_eq (k c : ℕ) (ε : ℝ) (s : Finset (Fin k)) :
    panel k c ε s = (wm (unif k)).map (pt k c ε s) := by
  unfold panel
  rw [uniform_eq_wm]
  rfl

lemma panel_fst (k c : ℕ) (ε : ℝ) (s : Finset (Fin k)) :
    (panel k c ε s).map Prod.fst = (wm (unif k)).map (scores (k := k) (c := c) ε) := by
  rw [panel_eq, Measure.map_map measurable_fst (measurable_of_finite _)]
  rfl

/-! ### Our interval is short -/

/-- some other rule makes at most one error -/
def Bad {k n : ℕ} (s : Finset (Fin k)) (a : Fin n → Bool × (Fin (k + 1) → Bool)) : Prop :=
  ∃ t, t ≠ s ∧ ∃ i₀ : Fin n, ∀ i, i = i₀ ∨ chi t (a i) = chi s (a i)

open Classical in
lemma agree_half {k : ℕ} (s t : Finset (Fin k)) (h : t ≠ s) :
    ∑ ω, unif k ω * (if chi t ω = chi s ω then 1 else 0) = 1 / 2 := by
  have h1 : ∀ ω, unif k ω * (if chi t ω = chi s ω then (1 : ℝ) else 0) =
      (unif k ω + unif k ω * (chi t ω * chi s ω)) / 2 := by
    intro ω
    rcases chi_cases t ω with h1 | h1 <;> rcases chi_cases s ω with h2 | h2 <;> rw [h1, h2] <;>
      norm_num
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_add_distrib, sum_unif, sum_unif_chi_mul, if_neg h]
  norm_num

open Classical in
lemma bad_prob {k n : ℕ} (s : Finset (Fin k)) :
    ∑ a : Fin n → Bool × (Fin (k + 1) → Bool), (∏ i, unif k (a i)) * (if Bad s a then 1 else 0) ≤
      2 ^ k * (n * (1 / 2) ^ (n - 1)) := by
  let f : Finset (Fin k) → Fin n → (Fin n → Bool × (Fin (k + 1) → Bool)) → ℝ := fun t i₀ a =>
    if t = s then 0 else
      ∏ i, (unif k (a i) * if i = i₀ ∨ chi t (a i) = chi s (a i) then 1 else 0)
  have hf : ∀ t i₀ a, 0 ≤ f t i₀ a := by
    intro t i₀ a
    simp only [f]
    split_ifs
    · exact le_rfl
    · refine Finset.prod_nonneg fun i _ => mul_nonneg (unif_pos k _).le ?_
      split_ifs <;> norm_num
  have h1 : ∀ a, (∏ i, unif k (a i)) * (if Bad s a then 1 else 0) ≤ ∑ t, ∑ i₀, f t i₀ a := by
    intro a
    by_cases hb : Bad s a
    · obtain ⟨t, hts, i₀, hi⟩ := id hb
      have e : (∏ i, unif k (a i)) * (if Bad s a then 1 else 0) = f t i₀ a := by
        simp only [f, if_neg hts, if_pos hb, mul_one]
        exact Finset.prod_congr rfl fun i _ => by rw [if_pos (hi i), mul_one]
      rw [e]
      calc f t i₀ a ≤ ∑ i₀, f t i₀ a :=
            Finset.single_le_sum (f := fun i₀ => f t i₀ a) (fun i _ => hf t i a) (Finset.mem_univ i₀)
        _ ≤ _ := Finset.single_le_sum (f := fun t => ∑ i₀, f t i₀ a)
            (fun t _ => Finset.sum_nonneg fun i _ => hf t i a) (Finset.mem_univ t)
    · rw [if_neg hb, mul_zero]
      exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => hf t i a
  have h2 : ∀ t i₀, ∑ a, f t i₀ a ≤ (1 / 2) ^ (n - 1) := by
    intro t i₀
    by_cases hts : t = s
    · simp only [f, if_pos hts, Finset.sum_const_zero]
      positivity
    · simp only [f, if_neg hts]
      rw [← Fintype.prod_sum fun (i : Fin n) ω =>
        unif k ω * if i = i₀ ∨ chi t ω = chi s ω then (1 : ℝ) else 0]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have e0 : ∑ ω, unif k ω * (if i₀ = i₀ ∨ chi t ω = chi s ω then (1 : ℝ) else 0) = 1 := by
        simp [sum_unif]
      have e1 : ∀ i ∈ Finset.univ.erase i₀,
          ∑ ω, unif k ω * (if i = i₀ ∨ chi t ω = chi s ω then (1 : ℝ) else 0) = 1 / 2 := by
        intro i hi
        have hne := Finset.ne_of_mem_erase hi
        simp only [hne, false_or]
        exact agree_half s t hts
      rw [e0, one_mul, Finset.prod_congr rfl e1, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  calc _ ≤ ∑ a, ∑ t, ∑ i₀, f t i₀ a := Finset.sum_le_sum fun a _ => h1 a
    _ = ∑ t, ∑ i₀, ∑ a, f t i₀ a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ ≤ ∑ _t : Finset (Fin k), ∑ _i₀ : Fin n, (1 / 2 : ℝ) ^ (n - 1) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i₀ _ => h2 t i₀
    _ = _ := by simp

lemma length_reuse_le_one {J ι : Type*} (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι)
    {n M : ℕ} (x : Fin n → Pair J) (u : Fin M → J → ℝ) : length (reuseInterval α g A x u) ≤ 1 := by
  unfold length reuseInterval
  refine max_le zero_le_one ?_
  split_ifs
  · linarith [le_max_left 0 (center g A x u - radius α g A M x),
      min_le_left 1 (center g A x u + radius α g A M x)]
  · linarith [le_max_left 0 ((∑ i, (x i).2) / n - √(Real.log (8 / α) / (2 * n))),
      min_le_left 1 ((∑ i, (x i).2) / n + √(Real.log (8 / α) / (2 * n)))]

lemma reuse_pointwise {k c n M : ℕ} (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε)
    (A : Multiset (Pair (Judges k c)) → Finset (Fin k)) (hA : IsBest parityRule A)
    (s : Finset (Fin k)) (a : Fin n → Bool × (Fin (k + 1) → Bool)) (u : Fin M → Judges k c → ℝ)
    (hn : 1 ≤ n) (hb : ¬Bad s a) :
    length (reuseInterval α parityRule A (fun i => pt k c ε s (a i)) u) ≤
      2 * (1 / (α / 2 * (n + 1)) + √(Real.log (8 / α) / (2 * M))) := by
  have h0 := hα.1
  set x : Fin n → Pair (Judges k c) := fun i => pt k c ε s (a i) with hx
  have herr : ∀ t i, |(x i).2 - parityRule t (x i).1| = |chi s (a i) - chi t (a i)| / 2 := by
    intro t i
    simp only [hx, pt]
    rw [parityRule_scores s ε hε, parityRule_scores t ε hε, ← abs_two (α := ℝ), ← abs_div, abs_two]
    congr 1
    ring
  have hs0 : ∀ S : Finset (Fin n), totalError (parityRule s) (sample x S) = 0 := by
    intro S
    rw [totalError_sample]
    exact Finset.sum_eq_zero fun i _ => by rw [herr]; simp
  have hbad : ∀ t, t ≠ s → ∀ i₀ : Fin n, ∃ i, i ≠ i₀ ∧ chi t (a i) ≠ chi s (a i) := by
    intro t ht i₀
    by_contra hcon
    push Not at hcon
    refine hb ⟨t, ht, i₀, fun i => ?_⟩
    by_cases hi : i = i₀
    · exact Or.inl hi
    · exact Or.inr (hcon i hi)
  have hsel : ∀ (S : Finset (Fin n)) (i₀ : Fin n), (∀ i, i ≠ i₀ → i ∈ S) → A (sample x S) = s := by
    intro S i₀ hS
    by_contra hne
    obtain ⟨i, hi, hd⟩ := hbad _ hne i₀
    have h1 := hA (sample x S) s
    rw [hs0, totalError_sample] at h1
    have h2 := Finset.single_le_sum
      (f := fun i => |(x i).2 - parityRule (A (sample x S)) (x i).1|)
      (fun i _ => abs_nonneg _) (hS i hi)
    simp only [herr] at h2 h1
    have h3 : 0 < |chi s (a i) - chi (A (sample x S)) (a i)| := abs_pos.2 (sub_ne_zero.2 hd.symm)
    linarith
  let i₁ : Fin n := ⟨0, hn⟩
  have hu : A (sample x Finset.univ) = s := hsel _ i₁ fun i _ => Finset.mem_univ i
  have hU : Unmoved A x := fun i => by
    rw [hu]
    exact hsel _ i fun j hj => Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩
  have hr : radius α parityRule A M x =
      1 / (α / 2 * (n + 1)) + √(Real.log (8 / α) / (2 * M)) := by
    unfold radius
    rw [hu, hs0, zero_add]
  unfold length reuseInterval
  rw [if_pos hU, hr]
  have hR : 0 ≤ 1 / (α / 2 * ((n : ℝ) + 1)) + √(Real.log (8 / α) / (2 * M)) := by positivity
  set R := 1 / (α / 2 * ((n : ℝ) + 1)) + √(Real.log (8 / α) / (2 * M))
  refine max_le (by linarith) ?_
  linarith [le_max_right 0 (center parityRule A x u - R), min_le_right 1 (center parityRule A x u + R)]

open Classical in
lemma reuseLength_le {k c n M : ℕ} (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε)
    (A : Multiset (Pair (Judges k c)) → Finset (Fin k)) (hA : IsBest parityRule A)
    (s : Finset (Fin k)) (hn : 1 ≤ n) : reuseLength α parityRule A n M (panel k c ε s) ≤
      2 * (1 / (α / 2 * (n + 1)) + √(Real.log (8 / α) / (2 * M))) +
        2 ^ k * (n * (1 / 2) ^ (n - 1)) := by
  have h0 := hα.1
  have hu0 : ∀ ω, 0 ≤ unif k ω := fun ω => (unif_pos k ω).le
  have hR : 0 ≤ 1 / (α / 2 * ((n : ℝ) + 1)) + √(Real.log (8 / α) / (2 * M)) := by positivity
  set R := 1 / (α / 2 * ((n : ℝ) + 1)) + √(Real.log (8 / α) / (2 * M))
  have hw : ∀ m : ℕ, ∑ x : Fin m → Bool × (Fin (k + 1) → Bool), ∏ i, unif k (x i) = 1 := by
    intro m
    rw [sum_prod_pow, sum_unif, one_pow]
  have hp0 : ∀ (m : ℕ) (x : Fin m → Bool × (Fin (k + 1) → Bool)), 0 ≤ ∏ i, unif k (x i) :=
    fun m x => Finset.prod_nonneg fun i _ => hu0 _
  unfold reuseLength
  rw [panel_fst, panel_eq, samples_wm _ hu0 _ hu0, integral_map_fin,
    integral_wm _ fun x => mul_nonneg (hp0 _ _) (hp0 _ _)]
  calc _ ≤ ∑ x : (Fin n → Bool × (Fin (k + 1) → Bool)) × (Fin M → Bool × (Fin (k + 1) → Bool)),
        ((∏ i, unif k (x.1 i)) * ∏ j, unif k (x.2 j)) * (2 * R + if Bad s x.1 then 1 else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 _ _) (hp0 _ _))
        dsimp only
        split_ifs with hb
        · exact (length_reuse_le_one _ _ _ _ _).trans (by linarith)
        · rw [add_zero]
          exact reuse_pointwise α hα ε hε A hA s x.1 _ hn hb
    _ = ∑ a : Fin n → Bool × (Fin (k + 1) → Bool),
          (∏ i, unif k (a i)) * (2 * R + if Bad s a then 1 else 0) := by
        have marg : ∀ F : (Fin n → Bool × (Fin (k + 1) → Bool)) → ℝ,
            ∑ x : (Fin n → Bool × (Fin (k + 1) → Bool)) × (Fin M → Bool × (Fin (k + 1) → Bool)),
              ((∏ i, unif k (x.1 i)) * ∏ j, unif k (x.2 j)) * F x.1 =
              ∑ a, (∏ i, unif k (a i)) * F a := by
          intro F
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only
          rw [← Finset.sum_mul, ← Finset.mul_sum, hw, mul_one]
        exact marg fun a => 2 * R + if Bad s a then 1 else 0
    _ = 2 * R + ∑ a : Fin n → Bool × (Fin (k + 1) → Bool),
          (∏ i, unif k (a i)) * (if Bad s a then 1 else 0) := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, hw, one_mul]
    _ ≤ _ := by linarith [bad_prob (n := n) s]

/-- On every one of these panels our interval has expected length of order at most `1 / n`. -/
theorem reuse_short (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M ≥ n ^ 2, ∀ (c : ℕ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ A : Multiset (Pair (Judges (features n) c)) → Finset (Fin (features n)),
        IsBest parityRule A → MeasurableLearner A → ∀ s : Finset (Fin (features n)),
          reuseLength α parityRule A n M (panel (features n) c ε s) ≤ C / n := by
  refine ⟨2 * (2 / α + √(Real.log (8 / α) / 2)) + 2, 64, ?_⟩
  intro n hn M hM c ε hε A hA _ s
  have h0 := hα.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hnp : (0 : ℝ) < n := by linarith
  have hM' : (n : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log (8 / α) :=
    Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith [hα.2])
  refine (reuseLength_le α hα ε hε.1 A hA s (by omega)).trans ?_
  have b1 : 1 / (α / 2 * ((n : ℝ) + 1)) ≤ 2 / α / n := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have b2 : √(Real.log (8 / α) / (2 * M)) ≤ √(Real.log (8 / α) / 2) / n := by
    have e : √(Real.log (8 / α) / 2) / n = √(Real.log (8 / α) / 2 / (n : ℝ) ^ 2) := by
      rw [Real.sqrt_div (by positivity : 0 ≤ Real.log (8 / α) / 2) ((n : ℝ) ^ 2),
        Real.sqrt_sq hnp.le]
    rw [e, div_div]
    refine Real.sqrt_le_sqrt ?_
    gcongr
  have b3 : (2 : ℝ) ^ features n * (n * (1 / 2) ^ (n - 1)) ≤ 2 / n := by
    have hk := features_add n hn
    have hc : (n : ℝ) ≤ 2 ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by norm_num) n
    have e1 : (2 : ℝ) ^ features n * (1 / 2) ^ (n - 1) * (2 ^ Nat.clog 2 n) ^ 4 = 2 := by
      have e2 : (2 : ℝ) ^ features n * (2 ^ Nat.clog 2 n) ^ 4 = 2 ^ n := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have e3 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      calc _ = (2 : ℝ) ^ features n * (2 ^ Nat.clog 2 n) ^ 4 * (1 / 2) ^ (n - 1) := by ring
        _ = 2 * (2 ^ (n - 1) * (1 / 2) ^ (n - 1)) := by rw [e2, e3]; ring
        _ = 2 := by rw [← mul_pow]; norm_num
    have h2 : (n : ℝ) ^ 2 ≤ (2 ^ Nat.clog 2 n) ^ 4 := by
      calc (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
        _ ≤ _ := pow_le_pow_left₀ hnp.le hc 4
    have hz : (0 : ℝ) ≤ 2 ^ features n * (1 / 2) ^ (n - 1) := by positivity
    rw [le_div_iff₀ hnp]
    calc _ = (2 : ℝ) ^ features n * (1 / 2) ^ (n - 1) * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hz
      _ = 2 := e1
  calc _ ≤ 2 * (2 / α / n + √(Real.log (8 / α) / 2) / n) + 2 / n := by linarith
    _ = _ := by ring

/-! ### Honest splits under finite laws -/

/-- the exponent in the change of law -/
def kap (α : ℝ) : ℝ := min (1 / 4) (Real.log ((1 + √α) / (2 * √α)))

lemma sqrt_mem {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : √α ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.sqrt_pos.2 hα.1, by rw [Real.sqrt_lt' one_pos]; simpa using hα.2⟩

lemma kap_pos {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) : 0 < kap α := by
  obtain ⟨h0, h1⟩ := sqrt_mem hα
  refine lt_min (by norm_num) (Real.log_pos ?_)
  rw [lt_div_iff₀ (by positivity)]
  linarith

lemma K_bound {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) (r : ℕ)
    (hr : r * x ≤ kap α) : α * (1 / (1 - x)) ^ r ≤ ((1 + √α) / 2) ^ 2 := by
  obtain ⟨b0, b1⟩ := sqrt_mem hα
  have e1 : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    rw [div_le_iff₀ (by linarith)]
    have := Real.add_one_le_exp (2 * x)
    nlinarith
  have e2 : (1 / (1 - x)) ^ r ≤ ((1 + √α) / (2 * √α)) ^ 2 := by
    calc (1 / (1 - x)) ^ r ≤ Real.exp (2 * x) ^ r :=
          pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) e1 r
      _ = Real.exp (r * x) ^ 2 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (Real.log ((1 + √α) / (2 * √α))) ^ 2 := by
          refine pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) 2
          exact hr.trans (min_le_right _ _)
      _ = _ := by rw [Real.exp_log (by positivity)]
  calc α * (1 / (1 - x)) ^ r ≤ α * ((1 + √α) / (2 * √α)) ^ 2 :=
        mul_le_mul_of_nonneg_left e2 hα.1.le
    _ = √α ^ 2 * ((1 + √α) / (2 * √α)) ^ 2 := by rw [Real.sq_sqrt hα.1.le]
    _ = _ := by field_simp

section honest
variable {J : Type*} [Fintype J] {m r M : ℕ} {α : ℝ}
  {W V : Type*} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

omit [MeasurableSpace W] [MeasurableSingletonClass W] [MeasurableSpace V]
  [MeasurableSingletonClass V] in
lemma sum_weights (q : W → ℝ) (q1 : ∑ w, q w = 1) (h : V → ℝ) (h1 : ∑ v, h v = 1) :
    ∑ x : (Fin r → W) × (Fin M → V), (∏ i, q (x.1 i)) * ∏ j, h (x.2 j) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [sum_prod_pow h, h1, one_pow]
  simp only [mul_one]
  rw [sum_prod_pow q, q1, one_pow]

open Classical in
lemma honest_fin (S : HonestSplit J m r M α) (f : (J → ℝ) → ℝ) (hf : Measurable f)
    (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1) (q : W → ℝ) (q0 : ∀ w, 0 ≤ q w) (q1 : ∑ w, q w = 1)
    (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v) (h1 : ∑ v, h v = 1) (Φ : W → Pair J) (Ψ : V → J → ℝ)
    (hΦ : ∀ w, (∀ j, (Φ w).1 j ∈ Icc (0 : ℝ) 1) ∧ (Φ w).2 ∈ Icc (0 : ℝ) 1)
    (hΨ : ∀ v j, Ψ v j ∈ Icc (0 : ℝ) 1) (θ : ℝ)
    (hθ : ∑ w, q w * ((Φ w).2 - f (Φ w).1) + ∑ v, h v * f (Ψ v) = θ) (hθ1 : θ ∈ Icc (0 : ℝ) 1) :
    1 - α ≤ ∑ x : (Fin r → W) × (Fin M → V),
      if (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2 then
          (∏ i, q (x.1 i)) * ∏ j, h (x.2 j) else 0 := by
  have := prob_wm q q0 q1
  have := prob_wm h h0 h1
  have key := S.honest f hf hf1 ((wm q).map Φ) ((wm h).map Ψ) (ae_map_fin _ _ _ hΦ)
    (ae_map_fin _ _ _ hΨ)
  rw [integral_map_fin, integral_map_fin, integral_wm _ q0, integral_wm _ h0, hθ] at key
  have key := key hθ1
  rw [samples_wm q q0 h h0, measureReal_def, map_apply_fin, ← measureReal_def,
    real_wm _ fun x => mul_nonneg (Finset.prod_nonneg fun i _ => q0 _)
      (Finset.prod_nonneg fun i _ => h0 _)] at key
  refine key.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2
  · exact (if_pos hx).trans (if_pos hx).symm
  · exact (if_neg hx).trans (if_neg hx).symm

open Classical in
lemma cover_lower (hα : α ∈ Ioo (0 : ℝ) 1) (S : HonestSplit J m r M α) (f : (J → ℝ) → ℝ)
    (hf : Measurable f)
    (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1) (p : W → ℝ) (p1 : ∑ w, p w = 1)
    (q : W → ℝ) (q0 : ∀ w, 0 ≤ q w) (q1 : ∑ w, q w = 1) (hpq : ∀ w, q w = 0 → p w = 0)
    (K : ℝ) (hK : ∑ w, p w ^ 2 / q w ≤ K) (hKr : α * K ^ r ≤ ((1 + √α) / 2) ^ 2)
    (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v) (h1 : ∑ v, h v = 1) (Φ : W → Pair J) (Ψ : V → J → ℝ)
    (hΦ : ∀ w, (∀ j, (Φ w).1 j ∈ Icc (0 : ℝ) 1) ∧ (Φ w).2 ∈ Icc (0 : ℝ) 1)
    (hΨ : ∀ v j, Ψ v j ∈ Icc (0 : ℝ) 1) (θ : ℝ)
    (hθ : ∑ w, q w * ((Φ w).2 - f (Φ w).1) + ∑ v, h v * f (Ψ v) = θ) (hθ1 : θ ∈ Icc (0 : ℝ) 1) :
    (1 - √α) / 2 ≤ ∑ x : (Fin r → W) × (Fin M → V),
      if (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2 then
          (∏ i, p (x.1 i)) * ∏ j, h (x.2 j) else 0 := by
  obtain ⟨E, mE⟩ : ∃ E : Set ((Fin r → W) × (Fin M → V)), ∀ x, x ∈ E ↔
      ¬((S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2) :=
    ⟨{x | ¬((S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2)}, fun x => Iff.rfl⟩
  have split : ∀ g : (Fin r → W) × (Fin M → V) → ℝ, ∑ x, g x =
      (∑ x, if (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2 then g x else 0) +
        ∑ x, if x ∈ E then g x else 0 := by
    intro g
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2
    · have : x ∉ E := fun h => (mE x).1 h hx
      rw [if_pos hx, if_neg this, add_zero]
    · have : x ∈ E := (mE x).2 hx
      rw [if_neg hx, if_pos this, zero_add]
  have k1 := honest_fin S f hf hf1 q q0 q1 h h0 h1 Φ Ψ hΦ hΨ θ hθ hθ1
  have k2 := split fun x => (∏ i, q (x.1 i)) * ∏ j, h (x.2 j)
  rw [sum_weights q q1 h h1] at k2
  have k3 := split fun x => (∏ i, p (x.1 i)) * ∏ j, h (x.2 j)
  rw [sum_weights p p1 h h1] at k3
  have hE : (∑ x, if x ∈ E then (∏ i, q (x.1 i)) * ∏ j, h (x.2 j) else 0) ≤ α := by linarith
  have k4 := miss_bound p q (fun x : Fin M → V => ∏ j, h (x j)) q0
    (fun x => Finset.prod_nonneg fun i _ => h0 _) (by rw [sum_prod_pow h, h1, one_pow]) hpq K hK r E α
    hα.1.le hE
  beta_reduce at k4
  have k5 := abs_le_of_sq_le_sq (k4.trans hKr) (by have := Real.sqrt_nonneg α; positivity)
  have k6 := (abs_le.1 k5).2
  linarith

/-- if for every target in `[a, b]` there is a nearby law, then the interval is long -/
lemma inner_length (hα : α ∈ Ioo (0 : ℝ) 1) (S : HonestSplit J m r M α) (f : (J → ℝ) → ℝ)
    (hf : Measurable f)
    (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1) (p : W → ℝ) (p0 : ∀ w, 0 ≤ p w) (p1 : ∑ w, p w = 1)
    (h : V → ℝ) (h0 : ∀ v, 0 ≤ h v) (h1 : ∑ v, h v = 1) (Φ : W → Pair J) (Ψ : V → J → ℝ)
    (hΦ : ∀ w, (∀ j, (Φ w).1 j ∈ Icc (0 : ℝ) 1) ∧ (Φ w).2 ∈ Icc (0 : ℝ) 1)
    (hΨ : ∀ v j, Ψ v j ∈ Icc (0 : ℝ) 1) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hq : ∀ θ ∈ Icc a b, ∃ (q : W → ℝ) (K : ℝ), (∀ w, 0 ≤ q w) ∧ ∑ w, q w = 1 ∧
      (∀ w, q w = 0 → p w = 0) ∧ ∑ w, p w ^ 2 / q w ≤ K ∧ α * K ^ r ≤ ((1 + √α) / 2) ^ 2 ∧
      ∑ w, q w * ((Φ w).2 - f (Φ w).1) + ∑ v, h v * f (Ψ v) = θ) :
    (b - a) * ((1 - √α) / 2) ≤ ∫ q, length (S.interval f q.1 q.2)
      ∂((Measure.pi fun _ : Fin r => (wm p).map Φ).prod
        (Measure.pi fun _ : Fin M => (wm h).map Ψ)) := by
  classical
  have hs := sqrt_mem hα
  rw [samples_wm p p0 h h0, integral_map_fin]
  refine length_ge _ (fun x : (Fin r → W) × (Fin M → V) =>
    S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)) a b _ hab (by linarith [hs.2]) ?_
  intro θ hθ
  obtain ⟨q, K, q0, q1, hpq, hK, hKr, ht⟩ := hq θ hθ
  rw [real_wm _ fun x => mul_nonneg (Finset.prod_nonneg fun i _ => p0 _)
      (Finset.prod_nonneg fun i _ => h0 _)]
  refine (cover_lower hα S f hf hf1 p p1 q q0 q1 hpq K hK hKr h h0 h1 Φ Ψ hΦ hΨ θ ht
    ⟨ha.trans hθ.1, hθ.2.trans hb⟩).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).1 ≤ θ ∧
        θ ≤ (S.interval f (fun i => Φ (x.1 i)) fun j => Ψ (x.2 j)).2
  · exact (if_pos hx).trans (if_pos hx).symm
  · exact (if_neg hx).trans (if_neg hx).symm

end honest

/-! ### Splitting is long -/

/-- expected length after training -/
def inner {J : Type*} [Fintype J] {m r M : ℕ} {α : ℝ} (S : HonestSplit J m r M α)
    (f : (J → ℝ) → ℝ) (P : Measure (Pair J)) : ℝ :=
  ∫ q, length (S.interval f q.1 q.2)
    ∂((Measure.pi fun _ : Fin r => P).prod (Measure.pi fun _ : Fin M => P.map Prod.fst))

lemma inner_nonneg {J : Type*} [Fintype J] {m r M : ℕ} {α : ℝ} (S : HonestSplit J m r M α)
    (f : (J → ℝ) → ℝ) (P : Measure (Pair J)) : 0 ≤ inner S f P :=
  integral_nonneg fun _ => le_max_left _ _

lemma sum_lin {k : ℕ} (s : Finset (Fin k)) (x y : ℝ) :
    ∑ ω, (unif k ω * x + unif k ω * chi s ω * y) = x := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_unif, sum_unif_chi]
  ring

lemma splitLength_eq {k c m r M : ℕ} {α : ℝ} (ε : ℝ) (S : HonestSplit (Judges k c) m r M α)
    (s : Finset (Fin k)) : splitLength S (panel k c ε s) =
      ∑ a : Fin m → Bool × (Fin (k + 1) → Bool),
        (∏ i, unif k (a i)) * inner S (S.train fun i => pt k c ε s (a i)) (panel k c ε s) := by
  have hu0 : ∀ ω, 0 ≤ unif k ω := fun ω => (unif_pos k ω).le
  have hp0 : ∀ (m : ℕ) (x : Fin m → Bool × (Fin (k + 1) → Bool)), 0 ≤ ∏ i, unif k (x i) :=
    fun m x => Finset.prod_nonneg fun i _ => hu0 _
  unfold splitLength inner
  rw [panel_fst, panel_eq, samples_wm _ hu0 _ hu0, pi_map_wm _ hu0 _ m,
    integral_prod_fin _ (hp0 m) _ fun x => mul_nonneg (hp0 _ _) (hp0 _ _)]

/-- the panel, written with an unused extra coin -/
lemma panel_coin (k c : ℕ) (ε : ℝ) (s : Finset (Fin k)) :
    (wm fun w : (Bool × (Fin (k + 1) → Bool)) × Bool => if w.2 then 0 else unif k w.1).map
      (fun w => ((scores ε w.1, if w.2 then 1 else parityRule s (scores (c := c) ε w.1)) :
        Pair (Judges k c))) = panel k c ε s := by
  have e : (wm fun w : (Bool × (Fin (k + 1) → Bool)) × Bool => if w.2 then 0 else unif k w.1) =
      (wm (unif k)).map fun ω => (ω, false) := by
    refine Measure.ext_of_singleton fun w => ?_
    rw [wm_singleton, map_apply_fin]
    obtain ⟨ω, b⟩ := w
    cases b
    · have : (fun ω : Bool × (Fin (k + 1) → Bool) => (ω, false)) ⁻¹' {(ω, false)} = {ω} := by
        ext x; simp
      rw [this, wm_singleton]
      simp
    · have : (fun ω : Bool × (Fin (k + 1) → Bool) => (ω, false)) ⁻¹' {(ω, true)} = ∅ := by
        ext x; simp
      rw [this, measure_empty]
      simp
  rw [e, Measure.map_map (measurable_of_finite _) (measurable_of_finite _), panel_eq]
  rfl

lemma few_left {k c m r M : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ε : ℝ)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (S : HonestSplit (Judges k c) m r M α)
    (f : (Judges k c → ℝ) → ℝ) (hf : Measurable f) (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (s : Finset (Fin k)) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (hr : r * x ≤ kap α) :
    x / 2 * ((1 - √α) / 2) ≤ inner S f (panel k c ε s) := by
  have hu0 : ∀ ω, 0 ≤ unif k ω := fun ω => (unif_pos k ω).le
  have key := inner_length hα S f hf hf1
    (fun w : (Bool × (Fin (k + 1) → Bool)) × Bool => if w.2 then 0 else unif k w.1)
    (fun w => by split_ifs; exacts [le_rfl, hu0 _])
    (by rw [Fintype.sum_prod_type]; simp [sum_unif])
    (unif k) hu0 (sum_unif k)
    (fun w => ((scores ε w.1, if w.2 then 1 else parityRule s (scores (c := c) ε w.1)) :
        Pair (Judges k c))) (scores (c := c) ε)
    (fun w => ⟨fun j => scores_mem ε hε _ j, by
      dsimp only
      split_ifs
      · simp
      · exact parityRule_mem s _⟩)
    (fun v j => scores_mem ε hε v j) (1 / 2) (1 / 2 + x / 2) (by norm_num) (by linarith)
    (by linarith) ?_
  · rw [panel_coin, ← panel_fst k c ε s] at key
    unfold inner
    linarith
  · intro θ hθ
    obtain ⟨t0, t1⟩ := hθ
    have v0 : 0 ≤ 2 * θ - 1 := by linarith
    have v1 : 2 * θ - 1 ≤ x := by linarith
    set v := 2 * θ - 1 with hv
    have hv1 : 0 < 1 - v := by linarith
    refine ⟨fun w => unif k w.1 * if w.2 then v else 1 - v, 1 / (1 - v), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w
      dsimp only
      split_ifs
      · exact mul_nonneg (hu0 _) v0
      · exact mul_nonneg (hu0 _) hv1.le
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      calc _ = ∑ ω, unif k ω := Finset.sum_congr rfl fun ω _ => by ring
        _ = 1 := sum_unif k
    · rintro ⟨ω, b⟩ h
      cases b
      · simp only [Bool.false_eq_true, ite_false] at h
        exact absurd h (mul_pos (unif_pos k ω) hv1).ne'
      · simp
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      refine le_of_eq ?_
      calc _ = ∑ ω, unif k ω * (1 / (1 - v)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            have := (unif_pos k ω).ne'
            have := hv1.ne'
            field_simp
            ring
        _ = _ := by rw [← Finset.sum_mul, sum_unif, one_mul]
    · refine K_bound hα v v0 (v1.trans x1) r (le_trans ?_ hr)
      exact mul_le_mul_of_nonneg_left v1 (Nat.cast_nonneg r)
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
        parityRule_scores s ε hε.1]
      rw [← Finset.sum_add_distrib]
      calc _ = ∑ ω, (unif k ω * θ + unif k ω * chi s ω * ((1 - v) / 2)) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [hv]
            ring
        _ = θ := sum_lin s _ _

/-- how far the rule `f` is from the rule `s` -/
def far {k c : ℕ} (ε : ℝ) (s : Finset (Fin k)) (f : (Judges k c → ℝ) → ℝ) : ℝ :=
  ∑ ω, unif k ω * (((1 + chi s ω) / 2 - f (scores ε ω)) * chi s ω)

lemma far_mem {k c : ℕ} (ε : ℝ) (s : Finset (Fin k)) (f : (Judges k c → ℝ) → ℝ)
    (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1) : far ε s f ∈ Icc (0 : ℝ) 1 := by
  have h : ∀ ω, ((1 + chi s ω) / 2 - f (scores ε ω)) * chi s ω ∈ Icc (0 : ℝ) 1 := by
    intro ω
    obtain ⟨h0, h1⟩ := hf1 (scores ε ω)
    rcases chi_cases s ω with h | h <;> rw [h] <;> constructor <;> linarith
  refine ⟨Finset.sum_nonneg fun ω _ => mul_nonneg (unif_pos k ω).le (h ω).1, ?_⟩
  calc far ε s f ≤ ∑ ω, unif k ω * 1 :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω).2 (unif_pos k ω).le
    _ = 1 := by simp [sum_unif]

lemma far_eq {k c : ℕ} (ε : ℝ) (s : Finset (Fin k)) (f : (Judges k c → ℝ) → ℝ) :
    far ε s f = 1 / 2 - ∑ ω, unif k ω * (f (scores ε ω) * chi s ω) := by
  rw [eq_sub_iff_add_eq, far, ← Finset.sum_add_distrib, ← sum_lin s (1 / 2) (1 / 2)]
  refine Finset.sum_congr rfl fun ω _ => ?_
  linear_combination (unif k ω / 2) * chi_mul_self s ω

lemma little_training {k c m r M : ℕ} {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (ε : ℝ)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 2)) (S : HonestSplit (Judges k c) m r M α)
    (f : (Judges k c → ℝ) → ℝ) (hf : Measurable f) (hf1 : ∀ z, f z ∈ Icc (0 : ℝ) 1)
    (s : Finset (Fin k)) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 2) (hr : r * x ^ 2 ≤ kap α) :
    x * far ε s f * ((1 - √α) / 2) ≤ inner S f (panel k c ε s) := by
  have hu0 : ∀ ω, 0 ≤ unif k ω := fun ω => (unif_pos k ω).le
  obtain ⟨c0, c1⟩ := far_mem ε s f hf1
  rcases c0.eq_or_lt with hc | hc
  · rw [← hc]
    simpa using inner_nonneg S f _
  have key := inner_length hα S f hf hf1 (unif k) hu0 (sum_unif k) (unif k) hu0 (sum_unif k)
    (pt k c ε s) (scores (c := c) ε)
    (fun w => ⟨fun j => scores_mem ε hε _ j, parityRule_mem s _⟩)
    (fun v j => scores_mem ε hε v j) (1 / 2) (1 / 2 + x * far ε s f) (by norm_num)
    (by nlinarith) (by nlinarith) ?_
  · rw [← panel_eq, ← panel_fst k c ε s] at key
    unfold inner
    linarith
  · intro θ hθ
    obtain ⟨t0, t1⟩ := hθ
    have hv : (θ - 1 / 2) / far ε s f * far ε s f = θ - 1 / 2 := div_mul_cancel₀ _ hc.ne'
    have v0 : 0 ≤ (θ - 1 / 2) / far ε s f := div_nonneg (by linarith) hc.le
    have v1 : (θ - 1 / 2) / far ε s f ≤ x := by rw [div_le_iff₀ hc]; linarith
    set v := (θ - 1 / 2) / far ε s f
    have hq : ∀ ω, 0 < unif k ω * (1 + v * chi s ω) := by
      intro ω
      refine mul_pos (unif_pos k ω) ?_
      rcases chi_cases s ω with h | h <;> rw [h] <;> linarith
    have hvv : v ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ v0 v1 2
    have hx2 : x ^ 2 ≤ 1 / 2 := by nlinarith
    have hv2 : 0 < 1 - v ^ 2 := by linarith
    refine ⟨fun ω => unif k ω * (1 + v * chi s ω), 1 / (1 - v ^ 2), fun ω => (hq ω).le, ?_,
      fun ω h => absurd h (hq ω).ne', ?_, ?_, ?_⟩
    · calc _ = ∑ ω, (unif k ω * 1 + unif k ω * chi s ω * v) :=
            Finset.sum_congr rfl fun ω _ => by ring
        _ = 1 := sum_lin s 1 v
    · refine le_of_eq ?_
      rw [← sum_lin s (1 / (1 - v ^ 2)) (-v / (1 - v ^ 2))]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h1 := (unif_pos k ω).ne'
      have h2 := hv2.ne'
      have h3 := (hq ω).ne'
      rw [div_eq_iff h3]
      field_simp
      linear_combination (v ^ 2) * chi_mul_self s ω
    · refine K_bound hα (v ^ 2) (sq_nonneg _) (hvv.trans hx2) r (le_trans ?_ hr)
      exact mul_le_mul_of_nonneg_left hvv (Nat.cast_nonneg r)
    · simp only [pt, parityRule_scores s ε hε.1]
      calc _ = ∑ ω, (unif k ω * (1 / 2) + unif k ω * chi s ω * (1 / 2)) + v * far ε s f := by
            rw [far, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ω _ => by ring
        _ = θ := by rw [sum_lin, hv]; ring

/-- a rule that depends on `s` only through `m` labels does not follow `s` on average -/
lemma not_learned {k m : ℕ} (hmk : m + 4 ≤ k) (y : Finset (Fin k) → Fin m → Bool)
    (F : (Fin m → Bool) → Bool × (Fin (k + 1) → Bool) → ℝ) (hF : ∀ z ω, F z ω ∈ Icc (0 : ℝ) 1) :
    ∑ s, ∑ ω, unif k ω * (F (y s) ω * chi s ω) ≤ 2 ^ k / 4 := by
  classical
  let e : (Fin m → Bool) → Finset (Fin k) → ℝ := fun z s => if y s = z then 1 else 0
  let G : (Fin m → Bool) → Bool × (Fin (k + 1) → Bool) → ℝ := fun z ω => ∑ s, e z s * chi s ω
  have h1 : ∀ ω, ∑ s, F (y s) ω * chi s ω = ∑ z, F z ω * G z ω := by
    intro ω
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (y s)]
    · simp [e]
    · intro z _ hz
      simp [e, hz.symm]
    · simp
  have h2 : ∀ z ω, F z ω * G z ω ≤ 2 + G z ω ^ 2 / 8 := by
    intro z ω
    obtain ⟨a, b⟩ := hF z ω
    nlinarith [sq_nonneg (4 * F z ω - G z ω)]
  have h3 : ∀ z, ∑ ω, unif k ω * G z ω ^ 2 = ∑ s, e z s := by
    intro z
    have : ∀ ω, unif k ω * G z ω ^ 2 =
        ∑ s, ∑ t, e z s * e z t * (unif k ω * (chi s ω * chi t ω)) := by
      intro ω
      simp only [G]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_unif_chi_mul]
    simp [e]
  have h4 : ∑ z, ∑ s, e z s = 2 ^ k := by
    rw [Finset.sum_comm]
    simp [e]
  have h5 : (2 : ℝ) ^ m ≤ 2 ^ k / 16 := by
    have : (2 : ℝ) ^ (m + 4) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hmk
    rw [pow_add] at this
    linarith
  calc ∑ s, ∑ ω, unif k ω * (F (y s) ω * chi s ω)
      = ∑ ω, unif k ω * ∑ z, F z ω * G z ω := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω _ => by rw [← Finset.mul_sum, h1]
    _ ≤ ∑ ω, unif k ω * ∑ z, (2 + G z ω ^ 2 / 8) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => h2 z ω) (unif_pos k ω).le
    _ = ∑ z, ∑ ω, (unif k ω * 2 + unif k ω * G z ω ^ 2 / 8) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun ω _ => by ring
    _ = ∑ z : Fin m → Bool, (2 + (∑ s, e z s) / 8) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_unif, ← Finset.sum_div, h3, one_mul]
    _ = 2 ^ m * 2 + 2 ^ k / 8 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, h4]
        simp
    _ ≤ 2 ^ k / 4 := by linarith

lemma sum_far {k c m r M : ℕ} {α : ℝ} (hmk : m + 4 ≤ k) (ε : ℝ) (hε : 0 < ε)
    (S : HonestSplit (Judges k c) m r M α) (a : Fin m → Bool × (Fin (k + 1) → Bool)) :
    2 ^ k / 4 ≤ ∑ s, far ε s (S.train fun i => pt k c ε s (a i)) := by
  classical
  let y : Finset (Fin k) → Fin m → Bool := fun s i => decide (chi s (a i) = 1)
  let T : (Fin m → Bool) → (Judges k c → ℝ) → ℝ := fun z =>
    S.train fun i => (scores ε (a i), if z i then 1 else 0)
  have hT : ∀ s, (S.train fun i => pt k c ε s (a i)) = T (y s) := by
    intro s
    simp only [T, y]
    congr 1
    funext i
    simp only [pt, parityRule_scores s ε hε, decide_eq_true_eq]
    rcases chi_cases s (a i) with h | h <;> rw [h] <;> norm_num
  simp only [hT, far_eq]
  have := not_learned hmk y (fun z ω => T z (scores ε ω)) fun z ω => S.train_mem _ _
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ _s : Finset (Fin k), (1 / 2 : ℝ) = 2 ^ k / 2 := by
    simp; ring
  rw [h2]
  linarith

/-- For every honest split, with any training size, any learner and any number of cheap observations,
the expected length, averaged over the rules `s`, is at least of order `1 / √n`. -/
theorem split_long (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ a > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (c : ℕ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ m r M : ℕ, m + r = n → ∀ S : HonestSplit (Judges (features n) c) m r M α,
        a / √n ≤ (∑ s, splitLength S (panel (features n) c ε s)) / 2 ^ features n := by
  have hκ := kap_pos hα
  have hκ4 : kap α ≤ 1 / 4 := min_le_left _ _
  obtain ⟨b0, b1⟩ := sqrt_mem hα
  have hβ : 0 < 1 - √α := by linarith
  refine ⟨kap α * (1 - √α) / 48, by positivity, 64, ?_⟩
  intro n hn c ε hε m r M hmr S
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hw : ∑ x : Fin m → Bool × (Fin (features n + 1) → Bool),
      ∏ i, unif (features n) (x i) = 1 := by
    rw [sum_prod_pow, sum_unif, one_pow]
  have hp0 : ∀ x : Fin m → Bool × (Fin (features n + 1) → Bool),
      0 ≤ ∏ i, unif (features n) (x i) :=
    fun x => Finset.prod_nonneg fun i _ => (unif_pos _ _).le
  rw [le_div_iff₀ (by positivity)]
  by_cases hm : m + 4 ≤ features n
  · -- little training
    set x := √(kap α / n) with hx
    have x0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = kap α / n := Real.sq_sqrt (by positivity)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have x1 : x ≤ 1 / 2 := by
      have : kap α / n ≤ 1 / 4 := (div_le_self hκ.le hn1).trans hκ4
      nlinarith
    have hrx : r * x ^ 2 ≤ kap α := by
      have hrn : (r : ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
      rw [hx2, mul_div_assoc', div_le_iff₀ hn0, mul_comm]
      exact mul_le_mul_of_nonneg_left hrn hκ.le
    have h1 : x * ((1 - √α) / 2) * (2 ^ features n / 4) ≤
        ∑ s, splitLength S (panel (features n) c ε s) := by
      simp only [splitLength_eq]
      rw [Finset.sum_comm]
      calc x * ((1 - √α) / 2) * (2 ^ features n / 4)
          = ∑ a : Fin m → Bool × (Fin (features n + 1) → Bool), (∏ i, unif (features n) (a i)) *
              (x * ((1 - √α) / 2) * (2 ^ features n / 4)) := by
            rw [← Finset.sum_mul, hw, one_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (hp0 a)
            calc x * ((1 - √α) / 2) * (2 ^ features n / 4) ≤ x * ((1 - √α) / 2) *
                  ∑ s, far ε s (S.train fun i => pt (features n) c ε s (a i)) :=
                  mul_le_mul_of_nonneg_left (sum_far hm ε hε.1 S a) (by positivity)
              _ ≤ _ := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun s _ => ?_
                  have := little_training hα ε hε S (S.train fun i => pt (features n) c ε s (a i))
                    (S.train_measurable _) (S.train_mem _) s x x0 x1 hrx
                  linarith
    refine le_trans ?_ h1
    have h2 : kap α / √n ≤ x := by
      rw [hx, Real.sqrt_div hκ.le]
      gcongr
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have h3 : kap α * (1 - √α) / 48 / √n = kap α / √n * ((1 - √α) / 48) := by ring
    rw [h3]
    calc kap α / √n * ((1 - √α) / 48) * 2 ^ features n
        ≤ x * ((1 - √α) / 48) * 2 ^ features n := by gcongr
      _ ≤ x * ((1 - √α) / 8) * 2 ^ features n := by gcongr; norm_num
      _ = _ := by ring
  · -- few observations left
    set x := kap α / (r + 1) with hx
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have x0 : 0 ≤ x := by positivity
    have hx2 : x * (r + 1) = kap α := div_mul_cancel₀ _ hr1.ne'
    have x1 : x ≤ 1 / 2 := by
      have : x ≤ kap α := div_le_self hκ.le (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
      linarith
    have hrx : r * x ≤ kap α := by nlinarith
    have hrs : (r : ℝ) + 1 ≤ 12 * √n := by
      have e1 := features_add n hn
      have e2 := clog_le n
      have e3 : 8 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
      have e4 : r + 1 ≤ 12 * Nat.sqrt n := by omega
      have e5 : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
      have e6 : (r : ℝ) + 1 ≤ 12 * Nat.sqrt n := by exact_mod_cast e4
      linarith
    have h1 : ∀ s, x / 2 * ((1 - √α) / 2) ≤ splitLength S (panel (features n) c ε s) := by
      intro s
      rw [splitLength_eq]
      calc x / 2 * ((1 - √α) / 2) = ∑ a : Fin m → Bool × (Fin (features n + 1) → Bool),
            (∏ i, unif (features n) (a i)) * (x / 2 * ((1 - √α) / 2)) := by
            rw [← Finset.sum_mul, hw, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            (few_left hα ε hε S _ (S.train_measurable _) (S.train_mem _) s x x0 x1 hrx) (hp0 a)
    have h2 : kap α / (12 * √n) ≤ x := by rw [hx]; gcongr
    calc kap α * (1 - √α) / 48 / √n * 2 ^ features n
        = kap α / (12 * √n) / 2 * ((1 - √α) / 2) * 2 ^ features n := by
          field_simp
          norm_num
      _ ≤ x / 2 * ((1 - √α) / 2) * 2 ^ features n := by gcongr
      _ = ∑ _s : Finset (Fin (features n)), x / 2 * ((1 - √α) / 2) := by
          simp; ring
      _ ≤ _ := Finset.sum_le_sum fun s _ => h1 s

/-- So the gain exceeds every factor `G`. -/
theorem reuse_beats_splitting (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (G : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M ≥ n ^ 2, ∀ (c : ℕ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ A : Multiset (Pair (Judges (features n) c)) → Finset (Fin (features n)),
        IsBest parityRule A → MeasurableLearner A → ∀ t : Finset (Fin (features n)),
          ∀ m r M' : ℕ, m + r = n → ∀ S : HonestSplit (Judges (features n) c) m r M' α,
            G * reuseLength α parityRule A n M (panel (features n) c ε t) ≤
              (∑ s, splitLength S (panel (features n) c ε s)) / 2 ^ features n := by
  obtain ⟨C, n₁, h1⟩ := reuse_short α hα
  obtain ⟨a, ha, n₂, h2⟩ := split_long α hα
  refine ⟨max (max n₁ n₂) (max 1 ⌈(G * C / a) ^ 2⌉₊), ?_⟩
  intro n hn M hM c ε hε A hA hA' t m r M' hmr S
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
  have k1 := h1 n hn1 M hM c ε hε A hA hA' t
  have k2 := h2 n hn2 c ε hε m r M' hmr S
  refine le_trans ?_ k2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn3
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hL : 0 ≤ reuseLength α parityRule A n M (panel (features n) c ε t) :=
    integral_nonneg fun _ => le_max_left _ _
  rcases le_or_gt G 0 with hG | hG
  · exact (mul_nonpos_of_nonpos_of_nonneg hG hL).trans (by positivity)
  · have k3 : (G * C / a) ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn4)
    have k4 : G * C / a ≤ √n := (le_abs_self _).trans (Real.abs_le_sqrt k3)
    rw [div_le_iff₀ ha] at k4
    have k5 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
    calc _ ≤ G * (C / n) := mul_le_mul_of_nonneg_left k1 hG.le
      _ = G * C / n := by ring
      _ ≤ a / √n := by
          rw [div_le_div_iff₀ hn0 hsn]
          calc G * C * √n ≤ √n * a * √n := mul_le_mul_of_nonneg_right k4 hsn.le
            _ = a * (√n * √n) := by ring
            _ = a * n := by rw [k5]

end ReuseScores
