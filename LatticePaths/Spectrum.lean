module
public import Mathlib
@[expose] public section
noncomputable section

namespace LatticePaths

open Filter MeasureTheory ProbabilityTheory
open scoped Classical CompactlySupported NNReal

/-- The vertices of the square, including its boundary. -/
abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

/-- A candidate vertex sequence indexed by level. -/
abbrev Route (n : ℕ) := Fin (2 * n + 1) → Vertex n

/-- One unit step right or up, with no wraparound. -/
def IsStep {n : ℕ} (u v : Vertex n) : Prop :=
  (v.1.val = u.1.val + 1 ∧ v.2 = u.2) ∨
  (v.1 = u.1 ∧ v.2.val = u.2.val + 1)

/-- All complete paths between the two corners. -/
def paths (n : ℕ) : Finset (Route n) :=
  (Finset.univ : Finset (Route n)).filter fun p =>
    p 0 = (0, 0) ∧ p (Fin.last (2 * n)) = (Fin.last n, Fin.last n) ∧
      ∀ j : Fin (2 * n), IsStep (p j.castSucc) (p j.succ)

/-- Independent rate-one exponential weights at all vertices. -/
def weightLaw (n : ℕ) : ProbabilityMeasure (Vertex n → ℝ) :=
  letI : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  (Measure.pi (fun _ : Vertex n => expMeasure 1)).toProbabilityMeasure

/-- Total reward, including both endpoints. -/
def score {n : ℕ} (w : Vertex n → ℝ) (p : Route n) : ℝ :=
  ∑ j, w (p j)

/-- First maximizer in a fixed enumeration. The empty-list default is unreachable. -/
def winner {n : ℕ} (w : Vertex n → ℝ) : Route n :=
  (List.argmax (score w) (paths n).toList).getD (fun _ => (0, 0))

/-- Paths agreeing through level j and taking a different next step. -/
def alternatives {n : ℕ} (p : Route n) (j : Fin (2 * n)) : Finset (Route n) :=
  (paths n).filter fun q =>
    (∀ k : Fin (2 * n + 1), k ≤ j.castSucc → q k = p k) ∧ q j.succ ≠ p j.succ

/-- The loss from taking the best alternative, absent at a forced step. -/
def successorGap {n : ℕ} (w : Vertex n → ℝ) (j : Fin (2 * n)) : Option ℝ :=
  let p := winner w
  let a := alternatives p j
  if h : a.Nonempty then some (score w p - a.sup' h (score w)) else none

/-- Number of gaps at most t divided by 2nt, extended by zero for n = 0 or t ≤ 0. -/
def gapDensity {n : ℕ} (w : Vertex n → ℝ) (t : ℝ) : ℝ :=
  if n = 0 ∨ t ≤ 0 then 0 else
    let hits := (Finset.univ : Finset (Fin (2 * n))).filter fun j =>
      ∃ g : ℝ, successorGap w j = some g ∧ g ≤ t
    (hits.card : ℝ) / (2 * (n : ℝ) * t)

/-- Hypothesis (H) in its equivalent small fixed window formulation. -/
def FiniteGridGapLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ t : ℝ, 0 < t ∧ t < min 1 ε ∧
      ∀ᶠ (n : ℕ) in atTop,
        (∫ w, |gapDensity (n := n) w t - (1 : ℝ) / 4| ∂((weightLaw n).toMeasure)) < ε

/-- Joint test integrals of the scaled losses, with one term per complete path. -/
def gridSums {d : ℕ} (f : Fin d → C_c(ℝ≥0, ℝ)) (n : ℕ) (w : Vertex n → ℝ)
    (i : Fin d) : ℝ :=
  ∑ p ∈ paths n, f i (Real.toNNReal ((n : ℝ) * (score w (winner w) - score w p)))

/-- A common window ending strictly above every point where any test is nonzero. -/
def windowEnd {d : ℕ} (f : Fin d → C_c(ℝ≥0, ℝ)) : ℝ≥0 :=
  sSup {x : ℝ≥0 | x = 0 ∨ ∃ i : Fin d, f i x ≠ 0} + 1

/-- A Poisson count of mean K/2 and an independent sequence of unit uniforms. -/
def windowLaw (K : ℝ≥0) : ProbabilityMeasure (ℕ × (ℕ → unitInterval)) :=
  ((poissonMeasure (K / 2)).prod
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).toProbabilityMeasure

/-- Scale the first q uniforms by K and sum each test over all index subsets. -/
def poissonSums {d : ℕ} (K : ℝ≥0) (f : Fin d → C_c(ℝ≥0, ℝ))
    (z : ℕ × (ℕ → unitInterval)) (i : Fin d) : ℝ :=
  ∑ s ∈ (Finset.range z.1).powerset,
    f i (∑ j ∈ s, K * Real.toNNReal (z.2 j).val)

namespace Spectrum

open Set
open scoped ENNReal

/-! ### The exponential product law under nonnegative translations -/

lemma exp_shift {a : ℝ} (ha : 0 ≤ a) :
    (expMeasure 1).restrict (Ioi a) =
      ENNReal.ofReal (Real.exp (-a)) • (expMeasure 1).map (fun x => x + a) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  apply Measure.ext_of_Iic
  intro x
  have he (y : ℝ) : (expMeasure 1).real (Iic y) =
      if 0 ≤ y then 1 - Real.exp (-y) else 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, one_mul]
  have hp : (fun y : ℝ => y + a) ⁻¹' Iic x = Iic (x - a) := by
    ext; simp [le_sub_iff_add_le]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [Measure.restrict_apply measurableSet_Iic, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def, ← measureReal_def, he]
  by_cases h : a ≤ x
  · rw [ite_eq_left (sub_nonneg.mpr h), ← compl_Iic, ← sdiff_eq,
      measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, he, he,
      ite_eq_left ha, ite_eq_left (ha.trans h), mul_sub, ← Real.exp_add]
    rw [show -a + -(x - a) = -x by ring]
    ring
  · rw [ite_eq_right (mt sub_nonneg.mp h), mul_zero, show Iic x ∩ Ioi a = ∅ from
      (Set.disjoint_left.mpr fun y hy hy' => h (le_trans (le_of_lt hy') hy)).eq_bot, measureReal_empty]

lemma pi_shift {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    let μ := Measure.pi (fun _ : ι => expMeasure 1)
    μ.restrict (univ.pi fun i => Ioi (a i)) =
      ENNReal.ofReal (Real.exp (-(∑ i, a i))) • μ.map (fun w => w + a) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  dsimp only
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s hs
  have hp : (fun w => w + a) ⁻¹' univ.pi s =
      univ.pi (fun i => (fun x => x + a i) ⁻¹' s i) := by ext; simp
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) (.univ_pi hs), hp,
    Measure.pi_pi, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [exp_shift (ha i), Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) (hs i)]

lemma shift_le {ι : Type} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s t : Set (ι → ℝ)} (ht : MeasurableSet t) (h : ∀ w ∈ s, w + a ∈ t) :
    let μ := Measure.pi (fun _ : ι => expMeasure 1)
    Real.exp (-(∑ i, a i)) * μ.real s ≤ μ.real t := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  intro μ
  have H := measureReal_mono (μ := μ) (inter_subset_left (s := t)
    (t := univ.pi fun i => Ioi (a i)))
  rw [← measureReal_restrict_apply ht, measureReal_def, show μ = _ from rfl,
    pi_shift ha, Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at H
  exact le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ)
    (show s ⊆ (fun w => w + a) ⁻¹' t from fun w hw => h w hw)) (Real.exp_pos _).le) H


open Set
variable {n : ℕ} {p q : Route n} {w : Vertex n → ℝ}
/-! ### Finite path selection, including its tie rule -/

lemma path_exists (n : ℕ) : (paths n).Nonempty := by
  let p : Route n := fun i =>
    (⟨min i.val n, by omega⟩, ⟨i.val - n, by omega⟩)
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
  · ext <;> simp [p]
  · ext <;> simp [p] <;> omega
  · intro j
    simp only [IsStep, p, Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega

lemma level (hp : p ∈ paths n) (j : Fin (2*n+1)) :
    (p j).1.val + (p j).2.val = j.val := by
  obtain ⟨_, h, _, hs⟩ := Finset.mem_filter.mp hp
  induction j using Fin.induction with
  | zero => simp [h]
  | succ j ih =>
    rcases hs j with ⟨e,r⟩ | ⟨r,e⟩ <;> rw [r,e,Fin.val_succ] <;>
      rw [Fin.val_castSucc] at ih <;> omega

lemma winner_argmax (w : Vertex n → ℝ) :
    winner w ∈ List.argmax (score w) (paths n).toList := by
  unfold winner
  cases e : List.argmax (score w) (paths n).toList with
  | none => exact False.elim ((path_exists n).ne_empty (by simpa using List.argmax_eq_none.mp e))
  | some r => rfl

lemma winner_mem (w : Vertex n → ℝ) : winner w ∈ paths n :=
  Finset.mem_toList.mp (List.argmax_mem (winner_argmax w))

lemma wins (w : Vertex n → ℝ) (hq : q ∈ paths n) : score w q ≤ score w (winner w) :=
  List.le_of_mem_argmax (Finset.mem_toList.mpr hq) (winner_argmax w)

lemma score_meas (p : Route n) : Measurable (fun w => score w p) := by
  unfold score
  fun_prop

lemma winner_fiber (p : Route n) : MeasurableSet {w | winner w = p} := by
  have he : {w | winner w = p} = {w | p ∈ List.argmax (score w) (paths n).toList} := by
    ext w
    simp only [mem_ofPred_eq, Option.mem_def, show List.argmax (score w) (paths n).toList =
      some (winner w) from winner_argmax w, Option.some.injEq]
  rw [he]
  simp only [List.mem_argmax_iff, ofPred_and, ofPred_forall]
  have h (a b : Route n) := measurableSet_le (score_meas a) (score_meas b)
  refine (measurableSet_setOfPred.mpr measurable_const).inter ((MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => h i p).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => ?_))
  simp only [imp_iff_not_or, ofPred_or]
  exact (h p i).compl.union (measurableSet_setOfPred.mpr measurable_const)

def loss (w : Vertex n → ℝ) (p : Route n) := score w (winner w) - score w p

def Cheap (u : ℝ) (w : Vertex n → ℝ) (q : Route n) := q ∈ paths n ∧ loss w q ≤ u

abbrev Level (n : ℕ) := Fin (2*n+1)
abbrev Step (n : ℕ) := Fin (2*n)

def Active (u : ℝ) (i : Level n) (w : Vertex n → ℝ) :=
  ∃ q, Cheap u w q ∧ q i ≠ winner w i

lemma measurable_by_winner {s : (Vertex n → ℝ) → Route n → Prop}
    (h : ∀ p, MeasurableSet {w | s w p}) :
    MeasurableSet {w | s w (winner w)} := by
  rw [show {w | s w (winner w)} = ⋃ p, {w | winner w = p} ∩ {w | s w p} by
    ext; simp]
  exact MeasurableSet.iUnion fun p => (winner_fiber p).inter (h p)

lemma cheap_meas (u : ℝ) (q : Route n) : MeasurableSet {w | Cheap u w q} := by
  unfold Cheap loss
  apply measurable_by_winner (s := fun w p => q ∈ paths n ∧ score w p - score w q ≤ u)
  intro p
  rw [ofPred_and]
  exact (measurableSet_setOfPred.mpr measurable_const).inter
    (measurableSet_le ((score_meas p).sub (score_meas q)) measurable_const)

lemma active_meas (u : ℝ) (i : Level n) : MeasurableSet {w | Active u i w} := by
  unfold Active
  simp only [ofPred_exists, ofPred_and]
  refine MeasurableSet.iUnion fun q => (cheap_meas u q).inter ?_
  exact measurable_by_winner (s := fun _ p => q i ≠ p i)
    fun _ => measurableSet_setOfPred.mpr measurable_const

def bump (v : Vertex n) (u : ℝ) (x : Vertex n) : ℝ := if x = v then u else 0

lemma bump_sum (v : Vertex n) (u : ℝ) : ∑ x, bump v u x = u := by simp [bump]

lemma bump_score (hq : q ∈ paths n) (hp : p ∈ paths n) (i : Level n) (u : ℝ) :
    score (w + bump (p i) u) q = score w q + if q i = p i then u else 0 := by
  simp only [score, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rfl
  · intro j _ hj
    have hn : q j ≠ p i := fun e => hj (Fin.ext (by rw [← level hq j, e, level hp i]))
    simp [bump, hn]

lemma winner_stable {w' : Vertex n → ℝ}
    (h : ∀ q ∈ paths n, score w (winner w) - score w q ≤
      score w' (winner w) - score w' q) : winner w' = winner w := by
  have hh := List.mem_argmax_iff.mp (winner_argmax w)
  have he : winner w ∈ List.argmax (score w') (paths n).toList := by
    refine List.mem_argmax_iff.mpr ⟨hh.1, fun a ha => ?_, fun a ha ht => hh.2.2 a ha ?_⟩
    · linarith [h a (Finset.mem_toList.mp ha), hh.2.1 a ha]
    · linarith [h a (Finset.mem_toList.mp ha)]
  exact Option.some.inj (Eq.trans (Eq.symm (winner_argmax w')) he)

lemma winner_bump (w : Vertex n → ℝ) (i : Level n) {u : ℝ} (hu : 0 ≤ u) :
    winner (w + bump (winner w i) u) = winner w := by
  apply winner_stable
  intro q hq
  rw [bump_score hq (winner_mem w), bump_score (winner_mem w) (winner_mem w),
    ite_eq_left rfl]
  split <;> linarith

/-! ### Bounding the probability of conflicting choices at neighboring levels -/

abbrev prob (n : ℕ) := (weightLaw n).toMeasure

/-- The target label recovers the translation. Source labels need not be unique. -/
lemma transport {ι : Type} [Fintype ι] (a : ι → Vertex n → ℝ) (c : ℝ)
    {s t : Set (Vertex n → ℝ)} (f : ι → Set (Vertex n → ℝ))
    (hm : ∀ i, MeasurableSet (f i)) (ht : ∀ i, f i ⊆ t)
    (hd : ∀ i j w, w ∈ f i → w ∈ f j → i = j)
    (h : ∀ w ∈ s, ∃ i, (∀ x, 0 ≤ a i x) ∧ ∑ x, a i x = c ∧ w + a i ∈ f i) :
    Real.exp (-c) * (prob n).real s ≤ (prob n).real t := by
  let b (i : ι) := {w | (∀ x, 0 ≤ a i x) ∧ ∑ x, a i x = c ∧ w + a i ∈ f i}
  have hb : s ⊆ ⋃ i, b i := fun w hw => mem_iUnion.mpr (h w hw)
  have hd' : Pairwise (Function.onFun Disjoint f) := fun i j hij =>
    Set.disjoint_left.mpr fun w hi hj => hij (hd i j w hi hj)
  calc
    _ ≤ Real.exp (-c) * ∑ i, (prob n).real (b i) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono hb).trans
        (measureReal_iUnion_fintype_le b)) (Real.exp_pos _).le
    _ ≤ ∑ i, (prob n).real (f i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (b i).eq_empty_or_nonempty with he | ⟨w, hw⟩
      · rw [he, measureReal_empty, mul_zero]; exact measureReal_nonneg
      rw [← hw.2.1]
      exact shift_le hw.1 (hm i) (fun _ h' => h'.2.2)
    _ ≤ _ := by
      rw [← measureReal_iUnion_fintype hd' hm]
      exact measureReal_mono (iUnion_subset ht)

lemma transport_win {s t : Set (Vertex n → ℝ)} (ht : MeasurableSet t)
    (a : Route n → Vertex n → ℝ) (c : ℝ)
    (h : ∀ w ∈ s, (∀ x, 0 ≤ a (winner w) x) ∧ ∑ x, a (winner w) x = c ∧
      winner (w + a (winner w)) = winner w ∧ w + a (winner w) ∈ t) :
    Real.exp (-c) * (prob n).real s ≤ (prob n).real t := by
  refine transport a c (fun p => {w | winner w = p} ∩ t)
    (fun p => (winner_fiber p).inter ht) (fun p => inter_subset_right)
    (fun i j w hi hj => Eq.trans (Eq.symm hi.1) hj.1) ?_
  exact fun w hw => ⟨winner w, h w hw⟩

lemma bump_nonneg (v : Vertex n) {u : ℝ} (hu : 0 ≤ u) (x : Vertex n) :
    0 ≤ bump v u x := by unfold bump; split; exacts [hu, le_rfl]

lemma inactive_bump (w : Vertex n → ℝ) (i : Level n) {u : ℝ} (hu : 0 < u) :
    ¬ Active u i (w + bump (winner w i) (2*u)) := by
  rintro ⟨q, ⟨hq, hl⟩, hn⟩
  unfold loss at hl
  rw [winner_bump w i (by positivity)] at hn hl
  rw [bump_score hq (winner_mem w), bump_score (winner_mem w) (winner_mem w),
    ite_eq_left rfl, ite_eq_right hn] at hl
  linarith [wins w hq]

lemma prob_active (i : Level n) {u : ℝ} (hu : 0 < u) :
    (prob n).real {w | Active u i w} ≤ 2*u := by
  have H := transport_win (s := univ) (active_meas u i).compl
    (fun p => bump (p i) (2*u)) (2*u) (fun w _ =>
      ⟨bump_nonneg _ (by positivity), bump_sum _ _, winner_bump _ _ (by positivity),
        inactive_bump _ _ hu⟩)
  rw [measureReal_compl (active_meas u i), probReal_univ, mul_one] at H
  linarith [Real.add_one_le_exp (-(2*u))]

def OneSided (u : ℝ) (i j : Level n) (w : Vertex n → ℝ) :=
  ∃ q, Cheap u w q ∧ q i ≠ winner w i ∧ q j = winner w j

lemma one_meas (u : ℝ) (i j : Level n) : MeasurableSet {w | OneSided u i j w} := by
  unfold OneSided
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun q => ?_
  rw [ofPred_and]
  exact (cheap_meas u q).inter (measurable_by_winner
    (s := fun _ p => q i ≠ p i ∧ q j = p j) fun _ => measurableSet_setOfPred.mpr measurable_const)

lemma prob_one (i j : Level n) {u : ℝ} (hu : 0 < u) :
    (prob n).real {w | OneSided u i j w ∧ Active u j w} ≤ 4*u^2 := by
  let s := {w | OneSided u i j w}
  have hs : (prob n).real s ≤ 2*u :=
    le_trans (measureReal_mono (s₂ := {w | Active u i w}) fun _ ⟨q,hq,hi,_⟩ => ⟨q,hq,hi⟩) (prob_active i hu)
  have H : Real.exp (-(2*u)) * (prob n).real s ≤ (prob n).real (s \ {w | Active u j w}) := by
    apply transport_win ((one_meas u i j).diff (active_meas u j)) (fun p => bump (p j) (2*u))
    rintro w ⟨q,⟨hq, hl⟩, hi,hj⟩
    refine ⟨bump_nonneg _ (by positivity), bump_sum _ _, winner_bump _ _ (by positivity),
      ?_, inactive_bump _ _ hu⟩
    change OneSided _ _ _ _
    unfold OneSided Cheap loss
    rw [winner_bump w j (by positivity)]
    refine ⟨q, ⟨hq, ?_⟩, hi, hj⟩
    rw [bump_score hq (winner_mem w), bump_score (winner_mem w) (winner_mem w),
      ite_eq_left rfl, ite_eq_left hj, add_sub_add_right_eq_sub]
    exact hl
  rw [show s \ {w | Active u j w} = s \ (s ∩ {w | Active u j w}) by ext; simp,
    measureReal_sdiff inter_subset_left ((one_meas u i j).inter (active_meas u j))] at H
  change (prob n).real (s ∩ {w | Active u j w}) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*u)))
    (measureReal_nonneg (μ := prob n) (s := s))]

def Only (u : ℝ) (i : Level n) (v : Vertex n) (w : Vertex n → ℝ) :=
  ∀ q, Cheap u w q → q i ≠ winner w i → q i = v

lemma only_meas (u : ℝ) (i : Level n) (v : Vertex n) :
    MeasurableSet {w | Only u i v w} := by
  unfold Only
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  rw [show {w | Cheap u w q → q i ≠ winner w i → q i = v} =
    {w | Cheap u w q}ᶜ ∪ {w | q i ≠ winner w i → q i = v} by ext; simp [imp_iff_not_or]]
  exact (cheap_meas u q).compl.union (measurable_by_winner
    (s := fun _ p => q i ≠ p i → q i = v) fun _ => measurableSet_setOfPred.mpr measurable_const)

lemma double_bump {u : ℝ} (hu : 0 < u) (i : Level n) (hq : Cheap u w q)
    (hne : q i ≠ winner w i) :
    let y := w + (bump (winner w i) (2*u) + bump (q i) (2*u))
    winner y = winner w ∧ Active u i y ∧ Only u i (q i) y := by
  intro y
  have hs (r : Route n) (hr : r ∈ paths n) : score y r =
      score w r + (if r i = winner w i ∨ r i = q i then 2*u else 0) := by
    unfold y
    rw [← add_assoc, bump_score hr hq.1, bump_score hr (winner_mem w)]
    by_cases h : r i = winner w i
    · simp [h, Ne.symm hne]
    · simp [h]
  have hw : score y (winner w) = score w (winner w) + 2*u := by
    simp [hs _ (winner_mem w)]
  have e : winner y = winner w := by
    apply winner_stable
    intro r hr
    rw [hw, hs r hr]
    split <;> linarith
  refine ⟨e, ⟨q, ⟨hq.1, ?_⟩, by rwa [e]⟩, ?_⟩
  · unfold loss
    rw [e, hw, hs q hq.1, ite_eq_left (Or.inr rfl), add_sub_add_right_eq_sub]
    exact hq.2
  · rintro r ⟨hr,hl⟩ hn
    by_contra hh
    rw [e] at hn
    unfold loss at hl
    rw [e, hw, hs r hr, ite_eq_right (not_or.mpr ⟨hn, hh⟩)] at hl
    linarith [wins w hr]

lemma prob_multiple (i : Level n) {u : ℝ} (hu : 0 < u) :
    (prob n).real {w | ¬ ∃ v, Only u i v w} ≤ 8*u^2 := by
  let s := {w | Active u i w}
  let t := {w | ∃ v, Only u i v w}
  have ht : MeasurableSet t := by
    unfold t
    rw [ofPred_exists]
    exact MeasurableSet.iUnion (only_meas u i)
  have H : Real.exp (-(4*u)) * (prob n).real s ≤ (prob n).real (s ∩ t) := by
    refine transport (fun iv : Route n × Vertex n =>
      bump (iv.1 i) (2*u) + bump iv.2 (2*u)) _
      (fun iv => {w | winner w = iv.1} ∩ s ∩ {w | Only u i iv.2 w})
      (fun iv => ((winner_fiber _).inter (active_meas u i)).inter (only_meas _ _ _))
      (fun iv w hw => ⟨hw.1.2, iv.2, hw.2⟩) ?_ ?_
    · intro a b w ha hb
      obtain ⟨q,hq,hn⟩ := ha.1.2
      exact Prod.ext (ha.1.1.symm.trans hb.1.1)
        ((ha.2 q hq hn).symm.trans (hb.2 q hq hn))
    · rintro w ⟨q,hq,hn⟩
      obtain ⟨e,ac,ho⟩ := double_bump hu i hq hn
      refine ⟨(winner w, q i), fun x => add_nonneg (bump_nonneg _ (by positivity) x)
        (bump_nonneg _ (by positivity) x), ?_, ⟨e,ac⟩,ho⟩
      simp only [Pi.add_apply, Finset.sum_add_distrib, bump_sum]
      ring
  have he : {w | ¬ ∃ v, Only u i v w} = s \ (s ∩ t) := by
    ext w
    change (¬ ∃ v, Only u i v w) ↔ Active u i w ∧ ¬ (Active u i w ∧ ∃ v, Only u i v w)
    refine ⟨fun h => ⟨?_, fun h' => h h'.2⟩, fun h h' => h.2 ⟨h.1,h'⟩⟩
    by_contra hh
    exact h ⟨winner w i, fun q hq hn => (hh ⟨q,hq,hn⟩).elim⟩
  rw [he, measureReal_sdiff inter_subset_left ((active_meas u i).inter ht)]
  have hh : (prob n).real s ≤ 2*u := prob_active _ hu
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(4*u)))
    (measureReal_nonneg (μ := prob n) (s := s))]

/-- At an active level all cheap paths leaving the winner use the same other vertex.
Along a run of active levels each such path makes the same choice throughout. -/
structure Good (u : ℝ) (w : Vertex n → ℝ) : Prop where
  unique : ∀ i, ∃ v, Only u i v w
  left : ∀ j : Step n, OneSided u j.succ j.castSucc w → ¬ Active u j.castSucc w
  right : ∀ j : Step n, OneSided u j.castSucc j.succ w → ¬ Active u j.succ w

lemma prob_bad {u : ℝ} (hu : 0 < u) :
    (prob n).real {w | ¬ Good u w} ≤ (32 * n + 8 : ℝ) * u^2 := by
  let A (i : Level n) := {w | ¬ ∃ v, Only u i v w}
  let B (i j : Level n) := {w | OneSided u i j w ∧ Active u j w}
  have sub : {w | ¬ Good u w} ⊆ (⋃ i, A i) ∪ (⋃ j : Step n, B j.succ j.castSucc) ∪
      (⋃ j : Step n, B j.castSucc j.succ) := by
    intro w hw
    by_contra h
    simp only [mem_union, mem_iUnion, A, B, mem_ofPred_eq] at h
    exact hw ⟨fun i => by by_contra hn; exact h (.inl (.inl ⟨i, hn⟩)),
      fun j hj ha => h (.inl (.inr ⟨j,hj,ha⟩)), fun j hj ha => h (.inr ⟨j,hj,ha⟩)⟩
  have sumB (i j : Step n → Level n) :
      (prob n).real (⋃ k, B (i k) (j k)) ≤ ∑ _k : Step n, 4*u^2 :=
    (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun k _ => prob_one _ _ hu)
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ => prob_multiple i hu))
      (sumB Fin.succ Fin.castSucc))) (sumB Fin.castSucc Fin.succ)).trans ?_))
  simp [Step, Level]
  ring_nf
  exact le_rfl


variable {u : ℝ} {r : Route n}

/-! ### Encoding cheap paths by their departures from the winner -/

def starts (w : Vertex n → ℝ) (q : Route n) : Finset (Step n) :=
  Finset.univ.filter fun j => q j.castSucc = winner w j.castSucc ∧ q j.succ ≠ winner w j.succ

@[simp] lemma mem_starts {j : Step n} : j ∈ starts w q ↔
    q j.castSucc = winner w j.castSucc ∧ q j.succ ≠ winner w j.succ := by simp [starts]

lemma start_inactive (hg : Good u w) (hq : Cheap u w q) {j : Step n}
    (hj : j ∈ starts w q) : ¬ Active u j.castSucc w :=
  hg.left j ⟨q, hq, (mem_starts.mp hj).2, (mem_starts.mp hj).1⟩

lemma starts_inj (hg : Good u w) (hq : Cheap u w q) (hr : Cheap u w r)
    (h : starts w q = starts w r) : q = r := by
  funext i
  induction i using Fin.induction with
  | zero => exact (Finset.mem_filter.mp hq.1).2.1.trans (Finset.mem_filter.mp hr.1).2.1.symm
  | succ i ih =>
    have H : q i.succ = winner w i.succ ↔ r i.succ = winner w i.succ := by
      by_cases e : q i.castSucc = winner w i.castSucc
      · have H := Finset.ext_iff.mp h i
        apply not_iff_not.mp; simpa [e, ← ih] using H
      · constructor
        · intro eq
          by_contra hn
          exact hg.right i ⟨q,hq,e,eq⟩ ⟨r,hr,hn⟩
        · intro eq
          by_contra hn
          exact hg.right i ⟨r,hr,ih ▸ e,eq⟩ ⟨q,hq,hn⟩
    by_cases he : q i.succ = winner w i.succ
    · exact he.trans (H.mp he).symm
    obtain ⟨v,hv⟩ := hg.unique i.succ
    exact (hv q hq he).trans (hv r hr (mt H.mpr he)).symm

def splice (q r : Route n) (j : Step n) : Route n :=
  fun k => if k ≤ j.castSucc then q k else r k

lemma splice_path (hq : q ∈ paths n) (hr : r ∈ paths n) {j : Step n}
    (e : q j.castSucc = r j.castSucc) : splice q r j ∈ paths n := by
  obtain ⟨_, hq0, _, hqs⟩ := Finset.mem_filter.mp hq
  obtain ⟨_, _, hre, hrs⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun i => ?_⟩
  · simp [splice, hq0]
  · rw [splice, ite_eq_right (not_le.mpr j.castSucc_lt_last), hre]
  · unfold splice
    rcases lt_trichotomy i j with h|rfl|h
    · simpa [h,h.le] using hqs i
    · simpa [e] using hrs i
    · simpa [not_le.mpr h, not_lt.mpr h.le] using hrs i

lemma splice_starts {j i : Step n} (e : q j.castSucc = r j.castSucc) :
    i ∈ starts w (splice q r j) ↔
      (i < j ∧ i ∈ starts w q) ∨ (j ≤ i ∧ i ∈ starts w r) := by
  simp only [mem_starts, splice]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.le,not_le.mpr h]
  · simp [e]
  · simp [h.le,not_le.mpr h,not_lt.mpr h.le]

lemma split_loss (w : Vertex n → ℝ) (q : Route n) (j : Step n) :
    loss w (splice q (winner w) j) + loss w (splice (winner w) q j) = loss w q := by
  have he : score w (splice q (winner w) j) + score w (splice (winner w) q j) =
      score w q + score w (winner w) := by
    simp only [score, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    unfold splice
    split <;> first | rfl | exact add_comm _ _
  unfold loss
  linarith

lemma split_cheap (hq : Cheap u w q) {j : Step n}
    (e : q j.castSucc = winner w j.castSucc) :
    Cheap u w (splice q (winner w) j) ∧ Cheap u w (splice (winner w) q j) := by
  have h₁ := splice_path hq.1 (winner_mem w) e
  have h₂ := splice_path (winner_mem w) hq.1 e.symm
  have hn (p : Route n) (hp : p ∈ paths n) : 0 ≤ loss w p := sub_nonneg.mpr (wins _ hp)
  exact ⟨⟨h₁, by linarith [hn _ h₂, split_loss w q j, hq.2]⟩,
    ⟨h₂, by linarith [hn _ h₁, split_loss w q j, hq.2]⟩⟩

@[simp] lemma starts_win (w : Vertex n → ℝ) : starts w (winner w) = ∅ := by
  ext; simp

lemma cut_starts {j : Step n} (e : q j.castSucc = winner w j.castSucc) :
    starts w (splice q (winner w) j) = (starts w q).filter (· < j) ∧
    starts w (splice (winner w) q j) = (starts w q).filter (j ≤ ·) := by
  constructor
  · ext; simp only [splice_starts e, starts_win, Finset.mem_filter]; simp [and_comm]
  · ext; simp only [splice_starts e.symm, starts_win, Finset.mem_filter]; simp [and_comm]

def hits (w : Vertex n → ℝ) (u : ℝ) : Finset (Step n) :=
  Finset.univ.filter fun j => ∃ g, successorGap w j = some g ∧ g ≤ u

def gap (w : Vertex n → ℝ) (j : Step n) := (successorGap w j).getD 0

lemma gap_min {j : Step n} (h : (alternatives (winner w) j).Nonempty) :
    successorGap w j = some (gap w j) ∧
    (∃ q ∈ alternatives (winner w) j, loss w q = gap w j) ∧
    ∀ q ∈ alternatives (winner w) j, gap w j ≤ loss w q := by
  simp only [gap, successorGap, dite_eq_left h, Option.getD_some, loss]
  obtain ⟨q,hq,eq⟩ := Finset.exists_mem_eq_sup' h (score w)
  exact ⟨trivial, ⟨q,hq, by rw [eq]⟩, fun r hr => sub_le_sub_left (Finset.le_sup' (score w) hr) _⟩

lemma alt_start {j : Step n} (hq : q ∈ alternatives (winner w) j) :
    j ∈ starts w q ∧ ∀ i ∈ starts w q, j ≤ i := by
  obtain ⟨_,h,hn⟩ := Finset.mem_filter.mp hq
  exact ⟨mem_starts.mpr ⟨h _ le_rfl,hn⟩, fun i hi => le_of_not_gt fun he =>
    (mem_starts.mp hi).2 (h _ (Fin.succ_le_castSucc_iff.mpr he))⟩

lemma starts_subset (hq : Cheap u w q) : starts w q ⊆ hits w u := by
  intro j hj
  obtain ⟨e,hn⟩ := mem_starts.mp hj
  have ha : splice (winner w) q j ∈ alternatives (winner w) j := by
    refine Finset.mem_filter.mpr ⟨(split_cheap hq e).2.1, fun k hk => ite_eq_left hk, ?_⟩
    simpa [splice] using hn
  obtain ⟨hg,_,hmin⟩ := gap_min ⟨_,ha⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hg,
    (hmin _ ha).trans (split_cheap hq e).2.2⟩

lemma hit_witness {j : Step n} (hj : j ∈ hits w u) :
    ∃ q, Cheap u w q ∧ starts w q = {j} ∧ loss w q = gap w j := by
  obtain ⟨_,g,he,hle⟩ := Finset.mem_filter.mp hj
  have ha : (alternatives (winner w) j).Nonempty := by
    by_contra hn
    simp [successorGap,hn] at he
  obtain ⟨hg,⟨q,hq,hl⟩,hmin⟩ := gap_min ha
  have hc : Cheap u w q := ⟨(Finset.mem_filter.mp hq).1,
    hl.le.trans ((Option.some.inj (hg.symm.trans he)).le.trans hle)⟩
  obtain ⟨hst,hfirst⟩ := alt_start hq
  let s := (starts w q).erase j
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp (s.min'_mem hs)
    have hji : j < i := lt_of_le_of_ne (hfirst i hi) (Ne.symm hne)
    have e := (mem_starts.mp hi).1
    obtain ⟨hp,hr⟩ := split_cheap hc e
    refine ⟨_, hp, ?_, le_antisymm ?_ (hmin _ ?_)⟩
    · rw [(cut_starts e).1]
      ext k
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h => ?_, by rintro rfl; exact ⟨hst,hji⟩⟩
      by_contra hn
      exact (not_le.mpr h.2) (s.min'_le _ (Finset.mem_erase.mpr ⟨hn,h.1⟩))
    · have hh : 0 ≤ loss w (splice (winner w) q i) := sub_nonneg.mpr (wins _ hr.1)
      linarith [split_loss w q i]
    · obtain ⟨_,ha',hn⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hp.1, fun k hk => ?_, ?_⟩
      · exact (ite_eq_left (hk.trans (Fin.castSucc_le_castSucc_iff.mpr hji.le))).trans (ha' k hk)
      · rw [splice, ite_eq_left (Fin.succ_le_castSucc_iff.mpr hji)]; exact hn
  · refine ⟨q,hc,?_,hl⟩
    ext k
    rw [Finset.mem_singleton]
    exact ⟨fun hk => by by_contra hn; exact hs ⟨k,Finset.mem_erase.mpr ⟨hn,hk⟩⟩,
      by rintro rfl; exact hst⟩

lemma gap_nonneg {j : Step n} (hj : j ∈ hits w u) : 0 ≤ gap w j := by
  obtain ⟨q,hq,_,he⟩ := hit_witness hj
  rw [← he]
  exact sub_nonneg.mpr (wins _ hq.1)

lemma join_loss (w : Vertex n → ℝ) (q r : Route n) (j : Step n)
    (h : splice r q j ∈ paths n) :
    loss w (splice q r j) ≤ loss w q + loss w r := by
  have he : score w (splice q r j) + score w (splice r q j) =
      score w q + score w r := by
    simp only [score, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold splice
    split <;> first | rfl | exact add_comm _ _
  unfold loss
  linarith [wins w h]

lemma realize (hg : Good u w) (s : Finset (Step n)) (hs : s ⊆ hits w u)
    (hu : ∑ j ∈ s, gap w j ≤ u) :
    ∃ q, Cheap u w q ∧ starts w q = s ∧ loss w q ≤ ∑ j ∈ s, gap w j := by
  induction s using Finset.induction_on_max with
  | empty =>
    simp only [Finset.sum_empty] at hu
    exact ⟨winner w, ⟨winner_mem _, by simpa [loss] using hu⟩, starts_win _, by simp [loss]⟩
  | insert j s hj ih =>
    have hn : j ∉ s := fun h => lt_irrefl _ (hj j h)
    have hm := hs (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hn] at hu ⊢
    obtain ⟨q,hq,eq,hb⟩ := ih (fun k hk => hs (Finset.mem_insert_of_mem hk))
      ((le_add_of_nonneg_left (gap_nonneg hm)).trans hu)
    obtain ⟨r,hr,er,hl⟩ := hit_witness hm
    have hst : j ∈ starts w r := by simp [er]
    have e : q j.castSucc = r j.castSucc := by
      rw [(mem_starts.mp hst).1]
      exact by_contra fun h => start_inactive hg hr hst ⟨q,hq,h⟩
    have hb' := join_loss w q r j (splice_path hr.1 hq.1 e.symm)
    have hh : loss w (splice q r j) ≤ gap w j + ∑ i ∈ s, gap w i := by linarith
    refine ⟨_,⟨splice_path hq.1 hr.1 e, hh.trans hu⟩,?_,hh⟩
    ext i
    rw [splice_starts e, eq, er, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.elim (fun a => .inr a.2) (fun a => .inl a.2),
      by rintro (rfl|hi); exact .inr ⟨le_rfl,rfl⟩; exact .inl ⟨hj i hi, hi⟩⟩

lemma loss_bound (hq : Cheap u w q) : ∑ j ∈ starts w q, gap w j ≤ loss w q := by
  suffices ∀ s : Finset (Step n), ∀ r, Cheap u w r → starts w r = s →
      ∑ j ∈ s, gap w j ≤ loss w r from this _ _ hq rfl
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro r hr _
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (wins _ hr.1)
  | insert j s hj ih =>
    intro r hr he
    have hn : j ∉ s := fun h => lt_irrefl _ (hj j h)
    have hst : j ∈ starts w r := by simp [he]
    obtain ⟨e,hne⟩ := mem_starts.mp hst
    obtain ⟨hp,ht⟩ := split_cheap hr e
    have he' : starts w (splice r (winner w) j) = s := by
      rw [(cut_starts e).1,he,Finset.filter_insert,ite_eq_right (lt_irrefl _),
        Finset.filter_eq_self.mpr hj]
    have ha : splice (winner w) r j ∈ alternatives (winner w) j := by
      refine Finset.mem_filter.mpr ⟨ht.1,fun k hk => ite_eq_left hk,?_⟩
      simpa [splice] using hne
    rw [Finset.sum_insert hn, add_comm, ← split_loss w r j]
    exact add_le_add (ih _ hp he') ((gap_min ⟨_,ha⟩).2.2 _ ha)

lemma loss_eq (hg : Good u w) (hq : Cheap u w q) :
    loss w q = ∑ j ∈ starts w q, gap w j := by
  obtain ⟨r,hr,he,hl⟩ := realize hg _ (starts_subset hq) ((loss_bound hq).trans hq.2)
  rw [starts_inj hg hr hq he] at hl
  exact le_antisymm hl (loss_bound hq)

/-- The label set records multiplicities even for equal subset sums. -/
lemma path_subsets (hg : Good u w) (F : ℝ → ℝ) (hF : ∀ x, u < x → F x = 0) :
    ∑ q ∈ paths n, F (loss w q) =
      ∑ s ∈ (hits w u).powerset, F (∑ j ∈ s, gap w j) := by
  have trim {α : Type} (s : Finset α) (g : α → ℝ) :
      ∑ a ∈ s, F (g a) = ∑ a ∈ s.filter (fun a => g a ≤ u), F (g a) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split; rfl; exact hF _ (lt_of_not_ge ‹_›)
  rw [trim _ (loss w), trim (hits w u).powerset (fun s => ∑ j ∈ s, gap w j)]
  apply Finset.sum_bij (fun q _ => starts w q)
  · intro q hq
    have h : Cheap u w q := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (starts_subset h),
      (loss_bound h).trans h.2⟩
  · exact fun q hq r hr => starts_inj hg (Finset.mem_filter.mp hq) (Finset.mem_filter.mp hr)
  · intro s hs
    obtain ⟨hs,hle⟩ := Finset.mem_filter.mp hs
    obtain ⟨q,hq,he,_⟩ := realize hg s (Finset.mem_powerset.mp hs) hle
    exact ⟨q, Finset.mem_filter.mpr hq,he⟩
  · exact fun q hq => congrArg F (loss_eq hg (Finset.mem_filter.mp hq))


variable {j : Step n} {t δ : ℝ} {y : Vertex n → ℝ}

/-! ### Changing one gap while fixing the remaining small gaps -/

lemma hit_iff : j ∈ hits w u ↔ (alternatives (winner w) j).Nonempty ∧ gap w j ≤ u := by
  by_cases ha : (alternatives (winner w) j).Nonempty
  · simp [hits, (gap_min ha).1, ha]
  · simp [hits, successorGap, ha]

lemma has_start (hq : q ∈ paths n) (hj : j ∈ starts w q) :
    gap w j ≤ loss w q := (hit_iff.mp (starts_subset (u := loss w q) ⟨hq,le_rfl⟩ hj)).2

lemma prob_hit (j : Step n) (hu : 0 < u) :
    (prob n).real {w | j ∈ hits w u} ≤ 2*u := by
  refine le_trans ?_ (prob_active j.succ hu)
  refine measureReal_mono ?_
  intro w hw
  obtain ⟨q,hq,he,_⟩ := hit_witness hw
  exact ⟨q,hq,(mem_starts.mp (show j ∈ starts w q by simp [he])).2⟩

lemma meas_hit (j : Step n) (u : ℝ) : MeasurableSet {w | j ∈ hits w u} := by
  have eq : {w | j ∈ hits w u} = ⋃ q, {w | Cheap u w q} ∩ {w | j ∈ starts w q} := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨q,hq,he,_⟩ := hit_witness h
      exact ⟨q,hq,by simp [he]⟩
    · rintro ⟨q,hq,hj⟩
      exact starts_subset hq hj
  rw [eq]
  refine MeasurableSet.iUnion fun q => (cheap_meas u q).inter ?_
  simp only [mem_starts]
  exact measurable_by_winner (s := fun _ p => q j.castSucc = p j.castSucc ∧ q j.succ ≠ p j.succ)
    fun _ => measurableSet_setOfPred.mpr measurable_const

lemma prob_active_hit (j : Step n) (ht : 0 < t) (hu : 0 < u) :
    (prob n).real {w | j ∈ hits w t ∧ Active u j.castSucc w} ≤ 4*u*t := by
  let s := {w | j ∈ hits w t}
  have hs : (prob n).real s ≤ 2*t := prob_hit _ ht
  have H : Real.exp (-(2*u)) * (prob n).real s ≤
      (prob n).real (s \ {w | Active u j.castSucc w}) := by
    apply transport_win ((meas_hit j t).diff (active_meas u j.castSucc))
      (fun p => bump (p j.castSucc) (2*u))
    intro w hw
    refine ⟨bump_nonneg _ (by positivity), bump_sum _ _, winner_bump _ _ (by positivity),
      ?_, inactive_bump _ _ hu⟩
    obtain ⟨q,hq,he,_⟩ := hit_witness hw
    have hj : j ∈ starts w q := by simp [he]
    have e := (mem_starts.mp hj).1
    refine starts_subset (q := q) (u := t) (w := w + bump (winner w j.castSucc) (2*u))
      ⟨hq.1, ?_⟩ ?_
    · unfold loss
      rw [winner_bump _ _ (by positivity), bump_score hq.1 (winner_mem w),
        bump_score (winner_mem w) (winner_mem w), ite_eq_left rfl, ite_eq_left e,
        add_sub_add_right_eq_sub]
      exact hq.2
    · rw [mem_starts, winner_bump _ _ (by positivity)]
      exact mem_starts.mp hj
  rw [show s \ {w | Active u j.castSucc w} = s \ (s ∩ {w | Active u j.castSucc w}) by ext; simp,
    measureReal_sdiff inter_subset_left ((meas_hit j t).inter (active_meas u j.castSucc))] at H
  change (prob n).real (s ∩ {w | Active u j.castSucc w}) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*u)))
    (measureReal_nonneg (μ := prob n) (s := s))]

lemma other_step {a b c d : Vertex n} (hb : IsStep a b) (hc : IsStep a c)
    (hd : IsStep a d) (hcb : c ≠ b) (hdb : d ≠ b) : c = d := by
  simp only [IsStep, Ne, Prod.ext_iff, Fin.ext_iff] at *
  omega

def other (p : Route n) (j : Step n) : Route n :=
  if h : (alternatives p j).Nonempty then h.choose else p

lemma other_mem (h : (alternatives p j).Nonempty) : other p j ∈ alternatives p j := by
  rw [other, dite_eq_left h]
  exact h.choose_spec

lemma other_eq (hp : p ∈ paths n) (ha : (alternatives p j).Nonempty)
    (hq : q ∈ paths n) (e : q j.castSucc = p j.castSucc) (hn : q j.succ ≠ p j.succ) :
    q j.succ = other p j j.succ := by
  obtain ⟨hr,er,nr⟩ := Finset.mem_filter.mp (other_mem ha)
  exact other_step ((Finset.mem_filter.mp hp).2.2.2 j)
    (e ▸ (Finset.mem_filter.mp hq).2.2.2 j)
    (er _ le_rfl ▸ (Finset.mem_filter.mp hr).2.2.2 j) hn nr

/-- The three increments sum to 4t independently of δ. The first protects the
winner against paths that already disagree at the departure level. -/
def move (j : Step n) (t δ : ℝ) (p : Route n) :=
  bump (p j.castSucc) (2*t-δ) + bump (p j.succ) (t+δ) + bump (other p j j.succ) t

lemma move_sum (p : Route n) : ∑ x, move j t δ p x = 4*t := by
  simp only [move, Pi.add_apply, Finset.sum_add_distrib, bump_sum]
  ring

lemma move_nn (hd : δ ∈ Icc (-t) t) (p : Route n) (x : Vertex n) :
    0 ≤ move j t δ p x := by
  obtain ⟨h₁,h₂⟩ := hd
  exact add_nonneg (add_nonneg (bump_nonneg _ (by linarith) x)
    (bump_nonneg _ (by linarith) x)) (bump_nonneg _ (by linarith) x)

lemma move_score (h : (alternatives (winner w) j).Nonempty) (hq : q ∈ paths n) :
    score (w + move j t δ (winner w)) q = score w q +
      (if q j.castSucc = winner w j.castSucc then 2*t-δ else 0) +
      (if q j.succ = winner w j.succ then t+δ else 0) +
      (if q j.succ = other (winner w) j j.succ then t else 0) := by
  rw [move, ← add_assoc, ← add_assoc, bump_score hq (Finset.mem_filter.mp (other_mem h)).1,
    bump_score hq (winner_mem w), bump_score hq (winner_mem w)]

lemma move_loss (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hq : q ∈ paths n) :
    let y := w + move j t δ (winner w)
    let L := score y (winner w) - score y q
    (q j.castSucc ≠ winner w j.castSucc → loss w q + t ≤ L) ∧
    (q j.castSucc = winner w j.castSucc →
      L = loss w q + if q j.succ = winner w j.succ then 0 else δ) := by
  have hn := (Finset.mem_filter.mp (other_mem h)).2.2
  dsimp only
  rw [move_score h (winner_mem w), move_score h hq, ite_eq_left rfl,
    ite_eq_left rfl, ite_eq_right (Ne.symm hn)]
  unfold loss
  constructor
  · intro e
    rw [ite_eq_right e]
    obtain ⟨h₁,h₂⟩ := hd
    by_cases he : q j.succ = winner w j.succ
    · rw [he, ite_eq_left rfl, ite_eq_right (Ne.symm hn)]
      linarith
    rw [ite_eq_right he]
    split <;> linarith
  · intro e
    rw [ite_eq_left e]
    by_cases he : q j.succ = winner w j.succ
    · rw [he, ite_eq_left rfl, ite_eq_right (Ne.symm hn)]
      simp
    rw [ite_eq_right he, ite_eq_left (other_eq (winner_mem w) h hq e he)]
    simp [he]; ring

lemma move_winner (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hg : 0 < gap w j + δ) :
    winner (w + move j t δ (winner w)) = winner w := by
  let y := w + move j t δ (winner w)
  have hL (q : Route n) (hq : q ∈ paths n) :
      loss w q ≤ score y (winner w) - score y q ∨ score y q < score y (winner w) := by
    obtain ⟨ha,hb⟩ := move_loss h hd hq
    by_cases e : q j.castSucc = winner w j.castSucc
    · specialize hb e
      by_cases hn : q j.succ = winner w j.succ
      · rw [ite_eq_left hn, add_zero] at hb
        exact .inl hb.ge
      · rw [ite_eq_right hn] at hb
        exact .inr (sub_pos.mp (hb.symm ▸ lt_of_lt_of_le hg
          (add_le_add_left (has_start hq (mem_starts.mpr ⟨e,hn⟩)) δ)))
    exact .inl ((le_add_of_nonneg_right (by linarith [hd.1,hd.2] : 0 ≤ t)).trans (ha e))
  have hh := List.mem_argmax_iff.mp (winner_argmax w)
  have he : winner w ∈ List.argmax (score y) (paths n).toList := by
    refine List.mem_argmax_iff.mpr ⟨hh.1, fun a ha => ?_, fun a ha ht => hh.2.2 a ha ?_⟩
    · rcases hL _ (Finset.mem_toList.mp ha) with hl | hl
      · unfold loss at hl
        linarith [hh.2.1 a ha]
      exact hl.le
    · have hl := (hL _ (Finset.mem_toList.mp ha)).resolve_right (not_lt.mpr ht)
      unfold loss at hl
      linarith
  exact Option.some.inj (Eq.trans (Eq.symm (winner_argmax y)) he)

lemma move_gap (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hg : 0 < gap w j + δ) :
    gap (w + move j t δ (winner w)) j = gap w j + δ := by
  let y := w + move j t δ (winner w)
  have he : winner y = winner w := move_winner h hd hg
  have h' : (alternatives (winner y) j).Nonempty := by rwa [he]
  have hh (q : Route n) (hq : q ∈ alternatives (winner w) j) :
      loss y q = loss w q + δ := by
    obtain ⟨e,hn⟩ := mem_starts.mp (alt_start hq).1
    unfold loss
    rw [he, (move_loss h hd (Finset.mem_filter.mp hq).1).2 e, ite_eq_right hn]
    rfl
  obtain ⟨_,⟨q,hq,hq'⟩,hqmin⟩ := gap_min h
  obtain ⟨_,⟨r,hr,hr'⟩,hrmin⟩ := gap_min h'
  rw [he] at hr hrmin
  change gap y j = _
  linarith [hh _ hq, hh _ hr, hqmin _ hr, hrmin _ hq]

lemma move_preserves {k : Step n} (hk : k ≠ j)
    (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hg : 0 < gap w j + δ) (_hu : u ≤ t) (ha : ¬ Active u j.castSucc w)
    (hq : q ∈ paths n) (hs : starts w q = {k})
    (hc : loss w q ≤ u ∨ loss (w + move j t δ (winner w)) q ≤ u) :
    loss (w + move j t δ (winner w)) q = loss w q := by
  obtain ⟨h₁,h₂⟩ := move_loss h hd hq
  unfold loss at hc ⊢
  rw [move_winner h hd hg] at hc ⊢
  have e : q j.castSucc = winner w j.castSucc := by
    by_contra hn
    have H : u < loss w q := lt_of_not_ge (fun hl => ha ⟨q,⟨hq,hl⟩,hn⟩)
    unfold loss at H h₁
    rcases hc with hc|hc <;> linarith [h₁ hn, hd.1, hd.2]
  have e' : q j.succ = winner w j.succ := by
    by_contra hn
    have hh : j ∈ starts w q := mem_starts.mpr ⟨e,hn⟩
    rw [hs,Finset.mem_singleton] at hh
    exact hk hh.symm
  rw [h₂ e,ite_eq_left e',add_zero]
  rfl

lemma move_rest (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hg : 0 < gap w j + δ) (hu : u ≤ t) (ha : ¬ Active u j.castSucc w) :
    let y := w + move j t δ (winner w)
    (hits y u).erase j = (hits w u).erase j ∧
    ∀ k ∈ (hits w u).erase j, gap y k = gap w k := by
  intro y
  have he : winner y = winner w := move_winner h hd hg
  have hs (q : Route n) : starts y q = starts w q := by unfold starts; rw [he]
  have fwd (k : Step n) (hk : k ≠ j) (hw : k ∈ hits w u) :
      k ∈ hits y u ∧ gap y k ≤ gap w k := by
    obtain ⟨q,hq,eq,hl⟩ := hit_witness hw
    have hq' : Cheap u y q :=
      ⟨hq.1, (move_preserves hk h hd hg hu ha hq.1 eq (.inl hq.2)).le.trans hq.2⟩
    have hm : k ∈ starts y q := by rw [hs,eq]; simp
    exact ⟨starts_subset hq' hm, (has_start hq.1 hm).trans
      ((move_preserves hk h hd hg hu ha hq.1 eq (.inl hq.2)).trans hl).le⟩
  have rev (k : Step n) (hk : k ≠ j) (hy : k ∈ hits y u) :
      k ∈ hits w u ∧ gap w k ≤ gap y k := by
    obtain ⟨q,hq,eq,hl⟩ := hit_witness hy
    rw [hs] at eq
    have hq' : Cheap u w q :=
      ⟨hq.1, (move_preserves hk h hd hg hu ha hq.1 eq (.inr hq.2)).ge.trans hq.2⟩
    have hm : k ∈ starts w q := by simp [eq]
    exact ⟨starts_subset hq' hm, (has_start hq.1 hm).trans
      ((move_preserves hk h hd hg hu ha hq.1 eq (.inr hq.2)).symm.trans hl).le⟩
  constructor
  · ext k
    simp only [Finset.mem_erase]
    exact ⟨fun a => ⟨a.1,(rev k a.1 a.2).1⟩, fun a => ⟨a.1,(fwd k a.1 a.2).1⟩⟩
  · intro k hk
    obtain ⟨hn,hw⟩ := Finset.mem_erase.mp hk
    exact le_antisymm (fwd k hn hw).2 (rev k hn (fwd k hn hw).1).2


/-! ### Integrating the translation over both gap windows -/

lemma meas_gap (j : Step n) : Measurable (fun w => gap w j) := by
  intro s hs
  change MeasurableSet {w | gap w j ∈ s}
  unfold gap successorGap
  apply measurable_by_winner (s := fun w p =>
    (if h : (alternatives p j).Nonempty then some (score w p -
      (alternatives p j).sup' h (score w)) else none).getD 0 ∈ s)
  intro p
  by_cases h : (alternatives p j).Nonempty
  · simp only [dite_eq_left h, Option.getD_some]
    have hc (r : Route n) : Continuous (fun w => score w r) := by unfold score; fun_prop
    exact ((hc p).sub (Continuous.finset_sup'_apply (f := fun r w => score w r) h
      (fun r _ => hc r))).measurable hs
  · simp only [dite_eq_right h, Option.getD_none]
    exact measurableSet_setOfPred.mpr measurable_const

lemma int01 {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)

lemma int_transport {f g : (Vertex n → ℝ) → ℝ}
    (hf : Measurable f) (hf' : ∀ w, f w ∈ Icc (0:ℝ) 1)
    (hg : Measurable g) (hg' : ∀ w, g w ∈ Icc (0:ℝ) 1)
    (a : Route n → Vertex n → ℝ) (c : ℝ)
    (h : ∀ w, 0 < f w → (∀ x, 0 ≤ a (winner w) x) ∧ ∑ x, a (winner w) x = c ∧
      winner (w + a (winner w)) = winner w ∧ f w ≤ g (w + a (winner w))) :
    Real.exp (-c) * (∫ w, f w ∂prob n) ≤ ∫ w, g w ∂prob n := by
  have layer (F : (Vertex n → ℝ) → ℝ) (hm : Measurable F) (hb : ∀ w, F w ∈ Icc (0:ℝ) 1) :=
    (int01 (μ := prob n) hm hb).integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun w => (hb w).1) (Eventually.of_forall fun w => (hb w).2)
  have hi (F : (Vertex n → ℝ) → ℝ) :
      IntegrableOn (fun z => (prob n).real {w | z ≤ F w}) (Ioc (0:ℝ) 1) := by
    refine int01 (Antitone.measurable fun x y hxy =>
      measureReal_mono fun w hw => hxy.trans hw) ?_
    exact fun z => ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans probReal_univ.le⟩
  rw [layer f hf hf', layer g hg hg', ← integral_const_mul]
  refine setIntegral_mono_on ((hi f).const_mul _) (hi g) measurableSet_Ioc fun z hz => ?_
  refine transport_win (measurableSet_le measurable_const hg) a _ ?_
  intro w hw
  obtain ⟨hn,hs,he,hg⟩ := h w (hz.1.trans_le hw)
  exact ⟨hn,hs,he,le_trans hw hg⟩

lemma integrate_shifts {a b x : ℝ} (ha : a ≤ t) (hb : b ≤ t) (hx : x ∈ Icc 0 a)
    (f : ℝ → ℝ) :
    (∫ z in Icc (-t) t, if x + z ∈ Ioc 0 b then f (x+z) else 0) = ∫ z in Icc 0 b, f z := by
  rw [integral_Icc_eq_integral_Ioc (f := f), ← integral_indicator measurableSet_Ioc,
    ← integral_add_left_eq_self (μ := volume) _ x]
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases h : x+z ∈ Ioc 0 b
  · have h' : z ∈ Icc (-t) t := by constructor <;> linarith [h.1,h.2,hx.1,hx.2]
    simp only [indicator_of_mem h', indicator_of_mem h, ite_eq_left h]
  · simp only [indicator, ite_eq_right h, ite_self]

lemma integrate_shifts_rev {a b x : ℝ} (ha : a ≤ t) (hb : b ≤ t) (hx : x ∈ Icc 0 b)
    (f : ℝ → ℝ) :
    (∫ z in Icc (-t) t, if x - z ∈ Icc 0 a then f (x-z) else 0) = ∫ z in Icc 0 a, f z := by
  rw [← integral_indicator (s := Icc 0 a) measurableSet_Icc,
    ← integral_sub_left_eq_self _ volume x, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases h : x-z ∈ Icc 0 a
  · have h' : z ∈ Icc (-t) t := by constructor <;> linarith [h.1,h.2,hx.1,hx.2]
    simp only [indicator_of_mem h', indicator_of_mem h, ite_eq_left h]
  · simp only [indicator, ite_eq_right h, ite_self]

def Rest (u : ℝ) (j : Step n) (w y : Vertex n → ℝ) :=
  (hits y u).erase j = (hits w u).erase j ∧
    ∀ k ∈ (hits w u).erase j, gap y k = gap w k

lemma swap_bound {f g : ℝ → (Vertex n → ℝ) → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf' : ∀ z w, f z w ∈ Icc (0:ℝ) 1)
    (hg : Measurable (Function.uncurry g)) (hg' : ∀ z w, g z w ∈ Icc (0:ℝ) 1)
    (h : ∀ z ∈ Icc (-t) t, ∀ w, 0 < f z w →
      winner (w + move j t z (winner w)) = winner w ∧
      f z w ≤ g z (w + move j t z (winner w))) :
    Real.exp (-(4*t)) * (∫ w, ∫ z in Icc (-t) t, f z w ∂volume ∂prob n) ≤
      ∫ w, ∫ z in Icc (-t) t, g z w ∂volume ∂prob n := by
  have hfi := int01 (μ := (volume.restrict (Icc (-t) t)).prod (prob n)) hf
    (fun p => hf' p.1 p.2)
  have hgi := int01 (μ := (volume.restrict (Icc (-t) t)).prod (prob n)) hg
    (fun p => hg' p.1 p.2)
  rw [← integral_integral_swap hfi, ← integral_integral_swap hgi, ← integral_const_mul]
  refine setIntegral_mono_on (hfi.integral_prod_left.const_mul _) hgi.integral_prod_left
    measurableSet_Icc fun z hz => ?_
  exact int_transport (f := f z) (g := g z)
    (hf.comp (measurable_const.prodMk measurable_id)) (hf' z)
    (hg.comp (measurable_const.prodMk measurable_id)) (hg' z) (move j t z) _
    (fun w hw => ⟨move_nn hz _,move_sum _,h z hz w hw⟩)

def marked (j : Step n) (a : ℝ) (F : (Vertex n → ℝ) → ℝ → ℝ) (w : Vertex n → ℝ) :=
  if j ∈ hits w a then F w (gap w j) else 0

lemma marked_meas {F : (Vertex n → ℝ) → ℝ → ℝ}
    (h : Measurable (Function.uncurry F)) (j : Step n) (a : ℝ) :
    Measurable (marked j a F) :=
  Measurable.ite (meas_hit j a) (h.comp (measurable_id.prodMk (meas_gap j))) measurable_const

/-- Compare marking a gap in [0,a] and integrating a new mark in [0,b] with
the reverse operation. The test can see both marks and the remaining small gaps. -/
lemma marked_compare {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (hat : a ≤ t) (hbt : b ≤ t) (hut : u ≤ t)
    (H : (Vertex n → ℝ) → ℝ → ℝ → ℝ)
    (hm : Measurable (fun p : (Vertex n → ℝ) × ℝ × ℝ => H p.1 p.2.1 p.2.2))
    (hB : ∀ w x z, H w x z ∈ Icc (0:ℝ) 1)
    (he : ∀ w y, Rest u j w y → ∀ x z, H w x z = H y x z) :
    Real.exp (-(4*t)) * ((∫ w, marked j a (fun w x => ∫ z in Icc 0 b, H w x z) w ∂prob n)
      - 4*u*a*b) ≤ ∫ w, marked j b (fun w z => ∫ x in Icc 0 a, H w x z) w ∂prob n := by
  let f (d : ℝ) (w : Vertex n → ℝ) :=
    if (j ∈ hits w a ∧ ¬ Active u j.castSucc w) ∧ gap w j + d ∈ Ioc 0 b then
      H w (gap w j) (gap w j + d) else 0
  let g (d : ℝ) (w : Vertex n → ℝ) :=
    if j ∈ hits w b ∧ gap w j - d ∈ Icc 0 a then H w (gap w j - d) (gap w j) else 0
  have mg : Measurable (fun p : ℝ × (Vertex n → ℝ) => gap p.2 j) := (meas_gap j).comp measurable_snd
  have mf : Measurable (Function.uncurry f) :=
    Measurable.ite ((((meas_hit j a).inter (active_meas u j.castSucc).compl).preimage
      measurable_snd).inter ((mg.add measurable_fst) measurableSet_Ioc))
      (hm.comp (measurable_snd.prodMk (mg.prodMk (mg.add measurable_fst)))) measurable_const
  have mg' : Measurable (Function.uncurry g) :=
    Measurable.ite (((meas_hit j b).preimage measurable_snd).inter
      ((mg.sub measurable_fst) measurableSet_Icc))
      (hm.comp (measurable_snd.prodMk ((mg.sub measurable_fst).prodMk mg))) measurable_const
  have bf (d w) : f d w ∈ Icc (0:ℝ) 1 := by
    unfold f; split; exact hB _ _ _; exact ⟨le_rfl,zero_le_one⟩
  have bg (d w) : g d w ∈ Icc (0:ℝ) 1 := by
    unfold g; split; exact hB _ _ _; exact ⟨le_rfl,zero_le_one⟩
  have key := swap_bound (t := t) (j := j) (f := f) (g := g) mf bf mg' bg (by
    intro d hd w hw
    unfold f at hw ⊢
    split at hw
    · rename_i h
      obtain ⟨⟨hj,hna⟩,hnew⟩ := h
      have h₀ := gap_nonneg hj
      obtain ⟨hA,hx⟩ := hit_iff.mp hj
      have ew := move_winner hA hd hnew.1
      have eg := move_gap hA hd hnew.1
      have hr : Rest u j w (w + move j t d (winner w)) := move_rest hA hd hnew.1 hut hna
      have hy : j ∈ hits (w + move j t d (winner w)) b :=
        hit_iff.mpr ⟨by rwa [ew], eg.le.trans hnew.2⟩
      refine ⟨ew,?_⟩
      unfold g
      rw [ite_eq_left ⟨⟨hj,hna⟩,hnew⟩, eg, add_sub_cancel_right,
        ite_eq_left ⟨hy, ⟨h₀,hx⟩⟩, he _ _ hr]
    · exact False.elim ((lt_irrefl _) hw))
  have eqg (w : Vertex n → ℝ) :
      (∫ d in Icc (-t) t, g d w) = marked j b (fun w z => ∫ x in Icc 0 a, H w x z) w := by
    by_cases h : j ∈ hits w b
    · simp only [g, h, true_and, marked, ite_true]
      exact integrate_shifts_rev hat hbt ⟨gap_nonneg h,(hit_iff.mp h).2⟩ (fun x => H w x _)
    · simp [g,h,marked]
  simp_rw [eqg] at key
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) key
  let s := {w | j ∈ hits w a ∧ Active u j.castSucc w}
  have ms : MeasurableSet s := (meas_hit j a).inter (active_meas u j.castSucc)
  let F := marked j a (fun w x => ∫ z in Icc 0 b, H w x z)
  have mF : Measurable F := by
    apply marked_meas
    have m : Measurable (fun p : ((Vertex n → ℝ) × ℝ) × ℝ => H p.1.1 p.1.2 p.2) :=
      hm.comp (by fun_prop : Measurable (fun p : ((Vertex n → ℝ) × ℝ) × ℝ =>
        (p.1.1,p.1.2,p.2)))
    exact (m.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 b))).measurable
  have hF (w) : ‖F w‖ ≤ b := by
    unfold F marked
    split
    · refine (norm_integral_le_integral_norm _).trans ?_
      have h : IntegrableOn (H w (gap w j)) (Icc 0 b) :=
        int01 (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) (hB _ _)
      refine (integral_mono h.norm (integrable_const 1) (fun z => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_of_nonneg (hB _ _ z).1]
        exact (hB _ _ _).2
      · simp [Real.volume_real_Icc,hb.le]
    · simpa using hb.le
  have hi := (int01 (μ := (volume.restrict (Icc (-t) t)).prod (prob n)) mf
    (fun p => bf p.1 p.2)).integral_prod_right
  have hi' := (integrable_const (μ := prob n) b).indicator ms
  rw [sub_le_iff_le_add]
  refine le_trans (b := ∫ w, (∫ d in Icc (-t) t, f d w) + s.indicator (fun _ => b) w ∂prob n)
    (integral_mono (Integrable.of_bound mF.aestronglyMeasurable b (Eventually.of_forall hF))
      (hi.add hi') ?_) ?_
  · intro w
    by_cases hj : j ∈ hits w a
    · by_cases h : Active u j.castSucc w
      · have h' : w ∈ s := ⟨hj,h⟩
        simp only [f,h,not_true_eq_false,and_false,false_and,ite_false,integral_zero,
          indicator_of_mem h', zero_add]
        exact (le_abs_self _).trans (hF w)
      · have h' : w ∉ s := fun e => h e.2
        simp only [indicator_of_notMem h',add_zero,f,hj,h,not_false_eq_true,and_self,
          true_and,marked,ite_true]
        exact (integrate_shifts hat hbt ⟨gap_nonneg hj,(hit_iff.mp hj).2⟩ (H w _)).ge
    · have h' : w ∉ s := fun e => hj e.1
      simp [marked,f,hj,indicator_of_notMem h']
  · simp only [Function.uncurry_apply_pair] at hi
    rw [integral_add hi hi', integral_indicator ms, setIntegral_const, smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (prob_active_hit j ha hu) hb.le)


lemma marked_bound (j : Step n) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (F : (Vertex n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ w x, F w x ∈ Icc 0 c) :
    (∫ w, marked j a F w ∂prob n) ∈ Icc 0 (2*a*c) := by
  have h (w) : marked j a F w ∈ Icc 0 c := by
    unfold marked; split; exact hb _ _; exact ⟨le_rfl,hc⟩
  have hi : Integrable (marked j a F) (prob n) :=
    Integrable.of_bound (marked_meas hm j a).aestronglyMeasurable c
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h w).1]; exact (h w).2)
  refine ⟨integral_nonneg fun w => (h w).1,?_⟩
  refine le_trans (integral_mono hi ((integrable_const c).indicator (meas_hit j a)) ?_) ?_
  · intro w
    unfold marked
    by_cases hw : j ∈ hits w a
    · rw [ite_eq_left hw, indicator_of_mem (show w ∈ {w | j ∈ hits w a} from hw)]
      exact (hb _ _).2
    rw [ite_eq_right hw, indicator_of_notMem (show w ∉ {w | j ∈ hits w a} from hw)]
  rw [integral_indicator (meas_hit j a),setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (prob_hit j ha) hc

lemma int_segment {α : Type} [MeasurableSpace α] {F : α → ℝ → ℝ}
    (hm : Measurable (Function.uncurry F)) (hb : ∀ w x, F w x ∈ Icc (0:ℝ) 1)
    (hu : 0 < u) (w : α) :
    (∫ x in Icc 0 u, F w x) ∈ Icc 0 u := by
  have hi : IntegrableOn (F w) (Icc 0 u) :=
    int01 (hm.comp (measurable_const.prodMk measurable_id)) (hb w)
  refine ⟨integral_nonneg fun x => (hb w x).1, ?_⟩
  refine le_trans (integral_mono hi (integrable_const 1) (fun x => (hb w x).2)) ?_
  simp [Real.volume_real_Icc,hu.le]

lemma window_arith {A B : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (ha : A ∈ Icc 0 (2*u*1)) (hb : B ∈ Icc 0 (2*t*u))
    (h₁ : Real.exp (-(4*t)) * (t*A - 4*u*u*t) ≤ B)
    (h₂ : Real.exp (-(4*t)) * (B - 4*u*t*u) ≤ t*A) :
    |t*A - B| ≤ 12*u*t^2 := by
  have ht := hu.trans_le hut
  have he := Real.add_one_le_exp (-(4*t))
  have he' : Real.exp (-(4*t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have aux (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2*t*u)
      (h : Real.exp (-(4*t)) * (x - 4*u*u*t) ≤ y) : x - y ≤ 12*u*t^2 := by
    linarith [mul_le_mul_of_nonneg_right he hx,
      mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 4*u*u*t),
      mul_le_mul_of_nonneg_left hx' ht.le,
      mul_le_mul_of_nonneg_left hut (by positivity : 0 ≤ u*t)]
  exact abs_sub_le_iff.mpr ⟨aux _ _ (mul_nonneg ht.le ha.1)
    (by linarith [mul_le_mul_of_nonneg_left ha.2 ht.le]) h₁,
    aux _ _ hb.1 hb.2 (by convert h₂ using 2; ring)⟩

lemma window_compare (hu : 0 < u) (hut : u ≤ t)
    (F : (Vertex n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ w x, F w x ∈ Icc (0:ℝ) 1)
    (he : ∀ w y, Rest u j w y → ∀ x, F w x = F y x) :
    |t * (∫ w, marked j u F w ∂prob n) -
      (∫ w, marked j t (fun w _ => ∫ x in Icc 0 u, F w x) w ∂prob n)| ≤ 12*u*t^2 := by
  have ht := hu.trans_le hut
  have h₁ := marked_compare hu ht hu hut le_rfl hut (fun w x _ => F w x)
    (hm.comp (measurable_fst.prodMk measurable_snd.fst)) (fun w x _ => hb w x)
    (fun w y hr x _ => he w y hr x)
  have h₂ := marked_compare ht hu hu le_rfl hut hut (fun w _ x => F w x)
    (hm.comp (measurable_fst.prodMk measurable_snd.snd)) (fun w _ x => hb w x)
    (fun w y hr _ x => he w y hr x)
  have H : (∫ w, marked j u (fun w x => ∫ _z in Icc 0 t, F w x) w ∂prob n) =
      t * (∫ w, marked j u F w ∂prob n) := by
    rw [← integral_const_mul]
    congr 1
    funext w
    simp [marked, Real.volume_real_Icc,ht.le, mul_ite]
  rw [H] at h₁ h₂
  exact window_arith hu hut (marked_bound j hu zero_le_one F hm hb)
    (marked_bound j ht hu.le _ ((hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Icc 0 u))).measurable.comp measurable_fst)
      (fun w _ => int_segment hm hb hu w)) h₁ h₂


/-! ### Summing the comparison and applying the density hypothesis -/

lemma int_bound {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {c : ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Icc 0 c) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)

lemma integral_error {α : Type} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (he : ∀ x, |f x - g x| ≤ h x) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, h x ∂μ := by
  rw [← integral_sub hf hg]
  exact (abs_integral_le_integral_abs).trans (integral_mono (hf.sub hg).abs hh he)

lemma restore_hit (hu : 0 < u) (hut : u ≤ t)
    (F : (Vertex n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ w x, F w x ∈ Icc (0:ℝ) 1)
    (he : ∀ w y, Rest u j w y → ∀ x, F w x = F y x)
    (G : (Vertex n → ℝ) → ℝ) (gm : Measurable G) (gb : ∀ w, G w ∈ Icc (0:ℝ) 1)
    (eq : ∀ w, j ∉ hits w u → (∫ x in Icc 0 u, F w x) = u * G w) :
    |t * (∫ w, marked j u F w ∂prob n) -
      (∫ w, if j ∈ hits w t then u * G w else 0 ∂prob n)| ≤ 12*u*t^2 + 2*u^2 := by
  refine le_trans (abs_sub_le _ _ _) (add_le_add (window_compare hu hut F hm hb he) ?_)
  have hi : Integrable (marked j t (fun w _ => ∫ x in Icc 0 u, F w x)) (prob n) := by
    apply int_bound (c := u) (marked_meas (F := fun w _ => ∫ x in Icc 0 u, F w x)
      ((hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc 0 u))).measurable.comp
        measurable_fst) j t)
    intro w
    unfold marked
    split
    · exact int_segment hm hb hu w
    exact ⟨le_rfl,hu.le⟩
  have g (w) : u * G w ∈ Icc 0 u :=
    ⟨mul_nonneg hu.le (gb w).1,mul_le_of_le_one_right hu.le (gb w).2⟩
  have gi : Integrable (fun w => if j ∈ hits w t then u * G w else 0) (prob n) :=
    int_bound (Measurable.ite (meas_hit j t) (measurable_const.mul gm) measurable_const)
      (fun w => by split; exact g w; exact ⟨le_rfl,hu.le⟩)
  refine le_trans (integral_error hi gi ((integrable_const u).indicator (meas_hit j u)) ?_) ?_
  · intro w
    simp only [marked,indicator,mem_ofPred_eq]
    by_cases hh : j ∈ hits w u
    · rw [ite_eq_left hh]
      by_cases ht : j ∈ hits w t
      · rw [ite_eq_left ht,ite_eq_left ht]
        exact abs_sub_le_iff.mpr ⟨by linarith [(int_segment hm hb hu w).2,(g w).1],
          by linarith [(int_segment hm hb hu w).1,(g w).2]⟩
      simp [ht,hu.le]
    simp [hh,eq w hh]
  rw [integral_indicator (meas_hit j u),setIntegral_const,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right (prob_hit j hu) hu.le]

lemma hit_count (t : ℝ) (w : Vertex n → ℝ) :
    ((hits w t).card : ℝ) = ∑ j : Step n, if j ∈ hits w t then (1:ℝ) else 0 := by
  simp

lemma count_meas (n : ℕ) (t : ℝ) :
    Measurable (fun w : Vertex n → ℝ => ((hits w t).card : ℝ)) := by
  simp_rw [hit_count]
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (meas_hit j t) measurable_const measurable_const

lemma count_int (n : ℕ) (t : ℝ) :
    Integrable (fun w => ((hits w t).card : ℝ)) (prob n) := by
  refine int_bound (c := ↑(2*n : ℕ)) (count_meas n t) fun w => ⟨by positivity,?_⟩
  exact_mod_cast (show (hits w t).card ≤ 2*n by
    simpa [Step] using Finset.card_le_univ (hits w t))

lemma sum_compare (hu : 0 < u) (hut : u ≤ t)
    (F : Step n → (Vertex n → ℝ) → ℝ → ℝ)
    (hm : ∀ i, Measurable (Function.uncurry (F i)))
    (hb : ∀ i w x, F i w x ∈ Icc (0:ℝ) 1)
    (he : ∀ i w y, Rest u i w y → ∀ x, F i w x = F i y x)
    (G : (Vertex n → ℝ) → ℝ) (gm : Measurable G) (gb : ∀ w, G w ∈ Icc (0:ℝ) 1)
    (eq : ∀ i w, i ∉ hits w u → (∫ x in Icc 0 u, F i w x) = u * G w) :
    |t * (∫ w, ∑ i, marked i u (F i) w ∂prob n) -
      (∫ w, ((hits w t).card : ℝ) * (u * G w) ∂prob n)| ≤ 2*n*(12*u*t^2 + 2*u^2) := by
  have hi (i : Step n) : Integrable (marked i u (F i)) (prob n) :=
    int01 (marked_meas (hm i) _ _) fun w => by
      unfold marked; split; exact hb _ _ _; exact ⟨le_rfl,zero_le_one⟩
  have gi (i : Step n) : Integrable (fun w => if i ∈ hits w t then u*G w else 0) (prob n) :=
    int_bound (c := u) (Measurable.ite (meas_hit i t) (measurable_const.mul gm) measurable_const)
      (fun w => by
        split
        · exact ⟨mul_nonneg hu.le (gb w).1,mul_le_of_le_one_right hu.le (gb w).2⟩
        exact ⟨le_rfl,hu.le⟩)
  have H (w : Vertex n → ℝ) : (hits w t).card * (u * G w) =
      ∑ i : Step n, if i ∈ hits w t then u*G w else 0 := by
    rw [hit_count,Finset.sum_mul]
    simp [ite_mul]
  simp_rw [H]
  rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => gi i),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ((Finset.sum_le_sum
    (fun i _ => restore_hit hu hut (F i) (hm i) (hb i) (he i) G gm gb (eq i))).trans ?_)
  simp [Step,mul_add]

lemma density_error (hn : 0 < n) (ht : 0 < t) (hu : 0 < u)
    {G : (Vertex n → ℝ) → ℝ} (gm : Measurable G) (gb : ∀ w, G w ∈ Icc (0:ℝ) 1) :
    |(∫ w, ((hits w t).card : ℝ) * (u * G w) ∂prob n) -
      2*n*t*u/4 * (∫ w, G w ∂prob n)| ≤
      2*n*t*u * ∫ w, |gapDensity w t - 1/4| ∂prob n := by
  have hd (w : Vertex n → ℝ) : gapDensity w t = (hits w t).card / (2*n*t : ℝ) := by
    simp only [gapDensity, hn.ne', not_le.mpr ht, or_self, ite_false]; rfl
  have hc : Integrable (fun w => |gapDensity w t - 1/4|) (prob n) := by
    simp_rw [hd]
    exact (((count_int n t).div_const _).sub (integrable_const _)).abs
  have hi : Integrable (fun w => ((hits w t).card : ℝ) * (u * G w)) (prob n) := by
    refine int_bound (c := (2*n:ℝ)*u) ((count_meas n t).mul (measurable_const.mul gm)) ?_
    intro w
    refine ⟨mul_nonneg (by positivity) (mul_nonneg hu.le (gb w).1),
      mul_le_mul ?_ (mul_le_of_le_one_right hu.le (gb w).2) (mul_nonneg hu.le (gb w).1)
      (by positivity)⟩
    exact_mod_cast (show (hits w t).card ≤ 2*n by simpa [Step] using Finset.card_le_univ (hits w t))
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_error hi ((int01 gm gb).const_mul _) (hc.const_mul _) fun w => ?_
  rw [show ((hits w t).card : ℝ) * (u * G w) - 2*n*t*u/4 * G w =
      2*n*t*u * (gapDensity w t - 1/4) * G w by
        rw [hd]; field_simp, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*(n:ℝ)*t*u),
      abs_of_nonneg (gb w).1]
  exact mul_le_of_le_one_right (by positivity) (gb w).2

/-- A is the expectation summed over choices of a mark. B averages a fresh
uniform mark with the full configuration. The equation is needed only for absent indices. -/
structure RecStep (n : ℕ) (u A B : ℝ) : Prop where
  witnesses : ∃ (F : Step n → (Vertex n → ℝ) → ℝ → ℝ) (G : (Vertex n → ℝ) → ℝ),
    (∀ i, Measurable (Function.uncurry (F i))) ∧
    (∀ i w x, F i w x ∈ Icc (0:ℝ) 1) ∧
    (∀ i w y, Rest u i w y → ∀ x, F i w x = F i y x) ∧
    Measurable G ∧ (∀ w, G w ∈ Icc (0:ℝ) 1) ∧
    (∀ i w, i ∉ hits w u → (∫ x in Icc 0 u, F i w x) = u * G w) ∧
    A = (∫ w, ∑ i, marked i u (F i) w ∂prob n) ∧ B = ∫ w, G w ∂prob n

lemma RecStep.bound {A B K : ℝ} (h : RecStep n u A B) (hn : 0 < n)
    (hu : 0 < u) (hut : u ≤ t) (hK : n*u = K) {ε : ℝ}
    (hε : (∫ w, |gapDensity w t - 1/4| ∂prob n) < ε) :
    |A - K/2*B| ≤ 2*K*(12*t + 2*u/t + ε) := by
  obtain ⟨F,G,hm,hb,he,gm,gb,eq,rfl,rfl⟩ := h.witnesses
  have ht := hu.trans_le hut
  have h₁ := sum_compare hu hut F hm hb he G gm gb eq
  have h₂ := density_error hn ht hu gm gb
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
  rw [mul_sub, show t * (K/2 * (∫ w, G w ∂prob n)) =
    2*n*t*u/4 * (∫ w, G w ∂prob n) by rw [← hK]; ring]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← hK]
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hε.le (by positivity : 0 ≤ 2*(n:ℝ)*t*u))) ?_
  exact le_of_eq (by field_simp)

open scoped Topology

lemma recursion (h : FiniteGridGapLaw) {K : ℝ} (hK : 0 < K) {A B : ℕ → ℝ}
    (hr : ∀ n, 0 < n → RecStep n (K/n) (A n) (B n)) :
    Tendsto (fun n => A n - K/2*B n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / (32*K)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨t,ht,ht',hh⟩ := h e he
  have hu : Tendsto (fun n : ℕ => K / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hh, eventually_gt_atTop 0, hu.eventually (gt_mem_nhds ht),
    hu.eventually (gt_mem_nhds (mul_pos he ht))] with n hden hn hut hue
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ((hr n hn).bound hn (by positivity) hut.le
    (by field_simp) hden) ?_
  have hu' := (div_lt_iff₀ ht).mpr (show K/n < e*t from hue)
  have E : e * (32*K) = ε := by unfold e; field_simp
  have hlt : 12*t + 2*(K/n)/t + e < 16*e := by
    rw [mul_div_assoc]
    linarith [(lt_min_iff.mp ht').2]
  linarith [mul_lt_mul_of_pos_left hlt hK]


/-! ### Resampling one uniform coordinate -/

abbrev Stream := ℕ → unitInterval
abbrev streams := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))

def refresh (k : ℕ) (z : unitInterval × Stream) : Stream :=
  fun i => if i = k then z.1 else z.2 i

lemma refresh_law (k : ℕ) : MeasurePreserving (refresh k) (volume.prod streams) streams := by
  have hm : Measurable (refresh k) := by
    refine Measurable.of_eval fun i => ?_
    by_cases h : i = k <;> simp [refresh,h] <;> fun_prop
  refine ⟨hm,Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  by_cases hk : k ∈ s
  · have he : refresh k ⁻¹' (Set.pi ↑s t) = t k ×ˢ Set.pi ↑(s.erase k) t := by
      ext z
      simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,refresh,mem_prod,Finset.mem_erase]
      constructor
      · intro h
        exact ⟨by simpa using h k hk,fun i hi => by simpa [hi.1] using h i hi.2⟩
      · rintro ⟨h,h'⟩ i hi
        split
        · subst i; exact h
        · exact h' i ⟨by assumption,hi⟩
    rw [he,Measure.prod_prod,streams, Measure.infinitePi_pi _ (fun i _ => ht i),
      Finset.mul_prod_erase _ (fun i => volume (t i)) hk]
  · have he : refresh k ⁻¹' (Set.pi ↑s t) = univ ×ˢ Set.pi ↑s t := by
      ext z
      simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,refresh,mem_prod,mem_univ,true_and]
      exact forall_congr' fun i => forall_congr' fun hi => by
        rw [ite_eq_right (show i ≠ k by rintro rfl; contradiction)]
    rw [he,Measure.prod_prod,measure_univ,one_mul,streams,Measure.infinitePi_pi _ (fun i _ => ht i)]

lemma refresh_integral (k : ℕ) (F : Stream → ℝ) (hm : Measurable F)
    (hb : ∀ z, F z ∈ Icc (0:ℝ) 1) :
    (∫ y : unitInterval, ∫ z, F (refresh k (y,z)) ∂streams) = ∫ z, F z ∂streams := by
  have h := refresh_law k
  have hi : Integrable (fun p => F (refresh k p)) (volume.prod streams) :=
    int01 (hm.comp h.measurable) fun _ => hb _
  rw [← integral_prod _ hi]
  exact (integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (by rw [h.map_eq])

lemma scale_integral (hu : 0 < u) (F : ℝ → ℝ) :
    (∫ x in Icc 0 u, F x) = u * ∫ y : unitInterval, F (u*y.val) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun y => F (u*y)), show unitInterval = Icc (0:ℝ) 1 from rfl,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.le, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left _ hu.ne',mul_zero,mul_one,smul_eq_mul,
    mul_inv_cancel_left₀ hu.ne']

lemma by_cases_meas {α β γ : Type} [MeasurableSpace α] [MeasurableSpace γ] [Countable β]
    (c : α → β) (hc : ∀ b, MeasurableSet {a | c a = b})
    (f : α → β → γ) (hf : ∀ b, Measurable (fun a => f a b)) :
    Measurable (fun a => f a (c a)) := by
  intro s hs
  rw [show (fun a => f a (c a)) ⁻¹' s = ⋃ b, {a | c a = b} ∩ (fun a => f a b) ⁻¹' s by
    ext; simp]
  exact MeasurableSet.iUnion fun b => (hc b).inter (hf b hs)

lemma hits_fiber (u : ℝ) (s : Finset (Step n)) : MeasurableSet {w | hits w u = s} := by
  simp only [Finset.ext_iff, ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ s
  · simpa [h] using meas_hit i u
  · simp only [h,iff_false]; exact (meas_hit i u).compl

lemma avg01 {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hm : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg fun x => (hb x).1, ?_⟩
  exact (integral_mono (int01 hm hb) (integrable_const 1) fun x => (hb x).2).trans (by simp)


/-! ### Testing the sum over subsets of grid points and independent uniform points -/

structure TestData (d : ℕ) where
  K : ℝ≥0
  pos : 0 < K
  f : Fin d → C_c(ℝ≥0, ℝ)
  ψ : (Fin d → ℝ) → ℝ
  meas : Measurable ψ
  bounds : ∀ x, ψ x ∈ Icc (0:ℝ) 1

namespace TestData

variable {d : ℕ} (D : TestData d)

def atom (w : Vertex n → ℝ) (i : Step n) := Real.toNNReal (n * gap w i)
def pts (z : Stream) (i : ℕ) := D.K * Real.toNNReal (z i).val
def mix (s : Finset (Step n)) (w : Vertex n → ℝ) (k : ℕ) (b : ℕ → ℝ≥0) (i : Fin d) :=
  ∑ a ∈ s.powerset, ∑ r ∈ (Finset.range k).powerset,
    D.f i ((∑ j ∈ a, atom w j) + ∑ j ∈ r, b j)

lemma mix_congr (s : Finset (Step n)) (k : ℕ) (b : ℕ → ℝ≥0)
    (h : ∀ i ∈ s, gap y i = gap w i) : D.mix s y k b = D.mix s w k b := by
  funext i
  unfold mix
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : ∑ j ∈ a, atom y j = ∑ j ∈ a, atom w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [atom, atom, h _ (Finset.mem_powerset.mp ha hj)]
  rw [he]

def slot (k : ℕ) (b : ℕ → ℝ≥0) (x : ℝ≥0) (j : ℕ) := if j = k then x else b j

lemma mix_insert (s : Finset (Step n)) (hj : j ∉ s) (k : ℕ) (b : ℕ → ℝ≥0) :
    D.mix (insert j s) w k b =
      D.mix s w (k+1) (slot k b (atom w j)) := by
  funext i
  unfold mix
  rw [Finset.sum_powerset_insert hj,← Finset.sum_add_distrib,Finset.range_add_one]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_insert (Finset.notMem_mono (Finset.mem_powerset.mp ha) hj),
    Finset.sum_powerset_insert Finset.notMem_range_self, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have h := Finset.mem_powerset.mp hr
  have e : ∑ l ∈ r, slot k b (atom w j) l = ∑ l ∈ r, b l := by
    refine Finset.sum_congr rfl fun l hl => ?_
    exact ite_eq_right (Finset.mem_range.mp (h hl)).ne
  rw [Finset.sum_insert (Finset.notMem_mono h Finset.notMem_range_self),e]
  simp only [slot,ite_true]
  rw [add_assoc (atom w j), add_left_comm (∑ j ∈ a, atom w j) (atom w j)]

lemma mix_meas {α : Type} [MeasurableSpace α] (s : Finset (Step n)) (k : ℕ)
    {W : α → Vertex n → ℝ} {b : α → ℕ → ℝ≥0} (hw : Measurable W) (hb : ∀ j, Measurable (fun x => b x j)) :
    Measurable (fun x => D.mix s (W x) k (b x)) := by
  refine Measurable.of_eval fun i => ?_
  unfold mix
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun r _ => ?_
  exact (D.f i).continuous.measurable.comp ((Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.mul ((meas_gap j).comp hw)).real_toNNReal).add
      (Finset.measurable_fun_sum _ fun j _ => hb j))

def val (q k : ℕ) (s : Finset (Step n)) (w : Vertex n → ℝ) (b : ℕ → ℝ≥0) :=
  if s.card = q then D.ψ (D.mix s w k b) else 0

lemma val_bdd (q k : ℕ) (s : Finset (Step n)) (w : Vertex n → ℝ) (b : ℕ → ℝ≥0) :
    D.val q k s w b ∈ Icc (0:ℝ) 1 := by
  unfold val; split; exact D.bounds _; exact ⟨le_rfl,zero_le_one⟩

lemma val_meas {α : Type} [MeasurableSpace α] (q k : ℕ)
    {W : α → Vertex n → ℝ} {b : α → ℕ → ℝ≥0} (hw : Measurable W)
    (hb : ∀ j, Measurable (fun x => b x j)) (S : Finset (Step n) → Finset (Step n)) :
    Measurable (fun x => D.val q k (S (hits (W x) u)) (W x) (b x)) := by
  refine by_cases_meas (fun x => hits (W x) u) (fun s => (hits_fiber _ s).preimage hw)
    (fun x s => D.val q k (S s) (W x) (b x)) fun s => ?_
  unfold val
  split
  · exact D.meas.comp (D.mix_meas _ _ hw hb)
  exact measurable_const


def cut (n : ℕ) := (D.K : ℝ) / n

def avg (q k : ℕ) (w : Vertex n → ℝ) :=
  ∫ z, D.val q k (hits w (D.cut n)) w (D.pts z) ∂streams

/-- The contribution from exactly q grid hits, with k extra independent points. -/
def piece (n q k : ℕ) := ∫ w, D.avg q k w ∂prob n

def markedAvg (q k : ℕ) (j : Step n) (w : Vertex n → ℝ) (x : ℝ) :=
  ∫ z, D.val q (k+1) ((hits w (D.cut n)).erase j) w
    (slot k (D.pts z) (Real.toNNReal (n*x))) ∂streams

lemma pts_meas (i : ℕ) : Measurable (fun z => D.pts z i) := by
  unfold pts
  fun_prop

lemma val_pts_meas (q k : ℕ) (s : Finset (Step n)) (w : Vertex n → ℝ) :
    Measurable (fun z => D.val q k s w (D.pts z)) := by
  unfold val
  split
  · exact D.meas.comp (D.mix_meas s k measurable_const D.pts_meas)
  exact measurable_const

lemma avg_meas (n q k : ℕ) : Measurable (fun w : Vertex n → ℝ => D.avg q k w) := by
  have h : Measurable (fun p : (Vertex n → ℝ) × Stream =>
      D.val q k (hits p.1 (D.cut n)) p.1 (D.pts p.2)) :=
    D.val_meas (α := (Vertex n → ℝ) × Stream) (W := Prod.fst) (n := n) (u := D.cut n) q k (b := fun p => D.pts p.2) measurable_fst
      (fun i => (D.pts_meas i).comp measurable_snd) id
  exact h.stronglyMeasurable.integral_prod_right' (ν := streams) |>.measurable

lemma avg_bdd (q k : ℕ) (w : Vertex n → ℝ) :
    D.avg q k w ∈ Icc (0:ℝ) 1 :=
  avg01 (D.val_pts_meas _ _ _ _) (fun _ => D.val_bdd _ _ _ _ _)

lemma marked_aux (q k : ℕ) (j : Step n) :
    Measurable (fun p : ((Vertex n → ℝ) × ℝ) × Stream =>
      D.val q (k+1) ((hits p.1.1 (D.cut n)).erase j) p.1.1
        (slot k (D.pts p.2) (Real.toNNReal (n*p.1.2)))) := by
  refine D.val_meas (α := ((Vertex n → ℝ) × ℝ) × Stream) (n := n) (u := D.cut n) q (k+1) (W := fun p => p.1.1)
    (b := fun p => slot k (D.pts p.2) (Real.toNNReal (n*p.1.2)))
    measurable_fst.fst ?_ (fun s => s.erase j)
  intro i
  by_cases hi : i = k
  · simp only [slot,hi,ite_true]
    fun_prop
  simp only [slot,ite_eq_right hi]
  exact (D.pts_meas i).comp measurable_snd

lemma marked_bdd (q k : ℕ) (j : Step n) (w : Vertex n → ℝ) (x : ℝ) :
    D.markedAvg q k j w x ∈ Icc (0:ℝ) 1 :=
  by
    unfold markedAvg
    refine avg01 ?_ fun z => D.val_bdd _ _ _ _ _
    unfold val
    split
    · apply D.meas.comp
      refine D.mix_meas (α := Stream) _ _ (W := fun _ => w)
        (b := fun z => slot k (D.pts z) (Real.toNNReal (n*x))) measurable_const ?_
      intro i
      by_cases hi : i = k
      · simp only [slot,hi,ite_true]; exact measurable_const
      simp only [slot,ite_eq_right hi]
      exact D.pts_meas i
    exact measurable_const

lemma cut_pos (hn : 0 < n) : 0 < D.cut n :=
  div_pos (NNReal.coe_pos.mpr D.pos) (by positivity)

lemma mark_integral (hn : 0 < n) (q k : ℕ) (j : Step n) (w : Vertex n → ℝ)
    (hj : j ∉ hits w (D.cut n)) :
    (∫ x in Icc 0 (D.cut n), D.markedAvg q k j w x) =
      D.cut n * D.avg q (k+1) w := by
  rw [scale_integral (D.cut_pos hn), avg, ← refresh_integral k _
    (D.val_pts_meas _ _ _ _) (fun _ => D.val_bdd _ _ _ _ _)]
  refine congrArg (fun r : ℝ => D.cut n * r) (integral_congr_ae (Eventually.of_forall fun y => ?_))
  unfold markedAvg
  rw [Finset.erase_eq_of_notMem hj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  refine congrArg (D.val q (k+1) (hits w (D.cut n)) w) ?_
  funext i
  by_cases hi : i = k
  · simp only [slot,hi,ite_true,pts,refresh]
    rw [show (n:ℝ)*(D.cut n * y.val) = (D.K:ℝ) * y.val by unfold cut; field_simp,
      Real.toNNReal_mul D.K.coe_nonneg,Real.toNNReal_coe]
  simp [slot,pts,refresh,hi]

lemma marked_sum (q k : ℕ) (w : Vertex n → ℝ) :
    (∑ i, marked i (D.cut n) (D.markedAvg q k i) w) =
      ((q:ℝ)+1) * D.avg (q+1) k w := by
  let s := hits w (D.cut n)
  have he (i : Step n) (hi : i ∈ s) :
      D.markedAvg q k i w (gap w i) = D.avg (q+1) k w := by
    unfold markedAvg avg
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hc : (s.erase i).card = q ↔ s.card = q+1 := by
      rw [Finset.card_erase_of_mem hi]; have := Finset.card_pos.mpr ⟨i,hi⟩; omega
    have h := D.mix_insert (w := w) (s.erase i) (Finset.notMem_erase i _) k (D.pts z)
    rw [Finset.insert_erase hi] at h
    unfold val
    simp only [← show s = hits w (D.cut n) from rfl,hc,h,atom]
  have H : (∑ i, marked i (D.cut n) (D.markedAvg q k i) w) =
      ∑ _i ∈ s, D.avg (q+1) k w := by
    conv_rhs => rw [show s = Finset.univ.filter (fun i => i ∈ s) by ext; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · simp [marked,show i ∈ hits w (D.cut n) from hi,hi,he i hi]
    · simp [marked,show i ∉ hits w (D.cut n) from hi,hi]
  rw [H, Finset.sum_const,nsmul_eq_mul]
  by_cases h : s.card = q+1
  · rw [h]; push_cast; rfl
  have hz : D.avg (q+1) k w = 0 := by
    simp [avg,val,show (hits w (D.cut n)).card ≠ q+1 from h]
  simp [hz]

lemma piece_step (hn : 0 < n) (q k : ℕ) :
    RecStep n (D.cut n) (((q:ℝ)+1) * D.piece n (q+1) k) (D.piece n q (k+1)) := by
  refine ⟨D.markedAvg q k, D.avg q (k+1), fun i =>
    (D.marked_aux q k i).stronglyMeasurable.integral_prod_right' (ν := streams) |>.measurable,
    D.marked_bdd q k, ?_, D.avg_meas _ _ _,D.avg_bdd _ _, D.mark_integral hn q k, ?_, rfl⟩
  · rintro i w y ⟨hs,hg⟩ x
    unfold markedAvg val
    rw [hs]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [D.mix_congr _ _ _ hg]
  · simp_rw [D.marked_sum, integral_const_mul,piece]

open scoped Topology

/-! ### Solving the count recursion and controlling its tails -/

def baseMass (K : ℝ≥0) (n : ℕ) :=
  (prob n).real {w | (hits w ((K:ℝ)/n)).card = 0}

def limitAvg (k : ℕ) := ∫ z, D.ψ (poissonSums D.K D.f (k,z)) ∂streams

lemma base_piece (n k : ℕ) : D.piece n 0 k = baseMass D.K n * D.limitAvg k := by
  let s := {w : Vertex n → ℝ | (hits w (D.cut n)).card = 0}
  have hs : MeasurableSet s := by
    simp only [s,Finset.card_eq_zero]
    exact hits_fiber _ _
  have he : (D.avg (n := n) 0 k) = s.indicator (fun _ => D.limitAvg k) := by
    funext w
    by_cases hw : w ∈ s
    · rw [indicator_of_mem hw]
      have hz := Finset.card_eq_zero.mp (show (hits w (D.cut n)).card = 0 from hw)
      unfold avg limitAvg
      rw [hz]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [val,Finset.card_empty,ite_true]
      apply congrArg D.ψ
      funext i
      simp [mix,poissonSums,pts]
    · rw [indicator_of_notMem hw]
      have hz : (hits w (D.cut n)).card ≠ 0 := hw
      simp [avg,val,hz]
  rw [piece,he,integral_indicator hs,setIntegral_const,smul_eq_mul]
  rfl

def coeff (K : ℝ≥0) (q : ℕ) := ((K:ℝ)/2)^q / q.factorial

lemma tendsto_piece (h : FiniteGridGapLaw) (q k : ℕ) :
    Tendsto (fun n => D.piece n q k -
      baseMass D.K n * (coeff D.K q * D.limitAvg (k+q))) atTop (𝓝 0) := by
  induction q generalizing k with
  | zero =>
    simp [D.base_piece,coeff]
  | succ q ih =>
    have hr := recursion h (NNReal.coe_pos.mpr D.pos) (A := fun n =>
      ((q:ℝ)+1) * D.piece n (q+1) k) (B := fun n => D.piece n q (k+1))
      (fun n hn => D.piece_step hn q k)
    have hs := (hr.add ((ih (k+1)).const_mul ((D.K:ℝ)/2))).div_const ((q:ℝ)+1)
    simp only [mul_zero, add_zero,zero_div] at hs
    refine hs.congr' (Eventually.of_forall fun n => ?_)
    rw [show k+1+q = k+(q+1) by omega]
    simp only [coeff,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    ring


def flat (w : Vertex n → ℝ) := D.mix (hits w (D.cut n)) w 0 (fun _ => 0)
def total (n : ℕ) := ∫ w, D.ψ (D.flat w) ∂prob n
def target := ∫ z, D.ψ (poissonSums D.K D.f z) ∂(windowLaw D.K).toMeasure

lemma flat_meas (n : ℕ) : Measurable (fun w : Vertex n → ℝ => D.flat w) :=
  by_cases_meas (fun w => hits w (D.cut n)) (hits_fiber _) (fun w s => D.mix s w 0 (fun _ => 0))
    (fun s => D.mix_meas s _ measurable_id (fun _ => measurable_const))

lemma avg_zero (q : ℕ) (w : Vertex n → ℝ) :
    D.avg q 0 w = if (hits w (D.cut n)).card = q then D.ψ (D.flat w) else 0 := by
  have e (z : Stream) : D.mix (hits w (D.cut n)) w 0 (D.pts z) = D.flat w := by
    funext i
    simp [mix,flat]
  simp [avg,val,e]

lemma expected_hits (hn : 0 < n) :
    (∫ w, ((hits w (D.cut n)).card : ℝ) ∂prob n) ≤ 4 * (D.K:ℝ) := by
  let f (i : Step n) := {w | i ∈ hits w (D.cut n)}.indicator (1 : (Vertex n → ℝ) → ℝ)
  have hf (w : Vertex n → ℝ) : ((hits w (D.cut n)).card : ℝ) = ∑ i, f i w := by
    rw [hit_count]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ hits w (D.cut n) <;> simp [f,h]
  simp_rw [hf]
  have hi (i) : Integrable (f i) (prob n) :=
    (integrable_const (1:ℝ)).indicator (meas_hit i _)
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2 * D.cut n) fun i _ => ?_) ?_
  · unfold f
    rw [integral_indicator_one (meas_hit i _)]
    exact prob_hit i (D.cut_pos hn)
  simp only [Finset.sum_const,Finset.card_univ,Step,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,cut]
  exact le_of_eq (by field_simp; ring)

lemma truncation (hn : 0 < n) {R : ℕ} (hR : 0 < R) :
    |D.total n - ∑ q ∈ Finset.range R, D.piece n q 0| ≤ 4 * (D.K:ℝ) / R := by
  have hi (q : ℕ) := int01 (μ := prob n) (D.avg_meas n q 0) (D.avg_bdd q 0)
  unfold total piece
  rw [← integral_finsetSum _ (fun q _ => hi q)]
  refine le_trans (integral_error (int01 (D.meas.comp (D.flat_meas n)) (fun w => D.bounds _))
    (integrable_finsetSum _ (fun q _ => hi q)) ((count_int n (D.cut n)).div_const R) ?_) ?_
  · intro w
    simp only [avg_zero,Finset.sum_ite_eq,Finset.mem_range]
    split
    · simp; positivity
    · rename_i h
      rw [sub_zero,abs_of_nonneg (D.bounds _).1]
      exact (D.bounds _).2.trans ((one_le_div (by positivity : 0 < (R:ℝ))).mpr
        (by exact_mod_cast le_of_not_gt h))
  rw [integral_div]
  exact div_le_div_of_nonneg_right (D.expected_hits hn) (by positivity)

lemma poisson_meas {d : ℕ} (K : ℝ≥0) (f : Fin d → C_c(ℝ≥0, ℝ)) :
    Measurable (poissonSums K f) := by
  refine by_cases_meas Prod.fst (fun k => measurableSet_eq_fun measurable_fst measurable_const)
    (fun p k => poissonSums K f (k,p.2)) fun k => ?_
  refine Measurable.of_eval fun i => ?_
  simp only [poissonSums]
  refine Finset.measurable_fun_sum _ fun s _ => ?_
  exact (f i).continuous.measurable.comp (by fun_prop :
    Measurable (fun p : ℕ × Stream => ∑ j ∈ s, K * Real.toNNReal (p.2 j).val))

lemma limit_series :
    Tendsto (fun R => ∑ q ∈ Finset.range R, coeff D.K q * D.limitAvg q)
      atTop (𝓝 (Real.exp ((D.K:ℝ)/2) * D.target)) := by
  have hi : Integrable (fun z => D.ψ (poissonSums D.K D.f z))
      ((poissonMeasure (D.K/2)).prod streams) :=
    int01 (D.meas.comp (poisson_meas _ _)) (fun z => D.bounds _)
  have e : D.target = ∫ q, D.limitAvg q ∂poissonMeasure (D.K/2) :=
    integral_prod _ hi
  have h := (hasSum_integral_poissonMeasure (f := D.limitAvg) hi.integral_prod_left).mul_left
    (Real.exp ((D.K:ℝ)/2))
  rw [e]
  convert h.tendsto_sum_nat using 1
  funext R
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [coeff,smul_eq_mul,NNReal.coe_div,NNReal.coe_ofNat]
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel,Real.exp_zero,one_mul]

lemma scaled (h : FiniteGridGapLaw) :
    Tendsto (fun n => D.total n - baseMass D.K n * (Real.exp ((D.K:ℝ)/2) * D.target))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have hh : Tendsto (fun R : ℕ => 4*(D.K:ℝ)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨R,hR,ht,hl⟩ := ((eventually_gt_atTop 0).and ((hh.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp D.limit_series _ he))).exists
  have hs : Tendsto (fun n => ∑ q ∈ Finset.range R, (D.piece n q 0 -
      baseMass D.K n * (coeff D.K q * D.limitAvg q))) atTop (𝓝 0) := by
    simpa only [zero_add,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range R) (fun q _ => D.tendsto_piece h q 0)
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp hs _ he] with n hn hsum
  rw [Real.dist_eq,sub_zero,Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  rw [Real.dist_eq] at hl
  rw [Real.dist_eq,sub_zero]
  have hb : baseMass D.K n ∈ Icc (0:ℝ) 1 :=
    ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans probReal_univ.le⟩
  have hthird : |baseMass D.K n * (∑ q ∈ Finset.range R, coeff D.K q * D.limitAvg q) -
      baseMass D.K n * (Real.exp ((D.K:ℝ)/2) * D.target)| < ε / 3 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hb.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hb.2) hl
  have hfirst := (D.truncation hn hR).trans_lt (show 4*(D.K:ℝ)/R < ε/3 from ht)
  rw [abs_lt] at hsum hthird hfirst ⊢
  constructor <;> linarith

def constantTest (D : TestData d) : TestData d :=
  { D with ψ := fun _ => 1, meas := measurable_const, bounds := fun _ => ⟨zero_le_one,le_rfl⟩ }

/-- The constant observable fixes the common factor involving the zero-hit probability. -/
lemma total_limit (h : FiniteGridGapLaw) :
    Tendsto D.total atTop (𝓝 D.target) := by
  have h₁ : Tendsto (fun n => 1 - baseMass D.K n * Real.exp ((D.K:ℝ)/2)) atTop (𝓝 0) := by
    simpa [constantTest,total,target] using D.constantTest.scaled h
  have h₂ := ((D.scaled h).sub (h₁.mul_const D.target)).add_const D.target
  simp only [zero_mul, sub_zero,zero_add] at h₂
  exact h₂.congr' (Eventually.of_forall fun n => by ring)


/-! ### Returning from subsets to the full path spectrum -/

lemma window_pos (f : Fin d → C_c(ℝ≥0, ℝ)) : 0 < windowEnd f := by
  unfold windowEnd
  positivity

lemma above_window (f : Fin d → C_c(ℝ≥0, ℝ)) (i : Fin d) {x : ℝ≥0}
    (hx : windowEnd f < x) : f i x = 0 := by
  let s := {x : ℝ≥0 | x = 0 ∨ ∃ i, f i x ≠ 0}
  have hb : BddAbove s := by
    have hc : IsCompact (⋃ i, tsupport (f i)) :=
      isCompact_iUnion (fun i => (f i).hasCompactSupport.isCompact)
    apply (hc.insert (0:ℝ≥0)).bddAbove.mono
    rintro y (rfl|⟨j,hj⟩)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨j,subset_tsupport (f j) hj⟩)
  by_contra hn
  have hs : x ≤ sSup s := le_csSup hb (Or.inr ⟨i,hn⟩)
  exact hx.not_ge (hs.trans (le_add_of_nonneg_right zero_le_one))

lemma grid_meas (f : Fin d → C_c(ℝ≥0, ℝ)) (n : ℕ) : Measurable (gridSums f n) := by
  have hm : Measurable (fun w : Vertex n → ℝ => score w (winner w)) :=
    by_cases_meas winner winner_fiber score score_meas
  refine Measurable.of_eval fun i => ?_
  unfold gridSums
  refine Finset.measurable_fun_sum _ fun q _ => ?_
  exact (f i).continuous.measurable.comp
    (measurable_const.mul (hm.sub (score_meas q))).real_toNNReal

lemma grid_eq (hK : D.K = windowEnd D.f) (hn : 0 < n)
    (hg : Good (D.cut n) w) : gridSums D.f n w = D.flat w := by
  funext i
  have hF (x : ℝ) (hx : D.cut n < x) : D.f i (Real.toNNReal (n*x)) = 0 := by
    have hu : (D.K:ℝ) < (n:ℝ)*x := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hx
    apply above_window
    rw [← hK,← NNReal.coe_lt_coe, Real.coe_toNNReal _ (D.K.coe_nonneg.trans hu.le)]
    exact hu
  refine (path_subsets hg (fun x => D.f i (Real.toNNReal (n*x))) hF).trans ?_
  simp only [flat,mix,Finset.range_zero,Finset.powerset_empty,Finset.sum_singleton,
    Finset.sum_empty,add_zero]
  refine Finset.sum_congr rfl fun s hs => congrArg (D.f i) ?_
  have hb (j) (hj : j ∈ s) : 0 ≤ gap w j := gap_nonneg (Finset.mem_powerset.mp hs hj)
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg hb)),
    Finset.mul_sum,NNReal.coe_sum]
  exact Finset.sum_congr rfl fun j hj =>
    (Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (hb j hj))).symm

lemma grid_error (hK : D.K = windowEnd D.f) (hn : 0 < n) :
    |(∫ w, D.ψ (gridSums D.f n w) ∂prob n) - D.total n| ≤ 40 * (D.K:ℝ)^2 / n := by
  let s := {w | gridSums D.f n w ≠ D.flat w}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun (grid_meas D.f n) (D.flat_meas n)).compl
  refine le_trans (integral_error
    (int01 (D.meas.comp (grid_meas D.f n)) fun w => D.bounds _)
    (int01 (D.meas.comp (D.flat_meas n)) fun w => D.bounds _)
    ((integrable_const (1:ℝ)).indicator hs) ?_) ?_
  · intro w
    by_cases h : w ∈ s
    · rw [indicator_of_mem h]
      obtain ⟨ha,hb⟩ := D.bounds (gridSums D.f n w)
      obtain ⟨hc,hd⟩ := D.bounds (D.flat w)
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · have he : gridSums D.f n w = D.flat w := not_not.mp h
      rw [indicator_of_notMem h,he,sub_self,abs_zero]
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  have sub : s ⊆ {w : Vertex n → ℝ | ¬ Good (D.cut n) w} :=
    fun _ he hg => he (D.grid_eq hK hn hg)
  refine (measureReal_mono sub).trans ((prob_bad (D.cut_pos hn)).trans ?_)
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right (show 32*(n:ℝ)+8 ≤ 40*n by linarith)
    (sq_nonneg _)) ?_
  unfold cut
  exact le_of_eq (by field_simp)

lemma grid_limit (h : FiniteGridGapLaw) (hK : D.K = windowEnd D.f) :
    Tendsto (fun n => ∫ w, D.ψ (gridSums D.f n w) ∂prob n) atTop (𝓝 D.target) := by
  have he : Tendsto (fun n : ℕ => 40 * (D.K:ℝ)^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,he.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (D.total_limit h) _ (half_pos hε)] with n hn he' ha
  rw [Real.dist_eq] at ha ⊢
  exact (abs_sub_le _ (D.total n) _).trans_lt
    (by linarith [(D.grid_error hK hn).trans_lt (show 40 * (D.K:ℝ)^2 / n < ε/2 from he')])

lemma indicator_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {X : α → β} (hx : Measurable X) {s : Set β} (hs : MeasurableSet s) :
    (∫ w, s.indicator (1 : β → ℝ) (X w) ∂μ) = (μ.map X).real s := by
  rw [map_measureReal_apply hx hs, ← integral_indicator_one (hx hs)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases h : X w ∈ s <;> simp [indicator,h]

lemma law_limit (h : FiniteGridGapLaw) (f : Fin d → C_c(ℝ≥0, ℝ)) {s : Set (Fin d → ℝ)}
    (hs : MeasurableSet s) :
    Tendsto (fun n => ((prob n).map (gridSums f n)).real s) atTop
      (𝓝 (((windowLaw (windowEnd f)).toMeasure.map (poissonSums (windowEnd f) f)).real s)) := by
  let E : TestData d := ⟨windowEnd f,window_pos f,f,s.indicator 1,
    measurable_const.indicator hs,fun x => by
      by_cases hx : x ∈ s <;> simp [hx]⟩
  have hl := E.grid_limit h rfl
  change Tendsto (fun n => ∫ w, s.indicator (1 : (Fin d → ℝ) → ℝ) (gridSums f n w) ∂prob n)
    atTop (𝓝 (∫ z, s.indicator (1 : (Fin d → ℝ) → ℝ) (poissonSums (windowEnd f) f z)
      ∂(windowLaw (windowEnd f)).toMeasure)) at hl
  simp_rw [indicator_map _ (grid_meas f _) hs, indicator_map _ (poisson_meas _ _) hs] at hl
  exact hl

end TestData

end Spectrum

/-- Under the exponential grid law, (H) implies joint convergence of the test integrals. -/
theorem spectrum_of_gaps (h : FiniteGridGapLaw) (d : ℕ) (f : Fin d → C_c(ℝ≥0, ℝ)) :
    let K := windowEnd f
    TendstoInDistribution (Ω := fun n : ℕ => Vertex n → ℝ) (E := Fin d → ℝ)
      (gridSums f) atTop (poissonSums K f)
      (fun n => (weightLaw n).toMeasure) (windowLaw K).toMeasure := by
  let K := windowEnd f
  refine ⟨fun n => (Spectrum.TestData.grid_meas f n).aemeasurable,
    (Spectrum.TestData.poisson_meas K f).aemeasurable, ?_⟩
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro s hs
  exact (Spectrum.TestData.law_limit h f hs.measurableSet).limsup_eq.le

end LatticePaths
