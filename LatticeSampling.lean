module
public import Mathlib
public import LatticePaths
@[expose] public section
noncomputable section

namespace LatticeSampling

open Filter MeasureTheory LatticePaths
open scoped Classical Topology

/-- Partition function relative to the winning path, at inverse temperature b. -/
def relZ (n : ℕ) (b : ℝ) (w : Vertex n → ℝ) : ℝ :=
  ∑ p ∈ paths n, Real.exp (-b * (score w (winner w) - score w p))

/-- Relative weight at inverse temperature c*n of all paths with scaled loss above K. -/
def tailWeight (n : ℕ) (c K : ℝ) (w : Vertex n → ℝ) : ℝ :=
  ∑ p ∈ paths n,
    if K < (n : ℝ) * (score w (winner w) - score w p) then
      Real.exp (-(c * (n : ℝ)) * (score w (winner w) - score w p))
    else 0

/-- Conditional probability of drawing p with weights proportional to exp(b * score).
    Sequences outside the set of complete paths have probability zero. -/
def pathProb (n : ℕ) (b : ℝ) (w : Vertex n → ℝ) (p : Route n) : ℝ :=
  if p ∈ paths n then
    Real.exp (b * score w p) / (∑ q ∈ paths n, Real.exp (b * score w q))
  else 0

open Spectrum Set
open scoped NNReal CompactlySupported
variable {n : ℕ} {b c s : ℝ}

/-! ### Relative weights and maxima over path families -/

def wt (b : ℝ) (p : Route n) (w : Vertex n → ℝ) := Real.exp (-b * loss w p)

lemma wt_meas (b : ℝ) (p : Route n) : Measurable (wt b p) := by
  have hm : Measurable (fun w : Vertex n → ℝ => score w (winner w)) :=
    by_cases_meas winner winner_fiber score score_meas
  exact (measurable_const.mul (hm.sub (score_meas p))).exp

lemma wt_bounds (hb : 0 ≤ b) {p : Route n} (hp : p ∈ paths n) (w : Vertex n → ℝ) :
    wt b p w ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sub_nonneg.mpr (wins w hp)))⟩

lemma wt_int (hb : 0 ≤ b) {p : Route n} (hp : p ∈ paths n) :
    Integrable (wt b p) (prob n) := int01 (wt_meas _ _) (wt_bounds hb hp)

variable {A B : Finset (Route n)}
def peak (b : ℝ) (ha : A.Nonempty) (w : Vertex n → ℝ) :=
  A.sup' ha fun p => wt b p w

lemma peak_max (b : ℝ) (ha : A.Nonempty) (w : Vertex n → ℝ) :
    ∃ p ∈ A, peak b ha w = wt b p w := Finset.exists_mem_eq_sup' ha _

lemma peak_ge (b : ℝ) (ha : A.Nonempty) (w : Vertex n → ℝ) {p : Route n} (hp : p ∈ A) :
    wt b p w ≤ peak b ha w := Finset.le_sup' (fun p => wt b p w) hp

lemma peak_meas (b : ℝ) (ha : A.Nonempty) : Measurable (peak b ha) := by
  have e : peak b ha = A.sup' ha (wt b) := by funext w; rw [Finset.sup'_apply]; rfl
  rw [e]
  exact Finset.measurable_sup' ha (fun p _ => wt_meas b p)

lemma peak_pos (b : ℝ) (ha : A.Nonempty) (w : Vertex n → ℝ) : 0 < peak b ha w := by
  obtain ⟨p,_,he⟩ := peak_max b ha w
  rw [he]
  exact Real.exp_pos _

lemma peak_bd (hb : 0 ≤ b) (ha : A.Nonempty) (hA : A ⊆ paths n) (w : Vertex n → ℝ) :
    peak b ha w ∈ Icc (0:ℝ) 1 := by
  obtain ⟨p,hp,he⟩ := peak_max b ha w
  rw [he]
  exact wt_bounds hb (hA hp) w

/-- Layer cake for two translations with disjoint target regions. -/
lemma two_transport {f g : (Vertex n → ℝ) → ℝ}
    (hf : Measurable f) (hf' : ∀ w, f w ∈ Icc (0:ℝ) 1)
    (hg : Measurable g) (hg' : ∀ w, g w ∈ Icc (0:ℝ) 1)
    (a : Bool → Vertex n → ℝ) (d : ℝ)
    (T : Bool → Set (Vertex n → ℝ)) (hm : ∀ i, MeasurableSet (T i))
    (hd : ∀ i j w, w ∈ T i → w ∈ T j → i = j)
    (h : ∀ w, ∃ i, (∀ x, 0 ≤ a i x) ∧ ∑ x, a i x = d ∧
      w + a i ∈ T i ∧ f w ≤ g (w + a i)) :
    Real.exp (-d) * (∫ w, f w ∂prob n) ≤ ∫ w, g w ∂prob n := by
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
  refine transport a d (fun i => T i ∩ {w | z ≤ g w})
    (fun i => (hm i).inter (measurableSet_le measurable_const hg))
    (fun _ => inter_subset_right) (fun i j w hi hj => hd i j w hi.1 hj.1) ?_
  intro w hw
  obtain ⟨i,hi,hs,ht,he⟩ := h w
  exact ⟨i,hi,hs,ht,le_trans hw he⟩

/-- Increasing the better branch by 1/b makes it strictly better. The new difference
is at least the old maximum minus half the old minimum. -/
lemma push_peak (hb : 0 < b) (ha : A.Nonempty) (hd : B.Nonempty)
    (hA : A ⊆ paths n) (hB : B ⊆ paths n) (i : Level n) (v : Vertex n)
    (ea : ∀ p ∈ A, p i = v) (eb : ∀ p ∈ B, p i ≠ v)
    (w : Vertex n → ℝ) (hw : peak b hd w ≤ peak b ha w) :
    let y := w + bump v (1/b)
    peak b hd y < peak b ha y ∧
      peak b ha w - peak b hd w / 2 ≤ peak b ha y - peak b hd y := by
  obtain ⟨p,hp,hp'⟩ := peak_max b ha w
  let y := w + bump v (1/b)
  obtain ⟨q,hq,hq'⟩ := peak_max b hd y
  have shift (r : Route n) (hr : r ∈ paths n) :
      score y r = score w r + if r i = v then 1/b else 0 := by
    simpa [ea p hp,y] using bump_score (w := w) hr (hA hp) i (1/b)
  let D := (1/b) + score w (winner w) - score y (winner y)
  have hD : 0 ≤ D := by
    unfold D
    rw [shift _ (winner_mem y)]
    split <;> linarith [wins w (winner_mem y), show 0 < 1/b by positivity]
  have hu : Real.exp (b*D) * peak b ha w ≤ peak b ha y := by
    apply le_trans _ (peak_ge b ha y hp)
    rw [hp']
    unfold wt loss
    rw [← Real.exp_add, shift _ (hA hp), ite_eq_left (ea p hp)]
    exact le_of_eq (congrArg Real.exp (by unfold D; ring))
  have hv : 2 * peak b hd y ≤ Real.exp (b*D) * peak b hd w := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (peak_ge b hd w hq) (Real.exp_pos _).le)
    rw [hq']
    refine le_trans (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le) ?_
    unfold wt loss
    rw [← Real.exp_add, ← Real.exp_add, shift _ (hB hq), ite_eq_right (eb q hq)]
    exact le_of_eq (congrArg Real.exp (by unfold D; field_simp; ring))
  have h := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr (mul_nonneg hb.le hD))
    (show 0 ≤ peak b ha w - peak b hd w / 2 by linarith [peak_pos b hd w])
  change peak b hd y < peak b ha y ∧ _
  change _ ∧ _ ≤ peak b ha y - peak b hd y
  constructor <;> linarith [peak_pos b hd w]

lemma split_peak (hb : 0 < b) (ha : A.Nonempty) (hd : B.Nonempty)
    (hA : A ⊆ paths n) (hB : B ⊆ paths n) (i : Level n) (v u : Vertex n)
    (ea : ∀ p ∈ A, p i = v) (eb : ∀ p ∈ B, p i = u) (hne : v ≠ u) :
    (∫ w, peak b ha w ∂prob n) + (∫ w, peak b hd w ∂prob n) ≤
      (1 + 2/b) * ∫ w, max (peak b ha w) (peak b hd w) ∂prob n := by
  let U := peak b ha
  let V := peak b hd
  let M := fun w => max (U w) (V w)
  let m := fun w => min (U w) (V w)
  have hU : Measurable U := peak_meas _ _
  have hV : Measurable V := peak_meas _ _
  have H (w) : 0 ≤ m w ∧ m w ≤ M w ∧ M w ≤ 1 := by
    obtain ⟨a,d⟩ := peak_bd hb.le ha hA w
    obtain ⟨e,f⟩ := peak_bd hb.le hd hB w
    exact ⟨le_min a e, min_le_max, max_le d f⟩
  have hM : Measurable M := hU.max hV
  have hm : Measurable m := hU.min hV
  let T := fun k : Bool => if k then {w | V w < U w} else {w | U w < V w}
  have h := two_transport (f := fun w => M w - m w / 2) (g := fun w => M w - m w)
    (hM.sub (hm.div_const _)) (fun w => by obtain ⟨_,_,_⟩ := H w; constructor <;> linarith)
    (hM.sub hm) (fun w => by obtain ⟨_,_,_⟩ := H w; constructor <;> linarith)
    (fun k => bump (if k then v else u) (1/b)) (1/b) T
    (by intro k; cases k; exact measurableSet_lt hU hV; exact measurableSet_lt hV hU)
    (by intro k l w hk hl; cases k <;> cases l <;> simp [T] at * <;> exact (lt_asymm hk hl).elim)
    (by
      intro w
      rcases le_total (V w) (U w) with he|he
      · obtain ⟨hl,hr⟩ := push_peak hb ha hd hA hB i v ea
          (fun p hp => (eb p hp).trans_ne hne.symm) w he
        refine ⟨true, bump_nonneg _ (by positivity), bump_sum _ _, hl, ?_⟩
        simpa only [M,m,U,V,ite_true,max_eq_left he,min_eq_right he,max_eq_left hl.le,
          min_eq_right hl.le] using hr
      · obtain ⟨hl,hr⟩ := push_peak hb hd ha hB hA i u eb
          (fun p hp => (ea p hp).trans_ne hne) w he
        refine ⟨false, bump_nonneg _ (by positivity), bump_sum _ _, hl, ?_⟩
        change U w ≤ V w at he
        simp only [Bool.false_eq_true,ite_false,M,m,U,V,max_eq_right he,min_eq_left he,max_eq_right hl.le,min_eq_left hl.le]
        exact hr)
  have iM : Integrable M (prob n) := int01 hM fun w =>
    ⟨(H w).1.trans (H w).2.1,(H w).2.2⟩
  have im : Integrable m (prob n) := int01 hm fun w =>
    ⟨(H w).1,(H w).2.1.trans (H w).2.2⟩
  rw [integral_sub iM (im.div_const 2),integral_div,integral_sub iM im] at h
  rw [← integral_add (int01 (peak_meas _ _) (peak_bd hb.le ha hA))
    (int01 (peak_meas _ _) (peak_bd hb.le hd hB))]
  have eq (w) : peak b ha w + peak b hd w = M w + m w := (max_add_min _ _).symm
  simp_rw [eq]
  rw [integral_add iM im]
  change _ ≤ _ * ∫ w, M w ∂prob n
  have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(1/b)))
    (integral_nonneg (μ := prob n) (f := M) (fun w => (H w).1.trans (H w).2.1))
  have h₂ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
    (show -(1/b) ≤ 0 by simp [hb.le])) (integral_nonneg (μ := prob n) (f := m) fun w => (H w).1)
  rw [show 2/b = 2*(1/b) by ring]
  linarith only [h,h₁,h₂]

/-- Paths agree through level j and have r interior levels left to choose. -/
lemma prefix_bound (hb : 0 < b) (r j : ℕ) (hj : j + r + 1 = 2*n)
    {A : Finset (Route n)} (ha : A.Nonempty) (hA : A ⊆ paths n)
    (he : ∀ p ∈ A, ∀ q ∈ A, ∀ i : Level n, i.val ≤ j → p i = q i) :
    (∑ p ∈ A, ∫ w, wt b p w ∂prob n) ≤ (1 + 2/b)^r * ∫ w, peak b ha w ∂prob n := by
  induction r generalizing j A with
  | zero =>
    obtain ⟨p,hp⟩ := ha
    have eq (q) (hq : q ∈ A) : q = p := by
      funext i
      by_cases hi : i.val ≤ j
      · exact he q hq p hp i hi
      have hil : i = Fin.last (2*n) := Fin.ext (by simp; omega)
      rw [hil,(Gaps.path_iff.mp (hA hq)).2.1,(Gaps.path_iff.mp (hA hp)).2.1]
    have e : A = {p} := Finset.ext fun q => by
      rw [Finset.mem_singleton]; exact ⟨eq q, fun h => h.symm ▸ hp⟩
    subst A
    simp [peak]
  | succ r ih =>
    let k : Step n := ⟨j,by omega⟩
    let i := k.succ
    obtain ⟨p,hp⟩ := ha
    let L := A.filter fun q => q i = p i
    let R := A.filter fun q => ¬ q i = p i
    have hL : L.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    have l : L ⊆ A := Finset.filter_subset _ _
    have d : R ⊆ A := Finset.filter_subset _ _
    have ext {S : Finset (Route n)} (hs : S.Nonempty) (sub : S ⊆ A)
        (v : Vertex n) (ev : ∀ q ∈ S, q i = v) :=
      ih (j+1) (by omega) hs (sub.trans hA) (by
        intro q hq t ht a ha'
        by_cases h : a.val ≤ j
        · exact he _ (sub hq) _ (sub ht) _ h
        have e : a = i := Fin.ext (by simp [i,k]; omega)
        rw [e,ev q hq,ev t ht])
    by_cases hR : R.Nonempty
    · obtain ⟨q,hq⟩ := hR
      have step (t) (ht : t ∈ A) : IsStep (p k.castSucc) (t i) := by
        rw [he p hp t ht k.castSucc le_rfl]
        exact (Gaps.path_iff.mp (hA ht)).2.2 k
      have er (t) (ht : t ∈ R) : t i = q i :=
        other_step (step p hp) (step t (d ht)) (step q (d hq))
          (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hq).2
      have el (t) (ht : t ∈ L) : t i = p i := (Finset.mem_filter.mp ht).2
      have eq (w) : max (peak b hL w) (peak b ⟨q,hq⟩ w) = peak b ⟨p,hp⟩ w := by
        apply le_antisymm
        · exact max_le (Finset.sup'_le _ _ fun a ha => peak_ge b _ w (l ha))
            (Finset.sup'_le _ _ fun a ha => peak_ge b _ w (d ha))
        obtain ⟨a,ha,e⟩ := peak_max b (show A.Nonempty from ⟨p,hp⟩) w
        rw [e]
        by_cases h : a i = p i
        · exact le_max_of_le_left (peak_ge b hL w (Finset.mem_filter.mpr ⟨ha,h⟩))
        exact le_max_of_le_right (peak_ge b _ w (Finset.mem_filter.mpr ⟨ha,h⟩))
      have sp := split_peak hb hL ⟨q,hq⟩ (l.trans hA) (d.trans hA) i _ _ el er
        (Ne.symm (Finset.mem_filter.mp hq).2)
      simp_rw [eq] at sp
      rw [← Finset.sum_filter_add_sum_filter_not A (fun t => t i = p i),pow_succ,mul_assoc]
      refine (add_le_add (ext hL l _ el) (ext ⟨q,hq⟩ d _ er)).trans ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left sp (by positivity)
    · have e (q) (hq : q ∈ A) : q i = p i := by
        by_contra h
        exact hR ⟨q,Finset.mem_filter.mpr ⟨hq,h⟩⟩
      exact (ext ⟨p,hp⟩ (Finset.Subset.refl A) _ e).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp; positivity) (Nat.le_succ r))
          (integral_nonneg fun w => (peak_pos _ _ _).le))

/-- The prefix estimate applies at every positive inverse temperature. -/
lemma ez (hb : 0 < b) (hn : 0 < n) :
    (∫ w, relZ n b w ∂prob n) ≤ (1 + 2/b)^(2*n-1) := by
  have h := prefix_bound hb (2*n-1) 0 (by omega) (path_exists n) (Finset.Subset.refl _)
    (by
      intro p hp q hq i hi
      have e : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
      rw [e,(Gaps.path_iff.mp hp).1,(Gaps.path_iff.mp hq).1])
  have e (w) : peak b (path_exists n) w = 1 := by
    apply le_antisymm (peak_bd hb.le _ (Finset.Subset.refl _) w).2
    simpa [wt,loss] using peak_ge b (path_exists n) w (winner_mem w)
  simp_rw [e] at h
  change (∫ w, ∑ p ∈ paths n, wt b p w ∂prob n) ≤ _
  rw [integral_finsetSum _ (fun _ hp => wt_int hb.le hp)]
  simpa using h

/-- The finite-grid all-path estimate at every inverse temperature b > 2. -/
theorem relZ_bound (n : ℕ) (hn : 1 ≤ n) (b : ℝ) (hb : 2 < b) :
    (∫ w, relZ n b w ∂(weightLaw n).toMeasure) ≤
      (b / (b - 2)) ^ (2 * n - 1) := by
  have h : 0 < b := by linarith
  refine (ez h hn).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have : 0 < b-2 := by linarith
  field_simp
  linarith

lemma z_meas (n : ℕ) (b : ℝ) : Measurable (relZ n b) :=
  Finset.measurable_fun_sum _ fun p _ => wt_meas b p

lemma z_int (n : ℕ) (hb : 0 ≤ b) : Integrable (relZ n b) (prob n) :=
  integrable_finsetSum _ fun _ hp => wt_int hb hp

lemma z_one (b : ℝ) (w : Vertex n → ℝ) : 1 ≤ relZ n b w := by
  change 1 ≤ ∑ p ∈ paths n, wt b p w
  simpa [wt,loss] using Finset.single_le_sum (f := fun p => wt b p w)
    (fun _ _ => (Real.exp_pos _).le) (winner_mem w)

lemma ez_uniform (hc : 0 < c) (n : ℕ) :
    (∫ w, relZ n (c*n) w ∂prob n) ≤ Real.exp (4/c) := by
  by_cases hn : 0 < n
  · refine (ez (mul_pos hc (Nat.cast_pos.mpr hn)) hn).trans ?_
    refine (pow_le_pow_right₀ (by simp; positivity) (Nat.sub_le (2*n) 1)).trans ?_
    refine (pow_le_pow_left₀ (by positivity) (show 1 + 2/(c*n) ≤ Real.exp (2/(c*n)) by
      rw [add_comm]; exact Real.add_one_le_exp _) _).trans ?_
    rw [← Real.exp_nat_mul]
    push_cast
    exact le_of_eq (congrArg Real.exp (by field_simp; norm_num))
  · have : n = 0 := by omega
    subst n
    have e (w : Vertex 0 → ℝ) : relZ 0 (c*(0:ℕ)) w = 1 := by
      have ep : paths 0 = {winner w} := Finset.ext fun p => by
        rw [Finset.mem_singleton]
        exact ⟨fun _ => by funext i; apply Prod.ext <;> apply Fin.ext <;> omega, fun h => h.symm ▸ winner_mem w⟩
      simp [relZ,ep]
    simp_rw [e]
    simpa using Real.one_le_exp_iff.mpr (show 0 ≤ 4/c by positivity)

lemma tail_int (hc : 0 < c) (n : ℕ) (K : ℝ) :
    Integrable (tailWeight n c K) (prob n) := by
  refine integrable_finsetSum _ fun p hp => ?_
  have hm : Measurable (fun w : Vertex n → ℝ => score w (winner w)) :=
    by_cases_meas winner winner_fiber score score_meas
  exact (wt_int (show 0 ≤ c*n by positivity) hp).indicator
    (measurableSet_lt measurable_const (measurable_const.mul (hm.sub (score_meas p))))

lemma exp_tail (hc : 0 < c) {x K : ℝ} (hx : K < x) :
    Real.exp (-c*x) ≤ Real.exp (-c*K/2) * Real.exp (-(c/2)*x) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith
/-- Explicit expected tail bound, uniform over all grid sizes. -/
theorem uniform_tail_bound (c : ℝ) (hc : 0 < c) (K : ℝ) (n : ℕ) :
    (∫ w, tailWeight n c K w ∂(weightLaw n).toMeasure) ≤
      Real.exp (-c * K / 2 + 8 / c) := by
  have h := half_pos hc
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show (∫ w, relZ n (c/2*n) w ∂prob n) ≤ Real.exp (8/c) by
      convert ez_uniform h n using 2; ring) (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_mono (tail_int hc n K) ((z_int n (by positivity)).const_mul _) ?_
  intro w
  dsimp only [tailWeight,relZ]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  split
  next hK =>
    simpa only [← mul_assoc,neg_mul] using exp_tail hc hK
  next => positivity

lemma tail_lim (hc : 0 < c) (a : ℝ) :
    Tendsto (fun K => Real.exp (-c*K/2 + a)) atTop (𝓝 0) :=
  by
    simp_rw [Real.exp_add]
    simpa using (Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)).atBot_div_const
        (by norm_num : (0:ℝ) < 2))).mul_const (Real.exp a)

/-- The expected omitted relative weight vanishes uniformly in the grid size. -/
theorem uniform_tail_vanishes (c : ℝ) (hc : 0 < c) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ (K : ℝ) in atTop, ∀ n : ℕ,
      (∫ w, tailWeight n c K w ∂(weightLaw n).toMeasure) < ε := by
  intro ε hε
  filter_upwards [(tail_lim hc (8/c)).eventually (gt_mem_nhds hε)] with K hK n
  exact (uniform_tail_bound c hc K n).trans_lt hK

/-! ### Laplace kernels and truncation -/

def ell (c x : ℝ) := Real.log (1 + Real.exp (-c*x))
def kern (c s x : ℝ) := 1 - (1 + Real.exp (-c*x)) ^ (-s)

lemma ell_bd (c x : ℝ) : ell c x ∈ Icc (0:ℝ) (Real.exp (-c*x)) :=
  ⟨Real.log_nonneg (by simp; positivity), by
    simpa [ell] using Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-c*x) by positivity)⟩

lemma kern_eq (c s x : ℝ) : kern c s x = 1 - Real.exp (-s * ell c x) := by
  rw [kern,Real.rpow_def_of_pos (by positivity),ell,mul_comm]

lemma kern_bd (hs : 0 ≤ s) (c x : ℝ) : kern c s x ∈ Icc (0:ℝ) (s * ell c x) := by
  rw [kern_eq]
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (ell_bd c x).1)),
    by linarith [Real.add_one_le_exp (-s * ell c x)]⟩

lemma ell_int (hc : 0 < c) : IntegrableOn (ell c) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).mono' (by apply Measurable.aestronglyMeasurable; unfold ell; fun_prop) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ell_bd c x).1]; exact (ell_bd c x).2

lemma kern_int (hc : 0 < c) (hs : 0 ≤ s) : IntegrableOn (kern c s) (Ioi 0) := by
  refine ((ell_int hc).const_mul s).mono' (by apply Measurable.aestronglyMeasurable; unfold kern; fun_prop) ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (kern_bd hs c x).1]; exact (kern_bd hs c x).2

lemma inv_bd (hs : 0 ≤ s) {x : ℝ} (hx : 1 ≤ x) : x ^ (-s) ∈ Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg (by linarith) _,Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)⟩

lemma inv_diff (hs : 0 ≤ s) {x y z : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) (hz : y-x ≤ z) :
    |y ^ (-s) - x ^ (-s)| ≤ s*z := by
  have a : 0 < x := by linarith
  have d : 0 < y := by linarith
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos a hy
    (neg_nonpos.mpr hs)))]
  have h : Real.log y - Real.log x ≤ z := by
    rw [← Real.log_div d.ne' a.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos d a)).trans (le_trans ?_ hz)
    rw [sub_le_iff_le_add,div_le_iff₀ a]
    nlinarith
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp
    ((Real.log y - Real.log x)*(-s))) (inv_bd hs hx).1
  rw [Real.rpow_def_of_pos a, mul_add, ← Real.exp_add,
    show Real.log x * -s + (Real.log y - Real.log x) * -s = Real.log y * -s by ring,
    ← Real.rpow_def_of_pos d, ← Real.rpow_def_of_pos a] at e
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hs) (inv_bd hs hx).1
  have v := mul_le_mul_of_nonneg_left (inv_bd hs hx).2 (mul_nonneg hs (by linarith : 0 ≤ z))
  linarith

def cutFun (c K : ℝ) : C_c(ℝ≥0, ℝ) where
  toFun x := Real.exp (-c*x) * min 1 (max 0 (K+1-x))
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0:ℝ≥0))
      (b := (K+1).toNNReal))
    intro x hx
    refine ⟨bot_le, ?_⟩
    by_contra! h
    have hh : K+1 < (x:ℝ) := (Real.le_coe_toNNReal _).trans_lt h
    exact hx (by simp [max_eq_left (show K+1-(x:ℝ) ≤ 0 by linarith)])

lemma cut_specs (c K : ℝ) (x : ℝ≥0) :
    cutFun c K x ∈ Icc (0:ℝ) (Real.exp (-c*x)) ∧
    ((x:ℝ) ≤ K → cutFun c K x = Real.exp (-c*x)) := by
  change Real.exp (-c*x) * min 1 (max 0 (K+1-x)) ∈ _ ∧
    (_ → Real.exp (-c*x) * min 1 (max 0 (K+1-x)) = _)
  refine ⟨⟨by positivity,mul_le_of_le_one_right (Real.exp_pos _).le (min_le_left _ _)⟩,?_⟩
  intro h
  rw [min_eq_left (le_max_of_le_right (by linarith)),mul_one]

def data (c K : ℝ) (hs : 0 ≤ s) : TestData 1 where
  K := windowEnd (fun _ : Fin 1 => cutFun c K)
  pos := TestData.window_pos _
  f := fun _ => cutFun c K
  ψ y := max 1 (y 0) ^ (-s)
  meas := by fun_prop
  bounds _ := inv_bd hs (le_max_left _ _)

lemma data_ge (c : ℝ) {K : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) :
    K ≤ ((data c K hs).K : ℝ) := by
  by_contra! h
  have e := TestData.above_window (data c K hs).f 0 (x := K.toNNReal)
    (show (data c K hs).K < K.toNNReal by exact (lt_of_lt_of_le h (Real.le_coe_toNNReal _)
      : ((data c K hs).K : ℝ) < (K.toNNReal:ℝ)))
  change cutFun c K _ = 0 at e
  rw [(cut_specs c K _).2 (Real.coe_toNNReal _ hK).le] at e
  exact (Real.exp_pos _).ne' e

/-- A single cutoff comparison for both the grid paths and the Poisson subsets. -/
lemma cut_err {ι : Type} (a : Finset ι) (x : ι → ℝ≥0) (c K : ℝ) (hs : 0 ≤ s)
    {y z : ℝ} (hy : 1 ≤ y) (he : y = ∑ i ∈ a, Real.exp (-c*x i))
    (hz : ∑ i ∈ a, (if K < (x i : ℝ) then Real.exp (-c*x i) else 0) ≤ z) :
    |y ^ (-s) - (max 1 (∑ i ∈ a, cutFun c K (x i))) ^ (-s)| ≤ s*z := by
  apply inv_diff hs (le_max_left _ _) (max_le hy (he ▸
    Finset.sum_le_sum fun i _ => (cut_specs c K (x i)).1.2))
  refine (sub_le_sub_left (le_max_right _ _) y).trans ?_
  rw [he, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hz
  split
  · exact sub_le_self _ (cut_specs c K _).1.1
  · rw [(cut_specs c K _).2 (le_of_not_gt ‹_›),sub_self]

lemma inv_int (n : ℕ) (b : ℝ) (hs : 0 ≤ s) :
    Integrable (fun w => relZ n b w ^ (-s)) (prob n) :=
  int01 ((z_meas n b).pow_const _) fun w => inv_bd hs (z_one b w)

lemma grid_err (hc : 0 < c) (hs : 0 ≤ s) (K : ℝ) (n : ℕ) :
    let D := data c K hs
    |(∫ w, relZ n (c*n) w ^ (-s) ∂prob n) - (∫ w, D.ψ (gridSums D.f n w) ∂prob n)| ≤
      s * Real.exp (-c*K/2 + 8/c) := by
  intro D
  refine le_trans (integral_error (inv_int n _ hs)
    (int01 (D.meas.comp (TestData.grid_meas D.f n)) (fun w => D.bounds _))
    ((tail_int hc n K).const_mul s) ?_) ?_
  · intro w
    let x := fun p => Real.toNNReal ((n:ℝ) * loss w p)
    have e (p) (hp : p ∈ paths n) : (x p:ℝ) = n * loss w p :=
      Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (wins w hp)))
    refine cut_err (paths n) x c K hs (z_one _ _) ?_ ?_
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [e p hp,loss,neg_mul_eq_neg_mul, mul_assoc]
    · refine Finset.sum_le_sum fun p hp => ?_
      rw [e p hp,loss,← mul_assoc,neg_mul]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (uniform_tail_bound c hc K n) hs

/-! ### Products over a fixed number of uniform points -/

def factors (a : unitInterval → ℝ) (q : ℕ) (z : Stream) :=
  ∏ i ∈ Finset.range q, a (z i)

lemma factors_meas {a : unitInterval → ℝ} (hm : Measurable a) (q : ℕ) :
    Measurable (factors a q) := by unfold factors; fun_prop

lemma factors_int {a : unitInterval → ℝ} (hm : Measurable a)
    (hb : ∀ y, a y ∈ Icc (0:ℝ) 2) (q : ℕ) : Integrable (factors a q) streams := by
  apply int_bound (c := (2:ℝ)^q) (factors_meas hm q)
  intro z
  refine ⟨Finset.prod_nonneg fun i _ => (hb _).1, ?_⟩
  simpa [factors] using Finset.prod_le_prod₀ (s := Finset.range q) (f := fun i => a (z i))
    (g := fun _ => 2) (fun _ _ => (hb _).1) (fun _ _ => (hb _).2)

lemma factors_avg {a : unitInterval → ℝ} (hm : Measurable a)
    (hb : ∀ y, a y ∈ Icc (0:ℝ) 2) (q : ℕ) :
    (∫ z, factors a q z ∂streams) = (∫ y, a y)^q := by
  induction q with
  | zero => simp [factors]
  | succ q ih =>
    have h := refresh_law q
    have hi : Integrable (fun x => factors a (q+1) (refresh q x)) (volume.prod streams) := h.integrable_comp_of_integrable (factors_int hm hb (q+1))
    have e (y : unitInterval) (z : Stream) :
        factors a (q+1) (refresh q (y,z)) = factors a q z * a y := by
      unfold factors
      rw [Finset.prod_range_succ]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by
          simp [refresh,ne_of_lt (Finset.mem_range.mp hi)]
      · simp [refresh]
    conv_lhs => rw [← h.map_eq,integral_map h.measurable.aemeasurable
      (factors_meas hm _).aestronglyMeasurable,integral_prod _ hi]
    simp_rw [e,integral_mul_const,ih,integral_const_mul,pow_succ]

def plusF (c T : ℝ) (y : unitInterval) := 1 + Real.exp (-c*(T*y.val))
def powF (c T s : ℝ) (y : unitInterval) := plusF c T y ^ (-s)

lemma plus_bd (hc : 0 < c) {T : ℝ} (hT : 0 < T) (y : unitInterval) :
    plusF c T y ∈ Icc (0:ℝ) 2 := by
  unfold plusF
  have hy := y.property.1
  constructor
  · positivity
  linarith [Real.exp_le_one_iff.mpr (show -c*(T*y.val) ≤ 0 by
    rw [neg_mul]; exact neg_nonpos.mpr (by positivity))]

lemma pow_bd (hs : 0 ≤ s) (c T : ℝ) (y : unitInterval) :
    powF c T s y ∈ Icc (0:ℝ) 2 :=
  let h := inv_bd hs (show 1 ≤ plusF c T y by unfold plusF; simp; positivity)
  ⟨h.1,h.2.trans (by norm_num)⟩

lemma factors_expand (T : ℝ≥0) (q : ℕ) (c : ℝ) (z : Stream) :
    factors (plusF c T) q z = ∑ r ∈ (Finset.range q).powerset,
      Real.exp (-c * (↑(∑ i ∈ r, T * (z i).val.toNNReal) : ℝ)) := by
  unfold factors plusF
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [NNReal.coe_sum,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [NNReal.coe_mul,Real.coe_toNNReal _ (z i).property.1]

lemma factors_pow (c T s : ℝ) (q : ℕ) (z : Stream) :
    factors (powF c T s) q z = (factors (plusF c T) q z) ^ (-s) := by
  have h (i) : 0 < plusF c T (z i) := by unfold plusF; positivity
  unfold factors powF
  rw [Real.rpow_def_of_pos (Finset.prod_pos fun i _ => h i),
    Real.log_prod (fun i _ => (h i).ne'),Finset.sum_mul,Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Real.rpow_def_of_pos (h i) _

/-- Bound the conditional error before averaging over the Poisson count. -/
lemma count_err (hc : 0 < c) (hs : 0 ≤ s) (K : ℝ) (q : ℕ) :
    let D := data c K hs
    let T : ℝ := D.K
    |D.limitAvg q - (∫ y, powF c T s y)^q| ≤
      s * Real.exp (-c*K/2) * (∫ y, plusF (c/2) T y)^q := by
  intro D T
  have ht : 0 < T := D.pos
  have hm : Measurable (plusF (c/2) T) := by unfold plusF; fun_prop
  have hp : Measurable (powF c T s) := by unfold powF plusF; fun_prop
  have hi := plus_bd (half_pos hc) ht
  have hq := pow_bd hs c T
  have hψ : Measurable (fun z : Stream => D.ψ (poissonSums D.K D.f (q,z))) :=
    D.meas.comp ((TestData.poisson_meas _ _).comp (measurable_const.prodMk measurable_id))
  rw [← factors_avg hm hi,← factors_avg hp hq,← integral_const_mul,abs_sub_comm]
  refine integral_error (factors_int hp hq _) (int01 hψ fun _ => D.bounds _)
    ((factors_int hm hi _).const_mul _) ?_
  intro z
  rw [factors_pow,mul_assoc]
  let x := fun r : Finset ℕ => ∑ i ∈ r, D.K * (z i).val.toNNReal
  have h1 : 1 ≤ factors (plusF c T) q z := Finset.one_le_prod₀ (by
    intro i _; unfold plusF; simp; positivity)
  refine cut_err _ x c K hs h1 (factors_expand D.K q c z) ?_
  unfold T
  rw [factors_expand, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  split
  · exact exp_tail hc ‹_›
  · positivity

lemma coeff_lim (T : ℝ≥0) (a : ℝ) :
    Tendsto (fun r => ∑ q ∈ Finset.range r, TestData.coeff T q * a^q)
      atTop (𝓝 (Real.exp (T/2*a))) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp ((T:ℝ)/2*a)).tendsto_sum_nat.congr' (Eventually.of_forall fun r => ?_)
  exact Finset.sum_congr rfl fun q _ => by unfold TestData.coeff; rw [mul_pow, div_mul_eq_mul_div]

/-- Sum the conditional errors with the same coefficients as TestData.limit_series. -/
lemma series_err (D : TestData 1) (a b E : ℝ)
    (h : ∀ q, |D.limitAvg q - a^q| ≤ E*b^q) :
    |D.target - Real.exp (D.K/2*a - D.K/2)| ≤ E*Real.exp (D.K/2*b - D.K/2) := by
  have e : |Real.exp (D.K/2) * D.target - Real.exp (D.K/2*a)| ≤ E*Real.exp (D.K/2*b) := by
    refine le_of_tendsto_of_tendsto' (D.limit_series.sub (coeff_lim D.K a) |>.abs)
      ((coeff_lim D.K b).const_mul E) fun r => ?_
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    have hq : 0 ≤ TestData.coeff D.K q := by unfold TestData.coeff; positivity
    rw [← mul_sub,abs_mul,abs_of_nonneg hq,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h q) hq
  rw [Real.exp_sub,Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _),
    mul_comm,← abs_of_pos (Real.exp_pos ((D.K:ℝ)/2)),← abs_mul,abs_of_pos (Real.exp_pos _),
    mul_sub,mul_div_cancel₀ _ (Real.exp_pos _).ne']
  exact e

lemma pow_mean (hs : 0 ≤ s) (c : ℝ) {T : ℝ} (ht : 0 < T) :
    T/2*(∫ y, powF c T s y) - T/2 = -1/2 * (∫ x in (0:ℝ)..T, kern c s x) := by
  rw [intervalIntegral.integral_of_le ht.le,← integral_Icc_eq_integral_Ioc,scale_integral ht]
  have hi : Integrable (powF c T s) := int_bound (by unfold powF plusF; fun_prop) (pow_bd hs c T)
  change _ = -1/2 * (T * ∫ y, 1 - powF c T s y)
  rw [integral_sub (integrable_const _) hi]
  simp
  ring

lemma plus_mean (hc : 0 < c) {T : ℝ} (ht : 0 < T) :
    T/2*(∫ y, plusF (c/2) T y) - T/2 ≤ 1/c := by
  let f := fun x : ℝ => Real.exp (-(c/2)*x)
  have h := neg_neg_of_pos (half_pos hc)
  have hi : IntegrableOn f (Ioi 0) := integrableOn_exp_mul_Ioi h _
  have hi' : IntegrableOn f (Ioc 0 T) := hi.mono_set Ioc_subset_Ioi_self
  have e : T * (∫ y, plusF (c/2) T y) = T + ∫ x in Ioc 0 T, f x := by
    change T * (∫ y : unitInterval, 1 + f (T*y.val)) = _
    rw [← scale_integral ht (fun x => 1 + f x), integral_Icc_eq_integral_Ioc,
        integral_add (integrable_const _) hi',setIntegral_const]
    simp [Real.volume_real_Ioc_of_le ht.le]
  have b : (∫ x in Ioc 0 T, f x) ≤ ∫ x in Ioi 0, f x :=
    setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx => hx.1)
  unfold f at b
  rw [integral_exp_mul_Ioi h,mul_zero,Real.exp_zero,show -1/ -(c/2) = 2/c by ring] at b
  unfold f at e
  rw [show 2/c = 2*(1/c) by ring] at b
  linarith

lemma target_err (hc : 0 < c) (hs : 0 ≤ s) (K : ℝ) :
    let D := data c K hs
    |D.target - Real.exp (-1/2 * (∫ x in (0:ℝ)..D.K, kern c s x))| ≤
      s * Real.exp (-c*K/2 + 1/c) := by
  intro D
  have ht : 0 < (D.K:ℝ) := D.pos
  rw [← pow_mean hs c ht, Real.exp_add, ← mul_assoc]
  exact (series_err D _ _ _ (count_err hc hs K)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (plus_mean hc ht)) (by positivity))

/-- All nonnegative Laplace transforms of the logarithmic partition correction,
    including integrability of the kernel in the limiting formula. -/
theorem relZ_transform_limit (c : ℝ) (hc : 0 < c) (s : ℝ) (hs : 0 ≤ s) :
    let g : ℝ → ℝ := fun x => 1 - (1 + Real.exp (-c * x)) ^ (-s)
    IntegrableOn g (Set.Ioi (0 : ℝ)) ∧
    Tendsto (fun n : ℕ =>
      ∫ w, (relZ n (c * (n : ℝ)) w) ^ (-s) ∂(weightLaw n).toMeasure)
      atTop (𝓝 (Real.exp (-(1 : ℝ) / 2 * (∫ x in Set.Ioi (0 : ℝ), g x)))) := by
  refine ⟨kern_int hc hs,?_⟩
  have ht : Tendsto (fun K => ((data c K hs).K : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with K hK
      exact data_ge c hK hs) tendsto_id
  have he := ((intervalIntegral_tendsto_integral_Ioi 0 (kern_int hc hs) ht).const_mul
    (-(1:ℝ)/2)).rexp
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h4 : 0 < ε/4 := by positivity
  obtain ⟨K,h1,h2,h3⟩ := ((((tail_lim hc (8/c)).const_mul s).eventually
    (gt_mem_nhds (show s*0 < ε/4 by simpa))) |>.and
    ((((tail_lim hc (1/c)).const_mul s).eventually
    (gt_mem_nhds (show s*0 < ε/4 by simpa))).and (Metric.tendsto_nhds.mp he _ h4))).exists
  let D := data c K hs
  filter_upwards [Metric.tendsto_nhds.mp (D.grid_limit gaps_law rfl) _ h4] with n hn
  rw [Real.dist_eq] at h3 hn ⊢
  change |(∫ w, relZ n (c*n) w ^ (-s) ∂prob n) -
    Real.exp (-1/2 * ∫ x in Ioi 0, kern c s x)| < ε
  have hg := abs_lt.mp ((grid_err hc hs K n).trans_lt h1)
  have hp := abs_lt.mp ((target_err hc hs K).trans_lt h2)
  rw [abs_lt] at hn h3 ⊢
  dsimp [D] at hn
  constructor <;> linarith only [hn,h3,hg,hp]

/-- On every grid, the conditional probability of its selected winner is 1/R. -/
theorem winner_prob_eq (n : ℕ) (b : ℝ) (w : Vertex n → ℝ) :
    pathProb n b w (winner w) = 1 / relZ n b w := by
  have e : relZ n b w = (∑ p ∈ paths n, Real.exp (b*score w p)) /
      Real.exp (b * score w (winner w)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [pathProb,ite_eq_left (winner_mem w),e,one_div,inv_div]

lemma kernel_one (hc : 0 < c) :
    (∫ x in Ioi 0, kern c 1 x) = Real.log 2 / c := by
  let F := fun x => -ell c x / c
  have hd (x) (_ : x ∈ Ici (0:ℝ)) : HasDerivAt F (kern c 1 x) x := by
    have h := ((((hasDerivAt_id' x).const_mul (-c)).exp.const_add 1).log
      (by positivity)).neg.div_const c
    convert h using 1
    · rfl
    unfold kern
    rw [Real.rpow_neg_one]
    have he : 0 < 1 + Real.exp (-c*x) := by positivity
    field_simp
    ring
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
    (neg_neg_of_pos hc))
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F,ell,Function.comp_def] using (((he.const_add 1).log (by norm_num)).neg.div_const c)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (kern_int hc zero_le_one) ht]
  norm_num [F,ell]; ring

/-- The limiting grid average of the reciprocal relative partition function. -/
theorem mean_inv_relZ_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      ∫ w, 1 / relZ n (c * (n : ℝ)) w ∂(weightLaw n).toMeasure)
      atTop (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / (2 * c)))) := by
  have h := (relZ_transform_limit c hc 1 zero_le_one).2
  change Tendsto _ _ (𝓝 (Real.exp (-1/2 * ∫ x in Ioi 0, kern c 1 x))) at h
  rw [kernel_one hc] at h
  rw [Real.rpow_def_of_pos (by norm_num),show Real.log 2 * (-1/(2*c)) = -1/2*(Real.log 2/c)
    by ring]
  simpa only [Real.rpow_neg_one,one_div] using h

/-- Draw a path with weights exp(c*n*score) and average its winning probability
    over the independent exponential grid. -/
theorem sampled_winner_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      ∫ w, pathProb n (c * (n : ℝ)) w (winner w) ∂(weightLaw n).toMeasure)
      atTop (𝓝 ((2 : ℝ) ^ (-(1 : ℝ) / (2 * c)))) := by
  simp_rw [winner_prob_eq]
  exact mean_inv_relZ_limit c hc

/-- At inverse temperature n the grid-averaged winning probability tends to 1/√2. -/
theorem sampled_winner_unit_limit :
    Tendsto (fun n : ℕ =>
      ∫ w, pathProb n (n : ℝ) w (winner w) ∂(weightLaw n).toMeasure)
      atTop (𝓝 (1 / Real.sqrt 2)) := by
  have h := sampled_winner_limit 1 one_pos
  rw [Real.sqrt_eq_rpow,one_div,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  simpa [neg_div] using h

/-! ### Evaluation of the logarithmic integral -/

def bose (c x : ℝ) := -Real.log (1 - Real.exp (-c*x))

lemma bose_eval (hc : 0 < c) :
    (∫ x in Ioi 0, bose c x) = Real.pi^2 / 6 / c := by
  let F := fun (k : ℕ) (x : ℝ) => Real.exp (-c*x)^(k+1) / ((k:ℝ)+1)
  have hn (k x) : 0 ≤ F k x := by unfold F; positivity
  have e (k : ℕ) : F k = fun x => Real.exp (-((k:ℝ)+1)*c*x) / ((k:ℝ)+1) := by
    funext x
    unfold F
    rw [← Real.exp_nat_mul, Nat.cast_add,Nat.cast_one]
    ring_nf
  have neg (k : ℕ) : -((k:ℝ)+1)*c < 0 := by rw [neg_mul]; exact neg_neg_of_pos (by positivity)
  have hi (k) : IntegrableOn (F k) (Ioi 0) := by
    rw [e]
    exact (integrableOn_exp_mul_Ioi (neg k) 0).div_const _
  have hs : HasSum (fun k => ∫ x in Ioi 0, F k x) (Real.pi^2 / 6 / c) := by
    have hh : HasSum (fun k : ℕ => 1 / ((↑(k+1):ℝ)^2)) (Real.pi^2 / 6) := by
      apply (hasSum_nat_add_iff (f := fun k : ℕ => (1:ℝ) / (k:ℝ)^2) 1).mpr
      simpa using hasSum_zeta_two
    refine (hh.div_const c).congr_fun fun k => ?_
    rw [e,integral_div,integral_exp_mul_Ioi (neg k)]
    simp only [mul_zero,Real.exp_zero,Nat.cast_add,Nat.cast_one]
    field_simp
  have hn' (k x) : ‖F k x‖ = F k x := by rw [Real.norm_eq_abs,abs_of_nonneg (hn k x)]
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
    hi (by simp_rw [hn']; exact hs.summable)
  refine Eq.trans ?_ (h.unique hs)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have ha : |Real.exp (-c*x)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff,neg_mul]
    exact neg_neg_of_pos (by positivity)
  exact (Real.hasSum_pow_div_log_of_abs_lt_one ha).tsum_eq.symm

lemma bose_int (hc : 0 < c) : IntegrableOn (bose c) (Ioi 0) := by
  by_contra h
  have he := bose_eval hc
  rw [integral_undef h] at he
  exact (by positivity : 0 < Real.pi^2 / 6 / c).ne he

lemma ell_eval (hc : 0 < c) :
    (∫ x in Ioi 0, ell c x) / 2 = Real.pi^2 / (24*c) := by
  have h2 : 0 < 2*c := by positivity
  have e : (∫ x in Ioi 0, ell c x) = ∫ x in Ioi 0, bose c x - bose (2*c) x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    have h : Real.exp (-c*x) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (by positivity))
    have eq : 1 - Real.exp (-(2*c)*x) =
        (1 - Real.exp (-c*x))*(1 + Real.exp (-c*x)) := by
      rw [show -(2*c)*x = -c*x + -c*x by ring,Real.exp_add]
      ring
    dsimp only [ell,bose]
    rw [eq, Real.log_mul (by linarith) (by positivity)]
    ring
  rw [e,integral_sub (bose_int hc) (bose_int h2),bose_eval hc,bose_eval h2]
  ring

/-! ### Uniform approximation of the logarithm from Laplace transforms -/

lemma first_order (hs : 0 < s) {t : ℝ} (ht : 0 ≤ t) :
    |t - (1 - Real.exp (-s*t))/s| ≤ s*t^2 := by
  have h : 1 - Real.exp (-s*t) ≤ s*t := by linarith [Real.add_one_le_exp (-s*t)]
  have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hs.le ht)
  have u := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*t)) (Real.exp_pos (-s*t)).le
  rw [mul_add, ← Real.exp_add,show -s*t + s*t = 0 by ring, Real.exp_zero] at u
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by linarith)))]
  rw [sub_le_comm,le_div_iff₀ hs]
  linarith

lemma log_sq_bd {x : ℝ} (hx : 1 ≤ x) : (Real.log x)^2 ≤ 4*x := by
  have h : 0 ≤ Real.log x := Real.log_nonneg hx
  have u : Real.log x / 2 ≤ Real.exp (Real.log x / 2) := by
    linarith [Real.add_one_le_exp (Real.log x / 2)]
  have e := pow_le_pow_left₀ (by positivity) u 2
  rw [sq (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log (by linarith)] at e
  linarith

lemma log_grid_err (hc : 0 < c) (hs : 0 < s) (n : ℕ) :
    |(∫ w, Real.log (relZ n (c*n) w) ∂prob n) -
      (1 - ∫ w, relZ n (c*n) w ^ (-s) ∂prob n) / s| ≤ s*(4*Real.exp (4/c)) := by
  let Z := relZ n (c*n)
  have hi : Integrable Z (prob n) := z_int n (by positivity)
  have hl : Integrable (fun w => Real.log (Z w)) (prob n) := by
    refine hi.mono' (z_meas n (c*n) |>.log |>.aestronglyMeasurable) ?_
    filter_upwards with w
    have h : 1 ≤ Z w := z_one _ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h)]
    exact Real.log_le_self (by linarith)
  have h := integral_error hl (((integrable_const (1:ℝ)).sub (inv_int n (c*n) hs.le)).div_const s)
    ((hi.const_mul 4).const_mul s) (by
      intro w
      have hw : 1 ≤ Z w := z_one _ _
      change |Real.log (Z w) - (1 - Z w ^ (-s))/s| ≤ s*(4*Z w)
      rw [Real.rpow_def_of_pos (by linarith),mul_comm (Real.log (Z w))]
      exact (first_order hs (Real.log_nonneg hw)).trans
        (mul_le_mul_of_nonneg_left (log_sq_bd hw) hs.le))
  simp only [Pi.sub_apply,integral_div,integral_sub (integrable_const _)
    (inv_int n (c*n) hs.le),integral_const_mul,integral_const,probReal_univ,one_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ez_uniform hc n) (by norm_num)) hs.le)

lemma log_target_err (hc : 0 < c) (hs : 0 < s) :
    let J := (∫ x in Ioi 0, ell c x)/2
    let H := (∫ x in Ioi 0, kern c s x)/2
    |J - (1 - Real.exp (-H))/s| ≤ s*(J + J^2) := by
  intro J H
  have hi := ell_int hc
  have hk := kern_int hc hs.le
  have h0 : 0 ≤ H/s := div_nonneg
    (div_nonneg (integral_nonneg fun x => (kern_bd hs.le c x).1) (by norm_num)) hs.le
  have h1 : H/s ≤ J := by
    have e := integral_mono hk (hi.const_mul s) (fun x => (kern_bd hs.le c x).2)
    rw [integral_const_mul] at e
    rw [div_le_iff₀ hs]
    unfold H J
    linarith
  have h2 : J - H/s ≤ s*J := by
    have e : (∫ x in Ioi 0, ell c x - kern c s x / s) ≤ ∫ x in Ioi 0, s * ell c x := by
      refine integral_mono_ae (hi.sub (hk.div_const s)) (hi.const_mul s) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' : 0 < x := hx
      have hu : ell c x ≤ 1 := (ell_bd c x).2.trans (Real.exp_le_one_iff.mpr (by
        rw [neg_mul]; exact neg_nonpos.mpr (by positivity)))
      rw [kern_eq]
      exact (le_abs_self _).trans ((first_order hs (ell_bd c x).1).trans
        (mul_le_mul_of_nonneg_left (by nlinarith [(ell_bd c x).1]) hs.le))
    rw [integral_sub hi (hk.div_const s),integral_div,integral_const_mul] at e
    unfold J H
    convert div_le_div_of_nonneg_right e (by norm_num : (0:ℝ) ≤ 2) using 1 <;> ring
  have hu := first_order hs h0
  rw [show -s*(H/s) = -H by field_simp] at hu
  refine (abs_sub_le _ (H/s) _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr h1),mul_add]
  exact add_le_add h2 (hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) hs.le))

/-- The limiting mean logarithmic partition correction. -/
theorem mean_log_relZ_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      ∫ w, Real.log (relZ n (c * (n : ℝ)) w) ∂(weightLaw n).toMeasure)
      atTop (𝓝 (Real.pi ^ 2 / (24 * c))) := by
  rw [← ell_eval hc, Metric.tendsto_nhds]
  intro ε hε
  let J := (∫ x in Ioi 0, ell c x)/2
  let C := 4 * Real.exp (4/c)
  have hJ : 0 ≤ J := div_nonneg (integral_nonneg fun x => (ell_bd c x).1) (by norm_num)
  have hC : 0 < C := by unfold C; positivity
  let s := ε/2 / (C + (J + J^2))
  have hs : 0 < s := by unfold s; positivity
  have heq : s * C + s * (J + J^2) = ε/2 := by
    rw [← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).sub
    (relZ_transform_limit c hc s hs.le).2).div_const s
  let H := (∫ x in Ioi 0, kern c s x)/2
  have h := log_target_err hc hs
  filter_upwards [Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn
  rw [Real.dist_eq] at hn ⊢
  change |(1 - ∫ w, relZ n (c*n) w ^ (-s) ∂prob n)/s -
    (1 - Real.exp (-1/2 * ∫ x in Ioi 0, kern c s x))/s| < ε/2 at hn
  rw [show -1/2 * (∫ x in Ioi 0, kern c s x) = -H by unfold H; ring] at hn
  have hg := log_grid_err hc hs n
  change |J - (1 - Real.exp (-H))/s| ≤ s*(J+J^2) at h
  change |(∫ w, Real.log (relZ n (c*n) w) ∂prob n) -
    (1 - ∫ w, relZ n (c*n) w ^ (-s) ∂prob n) / s| ≤ s*C at hg
  change |(∫ w, Real.log (relZ n (c*n) w) ∂prob n) - J| < ε
  rw [abs_lt] at hn ⊢
  rw [abs_le] at hg h
  constructor <;> linarith only [hn,hg,h,heq]

end LatticeSampling
