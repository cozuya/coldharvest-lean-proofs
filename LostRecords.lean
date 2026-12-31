module
public import Mathlib
public import LostLineages
public import LostTotals
public import LostRecords.Foundations
@[expose] public section
noncomputable section
namespace LostRecords

open LostLineages LostTotals Set MeasureTheory Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ]
set_option linter.unusedSectionVars false
open scoped Classical

section PathMeasures

variable [MeasurableSpace σ] [MeasurableSingletonClass σ]





section Charges
open scoped ENNReal
open Topology

variable {T s r : ℝ} {k : ℕ} {x : ℕ → ℝ} {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ}
  {d : ℕ → ℝ → σ → ℝ}

structure Charges (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ)
    (k : ℕ) (x : ℕ → ℝ) (d : ℕ → ℝ → σ → ℝ) : Prop where
  S : Sys T b a
  hx : CensusDates T k x
  dc : ∀ j ≤ k, ∀ i, ContinuousOn (fun y => d j y i) (Icc (x j) (intervalEnd T k x j))
  dp : ∀ j ≤ k, ∀ y ∈ Icc (x j) (intervalEnd T k x j), ∀ i, 0 ≤ d j y i

def rateY (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ) (Y : ℝ → σ → ℕ) (j : ℕ) (u : ℝ) :=
  2 * ∑ i, b u i * (Y u i : ℝ) * d j u i

def costY (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ)
    (Y : ℝ → σ → ℕ) := ∑ j ∈ Finset.range (k+1),
      ∫ u in (x j)..(intervalEnd T k x j), rateY b d Y j u

def GoodY (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ)
    (Y : ℝ → σ → ℕ) : Prop := ∀ j ≤ k, IntervalIntegrable (rateY b d Y j) volume
      (x j) (intervalEnd T k x j)

def segY (s r : ℝ) (i : σ) (u : ℝ) (l : σ) : ℕ :=
  if s < u ∧ u ≤ r ∧ i = l then 1 else 0

def fee (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ) (j : ℕ) (i : σ) (u : ℝ) :=
  2 * (b u i * d j u i)

lemma seg_rate (s r : ℝ) (i : σ) (j : ℕ) :
    rateY b d (segY s r i) j = (Ioc s r).indicator (fee b d j i) := by
  funext y
  unfold rateY
  rw [Finset.sum_eq_single i]
  · by_cases h : y ∈ Ioc s r
    · simp [segY,h.1,h.2,indicator_of_mem h,fee]
    · simp [segY,indicator_of_notMem h,show ¬(s < y ∧ y ≤ r) from h]
  · intro l _ hl; simp [segY,Ne.symm hl]
  · simp

variable {Y Z : ℝ → σ → ℕ}
lemma rate_add (j : ℕ) : rateY b d (Y+Z) j = rateY b d Y j + rateY b d Z j := by
  funext u
  simp only [rateY,Pi.add_apply,Nat.cast_add,mul_add,add_mul,Finset.sum_add_distrib]

lemma GoodY.add (h : GoodY T k x b d Y) (g : GoodY T k x b d Z) : GoodY T k x b d (Y+Z) := by
  intro j hj; rw [rate_add]; exact (h j hj).add (g j hj)

lemma GoodY.cost_add (h : GoodY T k x b d Y) (g : GoodY T k x b d Z) :
    costY T k x b d (Y+Z) = costY T k x b d Y + costY T k x b d Z := by
  unfold costY
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [rate_add]
  exact intervalIntegral.integral_add (h j hj') (g j hj')

def feeOn (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ)
    (j : ℕ) (i : σ) := (Ioc (x j) (intervalEnd T k x j)).indicator (fee b d j i)

variable (C : Charges T b a k x d)
include C

lemma Charges.fee_int {j : ℕ} (hj : j ≤ k) (i : σ) :
    Integrable (feeOn T k x b d j i) := by
  obtain ⟨hl,_,hu⟩ := cd_range C.hx j hj
  have hc : ContinuousOn (fee b d j i) (Icc (x j) (intervalEnd T k x j)) :=
    continuousOn_const.mul (((C.S.bc i).mono (Icc_subset_Icc hl hu)).mul (C.dc j hj i))
  exact (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc

lemma Charges.seg_good (s r : ℝ) (i : σ) : GoodY T k x b d (segY s r i) := by
  intro j hj
  rw [seg_rate,intervalIntegrable_iff_integrableOn_Ioc_of_le (cd_range C.hx j hj).2.1.le]
  have h : IntegrableOn (fee b d j i) (Ioc (x j) (intervalEnd T k x j)) :=
    (integrable_indicator_iff measurableSet_Ioc).mp (C.fee_int hj i)
  exact Integrable.indicator h measurableSet_Ioc

def feePrim (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ)
    (i : σ) (u : ℝ) :=
  ∑ j ∈ Finset.range (k+1), ∫ y in (0:ℝ)..u, feeOn T k x b d j i y

lemma Charges.fc (i : σ) : Continuous (feePrim T k x b d i) :=
  continuous_finsetSum _ fun j hj =>
    (C.fee_int (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) i).continuous_primitive 0

lemma Charges.seg_cost (s r : ℝ) (i : σ) :
    costY T k x b d (segY s r i) =
      feePrim T k x b d i (max s r) - feePrim T k x b d i s := by
  unfold costY feePrim
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hi := C.fee_int hj' i
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := 0) (b := s)) (hi.intervalIntegrable (a := s) (b := max s r))
  rw [← ha,add_sub_cancel_left,seg_rate,
    intervalIntegral.integral_of_le (cd_range C.hx j hj').2.1.le,
    intervalIntegral.integral_of_le (le_max_left s r),feeOn,
    setIntegral_indicator measurableSet_Ioc,setIntegral_indicator measurableSet_Ioc,inter_comm]
  rcases le_total s r with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Ioc_eq_empty_of_le h,Ioc_self]


def baseRate (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (i : σ) (y : ℝ) :=
  b y i + ∑ l ∈ Finset.univ.erase i, a y i l

def basePrim (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (i : σ) (r : ℝ) :=
  ∫ u in (0:ℝ)..r, (Icc 0 T).indicator (baseRate b a i) u

def holding (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ)
    (k : ℕ) (x : ℕ → ℝ) (d : ℕ → ℝ → σ → ℝ) (i : σ) (s r : ℝ) :=
  Real.exp ((basePrim T b a i s + feePrim T k x b d i s) -
    (basePrim T b a i r + feePrim T k x b d i r))

omit C in
lemma base_cont (S : Sys T b a) (i : σ) : ContinuousOn (baseRate b a i) (Icc 0 T) :=
  (S.bc i).add (continuousOn_finsetSum _ fun l hl => S.ac i l (Finset.ne_of_mem_erase hl).symm)

omit C in
lemma base_pc (S : Sys T b a) (i : σ) : Continuous (basePrim T b a i) :=
  ((base_cont S i).integrableOn_Icc.integrable_indicator measurableSet_Icc).continuous_primitive 0

omit C in
lemma base_diff (S : Sys T b a) (i : σ) (hs : 0 ≤ s) (hr : r ∈ Icc s T) :
    basePrim T b a i r - basePrim T b a i s = ∫ u in s..r, baseRate b a i u := by
  unfold basePrim
  have hi : Integrable ((Icc 0 T).indicator (baseRate b a i)) := (base_cont S i).integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := 0) (b := s)) (hi.intervalIntegrable (a := s) (b := r)),
    add_sub_cancel_left]
  refine intervalIntegral.integral_congr fun u hu => indicator_of_mem ?_ _
  rw [uIcc_of_le hr.1] at hu
  exact Icc_subset_Icc hs hr.2 hu

omit C in
lemma base_nsw (S : Sys T b a) (i : σ) (hs : 0 ≤ s) (hr : r ∈ Icc s T) :
    noSwitchWeight b a 0 i s r = Real.exp (basePrim T b a i s - basePrim T b a i r) := by
  rw [← neg_sub,base_diff S i hs hr]
  simp [noSwitchWeight,baseRate]

lemma Charges.hold_eq (i : σ) (hs : 0 ≤ s) (hr : r ∈ Icc s T) :
    holding T b a k x d i s r = noSwitchWeight b a 0 i s r *
      Real.exp (-costY T k x b d (segY s r i)) := by
  rw [holding,base_nsw C.S i hs hr,C.seg_cost,max_eq_right hr.1,← Real.exp_add]
  congr 1; ring

lemma Charges.cost_nn (Y : ℝ → σ → ℕ) : 0 ≤ costY T k x b d Y := by
  refine Finset.sum_nonneg fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  obtain ⟨h0,h1,h2⟩ := cd_range C.hx j hj'
  refine intervalIntegral.integral_nonneg h1.le fun y hy => ?_
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (C.S.bp y (Icc_subset_Icc h0 h2 hy) i).le (by positivity))
      (C.dp j hj' y hy i))

lemma Charges.hold : Hold T (holding T b a k x d) := by
  constructor
  · intro r hr i
    exact (((base_pc C.S i).add (C.fc i)).sub continuous_const).rexp.continuousOn
  · intro r hr i v hv
    have hp : 0 ≤ basePrim T b a i r - basePrim T b a i v := by
      rw [base_diff C.S i hv.1 ⟨hv.2,hr.2⟩]
      refine intervalIntegral.integral_nonneg hv.2 fun y hy => ?_
      have hy' := Icc_subset_Icc hv.1 hr.2 hy
      exact add_nonneg (C.S.bp _ hy' i).le (Finset.sum_nonneg fun l hl =>
        C.S.an y hy' i l (Finset.ne_of_mem_erase hl).symm)
    have hq := C.cost_nn (segY v r i)
    rw [C.seg_cost,max_eq_right hv.2] at hq
    exact ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩


lemma Charges.seg_local {j : ℕ} (hj : j ≤ k) (i : σ) (hs : x j ≤ s)
    (hr : r ∈ Icc s (intervalEnd T k x j)) :
    costY T k x b d (segY s r i) = ∫ u in s..r, fee b d j i u := by
  unfold costY
  rw [Finset.sum_eq_single j]
  · rw [seg_rate,intervalIntegral.integral_of_le (cd_range C.hx j hj).2.1.le,
      intervalIntegral.integral_of_le hr.1,setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc hs hr.2)]
  · intro m hm hn
    have hm' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    rw [seg_rate,intervalIntegral.integral_of_le (cd_range C.hx m hm').2.1.le,
      setIntegral_indicator measurableSet_Ioc]
    have hh : Ioc (x m) (intervalEnd T k x m) ∩ Ioc s r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro y ⟨⟨h1,h2⟩,h3,h4⟩
      rcases lt_or_gt_of_ne hn with h|h
      · rw [iend_lt (h.trans_le hj)] at h2
        exact h3.not_ge ((h2.trans (cd_le C.hx j hj _ h)).trans hs)
      · have he := hr.2
        rw [iend_lt (h.trans_le hm')] at he
        exact h1.not_ge ((h4.trans he).trans (cd_le C.hx m hm' _ h))
    simp [hh]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim

lemma Charges.hold_local {j : ℕ} (hj : j ≤ k) (i : σ) (hs : x j ≤ s)
    (hr : r ∈ Icc s (intervalEnd T k x j)) :
    holding T b a k x d i s r = noSwitchWeight b a (d j) i s r := by
  obtain ⟨h0,_,hT⟩ := cd_range C.hx j hj
  have hs' := h0.trans hs
  have hr' := hr.2.trans hT
  have hsr : uIcc s r ⊆ Icc 0 T := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc hs' hr'
  have hf : ContinuousOn (fee b d j i) (uIcc s r) :=
    continuousOn_const.mul (((C.S.bc i).mono hsr).mul ((C.dc j hj i).mono
      (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc hs hr.2)))
  rw [C.hold_eq i hs' ⟨hr.1,hr'⟩,C.seg_local hj i hs hr,
    base_nsw C.S i hs' ⟨hr.1,hr'⟩,← Real.exp_add,← neg_sub,
    base_diff C.S i hs' ⟨hr.1,hr'⟩,← neg_add,
    ← intervalIntegral.integral_add ((base_cont C.S i).mono hsr).intervalIntegrable hf.intervalIntegrable]
  unfold noSwitchWeight
  congr 2
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold baseRate fee
  ring


omit C in
lemma holding_mul (i : σ) (u : ℝ) :
    holding T b a k x d i s r = holding T b a k x d i u r * holding T b a k x d i s u := by
  unfold holding
  rw [← Real.exp_add]
  congr 1; ring

omit C in
lemma sw_join {i : σ} {F : ℝ → σ → ℝ} {u : ℝ} {H : σ → ℝ → ℝ → ℝ}
    (h : ∀ v, H i v r = H i u r * H i v u)
    (hf : ContinuousOn (swR a H F r i) (Icc s r)) (hu : u ∈ Icc s r)
    (h1 : F u i = H i s u * F s i + ∫ v in s..u, swR a H F u i v)
    (h2 : F r i = H i u r * F u i + ∫ v in u..r, swR a H F r i v) :
    F r i = H i s r * F s i + ∫ v in s..r, swR a H F r i v := by
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (hf.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2) :
      ContinuousOn _ (uIcc s u)).intervalIntegrable
    (hf.mono (by rw [uIcc_of_le hu.2]; exact Icc_subset_Icc hu.1 le_rfl) :
      ContinuousOn _ (uIcc u r)).intervalIntegrable (μ := volume)
  have he : (∫ v in s..u, swR a H F r i v) = H i u r * ∫ v in s..u, swR a H F u i v := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ => by unfold swR; rw [h v,mul_assoc]
  rw [h2,h1,← ha,he,h s]
  ring

lemma Charges.global_edge {F : ℝ → σ → ℝ} (hs : 0 ≤ s)
    (hf : PathEdge T b a k x d s F) (r : ℝ) (hr : r ∈ Icc s T) (i : σ) :
    F r i = holding T b a k x d i s r * F s i +
      ∫ v in s..r, swR a (holding T b a k x d) F r i v := by
  let H := holding T b a k x d
  have loc : ∀ j ≤ k, ∀ u, s ≤ u → x j ≤ u → ∀ t ∈ Icc u (intervalEnd T k x j),
      F t i = H i u t * F u i + ∫ v in u..t, swR a H F t i v := by
    intro j hj u hu hx t ht
    unfold H
    rw [hf.2 j hj u ⟨max_le hu hx,ht.1.trans ht.2⟩ t ht i,C.hold_local hj i hx ht]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le ht.1] at hv
    unfold swR
    rw [C.hold_local hj i (hx.trans hv.1) ⟨hv.2,ht.2⟩]
  have aux : ∀ j ≤ k, ∀ t ∈ Icc s (intervalEnd T k x j),
      F t i = H i s t * F s i + ∫ v in s..t, swR a H F t i v := by
    intro j
    induction j with
    | zero => intro hj t ht; exact loc 0 hj s le_rfl (C.hx.1.symm ▸ hs) t ht
    | succ j ih =>
      intro hj t ht
      have hj' : j < k := hj
      rw [iend_lt hj'] at ih
      by_cases h1 : t ≤ x (j+1)
      · exact ih hj'.le t ⟨ht.1,h1⟩
      by_cases h2 : x (j+1) ≤ s
      · exact loc _ hj s le_rfl h2 t ht
      have hl := (not_le.mp h2).le
      have hu := (not_le.mp h1).le
      have ht' : t ∈ Icc s T := ⟨ht.1,ht.2.trans (cd_range C.hx _ hj).2.2⟩
      exact sw_join (fun _ => holding_mul _ _) (swR_cont C.S C.hold hs hf.1 ht' i) ⟨hl,hu⟩
        (ih hj'.le _ ⟨hl,le_rfl⟩) (loc _ hj _ hl le_rfl t ⟨hu,ht.2⟩)
  exact aux k le_rfl r (by rwa [iend_k])

end Charges




section EdgeMeas
open scoped ENNReal
open Topology

variable {T s r : ℝ} {k : ℕ} {x : ℕ → ℝ} {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ}
  {d : ℕ → ℝ → σ → ℝ}

def threadY (s r : ℝ) (i : σ) (w : SwitchWord σ) (y : ℝ) (l : σ) :=
  edgeCount s y l w.1 w.2 r i

def threadW (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ)
    (s r : ℝ) (i : σ) (w : SwitchWord σ) :=
  edgeWeight b a (wordScale T σ) s w.1 w.2 r i

lemma thread_succ (s r : ℝ) (i : σ) (n : ℕ) (w : ℕ → ℝ × σ) :
    threadY s r i (n+1,w) = segY (w 0).1 r i +
      threadY s (w 0).1 (w 0).2 (n,fun m => w (m+1)) := by
  funext y l
  simp [threadY,segY,edgeCount]

lemma thread_zero (s r : ℝ) (i : σ) (w : ℕ → ℝ × σ) : threadY s r i (0,w) = segY s r i := by
  funext y l; simp [threadY,edgeCount,segY]

variable (C : Charges T b a k x d)
include C

lemma Charges.thread_good (s r : ℝ) (i : σ) (w : SwitchWord σ) :
    GoodY T k x b d (threadY s r i w) := by
  rcases w with ⟨n,w⟩
  induction n generalizing r i w with
  | zero => rw [thread_zero]; exact C.seg_good _ _ _
  | succ n ih => rw [thread_succ]; exact (C.seg_good _ _ _).add (ih _ _ _)

lemma Charges.thread_meas (s r : ℝ) (i : σ) :
    Measurable (fun w => costY T k x b d (threadY s r i w)) := by
  have seg : ∀ {X : Type} [MeasurableSpace X] {v y : X → ℝ}, Measurable v → Measurable y →
      ∀ l, Measurable (fun w => costY T k x b d (segY (v w) (y w) l)) := by
    intro X _ v y hv hy l
    simp_rw [C.seg_cost]
    exact ((C.fc l).measurable.comp (hv.max hy)).sub ((C.fc l).measurable.comp hv)
  refine measurable_from_prod_countable_right fun n => ?_
  suffices ∀ (y : (ℕ → ℝ × σ) → ℝ), Measurable y → ∀ (w : (ℕ → ℝ × σ) → ℕ → ℝ × σ),
      Measurable w → ∀ l, Measurable (fun p => costY T k x b d (threadY s (y p) l (n,w p))) from
    this _ measurable_const _ measurable_id i
  induction n with
  | zero =>
    intro y hy w hw l
    simp_rw [thread_zero]
    exact seg measurable_const hy _
  | succ n ih =>
    intro y hy w hw l
    simp_rw [thread_succ, (C.seg_good _ _ _).cost_add (C.thread_good _ _ _ _)]
    have hv := ((measurable_pi_apply 0).comp hw)
    refine (seg hv.fst hy l).add (measurable_select hv.snd
      (fun j p => costY T k x b d (threadY s (w p 0).1 j (n, fun m => w p (m+1)))) ?_)
    exact fun j => ih _ hv.fst _ (Measurable.of_eval fun m => (measurable_pi_apply _).comp hw) j

omit C in
lemma thread_nn (S : Sys T b a) (hs : 0 ≤ s) (hr : r ∈ Icc s T) (i : σ)
    (w : SwitchWord σ) : 0 ≤ threadW T b a s r i w := by
  rcases w with ⟨n,w⟩
  unfold threadW
  simp only
  induction n generalizing w r i with
  | zero => rw [edgeWeight]; exact (Real.exp_pos _).le
  | succ n ih =>
    rw [edgeWeight]
    split
    · next h =>
        have hv : (w 0).1 ∈ Icc s T := ⟨h.1.le,h.2.1.le.trans hr.2⟩
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (scale_pos S.hT σ).le (S.an _ ⟨hs.trans hv.1,hv.2⟩ _ _ h.2.2)))
          (ih hv _ _)
    · exact le_rfl

set_option maxHeartbeats 800000 in
omit C in
lemma threadW_meas (S : Sys T b a) (hs : 0 ≤ s) (hr : r ∈ Icc s T) (i : σ) :
    Measurable (threadW T b a s r i) := by
  let X := ℕ → ℝ × σ
  let clip := fun t : ℝ => max s (min T t)
  have hc : Continuous clip := by unfold clip; fun_prop
  have hm : ∀ t, clip t ∈ Icc s T :=
    fun t => ⟨le_max_left _ _,max_le (hr.1.trans hr.2) (min_le_left _ _)⟩
  refine measurable_from_prod_countable_right fun n => ?_
  suffices ∀ (y : X → ℝ), Measurable y → (∀ p, y p ∈ Icc s T) →
      ∀ (w : X → ℕ → ℝ × σ), Measurable w → ∀ l,
        Measurable (fun p => edgeWeight b a (wordScale T σ) s n (w p) (y p) l) from
    this _ measurable_const (fun _ => hr) _ measurable_id i
  induction n with
  | zero =>
    intro y hy hy' w hw l
    simp_rw [edgeWeight]
    have he := fun p => base_nsw S l hs (hy' p)
    simp_rw [he]
    exact (measurable_const.sub ((base_pc S l).measurable.comp hy)).exp
  | succ n ih =>
    intro y hy hy' w hw l
    have hm0 := (measurable_pi_apply 0).comp hw
    let v := fun p => (w p 0).1
    have hv : Measurable v := hm0.fst
    have ht : Measurable (fun p m => w p (m+1)) :=
      Measurable.of_eval fun m => (measurable_pi_apply _).comp hw
    simp only [edgeWeight]
    refine measurable_select hm0.snd (fun j p => if s < v p ∧ v p < y p ∧ l ≠ j then
      noSwitchWeight b a 0 l (v p) (y p) * (wordScale T σ * a (v p) l j) *
        edgeWeight b a (wordScale T σ) s n (fun m => w p (m+1)) (v p) j else 0) ?_
    intro j
    by_cases hne : l = j
    · simp [hne,measurable_const]
    have ha := ((S.ac l j hne).comp_continuous hc
      (fun t => ⟨hs.trans (hm t).1,(hm t).2⟩)).measurable.comp hv
    have hh := (((base_pc S l).measurable.comp hv).sub ((base_pc S l).measurable.comp hy)).exp
    have hw' := ih _ (hc.measurable.comp hv) (fun p => hm (v p)) _ ht j
    classical
    have hmeas : Measurable (fun p => if s < v p ∧ v p < y p then
        Real.exp (basePrim T b a l (v p) - basePrim T b a l (y p)) *
          (wordScale T σ * a (clip (v p)) l j) *
          edgeWeight b a (wordScale T σ) s n (fun m => w p (m+1)) (clip (v p)) j else 0) :=
      Measurable.ite ((measurableSet_lt (measurable_const (a := s)) hv).inter
      (measurableSet_lt hv hy)) ((hh.mul ((measurable_const (a := wordScale T σ)).mul ha)).mul hw') (measurable_const (a := (0:ℝ)))
    convert hmeas using 1
    funext p
    simp only [Pi.mul_apply,Pi.sub_apply,mem_inter_iff,mem_setOf_eq,Function.comp_apply,hne,ne_eq,not_false_eq_true,and_true]
    split
    · next h =>
        have he : clip (v p) = v p := by
          unfold clip; rw [ min_eq_right (h.2.le.trans (hy' p).2),max_eq_right h.1.le]
        rw [he,base_nsw S l (hs.trans h.1.le) ⟨h.2.le,(hy' p).2⟩]
    · rfl


def threadTest (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ)
    (s r : ℝ) (i : σ) (w : SwitchWord σ) :=
  Real.exp (-costY T k x b d (threadY s r i w))

lemma Charges.thread_avg (hs : 0 ≤ s) (hr : r ∈ Icc s T) (o i : σ) {F : ℝ → σ → ℝ}
    (hf : PathEdge T b a k x d s F) (hp : ∀ v ∈ Icc s T, ∀ l, 0 ≤ F v l) :
    (∫⁻ w, ENNReal.ofReal (threadW T b a s r i w * threadTest T k x b d s r i w *
      F s (lowerState i w)) ∂wordBase T o) = ENNReal.ofReal (F r i) := by
  let W := fun t l w => threadW T b a s t l w * threadTest T k x b d s t l w * F s (lowerState l w)
  refine word_avg (W := W) C.S C.hold hs o hf.1 hp (C.global_edge hs hf) ?_ ?_ ?_ hr i
  · intro t ht l
    exact ((threadW_meas C.S hs ht l).mul (C.thread_meas s t l).neg.exp).mul
      ((measurable_of_countable (F s)).comp (lower_meas l))
  · intro t ht l
    simp only [W,threadW,edgeWeight,threadTest,thread_zero,lowerState,ite_true,
      C.hold_eq l hs ht]
  · intro t ht l v j w
    rcases w with ⟨n,w⟩
    unfold W threadTest
    rw [lower_push]
    simp only [threadW,pushSwitch,edgeWeight,thread_succ,Nat.add_eq_zero_iff,
      Nat.succ_ne_zero,and_false,ite_false,ite_true,Nat.add_sub_cancel]
    split
    · next h =>
        rw [(C.seg_good _ _ _).cost_add (C.thread_good _ _ _ _),neg_add,Real.exp_add,
          C.hold_eq l (hs.trans h.1.le) ⟨h.2.1.le,ht.2⟩]
        ring
    · ring

end EdgeMeas

open scoped ENNReal
open Topology
section TreeMeas

variable {T s r : ℝ} {k : ℕ} {x : ℕ → ℝ} {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ}
  {d : ℕ → ℝ → σ → ℝ}

def treeTest (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (b : ℝ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ)
    (t : LostLineages.Tree σ) (r : ℝ) (i : σ) (p : SurvivorPaths σ) :=
  Real.exp (-costY T k x b d (occupation t r i p))

def subP (h : Bool) (p : SurvivorPaths σ) : SurvivorPaths σ := fun v => p (h::v)

lemma subP_meas (h : Bool) : Measurable (subP (σ := σ) h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

variable (C : Charges T b a k x d)
include C

lemma Charges.occ_good (t : LostLineages.Tree σ) (r : ℝ) (i : σ) (p : SurvivorPaths σ) :
    GoodY T k x b d (occupation t r i p) := by
  induction t generalizing r i p with
  | tip j => exact C.thread_good 0 r i (p [])
  | node u l q ihl ihq =>
    let h := lowerState i (p [])
    exact ((C.thread_good u r i (p [])).add (ihl u h (subP false p))).add (ihq u h (subP true p))

lemma Charges.test_node (u : ℝ) (l q : LostLineages.Tree σ) (r : ℝ) (i : σ) (p : SurvivorPaths σ) :
    treeTest T k x b d (.node u l q) r i p =
      threadTest T k x b d u r i (p []) *
      treeTest T k x b d l u (lowerState i (p [])) (subP false p) *
      treeTest T k x b d q u (lowerState i (p [])) (subP true p) := by
  let h := lowerState i (p [])
  have hl := C.occ_good l u h (subP false p)
  have hq := C.occ_good q u h (subP true p)
  have he := C.thread_good u r i (p [])
  change Real.exp (-costY T k x b d (threadY u r i (p []) +
    occupation l u h (subP false p) + occupation q u h (subP true p))) = _
  rw [(he.add hl).cost_add hq,he.cost_add hl,neg_add,Real.exp_add,neg_add,Real.exp_add]
  rfl


lemma Charges.tree_meas (t : LostLineages.Tree σ) (ht : t.Dated) (hr : r ∈ Icc t.age T) (i : σ) :
    Measurable (pathWeight T b a t r i) ∧ (∀ p, 0 ≤ pathWeight T b a t r i p) ∧
      Measurable (treeTest T k x b d t r i) := by
  have root : Measurable (fun p : SurvivorPaths σ => p []) := measurable_pi_apply _
  induction t generalizing r i with
  | tip j =>
    have sel := (measurable_of_countable (fun l : σ => if l = j then (1 : ℝ) else 0)).comp
      ((lower_meas i).comp root)
    refine ⟨((threadW_meas C.S le_rfl hr i).comp root).mul sel,fun p => ?_,
      ((C.thread_meas 0 r i).neg.exp.comp root)⟩
    rw [pathWeight]
    exact mul_nonneg (thread_nn C.S le_rfl hr i (p [])) (by split <;> simp)
  | node u l q ihl ihq =>
    have hu : 0 ≤ u := Tree.age_nonneg _ ht
    have huT : u ≤ T := hr.1.trans hr.2
    have L := ihl ht.2.2.1 (r := u) ⟨ht.1.le,huT⟩
    have R := ihq ht.2.2.2 (r := u) ⟨ht.2.1.le,huT⟩
    have hh := (lower_meas i).comp root
    refine ⟨?_,fun p => ?_,?_⟩
    · exact ((((threadW_meas C.S hu hr i).comp root).mul
        ((measurable_of_countable (b u)).comp hh)).mul
        (measurable_select hh (fun h p => pathWeight T b a l u h (subP false p))
          fun h => (L h).1.comp (subP_meas false))).mul
        (measurable_select hh (fun h p => pathWeight T b a q u h (subP true p))
          fun h => (R h).1.comp (subP_meas true))
    · let h := lowerState i (p [])
      rw [pathWeight]
      exact mul_nonneg (mul_nonneg (mul_nonneg (thread_nn C.S hu hr i (p []))
        (C.S.bp u ⟨hu,huT⟩ h).le) ((L h).2.1 (subP false p))) ((R h).2.1 (subP true p))
    · rw [show treeTest T k x b d (.node u l q) r i = _ from funext (C.test_node u l q r i)]
      exact (((C.thread_meas u r i).neg.exp.comp root).mul
        (measurable_select hh (fun h p => treeTest T k x b d l u h (subP false p))
          fun h => (L h).2.2.comp (subP_meas false))).mul
        (measurable_select hh (fun h p => treeTest T k x b d q u h (subP true p))
          fun h => (R h).2.2.comp (subP_meas true))

end TreeMeas


section TreeAverage
open scoped ENNReal
open Topology

variable {T s r : ℝ} {k : ℕ} {x : ℕ → ℝ} {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ}
  {d : ℕ → ℝ → σ → ℝ}

def tilted (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (k : ℕ)
    (x : ℕ → ℝ) (d : ℕ → ℝ → σ → ℝ) (t : LostLineages.Tree σ) (r : ℝ) (i : σ)
    (p : SurvivorPaths σ) :=
  ENNReal.ofReal (pathWeight T b a t r i p * treeTest T k x b d t r i p)

variable (C : Charges T b a k x d)
include C

lemma Charges.t_meas {t : LostLineages.Tree σ} (ht : t.Dated) (hr : r ∈ Icc t.age T) (i : σ) :
    Measurable (tilted T b a k x d t r i) := by
  obtain ⟨hm,_,hn⟩ := C.tree_meas _ ht hr i
  exact (hm.mul hn).ennreal_ofReal

set_option maxHeartbeats 800000 in
lemma Charges.fork {l q : LostLineages.Tree σ} (ht : (LostLineages.Tree.node s l q).Dated)
    (hr : r ∈ Icc s T) (i : σ) (w : SwitchWord σ) (p : SurvivorPaths σ × SurvivorPaths σ) :
    tilted T b a k x d (.node s l q) r i (forkPaths (w,p)) =
      ENNReal.ofReal (threadW T b a s r i w * threadTest T k x b d s r i w * b s (lowerState i w)) *
        (tilted T b a k x d l s (lowerState i w) p.1 *
          tilted T b a k x d q s (lowerState i w) p.2) := by
  have hs : 0 ≤ s := Tree.age_nonneg _ ht
  have hsT := hr.1.trans hr.2
  let h := lowerState i w
  have hn := mul_nonneg (mul_nonneg (thread_nn C.S hs hr i w)
    (show 0 ≤ threadTest T k x b d s r i w from (Real.exp_pos _).le)) (C.S.bp s ⟨hs,hsT⟩ h).le
  have hl := mul_nonneg ((C.tree_meas l ht.2.2.1 (r := s) ⟨ht.1.le,hsT⟩ h).2.1 p.1)
    (show 0 ≤ treeTest T k x b d l s h p.1 from (Real.exp_pos _).le)
  unfold tilted
  rw [← ENNReal.ofReal_mul hl,← ENNReal.ofReal_mul hn,C.test_node,pathWeight]
  change ENNReal.ofReal (threadW T b a s r i w * b s h *
    pathWeight T b a l s h p.1 * pathWeight T b a q s h p.2 *
    (threadTest T k x b d s r i w * treeTest T k x b d l s h p.1 * treeTest T k x b d q s h p.2)) = _
  congr 1
  unfold h
  ring

set_option maxHeartbeats 1000000 in
lemma Charges.avg (o : σ)
    (pos : ∀ (t : LostLineages.Tree σ), t.Dated → t.age < T → ∀ F,
      TreeRule b (PathEdge T b a k x d) t F → ∀ u ∈ Icc t.age T, ∀ i, 0 ≤ F u i)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {F : ℝ → σ → ℝ} (hf : TreeRule b (PathEdge T b a k x d) t F)
    (hr : r ∈ Icc t.age T) (i : σ) :
    (∫⁻ p, tilted T b a k x d t r i p ∂treeBase T o t) = ENNReal.ofReal (F r i) := by
  haveI := base_sf T o
  induction t generalizing F r i with
  | tip j =>
    have hm : Measurable (fun w : SwitchWord σ => fun _ : List Bool => w) :=
      Measurable.of_eval fun _ => measurable_id
    rw [treeBase,lintegral_map (C.t_meas ht hr i) hm,
      ← C.thread_avg le_rfl hr o i hf.2 (pos _ ht hage _ hf)]
    refine lintegral_congr fun w => ?_
    change ENNReal.ofReal (threadW T b a 0 r i w * (if lowerState i w = j then 1 else 0) *
      threadTest T k x b d 0 r i w) = _
    rw [hf.1]
    ring_nf
  | node u l q ihl ihq =>
    have hu : 0 ≤ u := Tree.age_nonneg _ ht
    have huT : u < T := hage
    have hp := pos _ ht hage _ hf
    obtain ⟨⟨L,R,hL,hR,he⟩,hw⟩ := hf
    haveI := tree_sf T o l
    haveI := tree_sf T o q
    have hm := C.t_meas ht hr i
    have hm' : Measurable (fun z => tilted T b a k x d (.node u l q) r i (forkPaths z)) :=
      hm.comp fork_meas
    rw [treeBase,lintegral_map hm fork_meas,lintegral_prod _ hm'.aemeasurable,
      ← C.thread_avg hu hr o i hw hp]
    refine lintegral_congr fun w => ?_
    let j := lowerState i w
    have hl : u ∈ Icc l.age T := ⟨ht.1.le,huT.le⟩
    have hq : u ∈ Icc q.age T := ⟨ht.2.1.le,huT.le⟩
    simp_rw [C.fork ht hr i w]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_mul (C.t_meas ht.2.2.1 hl j).aemeasurable
        (C.t_meas ht.2.2.2 hq j).aemeasurable,
      ihl ht.2.2.1 (ht.1.trans huT) hL hl j,
      ihq ht.2.2.2 (ht.2.1.trans huT) hR hq j]
    have hn := mul_nonneg (mul_nonneg (thread_nn C.S hu hr i w)
      (show 0 ≤ threadTest T k x b d u r i w from (Real.exp_pos _).le))
        (C.S.bp u ⟨hu,huT.le⟩ j).le
    rw [← ENNReal.ofReal_mul (pos _ ht.2.2.1 (ht.1.trans huT) _ hL u hl j),
      ← ENNReal.ofReal_mul hn,he]
    congr 1
    unfold j
    ring


end TreeAverage

section PathProb
open scoped ENNReal

variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ}
  {P : ℕ → ℝ → σ → ℝ} {z : ℕ → σ → ℝ}

lemma OSet.charges (O : OSet T M E k x z P) :
    Charges T (seenSplit M E) (seenSwitch M E) k x (dOf E P) :=
  ⟨sys_seen O.hT O.hM O.hE,O.hx,fun _ hj => d_cont O hj (Subset.refl _),
    fun _ hj u hu i => div_nonneg (sub_nonneg.mpr (O.hPb _ hj u hu i).2)
      (O.surv u (O.sub hj hu) i).le⟩

lemma OSet.avg (O : OSet T M E k x z P) (o : σ)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {F : ℝ → σ → ℝ} (hf : TreeRule M.lam (WeightedEdge T M k x P) t F) :
    (∫⁻ p, tilted T (seenSplit M E) (seenSwitch M E) k x (dOf E P) t T o p ∂treeBase T o t) =
      ENNReal.ofReal (F T o / (1 - E T o)) := by
  refine O.charges.avg o ?_ ht hage (path_tree O t ht hage F hf) ⟨hage.le,le_rfl⟩ o
  intro q hq ha G hg u hu i
  obtain ⟨R,_,hn,_,_,huniq⟩ := wtree O q hq ha
  have he : G u i * (1 - E u i) = R u i := congrFun (huniq _ (path_back O q G hg) u hu) i
  have hp := O.surv u ⟨(Tree.age_nonneg q hq).trans hu.1,hu.2⟩ i
  exact nonneg_of_mul_nonneg_left (he.symm ▸ hn u hu i) hp

lemma unweighted_avg (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) (o : σ)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T) :
    let W := pathWeight T (seenSplit M E) (seenSwitch M E) t T o
    Measurable W ∧ (∀ p, 0 ≤ W p) ∧
    (∫⁻ p, ENNReal.ofReal (W p) ∂treeBase T o t) =
      ENNReal.ofReal (plain T M (fun _ => 1) E t T o / (1 - E T o)) := by
  have hx : CensusDates T 0 (fun _ => 0) := ⟨rfl,fun j hj => by omega,hT⟩
  let S : Schedule T M E 0 (fun _ => 0) := ⟨hT,hM,hE,hx⟩
  have hp : WeightedEmpty T M 0 (fun _ => 0) (fun _ _ => 1) (fun _ => E) := by
    refine ⟨funext hE.today, fun _ _ _ => (one_mul _).symm, ?_⟩
    intro j hj u hu i
    obtain ⟨ha,_,hb⟩ := cd_range hx j hj
    have sub := Icc_subset_Icc ha hb
    exact (hE.ode u (sub hu) i).mono sub
  let O : OSet T M E 0 (fun _ => 0) (fun _ _ => 1) (fun _ => E) :=
    ⟨hT,hM,hE,hx,hp,fun j hj u hu i => ⟨(ext_bounds hT.le hM hE u (by
      obtain ⟨ha,_,hb⟩ := cd_range hx j hj
      exact Icc_subset_Icc ha hb hu) i).1,le_rfl⟩⟩
  obtain ⟨hm,hn,_⟩ := O.charges.tree_meas _ ht (r := T) ⟨hage.le,le_rfl⟩ o
  refine ⟨hm,hn,?_⟩
  obtain ⟨G,hG,_⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) t ht hage
  have h : SampleLike T M (fun _ => 1) E t (plain T M (fun _ => 1) E t) :=
    Classical.epsilon_spec ⟨G,hG⟩
  simpa [tilted,treeTest,costY,rateY,dOf] using O.avg o ht hage (S.ones h)


lemma real_lint {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {y : ℝ}
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p) (hy : 0 ≤ y)
    (he : (∫⁻ p, ENNReal.ofReal (f p) ∂μ) = ENNReal.ofReal y) :
    Integrable f μ ∧ (∫ p, f p ∂μ) = y := by
  have h : 0 ≤ᵐ[μ] f := Eventually.of_forall hn
  refine ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr ?_⟩,?_⟩
  · rw [he]; exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae h hm.aestronglyMeasurable,he,ENNReal.toReal_ofReal hy]

lemma norm_lint {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {y : ℝ}
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p) (hy : 0 < y)
    (he : (∫⁻ p, ENNReal.ofReal (f p) ∂μ) = ENNReal.ofReal y) :
    let ν := μ.withDensity (fun p => ENNReal.ofReal (f p / y))
    IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, 0 < f p) ∧
    ∀ g : X → ℝ, Measurable g → (∀ p, 0 ≤ g p) → ∀ z, 0 ≤ z →
      (∫⁻ p, ENNReal.ofReal (f p * g p) ∂μ) = ENNReal.ofReal z →
      Integrable g ν ∧ (∫ p, g p ∂ν) = z / y := by
  have hd := (hm.div_const y).ennreal_ofReal
  have hd' : (fun p => ENNReal.ofReal (f p / y)) =
      fun p => ENNReal.ofReal y⁻¹ * ENNReal.ofReal (f p) := by
    funext p
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
  refine ⟨⟨?_⟩, (ae_withDensity_iff hd).mpr (Eventually.of_forall fun p hp => ?_), ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hd',
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,he,← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hy.ne',ENNReal.ofReal_one]
  · exact lt_of_le_of_ne (hn p) (fun h => hp (by simp [← h]))
  · intro g hg hgn z hz hgz
    refine real_lint hg hgn (div_nonneg hz hy.le) ?_
    rw [lintegral_withDensity_eq_lintegral_mul μ hd hg.ennreal_ofReal,
      div_eq_inv_mul,ENNReal.ofReal_mul (by positivity),← hgz,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hd']
    exact lintegral_congr fun p => by
      simp only [Pi.mul_apply,ENNReal.ofReal_mul (hn p),mul_assoc]


lemma test_eq {t : LostLineages.Tree σ} {o : σ} {d : ℕ → ℝ → σ → ℝ}
    (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    (ht : t.Dated) (hage : t.age < T) (hx : CensusDates T k x)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t) (hz : CensusWeights k z)
    (hd : CensusJumps T M E k x z d) (hp : WeightedEmpty T M k x z P) :
    pathTest T o (seenSplit M E) t k x d = treeTest T k x (seenSplit M E) (dOf E P) t T o := by
  obtain ⟨d',_,_,he,hu,_⟩ := census_paths hT o M hM E hE t ht hage k x hx ha z hz P hp
  funext p
  unfold pathTest treeTest costY rateY
  congr 2
  refine Finset.sum_congr rfl fun j hj => intervalIntegral.integral_congr fun v hv => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [uIcc_of_le (cd_range hx j hj').2.1.le] at hv
  have eq : d j v = dOf E P j v := (hu d hd j hj' v hv).trans (funext fun i => (he j hj' v hv i).2)
  rw [eq]

end PathProb

/-- U. The survivor-path measure is a probability with normalizer equal to the ordinary
conditional tree density. The same measure gives the exponential expectation for every
finite census schedule and every choice of weights. -/
theorem census_path_measure {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T) :
    let b := seenSplit M E
    let a := seenSwitch M E
    let μ := treeBase T o t
    let W := pathWeight T b a t T o
    let ν := survivorMeasure T o b a t
    Integrable W μ ∧ (∀ p, 0 ≤ W p) ∧
      0 < (∫ p, W p ∂μ) ∧
      (∫ p, W p ∂μ) = plain T M (fun _ => 1) E t T o / (1 - E T o) ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, 0 < W p) ∧
      ∀ (k : ℕ) (x : ℕ → ℝ), CensusDates T k x →
        (∀ j ∈ Finset.Icc 1 k, Away (x j) t) →
        ∀ z, CensusWeights k z → ∀ d, CensusJumps T M E k x z d →
          Integrable (pathTest T o b t k x d) ν ∧
          jointPGF T o M E t k x z = ∫ p, pathTest T o b t k x d p ∂ν := by
  obtain ⟨hm,hn,he⟩ := unweighted_avg hT hM hE o ht hage
  have hs := sub_pos.mpr (ext_bounds hT.le hM hE T ⟨hT.le,le_rfl⟩ o).2
  have hp := (plain_data hT hM hE ht hage).2 o
  have hpos := div_pos hp hs
  obtain ⟨hi,heq⟩ := real_lint hm hn hpos.le he
  obtain ⟨hprob,hae,havg⟩ := norm_lint hm hn hpos he
  refine ⟨hi,hn,heq.symm ▸ hpos,heq,?_⟩
  unfold survivorMeasure
  dsimp only
  rw [heq]
  refine ⟨hprob,hae,?_⟩
  intro k x hx ha z hz d hd
  obtain ⟨P,hP,hb,_⟩ := weighted_empty_exists hT M hM E hE k x hx z hz
  let O : OSet T M E k x z P := ⟨hT,hM,hE,hx,hP,hb⟩
  let S : Schedule T M E k x := ⟨hT,hM,hE,hx⟩
  obtain ⟨F,hF,hfn,_⟩ := wtree O t ht hage
  have hr : T ∈ Icc t.age T := ⟨hage.le,le_rfl⟩
  rw [test_eq hT hM hE ht hage hx ha hz hd hP]
  have hmeas := (O.charges.tree_meas _ ht hr o).2.2
  obtain ⟨hint,heval⟩ := havg _ hmeas (fun _ => (Real.exp_pos _).le) _
    (div_nonneg (hfn T hr o) hs.le) (O.avg o ht hage hF)
  refine ⟨hint,?_⟩
  rw [S.eval o ht hage hz hP hF,heval]
  field_simp

end PathMeasures

/-- V. Given founder extinction of positive probability, one unique joint count mass
has the raw extinction-conditioned generating function for every census weight array. -/
theorem extinct_mass_exists {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (he : 0 < E T o)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x) :
    ∃! p : (Fin k × σ → ℕ) → ℝ,
      (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
      ∀ z : ℕ → σ → ℝ, CensusWeights k z →
        ∀ P, WeightedEmpty T M k x z P →
          HasSum (fun n : Fin k × σ → ℕ =>
            p n * ∏ a : Fin k × σ, (z (a.1.val + 1) a.2) ^ (n a))
            (P k T o / E T o) := by
  let S : Schedule T M E k x := ⟨hT,hM,hE,hx⟩
  have hm : T ∈ Icc (x k) (intervalEnd T k x k) := by rw [iend_k]; exact ⟨hx.2.2.le,le_rfl⟩
  let f := fun z : Fin k × σ → ℝ => pulseSol T M x z k T o / E T o
  have hf : Approx f := by
    simpa only [f,div_eq_inv_mul] using
      approx_smul _ (inv_nonneg.mpr he.le) _ (S.p_approx k le_rfl T hm o)
  have h1 : f (fun _ => 1) = 1 := by
    unfold f
    rw [← S.p_one k le_rfl T hm, div_self he.ne']
  obtain ⟨p,⟨hp,hp1,hpz⟩,hu⟩ := approx_exists_unique f hf h1
  refine ⟨p, ⟨hp,hp1,?_⟩, ?_⟩
  · intro z hz P hP
    rw [S.p_eq hz hP k le_rfl T hm]
    exact hpz _ (activeZ_good hz)
  · rintro q ⟨hq,hq1,hqz⟩
    refine hu q ⟨hq,hq1,fun z hz => ?_⟩
    have h := hqz (extendZ z) (extendZ_good hz) _ (S.os hz).hP
    change HasSum (fun n => q n * mono (activeZ k (extendZ z)) n) (f z) at h
    rwa [active_extend] at h

end LostRecords
