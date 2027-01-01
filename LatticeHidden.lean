module
public import Mathlib
public import LatticePaths
@[expose] public section
noncomputable section

namespace LatticeHidden

open Filter MeasureTheory ProbabilityTheory LatticePaths
open scoped Classical NNReal Topology

/-- A deterministic choice of hidden vertices from the entire reward array. -/
abbrev HiddenRule (n : ℕ) := (Vertex n → ℝ) → Finset (Vertex n)

/-- The choice is Borel measurable and respects the budget on every array. -/
def WithinBudget {n : ℕ} (k : ℕ) (S : HiddenRule n) : Prop :=
  Measurable S ∧ ∀ w, (S w).card ≤ k

/-- Winner, score field, hidden mask and masked reward array, in that order. -/
abbrev Disclosure (n : ℕ) :=
  Route n × ℝ × Finset (Vertex n) × (Vertex n → ℝ)

/-- Hidden entries are replaced by zero. The score field is constant zero when omitted. -/
def readout {n : ℕ} (showScore : Bool) (S : HiddenRule n)
    (w : Vertex n → ℝ) : Disclosure n :=
  (winner w, if showScore then score w (winner w) else 0,
    S w, fun v => if v ∈ S w then 0 else w v)

/-- A finite cost multiset encoded by its counts on all rational open intervals. -/
abbrev CostList := (ℚ × ℚ) → ℝ

/-- Contribution of one occurrence to an interval count in the closed window. -/
def windowAtom (K : ℝ≥0) (a : ℚ × ℚ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (0 : ℝ) (K : ℝ) ∩ Set.Ioo (a.1 : ℝ) (a.2 : ℝ) then 1 else 0

/-- One occurrence per complete path, at its scaled loss from the first maximizer. -/
def gridCosts {n : ℕ} (K : ℝ≥0) (w : Vertex n → ℝ) : CostList :=
  fun a => ∑ p ∈ paths n,
    windowAtom K a ((n : ℝ) * (score w (winner w) - score w p))

/-- One occurrence per index subset, including the empty subset, under windowLaw. -/
def poissonCosts (K : ℝ≥0) (z : ℕ × (ℕ → unitInterval)) : CostList :=
  fun a => ∑ s ∈ (Finset.range z.1).powerset,
    windowAtom K a (∑ i ∈ s, (K : ℝ) * (z.2 i).val)

/-- The limiting probability law of the cost multiset in the window. -/
def targetLaw (K : ℝ≥0) : Measure CostList :=
  (windowLaw K).toMeasure.map (poissonCosts K)

/-- Event-supremum total variation between the joint law and the independent product. -/
def tvGap {n : ℕ} (showScore : Bool) (K : ℝ≥0) (S : HiddenRule n) : ℝ :=
  let μ := (weightLaw n).toMeasure
  let T := readout showScore S
  let joint := μ.map (fun w => (T w, gridCosts K w))
  let independent := (μ.map T).prod (targetLaw K)
  ⨆ A : {s : Set (Disclosure n × CostList) // MeasurableSet s},
    |joint.real A.1 - independent.real A.1|

open LatticePaths.Spectrum Set
variable {n k : ℕ} {K : ℝ≥0}

/-! ### Measurable observations and event integrals -/
lemma atomMeas (K : ℝ≥0) (a : ℚ × ℚ) : Measurable (windowAtom K a) :=
  Measurable.ite (measurableSet_Icc.inter measurableSet_Ioo) measurable_const measurable_const

lemma gridMeas (K : ℝ≥0) (n : ℕ) : Measurable (gridCosts (n := n) K) := by
  have hm : Measurable (fun w : Vertex n → ℝ => score w (winner w)) :=
    by_cases_meas winner winner_fiber score score_meas
  refine Measurable.of_eval fun i => Finset.measurable_fun_sum _ fun q _ => ?_
  exact (atomMeas K i).comp (measurable_const.mul (hm.sub (score_meas q)))

lemma poissonMeas (K : ℝ≥0) : Measurable (poissonCosts K) := by
  refine by_cases_meas Prod.fst (fun k => measurableSet_eq_fun measurable_fst measurable_const)
    (fun p k => poissonCosts K (k,p.2)) fun k => ?_
  refine Measurable.of_eval fun i => ?_
  simp only [poissonCosts]
  refine Finset.measurable_fun_sum _ fun s _ => ?_
  exact (atomMeas K i).comp (by fun_prop :
    Measurable (fun p : ℕ × Stream => ∑ j ∈ s, (K:ℝ) * (p.2 j).val))

lemma readMeas (b : Bool) {S : HiddenRule n} (h : Measurable S) :
    Measurable (readout b S) := by
  refine Measurable.prodMk (by_cases_meas winner winner_fiber (fun _ p => p)
    (fun _ => measurable_const)) (Measurable.prodMk ?_ (h.prodMk ?_))
  · cases b
    · exact measurable_const
    · exact by_cases_meas winner winner_fiber score score_meas
  · refine Measurable.of_eval fun i => Measurable.ite ?_ measurable_const (measurable_pi_apply i)
    exact (measurableSet_mem_finset i).preimage h

abbrev Event (n : ℕ) := {s : Set (Disclosure n × CostList) // MeasurableSet s}
instance : Nonempty (Event n) := ⟨⟨∅,MeasurableSet.empty⟩⟩

def test (E : Event n) := E.val.indicator (1 : Disclosure n × CostList → ℝ)
lemma testMeas (E : Event n) : Measurable (test E) := measurable_const.indicator E.property
lemma testB (E : Event n) (x) : test E x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ E.val <;> simp [test,h]

def diff (b : Bool) (K : ℝ≥0) (S : HiddenRule n) (E : Event n) :=
  (∫ w, test E (readout b S w, gridCosts K w) ∂prob n) -
    ∫ w, ∫ z, test E (readout b S w, poissonCosts K z) ∂(windowLaw K).toMeasure ∂prob n

lemma tv_eq (b : Bool) (K : ℝ≥0) {S : HiddenRule n} (h : Measurable S) :
    tvGap b K S = ⨆ E : Event n, |diff b K S E| := by
  unfold tvGap
  apply iSup_congr
  intro E
  have hm := (readMeas b h).prodMap (poissonMeas K)
  have hi := int01 (μ := (prob n).prod (windowLaw K).toMeasure)
    ((testMeas E).comp hm) (fun _ => testB E _)
  unfold diff targetLaw
  rw [Measure.map_prod_map _ _ (readMeas b h) (poissonMeas K),
    ← TestData.indicator_map _ ((readMeas b h).prodMk (gridMeas K n)) E.property,
    ← TestData.indicator_map _ hm E.property]
  exact congrArg (fun x => |(∫ w, test E (readout b S w, gridCosts K w) ∂prob n) - x|)
    (integral_prod _ hi)

lemma diff_bdd (b : Bool) (K : ℝ≥0) {S : HiddenRule n} (h : Measurable S) :
    BddAbove (range (fun E => |diff b K S E|)) := by
  refine ⟨1, forall_mem_range.mpr fun E => ?_⟩
  have ha := avg01 (μ := prob n)
    ((testMeas E).comp ((readMeas b h).prodMk (gridMeas K n))) (fun _ => testB E _)
  have hm := (testMeas E).comp ((readMeas b h).prodMap (poissonMeas K))
  have hb := avg01 (μ := (prob n).prod (windowLaw K).toMeasure) hm (fun _ => testB E _)
  rw [integral_prod _ (int01 hm (fun _ => testB E _))] at hb
  unfold diff
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩

/-! ### A measurable witness to the dimension obstruction -/
abbrev Ix (k : ℕ) := Fin (k+1)
def losses (p : Route n) (q : Ix k → Route n) (v : Vertex n → ℝ) (i : Ix k) :=
  (n:ℝ) * (score v p - score v (q i))

def hiddenMap (p : Route n) (q : Ix k → Route n) (s : Finset (Vertex n)) :
    (s → ℝ) →ₗ[ℝ] (Ix k → ℝ) where
  toFun z := losses p q (fun i => if h : i ∈ s then z ⟨i,h⟩ else 0)
  map_add' x y := by
    funext i
    simp [losses,score,
      show ∀ j : Vertex n, (if h : j ∈ s then x ⟨j,h⟩ + y ⟨j,h⟩ else 0) =
        (if h : j ∈ s then x ⟨j,h⟩ else 0) + (if h : j ∈ s then y ⟨j,h⟩ else 0)
        from fun j => by split <;> simp, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,losses,score,show ∀ j : Vertex n, (if h : j ∈ s then c * x ⟨j,h⟩ else 0) =
        c * (if h : j ∈ s then x ⟨j,h⟩ else 0) from fun j => by split <;> simp,
        ← Finset.mul_sum]
    ring

lemma missing_dir (p : Route n) (q : Ix k → Route n) {s : Finset (Vertex n)}
    (hs : s.card ≤ k) :
    ∃ j : Ix k, (fun i => if i = j then (1:ℝ) else 0) ∉ (hiddenMap p q s).range := by
  by_contra! h
  have ht : (hiddenMap p q s).range = ⊤ := by
    apply top_unique
    intro x _
    have e : x = ∑ j : Ix k, x j • (fun i => if i = j then (1:ℝ) else 0) := by
      ext i
      simp [Finset.sum_apply]
    rw [e]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h j)
  have hd := (hiddenMap p q s).finrank_range_le
  rw [ht] at hd
  simp [Ix] at hd
  omega

/-- For each tuple of candidate paths the hidden coordinates can vary only in
the range of a linear map. Even allowing all routes gives a finite union. -/
def possible (p : Route n) (s : Finset (Vertex n)) (k : ℕ) :
    Set ((Vertex n → ℝ) × (Ix k → ℝ)) :=
  ⋃ q : Ix k → Route n, {a | a.2 - losses p q a.1 ∈ (hiddenMap p q s).range}

lemma closed_possible (p : Route n) (s : Finset (Vertex n)) (k : ℕ) :
    IsClosed (possible p s k) := by
  apply isClosed_iUnion_of_finite
  intro q
  apply (hiddenMap p q s).range.closed_of_finiteDimensional.preimage
    (f := fun a : (Vertex n → ℝ) × (Ix k → ℝ) => a.2 - losses p q a.1)
  unfold losses score
  fun_prop

def point (K : ℝ≥0) (z : Stream) (i : Ix k) := (K:ℝ) * (z i.val).val

/-- Refreshing a coordinate outside the range leaves at most one possible
uniform value in each section of the affine space. -/
lemma outside (hK : 0 < K) (p : Route n) {s : Finset (Vertex n)} (hs : s.card ≤ k)
    (v : Vertex n → ℝ) : ∀ᵐ z ∂streams, (v, point K z) ∉ possible p s k := by
  simp only [possible,mem_iUnion,not_exists]
  rw [ae_all_iff]
  intro q
  obtain ⟨j,hj⟩ := missing_dir p q hs
  let W := (hiddenMap p q s).range
  let A := {z : Stream | point K z - losses p q v ∈ W}
  have mA : MeasurableSet A := W.closed_of_finiteDimensional.measurableSet.preimage
    (show Measurable (fun z : Stream => point K z - losses p q v) by unfold point; fun_prop)
  have mp : MeasurePreserving (refresh j.val ∘ Prod.swap) (streams.prod volume) streams :=
    (refresh_law _).comp Measure.measurePreserving_swap
  rw [ae_iff]
  simp only [not_not]
  change streams A = 0
  rw [← mp.measure_preimage mA.nullMeasurableSet, Measure.prod_apply (mp.measurable mA)]
  refine (lintegral_congr_ae (g := fun _ => 0) (Eventually.of_forall fun z => ?_)).trans (by simp)
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  by_contra h
  apply hj
  let c := (K:ℝ) * (x.val - y.val)
  have hc : c ≠ 0 := mul_ne_zero (NNReal.coe_pos.mpr hK).ne'
    (sub_ne_zero.mpr (fun e => h (Subtype.ext e)))
  change point K (refresh j.val (x,z)) - losses p q v ∈ W at hx
  change point K (refresh j.val (y,z)) - losses p q v ∈ W at hy
  have H := W.smul_mem c⁻¹ (W.sub_mem hx hy)
  convert H using 1
  funext i
  by_cases e : i = j
  · subst i
    simp [point,refresh,← mul_sub, show (K:ℝ) * (x.val - y.val) = c from rfl,hc]
  · simp [point,refresh,e,show i.val ≠ j.val from fun h => e (Fin.ext h)]

/-- Visible arrays for which an entire rational box misses the feasible tuples.
Taking the interior makes the test open in the array argument. -/
def safeBox (p : Route n) (s : Finset (Vertex n)) (B : Ix k → ℚ × ℚ) :=
  interior {v | ∀ x : Ix k → ℝ, (∀ i, x i ∈ Ioo ((B i).1:ℝ) ((B i).2:ℝ)) →
    (v,x) ∉ possible p s k}

def separate (n k : ℕ) : Event n :=
  ⟨{a | ∃ p : Route n, ∃ s : Finset (Vertex n), ∃ B : Ix k → ℚ × ℚ,
    a.1.1 = p ∧ a.1.2.2.1 = s ∧ a.1.2.2.2 ∈ safeBox p s B ∧
    ∀ i, 0 < a.2 (B i)}, by
    simp only [ofPred_exists,ofPred_and,ofPred_forall]
    refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun s =>
      MeasurableSet.iUnion fun B => MeasurableSet.inter
        (measurableSet_eq_fun (by fun_prop) measurable_const) (MeasurableSet.inter
        (measurableSet_eq_fun (by fun_prop) measurable_const) (MeasurableSet.inter
        (isOpen_interior.measurableSet.preimage (by fun_prop)) (MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (by fun_prop))))⟩

lemma separate_of {r : Disclosure n} {c : CostList} (x : Ix k → ℝ)
    (ho : (r.2.2.2,x) ∉ possible r.1 r.2.2.1 k)
    (hc : ∀ i (a : ℚ × ℚ), x i ∈ Ioo (a.1:ℝ) (a.2:ℝ) → 0 < c a) :
    (r,c) ∈ (separate n k).val := by
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp
    ((closed_possible _ _ _).isOpen_compl.mem_nhds ho)
  choose l hl hl' using fun i => exists_rat_btwn (sub_lt_self (x i) he)
  choose u hu hu' using fun i => exists_rat_btwn (lt_add_of_pos_right (x i) he)
  refine ⟨r.1,r.2.2.1,fun i => (l i,u i),rfl,rfl,?_,fun i => hc i _ ⟨hl' i,hu i⟩⟩
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨ε,he,fun v hv y hy => hsub ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hv,(dist_pi_lt_iff he).mpr fun i => ?_⟩
  rw [Real.dist_eq,abs_lt]
  have h : (l i:ℝ) < y i ∧ y i < (u i:ℝ) := hy i
  constructor <;> linarith [hl i,hu' i]

lemma separate_grid (K : ℝ≥0) (S : HiddenRule n) (b : Bool) (w : Vertex n → ℝ) :
    (readout b S w,gridCosts K w) ∉ (separate n k).val := by
  rintro ⟨p,s,B,rfl,rfl,hv,hc⟩
  have h (i : Ix k) : ∃ q : Route n, (n:ℝ) * (score w (winner w) - score w q) ∈
      Ioo ((B i).1:ℝ) ((B i).2:ℝ) := by
    by_contra! h
    apply (hc i).not_ge
    change gridCosts K w (B i) ≤ 0
    apply Finset.sum_nonpos
    intro q _
    simp [windowAtom,h q]
  choose q hq using h
  apply interior_subset hv (losses (winner w) q w) hq
  refine mem_iUnion.mpr ⟨q,?_⟩
  refine ⟨fun i => w i,?_⟩
  funext i
  have e (p : Route n) : score (fun j => if j ∈ S w then w j else 0) p =
      score w p - score (fun j => if j ∈ S w then 0 else w j) p := by
    unfold score
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : p j ∈ S w <;> simp [hj]
  change (n:ℝ) * (score (fun j => if j ∈ S w then w j else 0) (winner w) -
    score (fun j => if j ∈ S w then w j else 0) (q i)) = _
  rw [e,e]
  simp only [Pi.sub_apply,losses,readout]
  ring

lemma separate_poisson (hK : 0 < K) (r : Disclosure n) (hs : r.2.2.1.card ≤ k) :
    (poissonMeasure (K/2)).real (Ioi k) ≤
      ∫ z, test (separate n k) (r,poissonCosts K z) ∂(windowLaw K).toMeasure := by
  have hm : Measurable (fun z => test (separate n k) (r,poissonCosts K z)) :=
    (testMeas _).comp (measurable_const.prodMk (poissonMeas K))
  have hi := int01 (μ := (poissonMeasure (K/2)).prod streams) hm (fun _ => testB _ _)
  change _ ≤ ∫ z, _ ∂((poissonMeasure (K/2)).prod streams)
  rw [integral_prod _ hi, ← integral_indicator_one measurableSet_Ioi]
  refine integral_mono ((integrable_const _).indicator measurableSet_Ioi) hi.integral_prod_left
    fun q => ?_
  by_cases hq : q ∈ Ioi k
  · rw [indicator_of_mem hq]
    refine le_of_eq (Eq.symm ((integral_congr_ae (g := fun _ => (1:ℝ)) ?_).trans (by simp)))
    filter_upwards [outside hK r.1 hs r.2.2.2] with z hz
    apply indicator_of_mem
    refine separate_of (point K z) hz fun i a ha => ?_
    have hmem : ({i.val} : Finset ℕ) ∈ (Finset.range q).powerset := by
      rw [Finset.mem_powerset,Finset.singleton_subset_iff,Finset.mem_range]
      change k < q at hq
      omega
    unfold poissonCosts
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => ?_) hmem)
    · have hb : point K z i ∈ Icc (0:ℝ) K :=
        ⟨mul_nonneg K.coe_nonneg (z _).property.1,
          mul_le_of_le_one_right K.coe_nonneg (z _).property.2⟩
      rw [Finset.sum_singleton, windowAtom, ite_eq_left ⟨hb,ha⟩]
      exact zero_lt_one
    · unfold windowAtom; split <;> norm_num
  · rw [indicator_of_notMem hq]
    exact integral_nonneg fun _ => (testB _ _).1

variable {u t : ℝ}

/-! ### Concentration of the hit density at shrinking thresholds -/
def dev (n : ℕ) (u : ℝ) := ∫ w, |gapDensity w u - 1/4| ∂prob n

lemma den (hn : 0 < n) (hu : 0 < u) (w : Vertex n → ℝ) :
    gapDensity w u = (hits w u).card / (2*n*u : ℝ) := by
  simp only [gapDensity, hn.ne', not_le.mpr hu, or_self, ite_false]; rfl

def drift (u : ℝ) (f : ℝ → ℝ) (w : Vertex n → ℝ) :=
  gapDensity w u * f (gapDensity w u) - 1/4 * f (gapDensity w u + 1/(2*n*u))

/-- Marking a hit and then forgetting its label gives a size-biased count.
On the fresh side of the recursion the count increases by one. -/
lemma drift_bound (hn : 0 < n) (hu : 0 < u) (hut : u ≤ t) {ε : ℝ} (hd : dev n t < ε)
    (f : ℝ → ℝ) (hf : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Integrable (drift u f) (prob n) ∧
    |∫ w, drift u f w ∂prob n| ≤ 12*t + 2*u/t + ε := by
  let c := 2*(n:ℝ)*u
  have cp : 0 < c := by unfold c; positivity
  let F (i : Step n) (w : Vertex n → ℝ) (_ : ℝ) :=
    f (((((hits w u).erase i).card : ℝ)+1) / c)
  let G (w : Vertex n → ℝ) := f (gapDensity w u + 1/c)
  let H (w : Vertex n → ℝ) := gapDensity w u * f (gapDensity w u)
  have gm : Measurable G := by
    unfold G
    simp_rw [den hn hu]
    exact by_cases_meas (fun w => hits w u) (hits_fiber _)
      (fun _ s => f (s.card / c + 1/c)) (fun _ => measurable_const)
  have gi := int01 (μ := prob n) gm (fun w => hf _)
  have hi : Integrable H (prob n) := by
    unfold H
    simp_rw [den hn hu]
    apply int_bound (c := (2*n:ℝ)/c)
    · exact by_cases_meas (fun w => hits w u) (hits_fiber _)
        (fun _ s => s.card / c * f (s.card / c)) (fun _ => measurable_const)
    intro w
    refine ⟨mul_nonneg (by positivity) (hf _).1,
      (mul_le_of_le_one_right (by positivity) (hf _).2).trans
      (div_le_div_of_nonneg_right ?_ cp.le)⟩
    exact_mod_cast (show (hits w u).card ≤ 2*n by simpa [Step] using Finset.card_le_univ (hits w u))
  have recu : RecStep n u (c * ∫ w, H w ∂prob n) (∫ w, G w ∂prob n) := by
    refine ⟨F,G,?_,fun _ _ _ => hf _,?_,gm,fun _ => hf _,?_,?_,rfl⟩
    · intro i
      exact by_cases_meas (fun a : (Vertex n → ℝ) × ℝ => hits a.1 u)
        (fun s => (hits_fiber _ s).preimage measurable_fst)
        (fun _ s => f ((((s.erase i).card:ℝ)+1)/c)) (fun _ => measurable_const)
    · intro i w y h x
      unfold F
      rw [h.1]
    · intro i w h
      simp [F,G,Finset.erase_eq_of_notMem h,den hn hu,Real.volume_real_Icc,hu.le,add_div,c]
    · rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      change c * H w = _
      unfold H
      rw [← mul_assoc,den hn hu]
      have ec : c * ((hits w u).card / (2*n*u:ℝ)) = (hits w u).card :=
        mul_div_cancel₀ _ cp.ne'
      rw [ec]
      conv_lhs => lhs; rw [hit_count]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ hits w u
      · have e : ((hits w u).erase i).card + 1 = (hits w u).card :=
          Finset.card_erase_add_one h
        simp only [marked,h,ite_true,F,← Nat.cast_add_one,e,c,one_mul]
      simp [marked,h]
  refine ⟨hi.sub (gi.const_mul _),?_⟩
  change |∫ w, H w - 1/4 * G w ∂prob n| ≤ _
  rw [integral_sub hi (gi.const_mul _),integral_const_mul]
  apply le_of_mul_le_mul_left _ cp
  rw [← abs_of_pos cp,← abs_mul,abs_of_pos cp,mul_sub,
    show c * (1/4 * (∫ w, G w ∂prob n)) = (n*u)/2 * (∫ w, G w ∂prob n) by unfold c; ring]
  simpa only [c,mul_assoc] using recu.bound hn hu hut rfl hd

/-- A ramp of width ε approximates the positive part of the centered density
after multiplication by that density. The constant test controls the mean. -/
lemma dev_bound (hn : 0 < n) (hu : 0 < u) (hut : u ≤ t) {ε : ℝ} (he : 0 < ε)
    (hd : dev n t < ε) (hh : 1/(2*(n:ℝ)*u) ≤ ε*ε) :
    dev n u ≤ 3*ε + 3*(12*t + 2*u/t + ε) := by
  let f (x : ℝ) := min 1 (max 0 ((x-1/4)/ε))
  have hf (x) : f x ∈ Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have step (x h : ℝ) (hs : h ≤ ε*ε) : f (x+h) ≤ f x + ε := by
    have a := (div_le_iff₀ he).mpr hs
    unfold f
    rw [← min_add_add_right]
    exact min_le_min (by linarith) (by
      rw [← max_add_add_right]
      apply max_le_max (by linarith)
      linarith [show (x+h-1/4)/ε = (x-1/4)/ε+h/ε by ring])
  obtain ⟨hi,hb⟩ := drift_bound hn hu hut hd f hf
  obtain ⟨hi',hb'⟩ := drift_bound hn hu hut hd (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
  have hi0 : Integrable (fun w => |gapDensity w u - 1/4|) (prob n) := by
    simpa [drift] using hi'.abs
  unfold dev
  refine le_trans (b := ∫ w, 3*ε + 2*drift u f w - drift u (fun _ => 1) w ∂prob n)
    (integral_mono hi0 (((integrable_const _).add (hi.const_mul _)).sub hi') ?_) ?_
  · intro w
    dsimp only [drift]
    generalize gapDensity w u = x
    have a := step x _ hh
    rcases le_total x (1/4) with hx | hx
    · have e : f x = 0 := by
        unfold f
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) he.le),min_eq_right zero_le_one]
      rw [abs_of_nonpos (sub_nonpos.mpr hx),e]
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    by_cases h : x-1/4 ≤ ε
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (hf x).1]
    have e : f x = 1 := min_eq_left (le_max_of_le_right ((one_le_div he).mpr (le_of_not_ge h)))
    rw [e]
    linarith
  rw [integral_sub (f := fun w => 3*ε + 2*drift u f w) ((integrable_const _).add (hi.const_mul _)) hi',
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_const_mul]
  linarith [(abs_le.mp hb).2,(abs_le.mp hb').1]

lemma dev_limit (s : ℕ → ℝ) (hs : ∀ᶠ n in atTop, 0 < s n)
    (hz : Tendsto s atTop (𝓝 0)) (htop : Tendsto (fun n : ℕ => (n:ℝ)*s n) atTop atTop) :
    Tendsto (fun n => dev n (s n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let e := ε/60
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨t,ht,ht',hd⟩ := gaps_law e ep
  have hh : Tendsto (fun n : ℕ => 1/(2*(n:ℝ)*s n)) atTop (𝓝 0) := by
    simp_rw [mul_assoc]
    exact tendsto_const_nhds.div_atTop (htop.const_mul_atTop (by norm_num))
  filter_upwards [eventually_gt_atTop 0,hs,hz.eventually (gt_mem_nhds ht),
    hz.eventually (gt_mem_nhds (mul_pos ep ht)),hd,
    hh.eventually (gt_mem_nhds (mul_pos ep ep))] with n hn hp hut hst hd' hh'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold dev; positivity : 0 ≤ dev n (s n))]
  refine lt_of_le_of_lt (dev_bound hn hp hut.le ep hd' hh'.le) ?_
  rw [mul_div_assoc]
  linarith [(div_lt_iff₀ ht).mpr (show s n < e*t from hst),(lt_min_iff.mp ht').2,
    show e = ε/60 from rfl]

variable {j : Step n} {δ : ℝ} {w y : Vertex n → ℝ} {q : Route n}

/-! ### Hiding the rival vertex at each hit -/
def mask (t : ℝ) : HiddenRule n := fun w =>
  (hits w t).image (fun i => other (winner w) i i.succ)

lemma mask_meas (t : ℝ) : Measurable (mask (n := n) t) :=
  by_cases_meas winner winner_fiber
    (fun w p => (hits w t).image (fun i => other p i i.succ))
    (fun p => by_cases_meas (fun w => hits w t) (hits_fiber _)
      (fun _ s => s.image (fun i => other p i i.succ)) (fun _ => measurable_const))

lemma mask_avoid (t : ℝ) (w : Vertex n → ℝ) (i : Level n) : winner w i ∉ mask t w := by
  intro h
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
  obtain ⟨hp,_,hn⟩ := Finset.mem_filter.mp (other_mem (hit_iff.mp hj).1)
  have ei : i = j.succ := Fin.ext (by rw [← level (winner_mem w) i,← e,level hp])
  exact hn (ei ▸ e)

/-- A nonpositive gap displacement increases just the hidden reward.
Inactivity at the previous level protects paths that depart earlier. -/
def shift (j : Step n) (δ : ℝ) (p : Route n) := bump (other p j j.succ) (-δ)

lemma shift_loss (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (ha : ¬ Active (2*t) j.castSucc w) (hq : q ∈ paths n) :
    let y := w + shift j δ (winner w)
    let L := score y (winner w) - score y q
    (q j.castSucc ≠ winner w j.castSucc → t < L) ∧
    (q j.castSucc = winner w j.castSucc →
      L = loss w q + if q j.succ = winner w j.succ then 0 else δ) := by
  obtain ⟨hp,_,hn⟩ := Finset.mem_filter.mp (other_mem h)
  dsimp only [shift]
  rw [bump_score (winner_mem w) hp,bump_score hq hp,ite_eq_right (Ne.symm hn)]
  constructor
  · intro e
    have H : 2*t < loss w q := lt_of_not_ge fun hl => ha ⟨q,⟨hq,hl⟩,e⟩
    unfold loss at H
    split <;> linarith [hd.1,hd.2]
  · intro e
    unfold loss
    by_cases he : q j.succ = winner w j.succ
    · rw [he,ite_eq_left rfl,ite_eq_right (Ne.symm hn)]; ring
    rw [ite_eq_right he,ite_eq_left (other_eq (winner_mem w) h hq e he)]
    ring

lemma shift_winner (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (ha : ¬ Active (2*t) j.castSucc w) (hg : 0 < gap w j + δ) :
    winner (w + shift j δ (winner w)) = winner w := by
  let y := w + shift j δ (winner w)
  have hL (q : Route n) (hq : q ∈ paths n) :
      loss w q ≤ score y (winner w) - score y q ∨ score y q < score y (winner w) := by
    obtain ⟨ha,hb⟩ := shift_loss h hd ha hq
    by_cases e : q j.castSucc = winner w j.castSucc
    · specialize hb e
      by_cases hn : q j.succ = winner w j.succ
      · rw [ite_eq_left hn, add_zero] at hb
        exact .inl hb.ge
      · rw [ite_eq_right hn] at hb
        exact .inr (sub_pos.mp (hb.symm ▸ lt_of_lt_of_le hg
          (add_le_add_left (has_start hq (mem_starts.mpr ⟨e,hn⟩)) δ)))
    exact .inr (sub_pos.mp (lt_of_le_of_lt (by linarith [hd.1,hd.2]) (ha e)))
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

lemma shift_gap (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (ha : ¬ Active (2*t) j.castSucc w) (hg : 0 < gap w j + δ) :
    gap (w + shift j δ (winner w)) j = gap w j + δ := by
  let y := w + shift j δ (winner w)
  have he : winner y = winner w := shift_winner h hd ha hg
  have h' : (alternatives (winner y) j).Nonempty := by rwa [he]
  have hh (q : Route n) (hq : q ∈ alternatives (winner w) j) :
      loss y q = loss w q + δ := by
    obtain ⟨e,hn⟩ := mem_starts.mp (alt_start hq).1
    unfold loss
    rw [he, (shift_loss h hd ha (Finset.mem_filter.mp hq).1).2 e, ite_eq_right hn]
    rfl
  obtain ⟨_,⟨q,hq,hq'⟩,hqmin⟩ := gap_min h
  obtain ⟨_,⟨r,hr,hr'⟩,hrmin⟩ := gap_min h'
  rw [he] at hr hrmin
  change gap y j = _
  linarith [hh _ hq, hh _ hr, hqmin _ hr, hrmin _ hq]

lemma shift_preserves {k : Step n} (hk : k ≠ j)
    (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hg : 0 < gap w j + δ) (_hu : u ≤ t) (ha : ¬ Active (2*t) j.castSucc w)
    (hq : q ∈ paths n) (hs : starts w q = {k})
    (hc : loss w q ≤ u ∨ loss (w + shift j δ (winner w)) q ≤ u) :
    loss (w + shift j δ (winner w)) q = loss w q := by
  obtain ⟨h₁,h₂⟩ := shift_loss h hd ha hq
  unfold loss at hc ⊢
  rw [shift_winner h hd ha hg] at hc ⊢
  have e : q j.castSucc = winner w j.castSucc := by
    by_contra hn
    have H : 2*t < loss w q := lt_of_not_ge (fun hl => ha ⟨q,⟨hq,hl⟩,hn⟩)
    unfold loss at H
    rcases hc with hc|hc <;> linarith [h₁ hn, hd.1, hd.2, _hu]
  have e' : q j.succ = winner w j.succ := by
    by_contra hn
    have hh : j ∈ starts w q := mem_starts.mpr ⟨e,hn⟩
    rw [hs,Finset.mem_singleton] at hh
    exact hk hh.symm
  rw [h₂ e,ite_eq_left e',add_zero]
  rfl

lemma shift_rest (h : (alternatives (winner w) j).Nonempty) (hd : δ ∈ Icc (-t) t)
    (hg : 0 < gap w j + δ) (hu : u ≤ t) (ha : ¬ Active (2*t) j.castSucc w) :
    let y := w + shift j δ (winner w)
    (hits y u).erase j = (hits w u).erase j ∧
    ∀ k ∈ (hits w u).erase j, gap y k = gap w k := by
  intro y
  have he : winner y = winner w := shift_winner h hd ha hg
  have hs (q : Route n) : starts y q = starts w q := by unfold starts; rw [he]
  have fwd (k : Step n) (hk : k ≠ j) (hw : k ∈ hits w u) :
      k ∈ hits y u ∧ gap y k ≤ gap w k := by
    obtain ⟨q,hq,eq,hl⟩ := hit_witness hw
    have hq' : Cheap u y q :=
      ⟨hq.1, (shift_preserves hk h hd hg hu ha hq.1 eq (.inl hq.2)).le.trans hq.2⟩
    have hm : k ∈ starts y q := by rw [hs,eq]; simp
    exact ⟨starts_subset hq' hm, (has_start hq.1 hm).trans
      ((shift_preserves hk h hd hg hu ha hq.1 eq (.inl hq.2)).trans hl).le⟩
  have rev (k : Step n) (hk : k ≠ j) (hy : k ∈ hits y u) :
      k ∈ hits w u ∧ gap w k ≤ gap y k := by
    obtain ⟨q,hq,eq,hl⟩ := hit_witness hy
    rw [hs] at eq
    have hq' : Cheap u w q :=
      ⟨hq.1, (shift_preserves hk h hd hg hu ha hq.1 eq (.inr hq.2)).ge.trans hq.2⟩
    have hm : k ∈ starts w q := by simp [eq]
    exact ⟨starts_subset hq' hm, (has_start hq.1 hm).trans
      ((shift_preserves hk h hd hg hu ha hq.1 eq (.inr hq.2)).symm.trans hl).le⟩
  constructor
  · ext k
    simp only [Finset.mem_erase]
    exact ⟨fun a => ⟨a.1,(rev k a.1 a.2).1⟩, fun a => ⟨a.1,(fwd k a.1 a.2).1⟩⟩
  · intro k hk
    obtain ⟨hn,hw⟩ := Finset.mem_erase.mp hk
    exact le_antisymm (fwd k hn hw).2 (rev k hn (fwd k hn hw).1).2

def recordAt (t : ℝ) := readout (n := n) true (mask t)

lemma shift_record (hj : j ∈ hits w t) (hd : δ ∈ Icc (-t) t)
    (ha : ¬ Active (2*t) j.castSucc w) (hg : gap w j + δ ∈ Ioc 0 t) :
    recordAt t (w + shift j δ (winner w)) = recordAt t w := by
  have h := (hit_iff.mp hj).1
  let y := w + shift j δ (winner w)
  have he : winner y = winner w := shift_winner h hd ha hg.1
  have hy : j ∈ hits y t := hit_iff.mpr ⟨by rwa [he],(shift_gap h hd ha hg.1).le.trans hg.2⟩
  have eh : hits y t = hits w t := by
    have hh := (shift_rest h hd hg.1 le_rfl ha).1
    exact (Finset.insert_erase hy).symm.trans
      ((congrArg (insert j) hh).trans (Finset.insert_erase hj))
  have em : mask t y = mask t w := by unfold mask; rw [eh,he]
  change recordAt t y = _
  unfold recordAt readout
  rw [he,em]
  have es : score y (winner w) = score w (winner w) := by
    obtain ⟨hp,_,hn⟩ := Finset.mem_filter.mp (other_mem h)
    unfold y shift
    rw [bump_score (winner_mem w) hp,ite_eq_right (Ne.symm hn),add_zero]
  rw [es]
  congr 1
  congr 1
  congr 1
  funext i
  by_cases hi : i ∈ mask t w
  · simp [hi]
  have hn : i ≠ other (winner w) j j.succ := fun e => hi (Finset.mem_image.mpr ⟨j,hj,e.symm⟩)
  simp [hi,y,shift,bump,hn]

/-! ### Transferring marks while keeping the disclosure fixed -/
lemma shift_swap {f g : ℝ → (Vertex n → ℝ) → ℝ}
    (hf : Measurable (Function.uncurry f)) (hf' : ∀ z w, f z w ∈ Icc (0:ℝ) 1)
    (hg : Measurable (Function.uncurry g)) (hg' : ∀ z w, g z w ∈ Icc (0:ℝ) 1)
    (h : ∀ z ∈ Icc (-t) t, ∀ w, 0 < f z w → z ≤ 0 ∧
      winner (w + shift j z (winner w)) = winner w ∧
      f z w ≤ g z (w + shift j z (winner w))) :
    Real.exp (-t) * (∫ w, ∫ z in Icc (-t) t, f z w ∂volume ∂prob n) ≤
      ∫ w, ∫ z in Icc (-t) t, g z w ∂volume ∂prob n := by
  have hfi := int01 (μ := (volume.restrict (Icc (-t) t)).prod (prob n)) hf
    (fun p => hf' p.1 p.2)
  have hgi := int01 (μ := (volume.restrict (Icc (-t) t)).prod (prob n)) hg
    (fun p => hg' p.1 p.2)
  rw [← integral_integral_swap hfi, ← integral_integral_swap hgi, ← integral_const_mul]
  refine setIntegral_mono_on (hfi.integral_prod_left.const_mul _) hgi.integral_prod_left
    measurableSet_Icc fun z hz => ?_
  refine le_trans ?_ (int_transport (f := f z) (g := g z)
    (hf.comp (measurable_const.prodMk measurable_id)) (hf' z)
    (hg.comp (measurable_const.prodMk measurable_id)) (hg' z) (shift j z) (-z)
    (fun w hw => ⟨bump_nonneg _ (neg_nonneg.mpr (h z hz w hw).1),bump_sum _ _,(h z hz w hw).2⟩))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by simpa using hz.1))
    (integral_nonneg fun w => (hf' z w).1)

/-- Move a gap from the larger window into the smaller one. Discarding
existing small hits ensures that every translation increases a reward. -/
lemma lower_shift (hu : 0 < u) (hut : u ≤ t)
    (F : (Vertex n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ w x, F w x ∈ Icc (0:ℝ) 1)
    (he : ∀ w y, Rest u j w y → recordAt t y = recordAt t w → ∀ x, F w x = F y x)
    (G : (Vertex n → ℝ) → ℝ) (gm : Measurable G) (gb : ∀ w, G w ∈ Icc (0:ℝ) 1)
    (eq : ∀ w, j ∉ hits w u → (∫ x in Icc 0 u, F w x) = u * G w) :
    (∫ w, if j ∈ hits w t then u * G w else 0 ∂prob n) -
    t * (∫ w, marked j u F w ∂prob n) ≤ 10*u*t^2 + 2*u^2 := by
  have ht := hu.trans_le hut
  let bad := {w | j ∈ hits w u} ∪ {w | j ∈ hits w t ∧ Active (2*t) j.castSucc w}
  have mb : MeasurableSet bad :=
    (meas_hit j u).union ((meas_hit j t).inter (active_meas _ _))
  have pb : (prob n).real bad ≤ 2*u + 4*(2*t)*t :=
    (measureReal_union_le _ _).trans (add_le_add (prob_hit j hu)
      (prob_active_hit j ht (by positivity)))
  let f (d : ℝ) (w : Vertex n → ℝ) :=
    if (j ∈ hits w t ∧ w ∉ bad) ∧ gap w j + d ∈ Ioc 0 u then F w (gap w j + d) else 0
  let g (d : ℝ) (w : Vertex n → ℝ) :=
    if j ∈ hits w u ∧ gap w j - d ∈ Icc 0 t then F w (gap w j) else 0
  have mg : Measurable (fun p : ℝ × (Vertex n → ℝ) => gap p.2 j) := (meas_gap j).comp measurable_snd
  have mf : Measurable (Function.uncurry f) :=
    Measurable.ite ((((meas_hit j t).inter mb.compl).preimage
      measurable_snd).inter ((mg.add measurable_fst) measurableSet_Ioc))
      (hm.comp (measurable_snd.prodMk (mg.add measurable_fst))) measurable_const
  have mg' : Measurable (Function.uncurry g) :=
    Measurable.ite (((meas_hit j u).preimage measurable_snd).inter
      ((mg.sub measurable_fst) measurableSet_Icc))
      (hm.comp (measurable_snd.prodMk mg)) measurable_const
  have bf (d w) : f d w ∈ Icc (0:ℝ) 1 := by
    unfold f; split; exact hb _ _; exact ⟨le_rfl,zero_le_one⟩
  have bg (d w) : g d w ∈ Icc (0:ℝ) 1 := by
    unfold g; split; exact hb _ _; exact ⟨le_rfl,zero_le_one⟩
  have key := shift_swap (t := t) (j := j) (f := f) (g := g) mf bf mg' bg (by
    intro d hd w hw
    unfold f at hw ⊢
    split at hw
    · rename_i h
      obtain ⟨⟨hj,hn⟩,hy⟩ := h
      have ha : ¬ Active (2*t) j.castSucc w := fun e => hn (.inr ⟨hj,e⟩)
      have hA := (hit_iff.mp hj).1
      have hx : u < gap w j := lt_of_not_ge fun e => hn (.inl (hit_iff.mpr ⟨hA,e⟩))
      have ew := shift_winner hA hd ha hy.1
      have eg := shift_gap hA hd ha hy.1
      have hr : Rest u j w (w + shift j d (winner w)) := shift_rest hA hd hy.1 hut ha
      have er := shift_record hj hd ha ⟨hy.1,hy.2.trans hut⟩
      have hh : j ∈ hits (w + shift j d (winner w)) u :=
        hit_iff.mpr ⟨by rwa [ew], eg.le.trans hy.2⟩
      refine ⟨by linarith [hy.2],ew,?_⟩
      unfold g
      rw [ite_eq_left ⟨⟨hj,hn⟩,hy⟩, eg, add_sub_cancel_right,
        ite_eq_left ⟨hh, ⟨gap_nonneg hj,(hit_iff.mp hj).2⟩⟩, he _ _ hr er]
    · exact False.elim ((lt_irrefl _) hw))
  have eqg (w : Vertex n → ℝ) :
      (∫ d in Icc (-t) t, g d w) = t * marked j u F w := by
    by_cases h : j ∈ hits w u
    · simp only [g, h, true_and, marked, ite_true]
      simpa [Real.volume_real_Icc,ht.le] using
        integrate_shifts_rev le_rfl hut ⟨gap_nonneg h,(hit_iff.mp h).2⟩ (fun _ => F w (gap w j))
    · simp [g,h,marked]
  simp_rw [eqg,integral_const_mul] at key
  let B (w : Vertex n → ℝ) := if j ∈ hits w t then u*G w else 0
  have gb' (w) : u * G w ∈ Icc 0 u :=
    ⟨mul_nonneg hu.le (gb w).1,mul_le_of_le_one_right hu.le (gb w).2⟩
  have bi : Integrable B (prob n) :=
    int_bound (Measurable.ite (meas_hit j t) (measurable_const.mul gm) measurable_const)
      (fun w => by unfold B; split; exact gb' w; exact ⟨le_rfl,hu.le⟩)
  have bb : (∫ w, B w ∂prob n) ≤ 2*t*u :=
    (marked_bound j ht hu.le (fun w _ => u*G w)
      ((measurable_const.mul gm).comp measurable_fst) (fun w _ => gb' w)).2
  have hi := (int01 (μ := (volume.restrict (Icc (-t) t)).prod (prob n)) mf
    (fun p => bf p.1 p.2)).integral_prod_right
  simp only [Function.uncurry_apply_pair] at hi
  have hi' := (integrable_const (μ := prob n) u).indicator mb
  have H : (∫ w, B w ∂prob n) ≤ (∫ w, ∫ d in Icc (-t) t, f d w ∂volume ∂prob n)
      + (2*u + 4*(2*t)*t)*u := by
    refine le_trans (b := ∫ w, (∫ d in Icc (-t) t, f d w) + bad.indicator (fun _ => u) w ∂prob n)
      (integral_mono bi (hi.add hi') ?_) ?_
    · intro w
      dsimp only
      by_cases hw : w ∈ bad
      · rw [indicator_of_mem hw]
        refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun d => (bf d w).1))
        unfold B; split; exact (gb' w).2; exact hu.le
      rw [indicator_of_notMem hw,add_zero]
      by_cases hj : j ∈ hits w t
      · simp only [f,hj,hw,not_false_eq_true,and_self,true_and,B,ite_true]
        rw [integrate_shifts le_rfl hut ⟨gap_nonneg hj,(hit_iff.mp hj).2⟩ (F w),
          eq w (fun h => hw (.inl h))]
      simp [B,f,hj]
    rw [integral_add hi hi',integral_indicator mb,setIntegral_const,smul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right pb hu.le)
  have H' := (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr H) (Real.exp_pos (-t)).le).trans key
  change (∫ w, B w ∂prob n) - _ ≤ _
  have lo := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t))
    (show 0 ≤ ∫ w, B w ∂prob n from integral_nonneg fun w => by
      unfold B; split; exact (gb' w).1; exact le_rfl)
  have up := mul_le_of_le_one_left (by positivity : 0 ≤ (2*u + 4*(2*t)*t)*u)
    (Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0))
  linarith [mul_le_mul_of_nonneg_left bb ht.le]

lemma complement_integral (j : Step n) (a c : ℝ) (hc : 0 ≤ c)
    (F : (Vertex n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ w x, F w x ∈ Icc 0 c) :
    (∫ w, marked j a (fun w x => c - F w x) w ∂prob n) =
      (∫ w, marked j a (fun _ _ => c) w ∂prob n) - ∫ w, marked j a F w ∂prob n := by
  have hi : Integrable (marked j a F) (prob n) :=
    int_bound (marked_meas hm _ _) fun w => by unfold marked; split; exact hb _ _; exact ⟨le_rfl,hc⟩
  have hi' : Integrable (marked j a (fun _ _ => c)) (prob n) :=
    int_bound (c := c) (marked_meas (F := fun _ _ => c) measurable_const _ _) fun w => by
      unfold marked; split; exact ⟨hc,le_rfl⟩; exact ⟨le_rfl,hc⟩
  rw [← integral_sub hi' hi]
  exact integral_congr_ae (Eventually.of_forall fun w => by by_cases h : j ∈ hits w a <;> simp [marked,h])

/-- Apply the same transfer to the complementary test and use the
undisclosed comparison for the constant test. -/
lemma restore_record (hu : 0 < u) (hut : u ≤ t)
    (F : (Vertex n → ℝ) → ℝ → ℝ) (hm : Measurable (Function.uncurry F))
    (hb : ∀ w x, F w x ∈ Icc (0:ℝ) 1)
    (he : ∀ w y, Rest u j w y → recordAt t y = recordAt t w → ∀ x, F w x = F y x)
    (G : (Vertex n → ℝ) → ℝ) (gm : Measurable G) (gb : ∀ w, G w ∈ Icc (0:ℝ) 1)
    (eq : ∀ w, j ∉ hits w u → (∫ x in Icc 0 u, F w x) = u * G w) :
    |t * (∫ w, marked j u F w ∂prob n) -
      (∫ w, if j ∈ hits w t then u * G w else 0 ∂prob n)| ≤ 22*u*t^2 + 4*u^2 := by
  have lo := lower_shift hu hut F hm hb he G gm gb eq
  have hi := lower_shift (j := j) hu hut (fun w x => 1 - F w x) ((measurable_const (a := (1:ℝ))).sub hm)
    (fun w x => ⟨sub_nonneg.mpr (hb w x).2,sub_le_self _ (hb w x).1⟩)
    (fun w y h e x => by rw [he w y h e x]) (fun w => 1 - G w) (measurable_const.sub gm)
    (fun w => ⟨sub_nonneg.mpr (gb w).2,sub_le_self _ (gb w).1⟩) (by
      intro w h
      have fi : IntegrableOn (F w) (Icc 0 u) :=
        int01 (hm.comp (measurable_const.prodMk measurable_id)) (hb w)
      rw [integral_sub (integrable_const _) fi,eq w h]
      simp [Real.volume_real_Icc,hu.le,mul_sub])
  have hc := (abs_le.mp (restore_hit (j := j) hu hut (fun _ _ => 1) measurable_const
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ _ _ => rfl) (fun _ => 1) measurable_const
    (fun _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => by simp [Real.volume_real_Icc,hu.le]))).2
  simp only [mul_sub,mul_one] at hi hc
  change (∫ w, marked j t (fun w _ => u - u*G w) w ∂prob n) - _ ≤ _ at hi
  rw [complement_integral j t u hu.le (fun w _ => u*G w)
    ((measurable_const.mul gm).comp measurable_fst) (fun w _ =>
      ⟨mul_nonneg hu.le (gb w).1,mul_le_of_le_one_right hu.le (gb w).2⟩),
      complement_integral j u 1 zero_le_one F hm hb] at hi
  unfold marked at hi hc lo ⊢
  apply abs_le.mpr
  constructor <;> linarith [show 0 ≤ u*t^2 by positivity,sq_nonneg u]

lemma sum_record (hu : 0 < u) (hut : u ≤ t)
    (F : Step n → (Vertex n → ℝ) → ℝ → ℝ)
    (hm : ∀ i, Measurable (Function.uncurry (F i)))
    (hb : ∀ i w x, F i w x ∈ Icc (0:ℝ) 1)
    (he : ∀ i w y, Rest u i w y → recordAt t y = recordAt t w → ∀ x, F i w x = F i y x)
    (G : (Vertex n → ℝ) → ℝ) (gm : Measurable G) (gb : ∀ w, G w ∈ Icc (0:ℝ) 1)
    (eq : ∀ i w, i ∉ hits w u → (∫ x in Icc 0 u, F i w x) = u * G w) :
    |t * (∫ w, ∑ i, marked i u (F i) w ∂prob n) -
      (∫ w, ((hits w t).card : ℝ) * (u * G w) ∂prob n)| ≤ 2*n*(22*u*t^2 + 4*u^2) := by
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
    (fun i _ => restore_record hu hut (F i) (hm i) (hb i) (he i) G gm gb (eq i))).trans ?_)
  simp [Step,mul_add]

structure RecordStep (n : ℕ) (u t A B : ℝ) : Prop where
  witnesses : ∃ (F : Step n → (Vertex n → ℝ) → ℝ → ℝ) (G : (Vertex n → ℝ) → ℝ),
    (∀ i, Measurable (Function.uncurry (F i))) ∧
    (∀ i w x, F i w x ∈ Icc (0:ℝ) 1) ∧
    (∀ i w y, Rest u i w y → recordAt t y = recordAt t w → ∀ x, F i w x = F i y x) ∧
    Measurable G ∧ (∀ w, G w ∈ Icc (0:ℝ) 1) ∧
    (∀ i w, i ∉ hits w u → (∫ x in Icc 0 u, F i w x) = u * G w) ∧
    A = (∫ w, ∑ i, marked i u (F i) w ∂prob n) ∧ B = ∫ w, G w ∂prob n

lemma RecordStep.bound {A B K : ℝ} (h : RecordStep n u t A B) (hn : 0 < n)
    (hu : 0 < u) (hut : u ≤ t) (hK : n*u = K) {ε : ℝ}
    (hε : (∫ w, |gapDensity w t - 1/4| ∂prob n) < ε) :
    |A - K/2*B| ≤ 2*K*(22*t + 4*u/t + ε) := by
  obtain ⟨F,G,hm,hb,he,gm,gb,eq,rfl,rfl⟩ := h.witnesses
  have ht := hu.trans_le hut
  have h₁ := sum_record hu hut F hm hb he G gm gb eq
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

/-! ### Count recursion with a varying threshold and varying test -/
structure Schedule where
  t : ℕ → ℝ
  pos : ∀ᶠ n in atTop, 0 < t n
  small : Tendsto t atTop (𝓝 0)
  large : Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop atTop

lemma rec_limit (S : Schedule) {K : ℝ} (hK : 0 < K) {A B : ℕ → ℝ}
    (hr : ∀ n, 0 < n → RecordStep n (K/n) (S.t n) (A n) (B n)) :
    Tendsto (fun n => A n - K/2*B n) atTop (𝓝 0) := by
  have hd := dev_limit S.t S.pos S.small S.large
  have hh : Tendsto (fun n : ℕ => K/((n:ℝ)*S.t n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop S.large
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / (64*K)
  have he : 0 < e := by unfold e; positivity
  filter_upwards [eventually_gt_atTop 0,S.pos, S.small.eventually (gt_mem_nhds he),
    hd.eventually (gt_mem_nhds he),hh.eventually (gt_mem_nhds he),
    S.large.eventually (eventually_ge_atTop K)] with n hn hp ht hd' hh' hge
  have hut : K/n ≤ S.t n := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by rw [mul_comm]; exact hge)
  rw [Real.dist_eq,sub_zero]
  refine lt_of_le_of_lt ((hr n hn).bound hn (by positivity) hut (by field_simp)
    (show dev n (S.t n) < e from hd')) ?_
  have E : e * (64*K) = ε := by unfold e; field_simp
  have hl : 22*S.t n + 4*(K/n)/S.t n + e < 32*e := by
    rw [mul_div_assoc,show K/n/S.t n = K/((n:ℝ)*S.t n) by ring]
    change S.t n < e at ht
    change K/((n:ℝ)*S.t n) < e at hh'
    linarith
  linarith [mul_lt_mul_of_pos_left hl hK]

structure Experiment where
  K : ℝ≥0
  pos : 0 < K
  S : Schedule
  ψ : ∀ n, Disclosure n × CostList → ℝ
  meas : ∀ n, Measurable (ψ n)
  bounds : ∀ n x, ψ n x ∈ Icc (0:ℝ) 1

namespace Experiment
variable (D : Experiment)

def obs (w : Vertex n → ℝ) := recordAt (D.S.t n) w

lemma obs_meas (n : ℕ) : Measurable (D.obs (n := n)) := readMeas _ (mask_meas _)

/-! ### Labelled subset sums with fresh uniform points

The mixed sums keep the two index sets separate. Moving one grid hit to
a fresh slot bijects the subsets even when their costs coincide. -/
def atom (w : Vertex n → ℝ) (i : Step n) := (n:ℝ) * gap w i
def pts (z : Stream) (i : ℕ) := (D.K:ℝ) * (z i).val
def mix (s : Finset (Step n)) (w : Vertex n → ℝ) (k : ℕ) (b : ℕ → ℝ) (i : ℚ × ℚ) :=
  ∑ a ∈ s.powerset, ∑ r ∈ (Finset.range k).powerset,
    windowAtom D.K i ((∑ j ∈ a, atom w j) + ∑ j ∈ r, b j)

lemma mix_congr (s : Finset (Step n)) (k : ℕ) (b : ℕ → ℝ)
    (h : ∀ i ∈ s, gap y i = gap w i) : D.mix s y k b = D.mix s w k b := by
  funext i
  unfold mix
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : ∑ j ∈ a, atom y j = ∑ j ∈ a, atom w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [atom, atom, h _ (Finset.mem_powerset.mp ha hj)]
  rw [he]

def slot (k : ℕ) (b : ℕ → ℝ) (x : ℝ) (j : ℕ) := if j = k then x else b j

lemma mix_insert (s : Finset (Step n)) (hj : j ∉ s) (k : ℕ) (b : ℕ → ℝ) :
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
    {W : α → Vertex n → ℝ} {b : α → ℕ → ℝ} (hw : Measurable W) (hb : ∀ j, Measurable (fun x => b x j)) :
    Measurable (fun x => D.mix s (W x) k (b x)) := by
  refine Measurable.of_eval fun i => ?_
  unfold mix
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun r _ => ?_
  exact (atomMeas D.K i).comp ((Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.mul ((meas_gap j).comp hw))).add
      (Finset.measurable_fun_sum _ fun j _ => hb j))

def val (q k : ℕ) (s : Finset (Step n)) (w : Vertex n → ℝ) (b : ℕ → ℝ) :=
  if s.card = q then D.ψ n (D.obs w,D.mix s w k b) else 0

lemma val_bdd (q k : ℕ) (s : Finset (Step n)) (w : Vertex n → ℝ) (b : ℕ → ℝ) :
    D.val q k s w b ∈ Icc (0:ℝ) 1 := by
  unfold val; split; exact D.bounds _ _; exact ⟨le_rfl,zero_le_one⟩

lemma val_meas {α : Type} [MeasurableSpace α] (q k : ℕ)
    {W : α → Vertex n → ℝ} {b : α → ℕ → ℝ} (hw : Measurable W)
    (hb : ∀ j, Measurable (fun x => b x j)) (S : Finset (Step n) → Finset (Step n)) :
    Measurable (fun x => D.val q k (S (hits (W x) u)) (W x) (b x)) := by
  refine by_cases_meas (fun x => hits (W x) u) (fun s => (hits_fiber _ s).preimage hw)
    (fun x s => D.val q k (S s) (W x) (b x)) fun s => ?_
  unfold val
  split
  · exact (D.meas n).comp (((D.obs_meas n).comp hw).prodMk (D.mix_meas _ _ hw hb))
  exact measurable_const

def cut (n : ℕ) := (D.K : ℝ) / n

def avg (q k : ℕ) (w : Vertex n → ℝ) :=
  ∫ z, D.val q k (hits w (D.cut n)) w (D.pts z) ∂streams

/-- The contribution from exactly q grid hits, with k extra independent points. -/
def piece (n q k : ℕ) := ∫ w, D.avg q k w ∂prob n

def markedAvg (q k : ℕ) (j : Step n) (w : Vertex n → ℝ) (x : ℝ) :=
  ∫ z, D.val q (k+1) ((hits w (D.cut n)).erase j) w
    (slot k (D.pts z) (n*x)) ∂streams

lemma pts_meas (i : ℕ) : Measurable (fun z => D.pts z i) := by
  unfold pts
  fun_prop

lemma val_pts_meas (q k : ℕ) (s : Finset (Step n)) (w : Vertex n → ℝ) :
    Measurable (fun z => D.val q k s w (D.pts z)) := by
  unfold val
  split
  · exact (D.meas n).comp (measurable_const.prodMk (D.mix_meas s k measurable_const D.pts_meas))
  exact measurable_const

lemma avg_meas (n q k : ℕ) : Measurable (fun w : Vertex n → ℝ => D.avg q k w) := by
  have h : Measurable (fun p : (Vertex n → ℝ) × Stream =>
      D.val q k (hits p.1 (D.cut n)) p.1 (D.pts p.2)) :=
    D.val_meas (α := (Vertex n → ℝ) × Stream) (W := Prod.fst) (n := n) (u := D.cut n) q k
      (b := fun p => D.pts p.2) measurable_fst
      (fun i => (D.pts_meas i).comp measurable_snd) id
  exact h.stronglyMeasurable.integral_prod_right' (ν := streams) |>.measurable

lemma avg_bdd (q k : ℕ) (w : Vertex n → ℝ) :
    D.avg q k w ∈ Icc (0:ℝ) 1 :=
  avg01 (D.val_pts_meas _ _ _ _) (fun _ => D.val_bdd _ _ _ _ _)

lemma marked_aux (q k : ℕ) (j : Step n) :
    Measurable (fun p : ((Vertex n → ℝ) × ℝ) × Stream =>
      D.val q (k+1) ((hits p.1.1 (D.cut n)).erase j) p.1.1
        (slot k (D.pts p.2) (n*p.1.2))) := by
  refine D.val_meas (α := ((Vertex n → ℝ) × ℝ) × Stream) (n := n) (u := D.cut n) q (k+1) (W := fun p => p.1.1)
    (b := fun p => slot k (D.pts p.2) (n*p.1.2))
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
    · apply (D.meas n).comp
      refine measurable_const.prodMk ?_
      refine D.mix_meas (α := Stream) _ _ (W := fun _ => w)
        (b := fun z => slot k (D.pts z) (n*x)) measurable_const ?_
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
    rw [show (n:ℝ)*(D.cut n * y.val) = (D.K:ℝ) * y.val by unfold cut; field_simp]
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
    RecordStep n (D.cut n) (D.S.t n) (((q:ℝ)+1) * D.piece n (q+1) k) (D.piece n q (k+1)) := by
  refine ⟨D.markedAvg q k, D.avg q (k+1), fun i =>
    (D.marked_aux q k i).stronglyMeasurable.integral_prod_right' (ν := streams) |>.measurable,
    D.marked_bdd q k, ?_, D.avg_meas _ _ _,D.avg_bdd _ _, D.mark_integral hn q k, ?_, rfl⟩
  · rintro i w y ⟨hs,hg⟩ er x
    unfold markedAvg val
    rw [hs]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [D.mix_congr _ _ _ hg,show D.obs y = D.obs w from er]
  · simp_rw [D.marked_sum, integral_const_mul,piece]

open TestData (coeff)

lemma tendsto_piece (q k : ℕ) :
    Tendsto (fun n => D.piece n q k -
      coeff D.K q * D.piece n 0 (k+q)) atTop (𝓝 0) := by
  induction q generalizing k with
  | zero =>
    simp [coeff]
  | succ q ih =>
    have hr := rec_limit D.S (NNReal.coe_pos.mpr D.pos) (A := fun n =>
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
def total (n : ℕ) := ∫ w, D.ψ n (D.obs w,D.flat w) ∂prob n

lemma flat_meas (n : ℕ) : Measurable (fun w : Vertex n → ℝ => D.flat w) :=
  by_cases_meas (fun w => hits w (D.cut n)) (hits_fiber _) (fun w s => D.mix s w 0 (fun _ => 0))
    (fun s => D.mix_meas s _ measurable_id (fun _ => measurable_const))

lemma avg_zero (q : ℕ) (w : Vertex n → ℝ) :
    D.avg q 0 w = if (hits w (D.cut n)).card = q then D.ψ n (D.obs w,D.flat w) else 0 := by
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
  refine le_trans (integral_error (int01 ((D.meas n).comp ((D.obs_meas n).prodMk (D.flat_meas n))) (fun w => D.bounds _ _))
    (integrable_finsetSum _ (fun q _ => hi q)) ((count_int n (D.cut n)).div_const R) ?_) ?_
  · intro w
    simp only [avg_zero,Finset.sum_ite_eq,Finset.mem_range]
    split
    · simp; positivity
    · rename_i h
      rw [sub_zero,abs_of_nonneg (D.bounds _ _).1]
      exact (D.bounds _ _).2.trans ((one_le_div (by positivity : 0 < (R:ℝ))).mpr
        (by exact_mod_cast le_of_not_gt h))
  rw [integral_div]
  exact div_le_div_of_nonneg_right (D.expected_hits hn) (by positivity)

/-! ### Removing the zero-hit term by averaging over fresh Poisson costs -/
lemma poisson_series (K : ℝ≥0) (f : ℕ × Stream → ℝ) (hm : Measurable f)
    (hb : ∀ a, f a ∈ Icc (0:ℝ) 1) :
    Tendsto (fun R => ∑ q ∈ Finset.range R, coeff K q * ∫ z, f (q,z) ∂streams)
      atTop (𝓝 (Real.exp ((K:ℝ)/2) * ∫ z, f z ∂(windowLaw K).toMeasure)) := by
  have hi := int01 (μ := (poissonMeasure (K/2)).prod streams) hm hb
  have e : (∫ z, f z ∂(windowLaw K).toMeasure) =
      ∫ q, ∫ z, f (q,z) ∂streams ∂poissonMeasure (K/2) := integral_prod _ hi
  have h := (hasSum_integral_poissonMeasure (f := fun q => ∫ z, f (q,z) ∂streams)
    hi.integral_prod_left).mul_left (Real.exp ((K:ℝ)/2))
  rw [e]
  convert h.tendsto_sum_nat using 1
  funext R
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [coeff,smul_eq_mul,NNReal.coe_div,NNReal.coe_ofNat]
  rw [← mul_assoc, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel,Real.exp_zero,one_mul]

lemma coeff_limit (K : ℝ≥0) : Tendsto (fun R => ∑ q ∈ Finset.range R, coeff K q)
    atTop (𝓝 (Real.exp ((K:ℝ)/2))) := by
  simpa using poisson_series K (fun _ => 1) measurable_const (fun _ => ⟨zero_le_one,le_rfl⟩)

def fresh (n : ℕ) (r : Disclosure n) :=
  ∫ z, D.ψ n (r,poissonCosts D.K z) ∂(windowLaw D.K).toMeasure

lemma fresh_meas (n : ℕ) : Measurable (D.fresh n) :=
  ((D.meas n).comp (measurable_id.prodMap (poissonMeas D.K))).stronglyMeasurable.integral_prod_right'
    (ν := (windowLaw D.K).toMeasure) |>.measurable

lemma fresh_bdd (n : ℕ) (r : Disclosure n) : D.fresh n r ∈ Icc (0:ℝ) 1 :=
  avg01 ((D.meas n).comp (measurable_const.prodMk (poissonMeas _))) fun _ => D.bounds _ _

def independent : Experiment :=
  { D with ψ := fun n x => D.fresh n x.1,
           meas := fun n => (D.fresh_meas n).comp measurable_fst,
           bounds := fun n x => D.fresh_bdd n x.1 }

/-- With no grid hits, the series for the original test and the series for
the averaged test agree at each fixed disclosure. -/
lemma zero_diff (w : Vertex n → ℝ) :
    Tendsto (fun R => ∑ q ∈ Finset.range R, coeff D.K q *
      (D.avg 0 q w - D.independent.avg 0 q w)) atTop (𝓝 0) := by
  by_cases h : hits w (D.cut n) = ∅
  · have ht := poisson_series D.K (fun z => D.ψ n (D.obs w,poissonCosts D.K z))
      ((D.meas n).comp (measurable_const.prodMk (poissonMeas _))) (fun _ => D.bounds _ _)
    have hsub := ht.sub ((coeff_limit D.K).mul_const (D.fresh n (D.obs w)))
    have e (q : ℕ) : D.avg 0 q w = ∫ z, D.ψ n (D.obs w,poissonCosts D.K (q,z)) ∂streams := by
      unfold avg
      rw [h]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [val,Finset.card_empty,ite_true]
      congr 2
      funext i
      simp [mix,poissonCosts,pts]
    have e' (q : ℕ) : D.independent.avg 0 q w = D.fresh n (D.obs w) := by
      unfold avg
      rw [show D.independent.cut n = D.cut n from rfl,h]
      simp [val,independent,obs]
    simp_rw [e,e',mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    simpa only [fresh,sub_self] using hsub
  have hh := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  simp [avg,val,show D.independent.cut n = D.cut n from rfl,hh]

/-- Bound the omitted terms by the exponential series, uniformly over records. -/
lemma tail_point (w : Vertex n → ℝ) (R : ℕ) :
    |∑ q ∈ Finset.range R, coeff D.K q * (D.avg 0 q w - D.independent.avg 0 q w)| ≤
      Real.exp ((D.K:ℝ)/2) - ∑ q ∈ Finset.range R, coeff D.K q := by
  let f (q : ℕ) := coeff D.K q * (D.avg 0 q w - D.independent.avg 0 q w)
  have hm : Monotone (fun r => (∑ q ∈ Finset.range r, coeff D.K q) +
      |∑ q ∈ Finset.range r, f q|) := by
    apply monotone_nat_of_le_succ
    intro q
    simp only [Finset.sum_range_succ]
    have h : |f q| ≤ coeff D.K q := by
      have hp : 0 ≤ coeff D.K q := by unfold coeff; positivity
      unfold f
      rw [abs_mul,abs_of_nonneg hp]
      apply mul_le_of_le_one_right hp
      obtain ⟨a,b⟩ := D.avg_bdd 0 q w
      obtain ⟨c,d⟩ := D.independent.avg_bdd 0 q w
      rw [abs_sub_le_iff]
      constructor <;> linarith
    have ha := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range q, f i) ((∑ i ∈ Finset.range q, f i) + f q)
    rw [sub_add_cancel_left,abs_neg] at ha
    linarith
  have e := (coeff_limit D.K).add (D.zero_diff w).abs
  simp only [abs_zero,add_zero] at e
  have h : (∑ q ∈ Finset.range R, coeff D.K q) + |∑ q ∈ Finset.range R, f q| ≤ Real.exp ((D.K:ℝ)/2) := ge_of_tendsto e (
    (eventually_ge_atTop R).mono fun _ hr => hm hr)
  unfold f at h
  linarith

lemma tail_zero (n R : ℕ) :
    |∑ q ∈ Finset.range R, coeff D.K q * (D.piece n 0 q - D.independent.piece n 0 q)| ≤
      Real.exp ((D.K:ℝ)/2) - ∑ q ∈ Finset.range R, coeff D.K q := by
  have hi (E : Experiment) (q : ℕ) := int01 (μ := prob n) (E.avg_meas n 0 q) (E.avg_bdd 0 q)
  let f (q : ℕ) (w : Vertex n → ℝ) :=
    coeff D.K q * (D.avg 0 q w - D.independent.avg 0 q w)
  have hfi (q : ℕ) : Integrable (f q) (prob n) :=
    ((hi D q).sub (hi D.independent q)).const_mul _
  have h (q : ℕ) : coeff D.K q * (D.piece n 0 q - D.independent.piece n 0 q) =
      ∫ w, f q w ∂prob n := by
    unfold f piece
    rw [integral_const_mul,integral_sub (hi _ _) (hi _ _)]
  simp_rw [h]
  rw [← integral_finsetSum _ (fun q _ => hfi q)]
  refine (abs_integral_le_integral_abs).trans ((integral_mono
    (integrable_finsetSum _ (fun q _ => hfi q)).abs (integrable_const _)
    (fun w => D.tail_point w R)).trans (by simp))

lemma scaled :
    Tendsto (fun n => D.total n - D.independent.total n) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/6 := by positivity
  have hh : Tendsto (fun R : ℕ => 4*(D.K:ℝ)/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨R,hR,ht,hl⟩ := ((eventually_gt_atTop 0).and ((hh.eventually (gt_mem_nhds he)).and
    (Metric.tendsto_nhds.mp (coeff_limit D.K) _ he))).exists
  have hs (E : Experiment) : Tendsto (fun n => ∑ q ∈ Finset.range R, (E.piece n q 0 -
      coeff E.K q * E.piece n 0 q)) atTop (𝓝 0) := by
    simpa only [zero_add,Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range R) (fun q _ => E.tendsto_piece q 0)
  filter_upwards [eventually_gt_atTop 0, Metric.tendsto_nhds.mp (hs D) _ he,
    Metric.tendsto_nhds.mp (hs D.independent) _ he] with n hn ha hb
  have h1 := (D.truncation hn hR).trans_lt (show 4*(D.K:ℝ)/R < ε/6 from ht)
  have h2 := (D.independent.truncation hn hR).trans_lt (show 4*(D.K:ℝ)/R < ε/6 from ht)
  have h3 := D.tail_zero n R
  simp only [mul_sub,Finset.sum_sub_distrib] at h3
  rw [Real.dist_eq] at hl
  rw [Real.dist_eq,sub_zero,Finset.sum_sub_distrib] at ha hb
  rw [show D.independent.K = D.K from rfl] at hb
  rw [Real.dist_eq,sub_zero]
  rw [abs_lt] at ha hb h1 h2 hl ⊢
  rw [abs_le] at h3
  constructor <;> linarith

/-! ### Returning to complete paths and imposing the budget -/
lemma grid_eq (hn : 0 < n)
    (hg : Good (D.cut n) w) : gridCosts D.K w = D.flat w := by
  funext i
  have hF (x : ℝ) (hx : D.cut n < x) : windowAtom D.K i (n*x) = 0 := by
    have hu : (D.K:ℝ) < (n:ℝ)*x := by
      rw [mul_comm]
      exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hx
    simp [windowAtom,hu.not_ge]
  refine (path_subsets hg (fun x => windowAtom D.K i (n*x)) hF).trans ?_
  simp [flat,mix,atom,Finset.mul_sum]

lemma grid_error (hn : 0 < n) :
    |(∫ w, D.ψ n (D.obs w,gridCosts D.K w) ∂prob n) - D.total n| ≤ 40 * (D.K:ℝ)^2 / n := by
  let s := {w : Vertex n → ℝ | gridCosts D.K w ≠ D.flat w}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun (gridMeas D.K n) (D.flat_meas n)).compl
  refine le_trans (integral_error
    (int01 ((D.meas n).comp ((D.obs_meas n).prodMk (gridMeas D.K n))) fun w => D.bounds _ _)
    (int01 ((D.meas n).comp ((D.obs_meas n).prodMk (D.flat_meas n))) fun w => D.bounds _ _)
    ((integrable_const (1:ℝ)).indicator hs) ?_) ?_
  · intro w
    by_cases h : w ∈ s
    · rw [indicator_of_mem h]
      obtain ⟨ha,hb⟩ := D.bounds n (D.obs w,gridCosts D.K w)
      obtain ⟨hc,hd⟩ := D.bounds n (D.obs w,D.flat w)
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · have he : gridCosts D.K w = D.flat w := not_not.mp h
      rw [indicator_of_notMem h,he,sub_self,abs_zero]
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  have sub : s ⊆ {w : Vertex n → ℝ | ¬ Good (D.cut n) w} :=
    fun _ he hg => he (D.grid_eq hn hg)
  refine (measureReal_mono sub).trans ((prob_bad (D.cut_pos hn)).trans ?_)
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right (show 32*(n:ℝ)+8 ≤ 40*n by linarith)
    (sq_nonneg _)) ?_
  unfold cut
  exact le_of_eq (by field_simp)

end Experiment

lemma diff_mask (S : Schedule) (hK : 0 < K) (E : ∀ n, Event n) :
    Tendsto (fun n => diff true K (mask (S.t n)) (E n)) atTop (𝓝 0) := by
  let D : Experiment := ⟨K,hK,S,fun n => test (E n),fun _ => testMeas _,fun _ => testB _⟩
  have he : Tendsto (fun n : ℕ => 40 * (D.K:ℝ)^2 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,he.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp D.scaled _ (half_pos hε)] with n hn he' ha
  rw [Real.dist_eq,sub_zero] at ha ⊢
  change |(∫ w, D.ψ n (D.obs w,gridCosts D.K w) ∂prob n) - D.independent.total n| < ε
  exact (abs_sub_le _ (D.total n) _).trans_lt
    (by linarith [(D.grid_error hn).trans_lt (show 40 * (D.K:ℝ)^2 / n < ε/2 from he')])

def cap (t : ℝ) (k : ℕ) : HiddenRule n := fun w =>
  if (hits w t).card ≤ k then mask t w else ∅

lemma cap_budget (t : ℝ) (k n : ℕ) : WithinBudget k (cap (n := n) t k) := by
  constructor
  · exact by_cases_meas (fun w => hits w t) (hits_fiber _)
      (fun w s => if s.card ≤ k then mask t w else ∅) fun s => by
        split
        · exact mask_meas t
        exact measurable_const
  intro w
  unfold cap
  split
  · exact Finset.card_image_le.trans (by assumption)
  simp

lemma cap_avoid (t : ℝ) (k : ℕ) (w : Vertex n → ℝ) (i : Level n) :
    winner w i ∉ cap t k w := by
  unfold cap
  split
  · exact mask_avoid t w i
  simp

lemma cap_error (hn : 0 < n) (ht : 0 < t) (hk : (n:ℝ)*t ≤ k)
    {f g : (Vertex n → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ w, f w ∈ Icc (0:ℝ) 1) (bg : ∀ w, g w ∈ Icc (0:ℝ) 1)
    (eq : ∀ w, readout true (cap t k) w = recordAt t w → f w = g w) :
    |(∫ w, f w ∂prob n) - ∫ w, g w ∂prob n| ≤ 4 * dev n t := by
  have hi : Integrable (fun w => |gapDensity w t - 1/4|) (prob n) := by
    simp_rw [den hn ht]
    exact (((count_int n t).div_const _).sub (integrable_const _)).abs
  unfold dev
  rw [← integral_const_mul]
  refine integral_error (int01 hf bf) (int01 hg bg) (hi.const_mul _) fun w => ?_
  by_cases h : (hits w t).card ≤ k
  · have he : cap t k w = mask t w := ite_eq_left h
    rw [eq w (by unfold recordAt readout; rw [he]),sub_self,abs_zero]
    positivity
  have hc : (k:ℝ) < (hits w t).card := by exact_mod_cast lt_of_not_ge h
  have hh : 1/2 < gapDensity w t := by
    rw [den hn ht,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨a,b⟩ := bf w
  obtain ⟨c,d⟩ := bg w
  rw [abs_sub_le_iff]
  constructor <;> linarith [le_abs_self (gapDensity w t - 1/4)]

lemma diff_cap (hn : 0 < n) (ht : 0 < t) (hk : (n:ℝ)*t ≤ k)
    (K : ℝ≥0) (E : Event n) :
    |diff true K (cap t k) E - diff true K (mask t) E| ≤ 8 * dev n t := by
  have mh := readMeas true (cap_budget t k n).1
  have mm := readMeas true (mask_meas (n := n) t)
  have a := cap_error hn ht hk
    ((testMeas E).comp (mh.prodMk (gridMeas K n)))
    ((testMeas E).comp (mm.prodMk (gridMeas K n)))
    (fun _ => testB _ _) (fun _ => testB _ _) (fun w e => by
      change test E (readout true (cap t k) w,gridCosts K w) = test E (recordAt t w,gridCosts K w)
      rw [e])
  let f (r : Disclosure n) := ∫ z, test E (r,poissonCosts K z) ∂(windowLaw K).toMeasure
  have mf : Measurable f :=
    ((testMeas E).comp (measurable_id.prodMap (poissonMeas K))).stronglyMeasurable.integral_prod_right'
      (ν := (windowLaw K).toMeasure) |>.measurable
  have bf (r) : f r ∈ Icc (0:ℝ) 1 :=
    avg01 ((testMeas E).comp (measurable_const.prodMk (poissonMeas _))) fun _ => testB _ _
  have b := cap_error hn ht hk (mf.comp mh) (mf.comp mm) (fun _ => bf _) (fun _ => bf _)
    (fun w e => congrArg f e)
  dsimp only [Function.comp_apply, f] at a b
  unfold diff
  rw [abs_le] at a b ⊢
  constructor <;> linarith

lemma makeSchedule (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    ∃ S : Schedule, ∀ᶠ n : ℕ in atTop, (n:ℝ)*S.t n ≤ k n := by
  let r (n : ℕ) := min (k n : ℝ) (Real.sqrt n)
  let t (n : ℕ) := r n / n
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop atTop := by
    have h : Tendsto (fun n => (k n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [h.eventually (eventually_ge_atTop b),hs.eventually (eventually_ge_atTop b)]
      with n h1 h2 using le_min h1 h2
  have eq (n : ℕ) (hn : 0 < n) : (n:ℝ)*t n = r n := mul_div_cancel₀ _ (by positivity)
  have hp : ∀ᶠ n in atTop, 0 < t n := by
    filter_upwards [eventually_gt_atTop 0,hr.eventually (eventually_gt_atTop 0)] with n hn h
    exact div_pos h (by positivity)
  have hz : Tendsto t atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs.inv_tendsto_atTop
      (hp.mono fun _ h => h.le) (Eventually.of_forall fun n => ?_)
    change t n ≤ (Real.sqrt n)⁻¹
    rw [← Real.sqrt_div_self]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop atTop :=
    hr.congr' ((eventually_gt_atTop 0).mono fun n hn => (eq n hn).symm)
  refine ⟨⟨t,hp,hz,ht⟩,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (eq n hn).le.trans (min_le_left _ _)

/-- Choose an event within 1/(n+1) of the supremum at each size. The preceding
convergence applies to this whole sequence of tests. -/
lemma cap_limit (S : Schedule) (k : ℕ → ℕ) (hk : ∀ᶠ n : ℕ in atTop, (n:ℝ)*S.t n ≤ k n)
    (hK : 0 < K) :
    Tendsto (fun n => tvGap true K (cap (S.t n) (k n) (n := n))) atTop (𝓝 0) := by
  let R (n : ℕ) : HiddenRule n := cap (S.t n) (k n)
  have hm (n) : Measurable (R n) := (cap_budget _ _ _).1
  have near (n : ℕ) : ∃ E : Event n, tvGap true K (R n) - 1/((n:ℝ)+1) <
      |diff true K (R n) E| := by
    rw [tv_eq _ _ (hm n)]
    exact exists_lt_of_lt_ciSup (sub_lt_self _ (by positivity))
  choose E he using near
  have hd := (dev_limit S.t S.pos S.small S.large).const_mul 8
  have ht := ((diff_mask S hK E).abs.add hd).add
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [abs_zero,mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    rw [tv_eq _ _ (hm n)]
    exact (abs_nonneg _).trans (le_ciSup (diff_bdd true K (hm n)) (E n))
  filter_upwards [eventually_gt_atTop 0,S.pos,hk] with n hn hp hb
  have h := diff_cap hn hp hb K (E n)
  have hl := abs_sub_abs_le_abs_sub (diff true K (R n) (E n))
    (diff true K (mask (S.t n)) (E n))
  change tvGap true K (R n) ≤ _
  linarith [hl.trans h,he n]

/-- A diverging budget suffices with one sequence of off-winner rules for every window. -/
theorem diverging_budget_suffices (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    ∃ S : (n : ℕ) → HiddenRule n,
      (∀ n, WithinBudget (k n) (S n)) ∧
      (∀ n (w : Vertex n → ℝ) (i : Fin (2 * n + 1)), winner w i ∉ S n w) ∧
      ∀ K : ℝ≥0, 0 < K →
        Tendsto (fun n => tvGap true K (S n)) atTop (𝓝 0) := by
  obtain ⟨S,hS⟩ := makeSchedule k hk
  exact ⟨fun n => cap (S.t n) (k n),fun _ => cap_budget _ _ _,
    fun _ => cap_avoid _ _, fun _ hK => cap_limit S k hS hK⟩

/-- The Poisson tail obstructs every rule, with or without disclosure of the score. -/
theorem poisson_tail_le {n k : ℕ} (hn : 1 ≤ n) {K : ℝ≥0} (hK : 0 < K)
    (S : HiddenRule n) (hS : WithinBudget k S) (showScore : Bool) :
    (poissonMeasure (K / 2)).real (Set.Ioi k) ≤ tvGap showScore K S := by
  -- The dimension obstruction holds even on the grid of size zero.
  clear hn
  let E := separate n k
  rw [tv_eq _ _ hS.1]
  refine le_trans ?_ (le_ciSup (diff_bdd showScore K hS.1) E)
  have hz (w) : test E (readout showScore S w,gridCosts K w) = 0 :=
    indicator_of_notMem (separate_grid K S showScore w) _
  unfold diff
  simp_rw [hz, integral_zero,zero_sub,abs_neg]
  refine le_trans ?_ (le_abs_self _)
  have hm := (testMeas E).comp ((readMeas showScore hS.1).prodMap (poissonMeas K))
  have hi := int01 (μ := (prob n).prod (windowLaw K).toMeasure) hm (fun _ => testB E _)
  exact le_trans (by simp : _ ≤ ∫ _w, (poissonMeasure (K/2)).real (Ioi k) ∂prob n)
    (integral_mono (integrable_const _) hi.integral_prod_left
      (fun w => separate_poisson hK (readout showScore S w) (hS.2 w)))

/-- Even convergence in a single positive window forces the budgets to diverge. -/
theorem one_window_forces_divergence (k : ℕ → ℕ)
    (S : (n : ℕ) → HiddenRule n) (hS : ∀ n, WithinBudget (k n) (S n))
    (showScore : Bool) {K : ℝ≥0} (hK : 0 < K)
    (h : Tendsto (fun n => tvGap showScore K (S n)) atTop (𝓝 0)) :
    Tendsto k atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have ht := poissonMeasure_real_singleton_pos (r := K/2) (b+1) (by positivity)
  filter_upwards [eventually_ge_atTop 1,h.eventually (gt_mem_nhds ht)] with n hn he
  by_contra! hl
  exact he.not_ge ((measureReal_mono (singleton_subset_iff.mpr
    (show b+1 ∈ Ioi (k n) from by change k n < b+1; omega))).trans
    (poisson_tail_le hn hK _ (hS n) showScore))

/-- Concealment with the full disclosure succeeds exactly for diverging budgets. -/
theorem concealment_iff (k : ℕ → ℕ) :
    (∃ S : (n : ℕ) → HiddenRule n,
      (∀ n, WithinBudget (k n) (S n)) ∧
      ∀ K : ℝ≥0, 0 < K →
        Tendsto (fun n => tvGap true K (S n)) atTop (𝓝 0)) ↔
    Tendsto k atTop atTop := by
  constructor
  · rintro ⟨S,hS,ht⟩
    exact one_window_forces_divergence k S hS true zero_lt_one (ht 1 zero_lt_one)
  · intro hk
    obtain ⟨S,hS,_,ht⟩ := diverging_budget_suffices k hk
    exact ⟨S,hS,ht⟩

end LatticeHidden
