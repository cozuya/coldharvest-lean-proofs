module
public import Mathlib
@[expose] public section
noncomputable section

namespace FamilyLines

open scoped Classical

/-- A population history. Time runs into the past. The local size is the reciprocal
of `c`, and `m i j` is the movement rate from i to j. Diagonal movement rates are zero. -/
structure History (d : ℕ) where
  c : Fin d → ℝ → ℝ
  m : Fin d → Fin d → ℝ → ℝ
  c_pos : ∀ i (t : ℝ), 0 ≤ t → 0 < c i t
  c_cont : ∀ i, ContinuousOn (c i) (Set.Ici 0)
  c_smooth : ∀ i, ContDiffOn ℝ 1 (c i) (Set.Ioi 0)
  m_cont : ∀ i j, ContinuousOn (m i j) (Set.Ici 0)
  m_nonneg : ∀ i j (t : ℝ), 0 ≤ t → 0 ≤ m i j t
  m_self : ∀ i (t : ℝ), 0 ≤ t → m i i t = 0

/-- Every other community has a strictly positive direct movement rate from community zero. -/
def Direct {d : ℕ} [NeZero d] (H : History d) : Prop :=
  ∀ j : Fin d, j ≠ 0 → ∀ t : ℝ, 0 ≤ t → 0 < H.m 0 j t

/-- The sum of local effective sizes over a specified set of communities. -/
def sizeSum {d : ℕ} (H : History d) (t : ℝ) (J : Finset (Fin d)) : ℝ :=
  ∑ i ∈ J, (H.c i t)⁻¹

/-- A. Histories with direct access exist for every positive number of communities. -/
theorem histories_exist (d : ℕ) [NeZero d] : ∃ H : History d, Direct H := by
  let H : History d := {
    c := fun _ _ => 1
    m := fun i j _ => if i = j then 0 else 1
    c_pos := by intros; exact one_pos
    c_cont := fun _ => continuousOn_const
    c_smooth := fun _ => contDiffOn_const
    m_cont := fun _ _ => continuousOn_const
    m_nonneg := by intros; split <;> simp
    m_self := by intros; simp }
  exact ⟨H, fun j hj _ _ => by simp [H, Ne.symm hj]⟩

/-- The locations of the original n labelled lines. A deactivated slot keeps its last location. -/
abbrev Config (n d : ℕ) := Fin n → Fin d

/-- Unnormalized weights of the finitely many location configurations. -/
abbrev Row (n d : ℕ) := Config n d → ℝ

/-- The merger rate for one specified pair at locations i and j. -/
def pairRate {d : ℕ} (H : History d) (t : ℝ) (i j : Fin d) : ℝ :=
  if i = j then H.c i t else 0

/-- Total loss rate from all unordered pairs of active lines, each counted once. -/
def killing {n d : ℕ} (H : History d) (S : Finset (Fin n)) (t : ℝ)
    (x : Config n d) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, if a < b then pairRate H t (x a) (x b) else 0

/-- Forward equation between mergers. For each active label a and community i,
the first term is inflow from i, the second is outflow to i. Any merger removes mass. -/
def rowRhs {n d : ℕ} (H : History d) (S : Finset (Fin n)) (t : ℝ)
    (p : Row n d) : Row n d :=
  fun x =>
    (∑ a ∈ S, ∑ i : Fin d,
      (H.m i (x a) t * p (Function.update x a i) - H.m (x a) i t * p x)) -
      killing H S t x * p x

/-- A no-merger trajectory starting with p at s. The constant extension before s
fixes the otherwise unused values of the function on the real line. -/
def Solves {n d : ℕ} (H : History d) (S : Finset (Fin n)) (s : ℝ)
    (p : Row n d) (u : ℝ → Row n d) : Prop :=
  (∀ t : ℝ, t ≤ s → u t = p) ∧ Continuous u ∧
    ∀ t : ℝ, s < t → HasDerivAt u (rowRhs H S t (u t)) t

/-- Select a solution of the forward equation. Only nonnegative start times are used.
The next theorem proves existence, uniqueness and preservation of nonnegativity. -/
def evolve {n d : ℕ} (H : History d) (S : Finset (Fin n)) (s : ℝ)
    (p : Row n d) : ℝ → Row n d :=
  Classical.epsilon (Solves H S s p)

open Set Filter Topology
open scoped NNReal

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma primitiveDeriv {f : ℝ → E} (hf : Continuous f) (p : E) (a t : ℝ) :
    HasDerivAt (fun u => p + ∫ x in a..u, f x) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add p

lemma expD (b t : ℝ) :
    HasDerivAt (fun x => Real.exp (b*x)) (Real.exp (b*t)*b) t := by
  simpa using ((hasDerivAt_id' t).const_mul b).exp

omit [CompleteSpace E] in
lemma integralBound {a t b R : ℝ} (hat : a ≤ t) (hR : 0 ≤ R)
    {f : ℝ → E} (hf : Continuous f)
    (h : ∀ x ∈ Icc a t, ‖f x‖ ≤ Real.exp (b*x)*b*R) :
    ‖Real.exp (-(b*t)) • (∫ x in a..t, f x)‖ ≤ R := by
  have hc : Continuous (fun x => Real.exp (b*x)*b*R) := by fun_prop
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  refine (intervalIntegral.norm_integral_le_integral_norm hat).trans
    ((intervalIntegral.integral_mono_on hat (hf.norm.intervalIntegrable a t)
      (hc.intervalIntegrable a t) h).trans ?_)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (expD b x).mul_const R) (hc.intervalIntegrable a t)]
  exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le hR)

/-- The exponential weight makes the integral operator a contraction on the entire interval.
The fixed point recovers an unweighted primitive with ordinary derivatives at both endpoints. -/
lemma intervalSolve {a T : ℝ} (ha : a ≤ T) (p : E)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a T)) :
    ∃ u : ℝ → E, Continuous u ∧ u a = p ∧
      ∀ t ∈ Icc a T, HasDerivAt u (A t (u t)) t := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let b := 2*L
  let c := projIcc a T ha
  have hc : Continuous c := continuous_projIcc
  let g := fun (v : C(Icc a T, E)) (x : ℝ) =>
    A (c x) (Real.exp (b*x) • v (c x))
  have hg (v) : Continuous (g v) :=
    (hA.comp_continuous (continuous_subtype_val.comp hc) (fun x => (c x).2)).clm_apply
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul
        (v.continuous.comp hc))
  let F := fun v (t : ℝ) => p + ∫ x in a..t, g v x
  have hd (v t) : HasDerivAt (F v) (g v t) t := primitiveDeriv (hg v) p a t
  have hF (v) : Continuous (F v) := continuous_iff_continuousAt.mpr fun t =>
    (hd v t).continuousAt
  let P : C(Icc a T, E) → C(Icc a T, E) := fun v =>
    ⟨fun t => Real.exp (-(b*t.val)) • F v t, by
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val).neg).smul
        ((hF v).comp continuous_subtype_val)⟩
  have hP : ContractingWith (1/2) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖Real.exp _ • F v t - Real.exp _ • F w t‖ ≤ _
    unfold F
    rw [← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hg v).intervalIntegrable _ _) ((hg w).intervalIntegrable _ _)]
    apply integralBound t.property.1 (by positivity) ((hg v).sub (hg w))
    intro x _
    change ‖g v x - g w x‖ ≤ _
    unfold g
    rw [← map_sub, ← smul_sub]
    refine ((A (c x)).le_opNorm _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ L * (Real.exp (b*x) * ‖v-w‖) :=
        mul_le_mul (hL _ (c x).2)
          (mul_le_mul_of_nonneg_left ((v-w).norm_coe_le_norm (c x)) (Real.exp_pos _).le)
          (by positivity) ((norm_nonneg _).trans (hL _ (c x).2))
      _ = _ := by unfold b; ring
  let v := ContractingWith.fixedPoint P hP
  have hv : P v = v := hP.fixedPoint_isFixedPt
  refine ⟨F v,hF v,by simp [F],fun t ht => ?_⟩
  have he : g v t = A t (F v t) := by
    have hh := congrArg (fun w : C(Icc a T, E) => w ⟨t,ht⟩) hv
    change Real.exp (-(b*t)) • F v t = v ⟨t,ht⟩ at hh
    unfold g c
    rw [projIcc_of_mem ha ht, ← hh, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
  rw [← he]
  exact hd v t
end

section
variable {n d : ℕ} (H : History d) (S : Finset (Fin n))

def op (t : ℝ) : Row n d →L[ℝ] Row n d :=
  LinearMap.toContinuousLinearMap {
    toFun := rowRhs H S t
    map_add' := by
      intro p q
      ext x
      simp only [rowRhs, Pi.add_apply, mul_add, add_sub_add_comm,
        Finset.sum_add_distrib]
    map_smul' := by
      intro c p
      ext x
      simp only [rowRhs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_sub, Finset.mul_sum, mul_left_comm c] }

lemma killCont (x : Config n d) : ContinuousOn (fun t => killing H S t x) (Ici 0) := by
  unfold killing
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
  by_cases h : a < b
  · simp only [h, ite_true, pairRate]
    by_cases he : x a = x b
    · simp only [he, ite_true]; exact H.c_cont _
    · simp only [he, ite_false]; exact continuousOn_const
  · simp only [h, ite_false]; exact continuousOn_const

lemma opCont : ContinuousOn (op H S) (Ici 0) := by
  refine continuousOn_clm_apply.mpr fun p => continuousOn_pi.mpr fun x => ?_
  change ContinuousOn (fun t => rowRhs H S t p x) _
  unfold rowRhs
  refine ContinuousOn.sub ?_ ((killCont H S x).mul continuousOn_const)
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ => ?_
  exact ((H.m_cont _ _).mul continuousOn_const).sub ((H.m_cont _ _).mul continuousOn_const)

lemma opPos {t : ℝ} (ht : 0 ≤ t) {p : Row n d} (hp : 0 ≤ p)
    {x : Config n d} (hx : p x = 0) : 0 ≤ op H S t p x := by
  change 0 ≤ rowRhs H S t p x
  simp only [rowRhs, hx, mul_zero, sub_zero]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (H.m_nonneg _ _ t ht) (hp _)

lemma minLeft {f : ℝ → ℝ} {s t v : ℝ} (hst : s < t) (hf : HasDerivAt f v t)
    (hm : ∀ u ∈ Icc s t, f t ≤ f u) : v ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)]
    with u hut hsu
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm u ⟨le_of_lt hsu,le_of_lt hut⟩))
    (sub_nonpos.mpr (le_of_lt hut))

/-- At a negative minimum of the weighted row, the left slope is nonpositive.
Subtracting the minimum from every coordinate lets opPos give the opposite strict bound. -/
lemma compareRow {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T)
    {w : ℝ → Row n d} (hw : Continuous w) (hi : 0 ≤ w s)
    (hd : ∀ t ∈ Ioc s T, ∃ v, HasDerivAt w v t ∧ op H S t (w t) ≤ v) :
    0 ≤ w T := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_clm_apply.mp (opCont H S) (1 : Row n d)).mono
      (show Icc s T ⊆ Ici 0 from fun _ h => hs.trans h.1))
  let b := -(L+1)
  let f := fun x t => Real.exp (b*t) * w t x
  have hc (x) : Continuous (f x) := (Real.continuous_exp.comp
    (continuous_const.mul continuous_id')).mul ((continuous_apply x).comp hw)
  choose u hu hm using fun x => isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT)
    (hc x).continuousOn
  intro y
  change 0 ≤ w T y
  by_contra! hy
  obtain ⟨x,_,hx⟩ := Finset.univ.exists_min_image (fun i => f i (u i))
    ⟨y,Finset.mem_univ y⟩
  let t := u x
  have ht : t ∈ Icc s T := hu x
  have hmin (i) (a) (ha : a ∈ Icc s T) : f x t ≤ f i a :=
    (hx i (Finset.mem_univ i)).trans (hm i ha)
  have neg : f x t < 0 := lt_of_le_of_lt (hmin y T ⟨hT,le_rfl⟩)
    (mul_neg_of_pos_of_neg (Real.exp_pos _) hy)
  have hst : s < t := ht.1.lt_of_ne fun e => by
    have hh : 0 ≤ f x s := mul_nonneg (Real.exp_pos _).le (hi x)
    exact neg.not_ge (e ▸ hh : 0 ≤ f x t)
  obtain ⟨v,hv,hv'⟩ := hd t ⟨hst,ht.2⟩
  have hder := minLeft hst ((expD b t).mul (hasDerivAt_pi.mp hv x))
    (fun a ha => hmin x a ⟨ha.1,ha.2.trans ht.2⟩)
  have low (i) : w t x ≤ w t i :=
    le_of_mul_le_mul_left (hmin i t ht) (Real.exp_pos _)
  have hz : 0 ≤ w t - w t x • (1 : Row n d) := by
    exact sub_nonneg.mpr fun i => by simpa using low i
  have hop := opPos H S (hs.trans ht.1) hz (x := x) (by simp)
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hop
  have hbound := (norm_le_pi_norm (op H S t 1) x).trans (hL t ht)
  have hb := (le_abs_self _).trans (show |op H S t 1 x| ≤ L from hbound)
  have hneg : w t x < 0 := neg_of_mul_neg_right neg (Real.exp_pos _).le
  have hpos : 0 < b * w t x + v x := by
    have hmul := mul_le_mul_of_nonpos_left hb hneg.le
    unfold b
    linarith [hv' x]
  exact (mul_pos (Real.exp_pos (b*t)) hpos).not_ge (by linarith)

lemma agreeRow {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T)
    {u v : ℝ → Row n d} (hu : Continuous u) (hv : Continuous v) (hi : u s = v s)
    (du : ∀ t ∈ Ioc s T, HasDerivAt u (op H S t (u t)) t)
    (dv : ∀ t ∈ Ioc s T, HasDerivAt v (op H S t (v t)) t) : u T = v T := by
  apply le_antisymm
  · apply sub_nonneg.mp
    exact compareRow H S hs hT (hv.sub hu) (by simp [hi])
      (fun t ht => ⟨_,(dv t ht).sub (du t ht), by simp⟩)
  · apply sub_nonneg.mp
    exact compareRow H S hs hT (hu.sub hv) (by simp [hi])
      (fun t ht => ⟨_,(du t ht).sub (dv t ht), by simp⟩)

/-- Choose a solution up to each possible cutoff. Locally a single later cutoff suffices. -/
lemma globalSolve (s : ℝ) (hs : 0 ≤ s) (p : Row n d) : ∃ u, Solves H S s p u := by
  choose v hc hi hd using fun T : ℝ => intervalSolve (le_max_left s T) p (op H S)
    ((opCont H S).mono fun _ h => hs.trans h.1)
  let u := fun t => v t (max s t)
  have he (T t : ℝ) (ht : t ≤ T) : u t = v T (max s t) :=
    agreeRow H S hs (le_max_left s t) (hc t) (hc T) ((hi t).trans (hi T).symm)
      (fun a h => hd t a ⟨h.1.le,h.2⟩)
      (fun a h => hd T a ⟨h.1.le,h.2.trans (max_le_max le_rfl ht)⟩)
  refine ⟨u,fun t ht => by simp [u, max_eq_left ht, hi], ?_, fun t ht => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨T,hT⟩ := exists_gt t
    apply ((hc T).comp (continuous_const.max continuous_id')).continuousAt.congr
    filter_upwards [Iio_mem_nhds hT] with a ha using (he T a (le_of_lt ha)).symm
  · obtain ⟨T,hT⟩ := exists_gt t
    have heq : u =ᶠ[𝓝 t] v T := by
      filter_upwards [Ioo_mem_nhds ht hT] with a ha
      rw [he T a ha.2.le, max_eq_right ha.1.le]
    rw [heq.eq_of_nhds]
    exact (hd T t ⟨ht.le,hT.le.trans (le_max_right _ _)⟩).congr_of_eventuallyEq heq
end

/-- B. For every initial row and every active set the selected solution exists and is
unique, and nonnegative initial weights stay nonnegative. -/
theorem evolution_well_posed {n d : ℕ} [NeZero d] (H : History d)
    (S : Finset (Fin n)) (s : ℝ) (hs : 0 ≤ s) (p : Row n d) :
    Solves H S s p (evolve H S s p) ∧
      (∀ u, Solves H S s p u → u = evolve H S s p) ∧
      ((∀ x, 0 ≤ p x) → ∀ t : ℝ, s ≤ t → ∀ x, 0 ≤ evolve H S s p t x) := by
  have h : Solves H S s p (evolve H S s p) :=
    Classical.epsilon_spec (globalSolve H S s hs p)
  refine ⟨h, fun u hu => ?_, fun hp t ht => ?_⟩
  · funext t
    rcases le_total t s with ht|ht
    · rw [hu.1 t ht,h.1 t ht]
    exact agreeRow H S hs ht hu.2.1 h.2.1 ((hu.1 s le_rfl).trans (h.1 s le_rfl).symm)
      (fun a ha => hu.2.2 a ha.1) (fun a ha => h.2.2 a ha.1)
  · exact compareRow H S hs ht h.2.1 (by rw [h.1 s le_rfl]; exact hp)
      (fun a ha => ⟨_,h.2.2 a ha.1,le_rfl⟩)

/-- A specified merger with its time, the label retained for the parent, and the label removed. -/
structure Merger (n : ℕ) where
  time : ℝ
  kept : Fin n
  removed : Fin n

/-- The active labels after a list of mergers, stored with the most recent merger first. -/
def activeLines {n : ℕ} : List (Merger n) → Finset (Fin n)
  | [] => Finset.univ
  | e :: es => (activeLines es).erase e.removed

/-- Time of the most recent merger, or zero for the empty list. -/
def latestTime {n : ℕ} : List (Merger n) → ℝ
  | [] => 0
  | e :: _ => e.time

/-- Legal partial labelled trees have strictly increasing positive merger times in
chronological order, and merge two distinct active lines at each step. -/
def Legal {n : ℕ} : List (Merger n) → Prop
  | [] => True
  | e :: es => Legal es ∧ latestTime es < e.time ∧
      e.kept ∈ activeLines es ∧ e.removed ∈ activeLines es ∧ e.kept ≠ e.removed

/-- Weights after the given mergers and no further merger to the argument time.
Initially all lines are at zero. A merger multiplies by its pair rate and freezes
the removed slot, which is excluded from all subsequent moves and losses. -/
def weights {n d : ℕ} [NeZero d] (H : History d) : List (Merger n) → ℝ → Row n d
  | [] =>
      evolve (n := n) H Finset.univ 0
        (fun x => if x = (fun _ : Fin n => (0 : Fin d)) then 1 else 0)
  | e :: es =>
      evolve H ((activeLines es).erase e.removed) e.time
        (fun x => pairRate H e.time (x e.kept) (x e.removed) * weights H es e.time x)

/-- Density of the specified partial labelled tree, including survival to the cutoff.
All locations, including the frozen ones, are summed out. -/
def treeDensity {n d : ℕ} [NeZero d] (H : History d) (es : List (Merger n))
    (t : ℝ) : ℝ :=
  ∑ x : Config n d, weights H es t x

/-- Equality of the observed n-line tree laws in continuous-density form. Only legal
trees with strictly separated event times and a later cutoff are compared. -/
def SameTreeLaw {d e : ℕ} [NeZero d] [NeZero e] (n : ℕ)
    (A : History d) (B : History e) : Prop :=
  ∀ es : List (Merger n), Legal es → ∀ t : ℝ, latestTime es < t →
    treeDensity A es t = treeDensity B es t

/-- The communities with positive one-line probability at t, starting from zero.
There is no killing in this one-line equation. -/
def reached {d : ℕ} [NeZero d] (H : History d) (t : ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun i =>
    0 < weights H ([] : List (Merger 1)) t (fun _ => i))

section
variable {n d : ℕ} [NeZero d] (H : History d)

def startRow (x : Config n d) : ℝ := if x = (fun _ => 0) then 1 else 0

abbrev free (n : ℕ) := weights H ([] : List (Merger n))

lemma freeSol : Solves H Finset.univ 0 startRow (free H n) :=
  (evolution_well_posed (n := n) H Finset.univ 0 le_rfl startRow).1

lemma freeNN (x : Config n d) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ free H n t x :=
  (evolution_well_posed H Finset.univ 0 le_rfl startRow).2.2
    (fun _ => by unfold startRow; split <;> simp) t ht x

def oneP (i : Fin d) (t : ℝ) := free H 1 t (fun _ => i)

lemma oneC (i : Fin d) : Continuous (oneP H i) :=
  (continuous_apply _).comp (freeSol H).2.1

lemma oneNN (i : Fin d) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ oneP H i t :=
  freeNN H _ ht

lemma oneInit (i : Fin d) : oneP H i 0 = if i = 0 then 1 else 0 := by
  unfold oneP
  rw [(freeSol H).1 0 le_rfl]
  simp [startRow, funext_iff]

def oneV (i : Fin d) (t : ℝ) :=
  ∑ j, (H.m j i t * oneP H j t - H.m i j t * oneP H i t)

lemma oneD (i : Fin d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (oneP H i) (oneV H i t) t := by
  have e (j : Fin d) : Function.update (fun _ : Fin 1 => i) 0 j = fun _ => j := by
    funext a
    rw [Subsingleton.elim a 0, Function.update_self]
  simpa [rowRhs,killing,Fin.sum_univ_one,e,oneV,oneP] using!
    hasDerivAt_pi.mp ((freeSol (n := 1) H).2.2 t ht) (fun _ => i)

lemma zeroReached {T : ℝ} (hT : 0 ≤ T) : (0 : Fin d) ∈ reached H T := by
  let r := fun t => ∑ j, H.m 0 j t
  have hr : ContinuousOn r (Icc 0 T) := continuousOn_finsetSum _ fun i _ =>
    (H.m_cont _ _).mono fun _ h => h.1
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  have hm : MonotoneOn (fun t => Real.exp (L*t)*oneP H 0 t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t =>
      Real.exp (L*t)*L*oneP H 0 t + Real.exp (L*t)*oneV H 0 t) (convex_Icc _ _)
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
        (oneC H 0)).continuousOn
    · rw [interior_Icc]
      exact fun t ht => ((expD L t).mul (oneD H 0 ht.1)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have hb : r t ≤ L := (le_abs_self _).trans (hL t ⟨ht.1.le,ht.2.le⟩)
      have hp := mul_le_mul_of_nonneg_right hb (oneNN H 0 ht.1.le)
      have hn : 0 ≤ ∑ j, H.m j 0 t * oneP H j t :=
        Finset.sum_nonneg fun j _ => mul_nonneg (H.m_nonneg _ _ _ ht.1.le) (oneNN H _ ht.1.le)
      unfold oneV
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_assoc, ← mul_add]
      apply mul_nonneg (Real.exp_pos _).le
      unfold r at hp
      linarith
  have hh := hm (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp [oneInit] at hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos hh) (Real.exp_pos _).le⟩

lemma reachedAll (h : Direct H) {t : ℝ} (ht : 0 < t) : reached H t = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro i
  by_cases hi : i = 0
  · exact hi.symm ▸ zeroReached H ht.le
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change 0 < oneP H i t
  by_contra! hn
  have he := le_antisymm hn (oneNN H i ht.le)
  have hm : IsLocalMin (oneP H i) t := by
    filter_upwards [Ioi_mem_nhds ht] with a ha
    exact he.trans_le (oneNN H _ (le_of_lt ha))
  have hd := hm.hasDerivAt_eq_zero (oneD H i ht)
  unfold oneV at hd
  simp only [he,mul_zero,sub_zero] at hd
  have hz : 0 < oneP H 0 t := (Finset.mem_filter.mp (zeroReached H ht.le)).2
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (H.m_nonneg j i t ht.le) (oneNN H j ht.le))
    ⟨0,Finset.mem_univ _,mul_pos (h i hi t ht.le) hz⟩).ne hd.symm

/-- Product of the one-line laws, with no loss from mergers. -/
def independent (n : ℕ) (t : ℝ) (x : Config n d) := ∏ a, oneP H (x a) t

lemma indInit : independent H n 0 = startRow := by
  funext x
  by_cases h : x = fun _ => 0
  · simp [independent,startRow,h,oneInit]
  simp only [startRow, h, ite_false]
  rw [funext_iff] at h
  obtain ⟨a,ha⟩ := not_forall.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [oneInit,ha])

lemma indD {t : ℝ} (ht : 0 < t) :
    HasDerivAt (independent H n) (op H Finset.univ t (independent H n t) +
      fun x => killing H Finset.univ t x * independent H n t x) t := by
  apply hasDerivAt_pi.mpr
  intro x
  change HasDerivAt _ (rowRhs H Finset.univ t (independent H n t) x + _) t
  unfold rowRhs
  rw [sub_add_cancel]
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun a => oneP H (x a))
    (f' := fun a => oneV H (x a) t) fun a _ => oneD H (x a) ht
  convert hh using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro a ha
  rw [smul_eq_mul, oneV, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : independent H n t (Function.update x a i) =
      oneP H i t * ∏ j ∈ Finset.univ.erase a, oneP H (x j) t := by
    unfold independent
    rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  rw [e, independent, ← Finset.mul_prod_erase _ (fun j => oneP H (x j) t) ha]
  ring

omit [NeZero d] in
lemma killNN (S : Finset (Fin n)) (x : Config n d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ killing H S t x := by
  unfold killing
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  unfold pairRate
  split_ifs <;> first | exact (H.c_pos _ _ ht).le | exact le_rfl

/-- Bound the surviving row above by the product law and below by its exponential discount. -/
lemma support {T : ℝ} (ht : 0 ≤ T) (x : Config n d) :
    0 < free H n T x ↔ ∀ a, x a ∈ reached H T := by
  have hc : Continuous (independent H n) :=
    continuous_pi fun y => continuous_finsetProd _ fun a _ => oneC H (y a)
  have hn (t : ℝ) (ht' : 0 ≤ t) (y : Config n d) : 0 ≤ independent H n t y :=
    Finset.prod_nonneg fun _ _ => oneNN H _ ht'
  have hq := freeSol (n := n) H
  constructor
  · intro h a
    have hle : free H n T ≤ independent H n T := by
      apply sub_nonneg.mp
      refine compareRow H Finset.univ (s := 0) le_rfl ht (hc.sub hq.2.1)
        (by simp [indInit,hq.1 0 le_rfl]) fun t h' =>
          ⟨_,(indD H h'.1).sub (hq.2.2 t h'.1),?_⟩
      rw [Pi.sub_apply, map_sub]
      exact sub_le_sub (le_add_of_nonneg_right fun y =>
        mul_nonneg (killNN H _ _ h'.1.le) (hn t h'.1.le y)) le_rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change 0 < oneP H (x a) T
    by_contra! h0
    have hz : independent H n T x = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (le_antisymm h0 (oneNN H _ ht))
    exact (h.trans_le (hle x)).ne hz.symm
  · intro ha
    have hK : ContinuousOn (fun t => killing H (Finset.univ : Finset (Fin n)) t)
        (Icc 0 T) := continuousOn_pi.mpr fun y =>
      (killCont H _ y).mono fun _ h => h.1
    obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
    have hle : Real.exp (-L*T) • independent H n T ≤ free H n T := by
      apply sub_nonneg.mp
      have he : Continuous (fun t => Real.exp (-L*t) • independent H n t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul hc
      refine compareRow H Finset.univ (s := 0) le_rfl ht (hq.2.1.sub he)
        (by simp [indInit,hq.1 0 le_rfl]) fun t h' =>
          ⟨_,(hq.2.2 t h'.1).sub ((expD (-L) t).fun_smul (indD H h'.1)),?_⟩
      rw [Pi.sub_apply, map_sub, map_smul]
      apply sub_le_sub le_rfl
      intro y
      have hk : killing H Finset.univ t y ≤ L := (le_abs_self _).trans
        ((norm_le_pi_norm _ y).trans (hL t ⟨h'.1.le,h'.2⟩))
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk (hn t h'.1.le y)) (Real.exp_pos (-L*t)).le]
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _)
      (Finset.prod_pos fun a _ => (Finset.mem_filter.mp (ha a)).2)) (hle x)
end

section
variable {n d e : ℕ}

abbrev Test (n d : ℕ) := ℝ → Row n d
def Smooth (f : Test n d) := ∀ x, ContDiffOn ℝ 1 (fun t => f t x) (Ioi 0)
def Regular (f : Test n d) := ∀ x, ContinuousOn (fun t => f t x) (Ioi 0)

lemma Smooth.reg {f : Test n d} (h : Smooth f) : Regular f :=
  fun x => (h x).continuousOn

lemma Smooth.diff {f : Test n d} (h : Smooth f) (x) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun a => f a x) t :=
  ((h x).differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds ht)

def rate (H : History d) (a b : Fin n) : Test n d :=
  fun t x => pairRate H t (x a) (x b)

lemma rateS (H : History d) (a b : Fin n) : Smooth (rate H a b) := by
  intro x
  unfold rate pairRate
  by_cases h : x a = x b
  · simp only [h,ite_true]; exact H.c_smooth _
  · simp only [h,ite_false]; exact contDiffOn_const

lemma Smooth.mul {f g : Test n d} (h : Smooth f) (k : Smooth g) : Smooth (f*g) :=
  fun x => (h x).mul (k x)

lemma Regular.mul {f g : Test n d} (h : Regular f) (k : Regular g) : Regular (f*g) :=
  fun x => (h x).mul (k x)

def movement (H : History d) (S : Finset (Fin n)) (t : ℝ) (f : Row n d) (x : Config n d) :=
  ∑ a ∈ S, ∑ i, H.m (x a) i t * (f (Function.update x a i) - f x)

/-- Time derivative plus the operator dual to the forward equation. -/
def gen (H : History d) (S : Finset (Fin n)) (f : Test n d) : Test n d :=
  fun t x => deriv (fun u => f u x) t + movement H S t (f t) x - killing H S t x * f t x

lemma genC (H : History d) (S : Finset (Fin n)) {f : Test n d}
    (h : Smooth f) : Regular (gen H S f) := by
  intro x
  unfold gen movement
  refine (( (h x).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).add ?_).sub
    (((killCont H S x).mono Ioi_subset_Ici_self).mul (h.reg x))
  refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun i _ => ?_
  exact ((H.m_cont _ _).mono Ioi_subset_Ici_self).mul ((h.reg _).sub (h.reg _))

lemma swapSum (a : Fin n) (F : Config n d → Fin d → ℝ) :
    ∑ x, ∑ i, F (Function.update x a i) (x a) = ∑ x, ∑ i, F x i := by
  let g : Config n d × Fin d → Config n d × Fin d := fun p =>
    (Function.update p.1 a p.2,p.1 a)
  have hg : Function.Involutive g := by
    rintro ⟨x,i⟩
    simp [g,Function.update_idem]
  simpa only [Fintype.sum_prod_type,Function.Involutive.coe_toPerm,g] using
    Equiv.sum_comp (hg.toPerm g) (fun p => F p.1 p.2)

lemma dual (H : History d) (S : Finset (Fin n)) (t : ℝ) (p f : Row n d) :
    ∑ x, rowRhs H S t p x * f x =
      ∑ x, p x * (movement H S t f x - killing H S t x * f x) := by
  simp only [rowRhs,movement,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_sub_distrib]
  congr 1
  · congr 1 <;> rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := S)] <;>
      apply Finset.sum_congr rfl <;> intro a _
    · have h := swapSum a (fun x i => H.m (x a) i t * p x * f (Function.update x a i))
      simp only [Function.update_self,Function.update_idem,Function.update_eq_self] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intros; ring
    · apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intros; ring
  · apply Finset.sum_congr rfl
    intros; ring

variable [NeZero d] [NeZero e] {A : History d} {B : History e}
  {S : Finset (Fin n)} {f f' : Test n d} {g g' : Test n e}

lemma legalTime {l : List (Merger n)} (h : Legal l) : 0 ≤ latestTime l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact (ih h.1).trans h.2.1.le

lemma weightSol (H : History d) {l : List (Merger n)} (h : Legal l) :
    ∃ p, Solves H (activeLines l) (latestTime l) p (weights H l) := by
  have ht := legalTime h
  cases l <;> rw [weights] <;> exact ⟨_,(evolution_well_posed H _ _ ht _).1⟩

def obs (H : History d) (l : List (Merger n)) (f : Test n d) (t : ℝ) :=
  ∑ x, weights H l t x * f t x

/-- The two tests may have different configuration spaces. Compare only their weighted sums. -/
def Matched (A : History d) (B : History e) (S : Finset (Fin n))
    (f : Test n d) (g : Test n e) :=
  ∀ l, Legal l → activeLines l = S → ∀ t, latestTime l < t → obs A l f t = obs B l g t

lemma obsCont {l : List (Merger n)} (h : Legal l) (hf : Regular f)
    {t : ℝ} (ht : 0 < t) : ContinuousAt (obs A l f) t := by
  obtain ⟨_,_,hc,_⟩ := weightSol A h
  have hon : ContinuousOn (obs A l f) (Ioi 0) :=
    continuousOn_finsetSum _ fun x _ =>
      ((continuous_apply x).comp hc).continuousOn.mul (hf x)
  exact hon.continuousAt (Ioi_mem_nhds ht)

lemma atMerge (H : History d) (l : List (Merger n)) (a b : Fin n)
    (f : Test n d) {t : ℝ} (ht : 0 ≤ t) :
    obs H (⟨t,a,b⟩::l) f t = obs H l (rate H a b * f) t := by
  unfold obs
  rw [weights]
  dsimp only
  rw [(evolution_well_posed H _ t ht _).1.1 t le_rfl]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.mul_apply,rate]
  ring

/-- The new event is at t. Take the cutoff down to t from strictly later times. -/
lemma Matched.insert {a b : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h : Matched A B (S.erase b) f g) (hf : Regular f) (hg : Regular g) :
    Matched A B S (rate A a b * f) (rate B a b * g) := by
  intro l hl he t ht
  have hp := (legalTime hl).trans_lt ht
  have hleg : Legal (⟨t,a,b⟩::l) := ⟨hl,ht,he.symm ▸ ha,he.symm ▸ hb,hab⟩
  rw [← atMerge A l a b f hp.le,← atMerge B l a b g hp.le]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((obsCont (A := A) hleg hf hp).tendsto.mono_left nhdsWithin_le_nhds)
    ((obsCont (A := B) hleg hg hp).tendsto.mono_left nhdsWithin_le_nhds)
    ((show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin) |>.mono fun u hu =>
      h _ hleg (by simp [activeLines,he]) u hu)

lemma obsD {l : List (Merger n)} (h : Legal l) (hf : Smooth f)
    {t : ℝ} (ht : latestTime l < t) :
    HasDerivAt (obs A l f) (obs A l (gen A (activeLines l) f) t) t := by
  obtain ⟨_,_,_,hd⟩ := weightSol A h
  have hh := HasDerivAt.fun_sum (u := Finset.univ) fun x _ =>
    (hasDerivAt_pi.mp (hd t ht) x).mul (hf.diff x ((legalTime h).trans_lt ht)).hasDerivAt
  rw [Finset.sum_add_distrib,dual,← Finset.sum_add_distrib] at hh
  convert hh using 1 <;> try rfl
  unfold obs gen
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma Matched.genRule (h : Matched A B S f g) (hf : Smooth f) (hg : Smooth g) :
    Matched A B S (gen A S f) (gen B S g) := by
  intro l hl he t ht
  subst S
  have eq : obs B l g =ᶠ[𝓝 t] obs A l f := by
    filter_upwards [Ioi_mem_nhds ht] with u hu using (h l hl rfl u hu).symm
  exact ((obsD hl hf ht).congr_of_eventuallyEq eq).unique (obsD hl hg ht)

lemma Matched.add (h : Matched A B S f g) (k : Matched A B S f' g') :
    Matched A B S (f+f') (g+g') := by
  intro l hl he t ht
  simpa only [obs,Pi.add_apply,mul_add,Finset.sum_add_distrib] using
    congrArg₂ (· + ·) (h l hl he t ht) (k l hl he t ht)

lemma Matched.sub (h : Matched A B S f g) (k : Matched A B S f' g') :
    Matched A B S (f-f') (g-g') := by
  intro l hl he t ht
  simpa only [obs,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] using
    congrArg₂ (· - ·) (h l hl he t ht) (k l hl he t ht)

end

section
variable {n d e : ℕ} {S : Finset (Fin n)} {a b c v : Fin n}

/-- Inclusion-exclusion for two erased labels leaves precisely the two ordered cross terms. -/
lemma mixedSum (F : Fin n → Fin n → ℝ) (hb : b ∈ S) (hv : v ∈ S) (h : b ≠ v) :
    let K := fun T : Finset (Fin n) => ∑ i ∈ T, ∑ j ∈ T, F i j
    K S - K (S.erase b) - K (S.erase v) + K ((S.erase b).erase v) = F b v + F v b := by
  have hv' := Finset.mem_erase.mpr ⟨h.symm,hv⟩
  dsimp only
  simp only [Finset.sum_erase_eq_sub hv', Finset.sum_erase_eq_sub hb,
    Finset.sum_erase_eq_sub hv,Finset.sum_sub_distrib]
  ring

lemma mixedKill (H : History d) (x : Config n d) (t : ℝ) (hb : b ∈ S) (hv : v ∈ S)
    (h : b ≠ v) :
    killing H S t x - killing H (S.erase b) t x - killing H (S.erase v) t x +
      killing H ((S.erase b).erase v) t x = rate H b v t x := by
  unfold killing rate
  rw [mixedSum (fun i j => if i < j then pairRate H t (x i) (x j) else 0) hb hv h]
  rcases lt_or_gt_of_ne h with hl|hl
  · simp [hl,hl.not_gt]
  · by_cases he : x b = x v <;> simp [hl,hl.not_gt,pairRate,he,Ne.symm]

lemma eraseAsSum (S : Finset (Fin n)) (b : Fin n) (F : Fin n → ℝ) :
    ∑ i ∈ S.erase b, F i = ∑ i ∈ S, if i = b then 0 else F i := by
  rw [show S.erase b = S.filter (· ≠ b) by ext; simp [and_comm], Finset.sum_filter]
  simp

/-- Every single-coordinate move leaves at least one of the two disjoint pair rates unchanged. -/
lemma mixedMove (H : History d) (S : Finset (Fin n)) (t : ℝ) (x : Config n d)
    (f : Test n d) (hac : a ≠ c) (hav : a ≠ v) (hbc : b ≠ c) (hbv : b ≠ v) :
    let A := rate H a b
    let B := rate H c v
    A t x * movement H (S.erase b) t ((B*f) t) x +
      B t x * movement H (S.erase v) t ((A*f) t) x -
      A t x * (B t x * movement H ((S.erase b).erase v) t (f t) x) -
      movement H S t ((A*(B*f)) t) x = 0 := by
  dsimp only [movement]
  simp only [eraseAsSum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : l = c ∨ l = v
  · have ha : a ≠ l := by rcases hl with rfl|rfl <;> assumption
    have hb : b ≠ l := by rcases hl with rfl|rfl <;> assumption
    have he (i) : rate H a b t (Function.update x l i) = rate H a b t x := by
      simp [rate,ha,hb]
    by_cases hv : l = v
    all_goals
      simp only [he, Pi.mul_apply,hb.symm,ite_false]
      simp only [hv,ite_true,ite_false,Finset.mul_sum,
        mul_zero,add_zero,sub_zero,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intros; ring
  · replace hl := not_or.mp hl
    have he (i) : rate H c v t (Function.update x l i) = rate H c v t x := by
      simp [rate,Ne.symm hl.1,Ne.symm hl.2]
    by_cases hb : l = b
    all_goals
      simp only [he, Pi.mul_apply,hl.2,ite_false]
      simp only [hb,ite_true,ite_false,Finset.mul_sum,
        mul_zero,zero_add,sub_zero,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      apply Finset.sum_eq_zero; intros; ring

def four (H : History d) (a b c v : Fin n) : Test n d :=
  rate H a b * rate H c v * rate H b v

/-- Combine both orders of differentiation and merger insertion. Only the mixed loss survives. -/
lemma cancelGen (H : History d) {f : Test n d} (hf : Smooth f)
    (hb : b ∈ S) (hv : v ∈ S) (hac : a ≠ c) (hav : a ≠ v) (hbc : b ≠ c) (hbv : b ≠ v)
    {t : ℝ} (ht : 0 < t) (x : Config n d) :
    let A := rate H a b
    let B := rate H c v
    (A * gen H (S.erase b) (B*f) + B * gen H (S.erase v) (A*f) -
      A * (B * gen H ((S.erase b).erase v) f) - gen H S (A*(B*f))) t x =
      (four H a b c v * f) t x := by
  have da := (rateS H a b).diff x ht
  have db := (rateS H c v).diff x ht
  have df := hf.diff x ht
  have m := mixedMove H S t x f hac hav hbc hbv
  dsimp only at m
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,gen,four]
  rw [deriv_fun_mul da (db.fun_mul df),deriv_fun_mul db df,deriv_fun_mul da df,
    ← mixedKill H x t hb hv hbv]
  simp only [Pi.mul_apply] at m
  linarith only [m]

lemma Matched.fourRule [NeZero d] [NeZero e] {A : History d} {B : History e}
    {f : Test n d} {g : Test n e}
    (h : Matched A B ((S.erase b).erase v) f g) (hf : Smooth f) (hg : Smooth g)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hv : v ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hav : a ≠ v) (hbc : b ≠ c) (hbv : b ≠ v) (hcv : c ≠ v) :
    Matched A B S (four A a b c v * f) (four B a b c v * g) := by
  have hc' := Finset.mem_erase.mpr ⟨hbc.symm,hc⟩
  have hv' := Finset.mem_erase.mpr ⟨hbv.symm,hv⟩
  have ha' := Finset.mem_erase.mpr ⟨hav,ha⟩
  have hb' := Finset.mem_erase.mpr ⟨hbv,hb⟩
  have k := h.insert hc' hv' hcv hf.reg hg.reg
  have l := (show Matched A B ((S.erase v).erase b) f g by
    rw [Finset.erase_right_comm]; exact h).insert ha' hb' hab hf.reg hg.reg
  have p := (rateS A c v).mul hf
  have q := (rateS B c v).mul hg
  have r := (rateS A a b).mul hf
  have s := (rateS B a b).mul hg
  have m1 := (k.genRule p q).insert ha hb hab (genC _ _ p) (genC _ _ q)
  have m2 := (l.genRule r s).insert hc hv hcv (genC _ _ r) (genC _ _ s)
  have m3 := ((h.genRule hf hg).insert hc' hv' hcv (genC _ _ hf) (genC _ _ hg)).insert
    ha hb hab ((rateS _ _ _).reg.mul (genC _ _ hf)) ((rateS _ _ _).reg.mul (genC _ _ hg))
  have m4 := (k.insert ha hb hab p.reg q.reg).genRule
    ((rateS _ _ _).mul p) ((rateS _ _ _).mul q)
  intro w hw he t ht
  have hp := (legalTime hw).trans_lt ht
  have eq := (((m1.add m2).sub m3).sub m4) w hw he t ht
  simpa only [obs,cancelGen A hf hb hv hac hav hbc hbv hp,
    cancelGen B hg hb hv hac hav hbc hbv hp] using eq
end

section
variable {n d e k : ℕ}

/-- The first two ranges index rows and columns. The other two supply the extra labels
for the four-line operation at all indices except the last. -/
abbrev Slots (k : ℕ) := (Fin (k+1) ⊕ Fin (k+1)) ⊕ (Fin k ⊕ Fin k)
abbrev Layout (n k : ℕ) := Slots k ↪ Fin n

variable (L : Layout n k)

def leftL (i : Fin (k+1)) := L (.inl (.inl i))
def rightL (i : Fin (k+1)) := L (.inl (.inr i))
def extraL (i : Fin k) := L (.inr (.inl i))
def extraR (i : Fin k) := L (.inr (.inr i))

def block (H : History d) (i : Fin k) : Test n d :=
  four H (leftL L i.castSucc) (extraL L i) (rightL L i.castSucc) (extraR L i)

def mat (H : History d) (t z : ℝ) (X Y : Fin (k+1) → Fin d) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i j => pairRate H t (X i) (Y j) + z

def detTest (H : History d) (z : ℝ) : Test n d :=
  fun t x => (mat H t z (x ∘ leftL L) (x ∘ rightL L)).det

def blocks (H : History d) (I : Finset (Fin k)) : Test n d :=
  fun t x => ∏ i ∈ I, block L H i t x

def permTest (H : History d) (z : ℝ) (σ : Equiv.Perm (Fin (k+1)))
    (I : Finset (Fin (k+1))) : Test n d :=
  fun t x => ∏ i ∈ I, (rate H (leftL L (σ i)) (rightL L i) t x + z)

variable [NeZero d] [NeZero e] {A : History d} {B : History e}
  {S : Finset (Fin n)} {f : Test n d} {g : Test n e}

def Visible (A : History d) (B : History e) (S : Finset (Fin n))
    (f : Test n d) (g : Test n e) :=
  Matched A B S f g ∧ Smooth f ∧ Smooth g

lemma Matched.scale (h : Matched A B S f g) (z : ℝ) :
    Matched A B S (fun t x => z*f t x) (fun t x => z*g t x) := by
  intro l hl he t ht
  simpa only [obs,Finset.mul_sum,mul_left_comm z] using
    congrArg (z * ·) (h l hl he t ht)

lemma permVisible (hlaw : SameTreeLaw n A B) (z : ℝ) (σ : Equiv.Perm (Fin (k+1)))
    (I : Finset (Fin (k+1))) (hs : ∀ i ∈ I, leftL L (σ i) ∈ S ∧ rightL L i ∈ S) :
    Visible A B S (permTest L A z σ I) (permTest L B z σ I) := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    unfold permTest
    simp only [Finset.prod_empty]
    refine ⟨?_,fun x => contDiffOn_const,fun x => contDiffOn_const⟩
    intro l h _ t ht
    simpa [obs,treeDensity] using hlaw l h t ht
  | @insert i I hi ih =>
    have h := ih (S := S) fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have h' := ih (S := S.erase (rightL L i)) fun j hj => by
      obtain ⟨ha,hb⟩ := hs j (Finset.mem_insert_of_mem hj)
      exact ⟨Finset.mem_erase.mpr ⟨by simp [leftL,rightL],ha⟩,
        Finset.mem_erase.mpr ⟨by simp [rightL,show j ≠ i from by rintro rfl; contradiction],hb⟩⟩
    obtain ⟨ha,hb⟩ := hs i (Finset.mem_insert_self _ _)
    have hm := h'.1.insert ha hb (by simp [leftL,rightL]) h.2.1.reg h.2.2.reg
    have step (H : History d) := rateS H (leftL L (σ i)) (rightL L i)
    refine ⟨?_,?_,?_⟩
    · intro l hl he t ht
      simpa only [obs,permTest,Finset.prod_insert hi,add_mul,Pi.add_apply,Pi.mul_apply] using
        (hm.add (h.1.scale z)) l hl he t ht
    · intro x
      simp only [permTest,Finset.prod_insert hi]
      exact ((step A x).add contDiffOn_const).mul (h.2.1 x)
    · intro x
      simp only [permTest,Finset.prod_insert hi]
      exact (((rateS B _ _ x).add contDiffOn_const)).mul (h.2.2 x)

lemma detVisible (hlaw : SameTreeLaw n A B) (z : ℝ)
    (hs : ∀ i, leftL L i ∈ S ∧ rightL L i ∈ S) :
    Visible A B S (detTest L A z) (detTest L B z) := by
  have hp (σ : Equiv.Perm (Fin (k+1))) := permVisible L hlaw z σ Finset.univ
    (S := S) fun i _ => ⟨(hs _).1,(hs _).2⟩
  refine ⟨?_,?_,?_⟩
  · intro l h he t ht
    simp only [obs,detTest,Matrix.det_apply',Finset.mul_sum]
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := Config n e))]
    apply Finset.sum_congr rfl
    intro σ _
    exact ((hp σ).1.scale (↑↑(Equiv.Perm.sign σ) : ℝ)) l h he t ht
  · intro x
    simp only [detTest, Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul ((hp σ).2.1 x)
  · intro x
    simp only [detTest, Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul ((hp σ).2.2 x)

/-- Generalizing S keeps any spectator labels active during both finite inductions. -/
lemma blocksVisible (hlaw : SameTreeLaw n A B) (z : ℝ) (I : Finset (Fin k))
    (hs : ∀ i, leftL L i ∈ S ∧ rightL L i ∈ S)
    (hx : ∀ i ∈ I, extraL L i ∈ S ∧ extraR L i ∈ S) :
    Visible A B S (blocks L A I * detTest L A z) (blocks L B I * detTest L B z) := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    have he {m : ℕ} (H : History m) : blocks L H ∅ = 1 := by
      funext t x; simp [blocks]
    rw [he,he,one_mul,one_mul]
    exact detVisible L hlaw z hs
  | @insert i I hi ih =>
    obtain ⟨hb,hv⟩ := hx i (Finset.mem_insert_self _ _)
    have h := ih (S := (S.erase (extraL L i)).erase (extraR L i)) (by
      intro j
      simp [leftL,rightL,extraL,extraR] at hs ⊢
      exact hs j) (by
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      have hj' := hx j (Finset.mem_insert_of_mem hj)
      simp [extraL,extraR,hji] at hj' ⊢
      exact hj')
    have he {m : ℕ} (H : History m) :
        blocks L H (insert i I) * detTest L H z =
          block L H i * (blocks L H I * detTest L H z) := by
      funext t x; simp [blocks,Finset.prod_insert hi,mul_assoc]
    rw [he,he]
    have hsm {m : ℕ} (H : History m) : Smooth (block L H i) :=
      ((rateS _ _ _).mul (rateS _ _ _)).mul (rateS _ _ _)
    refine ⟨?_,(hsm A).mul h.2.1,(hsm B).mul h.2.2⟩
    apply h.1.fourRule h.2.1 h.2.2 (hs i.castSucc).1 hb (hs i.castSucc).2 hv <;>
      simp [leftL,rightL,extraL,extraR]
end

section
variable {n d k : ℕ} {H : History d} {t z : ℝ}
  {X Y : Fin (k+1) → Fin d}

lemma matInj (h : (mat H t z X Y).det ≠ 0) :
    Function.Injective X ∧ Function.Injective Y := by
  constructor
  · intro i j hEq
    by_contra hne
    apply h (Matrix.det_zero_of_row_eq hne ?_)
    funext l
    simp [mat,hEq]
  · intro i j hEq
    by_contra hne
    apply h (Matrix.det_zero_of_column_eq hne ?_)
    intro l
    simp [mat,hEq]

lemma matZero (H : History d) (t : ℝ) (hi : Function.Injective X) :
    (mat H t 0 X X).det = ∏ i, H.c (X i) t := by
  have he : mat H t 0 X X = Matrix.diagonal (fun i => H.c (X i) t) := by
    ext i j
    simp [mat,pairRate,hi.eq_iff, Matrix.diagonal_apply]
  rw [he,Matrix.det_diagonal]

/-- Factor out the diagonal and evaluate the remaining rank-one perturbation. -/
lemma matOne (H : History d) (ht : 0 ≤ t) (hi : Function.Injective X) :
    (mat H t 1 X X).det =
      (mat H t 0 X X).det * (1 + ∑ i, (H.c (X i) t)⁻¹) := by
  let r := fun i => H.c (X i) t
  have he : mat H t 1 X X = Matrix.diagonal r *
      (1 + Matrix.replicateCol Unit (fun i => (r i)⁻¹) *
        Matrix.replicateRow Unit (fun _ => (1 : ℝ))) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp [mat,pairRate,hi.eq_iff, Matrix.one_apply, Matrix.mul_apply,r,
      mul_add,(H.c_pos _ t ht).ne']
  rw [he,Matrix.det_mul,Matrix.det_diagonal, Matrix.det_one_add_replicateCol_mul_replicateRow,
    matZero H t hi]
  simp [dotProduct,r]

lemma sameLists (hi : Function.Injective X) (hp : ∀ i : Fin k, X i.castSucc = Y i.castSucc)
    (he : ∃ i, Y i = X (Fin.last k)) : X = Y := by
  have hl : X (Fin.last k) = Y (Fin.last k) := by
    obtain ⟨i,hi'⟩ := he
    revert hi'
    refine Fin.lastCases (fun h => h.symm) (fun j h => ?_) i
    exact (Fin.castSucc_ne_last j (hi ((hp j).trans h))).elim
  funext i
  exact Fin.lastCases (motive := fun j => X j = Y j) hl hp i

lemma matAgree (h : (mat H t 0 X Y).det ≠ 0)
    (hp : ∀ i : Fin k, X i.castSucc = Y i.castSucc) : X = Y := by
  apply sameLists (matInj h).1 hp
  by_contra hn
  apply h (Matrix.det_eq_zero_of_row_eq_zero (Fin.last k) ?_)
  intro j
  simp [mat,pairRate,show X (Fin.last k) ≠ Y j from fun e => hn ⟨j,e.symm⟩]

lemma pairNN (H : History d) (ht : 0 ≤ t) (i j) : 0 ≤ pairRate H t i j := by
  unfold pairRate
  split
  · exact (H.c_pos _ _ ht).le
  · exact le_rfl

lemma pairEq {i j} (h : pairRate H t i j ≠ 0) : i = j := by
  by_contra he
  simp [pairRate,he] at h

variable (L : Layout n k) [NeZero d]

def mass (H : History d) (t : ℝ) (x : Config n d) :=
  free H n t x * blocks L H Finset.univ t x

def score (H : History d) (t z : ℝ) :=
  ∑ x, mass L H t x * detTest L H z t x

lemma scoreEq {e : ℕ} [NeZero e] {A : History d} {B : History e}
    (law : SameTreeLaw n A B) (ht : 0 < t) (z : ℝ) :
    score L A t z = score L B t z := by
  have h := (blocksVisible L law z Finset.univ (S := Finset.univ)
    (by simp) (by simp)).1 [] trivial rfl t ht
  simpa only [score,mass,free,obs,Pi.mul_apply,mul_assoc] using h

lemma massNN (H : History d) (ht : 0 ≤ t) (x : Config n d) :
    0 ≤ mass L H t x :=
  mul_nonneg (freeNN H x ht) (Finset.prod_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pairNN H ht _ _) (pairNN H ht _ _)) (pairNN H ht _ _))

/-- A nonzero contribution forces agreement of the row and column locations up to the last index. -/
lemma massInfo (ht : 0 ≤ t) {x : Config n d} (h : mass L H t x ≠ 0) :
    (∀ a, x a ∈ reached H t) ∧
    ∀ i : Fin k, (x ∘ leftL L) i.castSucc = (x ∘ rightL L) i.castSucc := by
  obtain ⟨hf,hb⟩ := mul_ne_zero_iff.mp h
  refine ⟨(support H ht x).mp ((freeNN H x ht).lt_of_ne hf.symm),fun i => ?_⟩
  unfold blocks at hb
  have hi := Finset.prod_ne_zero_iff.mp hb i (Finset.mem_univ _)
  simp only [block,four,Pi.mul_apply,rate,mul_ne_zero_iff] at hi
  exact (pairEq hi.1.1).trans ((pairEq hi.2).trans (pairEq hi.1.2).symm)

lemma termNN (H : History d) (ht : 0 ≤ t) (x : Config n d) :
    0 ≤ mass L H t x * detTest L H 0 t x := by
  by_cases hm : mass L H t x = 0
  · simp [hm]
  apply mul_nonneg (massNN L H ht x)
  unfold detTest
  by_cases hd : (mat H t 0 (x ∘ leftL L) (x ∘ rightL L)).det = 0
  · exact hd.ge
  rw [← matAgree hd (massInfo L ht hm).2, matZero H t (matInj hd).1]
  exact Finset.prod_nonneg fun i _ => (H.c_pos _ _ ht).le

lemma witness (H : History d) (ht : 0 ≤ t) (h : k+1 ≤ (reached H t).card) :
    ∃ x, 0 < mass L H t x * detTest L H 0 t x := by
  obtain ⟨j⟩ : Nonempty (Fin (k+1) ↪ ↥(reached H t)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let values : Slots k → ↥(reached H t) :=
    Sum.elim (Sum.elim j j) (Sum.elim (fun i => j i.castSucc) (fun i => j i.castSucc))
  let y := Function.extend L values (fun _ => j 0)
  let x : Config n d := fun a => (y a).val
  have he (a) : x (L a) = (values a).val :=
    congrArg Subtype.val (L.injective.extend_apply values (fun _ => j 0) a)
  let X := fun i => (j i).val
  have ha : x ∘ leftL L = X := funext fun i => he _
  have hb : x ∘ rightL L = X := funext fun i => he _
  have hj : Function.Injective X := fun _ _ e => j.injective (Subtype.ext e)
  refine ⟨x,mul_pos (mul_pos ((support H ht x).mpr fun a => (y a).property) ?_) ?_⟩
  · unfold blocks
    apply Finset.prod_pos
    intro i _
    simp only [block,four,rate,Pi.mul_apply,leftL,rightL,extraL,extraR,he,values,
      Sum.elim_inl, Sum.elim_inr, pairRate,ite_true]
    exact mul_pos (mul_pos (H.c_pos _ _ ht) (H.c_pos _ _ ht)) (H.c_pos _ _ ht)
  · unfold detTest
    rw [ha,hb,matZero H t hj]
    exact Finset.prod_pos fun _ _ => H.c_pos _ _ ht

/-- The unshifted determinant detects whether there are at least k+1 reached communities. -/
lemma scorePos (H : History d) (ht : 0 ≤ t) :
    0 < score L H t 0 ↔ k+1 ≤ (reached H t).card := by
  unfold score
  rw [Finset.sum_pos_iff_of_nonneg (fun x _ => termNN L H ht x)]
  constructor
  · rintro ⟨x,_,hx⟩
    obtain ⟨hm,hd⟩ := mul_ne_zero_iff.mp hx.ne'
    have hi := (matInj hd).1
    have hs : Finset.univ.image (x ∘ leftL L) ⊆ reached H t :=
      Finset.image_subset_iff.mpr fun _ _ => (massInfo L ht hm).1 _
    simpa [Finset.card_image_of_injective _ hi] using Finset.card_le_card hs
  · intro h
    obtain ⟨x,hx⟩ := witness L H ht h
    exact ⟨x,Finset.mem_univ _,hx⟩

lemma fullImage (h : k+1 = (reached H t).card) (hi : Function.Injective X)
    (hx : ∀ i, X i ∈ reached H t) : Finset.univ.image X = reached H t := by
  apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr (fun i _ => hx i))
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin, h]

lemma matFull (ht : 0 ≤ t) (h : k+1 = (reached H t).card)
    (hx : ∀ i, X i ∈ reached H t) (hy : ∀ i, Y i ∈ reached H t)
    (hp : ∀ i : Fin k, X i.castSucc = Y i.castSucc) :
    (mat H t 1 X Y).det = (mat H t 0 X Y).det * (1 + sizeSum H t (reached H t)) := by
  by_cases hi : Function.Injective X ∧ Function.Injective Y
  · have hY := fullImage h hi.2 hy
    have he : X = Y := by
      apply sameLists hi.1 hp
      have hm := hx (Fin.last k)
      rw [← hY,Finset.mem_image] at hm
      obtain ⟨i,_,he⟩ := hm
      exact ⟨i,he⟩
    rw [← he,matOne H ht hi.1,sizeSum,← fullImage h hi.1 hx,
      Finset.sum_image hi.1.injOn]
  · have hz (z : ℝ) : (mat H t z X Y).det = 0 := by
      by_contra hn
      exact hi (matInj hn)
    rw [hz,hz,zero_mul]

/-- At the detected count the two injective lists exhaust the same reached set. -/
lemma scoreSize (H : History d) (ht : 0 ≤ t) (h : k+1 = (reached H t).card) :
    score L H t 1 = score L H t 0 * (1 + sizeSum H t (reached H t)) := by
  unfold score
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hm : mass L H t x = 0
  · simp [hm]
  obtain ⟨hx,hp⟩ := massInfo L ht hm
  rw [mul_assoc]
  exact congrArg (mass L H t x * ·) (matFull ht h
    (X := x ∘ leftL L) (Y := x ∘ rightL L) (fun _ => hx _) (fun _ => hx _) hp)
end

lemma layoutExists {k D : ℕ} (h : k+1 ≤ D) : Nonempty (Layout (4*D-2) k) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Slots,Fintype.card_sum,Fintype.card_fin]
  omega

lemma reachedBounds {d D : ℕ} [NeZero d] (H : History d) (hd : d ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < (reached H t).card ∧ (reached H t).card ≤ D := by
  refine ⟨Finset.card_pos.mpr ⟨0,zeroReached H ht⟩,?_⟩
  exact (Finset.card_le_univ _).trans ((Fintype.card_fin d).trans_le hd)

lemma identifyPositive {D d e : ℕ} [NeZero d] [NeZero e]
    (A : History d) (B : History e) (hd : d ≤ D) (he : e ≤ D)
    (hlaw : SameTreeLaw (4 * D - 2) A B) (t : ℝ) (ht : 0 < t) :
    (reached A t).card = (reached B t).card ∧
      sizeSum A t (reached A t) = sizeSum B t (reached B t) := by
  obtain ⟨ha,ha'⟩ := reachedBounds A hd ht.le
  obtain ⟨hb,hb'⟩ := reachedBounds B he ht.le
  have eq (k : ℕ) (hk : k+1 ≤ D) :
      k+1 ≤ (reached A t).card ↔ k+1 ≤ (reached B t).card := by
    obtain ⟨L⟩ := layoutExists hk
    rw [← scorePos L A ht.le,← scorePos L B ht.le,scoreEq L hlaw ht]
  let k := (reached A t).card - 1
  have hk : k+1 = (reached A t).card := Nat.sub_add_cancel ha
  have hk' := hk.trans_le ha'
  have hc : (reached A t).card = (reached B t).card := by
    have h₁ := (eq k hk').mp hk.le
    have h₂ := (eq ((reached B t).card - 1) (by omega)).mpr (by omega)
    omega
  obtain ⟨L⟩ := layoutExists hk'
  have hp := (scorePos L A ht.le).mpr hk.le
  have hs := scoreEq L hlaw ht 1
  rw [scoreSize L A ht.le hk,scoreSize L B ht.le (hk.trans hc),← scoreEq L hlaw ht 0] at hs
  exact ⟨hc,add_left_cancel (mul_left_cancel₀ hp.ne' hs)⟩

lemma totalCont {d : ℕ} (H : History d) :
    ContinuousOn (fun u => sizeSum H u Finset.univ) (Ici 0) :=
  continuousOn_finsetSum _ fun i _ =>
    (H.c_cont i).inv₀ fun u hu => (H.c_pos i u hu).ne'

/-- C. With d known and direct access from the sampling community, the labelled
tree law of 4d-2 contemporaneous lines determines the total size at every time. -/
theorem total_identified {d : ℕ} [NeZero d] (A B : History d)
    (hA : Direct A) (hB : Direct B) (hlaw : SameTreeLaw (4 * d - 2) A B) :
    ∀ t : ℝ, 0 ≤ t → sizeSum A t Finset.univ = sizeSum B t Finset.univ := by
  intro t ht
  have hsub : Ioi t ⊆ Ici (0 : ℝ) := fun u hu => ht.trans (le_of_lt hu)
  apply tendsto_nhds_unique_of_eventuallyEq
    (((totalCont A) t ht).mono hsub) (((totalCont B) t ht).mono hsub)
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hp := ht.trans_lt (show t < u from hu)
  have hs := (identifyPositive A B le_rfl le_rfl hlaw u hp).2
  rw [reachedAll A hA hp,reachedAll B hB hp] at hs
  exact hs

/-- D. With at most D communities and no direct access assumption, the same
sample bound identifies the number and combined size of the reached communities
at each positive time, even if the two community counts differ. -/
theorem reached_identified {D d e : ℕ} [NeZero d] [NeZero e]
    (A : History d) (B : History e) (hd : d ≤ D) (he : e ≤ D)
    (hlaw : SameTreeLaw (4 * D - 2) A B) :
    ∀ t : ℝ, 0 < t → (reached A t).card = (reached B t).card ∧
      sizeSum A t (reached A t) = sizeSum B t (reached B t) := by
  exact identifyPositive A B hd he hlaw

end FamilyLines
