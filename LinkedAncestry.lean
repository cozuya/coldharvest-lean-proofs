module
public import Mathlib
@[expose] public section
noncomputable section

namespace LinkedAncestry

/-- Instantaneous backward rates. The merger rates are `a` in A and `d` in B.
The movement rates are `m` from A to B and `n` from B to A, per lineage.
A lineage carrying both positions splits at rate `r * q` at spacing `r`. -/
structure Rates where
  a : ℝ
  d : ℝ
  m : ℝ
  n : ℝ
  q : ℝ

/-- Smoothness of a real curve, using extensions past the observation interval. -/
def SmoothCurve (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ContDiff ℝ k f

/-- A smooth rate that is strictly positive throughout the observation interval. -/
def PositiveRate (L : ℝ) (f : ℝ → ℝ) : Prop :=
  SmoothCurve f ∧ ∀ t ∈ Set.Icc 0 L, 0 < f t

/-- The five rates are smooth and strictly positive on the closed interval. -/
structure Admissible (L : ℝ) (h : ℝ → Rates) : Prop where
  a_pos : PositiveRate L (fun t => (h t).a)
  d_pos : PositiveRate L (fun t => (h t).d)
  m_pos : PositiveRate L (fun t => (h t).m)
  n_pos : PositiveRate L (fun t => (h t).n)
  q_pos : PositiveRate L (fun t => (h t).q)

/-- Generator for an unresolved pair at one position, in order AA, AB, BB.
Merger removes the pair from these three states. -/
def pairQ (c : Rates) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(2 * c.m + c.a), 2 * c.m, 0;
     c.n, -(c.n + c.m), c.m;
     0, 2 * c.n, -(2 * c.n + c.d)]

/-- Resolution rates of a single pair in states AA, AB, BB. -/
def hazard (c : Rates) : Fin 3 → ℝ := ![c.a, 0, c.d]

/-- Generator on test functions while neither position has resolved.
Copies within a position are unordered. The two positions are interchangeable.
The state order is as follows.
0,1,2 are two double carriers in AA, AB, BB.
3,4,5 are a double in A and two singles in AA, AB, BB.
6,7,8 are a double in B and two singles in AA, AB, BB.
9,10,11,12,13,14 are four singles, with the two pairs respectively in
(AA,AA), (AA,AB), (AA,BB), (AB,AB), (AB,BB), (BB,BB).
A double carries both positions. The two singles in a three-lineage state
carry different positions. Each term `rate * (y j - y i)` is an event
from i to j. A term `-rate * y i` removes the state upon resolution.
Disjoint material can merge, including all four cross-position choices
in a four-lineage state. -/
def linkedQ (c : Rates) (r : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
  let a := c.a
  let d := c.d
  let m := c.m
  let n := c.n
  let b := r * c.q
  ![2*m*(y 1-y 0) + 2*b*(y 3-y 0) - a*y 0,
    m*(y 2-y 1) + n*(y 0-y 1) + b*(y 5-y 1) + b*(y 6-y 1),
    2*n*(y 1-y 2) + 2*b*(y 8-y 2) - d*y 2,
    m*(y 6-y 3) + 2*m*(y 4-y 3) + a*(y 0-y 3) + b*(y 9-y 3) - 2*a*y 3,
    m*(y 7-y 4) + m*(y 5-y 4) + n*(y 3-y 4) + b*(y 10-y 4) - a*y 4,
    m*(y 8-y 5) + 2*n*(y 4-y 5) + d*(y 1-y 5) + b*(y 12-y 5),
    n*(y 3-y 6) + 2*m*(y 7-y 6) + a*(y 1-y 6) + b*(y 12-y 6),
    n*(y 4-y 7) + n*(y 6-y 7) + m*(y 8-y 7) + b*(y 13-y 7) - d*y 7,
    n*(y 5-y 8) + 2*n*(y 7-y 8) + d*(y 2-y 8) + b*(y 14-y 8) - 2*d*y 8,
    4*m*(y 10-y 9) + 4*a*(y 3-y 9) - 2*a*y 9,
    2*m*(y 12-y 10) + m*(y 11-y 10) + n*(y 9-y 10) + 2*a*(y 4-y 10) - a*y 10,
    2*m*(y 13-y 11) + 2*n*(y 10-y 11) - (a+d)*y 11,
    2*m*(y 13-y 12) + 2*n*(y 10-y 12) + a*(y 5-y 12) + d*(y 6-y 12),
    2*n*(y 12-y 13) + n*(y 11-y 13) + m*(y 14-y 13) + 2*d*(y 7-y 13) - d*y 13,
    4*n*(y 13-y 14) + 4*d*(y 8-y 14) - 2*d*y 14]

/-- Flux resolving one specified position alone, weighted by `y` of the
remaining pair. The two orientations of a mixed state have equal weight.
This same column applies with the two positions interchanged. -/
def firstExit (c : Rates) (y : Fin 3 → ℝ) : Fin 15 → ℝ :=
  let a := c.a
  let d := c.d
  ![0, 0, 0, a*y 0, a*y 1/2, 0, 0, d*y 1/2, d*y 2,
    a*y 0, a*y 1/2, (a*y 2+d*y 0)/2, 0, d*y 1/2, d*y 2]

/-- A rate history and its ordinary finite-state forward equations.
`U` is the single-pair fundamental matrix. `V` solves the backward
matrix equation from the identity. `P r` starts with two double carriers
in A, for every positive spacing. Its equation is tested against every
fixed column. Only the equations on the observation interval are imposed. -/
structure Model (L : ℝ) where
  rate : ℝ → Rates
  allowed : Admissible L rate
  U : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  V : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  P : ℝ → ℝ → Fin 15 → ℝ
  U_smooth : ∀ i j, SmoothCurve (fun t => U t i j)
  V_smooth : ∀ i j, SmoothCurve (fun t => V t i j)
  P_smooth : ∀ r : ℝ, 0 < r → ∀ i, SmoothCurve (fun t => P r t i)
  U_zero : U 0 = 1
  V_zero : V 0 = 1
  P_zero : ∀ r : ℝ, 0 < r → P r 0 = fun i => if i = 0 then 1 else 0
  U_eq : ∀ t ∈ Set.Icc 0 L, ∀ i j,
    HasDerivAt (fun s => U s i j) ((U t * pairQ (rate t)) i j) t
  V_eq : ∀ t ∈ Set.Icc 0 L, ∀ i j,
    HasDerivAt (fun s => V s i j) (-(pairQ (rate t) * V t) i j) t
  P_eq : ∀ r : ℝ, 0 < r → ∀ t ∈ Set.Icc 0 L, ∀ y : Fin 15 → ℝ,
    HasDerivAt (fun s => dotProduct (P r s) y)
      (dotProduct (P r t) (linkedQ (rate t) r y)) t

/-- Density along the diagonal of the two ancestry times. -/
def simultaneous {L : ℝ} (M : Model L) (r t : ℝ) : ℝ :=
  M.P r t 0 * (M.rate t).a + M.P r t 2 * (M.rate t).d

/-- For s < t, the density of (T₁,T₂) at (s,t), also its density at (t,s).
The second equality of orientations comes from interchange of the positions.
This is the density for each order separately. -/
def ordered {L : ℝ} (M : Model L) (r s t : ℝ) : ℝ :=
  dotProduct (M.P r s) (firstExit (M.rate s)
    (Matrix.mulVec (M.V s * M.U t) (hazard (M.rate t))))

/-- Density at s for one specified position resolving at s and the other
still unresolved at L. It applies to either choice of the first position. -/
def oneLater {L : ℝ} (M : Model L) (r s : ℝ) : ℝ :=
  dotProduct (M.P r s) (firstExit (M.rate s)
    (Matrix.mulVec (M.V s * M.U L) (fun _ => 1)))

/-- Both ancestry times are recorded as later than L. -/
def bothLater {L : ℝ} (M : Model L) (r : ℝ) : ℝ :=
  ∑ i : Fin 15, M.P r L i

/-- Equality of all components of the censored joint law at a known spacing.
Densities are compared on the open parts of their domains. -/
def SameLaw {L : ℝ} (M N : Model L) (r : ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 L, simultaneous M r t = simultaneous N r t) ∧
  (∀ s t : ℝ, 0 < s → s < t → t < L → ordered M r s t = ordered N r s t) ∧
  (∀ s ∈ Set.Ioo 0 L, oneLater M r s = oneLater N r s) ∧
  bothLater M r = bothLater N r

/-- Positive observed spacings with a finite accumulation point, possibly zero. -/
def Spacings (S : Set ℝ) : Prop :=
  (∀ r ∈ S, 0 < r) ∧
  ∃ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ r ∈ S, r ≠ x ∧ |r-x| < ε

section Foundations
open Set Metric Filter
open scoped NNReal Topology
/- A. Compact-interval existence gives a common step size for every initial
state. Uniqueness then lets us restrict a solution from any larger interval. -/
section LinearODE
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable (A : ℝ → E →L[ℝ] E)

def Solves (f : ℝ → E) (a b : ℝ) :=
  ∀ t ∈ Icc a b, HasDerivAt f (A t (f t)) t

omit [CompleteSpace E] in
lemma splice {f g : ℝ → E} {a b c : ℝ} (hf : Solves A f a b)
    (hg : Solves A g b c) (he : f b = g b) :
    ∃ h, Solves A h a c ∧ EqOn h f (Iic b) ∧ EqOn h g (Ici b) := by
  let h := fun t => if t ≤ b then f t else g t
  have hl : EqOn h f (Iic b) := fun _ ht => ite_eq_left ht
  have hr : EqOn h g (Ici b) := by
    intro t ht
    rcases eq_or_lt_of_le (show b ≤ t from ht) with rfl|ht'
    · exact (hl self_mem_Iic).trans he
    · exact ite_eq_right ht'.not_ge
  refine ⟨h, ?_, hl, hr⟩
  intro t ht
  rcases lt_trichotomy t b with l|rfl|r
  · rw [hl l.le]
    exact (hf t ⟨ht.1,l.le⟩).congr_of_eventuallyEq (eventually_of_mem (Iic_mem_nhds l) fun _ hx => hl hx)
  · have d := (hf t ⟨ht.1,le_rfl⟩).hasDerivWithinAt (s := Iic t) |>.congr (fun _ hx => hl hx) (hl self_mem_Iic)
    have e := (hg t ⟨le_rfl,ht.2⟩).hasDerivWithinAt (s := Ici t) |>.congr (fun _ hx => hr hx) (hr self_mem_Ici)
    rw [he] at d
    rw [hl self_mem_Iic, he]
    exact (d.union e).hasDerivAt (by simp)
  · rw [hr r.le]
    exact (hg t ⟨r.le,ht.2⟩).congr_of_eventuallyEq (eventually_of_mem (Ici_mem_nhds r) fun _ hx => hr hx)

omit [CompleteSpace E] in
lemma linear_bound (ha : Continuous A) (T : ℝ) :
    ∃ K : ℝ≥0, 1 ≤ (K : ℝ) ∧ ∀ t ∈ Icc (-T) T, ‖A t‖₊ ≤ K := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-T) T) ha.continuousOn
  refine ⟨C.toNNReal + 1, by simp, fun t ht => ?_⟩
  change ‖A t‖ ≤ ((C.toNNReal + 1 : ℝ≥0) : ℝ)
  simp only [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
  linarith [hC t ht, le_max_left C 0]

lemma local_linear (ha : Continuous A) (T : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc (-T) T, ∀ x : E, ∃ f, f s = x ∧ Solves A f (s-δ) (s+δ) := by
  obtain ⟨K,hK,hb⟩ := linear_bound A ha (T+1)
  let δ : ℝ := 1/(4*K)
  have kp : 0 < (K : ℝ) := by linarith
  have dp : 0 < δ := by unfold δ; positivity
  have ds : 2*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine ⟨δ,dp,?_⟩
  intro s hs x
  let u : Icc (s-2*δ) (s+2*δ) := ⟨s, by constructor <;> linarith⟩
  have hk : ∀ t ∈ Icc (s-2*δ) (s+2*δ), ‖A t‖₊ ≤ K := by
    intro t ht
    apply hb
    constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
  have pl : IsPicardLindelof (fun t => ⇑(A t)) u 0 (2*‖x‖₊) ‖x‖₊ (K*(2*‖x‖₊)) K := by
    constructor
    · exact fun t ht => ((A t).lipschitzWith.weaken (hk t ht)).lipschitzOnWith
    · exact fun y _ => (ha.clm_apply continuous_const).continuousOn
    · intro t ht y hy
      rw [mem_closedBall, dist_zero_right] at hy
      rw [NNReal.coe_mul]
      exact ((A t).le_opNorm y).trans (mul_le_mul (hk t ht : ‖A t‖ ≤ (K : ℝ)) hy
        (norm_nonneg _) K.coe_nonneg)
    · simp only [u, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnnorm,
        add_sub_cancel_left, sub_sub_cancel, max_self]
      unfold δ
      field_simp
      linarith
  obtain ⟨f,hf,hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := x) (by simp)
  refine ⟨f,hf,fun t ht => ?_⟩
  have a : s-2*δ < t := by linarith [ht.1]
  have b : t < s+2*δ := by linarith [ht.2]
  exact (hd t ⟨a.le,b.le⟩).hasDerivAt (Icc_mem_nhds a b)

lemma compact_linear (ha : Continuous A) (x : E) (T : ℝ) (ht : 0 ≤ T) :
    ∃ f, f 0 = x ∧ Solves A f (-T) T := by
  obtain ⟨δ,dp,step⟩ := local_linear A ha T
  have ex : ∀ n : ℕ, ∃ f, f 0 = x ∧ Solves A f (-min (n*δ) T) (min (n*δ) T) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨f,hf,hd⟩ := step 0 ⟨neg_nonpos.mpr ht, ht⟩ x
      simp only [Nat.cast_zero,zero_mul,min_eq_left ht,neg_zero]
      exact ⟨f,hf,fun t h => hd t ⟨by linarith [h.1],by linarith [h.2]⟩⟩
    | succ n ih =>
      obtain ⟨f,hf,hd⟩ := ih
      let b := min (n*δ) T
      have bp : 0 ≤ b := le_min (by positivity) ht
      have bt : b ≤ T := min_le_right _ _
      obtain ⟨g,hg,dg⟩ := step b ⟨by linarith,bt⟩ (f b)
      obtain ⟨j,hj,dj⟩ := step (-b) ⟨by linarith,by linarith⟩ (f (-b))
      obtain ⟨p,hp,pl,_⟩ := splice A hd (show Solves A g b (b+δ) from
        fun t h => dg t ⟨by linarith [h.1],h.2⟩) hg.symm
      obtain ⟨q,hq,_,qr⟩ := splice A (show Solves A j (-b-δ) (-b) from
        fun t h => dj t ⟨h.1,by linarith [h.2]⟩) hp
        (hj.trans (pl (show -b ≤ b by linarith)).symm)
      have bd : min (↑(n+1)*δ) T ≤ b+δ := by
        unfold b
        rw [← min_add_add_right, Nat.cast_succ, add_mul, one_mul]
        exact min_le_min le_rfl (by linarith)
      exact ⟨q, (qr (neg_nonpos.mpr bp)).trans ((pl bp).trans hf),
        fun t h => hq t ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  simpa only [min_eq_right ((div_lt_iff₀ dp).mp hn).le] using ex n

lemma global_linear (ha : ∀ k : ℕ, ContDiff ℝ k A) (x : E) :
    ∃ f : ℝ → E, f 0 = x ∧ (∀ k : ℕ, ContDiff ℝ k f) ∧
      ∀ t, HasDerivAt f (A t (f t)) t := by
  have hc := (ha 0).continuous
  choose g hg dg using fun u : ℝ => compact_linear A hc x (|u|+1) (by positivity)
  let f := fun t => g t t
  have df : ∀ t, HasDerivAt f (A t (f t)) t := by
    intro t
    have tt : t ∈ Ioo (-(|t|+1)) (|t|+1) := by
      rw [mem_Ioo, ← abs_lt]; linarith
    apply (dg t t (Ioo_subset_Icc_self tt)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds tt.1 tt.2] with s hs
    let b := min (|s|+1) (|t|+1)
    obtain ⟨K,_,hb⟩ := linear_bound A hc b
    have bs : b ≤ |s|+1 := min_le_left _ _
    have bt : b ≤ |t|+1 := min_le_right _ _
    have bp : 0 < b := by unfold b; positivity
    refine ODE_solution_unique_of_mem_Ioo (v := fun u => ⇑(A u)) (s := fun _ => univ)
      (fun u hu => ((A u).lipschitzWith.weaken (hb u (Ioo_subset_Icc_self hu))).lipschitzOnWith)
      (show (0:ℝ) ∈ Ioo (-b) b from ⟨neg_neg_of_pos bp,bp⟩)
      (fun u hu => ⟨dg s u ⟨by linarith [hu.1],by linarith [hu.2]⟩, trivial⟩)
      (fun u hu => ⟨dg t u ⟨by linarith [hu.1],by linarith [hu.2]⟩, trivial⟩)
      ((hg s).trans (hg t).symm) ?_
    rw [mem_Ioo, ← abs_lt]
    exact lt_min (by linarith) (abs_lt.mpr hs)
  refine ⟨f,hg 0,?_,df⟩
  have d : Differentiable ℝ f := fun t => (df t).differentiableAt
  intro k
  induction k with
  | zero => simpa using d.continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv f = fun t => A t (f t) from
      funext fun t => (df t).deriv]
    exact ⟨d,by simp,(ha k).clm_apply ih⟩
end LinearODE

lemma solve_row {ι : Type} [Fintype ι] (C : ℝ → Matrix ι ι ℝ)
    (hc : ∀ i j, SmoothCurve (fun t => C t i j)) (x : ι → ℝ) :
    ∃ f : ℝ → ι → ℝ, f 0 = x ∧ (∀ i, SmoothCurve (fun t => f t i)) ∧
      ∀ t i, HasDerivAt (fun s => f s i) (Matrix.vecMul (f t) (C t) i) t := by
  let p : ι → (ι → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let A := fun t => ∑ i, (p i).smulRight (C t i)
  have ha : ∀ k : ℕ, ContDiff ℝ k A := by
    intro k
    exact ContDiff.sum fun i _ => contDiff_const.smulRight
      (contDiff_pi.mpr fun j => hc i j k)
  obtain ⟨f,hf,hs,hd⟩ := global_linear A ha x
  refine ⟨f,hf,fun i k => contDiff_pi.mp (hs k) i,fun t => hasDerivAt_pi.mp ?_⟩
  rw [Matrix.vecMul_eq_sum]
  simpa only [A,p,sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply] using hd t

lemma dot_deriv {ι : Type} [Fintype ι] {f : ℝ → ι → ℝ} {z : ι → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun u => f u i) (z i) t) (y : ι → ℝ) :
    HasDerivAt (fun u => dotProduct (f u) y) (dotProduct z y) t :=
  HasDerivAt.fun_sum fun i _ => (hf i).mul_const _

variable {L : ℝ} {h : ℝ → Rates}

lemma pair_smooth (hh : Admissible L h) (i j : Fin 3) :
    SmoothCurve (fun t => pairQ (h t) i j) := by
  intro k
  have ha := hh.a_pos.1 k
  have hd := hh.d_pos.1 k
  have hm := hh.m_pos.1 k
  have hn := hh.n_pos.1 k
  fin_cases i <;> fin_cases j <;> simp [pairQ] <;> fun_prop

set_option maxHeartbeats 2000000 in
lemma linked_smooth (hh : Admissible L h) (r : ℝ) (y : Fin 15 → ℝ) (i : Fin 15) :
    SmoothCurve (fun t => linkedQ (h t) r y i) := by
  intro k
  have ha := hh.a_pos.1 k
  have hd := hh.d_pos.1 k
  have hm := hh.m_pos.1 k
  have hn := hh.n_pos.1 k
  have hq := hh.q_pos.1 k
  fin_cases i <;> simp [linkedQ] <;> fun_prop

set_option maxHeartbeats 3000000 in
def linkedLinear (c : Rates) (r : ℝ) : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) where
  toFun := linkedQ c r
  map_add' x y := by ext i; fin_cases i <;> simp [linkedQ] <;> ring
  map_smul' k x := by ext i; fin_cases i <;> simp [linkedQ] <;> ring

def linkedMatrix (c : Rates) (r : ℝ) : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.of fun i j => linkedQ c r (Pi.single j 1) i

lemma linked_action (c : Rates) (r : ℝ) (y : Fin 15 → ℝ) :
    Matrix.mulVec (linkedMatrix c r) y = linkedQ c r y := by
  have hy : ∑ j, y j • Pi.single j (1 : ℝ) = y := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change _ = linkedLinear c r y
  conv_rhs => rw [← hy, map_sum]
  ext i
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, linkedMatrix, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
/-- A. The model class is nonempty, and every admissible history has the
required solutions of the finite forward and backward equations. -/
theorem models_exist (L : ℝ) (hL : 0 < L) :
    Nonempty (Model L) ∧
    ∀ h : ℝ → Rates, Admissible L h → ∃ M : Model L, M.rate = h := by
  -- The global solver works for any horizon.
  clear hL
  suffices all : ∀ h : ℝ → Rates, Admissible L h → ∃ M : Model L, M.rate = h by
    have hp : PositiveRate L (fun _ => 1) :=
      ⟨fun _ => contDiff_const, fun _ _ => one_pos⟩
    obtain ⟨M,_⟩ := all (fun _ => ⟨1,1,1,1,1⟩) ⟨hp,hp,hp,hp,hp⟩
    exact ⟨⟨M⟩,all⟩
  intro h hh
  let I : Matrix (Fin 3) (Fin 3) ℝ := 1
  choose u hu su du using fun i => solve_row _ (pair_smooth hh) (I i)
  let C := fun t => Matrix.of fun i j => -pairQ (h t) j i
  have hc : ∀ i j, SmoothCurve (fun t => C t i j) := fun i j k => (pair_smooth hh j i k).neg
  choose v hv sv dv using fun j : Fin 3 => solve_row C hc (fun i => I i j)
  let w : Fin 15 → ℝ := fun i => if i = 0 then 1 else 0
  choose p hp sp dp using fun r : ℝ => solve_row (fun t => linkedMatrix (h t) r)
    (fun i j => linked_smooth hh r (Pi.single j 1) i) w
  let U := fun t => Matrix.of fun i j => u i t j
  let V := fun t => Matrix.of fun i j => v j t i
  refine ⟨⟨h,hh,U,V,p,su,fun i j => sv j i,fun r _ => sp r,?_,?_,fun r _ => hp r,
    fun t _ i j => du i t j,?_,?_⟩,rfl⟩
  · exact Matrix.ext fun i j => congrFun (hu i) j
  · exact Matrix.ext fun i j => congrFun (hv j) i
  · intro t _ i j
    have eq : Matrix.vecMul (v j t) (C t) i = -(pairQ (h t) * V t) i j := by
      simp [Matrix.vecMul, dotProduct, C, V, Matrix.mul_apply, mul_comm]
    rw [← eq]
    exact dv j t i
  · intro r _ t _ y
    rw [← linked_action, Matrix.dotProduct_mulVec]
    exact dot_deriv (dp r t) y

/- B. Recover the jets by differentiating only on the open observation
interval, then use continuity at the sampling time. The first identities also
apply to smooth histories. -/
lemma at_left {f g : ℝ → ℝ} {a b : ℝ} (lt : a < b) (hf : Continuous f) (hg : Continuous g)
    (he : EqOn f g (Ioo a b)) : f a = g a :=
  he.closure hf hg (by rw [closure_Ioo lt.ne]; exact ⟨le_rfl,lt.le⟩)

lemma eq_diff {f g u v : ℝ → ℝ} {a b : ℝ} (he : EqOn f g (Ioo a b))
    (hf : ∀ t ∈ Ioo a b, HasDerivAt f (u t) t)
    (hg : ∀ t ∈ Ioo a b, HasDerivAt g (v t) t) :
    EqOn u v (Ioo a b) := by
  intro t ht
  exact ((hf t ht).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ht)
    fun _ hx => (he hx).symm)).unique (hg t ht)

lemma inv_pair (M : Model L) (hL : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    M.V t * M.U t = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  let f := fun t => (M.U t * M.V t) i j
  have hf : Continuous f := by
    simp only [f, Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ =>
      ((M.U_smooth i k 0).continuous.mul (M.V_smooth k j 0).continuous)
  have df : ∀ s ∈ Ioo 0 L, HasDerivAt f 0 s := by
    intro s hs
    have e := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
      (M.U_eq s (Ioo_subset_Icc_self hs) i k).fun_mul (M.V_eq s (Ioo_subset_Icc_self hs) k j))
    rw [Finset.sum_add_distrib] at e
    simp only [mul_neg,Finset.sum_neg_distrib, ← Matrix.mul_apply, mul_assoc, add_neg_cancel] at e
    exact e
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hL
  have eq : EqOn f (fun _ => f x) (Ioo 0 L) := fun _ hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u h => (df u h).differentiableAt.differentiableWithinAt)
      (fun u h => (df u h).deriv) hu hx
  have eq' := eq.closure hf continuous_const
  rw [closure_Ioo hL.ne] at eq'
  exact (eq' ht).trans ((eq' (left_mem_Icc.mpr hL.le)).symm.trans (by simp [f,M.U_zero,M.V_zero]))

def diagCol (c : Rates) : Fin 15 → ℝ :=
  ![c.a,0,c.d,0,0,0,0,0,0,0,0,0,0,0,0]

lemma simultaneous_col (M : Model L) (r t : ℝ) :
    simultaneous M r t = dotProduct (M.P r t) (diagCol (M.rate t)) := by
  simp [dotProduct, Fin.sum_univ_succ, diagCol, simultaneous]

lemma pc (M : Model L) {r : ℝ} (hr : 0 < r) (y : Fin 15 → ℝ) :
    Continuous fun t => dotProduct (M.P r t) y :=
  continuous_finsetSum _ fun i _ => (M.P_smooth r hr i 0).continuous.mul continuous_const

lemma p0 (M : Model L) {r : ℝ} (hr : 0 < r) (y : Fin 15 → ℝ) :
    dotProduct (M.P r 0) y = y 0 := by simp [M.P_zero r hr,dotProduct]

lemma utest (M : Model L) (y : Fin 3 → ℝ) (i : Fin 3) :
    Continuous fun t => (M.U t).mulVec y i :=
  by
    change Continuous fun t => ∑ j, M.U t i j * y j
    exact continuous_finsetSum _ fun j _ => (M.U_smooth i j 0).continuous.mul continuous_const

lemma udiff (M : Model L) (y : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (fun s => (M.U s).mulVec y i)
      ((M.U t).mulVec ((pairQ (M.rate t)).mulVec y) i) t := by
  rw [Matrix.mulVec_mulVec]
  exact dot_deriv (M.U_eq t ht i) y

lemma exit_cont (c : Rates) (y : ℝ → Fin 3 → ℝ)
    (hy : ∀ i, Continuous fun t => y t i) (i : Fin 15) :
    Continuous fun t => firstExit c (y t) i := by
  fin_cases i <;> simp [firstExit] <;> fun_prop

lemma exits_cont (M : Model L) (r s : ℝ) (c : Rates) :
    Continuous fun t => dotProduct (M.P r s) (firstExit c ((M.V s * M.U t).mulVec (hazard c))) := by
  have u := fun i => utest M (hazard c) i
  have v : ∀ i, Continuous fun t => (M.V s * M.U t).mulVec (hazard c) i := by
    intro i
    simp only [← Matrix.mulVec_mulVec]
    change Continuous fun t => ∑ j, M.V s i j * (M.U t).mulVec (hazard c) j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (u j)
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul continuous_const
  exact exit_cont _ _ v i

lemma test_vary (M : Model L) {r : ℝ} (hr : 0 < r) (hL : 0 < L)
    (y : ℝ → Fin 15 → ℝ) (dy : ∀ i, DifferentiableAt ℝ (fun s => y s i) 0)
    (hy : ∀ s, y s 0 = 0) :
    HasDerivAt (fun s => dotProduct (M.P r s) (y s))
      (linkedQ (M.rate 0) r (y 0) 0) 0 := by
  let z := fun i => deriv (fun s => y s i) 0
  have dz : z 0 = 0 := by simp [z,hy]
  have pd : ∀ i, HasDerivAt (fun s => M.P r s i)
      (linkedQ (M.rate 0) r (Pi.single i 1) 0) 0 := by
    intro i
    have e := M.P_eq r hr 0 (left_mem_Icc.mpr hL.le) (Pi.single i 1)
    simpa only [dotProduct_single_one, p0 M hr] using e
  have e := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (pd i).fun_mul (dy i).hasDerivAt)
  rw [Finset.sum_add_distrib] at e
  have he : ∑ i, M.P r 0 i * deriv (fun s => y s i) 0 = 0 := (p0 M hr z).trans dz
  rw [he,add_zero] at e
  rw [← linked_action]
  exact e

lemma right_deriv_eq {f g : ℝ → ℝ} {a b T : ℝ} (ht : 0 < T)
    (h : EqOn f g (Ioo 0 T)) (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) : a = b := by
  have he : f 0 = g 0 :=
    tendsto_nhds_unique_of_eventuallyEq hf.continuousAt.continuousWithinAt
      hg.continuousAt.continuousWithinAt
      (eventually_of_mem (Ioo_mem_nhdsGT ht) fun _ hx => h hx)
  have d := hg.hasDerivWithinAt (s := Ioi 0) |>.congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhdsGT ht) fun _ hx => h hx) he
  exact (hf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
    (d.derivWithin (uniqueDiffWithinAt_Ioi 0))


def pairDensity (M : Model L) (t : ℝ) :=
  (M.U t).mulVec (hazard (M.rate t))

lemma hazard_smooth (M : Model L) (i : Fin 3) :
    SmoothCurve (fun t => hazard (M.rate t) i) := by
  fin_cases i
  · exact M.allowed.a_pos.1
  · exact fun _ => contDiff_const
  · exact M.allowed.d_pos.1

lemma density_smooth (M : Model L) (i : Fin 3) :
    SmoothCurve (fun t => pairDensity M t i) := by
  intro k
  change ContDiff ℝ k (fun t => ∑ j, M.U t i j * hazard (M.rate t) j)
  exact ContDiff.sum fun j _ => (M.U_smooth i j k).mul (hazard_smooth M j k)

lemma density_zero (M : Model L) : pairDensity M 0 = hazard (M.rate 0) := by
  simp [pairDensity,M.U_zero]

lemma sim_cont (M : Model L) {r : ℝ} (hr : 0 < r) : Continuous (simultaneous M r) :=
  ((M.P_smooth r hr 0 0).continuous.mul (M.allowed.a_pos.1 0).continuous).add
    ((M.P_smooth r hr 2 0).continuous.mul (M.allowed.d_pos.1 0).continuous)

lemma initial_merger (hL : 0 < L) (M N : Model L) {r : ℝ} (hr : 0 < r)
    (law : SameLaw M N r) : (M.rate 0).a = (N.rate 0).a := by
  have e := at_left hL (sim_cont M hr) (sim_cont N hr) law.1
  simpa [simultaneous,M.P_zero r hr,N.P_zero r hr] using e

def exitColumn (M : Model L) (y : Fin 3 → ℝ) (s : ℝ) :=
  firstExit (M.rate s) ((M.V s).mulVec y)

lemma smoothExit (M : Model L) (y : Fin 3 → ℝ) (i : Fin 15) :
    SmoothCurve (fun t => exitColumn M y t i) := by
  intro k
  have ha := M.allowed.a_pos.1 k
  have hd := M.allowed.d_pos.1 k
  have hv : ∀ j, ContDiff ℝ k (fun t => (M.V t).mulVec y j) := by
    intro j
    change ContDiff ℝ k (fun t => ∑ l, M.V t j l * y l)
    exact ContDiff.sum fun l _ => (M.V_smooth j l k).mul contDiff_const
  fin_cases i <;> simp [exitColumn,firstExit] <;> fun_prop

lemma exit_initial (M : Model L) (hL : 0 < L) {r : ℝ} (hr : 0 < r)
    (y : Fin 3 → ℝ) :
    HasDerivAt (fun s => dotProduct (M.P r s) (exitColumn M y s))
      (2 * (r * (M.rate 0).q) * ((M.rate 0).a * y 0)) 0 := by
  have e := test_vary M hr hL (exitColumn M y)
    (fun i => ((smoothExit M y i 1).differentiable (by simp)) 0) (fun _ => rfl)
  have he : linkedQ (M.rate 0) r (exitColumn M y 0) 0 =
      2 * (r * (M.rate 0).q) * ((M.rate 0).a * y 0) := by
    simp [linkedQ, exitColumn, M.V_zero, firstExit]
  rw [he] at e
  exact e

lemma initial_split_density (hL : 0 < L) (M N : Model L) {r : ℝ} (hr : 0 < r)
    (law : SameLaw M N r) :
    EqOn (fun t => (M.rate 0).q * pairDensity M t 0)
      (fun t => (N.rate 0).q * pairDensity N t 0) (Icc 0 L) := by
  have a := initial_merger hL M N hr law
  have ha := M.allowed.a_pos.2 0 (left_mem_Icc.mpr hL.le)
  rw [← closure_Ioo hL.ne]
  apply EqOn.closure _ (continuous_const.mul (density_smooth M 0 0).continuous)
    (continuous_const.mul (density_smooth N 0 0).continuous)
  intro t ht
  have h := right_deriv_eq ht.1 (f := fun s => dotProduct (M.P r s) (exitColumn M (pairDensity M t) s))
    (g := fun s => dotProduct (N.P r s) (exitColumn N (pairDensity N t) s))
    (by
      intro s hs
      simpa only [ordered,← Matrix.mulVec_mulVec,exitColumn,pairDensity]
        using law.2.1 s t hs.1 hs.2 ht.2)
    (exit_initial M hL hr _) (exit_initial N hL hr _)
  rw [← a] at h
  apply mul_left_cancel₀ (by positivity : 2*r*(M.rate 0).a ≠ 0)
  simp only [Pi.mul_apply]
  linarith only [h]

lemma initial_split (hL : 0 < L) (M N : Model L) {r : ℝ} (hr : 0 < r)
    (law : SameLaw M N r) : (M.rate 0).q = (N.rate 0).q := by
  have h := initial_split_density hL M N hr law (left_mem_Icc.mpr hL.le)
  simp only [density_zero] at h
  change (M.rate 0).q * (M.rate 0).a = (N.rate 0).q * (N.rate 0).a at h
  rw [← initial_merger hL M N hr law] at h
  exact mul_right_cancel₀ (M.allowed.a_pos.2 0 (left_mem_Icc.mpr hL.le)).ne' h

lemma density_A (hL : 0 < L) (M N : Model L) {r : ℝ} (hr : 0 < r)
    (law : SameLaw M N r) :
    EqOn (fun t => pairDensity M t 0) (fun t => pairDensity N t 0) (Icc 0 L) := by
  intro t ht
  have h := initial_split_density hL M N hr law ht
  rw [← initial_split hL M N hr law] at h
  exact mul_left_cancel₀ (M.allowed.q_pos.2 0 (left_mem_Icc.mpr hL.le)).ne' h

def ConstantHistory (M : Model L) :=
  ∀ t ∈ Icc 0 L, M.rate t = M.rate 0

lemma ordered_diag (M N : Model L) (hm : ConstantHistory M) (hn : ConstantHistory N)
    {r : ℝ} (law : SameLaw M N r) {s : ℝ} (hs : s ∈ Ioo 0 L) :
    dotProduct (M.P r s) (firstExit (M.rate 0) (hazard (M.rate 0))) =
    dotProduct (N.P r s) (firstExit (N.rate 0) (hazard (N.rate 0))) := by
  have hl := hs.1.trans hs.2
  have e := at_left hs.2 (exits_cont M r s (M.rate 0)) (exits_cont N r s (N.rate 0))
  have hx := Ioo_subset_Icc_self hs
  simp only [inv_pair M hl hx,inv_pair N hl hx,Matrix.one_mulVec] at e
  apply e
  intro t ht
  have h := law.2.1 s t hs.1 ht.1 ht.2
  have hy : t ∈ Icc 0 L := ⟨(hs.1.trans ht.1).le,ht.2.le⟩
  rw [ordered,ordered,hm s hx,hm t hy,hn s hx,hn t hy] at h
  exact h

lemma column_jets (hL : 0 < L) (M N : Model L) (hm : ConstantHistory M)
    (hn : ConstantHistory N) {r : ℝ} (hr : 0 < r) (x y : Fin 15 → ℝ)
    (eq : EqOn (fun s => dotProduct (M.P r s) x)
      (fun s => dotProduct (N.P r s) y) (Ioo 0 L)) (k : ℕ) :
    ((linkedQ (M.rate 0) r)^[k] x) 0 = ((linkedQ (N.rate 0) r)^[k] y) 0 := by
  induction k generalizing x y with
  | zero =>
    simpa only [Function.iterate_zero_apply,p0 M hr,p0 N hr] using at_left hL (pc M hr x) (pc N hr y) eq
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    apply eq_diff eq
    · intro t ht
      rw [← hm t (Ioo_subset_Icc_self ht)]
      exact M.P_eq r hr t (Ioo_subset_Icc_self ht) x
    · intro t ht
      rw [← hn t (Ioo_subset_Icc_self ht)]
      exact N.P_eq r hr t (Ioo_subset_Icc_self ht) y

lemma pair_jets (hL : 0 < L) (M N : Model L) (hm : ConstantHistory M)
    (hn : ConstantHistory N) (x y : Fin 3 → ℝ)
    (eq : EqOn (fun s => (M.U s).mulVec x 0)
      (fun s => (N.U s).mulVec y 0) (Ioo 0 L)) (k : ℕ) :
    ((pairQ (M.rate 0)).mulVec^[k] x) 0 = ((pairQ (N.rate 0)).mulVec^[k] y) 0 := by
  induction k generalizing x y with
  | zero =>
    simpa [M.U_zero,N.U_zero] using at_left hL (utest M x 0) (utest N y 0) eq
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    apply eq_diff eq
    · intro t ht
      rw [← hm t (Ioo_subset_Icc_self ht)]
      exact udiff M x 0 (Ioo_subset_Icc_self ht)
    · intro t ht
      rw [← hn t (Ioo_subset_Icc_self ht)]
      exact udiff N y 0 (Ioo_subset_Icc_self ht)

def fj (c : Rates) (k : ℕ) : ℝ := ((pairQ c).mulVec^[k] (hazard c)) 0
def dj (c : Rates) (r : ℝ) (k : ℕ) : ℝ := ((linkedQ c r)^[k] (diagCol c)) 0
def gj (c : Rates) (r : ℝ) (k : ℕ) : ℝ :=
  ((linkedQ c r)^[k] (firstExit c (hazard c))) 0

lemma f1 (c : Rates) : fj c 1 = -(2*c.m+c.a)*c.a := by
  simp [fj, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pairQ, hazard]

lemma f2 (c : Rates) :
    fj c 2 = c.a*(2*c.m+c.a)^2 + 2*c.m*(c.n*c.a+c.m*c.d) := by
  simp [fj, Function.iterate_succ_apply', Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, pairQ, hazard]
  ring

section Elimination
variable (a d m n q r e : ℝ)

def alter (a d m n q e : ℝ) : Rates := ⟨a,e,m,n-m*(e-d)/a,q⟩

set_option maxHeartbeats 3000000 in
lemma delta_f (ha : 0 < a) :
    a*(fj (alter a d m n q e) 3 - fj ⟨a,d,m,n,q⟩ 3) =
    2*m^2*(e-d)*((2*m-a)*(e+d)+a^2+2*m*a-(n*a+m*d)) := by
  simp [fj, Function.iterate_succ_apply', Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, pairQ, hazard, alter]
  field_simp
  ring

set_option maxHeartbeats 4000000 in
lemma delta_g (ha : 0 < a) :
    gj (alter a d m n q e) r 3 - gj ⟨a,d,m,n,q⟩ r 3 =
    6*(r*q)*m^2*(e-d)*(e+d-2*a) := by
  simp [gj, Function.iterate_succ_apply', linkedQ, firstExit, hazard, alter]
  field_simp
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8000 in
lemma delta_d (ha : 0 < a) :
    a*((dj (alter a d m n q e) r 4 - fj (alter a d m n q e) 4) -
      (dj ⟨a,d,m,n,q⟩ r 4 - fj ⟨a,d,m,n,q⟩ 4)) =
    r*q*(e-d)*(m^2*((22*a-32*m)*(e+d)+16*(n*a+m*d)-28*a^2-32*m*a)+
      2*(n*a+m*d)*m*a) := by
  simp [dj, fj, Function.iterate_succ_apply', linkedQ, diagCol,
    Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pairQ, hazard, alter]
  field_simp
  ring
end Elimination

lemma resolve_rates (x y : Rates) (r : ℝ) (hr : 0 < r)
    (ha : 0 < x.a) (hm : 0 < x.m) (hn : 0 < x.n) (hd : 0 < x.d) (hq : 0 < x.q)
    (ea : x.a = y.a) (eq : x.q = y.q) (ef : ∀ k, fj x k = fj y k)
    (eg : gj x r 3 = gj y r 3) (ed : dj x r 4 = dj y r 4) : x = y := by
  have em : x.m = y.m := by
    have h := ef 1
    rw [f1,f1,← ea] at h
    linarith [mul_right_cancel₀ ha.ne' h]
  have eh : x.n*x.a+x.m*x.d = y.n*x.a+x.m*y.d := by
    have h := ef 2
    rw [f2,f2,← ea,← em] at h
    exact mul_left_cancel₀ (by positivity : 2*x.m ≠ 0) (add_left_cancel h)
  have en : y.n = x.n-x.m*(y.d-x.d)/x.a := by
    field_simp
    linarith
  have ey : y = alter x.a x.d x.m x.n x.q y.d := by
    cases y
    rw [alter,Rates.mk.injEq]
    exact ⟨ea.symm,rfl,em.symm,en,eq.symm⟩
  have ew : y.d = x.d := by
    by_contra ne
    have hnz := sub_ne_zero.mpr ne
    have g := delta_g x.a x.d x.m x.n x.q r y.d ha
    have f := delta_f x.a x.d x.m x.n x.q y.d ha
    have z := delta_d x.a x.d x.m x.n x.q r y.d ha
    rw [← ey, ← eg, sub_self] at g
    rw [← ey, ← ef, sub_self, mul_zero] at f
    rw [← ey, ← ed, ← ef, sub_self, mul_zero] at z
    have s := (mul_eq_zero.mp g.symm).resolve_left (mul_ne_zero (by positivity) hnz)
    have t := (mul_eq_zero.mp f.symm).resolve_left (mul_ne_zero (by positivity) hnz)
    have v := (mul_eq_zero.mp z.symm).resolve_left (mul_ne_zero (by positivity) hnz)
    rw [sub_eq_zero.mp s] at t v
    have w : (22*x.a-32*x.m)*(2*x.a)+16*(x.n*x.a+x.m*x.d)-28*x.a^2-32*x.m*x.a = 0 := by
      linarith
    rw [w,mul_zero,zero_add] at v
    exact (by positivity : 2*(x.n*x.a+x.m*x.d)*x.m*x.a ≠ 0) v
  rw [ey,ew]
  simp [alter]
/-- B. A single known positive spacing identifies all five constant rates. -/
theorem constant_identification {L : ℝ} (hL : 0 < L) (M N : Model L)
    (hM : ∀ t ∈ Set.Icc 0 L, M.rate t = M.rate 0)
    (hN : ∀ t ∈ Set.Icc 0 L, N.rate t = N.rate 0)
    (r : ℝ) (hr : 0 < r) (hdata : SameLaw M N r) :
    Set.EqOn M.rate N.rate (Set.Icc 0 L) := by
  have h0 := left_mem_Icc.mpr hL.le
  have ha := M.allowed.a_pos.2 0 h0
  have hq := M.allowed.q_pos.2 0 h0
  have d : ∀ k, dj (M.rate 0) r k = dj (N.rate 0) r k := by
    apply column_jets hL M N hM hN hr
    intro s hs
    have h := hdata.1 s hs
    rw [simultaneous_col,simultaneous_col,hM s (Ioo_subset_Icc_self hs),
      hN s (Ioo_subset_Icc_self hs)] at h
    exact h
  have a := initial_merger hL M N hr hdata
  have q := initial_split hL M N hr hdata
  have f : ∀ k, fj (M.rate 0) k = fj (N.rate 0) k := by
    apply pair_jets hL M N hM hN
    intro t ht
    have e := density_A hL M N hr hdata (Ioo_subset_Icc_self ht)
    simpa only [pairDensity,hM t (Ioo_subset_Icc_self ht),hN t (Ioo_subset_Icc_self ht)] using e
  have g : gj (M.rate 0) r 3 = gj (N.rate 0) r 3 :=
    column_jets hL M N hM hN hr _ _ (fun _ ht => ordered_diag M N hM hN hdata ht) 3
  have e := resolve_rates _ _ r hr ha (M.allowed.m_pos.2 0 h0) (M.allowed.n_pos.2 0 h0)
    (M.allowed.d_pos.2 0 h0) hq a q f g (d 4)
  exact fun t ht => (hM t ht).trans (e.trans (hN t ht).symm)
section Comparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {s a b K : ℝ}

lemma flat_at_end (h : a < s) (hf : ∀ k : ℕ, ContDiff ℝ k f)
    (hz : EqOn f 0 (Ioo a s)) (n : ℕ) :
    f =o[𝓝 s] fun x => (x-s)^n := by
  induction n generalizing f with
  | zero =>
    have e : f s = 0 := hz.closure (hf 0).continuous continuous_const
      (by rw [closure_Ioo h.ne]; exact right_mem_Icc.mpr h.le)
    simp only [pow_zero,Asymptotics.isLittleO_one_iff]
    simpa only [e] using (hf 0).continuous.tendsto s
  | succ n ih =>
    have e : f s = 0 := hz.closure (hf 0).continuous continuous_const
      (by rw [closure_Ioo h.ne]; exact right_mem_Icc.mpr h.le)
    have dz : EqOn (deriv f) 0 (Ioo a s) := by
      intro t ht
      have et : f =ᶠ[𝓝 t] (fun _ => (0:E)) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hu => hz hu
      rw [et.deriv_eq,deriv_const]; rfl
    have ds : ∀ k : ℕ, ContDiff ℝ k (deriv f) := fun k =>
      (contDiff_succ_iff_deriv.mp (by simpa only [Nat.cast_succ] using hf (k+1))).2.2
    have df : Differentiable ℝ f := (hf 1).differentiable (by simp)
    have o := convex_univ.isLittleO_pow_succ_real (mem_univ s)
      (fun t _ => (df t).hasDerivAt.hasDerivWithinAt)
      (n := n) (by rw [nhdsWithin_univ]; exact ih ds dz)
    simpa only [nhdsWithin_univ,e,sub_zero] using o

/-- A smooth difference that vanishes up to s cannot start growing at a
simple pole in the bound for the logarithmic derivative. -/
lemma singular_unique (h : a < s) (hf : ∀ k : ℕ, ContDiff ℝ k f)
    (hz : EqOn f 0 (Ioo a s))
    (hb : ∀ x ∈ Ioo s b, (x-s)*‖deriv f x‖ ≤ K*‖f x‖) :
    EqOn f 0 (Icc s b) := by
  have hc := (hf 0).continuous
  have df : Differentiable ℝ f := (hf 1).differentiable (by simp)
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have little := flat_at_end h hf hz (n+1)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl|hts
  · exact hz.closure hc continuous_const (by rw [closure_Ioo h.ne]; exact right_mem_Icc.mpr h.le)
  change f t = 0
  by_contra ne
  have hp := norm_pos_iff.mpr ne
  have tp : 0 < t-s := sub_pos.mpr hts
  let ε := ‖f t‖/(2*(t-s)^(n+1))
  have ep : 0 < ε := by unfold ε; positivity
  have near : ∀ᶠ x in 𝓝[>] s, x ∈ Ioo s t ∧ ‖f x‖ ≤ ε * ‖(x-s)^(n+1)‖ :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT hts)).and ((little.def ep).filter_mono nhdsWithin_le_nhds)
  obtain ⟨c,hc1,hc2⟩ := near.exists
  have cp : 0 < c-s := sub_pos.mpr hc1.1
  have start : ‖f c‖ ≤ ε*(c-s)^(n+1) := by
    simpa [Real.norm_eq_abs,abs_of_pos cp] using hc2
  let B := fun x : ℝ => ε*(x-s)^(n+1)
  have dB : ∀ x, HasDerivAt B (ε*((↑n+1)*(x-s)^n)) x := by
    intro x
    simpa [B] using (((hasDerivAt_id' x).sub_const s).pow (n+1)).const_mul ε
  have bound : ∀ x ∈ Ico c t, ‖f x‖ = B x → ‖deriv f x‖ < ε*((↑n+1)*(x-s)^n) := by
    intro x hx ex
    have xs := hc1.1.trans_le hx.1
    have xp := sub_pos.mpr xs
    have w := hb x ⟨xs,hx.2.trans_le ht.2⟩
    rw [ex] at w
    apply lt_of_mul_lt_mul_left _ xp.le
    refine w.trans_lt ?_
    unfold B
    rw [pow_succ]
    nlinarith only [mul_pos (show 0 < (n:ℝ)+1-K by linarith) (show 0 < ε*(x-s)^n*(x-s) by positivity)]
  have last := image_norm_le_of_norm_deriv_right_lt_deriv_boundary hc.continuousOn
    (fun u _ => (df u).hasDerivAt.hasDerivWithinAt) start dB bound (right_mem_Icc.mpr hc1.2.le)
  change ‖f t‖ ≤ ε*(t-s)^(n+1) at last
  unfold ε at last
  field_simp at last
  linarith

end Comparison

def tiltQ (c : Rates) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(2*c.m+3*c.a), 2*c.m, 0;
    c.n, -(c.m+c.n+c.a+c.d), c.m;
    0, 2*c.n, -(2*c.n+3*c.d)]

structure Tilt (M : Model L) where
  p : ℝ → Fin 3 → ℝ
  smooth : ∀ i, SmoothCurve fun t => p t i
  init : p 0 = ![1,0,0]
  eqn : ∀ t ∈ Icc 0 L, ∀ i, HasDerivAt (fun s => p s i)
    (Matrix.vecMul (p t) (tiltQ (M.rate t)) i) t

lemma tilt_exists (M : Model L) : Nonempty (Tilt M) := by
  have h : ∀ i j, SmoothCurve fun t => tiltQ (M.rate t) i j := by
    intro i j k
    have ha := M.allowed.a_pos.1 k
    have hd := M.allowed.d_pos.1 k
    have hm := M.allowed.m_pos.1 k
    have hn := M.allowed.n_pos.1 k
    fin_cases i <;> fin_cases j <;> simp [tiltQ] <;> fun_prop
  obtain ⟨p,hp,hs,he⟩ := solve_row _ h ![1,0,0]
  exact ⟨⟨p,hs,hp,fun t _ => he t⟩⟩

/- The split term becomes diagonal in this basis. Speeds count double
carriers. In the later moving coordinate the velocities are 2 minus these
speeds, so the tilted block is stationary. -/
def splitChange (b : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
  ![y 0 + 2*b*y 3 + b^2*y 9, y 1 + b*(y 5+y 6) + b^2*y 12,
    y 2 + 2*b*y 8 + b^2*y 14, y 3 + b*y 9, y 4 + b*y 10,
    y 5 + b*y 12, y 6 + b*y 12, y 7 + b*y 13, y 8 + b*y 14,
    y 9,y 10,y 11,y 12,y 13,y 14]

def speeds : Fin 15 → ℝ := ![2,2,2,1,1,1,1,1,1,0,0,0,0,0,0]

def transformed (c : Rates) (y : Fin 15 → ℝ) :=
  splitChange (-1) (linkedQ c 0 (splitChange 1 y))

lemma split_inverse (b : ℝ) (y : Fin 15 → ℝ) :
    splitChange (-b) (splitChange b y) = y := by
  ext i
  fin_cases i <;> simp [splitChange] <;> ring

set_option maxHeartbeats 3000000 in
lemma split_eq (c : Rates) (r : ℝ) (y : Fin 15 → ℝ) :
    splitChange (-1) (linkedQ c r (splitChange 1 y)) =
      fun i => transformed c y i - r*c.q*speeds i*y i := by
  ext i
  fin_cases i <;> simp [transformed,linkedQ,splitChange,speeds] <;> ring

lemma split_ode (M : Model L) {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc 0 L)
    (y : Fin 15 → ℝ) :
    HasDerivAt (fun s => dotProduct (M.P r s) (splitChange 1 y))
      (dotProduct (M.P r t) (splitChange 1 (fun i =>
        transformed (M.rate t) y i - r*(M.rate t).q*speeds i*y i))) t := by
  rw [← split_eq, show splitChange 1 (splitChange (-1) (linkedQ (M.rate t) r (splitChange 1 y))) =
    linkedQ (M.rate t) r (splitChange 1 y) from by
      simpa only [neg_neg] using split_inverse (-1) (linkedQ (M.rate t) r (splitChange 1 y))]
  exact M.P_eq r hr t ht _

def embedPair (y : Fin 3 → ℝ) : Fin 15 → ℝ :=
  ![y 0,y 1,y 2,0,0,0,0,0,0,0,0,0,0,0,0]

def front (y : Fin 15 → ℝ) : Fin 3 → ℝ := ![y 0,y 1,y 2]

lemma split_front (c : Rates) (y : Fin 3 → ℝ) :
    front (transformed c (embedPair y)) = (tiltQ c).mulVec y := by
  ext i
  fin_cases i <;> simp [front,transformed,splitChange,linkedQ,embedPair,tiltQ,
    Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

lemma split_exit (c : Rates) (y : Fin 3 → ℝ) :
    front (splitChange (-1) (firstExit c y)) = fun i => -hazard c i*y i := by
  ext i
  fin_cases i <;> simp [front,splitChange,firstExit,hazard] <;> ring

lemma split_diag (c : Rates) : splitChange (-1) (diagCol c) = diagCol c := by
  ext i
  fin_cases i <;> simp [splitChange,diagCol]

lemma left_min_deriv {f : ℝ → ℝ} {v t : ℝ} (ht : 0 < t) (hd : HasDerivAt f v t)
    (hm : ∀ s ∈ Ioo 0 t, f t ≤ f s) : v ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm s hs)) (sub_nonpos.mpr hs.2.le)

lemma tilt_min (c : Rates) (v : Fin 3 → ℝ) (i : Fin 3) (C : ℝ)
    (a : 0 < c.a) (d : 0 < c.d) (m : 0 < c.m) (n : 0 < c.n)
    (bound : 2*c.m + 2*c.n ≤ C) (lo : ∀ j, v i ≤ v j) (neg : v i < 0) :
    0 < Matrix.vecMul v (tiltQ c) i - C*v i := by
  have le (k : ℝ) (hk : k < C) : 0 < (k-C)*v i :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hk) neg
  have lm j := mul_nonneg m.le (sub_nonneg.mpr (lo j))
  have ln j := mul_nonneg n.le (sub_nonneg.mpr (lo j))
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ,tiltQ] at *
  · linarith only [ln 1,le (c.n-2*c.m-3*c.a) (by linarith)]
  · linarith only [lm 0,ln 2,le (c.m+c.n-c.a-c.d) (by linarith)]
  · linarith only [lm 1,le (c.m-2*c.n-3*c.d) (by linarith)]

namespace Tilt
variable {M : Model L} (T : Tilt M)

lemma nonneg {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 3) : 0 ≤ T.p t i := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L)
    (f := fun t => 2*(M.rate t).m + 2*(M.rate t).n)
    (((continuous_const.mul (M.allowed.m_pos.1 0).continuous).add
      (continuous_const.mul (M.allowed.n_pos.1 0).continuous)).continuousOn)
  let f := fun (t : ℝ) (j : Fin 3) => Real.exp (-C*t)*T.p t j
  let g := fun t => min (f t 0) (min (f t 1) (f t 2))
  have cf : ∀ j, Continuous fun t => f t j := fun j =>
    (continuous_const.mul continuous_id').rexp.mul (T.smooth j 0).continuous
  have cg : Continuous g := (cf 0).min ((cf 1).min (cf 2))
  have gl : ∀ x j, g x ≤ f x j := by
    intro x j
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s,hs,ms⟩ := isCompact_Icc.exists_isMinOn ⟨t,ht⟩ cg.continuousOn
  by_contra! hn
  have ng : g s < 0 := (ms ht).trans_lt ((gl t i).trans_lt
    (mul_neg_of_pos_of_neg (Real.exp_pos _) hn))
  have sp : 0 < s := lt_of_le_of_ne hs.1 (by
    intro e
    subst s
    simp [g,f,T.init] at ng)
  have att : ∃ j, g s = f s j := by
    unfold g
    rcases min_choice (f s 0) (min (f s 1) (f s 2)) with h|h
    · exact ⟨0,h⟩
    rw [h]
    rcases min_choice (f s 1) (f s 2) with h|h
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨j,hj⟩ := att
  rw [hj] at ng
  have ep := Real.exp_pos (-C*s)
  have neg : T.p s j < 0 := neg_of_mul_neg_right ng ep.le
  have lo : ∀ k, T.p s j ≤ T.p s k := fun k =>
    le_of_mul_le_mul_left (hj.symm.le.trans (gl s k)) ep
  have pos := tilt_min (M.rate s) (T.p s) j C (M.allowed.a_pos.2 s hs)
    (M.allowed.d_pos.2 s hs) (M.allowed.m_pos.2 s hs) (M.allowed.n_pos.2 s hs)
    ((le_abs_self _).trans (hC s hs)) lo neg
  have der := (((hasDerivAt_id' s).const_mul (-C)).exp).fun_mul (T.eqn s hs j)
  have bad := left_min_deriv sp der (fun u hu =>
    hj.symm.le.trans ((ms (show u ∈ Icc 0 L from ⟨hu.1.le,hu.2.le.trans hs.2⟩)).trans (gl u j)))
  linarith only [mul_pos ep pos,bad]

lemma posA {t : ℝ} (ht : t ∈ Icc 0 L) : 0 < T.p t 0 := by
  let k := fun t => 2*(M.rate t).m+3*(M.rate t).a
  have ck : Continuous k := (continuous_const.mul (M.allowed.m_pos.1 0).continuous).add
    (continuous_const.mul (M.allowed.a_pos.1 0).continuous)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) ck.continuousOn
  let u := fun x => Real.exp (C*x)*T.p x 0
  have hd (x) (hx : x ∈ Icc 0 L) :
      HasDerivAt u (Real.exp (C*x)*((C-k x)*T.p x 0+(M.rate x).n*T.p x 1)) x := by
    have d := (((hasDerivAt_id' x).const_mul C).exp).fun_mul (T.eqn x hx 0)
    convert d using 1
    simp [k, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, tiltQ]
    ring
  have mono : MonotoneOn u (Icc 0 L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have ix := interior_subset hx
    rw [(hd x ix).deriv]
    have bx : k x ≤ C := (le_abs_self _).trans (hC x ix)
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (sub_nonneg.mpr bx)
      (T.nonneg ix 0)) (mul_nonneg (M.allowed.n_pos.2 x ix).le (T.nonneg ix 1)))
  have pos : 0 < u t := lt_of_lt_of_le (by simp [u,T.init])
    (mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)
  exact pos_of_mul_pos_right pos (Real.exp_pos _).le

lemma posM {t : ℝ} (ht : t ∈ Ioc 0 L) : 0 < T.p t 1 := by
  have it := Ioc_subset_Icc_self ht
  refine lt_of_le_of_ne (T.nonneg it 1) ?_
  intro hz
  have bad := left_min_deriv ht.1 (T.eqn t it 1) (fun s hs =>
    hz ▸ T.nonneg (show s ∈ Icc 0 L from ⟨hs.1.le,hs.2.le.trans ht.2⟩) 1)
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,tiltQ,← hz] at bad
  linarith only [bad,mul_pos (T.posA it) (M.allowed.m_pos.2 t it),
    mul_nonneg (T.nonneg it 2) (M.allowed.n_pos.2 t it).le]

lemma posB {t : ℝ} (ht : t ∈ Ioc 0 L) : 0 < T.p t 2 := by
  have it := Ioc_subset_Icc_self ht
  refine lt_of_le_of_ne (T.nonneg it 2) ?_
  intro hz
  have bad := left_min_deriv ht.1 (T.eqn t it 2) (fun s hs =>
    hz ▸ T.nonneg (show s ∈ Icc 0 L from ⟨hs.1.le,hs.2.le.trans ht.2⟩) 2)
  simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,tiltQ,← hz] at bad
  linarith only [bad,mul_pos (T.posM ht) (M.allowed.m_pos.2 t it)]

def gap (x : ℝ) := T.p x 1 ^ 2 - 4*T.p x 0*T.p x 2

lemma gap_deriv {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt T.gap
      (4*((M.rate t).a+(M.rate t).d)*T.p t 0*T.p t 2 -
       2*((M.rate t).m+(M.rate t).n+(M.rate t).a+(M.rate t).d)*T.gap t) t := by
  have h := ((T.eqn t ht 1).pow 2).fun_sub
    (((T.eqn t ht 0).const_mul 4).fun_mul (T.eqn t ht 2))
  convert h using 1 <;> try rfl
  simp [gap,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,tiltQ]
  ring

lemma gap_positive {t : ℝ} (ht : t ∈ Ioc 0 L) : 4*T.p t 0*T.p t 2 < T.p t 1^2 := by
  rw [← sub_pos]
  change 0 < T.gap t
  have hc : ContinuousOn T.gap (Icc 0 t) := fun s hs =>
    (T.gap_deriv ⟨hs.1,hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht.1.le) hc
  have zero : T.gap 0 = 0 := by simp [gap,T.init]
  by_contra! bad
  have hh : ∃ u ∈ Ioc 0 t, T.gap u ≤ 0 ∧ ∀ v ∈ Ioo 0 u, T.gap u ≤ T.gap v := by
    rcases eq_or_lt_of_le hs.1 with e|e
    · subst s
      exact ⟨t,right_mem_Ioc.mpr ht.1,bad,fun v hv => bad.trans
        (zero.symm.le.trans (hm (Ioo_subset_Icc_self hv)))⟩
    exact ⟨s,⟨e,hs.2⟩,(hm (right_mem_Icc.mpr ht.1.le)).trans bad,
      fun v hv => hm ⟨hv.1.le,hv.2.le.trans hs.2⟩⟩
  obtain ⟨u,hu,hg,hmin⟩ := hh
  have iu : u ∈ Ioc 0 L := ⟨hu.1,hu.2.trans ht.2⟩
  have ix := Ioc_subset_Icc_self iu
  have neg := left_min_deriv hu.1 (T.gap_deriv ix) hmin
  have ha : 0 < (M.rate u).a := M.allowed.a_pos.2 u ix
  have hd : 0 < (M.rate u).d := M.allowed.d_pos.2 u ix
  have hn : 0 < (M.rate u).n := M.allowed.n_pos.2 u ix
  have hmu : 0 < (M.rate u).m := M.allowed.m_pos.2 u ix
  have hp := T.posA ix
  have hw := T.posB iu
  exact (not_lt.mpr neg) (sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hg) (by positivity)))

end Tilt

/- Pass the exponential curve to the quotient by the closed span of the
observed tests. Analytic uniqueness extends the spacings. Stone–Weierstrass
then gives all continuous tests on the compact interval. -/
section Approximation

lemma spacings_identity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} (hs : Spacings S) {f g : ℝ → E} (hf : AnalyticOnNhd ℝ f univ)
    (hg : AnalyticOnNhd ℝ g univ) (he : EqOn f g S) : f = g := by
  obtain ⟨x,hx⟩ := hs.2
  apply funext
  intro t
  refine hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_univ (mem_univ x)
    (Metric.mem_closure_iff.mpr ?_) (mem_univ t)
  intro ε hε
  obtain ⟨u,hu,ne,lt⟩ := hx ε hε
  exact ⟨u,⟨he hu,ne⟩,by rw [dist_comm,Real.dist_eq]; exact lt⟩

lemma spacings_kernel {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set ℝ} (hs : Spacings S)
    {f : ℝ → E} (hf : AnalyticOnNhd ℝ f univ) (P : E →L[ℝ] F)
    (hm : ∀ r ∈ S, P (f r) = 0) : ∀ r, P (f r) = 0 := by
  have ha : AnalyticOnNhd ℝ (P ∘ f) univ :=
    fun r hr => (P.analyticAt (f r)).comp (f := f) (hf r hr)
  have eq := spacings_identity hs ha (analyticOnNhd_const (v := (0 : F))) (fun r hr => hm r hr)
  exact fun r => congrFun eq r

variable {X : Type} [TopologicalSpace X] [CompactSpace X] (z : C(X, ℝ))

def expTest (r : ℝ) := NormedSpace.exp (r • z)

lemma expTest_apply (r : ℝ) (x : X) :
    expTest z r x = Real.exp (r * z x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x) (continuous_eval_const x) (r • z)

lemma expTest_analytic : AnalyticOnNhd ℝ (expTest z) univ := by
  intro r _
  have h : AnalyticAt ℝ (fun s : ℝ => s • z) r :=
    (analyticAt_id (𝕜 := ℝ)).smul analyticAt_const
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) (r • z)).comp (f := fun s : ℝ => s • z) h

lemma expTest_all {S : Set ℝ} (hs : Spacings S) (W : Submodule ℝ C(X, ℝ))
    (hc : IsClosed (W : Set C(X, ℝ))) (hm : ∀ r ∈ S, expTest z r ∈ W) :
    ∀ r : ℝ, expTest z r ∈ W := by
  have : IsClosed (W : Set C(X, ℝ)) := hc
  let P : C(X,ℝ) →L[ℝ] (C(X,ℝ) ⧸ W) := W.mkQL
  have eq := spacings_kernel (F := C(X,ℝ) ⧸ W) hs (expTest_analytic z) P
    (fun r hr => (Submodule.Quotient.mk_eq_zero W).mpr (hm r hr))
  exact fun r => (Submodule.Quotient.mk_eq_zero W).mp (eq r)

def testAlgebra : Subalgebra ℝ C(X, ℝ) :=
  let V := Submodule.span ℝ (range (expTest z))
  have one : (1 : C(X, ℝ)) ∈ V := by
    apply Submodule.subset_span
    exact ⟨0,by simp [expTest]⟩
  { carrier := V
    zero_mem' := V.zero_mem
    add_mem' := V.add_mem
    one_mem' := one
    algebraMap_mem' := fun r => by
      have h := V.smul_mem r one
      rw [Algebra.smul_def,mul_one] at h
      exact h
    mul_mem' := by
      intro x y hx hy
      refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ V)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
      · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact Submodule.subset_span ⟨a+b,by rw [expTest,add_smul,NormedSpace.exp_add]; rfl⟩
      · intros; simp
      · intros; simp
      · intro x y w _ _ _ h k
        rw [add_mul]
        exact V.add_mem h k
      · intro x y w _ _ _ h k
        rw [mul_add]
        exact V.add_mem h k
      · intro r x y _ _ h
        rw [smul_mul_assoc]
        exact V.smul_mem r h
      · intro r x y _ _ h
        rw [mul_smul_comm]
        exact V.smul_mem r h }

lemma spacing_dense {S : Set ℝ} (hs : Spacings S) (hz : Function.Injective z) :
    (Submodule.span ℝ (expTest z '' S)).topologicalClosure = ⊤ := by
  let W := (Submodule.span ℝ (expTest z '' S)).topologicalClosure
  have mem : ∀ r, expTest z r ∈ W := expTest_all z hs W (isClosed_closure)
    (fun r hr => subset_closure (Submodule.subset_span ⟨r,hr,rfl⟩))
  have sub : (testAlgebra z : Set C(X,ℝ)) ⊆ W := by
    have le : Submodule.span ℝ (range (expTest z)) ≤ W :=
      Submodule.span_le.mpr (by rintro _ ⟨r,rfl⟩; exact mem r)
    exact fun _ h => le h
  have sep : (testAlgebra z).SeparatesPoints := by
    intro x y hxy
    have h1 : expTest z 1 ∈ testAlgebra z :=
      Submodule.subset_span (mem_range_self 1)
    refine ⟨_,⟨_,h1,rfl⟩,?_⟩
    change expTest z 1 x ≠ expTest z 1 y
    simpa only [expTest_apply,one_mul,Real.exp_injective.eq_iff,ne_eq] using hz.ne hxy
  have hc : ((testAlgebra z).topologicalClosure : Set C(X,ℝ)) ⊆ W :=
    closure_minimal sub isClosed_closure
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ sep] at hc
  exact top_unique fun x _ => hc (show x ∈ (⊤ : Subalgebra ℝ C(X,ℝ)) from trivial)

end Approximation

lemma spacing_ext {X : Type} [TopologicalSpace X] [CompactSpace X] (z : C(X, ℝ))
    (hz : Function.Injective z) {S : Set ℝ} (hs : Spacings S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : C(X, ℝ) →L[ℝ] E)
    (he : ∀ r ∈ S, A (expTest z r) = B (expTest z r)) : A = B := by
  let K := (A-B).ker
  have sub : Submodule.span ℝ (expTest z '' S) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨r,hr,rfl⟩
    exact sub_eq_zero.mpr (he r hr)
  have h := (Submodule.span ℝ (expTest z '' S)).topologicalClosure_minimal sub (A-B).isClosed_ker
  rw [spacing_dense z hs hz] at h
  exact ContinuousLinearMap.ext fun x => sub_eq_zero.mp
    (show A x - B x = 0 from h (show x ∈ (⊤ : Submodule ℝ C(X,ℝ)) from trivial))
section Transport
variable {ι : Type} [Fintype ι]

def cone (τ : ℝ → ℝ) (T R : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 T ∧ 0 ≤ p.2 ∧ p.2 + 2*τ p.1 ≤ R}

lemma cone_compact {τ : ℝ → ℝ} (hc : Continuous τ) (hz : τ 0 = 0) {T R : ℝ}
    (hm : MonotoneOn τ (Icc 0 T)) : IsCompact (cone τ T R) := by
  have sub : cone τ T R ⊆ Icc 0 T ×ˢ Icc 0 R := by
    rintro ⟨t,x⟩ ⟨ht,hx,hr⟩
    have pos : τ 0 ≤ τ t := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
    exact ⟨ht,hx,by change x + 2*τ t ≤ R at hr; linarith⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_snd.add (continuous_const.mul (hc.comp continuous_fst))) continuous_const))

def ray (τ : ℝ → ℝ) (b t x s : ℝ) := x + b*(τ t-τ s)

lemma ray_cone {τ : ℝ → ℝ} {T R : ℝ} (hm : MonotoneOn τ (Icc 0 T))
    {t x s b : ℝ} (p : (t,x) ∈ cone τ T R) (hb : b ∈ Icc (0:ℝ) 2)
    (hs : s ∈ Icc 0 t) : (s,ray τ b t x s) ∈ cone τ T R := by
  have it : t ∈ Icc 0 T := p.1
  have is : s ∈ Icc 0 T := ⟨hs.1,hs.2.trans it.2⟩
  have d := sub_nonneg.mpr (hm is it hs.2)
  have x0 : 0 ≤ x := p.2.1
  have xr : x+2*τ t ≤ R := p.2.2
  refine ⟨is,add_nonneg x0 (mul_nonneg hb.1 d),?_⟩
  change x + b*(τ t-τ s) + 2*τ s ≤ R
  linarith [mul_le_mul_of_nonneg_right hb.2 d]

structure Transport (τ : ℝ → ℝ) (b : ι → ℝ) (A : ℝ → Matrix ι ι ℝ)
    (T : ℝ) (G : ℝ → ℝ → ι → ℝ) : Prop where
  cont : ∀ i, Continuous fun p : ℝ × ℝ => G p.1 p.2 i
  eqn : ∀ t ∈ Icc 0 T, ∀ x i, HasDerivAt (fun s => G s (ray τ (b i) t x s) i)
    (Matrix.vecMul (G t x) (A t) i) t

lemma weighted_max {τ : ℝ → ℝ} {T R C : ℝ} (hc : Continuous τ) (hz : τ 0 = 0)
    (hm : MonotoneOn τ (Icc 0 T)) {G : ℝ → ℝ → ι → ℝ}
    (hg : ∀ i, Continuous fun p : ℝ × ℝ => G p.1 p.2 i)
    {y u : ℝ} (hy : (u,y) ∈ cone τ T R) (j : ι) :
    ∃ t x i, (t,x) ∈ cone τ T R ∧
      ∀ s z k, (s,z) ∈ cone τ T R →
        Real.exp (-C*s)*|G s z k| ≤ Real.exp (-C*t)*|G t x i| := by
  let f := fun i (p : ℝ × ℝ) => Real.exp (-C*p.1)*|G p.1 p.2 i|
  have h : ∀ i, Continuous (f i) := fun i =>
    (continuous_const.mul continuous_fst).rexp.mul (hg i).abs
  choose p hp mp using fun i => (cone_compact hc hz hm).exists_isMaxOn
    (show (cone τ T R).Nonempty from ⟨_,hy⟩) (h i).continuousOn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => f i (p i)) ⟨j,Finset.mem_univ _⟩
  exact ⟨(p i).1,(p i).2,i,hp i,fun s z k hsz =>
    (mp k hsz).trans (hi k (Finset.mem_univ _))⟩

lemma weighted_boundary {C t v : ℝ} {f : ℝ → ℝ} (ht : 0 < t) (hd : HasDerivAt f v t)
    (hm : ∀ s ∈ Ioo 0 t, Real.exp (-C*s)*|f s| ≤ Real.exp (-C*t)*|f t|) :
    C*|f t| ≤ |v| := by
  have e := ((((hasDerivAt_id' t).const_mul (-C)).exp).fun_mul hd)
  have hp := Real.exp_pos (-C*t)
  rcases le_total 0 (f t) with pos|neg
  · have h := left_min_deriv ht e.neg (fun s hs => neg_le_neg
      ((mul_le_mul_of_nonneg_left (le_abs_self (f s)) (Real.exp_pos _).le).trans
        ((hm s hs).trans (by rw [abs_of_nonneg pos]))))
    rw [abs_of_nonneg pos]
    apply le_trans _ (le_abs_self _)
    apply le_of_mul_le_mul_left _ hp
    linarith
  · have h := left_min_deriv ht e (fun s hs => by
      have a := hm s hs
      rw [abs_of_nonpos neg] at a
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (f s)) (Real.exp_pos (-C*s)).le])
    rw [abs_of_nonpos neg]
    apply le_trans _ (neg_le_abs _)
    apply le_of_mul_le_mul_left _ hp
    linarith

lemma transport_bound {τ : ℝ → ℝ} {b : ι → ℝ} {A : ℝ → Matrix ι ι ℝ}
    {T R C D : ℝ} {G : ℝ → ℝ → ι → ℝ} (hc : Continuous τ) (hz : τ 0 = 0)
    (hm : MonotoneOn τ (Icc 0 T)) (hb : ∀ i, b i ∈ Icc (0:ℝ) 2)
    (ha : ∀ t ∈ Icc 0 T, ∀ i, ∑ k, |A t k i| < C)
    (hg : Transport τ b A T G)
    (h0 : ∀ x ∈ Icc 0 R, ∀ i, |G 0 x i| ≤ D) (hD : 0 ≤ D)
    {u y : ℝ} (hy : (u,y) ∈ cone τ T R) (j : ι) :
    |G u y j| ≤ Real.exp (C*u)*D := by
  obtain ⟨t,x,i,hp,hmax⟩ := weighted_max (C := C) hc hz hm hg.cont hy j
  suffices bd : Real.exp (-C*t)*|G t x i| ≤ D by
    have h := (hmax u y j hy).trans bd
    rwa [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h
  have it : t ∈ Icc 0 T := hp.1
  rcases eq_or_lt_of_le it.1 with rfl|pt
  · have hxr : x+2*τ 0 ≤ R := hp.2.2
    simp only [hz,mul_zero,add_zero] at hxr
    simpa using h0 x ⟨hp.2.1,hxr⟩ i
  by_contra! bad
  have pos : 0 < |G t x i| := pos_of_mul_pos_right (hD.trans_lt bad) (Real.exp_pos _).le
  have w := hg.eqn t it x i
  have e : ray τ (b i) t x t = x := by simp [ray]
  have l := weighted_boundary pt w (fun s hs => by
    rw [e]
    exact hmax s _ i (ray_cone hm hp (hb i) (Ioo_subset_Icc_self hs)))
  rw [e] at l
  have gt : ∀ k, |G t x k| ≤ |G t x i| :=
    fun k => le_of_mul_le_mul_left (hmax t x k hp) (Real.exp_pos _)
  apply (not_lt_of_ge l)
  change |∑ k, G t x k * A t k i| < _
  calc
    _ ≤ ∑ k, |G t x k * A t k i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |A t k i| * |G t x i| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (gt k) (abs_nonneg _)
    _ < _ := by rw [← Finset.sum_mul]; exact mul_lt_mul_of_pos_right (ha t it i) pos

end Transport

section TestComparison

variable {ι : Type} [Fintype ι] {T R : ℝ}

structure Experiment (ι : Type) [Fintype ι] (T R : ℝ) where
  τ : ℝ → ℝ
  b : ι → ℝ
  A : ℝ → Matrix ι ι ℝ
  start : ι → ℝ
  col : ι → ℝ
  zero : τ 0 = 0
  cont : Continuous τ
  mono : MonotoneOn τ (Icc 0 T)
  speed : ∀ i, b i ∈ Icc (0:ℝ) 2
  bound : ∃ C, ∀ t ∈ Icc 0 T, ∀ i, ∑ k, |A t k i| < C
  terminal : (T,0) ∈ cone τ T R

namespace Experiment
variable (D : Experiment ι T R)

def Reads (f : C(Icc 0 R,ℝ)) (w : ℝ) : Prop :=
  ∃ G : ℝ → ℝ → ι → ℝ, Transport D.τ D.b D.A T G ∧
    (∀ x : Icc 0 R, ∀ i, G 0 x i = f x * D.start i) ∧
    w = dotProduct (G T 0) D.col

variable {D} {f g : C(Icc 0 R,ℝ)} {w v : ℝ}

lemma Reads.add (h : D.Reads f w) (k : D.Reads g v) : D.Reads (f+g) (w+v) := by
  obtain ⟨G,hG,iG,rfl⟩ := h
  obtain ⟨H,hH,iH,rfl⟩ := k
  refine ⟨G+H,⟨fun i => (hG.cont i).add (hH.cont i),?_⟩,?_,?_⟩
  · intro t ht x i
    simp only [Pi.add_apply,Matrix.add_vecMul]
    exact (hG.eqn t ht x i).fun_add (hH.eqn t ht x i)
  · intro x i
    simp only [Pi.add_apply,ContinuousMap.add_apply,iG,iH,add_mul]
  · simp only [Pi.add_apply,add_dotProduct]

lemma Reads.smul (h : D.Reads f w) (c : ℝ) : D.Reads (c • f) (c*w) := by
  obtain ⟨G,hG,iG,rfl⟩ := h
  refine ⟨c • G,⟨fun i => continuous_const.mul (hG.cont i),?_⟩,?_,?_⟩
  · intro t ht x i
    simp only [Pi.smul_apply, Matrix.smul_vecMul,smul_eq_mul]
    exact (hG.eqn t ht x i).const_mul c
  · intro x i
    simp only [Pi.smul_apply,ContinuousMap.smul_apply,iG,smul_eq_mul,mul_assoc]
  · simp only [Pi.smul_apply,smul_dotProduct,smul_eq_mul]

lemma Reads.sub (h : D.Reads f w) (k : D.Reads g v) : D.Reads (f-g) (w-v) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

lemma reads_zero (D : Experiment ι T R) : D.Reads 0 0 := by
  refine ⟨0,⟨fun i => continuous_const,?_⟩,by simp,by simp⟩
  intro t ht x i
  simpa using hasDerivAt_const t (0:ℝ)

lemma reads_bound (D : Experiment ι T R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f w, D.Reads f w → |w| ≤ B*‖f‖ := by
  obtain ⟨C,hC⟩ := D.bound
  let K := Real.exp (C*T)*‖D.start‖
  have kp : 0 ≤ K := by unfold K; positivity
  refine ⟨K*(∑ i, |D.col i|),by positivity,?_⟩
  rintro f w ⟨G,hG,init,rfl⟩
  have hi (x : ℝ) (hx : x ∈ Icc 0 R) (i : ι) : |G 0 x i| ≤ ‖D.start‖*‖f‖ := by
    rw [init ⟨x,hx⟩ i,abs_mul,mul_comm]
    exact mul_le_mul (norm_le_pi_norm D.start i) (f.norm_coe_le_norm ⟨x,hx⟩)
      (abs_nonneg _) (norm_nonneg _)
  have bd (j : ι) : |G T 0 j| ≤ K*‖f‖ := by
    unfold K
    rw [mul_assoc]
    exact transport_bound D.cont D.zero D.mono D.speed hC hG hi (by positivity) D.terminal j
  unfold dotProduct
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_right_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (bd i) (abs_nonneg _)

def observationSpace (D E : Experiment ι T R) : Submodule ℝ C(Icc 0 R,ℝ) where
  carrier := {f | ∃ w, D.Reads f w ∧ E.Reads f w}
  zero_mem' := ⟨0,D.reads_zero,E.reads_zero⟩
  add_mem' := by
    rintro f g ⟨x,a,b⟩ ⟨y,c,d⟩
    exact ⟨_,a.add c,b.add d⟩
  smul_mem' := by
    rintro r f ⟨x,a,b⟩
    exact ⟨_,a.smul r,b.smul r⟩

lemma compare {E : Experiment ι T R}
    (hd : (observationSpace D E).topologicalClosure = ⊤)
    (hf : D.Reads f w) (hg : E.Reads f v) : w = v := by
  obtain ⟨B,hB,bd⟩ := D.reads_bound
  obtain ⟨C,hC,bc⟩ := E.reads_bound
  have near : f ∈ closure (observationSpace D E : Set C(Icc 0 R,ℝ)) := by
    change f ∈ (observationSpace D E).topologicalClosure
    rw [hd]; trivial
  by_contra ne
  have pos : 0 < |w-v| := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨g,⟨u,h1,h2⟩,lt⟩ := Metric.mem_closure_iff.mp near
    (|w-v|/(B+C+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ (by positivity)] at lt
  have z : |w-v| ≤ |w-u| + |v-u| := by
    simpa only [sub_sub_sub_cancel_right] using abs_sub (w-u) (v-u)
  linarith [bd _ _ (hf.sub h1),bc _ _ (hg.sub h2),norm_nonneg (f-g)]

end Experiment
end TestComparison

def minusCoord (R : ℝ) : C(Icc 0 R, ℝ) := ⟨fun x => -x.val, continuous_subtype_val.neg⟩

lemma experiment_continue {ι : Type} [Fintype ι] {T R : ℝ} {S : Set ℝ} (hs : Spacings S)
    (D E : Experiment ι T R)
    (he : ∀ r ∈ S, ∃ w, D.Reads (expTest (minusCoord R) r) w ∧
      E.Reads (expTest (minusCoord R) r) w)
    {f : C(Icc 0 R,ℝ)} {u v : ℝ} (hu : D.Reads f u) (hv : E.Reads f v) : u = v := by
  apply Experiment.compare _ hu hv
  have hi : Function.Injective (minusCoord R) := by
    intro x y h
    exact Subtype.ext (neg_injective h)
  have le : Submodule.span ℝ (expTest (minusCoord R) '' S) ≤ Experiment.observationSpace D E := by
    rw [Submodule.span_le]
    rintro _ ⟨r,hr,rfl⟩
    exact he r hr
  apply top_unique
  rw [← spacing_dense (minusCoord R) hs hi]
  exact fun _ hx => closure_mono le hx

def splitLin (b : ℝ) : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) where
  toFun := splitChange b
  map_add' x y := by ext i; fin_cases i <;> simp [splitChange] <;> ring
  map_smul' k x := by ext i; fin_cases i <;> simp [splitChange] <;> ring

def shiftRow (p : Fin 15 → ℝ) (i : Fin 15) :=
  dotProduct p (splitChange 1 (Pi.single i 1))

lemma shift_apply (p y : Fin 15 → ℝ) :
    dotProduct (shiftRow p) y = dotProduct p (splitChange 1 y) := by
  have hy : ∑ j, y j • Pi.single j (1 : ℝ) = y := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  change _ = dotProduct p (splitLin 1 y)
  conv_rhs => rw [← hy, map_sum, dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]
    rfl

def drift (c : Rates) : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.of fun i j => transformed c (Pi.single j 1) i

lemma split_cont (b : ℝ) (y : ℝ → Fin 15 → ℝ) (hy : ∀ i, Continuous fun t => y t i)
    (i : Fin 15) : Continuous fun t => splitChange b (y t) i := by
  fin_cases i <;> simp [splitChange] <;> fun_prop

lemma drift_cont (M : Model L) (i j : Fin 15) : Continuous fun t => drift (M.rate t) i j :=
  split_cont (-1) (fun t => linkedQ (M.rate t) 0 (splitChange 1 (Pi.single j 1)))
    (fun k => (linked_smooth M.allowed _ _ k 0).continuous) i

lemma drift_bound (M : Model L) (T : ℝ) :
    ∃ C, ∀ t ∈ Icc 0 T, ∀ i, ∑ k, |drift (M.rate t) k i| < C := by
  let f := fun t => ∑ i, ∑ k, |drift (M.rate t) k i|
  have hc : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => (drift_cont M k i).abs
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hc.continuousOn
  refine ⟨C+1,fun t ht i => ?_⟩
  have h : ∑ k, |drift (M.rate t) k i| ≤ f t :=
    Finset.single_le_sum (f := fun j => ∑ k, |drift (M.rate t) k j|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  exact (h.trans ((le_abs_self _).trans (hC t ht))).trans_lt (lt_add_one _)

def clock (M : Model L) (t : ℝ) := ∫ x in (0:ℝ)..t, (M.rate x).q

lemma clock_zero (M : Model L) : clock M 0 = 0 := by simp [clock]

lemma clock_deriv (M : Model L) (t : ℝ) : HasDerivAt (clock M) (M.rate t).q t := by
  have hc := (M.allowed.q_pos.1 0).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma clock_cont (M : Model L) : Continuous (clock M) :=
  continuous_iff_continuousAt.mpr fun t => (clock_deriv M t).continuousAt

lemma clock_mono (M : Model L) {T : ℝ} (hT : T ≤ L) :
    StrictMonoOn (clock M) (Icc 0 T) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (clock_cont M).continuousOn
  intro t ht
  rw [(clock_deriv M t).deriv]
  exact M.allowed.q_pos.2 t (Icc_subset_Icc_right hT (interior_subset ht))

lemma speeds_range (i : Fin 15) : speeds i ∈ Icc (0:ℝ) 2 := by
  fin_cases i <;> norm_num [speeds]

structure RowSolution (M : Model L) (r : ℝ) where
  p : ℝ → Fin 15 → ℝ
  cont : ∀ i, Continuous fun t => p t i
  init : p 0 = fun i => if i = 0 then 1 else 0
  eqn : ∀ t ∈ Icc 0 L, ∀ y : Fin 15 → ℝ, HasDerivAt (fun s => dotProduct (p s) y)
    (dotProduct (p t) (linkedQ (M.rate t) r y)) t

def observedRow (M : Model L) {r : ℝ} (hr : 0 < r) : RowSolution M r :=
  ⟨M.P r,fun i => (M.P_smooth r hr i 0).continuous,M.P_zero r hr,M.P_eq r hr⟩

lemma all_rows (M : Model L) (r : ℝ) : Nonempty (RowSolution M r) := by
  obtain ⟨p,hp,sp,dp⟩ := solve_row (fun t => linkedMatrix (M.rate t) r)
    (fun i j => linked_smooth M.allowed r (Pi.single j 1) i)
    (fun i => if i = 0 then 1 else 0)
  refine ⟨⟨p,fun i => (sp i 0).continuous,hp,?_⟩⟩
  intro t _ y
  rw [← linked_action,Matrix.dotProduct_mulVec]
  exact dot_deriv (dp t) y

namespace RowSolution

variable {M : Model L} {r : ℝ} (P : RowSolution M r)

lemma shift_deriv {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 15) :
    HasDerivAt (fun s => shiftRow (P.p s) i)
      (Matrix.vecMul (shiftRow (P.p t)) (drift (M.rate t)) i -
        r*(M.rate t).q*speeds i*shiftRow (P.p t) i) t := by
  let e : Fin 15 → ℝ := Pi.single i 1
  have d := P.eqn t ht (splitChange 1 e)
  have hz : ∀ y, splitChange 1 (splitChange (-1) y) = y :=
    fun y => by simpa using split_inverse (-1) y
  have hd : (fun j => transformed (M.rate t) e j - r*(M.rate t).q*speeds j*e j) =
      transformed (M.rate t) e - (r*(M.rate t).q*speeds i) • e := by
    ext j
    by_cases h : j = i <;> simp [e,h]
  have eq := shift_apply (P.p t) (splitChange (-1) (linkedQ (M.rate t) r (splitChange 1 e)))
  rw [hz,split_eq,hd,dotProduct_sub,dotProduct_smul,smul_eq_mul] at eq
  rw [← eq,show dotProduct (shiftRow (P.p t)) e = shiftRow (P.p t) i from
    dotProduct_single_one _ _] at d
  exact d

def wave (s x : ℝ) : Fin 15 → ℝ := Real.exp (-r*x) • shiftRow (P.p s)

lemma transport {T : ℝ} (hT : T ≤ L) :
    Transport (clock M) speeds (fun t => drift (M.rate t)) T P.wave := by
  constructor
  · intro i
    have h : Continuous (fun s => shiftRow (P.p s) i) := by
      unfold shiftRow dotProduct
      exact continuous_finsetSum _ fun k _ => (P.cont k).mul continuous_const
    exact (continuous_const.mul continuous_snd).rexp.mul (h.comp continuous_fst)
  intro t ht x i
  have dr := (((clock_deriv M t).const_sub (clock M t)).const_mul (speeds i)).const_add x
  have d := ((dr.const_mul (-r)).exp).fun_mul
    (P.shift_deriv (Icc_subset_Icc_right hT ht) i)
  simp only [wave,Pi.smul_apply,Matrix.smul_vecMul,smul_eq_mul]
  convert d using 1 <;> try rfl
  simp only [sub_self,mul_zero,add_zero]
  ring

end RowSolution

def observe (M : Model L) {T R : ℝ} (ht : T ∈ Icc 0 L)
    (hr : 2*clock M T ≤ R) (y : Fin 15 → ℝ) : Experiment (Fin 15) T R where
  τ := clock M
  b := speeds
  A := fun t => drift (M.rate t)
  start := shiftRow (fun i => if i = 0 then 1 else 0)
  col := splitChange (-1) y
  zero := clock_zero M
  cont := clock_cont M
  mono := (clock_mono M ht.2).monotoneOn
  speed := speeds_range
  bound := drift_bound M T
  terminal := ⟨right_mem_Icc.mpr ht.1,le_rfl,by simpa using hr⟩

lemma reads_row {M : Model L} {T R r : ℝ} (ht : T ∈ Icc 0 L)
    (hR : 2*clock M T ≤ R) (y : Fin 15 → ℝ) (P : RowSolution M r) :
    (observe M ht hR y).Reads (expTest (minusCoord R) r) (dotProduct (P.p T) y) := by
  refine ⟨P.wave,P.transport ht.2,?_,?_⟩
  · intro x i
    rw [expTest_apply]
    simp [RowSolution.wave,minusCoord,observe,P.init]
  · change _ = dotProduct (P.wave T 0) (splitChange (-1) y)
    simp only [RowSolution.wave,mul_zero,Real.exp_zero,one_smul,shift_apply]
    rw [show splitChange 1 (splitChange (-1) y) = y from by simpa using split_inverse (-1) y]

lemma extend_spacing {M N : Model L} {S : Set ℝ} (hs : Spacings S)
    {T : ℝ} (ht : T ∈ Icc 0 L) (x y : Fin 15 → ℝ)
    (he : ∀ r ∈ S, dotProduct (M.P r T) x = dotProduct (N.P r T) y)
    {r : ℝ} (P : RowSolution M r) (Q : RowSolution N r) :
    dotProduct (P.p T) x = dotProduct (Q.p T) y := by
  let R := max (2*clock M T) (2*clock N T)
  have hm : 2*clock M T ≤ R := le_max_left _ _
  have hn : 2*clock N T ≤ R := le_max_right _ _
  refine experiment_continue hs _ _ ?_ (reads_row ht hm x P) (reads_row ht hn y Q)
  intro u hu
  refine ⟨dotProduct (M.P u T) x,reads_row ht hm x (observedRow M (hs.1 u hu)),?_⟩
  rw [he u hu]
  exact reads_row ht hn y (observedRow N (hs.1 u hu))

def orderedCol (M : Model L) (s t : ℝ) :=
  firstExit (M.rate s) ((M.V s * M.U t).mulVec (hazard (M.rate t)))

lemma extended_observations {M N : Model L} {S : Set ℝ} (hs : Spacings S)
    (law : ∀ r ∈ S, SameLaw M N r) {r : ℝ} (P : RowSolution M r) (Q : RowSolution N r)
    {s : ℝ} (hi : s ∈ Ioo 0 L) :
    dotProduct (P.p s) (diagCol (M.rate s)) = dotProduct (Q.p s) (diagCol (N.rate s)) ∧
    ∀ t ∈ Ioo s L, dotProduct (P.p s) (orderedCol M s t) =
      dotProduct (Q.p s) (orderedCol N s t) := by
  constructor
  · exact extend_spacing hs (Ioo_subset_Icc_self hi) _ _ (fun u hu => by
      rw [← simultaneous_col,← simultaneous_col]
      exact (law u hu).1 s hi) P Q
  · exact fun t ht => extend_spacing hs (Ioo_subset_Icc_self hi) _ _
      (fun u hu => (law u hu).2.1 s t hi.1 ht.1 ht.2) P Q

section Barrier
variable {ι : Type} [Fintype ι] {T : ℝ}

lemma first_touch (y B dy dB : ℝ → ι → ℝ)
    (cy : ∀ i, Continuous fun s => y s i)
    (hy : ∀ i t, t ∈ Icc 0 T → HasDerivAt (fun s => y s i) (dy t i) t)
    (hb : ∀ i t, HasDerivAt (fun s => B s i) (dB t i) t)
    (init : ∀ i, |y 0 i| < B 0 i)
    (cross : ∀ t ∈ Ioc 0 T, (∀ i, |y t i| ≤ B t i) →
      ∀ i, |y t i| = B t i → ∀ σ : ℝ, |σ| = 1 → σ*y t i = B t i → σ*dy t i < dB t i) :
    ∀ t ∈ Icc 0 T, ∀ i, |y t i| < B t i := by
  let bad := ⋃ i, {t | B t i ≤ |y t i|}
  have hc : IsClosed bad := isClosed_iUnion_of_finite fun i =>
    isClosed_le (continuous_iff_continuousAt.mpr fun t => (hb i t).continuousAt)
      (cy i).abs
  intro u hu j
  by_contra! h
  have ne : (Icc 0 T ∩ bad).Nonempty := ⟨u,hu,mem_iUnion.mpr ⟨j,h⟩⟩
  obtain ⟨t,⟨ht,hbad⟩,lo⟩ := (isCompact_Icc.inter_right hc).exists_isMinOn ne continuousOn_id
  obtain ⟨i,hi⟩ := mem_iUnion.mp hbad
  change B t i ≤ |y t i| at hi
  have pt : 0 < t := lt_of_le_of_ne ht.1 (by intro e; subst t; exact (init i).not_ge hi)
  have earlier (s : ℝ) (hs : s ∈ Ioo 0 t) (k : ι) : |y s k| < B s k := by
    by_contra! hn
    exact hs.2.not_ge (lo (show s ∈ Icc 0 T ∩ bad from
      ⟨⟨hs.1.le,hs.2.le.trans ht.2⟩,mem_iUnion.mpr ⟨k,hn⟩⟩))
  have all (k : ι) : |y t k| ≤ B t k := by
    exact le_of_tendsto_of_tendsto (cy k).continuousAt.abs.continuousWithinAt
      (hb k t).continuousAt.continuousWithinAt
      (eventually_of_mem (Ioo_mem_nhdsLT pt) fun s hs => (earlier s hs k).le)
  have eq := (all i).antisymm hi
  obtain ⟨σ,hσ,sign⟩ : ∃ σ : ℝ, |σ| = 1 ∧ σ*y t i = B t i := by
    rcases le_total 0 (y t i) with p|p
    · exact ⟨1,abs_one,by rw [one_mul,← eq,abs_of_nonneg p]⟩
    · exact ⟨-1,by simp,by rw [neg_one_mul,← eq,abs_of_nonpos p]⟩
  have l := left_min_deriv pt ((hb i t).fun_sub ((hy i t ht).const_mul σ)) (by
    intro s hs
    have z : σ*y s i ≤ |y s i| := by
      simpa [abs_mul,hσ] using le_abs_self (σ*y s i)
    linarith [earlier s hs i])
  exact (not_le_of_gt (sub_pos.mpr (cross t ⟨pt,ht.2⟩ all i eq σ hσ sign))) l

def envelope (C c H n d t : ℝ) :=
  Real.exp (C*t)*(H/n*(2-Real.exp (-(n*c)*t)) + d*Real.exp (-(n*c)*t))

def envelopeD (C c H n d t : ℝ) :=
  C*envelope C c H n d t +
    Real.exp (C*t)*(H*c*Real.exp (-(n*c)*t) - n*c*d*Real.exp (-(n*c)*t))

lemma envelope_deriv (C c H n d t : ℝ) (hn : 0 < n) :
    HasDerivAt (envelope C c H n d) (envelopeD C c H n d t) t := by
  have k := (((hasDerivAt_id' t).const_mul (-(n*c))).exp)
  have e := (((hasDerivAt_id' t).const_mul C).exp).fun_mul
    (((k.const_sub 2).const_mul (H/n)).fun_add (k.const_mul d))
  convert e using 1 <;> try rfl
  unfold envelopeD envelope
  field_simp
  ring

lemma envelope_dom {C c H n t d l F : ℝ} (hc : 0 < c) (hp : 0 < C)
    (hh : 0 < H) (hn : 0 < n) (ht : 0 ≤ t)
    (hs : (d = 0 ∧ l = 0 ∧ F = 0) ∨ (d = 3 ∧ c ≤ l ∧ F < H*c))
    (hH : 3*C < H*c) :
    C*envelope C c H n 3 t + F - n*l*envelope C c H n d t < envelopeD C c H n d t := by
  let e := Real.exp (C*t)
  let a := Real.exp (-(n*c)*t)
  have he : 1 ≤ e := Real.one_le_exp_iff.mpr (by positivity)
  have ep : 0 < e := Real.exp_pos _
  have ap : 0 < a := Real.exp_pos _
  have al : a ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) ht)
  rcases hs with ⟨rfl,rfl,rfl⟩|⟨rfl,hl,hf⟩
  · unfold envelopeD envelope
    linarith only [mul_pos (sub_pos.mpr hH) (mul_pos ep ap)]
  · have base : H*c ≤ n*l*(e*(H/n*(2-a))) := by
      have h1 : 1 ≤ e*(2-a) := one_le_mul_of_one_le_of_one_le he (by linarith)
      calc
        _ ≤ H*l*(e*(2-a)) := by
          simpa only [mul_one] using mul_le_mul (mul_le_mul_of_nonneg_left hl hh.le)
            h1 zero_le_one (mul_nonneg hh.le (hc.le.trans hl))
        _ = _ := by field_simp
    have hd := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ n*3*e*a by positivity)
    unfold envelopeD envelope
    linarith only [base,hf,hd,show 0 < e*(H*c*a) by positivity]

end Barrier

/- At negative auxiliary spacings, exponential rescaling damps the two
lower blocks. The upper block converges to the tilted pair at positive times. -/
section Decay
variable {ι : Type} [Fintype ι]

lemma drift_est {C B : ℝ} (A : Matrix ι ι ℝ) (y : ι → ℝ) (i : ι)
    (hb : 0 ≤ B) (hc : ∑ k, |A k i| < C) (hy : ∀ k, |y k| ≤ B) :
    |Matrix.vecMul y A i| ≤ C*B := by
  change |∑ k, y k * A k i| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc.le hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (hy k) (abs_nonneg _)

lemma decay_estimate {C c H n T : ℝ} (hp : 0 < C) (hc : 0 < c)
    (hh : 0 < H) (hn : 0 < n) (hH : 3*C < H*c)
    (A : ℝ → Matrix ι ι ℝ) (l F : ℝ → ι → ℝ) (d : ι → ℝ)
    (ha : ∀ t ∈ Icc 0 T, ∀ i, ∑ k, |A t k i| < C)
    (hd : ∀ t ∈ Icc 0 T, ∀ i, (d i = 0 ∧ l t i = 0 ∧ F t i = 0) ∨
      (d i = 3 ∧ c ≤ l t i ∧ |F t i| < H*c))
    (y : ℝ → ι → ℝ) (cy : ∀ i, Continuous fun s => y s i)
    (init : ∀ i, |y 0 i| ≤ d i)
    (dy : ∀ i t, t ∈ Icc 0 T → HasDerivAt (fun s => y s i)
      (Matrix.vecMul (y t) (A t) i + F t i - n*l t i*y t i) t) :
    ∀ t ∈ Icc 0 T, ∀ i, |y t i| < envelope C c H n (d i) t := by
  refine first_touch y (fun t i => envelope C c H n (d i) t) _ _
    cy dy (fun i t => envelope_deriv C c H n (d i) t hn) ?_ ?_
  · intro i
    simp [envelope]
    linarith [init i,show 0 < H/n by positivity]
  intro t ht all i _ σ hσ eq
  have it := Ioc_subset_Icc_self ht
  have al : Real.exp (-(n*c)*t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.1.le)
  have pos : 0 ≤ envelope C c H n 3 t := by
    unfold envelope
    have : 0 < 2-Real.exp (-(n*c)*t) := by linarith
    positivity
  have mx (j) : |y t j| ≤ envelope C c H n 3 t := by
    refine (all j).trans ?_
    unfold envelope
    have dh : d j ≤ 3 := by rcases hd t it j with h|h <;> linarith [h.1]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right dh (Real.exp_pos _).le)) (Real.exp_pos _).le
  have b := drift_est (A t) (y t) i pos (ha t it i) mx
  have sig (z : ℝ) : σ*z ≤ |z| := by simpa [abs_mul,hσ] using le_abs_self (σ*z)
  have g := envelope_dom (t := t) (d := d i) (l := l t i) (F := |F t i|)
    hc hp hh hn ht.1.le (by simpa using hd t it i) hH
  rw [mul_sub,mul_add,← mul_assoc σ (n * l t i),mul_comm σ (n * l t i),mul_assoc,eq]
  exact lt_of_le_of_lt (sub_le_sub (add_le_add
    ((sig _).trans b) (sig _)) le_rfl) g

lemma envelope_limit (C c H d t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    Tendsto (fun n => envelope C c H n d t) atTop (𝓝 0) := by
  have e : Tendsto (fun n : ℝ => Real.exp (-(n*c)*t)) atTop (𝓝 0) := by
    simp only [neg_mul,mul_assoc]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const (mul_pos hc ht)))
  have h : Tendsto (fun n : ℝ => H/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  simpa [envelope] using ((h.mul (tendsto_const_nhds (x := (2:ℝ)) |>.sub e)).add
    (e.const_mul d)).const_mul (Real.exp (C*t))

end Decay

def transientSize (i : Fin 15) : ℝ := if speeds i = 2 then 0 else 3

def damping (c : Rates) (i : Fin 15) := c.q*(2-speeds i)

def incoming (c : Rates) (p : Fin 3 → ℝ) :=
  Matrix.vecMul (embedPair p) (drift c) - embedPair (Matrix.vecMul p (tiltQ c))

lemma embed_dot (p : Fin 3 → ℝ) (y : Fin 15 → ℝ) :
    dotProduct (embedPair p) y = dotProduct p (front y) := by
  simp [dotProduct,Fin.sum_univ_succ,embedPair,front]

lemma incoming_zero (c : Rates) (p : Fin 3 → ℝ) (i : Fin 15) (hi : speeds i = 2) :
    incoming c p i = 0 := by
  have eq (j : Fin 15) (k : Fin 3) (e : (Pi.single j 1 : Fin 15 → ℝ) =
      embedPair (Pi.single k 1)) :
      Matrix.vecMul (embedPair p) (drift c) j = Matrix.vecMul p (tiltQ c) k := by
    change dotProduct (embedPair p) (transformed c (Pi.single j 1)) = _
    rw [embed_dot,e,split_front,Matrix.dotProduct_mulVec,dotProduct_single_one]
  unfold incoming
  rw [Pi.sub_apply,sub_eq_zero]
  fin_cases i <;> norm_num [speeds] at hi
  · exact eq 0 0 (by ext i; fin_cases i <;> norm_num [embedPair,Pi.single_apply])
  · exact eq 1 1 (by ext i; fin_cases i <;> norm_num [embedPair,Pi.single_apply])
  · exact eq 2 2 (by ext i; fin_cases i <;> norm_num [embedPair,Pi.single_apply])

lemma damp_zero (p : Fin 3 → ℝ) (i : Fin 15) :
    (2-speeds i)*embedPair p i = 0 := by
  fin_cases i <;> simp [speeds,embedPair]

lemma initial_size (i : Fin 15) :
    |shiftRow (fun i => if i = 0 then 1 else 0) i - embedPair ![1,0,0] i| ≤ transientSize i := by
  fin_cases i <;> norm_num [shiftRow,dotProduct,Pi.single_apply,splitChange,embedPair,
    transientSize,speeds]

variable {M : Model L}

lemma embed_cont (p : ℝ → Fin 3 → ℝ) (hp : ∀ i, Continuous fun t => p t i)
    (i : Fin 15) : Continuous fun t => embedPair (p t) i := by
  fin_cases i <;> simp [embedPair] <;> fun_prop

lemma incoming_cont (U : Tilt M) (i : Fin 15) :
    Continuous (fun t => incoming (M.rate t) (U.p t) i) := by
  have v (i : Fin 3) : Continuous (fun t => Matrix.vecMul (U.p t) (tiltQ (M.rate t)) i) := by
    have a := (M.allowed.a_pos.1 0).continuous
    have d := (M.allowed.d_pos.1 0).continuous
    have m := (M.allowed.m_pos.1 0).continuous
    have n := (M.allowed.n_pos.1 0).continuous
    have p := fun j => (U.smooth j 0).continuous
    fin_cases i <;> simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,tiltQ] <;> fun_prop
  have p : ∀ i, Continuous fun t => embedPair (U.p t) i := by
    intro i
    have h := fun j => (U.smooth j 0).continuous
    fin_cases i <;> simp [embedPair] <;> fun_prop
  apply Continuous.sub
  · change Continuous (fun t => ∑ j, embedPair (U.p t) j * drift (M.rate t) j i)
    exact continuous_finsetSum _ fun j _ => (p j).mul (drift_cont M j i)
  · exact embed_cont _ v i

def scaledError (U : Tilt M) {n : ℝ} (P : RowSolution M (-n)) (t : ℝ) :=
  Real.exp (-(2*n)*clock M t) • shiftRow (P.p t) - embedPair (U.p t)

lemma scaled_cont (U : Tilt M) {n : ℝ} (P : RowSolution M (-n)) (i : Fin 15) :
    Continuous (fun t => scaledError U P t i) := by
  have h : Continuous fun t => shiftRow (P.p t) i := by
    unfold shiftRow dotProduct
    exact continuous_finsetSum _ fun k _ => (P.cont k).mul continuous_const
  have d : Continuous fun t => embedPair (U.p t) i := by
    have u := fun j => (U.smooth j 0).continuous
    fin_cases i <;> simp [embedPair] <;> fun_prop
  exact ((continuous_const.mul (clock_cont M)).rexp.mul h).sub d

lemma scaled_deriv (U : Tilt M) {n : ℝ} (P : RowSolution M (-n)) (i : Fin 15)
    (t : ℝ) (ht : t ∈ Icc 0 L) :
    HasDerivAt (fun s => scaledError U P s i)
      (Matrix.vecMul (scaledError U P t) (drift (M.rate t)) i +
       incoming (M.rate t) (U.p t) i - n*damping (M.rate t) i*scaledError U P t i) t := by
  have d : HasDerivAt (fun s => embedPair (U.p s) i)
      (embedPair (Matrix.vecMul (U.p t) (tiltQ (M.rate t))) i) t := by
    fin_cases i <;> simp [embedPair] <;> first | exact U.eqn t ht _ | exact hasDerivAt_const _ _
  have e := ((((clock_deriv M t).const_mul (-(2*n))).exp).fun_mul
    (P.shift_deriv ht i)).fun_sub d
  simp only [scaledError,Matrix.sub_vecMul,Matrix.smul_vecMul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  convert e using 1
  simp only [incoming,damping,Pi.sub_apply]
  linarith only [congrArg (fun z => n*(M.rate t).q*z) (damp_zero (U.p t) i)]

lemma scale_constants (U : Tilt M) (hL : 0 < L) :
    ∃ C c H : ℝ, 0 < C ∧ 0 < c ∧ 0 < H ∧
    ∀ n : ℝ, 0 < n → ∀ P : RowSolution M (-n), ∀ t ∈ Icc 0 L, ∀ i,
      |scaledError U P t i| < envelope C c H n (transientSize i) t := by
  obtain ⟨C,hC⟩ := drift_bound M L
  have cp : 0 < C := lt_of_le_of_lt (by positivity) (hC 0 (left_mem_Icc.mpr hL.le) 0)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le)
    (M.allowed.q_pos.1 0).continuous.continuousOn
  let c := (M.rate t).q
  have hc : 0 < c := M.allowed.q_pos.2 t ht
  have cont : Continuous fun t => incoming (M.rate t) (U.p t) :=
    continuous_pi (incoming_cont U)
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) cont.continuousOn
  let H := (3*C+|B|+1)/c
  have hh : 0 < H := by unfold H; positivity
  have hH : H*c = 3*C+|B|+1 := div_mul_cancel₀ _ hc.ne'
  refine ⟨C,c,H,cp,hc,hh,fun n hn P => decay_estimate cp hc hh hn
    (by linarith [abs_nonneg B]) (fun s => drift (M.rate s)) (fun s => damping (M.rate s))
    (fun s => incoming (M.rate s) (U.p s)) transientSize hC ?_ _
    (scaled_cont U P) ?_ (scaled_deriv U P)⟩
  · intro s hs i
    by_cases e : speeds i = 2
    · exact Or.inl ⟨by simp [transientSize,e],by simp [damping,e],incoming_zero _ _ _ e⟩
    have hl : 1 ≤ 2-speeds i := by fin_cases i <;> norm_num [speeds] at *
    have le : c ≤ (M.rate s).q := hm hs
    have hi : |incoming (M.rate s) (U.p s) i| ≤ B :=
      (norm_le_pi_norm _ i).trans (b s hs)
    exact Or.inr ⟨by simp [transientSize,e],le.trans (le_mul_of_one_le_right
      (hc.le.trans le) hl),by linarith [le_abs_self B]⟩
  · intro i
    simpa [scaledError,P.init,clock_zero,U.init] using initial_size i

lemma scaled_limit (U : Tilt M) (P : ∀ n : ℝ, RowSolution M (-n))
    {t : ℝ} (ht : t ∈ Ioc 0 L) (y : Fin 15 → ℝ) :
    Tendsto (fun n => Real.exp (-(2*n)*clock M t)*dotProduct ((P n).p t) y)
      atTop (𝓝 (dotProduct (embedPair (U.p t)) (splitChange (-1) y))) := by
  obtain ⟨C,c,H,_,hc,_,bd⟩ := scale_constants U (ht.1.trans_le ht.2)
  have h (i : Fin 15) : Tendsto (fun n => scaledError U (P n) t i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (envelope_limit C c H (transientSize i) t hc ht.1)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with n hn
    exact (bd n hn (P n) t (Ioc_subset_Icc_self ht) i).le
  have e : Tendsto (fun n => dotProduct (scaledError U (P n) t) (splitChange (-1) y))
      atTop (𝓝 0) := by
    unfold dotProduct
    simpa only [zero_mul,Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (h i).mul_const (splitChange (-1) y i))
  have eh : splitChange 1 (splitChange (-1) y) = y := by simpa using split_inverse (-1) y
  simp only [scaledError,sub_dotProduct,smul_dotProduct,smul_eq_mul,shift_apply,eh] at e
  exact tendsto_sub_nhds_zero_iff.mp e

def tiltRead (U : Tilt M) (t : ℝ) (y : Fin 15 → ℝ) :=
  dotProduct (embedPair (U.p t)) (splitChange (-1) y)

lemma tilt_diag_pos (U : Tilt M) {t : ℝ} (ht : t ∈ Ioc 0 L) :
    0 < tiltRead U t (diagCol (M.rate t)) := by
  have it := Ioc_subset_Icc_self ht
  rw [tiltRead,split_diag,embed_dot]
  simp [dotProduct,Fin.sum_univ_succ,front,diagCol]
  exact add_pos (mul_pos (U.posA it) (M.allowed.a_pos.2 t it))
    (mul_pos (U.posB ht) (M.allowed.d_pos.2 t it))

lemma exp_rate_le {a b x y : ℝ} {f : ℝ → ℝ} (hx : 0 < x)
    (h : Tendsto (fun n => Real.exp (-(2*n)*a)*f n) atTop (𝓝 x))
    (g : Tendsto (fun n => Real.exp (-(2*n)*b)*f n) atTop (𝓝 y)) : a ≤ b := by
  by_contra! hab
  have hp : 0 < 2*(a-b) := by linarith
  have e : Tendsto (fun n : ℝ => Real.exp (-(n*(2*(a-b))))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hp))
  have t := e.mul g
  rw [zero_mul] at t
  have eq : (fun n => Real.exp (-(n*(2*(a-b))))*(Real.exp (-(2*n)*b)*f n)) =
      (fun n => Real.exp (-(2*n)*a)*f n) := by
    ext n
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  rw [eq] at t
  exact hx.ne' (tendsto_nhds_unique h t)

variable {N : Model L} {S : Set ℝ}

lemma clock_identified (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    {s : ℝ} (hi : s ∈ Ioo 0 L) : clock M s = clock N s := by
  obtain ⟨U⟩ := tilt_exists M
  obtain ⟨V⟩ := tilt_exists N
  let P := fun n : ℝ => Classical.choice (all_rows M (-n))
  let Q := fun n : ℝ => Classical.choice (all_rows N (-n))
  have e : (fun n => dotProduct ((P n).p s) (diagCol (M.rate s))) =
      (fun n => dotProduct ((Q n).p s) (diagCol (N.rate s))) :=
    funext fun n => (extended_observations hs law (P n) (Q n) hi).1
  have it := Ioo_subset_Ioc_self hi
  have h := scaled_limit U P it (diagCol (M.rate s))
  have g := scaled_limit V Q it (diagCol (N.rate s))
  have ee (n) := congrFun e n
  simp only [ee] at h
  exact le_antisymm (exp_rate_le (tilt_diag_pos U it) h g) (exp_rate_le (tilt_diag_pos V it) g h)

lemma split_identified (hL : 0 < L) (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r) :
    EqOn (fun t => (M.rate t).q) (fun t => (N.rate t).q) (Icc 0 L) := by
  have eq := eq_diff (f := clock M) (g := clock N)
    (show EqOn (clock M) (clock N) (Ioo 0 L) from fun _ ht => clock_identified hs law ht)
    (fun t _ => clock_deriv M t) (fun t _ => clock_deriv N t)
  rw [← closure_Ioo hL.ne]
  exact eq.closure (M.allowed.q_pos.1 0).continuous (N.allowed.q_pos.1 0).continuous

lemma tilt_observations (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (U : Tilt M) (V : Tilt N) {s : ℝ} (hi : s ∈ Ioo 0 L) :
    tiltRead U s (diagCol (M.rate s)) = tiltRead V s (diagCol (N.rate s)) ∧
    ∀ t ∈ Ioo s L, tiltRead U s (orderedCol M s t) = tiltRead V s (orderedCol N s t) := by
  let P := fun n : ℝ => Classical.choice (all_rows M (-n))
  let Q := fun n : ℝ => Classical.choice (all_rows N (-n))
  have trans (x y : Fin 15 → ℝ) (eq : ∀ n, dotProduct ((P n).p s) x = dotProduct ((Q n).p s) y) :
      tiltRead U s x = tiltRead V s y := by
    have h := scaled_limit U P (Ioo_subset_Ioc_self hi) x
    simp only [clock_identified hs law hi,eq] at h
    exact tendsto_nhds_unique h (scaled_limit V Q (Ioo_subset_Ioc_self hi) y)
  exact ⟨trans _ _ (fun n => (extended_observations hs law (P n) (Q n) hi).1),
    fun t ht => trans _ _ (fun n => (extended_observations hs law (P n) (Q n) hi).2 t ht)⟩

section Reconstruction


/-- Values of the first two derivatives at the sample time. -/
def slope0 (f : ℝ → ℝ) := deriv f 0
def second0 (f : ℝ → ℝ) := slope0 (deriv f)

lemma SmoothCurve.diff {f : ℝ → ℝ} (hf : SmoothCurve f) : Differentiable ℝ f :=
  (hf 1).differentiable (by simp)

lemma SmoothCurve.next {f : ℝ → ℝ} (hf : SmoothCurve f) : SmoothCurve (deriv f) :=
  fun k => (contDiff_succ_iff_deriv.mp (by simpa only [Nat.cast_succ] using hf (k+1))).2.2

lemma eq_slope0 {f g : ℝ → ℝ} (hl : 0 < L) (hf : SmoothCurve f) (hg : SmoothCurve g)
    (he : EqOn f g (Ioo 0 L)) : slope0 f = slope0 g :=
  right_deriv_eq hl he (hf.diff 0).hasDerivAt (hg.diff 0).hasDerivAt

lemma eq_second0 {f g : ℝ → ℝ} (hl : 0 < L) (hf : SmoothCurve f) (hg : SmoothCurve g)
    (he : EqOn f g (Ioo 0 L)) : second0 f = second0 g :=
  eq_slope0 hl hf.next hg.next (eq_diff he (fun t _ => (hf.diff t).hasDerivAt)
    (fun t _ => (hg.diff t).hasDerivAt))

lemma second_product {f g : ℝ → ℝ} (hf : SmoothCurve f) (hg : SmoothCurve g) :
    second0 (fun t => f t*g t) =
      second0 f*g 0 + 2*slope0 f*slope0 g + f 0*second0 g := by
  have d : deriv (fun t => f t*g t) = fun t => deriv f t*g t+f t*deriv g t :=
    funext fun t => ((hf.diff t).hasDerivAt.fun_mul (hg.diff t).hasDerivAt).deriv
  have e := (((hf.next.diff 0).hasDerivAt.fun_mul (hg.diff 0).hasDerivAt).fun_add
    ((hf.diff 0).hasDerivAt.fun_mul (hg.next.diff 0).hasDerivAt)).deriv
  unfold second0 slope0
  rw [d,e]
  ring

def rateD (M : Model L) (t : ℝ) : Rates :=
  ⟨deriv (fun s => (M.rate s).a) t,deriv (fun s => (M.rate s).d) t,
   deriv (fun s => (M.rate s).m) t,deriv (fun s => (M.rate s).n) t,
   deriv (fun s => (M.rate s).q) t⟩

def mixedHazard (M : Model L) (t : ℝ) :=
  hazard (rateD M t) + (pairQ (M.rate t)).mulVec (hazard (M.rate t))

lemma mixed_smooth (M : Model L) (i : Fin 3) : SmoothCurve (fun s => mixedHazard M s i) := by
  intro k
  have v : ContDiff ℝ k (fun t => hazard (rateD M t) i) := by
    fin_cases i
    · exact M.allowed.a_pos.1.next k
    · exact contDiff_const
    · exact M.allowed.d_pos.1.next k
  apply v.add
  change ContDiff ℝ k (fun t => ∑ j, pairQ (M.rate t) i j * hazard (M.rate t) j)
  exact ContDiff.sum fun j _ => (pair_smooth M.allowed i j k).mul (hazard_smooth M j k)

lemma hazard_deriv (M : Model L) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => hazard (M.rate s) i) (hazard (rateD M t) i) t := by
  fin_cases i
  · exact (M.allowed.a_pos.1.diff t).hasDerivAt
  · exact hasDerivAt_const _ _
  · exact (M.allowed.d_pos.1.diff t).hasDerivAt

lemma row_deriv {x y : ℝ → Fin 3 → ℝ} {u v : Fin 3 → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => x s i) (u i) t)
    (k : ∀ i, HasDerivAt (fun s => y s i) (v i) t) :
    HasDerivAt (fun s => dotProduct (x s) (y s))
      (dotProduct u (y t) + dotProduct (x t) v) t := by
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (h i).fun_mul (k i)

lemma density_deriv (M : Model L) {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 3) :
    HasDerivAt (fun s => pairDensity M s i)
      ((M.U t).mulVec (mixedHazard M t) i) t := by
  rw [mixedHazard, Matrix.mulVec_add,Matrix.mulVec_mulVec,Pi.add_apply,add_comm]
  exact row_deriv (x := fun s => M.U s i) (M.U_eq t ht i) (fun j => hazard_deriv M j t)

def kTilt (U : Tilt M) (s : ℝ) := dotProduct (U.p s) (hazard (M.rate s))
def weight (U : Tilt M) (s : ℝ) (i : Fin 3) := U.p s i * hazard (M.rate s) i
def lTilt (U : Tilt M) (s : ℝ) := dotProduct (weight U s) (hazard (M.rate s))
def rTilt (U : Tilt M) (s : ℝ) := Matrix.vecMul (weight U s) (M.V s)

lemma ksmooth (U : Tilt M) : SmoothCurve (kTilt U) := by
  intro k
  unfold kTilt dotProduct
  exact ContDiff.sum fun i _ => (U.smooth i k).mul (hazard_smooth M i k)

lemma lsmooth (U : Tilt M) : SmoothCurve (lTilt U) := by
  intro k
  unfold lTilt dotProduct weight
  exact ContDiff.sum fun i _ => ((U.smooth i k).mul (hazard_smooth M i k)).mul (hazard_smooth M i k)

lemma rsmooth (U : Tilt M) (i : Fin 3) : SmoothCurve (fun s => rTilt U s i) := by
  intro k
  change ContDiff ℝ k (fun s => ∑ j, U.p s j * hazard (M.rate s) j * M.V s j i)
  exact ContDiff.sum fun j _ => ((U.smooth j k).mul (hazard_smooth M j k)).mul (M.V_smooth j i k)

structure TiltData (U : Tilt M) (V : Tilt N) : Prop where
  k : EqOn (kTilt U) (kTilt V) (Ioo 0 L)
  l : EqOn (lTilt U) (lTilt V) (Ioo 0 L)
  ordered : ∀ s t, 0 < s → s < t → t < L →
    dotProduct (rTilt U s) (pairDensity M t) = dotProduct (rTilt V s) (pairDensity N t)

lemma tilt_data (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (U : Tilt M) (V : Tilt N) : TiltData U V := by
  have diag {M : Model L} (U : Tilt M) (s : ℝ) :
      tiltRead U s (diagCol (M.rate s)) = kTilt U s := by
    rw [tiltRead,split_diag,embed_dot]
    rfl
  have ord {M : Model L} (U : Tilt M) (s t : ℝ) :
      tiltRead U s (orderedCol M s t) = -dotProduct (rTilt U s) (pairDensity M t) := by
    rw [tiltRead,embed_dot,orderedCol,split_exit,rTilt,pairDensity,
       ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp only [dotProduct,weight,← Finset.sum_neg_distrib,mul_neg,neg_mul,mul_assoc]
  have o (s t : ℝ) (a : 0 < s) (b : s < t) (c : t < L) :
      dotProduct (rTilt U s) (pairDensity M t) = dotProduct (rTilt V s) (pairDensity N t) := by
    have e := (tilt_observations hs law U V ⟨a,b.trans c⟩).2 t ⟨b,c⟩
    simpa only [ord,neg_inj] using e
  refine ⟨fun s h => by simpa only [diag] using (tilt_observations hs law U V h).1,?_,o⟩
  intro s hi
  have con {M : Model L} (U : Tilt M) : Continuous fun t => dotProduct (rTilt U s) (pairDensity M t) :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (density_smooth M j 0).continuous
  have eq := at_left hi.2 (con U) (con V) (fun t h => o s t hi.1 h.1 h.2)
  simpa only [rTilt,pairDensity,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    inv_pair _ (hi.1.trans hi.2) (Ioo_subset_Icc_self hi), Matrix.one_mulVec,lTilt] using eq

lemma l_initial (U : Tilt M) (hl : 0 < L) :
    slope0 (lTilt U) = 2*(M.rate 0).a*(rateD M 0).a -
      (2*(M.rate 0).m+3*(M.rate 0).a)*(M.rate 0).a^2 := by
  have h (i) := ((U.eqn 0 (left_mem_Icc.mpr hl.le) i).fun_mul
    (hazard_deriv M i 0)).fun_mul (hazard_deriv M i 0)
  have e := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).deriv
  unfold slope0 lTilt dotProduct weight
  rw [e]
  simp [U.init,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,tiltQ,hazard]
  ring

lemma f_initial (M : Model L) (hl : 0 < L) (i : Fin 3) :
    slope0 (fun t => pairDensity M t i) = mixedHazard M 0 i := by
  simpa [slope0,M.U_zero] using (density_deriv M (left_mem_Icc.mpr hl.le) i).deriv

lemma r_initial (U : Tilt M) (hl : 0 < L) (i : Fin 3) :
    slope0 (fun t => rTilt U t i) =
      ![(rateD M 0).a - 2*(M.rate 0).a^2,-2*(M.rate 0).m*(M.rate 0).a,0] i := by
  have ht := left_mem_Icc.mpr hl.le
  have h (j) := ((U.eqn 0 ht j).fun_mul (hazard_deriv M j 0)).fun_mul (M.V_eq 0 ht j i)
  have e := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => h j)).deriv
  change deriv (fun s => ∑ j, U.p s j * hazard (M.rate s) j * M.V s j i) 0 = _
  rw [e,M.V_zero,U.init]
  fin_cases i <;> simp [Matrix.vecMul, dotProduct,Fin.sum_univ_succ,tiltQ,
    hazard,Matrix.one_apply,pairQ] <;> ring

variable {U : Tilt M} {V : Tilt N}

lemma TiltData.first (h : TiltData U V) (hl : 0 < L) :
    (M.rate 0).a = (N.rate 0).a ∧ (M.rate 0).m = (N.rate 0).m ∧ (rateD M 0).a = (rateD N 0).a ∧
    EqOn (fun t => pairDensity M t 0) (fun t => pairDensity N t 0) (Icc 0 L) := by
  have a := at_left hl (ksmooth U 0).continuous (ksmooth V 0).continuous h.k
  simp [kTilt,U.init,V.init,hazard,dotProduct,Fin.sum_univ_succ] at a
  have ha : 0 < (M.rate 0).a := M.allowed.a_pos.2 0 (left_mem_Icc.mpr hl.le)
  have f : EqOn (fun t => pairDensity M t 0) (fun t => pairDensity N t 0) (Icc 0 L) := by
    rw [← closure_Ioo hl.ne]
    apply EqOn.closure _ (density_smooth M 0 0).continuous (density_smooth N 0 0).continuous
    intro t ht
    have c {M : Model L} (U : Tilt M) : Continuous fun s => dotProduct (rTilt U s) (pairDensity M t) :=
      continuous_finsetSum _ fun i _ => (rsmooth U i 0).continuous.mul continuous_const
    have e := at_left ht.1 (c U) (c V) (fun s hs => h.ordered s t hs.1 hs.2 ht.2)
    simp [rTilt,M.V_zero,N.V_zero,weight,U.init,V.init,hazard,dotProduct,Fin.sum_univ_succ,← a] at e
    simpa [ha.ne'] using e
  have d := eq_slope0 hl (density_smooth M 0) (density_smooth N 0) (f.mono Ioo_subset_Icc_self)
  rw [f_initial M hl,f_initial N hl] at d
  simp [mixedHazard,hazard,pairQ,← a] at d
  have l := eq_slope0 hl (lsmooth U) (lsmooth V) h.l
  rw [l_initial U hl,l_initial V hl,← a] at l
  have m : (M.rate 0).m = (N.rate 0).m := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
    linarith only [l,congrArg (fun x => (M.rate 0).a*x) d]
  rw [m] at d
  exact ⟨a,m,by linarith,f⟩

lemma TiltData.middle (h : TiltData U V) (hl : 0 < L) :
    EqOn (fun t => pairDensity M t 1) (fun t => pairDensity N t 1) (Icc 0 L) := by
  obtain ⟨a,m,ad,f⟩ := h.first hl
  rw [← closure_Ioo hl.ne]
  apply EqOn.closure _ (density_smooth M 1 0).continuous (density_smooth N 1 0).continuous
  intro t ht
  have d {M : Model L} (U : Tilt M) :
      HasDerivAt (fun s => dotProduct (rTilt U s) (pairDensity M t))
        (dotProduct (fun i => slope0 (fun s => rTilt U s i)) (pairDensity M t)) 0 :=
    dot_deriv (fun i => ((rsmooth U i).diff 0).hasDerivAt) _
  have e := right_deriv_eq ht.1 (fun s hs => h.ordered s t hs.1 hs.2 ht.2) (d U) (d V)
  have f0 := f (Ioo_subset_Icc_self ht)
  simp only [dotProduct,Fin.sum_univ_succ,r_initial U hl,r_initial V hl,← a,← m,← ad,f0] at e
  have ha : 0 < (M.rate 0).a := M.allowed.a_pos.2 0 (left_mem_Icc.mpr hl.le)
  have hm : 0 < (M.rate 0).m := M.allowed.m_pos.2 0 (left_mem_Icc.mpr hl.le)
  simpa [ha.ne',hm.ne'] using e

def slopes (x : ℝ → Fin 3 → ℝ) (i : Fin 3) := slope0 (fun s => x s i)
def seconds (x : ℝ → Fin 3 → ℝ) (i : Fin 3) := second0 (fun s => x s i)
def pointD (x : ℝ → Fin 3 → ℝ) (s : ℝ) (i : Fin 3) := deriv (fun u => x u i) s

lemma dot_slope {x y : ℝ → Fin 3 → ℝ} (hx : ∀ i, SmoothCurve fun s => x s i)
    (hy : ∀ i, SmoothCurve fun s => y s i) :
    slope0 (fun s => dotProduct (x s) (y s)) =
      dotProduct (slopes x) (y 0) + dotProduct (x 0) (slopes y) :=
  (row_deriv (x := x) (y := y) (fun i => ((hx i).diff 0).hasDerivAt)
    (fun i => ((hy i).diff 0).hasDerivAt)).deriv

lemma dot_second {x y : ℝ → Fin 3 → ℝ} (hx : ∀ i, SmoothCurve fun s => x s i)
    (hy : ∀ i, SmoothCurve fun s => y s i) :
    second0 (fun s => dotProduct (x s) (y s)) =
      dotProduct (seconds x) (y 0) + 2*dotProduct (slopes x) (slopes y) +
      dotProduct (x 0) (seconds y) := by
  have e : deriv (fun s => dotProduct (x s) (y s)) = fun t =>
      dotProduct (pointD x t) (y t) + dotProduct (x t) (pointD y t) :=
    funext fun t => (row_deriv (x := x) (y := y) (fun i => ((hx i).diff t).hasDerivAt)
      (fun i => ((hy i).diff t).hasDerivAt)).deriv
  have ex := row_deriv (x := pointD x) (y := y) (fun i => ((hx i).next.diff 0).hasDerivAt)
    (fun i => ((hy i).diff 0).hasDerivAt)
  have ey := row_deriv (x := x) (y := pointD y) (fun i => ((hx i).diff 0).hasDerivAt)
    (fun i => ((hy i).next.diff 0).hasDerivAt)
  unfold second0 slope0
  rw [e,(ex.fun_add ey).deriv]
  unfold pointD seconds slopes second0 slope0
  ring

lemma second_ode {f g : ℝ → ℝ} (hl : 0 < L) (hf : SmoothCurve f)
    (he : ∀ t ∈ Ioo 0 L, HasDerivAt f (g t) t) {z : ℝ} (hz : HasDerivAt g z 0) :
    second0 f = z :=
  right_deriv_eq hl (fun t ht => (he t ht).deriv) (hf.next.diff 0).hasDerivAt hz

def excess (U : Tilt M) (s : ℝ) := U.p s - M.U s 0
def loss (c : Rates) := ![2*c.a,c.a+c.d,2*c.d]

lemma excess_smooth (U : Tilt M) (i : Fin 3) : SmoothCurve fun s => excess U s i :=
  fun k => (U.smooth i k).sub (M.U_smooth 0 i k)

lemma excess_zero (U : Tilt M) : excess U 0 = 0 := by
  ext i
  fin_cases i <;> simp [excess,U.init,M.U_zero]

lemma excess_deriv (U : Tilt M) {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 3) :
    HasDerivAt (fun s => excess U s i)
      (dotProduct (excess U t) (fun j => pairQ (M.rate t) j i) -
       U.p t i * loss (M.rate t) i) t := by
  have h := (U.eqn t ht i).fun_sub (M.U_eq t ht 0 i)
  convert h using 1 <;> try rfl
  fin_cases i <;> simp [excess,loss,Matrix.vecMul,Matrix.mul_apply,tiltQ,pairQ,
    dotProduct,Fin.sum_univ_succ] <;> ring

lemma excess_slope (U : Tilt M) (hl : 0 < L) :
    slopes (excess U) = ![-2*(M.rate 0).a,0,0] := by
  ext i
  unfold slopes slope0
  rw [(excess_deriv U (left_mem_Icc.mpr hl.le) i).deriv,excess_zero,U.init]
  fin_cases i <;> simp [loss]

lemma excess_second (U : Tilt M) (hl : 0 < L) :
    seconds (excess U) = ![8*(M.rate 0).a*((M.rate 0).m+(M.rate 0).a)-2*(rateD M 0).a,
      -2*(M.rate 0).m*(3*(M.rate 0).a+(M.rate 0).d),0] := by
  have ht := left_mem_Icc.mpr hl.le
  ext i
  have dl : HasDerivAt (fun t => loss (M.rate t) i) (loss (rateD M 0) i) 0 := by
    have a := (M.allowed.a_pos.1.diff 0).hasDerivAt
    have d := (M.allowed.d_pos.1.diff 0).hasDerivAt
    fin_cases i
    · exact a.const_mul 2
    · exact a.fun_add d
    · exact d.const_mul 2
  have q := row_deriv (x := excess U) (y := fun t j => pairQ (M.rate t) j i)
    (u := slopes (excess U)) (v := fun j => slope0 fun t => pairQ (M.rate t) j i)
    (fun j => ((excess_smooth U j).diff 0).hasDerivAt)
    (fun j => ((pair_smooth M.allowed j i).diff 0).hasDerivAt)
  have d := q.fun_sub ((U.eqn 0 ht i).fun_mul dl)
  unfold seconds
  rw [second_ode hl (excess_smooth U i)
    (fun t h => excess_deriv U (Ioo_subset_Icc_self h) i) d]
  rw [excess_slope U hl,excess_zero,U.init,zero_dotProduct]
  fin_cases i <;> simp [loss,pairQ,tiltQ,Matrix.vecMul,dotProduct,Fin.sum_univ_succ] <;> ring

lemma k_deriv (U : Tilt M) {s : ℝ} (hs : s ∈ Icc 0 L) :
    HasDerivAt (kTilt U) (dotProduct (U.p s) (mixedHazard M s) - 2*lTilt U s) s := by
  have h := row_deriv (x := U.p) (y := fun t => hazard (M.rate t)) (U.eqn s hs)
    (fun i => hazard_deriv M i s)
  convert h using 1 <;> try rfl
  simp [mixedHazard,lTilt,weight,tiltQ,pairQ,hazard,Matrix.vecMul,
    dotProduct,Fin.sum_univ_succ]
  ring

lemma excess_common (h : TiltData U V) (hl : 0 < L) :
    EqOn (fun t => dotProduct (excess U t) (mixedHazard M t))
      (fun t => dotProduct (excess V t) (mixedHazard N t)) (Ioo 0 L) := by
  have ek := eq_diff h.k (fun t ht => k_deriv U (Ioo_subset_Icc_self ht))
    (fun t ht => k_deriv V (Ioo_subset_Icc_self ht))
  have ef := eq_diff ((h.first hl).2.2.2.mono Ioo_subset_Icc_self)
    (fun t ht => density_deriv M (Ioo_subset_Icc_self ht) 0)
    (fun t ht => density_deriv N (Ioo_subset_Icc_self ht) 0)
  intro t ht
  simp only [excess,sub_dotProduct]
  have l := ek ht
  simp only [h.l ht] at l
  exact congrArg₂ (· - ·) (sub_left_inj.mp l) (ef ht)

lemma mixed_slope (M : Model L) (hl : 0 < L) :
    second0 (fun s => pairDensity M s 0) =
    -(2*(M.rate 0).m+(M.rate 0).a)*mixedHazard M 0 0 +
      2*(M.rate 0).m*mixedHazard M 0 1 + slopes (mixedHazard M) 0 := by
  have d := row_deriv (x := fun t => M.U t 0) (y := mixedHazard M)
    (v := slopes (mixedHazard M)) (M.U_eq 0 (left_mem_Icc.mpr hl.le) 0)
    (fun i => ((mixed_smooth M i).diff 0).hasDerivAt)
  rw [second_ode hl (density_smooth M 0)
    (fun t h => density_deriv M (Ioo_subset_Icc_self h) 0) d,M.U_zero]
  simp [pairQ,dotProduct,Fin.sum_univ_succ,Matrix.one_apply]

lemma TiltData.mixed (h : TiltData U V) (hl : 0 < L) :
    mixedHazard M 0 0 = mixedHazard N 0 0 ∧ mixedHazard M 0 1 = mixedHazard N 0 1 ∧
      slopes (mixedHazard M) 0 = slopes (mixedHazard N) 0 := by
  obtain ⟨a,m,_,f⟩ := h.first hl
  have x := eq_slope0 hl (density_smooth M 0) (density_smooth N 0) (f.mono Ioo_subset_Icc_self)
  have y := eq_slope0 hl (density_smooth M 1) (density_smooth N 1)
    ((h.middle hl).mono Ioo_subset_Icc_self)
  rw [f_initial M hl,f_initial N hl] at x y
  have z := eq_second0 hl (density_smooth M 0) (density_smooth N 0) (f.mono Ioo_subset_Icc_self)
  rw [mixed_slope M hl,mixed_slope N hl,a,m,x,y] at z
  exact ⟨x,y,add_left_cancel z⟩

lemma dot_smooth {x y : ℝ → Fin 3 → ℝ} (hx : ∀ i, SmoothCurve fun s => x s i)
    (hy : ∀ i, SmoothCurve fun s => y s i) :
    SmoothCurve (fun t => dotProduct (x t) (y t)) := by
  intro k
  unfold dotProduct
  exact ContDiff.sum fun i _ => (hx i k).mul (hy i k)

lemma mixed_one (M : Model L) :
    mixedHazard M 0 1 = (M.rate 0).n * (M.rate 0).a + (M.rate 0).m * (M.rate 0).d := by
  simp [mixedHazard,pairQ,hazard,mul_comm]

lemma TiltData.other_initial (h : TiltData U V) (hl : 0 < L) :
    (M.rate 0).d = (N.rate 0).d ∧ (M.rate 0).n = (N.rate 0).n := by
  obtain ⟨a,m,ad,_⟩ := h.first hl
  obtain ⟨x,y,z⟩ := h.mixed hl
  have e := eq_second0 hl
    (dot_smooth (excess_smooth U) (mixed_smooth M))
    (dot_smooth (excess_smooth V) (mixed_smooth N)) (excess_common h hl)
  rw [dot_second (excess_smooth U) (mixed_smooth M),
    dot_second (excess_smooth V) (mixed_smooth N),
    excess_zero,excess_zero,zero_dotProduct,zero_dotProduct,
    excess_second U hl,excess_second V hl,excess_slope U hl,excess_slope V hl] at e
  simp [dotProduct,Fin.sum_univ_succ,← x,← y,← z,← a,← m,← ad] at e
  have ht := left_mem_Icc.mpr hl.le
  have ha : 0 < (M.rate 0).a := M.allowed.a_pos.2 0 ht
  have hm : 0 < (M.rate 0).m := M.allowed.m_pos.2 0 ht
  have hn : 0 < (M.rate 0).n := M.allowed.n_pos.2 0 ht
  have hd : 0 < (M.rate 0).d := M.allowed.d_pos.2 0 ht
  have hp : 0 < mixedHazard M 0 1 := by rw [mixed_one]; positivity
  have d : (M.rate 0).d = (N.rate 0).d := by
    simpa [hm.ne',hp.ne'] using e
  rw [mixed_one,mixed_one,← a,← m,← d] at y
  exact ⟨d,mul_right_cancel₀ ha.ne' (add_right_cancel y)⟩

lemma slope_p (U : Tilt M) (hl : 0 < L) :
    slopes U.p = ![-(2*(M.rate 0).m+3*(M.rate 0).a),2*(M.rate 0).m,0] := by
  ext i
  unfold slopes slope0
  rw [(U.eqn 0 (left_mem_Icc.mpr hl.le) i).deriv,U.init]
  fin_cases i <;> simp [Matrix.vecMul,dotProduct,Fin.sum_univ_succ,tiltQ]

lemma slope_v (M : Model L) (hl : 0 < L) (i : Fin 3) :
    slopes (fun s j => M.V s j i) = fun j => -pairQ (M.rate 0) j i := by
  ext j
  unfold slopes slope0
  rw [(M.V_eq 0 (left_mem_Icc.mpr hl.le) j i).deriv,M.V_zero,mul_one]

lemma p_B_second (U : Tilt M) (hl : 0 < L) : seconds U.p 2 = 2*(M.rate 0).m^2 := by
  let y := fun s j => tiltQ (M.rate s) j 2
  have hy (j) : SmoothCurve (fun t => y t j) := by
    intro k
    have m := M.allowed.m_pos.1 k
    have n := M.allowed.n_pos.1 k
    have d := M.allowed.d_pos.1 k
    fin_cases j <;> simp [y,tiltQ] <;> fun_prop
  have e := row_deriv (x := U.p) (y := y) (u := slopes U.p) (v := slopes y)
    (fun i => ((U.smooth i).diff 0).hasDerivAt) (fun i => ((hy i).diff 0).hasDerivAt)
  unfold seconds
  rw [second_ode hl (U.smooth 2) (fun s h => U.eqn s (Ioo_subset_Icc_self h) 2) e,
    slope_p U hl,U.init]
  simp [dotProduct,Fin.sum_univ_succ,y,tiltQ,slopes,slope0]
  ring

lemma v_B_second (M : Model L) (hl : 0 < L) :
    seconds (fun t j => M.V t j 2) 0 = 2*(M.rate 0).m^2 := by
  let x := fun t => pairQ (M.rate t) 0
  let y := fun t j => M.V t j 2
  have e := row_deriv (x := x) (y := y) (u := slopes x) (v := slopes y)
    (fun i => ((pair_smooth M.allowed 0 i).diff 0).hasDerivAt)
    (fun i => ((M.V_smooth i 2).diff 0).hasDerivAt)
  have h : slopes y = fun i => -pairQ (M.rate 0) i 2 := slope_v M hl 2
  unfold seconds
  rw [second_ode hl (M.V_smooth 0 2) (fun t h => M.V_eq t (Ioo_subset_Icc_self h) 0 2)
    e.neg,h]
  simp [dotProduct,Fin.sum_univ_succ,y,M.V_zero,Matrix.one_apply,x,pairQ,slopes,slope0]
  ring

lemma weight_smooth (U : Tilt M) (i : Fin 3) : SmoothCurve fun t => weight U t i :=
  fun k => (U.smooth i k).mul (hazard_smooth M i k)

lemma weight_slope (U : Tilt M) (hl : 0 < L) :
    slopes (weight U) = ![(rateD M 0).a-(2*(M.rate 0).m+3*(M.rate 0).a)*(M.rate 0).a,0,0] := by
  ext i
  have e := ((U.eqn 0 (left_mem_Icc.mpr hl.le) i).fun_mul (hazard_deriv M i 0)).deriv
  unfold slopes slope0 weight
  rw [e,U.init]
  fin_cases i <;> simp [tiltQ,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,hazard]
  ring

lemma r_B_second (U : Tilt M) (hl : 0 < L) :
    seconds (rTilt U) 2 = 2*(M.rate 0).m^2*((M.rate 0).a+(M.rate 0).d) := by
  have wb : seconds (weight U) 2 = 2*(M.rate 0).m^2*(M.rate 0).d := by
    have e := second_product (U.smooth 2) (hazard_smooth M 2)
    have q := p_B_second U hl
    have z := congrFun (slope_p U hl) 2
    unfold seconds at q
    unfold slopes at z
    rw [q,z,U.init] at e
    simpa [seconds,weight,hazard] using e
  change second0 (fun t => dotProduct (weight U t) (fun j => M.V t j 2)) = _
  rw [dot_second (weight_smooth U) (fun j => M.V_smooth j 2),
    weight_slope U hl,slope_v M hl,M.V_zero]
  have w : weight U 0 = ![(M.rate 0).a,0,0] := by
    ext i
    fin_cases i <;> simp [weight,U.init,hazard]
  rw [w]
  simp [dotProduct,Fin.sum_univ_succ,Matrix.one_apply,wb,v_B_second M hl,pairQ]
  ring

def survival (M : Model L) (s : ℝ) := (M.U s).mulVec (fun _ => 1)

lemma survival_smooth (M : Model L) (i : Fin 3) :
    SmoothCurve fun s => survival M s i := by
  intro k
  change ContDiff ℝ k (fun s => ∑ j, M.U s i j * 1)
  exact ContDiff.sum fun j _ => (M.U_smooth i j k).mul contDiff_const

lemma survival_deriv (M : Model L) {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 3) :
    HasDerivAt (fun s => survival M s i) (-pairDensity M t i) t := by
  have e : (pairQ (M.rate t)).mulVec (fun _ => 1) = -hazard (M.rate t) := by
    ext j
    fin_cases j <;> simp [pairQ,Matrix.mulVec,hazard,dotProduct,Fin.sum_univ_succ]
  have d := udiff M (fun _ => 1) i ht
  rw [e,Matrix.mulVec_neg,Pi.neg_apply] at d
  exact d

lemma r_on_survival (U : Tilt M) {s : ℝ} (h : s ∈ Ioo 0 L) :
    dotProduct (rTilt U s) (survival M s) = kTilt U s := by
  rw [rTilt,survival,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    inv_pair M (h.1.trans h.2) (Ioo_subset_Icc_self h),Matrix.one_mulVec]
  simp [kTilt,weight,dotProduct]

lemma r_on_density (U : Tilt M) {s : ℝ} (h : s ∈ Ioo 0 L) :
    dotProduct (rTilt U s) (pairDensity M s) = lTilt U s := by
  rw [rTilt,pairDensity,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    inv_pair M (h.1.trans h.2) (Ioo_subset_Icc_self h), Matrix.one_mulVec]
  rfl

lemma r_zero (U : Tilt M) : rTilt U 0 = ![(M.rate 0).a,0,0] := by
  rw [rTilt,M.V_zero,Matrix.vecMul_one]
  ext j
  fin_cases j <;> simp [weight,U.init,hazard]

lemma r_slope (U : Tilt M) (hl : 0 < L) :
    slopes (rTilt U) =
      ![(rateD M 0).a - 2*(M.rate 0).a^2,-2*(M.rate 0).m*(M.rate 0).a,0] :=
  funext (r_initial U hl)

lemma TiltData.second_test (h : TiltData U V) (hl : 0 < L)
    {x y : ℝ → Fin 3 → ℝ} (hx : ∀ i, SmoothCurve fun s => x s i)
    (hy : ∀ i, SmoothCurve fun s => y s i)
    (eq : EqOn (fun t => dotProduct (rTilt U t) (x t))
      (fun t => dotProduct (rTilt V t) (y t)) (Ioo 0 L))
    (h0 : slopes x 0 = slopes y 0) (h1 : slopes x 1 = slopes y 1)
    (h2 : seconds x 0 = seconds y 0) :
    dotProduct (seconds (rTilt U)) (x 0) = dotProduct (seconds (rTilt V)) (y 0) := by
  obtain ⟨a,m,ad,_⟩ := h.first hl
  have e := eq_second0 hl (dot_smooth (rsmooth U) hx) (dot_smooth (rsmooth V) hy) eq
  rw [dot_second (rsmooth U) hx,dot_second (rsmooth V) hy,r_zero,r_zero,
    r_slope U hl,r_slope V hl,a,m,ad] at e
  have s : ∀ v w : ℝ, dotProduct ![v,w,0] (slopes x) = dotProduct ![v,w,0] (slopes y) :=
    fun v w => by simp [dotProduct,Fin.sum_univ_succ,h0,h1]
  have t : dotProduct ![(N.rate 0).a,0,0] (seconds x) =
      dotProduct ![(N.rate 0).a,0,0] (seconds y) := by simp [dotProduct,Fin.sum_univ_succ,h2]
  rw [s,t] at e
  exact add_right_cancel (add_right_cancel e)

lemma TiltData.r_seconds (h : TiltData U V) (hl : 0 < L) :
    seconds (rTilt U) = seconds (rTilt V) := by
  obtain ⟨a,m,_,f⟩ := h.first hl
  have d := (h.other_initial hl).1
  have b : seconds (rTilt U) 2 = seconds (rTilt V) 2 := by
    rw [r_B_second U hl,r_B_second V hl,a,d,m]
  have e := h.second_test hl (density_smooth M) (density_smooth N)
    (fun t ht => by simp only [r_on_density U ht,r_on_density V ht]; exact h.l ht)
    (eq_slope0 hl (density_smooth M 0) (density_smooth N 0) (f.mono Ioo_subset_Icc_self))
    (eq_slope0 hl (density_smooth M 1) (density_smooth N 1)
      ((h.middle hl).mono Ioo_subset_Icc_self))
    (eq_second0 hl (density_smooth M 0) (density_smooth N 0) (f.mono Ioo_subset_Icc_self))
  have ha : 0 < (N.rate 0).a := N.allowed.a_pos.2 0 (left_mem_Icc.mpr hl.le)
  have z : seconds (rTilt U) 0 = seconds (rTilt V) 0 := by
    simpa [density_zero,hazard,dotProduct,Fin.sum_univ_succ,b,a,d,ha.ne'] using e
  have h0 := left_mem_Icc.mpr hl.le
  have sl (P : Model L) (i : Fin 3) : slopes (survival P) i = -hazard (P.rate 0) i := by
    unfold slopes slope0
    rw [(survival_deriv P h0 i).deriv,density_zero]
  have se (P : Model L) : seconds (survival P) 0 = -mixedHazard P 0 0 := by
    unfold seconds
    rw [second_ode hl (survival_smooth P 0)
      (fun t ht => survival_deriv P (Ioo_subset_Icc_self ht) 0)
      (density_deriv P h0 0).neg,P.U_zero,Matrix.one_mulVec]
  have g := h.second_test hl (survival_smooth M) (survival_smooth N)
    (fun t ht => by simp only [r_on_survival U ht,r_on_survival V ht]; exact h.k ht)
    (by simp [sl,hazard,a]) (by simp [sl,hazard]) (by rw [se,se,(h.mixed hl).1])
  have u : seconds (rTilt U) 1 = seconds (rTilt V) 1 := by
    simpa [survival,M.U_zero,N.U_zero,dotProduct,Fin.sum_univ_succ,z,b] using g
  ext i
  fin_cases i
  · exact z
  · exact u
  · exact b

lemma TiltData.all_density (h : TiltData U V) (hl : 0 < L) :
    EqOn (pairDensity M) (pairDensity N) (Icc 0 L) := by
  rw [← closure_Ioo hl.ne]
  apply EqOn.closure _ (continuous_pi fun i => (density_smooth M i 0).continuous)
    (continuous_pi fun i => (density_smooth N i 0).continuous)
  intro t ht
  have f : pairDensity M t 0 = pairDensity N t 0 :=
    (h.first hl).2.2.2 (Ioo_subset_Icc_self ht)
  have g : pairDensity M t 1 = pairDensity N t 1 := h.middle hl (Ioo_subset_Icc_self ht)
  have e := eq_second0 ht.1 (dot_smooth (rsmooth U) (y := fun _ => pairDensity M t)
    (fun _ _ => contDiff_const)) (dot_smooth (rsmooth V) (y := fun _ => pairDensity N t)
    (fun _ _ => contDiff_const)) (fun s hs => h.ordered s t hs.1 hs.2 ht.2)
  rw [dot_second (rsmooth U) (y := fun _ => pairDensity M t) (fun _ _ => contDiff_const),
    dot_second (rsmooth V) (y := fun _ => pairDensity N t) (fun _ _ => contDiff_const),
    h.r_seconds hl] at e
  have h0 := left_mem_Icc.mpr hl.le
  have a : 0 < (N.rate 0).a := N.allowed.a_pos.2 0 h0
  have d : 0 < (N.rate 0).d := N.allowed.d_pos.2 0 h0
  have m : 0 < (N.rate 0).m := N.allowed.m_pos.2 0 h0
  have p : seconds (rTilt V) 2 ≠ 0 := by rw [r_B_second V hl]; positivity
  have b : pairDensity M t 2 = pairDensity N t 2 := by
    have c (v : Fin 3 → ℝ) : slopes (fun _ => v) = 0 ∧ seconds (fun _ => v) = 0 := by
      constructor <;> ext i <;> simp [seconds,second0,slopes,slope0]
    rw [(c _).1,(c _).1,(c _).2,(c _).2] at e
    simpa [dotProduct,Fin.sum_univ_succ,f,g,p] using e
  ext i
  fin_cases i
  · exact f
  · exact g
  · exact b

lemma TiltData.all_survival (h : TiltData U V) (hl : 0 < L) :
    EqOn (survival M) (survival N) (Icc 0 L) := by
  intro t ht
  ext i
  let f := fun s => survival M s i - survival N s i
  have hc : Continuous f :=
    (survival_smooth M i 0).continuous.sub (survival_smooth N i 0).continuous
  have df : ∀ s ∈ Ioo 0 L, HasDerivAt f 0 s := by
    intro s hs
    have it := Ioo_subset_Icc_self hs
    have e := (survival_deriv M it i).fun_sub (survival_deriv N it i)
    rw [h.all_density hl it,sub_self] at e
    exact e
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hl
  have he : EqOn f (fun _ => f x) (Ioo 0 L) := fun _ hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u h => (df u h).differentiableAt.differentiableWithinAt)
      (fun u h => (df u h).deriv) hu hx
  have e := he.closure hc continuous_const
  rw [closure_Ioo hl.ne] at e
  have z := (e ht).trans (e (left_mem_Icc.mpr hl.le)).symm
  exact sub_eq_zero.mp (z.trans (by simp [f,survival,M.U_zero,N.U_zero]))

lemma smooth_initial (hl : 0 < L) (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r) :
    M.rate 0 = N.rate 0 ∧ EqOn (pairDensity M) (pairDensity N) (Icc 0 L) ∧
    EqOn (survival M) (survival N) (Icc 0 L) := by
  obtain ⟨U⟩ := tilt_exists M
  obtain ⟨V⟩ := tilt_exists N
  have h := tilt_data hs law U V
  obtain ⟨a,m,_⟩ := h.first hl
  obtain ⟨d,n⟩ := h.other_initial hl
  have q : (M.rate 0).q = (N.rate 0).q := split_identified hl hs law (left_mem_Icc.mpr hl.le)
  refine ⟨?_,h.all_density hl,h.all_survival hl⟩
  have e := congrArg (fun a => Rates.mk a (M.rate 0).d (M.rate 0).m (M.rate 0).n (M.rate 0).q) a
  exact e.trans (by rw [d,m,n,q])

end Reconstruction

end Foundations
open Set Filter Metric
open scoped Topology

section TestState

section Affine
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℝ} {X Y : ℝ → E} {z w : ℝ → ℝ}

lemma right_interval {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] s, p t) :
    ∃ b > s, ∀ t ∈ Ioo s b, p t := by
  obtain ⟨b,hb,hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨b,hb,fun t ht => hp ht⟩

lemma right_lipschitz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E × ℝ → F}
    (hx : ContinuousAt X s) (hy : ContinuousAt Y s)
    (hz : ContinuousAt z s) (hw : ContinuousAt w s)
    (hxy : X s = Y s) (hzw : z s = w s)
    (hf : ContDiffAt ℝ 1 f (s,X s,z s)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝[>] s,
      ‖f (t,X t,z t)-f (t,Y t,w t)‖ ≤ K * (‖X t-Y t‖ + |z t-w t|) := by
  obtain ⟨K,U,hU,hK⟩ := hf.exists_lipschitzOnWith
  have u := continuousAt_id.prodMk (hx.prodMk hz)
  have v := continuousAt_id.prodMk (hy.prodMk hw)
  refine ⟨K,K.coe_nonneg,?_⟩
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [u hU,v (show U ∈ 𝓝 (s,Y s,w s) from by rwa [← hxy,← hzw])] with t ht kt
  have e := hK.dist_le_mul (t,X t,z t) ht (t,Y t,w t) kt
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg.trans
    (le_max_left _ _)), dist_eq_norm, dist_eq_norm,Real.dist_eq] at e
  exact e.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    K.coe_nonneg)

lemma simple_bound {c : ℝ → ℝ} (hc : DifferentiableAt ℝ c s)
    (he : c s ≠ 0 ∨ deriv c s ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ t in 𝓝[>] s,
      a * (if c s = 0 then t-s else 1) ≤ |c t| := by
  by_cases h : c s = 0
  · have hp := abs_pos.mpr (he.resolve_left (not_not.mpr h))
    have lim := (hasDerivAt_iff_tendsto_slope_left_right.mp hc.hasDerivAt).2.abs
    refine ⟨|deriv c s|/2,half_pos hp,?_⟩
    filter_upwards [lim.eventually (Ioi_mem_nhds (half_lt_self hp)),self_mem_nhdsWithin]
      with t ht hx
    have d : 0 < t-s := sub_pos.mpr hx
    simp only [slope_def_field,h,sub_zero,abs_div,abs_of_pos d] at ht
    simpa [h] using ((lt_div_iff₀ d).mp ht).le
  · have hp := abs_pos.mpr h
    refine ⟨|c s|/2,half_pos hp,?_⟩
    filter_upwards [hc.continuousAt.abs.continuousWithinAt.eventually
      (Ioi_mem_nhds (half_lt_self hp))] with t ht
    simpa [h] using ht.le

lemma weighted_unique {d : ℝ → E} (hd : ∀ k : ℕ, ContDiff ℝ k d)
    (hz : d s = 0) {c K : ℝ} (left : c = 0 → 0 < s ∧ EqOn d 0 (Ioo 0 s))
    (he : ∀ᶠ t in 𝓝[>] s, (if c = 0 then t-s else 1)*‖deriv d t‖ ≤ K*‖d t‖) :
    ∀ᶠ t in 𝓝[>] s, d t = 0 := by
  obtain ⟨b,hb,bd⟩ := right_interval he
  have hc := (hd 0).continuous
  by_cases e : c = 0
  · obtain ⟨p,l⟩ := left e
    have h := singular_unique (b := b) (K := K) p hd l (fun t ht => by simpa [e] using bd t ht)
    exact eventually_of_mem (Ioo_mem_nhdsGT hb) fun _ ht => h (Ioo_subset_Icc_self ht)
  have dd : Continuous (deriv d) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ (0+1) d by simpa using hd 1)).2.2).continuous
  have a : Icc s b ⊆ {t | ‖deriv d t‖ ≤ K*‖d t‖} := by
    rw [← closure_Ioo hb.ne]
    exact closure_minimal (fun t ht => by simpa [e] using bd t ht)
      (isClosed_le dd.norm (continuous_const.mul hc.norm))
  have df := (hd 1).differentiable (by simp)
  have eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (b := b) (K := K)
    hc.continuousOn (fun t _ => (df t).hasDerivAt.hasDerivWithinAt) hz
    (fun t ht => a (Ico_subset_Icc_self ht))
  exact eventually_of_mem (Ioo_mem_nhdsGT hb) fun t ht => eq t (Ioo_subset_Icc_self ht)

lemma affine_unique (hx : ∀ k : ℕ, ContDiff ℝ k X) (hy : ∀ k : ℕ, ContDiff ℝ k Y)
    (hz : ContinuousAt z s) (hw : ContinuousAt w s)
    (hxy : X s = Y s) (hzw : z s = w s)
    (field : ℝ × E × ℝ → E) (output : ℝ × E × ℝ → ℝ) (c : ℝ → ℝ)
    (hf : ContDiffAt ℝ 1 field (s,X s,z s)) (ho : ContDiffAt ℝ 1 output (s,X s,w s))
    (hc : DifferentiableAt ℝ c s) (he : c s ≠ 0 ∨ deriv c s ≠ 0)
    (hl : c s = 0 → 0 < s ∧ EqOn X Y (Ioo 0 s))
    (de : ∀ᶠ t in 𝓝[>] s, deriv X t = field (t,X t,z t) ∧ deriv Y t = field (t,Y t,w t))
    (oe : ∀ᶠ t in 𝓝[>] s,
      output (t,Y t,w t)-output (t,X t,w t) = c t*(z t-w t)) :
    ∀ᶠ t in 𝓝[>] s, X t = Y t ∧ z t = w t := by
  obtain ⟨a,pa,ca⟩ := simple_bound hc he
  have cx := (hx 0).continuous.continuousAt (x := s)
  have cy := (hy 0).continuous.continuousAt (x := s)
  obtain ⟨A,pA,fa⟩ := right_lipschitz cx cy hz hw hxy hzw hf
  obtain ⟨B,pB,fb⟩ := right_lipschitz cx cy hw hw hxy rfl ho
  let h := fun t => if c s = 0 then t-s else 1
  have size : ∀ᶠ t in 𝓝[>] s, 0 < h t ∧ h t ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one s)] with t ht
    unfold h
    split <;> constructor <;> linarith [ht.1,ht.2]
  have control : ∀ᶠ t in 𝓝[>] s, h t*|z t-w t| ≤ B/a*‖X t-Y t‖ := by
    filter_upwards [oe,fb,ca] with t eq b k
    rw [sub_self,abs_zero,add_zero,norm_sub_rev,eq,Real.norm_eq_abs,abs_mul] at b
    rw [div_mul_eq_mul_div,le_div_iff₀ pa,mul_comm _ a,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans b
  have smooth : ∀ k : ℕ, ContDiff ℝ k (X-Y) := fun k => (hx k).sub (hy k)
  have eq : ∀ᶠ t in 𝓝[>] s, (X-Y) t = 0 := by
    apply weighted_unique (K := A*(1+B/a)) (c := c s) smooth (by simp [hxy])
    · intro e
      exact ⟨(hl e).1,fun t ht => sub_eq_zero.mpr ((hl e).2 ht)⟩
    filter_upwards [de,fa,size,control] with t d f b k
    have der := (((hx 1).differentiable (by simp) t).hasDerivAt.sub
      ((hy 1).differentiable (by simp) t).hasDerivAt).deriv
    rw [der,d.1,d.2,Pi.sub_apply]
    refine (mul_le_mul_of_nonneg_left f b.1.le).trans ?_
    rw [mul_left_comm,mul_assoc A]
    apply mul_le_mul_of_nonneg_left _ pA
    rw [mul_add,add_mul,one_mul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) b.2) k
  filter_upwards [eq,size,control] with t e b k
  have hxy' := sub_eq_zero.mp (show X t-Y t = 0 from e)
  rw [hxy',sub_self,norm_zero,mul_zero] at k
  exact ⟨hxy',sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right k b.1))⟩

end Affine

abbrev Triple := Fin 3 → ℝ
abbrev Array3 := Fin 3 → Triple
abbrev PairState := Array3 × Triple
abbrev Phase := ℝ × PairState × ℝ

section Dynamics
variable {L : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N}

def state (U : Tilt M) (t : ℝ) : PairState := (fun i j => M.V t i j,U.p t)
def input (M : Model L) (t : ℝ) := (M.rate t).m/(M.rate t).a
def phase (U : Tilt M) (t : ℝ) : Phase := (t,state U t,input M t)
def pull (F : ℝ → Triple) (x : Phase) (i : Fin 3) :=
  dotProduct (x.2.1.1 i) (F x.1)
def source (M : Model L) := pull (pointD (pairDensity M))
def current (M : Model L) (x : Phase) : Rates :=
  let a := pull (pairDensity M) x 0
  let d := pull (pairDensity M) x 2
  ⟨a,d,a*x.2.2,source M x 1/a - d*x.2.2,0⟩

def dynamic (c : Rates) (x : PairState) : PairState :=
  (fun i j => -dotProduct (pairQ c i) (fun k => x.1 k j),
   Matrix.vecMul x.2 (tiltQ c))

def field (M : Model L) (x : Phase) := dynamic (current M x) x.2.1

lemma state_smooth (U : Tilt M) (k : ℕ) : ContDiff ℝ k (state U) :=
  (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => M.V_smooth i j k).prodMk
    (contDiff_pi.mpr fun j => U.smooth j k)

lemma state_deriv (U : Tilt M) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (state U) (dynamic (M.rate t) (state U t)) t :=
  HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (M.V_eq t ht i))
    (hasDerivAt_pi.mpr (U.eqn t ht))

lemma input_cont (M : Model L) {t : ℝ} (ht : t ∈ Icc 0 L) : ContinuousAt (input M) t :=
  (M.allowed.m_pos.1 0).continuous.continuousAt.div (M.allowed.a_pos.1 0).continuous.continuousAt
    (M.allowed.a_pos.2 t ht).ne'

lemma pull_hazard (U : Tilt M) (hl : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    pull (pairDensity M) (phase U t) = hazard (M.rate t) := by
  change (M.V t).mulVec ((M.U t).mulVec (hazard (M.rate t))) = _
  rw [Matrix.mulVec_mulVec,inv_pair M hl ht,Matrix.one_mulVec]

lemma source_eq (U : Tilt M) (hl : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    source M (phase U t) = mixedHazard M t := by
  have e : pointD (pairDensity M) t = (M.U t).mulVec (mixedHazard M t) :=
    funext fun i => (density_deriv M ht i).deriv
  change (M.V t).mulVec (pointD (pairDensity M) t) = _
  rw [e,Matrix.mulVec_mulVec,inv_pair M hl ht,Matrix.one_mulVec]

lemma middle_value (M : Model L) (t : ℝ) :
    mixedHazard M t 1 = (M.rate t).n*(M.rate t).a+(M.rate t).m*(M.rate t).d := by
  simp [mixedHazard,pairQ,hazard,mul_comm]

lemma mixed_pos (M : Model L) {t : ℝ} (ht : t ∈ Icc 0 L) : 0 < mixedHazard M t 1 := by
  rw [middle_value]
  exact add_pos (mul_pos (M.allowed.n_pos.2 t ht) (M.allowed.a_pos.2 t ht))
    (mul_pos (M.allowed.m_pos.2 t ht) (M.allowed.d_pos.2 t ht))

lemma current_eq (U : Tilt M) (hl : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    current M (phase U t) = { M.rate t with q := 0 } := by
  unfold current
  rw [pull_hazard U hl ht,source_eq U hl ht,middle_value]
  have ha : 0 < (M.rate t).a := M.allowed.a_pos.2 t ht
  simp [hazard,phase,input,Rates.mk.injEq]
  constructor <;> field_simp
  ring

lemma field_eq (U : Tilt M) (hl : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    deriv (state U) t = field M (phase U t) := by
  rw [(state_deriv U ht).deriv,field,current_eq U hl ht]
  rfl

lemma common_eval (h : TiltData U V) (hl : 0 < L) {x : Phase} (ht : x.1 ∈ Ioo 0 L) :
    source M x = source N x ∧ current M x = current N x := by
  have f := h.all_density hl (Ioo_subset_Icc_self ht)
  have d : pointD (pairDensity M) x.1 = pointD (pairDensity N) x.1 := by
    ext i
    exact EventuallyEq.deriv_eq (f := fun t => pairDensity N t i)
      (f₁ := fun t => pairDensity M t i) (eventually_of_mem (isOpen_Ioo.mem_nhds ht)
        fun _ hs => congrFun (h.all_density hl (Ioo_subset_Icc_self hs)) i)
  constructor
  · ext i; simp only [source,pull,d]
  · simp only [current,source,pull,d,f]

lemma pull_regular (F : ℝ → Triple) (h : ∀ i, SmoothCurve fun t => F t i)
    (x : Phase) (i : Fin 3) : ContDiffAt ℝ 1 (fun y => pull F y i) x := by
  unfold pull dotProduct
  apply ContDiffAt.sum
  intro j _
  exact ContDiffAt.mul (by fun_prop) (((h j 1).contDiffAt).comp x (by fun_prop))

structure Regular (f : Phase → Rates) (x : Phase) : Prop where
  a : ContDiffAt ℝ 1 (fun y => (f y).a) x
  d : ContDiffAt ℝ 1 (fun y => (f y).d) x
  m : ContDiffAt ℝ 1 (fun y => (f y).m) x
  n : ContDiffAt ℝ 1 (fun y => (f y).n) x

lemma source_regular (M : Model L) (x : Phase) (i : Fin 3) :
    ContDiffAt ℝ 1 (fun y => source M y i) x :=
  pull_regular _ (fun j => (density_smooth M j).next) x i

lemma regular_current (M : Model L) {x : Phase} (ha : pull (pairDensity M) x 0 ≠ 0) :
    Regular (current M) x := by
  have a := pull_regular _ (density_smooth M) x 0
  have d := pull_regular _ (density_smooth M) x 2
  exact ⟨a,d,a.mul (by fun_prop),((source_regular M x 1).div a ha).sub (d.mul (by fun_prop))⟩

lemma Regular.pair {f : Phase → Rates} {x : Phase} (h : Regular f x) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun y => pairQ (f y) i j) x := by
  obtain ⟨a,d,m,n⟩ := h
  fin_cases i <;> fin_cases j <;> simp [pairQ] <;> fun_prop

lemma Regular.tilt {f : Phase → Rates} {x : Phase} (h : Regular f x) (i j : Fin 3) :
    ContDiffAt ℝ 1 (fun y => tiltQ (f y) i j) x := by
  obtain ⟨a,d,m,n⟩ := h
  fin_cases i <;> fin_cases j <;> simp [tiltQ] <;> fun_prop

lemma field_regular (M : Model L) {x : Phase} (ha : pull (pairDensity M) x 0 ≠ 0) :
    ContDiffAt ℝ 1 (field M) x := by
  have r := regular_current M ha
  unfold field dynamic
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    unfold dotProduct
    exact (ContDiffAt.sum fun k _ => (r.pair i k).mul (by fun_prop)).neg
  · apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ 1 (fun y : Phase => ∑ j, y.2.1.2 j * tiltQ (current M y) j i) x
    exact ContDiffAt.sum fun j _ => ContDiffAt.mul (by fun_prop) (r.tilt j i)

end Dynamics

/- Follow the common state and input until a first failure of continuation.
The subsequent comparison lemmas force each observable input coefficient
to vanish there, together with its derivative at an interior time. -/
section Stopping
variable {L s : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N}

structure Stop (U : Tilt M) (V : Tilt N) (s : ℝ) : Prop where
  data : TiltData U V
  time : s ∈ Ico 0 L
  past : EqOn (state U) (state V) (Icc 0 s)
  pastZ : EqOn (input M) (input N) (Icc 0 s)
  stuck : ¬ ∀ᶠ t in 𝓝[>] s, state U t = state V t ∧ input M t = input N t

lemma stop_or_equal (h : TiltData U V) (hl : 0 < L) :
    (∃ s, Stop U V s) ∨ EqOn (phase U) (phase V) (Icc 0 L) := by
  let P := {s | s ∈ Icc 0 L ∧ EqOn (phase U) (phase V) (Icc 0 s)}
  have z : phase U 0 = phase V 0 := by
    obtain ⟨a,m,_⟩ := h.first hl
    simp [phase,state,input,U.init,V.init,M.V_zero,N.V_zero,a,m]
  have zp : 0 ∈ P := ⟨left_mem_Icc.mpr hl.le,by simpa [Set.EqOn] using z⟩
  let s := sSup P
  have ub : ∀ t ∈ P, t ≤ L := fun _ ht => ht.1.2
  have bdd : BddAbove P := ⟨L,ub⟩
  have sn : 0 ≤ s := le_csSup bdd zp
  have sl : s ≤ L := csSup_le ⟨0,zp⟩ ub
  have old : EqOn (phase U) (phase V) (Ico 0 s) := by
    intro x hx
    obtain ⟨t,ht,l⟩ := exists_lt_of_lt_csSup ⟨0,zp⟩ (show x < sSup P from hx.2)
    exact ht.2 ⟨hx.1,l.le⟩
  have cur : phase U s = phase V s := by
    rcases eq_or_lt_of_le sn with e|e
    · rwa [← e]
    have con {M : Model L} (U : Tilt M) : ContinuousAt (phase U) s :=
      continuousAt_id.prodMk ((state_smooth U 0).continuous.continuousAt.prodMk
        (input_cont M ⟨sn,sl⟩))
    exact tendsto_nhds_unique_of_eventuallyEq (con U).continuousWithinAt (con V).continuousWithinAt
      (eventually_of_mem (Ioo_mem_nhdsLT e) fun _ hx => old (Ioo_subset_Ico_self hx))
  have past : EqOn (phase U) (phase V) (Icc 0 s) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with e|e
    · rwa [e]
    · exact old ⟨hx.1,e⟩
  rcases eq_or_lt_of_le sl with e|e
  · right; rwa [e] at past
  left
  refine ⟨s,h,⟨sn,e⟩,fun t ht => congrArg (fun x : Phase => x.2.1) (past ht),
    fun t ht => congrArg (fun x : Phase => x.2.2) (past ht),?_⟩
  intro hf
  obtain ⟨u,hu,he⟩ := right_interval hf
  obtain ⟨v,sv,hv⟩ := exists_between (lt_min hu e)
  have vp : v ∈ P := by
    refine ⟨⟨sn.trans sv.le,(lt_min_iff.mp hv).2.le⟩,?_⟩
    intro t ht
    rcases le_or_gt t s with a|a
    · exact past ⟨ht.1,a⟩
    have eq := he t ⟨a,ht.2.trans_lt (lt_min_iff.mp hv).1⟩
    exact Prod.ext rfl (Prod.ext eq.1 eq.2)
  exact sv.not_ge (le_csSup bdd vp)

lemma Stop.near (p : Stop U V s) : ∀ᶠ t in 𝓝[>] s, t ∈ Ioo 0 L := by
  filter_upwards [Ioo_mem_nhdsGT p.time.2] with t ht
  exact ⟨p.time.1.trans_lt ht.1,ht.2⟩

lemma Stop.vanish (p : Stop U V s) (out : Phase → ℝ) (c : ℝ → ℝ)
    (ho : ContDiffAt ℝ 1 out (phase U s))
    (hc : DifferentiableAt ℝ c s)
    (obs : ∀ᶠ t in 𝓝[>] s, out (phase U t) = out (phase V t))
    (coef : ∀ t ∈ Ioo 0 L, ∀ w, out (phase U t)-out (t,state U t,w) = c t*(input M t-w)) :
    c s = 0 ∧ (0 < s → deriv c s = 0) := by
  have sl := p.time.1.trans_lt p.time.2
  have ix := Ico_subset_Icc_self p.time
  have hs := right_mem_Icc.mpr p.time.1
  have bad (he : c s ≠ 0 ∨ deriv c s ≠ 0) (ht : c s = 0 → 0 < s) : False := by
    have f : ContDiffAt ℝ 1 (field M) (phase U s) := by
      apply field_regular
      rw [pull_hazard U sl ix]
      exact (M.allowed.a_pos.2 s ix).ne'
    apply p.stuck
    refine affine_unique (state_smooth U) (state_smooth V)
      (input_cont M ix) (input_cont N ix) (p.past hs) (p.pastZ hs)
      (field M) out c f ?_ hc he
      (fun h => ⟨ht h,p.past.mono Ioo_subset_Icc_self⟩) ?_ ?_
    · rw [← p.pastZ hs]
      exact ho
    · filter_upwards [p.near] with t ht
      have it := Ioo_subset_Icc_self ht
      refine ⟨field_eq U sl it,?_⟩
      rw [field_eq V sl it]
      exact congrArg (fun r => dynamic r (state V t)) (common_eval p.data sl
        (x := phase V t) ht).2.symm
    · filter_upwards [p.near,obs] with t ht e
      exact (congrArg (fun v => v - out (t,state U t,input N t)) e.symm).trans
        (coef t ht _)
  exact ⟨Classical.byContradiction fun ne => bad (Or.inl ne) (fun h => (ne h).elim),
    fun h => Classical.byContradiction fun ne => bad (Or.inr ne) (fun _ => h)⟩

end Stopping

end TestState

section Output

variable {L s : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N}

def ca (c : Rates) (b : Triple) := b 0+(2*c.m+c.a)*c.a
def cd (c : Rates) (b : Triple) := b 2+(2*c.n+c.d)*c.d

def mass (U : Tilt M) (t : ℝ) := U.p t 0 + U.p t 1 + U.p t 2
def killed (U : Tilt M) (t : ℝ) :=
  (2*U.p t 0+U.p t 1)*(M.rate t).a + (2*U.p t 2+U.p t 1)*(M.rate t).d

inductive Reading where
  | square
  | removal
  | future (y : Triple)

def prediction (j : Reading) (c : Rates) (p b : Triple) (v : Array3) :=
  let u := Matrix.vecMul p (tiltQ c)
  match j with
  | .square => u 0*c.a^2 + 2*p 0*c.a*ca c b + u 2*c.d^2 + 2*p 2*c.d*cd c b
  | .removal => (2*u 0+u 1)*c.a + (2*p 0+p 1)*ca c b +
    (2*u 2+u 1)*c.d + (2*p 2+p 1)*cd c b
  | .future y =>
    let w := fun i => dotProduct (v i) y
    (u 0*c.a + p 0*ca c b)*w 0 + (u 2*c.d + p 2*cd c b)*w 2 -
    p 0*c.a*dotProduct (pairQ c 0) w - p 2*c.d*dotProduct (pairQ c 2) w

def testOut (M : Model L) (j : Reading) (x : Phase) :=
  prediction j (current M x) x.2.1.2 (source M x) x.2.1.1

def moment (U : Tilt M) (j : Reading) (t : ℝ) :=
  match j with
  | .square => lTilt U t
  | .removal => killed U t
  | .future y => dotProduct (rTilt U t) y

def coef1 (c : Rates) (p : Triple) :=
  2*p 0*c.a^3 - 2*p 2*c.d^3 + p 1*c.a*c.d*(c.d-c.a)

def coef2 (c : Rates) (p : Triple) :=
  (c.a+c.d)*((2*p 0+p 1)*c.a-(2*p 2+p 1)*c.d)

def coefRow (c : Rates) (p : Triple) : Triple :=
  ![2*p 0*c.a^2-p 1*c.a*c.d, -2*p 0*c.a^2+2*p 2*c.d^2,p 1*c.a*c.d-2*p 2*c.d^2]

def coefficient (U : Tilt M) (j : Reading) (t : ℝ) :=
  match j with
  | .square => coef1 (M.rate t) (U.p t)
  | .removal => coef2 (M.rate t) (U.p t)
  | .future y => dotProduct (coefRow (M.rate t) (U.p t)) ((M.V t).mulVec y)

lemma rate_ca (M : Model L) (t : ℝ) :
    ca (M.rate t) (mixedHazard M t) = (rateD M t).a := by
  simp [ca,mixedHazard,pairQ,hazard]
  ring

lemma rate_cd (M : Model L) (t : ℝ) :
    cd (M.rate t) (mixedHazard M t) = (rateD M t).d := by
  simp [cd,mixedHazard,pairQ,hazard]
  ring

lemma out_phase (U : Tilt M) (hl : 0 < L) (j : Reading) {t : ℝ} (ht : t ∈ Icc 0 L) :
    testOut M j (phase U t) =
      prediction j (M.rate t) (U.p t) (mixedHazard M t) (fun i k => M.V t i k) := by
  rw [testOut,current_eq U hl ht,source_eq U hl ht]
  cases j <;> rfl

lemma moment_deriv (U : Tilt M) (hl : 0 < L) (j : Reading) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (moment U j) (testOut M j (phase U t)) t := by
  rw [out_phase U hl j ht]
  have a := (M.allowed.a_pos.1.diff t).hasDerivAt
  have d := (M.allowed.d_pos.1.diff t).hasDerivAt
  have p := U.eqn t ht
  cases j with
  | square =>
    have e : moment U .square = fun s =>
        U.p s 0*(M.rate s).a^2+U.p s 2*(M.rate s).d^2 := by
      ext s
      simp [moment,lTilt,weight,dotProduct,Fin.sum_univ_succ,hazard,pow_two,mul_assoc]
    rw [e]
    convert ((p 0).fun_mul (a.pow 2)).fun_add ((p 2).fun_mul (d.pow 2)) using 1
    simp [prediction,rate_ca,rate_cd,rateD]
    ring
  | removal =>
    have e := ((((p 0).const_mul 2).fun_add (p 1)).fun_mul a).fun_add
      ((((p 2).const_mul 2).fun_add (p 1)).fun_mul d)
    simp only [prediction,rate_ca,rate_cd]
    convert e using 1 <;> first | rfl | (unfold rateD; ring)
  | future y =>
    let w := fun s => (M.V s).mulVec y
    have dw (i) : HasDerivAt (fun s => w s i) (-dotProduct (pairQ (M.rate t) i) (w t)) t := by
      have e := dot_deriv (f := fun s => M.V s i)
        (z := fun k => -(pairQ (M.rate t)*M.V t) i k) (M.V_eq t ht i) y
      rw [show (fun k => -(pairQ (M.rate t)*M.V t) i k) =
        -(pairQ (M.rate t)*M.V t) i from rfl,neg_dotProduct] at e
      change HasDerivAt _ (-((pairQ (M.rate t)*M.V t).mulVec y i)) _ at e
      rw [← Matrix.mulVec_mulVec] at e
      exact e
    have e : moment U (.future y) = fun s =>
        U.p s 0*(M.rate s).a*w s 0+U.p s 2*(M.rate s).d*w s 2 := by
      ext s
      rw [moment,rTilt,← Matrix.dotProduct_mulVec]
      change dotProduct (weight U s) (w s) = _
      simp [weight,hazard,dotProduct,Fin.sum_univ_succ]
    rw [e]
    convert (((p 0).fun_mul a).fun_mul (dw 0)).fun_add
      (((p 2).fun_mul d).fun_mul (dw 2)) using 1
    simp only [prediction,rate_ca,rate_cd,rateD,w,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    ring

lemma test_regular (U : Tilt M) (hl : 0 < L) (j : Reading) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ContDiffAt ℝ 1 (testOut M j) (phase U t) := by
  let x := phase U t
  have r := regular_current M (x := x) (by
    unfold x
    rw [pull_hazard U hl ht]
    exact (M.allowed.a_pos.2 t ht).ne')
  have p (i) : ContDiffAt ℝ 1 (fun y : Phase => Matrix.vecMul y.2.1.2 (tiltQ (current M y)) i) x := by
    change ContDiffAt ℝ 1 (fun y : Phase => ∑ k, y.2.1.2 k * tiltQ (current M y) k i) x
    exact ContDiffAt.sum fun k _ => ContDiffAt.mul (by fun_prop) (r.tilt k i)
  have v (z : Triple) (i) : ContDiffAt ℝ 1
      (fun y : Phase => dotProduct (y.2.1.1 i) z) x := by
    unfold dotProduct
    fun_prop
  have q (z : Triple) (i) : ContDiffAt ℝ 1 (fun y : Phase =>
      dotProduct (pairQ (current M y) i) (fun k => dotProduct (y.2.1.1 k) z)) x := by
    unfold dotProduct
    exact ContDiffAt.sum fun k _ => (r.pair i k).mul (v z k)
  have b := source_regular M x
  obtain ⟨a,d,m,n⟩ := r
  change ContDiffAt ℝ 1 (fun y => testOut M j y) x
  cases j <;> simp only [testOut,prediction,ca,cd] <;> fun_prop

lemma coefficient_diff (U : Tilt M) (j : Reading) (t : ℝ) :
    DifferentiableAt ℝ (coefficient U j) t := by
  have p := fun i => (U.smooth i).diff t
  have a := M.allowed.a_pos.1.diff t
  have d := M.allowed.d_pos.1.diff t
  have v := fun i k => (M.V_smooth i k).diff t
  change DifferentiableAt ℝ (fun s => coefficient U j s) t
  cases j <;> simp [coefficient,coef1,coef2,coefRow,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    <;> fun_prop

set_option maxHeartbeats 3000000 in
lemma prediction_shift (j : Reading) (c : Rates) (p b : Triple) (v : Array3) (h : ℝ) :
    prediction j c p b v - prediction j {c with m := c.m-c.a*h, n := c.n+c.d*h} p b v =
    (match j with
    | .square => coef1 c p
    | .removal => coef2 c p
    | .future y => dotProduct (coefRow c p) (fun i => dotProduct (v i) y))*h := by
  cases j <;> simp [prediction,ca,cd,coef1,coef2,coefRow,Matrix.vecMul,tiltQ,pairQ,
    dotProduct,Fin.sum_univ_succ] <;> ring

lemma out_shift (U : Tilt M) (j : Reading) (t : ℝ) (ht : t ∈ Ioo 0 L) (w : ℝ) :
    testOut M j (phase U t) - testOut M j (t,state U t,w) =
      coefficient U j t*(input M t-w) := by
  let c := M.rate t
  let h := input M t - w
  have it := Ioo_subset_Icc_self ht
  have hl := ht.1.trans ht.2
  have e : source M (t,state U t,w) = mixedHazard M t := source_eq U hl it
  have q : pull (pairDensity M) (t,state U t,w) = hazard c := pull_hazard U hl it
  have v : current M (t,state U t,w) = {c with m := c.m-c.a*h,n := c.n+c.d*h,q := 0} := by
    unfold current
    rw [e,q,middle_value]
    have ha : 0 < (M.rate t).a := M.allowed.a_pos.2 t it
    simp [c,h,hazard,input,Rates.mk.injEq]
    constructor <;> field_simp <;> ring
  rw [out_phase U hl j it,testOut,v,e]
  have r := prediction_shift j c (U.p t) (mixedHazard M t) (fun i k => M.V t i k) h
  cases j <;> exact r

lemma Stop.output (p : Stop U V s) (j : Reading)
    (eq : ∀ᶠ t in 𝓝[>] s, moment U j t = moment V j t) :
    coefficient U j s = 0 ∧ (0 < s → deriv (coefficient U j) s = 0) := by
  have hl := p.time.1.trans_lt p.time.2
  refine p.vanish (testOut M j) _ (test_regular U hl j (Ico_subset_Icc_self p.time))
    (coefficient_diff U j s) ?_ (out_shift U j)
  obtain ⟨b,hb,h⟩ := right_interval eq
  filter_upwards [p.near,Ioo_mem_nhdsGT hb] with t ht hi
  have it := Ioo_subset_Icc_self ht
  have d := (moment_deriv U hl j it).congr_of_eventuallyEq
    (f₁ := moment V j) (eventually_of_mem (isOpen_Ioo.mem_nhds hi) fun u hu => (h u hu).symm)
  rw [d.unique (moment_deriv V hl j it)]
  obtain ⟨e,k⟩ := common_eval p.data hl (x := phase V t) ht
  rw [testOut,testOut,k,e]

lemma Stop.square (p : Stop U V s) :
    0 < s ∧ coef1 (M.rate s) (U.p s) = 0 ∧ deriv (coefficient U .square) s = 0 := by
  have h := p.output .square (p.near.mono fun t ht => p.data.l ht)
  have pos : 0 < s := lt_of_le_of_ne p.time.1 (by
    intro e
    have a := M.allowed.a_pos.2 s (Ico_subset_Icc_self p.time)
    have b := h.1
    subst s
    simp [coefficient,coef1,U.init] at b
    exact a.ne' b)
  exact ⟨pos,h.1,h.2 pos⟩

end Output

section Rank

variable {L s : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N}

lemma gap_excludes (U : Tilt M) (ht : s ∈ Ioc 0 L)
    (a : 2*U.p s 0*(M.rate s).a = U.p s 1*(M.rate s).d)
    (d : 2*U.p s 2*(M.rate s).d = U.p s 1*(M.rate s).a) : False := by
  have hi := Ioc_subset_Icc_self ht
  have ha : 0 < (M.rate s).a := M.allowed.a_pos.2 s hi
  have hd : 0 < (M.rate s).d := M.allowed.d_pos.2 s hi
  have k := mul_lt_mul_of_pos_right (U.gap_positive ht) (mul_pos ha hd)
  linarith only [k,congrArg₂ (· * ·) a d]

lemma coef_nonzero (U : Tilt M) (ht : s ∈ Ioc 0 L) :
    coefRow (M.rate s) (U.p s) ≠ 0 := by
  have hi := Ioc_subset_Icc_self ht
  have ha : 0 < (M.rate s).a := M.allowed.a_pos.2 s hi
  have hd : 0 < (M.rate s).d := M.allowed.d_pos.2 s hi
  intro e
  have x := congrFun e 0
  have y := congrFun e 2
  simp [coefRow] at x y
  apply gap_excludes U ht
  · apply mul_right_cancel₀ ha.ne'
    linarith
  · apply mul_right_cancel₀ hd.ne'
    linarith

def obstruction (U : Tilt M) (s : ℝ) :=
  Matrix.vecMul (coefRow (M.rate s) (U.p s)) (M.V s)

lemma Stop.annihilates (p : Stop U V s) {t : ℝ} (ht : t ∈ Ioo s L) :
    dotProduct (obstruction U s) (pairDensity M t) = 0 := by
  have pt := p.square.1
  have obs : ∀ᶠ u in 𝓝[>] s, moment U (.future (pairDensity M t)) u =
      moment V (.future (pairDensity M t)) u := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with u hu
    have h := p.data.ordered u t (pt.trans hu.1) hu.2 ht.2
    rw [← p.data.all_density (pt.trans (ht.1.trans ht.2)) ⟨(pt.trans ht.1).le,ht.2.le⟩] at h
    exact h
  rw [obstruction,← Matrix.dotProduct_mulVec]
  exact (p.output _ obs).1

lemma Stop.annihilates_survival (p : Stop U V s) {t : ℝ} (ht : t ∈ Ioo s L) :
    dotProduct (obstruction U s) (survival M t) = 0 := by
  have ps := p.square.1
  let f := fun u => dotProduct (obstruction U s) (survival M u)
  have hc : Continuous f := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (survival_smooth M j 0).continuous
  have df : ∀ u ∈ Ioo s L, HasDerivAt f 0 u := by
    intro u hu
    have hi : u ∈ Icc 0 L := ⟨(ps.trans hu.1).le,hu.2.le⟩
    have d := dot_deriv (f := survival M) (z := -pairDensity M u)
      (survival_deriv M hi) (obstruction U s)
    simp only [neg_dotProduct,dotProduct_comm (pairDensity M u),p.annihilates hu,
      neg_zero,dotProduct_comm (survival M _)] at d
    exact d
  have e : EqOn f (fun _ => f t) (Ioo s L) := fun _ hu =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u h => (df u h).differentiableAt.differentiableWithinAt)
      (fun u h => (df u h).deriv) hu ht
  change f t = 0
  rw [← at_left p.time.2 hc continuous_const e]
  unfold f obstruction survival
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    inv_pair M (ps.trans p.time.2) (Ico_subset_Icc_self p.time),Matrix.one_mulVec]
  simp [coefRow,dotProduct,Fin.sum_univ_succ]

lemma Stop.annihilates_deriv (p : Stop U V s) {t : ℝ} (ht : t ∈ Ioo s L) :
    dotProduct (obstruction U s) (pointD (pairDensity M) t) = 0 := by
  have e : EqOn (fun u => dotProduct (obstruction U s) (pairDensity M u))
      (fun _ => 0) (Ioo s L) := fun _ hu => p.annihilates hu
  have d := dot_deriv (f := pairDensity M) (z := pointD (pairDensity M) t)
    (fun i => ((density_smooth M i).diff t).hasDerivAt) (obstruction U s)
  rw [dotProduct_comm]
  exact d.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu =>
      (dotProduct_comm _ _).trans (e hu)))

lemma plane_relation (x b : Triple) (c : Rates) (a : 0 < c.a) (_d : 0 < c.d)
    (ne : x ≠ 0) (z : dotProduct x (fun _ => 1) = 0)
    (y : dotProduct x (hazard c) = 0) (w : dotProduct x b = 0) :
    ∃ β : ℝ, b = (b 1) • (fun _ => (1:ℝ)) + β • hazard c := by
  simp [hazard,dotProduct,Fin.sum_univ_succ] at z y w
  have nx : x 2 ≠ 0 := by
    intro e
    have h : x 0 = 0 := by
      apply (mul_eq_zero.mp (show x 0*c.a = 0 by rw [e] at y; linarith)).resolve_right a.ne'
    exact ne (by ext i; fin_cases i <;> simp <;> linarith)
  refine ⟨(b 0-b 1)/c.a,?_⟩
  ext i
  fin_cases i <;> simp [hazard]
  · field_simp; ring
  · field_simp
    apply mul_left_cancel₀ nx
    linarith only [congrArg (fun r => c.a*r) w,congrArg (fun r => c.a*b 1*r) z,
      congrArg (fun r => (b 0-b 1)*r) y]

lemma Stop.plane (p : Stop U V s) {t : ℝ} (ht : t ∈ Ioo s L) :
    ∃ α β : ℝ, 0 < α ∧
      mixedHazard M t = α • (fun _ => (1:ℝ)) + β • hazard (M.rate t) ∧
      mixedHazard N t = α • (fun _ => (1:ℝ)) + β • hazard (N.rate t) := by
  have ps := p.square.1
  have hl := ps.trans p.time.2
  have hi : t ∈ Icc 0 L := ⟨(ps.trans ht.1).le,ht.2.le⟩
  let x := Matrix.vecMul (obstruction U s) (M.U t)
  have nx : x ≠ 0 := by
    intro eq
    have e : obstruction U s = 0 := by
      have h := congrArg (fun v => Matrix.vecMul v (M.V t)) eq
      have uv := mul_eq_one_comm.mp (inv_pair M hl hi)
      simpa only [x,Matrix.vecMul_vecMul,uv,Matrix.vecMul_one,Matrix.zero_vecMul] using h
    have h := congrArg (fun v => Matrix.vecMul v (M.U s)) e
    apply coef_nonzero U ⟨ps,p.time.2.le⟩
    simpa only [obstruction,Matrix.vecMul_vecMul,inv_pair M hl (Ico_subset_Icc_self p.time),
      Matrix.vecMul_one,Matrix.zero_vecMul] using h
  have fd (P : Model L) : pointD (pairDensity P) t = (P.U t).mulVec (mixedHazard P t) :=
    funext fun i => (density_deriv P hi i).deriv
  obtain ⟨β,hβ⟩ := plane_relation x (mixedHazard M t) (M.rate t)
    (M.allowed.a_pos.2 t hi) (M.allowed.d_pos.2 t hi) nx
    (by unfold x; rw [← Matrix.dotProduct_mulVec]; exact p.annihilates_survival ht)
    (by unfold x; rw [← Matrix.dotProduct_mulVec]; exact p.annihilates ht)
    (by unfold x; rw [← Matrix.dotProduct_mulVec,← fd]; exact p.annihilates_deriv ht)
  refine ⟨_,β,mixed_pos M hi,hβ,?_⟩
  have f : pointD (pairDensity M) t = pointD (pairDensity N) t := by
    ext i
    exact EventuallyEq.deriv_eq (f := fun v => pairDensity N v i)
      (f₁ := fun v => pairDensity M v i) (eventually_of_mem (isOpen_Ioo.mem_nhds ht)
        fun u hu => congrFun (p.data.all_density hl ⟨(ps.trans hu.1).le,hu.2.le⟩) i)
  have e : pointD (pairDensity M) t =
      mixedHazard M t 1 • survival M t + β • pairDensity M t := by
    rw [fd,hβ,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
    simp [survival,pairDensity,hazard]
  rw [f,fd,p.data.all_survival hl hi,p.data.all_density hl hi] at e
  have r := congrArg (N.V t).mulVec e
  simpa only [survival,pairDensity,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,inv_pair N hl hi,Matrix.one_mulVec] using r

lemma mass_deriv (U : Tilt M) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (mass U) (-kTilt U t-killed U t) t := by
  convert ((U.eqn t ht 0).fun_add (U.eqn t ht 1)).fun_add (U.eqn t ht 2) using 1 <;> try rfl
  simp [kTilt,killed,hazard,tiltQ,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  ring

lemma Stop.mass_eq (p : Stop U V s) :
    EqOn (mass U) (mass V) (Ioo s L) := by
  intro t ht
  obtain ⟨α,β,pa,m,n⟩ := p.plane ht
  have hi : t ∈ Ioo 0 L := ⟨p.time.1.trans_lt ht.1,ht.2⟩
  have e := eq_diff p.data.k (fun t h => k_deriv U (Ioo_subset_Icc_self h))
    (fun t h => k_deriv V (Ioo_subset_Icc_self h)) hi
  have z {M : Model L} (U : Tilt M) :
      dotProduct (U.p t) (α • (fun _ => (1:ℝ)) + β • hazard (M.rate t)) =
        α*mass U t + β*kTilt U t := by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul]
    simp [mass,kTilt,dotProduct,Fin.sum_univ_succ,add_assoc]
  simp only [m,n,z,p.data.k hi,p.data.l hi] at e
  exact mul_left_cancel₀ pa.ne' (by linarith only [e])

lemma Stop.removal (p : Stop U V s) :
    coef2 (M.rate s) (U.p s) = 0 ∧ deriv (coefficient U .removal) s = 0 := by
  have h : ∀ᶠ t in 𝓝[>] s, moment U .removal t = moment V .removal t := by
    filter_upwards [Ioo_mem_nhdsGT p.time.2] with t ht
    have hi : Ioo s L ⊆ Ioo 0 L := Ioo_subset_Ioo_left p.time.1
    have e := eq_diff p.mass_eq
      (fun t h => mass_deriv U (Ioo_subset_Icc_self (hi h)))
      (fun t h => mass_deriv V (Ioo_subset_Icc_self (hi h))) ht
    change killed U t = killed V t
    simpa [p.data.k (hi ht)] using e
  have e := p.output .removal h
  exact ⟨e.1,e.2 p.square.1⟩

def multiplier (U : Tilt M) (t : ℝ) :=
  ((M.rate t).a+(M.rate t).d)^2*(2*U.p t 0*(M.rate t).a-U.p t 1*(M.rate t).d)

lemma coef_identity (U : Tilt M) (t : ℝ) :
    ((M.rate t).a+(M.rate t).d)*coefficient U .square t -
    (M.rate t).d^2*coefficient U .removal t =
    ((M.rate t).a-(M.rate t).d)*multiplier U t := by
  simp only [coefficient,coef1,coef2,multiplier]
  ring

lemma Stop.balanced (p : Stop U V s) :
    (M.rate s).a = (M.rate s).d ∧ U.p s 0 = U.p s 2 ∧
    (rateD M s).a = (rateD M s).d := by
  have i := Ico_subset_Icc_self p.time
  have a : 0 < (M.rate s).a := M.allowed.a_pos.2 s i
  have d : 0 < (M.rate s).d := M.allowed.d_pos.2 s i
  have e : coefficient U .square s = 0 := p.square.2.1
  have f : coefficient U .removal s = 0 := p.removal.1
  have q := (mul_eq_zero.mp p.removal.1).resolve_left (add_pos a d).ne'
  have ne : multiplier U s ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero _ (add_pos a d).ne')
    intro z
    exact gap_excludes U ⟨p.square.1,p.time.2.le⟩ (sub_eq_zero.mp z)
      (by linarith only [q,z])
  have h := coef_identity U s
  rw [e,f,mul_zero,mul_zero,sub_zero] at h
  have ad := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right ne)
  refine ⟨ad,?_,?_⟩
  · rw [← ad] at q
    apply mul_right_cancel₀ a.ne'
    linarith only [q]
  · have da := (M.allowed.a_pos.1.diff s).hasDerivAt
    have dd := (M.allowed.d_pos.1.diff s).hasDerivAt
    have k : DifferentiableAt ℝ (multiplier U) s := by
      have u := fun j => (U.smooth j).diff s
      have x := M.allowed.a_pos.1.diff s
      have y := M.allowed.d_pos.1.diff s
      unfold multiplier
      fun_prop
    have left := (((da.fun_add dd).fun_mul (coefficient_diff U .square s).hasDerivAt).fun_sub
      ((dd.pow 2).fun_mul (coefficient_diff U .removal s).hasDerivAt))
    have right := (da.fun_sub dd).fun_mul k.hasDerivAt
    have z := (left.congr_of_eventuallyEq (f₁ := fun t =>
      ((M.rate t).a-(M.rate t).d)*multiplier U t)
        (Eventually.of_forall fun t => (coef_identity U t).symm)).unique right
    simp only [e,f,p.square.2.2,p.removal.2,ad,sub_self,mul_zero,zero_mul,
      add_zero] at z
    exact sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right ne)

lemma Stop.movement (p : Stop U V s) : (M.rate s).m = (M.rate s).n := by
  have hz : ∀ t ∈ Ioo s L, (mixedHazard M t 0 - mixedHazard M t 1)*(M.rate t).d =
      (mixedHazard M t 2 - mixedHazard M t 1)*(M.rate t).a := by
    intro t ht
    obtain ⟨α,β,_,h,_⟩ := p.plane ht
    rw [h]
    simp [hazard]
    ring
  have e := at_left p.time.2
    (((mixed_smooth M 0 0).continuous.sub (mixed_smooth M 1 0).continuous).mul
      (M.allowed.d_pos.1 0).continuous)
    (((mixed_smooth M 2 0).continuous.sub (mixed_smooth M 1 0).continuous).mul
      (M.allowed.a_pos.1 0).continuous) (fun t ht => hz t ht)
  have ha : 0 < (M.rate s).a := M.allowed.a_pos.2 s (Ico_subset_Icc_self p.time)
  simp only [Pi.mul_apply,Pi.sub_apply,← p.balanced.1] at e
  have x := sub_left_inj.mp (mul_right_cancel₀ ha.ne' e)
  have y := rate_ca M s
  have z := rate_cd M s
  unfold ca at y
  unfold cd at z
  rw [← p.balanced.1,← p.balanced.2.2,← x] at z
  apply mul_right_cancel₀ ha.ne'
  linarith only [y,z]

lemma stop_or_identified (hl : 0 < L) {S : Set ℝ}
    (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (U : Tilt M) (V : Tilt N) :
    (∃ s, Stop U V s) ∨ EqOn M.rate N.rate (Icc 0 L) := by
  have h := tilt_data hs law U V
  rcases stop_or_equal h hl with bad|eq
  · exact Or.inl bad
  right
  have e : EqOn M.rate N.rate (Ioo 0 L) := by
    intro t ht
    have it := Ioo_subset_Icc_self ht
    have r := (common_eval h hl (x := phase U t) ht).2
    rw [current_eq U hl it,eq it,current_eq V hl it] at r
    have q : (M.rate t).q = (N.rate t).q := split_identified hl hs law it
    have v : M.rate t = { N.rate t with q := (M.rate t).q } :=
      congrArg (fun c : Rates => {c with q := (M.rate t).q}) r
    exact v.trans (show { N.rate t with q := (M.rate t).q } = N.rate t by rw [q])
  have cl (f : Rates → ℝ) (hf : SmoothCurve (fun t => f (M.rate t)))
      (hg : SmoothCurve (fun t => f (N.rate t))) {t} (ht : t ∈ Icc 0 L) :
      f (M.rate t) = f (N.rate t) := by
    have k : EqOn (fun t => f (M.rate t)) (fun t => f (N.rate t)) (Ioo 0 L) :=
      fun _ it => congrArg f (e it)
    exact k.closure (hf 0).continuous (hg 0).continuous (by rwa [closure_Ioo hl.ne])
  intro t ht
  have a := cl Rates.a M.allowed.a_pos.1 N.allowed.a_pos.1 ht
  have d := cl Rates.d M.allowed.d_pos.1 N.allowed.d_pos.1 ht
  have m := cl Rates.m M.allowed.m_pos.1 N.allowed.m_pos.1 ht
  have n := cl Rates.n M.allowed.n_pos.1 N.allowed.n_pos.1 ht
  have q := cl Rates.q M.allowed.q_pos.1 N.allowed.q_pos.1 ht
  have r := congrArg (fun x => Rates.mk x (M.rate t).d (M.rate t).m (M.rate t).n (M.rate t).q) a
  exact r.trans (by rw [d,m,n,q])
/-- C. Smooth identification under a local condition on the first history.
Whenever merger rates agree at an interior time, movement rates or the
slopes of the merger rates must differ there. -/
theorem identification_off_balance {L : ℝ} (hL : 0 < L) (M N : Model L)
    (S : Set ℝ) (hS : Spacings S) (hdata : ∀ r ∈ S, SameLaw M N r)
    (hoff : ∀ t ∈ Set.Ioo 0 L, (M.rate t).a = (M.rate t).d →
      (M.rate t).m ≠ (M.rate t).n ∨
      deriv (fun u => (M.rate u).a) t ≠ deriv (fun u => (M.rate u).d) t) :
    Set.EqOn M.rate N.rate (Set.Icc 0 L) := by
  obtain ⟨U⟩ := tilt_exists M
  obtain ⟨V⟩ := tilt_exists N
  rcases stop_or_identified hL hS hdata U V with ⟨s,p⟩|done
  · rcases hoff s ⟨p.square.1,p.time.2⟩ p.balanced.1 with h|h
    · exact (h p.movement).elim
    · exact (h p.balanced.2.2).elim
  · exact done

end Rank

/- D. Adjoining the row at a fixed positive spacing makes two further
differentiated outputs available for the same comparison. -/
section AugmentedRows

variable {L s r : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N}
abbrev Row := Fin 15 → ℝ
abbrev Aug := PairState × Row
abbrev AugPhase := ℝ × Aug × ℝ

lemma p_deriv (M : Model L) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 L) (i : Fin 15) :
    HasDerivAt (fun s => M.P r s i) (Matrix.vecMul (M.P r t) (linkedMatrix (M.rate t) r) i) t := by
  have e := M.P_eq r hr t ht (Pi.single i 1)
  rw [← linked_action, Matrix.dotProduct_mulVec,dotProduct_single_one] at e
  simpa only [dotProduct_single_one] using e

lemma moving_test (M : Model L) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 L)
    {y : ℝ → Row} {d : Row} (hy : ∀ i, HasDerivAt (fun s => y s i) (d i) t) :
    HasDerivAt (fun s => dotProduct (M.P r s) (y s))
      (dotProduct (M.P r t) (linkedQ (M.rate t) r (y t) + d)) t := by
  rw [dotProduct_add,← linked_action,Matrix.dotProduct_mulVec]
  unfold dotProduct
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (p_deriv M hr ht i).fun_mul (hy i)

lemma Stop.past_rate (p : Stop U V s) (q : EqOn (fun t => (M.rate t).q)
    (fun t => (N.rate t).q) (Icc 0 L)) : EqOn M.rate N.rate (Icc 0 s) := by
  have hl := p.square.1.trans p.time.2
  have z : M.rate 0 = N.rate 0 := by
    obtain ⟨a,m,_⟩ := p.data.first hl
    obtain ⟨d,n⟩ := p.data.other_initial hl
    have eq : (M.rate 0).q = (N.rate 0).q := q (left_mem_Icc.mpr hl.le)
    have k := congrArg (fun x => Rates.mk x (M.rate 0).d (M.rate 0).m (M.rate 0).n (M.rate 0).q) a
    exact k.trans (by rw [d,m,n,eq])
  intro t ht
  rcases eq_or_lt_of_le ht.1 with e|e
  · rwa [← e]
  have hi : t ∈ Ioo 0 L := ⟨e,ht.2.trans_lt p.time.2⟩
  have it := Ioo_subset_Icc_self hi
  have r := (common_eval p.data hl (x := phase U t) hi).2
  have a : phase U t = phase V t := Prod.ext rfl (Prod.ext (p.past ht) (p.pastZ ht))
  rw [current_eq U hl it,a,current_eq V hl it] at r
  have v : M.rate t = { N.rate t with q := (M.rate t).q } :=
    congrArg (fun c : Rates => {c with q := (M.rate t).q}) r
  have eq : (M.rate t).q = (N.rate t).q := q it
  exact v.trans (show {N.rate t with q := (M.rate t).q} = N.rate t by rw [eq])

lemma past_rows (h : EqOn M.rate N.rate (Icc 0 s)) (hs : s ∈ Ico 0 L) (hr : 0 < r) :
    EqOn (M.P r) (N.P r) (Icc 0 s) := by
  intro t ht
  let C := fun u => Matrix.of fun i j => -linkedMatrix (M.rate u) r j i
  have hc : ∀ i j, SmoothCurve (fun u => C u i j) := fun i j k =>
    (linked_smooth M.allowed r (Pi.single i 1) j k).neg
  ext i
  have sc : ∀ i j, SmoothCurve (fun u => C (u-t*(-1)) i j) := by
    intro j k n
    exact (hc j k n).comp (by fun_prop)
  obtain ⟨f,hf,_,df⟩ := solve_row _ sc (Pi.single i 1)
  let y := fun u => f (u-t)
  have dy (u : ℝ) (j : Fin 15) : HasDerivAt (fun v => y v j)
      (-(linkedQ (M.rate u) r (y u) j)) u := by
    have e := (df (u-t) j).comp u ((hasDerivAt_id' u).sub_const t)
    rw [← linked_action]
    simpa [y,C,Matrix.vecMul,Matrix.mulVec,dotProduct,mul_comm] using! e
  have val (P : Model L) (ep : EqOn M.rate P.rate (Icc 0 s)) : P.P r t i = y 0 0 := by
    let g := fun v => dotProduct (P.P r v) (y v)
    have dg : ∀ v ∈ Icc 0 s, HasDerivAt g 0 v := by
      intro v hv
      have e := moving_test P hr (show v ∈ Icc 0 L from ⟨hv.1,hv.2.trans hs.2.le⟩)
        (y := y) (d := -linkedQ (M.rate v) r (y v)) (dy v)
      rw [ep hv,add_neg_cancel,dotProduct_zero] at e
      exact e
    have he := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := fun u => g u-g 0) (f' := fun _ => (0:ℝ)) (a := 0) (b := s) (K := 0)
      (fun u hu => ((dg u hu).sub_const _).continuousAt.continuousWithinAt)
      (fun u hu => ((dg u (Ico_subset_Icc_self hu)).sub_const _).hasDerivWithinAt)
      (sub_self _) (by simp) t ht
    simpa [g,y,hf,p0 P hr] using sub_eq_zero.mp he
  exact (val M (fun _ _ => rfl)).trans (val N h).symm

def augmented (U : Tilt M) (r t : ℝ) : Aug := (state U t,M.P r t)
def reducePhase (x : AugPhase) : Phase := (x.1,x.2.1.1,x.2.2)

def liveRates (M : Model L) (x : Phase) := { current M x with q := (M.rate x.1).q }

def linkedField (M : Model L) (r : ℝ) (x : AugPhase) : Aug :=
  (field M (reducePhase x),
   Matrix.vecMul x.2.1.2 (linkedMatrix (liveRates M (reducePhase x)) r))

set_option maxHeartbeats 2000000 in
lemma linked_regular (M : Model L) {x : Phase} (ha : pull (pairDensity M) x 0 ≠ 0)
    (r : ℝ) (y : Phase → Row) (dy : ∀ i, ContDiffAt ℝ 1 (fun z => y z i) x) (i : Fin 15) :
    ContDiffAt ℝ 1 (fun z => linkedQ (liveRates M z) r (y z) i) x := by
  obtain ⟨a,d,m,n⟩ := regular_current M ha
  have q : ContDiffAt ℝ 1 (fun z : Phase => (M.rate z.1).q) x :=
    (M.allowed.q_pos.1 1).contDiffAt.comp x (by fun_prop)
  fin_cases i <;> simp [linkedQ,liveRates] <;> fun_prop

lemma linkedField_reg (M : Model L) (r : ℝ) {x : AugPhase}
    (ha : pull (pairDensity M) (reducePhase x) 0 ≠ 0) :
    ContDiffAt ℝ 1 (linkedField M r) x := by
  have u : ContDiffAt ℝ 1 reducePhase x := by unfold reducePhase; fun_prop
  apply ContDiffAt.prodMk
  · exact (field_regular M ha).comp x u
  · apply contDiffAt_pi.mpr
    intro i
    change ContDiffAt ℝ 1 (fun z : AugPhase => ∑ k, z.2.1.2 k *
      linkedQ (liveRates M (reducePhase z)) r (Pi.single i 1) k) x
    exact ContDiffAt.sum fun k _ => ContDiffAt.mul (by fun_prop)
      ((linked_regular M ha r (fun _ => Pi.single i 1) (fun _ => contDiffAt_const) k).comp x u)

def SameSplit (M N : Model L) := EqOn (fun t => (M.rate t).q) (fun t => (N.rate t).q) (Icc 0 L)

lemma live_eq (h : TiltData U V) (q : SameSplit M N) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    liveRates M (phase V t) = N.rate t := by
  have hl := ht.1.trans ht.2
  have it := Ioo_subset_Icc_self ht
  unfold liveRates
  have e : (M.rate t).q = (N.rate t).q := q it
  rw [(common_eval h hl (x := phase V t) ht).2,current_eq V hl it]
  change { N.rate t with q := (M.rate t).q } = _
  rw [e]

lemma augmented_diff (h : TiltData U V) (q : SameSplit M N) (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioo 0 L) :
    deriv (augmented V r) t = linkedField M r (t,augmented V r t,input N t) := by
  have it := Ioo_subset_Icc_self ht
  have dp : HasDerivAt (N.P r) (Matrix.vecMul (N.P r t) (linkedMatrix (N.rate t) r)) t :=
    hasDerivAt_pi.mpr (p_deriv N hr it)
  have e := ((state_deriv V it).prodMk dp).deriv
  change deriv (fun u => (state V u,N.P r u)) t =
    (field M (phase V t),Matrix.vecMul (N.P r t) (linkedMatrix (liveRates M (phase V t)) r))
  rw [e,live_eq h q ht,field]
  rw [(common_eval h (ht.1.trans ht.2) (x := phase V t) ht).2,
    current_eq V (ht.1.trans ht.2) it]
  rfl

lemma Stop.aug_vanish (p : Stop U V s) (q : SameSplit M N) (hr : 0 < r)
    (out : Phase → Row) (c : ℝ → ℝ)
    (ho : ∀ i, ContDiffAt ℝ 1 (fun x => out x i) (phase U s))
    (hc : DifferentiableAt ℝ c s)
    (obs : ∀ t ∈ Ioo s L, dotProduct (M.P r t) (out (phase U t)) =
      dotProduct (N.P r t) (out (phase V t)))
    (coef : ∀ t ∈ Ioo s L, ∀ w, dotProduct (M.P r t) (out (phase U t)) -
      dotProduct (M.P r t) (out (t,state U t,w)) = c t*(input M t-w)) :
    c s = 0 ∧ deriv c s = 0 := by
  have hl := p.square.1.trans p.time.2
  have ix := Ico_subset_Icc_self p.time
  have hs := right_mem_Icc.mpr p.time.1
  let read := fun x : AugPhase => dotProduct x.2.1.2 (out (reducePhase x))
  have ro (x : AugPhase) (hx : reducePhase x = phase U s) : ContDiffAt ℝ 1 read x := by
    unfold read dotProduct
    apply ContDiffAt.sum
    intro i _
    have h := ho i
    rw [← hx] at h
    exact ContDiffAt.mul (by fun_prop) (h.comp x (by unfold reducePhase; fun_prop))
  have sm {M : Model L} (U : Tilt M) (k : ℕ) : ContDiff ℝ k (augmented U r) :=
    (state_smooth U k).prodMk (contDiff_pi.mpr fun i => M.P_smooth r hr i k)
  have eq : EqOn (augmented U r) (augmented V r) (Icc 0 s) := fun t ht =>
    Prod.ext (p.past ht) (past_rows (p.past_rate q) p.time hr ht)
  have refl : TiltData U U := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  by_contra! bad
  apply p.stuck
  have ext : ∀ᶠ t in 𝓝[>] s, augmented U r t = augmented V r t ∧ input M t = input N t := by
    refine affine_unique (sm U) (sm V) (input_cont M ix) (input_cont N ix)
      (eq hs) (p.pastZ hs) (linkedField M r) read c ?_ ?_ hc ?_
      (fun _ => ⟨p.square.1,eq.mono Ioo_subset_Icc_self⟩) ?_ ?_
    · apply linkedField_reg
      change pull (pairDensity M) (phase U s) 0 ≠ 0
      rw [pull_hazard U hl ix]
      exact (M.allowed.a_pos.2 s ix).ne'
    · apply ro
      rw [← p.pastZ hs]
      rfl
    · tauto
    · exact p.near.mono fun t ht => ⟨augmented_diff refl (fun _ _ => rfl) hr ht,
        augmented_diff p.data q hr ht⟩
    · filter_upwards [Ioo_mem_nhdsGT p.time.2] with t ht
      exact (congrArg (fun v => v - dotProduct (M.P r t) (out (t,state U t,input N t)))
        (obs t ht).symm).trans (coef t ht _)
  exact ext.mono fun t ht => ⟨congrArg Prod.fst ht.1,ht.2⟩

end AugmentedRows

section CommonReadouts

variable {L s r : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N} {S : Set ℝ}

def alpha (M : Model L) (t : ℝ) := mixedHazard M t 1
def beta (M : Model L) (t : ℝ) := (mixedHazard M t 0-alpha M t)/(M.rate t).a
def splitRate (M : Model L) (r t : ℝ) := r*(M.rate t).q
def factorJ (M : Model L) (r t : ℝ) :=
  deriv (alpha M) t - (splitRate M r t + 2*beta M t)*alpha M t

def colN : Row := ![1,1,1,0,0,0,0,0,0,0,0,0,0,0,0]
def colI (a d : ℝ) : Row := ![0,0,0,a^2,0,0,0,0,d^2,0,0,0,0,0,0]
def colJ (a d : ℝ) : Row := ![0,0,0,0,0,0,0,0,0,a^2,0,a*d,0,0,d^2]
def colG (a d : ℝ) := colI a d + colJ a d
def colL (a d : ℝ) : Row := ![0,0,0,a,0,d,a,0,d,0,0,0,0,0,0]
def colZ (a d : ℝ) : Row := ![0,0,0,0,0,0,0,0,0,2*a,a,a+d,0,d,2*d]
def col4 (a d : ℝ) : Row := ![0,0,0,0,0,0,0,0,0,a^3,0,0,0,0,d^3]
def colB (x a d : ℝ) := x • colN - colJ a d
def colH (x a d : ℝ) := x • colN + colI a d
def colW (x y a d : ℝ) := y • colN + x • (colL a d - colZ a d) + (4:ℝ) • col4 a d

def dG (a d u v : ℝ) : Row :=
  ![0,0,0,2*a*u,0,0,0,0,2*d*v,2*a*u,0,u*d+a*v,0,0,2*d*v]

def dB (x a d u v : ℝ) : Row :=
  ![x,x,x,0,0,0,0,0,0,-(2*a*u),0,-(u*d+a*v),0,0,-(2*d*v)]

def dW (x x' y' a d u v : ℝ) :=
  y' • colN + x' • (colL a d - colZ a d) + x • (colL u v - colZ u v) +
    (4:ℝ) • (![0,0,0,0,0,0,0,0,0,3*a^2*u,0,0,0,0,3*d^2*v] : Row)

def along (P : Model L) (r : ℝ) (f : ℝ → Row) (t : ℝ) := dotProduct (P.P r t) (f t)
def readG (P : Model L) (r : ℝ) := along P r (fun t => colG (P.rate t).a (P.rate t).d)
def readB (M P : Model L) (r : ℝ) := along P r (fun t => colB (alpha M t) (P.rate t).a (P.rate t).d)
def readH (M P : Model L) (r : ℝ) := along P r (fun t => colH (alpha M t) (P.rate t).a (P.rate t).d)
def readW (M P : Model L) (r : ℝ) := along P r
  (fun t => colW (alpha M t) (factorJ M r t) (P.rate t).a (P.rate t).d)

lemma Stop.rank_two (p : Stop U V s) {t : ℝ} (ht : t ∈ Ioo s L) :
    mixedHazard M t = alpha M t • (fun _ => (1:ℝ)) + beta M t • hazard (M.rate t) ∧
    mixedHazard N t = alpha M t • (fun _ => (1:ℝ)) + beta M t • hazard (N.rate t) := by
  obtain ⟨x,y,_,h,g⟩ := p.plane ht
  have a : alpha M t = x := by simp [alpha,h,hazard]
  have ha : 0 < (M.rate t).a := M.allowed.a_pos.2 t ⟨p.time.1.trans ht.1.le,ht.2.le⟩
  have b : beta M t = y := by
    rw [beta,a,h]
    simp [hazard,ha.ne']
  rw [a,b]
  exact ⟨h,g⟩

lemma colD_relation (c : Rates) (r x y u v : ℝ)
    (hx : x = c.n*c.a+c.m*c.d)
    (ha : u = x+y*c.a+(2*c.m+c.a)*c.a)
    (hd : v = x+y*c.d+(2*c.n+c.d)*c.d) :
    linkedQ c r (diagCol c) + (![u,0,v,0,0,0,0,0,0,0,0,0,0,0,0] : Row) =
    (y-2*(r*c.q)) • diagCol c + colH x c.a c.d := by
  rw [ha,hd,hx]
  ext i
  fin_cases i <;> simp [linkedQ,diagCol,colH,colI,colN] <;> ring

set_option maxHeartbeats 2000000 in
lemma colB_relation (c : Rates) (r x x' y u v : ℝ)
    (hx : x = c.n*c.a+c.m*c.d)
    (ha : u = x+y*c.a+(2*c.m+c.a)*c.a)
    (hd : v = x+y*c.d+(2*c.n+c.d)*c.d) :
    linkedQ c r (colB x c.a c.d) + dB x' c.a c.d u v =
    colW x (x'-(r*c.q+2*y)*x) c.a c.d - x • diagCol c +
    (2*y) • colB x c.a c.d - (r*c.q) • colH x c.a c.d := by
  rw [ha,hd,hx]
  ext i
  fin_cases i <;> simp [linkedQ,colH,colB,dB,colW,colI,colN,colJ,col4,colL,colZ,diagCol] <;> ring

def PlaneAt (M P : Model L) (t : ℝ) :=
  mixedHazard P t = alpha M t • (fun _ => (1:ℝ)) + beta M t • hazard (P.rate t)

lemma PlaneAt.mid {P : Model L} {t : ℝ} (h : PlaneAt M P t) :
    alpha M t = (P.rate t).n*(P.rate t).a+(P.rate t).m*(P.rate t).d := by
  rw [← middle_value]
  unfold PlaneAt at h
  rw [h]
  simp [hazard]

lemma PlaneAt.rates {P : Model L} {t : ℝ} (h : PlaneAt M P t) :
    (rateD P t).a = alpha M t + beta M t*(P.rate t).a+(2*(P.rate t).m+(P.rate t).a)*(P.rate t).a ∧
    (rateD P t).d = alpha M t + beta M t*(P.rate t).d+(2*(P.rate t).n+(P.rate t).d)*(P.rate t).d := by
  unfold PlaneAt at h
  rw [← rate_ca,← rate_cd,h]
  simp [ca,cd,hazard]

lemma readD_deriv {P : Model L} {t : ℝ} (ht : t ∈ Icc 0 L)
    (h : PlaneAt M P t) (hr : 0 < r) (q : SameSplit M P) :
    HasDerivAt (simultaneous P r)
      ((beta M t-2*splitRate M r t)*simultaneous P r t+readH M P r t) t := by
  let d : Row := ![(rateD P t).a,0,(rateD P t).d,0,0,0,0,0,0,0,0,0,0,0,0]
  have he : ∀ i, HasDerivAt (fun u => diagCol (P.rate u) i) (d i) t := by
    have a := (P.allowed.a_pos.1.diff t).hasDerivAt
    have b := (P.allowed.d_pos.1.diff t).hasDerivAt
    intro i
    fin_cases i <;> simp [diagCol,d,rateD] <;> first | exact a.differentiableAt | exact b.differentiableAt | exact hasDerivAt_const t (0:ℝ)
  have e := moving_test P hr ht (y := fun u => diagCol (P.rate u)) he
  rw [colD_relation _ _ _ _ _ _ h.mid h.rates.1 h.rates.2, dotProduct_add,dotProduct_smul] at e
  have a : (M.rate t).q = (P.rate t).q := q ht
  rw [show simultaneous P r = fun u => dotProduct (P.P r u) (diagCol (P.rate u))
    from funext (simultaneous_col P r),splitRate,a]
  exact e

lemma readB_deriv {P : Model L} {t : ℝ} (ht : t ∈ Icc 0 L)
    (h : PlaneAt M P t) (hr : 0 < r) (q : SameSplit M P) :
    HasDerivAt (readB M P r) (readW M P r t - alpha M t*simultaneous P r t +
      2*beta M t*readB M P r t - splitRate M r t*readH M P r t) t := by
  have he : ∀ i, HasDerivAt (fun u => colB (alpha M u) (P.rate u).a (P.rate u).d i)
      (dB (deriv (alpha M) t) (P.rate t).a (P.rate t).d (rateD P t).a (rateD P t).d i) t := by
    have a := (P.allowed.a_pos.1.diff t).hasDerivAt
    have b := (P.allowed.d_pos.1.diff t).hasDerivAt
    have x : HasDerivAt (alpha M) (deriv (alpha M) t) t := ((mixed_smooth M 1).diff t).hasDerivAt
    intro i
    fin_cases i <;> simp [colB,colJ,colN,dB,rateD] <;>
      first | exact x.differentiableAt | exact hasDerivAt_const t (0:ℝ) |
        simpa [add_comm] using! (a.fun_mul b).neg |
        simpa using! (a.pow 2).neg | simpa using! (b.pow 2).neg
  have e := moving_test P hr ht (y := fun u => colB (alpha M u) (P.rate u).a (P.rate u).d) he
  rw [colB_relation _ _ _ _ _ _ _ h.mid h.rates.1 h.rates.2] at e
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul] at e
  have a : (M.rate t).q = (P.rate t).q := q ht
  rw [simultaneous_col,readW,along,factorJ,splitRate,a]
  exact e

lemma diag_ordered (M : Model L) (r : ℝ) {s : ℝ} (hi : s ∈ Ioo 0 L) :
    ordered M r s s = readG M r s := by
  have e (c : Rates) : firstExit c (hazard c) = colG c.a c.d := by
    ext i
    fin_cases i <;> simp [firstExit,hazard,colG,colI,colJ] <;> ring
  rw [ordered,inv_pair M (hi.1.trans hi.2) (Ioo_subset_Icc_self hi),Matrix.one_mulVec,e]
  rfl

lemma ordered_cont (M : Model L) (r s : ℝ) : Continuous (ordered M r s) := by
  have h : ∀ i, Continuous (fun t => (M.V s).mulVec (pairDensity M t) i) := by
    intro i
    change Continuous fun t => ∑ j, M.V s i j * pairDensity M t j
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (density_smooth M j 0).continuous
  change Continuous fun t => dotProduct (M.P r s)
    (firstExit (M.rate s) ((M.V s * M.U t).mulVec (hazard (M.rate t))))
  simp only [← Matrix.mulVec_mulVec]
  unfold dotProduct
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (exit_cont _ _ h i)

lemma Stop.extra (p : Stop U V s) (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (hr : 0 < r) : EqOn (readG M r) (readG N r) (Ioo s L) ∧
      EqOn (readW M M r) (readW M N r) (Ioo s L) := by
  have incl : Ioo s L ⊆ Ioo 0 L := Ioo_subset_Ioo_left p.time.1
  have both := fun t (ht : t ∈ Ioo s L) =>
    extended_observations hs law (observedRow M hr) (observedRow N hr) (incl ht)
  have d : EqOn (simultaneous M r) (simultaneous N r) (Ioo s L) := by
    intro t ht
    rw [simultaneous_col,simultaneous_col]
    exact (both t ht).1
  have g : EqOn (readG M r) (readG N r) (Ioo s L) := by
    intro t ht
    rw [← diag_ordered M r (incl ht),← diag_ordered N r (incl ht)]
    exact at_left ht.2 (ordered_cont M r t) (ordered_cont N r t) (fun u hu => (both t ht).2 u hu)
  have q : SameSplit M N := split_identified (p.time.1.trans_lt p.time.2) hs law
  have i : Ioo s L ⊆ Icc 0 L := incl.trans Ioo_subset_Icc_self
  have h : EqOn (readH M M r) (readH M N r) (Ioo s L) := by
    intro t ht
    have e := eq_diff d (fun u hu => readD_deriv (M := M) (P := M) (i hu)
      (p.rank_two hu).1 hr (fun _ _ => rfl)) (fun u hu =>
      readD_deriv (i hu) (p.rank_two hu).2 hr q) ht
    simpa only [d ht,add_right_inj] using e
  have e (P : Model L) (t : ℝ) : readB M P r t = readH M P r t - readG P r t := by
    simp only [readB,readH,readG,along,colB,colH,colG,dotProduct_add,dotProduct_sub]
    ring
  have b : EqOn (readB M M r) (readB M N r) (Ioo s L) := by
    intro t ht
    rw [e,e,h ht,g ht]
  refine ⟨g,?_⟩
  intro t ht
  have z := eq_diff b (fun u hu => readB_deriv (M := M) (P := M) (i hu)
    (p.rank_two hu).1 hr (fun _ _ => rfl)) (fun u hu =>
    readB_deriv (i hu) (p.rank_two hu).2 hr q) ht
  simpa [h ht,d ht,b ht] using z

end CommonReadouts

section SignalCalculus

variable {L s r : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N} {S : Set ℝ}

inductive Signal where
  | triple
  | quadruple

def sigColumn (j : Signal) (x y a d : ℝ) : Row :=
  match j with
  | .triple => colG a d
  | .quadruple => colW x y a d

def sigDerivative (j : Signal) (x x' y' a d u v : ℝ) : Row :=
  match j with
  | .triple => dG a d u v
  | .quadruple => dW x x' y' a d u v

def sigPredict (j : Signal) (r x y dx dy : ℝ) (c : Rates) (b : Triple) :=
  linkedQ c r (sigColumn j x y c.a c.d) +
    sigDerivative j x dx dy c.a c.d (ca c b) (cd c b)

def sigOut (M : Model L) (r : ℝ) (j : Signal) (z : Phase) :=
  sigPredict j r (alpha M z.1) (factorJ M r z.1) (deriv (alpha M) z.1)
    (deriv (factorJ M r) z.1) (liveRates M z) (source M z)

def sigRead (M P : Model L) (r : ℝ) (j : Signal) :=
  along P r (fun t => sigColumn j (alpha M t) (factorJ M r t) (P.rate t).a (P.rate t).d)

lemma alpha_smooth (M : Model L) : SmoothCurve (alpha M) := mixed_smooth M 1

lemma factor_reg (M : Model L) (r : ℝ) :
    ContDiffOn ℝ 2 (factorJ M r) (Ioo 0 L) := by
  have a : ContDiff ℝ 2 (alpha M) := by simpa using alpha_smooth M 2
  have da : ContDiff ℝ 2 (deriv (alpha M)) := by simpa using (alpha_smooth M).next 2
  have q : ContDiff ℝ 2 (fun t => (M.rate t).q) := by simpa using M.allowed.q_pos.1 2
  have b : ContDiffOn ℝ 2 (beta M) (Ioo 0 L) := by
    exact (((show ContDiff ℝ 2 _ from by simpa using mixed_smooth M 0 2).sub a).contDiffOn.div
      (show ContDiff ℝ 2 _ from by simpa using M.allowed.a_pos.1 2).contDiffOn
      (fun t ht => (M.allowed.a_pos.2 t (Ioo_subset_Icc_self ht)).ne'))
  unfold factorJ splitRate
  exact da.contDiffOn.sub (((contDiffOn_const.mul q.contDiffOn).add
    (contDiffOn_const.mul b)).mul a.contDiffOn)

set_option maxHeartbeats 3000000 in
lemma sig_reg (U : Tilt M) (r : ℝ) (j : Signal) (ht : s ∈ Ioo 0 L) (i : Fin 15) :
    ContDiffAt ℝ 1 (fun z => sigOut M r j z i) (phase U s) := by
  let x := phase U s
  have ha : pull (pairDensity M) x 0 ≠ 0 := by
    unfold x
    rw [pull_hazard U (ht.1.trans ht.2) (Ioo_subset_Icc_self ht)]
    exact (M.allowed.a_pos.2 s (Ioo_subset_Icc_self ht)).ne'
  have ax : ContDiffAt ℝ 1 (fun z : Phase => alpha M z.1) x :=
    (alpha_smooth M 1).contDiffAt.comp x (by fun_prop)
  have ad : ContDiffAt ℝ 1 (fun z : Phase => deriv (alpha M) z.1) x :=
    ((alpha_smooth M).next 1).contDiffAt.comp x (by fun_prop)
  have bx : ContDiffAt ℝ 1 (fun z : Phase => factorJ M r z.1) x :=
    by
      have g := ((factor_reg M r).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt
        (isOpen_Ioo.mem_nhds ht)
      exact g.comp x (show ContDiffAt ℝ 1 (fun v : Phase => v.1) x by fun_prop)
  have bd : ContDiffAt ℝ 1 (fun z : Phase => deriv (factorJ M r) z.1) x :=
    by
      have g := ((factor_reg M r).deriv_of_isOpen isOpen_Ioo (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).contDiffAt
        (isOpen_Ioo.mem_nhds ht)
      exact g.comp x (show ContDiffAt ℝ 1 (fun v : Phase => v.1) x by fun_prop)
  obtain ⟨a,d,m,n⟩ := regular_current M ha
  have b := source_regular M x
  unfold sigOut sigPredict
  simp only [Pi.add_apply]
  apply ContDiffAt.add
  · apply linked_regular M ha
    intro k
    cases j <;> fin_cases k <;>
      simp [sigColumn,liveRates,colG,colW,colI,colJ,colN,colL,colZ,col4] <;> fun_prop
  · cases j <;> fin_cases i <;>
      simp [sigDerivative,dG,dW,colN,colL,colZ,ca,cd,liveRates] <;> fun_prop

lemma sig_col_diff (j : Signal) (x y a d : ℝ → ℝ) {t u v : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (ha : HasDerivAt a u t) (hd : HasDerivAt d v t) (i : Fin 15) :
    HasDerivAt (fun s => sigColumn j (x s) (y s) (a s) (d s) i)
      (sigDerivative j (x t) (deriv x t) (deriv y t) (a t) (d t) u v i) t := by
  cases j with
  | triple =>
    fin_cases i <;> simp [sigColumn,sigDerivative,colG,colI,colJ,dG] <;>
      first | simpa using! ha.pow 2 | simpa using! hd.pow 2 | exact ha.fun_mul hd |
        exact hasDerivAt_const t (0:ℝ)
  | quadruple =>
    have l (i : Fin 15) : HasDerivAt (fun z => (colL (a z) (d z) - colZ (a z) (d z)) i)
        ((colL u v - colZ u v) i) t := by
      fin_cases i <;> simp [colL,colZ] <;>
        first | exact ha | exact hd | exact ha.neg | exact hd.neg |
          exact hd.neg.fun_add ha.neg | simpa using! (ha.const_mul 2).neg |
          simpa using! (hd.const_mul 2).neg | exact hasDerivAt_const t (0:ℝ)
    have k (i : Fin 15) : HasDerivAt (fun z => col4 (a z) (d z) i)
        ((![0,0,0,0,0,0,0,0,0,3*(a t)^2*u,0,0,0,0,3*(d t)^2*v] : Row) i) t := by
      fin_cases i <;> simp [col4] <;>
        first | simpa using! ha.pow 3 | simpa using! hd.pow 3 | exact hasDerivAt_const t (0:ℝ)
    have h := ((hy.hasDerivAt.mul_const (colN i)).fun_add
      (hx.hasDerivAt.fun_mul (l i))).fun_add ((k i).const_mul 4)
    simpa only [sigColumn,sigDerivative,colW,dW,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,add_assoc] using! h

lemma sig_deriv (h : TiltData U V) (q : SameSplit M N) (j : Signal)
    (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    HasDerivAt (sigRead M N r j) (dotProduct (N.P r t) (sigOut M r j (phase V t))) t := by
  have it := Ioo_subset_Icc_self ht
  have hl := ht.1.trans ht.2
  have da := (N.allowed.a_pos.1.diff t).hasDerivAt
  have dd := (N.allowed.d_pos.1.diff t).hasDerivAt
  have df := (factor_reg M r).differentiableOn (by norm_num) t ht
    |>.differentiableAt (isOpen_Ioo.mem_nhds ht)
  unfold sigOut sigPredict
  rw [live_eq h q ht,(common_eval h hl (x := phase V t) ht).1,source_eq V hl it,rate_ca,rate_cd]
  exact moving_test N hr it (y := fun u =>
    sigColumn j (alpha M u) (factorJ M r u) (N.rate u).a (N.rate u).d)
    (sig_col_diff j _ _ _ _ ((alpha_smooth M).diff t) df da dd)

end SignalCalculus

section SignalColumns

variable {L s r : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N} {S : Set ℝ}

def sign2 : Row := ![1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0]
def shared1 : Row := ![0,0,0,1,1,1,-1,-1,-1,0,0,0,0,0,0]
def mean1 : Row := ![0,0,0,1,0,-1,1,0,-1,0,0,0,0,0,0]
def sign1 : Row := ![0,0,0,1,-1,1,-1,1,-1,0,0,0,0,0,0]
def mean0 : Row := ![0,0,0,0,0,0,0,0,0,1,1/2,0,0,-1/2,-1]
def sign0 : Row := ![0,0,0,0,0,0,0,0,0,1,-1/2,0,0,1/2,-1]

def oddCol : Signal → Row
  | .triple => sign1
  | .quadruple => sign0

def sigScale : Signal → ℝ → ℝ
  | .triple => fun a => a^3
  | .quadruple => fun a => 8*a^4

def sigCoeff (j : Signal) (a d : ℝ) : Row :=
  linkedQ ⟨0,0,a,-d,0⟩ 0 (sigColumn j 0 0 a d) +
    sigDerivative j 0 0 0 a d (2*a^2) (-2*d^2)

set_option maxHeartbeats 4500000 in
lemma sig_shift (j : Signal) (r x y dx dy : ℝ) (c : Rates) (b : Triple) (h : ℝ) :
    sigPredict j r x y dx dy c b -
      sigPredict j r x y dx dy {c with m := c.m-c.a*h,n := c.n+c.d*h} b =
    h • sigCoeff j c.a c.d := by
  cases j <;> ext i <;> fin_cases i <;>
    simp [sigPredict,linkedQ,ca,cd,sigColumn,sigDerivative,colG,colI,colJ,colL,
      colN,colZ,colW,col4,dG,dW,sigCoeff] <;> ring

set_option maxHeartbeats 2500000 in
lemma sig_bal (j : Signal) (a : ℝ) :
    sigCoeff j a a = sigScale j a • oddCol j := by
  cases j <;> ext i <;> fin_cases i <;>
    simp [sigCoeff,sigScale,oddCol,sign1,sign0,linkedQ,sigColumn,sigDerivative,
      colG,colI,colJ,colL,colN,colZ,colW,col4,dG,dW] <;> ring

end SignalColumns

section SignVanish

variable {L s r : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N} {S : Set ℝ}

def sigValue (j : Signal) (z : ℝ × ℝ × Row) := dotProduct z.2.2 (sigCoeff j z.1 z.2.1)

set_option maxHeartbeats 3000000 in
lemma sigValue_diff (j : Signal) (z : ℝ × ℝ × Row) : DifferentiableAt ℝ (sigValue j) z := by
  unfold sigValue dotProduct
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.mul (by fun_prop)
  cases j <;> fin_cases i <;>
    simp [sigCoeff,linkedQ,sigColumn,sigDerivative,colG,colI,colJ,colL,
      colN,colZ,colW,col4,dG,dW] <;> fun_prop

def sigWeight (M : Model L) (j : Signal) (r t : ℝ) :=
  dotProduct (M.P r t) (sigCoeff j (M.rate t).a (M.rate t).d)

lemma sig_formula (U : Tilt M) (j : Signal) (r t : ℝ) (ht : t ∈ Ioo 0 L) (w : ℝ) :
    dotProduct (M.P r t) (sigOut M r j (phase U t)) -
      dotProduct (M.P r t) (sigOut M r j (t,state U t,w)) =
      sigWeight M j r t*(input M t-w) := by
  let c := M.rate t
  let h := input M t - w
  have it := Ioo_subset_Icc_self ht
  have hl := ht.1.trans ht.2
  have e : source M (t,state U t,w) = mixedHazard M t := source_eq U hl it
  have q : pull (pairDensity M) (t,state U t,w) = hazard c := pull_hazard U hl it
  have v : current M (t,state U t,w) = {c with m := c.m-c.a*h,n := c.n+c.d*h,q := 0} := by
    unfold current
    rw [e,q,middle_value]
    have ha : 0 < (M.rate t).a := M.allowed.a_pos.2 t it
    simp [c,h,hazard,input,Rates.mk.injEq]
    constructor <;> field_simp <;> ring
  have refl : TiltData U U := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  rw [← dotProduct_sub,sigOut,sigOut,live_eq refl (fun _ _ => rfl) ht,liveRates,v]
  have f := sig_shift j r (alpha M t) (factorJ M r t) (deriv (alpha M) t)
    (deriv (factorJ M r) t) c (source M (phase U t)) h
  exact (congrArg (dotProduct (M.P r t)) f).trans ((dotProduct_smul _ _ _).trans (mul_comm _ _))

lemma Stop.sign_zero (p : Stop U V s) (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (hr : 0 < r) (j : Signal) : dotProduct (M.P r s) (oddCol j) = 0 ∧
      dotProduct (M.P r s) (linkedQ (M.rate s) r (oddCol j)) = 0 := by
  have hi : s ∈ Ioo 0 L := ⟨p.square.1,p.time.2⟩
  have it := Ioo_subset_Icc_self hi
  have q : SameSplit M N := split_identified (hi.1.trans hi.2) hs law
  have da := (M.allowed.a_pos.1.diff s).hasDerivAt
  have dd := (M.allowed.d_pos.1.diff s).hasDerivAt
  have dp : HasDerivAt (M.P r) (Matrix.vecMul (M.P r s) (linkedMatrix (M.rate s) r)) s :=
    hasDerivAt_pi.mpr (p_deriv M hr it)
  have reg := (sigValue_diff j ((M.rate s).a,(M.rate s).d,M.P r s)).hasFDerivAt
  have dc := reg.comp_hasDerivAt s (da.prodMk (dd.prodMk dp))
  have vanish : sigWeight M j r s = 0 ∧ deriv (sigWeight M j r) s = 0 := by
    refine p.aug_vanish q hr (sigOut M r j) _ (sig_reg U r j hi)
      dc.differentiableAt ?_ (fun t ht => sig_formula U j r t ⟨hi.1.trans ht.1,ht.2⟩)
    have refl : TiltData U U := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
    have obs : EqOn (sigRead M M r j) (sigRead M N r j) (Ioo s L) := by
      cases j
      · exact (p.extra hs law hr).1
      · exact (p.extra hs law hr).2
    exact fun t ht => eq_diff obs
      (fun _ hu => sig_deriv refl (fun _ _ => rfl) j hr ⟨hi.1.trans hu.1,hu.2⟩)
      (fun _ hu => sig_deriv p.data q j hr ⟨hi.1.trans hu.1,hu.2⟩) ht
  have a : 0 < (M.rate s).a := M.allowed.a_pos.2 s it
  have nz : sigScale j (M.rate s).a ≠ 0 := by cases j <;> simp [sigScale,a.ne']
  have z : dotProduct (M.P r s) (oddCol j) = 0 := by
    have e := vanish.1
    rw [sigWeight,← p.balanced.1,sig_bal,dotProduct_smul,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left nz
  refine ⟨z,?_⟩
  have reg' := (sigValue_diff j ((M.rate s).a,(M.rate s).a,M.P r s)).hasFDerivAt
  have dc' := reg'.comp_hasDerivAt s (da.prodMk (da.prodMk dp))
  have d0 : HasDerivAt (fun u => dotProduct (M.P r u)
      (sigCoeff j (M.rate u).a (M.rate u).a)) 0 s := by
    have e := dc.deriv.symm.trans vanish.2
    have ed : deriv (fun u => (M.rate u).a) s = deriv (fun u => (M.rate u).d) s :=
      p.balanced.2.2
    simp only [← p.balanced.1,← ed] at e
    exact e ▸ dc'
  have ds : DifferentiableAt ℝ (fun u => sigScale j (M.rate u).a) s := by
    have a' := da.differentiableAt
    cases j <;> simp only [sigScale] <;> fun_prop
  simp only [sig_bal,dotProduct_smul,smul_eq_mul] at d0
  have e := (ds.hasDerivAt.fun_mul (M.P_eq r hr s it (oddCol j))).unique d0
  rw [z,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left nz

end SignVanish

section TerminalRules

variable {L s r : ℝ} {M N : Model L} {U : Tilt M} {V : Tilt N} {S : Set ℝ}

lemma triple_generator (c : Rates) (r : ℝ) (ha : c.a = c.d) (hm : c.m = c.n) :
    linkedQ c r sign1 = (2*(r*c.q)) • sign2 - (6*c.m+r*c.q+3*c.a/2) • sign1 -
      (c.a/2) • (shared1 + (2:ℝ) • mean1) + (4*c.a) • sign0 := by
  ext i
  fin_cases i <;> simp [linkedQ,sign1,sign2,sign0,shared1,mean1,ha,hm] <;> ring

lemma quad_generator (c : Rates) (r : ℝ) (ha : c.a = c.d) (hm : c.m = c.n) :
    linkedQ c r sign0 = (r*c.q/2) • (mean1 + sign1) -
       (6*c.m+9*c.a/2) • sign0 - (3*c.a/2) • mean0 := by
  ext i
  fin_cases i <;> simp [linkedQ,sign0,sign1,mean0,mean1,ha,hm] <;> ring

structure Terminal (c : Rates) (r : ℝ) (y : Row) : Prop where
  triple : dotProduct y sign1 = 0
  quad : dotProduct y sign0 = 0
  top : r*c.q*dotProduct y sign2 = c.a*(dotProduct y shared1 + 2*dotProduct y mean1)/4
  mean : r*c.q*dotProduct y mean1 = 3*c.a*dotProduct y mean0

lemma Stop.terminal (p : Stop U V s) (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (hr : 0 < r) : Terminal (M.rate s) r (M.P r s) := by
  obtain ⟨o1,d1⟩ := p.sign_zero hs law hr .triple
  obtain ⟨o0,d0⟩ := p.sign_zero hs law hr .quadruple
  simp only [oddCol] at *
  rw [triple_generator _ _ p.balanced.1 p.movement] at d1
  rw [quad_generator _ _ p.balanced.1 p.movement] at d0
  simp only [dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul,o1,o0] at d1 d0
  exact ⟨o1,o0,by linear_combination d1 / 2,by linear_combination 2 * d0⟩

lemma smooth_reduction (hl : 0 < L) (hs : Spacings S) (law : ∀ r ∈ S, SameLaw M N r)
    (U : Tilt M)
    (exclude : ∀ s ∈ Ioo 0 L, (M.rate s).a = (M.rate s).d → (M.rate s).m = (M.rate s).n →
      U.p s 0 = U.p s 2 → (∀ r : ℝ, 0 < r → Terminal (M.rate s) r (M.P r s)) → False) :
    EqOn M.rate N.rate (Icc 0 L) := by
  obtain ⟨V⟩ := tilt_exists N
  rcases stop_or_identified hl hs law U V with ⟨s,p⟩|done
  · exact (exclude s ⟨p.square.1,p.time.2⟩ p.balanced.1 p.movement p.balanced.2.1
      (fun _ => p.terminal hs law)).elim
  · exact done

end TerminalRules

/- A power-weighted maximum gives an exponential bound towards the
terminal time. Taylor flatness allows arbitrarily high powers at an interior
stopping depth, even if the coefficient has a simple zero. -/
section MaxSelection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
  {s H b : ℝ}

def Peak (f : ℝ → E) (x l : ℝ) :=
  f x ≠ 0 ∧ ∀ y ∈ Icc 0 x, ‖f y‖ ≤ ‖f x‖ * Real.exp (l*(y-x))

omit [NormedSpace ℝ E] in
lemma peak_exists (cf : Continuous f) (hs : 0 ≤ H) (hz : EqOn f 0 (Icc 0 H))
    (ht : H < b) (ne : f b ≠ 0) (l : ℝ) : ∃ x ∈ Ioc H b, Peak f x l := by
  have hp : 0 ≤ b := hs.trans ht.le
  let g := fun t => ‖f t‖ * Real.exp (-(l*t))
  have cg : Continuous g := by unfold g; fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hp) cg.continuousOn
  have p : 0 < g x := lt_of_lt_of_le
    (mul_pos (norm_pos_iff.mpr ne) (Real.exp_pos _)) (hm (right_mem_Icc.mpr hp))
  have n : f x ≠ 0 := fun e => by simp [g,e] at p
  refine ⟨x,⟨lt_of_not_ge (fun h => n (hz ⟨hx.1,h⟩)),hx.2⟩,n,fun y hy => ?_⟩
  have e : g y ≤ g x := hm (show y ∈ Icc 0 b from ⟨hy.1,hy.2.trans hx.2⟩)
  unfold g at e
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),mul_assoc,
    ← Real.exp_add,show -(l*x)+l*y = l*(y-x) by ring] at e
  exact e

lemma power_peak (sf : ∀ k : ℕ, ContDiff ℝ k f) (hs : 0 < H) (hz : EqOn f 0 (Icc 0 H))
    (ht : H < b) (ne : f b ≠ 0) (n : ℕ) :
    ∃ x ∈ Ioc H b, Peak f x (n/(x-H)) := by
  let g := fun t => ‖f t‖ / (t-H)^n
  have z : f H = 0 := hz (right_mem_Icc.mpr hs.le)
  have cg : ContinuousOn g (Icc H b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl|h
    · have little := flat_at_end hs sf (hz.mono Ioo_subset_Icc_self) n
      have tend := little.norm_left.tendsto_div_nhds_zero
      exact (show ContinuousAt g H from by
        rw [ContinuousAt,show g H = 0 by simp [g,z]]
        exact tend).continuousWithinAt
    · exact ((sf 0).continuous.norm.continuousWithinAt.div
        ((continuous_id.sub continuous_const).pow n).continuousWithinAt
        (pow_ne_zero _ (sub_pos.mpr h).ne'))
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le) cg
  have p : 0 < g x := lt_of_lt_of_le
    (div_pos (norm_pos_iff.mpr ne) (pow_pos (sub_pos.mpr ht) n)) (hm (right_mem_Icc.mpr ht.le))
  have nz : f x ≠ 0 := fun e => by simp [g,e] at p
  have h : H < x := lt_of_not_ge (fun le => nz (hz ⟨hs.le.trans hx.1,le⟩))
  have hp := sub_pos.mpr h
  refine ⟨x,⟨h,hx.2⟩,nz,fun y hy => ?_⟩
  rcases le_or_gt y H with e|e
  · have zz : f y = 0 := hz ⟨hy.1,e⟩
    rw [zz,norm_zero]; positivity
  have q : g y ≤ g x := hm (show y ∈ Icc H b from ⟨e.le,hy.2.trans hx.2⟩)
  unfold g at q
  rw [div_le_iff₀ (pow_pos (sub_pos.mpr e) n),div_mul_eq_mul_div,
    mul_div_assoc,← div_pow] at q
  refine q.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [show (n:ℝ)/(x-H)*(y-x) = n*((y-x)/(x-H)) by ring, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr e.le) hp.le)
  convert Real.add_one_le_exp ((y-x)/(x-H)) using 1
  field_simp
  ring

lemma peak_contradiction (sf : ∀ k : ℕ, ContDiff ℝ k f) (hs : 0 < s)
    (hz : f 0 = 0) (he : f s ≠ 0) {D : ℝ → ℝ}
    (simple : ∀ H ∈ Ico 0 s, EqOn f 0 (Icc 0 H) →
      DifferentiableAt ℝ D H ∧ (D H ≠ 0 ∨ deriv D H ≠ 0) ∧ (D H = 0 → 0 < H))
    (bound : ∀ H ∈ Ico 0 s, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x in 𝓝[>] H, ∀ l : ℝ, C ≤ l → Peak f x l → l * |D x| ≤ C) : False := by
  let P := {t | t ∈ Icc 0 s ∧ EqOn f 0 (Icc 0 t)}
  have zp : 0 ∈ P := ⟨left_mem_Icc.mpr hs.le,by simp [hz]⟩
  have ub : ∀ t ∈ P, t ≤ s := fun _ h => h.1.2
  let H := sSup P
  have nh : 0 ≤ H := le_csSup ⟨s,fun t h => ub t h⟩ zp
  have sh : H ≤ s := csSup_le ⟨0,zp⟩ ub
  have past : EqOn f 0 (Icc 0 H) := by
    rcases eq_or_lt_of_le nh with e|e
    · rw [← e]; exact zp.2
    rw [← closure_Ioo e.ne]
    apply EqOn.closure _ (sf 0).continuous continuous_const
    intro x hx
    obtain ⟨t,ht,u⟩ := exists_lt_of_lt_csSup ⟨0,zp⟩ (show x < sSup P from hx.2)
    exact ht.2 ⟨hx.1.le,u.le⟩
  have hi : H ∈ Ico 0 s := ⟨nh,lt_of_le_of_ne sh (fun e => he (past ⟨hs.le,e.ge⟩))⟩
  obtain ⟨d,en,p⟩ := simple H hi past
  obtain ⟨a,pa,lo⟩ := simple_bound d en
  obtain ⟨C,pc,up⟩ := bound H hi
  obtain ⟨w,hw,est⟩ := right_interval (lo.and up)
  obtain ⟨v,hv,mv⟩ := exists_between (lt_min hw (lt_min hi.2 (lt_add_one H)))
  obtain ⟨vw,hvs,v1⟩ := (show v < w ∧ v < s ∧ v < H+1 from by simpa using mv)
  have new : ∃ b ∈ Ioc H v, f b ≠ 0 := by
    by_contra! bad
    have vp : v ∈ P := by
      refine ⟨⟨nh.trans hv.le,hvs.le⟩,fun t ht => ?_⟩
      rcases le_or_gt t H with l|l
      · exact past ⟨ht.1,l⟩
      exact bad t ⟨l,ht.2⟩
    exact hv.not_ge (le_csSup ⟨s,fun t h => ub t h⟩ vp)
  obtain ⟨b,hb,ne⟩ := new
  obtain ⟨n,hn⟩ := exists_nat_gt (max C (C/a))
  obtain ⟨hnc,hna⟩ := max_lt_iff.mp hn
  have np := pc.trans hnc
  have na := (div_lt_iff₀ pa).mp hna
  by_cases z : D H = 0
  · obtain ⟨x,hx,pk⟩ := power_peak sf (p z) past hb.1 ne n
    have dx := sub_pos.mpr hx.1
    have xv := hx.2.trans hb.2
    have nl : C ≤ (n:ℝ)/(x-H) := by
      rw [le_div_iff₀ dx]
      nlinarith
    obtain ⟨m,u⟩ := est x ⟨hx.1,xv.trans_lt vw⟩
    simp only [z,ite_true] at m
    have e := (mul_le_mul_of_nonneg_left m (pc.le.trans nl)).trans (u _ nl pk)
    rw [show (n:ℝ)/(x-H)*(a*(x-H)) = n*a by field_simp] at e
    exact na.not_ge e
  obtain ⟨x,hx,pk⟩ := peak_exists (sf 0).continuous nh past hb.1 ne n
  obtain ⟨m,u⟩ := est x ⟨hx.1,(hx.2.trans hb.2).trans_lt vw⟩
  simp only [z,ite_false,mul_one] at m
  exact na.not_ge ((mul_le_mul_of_nonneg_left m np.le).trans (u _ hnc.le pk))

end MaxSelection

section TripleAxis

variable {L s : ℝ} {M : Model L}

structure Axis (M : Model L) (s : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  init : x 0 = 1 ∧ y 0 = 0 ∧ z 0 = 0
  dx : ∀ h, HasDerivAt x (2*(M.rate (s-h)).a*y h) h
  dy : ∀ h, HasDerivAt y ((M.rate (s-h)).a*(x h+z h)) h
  dz : ∀ h, HasDerivAt z (2*(M.rate (s-h)).a*y h+4*(M.rate (s-h)).m*z h) h

lemma axis_exists (M : Model L) (s : ℝ) : Nonempty (Axis M s) := by
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun h =>
    let c := M.rate (s-h)
    !![0,c.a,0; 2*c.a,0,2*c.a; 0,c.a,4*c.m]
  have sm : ∀ i j, SmoothCurve fun t => A t i j := by
    intro i j k
    have a := (M.allowed.a_pos.1 k).comp (show ContDiff ℝ k (fun t : ℝ => s-t) by fun_prop)
    have m := (M.allowed.m_pos.1 k).comp (show ContDiff ℝ k (fun t : ℝ => s-t) by fun_prop)
    simp only [Function.comp_def] at a m
    fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop
  obtain ⟨v,hv,_,dv⟩ := solve_row A sm ![1,0,0]
  refine ⟨⟨(fun t => v t 0),(fun t => v t 1),(fun t => v t 2),by simp [hv],?_,?_,?_⟩⟩
  · intro t
    convert dv t 0 using 1
    simp [A,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    ring
  · intro t
    convert dv t 1 using 1
    simp [A,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    ring
  · intro t
    convert dv t 2 using 1
    simp [A,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
    ring

def Axis.energy (w : Axis M s) (h : ℝ) := w.x h ^ 2 - 2*w.y h ^ 2 + w.z h ^ 2

lemma Axis.energy_pos (w : Axis M s) (hs : s ≤ L) {h : ℝ} (hh : h ∈ Icc 0 s) :
    1 ≤ w.energy h := by
  have de (t : ℝ) : HasDerivAt w.energy (8*(M.rate (s-t)).m*w.z t^2) t := by
    convert (((w.dx t).pow 2).fun_sub (((w.dy t).pow 2).const_mul 2)).fun_add
      ((w.dz t).pow 2) using 1 <;> try rfl
    norm_num
    ring
  have mono : MonotoneOn w.energy (Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (de t).continuousAt.continuousWithinAt)
      (fun t _ => (de t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(de t).deriv]
    have i : t ∈ Icc 0 s := interior_subset ht
    have m : 0 < (M.rate (s-t)).m := M.allowed.m_pos.2 _ ⟨sub_nonneg.mpr i.2,
      (sub_le_self _ i.1).trans hs⟩
    positivity
  have e := mono (left_mem_Icc.mpr (hh.1.trans hh.2)) hh hh.1
  simpa [Axis.energy,w.init.1,w.init.2.1,w.init.2.2] using e

def defect (U : Tilt M) (s h : ℝ) : Triple :=
  let c := M.rate (s-h)
  ![c.a-c.d,c.m-c.n,U.p (s-h) 0-U.p (s-h) 2]

def axisFactor (U : Tilt M) (w : Axis M s) (h : ℝ) :=
  (U.p (s-h) 0+U.p (s-h) 2-U.p (s-h) 1)*(w.x h-w.y h)

lemma defect_smooth (U : Tilt M) (s : ℝ) (k : ℕ) : ContDiff ℝ k (defect U s) := by
  have a := (M.allowed.a_pos.1 k).comp (show ContDiff ℝ k (fun t : ℝ => s-t) by fun_prop)
  have d := (M.allowed.d_pos.1 k).comp (show ContDiff ℝ k (fun t : ℝ => s-t) by fun_prop)
  have m := (M.allowed.m_pos.1 k).comp (show ContDiff ℝ k (fun t : ℝ => s-t) by fun_prop)
  have n := (M.allowed.n_pos.1 k).comp (show ContDiff ℝ k (fun t : ℝ => s-t) by fun_prop)
  simp only [Function.comp_def] at a d m n
  have p := fun i => U.smooth i k
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [defect] <;> fun_prop

lemma axisFactor_simple (U : Tilt M) (w : Axis M s) (hs : s ≤ L)
    (h : ℝ) (hh : h ∈ Ico 0 s) (hz : EqOn (defect U s) 0 (Icc 0 h)) :
    DifferentiableAt ℝ (axisFactor U w) h ∧
    (axisFactor U w h ≠ 0 ∨ deriv (axisFactor U w) h ≠ 0) ∧
    (axisFactor U w h = 0 → 0 < h) := by
  have hi : s-h ∈ Ioc 0 L := ⟨sub_pos.mpr hh.2,(sub_le_self _ hh.1).trans hs⟩
  have a : 0 < (M.rate (s-h)).a := M.allowed.a_pos.2 _ (Ioc_subset_Icc_self hi)
  have u := congrFun (hz (right_mem_Icc.mpr hh.1)) 2
  simp [defect] at u
  have ne : U.p (s-h) 0+U.p (s-h) 2-U.p (s-h) 1 ≠ 0 := by
    intro e
    have g := U.gap_positive hi
    rw [← sub_eq_zero.mp e] at g
    rw [sub_eq_zero.mp u] at g
    linarith
  have dp (i : Fin 3) := (U.eqn _ (Ioc_subset_Icc_self hi) i).comp h
    ((hasDerivAt_id' h).const_sub s)
  have d := (((dp 0).fun_add (dp 2)).fun_sub (dp 1)).fun_mul ((w.dx h).fun_sub (w.dy h))
  refine ⟨d.differentiableAt,?_,?_⟩
  · by_cases e : axisFactor U w h = 0
    · right
      have ex := (mul_eq_zero.mp e).resolve_left ne
      have diff : 2*(M.rate (s-h)).a*w.y h - (M.rate (s-h)).a*(w.x h+w.z h) ≠ 0 := by
        intro f
        have xe := sub_eq_zero.mp ex
        have yz := mul_eq_zero.mp (show (M.rate (s-h)).a*(w.y h-w.z h) = 0 by
          rw [xe] at f; linarith)
        have en := w.energy_pos hs (Ico_subset_Icc_self hh)
        rw [Axis.energy,xe,sub_eq_zero.mp (yz.resolve_left a.ne')] at en
        linarith
      rw [show deriv (axisFactor U w) h = _ from d.deriv,ex,mul_zero,zero_add]
      exact mul_ne_zero ne diff
    exact Or.inl e
  · intro z
    have x := (mul_eq_zero.mp z).resolve_left ne
    exact lt_of_le_of_ne hh.1 (fun e => by rw [← e,w.init.1,w.init.2.1] at x; norm_num at x)

lemma terminal_excludes (U : Tilt M) (w : Axis M s) (hs : s ∈ Ioo 0 L)
    (ha : (M.rate s).a = (M.rate s).d) (hm : (M.rate s).m = (M.rate s).n)
    (hp : U.p s 0 = U.p s 2)
    (bound : ∀ H ∈ Ico 0 s, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ x in 𝓝[>] H, ∀ l : ℝ, C ≤ l → Peak (defect U s) x l → l * |axisFactor U w x| ≤ C) :
    False := by
  apply peak_contradiction (defect_smooth U s) hs.1 _ _ (axisFactor_simple U w hs.2.le) bound
  · ext i; fin_cases i <;> simp [defect,ha,hm,hp]
  · intro he
    have e := congrFun he 2
    simp [defect,U.init] at e

end TripleAxis

section WaveCalculus

variable {L s : ℝ} {M : Model L} {r : ℝ}

def velocity (i : Fin 15) := 2 - speeds i

def pathX (M : Model L) (b t x u : ℝ) := x + b*(clock M u-clock M t)

def seed : Row := shiftRow (fun i => if i = 0 then 1 else 0)

def original (z w : Row) := dotProduct z (splitChange (-1) w)

lemma original_shift (z w : Row) : original (shiftRow z) w = dotProduct z w := by
  rw [original,shift_apply,show splitChange 1 (splitChange (-1) w) = w by
    simpa using split_inverse (-1) w]

def fluxA (c : Rates) (z : Row) :=
  -c.a*(original z shared1 + 2*original z mean1)/4
def fluxB (c : Rates) (z : Row) := -3*c.a*original z mean0

structure Wave (M : Model L) (s : ℝ) (f : ℝ → ℝ) (g : ℝ → ℝ → Row) : Prop where
  cont : ∀ i, Continuous fun p : ℝ × ℝ => g p.1 p.2 i
  init : ∀ x i, g 0 x i = f x * seed i
  flow : ∀ t ∈ Icc 0 s, ∀ x i, HasDerivAt (fun u => g u (pathX M (velocity i) t x u) i)
    (Matrix.vecMul (g t x) (drift (M.rate t)) i) t
  edgeA : ∀ x, HasDerivAt (fun y => (M.rate s).q * original (g s y) sign2)
    (fluxA (M.rate s) (g s x)) x
  edgeB : ∀ x, HasDerivAt (fun y => (M.rate s).q * original (g s y) mean1)
    (fluxB (M.rate s) (g s x)) x
  edgeC : ∀ x, original (g s x) sign1 = 0
  edgeD : ∀ x, original (g s x) sign0 = 0

lemma wave_exp (hs : s ≤ L) (hr : 0 < r) (ht : Terminal (M.rate s) r (M.P r s)) :
    Wave M s (fun x => Real.exp (-r*x))
      (fun t x => Real.exp (-r*(x-2*clock M t)) • shiftRow (M.P r t)) := by
  have aux (x : ℝ) (w : Row) : original
      (Real.exp (-r*(x-2*clock M s)) • shiftRow (M.P r s)) w =
      Real.exp (-r*(x-2*clock M s))*dotProduct (M.P r s) w := by
    rw [original,smul_dotProduct,smul_eq_mul,← original_shift (M.P r s) w]
    rfl
  have der (x : ℝ) (w : Row) := ((((hasDerivAt_id' x).sub_const (2*clock M s)).const_mul
    (-r)).exp.mul_const (dotProduct (M.P r s) w)).const_mul (M.rate s).q
  constructor
  · intro i
    have h := ((observedRow M hr).transport hs).cont i
    have c : Continuous (fun p : ℝ × ℝ => (p.1,p.2-2*clock M p.1)) :=
      continuous_fst.prodMk (continuous_snd.sub (continuous_const.mul ((clock_cont M).comp continuous_fst)))
    exact h.comp c
  · intro x i; simp [seed,M.P_zero r hr,clock_zero]
  · intro t hit x i
    have d := ((observedRow M hr).transport hs).eqn t hit (x-2*clock M t) i
    have e : (fun u => pathX M (velocity i) t x u-2*clock M u) =
        ray (clock M) (speeds i) t (x-2*clock M t) := by
      ext u; simp [pathX,velocity,ray]; ring
    simp only [funext_iff] at e
    simp only [e]
    exact d
  · intro x
    simp only [fluxA,aux]
    convert der x sign2 using 1
    linear_combination Real.exp (-r*(x-2*clock M s)) * ht.top
  · intro x
    simp only [fluxB,aux]
    convert der x mean1 using 1
    linear_combination Real.exp (-r*(x-2*clock M s)) * ht.mean
  · intro x; rw [aux,ht.triple,mul_zero]
  · intro x; rw [aux,ht.quad,mul_zero]

variable {f k : ℝ → ℝ} {g v : ℝ → ℝ → Row}
lemma original_add (p q w : Row) : original (p+q) w = original p w + original q w :=
  add_dotProduct _ _ _

lemma original_smul (c : ℝ) (p w : Row) : original (c • p) w = c * original p w :=
  smul_dotProduct _ _ _

lemma Wave.add (a : Wave M s f g) (b : Wave M s k v) : Wave M s (f+k) (g+v) := by
  refine ⟨fun i => (a.cont i).add (b.cont i),?_,?_,?_,?_,?_,?_⟩
  · simp [a.init,b.init,add_mul]
  · intro t h x i
    simpa only [Pi.add_apply,Matrix.add_vecMul] using! (a.flow t h x i).fun_add (b.flow t h x i)
  · intro x
    simp only [Pi.add_apply,fluxA,original_add,mul_add]
    convert (a.edgeA x).fun_add (b.edgeA x) using 1
    unfold fluxA; ring
  · intro x
    simp only [Pi.add_apply,fluxB,original_add,mul_add]
    exact (a.edgeB x).fun_add (b.edgeB x)
  · intro x; rw [Pi.add_apply,Pi.add_apply,original_add,a.edgeC,b.edgeC,add_zero]
  · intro x; rw [Pi.add_apply,Pi.add_apply,original_add,a.edgeD,b.edgeD,add_zero]

lemma Wave.scale (a : Wave M s f g) (c : ℝ) : Wave M s (c • f) (c • g) := by
  refine ⟨fun i => continuous_const.mul (a.cont i),?_,?_,?_,?_,?_,?_⟩
  · simp [a.init,mul_assoc]
  · intro t h x i
    simpa only [Pi.smul_apply,Matrix.smul_vecMul,smul_eq_mul] using! (a.flow t h x i).const_mul c
  · intro x
    simp only [Pi.smul_apply,fluxA,original,smul_dotProduct,smul_eq_mul]
    convert (a.edgeA x).const_mul c using 1
    · ext; unfold original; ring
    · unfold fluxA original; ring
  · intro x
    simp only [Pi.smul_apply,fluxB,original,smul_dotProduct,smul_eq_mul]
    convert (a.edgeB x).const_mul c using 1
    · ext; unfold original; ring
    · unfold fluxB original; ring
  · intro x; rw [Pi.smul_apply,Pi.smul_apply,original_smul,a.edgeC,mul_zero]
  · intro x; rw [Pi.smul_apply,Pi.smul_apply,original_smul,a.edgeD,mul_zero]

end WaveCalculus

section WaveDensity

variable {L s : ℝ} {M : Model L} {S : Set ℝ}

lemma wave_approx (hs : s ≤ L) (sp : Spacings S)
    (term : ∀ r : ℝ, 0 < r → Terminal (M.rate s) r (M.P r s))
    (a b : ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ) {ε : ℝ} (he : 0 < ε) :
    ∃ f g, Continuous f ∧ Wave M s f g ∧ ∀ x ∈ Icc a b, |f x-φ x| ≤ ε := by
  let z : C(Icc a b,ℝ) := ⟨fun x => -x.1,continuous_subtype_val.neg⟩
  have inj : Function.Injective z := fun x y h => Subtype.ext (neg_injective h)
  let K := Submodule.span ℝ (expTest z '' S)
  let p : C(Icc a b,ℝ) := ⟨fun x => φ x.1,hφ.comp continuous_subtype_val⟩
  have d : p ∈ closure (K : Set C(Icc a b,ℝ)) := by
    change p ∈ K.topologicalClosure
    rw [show K.topologicalClosure = ⊤ from spacing_dense z sp inj]
    trivial
  obtain ⟨v,hv,distv⟩ := Metric.mem_closure_iff.mp d ε he
  have lift (u : C(Icc a b,ℝ)) (hu : u ∈ K) : ∃ f g, Continuous f ∧ Wave M s f g ∧
      ∀ x : Icc a b, f x = u x := by
    induction hu using Submodule.span_induction with
    | mem x h =>
      obtain ⟨r,hr,rfl⟩ := h
      exact ⟨_,_,by fun_prop,wave_exp hs (sp.1 r hr) (term r (sp.1 r hr)),fun t => by
        rw [expTest_apply]; simp [z]⟩
    | zero =>
      have pos := zero_lt_one' ℝ
      refine ⟨_,_,?_,(wave_exp hs pos (term 1 pos)).scale 0,?_⟩
      · fun_prop
      · simp
    | add x y _ _ hx hy =>
      obtain ⟨f,g,c,w,e⟩ := hx
      obtain ⟨k,v,d,u,l⟩ := hy
      exact ⟨_,_,c.add d,w.add u,by simp [e,l]⟩
    | smul c x _ hx =>
      obtain ⟨f,g,d,u,l⟩ := hx
      exact ⟨_,_,continuous_const.smul d,u.scale c,by simp [l]⟩
  obtain ⟨f,g,cf,w,e⟩ := lift v hv
  refine ⟨f,g,cf,w,fun x hx => ?_⟩
  have bound := (ContinuousMap.dist_apply_le_dist (f := v) (g := p) ⟨x,hx⟩).trans
    ((dist_comm v p).le.trans distv.le)
  rw [← e,Real.dist_eq] at bound
  exact bound

end WaveDensity

section DiagonalFlow

variable {L s : ℝ} {M : Model L}

structure StepProfile (ε : ℝ) where
  F : ℝ → ℝ
  smooth : SmoothCurve F
  low : ∀ x ≤ -ε, F x = 0 ∧ deriv F x = 0
  high : ∀ x ≥ 0, F x = 1 ∧ deriv F x = 0
  bd : ∀ x, |F x| ≤ 1

lemma step_exists {ε : ℝ} (he : 0 < ε) : Nonempty (StepProfile ε) := by
  let F := fun x => Real.smoothTransition ((x+ε*2/3)/(ε/3))
  refine ⟨⟨F,?_,?_,?_,?_⟩⟩
  · intro k
    exact (@Real.smoothTransition.contDiff k).comp (show ContDiff ℝ k
      (fun x => (x+ε*2/3)/(ε/3)) by fun_prop)
  · intro x hx
    have e : F =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (show x < -(ε*2/3) by linarith)] with y hy
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by change y < _ at hy; linarith) (by positivity))
    exact ⟨e.eq_of_nhds,e.deriv_eq.trans (deriv_const _ _)⟩
  · intro x hx
    have e : F =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [Ioi_mem_nhds (show -(ε/3) < x by linarith)] with y hy
      exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < ε/3)).mpr
        (by change _ < y at hy; linarith))
    exact ⟨e.eq_of_nhds,e.deriv_eq.trans (deriv_const _ _)⟩
  · intro x
    exact (abs_of_nonneg (Real.smoothTransition.nonneg _)).le.trans
      (Real.smoothTransition.le_one _)

def localDrift (c : Rates) : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.of fun i j => if velocity i = velocity j then drift c i j else 0

structure Atoms (U : Tilt M) where
  z : ℝ → Row
  init : z 0 = seed
  smooth : ∀ i, SmoothCurve fun t => z t i
  flow : ∀ t ∈ Icc 0 L, ∀ i, HasDerivAt (fun v => z v i)
    (Matrix.vecMul (z t) (localDrift (M.rate t)) i) t
  top : ∀ t i, velocity i = 0 → z t i = embedPair (U.p t) i

lemma drift_smooth (M : Model L) (i j : Fin 15) : SmoothCurve fun t => drift (M.rate t) i j := by
  intro k
  have split (y : ℝ → Row) (hy : ∀ j, ContDiff ℝ k (fun t => y t j)) :
      ContDiff ℝ k (fun t => splitChange (-1) (y t) i) := by
    fin_cases i <;> simp [splitChange] <;> fun_prop
  exact split _ (fun i => linked_smooth M.allowed 0 (splitChange 1 (Pi.single j 1)) i k)

lemma atoms_exist (U : Tilt M) : Nonempty (Atoms U) := by
  have sm (i j : Fin 15) : SmoothCurve fun t => localDrift (M.rate t) i j := by
    by_cases e : velocity i = velocity j
    · simpa [localDrift,e] using drift_smooth M i j
    · intro k; simp [localDrift,e]; exact contDiff_const
  obtain ⟨z,iz,sz,dz⟩ := solve_row _ sm seed
  let f := fun t i => if velocity i = 0 then embedPair (U.p t) i else z t i
  refine ⟨⟨f,?_,?_,?_,fun t i hi => ite_eq_left hi⟩⟩
  · ext i
    by_cases hi : velocity i = 0
    · have e := initial_size i
      simp [transientSize,show speeds i = 2 from (sub_eq_zero.mp hi).symm,
        sub_eq_zero] at e
      simp [f,hi,U.init,seed,e]
    · simp [f,hi,iz]
  · intro i k
    by_cases hi : velocity i = 0
    · simp only [f,ite_eq_left hi]
      have p := fun i => U.smooth i k
      fin_cases i <;> simp [embedPair] <;> fun_prop
    · simpa [f,hi] using sz i k
  · intro t ht i
    by_cases hi : velocity i = 0
    · have eq : Matrix.vecMul (f t) (localDrift (M.rate t)) i =
          Matrix.vecMul (embedPair (U.p t)) (drift (M.rate t)) i := by
        unfold Matrix.vecMul dotProduct
        apply Finset.sum_congr rfl
        intro j _
        have e : velocity j ≠ 0 → embedPair (U.p t) j = 0 :=
          fun h => (mul_eq_zero.mp (damp_zero (U.p t) j)).resolve_left h
        by_cases h : velocity j = 0
        · simp [f,localDrift,hi,h]
        · simp [f,localDrift,hi,h,e h]
      have v := incoming_zero (M.rate t) (U.p t) i (sub_eq_zero.mp hi).symm
      rw [incoming,Pi.sub_apply,sub_eq_zero] at v
      rw [eq,v]
      simp only [f,ite_eq_left hi]
      fin_cases i <;> simp [embedPair] <;>
        first | exact U.eqn t ht _ | exact hasDerivAt_const t (0:ℝ)
    · have eq : Matrix.vecMul (f t) (localDrift (M.rate t)) i =
          Matrix.vecMul (z t) (localDrift (M.rate t)) i := by
        unfold Matrix.vecMul dotProduct
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : velocity j = 0
        · simp [f,localDrift,h,Ne.symm hi]
        · simp [f,h]
      rw [eq]
      simpa only [f,ite_eq_right hi] using dz t i

end DiagonalFlow

/- Subtract the diagonal atoms and a correction for every pair of unequal
velocities. Along an i-characteristic the derivative of the correction
cancels the large derivative of the step profile. The remaining equation
admits bounds independent of the width of the transition. -/
section PulseFlow

variable {L s ε : ℝ} {M : Model L} {U : Tilt M}

def jump (A : Atoms U) (k i : Fin 15) (t : ℝ) :=
  A.z t k * drift (M.rate t) k i / ((velocity i-velocity k)*(M.rate t).q)

lemma jump_diff (A : Atoms U) (k i : Fin 15) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ContDiffAt ℝ 1 (jump A k i) t := by
  by_cases e : velocity i = velocity k
  · unfold jump; simp only [e,sub_self,zero_mul,div_zero]; exact contDiffAt_const
  exact (((A.smooth k 1).mul (drift_smooth M k i 1)).contDiffAt).div
    (contDiffAt_const.mul (M.allowed.q_pos.1 1).contDiffAt)
    (mul_ne_zero (sub_ne_zero.mpr e) (M.allowed.q_pos.2 t ht).ne')

def shifted (M : Model L) (t x : ℝ) (i : Fin 15) := x - velocity i * clock M t
def leading (A : Atoms U) (P : StepProfile ε) (t x : ℝ) : Row :=
  fun i => A.z t i * deriv P.F (shifted M t x i)
def jumps (A : Atoms U) (P : StepProfile ε) (t x : ℝ) : Row :=
  fun i => ∑ k, jump A k i t * P.F (shifted M t x k)
def slow (A : Atoms U) (P : StepProfile ε) (t x : ℝ) : Row :=
  fun i => ∑ k, deriv (jump A k i) t * P.F (shifted M t x k)
def rest (A : Atoms U) (P : StepProfile ε) (g : ℝ → ℝ → Row) (t x : ℝ) :=
  g t x - leading A P t x - jumps A P t x

lemma jump_identity (A : Atoms U) (k i : Fin 15) {t : ℝ} (ht : t ∈ Icc 0 L) :
    jump A k i t * ((velocity i-velocity k)*(M.rate t).q) =
    A.z t k * (drift (M.rate t) k i - localDrift (M.rate t) k i) := by
  by_cases e : velocity k = velocity i
  · simp [jump,localDrift,e]
  simp [jump,localDrift,e,mul_ne_zero (sub_ne_zero.mpr (Ne.symm e)) (M.allowed.q_pos.2 t ht).ne']

lemma jumps_flow (A : Atoms U) (P : StepProfile ε) {t : ℝ} (ht : t ∈ Icc 0 L)
    (x : ℝ) (i : Fin 15) :
    HasDerivAt (fun u => jumps A P u (pathX M (velocity i) t x u) i)
      (slow A P t x i + Matrix.vecMul (leading A P t x)
        (drift (M.rate t) - localDrift (M.rate t)) i) t := by
  unfold jumps slow Matrix.vecMul dotProduct
  rw [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  have h : HasDerivAt (fun u => shifted M u (pathX M (velocity i) t x u) k)
      ((velocity i-velocity k)*(M.rate t).q) t := by
    rw [sub_mul]
    exact ((((clock_deriv M t).sub_const (clock M t)).const_mul (velocity i)).const_add x).fun_sub
      ((clock_deriv M t).const_mul (velocity k))
  have d := ((jump_diff A k i ht).differentiableAt one_ne_zero).hasDerivAt
  have e := d.fun_mul (((P.smooth.diff _).hasDerivAt).comp t h)
  simp only [Function.comp_def,show pathX M (velocity i) t x t = x by simp [pathX]] at e
  convert e using 1
  simp only [leading,Matrix.sub_apply]
  linear_combination -(deriv P.F (shifted M t x k)) * jump_identity A k i ht

lemma leading_flow (A : Atoms U) (P : StepProfile ε) {t : ℝ} (ht : t ∈ Icc 0 L)
    (x : ℝ) (i : Fin 15) :
    HasDerivAt (fun u => leading A P u (pathX M (velocity i) t x u) i)
      (Matrix.vecMul (leading A P t x) (localDrift (M.rate t)) i) t := by
  have e (u) : shifted M u (pathX M (velocity i) t x u) i = shifted M t x i := by
    unfold shifted pathX; ring
  have v : Matrix.vecMul (leading A P t x) (localDrift (M.rate t)) i =
      Matrix.vecMul (A.z t) (localDrift (M.rate t)) i * deriv P.F (shifted M t x i) := by
    unfold Matrix.vecMul dotProduct
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : velocity j = velocity i
    · simp [leading,localDrift,shifted,h]; ring
    · simp [localDrift,h]
  rw [v]
  simp only [leading,e]
  exact (A.flow t ht i).mul_const _

lemma rest_flow (A : Atoms U) (P : StepProfile ε) {f : ℝ → ℝ} {g : ℝ → ℝ → Row}
    (w : Wave M s f g) (hs : s ≤ L) {t : ℝ} (ht : t ∈ Icc 0 s) (x : ℝ) (i : Fin 15) :
    HasDerivAt (fun u => rest A P g u (pathX M (velocity i) t x u) i)
      (Matrix.vecMul (rest A P g t x + jumps A P t x) (drift (M.rate t)) i -
        slow A P t x i) t := by
  have it := Icc_subset_Icc_right hs ht
  have d := ((w.flow t ht x i).fun_sub (leading_flow A P it x i)).fun_sub (jumps_flow A P it x i)
  convert d using 1 <;> try rfl
  simp only [rest,sub_add_cancel,Matrix.sub_vecMul,Matrix.vecMul_sub,Pi.sub_apply]
  ring

end PulseFlow

section WedgeEstimate

variable {L s : ℝ} {M : Model L}

lemma scalar_travel {a b : ℝ} {f B : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ u v, HasDerivAt f u t ∧ HasDerivAt B v t ∧ |u| ≤ v) :
    |f b| ≤ |f a| + (B b-B a) := by
  have aux (r : ℝ) (hr : |r| ≤ 1) : r*f b ≤ |f a|+(B b-B a) := by
    have d (t : ℝ) (ht : t ∈ Icc a b) : ∃ v, HasDerivAt (fun t => B t-r*f t) v t ∧ 0 ≤ v := by
      obtain ⟨u,v,h,k,e⟩ := hd t ht
      exact ⟨_,k.fun_sub (h.const_mul r),sub_nonneg.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans e))⟩
    have m : MonotoneOn (fun t => B t-r*f t) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro t ht; obtain ⟨_,h,_⟩ := d t ht; exact h.continuousAt.continuousWithinAt
      · intro t ht; obtain ⟨_,h,_⟩ := d t (interior_subset ht)
        exact h.differentiableAt.differentiableWithinAt
      · intro t ht; obtain ⟨_,h,e⟩ := d t (interior_subset ht); rwa [h.deriv]
    have q := m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have p : r*f a ≤ |f a| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hr
    linarith
  rw [abs_le]
  constructor
  · linarith [aux (-1) (by simp)]
  · simpa using aux 1 (by simp)

lemma scalar_back {a b : ℝ} {f B : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, ∃ u v, HasDerivAt f u t ∧ HasDerivAt B v t ∧ |u| ≤ -v) :
    |f a| ≤ |f b| + (B a-B b) := by
  have e := scalar_travel (f := fun t => f (-t)) (B := fun t => B (-t))
    (neg_le_neg hab) (by
      intro t ht
      obtain ⟨u,v,h,k,d⟩ := hd (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
      exact ⟨_,_,h.comp t (hasDerivAt_id' t).neg,k.comp t (hasDerivAt_id' t).neg,
        by simpa using d⟩)
  simpa using e

def wedge (M : Model L) (s R : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 s ∧ -2*clock M s-1+2*clock M p.1 ≤ p.2 ∧ p.2 ≤ R}

variable {R t x : ℝ}

lemma clock_nonneg (M : Model L) {t : ℝ} (ht : t ∈ Icc 0 L) : 0 ≤ clock M t :=
  (clock_zero M).symm.le.trans ((clock_mono M le_rfl).monotoneOn
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1)

lemma wedge_compact (M : Model L) (hs : s ≤ L) (R : ℝ) : IsCompact (wedge M s R) := by
  have sub : wedge M s R ⊆ Icc 0 s ×ˢ Icc (-2*clock M s-1) R := by
    rintro ⟨t,x⟩ ⟨ht,hx,hr⟩
    exact ⟨ht,(le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (clock_nonneg M (Icc_subset_Icc_right hs ht)))).trans hx,hr⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (continuous_const.add (continuous_const.mul
      ((clock_cont M).comp continuous_fst))) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const))

lemma path_mem (hs : s ≤ L) (h : (t,x) ∈ wedge M s R) {u b : ℝ} (hu : u ∈ Icc 0 t)
    (hb : b ∈ Icc (0:ℝ) 2) : (u,pathX M b t x u) ∈ wedge M s R := by
  have it : t ∈ Icc 0 s := h.1
  have iu : u ∈ Icc 0 s := ⟨hu.1,hu.2.trans it.2⟩
  have e := sub_nonpos.mpr ((clock_mono M hs).monotoneOn iu it hu.2)
  refine ⟨iu,?_,?_⟩
  · have l : -2*clock M s-1+2*clock M t ≤ x := h.2.1
    change _ ≤ x+b*(clock M u-clock M t)
    linarith [mul_le_mul_of_nonpos_right hb.2 e]
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb.1 e)).trans h.2.2

lemma velocity_bd (i : Fin 15) : velocity i ∈ Icc (0:ℝ) 2 := by
  have p := speeds_range i
  exact ⟨sub_nonneg.mpr p.2,sub_le_self _ p.1⟩

lemma max_ratio {ι : Type} [Fintype ι] [Nonempty ι] {X : Type} [TopologicalSpace X]
    {D : Set X} (hc : IsCompact D) (hn : D.Nonempty) (f : X → ι → ℝ) (w : X → ℝ)
    (cf : ∀ i, ContinuousOn (fun x => f x i) D) (cw : ContinuousOn w D)
    (pw : ∀ x ∈ D, 0 < w x) :
    ∃ x ∈ D, ∃ i, ∃ N : ℝ, 0 ≤ N ∧ |f x i| = N*w x ∧ ∀ y ∈ D, ∀ j, |f y j| ≤ N*w y := by
  let g := fun i y => |f y i|/w y
  choose p hp mp using fun i => hc.exists_isMaxOn hn
    (show ContinuousOn (g i) D from (cf i).abs.div cw (fun y hy => (pw y hy).ne'))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => g i (p i)) Finset.univ_nonempty
  refine ⟨p i,hp i,i,g i (p i),div_nonneg (abs_nonneg _) (pw _ (hp _)).le,
    (div_mul_cancel₀ _ (pw _ (hp _)).ne').symm,fun y hy j => ?_⟩
  exact (div_le_iff₀ (pw y hy)).mp ((mp j hy).trans (hi j (Finset.mem_univ _)))

lemma wedge_control {g : ℝ → ℝ → Row} {C B : ℝ} (hs : s ≤ L) (pc : 0 ≤ C)
    (pb : 0 ≤ B) (cg : ∀ i, ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2 i) (wedge M s R))
    (init : ∀ x, (0,x) ∈ wedge M s R → ∀ i, |g 0 x i| ≤ B)
    (flow : ∀ t x, (t,x) ∈ wedge M s R → ∀ i, (∀ j, |g t x j| ≤ |g t x i|) →
      ∃ v, HasDerivAt (fun u => g u (pathX M (velocity i) t x u) i) v t ∧
        |v| ≤ C*|g t x i| + B)
    (h : (t,x) ∈ wedge M s R) (j : Fin 15) :
    |g t x j| ≤ B*Real.exp ((C+1)*s) := by
  obtain ⟨⟨a,y⟩,ha,i,N,pn,eq,bd⟩ := max_ratio (wedge_compact M hs R) ⟨_,h⟩
    (fun p => g p.1 p.2) (fun p => Real.exp ((C+1)*p.1)) cg
    (by fun_prop) (fun _ _ => Real.exp_pos _)
  have it : t ∈ Icc 0 s := h.1
  have ia : a ∈ Icc 0 s := ha.1
  have nb : N ≤ B := by
    change |g a y i| = N*Real.exp ((C+1)*a) at eq
    rcases eq_or_lt_of_le ia.1 with rfl|pa
    · simpa [eq] using init y ha i
    obtain ⟨v,hd,hv⟩ := flow a y ha i (fun k => (bd _ ha k).trans eq.ge)
    have j := weighted_boundary (C := C+1) pa hd (by
      intro u hu
      have d := bd _ (path_mem hs ha (Ioo_subset_Icc_self hu) (velocity_bd i)) i
      simp only [pathX,sub_self,mul_zero,add_zero,eq,neg_mul,Real.exp_neg]
      rw [mul_comm N,inv_mul_cancel_left₀ (Real.exp_ne_zero _),
        inv_mul_le_iff₀ (Real.exp_pos _),mul_comm _ N]
      exact d)
    simp only [pathX,sub_self,mul_zero,add_zero] at j
    have u : N ≤ |g a y i| := (le_mul_of_one_le_right pn
      (Real.one_le_exp (by positivity))).trans eq.ge
    linarith
  exact (bd _ h j).trans (mul_le_mul nb (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left it.2 (by positivity))) (Real.exp_pos _).le pb)

end WedgeEstimate

section UniformEstimate

variable {L s ε : ℝ} {M : Model L} {U : Tilt M} {f : ℝ → ℝ} {g : ℝ → ℝ → Row}

lemma sum_abs_major {ι : Type} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, |f i| ≤ g i) :
    |∑ i, f i| ≤ ∑ i, g i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => h i))

lemma drift_major {c : Rates} {K D : ℝ} (p : Row) (i : Fin 15)
    (hc : ∑ k, |drift c k i| ≤ K) (hd : ∀ k, |p k| ≤ D) :
    |Matrix.vecMul p (drift c) i| ≤ K*D := by
  have d := (abs_nonneg _).trans (hd 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc d)
  rw [Finset.sum_mul]
  exact sum_abs_major (fun k => p k * drift c k i) (fun k => |drift c k i| * D) fun k => by
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)

lemma uniform_family {ι : Type} [Fintype ι] {D : Set ℝ} (h : IsCompact D)
    (f : ι → ℝ → ℝ) (hf : ∀ i, ContinuousOn (f i) D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ D, ∀ i, |f i t| ≤ K := by
  have c : ContinuousOn (fun t i => f i t) D := continuousOn_pi.mpr hf
  obtain ⟨K,b⟩ := h.exists_bound_of_continuousOn c
  exact ⟨max 1 K,le_max_left _ _,fun t ht i => (norm_le_pi_norm (fun i => f i t) i).trans
    ((b t ht).trans (le_max_right _ _))⟩

structure Control (A : Atoms U) (K : ℝ) : Prop where
  one : 1 ≤ K
  seed_bd : ∀ i, |seed i| ≤ K
  matrix : ∀ t ∈ Icc 0 L, ∀ i, ∑ k, |drift (M.rate t) k i| ≤ K
  sumJ : ∀ t ∈ Icc 0 L, ∀ i, ∑ k, |jump A k i t| ≤ K
  sumD : ∀ t ∈ Icc 0 L, ∀ i, ∑ k, |deriv (jump A k i) t| ≤ K
  lower : ∀ t ∈ Icc 0 L, 1 ≤ K*(M.rate t).q

lemma control_exists (A : Atoms U) : ∃ K, Control A K := by
  obtain ⟨C,hc⟩ := drift_bound M L
  obtain ⟨D,_,hd⟩ := uniform_family (isCompact_Icc (a := 0) (b := L))
    (fun i t => ∑ k, |jump A k i t|) (fun i => continuousOn_finsetSum _ fun k _ =>
      ContinuousOn.abs (fun _ ht => (jump_diff A k i ht).continuousAt.continuousWithinAt))
  obtain ⟨E,_,he⟩ := uniform_family (isCompact_Icc (a := 0) (b := L))
    (fun i t => ∑ k, |deriv (jump A k i) t|) (fun i => continuousOn_finsetSum _ fun k _ =>
      ContinuousOn.abs (fun _ ht => ((jump_diff A k i ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt))
  obtain ⟨F,hf⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 L) ((M.allowed.q_pos.1 0).continuous.continuousOn.inv₀
      (fun t ht => (M.allowed.q_pos.2 t ht).ne'))
  refine ⟨max 1 (max ‖seed‖ (max C (max D (max E F)))),le_max_left _ _,?_,?_,?_,?_,?_⟩
  · exact fun i => (norm_le_pi_norm seed i).trans (by simp)
  · exact fun t ht i => (hc t ht i).le.trans (by simp)
  · exact fun t ht i => (le_abs_self _).trans ((hd t ht i).trans (by simp))
  · exact fun t ht i => (le_abs_self _).trans ((he t ht i).trans (by simp))
  · intro t ht
    rw [← div_le_iff₀ (M.allowed.q_pos.2 t ht),one_div]
    exact (le_abs_self _).trans ((hf t ht).trans (by simp))

variable {K R : ℝ} {A : Atoms U} {P : StepProfile ε}

lemma Control.pos (h : Control A K) : 0 < K := zero_lt_one.trans_le h.one
lemma Control.bound_jump (h : Control A K) (P : StepProfile ε) {t : ℝ} (ht : t ∈ Icc 0 L)
    (x : ℝ) (i : Fin 15) : |jumps A P t x i| ≤ K :=
  (sum_abs_major _ _ (fun k => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (P.bd _))).trans (h.sumJ t ht i)

lemma Control.bound_slow (h : Control A K) (P : StepProfile ε) {t : ℝ} (ht : t ∈ Icc 0 L)
    (x : ℝ) (i : Fin 15) : |slow A P t x i| ≤ K :=
  (sum_abs_major _ _ (fun k => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (P.bd _))).trans (h.sumD t ht i)

lemma rest_cont (A : Atoms U) (P : StepProfile ε) (w : Wave M s f g)
    (hs : s ≤ L) (i : Fin 15) :
    ContinuousOn (fun p : ℝ × ℝ => rest A P g p.1 p.2 i) (wedge M s R) := by
  have c (k : Fin 15) : Continuous (fun p : ℝ × ℝ => shifted M p.1 p.2 k) :=
    continuous_snd.sub (continuous_const.mul ((clock_cont M).comp continuous_fst))
  apply ContinuousOn.sub
  · exact ((w.cont i).sub (((A.smooth i 0).continuous.comp continuous_fst).mul
      ((P.smooth.next 0).continuous.comp (c i)))).continuousOn
  · refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_
      ((P.smooth 0).continuous.comp (c k)).continuousOn
    intro p hp
    exact ((jump_diff A k i (Icc_subset_Icc_right hs hp.1)).continuousAt.comp
      continuousAt_fst).continuousWithinAt

def restSize (K s : ℝ) := (K*K+2*K)*Real.exp ((K+1)*s)

lemma Control.rest_bound (h : Control A K) (w : Wave M s f g) (hs : s ≤ L)
    (he : ε ≤ 1)
    (ap : ∀ x ∈ Icc (-2*clock M s-1) R, |f x-deriv P.F x| ≤ ε)
    {t x : ℝ} (hx : (t,x) ∈ wedge M s R) (i : Fin 15) :
    |rest A P g t x i| ≤ restSize K s := by
  have pk := h.pos
  refine wedge_control hs pk.le (by positivity : 0 ≤ K*K+2*K) (rest_cont A P w hs) ?_ ?_ hx i
  · intro y hy j
    have lo : -2*clock M s-1+2*clock M 0 ≤ y := hy.2.1
    rw [clock_zero,mul_zero,add_zero] at lo
    have a := (ap y ⟨lo,hy.2.2⟩).trans he
    have l := mul_le_mul a (h.seed_bd j) (abs_nonneg _) zero_le_one
    rw [← abs_mul,one_mul] at l
    have b := h.bound_jump P (Icc_subset_Icc_right hs hy.1) y j
    simp only [rest,Pi.sub_apply,leading,A.init,w.init,shifted,clock_zero,mul_zero,sub_zero]
    rw [mul_comm (seed j),← sub_mul]
    exact (abs_sub _ _).trans (by nlinarith)
  · intro a y hy j mx
    have it := Icc_subset_Icc_right hs hy.1
    refine ⟨_,rest_flow A P w hs hy.1 y j,(abs_sub _ _).trans ?_⟩
    have d := drift_major (rest A P g a y + jumps A P a y) j (h.matrix a it j)
      (fun k => (abs_add_le _ _).trans (add_le_add (mx k) (h.bound_jump P it y k)))
    exact (add_le_add d (h.bound_slow P it y j)).trans (by linarith)

end UniformEstimate

section TriangleEntry

variable {L s ε t x b : ℝ} {M : Model L} {U : Tilt M} {f : ℝ → ℝ} {g : ℝ → ℝ → Row}
  {K : ℝ} {A : Atoms U} {P : StepProfile ε}

def triangle (M : Model L) (b s : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc b s ∧ 0 ≤ p.2 ∧ p.2 ≤ clock M p.1 - clock M b}

lemma triangle_compact (M : Model L) (hs : s ≤ L) (hb : 0 ≤ b) :
    IsCompact (triangle M b s) := by
  have sub : triangle M b s ⊆ Icc b s ×ˢ Icc 0 (clock M s-clock M b) := by
    rintro ⟨t,x⟩ ⟨ht,hx,hr⟩
    exact ⟨ht,hx,hr.trans (sub_le_sub ((clock_mono M hs).monotoneOn
      ⟨hb.trans ht.1,ht.2⟩ (right_mem_Icc.mpr ((hb.trans ht.1).trans ht.2)) ht.2) le_rfl)⟩
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ sub
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (((clock_cont M).comp continuous_fst).sub continuous_const)))

def entry (U : Tilt M) (t : ℝ) (i : Fin 15) :=
  Matrix.vecMul (embedPair (U.p t)) (drift (M.rate t)) i /
    (velocity i * (M.rate t).q)

lemma one_speed {i : Fin 15} (h : velocity i ≠ 0) : 1 ≤ velocity i := by
  fin_cases i <;> norm_num [velocity,speeds] at *

lemma step_zone (P : StepProfile ε) (h : x ≤ -ε) (ht : t ∈ Icc 0 L) (i : Fin 15) :
    P.F (shifted M t x i) = 0 ∧ deriv P.F (shifted M t x i) = 0 :=
  P.low _ ((sub_le_self _ (mul_nonneg (velocity_bd i).1 (clock_nonneg M ht))).trans h)

lemma initial_zone (A : Atoms U) (P : StepProfile ε) (g : ℝ → ℝ → Row)
    (h : x ≤ -ε) (ht : t ∈ Icc 0 L) (i : Fin 15) : rest A P g t x i = g t x i := by
  simp [rest,leading,jumps, (step_zone P h ht i).2]
  exact Finset.sum_eq_zero fun j _ => by rw [(step_zone P h ht j).1,mul_zero]

lemma positive_shift (P : StepProfile ε) (hb : 0 ≤ b) (hs : s ≤ L) (he : ε ≤ clock M b)
    (ht : t ∈ Icc b s) (hx : x ≤ clock M t - clock M b) {i : Fin 15} (hi : velocity i ≠ 0) :
    P.F (shifted M t x i) = 0 ∧ deriv P.F (shifted M t x i) = 0 := by
  have u := clock_nonneg M (show t ∈ Icc 0 L from ⟨hb.trans ht.1,ht.2.trans hs⟩)
  apply P.low
  unfold shifted
  linarith [le_mul_of_one_le_left u (one_speed hi)]

lemma entry_formula (A : Atoms U) (P : StepProfile ε) (hb : 0 ≤ b) (hs : s ≤ L)
    (he : ε ≤ clock M b) (ht : t ∈ Icc b s) (i : Fin 15) :
    jumps A P t 0 i = entry U t i := by
  have z : 0 ≤ clock M t - clock M b := sub_nonneg.mpr
    ((clock_mono M hs).monotoneOn ⟨hb,ht.1.trans ht.2⟩ ⟨hb.trans ht.1,ht.2⟩ ht.1)
  unfold jumps entry Matrix.vecMul dotProduct
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  by_cases v : velocity k = 0
  · rw [jump,A.top _ _ v,show shifted M t 0 k = 0 by simp [shifted,v],(P.high _ le_rfl).1]
    simp [v]
  have e := (mul_eq_zero.mp (damp_zero (U.p t) k)).resolve_left v
  rw [(positive_shift P hb hs he ht z v).1,e]
  simp

structure Shot (M : Model L) (s : ℝ) (P : StepProfile ε)
    (f : ℝ → ℝ) (g : ℝ → ℝ → Row) : Prop extends Wave M s f g where
  approx : ∀ x ∈ Icc (-2*clock M s-1) (clock M s), |f x-deriv P.F x| ≤ ε

lemma Control.raw_low (h : Control A K) (w : Shot M s P f g) (hs : s ≤ L) (pe : 0 < ε)
    (hx : (t,x) ∈ wedge M s (-ε)) (i : Fin 15) :
    |g t x i| ≤ ε*K*Real.exp ((K+1)*s) := by
  have pk := h.pos
  refine wedge_control hs pk.le (mul_nonneg pe.le pk.le)
    (fun j => (w.cont j).continuousOn) ?_ ?_ hx i
  · intro y hy j
    have lo : -2*clock M s-1+2*clock M 0 ≤ y := hy.2.1
    rw [clock_zero,mul_zero,add_zero] at lo
    have yε : y ≤ -ε := hy.2.2
    have ps := clock_nonneg M (show s ∈ Icc 0 L from ⟨hy.1.2,hs⟩)
    have d := w.approx y ⟨lo,by linarith⟩
    rw [(P.low y yε).2,sub_zero] at d
    rw [w.init,abs_mul]
    exact mul_le_mul d (h.seed_bd j) (abs_nonneg _) pe.le
  · intro a y hy j mx
    exact ⟨_,w.flow a hy.1 y j,(drift_major _ _ (h.matrix a (Icc_subset_Icc_right hs hy.1) j)
      mx).trans (le_add_of_nonneg_right (by positivity))⟩

lemma sector_wedge (hs : s ≤ L) (ht : t ∈ Icc 0 s) (lo : -1 ≤ x) (hi : x ≤ clock M t) :
    (t,x) ∈ wedge M s (clock M s) := by
  have a := (clock_mono M hs).monotoneOn ht (right_mem_Icc.mpr (ht.1.trans ht.2)) ht.2
  exact ⟨ht,by dsimp; linarith,hi.trans a⟩

lemma path_deriv (M : Model L) (v t x u : ℝ) :
    HasDerivAt (pathX M v t x) (v*(M.rate u).q) u :=
  (((clock_deriv M u).sub_const _).const_mul _).const_add _

lemma path_chain (M : Model L) (v t x u : ℝ) :
    pathX M v u (pathX M v t x u) = pathX M v t x := by
  ext; unfold pathX; ring

lemma path_base (M : Model L) (v t x : ℝ) : pathX M v t x t = x := by simp [pathX]

lemma path_start (hs : s ≤ L) (ht : t ∈ Icc 0 s) {v : ℝ} (_hv : 1 ≤ v)
    (hx : 0 ≤ x) (hx' : x ≤ v*clock M t) :
    ∃ a ∈ Icc 0 t, pathX M v t 0 a = -x := by
  have _ := hs
  have c : Continuous (pathX M v t 0) := continuous_iff_continuousAt.mpr
    (fun u => (path_deriv M v t 0 u).continuousAt)
  apply intermediate_value_Icc ht.1 c.continuousOn
  simp [pathX,clock_zero]
  constructor <;> linarith

def pathSize (K s : ℝ) := K*(restSize K s+K)+K
def entrySize (K s : ℝ) := K*Real.exp ((K+1)*s)+pathSize K s*K

lemma Control.entry_bound (h : Control A K) (w : Shot M s P f g)
    (hs : s ≤ L) (hb : 0 ≤ b) (ht : t ∈ Icc b s)
    (pe : 0 < ε) (he : ε ≤ 1) (hbε : ε ≤ clock M b)
    (i : Fin 15) (hi : velocity i ≠ 0) :
    |g t 0 i-entry U t i| ≤ ε * entrySize K s := by
  have pk := h.pos
  have pd : 0 ≤ pathSize K s := by unfold pathSize restSize; positivity
  have it : t ∈ Icc 0 s := ⟨hb.trans ht.1,ht.2⟩
  have bt := (clock_mono M hs).monotoneOn ⟨hb,ht.1.trans ht.2⟩ it ht.1
  have hq := clock_nonneg M (Icc_subset_Icc_right hs it)
  have hv := one_speed hi
  obtain ⟨a,ia,ea⟩ := path_start (M := M) hs it hv pe.le
    (hbε.trans (bt.trans (le_mul_of_one_le_left hq hv)))
  let y := pathX M (velocity i) t 0
  have yt : y t = 0 := path_base _ _ _ _
  have ya : y a = -ε := ea
  have reg (u : ℝ) (iu : u ∈ Icc a t) :
      (u,y u) ∈ wedge M s (clock M s) ∧ u ∈ Icc 0 L := by
    have mu := path_mem hs (sector_wedge hs it (by norm_num : (-1:ℝ) ≤ 0) hq)
      (show u ∈ Icc 0 t from ⟨ia.1.trans iu.1,iu.2⟩) (velocity_bd i)
    exact ⟨mu,Icc_subset_Icc_right hs mu.1⟩
  have start : |rest A P g a (y a) i| ≤ ε*K*Real.exp ((K+1)*s) := by
    obtain ⟨u,v⟩ := reg a (left_mem_Icc.mpr ia.2)
    rw [initial_zone _ _ _ ya.le v]
    exact h.raw_low w hs pe ⟨u.1,u.2.1,ya.le⟩ i
  have z := scalar_travel (f := fun u => rest A P g u (y u) i)
    (B := fun u => pathSize K s * K * y u) ia.2 (by
      intro u iu
      obtain ⟨hu,lu⟩ := reg u iu
      have d := rest_flow A P w.toWave hs hu.1 (y u) i
      rw [show pathX M (velocity i) u (y u) = y from path_chain M _ _ _ _] at d
      refine ⟨_,_,d,(path_deriv M (velocity i) t 0 u).const_mul _, (abs_sub _ _).trans ?_⟩
      have r := drift_major (rest A P g u (y u) + jumps A P u (y u)) i (h.matrix u lu i)
        (fun j => (abs_add_le _ _).trans (add_le_add (h.rest_bound w.toWave hs he w.approx hu j)
          (h.bound_jump P lu _ j)))
      apply (add_le_add r (h.bound_slow P lu _ i)).trans
      rw [mul_assoc]
      exact le_mul_of_one_le_right pd ((h.lower u lu).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (M.allowed.q_pos.2 u lu).le hv) pk.le)))
  have l : leading A P t 0 i = 0 := by
    rw [leading,(positive_shift P hb hs hbε ht (sub_nonneg.mpr bt) hi).2,mul_zero]
  have fin := z.trans (add_le_add_left start _)
  rw [yt,ya,rest,Pi.sub_apply,Pi.sub_apply,l,sub_zero,entry_formula A P hb hs hbε ht] at fin
  unfold entrySize
  linarith

lemma Control.triangle_bound (h : Control A K) (w : Shot M s P f g) (hs : s ≤ L)
    (hb : 0 ≤ b) (he : ε ≤ 1) (hbε : ε ≤ clock M b)
    (hx : (t,x) ∈ triangle M b s) (i : Fin 15) :
    |g t x i| ≤ restSize K s + K := by
  have ht : t ∈ Icc b s := hx.1
  have it : t ∈ Icc 0 s := ⟨hb.trans ht.1,ht.2⟩
  have l : leading A P t x i = 0 := by
    unfold leading
    apply mul_eq_zero_of_right
    by_cases e : velocity i = 0
    · rw [shifted,e,zero_mul,sub_zero]
      exact (P.high _ hx.2.1).2
    exact (positive_shift P hb hs hbε ht hx.2.2 e).2
  have j : x ≤ clock M t := le_trans hx.2.2 (sub_le_self _
    (clock_nonneg M ⟨hb,(ht.1.trans ht.2).trans hs⟩))
  have a := h.rest_bound w.toWave hs he w.approx
    (sector_wedge hs it ((by norm_num : (-1:ℝ) ≤ 0).trans hx.2.1) j) i
  have d := (abs_add_le _ _).trans (add_le_add a (h.bound_jump P (Icc_subset_Icc_right hs it) x i))
  simpa only [rest,Pi.sub_apply,l,sub_zero,sub_add_cancel] using d

end TriangleEntry

section SignCoordinates

def oddTests : Fin 6 → Row := ![sign2,shared1,mean1,sign1,mean0,sign0]
def oddVelocity : Fin 6 → ℝ := ![0,1,1,1,2,2]
def moment6 (y : Row) (j : Fin 6) := dotProduct y (oddTests j)


lemma indexed (p : Row) :
    moment6 p = ![p 0-p 2,p 3+p 4+p 5-p 6-p 7-p 8,p 3-p 5+p 6-p 8,
      p 3-p 4+p 5-p 6+p 7-p 8,p 9+p 10/2-p 13/2-p 14,p 9-p 10/2+p 13/2-p 14] := by
  ext i
  fin_cases i <;> simp [moment6,oddTests,sign2,shared1,mean1,sign1,mean0,sign0,
    dotProduct,Fin.sum_univ_succ] <;> ring

lemma original_form (z : Row) :
    original z sign2 = moment6 z 0 ∧
    original z shared1 = moment6 z 1-2*moment6 z 0 ∧
    original z mean1 = moment6 z 2-2*moment6 z 0 ∧
    original z sign1 = moment6 z 3-2*moment6 z 0 ∧
    original z mean0 = moment6 z 4-(moment6 z 1+moment6 z 2)/2+moment6 z 0 := by
  rw [indexed]
  simp [original,sign2,shared1,mean1,sign1,mean0,splitChange,dotProduct,Fin.sum_univ_succ]
  all_goals repeat' first | constructor | ring1

lemma odd_support (j : Fin 6) (i : Fin 15) (h : velocity i ≠ oddVelocity j) :
    oddTests j i = 0 := by
  fin_cases j <;> fin_cases i <;> norm_num [oddTests,sign2,shared1,mean1,sign1,mean0,
    sign0,velocity,oddVelocity,speeds] at *

lemma odd_unit (j : Fin 6) (i : Fin 15) : |oddTests j i| ≤ 1 := by
  fin_cases j <;> fin_cases i <;> norm_num [oddTests,sign2,shared1,mean1,sign1,mean0,sign0]

lemma odd_bound {p : Row} (j : Fin 6) {D : ℝ} (d : 0 ≤ D)
    (h : ∀ i, velocity i = oddVelocity j → |p i| ≤ D) :
    |moment6 p j| ≤ 15*D := by
  have aux : |moment6 p j| ≤ ∑ _i : Fin 15, D := by
    refine sum_abs_major (fun i => p i * oddTests j i) _ (fun i => ?_)
    by_cases e : velocity i = oddVelocity j
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (odd_unit j i)).trans (h i e)
    · simpa [odd_support j i e] using d
  simpa using aux

lemma moment6_add (p q : Row) (j : Fin 6) :
    moment6 (p+q) j = moment6 p j + moment6 q j := add_dotProduct _ _ _
lemma moment6_sub (p q : Row) (j : Fin 6) :
    moment6 (p-q) j = moment6 p j - moment6 q j := sub_dotProduct _ _ _

variable {L s ε t x b : ℝ} {M : Model L} {U : Tilt M} {f : ℝ → ℝ} {g : ℝ → ℝ → Row}
  {K : ℝ} {A : Atoms U} {P : StepProfile ε}

lemma leading_cancel (A : Atoms U) (P : StepProfile ε) (hs : s ∈ Icc 0 L) (he : ε ≤ clock M s)
    (hp : U.p s 0 = U.p s 2) (hx : x ≤ 0) (j : Fin 6) : moment6 (leading A P s x) j = 0 := by
  have eq : leading A P s x = deriv P.F x • embedPair (U.p s) := by
    ext i
    by_cases e : velocity i = 0
    · simp [leading,shifted,A.top _ _ e,e,mul_comm]
    have d := positive_shift P hs.1 hs.2 he (show s ∈ Icc s s from ⟨le_rfl,le_rfl⟩)
      (show x ≤ clock M s-clock M s by simpa using hx) e
    simp [leading,d.2,(mul_eq_zero.mp (damp_zero (U.p s) i)).resolve_left e]
  rw [eq,indexed]
  fin_cases j <;> simp [embedPair,hp]

end SignCoordinates

section FrontTests

variable {L s ε t x b : ℝ} {M : Model L} {U : Tilt M} {f : ℝ → ℝ} {g : ℝ → ℝ → Row}
  {K : ℝ} {A : Atoms U} {P : StepProfile ε}

def outTest : Fin 2 → Row := ![sign2,mean1]
def flux (c : Rates) (z : Row) : Fin 2 → ℝ := ![fluxA c z,fluxB c z]

lemma out_size (z : Row) {D : ℝ} (h : ∀ j, |moment6 z j| ≤ D) (i : Fin 2) :
    |original z (outTest i)| ≤ 3*D := by
  obtain ⟨a,_,b,_⟩ := original_form z
  have f := abs_le.mp (h 0)
  have g := abs_le.mp (h 2)
  fin_cases i <;> simp [outTest,a,b,abs_le] <;> constructor <;> linarith

lemma flux_size (c : Rates) (z : Row) {D : ℝ} (h : ∀ j, |moment6 z j| ≤ D) (i : Fin 2) :
    |flux c z i| ≤ 10*|c.a| *D := by
  obtain ⟨_,a,b,_,e⟩ := original_form z
  have f := abs_le.mp (h 0)
  have g := abs_le.mp (h 1)
  have k := abs_le.mp (h 2)
  have l := abs_le.mp (h 4)
  fin_cases i
  · simp [flux,fluxA,a,b,abs_div,abs_mul]
    have u : |moment6 z 1-2*moment6 z 0+2*(moment6 z 2-2*moment6 z 0)| ≤ 40*D :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    linarith only [mul_le_mul_of_nonneg_left u (abs_nonneg c.a)]
  · simp [flux,fluxB,e,abs_mul]
    have u : 3*|moment6 z 4-(moment6 z 1+moment6 z 2)/2+moment6 z 0| ≤ 10*D := by
      rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 3),abs_le]
      constructor <;> linarith
    linarith only [mul_le_mul_of_nonneg_left u (abs_nonneg c.a)]

lemma Wave.spatial (w : Wave M s f g) (x : ℝ) (i : Fin 2) :
    HasDerivAt (fun u => (M.rate s).q * original (g s u) (outTest i))
      (flux (M.rate s) (g s x) i) x := by
  fin_cases i
  · exact w.edgeA x
  · exact w.edgeB x

def outSize (K s : ℝ) (c : Rates) :=
  |c.q| *(3*(15*(K*Real.exp ((K+1)*s))))+10*|c.a| *(15*(restSize K s+K))

lemma Control.out_bound (h : Control A K) (w : Shot M s P f g)
    (hs : s ∈ Icc 0 L) (hp : U.p s 0 = U.p s 2) (pe : 0 < ε) (he : ε ≤ 1)
    (hsε : ε ≤ clock M s) (i : Fin 2) :
    |(M.rate s).q * original (g s 0) (outTest i)| ≤ ε * outSize K s (M.rate s) := by
  have pk := h.pos
  have it := right_mem_Icc.mpr hs.1
  have bd (x : ℝ) (hx : x ∈ Icc (-ε) 0) (j : Fin 6) :
      |moment6 (g s x) j| ≤ 15*(restSize K s+K) := by
    have u := sector_wedge hs.2 it ((neg_le_neg he).trans hx.1)
      (hx.2.trans (clock_nonneg M hs))
    have mg := odd_bound (p := rest A P g s x + jumps A P s x) j
      (show 0 ≤ restSize K s+K by unfold restSize; positivity) (fun k _ =>
        (abs_add_le _ _).trans (add_le_add (h.rest_bound w.toWave hs.2 he w.approx u k)
          (h.bound_jump P hs x k)))
    rwa [rest,sub_add_cancel,moment6_sub,leading_cancel A P hs hsε hp hx.2,sub_zero] at mg
  let c := 10*|(M.rate s).a| *(15*(restSize K s+K))
  have tr := scalar_travel (f := fun x => (M.rate s).q * original (g s x) (outTest i))
    (B := fun x => c*x) (neg_nonpos.mpr pe.le) (fun x hx =>
      ⟨_,_,w.spatial x i,(hasDerivAt_id' x).const_mul c,by
        rw [mul_one]; exact flux_size _ _ (bd x hx) i⟩)
  have mi : (s,-ε) ∈ wedge M s (-ε) := ⟨it,by dsimp; linarith,le_rfl⟩
  have start := out_size (g s (-ε)) (fun j => odd_bound j (by positivity)
    (fun k _ => h.raw_low w hs.2 pe mi k)) i
  rw [abs_mul (M.rate s).q (original (g s (-ε)) _)] at tr
  unfold outSize
  unfold c at tr
  linarith only [tr,mul_le_mul_of_nonneg_left start (abs_nonneg (M.rate s).q)]

structure FrontTest (U : Tilt M) (b s K δ : ℝ) (g : ℝ → ℝ → Row) : Prop where
  wave : ∃ f, Wave M s f g
  bd : ∀ t x, (t,x) ∈ triangle M b s → ∀ i, |g t x i| ≤ K
  boundary : ∀ t ∈ Icc b s, ∀ i, velocity i ≠ 0 → |g t 0 i - entry U t i| ≤ δ
  out : ∀ i, |(M.rate s).q * original (g s 0) (outTest i)| ≤ δ

lemma front_tests (U : Tilt M) (hs : s ∈ Ioo 0 L) (hp : U.p s 0 = U.p s 2)
    {S : Set ℝ} (sp : Spacings S) (term : ∀ r : ℝ, 0 < r → Terminal (M.rate s) r (M.P r s)) :
    ∃ K, 1 ≤ K ∧ ∀ b ∈ Ioc 0 s, ∀ δ : ℝ, 0 < δ → ∃ g, FrontTest U b s K δ g := by
  obtain ⟨A⟩ := atoms_exist U
  obtain ⟨K,h⟩ := control_exists A
  refine ⟨max 1 (restSize K s+K),le_max_left _ _,fun b hb δ pd => ?_⟩
  let H := max 1 (max (entrySize K s) (outSize K s (M.rate s)))
  have ph : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  have cb : 0 < clock M b := (clock_zero M).symm.trans_lt
    (clock_mono M hs.2.le (left_mem_Icc.mpr hs.1.le) (Ioc_subset_Icc_self hb) hb.1)
  obtain ⟨ε,pe,le⟩ := exists_between (lt_min cb (lt_min zero_lt_one (div_pos pd ph)))
  obtain ⟨bc,he,ed⟩ := (show ε < clock M b ∧ ε < 1 ∧ ε < δ/H by simpa using le)
  obtain ⟨P⟩ := step_exists pe
  obtain ⟨f,g,_,w,ap⟩ := wave_approx hs.2.le sp term (-2*clock M s-1) (clock M s)
    (deriv P.F) (P.smooth.next 0).continuous pe
  have u : Shot M s P f g := ⟨w,ap⟩
  have ds : ∀ z ≤ H, ε*z ≤ δ := fun z hz =>
    (mul_le_mul_of_nonneg_left hz pe.le).trans ((lt_div_iff₀ ph).mp ed).le
  have bs := (clock_mono M hs.2.le).monotoneOn (Ioc_subset_Icc_self hb)
    (right_mem_Icc.mpr hs.1.le) hb.2
  refine ⟨g,⟨f,w⟩,fun t x p i => (h.triangle_bound u hs.2.le hb.1.le he.le bc.le p i).trans
    (le_max_right _ _),fun t ht i hi => ?_,fun i => ?_⟩
  · exact (h.entry_bound u hs.2.le hb.1.le ht pe he.le bc.le i hi).trans (ds _ (by simp [H]))
  · exact (h.out_bound u (Ioo_subset_Icc_self hs) hp pe he.le (bc.le.trans bs) i).trans
      (ds _ (by simp [H]))

end FrontTests

section OddEquations

variable {L s t x : ℝ} {M : Model L} {U : Tilt M} {f : ℝ → ℝ} {g : ℝ → ℝ → Row}

set_option maxHeartbeats 4500000 in
def driftLin (c : Rates) : Row →ₗ[ℝ] Row where
  toFun := transformed c
  map_add' p q := by ext i; fin_cases i <;> simp [transformed,splitChange,linkedQ] <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp [transformed,splitChange,linkedQ] <;> ring

lemma transformed_action (c : Rates) (y : Row) : (drift c).mulVec y = transformed c y := by
  have hy : ∑ j, y j • Pi.single j (1 : ℝ) = y := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  change _ = driftLin c y
  conv_rhs => rw [← hy,map_sum]
  ext i
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.mulVec,dotProduct,drift,Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

def oddDrift (c : Rates) (p : Row) (j : Fin 6) :=
  dotProduct p (transformed c (oddTests j))

lemma Wave.moment (w : Wave M s f g) (ht : t ∈ Icc 0 s) (x : ℝ) (j : Fin 6) :
    HasDerivAt (fun u => moment6 (g u (pathX M (oddVelocity j) t x u)) j)
      (oddDrift (M.rate t) (g t x) j) t := by
  unfold oddDrift
  rw [← transformed_action,Matrix.dotProduct_mulVec]
  unfold moment6 dotProduct
  apply HasDerivAt.fun_sum
  intro i _
  by_cases e : velocity i = oddVelocity j
  · rw [← e]
    exact (w.flow t ht x i).mul_const _
  simp [odd_support j i e]
  exact hasDerivAt_const _ _

def symRates (c : Rates) : Rates := ⟨c.a,c.a,c.m,c.m,0⟩
def unitD : Rates := ⟨0,1,0,0,0⟩
def unitN : Rates := ⟨0,0,0,1,0⟩

def symRows (c : Rates) : Fin 6 → Fin 6 → ℝ :=
  let a := c.a
  let m := c.m
  ![![-(3*a+2*m),a/4,a/2,a/4,0,0],
    ![4*a,-(2*m+3*a),-2*a,0,4*a,0],
    ![4*a,-a,-(2*m+3*a),-a,2*a,2*a],
    ![4*a+8*m,0,-2*a,-(6*m+3*a),0,4*a],
    ![a,0,0,0,-(2*m+3*a/2),-a/2],
    ![a,0,2*m,0,-a/2,-(6*m+3*a/2)]]

set_option maxHeartbeats 3500000 in
lemma drift_difference (c : Rates) (y : Row) :
    transformed c y = transformed (symRates c) y +
      (c.d-c.a) • transformed unitD y + (c.n-c.m) • transformed unitN y := by
  ext i
  fin_cases i <;> simp [symRates,unitD,unitN,transformed,linkedQ,splitChange] <;> ring

set_option maxHeartbeats 4000000 in
lemma sym_rule (c : Rates) (p : Row) (j : Fin 6) :
    oddDrift (symRates c) p j = dotProduct (symRows c j) (moment6 p) := by
  rw [indexed]
  fin_cases j <;> simp [oddDrift,symRates,symRows,transformed,linkedQ,splitChange,
    oddTests,sign2,shared1,mean1,sign1,mean0,sign0,dotProduct,Fin.sum_univ_succ] <;> ring

lemma odd_rule (c : Rates) (p : Row) (j : Fin 6) :
    oddDrift c p j = dotProduct (symRows c j) (moment6 p) +
      (c.d-c.a)*oddDrift unitD p j + (c.n-c.m)*oddDrift unitN p j := by
  rw [← sym_rule]
  unfold oddDrift
  rw [drift_difference c,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul]
  rfl

def midIdx (i : Fin 3) : Fin 6 := ![1,2,3] i

def tripleRows (c : Rates) (i k : Fin 3) := symRows c (midIdx i) (midIdx k)
def midAct (c : Rates) (v : Triple) (i : Fin 3) := dotProduct (tripleRows c i) v
def center6 (z : Fin 6 → ℝ) : Triple := fun i => z (midIdx i)

lemma off_rule (c : Rates) (z : Fin 6 → ℝ) (i : Fin 3) :
    dotProduct (symRows c (midIdx i)) z = midAct c (center6 z) i +
      symRows c (midIdx i) 0*z 0 + symRows c (midIdx i) 4*z 4 + symRows c (midIdx i) 5*z 5 := by
  simp [midAct,tripleRows,center6,midIdx,dotProduct,Fin.sum_univ_succ]
  ring

def midFeed (c : Rates) (p : Triple) : Triple :=
  let a := 4*(p 0*c.a-p 2*c.d)
  ![a,a,a+4*(2*p 0*c.m-2*p 2*c.n+p 1*(c.n-c.m))]

lemma feed_calc (c : Rates) (p : Triple) (j : Fin 3) :
    oddDrift c (embedPair p) (midIdx j) = midFeed c p j := by
  rw [oddDrift,embed_dot]
  fin_cases j <;> simp [front,transformed,linkedQ,splitChange,midFeed,midIdx,oddTests,sign1,
    shared1,mean1,dotProduct,Fin.sum_univ_succ] <;> ring

lemma entry_mids (U : Tilt M) (t : ℝ) (j : Fin 3) :
    moment6 (entry U t) (midIdx j) = midFeed (M.rate t) (U.p t) j / (M.rate t).q := by
  rw [← feed_calc,oddDrift,← transformed_action, Matrix.dotProduct_mulVec]
  unfold entry moment6 dotProduct
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : velocity k = oddVelocity (midIdx j)
  · have d : velocity k = 1 := by rw [e]; fin_cases j <;> simp [midIdx,oddVelocity]
    simp only [d,one_mul,div_mul_eq_mul_div]
  · simp [odd_support _ _ e]

end OddEquations

section EstimatesSetup

variable {L s t x : ℝ} {M : Model L} {U : Tilt M} {f : ℝ → ℝ} {g : ℝ → ℝ → Row}

def delta3 (U : Tilt M) (t : ℝ) := ‖defect U t 0‖
def bias (U : Tilt M) (t : ℝ) := U.p t 0-U.p t 2

lemma deltas (U : Tilt M) (t : ℝ) :
    |(M.rate t).d-(M.rate t).a| ≤ delta3 U t ∧ |(M.rate t).n-(M.rate t).m| ≤ delta3 U t ∧
    |bias U t| ≤ delta3 U t := by
  have b (i : Fin 3) : |defect U t 0 i| ≤ delta3 U t := norm_le_pi_norm (defect U t 0) i
  rw [abs_sub_comm,abs_sub_comm (M.rate t).n]
  exact ⟨by simpa [defect] using b 0,by simpa [defect] using b 1,by simpa [defect,bias] using b 2⟩

lemma delta_nonneg (U : Tilt M) (t : ℝ) : 0 ≤ delta3 U t := norm_nonneg _

lemma tilt_bias (U : Tilt M) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (bias U)
     (- (2*(M.rate t).m+3*(M.rate t).a)*bias U t +
      ((M.rate t).d-(M.rate t).a)*(3*U.p t 2) +
      ((M.rate t).n-(M.rate t).m)*(2*U.p t 2+U.p t 1)) t := by
  convert (U.eqn _ ht 0).fun_sub (U.eqn _ ht 2) using 1 <;> try rfl
  simp [bias,Matrix.vecMul,dotProduct,tiltQ,Fin.sum_univ_succ]
  ring

lemma entry_any (U : Tilt M) (t : ℝ) (j : Fin 6) :
    moment6 (entry U t) j = oddDrift (M.rate t) (embedPair (U.p t)) j /
      (oddVelocity j * (M.rate t).q) := by
  rw [oddDrift,← transformed_action,Matrix.dotProduct_mulVec]
  unfold entry moment6 dotProduct
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : velocity k = oddVelocity j
  · simp only [e,div_mul_eq_mul_div]
  · simp [odd_support _ _ e]

lemma unit_bound (c : Rates) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Row, (∀ i, |p i| ≤ B) → ∀ j, |oddDrift c p j| ≤ D := by
  let g := fun j => ∑ i, |transformed c (oddTests j) i|
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  refine ⟨|B| *g k,mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _),
    fun p hp j => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ _)) (abs_nonneg B))
  unfold g
  rw [Finset.mul_sum]
  refine sum_abs_major (fun i => p i * transformed c (oddTests j) i) _ ?_
  intro i; rw [abs_mul]; exact mul_le_mul_of_nonneg_right ((hp i).trans (le_abs_self _)) (abs_nonneg _)

lemma dot_major {ι : Type} [Fintype ι] {X Y : ℝ} (x y : ι → ℝ)
    (hx : ∀ i, |x i| ≤ X) (hy : ∀ i, |y i| ≤ Y) :
    |dotProduct x y| ≤ Fintype.card ι * (X*Y) := by
  have maj (i : ι) : |x i * y i| ≤ X*Y := by
    rw [abs_mul]
    exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
  simpa [dotProduct] using sum_abs_major (fun i => x i*y i) (fun _ => X*Y) maj

structure Estimates (U : Tilt M) (B K : ℝ) : Prop where
  one : 1 ≤ K
  qmax : ∀ t ∈ Icc 0 L, (M.rate t).q ≤ K
  qmin : ∀ t ∈ Icc 0 L, 1 ≤ K*(M.rate t).q
  bias_bd : ∀ t ∈ Icc 0 L, |deriv (bias U) t| ≤ K*delta3 U t
  inflow : ∀ t ∈ Icc 0 L, ∀ j, |moment6 (entry U t) j| ≤ K*delta3 U t
  drift_bd : ∀ t ∈ Icc 0 L, ∀ p : Row, (∀ i, |p i| ≤ B) → ∀ N : ℝ,
    (∀ j, |moment6 p j| ≤ N) → ∀ j, |oddDrift (M.rate t) p j| ≤ K*(N+delta3 U t)
  flux_bd : ∀ t ∈ Icc 0 L, ∀ p : Row, ∀ N : ℝ, (∀ j, |moment6 p j| ≤ N) →
    ∀ i, |flux (M.rate t) p i| ≤ K*N
  mid_bd : ∀ t ∈ Icc 0 L, ∀ v : Triple, ∀ N : ℝ, (∀ j, |v j| ≤ N) →
    ∀ i, |midAct (M.rate t) v i| ≤ K*N
  other : ∀ t ∈ Icc 0 L, ∀ p : Row, (∀ i, |p i| ≤ B) → ∀ N : ℝ,
    |moment6 p 0| ≤ N → |moment6 p 4| ≤ N → |moment6 p 5| ≤ N →
    ∀ i, |oddDrift (M.rate t) p (midIdx i)-midAct (M.rate t) (center6 (moment6 p)) i| ≤
      K*(N+delta3 U t)

lemma parameter_bound (U : Tilt M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc 0 L,
      (M.rate t).q ≤ C ∧ 1 ≤ C*(M.rate t).q ∧ |(M.rate t).a| ≤ C ∧ |(M.rate t).m| ≤ C ∧
      (∀ i, |U.p t i| ≤ C) ∧ (∀ i j, |symRows (M.rate t) i j| ≤ C) := by
  have a := (M.allowed.a_pos.1 0).continuous
  have m := (M.allowed.m_pos.1 0).continuous
  have q := (M.allowed.q_pos.1 0).continuous
  obtain ⟨A,ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) a.continuousOn
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) m.continuousOn
  obtain ⟨Q,hq⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L) q.continuousOn
  obtain ⟨R,hr⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 L)
    (q.continuousOn.inv₀ (fun t ht => (M.allowed.q_pos.2 t ht).ne'))
  obtain ⟨P,_,hp⟩ := uniform_family isCompact_Icc (fun i t => U.p t i)
    (fun i => ((U.smooth i 0).continuous.continuousOn (s := Icc 0 L)))
  obtain ⟨G,_,hg⟩ := uniform_family (isCompact_Icc (a := 0) (b := L))
    (fun ij : Fin 6 × Fin 6 => fun t => symRows (M.rate t) ij.1 ij.2)
    (by
      rintro ⟨i,j⟩
      apply Continuous.continuousOn
      fin_cases i <;> fin_cases j <;> simp [symRows] <;> fun_prop)
  refine ⟨max 1 (max A (max D (max Q (max R (max P G))))),le_max_left _ _,fun t ht =>
    ⟨(le_abs_self _).trans ((hq t ht).trans (by simp)),?_,(ha t ht).trans (by simp),
    (hd t ht).trans (by simp),fun i => (hp t ht i).trans (by simp),
    fun i j => (hg t ht (i,j)).trans (by simp)⟩⟩
  rw [← div_le_iff₀ (M.allowed.q_pos.2 t ht),one_div]
  exact (le_abs_self _).trans ((hr t ht).trans (by simp))

set_option maxHeartbeats 2000000 in
lemma estimates_exists (U : Tilt M) (B : ℝ) : ∃ K, Estimates U B K := by
  obtain ⟨C,pc,hc⟩ := parameter_bound U
  have cp := zero_lt_one.trans_le pc
  obtain ⟨D,pd,hd⟩ := unit_bound unitD (max B C)
  obtain ⟨N,pn,hn⟩ := unit_bound unitN (max B C)
  let W := 12*C+D+N
  have pw : 0 < W := by unfold W; positivity
  have ow : C ≤ W := by unfold W; linarith
  let K := C*W
  have wk : W ≤ K := le_mul_of_one_le_left pw.le pc
  have ck := ow.trans wk
  have diff (t) (p : Row) (hp : ∀ i, |p i| ≤ max B C) (j) :
      |oddDrift (M.rate t) p j - dotProduct (symRows (M.rate t) j) (moment6 p)| ≤
      D * delta3 U t + N * delta3 U t := by
    obtain ⟨a,d,_⟩ := deltas U t
    rw [odd_rule,add_assoc,add_sub_cancel_left]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,mul_comm D,mul_comm N]
    exact add_le_add (mul_le_mul a (hd p hp j) (abs_nonneg _) (delta_nonneg U _))
      (mul_le_mul d (hn p hp j) (abs_nonneg _) (delta_nonneg U _))
  have full (t) (ht : t ∈ Icc 0 L) (p : Row) (hp : ∀ i, |p i| ≤ max B C) (Z : ℝ)
      (hz : ∀ j, |moment6 p j| ≤ Z) (j) :
      |oddDrift (M.rate t) p j| ≤ 6*(C*Z)+D*delta3 U t+N*delta3 U t := by
    have u := dot_major _ _ ((hc t ht).2.2.2.2.2 j) hz
    norm_num at u
    have d := diff t p hp j
    have e := abs_add_le (oddDrift (M.rate t) p j - dotProduct (symRows (M.rate t) j) (moment6 p))
      (dotProduct (symRows (M.rate t) j) (moment6 p))
    rw [sub_add_cancel] at e
    linarith
  refine ⟨K,pc.trans ck,fun t ht => (hc t ht).1.trans ck,fun t ht =>
    (hc t ht).2.1.trans (mul_le_mul_of_nonneg_right ck (M.allowed.q_pos.2 t ht).le),
    ?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨_,_,a,m,p,_⟩ := hc t ht
    obtain ⟨d,n,b⟩ := deltas U t
    rw [(tilt_bias U ht).deriv]
    have r : |-(2*(M.rate t).m+3*(M.rate t).a)| ≤ 5*C := by
      rw [abs_neg,abs_le]
      constructor <;> linarith [abs_le.mp a,abs_le.mp m]
    have u : |3*U.p t 2| ≤ 3*C := by rw [abs_le]; constructor <;> linarith [abs_le.mp (p 2)]
    have v : |2*U.p t 2+U.p t 1| ≤ 3*C := by
      rw [abs_le]; constructor <;> linarith [abs_le.mp (p 1),abs_le.mp (p 2)]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_mul,abs_mul ((M.rate t).n-(M.rate t).m)]
    apply (add_le_add (add_le_add (mul_le_mul r b (abs_nonneg _) (by positivity))
      (mul_le_mul d u (abs_nonneg _) (delta_nonneg U _)))
      (mul_le_mul n v (abs_nonneg _) (delta_nonneg U _))).trans
    have p1 : 11*C ≤ K := by unfold W at wk; linarith
    linarith only [mul_le_mul_of_nonneg_right p1 (delta_nonneg U t)]
  · intro t ht j
    have u : ∀ i, |embedPair (U.p t) i| ≤ max B C := by
      have p := (hc t ht).2.2.2.2.1
      intro i
      apply le_trans _ (le_max_right B C)
      fin_cases i <;> simp [embedPair] <;> first | exact p _ | positivity
    have v : ∀ j, |moment6 (embedPair (U.p t)) j| ≤ delta3 U t := by
      rw [indexed]; intro i
      have r := delta_nonneg U t
      fin_cases i <;> simp [embedPair] <;> first | exact (deltas U t).2.2 | exact r
    have a := full t ht _ u _ v j
    rw [entry_any,abs_div]
    have r := delta_nonneg U t
    by_cases z : oddVelocity j = 0
    · simp [z]; exact mul_nonneg (pw.le.trans wk) r
    have l : 1 ≤ oddVelocity j := by fin_cases j <;> norm_num [oddVelocity] at *
    have q : 0 < (M.rate t).q := M.allowed.q_pos.2 t ht
    have lq := le_mul_of_one_le_left q.le l
    rw [abs_of_pos (q.trans_le lq),div_le_iff₀ (q.trans_le lq)]
    have y : 1 ≤ C * (oddVelocity j * (M.rate t).q) := (hc t ht).2.1.trans
      (mul_le_mul_of_nonneg_left lq cp.le)
    have yy := mul_le_mul_of_nonneg_left y (show 0 ≤ W * delta3 U t by positivity)
    unfold K
    have c : 6*C+D+N ≤ W := by unfold W; linarith
    linarith only [a,yy,mul_le_mul_of_nonneg_right c r]
  · intro t ht p hp Z hz j
    have a := full t ht p (fun i => (hp i).trans (le_max_left _ _)) Z hz j
    have z := (abs_nonneg _).trans (hz 0)
    have d : D+N ≤ K := by unfold W at wk; linarith
    have b : 6*C ≤ K := by unfold W at wk; linarith
    linarith only [a,mul_le_mul_of_nonneg_right d (delta_nonneg U t),mul_le_mul_of_nonneg_right b z]
  · intro t ht p Z hz i
    exact (flux_size _ _ hz i).trans (mul_le_mul_of_nonneg_right
      (by unfold W at wk; linarith [(hc t ht).2.2.1]) ((abs_nonneg _).trans (hz 0)))
  · intro t ht v Z hz i
    have a := dot_major (tripleRows (M.rate t) i) v
      (fun k => (hc t ht).2.2.2.2.2 (midIdx i) (midIdx k)) hz
    norm_num at a
    have b : 3*C ≤ K := by unfold W at wk; linarith
    exact a.trans (by linarith only [mul_le_mul_of_nonneg_right b ((abs_nonneg _).trans (hz 0))])
  · intro t ht p hp Z h0 h4 h5 i
    have a := diff t p (fun k => (hp k).trans (le_max_left _ _)) (midIdx i)
    rw [off_rule] at a
    have r := (hc t ht).2.2.2.2.2 (midIdx i)
    have b (k) (hk : |moment6 p k| ≤ Z) :
        |symRows (M.rate t) (midIdx i) k*moment6 p k| ≤ C*Z := by
      rw [abs_mul]; exact mul_le_mul (r k) hk (abs_nonneg _) cp.le
    have v := abs_le.mp (b 0 h0)
    have w := abs_le.mp (b 4 h4)
    have u := abs_le.mp (b 5 h5)
    have m : 3*C ≤ K := by unfold W at wk; linarith
    have n : D+N ≤ K := by unfold W at wk; linarith
    rw [abs_le] at a ⊢
    constructor <;> linarith only [a,v,w,u,mul_le_mul_of_nonneg_right n (delta_nonneg U t),
      mul_le_mul_of_nonneg_right m ((abs_nonneg _).trans h0)]

end EstimatesSetup

/- From here the large parameter r controls the exponential weight.
The spacings were eliminated by the construction of FrontTest. The triangle
starts at calendar time b and ends at s. E controls all six moments, and J
sharpens the speed-two bound along the speed-one characteristic. -/
section PacketSetup

def large (K : ℝ) := 100*K^2

variable {L b s t x K B r δ : ℝ} {M : Model L} {U : Tilt M}

structure Packet (U : Tilt M) (b s K B r δ : ℝ) where
  base : b ∈ Ioc 0 s
  horizon : s ≤ L
  est : Estimates U B K
  fast : large K ≤ r
  size : 0 < delta3 U b
  peak : ∀ t ∈ Icc b s, delta3 U t ≤ delta3 U b * Real.exp (K*(K*r)*(b-t))
  small : δ*r ≤ delta3 U b * Real.exp (K*r*(clock M b-clock M s))
  pos : 0 < δ

namespace Packet

variable (d : Packet U b s K B r δ)
include d

lemma pk : 0 < K := zero_lt_one.trans_le d.est.one
lemma big : 1 ≤ large K := by unfold large; nlinarith [d.est.one]
lemma fast1 : 1 ≤ r := d.big.trans d.fast
lemma pr : 0 < r := zero_lt_one.trans_le d.fast1
lemma ib : b ∈ Icc 0 s := Ioc_subset_Icc_self d.base
lemma is : s ∈ Icc 0 L := ⟨d.base.1.le.trans d.base.2,d.horizon⟩
lemma time {u : ℝ} (hu : u ∈ Icc b s) : u ∈ Icc 0 L :=
  ⟨d.base.1.le.trans hu.1,hu.2.trans d.horizon⟩

lemma mono {u v : ℝ} (hu : u ∈ Icc b s) (hv : v ∈ Icc b s) (h : u ≤ v) :
    clock M u ≤ clock M v := (clock_mono M le_rfl).monotoneOn (d.time hu) (d.time hv) h

lemma prev (ht : t ∈ Icc b s) : clock M b ≤ clock M t :=
  d.mono (left_mem_Icc.mpr d.base.2) ht ht.1

lemma next (ht : t ∈ Icc b s) : clock M t ≤ clock M s :=
  d.mono ht (right_mem_Icc.mpr d.base.2) ht.2

lemma span_bd (ht : t ∈ Icc b s) : clock M t-clock M b ≤ K*(t-b) := by
  have e := scalar_travel (B := fun u => K*u) (f := fun u => clock M u-clock M b)
    ht.1 (by
      intro u hu
      have i := d.time (show u ∈ Icc b s from ⟨hu.1,hu.2.trans ht.2⟩)
      exact ⟨_,_,(clock_deriv M u).sub_const _,(hasDerivAt_id' u).const_mul _,
        by rw [abs_of_pos (M.allowed.q_pos.2 u i),mul_one]; exact d.est.qmax u i⟩)
  rw [sub_self,abs_zero,zero_add] at e
  rw [mul_sub]
  exact (le_abs_self _).trans e

def E (_d : Packet U b s K B r δ) (t x : ℝ) :=
  delta3 U b * Real.exp (K*r*(clock M b-clock M t+x)+K*large K*x)

def J (_d : Packet U b s K B r δ) (t x : ℝ) :=
  delta3 U b * Real.exp (K*r*(clock M b-clock M t+x/2)+K*large K*x)

lemma ep (t x : ℝ) : 0 < d.E t x := mul_pos d.size (Real.exp_pos _)
lemma jp (t x : ℝ) : 0 < d.J t x := mul_pos d.size (Real.exp_pos _)

lemma e0 {t : ℝ} (ht : t ∈ Icc b s) : delta3 U t ≤ d.E t 0 := by
  apply (d.peak t ht).trans
  apply mul_le_mul_of_nonneg_left _ d.size.le
  rw [Real.exp_le_exp]
  have z := mul_le_mul_of_nonneg_left (d.span_bd ht) (mul_nonneg d.pk.le d.pr.le)
  linarith only [z]

lemma tiny (ht : t ∈ Icc b s) : δ ≤ d.E t 0 / r := by
  rw [le_div_iff₀ d.pr]
  refine d.small.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) d.size.le)
  simpa using mul_le_mul_of_nonneg_left (sub_le_sub_left (d.next ht) (clock M b))
    (mul_nonneg d.pk.le d.pr.le)

lemma grows (t : ℝ) (hx : 0 ≤ x) : d.E t 0 ≤ d.E t x := by
  have k := d.pk
  have u := d.pr
  have v := zero_le_one.trans d.big
  apply mul_le_mul_of_nonneg_left _ d.size.le
  rw [Real.exp_le_exp,add_zero,mul_zero,add_zero]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))

lemma cap (h : (t,x) ∈ triangle M b s) : delta3 U t ≤ d.E t x :=
  (d.e0 h.1).trans (d.grows t h.2.1)

lemma Econt : Continuous (fun p : ℝ × ℝ => d.E p.1 p.2) := by
  have c := clock_cont M
  unfold E; fun_prop

lemma rate (ht : t ∈ Icc b s) :
    1 ≤ K*(M.rate t).q := d.est.qmin t (d.time ht)

lemma Epath (v t x u : ℝ) :
    HasDerivAt (fun a => d.E a (pathX M v t x a))
      (d.E u (pathX M v t x u) * (K*(M.rate u).q*(r*(v-1)+large K*v))) u := by
  have p := path_deriv M v t x u
  have e := ((((clock_deriv M u).const_sub (clock M b)).fun_add p).const_mul (K*r)).fun_add
    (p.const_mul (K*large K))
  convert e.exp.const_mul (delta3 U b) using 1 <;> try rfl
  unfold E; ring

lemma Jpath (v t x u : ℝ) :
    HasDerivAt (fun a => d.J a (pathX M v t x a))
      (d.J u (pathX M v t x u) * (K*(M.rate u).q*(r*(v/2-1)+large K*v))) u := by
  have p := path_deriv M v t x u
  have e := ((((clock_deriv M u).const_sub (clock M b)).fun_add
    (p.div_const 2)).const_mul (K*r)).fun_add (p.const_mul (K*large K))
  convert e.exp.const_mul (delta3 U b) using 1 <;> try rfl
  unfold J; ring

lemma Evertical (u x : ℝ) : HasDerivAt (fun a => d.E a x)
    (-(d.E u x * (K*(M.rate u).q*r))) u := by
  simpa [pathX] using d.Epath 0 u x u

lemma Espatial (t x : ℝ) : HasDerivAt (d.E t)
    (d.E t x * (K*r+K*large K)) x := by
  have h := (((hasDerivAt_id' x).const_add (clock M b-clock M t)).const_mul (K*r)).fun_add
    ((hasDerivAt_id' x).const_mul (K*large K))
  convert h.exp.const_mul (delta3 U b) using 1 <;> try rfl
  unfold E; ring

lemma projection {v : ℝ} (hv : 1 ≤ v) (h : (t,x) ∈ triangle M b s) :
    ∃ a ∈ Icc b t, pathX M v t x a = 0 ∧
      ∀ u ∈ Icc a t, (u,pathX M v t x u) ∈ triangle M b s := by
  have it : t ∈ Icc b s := h.1
  have bt := d.prev it
  have c : Continuous (pathX M v t x) := continuous_iff_continuousAt.mpr
    fun u => (path_deriv M v t x u).continuousAt
  have lo : pathX M v t x b ≤ 0 := by
    have u : x ≤ clock M t-clock M b := h.2.2
    unfold pathX
    linarith [mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr bt)]
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc it.1 c.continuousOn
    (show (0:ℝ) ∈ Icc (pathX M v t x b) (pathX M v t x t) from
      ⟨lo,by rw [path_base]; exact h.2.1⟩)
  refine ⟨a,ha,e,fun u hu => ?_⟩
  have iu : u ∈ Icc b s := ⟨ha.1.trans hu.1,hu.2.trans it.2⟩
  have mu := d.mono (show a ∈ Icc b s from ⟨ha.1,ha.2.trans it.2⟩) iu hu.1
  have mt := d.mono iu it hu.2
  have l : x ≤ clock M t-clock M b := h.2.2
  unfold pathX at e
  refine ⟨iu,?_,?_⟩
  · change 0 ≤ x+v*(clock M u-clock M t)
    linarith [mul_le_mul_of_nonneg_left mu (zero_le_one.trans hv)]
  · change x+v*(clock M u-clock M t) ≤ clock M u-clock M b
    linarith [mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr mt)]
end Packet

end PacketSetup

section ExponentialBounds

variable {L b s t x K B r δ N : ℝ} {M : Model L} {U : Tilt M} {g : ℝ → ℝ → Row}
  {f : ℝ → ℝ}

def Under (d : Packet U b s K B r δ) (g : ℝ → ℝ → Row) (N : ℝ) :=
  ∀ t x, (t,x) ∈ triangle M b s → ∀ j, |moment6 (g t x) j| ≤ N*d.E t x

lemma moment6_cont (w : Wave M s f g) (j : Fin 6) :
    Continuous (fun p : ℝ × ℝ => moment6 (g p.1 p.2) j) := by
  unfold moment6 dotProduct
  exact continuous_finsetSum _ fun i _ => (w.cont i).mul (continuous_const (y := oddTests j i))

namespace Packet

variable (d : Packet U b s K B r δ) (T : FrontTest U b s B δ g)

lemma bias_bound (hp : U.p s 0 = U.p s 2) (ht : t ∈ Icc b s) :
    |bias U t| ≤ K*d.E t 0 / r := by
  have k := d.pk
  have p := d.pr
  have e := scalar_back (f := bias U) (B := fun u => K*d.E u 0/r) ht.2 (by
    intro u hu
    have iu : u ∈ Icc b s := ⟨ht.1.trans hu.1,hu.2⟩
    have i := d.time iu
    have a := (tilt_bias U i).differentiableAt.hasDerivAt
    refine ⟨_,_,a,((d.Evertical u 0).const_mul K).div_const r,?_⟩
    have m := d.est.bias_bd u i
    have v := mul_le_mul_of_nonneg_left (d.rate iu) (mul_pos k (d.ep u 0)).le
    field_simp
    linarith only [v,m,mul_le_mul_of_nonneg_left (d.e0 iu) k.le])
  rw [show bias U s = 0 by simp [bias,hp],abs_zero,zero_add] at e
  exact e.trans (sub_le_self _ (div_nonneg (mul_pos k (d.ep s 0)).le p.le))

include T

lemma incoming_bound (ht : t ∈ Icc b s) (j : Fin 6) (hv : oddVelocity j ≠ 0) :
    |moment6 (g t 0) j| ≤ (K+15)*d.E t 0 := by
  have a := odd_bound (p := g t 0-entry U t) j d.pos.le
    (fun i hi => T.boundary t ht i (hi ▸ hv : velocity i ≠ 0))
  rw [moment6_sub,abs_le] at a
  have u := (d.tiny ht).trans (div_le_self (d.ep _ _).le d.fast1)
  have v := abs_le.mp ((d.est.inflow t (d.time ht) j).trans
    (mul_le_mul_of_nonneg_left (d.e0 ht) d.pk.le))
  rw [abs_le]; constructor <;> linarith

lemma point_bound (bd : Under d g N) (h : (t,x) ∈ triangle M b s) (j : Fin 6) :
    |oddDrift (M.rate t) (g t x) j| ≤ K*(N+1)*d.E t x := by
  have e := d.est.drift_bd t (d.time h.1) _ (T.bd t x h) _ (bd t x h) j
  exact e.trans (by rw [mul_assoc,add_mul,one_mul]; exact
    mul_le_mul_of_nonneg_left (add_le_add_right (d.cap h) _) d.pk.le)

lemma terminal_bound (pn : 0 ≤ N) (bd : Under d g N) (h : (s,x) ∈ triangle M b s)
    (i : Fin 2) :
    |original (g s x) (outTest i)| ≤ K*(1+K*N)*d.E s x/r := by
  obtain ⟨f,w⟩ := T.wave
  have k := d.pk
  have p := d.pr
  have y := scalar_travel (f := fun u => (M.rate s).q*original (g s u) (outTest i))
    (B := fun u => K*N*d.E s u/r) (show 0 ≤ x from h.2.1) (by
      intro u hu
      refine ⟨_,_,w.spatial u i,((d.Espatial s u).const_mul (K*N)).div_const r,?_⟩
      have iu : (s,u) ∈ triangle M b s := ⟨h.1,hu.1,hu.2.trans h.2.2⟩
      have e := d.est.flux_bd _ d.is _ _ (bd s u iu) i
      have l : r ≤ K*r+K*large K :=
        (le_mul_of_one_le_left p.le d.est.one).trans
          (le_add_of_nonneg_right (mul_nonneg k.le (zero_le_one.trans d.big)))
      apply e.trans
      rw [le_div_iff₀ p]
      have u0 := d.ep s u
      linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ K*N*d.E s u by positivity)])
  have h0 := T.out i
  have j := (d.tiny h.1).trans (div_le_div_of_nonneg_right (d.grows s h.2.1) p.le)
  have e0 := d.ep s 0
  have l : |(M.rate s).q * original (g s x) (outTest i)| ≤ (1+K*N)*d.E s x/r := by
    rw [add_mul,one_mul,add_div]
    exact y.trans (add_le_add (h0.trans j) (sub_le_self _ (by positivity)))
  rw [abs_mul,abs_of_pos (M.allowed.q_pos.2 _ d.is)] at l
  apply (le_mul_of_one_le_left (abs_nonneg _) (d.rate h.1)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left l k.le).trans (by apply le_of_eq; ring)

lemma vertical_bound (pn : 0 ≤ N) (bd : Under d g N) (h : (t,x) ∈ triangle M b s) :
    |moment6 (g t x) 0| ≤ (K*(1+K*N)+K*(N+1))*d.E t x/r := by
  obtain ⟨f,w⟩ := T.wave
  have k := d.pk
  have p := d.pr
  have it : t ∈ Icc b s := h.1
  have mem (u) (iu : u ∈ Icc t s) : (u,x) ∈ triangle M b s := by
    have i : u ∈ Icc b s := ⟨it.1.trans iu.1,iu.2⟩
    exact ⟨i,h.2.1,le_trans h.2.2 (sub_le_sub (d.mono it i iu.1) le_rfl)⟩
  have a := d.terminal_bound T pn bd (mem _ (right_mem_Icc.mpr it.2)) 0
  change |original (g s x) sign2| ≤ _ at a
  rw [(original_form _).1] at a
  have tr := scalar_back (f := fun u => moment6 (g u x) 0)
    (B := fun u => K*(N+1)*d.E u x/r) it.2 (by
      intro u hu
      have m := mem u hu
      have e := w.moment (show u ∈ Icc 0 s from ⟨d.base.1.le.trans m.1.1,m.1.2⟩) x 0
      simp only [oddVelocity,Matrix.cons_val_zero,pathX,zero_mul,add_zero] at e
      refine ⟨_,_,e,((d.Evertical u x).const_mul (K*(N+1))).div_const r,?_⟩
      apply (d.point_bound T bd m 0).trans
      have ep := d.ep u x
      have z := mul_le_mul_of_nonneg_left (d.rate m.1) (show 0 ≤ K*(N+1)*d.E u x by positivity)
      field_simp
      linarith only [z,d.rate m.1])
  have es : d.E s x ≤ d.E t x := by
    apply mul_le_mul_of_nonneg_left _ d.size.le
    rw [Real.exp_le_exp]
    gcongr
    exact d.next it
  have ep := d.ep s x
  have y := mul_le_mul_of_nonneg_left es (show 0 ≤ K*(1+K*N)/r by positivity)
  rw [add_mul,add_div]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at y
  exact tr.trans (add_le_add (a.trans y) (sub_le_self _ (by positivity)))
end Packet

end ExponentialBounds

section FitBounds

variable {L b s t x K B r δ N : ℝ} {M : Model L} {U : Tilt M} {g : ℝ → ℝ → Row}

namespace Packet
variable (d : Packet U b s K B r δ) (T : FrontTest U b s B δ g)
include T

lemma along_odd (h : (t,x) ∈ triangle M b s) (j : Fin 6) (hv : 1 ≤ oddVelocity j)
    (C : ℝ → ℝ) (c : ℝ) (hc : ∀ a ∈ Icc b t, pathX M (oddVelocity j) t x a = 0 →
      (K+15)*d.E a 0 ≤ c+C a)
    (hd : ∀ u ∈ Icc b t, (u,pathX M (oddVelocity j) t x u) ∈ triangle M b s →
      ∃ z, HasDerivAt C z u ∧ |oddDrift (M.rate u) (g u (pathX M (oddVelocity j) t x u)) j| ≤ z) :
    |moment6 (g t x) j| ≤ c+C t := by
  obtain ⟨a,ha,e,mem⟩ := d.projection hv h
  obtain ⟨f,w⟩ := T.wave
  let y := pathX M (oddVelocity j) t x
  have m := scalar_travel (f := fun u => moment6 (g u (y u)) j) (B := C) ha.2 (by
    intro u hu
    have i := mem u hu
    have dg := w.moment (show u ∈ Icc 0 s from ⟨d.base.1.le.trans i.1.1,i.1.2⟩) (y u) j
    rw [show pathX M (oddVelocity j) u (y u) = y from path_chain M _ _ _ _] at dg
    obtain ⟨_,dc,bn⟩ := hd u ⟨ha.1.trans hu.1,hu.2⟩ i
    exact ⟨_,_,dg,dc,bn⟩)
  rw [show y t = x from path_base _ _ _ _,show y a = 0 from e] at m
  have l := (d.incoming_bound T (mem a (left_mem_Icc.mpr ha.2)).1 j
    (zero_lt_one.trans_le hv).ne').trans (hc a ha e)
  linarith

lemma positive_bound (pn : 0 ≤ N) (bd : Under d g N) (h : (t,x) ∈ triangle M b s)
    (j : Fin 6) (hv : 1 ≤ oddVelocity j) :
    |moment6 (g t x) j| ≤ (K+15)*d.E t x+K*(N+1)*d.E t x/large K := by
  let v := oddVelocity j
  let y := pathX M v t x
  have pk := d.pk
  have pl := zero_lt_one.trans_le d.big
  have pr := d.pr
  have it : t ∈ Icc b s := h.1
  suffices u : |moment6 (g t x) j| ≤ (K+15)*d.E t x + K*(N+1)*d.E t (y t)/large K by
    rwa [show y t = x from path_base _ _ _ _] at u
  apply d.along_odd T h j hv (fun u => K*(N+1)*d.E u (y u)/large K)
  · intro a ha e
    have ia : a ∈ Icc b s := ⟨ha.1,ha.2.trans it.2⟩
    have z := d.mono ia it ha.2
    have b1 : clock M b-clock M a ≤ clock M b-clock M t+x := by
      unfold pathX at e
      linarith [mul_le_mul_of_nonpos_right hv (sub_nonpos.mpr z)]
    have l : d.E a 0 ≤ d.E t x := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) d.size.le
      rw [add_zero,mul_zero,add_zero]
      exact (mul_le_mul_of_nonneg_left b1 (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_pos pk pl).le h.2.1))
    have ep := d.ep a (y a)
    exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ K+15)).trans
      (le_add_of_nonneg_right (by positivity))
  · intro u iu m
    refine ⟨_,((d.Epath v t x u).const_mul (K*(N+1))).div_const (large K),
      (d.point_bound T bd m j).trans ?_⟩
    have ev := d.ep u (y u)
    have j1 : large K ≤ K*(M.rate u).q*(r*(v-1)+large K*v) :=
      (le_mul_of_one_le_right pl.le hv).trans ((le_add_of_nonneg_left
        (mul_nonneg pr.le (sub_nonneg.mpr hv))).trans (le_mul_of_one_le_left
          (by have : 0 ≤ v := zero_le_one.trans hv; have := sub_nonneg.mpr hv; positivity) (d.rate m.1)))
    rw [le_div_iff₀ pl,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j1 ev.le) (by positivity)

lemma fit : Under d g (2*(K+15)+1) := by
  obtain ⟨f,w⟩ := T.wave
  have ne : (triangle M b s).Nonempty := ⟨(b,0),left_mem_Icc.mpr d.base.2,le_rfl,by simp⟩
  obtain ⟨⟨t,x⟩,ht,j,N,pn,e,m⟩ := max_ratio (triangle_compact M d.horizon d.base.1.le) ne
    (fun p j => moment6 (g p.1 p.2) j) (fun p => d.E p.1 p.2)
    (fun j => (moment6_cont w j).continuousOn) d.Econt.continuousOn (fun p _ => d.ep _ _)
  have bd : Under d g N := fun t x h => m _ h
  change |moment6 (g t x) j| = N*d.E t x at e
  have l : N ≤ 2*(K+15)+1 := by
    have pk := d.pk
    have k := d.est.one
    have pr := d.pr
    have ep := d.ep t x
    have hp := zero_lt_one.trans_le d.big
    have coeff : (K*(1+K*N)+K*(N+1)) ≤ (N+1)/2 * large K := by
      unfold large
      nlinarith [mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) pn,
        mul_nonneg (sq_nonneg K) pn]
    by_cases l : j = 0
    · subst j
      have a := d.vertical_bound T pn bd ht
      rw [e,le_div_iff₀ pr,mul_right_comm] at a
      have q := le_of_mul_le_mul_right a ep
      have b1 := mul_le_mul_of_nonneg_left d.fast pn
      have u := le_of_mul_le_mul_right ((b1.trans q).trans coeff) hp
      linarith
    have hv : 1 ≤ oddVelocity j := by fin_cases j <;> norm_num [oddVelocity] at *
    have a := d.positive_bound T pn bd ht j hv
    rw [e,← div_mul_eq_mul_div,← add_mul] at a
    have b1 := le_of_mul_le_mul_right a ep
    have b2 : K*(N+1)/large K ≤ (N+1)/2 :=
      (div_le_iff₀ hp).mpr ((le_add_of_nonneg_left (by positivity)).trans coeff)
    linarith
  exact fun u y hu i => (bd u y hu i).trans (mul_le_mul_of_nonneg_right l (d.ep _ _).le)
end Packet

end FitBounds

section LineEstimate

def crest (K : ℝ) := 2*(K+15)+1
def vertCost (K : ℝ) := K*(1+K*crest K)+K*(crest K+1)
def spanExp (K Z : ℝ) := Real.exp (K*large K*Z)
def layerCost (K Z : ℝ) := (vertCost K+(K+15)+K*(crest K+1)+1)*spanExp K Z

variable {L b s t x K B r δ : ℝ} {M : Model L} {U : Tilt M} {g : ℝ → ℝ → Row}
namespace Packet
variable (d : Packet U b s K B r δ) (T : FrontTest U b s B δ g)
def line (_d : Packet U b s K B r δ) (t : ℝ) := clock M t-clock M b
def dropE (_d : Packet U b s K B r δ) (t : ℝ) :=
  delta3 U b * Real.exp (-(K*r/2)*(clock M t-clock M b))

lemma online (ht : t ∈ Icc b s) : (t,d.line t) ∈ triangle M b s :=
  ⟨ht,sub_nonneg.mpr (d.prev ht),le_rfl⟩
lemma inline (u : ℝ) : pathX M 1 u (d.line u) = d.line := by
  ext t; unfold line pathX; ring

lemma line_max (ht : t ∈ Icc b s) : d.line t ≤ clock M s :=
  (sub_le_self _ (clock_nonneg M (d.time (left_mem_Icc.mpr d.base.2)))).trans (d.next ht)

lemma drop_pos (t : ℝ) : 0 < d.dropE t := mul_pos d.size (Real.exp_pos _)

lemma line_bounds (ht : t ∈ Icc b s) :
    d.E t (d.line t) ≤ spanExp K (clock M s) * delta3 U b ∧
    d.J t (d.line t) ≤ spanExp K (clock M s) * d.dropE t ∧
    delta3 U t ≤ spanExp K (clock M s) * d.dropE t := by
  have k := d.pk
  have h := d.line_max ht
  have v := d.prev ht
  have u := d.pr
  have p := zero_lt_one.trans_le d.big
  have a := mul_le_mul_of_nonneg_left h (mul_pos k p).le
  have e : d.J t (d.line t) ≤ spanExp K (clock M s)*d.dropE t := by
    unfold J spanExp dropE
    rw [mul_left_comm (Real.exp _) (delta3 U b),← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ d.size.le
    rw [Real.exp_le_exp]
    unfold line at a ⊢; linarith only [a]
  refine ⟨?_,e,(d.e0 ht).trans (le_trans ?_ e)⟩
  · unfold E spanExp
    rw [mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ d.size.le
    rw [Real.exp_le_exp]
    unfold line at a ⊢; linarith only [a]
  · unfold E J
    apply mul_le_mul_of_nonneg_left _ d.size.le
    rw [Real.exp_le_exp]
    have l := sub_nonneg.mpr v
    unfold line
    linarith only [mul_nonneg (mul_pos k u).le l,mul_nonneg (mul_pos k p).le l]

lemma decay (_ht : t ∈ Icc b s) :
    HasDerivAt d.dropE (-(d.dropE t*(K*(M.rate t).q*r/2))) t := by
  convert ((((clock_deriv M t).sub_const (clock M b)).const_mul (-(K*r/2))).exp).const_mul
    (delta3 U b) using 1 <;> try rfl
  unfold dropE; ring

include T

lemma fast_bound (h : (t,x) ∈ triangle M b s) (j : Fin 6) (hv : oddVelocity j = 2) :
    |moment6 (g t x) j| ≤ (K+15)*d.J t x + K*(crest K+1)*d.E t x/r := by
  have pk := d.pk
  have pl := zero_lt_one.trans_le d.big
  have pr := d.pr
  have cp : 0 < crest K := by unfold crest; positivity
  let y := pathX M 2 t x
  suffices u : |moment6 (g t x) j| ≤ (K+15)*d.J t x + K*(crest K+1)*d.E t (y t)/r by
    rwa [show y t = x from path_base _ _ _ _] at u
  apply d.along_odd T h j (by rw [hv]; norm_num) (fun u => K*(crest K+1)*d.E u (y u)/r)
  · intro a ha e
    rw [hv,pathX] at e
    have l : d.E a 0 ≤ d.J t x := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) d.size.le
      rw [show clock M b-clock M a+0 = clock M b-clock M t+x/2 by linarith,mul_zero,add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (mul_pos pk pl).le h.2.1)
    have ep := d.ep a (y a)
    exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ K+15)).trans
      (le_add_of_nonneg_right (by positivity))
  · intro u iu m
    rw [hv] at m ⊢
    refine ⟨_,((d.Epath 2 t x u).const_mul (K*(crest K+1))).div_const r,
      (d.point_bound T (d.fit T) m j).trans ?_⟩
    have ev := d.ep u (y u)
    have j1 : r ≤ K*(M.rate u).q*(r*(2-1)+large K*2) :=
      (show r ≤ r*(2-1)+large K*2 by linarith).trans
        (le_mul_of_one_le_left (by linarith) (d.rate m.1))
    rw [le_div_iff₀ pr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j1 ev.le) (by positivity)

lemma forcing (ht : t ∈ Icc b s) (i : Fin 3) :
    |oddDrift (M.rate t) (g t (d.line t)) (midIdx i) -
      midAct (M.rate t) (center6 (moment6 (g t (d.line t)))) i| ≤
      K*layerCost K (clock M s)*(delta3 U b/r+d.dropE t) := by
  let W := spanExp K (clock M s)
  let D := delta3 U b/r+d.dropE t
  let F := vertCost K+(K+15)+K*(crest K+1)
  have pk := d.pk
  have pr := d.pr
  have ps := d.size
  have pd := d.drop_pos t
  have pw : 0 < W := Real.exp_pos _
  have p1 : 0 < crest K := by unfold crest; positivity
  have p2 : 0 < vertCost K := by unfold vertCost; positivity
  have p3 : 0 < D := by unfold D; positivity
  have a : 0 < F := by unfold F; positivity
  obtain ⟨v,z,e⟩ := d.line_bounds ht
  have u : d.E t (d.line t)/r ≤ W*D := by
    refine (div_le_div_of_nonneg_right v pr.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pd.le) pw.le
  have m : W*d.dropE t ≤ W*D := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) pw.le
  have l : |moment6 (g t (d.line t)) 0| ≤ F*(W*D) := by
    have o := d.vertical_bound T p1.le (d.fit T) (d.online ht)
    rw [mul_div_assoc] at o
    exact o.trans (mul_le_mul (show vertCost K ≤ F by unfold F; linarith [show 0 < K*(crest K+1) by positivity]) u (div_nonneg (d.ep _ _).le pr.le) a.le)
  have q (j) (hj : oddVelocity j = 2) : |moment6 (g t (d.line t)) j| ≤ F*(W*D) := by
    have o := d.fast_bound T (d.online ht) j hj
    rw [mul_div_assoc] at o
    refine (o.trans (add_le_add (mul_le_mul_of_nonneg_left (z.trans m) (by positivity))
      (mul_le_mul_of_nonneg_left u (by positivity)))).trans ?_
    unfold F
    linarith only [mul_nonneg p2.le (mul_pos pw p3).le]
  have o := d.est.other t (d.time ht) _ (T.bd t _ (d.online ht)) _ l (q 4 rfl) (q 5 rfl) i
  apply o.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pk.le
  change F * (W * D) + delta3 U t ≤ (F+1)*W*D
  linarith only [show delta3 U t ≤ W*D from e.trans m]

lemma end_mids (i : Fin 3) (h : i ≠ 0) :
    |moment6 (g s (d.line s)) (midIdx i)| ≤
      3*layerCost K (clock M s)*(delta3 U b/r) := by
  have pk := d.pk
  have pr := d.pr
  have ps := d.size
  have ep := d.ep s (d.line s)
  have pc : 0 < crest K := by unfold crest; positivity
  have p := right_mem_Icc.mpr d.base.2
  have a (j) := d.terminal_bound T pc.le (d.fit T) (d.online p) j
  have u : |moment6 (g s (d.line s)) (midIdx i)| ≤ 3*(K*(1+K*crest K)*d.E s (d.line s)/r) := by
    let z := g s (d.line s)
    obtain ⟨o,_,v,w,_⟩ := original_form z
    have x := a 0
    have y := a 1
    change |original z sign2| ≤ _ at x
    change |original z mean1| ≤ _ at y
    obtain ⟨_,g0⟩ := T.wave
    have h1 : original z sign1 = 0 := g0.edgeC _
    rw [o,abs_le] at x
    rw [v,abs_le] at y
    rw [w] at h1
    change |moment6 z (midIdx i)| ≤ _
    fin_cases i <;> simp [midIdx,abs_le] at h ⊢ <;> constructor <;> linarith
  apply u.trans
  have c : K*(1+K*crest K) ≤ vertCost K+(K+15)+K*(crest K+1)+1 := by
    unfold vertCost; linarith [show 0 < K*(crest K+1) by positivity]
  have m := mul_le_mul c (d.line_bounds p).1 ep.le (by unfold vertCost; positivity)
  unfold layerCost
  convert mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right m pr.le)
    (by norm_num : (0:ℝ) ≤ 3) using 1
  ring
end Packet

end LineEstimate

/- Compare the middle three moments to the backward solution whose only
nonzero terminal coordinate is the shared sign. Restore the scalar diagonal
removed in the construction of Axis. -/
section TripleComparison

variable {L b s t x K B r δ : ℝ} {M : Model L} {U : Tilt M} {g : ℝ → ℝ → Row}

def scalarPart (M : Model L) (t : ℝ) := 2*(M.rate t).m+3*(M.rate t).a
def growth (M : Model L) (s t : ℝ) := Real.exp ((∫ u in (0:ℝ)..s, scalarPart M u) -
  (∫ u in (0:ℝ)..t, scalarPart M u))

lemma growth_deriv (M : Model L) (s t : ℝ) :
    HasDerivAt (growth M s) (growth M s t * (-scalarPart M t)) t := by
  have c : Continuous (scalarPart M) :=
    (continuous_const.mul (M.allowed.m_pos.1 0).continuous).add
      (continuous_const.mul (M.allowed.a_pos.1 0).continuous)
  have d := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable (0:ℝ) t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  exact (d.const_sub _).exp

def axisRow (w : Axis M s) (t : ℝ) : Triple := ![w.x (s-t),w.y (s-t),w.z (s-t)]
def modelMid (w : Axis M s) (p t : ℝ) := (p*growth M s t) • axisRow w t

lemma modelMid_ode (w : Axis M s) (p t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => modelMid w p u i)
      (midAct (M.rate t) (modelMid w p t) i) t := by
  have z := (hasDerivAt_id' t).const_sub s
  have c := (growth_deriv M s t).const_mul p
  fin_cases i
  · convert c.fun_mul ((w.dx (s-t)).comp t z) using 1 <;> try rfl
    simp [midAct,tripleRows,symRows,midIdx,dotProduct,Fin.sum_univ_succ,
      modelMid,axisRow,scalarPart]; ring
  · convert c.fun_mul ((w.dy (s-t)).comp t z) using 1 <;> try rfl
    simp [midAct,tripleRows,symRows,midIdx,dotProduct,Fin.sum_univ_succ,
      modelMid,axisRow,scalarPart]; ring
  · convert c.fun_mul ((w.dz (s-t)).comp t z) using 1 <;> try rfl
    simp [midAct,tripleRows,symRows,midIdx,dotProduct,Fin.sum_univ_succ,
      modelMid,axisRow,scalarPart]; ring

namespace Packet
variable (d : Packet U b s K B r δ) (T : FrontTest U b s B δ g)

def signal (g : ℝ → ℝ → Row) (t : ℝ) := center6 (moment6 (g t (d.line t)))
def errorMid (g : ℝ → ℝ → Row) (w : Axis M s) (t : ℝ) :=
  d.signal g t - modelMid w (d.signal g s 0) t

def shield (t : ℝ) := (delta3 U b+2*d.dropE t)/r*Real.exp (2*K*(s-t))

lemma shield_pos (t : ℝ) : 0 < d.shield t := by
  have p := d.pr
  have u := d.size
  have h := d.drop_pos t
  unfold shield; positivity

lemma shield_bd (ht : t ∈ Icc b s) : delta3 U b/r ≤ d.shield t := by
  have a := d.pr
  have k := d.pk
  have u := d.size
  have h := d.drop_pos t
  unfold shield
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp
    (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2))))
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) a.le

lemma shield_deriv (ht : t ∈ Icc b s) :
    ∃ v, HasDerivAt d.shield v t ∧ 2*K*d.shield t+d.dropE t ≤ -v := by
  have h := ((((d.decay ht).const_mul 2).const_add (delta3 U b)).div_const r).fun_mul
    ((((hasDerivAt_id' t).const_sub s).const_mul (2*K)).exp)
  refine ⟨_,h,?_⟩
  have k := d.pk
  have a := d.pr
  have e := Real.one_le_exp (mul_nonneg (show 0 ≤ 2*K by positivity) (sub_nonneg.mpr ht.2))
  have z := le_mul_of_one_le_right (d.drop_pos t).le
    (one_le_mul_of_one_le_of_one_le (d.rate ht) e)
  unfold shield
  have rew : 2 * (-(d.dropE t * (K * (M.rate t).q * r / 2))) / r =
      -(d.dropE t * (K*(M.rate t).q)) := by field_simp
  rw [rew]
  linarith only [z]

include T

lemma error_ode (w : Axis M s) (ht : t ∈ Icc b s) (i : Fin 3) :
    ∃ v, HasDerivAt (fun u => d.errorMid g w u i) v t ∧
      |v-midAct (M.rate t) (d.errorMid g w t) i| ≤
        K*layerCost K (clock M s)*(delta3 U b/r+d.dropE t) := by
  obtain ⟨_,wave⟩ := T.wave
  have h := wave.moment (show t ∈ Icc 0 s from ⟨d.base.1.le.trans ht.1,ht.2⟩) (d.line t) (midIdx i)
  rw [show oddVelocity (midIdx i) = 1 by fin_cases i <;> rfl,d.inline t] at h
  refine ⟨_,h.fun_sub (modelMid_ode w (d.signal g s 0) t i),?_⟩
  unfold errorMid midAct
  rw [dotProduct_sub,sub_sub_sub_cancel_right]
  exact d.forcing T ht i

lemma error_end (w : Axis M s) (i : Fin 3) :
    |d.errorMid g w s i| ≤ 3*layerCost K (clock M s)*(delta3 U b/r) := by
  by_cases hi : i = 0
  · subst i
    have k := d.pk
    have u := d.pr
    have p := d.size
    simp only [errorMid,Pi.sub_apply,modelMid,Pi.smul_apply,smul_eq_mul,growth,sub_self,
      Real.exp_zero,mul_one,axisRow,Matrix.cons_val_zero,w.init.1,abs_zero]
    unfold layerCost vertCost crest spanExp; positivity
  · have z : modelMid w (d.signal g s 0) s i = 0 := by
      fin_cases i <;> simp [modelMid,axisRow,w.init.2.1,w.init.2.2] at *
    rw [errorMid,Pi.sub_apply,z,sub_zero]
    exact d.end_mids T i hi
end Packet

end TripleComparison

section Propagation

variable {L b s t x K B r δ : ℝ} {M : Model L} {U : Tilt M} {g : ℝ → ℝ → Row}

def midCost (K Z : ℝ) := 8*K*layerCost K Z
def recoveryCost (K Z s : ℝ) := K*(15+3*midCost K Z*Real.exp (2*K*s))

lemma layer_pos {K : ℝ} (h : 0 < K) (Z : ℝ) : 0 < layerCost K Z := by
  unfold layerCost vertCost crest spanExp; positivity

lemma recovery_pos {K : ℝ} (h : 0 < K) (Z s : ℝ) : 0 < recoveryCost K Z s := by
  unfold recoveryCost midCost
  have l := layer_pos h Z
  positivity

lemma budget_arith {K N C H D y : ℝ} (hk : 1 ≤ K) (pc : 0 < C) (ph : 0 < H)
    (pd : 0 < D) (ny : 8*K*C < N) (y0 : y ≤ H) :
    K*(N*H) + K*C*(y+D) ≤ (3*N/4)*(2*K*H+D) := by
  have pk := zero_lt_one.trans_le hk
  have pn := (show 0 < 8*K*C by positivity).trans ny
  have a : 2*C ≤ N := by nlinarith
  have l := mul_le_mul_of_nonneg_right a (mul_pos pk ph).le
  have m := mul_le_mul_of_nonneg_right ny.le pd.le
  linarith only [l,m,mul_pos pn pd,mul_le_mul_of_nonneg_left y0 (mul_pos pk pc).le]

namespace Packet
variable (d : Packet U b s K B r δ) (T : FrontTest U b s B δ g)
include T

lemma error_bound (w : Axis M s) (i : Fin 3) :
    |d.errorMid g w b i| ≤ midCost K (clock M s)*d.shield b := by
  let C := layerCost K (clock M s)
  have pk := d.pk
  have pc : 0 < C := layer_pos pk _
  have cp : ∀ i, ContinuousOn (fun u => d.errorMid g w u i) (Icc b s) := by
    intro i u hu
    obtain ⟨_,h,_⟩ := d.error_ode T w hu i
    exact h.continuousAt.continuousWithinAt
  have cs : ContinuousOn d.shield (Icc b s) := by
    intro u hu
    obtain ⟨_,h,_⟩ := d.shield_deriv hu
    exact h.continuousAt.continuousWithinAt
  obtain ⟨t,ht,j,N,pn,eq,maj⟩ := max_ratio isCompact_Icc (nonempty_Icc.mpr d.base.2)
    (d.errorMid g w) d.shield cp cs (fun u _ => d.shield_pos u)
  suffices n : N ≤ midCost K (clock M s) from
    (maj b (left_mem_Icc.mpr d.base.2) i).trans
      (mul_le_mul_of_nonneg_right n (d.shield_pos b).le)
  by_contra! bad
  change 8*K*C < N at bad
  have lo : 3*C ≤ 3*N/4 := by nlinarith [d.est.one]
  have tn := scalar_back (f := fun u => d.errorMid g w u j)
    (B := fun u => (3*N/4)*d.shield u) ht.2 (by
      intro u hu
      have iu : u ∈ Icc b s := ⟨ht.1.trans hu.1,hu.2⟩
      obtain ⟨v,hv,e⟩ := d.error_ode T w iu j
      obtain ⟨z,hz,l⟩ := d.shield_deriv iu
      refine ⟨_,_,hv,hz.const_mul (3*N/4),?_⟩
      have a := d.est.mid_bd u (d.time iu) _ _ (maj u iu) j
      have m := abs_add_le (midAct (M.rate u) (d.errorMid g w u) j)
        (v-midAct (M.rate u) (d.errorMid g w u) j)
      rw [add_sub_cancel] at m
      have bnd := budget_arith d.est.one pc (d.shield_pos u) (d.drop_pos u) bad (d.shield_bd iu)
      rw [← mul_neg]
      exact (m.trans (add_le_add a e)).trans
        (bnd.trans (mul_le_mul_of_nonneg_left l (by positivity))))
  have endb := (d.error_end T w j).trans
    (mul_le_mul lo (d.shield_bd (right_mem_Icc.mpr d.base.2))
      (div_nonneg d.size.le d.pr.le) (by positivity))
  have pos := (show 0 < 8*K*C by positivity).trans bad
  linarith only [eq,tn,endb,mul_pos pos (d.shield_pos t)]

include d in
lemma recover_signal (w : Axis M s) :
    ∃ P : ℝ, ∀ i, |midFeed (M.rate b) (U.p b) i - P*axisRow w b i| ≤
      recoveryCost K (clock M s) s * (delta3 U b/r) := by
  let c := M.rate b
  let p := d.signal g s 0
  have k := d.pk
  have hr := d.pr
  have ps := d.size
  have ib := left_mem_Icc.mpr d.base.2
  have it := d.time ib
  have hq : 0 < c.q := M.allowed.q_pos.2 _ it
  have q := d.est.qmax b it
  have l := layer_pos k (clock M s)
  have r0 : 0 < midCost K (clock M s) := by unfold midCost; positivity
  have u : d.shield b ≤ 3*(delta3 U b/r)*Real.exp (2*K*s) := by
    have y : d.dropE b = delta3 U b := by simp [dropE]
    rw [shield,y,show (delta3 U b+2*delta3 U b)/r = 3*(delta3 U b/r) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_self _ d.base.1.le) (by positivity))) (by positivity)
  have pd : δ ≤ delta3 U b/r := by simpa [E] using d.tiny ib
  refine ⟨c.q*(p*growth M s b),fun i => ?_⟩
  have a := odd_bound (p := g b 0-entry U b) (midIdx i) d.pos.le (fun j hj =>
    T.boundary b ib j (by rw [hj]; fin_cases i <;> norm_num [midIdx,oddVelocity]))
  rw [moment6_sub,entry_mids,abs_sub_comm] at a
  have m := (d.error_bound T w i).trans (mul_le_mul_of_nonneg_left u r0.le)
  change |d.signal g b i-modelMid w p b i| ≤ _ at m
  rw [show d.signal g b i = moment6 (g b 0) (midIdx i) by
    simp [signal,line,center6]] at m
  have tr := (abs_sub_le (midFeed c (U.p b) i/c.q) (moment6 (g b 0) (midIdx i))
    (modelMid w p b i)).trans (add_le_add (a.trans
      (mul_le_mul_of_nonneg_left pd (by norm_num))) m)
  have y := mul_le_mul_of_nonneg_left tr hq.le
  rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq,mul_sub,mul_div_cancel₀ _ hq.ne'] at y
  change |midFeed c (U.p b) i - c.q*(p*growth M s b)*axisRow w b i| ≤ _
  rw [mul_assoc]
  apply y.trans
  apply le_trans (mul_le_mul_of_nonneg_right (show c.q ≤ K from q)
    (by positivity))
  unfold recoveryCost
  apply le_of_eq; ring
end Packet

end Propagation

/- Eliminate the unknown amplitude in the incoming signal. Multiplying
through by axisFactor keeps this identity valid even at its zeros. -/
section Inversion

variable {L b s t x K B r δ : ℝ} {M : Model L} {U : Tilt M} {g : ℝ → ℝ → Row}

def adjRows (c : Rates) (p v : Triple) : Fin 3 → Fin 4 → ℝ :=
  let m := p 0+p 2-p 1
  let k := m/(4*p 0)
  let a := v 0-v 1
  ![![-k*v 1,k*v 0,0,-4*k*a*c.d],
    ![(v 1-v 2)/4,(v 2-v 0)/4,a/4,-a*(c.m+c.n)],
    ![0,0,0,a*m]]

def mismatch (c : Rates) (p v : Triple) (P : ℝ) : Fin 4 → ℝ :=
  let e := fun i => midFeed c p i-P*v i
  ![e 0,e 1,e 2,p 0-p 2]

lemma adj_inverse (c : Rates) (p v : Triple) (P : ℝ) (hp : p 0 ≠ 0) (i : Fin 3) :
    dotProduct (adjRows c p v i) (mismatch c p v P) =
    (p 0+p 2-p 1)*(v 0-v 1)*(![c.a-c.d,c.m-c.n,p 0-p 2] : Triple) i := by
  fin_cases i <;> simp [adjRows,mismatch,midFeed,dotProduct,Fin.sum_univ_succ] <;>
    field_simp <;> ring_nf
  simp

lemma adj_uniform (U : Tilt M) (w : Axis M s) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t ∈ Icc 0 L, ∀ i j, |adjRows (M.rate t) (U.p t) (axisRow w t) i j| ≤ A := by
  have m := (M.allowed.m_pos.1 0).continuous
  have n := (M.allowed.n_pos.1 0).continuous
  have d := (M.allowed.d_pos.1 0).continuous
  have p := fun i => (U.smooth i 0).continuous
  have x : Continuous (fun t => w.x (s-t)) :=
    (continuous_iff_continuousAt.mpr (fun u => (w.dx u).continuousAt)).comp
      (continuous_const.sub continuous_id)
  have y : Continuous (fun t => w.y (s-t)) :=
    (continuous_iff_continuousAt.mpr (fun u => (w.dy u).continuousAt)).comp
      (continuous_const.sub continuous_id)
  have z : Continuous (fun t => w.z (s-t)) :=
    (continuous_iff_continuousAt.mpr (fun u => (w.dz u).continuousAt)).comp
      (continuous_const.sub continuous_id)
  have r : ContinuousOn (fun t => (U.p t 0+U.p t 2-U.p t 1)/(4*U.p t 0)) (Icc 0 L) :=
    (((p 0).add (p 2)).sub (p 1)).continuousOn.div (continuous_const.mul (p 0)).continuousOn
      (fun _ h => (mul_pos (by norm_num) (U.posA h)).ne')
  obtain ⟨A,ha,a⟩ := uniform_family (isCompact_Icc (a := 0) (b := L))
    (fun i : Fin 3 × Fin 4 => fun t => adjRows (M.rate t) (U.p t) (axisRow w t) i.1 i.2)
    (by
      rintro ⟨i,j⟩
      have cx := x.continuousOn (s := Icc 0 L)
      have cy := y.continuousOn (s := Icc 0 L)
      have cd := d.continuousOn (s := Icc 0 L)
      fin_cases i <;> fin_cases j <;> simp [adjRows,axisRow] <;>
        first | exact (r.mul cy).neg | exact r.mul cx |
          exact (((continuousOn_const.mul r).mul (cx.sub cy)).mul cd).neg |
          apply Continuous.continuousOn; fun_prop)
  exact ⟨A,ha,fun t ht i j => a t ht (i,j)⟩

def invCost (A K Z s : ℝ) := 4*A*(K+recoveryCost K Z s)

lemma Packet.inverse_bound (d : Packet U b s K B r δ) (T : FrontTest U b s B δ g)
    (w : Axis M s) (hp : U.p s 0 = U.p s 2)
    {A : ℝ} (pa : 1 ≤ A) (a : ∀ i j, |adjRows (M.rate b) (U.p b) (axisRow w b) i j| ≤ A) :
    r * |axisFactor U w (s-b)| ≤ invCost A K (clock M s) s := by
  have k := d.pk
  have hr := d.pr
  have ps := d.size
  have ia := d.time (left_mem_Icc.mpr d.base.2)
  let C := recoveryCost K (clock M s) s
  have cp : 0 < C := recovery_pos k _ _
  obtain ⟨P,p⟩ := d.recover_signal T w
  have l : |U.p b 0-U.p b 2| ≤ K*(delta3 U b/r) := by
    have h := d.bias_bound hp (left_mem_Icc.mpr d.base.2)
    simpa [E,bias,mul_div_assoc] using h
  have u (i) : |midFeed (M.rate b) (U.p b) i-P*axisRow w b i| ≤ (K+C)*(delta3 U b/r) :=
    (p i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left k.le) (by positivity))
  have z : ∀ j, |mismatch (M.rate b) (U.p b) (axisRow w b) P j| ≤ (K+C)*(delta3 U b/r) := by
    intro j
    fin_cases j
    · exact u 0
    · exact u 1
    · exact u 2
    · exact l.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right cp.le) (by positivity))
  have pos : 0 < invCost A K (clock M s) s := by
    change 0 < 4*A*(K+C)
    have := zero_lt_one.trans_le pa
    positivity
  have v : ‖axisFactor U w (s-b) • defect U b 0‖ ≤ invCost A K (clock M s) s*(delta3 U b/r) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ invCost A K (clock M s) s*
      (delta3 U b/r))).mpr
    intro i
    have h := dot_major _ _ (a i) z
    rw [adj_inverse _ _ _ _ (U.posA ia).ne'] at h
    simp only [Fintype.card_fin,Nat.cast_ofNat] at h
    simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,axisFactor,
      defect,sub_zero,sub_sub_cancel]
    refine h.trans ?_
    change (4:ℝ)*(A*((K+C)*(delta3 U b/r))) ≤ 4*A*(K+C)*(delta3 U b/r)
    apply le_of_eq; ring
  rw [norm_smul,Real.norm_eq_abs] at v
  change |axisFactor U w (s-b)| * delta3 U b ≤ _ at v
  rw [← mul_div_assoc,le_div_iff₀ hr,mul_right_comm,mul_comm _ r] at v
  exact le_of_mul_le_mul_right v ps

end Inversion

section Conclusion

variable {L b s t x K B r δ : ℝ} {M : Model L} {U : Tilt M}

lemma at_peak (hs : s ≤ L) (est : Estimates U B K)
    (hx : x ∈ Ioo 0 s) (hr : large K ≤ r) (peak : Peak (defect U s) x (K*K*r)) :
    ∃ δ, Nonempty (Packet U (s-x) s K B r δ) := by
  have k := zero_lt_one.trans_le est.one
  have pr : 0 < r := lt_of_lt_of_le (by unfold large; positivity) hr
  have ps : 0 < delta3 U (s-x) := by
    simpa [delta3,defect] using norm_pos_iff.mpr peak.1
  let a := delta3 U (s-x) * Real.exp (K*r*(clock M (s-x)-clock M s))
  have pa : 0 < a := mul_pos ps (Real.exp_pos _)
  refine ⟨a/r,⟨⟨⟨sub_pos.mpr hx.2,sub_le_self _ hx.1.le⟩,hs,est,hr,ps,?_,
    (div_mul_cancel₀ a pr.ne').le,div_pos pa pr⟩⟩⟩
  intro t ht
  have y := peak.2 (s-t) ⟨sub_nonneg.mpr ht.2,by linarith [ht.1]⟩
  rw [show K*K*r*(s-t-x) = K*(K*r)*(s-x-t) by ring] at y
  simpa only [delta3,defect,sub_zero,sub_sub_cancel] using y

lemma no_terminal (U : Tilt M) (hs : s ∈ Ioo 0 L)
    (ha : (M.rate s).a = (M.rate s).d) (hm : (M.rate s).m = (M.rate s).n)
    (hp : U.p s 0 = U.p s 2)
    {S : Set ℝ} (sp : Spacings S)
    (term : ∀ r : ℝ, 0 < r → Terminal (M.rate s) r (M.P r s)) : False := by
  obtain ⟨w⟩ := axis_exists M s
  obtain ⟨B,_,tests⟩ := front_tests U hs hp sp term
  obtain ⟨K,est⟩ := estimates_exists U B
  obtain ⟨A,pa,adj⟩ := adj_uniform U w
  apply terminal_excludes U w hs ha hm hp
  intro H hH
  have pk := zero_lt_one.trans_le est.one
  refine ⟨max (K*K*large K) (K*K*invCost A K (clock M s) s),
    lt_of_lt_of_le (by unfold large; positivity) (le_max_left _ _),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hH.2] with x hx
  intro l hl peak
  let r := l/(K*K)
  have hr : large K ≤ r := (le_div_iff₀ (mul_pos pk pk)).mpr
    ((mul_comm _ _).le.trans ((le_max_left _ _).trans hl))
  have e : K*K*r = l := mul_div_cancel₀ l (mul_pos pk pk).ne'
  rw [← e] at peak ⊢
  obtain ⟨δ,⟨d⟩⟩ := at_peak hs.2.le est (show x ∈ Ioo 0 s from
    ⟨hH.1.trans_lt hx.1,hx.2⟩) hr peak
  obtain ⟨g,T⟩ := tests (s-x) d.base δ d.pos
  have z := d.inverse_bound T w hp pa (adj (s-x) (d.time (left_mem_Icc.mpr d.base.2)))
  rw [sub_sub_cancel] at z
  rw [mul_assoc (K*K)]
  exact (mul_le_mul_of_nonneg_left z (mul_pos pk pk).le).trans (le_max_right _ _)

end Conclusion

/-- D. Full smooth identification, including equal community rates, tangencies,
and histories with linearly dependent single-position density curves.
Only the two chromosomes initially in A are observed. -/
theorem smooth_identification {L : ℝ} (hL : 0 < L) (M N : Model L)
    (S : Set ℝ) (hS : Spacings S) (hdata : ∀ r ∈ S, SameLaw M N r) :
    Set.EqOn M.rate N.rate (Set.Icc 0 L) := by
  obtain ⟨U⟩ := tilt_exists M
  apply smooth_reduction hL hS hdata U
  intro s hs ha hm hp hterminal
  exact no_terminal U hs ha hm hp hS hterminal

end LinkedAncestry
