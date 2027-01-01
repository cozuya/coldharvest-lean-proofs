module
public import Mathlib
public import LinkedAncestry
@[expose] public section
noncomputable section

namespace AncestrySteps

open LinkedAncestry

/-- The original history `h` and its representative `c` on half-open
constant pieces. The finite set B contains the possible exceptional times
and the right endpoints of the pieces. No value at L affects the law. -/
def StepRates (L : ℝ) (h c : ℝ → Rates) : Prop :=
  ∃ B : Set ℝ, B.Finite ∧
    (∀ t ∈ Set.Ico 0 L, t ∉ B → h t = c t) ∧
    (∀ s ∈ Set.Ico 0 L, ∃ b ∈ B, s < b ∧ b ≤ L ∧
      ∀ t ∈ Set.Ico s b, c t = c s)

/-- A piecewise constant history with the continuous solutions of the
forward and backward equations at the observed spacing. The equations
use the rates of the piece immediately to the right of each time. -/
structure StepModel (L r : ℝ) (h : ℝ → Rates) where
  rate : ℝ → Rates
  steps : StepRates L h rate
  positive : ∀ t ∈ Set.Ico 0 L, 0 < (rate t).a ∧ 0 < (rate t).d ∧
    0 < (rate t).m ∧ 0 < (rate t).n ∧ 0 < (rate t).q
  U : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  V : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  P : ℝ → Fin 15 → ℝ
  U_cont : ∀ i j, Continuous (fun t => U t i j)
  V_cont : ∀ i j, Continuous (fun t => V t i j)
  P_cont : ∀ i, Continuous (fun t => P t i)
  U_zero : U 0 = 1
  V_zero : V 0 = 1
  P_zero : P 0 = fun i => if i = 0 then 1 else 0
  U_eq : ∀ t ∈ Set.Ico 0 L, ∀ i j,
    HasDerivWithinAt (fun s => U s i j) ((U t * pairQ (rate t)) i j)
      (Set.Ici t) t
  V_eq : ∀ t ∈ Set.Ico 0 L, ∀ i j,
    HasDerivWithinAt (fun s => V s i j) (-(pairQ (rate t) * V t) i j)
      (Set.Ici t) t
  P_eq : ∀ t ∈ Set.Ico 0 L, ∀ y : Fin 15 → ℝ,
    HasDerivWithinAt (fun s => dotProduct (P s) y)
      (dotProduct (P t) (linkedQ (rate t) r y)) (Set.Ici t) t

/-- The three single-position densities for a step history. -/
def stepPairDensity {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (t : ℝ) :=
  (M.U t).mulVec (hazard (M.rate t))

/-- Density for both positions resolving simultaneously. -/
def stepSimultaneous {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (t : ℝ) : ℝ :=
  M.P t 0 * (M.rate t).a + M.P t 2 * (M.rate t).d

/-- Density for resolution at s and t, for either specified order, s < t. -/
def stepOrdered {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (s t : ℝ) : ℝ :=
  dotProduct (M.P s) (firstExit (M.rate s)
    ((M.V s).mulVec (stepPairDensity M t)))

/-- Density for one specified position resolving at s and the other later than L. -/
def stepOneLater {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) (s : ℝ) : ℝ :=
  dotProduct (M.P s) (firstExit (M.rate s)
    (Matrix.mulVec (M.V s * M.U L) (fun _ => 1)))

/-- Probability that both positions resolve later than L. -/
def stepBothLater {L r : ℝ} {h : ℝ → Rates} (M : StepModel L r h) : ℝ :=
  ∑ i : Fin 15, M.P L i

/-- Equality of the four components of the censored joint law, using the
right-continuous versions of the densities on their open domains. -/
def SameStepLaw {L r : ℝ} {h k : ℝ → Rates}
    (M : StepModel L r h) (N : StepModel L r k) : Prop :=
  (∀ t ∈ Set.Ioo 0 L, stepSimultaneous M t = stepSimultaneous N t) ∧
  (∀ s t : ℝ, 0 < s → s < t → t < L → stepOrdered M s t = stepOrdered N s t) ∧
  (∀ s ∈ Set.Ioo 0 L, stepOneLater M s = stepOneLater N s) ∧
  stepBothLater M = stepBothLater N

open Set Metric Filter
open scoped NNReal Topology
set_option maxHeartbeats 1200000
variable {L r : ℝ} {h k : ℝ → Rates}

section Perturbation

abbrev Input := ℝ × Array3 × ℝ

/- Solve on symmetric intervals and use uniqueness on overlaps to obtain a global smooth solution. -/
lemma solveField (A : Input → Array3) (hA : ∀ k : ℕ, ContDiff ℝ k A)
    (K : ℝ≥0) (bd : ∀ p, ‖A p‖ ≤ K) (lip : LipschitzWith K A)
    (x : Array3) {u : ℝ → ℝ} (hu : SmoothCurve u) :
    ∃ f : ℝ → Array3, f 0 = x ∧ (∀ k : ℕ, ContDiff ℝ k f) ∧
      ∀ t, HasDerivAt f (A (t,f t,u t)) t := by
  let F := fun t y => A (t,y,u t)
  have hl (t : ℝ) : LipschitzWith K (F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    simpa [Prod.dist_eq, max_eq_left dist_nonneg, max_eq_right dist_nonneg] using
      lip.dist_le_mul (t,y,u t) (t,z,u t)
  have loc (s : ℝ) : ∃ g, g 0 = x ∧ ∀ t ∈ Ioo (-(|s|+1)) (|s|+1),
      HasDerivAt g (F t (g t)) t := by
    let T : ℝ≥0 := ‖s‖₊ + 1
    let a : Icc (-(|s|+1)) (|s|+1) := ⟨0,by constructor <;> linarith [abs_nonneg s]⟩
    have pl : IsPicardLindelof F a x (K*T) 0 K K := by
      constructor
      · exact fun t _ => (hl t).lipschitzOnWith
      · exact fun y _ => ((hA 0).continuous.comp
          (continuous_id.prodMk (continuous_const.prodMk (hu 0).continuous))).continuousOn
      · exact fun t _ y _ => bd _
      · simp [a,T,Real.norm_eq_abs]
    obtain ⟨g,hg,dg⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨g,hg,fun t ht => (dg t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose g hg dg using loc
  let f := fun t => g t t
  have df : ∀ t, HasDerivAt f (A (t,f t,u t)) t := by
    intro t
    have tt : t ∈ Ioo (-(|t|+1)) (|t|+1) := by
      rw [mem_Ioo, ← abs_lt]; linarith
    apply (dg t t tt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds tt.1 tt.2] with s hs
    let b := min (|s|+1) (|t|+1)
    have bs : b ≤ |s|+1 := min_le_left _ _
    have bt : b ≤ |t|+1 := min_le_right _ _
    have bp : 0 < b := by unfold b; positivity
    refine ODE_solution_unique_of_mem_Ioo (v := F) (s := fun _ => univ)
      (fun u _ => (hl u).lipschitzOnWith)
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
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, show deriv f = fun t => A (t,f t,u t) from
      funext fun t => (df t).deriv]
    exact ⟨d,by simp,(hA k).comp (contDiff_id.prodMk (ih.prodMk (hu k)))⟩

/- Compact support gives uniform bounds on the field and its derivative.
Gronwall then controls the state using only the uniform error in the input. -/
lemma stableField (A : Input → Array3) (hA : ∀ k : ℕ, ContDiff ℝ k A)
    (hc : HasCompactSupport A) (V : ℝ → Array3) (m : ℝ → ℝ)
    (dv : ∀ t ∈ Icc 0 L, HasDerivAt V (A (t,V t,m t)) t)
    {ρ : ℝ} (hp : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u, SmoothCurve u → (∀ t ∈ Icc 0 L, |u t - m t| < ε) →
      ∃ f : ℝ → Array3, f 0 = V 0 ∧ (∀ k : ℕ, ContDiff ℝ k f) ∧
        ∀ t ∈ Icc 0 L, HasDerivAt f (A (t,f t,u t)) t ∧
          dist (t,f t,u t) (t,V t,m t) ≤ ρ := by
  obtain ⟨C,hC,hb⟩ := hc.exists_bound_iteratedFDeriv (contDiff_infty.mpr hA) 1
  let K : ℝ≥0 := ⟨C,hC⟩
  have lip : LipschitzWith K A := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hA 1).differentiable (by simp))
    intro p
    change ‖fderiv ℝ A p‖ ≤ C
    rw [← norm_iteratedFDeriv_one]
    exact hb _ le_rfl _
  have ct : Continuous (fun e => gronwallBound 0 C (C*e) L) :=
    (gronwallBound_continuous_ε 0 C L).comp (continuous_const.mul continuous_id)
  have ev := ct.continuousAt (x := 0) (gt_mem_nhds
    (show gronwallBound 0 C (C*0) L < ρ by simpa [gronwallBound_ε0_δ0] using hp))
  obtain ⟨ε,he,hg⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds hp).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).and
    (Eventually.filter_mono nhdsWithin_le_nhds (eventually_of_mem ev fun _ h => h))).exists
  refine ⟨ε,he.1,?_⟩
  intro u hu hs
  obtain ⟨f,hf,sf,df⟩ := solveField A hA K
    (fun p => by rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hb 0 (by decide) p)
    lip (V 0) hu
  let Y := fun t => f t - V t
  let Z := fun t => A (t,f t,u t) - A (t,V t,m t)
  have dy : ∀ t ∈ Icc 0 L, HasDerivAt Y (Z t) t := fun t ht => (df t).sub (dv t ht)
  have b : ∀ t ∈ Ico 0 L, ‖Z t‖ ≤ C * ‖Y t‖ + C*ε := by
    intro t ht
    have e := lip.dist_le_mul (t,f t,u t) (t,V t,m t)
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_eq_norm,dist_eq_norm,Real.dist_eq] at e
    rw [← mul_add]
    have ep : 0 < ε := he.1
    exact e.trans (mul_le_mul_of_nonneg_left (max_le (by positivity)
      (max_le (le_add_of_nonneg_right ep.le)
        ((hs t (Ico_subset_Icc_self ht)).le.trans (le_add_of_nonneg_left (norm_nonneg _))))) hC)
  refine ⟨f,hf,sf,fun t ht => ⟨df t,?_⟩⟩
  have e := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t ht => (dy t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (show ‖Y 0‖ ≤ 0 by simp [Y,hf]) b t ht
  rw [sub_zero] at e
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,dist_eq_norm,Real.dist_eq]
  exact max_le hp.le (max_le (e.trans ((gronwallBound_mono le_rfl
    (mul_nonneg hC (le_of_lt he.1)) hC ht.2).trans (le_of_lt hg)))
    ((hs t ht).le.trans (le_of_lt he.2)))
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
/- The state is the inverse fundamental matrix. Apply it to the observed density
and its derivative to obtain Z and the middle coordinate W. -/
def back (M : Model L) (t : ℝ) : Array3 := fun i j => M.V t i j
def base (M : Model L) (t : ℝ) : Input := (t,back M t,(M.rate t).m)
def Z (M : Model L) (x : Input) := (Matrix.of x.2.1).mulVec (pairDensity M x.1)
def W (M : Model L) (x : Input) := dotProduct (x.2.1 1) (pointD (pairDensity M) x.1)
def gap (M : Model L) (x : Input) := Z M x 0 - Z M x 1
def numer (M : Model L) (x : Input) := W M x - x.2.2 * (Z M x 2 - Z M x 1)
def region (M : Model L) : Set Input :=
  {x | 0 < Z M x 0 ∧ 0 < Z M x 2 ∧ 0 < x.2.2 ∧ 0 < gap M x ∧ 0 < numer M x}
def den (M : Model L) (χ : Input → ℝ) (x : Input) :=
  χ x * gap M x + (1 - χ x)
def ratesAt (M : Model L) (χ : Input → ℝ) (x : Input) : Rates :=
  ⟨Z M x 0,Z M x 2,x.2.2,numer M x / den M χ x,(M.rate x.1).q⟩
def rhs (M : Model L) (χ : Input → ℝ) (x : Input) : Array3 :=
  fun i j => χ x * (-(pairQ (ratesAt M χ x) * Matrix.of x.2.1) i j)

variable (M : Model L)
lemma Zsmooth (i : Fin 3) (k : ℕ) : ContDiff ℝ k (fun x => Z M x i) := by
  change ContDiff ℝ k (fun x : Input => ∑ j, x.2.1 i j * pairDensity M x.1 j)
  exact ContDiff.sum fun j _ => ContDiff.mul (by fun_prop) ((density_smooth M j k).comp contDiff_fst)

lemma nsmooth (k : ℕ) : ContDiff ℝ k (numer M) := by
  refine ContDiff.sub ?_ (ContDiff.mul (by fun_prop) ((Zsmooth M 2 k).sub (Zsmooth M 1 k)))
  unfold W dotProduct
  exact ContDiff.sum fun j _ => ContDiff.mul (by fun_prop)
    (((density_smooth M j).next k).comp contDiff_fst)

lemma baseValues (hL : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    Z M (base M t) = hazard (M.rate t) ∧
      numer M (base M t) = (M.rate t).n * (M.rate t).a := by
  have z : Z M (base M t) = hazard (M.rate t) := by
    change (M.V t).mulVec ((M.U t).mulVec (hazard (M.rate t))) = _
    rw [Matrix.mulVec_mulVec,inv_pair M hL ht,Matrix.one_mulVec]
  have w : W M (base M t) = mixedHazard M t 1 := by
    have e : pointD (pairDensity M) t = (M.U t).mulVec (mixedHazard M t) :=
      funext fun i => (density_deriv M ht i).deriv
    change (M.V t).mulVec (pointD (pairDensity M) t) 1 = _
    rw [e,Matrix.mulVec_mulVec,inv_pair M hL ht,Matrix.one_mulVec]
  refine ⟨z,?_⟩
  rw [numer,z,w,middle_value]
  simp [base,hazard]

/- Choose the cutoff before varying the input. It is one on a closed neighborhood
of the original trajectory and vanishes outside the bounded region of valid rates. -/
lemma cutoff (hL : 0 < L) :
    ∃ χ : Input → ℝ, (∀ k : ℕ, ContDiff ℝ k χ) ∧ HasCompactSupport (rhs M χ) ∧
      (∀ x, den M χ x ≠ 0) ∧ ∃ ρ : ℝ, 0 < ρ ∧
        ∀ t ∈ Icc 0 L, ∀ x, dist x (base M t) ≤ ρ → χ x = 1 ∧ x ∈ region M := by
  have cb : Continuous (base M) := continuous_id.prodMk
    ((continuous_pi fun i => continuous_pi fun j => (M.V_smooth i j 0).continuous).prodMk
      (M.allowed.m_pos.1 0).continuous)
  have hk := isCompact_Icc.image (s := Icc 0 L) cb
  obtain ⟨B,hB⟩ := hk.isBounded.subset_ball 0
  have op : IsOpen (region M) :=
    (isOpen_lt continuous_const (Zsmooth M 0 0).continuous).inter
      ((isOpen_lt continuous_const (Zsmooth M 2 0).continuous).inter
      ((isOpen_lt continuous_const (continuous_snd.snd)).inter
      ((isOpen_lt continuous_const ((Zsmooth M 0 0).sub (Zsmooth M 1 0)).continuous).inter
      (isOpen_lt continuous_const (nsmooth M 0).continuous))))
  have incl : base M '' Icc 0 L ⊆ region M ∩ ball 0 B := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨?_,hB ⟨t,ht,rfl⟩⟩
    obtain ⟨z,n⟩ := baseValues M hL ht
    have a := M.allowed.a_pos.2 t ht
    simp only [region,mem_ofPred_eq,gap,z,n]
    exact ⟨a,M.allowed.d_pos.2 t ht,M.allowed.m_pos.2 t ht,
      by simpa [hazard] using a,mul_pos (M.allowed.n_pos.2 t ht) a⟩
  obtain ⟨ρ,hρ,hi⟩ := hk.exists_cthickening_subset_open (op.inter isOpen_ball) incl
  obtain ⟨χ,hχ,hv,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (op.inter isOpen_ball) isClosed_cthickening hi
  have hx (x : Input) (h : χ x ≠ 0) : x ∈ region M ∩ ball 0 B := hs ▸
    (show x ∈ Function.support χ from h)
  refine ⟨χ,contDiff_infty.mp hχ,?_,?_,ρ,hρ,?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : Input) B)
    intro x h
    have e : χ x = 0 := Classical.byContradiction fun hn => h (ball_subset_closedBall (hx x hn).2)
    funext i j
    simp [rhs,e]
  · intro x
    by_cases e : χ x = 0
    · simp [den,e]
    have b := hv (mem_range_self x)
    exact (add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne b.1 (Ne.symm e))
      (hx x e).1.2.2.2.1) (sub_nonneg.mpr b.2)).ne'
  · intro t ht x h
    have u := mem_cthickening_of_dist_le x (base M t) ρ _ (mem_image_of_mem (base M) ht) h
    exact ⟨(he x).mp u,(hi u).1⟩

variable {χ : Input → ℝ}
lemma smoothN (sc : ∀ k : ℕ, ContDiff ℝ k χ) (nd : ∀ x, den M χ x ≠ 0) (k : ℕ) :
    ContDiff ℝ k (fun x => (ratesAt M χ x).n) :=
  (nsmooth M k).div (((sc k).mul ((Zsmooth M 0 k).sub
    (Zsmooth M 1 k))).add (contDiff_const.sub (sc k))) nd

lemma smoothRhs (sc : ∀ k : ℕ, ContDiff ℝ k χ) (nd : ∀ x, den M χ x ≠ 0) (k : ℕ) :
    ContDiff ℝ k (rhs M χ) := by
  have p (i j : Fin 3) : ContDiff ℝ k (fun x => pairQ (ratesAt M χ x) i j) := by
    have a : ContDiff ℝ k (fun x => (ratesAt M χ x).a) := Zsmooth M 0 k
    have d : ContDiff ℝ k (fun x => (ratesAt M χ x).d) := Zsmooth M 2 k
    have m : ContDiff ℝ k (fun x => (ratesAt M χ x).m) := contDiff_snd.snd
    have n := smoothN M sc nd k
    fin_cases i <;> fin_cases j <;> simp [pairQ] <;> fun_prop
  unfold rhs
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply,Matrix.of_apply]
  exact (sc k).mul (ContDiff.sum fun l _ => (p i l).mul (by fun_prop)).neg

/- Opposite forward and backward equations give a constant product, even across jumps. -/
lemma productFixed {a b : ℝ} (U V : ℝ → Mat) (Q : ℝ → Mat)
    (cu : ∀ i j, Continuous (fun t => U t i j))
    (cv : ∀ i j, Continuous (fun t => V t i j))
    (du : ∀ t ∈ Ico a b, ∀ i j, HasDerivWithinAt (fun s => U s i j)
      ((U t * Q t) i j) (Ici t) t)
    (dv : ∀ t ∈ Ico a b, ∀ i j, HasDerivWithinAt (fun s => V s i j)
      (-(Q t * V t) i j) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc a b) : U t * V t = U a * V a := by
  ext i j
  refine constant_of_has_deriv_right_zero (f := fun s => (U s * V s) i j)
    (continuous_finsetSum Finset.univ (fun k _ => (cu i k).mul (cv k j))).continuousOn ?_ t ht
  intro s hs
  have e := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun k _ =>
    (du s hs i k).fun_mul (dv s hs k j))
  rw [Finset.sum_add_distrib] at e
  simp only [mul_neg,Finset.sum_neg_distrib, ← Matrix.mul_apply, mul_assoc, add_neg_cancel] at e
  exact e

/- The quotient defining the new rate n sets the derivative of the middle coordinate to zero. -/
lemma middleFixed (u : ℝ → ℝ) (f : ℝ → Array3) (hf : f 0 = back M 0)
    (sf : ∀ k : ℕ, ContDiff ℝ k f)
    (df : ∀ t ∈ Icc 0 L, HasDerivAt f (rhs M χ (t,f t,u t)) t)
    (hc : ∀ t ∈ Icc 0 L, χ (t,f t,u t) = 1 ∧ (t,f t,u t) ∈ region M)
    {t : ℝ} (ht : t ∈ Icc 0 L) : Z M (t,f t,u t) 1 = 0 := by
  let y := fun t => Z M (t,f t,u t) 1
  have cy : Continuous y := by
    change Continuous fun t => ∑ j, f t 1 j * pairDensity M t j
    exact continuous_finsetSum Finset.univ fun j _ =>
      (continuous_apply j |>.comp ((continuous_apply 1).comp (sf 0).continuous)).mul
        (density_smooth M j 0).continuous
  have dy : ∀ s ∈ Ico 0 L, HasDerivWithinAt y 0 (Ici s) s := by
    intro s hs
    let x : Input := (s,f s,u s)
    have hi := Ico_subset_Icc_self hs
    have e : χ x = 1 := (hc s hi).1
    have b : gap M x ≠ 0 := (hc s hi).2.2.2.2.1.ne'
    let Q := pairQ (ratesAt M χ x)
    have d : ∀ j, HasDerivAt (fun t => f t 1 j) (-(Q * Matrix.of (f s)) 1 j) s := by
      intro j
      have a := hasDerivAt_pi.mp (hasDerivAt_pi.mp (df s hi) 1) j
      change HasDerivAt _ (rhs M χ x 1 j) _ at a
      rw [rhs,e,one_mul] at a
      exact a
    have a := row_deriv (x := fun t => f t 1) (y := pairDensity M)
      (v := pointD (pairDensity M) s) d (fun j => ((density_smooth M j).diff s).hasDerivAt)
    have z : dotProduct (fun j => -(Q * Matrix.of (f s)) 1 j) (pairDensity M s)
        + W M x = 0 := by
      change (-(Q * Matrix.of (f s))).mulVec (pairDensity M s) 1 + _ = _
      rw [Matrix.neg_mulVec,← Matrix.mulVec_mulVec]
      change -(Q.mulVec (Z M x) 1) + _ = _
      have hden : den M χ x = gap M x := by simp [den,e]
      simp [Q,pairQ,ratesAt,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hden,numer]
      field_simp
      unfold gap
      ring
    change HasDerivWithinAt y _ _ _
    rw [← z]
    exact a.hasDerivWithinAt
  have ini : y 0 = 0 := by
    change (Matrix.of (f 0)).mulVec (pairDensity M 0) 1 = 0
    rw [hf,density_zero]
    change (M.V 0).mulVec _ 1 = _
    rw [M.V_zero,Matrix.one_mulVec]
    rfl
  exact (constant_of_has_deriv_right_zero cy.continuousOn dy t ht).trans ini

/-- A. Every sufficiently small smooth uniform perturbation of the movement
rate from A can be realized while preserving all three one-position densities. -/
theorem single_position {L : ℝ} (hL : 0 < L) (M : Model L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ mStar : ℝ → ℝ, SmoothCurve mStar →
      (∀ t ∈ Set.Icc 0 L, |mStar t - (M.rate t).m| < ε) →
      ∃ N : Model L, (∀ t : ℝ, (N.rate t).m = mStar t) ∧
        (∀ t : ℝ, (N.rate t).q = (M.rate t).q) ∧
        Set.EqOn (pairDensity N) (pairDensity M) (Set.Icc 0 L) := by
  obtain ⟨χ,sc,hc,nd,ρ,hρ,near⟩ := cutoff M hL
  have dv : ∀ t ∈ Icc 0 L, HasDerivAt (back M) (rhs M χ (base M t)) t := by
    intro t ht
    have e := (near t ht _ (dist_self _ |>.le.trans hρ.le)).1
    obtain ⟨z,n⟩ := baseValues M hL ht
    have eq : ratesAt M χ (base M t) = M.rate t := by
      have a := M.allowed.a_pos.2 t ht
      simp [ratesAt,den,gap,e,z,n,hazard,mul_div_cancel_right₀ _ a.ne']
      rfl
    apply hasDerivAt_pi.mpr
    intro i
    apply hasDerivAt_pi.mpr
    intro j
    rw [rhs,e,one_mul,eq]
    exact M.V_eq t ht i j
  obtain ⟨ε,he,sol⟩ := stableField _ (smoothRhs M sc nd) hc (back M)
    (fun t => (M.rate t).m) dv hρ
  refine ⟨ε,he,?_⟩
  intro u hu hs
  obtain ⟨f,hf,sf,df⟩ := sol u hu hs
  let x := fun t => (t,f t,u t)
  have sx (k : ℕ) : ContDiff ℝ k x := contDiff_id.prodMk ((sf k).prodMk (hu k))
  have eq (t) (ht : t ∈ Icc 0 L) := near t ht (x t) (df t ht).2
  have ad : Admissible L (fun t => ratesAt M χ (x t)) := by
    refine ⟨⟨fun k => (Zsmooth M 0 k).comp (sx k),fun t ht => (eq t ht).2.1⟩,
      ⟨fun k => (Zsmooth M 2 k).comp (sx k),fun t ht => (eq t ht).2.2.1⟩,
      ⟨hu,fun t ht => (eq t ht).2.2.2.1⟩,
      ⟨fun k => (smoothN M sc nd k).comp (sx k),?_⟩,M.allowed.q_pos⟩
    intro t ht
    have b := (eq t ht).2.2.2.2
    apply div_pos b.2
    simpa [den,(eq t ht).1] using b.1
  obtain ⟨N,hn⟩ := (models_exist L hL).2 _ ad
  refine ⟨N,fun t => by rw [hn]; rfl,fun t => by rw [hn]; rfl,?_⟩
  intro t ht
  have inv := productFixed (a := 0) (b := L) N.U (fun s => Matrix.of (f s))
    (fun s => pairQ (N.rate s)) (fun i j => (N.U_smooth i j 0).continuous)
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp (sf 0).continuous))
    (fun s hs i j => (N.U_eq s (Ico_subset_Icc_self hs) i j).hasDerivWithinAt)
    (by
      intro s h i j
      have hi := Ico_subset_Icc_self h
      have d := hasDerivAt_pi.mp (hasDerivAt_pi.mp (df s hi).1 i) j
      change HasDerivAt _ (rhs M χ (x s) i j) s at d
      rw [rhs,(eq s hi).1,one_mul] at d
      rw [hn]
      exact d.hasDerivWithinAt) ht
  rw [N.U_zero,one_mul,hf] at inv
  change N.U t * Matrix.of (f t) = M.V 0 at inv
  rw [M.V_zero] at inv
  have hz : hazard (N.rate t) = Z M (x t) := by
    rw [hn]
    funext i
    fin_cases i
    · rfl
    · exact (middleFixed M u f hf sf (fun s h => (df s h).1) eq ht).symm
    · rfl
  change (N.U t).mulVec (hazard (N.rate t)) = _
  rw [hz]
  change (N.U t).mulVec ((Matrix.of (f t)).mulVec (pairDensity M t)) = _
  rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]

end Perturbation

section Identification

variable (M : StepModel L r h) (N : StepModel L r k)
abbrev Col := Fin 15 → ℝ
abbrev TestMap := Triple →ₗ[ℝ] Col
def J (c : Rates) : TestMap where
  toFun := firstExit c
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [firstExit] <;> ring
  map_smul' := by
    intro a x
    funext i
    fin_cases i <;> simp [firstExit] <;> ring

/- Differentiating an exit test acts on both the linked row and the backward matrix. -/
def nextTest (c : Rates) (r : ℝ) (B : TestMap) :=
  (linkedLinear c r).comp B - B.comp (pairQ c).mulVecLin

def obs (B : TestMap) (v : Triple) (s : ℝ) :=
  dotProduct (M.P s) (B ((M.V s).mulVec v))

lemma derP {t : ℝ} (ht : t ∈ Ico 0 L) (i : Fin 15) :
    HasDerivWithinAt (fun s => M.P s i)
      (Matrix.vecMul (M.P t) (linkedMatrix (M.rate t) r) i) (Ici t) t := by
  have e := M.P_eq t ht (Pi.single i 1)
  rw [← linked_action, Matrix.dotProduct_mulVec] at e
  simpa using e

lemma contP (v : Col) : Continuous fun t => dotProduct (M.P t) v :=
  continuous_finsetSum Finset.univ fun i _ => (M.P_cont i).mul continuous_const

lemma contU (v : Triple) (i : Fin 3) : Continuous fun t => (M.U t).mulVec v i :=
  continuous_finsetSum Finset.univ fun j _ => (M.U_cont i j).mul continuous_const

lemma derU {t : ℝ} (ht : t ∈ Ico 0 L) (v : Triple) (i : Fin 3) :
    HasDerivWithinAt (fun s => (M.U s).mulVec v i)
      ((M.U t).mulVec ((pairQ (M.rate t)).mulVec v) i) (Ici t) t := by
  rw [Matrix.mulVec_mulVec]
  exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (M.U_eq t ht i j).mul_const (v j)

lemma contObs (B : TestMap) (v : Triple) : Continuous (obs M B v) := by
  have hc : Continuous (fun s => (M.V s).mulVec v) :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ => (M.V_cont i j).mul continuous_const
  exact continuous_finsetSum Finset.univ fun i _ => (M.P_cont i).mul
    ((continuous_apply i).comp (B.continuous_of_finiteDimensional.comp hc))

lemma derObs {t : ℝ} (ht : t ∈ Ico 0 L) (B : TestMap) (v : Triple) :
    HasDerivWithinAt (obs M B v) (obs M (nextTest (M.rate t) r B) v t) (Ici t) t := by
  let w := fun s => (M.V s).mulVec v
  let z := (pairQ (M.rate t)).mulVec (w t)
  have d : HasDerivWithinAt w (-z) (Ici t) t := by
    unfold z w
    rw [Matrix.mulVec_mulVec,← Matrix.neg_mulVec]
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ => (M.V_eq t ht i j).mul_const (v j)
  have e : HasDerivWithinAt (fun s => B (w s)) (-(B z)) (Ici t) t := by
    rw [← map_neg]
    exact B.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t d
  have a := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ =>
    (derP M ht i).fun_mul (hasDerivWithinAt_pi.mp e i))
  rw [Finset.sum_add_distrib] at a
  change HasDerivWithinAt (obs M B v)
    (dotProduct (Matrix.vecMul (M.P t) (linkedMatrix (M.rate t) r)) (B (w t)) +
      dotProduct (M.P t) (-(B z))) (Ici t) t at a
  rw [← Matrix.dotProduct_mulVec,linked_action,← dotProduct_add] at a
  exact a

lemma rightEqual {a b : ℝ} {f g : ℝ → ℝ} {u v : ℝ} (lt : a < b)
    (he : EqOn f g (Ico a b)) (hf : HasDerivWithinAt f u (Ici a) a)
    (hg : HasDerivWithinAt g v (Ici a) a) : u = v := by
  have ev : g =ᶠ[𝓝[≥] a] f := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)]
      with t ht hb using (he ⟨ht,hb⟩).symm
  have d := hf.congr_of_eventuallyEq ev (he ⟨le_rfl,lt⟩).symm
  exact (d.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans (hg.derivWithin (uniqueDiffWithinAt_Ici a))

/- Iterate the right derivative on an open interval and pass to zero by continuity. -/
lemma rightJet {α : Type} {T : ℝ} (hT : 0 < T)
    (F G : α → ℝ → ℝ) (A B : α → α) (p q : α → ℝ)
    (cF : ∀ v, Continuous (F v)) (cG : ∀ v, Continuous (G v))
    (iF : ∀ v, F v 0 = p v) (iG : ∀ v, G v 0 = q v)
    (dF : ∀ v t, t ∈ Ioo 0 T → HasDerivWithinAt (F v) (F (A v) t) (Ici t) t)
    (dG : ∀ v t, t ∈ Ioo 0 T → HasDerivWithinAt (G v) (G (B v) t) (Ici t) t)
    (x y : α) (he : EqOn (F x) (G y) (Ioo 0 T)) (n : ℕ) :
    p (A^[n] x) = q (B^[n] y) := by
  induction n generalizing x y with
  | zero => exact (iF x).symm.trans ((at_left hT (cF x) (cG y) he).trans (iG y))
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply ih
    intro t ht
    exact rightEqual ht.2 (fun s hs => he ⟨ht.1.trans_le hs.1,hs.2⟩)
      (dF x t ht) (dG y t ht)

lemma stepInverse {t : ℝ} (ht : t ∈ Icc 0 L) : M.V t * M.U t = 1 := by
  rw [mul_eq_one_comm,productFixed M.U M.V (fun s => pairQ (M.rate s))
    M.U_cont M.V_cont M.U_eq M.V_eq ht,M.U_zero,M.V_zero,one_mul]

def flatPiece (T : ℝ) := ∀ s ∈ Ioo 0 T, M.rate s = M.rate 0

variable {T : ℝ} (hT : 0 < T) (tl : T ≤ L)
  (fm : flatPiece M T) (fnn : flatPiece N T)

lemma pInit (v : Col) : dotProduct (M.P 0) v = v 0 := by simp [M.P_zero,dotProduct]

lemma validTime {t : ℝ} (ht : t ∈ Ioo 0 T) (tl : T ≤ L) : t ∈ Ico 0 L :=
  ⟨ht.1.le,ht.2.trans_le tl⟩

include hT tl fm fnn in
lemma jetsP (x y : Col) (he : EqOn (fun s => dotProduct (M.P s) x)
    (fun s => dotProduct (N.P s) y) (Ioo 0 T)) (n : ℕ) :
    ((linkedQ (M.rate 0) r)^[n] x) 0 = ((linkedQ (N.rate 0) r)^[n] y) 0 := by
  refine rightJet hT (fun v t => dotProduct (M.P t) v) (fun v t => dotProduct (N.P t) v)
    (linkedQ (M.rate 0) r) (linkedQ (N.rate 0) r) (fun v => v 0) (fun v => v 0)
    (contP M) (contP N) (pInit M) (pInit N) ?_ ?_ x y he n
  · intro v t ht
    rw [← fm t ht]
    exact M.P_eq t (validTime ht tl) v
  · intro v t ht
    rw [← fnn t ht]
    exact N.P_eq t (validTime ht tl) v

include hT tl fm fnn in
lemma jetsU (x y : Triple) (he : EqOn (fun s => (M.U s).mulVec x 0)
    (fun s => (N.U s).mulVec y 0) (Ioo 0 T)) (n : ℕ) :
    ((pairQ (M.rate 0)).mulVec^[n] x) 0 = ((pairQ (N.rate 0)).mulVec^[n] y) 0 := by
  refine rightJet hT (fun v t => (M.U t).mulVec v 0) (fun v t => (N.U t).mulVec v 0)
    (pairQ (M.rate 0)).mulVec (pairQ (N.rate 0)).mulVec (fun v => v 0) (fun v => v 0)
    (fun v => contU M v 0) (fun v => contU N v 0) (by simp [M.U_zero]) (by simp [N.U_zero])
    ?_ ?_ x y he n
  · intro v t ht
    rw [← fm t ht]
    exact derU M (validTime ht tl) v 0
  · intro v t ht
    rw [← fnn t ht]
    exact derU N (validTime ht tl) v 0

variable (data : SameStepLaw M N)

def testJet (c : Rates) (r : ℝ) (n : ℕ) := (nextTest c r)^[n] (J c)

include hT tl fm fnn data in
lemma jetsObs {t : ℝ} (ht : t ∈ Ioo 0 L) (n : ℕ) :
    testJet (M.rate 0) r n (stepPairDensity M t) 0 =
    testJet (N.rate 0) r n (stepPairDensity N t) 0 := by
  let x := stepPairDensity M t
  let y := stepPairDensity N t
  refine rightJet (lt_min hT ht.1) (fun B => obs M B x) (fun B => obs N B y)
    (nextTest (M.rate 0) r) (nextTest (N.rate 0) r) (fun B => B x 0) (fun B => B y 0)
    (fun B => contObs M B x) (fun B => contObs N B y)
    (by simp [obs,pInit,M.V_zero]) (by simp [obs,pInit,N.V_zero])
    ?_ ?_ (J (M.rate 0)) (J (N.rate 0)) ?_ n
  · intro B s hs
    rw [← fm s ⟨hs.1,(lt_min_iff.mp hs.2).1⟩]
    exact derObs M (validTime hs ((min_le_left _ _).trans tl)) B x
  · intro B s hs
    rw [← fnn s ⟨hs.1,(lt_min_iff.mp hs.2).1⟩]
    exact derObs N (validTime hs ((min_le_left _ _).trans tl)) B y
  · intro s hs
    obtain ⟨hsT,hst⟩ := lt_min_iff.mp hs.2
    have e := data.2.1 s t hs.1 hst ht.2
    rw [stepOrdered,stepOrdered,fm s ⟨hs.1,hsT⟩,fnn s ⟨hs.1,hsT⟩] at e
    exact e

lemma nextApply (c : Rates) (B : TestMap) (v : Triple) (i : Fin 15) :
    nextTest c r B v i = linkedQ c r (B v) i - B ((pairQ c).mulVec v) i := rfl

/- The first three tests are triangular. For each new coordinate, the preceding
coordinates of the difference vector have already vanished. -/
lemma testOne (c : Rates) (v : Triple) :
    testJet c r 1 v 0 = 2*r*c.a*c.q*v 0 := by
  simp [testJet,nextApply,J,linkedQ,firstExit]
  ring

set_option maxHeartbeats 5000000 in
lemma testTwo (c : Rates) (v : Triple) (h0 : v 0 = 0) :
    testJet c r 2 v 0 = -(6*r*c.a*c.q*c.m)*v 1 := by
  simp [testJet,Function.iterate_succ_apply',nextApply,J,linkedQ,firstExit,
    dotProduct,Fin.sum_univ_succ,pairQ,h0]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
lemma testThree (c : Rates) (v : Triple) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    testJet c r 3 v 0 = 6*r*c.q*c.m^2*(c.a+c.d)*v 2 := by
  simp [testJet,Function.iterate_succ_apply',nextApply,J,linkedQ,firstExit,
    dotProduct,Fin.sum_univ_succ,pairQ,h0,h1]
  ring

lemma simultaneousTest (t : ℝ) :
    stepSimultaneous M t = dotProduct (M.P t) (diagCol (M.rate t)) := by
  simp [dotProduct, Fin.sum_univ_succ, diagCol, stepSimultaneous]

lemma diagLimit (s : ℝ) (c : Rates) :
    Continuous fun t => dotProduct (M.P s) (firstExit c
      ((M.V s).mulVec ((M.U t).mulVec (hazard c)))) := by
  have cu := continuous_pi (contU M (hazard c))
  have e := (J c).continuous_of_finiteDimensional.comp
    ((M.V s).mulVecLin.continuous_of_finiteDimensional.comp cu)
  exact continuous_finsetSum Finset.univ fun i _ => continuous_const.mul
    ((continuous_apply i).comp e)

include hT tl fm fnn data in
lemma initialRates (hr : 0 < r) : M.rate 0 = N.rate 0 := by
  have hi : (0:ℝ) ∈ Ico 0 L := ⟨le_rfl,hT.trans_le tl⟩
  obtain ⟨ha,hd,hm,hn,hq⟩ := M.positive 0 hi
  have d : ∀ n, dj (M.rate 0) r n = dj (N.rate 0) r n := by
    apply jetsP M N hT tl fm fnn
    intro t ht
    have e := data.1 t ⟨ht.1,ht.2.trans_le tl⟩
    rw [simultaneousTest,simultaneousTest,fm t ht,fnn t ht] at e
    exact e
  have ea : (M.rate 0).a = (N.rate 0).a := d 0
  have e1 (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (M.rate 0).q * (M.U t).mulVec (hazard (M.rate 0)) 0 =
      (N.rate 0).q * (N.U t).mulVec (hazard (N.rate 0)) 0 := by
    have e := jetsObs M N hT tl fm fnn data (t := t) ⟨ht.1,ht.2.trans_le tl⟩ 1
    rw [testOne,testOne,← ea,stepPairDensity,stepPairDensity,fm t ht,fnn t ht,
      mul_assoc (2*r*(M.rate 0).a),mul_assoc (2*r*(M.rate 0).a)] at e
    exact mul_left_cancel₀ (by positivity : 2*r*(M.rate 0).a ≠ 0) e
  have eq : (M.rate 0).q = (N.rate 0).q := by
    have e := at_left hT (continuous_const.mul (contU M (hazard (M.rate 0)) 0))
      (continuous_const.mul (contU N (hazard (N.rate 0)) 0)) (fun t ht => e1 t ht)
    simp [M.U_zero,N.U_zero,hazard,← ea] at e
    exact e.resolve_right ha.ne'
  refine resolve_rates _ _ r hr ha hm hn hd hq ea eq ?_ ?_ (d 4)
  · apply jetsU M N hT tl fm fnn
    intro t ht
    have e := e1 t ht
    rw [← eq] at e
    exact mul_left_cancel₀ hq.ne' e
  · apply jetsP M N hT tl fm fnn
    intro s hs
    have e := at_left hs.2 (diagLimit M s (M.rate 0)) (diagLimit N s (N.rate 0))
      (by
        intro t ht
        have ht' : t ∈ Ioo 0 T := ⟨hs.1.trans ht.1,ht.2⟩
        have g := data.2.1 s t hs.1 ht.1 (ht.2.trans_le tl)
        rw [stepOrdered,stepOrdered,stepPairDensity,stepPairDensity,fm s hs,
          fnn s hs,fm t ht',fnn t ht'] at g
        exact g)
    have is := Ico_subset_Icc_self (validTime hs tl)
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,stepInverse M is,
      stepInverse N is,Matrix.one_mulVec,Matrix.one_mulVec] at e
    exact e

include hT tl fm fnn data in
lemma recoverAll (hr : 0 < r) : EqOn (stepPairDensity M) (stepPairDensity N) (Ico 0 L) := by
  have e := initialRates M N hT tl fm fnn data hr
  intro t ht
  rcases ht.1.eq_or_lt with h0|hp
  · subst t
    simp [stepPairDensity,M.U_zero,N.U_zero,e]
  obtain ⟨ha,hd,hm,_,hq⟩ := M.positive 0 ⟨le_rfl,hT.trans_le tl⟩
  let v := stepPairDensity M t - stepPairDensity N t
  have b (n : ℕ) : testJet (M.rate 0) r n v 0 = 0 := by
    have j := jetsObs M N hT tl fm fnn data (t := t) ⟨hp,ht.2⟩ n
    rw [← e] at j
    unfold v
    rw [map_sub,Pi.sub_apply,j,sub_self]
  have a : v 0 = 0 := by
    have z := b 1
    rw [testOne] at z
    exact (mul_eq_zero.mp z).resolve_left (by positivity)
  have c : v 1 = 0 := by
    have z := b 2
    rw [testTwo _ _ a] at z
    exact (mul_eq_zero.mp z).resolve_left (neg_ne_zero.mpr (by positivity))
  have d : v 2 = 0 := by
    have z := b 3
    rw [testThree _ _ a c] at z
    exact (mul_eq_zero.mp z).resolve_left (by positivity)
  apply sub_eq_zero.mp
  change v = 0
  funext i
  fin_cases i
  · exact a
  · exact c
  · exact d

abbrev BigMat := Matrix (Fin 15) (Fin 15) ℝ

set_option maxHeartbeats 4000000 in
lemma offDiagonal (c : Rates) (hr : 0 < r)
    (hc : 0 < c.a ∧ 0 < c.d ∧ 0 < c.m ∧ 0 < c.n ∧ 0 < c.q)
    (i j : Fin 15) (hne : i ≠ j) : 0 ≤ linkedMatrix c r i j := by
  obtain ⟨ha,hd,hm,hn,hq⟩ := hc
  let y : Col := Pi.single j 1
  have nn (k : Fin 15) : 0 ≤ y k := by
    simp [y,Pi.single_apply]
    split <;> simp
  have e : y i = 0 := Pi.single_eq_of_ne hne _
  change 0 ≤ linkedQ c r y i
  have h0 := nn 0
  have h1 := nn 1
  have h2 := nn 2
  have h3 := nn 3
  have h4 := nn 4
  have h5 := nn 5
  have h6 := nn 6
  have h7 := nn 7
  have h8 := nn 8
  have h9 := nn 9
  have h10 := nn 10
  have h11 := nn 11
  have h12 := nn 12
  have h13 := nn 13
  have h14 := nn 14
  fin_cases i <;> simp [linkedQ] at e ⊢ <;> simp [e] <;> positivity

def nonnegativeStart (v : Col) := (∀ i, 0 ≤ v i) ∧ 0 < v 0

/- A positive right derivative at each zero keeps all coordinates nonnegative. -/
lemma barrier {s b : ℝ} (Z Z' : ℝ → Col)
    (cz : ∀ i, Continuous (fun t => Z t i))
    (dz : ∀ t ∈ Ico s b, ∀ i, HasDerivWithinAt (fun u => Z u i) (Z' t i) (Ici t) t)
    (hs : ∀ i, 0 ≤ Z s i)
    (inward : ∀ t ∈ Ico s b, (∀ j, 0 ≤ Z t j) → ∀ i, Z t i = 0 → 0 < Z' t i) :
    ∀ t ∈ Icc s b, ∀ i, 0 ≤ Z t i := by
  let S := {t | ∀ i, 0 ≤ Z t i}
  have closed : IsClosed S := by
    unfold S
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (cz i)
  suffices Icc s b ⊆ S from fun _ ht => this ht
  apply (closed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hs
  intro t ht
  change ∀ᶠ u in 𝓝[>] t, ∀ i, 0 ≤ Z u i
  apply eventually_all.mpr
  intro i
  rcases (ht.1 i).eq_or_lt with e|p
  · have d := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
      ((dz t ht.2 i).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin,d.eventually (lt_mem_nhds
      (inward t ht.2 ht.1 i e.symm))] with u hu h
    change 0 < slope (fun u => Z u i) t u at h
    rw [slope_def_field,e.symm,sub_zero] at h
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hu)).mp h).le
  · exact (((cz i).continuousAt.eventually (lt_mem_nhds p)).filter_mono
      nhdsWithin_le_nhds).mono fun _ h => le_of_lt h

/- First add a strictly positive exponential perturbation and let its size tend to zero.
Then apply an integrating factor to coordinate zero. -/
lemma rowPositive {s b : ℝ} (A : BigMat) (P : ℝ → Col)
    (cp : ∀ i, Continuous (fun t => P t i))
    (dp : ∀ t ∈ Ico s b, ∀ i, HasDerivWithinAt (fun u => P u i)
      (Matrix.vecMul (P t) A i) (Ici t) t)
    (pos : ∀ i j, i ≠ j → 0 ≤ A i j) (ini : nonnegativeStart (P s)) (le : s ≤ b) :
    nonnegativeStart (P b) := by
  obtain ⟨C,hC⟩ := (finite_range (fun i => ∑ j, A j i)).bddAbove
  let E := fun t => Real.exp ((C+1)*t)
  have ep (t) : 0 < E t := Real.exp_pos _
  have de (t) : HasDerivAt E (E t * (C+1)) t := by
    simpa [E] using ((hasDerivAt_id' t).const_mul (C+1)).exp
  have pert (δ : ℝ) (hd : 0 < δ) : ∀ t ∈ Icc s b, ∀ i, 0 ≤ P t i + δ * E t := by
    apply barrier (fun t i => P t i + δ * E t)
      (fun t i => Matrix.vecMul (P t) A i + δ * (E t * (C+1)))
      (fun i => (cp i).add (continuous_const.mul (continuous_iff_continuousAt.mpr
        (fun t => (de t).continuousAt))))
      (fun t ht i => (dp t ht i).add ((de t).const_mul δ).hasDerivWithinAt)
      (fun i => add_nonneg (ini.1 i) (mul_pos hd (ep s)).le)
    intro t _ h i e
    have a : 0 ≤ ∑ j, (P t j + δ * E t) * A j i := by
      apply Finset.sum_nonneg
      intro j _
      by_cases hj : j = i
      · simp [hj,e]
      exact mul_nonneg (h j) (pos j i hj)
    simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum] at a
    have l : ∑ j, A j i ≤ C := hC (mem_range_self i)
    have g := mul_lt_mul_of_pos_left (show ∑ j, A j i < C+1 by linarith)
      (mul_pos hd (ep t))
    change 0 < (∑ j, P t j * A j i) + δ * (E t * (C+1))
    linarith
  have nn (t) (ht : t ∈ Icc s b) (i) : 0 ≤ P t i := by
    have f : Continuous (fun δ => P t i + δ * E t) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have e := isClosed_le (continuous_const (y := (0:ℝ))) f
    have u : Ioi (0 : ℝ) ⊆ {δ | 0 ≤ P t i + δ * E t} := fun δ hd => pert δ hd t ht i
    have z : 0 ≤ P t i + 0 * E t := closure_minimal u e (by simp [closure_Ioi])
    simpa using z
  refine ⟨nn b ⟨le,le_rfl⟩,?_⟩
  let F := fun t => Real.exp (-A 0 0 * t)
  have df (t) : HasDerivAt F (F t * -A 0 0) t := by
    simpa [F] using ((hasDerivAt_id' t).const_mul (-A 0 0)).exp
  let H := fun t => F t * P t 0
  have c : Continuous H := (continuous_iff_continuousAt.mpr fun t =>
    (df t).continuousAt).mul (cp 0)
  have m : H s ≤ H b := by
    refine image_le_of_deriv_right_le_deriv_boundary (f := fun _ => H s) (f' := fun _ => 0)
      (B := H) (B' := fun t => F t * -A 0 0 * P t 0 + F t * Matrix.vecMul (P t) A 0)
      continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _) le_rfl c.continuousOn
      (fun t ht => (df t).hasDerivWithinAt.mul (dp t ht 0)) ?_ (show b ∈ Icc s b from ⟨le,le_rfl⟩)
    intro t ht
    have l : P t 0 * A 0 0 ≤ ∑ j, P t j * A j 0 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin 15))]
      apply le_add_of_nonneg_left
      exact Finset.sum_nonneg fun j hj => mul_nonneg (nn t (Ico_subset_Icc_self ht) j)
        (pos j 0 (Finset.mem_erase.mp hj).1)
    have e := mul_le_mul_of_nonneg_left l (show 0 ≤ F t from (Real.exp_pos _).le)
    change 0 ≤ F t * -A 0 0 * P t 0 + F t * ∑ j, P t j * A j 0
    linarith
  exact pos_of_mul_pos_right ((mul_pos (show 0 < F s from Real.exp_pos _) ini.2).trans_le m)
    (Real.exp_pos _).le

lemma identifyNow (hr : 0 < r) (x y : Rates) (v : Col) (pos : nonnegativeStart v)
    (ha : 0 < x.a) (hd : 0 < x.d)
    (e : hazard x = hazard y)
    (d : (pairQ x).mulVec (hazard x) = (pairQ y).mulVec (hazard y))
    (p : dotProduct v (linkedQ x r (diagCol x)) =
      dotProduct v (linkedQ y r (diagCol y))) : x = y := by
  have a : x.a = y.a := congrFun e 0
  have b : x.d = y.d := congrFun e 2
  have m : x.m = y.m := by
    have h0 := congrFun d 0
    simp [pairQ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hazard,← a] at h0
    exact h0.resolve_right ha.ne'
  have n : x.n = y.n := by
    have h2 := congrFun d 2
    simp [pairQ,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hazard,← b] at h2
    exact h2.resolve_right hd.ne'
  have q : x.q = y.q := by
    have hp := add_pos_of_pos_of_nonneg (mul_pos pos.2 ha) (mul_nonneg (pos.1 2) hd.le)
    apply mul_left_cancel₀ (show 2*r*(v 0*x.a+v 2*x.d) ≠ 0 by positivity)
    simp [linkedQ,diagCol,dotProduct,Fin.sum_univ_succ,← a,← b,← m,← n] at p
    linarith
  cases x
  cases y
  rw [Rates.mk.injEq]
  exact ⟨a,b,m,n,q⟩

lemma cancelU {s : ℝ} (hs : s ∈ Icc 0 L) {x y : Triple}
    (e : (M.U s).mulVec x = (M.U s).mulVec y) : x = y := by
  have a := congrArg (M.V s).mulVec e
  simpa only [Matrix.mulVec_mulVec,stepInverse M hs,Matrix.one_mulVec] using a

include data in
lemma nextRates (hr : 0 < r) (density : EqOn (stepPairDensity M) (stepPairDensity N) (Ico 0 L))
    {s b : ℝ} (hs : s ∈ Ico 0 L) (lt : s < b) (hb : b ≤ L)
    (mx : ∀ t ∈ Ico s b, M.rate t = M.rate s)
    (ny : ∀ t ∈ Ico s b, N.rate t = N.rate s)
    (eu : M.U s = N.U s) (ep : M.P s = N.P s)
    (pos : nonnegativeStart (M.P s)) : M.rate s = N.rate s := by
  have sub : Ico s b ⊆ Ico 0 L := Ico_subset_Ico hs.1 hb
  have f : EqOn (fun t => (M.U t).mulVec (hazard (M.rate s)))
      (fun t => (N.U t).mulVec (hazard (N.rate s))) (Ico s b) := by
    intro t ht
    have e := density (sub ht)
    rw [stepPairDensity,stepPairDensity,mx t ht,ny t ht] at e
    exact e
  obtain ⟨ha,hd,_⟩ := M.positive s hs
  apply identifyNow hr _ _ _ pos ha hd
  · apply cancelU M (Ico_subset_Icc_self hs)
    have eq := f (show s ∈ Ico s b from ⟨le_rfl,lt⟩)
    dsimp only at eq
    rw [← eu] at eq
    exact eq
  · apply cancelU M (Ico_subset_Icc_self hs)
    funext i
    have d := rightEqual lt (fun t ht => congrFun (f ht) i)
      (derU M hs (hazard (M.rate s)) i) (derU N hs (hazard (N.rate s)) i)
    rw [← eu] at d
    exact d
  · have a : EqOn (fun t => dotProduct (M.P t) (diagCol (M.rate s)))
        (fun t => dotProduct (N.P t) (diagCol (N.rate s))) (Ioo s b) := by
      intro t ht
      have e := data.1 t ⟨hs.1.trans_lt ht.1,ht.2.trans_le hb⟩
      rw [simultaneousTest,simultaneousTest,mx t (Ioo_subset_Ico_self ht),
        ny t (Ioo_subset_Ico_self ht)] at e
      exact e
    have d := rightEqual lt (a.closure (contP M _) (contP N _) |>.mono
      (show Ico s b ⊆ closure (Ioo s b) by rw [closure_Ioo lt.ne]; exact Ico_subset_Icc_self))
      (M.P_eq s hs (diagCol (M.rate s))) (N.P_eq s hs (diagCol (N.rate s)))
    rw [← ep] at d
    exact d

/- At a common endpoint the state is continuous. Equality of the rates is required
only up to, and excluding, that endpoint. -/
def Good (s : ℝ) : Prop :=
  s ∈ Icc 0 L ∧ EqOn M.rate N.rate (Ico 0 s) ∧ M.U s = N.U s ∧ M.P s = N.P s ∧
    nonnegativeStart (M.P s)

include data in
lemma extendGood (hr : 0 < r) (density : EqOn (stepPairDensity M) (stepPairDensity N) (Ico 0 L))
    {s b : ℝ} (g : Good M N s) (lt : s < b) (hb : b ≤ L)
    (mx : ∀ t ∈ Ico s b, M.rate t = M.rate s)
    (ny : ∀ t ∈ Ico s b, N.rate t = N.rate s) : Good M N b := by
  obtain ⟨hs,old,eu,ep,pos⟩ := g
  have hi : s ∈ Ico 0 L := ⟨hs.1,lt.trans_le hb⟩
  have ib : b ∈ Icc 0 L := ⟨hs.1.trans lt.le,hb⟩
  have sub : Ico s b ⊆ Ico 0 L := Ico_subset_Ico hs.1 hb
  have eq := nextRates M N data hr density hi lt hb mx ny eu ep pos
  have same : EqOn M.rate N.rate (Ico s b) := fun t ht =>
    (mx t ht).trans (eq.trans (ny t ht).symm)
  let A := linkedMatrix (M.rate s) r
  have dp : ∀ t ∈ Ico s b, ∀ i, HasDerivWithinAt (fun u => M.P u i)
      (Matrix.vecMul (M.P t) A i) (Ici t) t := by
    intro t ht i
    unfold A
    rw [← mx t ht]
    exact derP M (sub ht) i
  have dn : ∀ t ∈ Ico s b, ∀ i, HasDerivWithinAt (fun u => N.P u i)
      (Matrix.vecMul (N.P t) A i) (Ici t) t := by
    intro t ht i
    unfold A
    rw [eq,← ny t ht]
    exact derP N (sub ht) i
  refine ⟨ib,?_,?_,?_,rowPositive A M.P M.P_cont dp
    (offDiagonal _ hr (M.positive s hi)) pos lt.le⟩
  · intro t ht
    rcases lt_or_ge t s with h|h
    · exact old ⟨ht.1,h⟩
    · exact same ⟨h,ht.2⟩
  · have e := productFixed (a := s) (b := b) M.U N.V (fun t => pairQ (M.rate t))
      M.U_cont N.V_cont (fun t ht => M.U_eq t (sub ht))
      (by
        intro t ht
        rw [same ht]
        exact N.V_eq t (sub ht)) (right_mem_Icc.mpr lt.le)
    rw [eu,mul_eq_one_comm.mp (stepInverse N hs)] at e
    calc
      M.U b = M.U b * (N.V b * N.U b) := by rw [stepInverse N ib,mul_one]
      _ = N.U b := by rw [← mul_assoc,e,one_mul]
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => A.vecMulLinear)
      (s := fun _ => univ)
      (fun _ _ => A.vecMulLinear.toContinuousLinearMap.lipschitzWith.lipschitzOnWith)
      (continuous_pi M.P_cont).continuousOn (fun t ht => hasDerivWithinAt_pi.mpr (dp t ht))
      (fun _ _ => trivial) (continuous_pi N.P_cont).continuousOn
      (fun t ht => hasDerivWithinAt_pi.mpr (dn t ht)) (fun _ _ => trivial) ep
      (show b ∈ Icc s b from ⟨lt.le,le_rfl⟩)

/-- B. At one known positive spacing, equal censored joint laws identify
all five piecewise constant rates except at finitely many times. -/
theorem steps_identification {L r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {h k : ℝ → Rates} (M : StepModel L r h) (N : StepModel L r k)
    (hdata : SameStepLaw M N) :
    {t : ℝ | t ∈ Set.Icc 0 L ∧ h t ≠ k t}.Finite := by
  classical
  obtain ⟨B,hB,ob,mb⟩ := M.steps
  obtain ⟨C,hC,oc,nc⟩ := N.steps
  let E := insert 0 (insert L (B ∪ C))
  have fe : E.Finite := ((hB.union hC).insert L).insert 0
  have common (s) (hs : s ∈ Ico 0 L) :
      ∃ b ∈ E, s < b ∧ b ≤ L ∧
        (∀ t ∈ Ico s b, M.rate t = M.rate s) ∧
        (∀ t ∈ Ico s b, N.rate t = N.rate s) := by
    obtain ⟨u,hu,su,ul,mu⟩ := mb s hs
    obtain ⟨v,hv,sv,vl,nv⟩ := nc s hs
    refine ⟨min u v,?_,lt_min su sv,(min_le_left _ _).trans ul,
      fun t ht => mu t ⟨ht.1,(lt_min_iff.mp ht.2).1⟩,
      fun t ht => nv t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩⟩
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    rcases le_total u v with l|l
    · rw [min_eq_left l]
      exact Or.inl hu
    · rw [min_eq_right l]
      exact Or.inr hv
  obtain ⟨T,_,ht,tl,mx,ny⟩ := common 0 ⟨le_rfl,hL⟩
  have density := recoverAll M N ht tl (fun t h => mx t (Ioo_subset_Ico_self h))
    (fun t h => ny t (Ioo_subset_Ico_self h)) hdata hr
  have init : Good M N 0 := by
    refine ⟨⟨le_rfl,hL.le⟩,fun t ht => False.elim (ht.2.not_ge ht.1),
      M.U_zero.trans N.U_zero.symm,M.P_zero.trans N.P_zero.symm,?_⟩
    rw [M.P_zero]
    simp [nonnegativeStart]
    intro i
    split <;> simp
  let F := fe.toFinset.filter (Good M N)
  have mem (s : ℝ) : s ∈ F ↔ s ∈ E ∧ Good M N s := by simp [F,E]
  have nf : F.Nonempty := ⟨0,(mem 0).mpr ⟨mem_insert _ _,init⟩⟩
  let s := F.max' nf
  have g : Good M N s := ((mem s).mp (F.max'_mem nf)).2
  have last : s = L := by
    by_contra ne
    obtain ⟨b,be,lt,hb,hm,hn⟩ := common s ⟨g.1.1,lt_of_le_of_ne g.1.2 ne⟩
    have gb := extendGood M N hdata hr density g lt hb hm hn
    exact lt.not_ge (F.le_max' b ((mem b).mpr ⟨be,gb⟩))
  rw [last] at g
  apply fe.subset
  rintro t ⟨ht,ne⟩
  by_contra out
  have hi : t ∈ Ico 0 L := ⟨ht.1,lt_of_le_of_ne ht.2
    (fun e => out (e.symm ▸ (show L ∈ E by simp [E])))⟩
  exact ne ((ob t hi (fun u => out (by simp [E,u]))).trans
    ((g.2.1 hi).trans (oc t hi (fun u => out (by simp [E,u]))).symm))

end Identification

end AncestrySteps
