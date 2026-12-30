module
public import Mathlib
@[expose] public section

noncomputable section

namespace LostLineages

open Set

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Rates per lineage at age x, where 0 is today. A lineage in state i splits into two lineages
in state i at rate `lam x i`, dies at rate `mu x i` and switches to j ≠ i at rate `q x i j`.
The diagonal of q is never used. -/
structure Model (σ : Type) where
  lam : ℝ → σ → ℝ
  mu : ℝ → σ → ℝ
  q : ℝ → σ → σ → ℝ

structure Valid (T : ℝ) (M : Model σ) : Prop where
  lam_smooth : ∀ i, ContDiffOn ℝ 1 (fun x => M.lam x i) (Icc 0 T)
  lam_pos : ∀ x ∈ Icc 0 T, ∀ i, 0 < M.lam x i
  mu_cont : ∀ i, ContinuousOn (fun x => M.mu x i) (Icc 0 T)
  mu_nonneg : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ M.mu x i
  q_cont : ∀ i j, i ≠ j → ContinuousOn (fun x => M.q x i j) (Icc 0 T)
  q_nonneg : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ M.q x i j
  connected : ∀ i j, Relation.ReflTransGen
    (fun k l => k ≠ l ∧ ∀ x ∈ Icc 0 T, 0 < M.q x k l) i j

/-- The switching part of the generator, applied to f. -/
def switching (r : σ → σ → ℝ) (f : σ → ℝ) (i : σ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, r i j * (f j - f i)

/-- `E x i` is the probability that a lineage in state i at age x has no descendants today. -/
structure IsExtinction (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) : Prop where
  today : ∀ i, E 0 i = 0
  ode : ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => E y i)
    (M.mu x i - (M.lam x i + M.mu x i) * E x i + M.lam x i * E x i ^ 2
      + switching (M.q x) (E x) i) (Icc 0 T) x

/-- Dated trees of present-day species with their states at the tips; `node x l r` splits at age x.
The two sides of a split are ordered, as if by a fair coin. -/
inductive Tree (σ : Type) where
  | tip (k : σ) : Tree σ
  | node (x : ℝ) (l r : Tree σ) : Tree σ

def Tree.age : Tree σ → ℝ
  | .tip _ => 0
  | .node x _ _ => x

def Tree.Dated : Tree σ → Prop
  | .tip _ => True
  | .node x l r => l.age < x ∧ r.age < x ∧ l.Dated ∧ r.Dated

/-- Along a branch: no visible event, and one side of every hidden split has died out. -/
def Evolves (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (a : ℝ) (D : ℝ → σ → ℝ) : Prop :=
  ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => D y i)
    (-(M.lam x i + M.mu x i) * D x i + 2 * M.lam x i * E x i * D x i
      + switching (M.q x) (D x) i) (Icc a T) x

/-- `D x i` is the density of the tree t of survivors for one lineage in state i at age x. These
are the usual likelihood equations for state-dependent speciation and extinction. -/
def IsLikelihood (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) : Tree σ → (ℝ → σ → ℝ) → Prop
  | .tip k, D => (∀ i, D 0 i = if i = k then 1 else 0) ∧ Evolves T M E 0 D
  | .node x l r, D => (∃ Dl Dr, IsLikelihood T M E l Dl ∧ IsLikelihood T M E r Dr ∧
      ∀ i, D x i = M.lam x i * Dl x i * Dr x i) ∧ Evolves T M E x D

/-- One founder in state o at age T. Both models give the same probability that nothing survives
and the same density to every dated tree of survivors with its tip states. -/
def SameLaw (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (M' : Model σ) (E' : ℝ → σ → ℝ) :
    Prop :=
  E T o = E' T o ∧ ∀ t : Tree σ, t.Dated → t.age < T → ∀ D D',
    IsLikelihood T M E t D → IsLikelihood T M' E' t D' → D T o = D' T o

/-- Rates seen on the tree of survivors. -/
def seenSplit (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) (i : σ) : ℝ := M.lam x i * (1 - E x i)

def seenSwitch (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) (i j : σ) : ℝ :=
  M.q x i j * (1 - E x j) / (1 - E x i)

/-- Expected number of lost lineages per surviving lineage: P(lost) / P(survives). -/
def lossOdds (E : ℝ → σ → ℝ) (x : ℝ) (i : σ) : ℝ := E x i / (1 - E x i)

set_option linter.unusedSectionVars false

/-! ## Part A: tools -/

/-! ### Scalar tools -/

lemma mono_of_hd {f f' : ℝ → ℝ} {s t a b : ℝ} (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivWithinAt f (f' x) (Icc s t) x)
    (h : ∀ x ∈ Ioo a b, 0 ≤ f' x) : f a ≤ f b := by
  have hsub : Icc a b ⊆ Icc s t := Icc_subset_Icc hsa hbt
  have hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x := fun x hx =>
    (hf x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hsa hx.1) (lt_of_lt_of_le hx.2 hbt))
  have : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun x hx => ((hf x (hsub hx)).continuousWithinAt).mono hsub
    · intro x hx
      rw [interior_Icc] at hx
      exact (hd x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      exact h x hx
  exact this (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab

lemma strict_of_hd {f f' : ℝ → ℝ} {s t a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbt : b ≤ t)
    (hf : ∀ x ∈ Icc s t, HasDerivWithinAt f (f' x) (Icc s t) x)
    (h : ∀ x ∈ Ioo a b, 0 < f' x) : f a < f b := by
  have hsub : Icc a b ⊆ Icc s t := Icc_subset_Icc hsa hbt
  have hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x := fun x hx =>
    (hf x (hsub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hsa hx.1) (lt_of_lt_of_le hx.2 hbt))
  have : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    · exact fun x hx => ((hf x (hsub hx)).continuousWithinAt).mono hsub
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x hx).deriv]
      exact h x hx
  exact this (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

lemma const_of_hd {f : ℝ → ℝ} {a T : ℝ}
    (hf : ∀ x ∈ Icc a T, HasDerivWithinAt f 0 (Icc a T) x) : ∀ x ∈ Icc a T, f x = f a := by
  intro x hx
  apply le_antisymm
  · have := mono_of_hd (f := fun y => - f y) (f' := fun _ => 0) le_rfl hx.1 hx.2
      (fun y hy => by simpa using! (hf y hy).neg) (fun _ _ => le_rfl)
    linarith
  · exact mono_of_hd (f' := fun _ => 0) le_rfl hx.1 hx.2 hf (fun _ _ => le_rfl)

lemma nonneg_of_deriv {f f' : ℝ → ℝ} {T : ℝ}
    (hf : ∀ x ∈ Icc 0 T, HasDerivWithinAt f (f' x) (Icc 0 T) x) (h0 : 0 ≤ f 0)
    (h : ∀ x ∈ Icc 0 T, f x < 0 → 0 ≤ f' x) : ∀ x ∈ Icc 0 T, 0 ≤ f x := by
  intro x hx
  by_contra hneg
  push Not at hneg
  have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc le_rfl hx.2
  have hcont : ContinuousOn f (Icc 0 x) := fun y hy =>
    ((hf y (hsub hy)).continuousWithinAt).mono hsub
  have hcl : IsClosed (Icc 0 x ∩ f ⁻¹' (Ici 0)) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcp : IsCompact (Icc 0 x ∩ f ⁻¹' (Ici 0)) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨u, ⟨hu, hfu⟩, hmax⟩ := hcp.exists_isGreatest ⟨0, ⟨le_rfl, hx.1⟩, h0⟩
  have hfu' : 0 ≤ f u := hfu
  have : f u ≤ f x := by
    apply mono_of_hd hu.1 hu.2 hx.2 hf
    intro y hy
    apply h y ⟨hu.1.trans hy.1.le, hy.2.le.trans hx.2⟩
    by_contra hy0
    push Not at hy0
    exact absurd (hmax ⟨⟨hu.1.trans hy.1.le, hy.2.le⟩, hy0⟩) (not_le.2 hy.1)
  linarith

/-! ### Existence -/

lemma ode_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (v : ℝ → E → E) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc 0 T, ∀ x y, ‖v t x - v t y‖ ≤ K * ‖x - y‖)
    (hc : ∀ x, ContinuousOn (fun t => v t x) (Icc 0 T))
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ L) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (v t (α t)) (Icc 0 T) t := by
  have hPL : IsPicardLindelof v (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x₀
      ⟨L * T, mul_nonneg hL hT⟩ 0 ⟨L, hL⟩ ⟨K, hK⟩ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      rw [dist_eq_norm, dist_eq_norm]
      exact hlip t ht x y
    · exact fun x _ => hc x
    · exact fun t ht x _ => hb t ht x
    · simp only [sub_zero, sub_self, max_eq_left hT, NNReal.coe_zero]
      exact le_rfl
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma bdd_coeff {ι : Type*} [Finite ι] {T : ℝ} (B : ℝ → ι → ℝ)
    (hB : ∀ i, ContinuousOn (fun x => B x i) (Icc 0 T)) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ Icc 0 T, ∀ i, |B x i| ≤ K := by
  have := Fintype.ofFinite ι
  have h : ∀ i, ∃ C, ∀ x ∈ Icc 0 T, ‖B x i‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (hB i)
  choose C hC using h
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun x hx i => ?_⟩
  calc |B x i| ≤ C i := hC i x hx
    _ ≤ |C i| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)

lemma ode_clamp {T : ℝ} (hT : 0 ≤ T) (g Q : ℝ → σ → ℝ) (B : ℝ → σ → σ → ℝ)
    (hg : ∀ i, ContinuousOn (fun x => g x i) (Icc 0 T))
    (hQ : ∀ i, ContinuousOn (fun x => Q x i) (Icc 0 T))
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (c : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) (hc : ∀ y, |c y| ≤ R) (hcl : ∀ y z, |c y - c z| ≤ |y - z|)
    (f₀ : σ → ℝ) :
    ∃ f : ℝ → σ → ℝ, f 0 = f₀ ∧ ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => f y i)
      (g x i + ∑ j, B x i j * c (f x j) + Q x i * c (f x i) ^ 2) (Icc 0 T) x := by
  obtain ⟨Kg, hKg0, hKg⟩ := bdd_coeff g hg
  obtain ⟨KQ, hKQ0, hKQ⟩ := bdd_coeff Q hQ
  obtain ⟨KB, hKB0, hKB⟩ := bdd_coeff (fun x (p : σ × σ) => B x p.1 p.2) (fun p => hB p.1 p.2)
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  refine (ode_bdd hT
    (fun x (f : σ → ℝ) i => g x i + ∑ j, B x i j * c (f j) + Q x i * c (f i) ^ 2)
    (K := Fintype.card σ * KB + KQ * (2 * R)) (L := Kg + Fintype.card σ * (KB * R) + KQ * R ^ 2)
    (by positivity) (by positivity) ?_ ?_ ?_ f₀).imp fun f hf =>
      ⟨hf.1, fun x hx i => (hasDerivWithinAt_pi.1 (hf.2 x hx)) i⟩
  · intro x hx y z
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 : ∀ j, |c (y j) - c (z j)| ≤ ‖y - z‖ := fun j =>
      (hcl _ _).trans (norm_le_pi_norm (y - z) j)
    have e : (g x i + ∑ j, B x i j * c (y j) + Q x i * c (y i) ^ 2)
        - (g x i + ∑ j, B x i j * c (z j) + Q x i * c (z i) ^ 2)
        = ∑ j, B x i j * (c (y j) - c (z j))
          + Q x i * ((c (y i) + c (z i)) * (c (y i) - c (z i))) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [e]
    have h2 : |∑ j, B x i j * (c (y j) - c (z j))| ≤ Fintype.card σ * KB * ‖y - z‖ := by
      calc _ ≤ ∑ j, |B x i j * (c (y j) - c (z j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : σ, KB * ‖y - z‖ := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul (hKB x hx (i, j)) (h1 j) (abs_nonneg _) hKB0
        _ = _ := by simp [mul_assoc]
    have h3 : |Q x i * ((c (y i) + c (z i)) * (c (y i) - c (z i)))| ≤ KQ * (2 * R) * ‖y - z‖ := by
      rw [abs_mul, abs_mul, mul_assoc]
      have : |c (y i) + c (z i)| ≤ 2 * R := by
        have := abs_add_le (c (y i)) (c (z i))
        linarith [hc (y i), hc (z i)]
      exact mul_le_mul (hKQ x hx i) (mul_le_mul this (h1 i) (abs_nonneg _) (by positivity))
        (by positivity) hKQ0
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h2 h3
      _ = _ := by ring
  · intro y
    apply continuousOn_pi.2
    intro i
    exact ((hg i).add (continuousOn_finsetSum _ fun j _ => (hB i j).mul continuousOn_const)).add
      ((hQ i).mul continuousOn_const)
  · intro x hx y
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h2 : |∑ j, B x i j * c (y j)| ≤ Fintype.card σ * (KB * R) := by
      calc _ ≤ ∑ j, |B x i j * c (y j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : σ, KB * R := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul (hKB x hx (i, j)) (hc _) (abs_nonneg _) hKB0
        _ = _ := by simp
    have h3 : |Q x i * c (y i) ^ 2| ≤ KQ * R ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul (hKQ x hx i) (pow_le_pow_left₀ (abs_nonneg _) (hc _) 2)
        (by positivity) hKQ0
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add (hKg x hx i) h2)) h3

/-! ### Linear systems -/

/-- f solves the linear system B on [a,T]. -/
def Lin (T : ℝ) (B : ℝ → σ → σ → ℝ) (a : ℝ) (f : ℝ → σ → ℝ) : Prop :=
  ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => f y i) (∑ j, B x i j * f x j) (Icc a T) x

lemma Lin.mono {T a a' : ℝ} {B : ℝ → σ → σ → ℝ} {f : ℝ → σ → ℝ} (h : Lin T B a f)
    (haa : a ≤ a') : Lin T B a' f := fun x hx i =>
  (h x ⟨haa.trans hx.1, hx.2⟩ i).mono (Icc_subset_Icc haa le_rfl)

lemma Lin.cont {T a : ℝ} {B : ℝ → σ → σ → ℝ} {f : ℝ → σ → ℝ} (h : Lin T B a f) (i : σ) :
    ContinuousOn (fun x => f x i) (Icc a T) := fun x hx => (h x hx i).continuousWithinAt

lemma lin_growth {T a : ℝ} {f f' : ℝ → σ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => f y i) (f' x i) (Icc a T) x)
    (hb : ∀ x ∈ Icc a T, ∀ i, |f' x i| ≤ K * ‖f x‖) :
    ∀ x ∈ Icc a T, ‖f x‖ ≤ ‖f a‖ * Real.exp (K * (x - a)) := by
  have hd : ∀ x ∈ Icc a T, HasDerivWithinAt f (f' x) (Icc a T) x := fun x hx =>
    hasDerivWithinAt_pi.2 (hf x hx)
  intro x hx
  have := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := ‖f a‖) (K := K)
    (ε := 0) (a := a) (b := T) (fun y hy => (hd y hy).continuousWithinAt)
    (fun y hy => ((hd y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hy))) le_rfl
    (fun y hy => by
      rw [add_zero, pi_norm_le_iff_of_nonneg (by positivity)]
      exact hb y (Ico_subset_Icc_self hy)) x hx
  rwa [gronwallBound_ε0] at this

lemma lin_sum_bound {B : σ → σ → ℝ} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ i j, |B i j| ≤ K) (f g : σ → ℝ)
    (hg : ∀ j, |g j| ≤ |f j|) (i : σ) : |∑ j, B i j * g j| ≤ Fintype.card σ * K * ‖f‖ := by
  calc _ ≤ ∑ j, |B i j * g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : σ, K * ‖f‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hK i j) ((hg j).trans (norm_le_pi_norm f j)) (abs_nonneg _) hK0
    _ = _ := by simp [mul_assoc]

lemma lin_unique {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T)) {f g : ℝ → σ → ℝ}
    (hf : Lin T B a f) (hg : Lin T B a g) (h : f a = g a) : ∀ x ∈ Icc a T, f x = g x := by
  obtain ⟨KB, hKB0, hKB⟩ := bdd_coeff (fun x (p : σ × σ) => B x p.1 p.2) (fun p => hB p.1 p.2)
  intro x hx
  have := lin_growth (f := fun x => f x - g x)
    (f' := fun x i => ∑ j, B x i j * (f x j - g x j)) (K := Fintype.card σ * KB) (T := T) (a := a)
    (by positivity)
    (fun y hy i => by
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact (hf y hy i).sub (hg y hy i))
    (fun y hy i => lin_sum_bound hKB0 (fun i j => hKB y ⟨ha.trans hy.1, hy.2⟩ (i, j))
      (f y - g y) _ (fun j => le_rfl) i) x hx
  simp only [h, sub_self, norm_zero, zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma clamp_lip (lo R y z : ℝ) : |max lo (min R y) - max lo (min R z)| ≤ |y - z| := by
  have h1 := abs_max_sub_max_le_max lo (min R y) lo (min R z)
  have h2 := abs_min_sub_min_le_max R y R z
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min R y - min R z))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (y - z))] at h2
  exact h1.trans h2

/-- Existence with a clamp to [lo, R]; the clamp is inactive if the solution stays above lo. -/
lemma lin_exists_aux {T : ℝ} (hT : 0 ≤ T) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T)) (f₀ : σ → ℝ) :
    ∃ R, 0 ≤ R ∧ ∀ lo, -R ≤ lo → lo ≤ 0 → ∃ f : ℝ → σ → ℝ, f 0 = f₀ ∧
      (∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => f y i)
        (∑ j, B x i j * max lo (min R (f x j))) (Icc 0 T) x) ∧
      ∀ x ∈ Icc 0 T, ∀ i, |f x i| ≤ R := by
  obtain ⟨KB, hKB0, hKB⟩ := bdd_coeff (fun x (p : σ × σ) => B x p.1 p.2) (fun p => hB p.1 p.2)
  set K := Fintype.card σ * KB with hKdef
  have hK0 : 0 ≤ K := by positivity
  refine ⟨‖f₀‖ * Real.exp (K * T), by positivity, ?_⟩
  set R := ‖f₀‖ * Real.exp (K * T) with hRdef
  have hR0 : 0 ≤ R := by positivity
  intro lo hlo hlo0
  have hc1 : ∀ y, |max lo (min R y)| ≤ R := fun y => by
    rw [abs_le]
    exact ⟨hlo.trans (le_max_left _ _), max_le (hlo0.trans hR0) (min_le_left _ _)⟩
  have hc2 : ∀ y, |max lo (min R y)| ≤ |y| := fun y => by
    rcases le_total 0 y with hy | hy
    · have h1 : max lo (min R y) = min R y := max_eq_right (hlo0.trans (le_min hR0 hy))
      rw [h1, abs_of_nonneg (le_min hR0 hy), abs_of_nonneg hy]; exact min_le_right _ _
    · have h1 : min R y = y := min_eq_right (hy.trans hR0)
      rw [h1, abs_of_nonpos hy, abs_of_nonpos (max_le hlo0 hy)]
      exact neg_le_neg (le_max_right _ _)
  obtain ⟨f, hf0, hf⟩ := ode_clamp hT (fun _ _ => 0) (fun _ _ => 0) B
    (fun _ => continuousOn_const) (fun _ => continuousOn_const) hB (fun y => max lo (min R y))
    hR0 hc1 (fun y z => clamp_lip lo R y z) f₀
  have hf' : ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => f y i)
        (∑ j, B x i j * max lo (min R (f x j))) (Icc 0 T) x := fun x hx i => by
    simpa using hf x hx i
  refine ⟨f, hf0, hf', fun x hx i => ?_⟩
  have := lin_growth hK0 hf' (fun y hy i => lin_sum_bound hKB0 (fun i j => hKB y hy (i, j))
      (f y) _ (fun j => hc2 _) i) x hx
  refine (norm_le_pi_norm (f x) i).trans (this.trans ?_)
  rw [hf0, hRdef]
  gcongr
  linarith [hx.2]

lemma lin_exists {T : ℝ} (hT : 0 ≤ T) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T)) (f₀ : σ → ℝ) :
    ∃ f : ℝ → σ → ℝ, f 0 = f₀ ∧ Lin T B 0 f := by
  obtain ⟨R, hR, h⟩ := lin_exists_aux hT hB f₀
  obtain ⟨f, hf0, hf, hb⟩ := h (-R) le_rfl (by linarith)
  refine ⟨f, hf0, fun x hx i => ?_⟩
  have := hf x hx i
  have e : ∀ j, max (-R) (min R (f x j)) = f x j := fun j => by
    have := abs_le.1 (hb x hx j)
    rw [min_eq_right this.2, max_eq_right this.1]
  simpa only [e] using this

/-- Nonnegative off-diagonal entries preserve nonnegativity. -/
lemma lin_nonneg {T : ℝ} (hT : 0 ≤ T) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (hpos : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ B x i j) {f : ℝ → σ → ℝ} (hf : Lin T B 0 f)
    (h0 : ∀ i, 0 ≤ f 0 i) : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ f x i := by
  obtain ⟨R, hR, h⟩ := lin_exists_aux hT hB (f 0)
  obtain ⟨g, hg0, hg, hb⟩ := h 0 (by linarith) le_rfl
  have hgn : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ g x i := by
    intro x hx i
    refine nonneg_of_deriv (fun x hx => hg x hx i) (by rw [hg0]; exact h0 i) ?_ x hx
    intro y hy hneg
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij
      rw [min_eq_right (hneg.le.trans hR), max_eq_left hneg.le, mul_zero]
    · exact mul_nonneg (hpos y hy i j hij) (le_max_left _ _)
  have hgl : Lin T B 0 g := fun x hx i => by
    have := hg x hx i
    have e : ∀ j, max 0 (min R (g x j)) = g x j := fun j => by
      have h1 := abs_le.1 (hb x hx j)
      rw [min_eq_right h1.2, max_eq_right (hgn x hx j)]
    simpa only [e] using this
  intro x hx i
  rw [lin_unique le_rfl hB hf hgl hg0.symm x hx]
  exact hgn x hx i

lemma lin_nonneg' {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (hpos : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ B x i j) {f : ℝ → σ → ℝ} (hf : Lin T B a f)
    (h0 : ∀ i, 0 ≤ f a i) : ∀ x ∈ Icc a T, ∀ i, 0 ≤ f x i := by
  intro x hx i
  have hm : MapsTo (fun y : ℝ => y + a) (Icc 0 (T - a)) (Icc a T) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hm' : MapsTo (fun y : ℝ => y + a) (Icc 0 (T - a)) (Icc 0 T) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsh : Lin (T - a) (fun y => B (y + a)) 0 (fun y => f (y + a)) := by
    intro y hy k
    have h1 := (hf (y + a) (hm hy) k).comp y
      (((hasDerivAt_id y).add_const a).hasDerivWithinAt) hm
    simpa using! h1
  have := lin_nonneg (T := T - a) (by linarith [hx.1, hx.2])
    (fun i j => (hB i j).comp (by fun_prop) hm') (fun y hy => hpos _ (hm' hy)) hsh
    (by simpa using h0) (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩ i
  simpa using this

lemma lin_exp {T a K : ℝ} {B : ℝ → σ → σ → ℝ} {f : ℝ → σ → ℝ} (hf : Lin T B a f) (i : σ) :
    ∀ x ∈ Icc a T, HasDerivWithinAt (fun y => Real.exp (K * y) * f y i)
      (Real.exp (K * x) * ∑ j, (B x i j + if i = j then K else 0) * f x j) (Icc a T) x := by
  intro x hx
  have h1 : HasDerivAt (fun y => Real.exp (K * y)) (Real.exp (K * x) * K) x := by
    simpa using ((hasDerivAt_id x).const_mul K).exp
  refine (h1.hasDerivWithinAt.mul (hf x hx i)).congr_deriv ?_
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

lemma lin_exp_terms {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (hpos : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ B x i j) {f : ℝ → σ → ℝ} (hf : Lin T B a f)
    (h0 : ∀ i, 0 ≤ f a i) :
    ∃ K : ℝ, ∀ x ∈ Icc a T, ∀ i j, 0 ≤ (B x i j + if i = j then K else 0) * f x j := by
  obtain ⟨KB, hKB0, hKB⟩ := bdd_coeff (fun x (p : σ × σ) => B x p.1 p.2) (fun p => hB p.1 p.2)
  refine ⟨KB, fun x hx i j => mul_nonneg ?_ (lin_nonneg' ha hB hpos hf h0 x hx j)⟩
  have hx' : x ∈ Icc 0 T := ⟨ha.trans hx.1, hx.2⟩
  split_ifs with h
  · linarith [(abs_le.1 (hKB x hx' (i, j))).1]
  · rw [add_zero]; exact hpos x hx' i j h

/-- Positive components stay positive. -/
lemma lin_pos {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (hpos : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ B x i j) {f : ℝ → σ → ℝ} (hf : Lin T B a f)
    (h0 : ∀ i, 0 ≤ f a i) (k : σ) (hk : 0 < f a k) : ∀ x ∈ Icc a T, 0 < f x k := by
  obtain ⟨K, hK⟩ := lin_exp_terms ha hB hpos hf h0
  intro x hx
  have h1 := mono_of_hd le_rfl hx.1 hx.2 (lin_exp (K := K) hf k) (fun y hy =>
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ =>
      hK y ⟨hy.1.le, hy.2.le.trans hx.2⟩ k j))
  have h2 : 0 < Real.exp (K * a) * f a k := mul_pos (Real.exp_pos _) hk
  exact pos_of_mul_pos_right (h2.trans_le h1) (Real.exp_pos _).le

/-- Positivity spreads along positive rates. -/
lemma lin_pos_step {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (hpos : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ B x i j) {f : ℝ → σ → ℝ} (hf : Lin T B a f)
    (h0 : ∀ i, 0 ≤ f a i) (i k : σ) (hik : i ≠ k) (hBik : ∀ x ∈ Icc 0 T, 0 < B x i k)
    (hk : ∀ x ∈ Ioc a T, 0 < f x k) : ∀ x ∈ Ioc a T, 0 < f x i := by
  obtain ⟨K, hK⟩ := lin_exp_terms ha hB hpos hf h0
  intro x hx
  have h1 := strict_of_hd le_rfl hx.1 hx.2 (lin_exp (K := K) hf i) (fun y hy => by
    refine mul_pos (Real.exp_pos _) (Finset.sum_pos' (fun j _ =>
      hK y ⟨hy.1.le, hy.2.le.trans hx.2⟩ i j) ⟨k, Finset.mem_univ _, ?_⟩)
    simp only [hik, ite_false, add_zero]
    exact mul_pos (hBik y ⟨ha.trans hy.1.le, hy.2.le.trans hx.2⟩) (hk y ⟨hy.1, hy.2.le.trans hx.2⟩))
  have h2 : 0 ≤ Real.exp (K * a) * f a i := mul_nonneg (Real.exp_pos _).le (h0 i)
  exact pos_of_mul_pos_right (h2.trans_lt h1) (Real.exp_pos _).le

lemma lin_pos_all {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T))
    (hpos : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ B x i j) {f : ℝ → σ → ℝ} (hf : Lin T B a f)
    (h0 : ∀ i, 0 ≤ f a i) (o k : σ) (hk : 0 < f a k)
    (hc : Relation.ReflTransGen (fun i j => i ≠ j ∧ ∀ x ∈ Icc 0 T, 0 < B x i j) o k) :
    ∀ x ∈ Ioc a T, 0 < f x o := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun x hx => lin_pos ha hB hpos hf h0 k hk x ⟨hx.1.le, hx.2⟩
  | head h _ ih => exact lin_pos_step ha hB hpos hf h0 _ _ h.1 h.2 ih

/-- Fundamental matrix and its inverse. -/
lemma fund {T : ℝ} (hT : 0 ≤ T) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T)) :
    ∃ U W : ℝ → Matrix σ σ ℝ, U 0 = 1 ∧ (∀ j, Lin T B 0 (fun x i => U x i j)) ∧
      (∀ i j, ContinuousOn (fun x => W x i j) (Icc 0 T)) ∧
      ∀ x ∈ Icc 0 T, W x * U x = 1 ∧ U x * W x = 1 := by
  choose u hu0 hu using fun j : σ => lin_exists hT hB (Pi.single j 1)
  have hB' : ∀ i j, ContinuousOn (fun x => - B x j i) (Icc 0 T) := fun i j => (hB j i).neg
  choose w hw0 hw using fun j : σ => lin_exists (B := fun x i j => - B x j i) hT hB'
    (Pi.single j 1)
  refine ⟨fun x => Matrix.of fun i j => u j x i, fun x => Matrix.of fun i j => w i x j,
    ?_, hu, fun i j => (hw i).cont j, ?_⟩
  · ext i j
    simp only [Matrix.of_apply, hu0, Matrix.one_apply, Pi.single_apply]
  · intro x hx
    have key : (Matrix.of fun i j => w i x j) * (Matrix.of fun i j => u j x i) = 1 := by
      ext i j
      have hd : ∀ y ∈ Icc 0 T, HasDerivWithinAt (fun y => ∑ k, w i y k * u j y k) 0
          (Icc 0 T) y := by
        intro y hy
        refine (HasDerivWithinAt.fun_sum fun k _ => (hw i y hy k).mul (hu j y hy k)).congr_deriv ?_
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro k _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero
        intro l _
        ring
      have := const_of_hd hd x hx
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      rw [this]
      simp only [hw0, hu0, Pi.single_apply]
      simp [eq_comm]
    exact ⟨key, mul_eq_one_comm.1 key⟩

lemma lin_rep {T a : ℝ} (ha : 0 ≤ a) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T)) {U W : ℝ → Matrix σ σ ℝ}
    (hU : ∀ j, Lin T B 0 (fun x i => U x i j)) (hUW : ∀ x ∈ Icc 0 T, U x * W x = 1)
    {f : ℝ → σ → ℝ} (hf : Lin T B a f) :
    ∀ x ∈ Icc a T, ∀ i, f x i = ∑ k, (U x * W a) i k * f a k := by
  intro x hx i
  have hg : Lin T B a (fun x i => ∑ j, U x i j * ∑ k, W a j k * f a k) := by
    intro y hy i
    refine (HasDerivWithinAt.fun_sum fun j _ =>
      (((hU j).mono ha) y hy i).mul_const (∑ k, W a j k * f a k)).congr_deriv ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have e : ∀ y i, ∑ j, U y i j * ∑ k, W a j k * f a k = ∑ k, (U y * W a) i k * f a k := by
    intro y i
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  have := lin_unique ha hB hf hg (by
    funext i
    rw [e, hUW a ⟨ha, hx.1.trans hx.2⟩]
    simp [Matrix.one_apply]) x hx
  exact (congrFun this i).trans (e x i)

/-- Existence of a solution on [a,T] with any starting value. -/
lemma lin_exists' {T a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) {B : ℝ → σ → σ → ℝ}
    (hB : ∀ i j, ContinuousOn (fun x => B x i j) (Icc 0 T)) (f₀ : σ → ℝ) :
    ∃ f : ℝ → σ → ℝ, f a = f₀ ∧ Lin T B a f := by
  have hT : 0 ≤ T := ha.trans haT
  obtain ⟨U, W, hU0, hU, hWc, hUW⟩ := fund hT hB
  obtain ⟨f, hf0, hf⟩ := lin_exists hT hB (fun j => ∑ k, W a j k * f₀ k)
  refine ⟨f, ?_, hf.mono ha⟩
  funext i
  have hW0 : W 0 = 1 := by
    have := (hUW 0 ⟨le_rfl, hT⟩).2
    rwa [hU0, one_mul] at this
  rw [lin_rep le_rfl hB hU (fun x hx => (hUW x hx).2) hf a ⟨ha, haT⟩ i, hW0, hf0, mul_one]
  calc ∑ j, U a i j * ∑ k, W a j k * f₀ k = ∑ k, (U a * W a) i k * f₀ k := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = f₀ i := by
        rw [(hUW a ⟨ha, haT⟩).2]; simp [Matrix.one_apply]

/-! ## Part B: extinction, likelihood, seen system -/

/-- Matrix with off-diagonal entries r and row sums d. -/
def gen (d : ℝ → σ → ℝ) (r : ℝ → σ → σ → ℝ) (x : ℝ) (i j : σ) : ℝ :=
  if i = j then d x i - ∑ k ∈ Finset.univ.erase i, r x i k else r x i j

lemma gen_off (d : ℝ → σ → ℝ) (r : ℝ → σ → σ → ℝ) (x : ℝ) {i j : σ} (h : i ≠ j) :
    gen d r x i j = r x i j := by simp [gen, h]

lemma gen_sum (d : ℝ → σ → ℝ) (r : ℝ → σ → σ → ℝ) (x : ℝ) (f : σ → ℝ) (i : σ) :
    ∑ j, gen d r x i j * f j = d x i * f i + switching (r x) f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : ∑ j ∈ Finset.univ.erase i, gen d r x i j * f j
      = ∑ j ∈ Finset.univ.erase i, r x i j * f j :=
    Finset.sum_congr rfl fun j hj => by rw [gen_off d r x (Finset.ne_of_mem_erase hj).symm]
  rw [h1]
  simp only [gen, switching, ite_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

lemma gen_cont {T : ℝ} {d : ℝ → σ → ℝ} {r : ℝ → σ → σ → ℝ}
    (hd : ∀ i, ContinuousOn (fun x => d x i) (Icc 0 T))
    (hr : ∀ i j, i ≠ j → ContinuousOn (fun x => r x i j) (Icc 0 T)) (i j : σ) :
    ContinuousOn (fun x => gen d r x i j) (Icc 0 T) := by
  by_cases h : i = j
  · subst h
    simp only [gen, ite_true]
    exact (hd i).sub (continuousOn_finsetSum _ fun k hk =>
      hr i k (Finset.ne_of_mem_erase hk).symm)
  · simp only [gen, h, ite_false]
    exact hr i j h

lemma gen_congr {d d' : ℝ → σ → ℝ} {r r' : ℝ → σ → σ → ℝ} {x : ℝ} (hd : ∀ i, d x i = d' x i)
    (hr : ∀ i j, i ≠ j → r x i j = r' x i j) (i j : σ) : gen d r x i j = gen d' r' x i j := by
  by_cases h : i = j
  · subst h
    simp only [gen, ite_true, hd]
    rw [Finset.sum_congr rfl fun k hk => hr i k (Finset.ne_of_mem_erase hk).symm]
  · simp only [gen, h, ite_false]
    exact hr i j h

lemma Lin.of_eq {T a : ℝ} {B : ℝ → σ → σ → ℝ} {f : ℝ → σ → ℝ} {f' : ℝ → σ → ℝ}
    (h : ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => f y i) (f' x i) (Icc a T) x)
    (he : ∀ x ∈ Icc a T, ∀ i, f' x i = ∑ j, B x i j * f x j) : Lin T B a f :=
  fun x hx i => (h x hx i).congr_deriv (he x hx i)

/-! ### Extinction -/

lemma Valid.lam_cont {T : ℝ} {M : Model σ} (hM : Valid T M) (i : σ) :
    ContinuousOn (fun x => M.lam x i) (Icc 0 T) := (hM.lam_smooth i).continuousOn

lemma IsExtinction.cont {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hE : IsExtinction T M E) (i : σ) :
    ContinuousOn (fun x => E x i) (Icc 0 T) := fun x hx => (hE.ode x hx i).continuousWithinAt

lemma switching_sub (r : σ → σ → ℝ) (f g : σ → ℝ) (i : σ) :
    switching r (fun j => f j - g j) i = switching r f i - switching r g i := by
  simp only [switching]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma extinction_unique {T : ℝ} {M : Model σ} (hM : Valid T M) {E E' : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (hE' : IsExtinction T M E') : ∀ x ∈ Icc 0 T, E' x = E x := by
  have hl : Lin T (gen (fun x i => -(M.lam x i + M.mu x i) + M.lam x i * (E' x i + E x i)) M.q) 0
      (fun x i => E' x i - E x i) := by
    refine Lin.of_eq (fun x hx i => (hE'.ode x hx i).sub (hE.ode x hx i)) fun x hx i => ?_
    rw [gen_sum, switching_sub]
    ring
  have hz : Lin T (gen (fun x i => -(M.lam x i + M.mu x i) + M.lam x i * (E' x i + E x i)) M.q) 0
      (fun (_ : ℝ) (_ : σ) => (0 : ℝ)) := fun x hx i => by
    simpa using hasDerivWithinAt_const x (Icc 0 T) (0 : ℝ)
  intro x hx
  have := lin_unique le_rfl (gen_cont (fun i => (((hM.lam_cont i).add (hM.mu_cont i)).neg.add
    ((hM.lam_cont i).mul ((hE'.cont i).add (hE.cont i))))) hM.q_cont) hl hz
    (by funext i; simp [hE.today, hE'.today]) x hx
  funext i
  exact sub_eq_zero.1 (congrFun this i)

lemma extinction_aux {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) :
    ∃ E, IsExtinction T M E ∧ ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i < 1 := by
  obtain ⟨c, hcb, hcl, hc0, hc1, hcid⟩ : ∃ c : ℝ → ℝ, (∀ y, 0 ≤ c y ∧ c y ≤ 1) ∧
      (∀ y z, |c y - c z| ≤ |y - z|) ∧ (∀ y ≤ 0, c y = 0) ∧ (∀ y, 1 ≤ y → c y = 1) ∧
      (∀ y, 0 ≤ y → y ≤ 1 → c y = y) := by
    refine ⟨fun y => max 0 (min 1 y), fun y => ⟨le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, fun y z => clamp_lip 0 1 y z, fun y hy => ?_,
      fun y hy => ?_, fun y h0 h1 => ?_⟩
    · simp only [min_eq_right (hy.trans zero_le_one), max_eq_left hy]
    · simp only [min_eq_left hy, max_eq_right zero_le_one]
    · simp only [min_eq_right h1, max_eq_right h0]
  obtain ⟨E, hE0, hE⟩ := ode_clamp hT M.mu M.lam
    (gen (fun x i => -(M.lam x i + M.mu x i)) M.q) hM.mu_cont hM.lam_cont
    (gen_cont (fun i => ((hM.lam_cont i).add (hM.mu_cont i)).neg) hM.q_cont)
    c (R := 1) zero_le_one
    (fun y => abs_le.2 ⟨by linarith [(hcb y).1], (hcb y).2⟩) hcl (fun _ => 0)
  have hE' : ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => E y i)
      (M.mu x i + (-(M.lam x i + M.mu x i) * c (E x i)
        + switching (M.q x) (fun j => c (E x j)) i) + M.lam x i * c (E x i) ^ 2)
      (Icc 0 T) x := fun x hx i => (hE x hx i).congr_deriv (by
    rw [gen_sum (fun x i => -(M.lam x i + M.mu x i)) M.q x (fun j => c (E x j)) i])
  have hnn : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i := by
    intro x hx i
    refine nonneg_of_deriv (fun x hx => hE' x hx i) (by rw [hE0]) ?_ x hx
    intro y hy hneg
    have h1 : 0 ≤ switching (M.q y) (fun j => c (E y j)) i := by
      apply Finset.sum_nonneg
      intro j hj
      apply mul_nonneg (hM.q_nonneg y hy i j (Finset.ne_of_mem_erase hj).symm)
      simp only [hc0 _ hneg.le, sub_zero]
      exact (hcb _).1
    have h2 := hM.mu_nonneg y hy i
    rw [hc0 _ hneg.le]
    nlinarith
  have hle : ∀ x ∈ Icc 0 T, ∀ i, E x i ≤ 1 := by
    intro x hx i
    have := nonneg_of_deriv (f := fun x => 1 - E x i) (fun x hx => (hE' x hx i).const_sub 1)
      (by simp [hE0]) ?_ x hx
    · linarith
    · intro y hy hneg
      have hy1 : 1 ≤ E y i := by linarith
      have h1 : switching (M.q y) (fun j => c (E y j)) i ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        apply mul_nonpos_of_nonneg_of_nonpos
          (hM.q_nonneg y hy i j (Finset.ne_of_mem_erase hj).symm)
        simp only [hc1 _ hy1]
        linarith [(hcb (E y j)).2]
      rw [hc1 _ hy1]
      linarith
  have hext : IsExtinction T M E := by
    refine ⟨fun i => by rw [hE0], fun x hx i => (hE' x hx i).congr_deriv ?_⟩
    have e : ∀ j, c (E x j) = E x j := fun j => hcid _ (hnn x hx j) (hle x hx j)
    simp only [e]
    ring
  refine ⟨E, hext, fun x hx i => ⟨hnn x hx i, ?_⟩⟩
  have hs : Lin T (gen (fun x i => M.lam x i * E x i - M.mu x i) M.q) 0
      (fun x i => 1 - E x i) := by
    refine Lin.of_eq (fun x hx i => (hext.ode x hx i).const_sub 1) fun x hx i => ?_
    rw [gen_sum, switching_sub]
    have : switching (M.q x) (fun _ => (1 : ℝ)) i = 0 := by simp [switching]
    rw [this]
    ring
  have := lin_pos le_rfl (gen_cont (fun i => ((hM.lam_cont i).mul (hext.cont i)).sub
    (hM.mu_cont i)) hM.q_cont) (fun x hx i j hij => by
      rw [gen_off _ _ _ hij]; exact hM.q_nonneg x hx i j hij) hs
    (fun i => by simp [hE0]) i (by simp [hE0]) x hx
  linarith

lemma ext_bounds {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i < 1 := by
  obtain ⟨E₀, hE₀, hb⟩ := extinction_aux hT hM
  intro x hx i
  rw [extinction_unique hM hE₀ hE x hx]
  exact hb x hx i

lemma ext_C1 {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (i : σ) : ContDiffOn ℝ 1 (fun x => E x i) (Icc 0 T) := by
  have hu := uniqueDiffOn_Icc hT
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun x hx => (hE.ode x hx i).differentiableWithinAt, ?_⟩
  have hc : ContinuousOn (fun x => M.mu x i - (M.lam x i + M.mu x i) * E x i
      + M.lam x i * E x i ^ 2 + switching (M.q x) (E x) i) (Icc 0 T) := by
    refine (((hM.mu_cont i).sub (((hM.lam_cont i).add (hM.mu_cont i)).mul (hE.cont i))).add
      ((hM.lam_cont i).mul ((hE.cont i).pow 2))).add (continuousOn_finsetSum _ fun j hj => ?_)
    exact (hM.q_cont i j (Finset.ne_of_mem_erase hj).symm).mul ((hE.cont j).sub (hE.cont i))
  exact hc.congr fun x hx => (hE.ode x hx i).derivWithin (hu x hx)

theorem extinction_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M) :
    ∃ E, IsExtinction T M E ∧ (∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i < 1) ∧
      ∀ E', IsExtinction T M E' → ∀ x ∈ Icc 0 T, E' x = E x := by
  obtain ⟨E, hE, hb⟩ := extinction_aux hT.le hM
  exact ⟨E, hE, hb, fun E' hE' => extinction_unique hM hE hE'⟩

/-! ### Likelihood -/

lemma Tree.age_nonneg : ∀ t : Tree σ, t.Dated → 0 ≤ t.age
  | .tip _, _ => le_rfl
  | .node _ l _, h => (Tree.age_nonneg l h.2.2.1).trans h.1.le

/-- The matrix of `Evolves`. -/
def evoMat (M : Model σ) (E : ℝ → σ → ℝ) : ℝ → σ → σ → ℝ :=
  gen (fun x i => -(M.lam x i + M.mu x i) + 2 * M.lam x i * E x i) M.q

lemma evoMat_cont {T : ℝ} {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (i j : σ) :
    ContinuousOn (fun x => evoMat M E x i j) (Icc 0 T) :=
  gen_cont (fun i => ((hM.lam_cont i).add (hM.mu_cont i)).neg.add
    ((continuousOn_const.mul (hM.lam_cont i)).mul (hE.cont i))) hM.q_cont i j

lemma evolves_iff {T a : ℝ} {M : Model σ} {E D : ℝ → σ → ℝ} :
    Evolves T M E a D ↔ Lin T (evoMat M E) a D := by
  have e : ∀ x i, ∑ j, evoMat M E x i j * D x j = -(M.lam x i + M.mu x i) * D x i
      + 2 * M.lam x i * E x i * D x i + switching (M.q x) (D x) i := fun x i => by
    rw [evoMat, gen_sum]; ring
  simp only [Evolves, Lin, e]

theorem likelihood_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (t : Tree σ) (ht : t.Dated) (hage : t.age < T) :
    ∃ D, IsLikelihood T M E t D ∧
      ∀ D', IsLikelihood T M E t D' → ∀ x ∈ Icc t.age T, D' x = D x := by
  have hB := evoMat_cont hM hE
  induction t with
  | tip k =>
    obtain ⟨D, hD0, hD⟩ := lin_exists' le_rfl hT.le hB (fun i => if i = k then 1 else 0)
    refine ⟨D, ⟨fun i => by rw [hD0], evolves_iff.2 hD⟩, fun D' hD' => ?_⟩
    exact lin_unique le_rfl hB (evolves_iff.1 hD'.2) hD (by funext i; rw [hD'.1, hD0])
  | node x l r ihl ihr =>
    have hx : x < T := hage
    have h0x : 0 ≤ x := Tree.age_nonneg _ ht
    obtain ⟨Dl, hDl, hul⟩ := ihl ht.2.2.1 (ht.1.trans hx)
    obtain ⟨Dr, hDr, hur⟩ := ihr ht.2.2.2 (ht.2.1.trans hx)
    obtain ⟨D, hD0, hD⟩ := lin_exists' h0x hx.le hB (fun i => M.lam x i * Dl x i * Dr x i)
    refine ⟨D, ⟨⟨Dl, Dr, hDl, hDr, fun i => by rw [hD0]⟩, evolves_iff.2 hD⟩, ?_⟩
    rintro D' ⟨⟨Dl', Dr', hDl', hDr', h'⟩, hev⟩
    exact lin_unique h0x hB (evolves_iff.1 hev) hD (by
      funext i
      rw [h', hD0, hul Dl' hDl' x ⟨ht.1.le, hx.le⟩, hur Dr' hDr' x ⟨ht.2.1.le, hx.le⟩])

/-! ### The seen system -/

/-- The likelihood equations written with the seen rates only. -/
def IsSeen (T : ℝ) (b : ℝ → σ → ℝ) (N : ℝ → σ → σ → ℝ) : Tree σ → (ℝ → σ → ℝ) → Prop
  | .tip k, F => (∀ i, F 0 i = if i = k then 1 else 0) ∧ Lin T N 0 F
  | .node x l r, F => (∃ Fl Fr, IsSeen T b N l Fl ∧ IsSeen T b N r Fr ∧
      ∀ i, F x i = b x i * Fl x i * Fr x i) ∧ Lin T N x F

/-- The matrix of the seen system. -/
def seenMat (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) : ℝ → σ → σ → ℝ := gen (fun x i => - b x i) a

lemma seen_unique {T : ℝ} {b b' : ℝ → σ → ℝ} {N N' : ℝ → σ → σ → ℝ}
    (hb : ∀ x ∈ Icc 0 T, ∀ i, b x i = b' x i) (hN : ∀ x ∈ Icc 0 T, ∀ i j, N x i j = N' x i j)
    (hc : ∀ i j, ContinuousOn (fun x => N x i j) (Icc 0 T)) (t : Tree σ) (ht : t.Dated)
    (hage : t.age < T) : ∀ F F', IsSeen T b N t F → IsSeen T b' N' t F' →
      ∀ x ∈ Icc t.age T, F x = F' x := by
  have hL : ∀ a, 0 ≤ a → ∀ F, Lin T N' a F → Lin T N a F := fun a ha F h x hx i =>
    (h x hx i).congr_deriv (Finset.sum_congr rfl fun j _ => by
      rw [hN x ⟨ha.trans hx.1, hx.2⟩])
  induction t with
  | tip k =>
    intro F F' hF hF'
    exact lin_unique le_rfl hc hF.2 (hL 0 le_rfl _ hF'.2) (by funext i; rw [hF.1, hF'.1])
  | node x l r ihl ihr =>
    have hx : x < T := hage
    have h0x : 0 ≤ x := Tree.age_nonneg _ ht
    rintro F F' ⟨⟨Fl, Fr, hl, hr, h⟩, hF⟩ ⟨⟨Fl', Fr', hl', hr', h'⟩, hF'⟩
    refine lin_unique h0x hc hF (hL x h0x _ hF') ?_
    funext i
    rw [h, h', hb x ⟨h0x, hx.le⟩,
      ihl ht.2.2.1 (ht.1.trans hx) _ _ hl hl' x ⟨ht.1.le, hx.le⟩,
      ihr ht.2.2.2 (ht.2.1.trans hx) _ _ hr hr' x ⟨ht.2.1.le, hx.le⟩]

lemma seenSwitch_cont {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (i j : σ) (hij : i ≠ j) :
    ContinuousOn (fun x => seenSwitch M E x i j) (Icc 0 T) :=
  ((hM.q_cont i j hij).mul (continuousOn_const.sub (hE.cont j))).div
    (continuousOn_const.sub (hE.cont i))
    fun x hx => by linarith [(ext_bounds hT hM hE x hx i).2]

lemma seenSplit_cont {T : ℝ} {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (i : σ) : ContinuousOn (fun x => seenSplit M E x i) (Icc 0 T) :=
  (hM.lam_cont i).mul (continuousOn_const.sub (hE.cont i))

lemma seenMat_cont {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (i j : σ) :
    ContinuousOn (fun x => seenMat (seenSplit M E) (seenSwitch M E) x i j) (Icc 0 T) :=
  gen_cont (fun i => (seenSplit_cont hM hE i).neg) (seenSwitch_cont hT hM hE) i j

/-- D/s solves the seen system. -/
lemma evolves_seen {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) {M : Model σ} (hM : Valid T M)
    {E : ℝ → σ → ℝ} (hE : IsExtinction T M E) {D : ℝ → σ → ℝ} (hD : Evolves T M E a D) :
    Lin T (seenMat (seenSplit M E) (seenSwitch M E)) a (fun x i => D x i / (1 - E x i)) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha le_rfl
  have hs : ∀ x ∈ Icc a T, ∀ i, 1 - E x i ≠ 0 := fun x hx i => by
    linarith [(ext_bounds hT hM hE x (hsub hx) i).2]
  refine Lin.of_eq (fun x hx i => (hD x hx i).div
    (((hE.ode x (hsub hx) i).mono hsub).const_sub 1) (hs x hx i)) fun x hx i => ?_
  have h1 : switching (seenSwitch M E x) (fun j => D x j / (1 - E x j)) i
      = switching (M.q x) (D x) i / (1 - E x i)
        + D x i * switching (M.q x) (E x) i / (1 - E x i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hs x hx i
    have hj := hs x hx j
    simp only [seenSwitch]
    field_simp
    ring
  rw [seenMat, gen_sum, h1, seenSplit]
  have hi := hs x hx i
  field_simp
  ring

lemma like_seen {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (t : Tree σ) (ht : t.Dated) (hage : t.age < T) :
    ∀ D, IsLikelihood T M E t D → IsSeen T (seenSplit M E)
      (seenMat (seenSplit M E) (seenSwitch M E)) t (fun x i => D x i / (1 - E x i)) := by
  induction t with
  | tip k =>
    intro D hD
    exact ⟨fun i => by simp [hD.1, hE.today], evolves_seen hT le_rfl hM hE hD.2⟩
  | node x l r ihl ihr =>
    have hx : x < T := hage
    have h0x : 0 ≤ x := Tree.age_nonneg _ ht
    rintro D ⟨⟨Dl, Dr, hl, hr, h⟩, hev⟩
    refine ⟨⟨_, _, ihl ht.2.2.1 (ht.1.trans hx) _ hl, ihr ht.2.2.2 (ht.2.1.trans hx) _ hr,
      fun i => ?_⟩, evolves_seen hT h0x hM hE hev⟩
    have hi : 1 - E x i ≠ 0 := by linarith [(ext_bounds hT hM hE x ⟨h0x, hx.le⟩ i).2]
    simp only [h, seenSplit]
    field_simp

/-- The easy direction of `same_law_iff`. -/
lemma same_law_of_seen {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (ho : E T o = E' T o)
    (h : ∀ x ∈ Icc 0 T, ∀ i, seenSplit M E x i = seenSplit M' E' x i ∧
        ∀ j, i ≠ j → seenSwitch M E x i j = seenSwitch M' E' x i j) :
    SameLaw T o M E M' E' := by
  refine ⟨ho, fun t ht hage D D' hD hD' => ?_⟩
  have := seen_unique (fun x hx i => (h x hx i).1)
    (fun x hx i j => gen_congr (fun i => by simp only [(h x hx i).1])
      (fun i j hij => (h x hx i).2 j hij) i j) (seenMat_cont hT.le hM hE) t ht hage _ _
    (like_seen hT.le hM hE t ht hage D hD) (like_seen hT.le hM' hE' t ht hage D' hD')
    T ⟨hage.le, le_rfl⟩
  have h1 := congrFun this o
  have hi : 1 - E T o ≠ 0 := by linarith [(ext_bounds hT.le hM hE T ⟨hT.le, le_rfl⟩ o).2]
  simp only [← ho] at h1
  exact (div_left_inj' hi).1 h1

/-! ## Part D: from the law back to the seen rates -/

/-- Everything about one seen system: smooth positive b, matrix N, fundamental matrix, inverse. -/
structure Fd (T : ℝ) (b : ℝ → σ → ℝ) (N : ℝ → σ → σ → ℝ) (U W : ℝ → Matrix σ σ ℝ) : Prop where
  b_C1 : ∀ i, ContDiffOn ℝ 1 (fun x => b x i) (Icc 0 T)
  b_pos : ∀ x ∈ Icc 0 T, ∀ i, 0 < b x i
  N_cont : ∀ i j, ContinuousOn (fun x => N x i j) (Icc 0 T)
  U0 : U 0 = 1
  U_lin : ∀ j, Lin T N 0 (fun x i => U x i j)
  W_cont : ∀ i j, ContinuousOn (fun x => W x i j) (Icc 0 T)
  WU : ∀ x ∈ Icc 0 T, W x * U x = 1
  UW : ∀ x ∈ Icc 0 T, U x * W x = 1

lemma Fd.U_cont {T : ℝ} {b : ℝ → σ → ℝ} {N : ℝ → σ → σ → ℝ} {U W : ℝ → Matrix σ σ ℝ}
    (h : Fd T b N U W) (i j : σ) : ContinuousOn (fun x => U x i j) (Icc 0 T) :=
  (h.U_lin j).cont i

/-- A row vector killed by an invertible matrix is zero. -/
lemma row_zero {U W : Matrix σ σ ℝ} (h : U * W = 1) (r : σ → ℝ)
    (hr : ∀ l, ∑ k, r k * U k l = 0) : ∀ k, r k = 0 := by
  have h1 : Matrix.vecMul r U = 0 := by
    funext l
    simpa [Matrix.vecMul, dotProduct] using hr l
  have h2 : Matrix.vecMul r (U * W) = 0 := by
    rw [← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
  rw [h, Matrix.vecMul_one] at h2
  exact fun k => congrFun h2 k

lemma rigid_alg {U W U' W' : Matrix σ σ ℝ} (h1 : U * W = 1) (h3 : U' * W' = 1)
    (b b' δ δ' : σ → ℝ) (hδ : ∀ m, δ' m ≠ 0)
    (hP : ∀ j k, ∑ m, δ m * U m j * U m k = ∑ m, δ' m * U' m j * U' m k)
    (hQ : ∀ j k l, ∑ m, δ m * (b m * U m l) * U m j * U m k
      = ∑ m, δ' m * (b' m * U' m l) * U' m j * U' m k) (i j l : σ) :
    (U' * W) i j * (b j * U j l) = (b' i * U' i l) * (U' * W) i j := by
  have key : ∀ (ε : σ → ℝ) (X : Matrix σ σ ℝ) (j k : σ),
      (X.transpose * Matrix.diagonal ε * X) j k = ∑ m, ε m * X m j * X m k := by
    intro ε X j k
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  have HP : U.transpose * Matrix.diagonal δ * U = U'.transpose * Matrix.diagonal δ' * U' := by
    ext j k; rw [key, key, hP]
  have HQ : U.transpose * Matrix.diagonal (fun m => δ m * (b m * U m l)) * U
      = U'.transpose * Matrix.diagonal (fun m => δ' m * (b' m * U' m l)) * U' := by
    ext j k; rw [key, key, hQ]
  have e1 : Matrix.diagonal (fun m => δ m * (b m * U m l))
      = Matrix.diagonal δ * Matrix.diagonal (fun m => b m * U m l) :=
    (Matrix.diagonal_mul_diagonal _ _).symm
  have e2 : Matrix.diagonal (fun m => δ' m * (b' m * U' m l))
      = Matrix.diagonal δ' * Matrix.diagonal (fun m => b' m * U' m l) :=
    (Matrix.diagonal_mul_diagonal _ _).symm
  set D := Matrix.diagonal (fun m => b m * U m l) with hD
  set D' := Matrix.diagonal (fun m => b' m * U' m l) with hD'
  rw [e1, e2] at HQ
  have H : U'.transpose * Matrix.diagonal δ' * (D' * (U' * W))
      = U'.transpose * Matrix.diagonal δ' * (U' * W * D) := by
    calc U'.transpose * Matrix.diagonal δ' * (D' * (U' * W))
        = (U'.transpose * (Matrix.diagonal δ' * D') * U') * W := by simp only [Matrix.mul_assoc]
      _ = (U.transpose * (Matrix.diagonal δ * D) * U) * W := by rw [HQ]
      _ = U.transpose * Matrix.diagonal δ * D * (U * W) := by simp only [Matrix.mul_assoc]
      _ = U.transpose * Matrix.diagonal δ * (U * W) * D := by
          rw [h1, Matrix.mul_one, Matrix.mul_one]
      _ = (U.transpose * Matrix.diagonal δ * U) * W * D := by simp only [Matrix.mul_assoc]
      _ = (U'.transpose * Matrix.diagonal δ' * U') * W * D := by rw [HP]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hinv : Matrix.diagonal (fun m => (δ' m)⁻¹) * W'.transpose
      * (U'.transpose * Matrix.diagonal δ') = 1 := by
    calc _ = Matrix.diagonal (fun m => (δ' m)⁻¹) * (W'.transpose * U'.transpose)
          * Matrix.diagonal δ' := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← Matrix.transpose_mul, h3, Matrix.transpose_one, Matrix.mul_one,
            Matrix.diagonal_mul_diagonal]
          simp [hδ]
  have H2 : D' * (U' * W) = U' * W * D := by
    have := congrArg (fun X => Matrix.diagonal (fun m => (δ' m)⁻¹) * W'.transpose * X) H
    simpa only [← Matrix.mul_assoc _ (U'.transpose * Matrix.diagonal δ') _, hinv,
      Matrix.one_mul] using this
  have H3 := congrFun (congrFun H2 i) j
  rw [hD, hD', Matrix.diagonal_mul, Matrix.mul_diagonal] at H3
  exact H3.symm

/-- Step 2: the tree data force diag(b) U = diag(b') U'. -/
lemma rigid {T : ℝ} (hT : 0 < T) {b b' : ℝ → σ → ℝ} {N N' : ℝ → σ → σ → ℝ}
    {U W U' W' : ℝ → Matrix σ σ ℝ} (h : Fd T b N U W) (h' : Fd T b' N' U' W')
    (hd : ∀ x ∈ Ioo 0 T, ∃ δ δ' : σ → ℝ, (∀ m, δ' m ≠ 0) ∧
      (∀ j k, ∑ m, δ m * U x m j * U x m k = ∑ m, δ' m * U' x m j * U' x m k) ∧
      ∀ j k l, ∑ m, δ m * (b x m * U x m l) * U x m j * U x m k
        = ∑ m, δ' m * (b' x m * U' x m l) * U' x m j * U' x m k) :
    ∀ x ∈ Icc 0 T, ∀ i l, b x i * U x i l = b' x i * U' x i l := by
  -- relation (1)
  have hrel : ∀ x ∈ Ioo 0 T, ∀ i j l, (U' x * W x) i j * (b x j * U x j l)
      = (b' x i * U' x i l) * (U' x * W x) i j := by
    intro x hx i j l
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨δ, δ', hδ, hP, hQ⟩ := hd x hx
    exact rigid_alg (h.UW x hx') (h'.UW x hx') (b x) (b' x) δ δ' hδ hP hQ i j l
  -- a row of G has at most one nonzero entry
  have hone : ∀ x ∈ Ioo 0 T, ∀ i j k, (U' x * W x) i j ≠ 0 → (U' x * W x) i k ≠ 0 → j = k := by
    intro x hx i j k hj hk
    have hx' := Ioo_subset_Icc_self hx
    by_contra hjk
    have hr : ∀ l, b x j * U x j l = b x k * U x k l := by
      intro l
      have e1 := hrel x hx i j l
      have e2 := hrel x hx i k l
      rw [mul_comm] at e1 e2
      exact (mul_right_cancel₀ hj e1).trans (mul_right_cancel₀ hk e2).symm
    have := row_zero (h.UW x hx') (fun m => (if m = j then b x j else 0) - if m = k then b x k else 0)
      (fun l => by simp [sub_mul, Finset.sum_sub_distrib, hr l]) j
    simp only [ite_true, hjk, ite_false, sub_zero] at this
    exact (h.b_pos x hx' j).ne' this
  -- every row of G is nonzero
  have hrow : ∀ x ∈ Icc 0 T, ∀ i, 0 < ∑ j, (U' x * W x) i j ^ 2 := by
    intro x hx i
    by_contra hcon
    have hz : ∑ j, (U' x * W x) i j ^ 2 = 0 :=
      le_antisymm (not_lt.1 hcon) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hz' : ∀ j, (U' x * W x) i j = 0 := fun j => by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 hz j (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    have e : (U' x * W x) * (U x * W' x) = 1 := by
      calc _ = U' x * (W x * U x) * W' x := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [h.WU x hx, Matrix.mul_one, h'.UW x hx]
    have e2 := congrFun (congrFun e i) i
    rw [Matrix.mul_apply] at e2
    simp [hz'] at e2
  have hGc : ∀ i j, ContinuousOn (fun x => (U' x * W x) i j) (Icc 0 T) := by
    intro i j
    simp only [Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun k _ => (h'.U_cont i k).mul (h.W_cont k j)
  -- the diagonal of G never vanishes
  have hdiag : ∀ x ∈ Ioo 0 T, ∀ i, (U' x * W x) i i ≠ 0 := by
    intro x hx i hcon
    have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc le_rfl hx.2.le
    have hc : ContinuousOn (fun y => (U' y * W y) i i ^ 2 / ∑ j, (U' y * W y) i j ^ 2)
        (Icc 0 x) :=
      (((hGc i i).pow 2).div (continuousOn_finsetSum _ fun j _ => (hGc i j).pow 2)
        fun y hy => (hrow y hy i).ne').mono hsub
    have hG0 : U' 0 * W 0 = 1 := by
      have := h.UW 0 ⟨le_rfl, hT.le⟩
      rw [h.U0, Matrix.one_mul] at this
      rw [h'.U0, this, Matrix.one_mul]
    have hv0 : (U' 0 * W 0) i i ^ 2 / ∑ j, (U' 0 * W 0) i j ^ 2 = 1 := by
      rw [hG0]; simp [Matrix.one_apply]
    have hvx : (U' x * W x) i i ^ 2 / ∑ j, (U' x * W x) i j ^ 2 = 0 := by rw [hcon]; simp
    have hmem : (1 / 2 : ℝ) ∈ Icc ((U' x * W x) i i ^ 2 / ∑ j, (U' x * W x) i j ^ 2)
        ((U' 0 * W 0) i i ^ 2 / ∑ j, (U' 0 * W 0) i j ^ 2) := by
      rw [hv0, hvx]; constructor <;> norm_num
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc' hx.1.le hc hmem
    simp only at hyv
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [hv0] at hyv
      norm_num at hyv
    have hy' : y ∈ Ioo 0 T := ⟨lt_of_le_of_ne hy.1 hy0.symm, hy.2.trans_lt hx.2⟩
    by_cases hz : (U' y * W y) i i = 0
    · rw [hz] at hyv
      norm_num at hyv
    · have : ∑ j, (U' y * W y) i j ^ 2 = (U' y * W y) i i ^ 2 := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          by_contra hne
          exact hji (hone y hy' i j i (fun h0 => hne (by rw [h0]; norm_num)) hz)
        · simp
      rw [this, div_self (pow_ne_zero 2 hz)] at hyv
      norm_num at hyv
  intro x hx i l
  have heq : EqOn (fun x => b x i * U x i l) (fun x => b' x i * U' x i l) (Ioo 0 T) := by
    intro y hy
    have e := hrel y hy i i l
    rw [mul_comm] at e
    exact mul_right_cancel₀ (hdiag y hy i) e
  exact heq.of_subset_closure ((h.b_C1 i).continuousOn.mul (h.U_cont i l))
    ((h'.b_C1 i).continuousOn.mul (h'.U_cont i l)) Ioo_subset_Icc_self
    (by rw [closure_Ioo hT.ne]) hx

/-- Step 3: recover b and a. -/
lemma recover {T : ℝ} (hT : 0 < T) {b b' : ℝ → σ → ℝ} {a a' : ℝ → σ → σ → ℝ}
    {U W U' W' : ℝ → Matrix σ σ ℝ} (h : Fd T b (seenMat b a) U W)
    (h' : Fd T b' (seenMat b' a') U' W')
    (hV : ∀ x ∈ Icc 0 T, ∀ i l, b x i * U x i l = b' x i * U' x i l) :
    ∀ x ∈ Icc 0 T, ∀ i, b x i = b' x i ∧ ∀ j, i ≠ j → a x i j = a' x i j := by
  have hu := uniqueDiffOn_Icc hT
  -- derivative of b
  set β : ℝ → σ → ℝ := fun x i => derivWithin (fun y => b y i) (Icc 0 T) x with hβ
  set β' : ℝ → σ → ℝ := fun x i => derivWithin (fun y => b' y i) (Icc 0 T) x with hβ'
  have hb : ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => b y i) (β x i) (Icc 0 T) x :=
    fun x hx i => (((h.b_C1 i).differentiableOn one_ne_zero) x hx).hasDerivWithinAt
  have hb' : ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => b' y i) (β' x i) (Icc 0 T) x :=
    fun x hx i => (((h'.b_C1 i).differentiableOn one_ne_zero) x hx).hasDerivWithinAt
  have hβc : ∀ i, ContinuousOn (fun x => β x i) (Icc 0 T) := fun i =>
    (h.b_C1 i).continuousOn_derivWithin hu le_rfl
  let K : ℝ → σ → σ → ℝ := fun x i k => b x i * seenMat b a x i k + if i = k then β x i else 0
  let K' : ℝ → σ → σ → ℝ := fun x i k =>
    b' x i * seenMat b' a' x i k + if i = k then β' x i else 0
  have hKU : ∀ x i l, ∑ k, K x i k * U x k l
      = β x i * U x i l + b x i * ∑ k, seenMat b a x i k * U x k l := by
    intro x i l
    simp only [K, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    ring
  have hKU' : ∀ x i l, ∑ k, K' x i k * U' x k l
      = β' x i * U' x i l + b' x i * ∑ k, seenMat b' a' x i k * U' x k l := by
    intro x i l
    simp only [K', add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
    ring
  have hKK : ∀ x ∈ Icc 0 T, ∀ i k, K x i k * b' x k = K' x i k * b x k := by
    intro x hx i k
    have hdV : ∀ l, ∑ k, K x i k * U x k l = ∑ k, K' x i k * U' x k l := by
      intro l
      rw [hKU, hKU']
      have d1 := (hb x hx i).mul (h.U_lin l x hx i)
      have d2 := (hb' x hx i).mul (h'.U_lin l x hx i)
      have d3 := d2.congr (f₁ := fun y => b y i * U y i l) (fun y hy => hV y hy i l) (hV x hx i l)
      exact (hu x hx).eq_deriv _ d1 d3
    have := row_zero (h.UW x hx) (fun k => K x i k - K' x i k * b x k / b' x k) (fun l => by
      have e : ∀ k, (K x i k - K' x i k * b x k / b' x k) * U x k l
          = K x i k * U x k l - K' x i k * U' x k l := fun k => by
        have h1 := hV x hx k l
        have h2 := (h'.b_pos x hx k).ne'
        have h3 : U' x k l = b x k * U x k l / b' x k := by rw [h1]; field_simp
        rw [h3]; ring
      simp only [e, Finset.sum_sub_distrib, hdV l, sub_self]) k
    have h2 := (h'.b_pos x hx k).ne'
    have h3 : K x i k = K' x i k * b x k / b' x k := sub_eq_zero.1 this
    rw [h3]; field_simp
  have hrs : ∀ x i, β x i = ∑ k, K x i k + b x i ^ 2 := by
    intro x i
    have := gen_sum (fun x i => - b x i) a x (fun _ => 1) i
    simp only [mul_one, switching, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [K, Finset.sum_add_distrib, ← Finset.mul_sum, seenMat, this, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  have hrs' : ∀ x i, β' x i = ∑ k, K' x i k + b' x i ^ 2 := by
    intro x i
    have := gen_sum (fun x i => - b' x i) a' x (fun _ => 1) i
    simp only [mul_one, switching, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [K', Finset.sum_add_distrib, ← Finset.mul_sum, seenMat, this, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    ring
  -- b - b' solves a linear system
  let C : ℝ → σ → σ → ℝ := fun x i k => K x i k / b x k + if i = k then b x i + b' x i else 0
  have hCc : ∀ i k, ContinuousOn (fun x => C x i k) (Icc 0 T) := by
    intro i k
    have hbc := fun i => (h.b_C1 i).continuousOn
    have hbc' := fun i => (h'.b_C1 i).continuousOn
    have hKc : ContinuousOn (fun x => K x i k) (Icc 0 T) := by
      refine ((hbc i).mul (h.N_cont i k)).add ?_
      split_ifs
      · exact hβc i
      · exact continuousOn_const
    refine (hKc.div (hbc k) fun x hx => (h.b_pos x hx k).ne').add ?_
    split_ifs
    · exact (hbc i).add (hbc' i)
    · exact continuousOn_const
  have hlin : Lin T C 0 (fun x i => b x i - b' x i) := by
    refine Lin.of_eq (fun x hx i => (hb x hx i).sub (hb' x hx i)) fun x hx i => ?_
    have e : ∀ k, C x i k * (b x k - b' x k) = K x i k - K' x i k
        + if i = k then (b x i + b' x i) * (b x i - b' x i) else 0 := by
      intro k
      have h1 := hKK x hx i k
      have h2 := (h.b_pos x hx k).ne'
      have h3 : K' x i k = K x i k * b' x k / b x k := by rw [h1]; field_simp
      simp only [C]
      rw [h3]
      split_ifs with hik
      · subst hik; field_simp
      · field_simp; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [hrs x i, hrs' x i]
    ring
  have hzero : Lin T C 0 (fun (_ : ℝ) (_ : σ) => (0 : ℝ)) := fun x hx i => by
    simpa using hasDerivWithinAt_const x (Icc 0 T) (0 : ℝ)
  have hbb : ∀ x ∈ Icc 0 T, ∀ i, b x i = b' x i := by
    intro x hx i
    have := lin_unique le_rfl hCc hlin hzero (by
      funext i
      have := hV 0 ⟨le_rfl, hT.le⟩ i i
      rw [h.U0, h'.U0] at this
      simpa [sub_eq_zero] using this) x hx
    exact sub_eq_zero.1 (congrFun this i)
  intro x hx i
  refine ⟨hbb x hx i, fun j hij => ?_⟩
  have h1 := hKK x hx i j
  simp only [K, K', hij, ite_false, add_zero, seenMat, gen_off _ _ _ hij] at h1
  rw [hbb x hx i, hbb x hx j] at h1
  exact mul_left_cancel₀ (h'.b_pos x hx i).ne' (mul_right_cancel₀ (h'.b_pos x hx j).ne' h1)

/-! ### Step 1: what the trees say -/

lemma seen_tip {T : ℝ} {b : ℝ → σ → ℝ} {N : ℝ → σ → σ → ℝ} {U W : ℝ → Matrix σ σ ℝ}
    (h : Fd T b N U W) {j : σ} {F : ℝ → σ → ℝ} (hF : IsSeen T b N (.tip j) F) :
    ∀ x ∈ Icc 0 T, ∀ i, F x i = U x i j := by
  intro x hx i
  refine congrFun (lin_unique le_rfl h.N_cont hF.2 (h.U_lin j) ?_ x hx) i
  funext i
  rw [hF.1, h.U0, Matrix.one_apply]

lemma seen_node {T : ℝ} {b : ℝ → σ → ℝ} {N : ℝ → σ → σ → ℝ} {U W : ℝ → Matrix σ σ ℝ}
    (h : Fd T b N U W) {x : ℝ} (hx : 0 ≤ x) {l r : Tree σ} {F : ℝ → σ → ℝ}
    (hF : IsSeen T b N (.node x l r) F) : ∃ Fl Fr, IsSeen T b N l Fl ∧ IsSeen T b N r Fr ∧
      ∀ z ∈ Icc x T, ∀ i, F z i = ∑ m, (U z * W x) i m * (b x m * Fl x m * Fr x m) := by
  obtain ⟨⟨Fl, Fr, hl, hr, h0⟩, hlin⟩ := hF
  refine ⟨Fl, Fr, hl, hr, fun z hz i => ?_⟩
  rw [lin_rep hx h.N_cont h.U_lin h.UW hlin z hz i]
  simp only [h0]

lemma same_seen {T : ℝ} (hT : 0 < T) {o : σ} {M M' : Model σ} (hM : Valid T M)
    (hM' : Valid T M') {E E' : ℝ → σ → ℝ} (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (t : Tree σ) (ht : t.Dated) (hage : t.age < T) :
    ∃ F F', IsSeen T (seenSplit M E) (seenMat (seenSplit M E) (seenSwitch M E)) t F ∧
      IsSeen T (seenSplit M' E') (seenMat (seenSplit M' E') (seenSwitch M' E')) t F' ∧
      F T o = F' T o := by
  obtain ⟨D, hD, _⟩ := likelihood_exists hT M hM E hE t ht hage
  obtain ⟨D', hD', _⟩ := likelihood_exists hT M' hM' E' hE' t ht hage
  refine ⟨_, _, like_seen hT.le hM hE t ht hage D hD, like_seen hT.le hM' hE' t ht hage D' hD', ?_⟩
  simp only [h.2 t ht hage D D' hD hD', h.1]

lemma seen_connected {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (i j : σ) :
    Relation.ReflTransGen (fun k l => k ≠ l ∧ ∀ x ∈ Icc 0 T, 0 < seenSwitch M E x k l) i j := by
  refine Relation.ReflTransGen.mono (fun k l hkl => ?_) i j (hM.connected i j)
  refine ⟨hkl.1, fun x hx => ?_⟩
  have h1 := (ext_bounds hT hM hE x hx k).2
  have h2 := (ext_bounds hT hM hE x hx l).2
  exact div_pos (mul_pos (hkl.2 x hx) (by linarith)) (by linarith)

lemma seenSwitch_nonneg {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (x : ℝ) (hx : x ∈ Icc 0 T) (i j : σ) (hij : i ≠ j) :
    0 ≤ seenSwitch M E x i j := by
  have h1 := (ext_bounds hT hM hE x hx i).2
  have h2 := (ext_bounds hT hM hE x hx j).2
  exact div_nonneg (mul_nonneg (hM.q_nonneg x hx i j hij) (by linarith)) (by linarith)

lemma seenSplit_pos {T : ℝ} (hT : 0 ≤ T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (x : ℝ) (hx : x ∈ Icc 0 T) (i : σ) : 0 < seenSplit M E x i :=
  mul_pos (hM.lam_pos x hx i) (by linarith [(ext_bounds hT hM hE x hx i).2])

lemma fd_exists {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) :
    ∃ U W, Fd T (seenSplit M E) (seenMat (seenSplit M E) (seenSwitch M E)) U W := by
  obtain ⟨U, W, h0, h1, h2, h3⟩ := fund hT.le (seenMat_cont hT.le hM hE)
  exact ⟨U, W, fun i => (hM.lam_smooth i).mul (contDiffOn_const.sub (ext_C1 hT hM hE i)),
    seenSplit_pos hT.le hM hE, seenMat_cont hT.le hM hE, h0, h1, h2,
    fun x hx => (h3 x hx).1, fun x hx => (h3 x hx).2⟩

/-- The founder's row is positive before T. -/
lemma d_pos {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) {U W : ℝ → Matrix σ σ ℝ}
    (h : Fd T (seenSplit M E) (seenMat (seenSplit M E) (seenSwitch M E)) U W) (o m : σ)
    (x : ℝ) (hx : x ∈ Ico 0 T) : 0 < (U T * W x) o m := by
  obtain ⟨f, hf0, hf⟩ := lin_exists' hx.1 hx.2.le h.N_cont (Pi.single m 1)
  have h1 := lin_rep hx.1 h.N_cont h.U_lin h.UW hf T ⟨hx.2.le, le_rfl⟩ o
  have h2 : f T o = (U T * W x) o m := by
    rw [h1, hf0]; simp [Pi.single_apply]
  rw [← h2]
  refine lin_pos_all hx.1 h.N_cont (fun y hy i j hij => ?_) hf (fun i => ?_) o m ?_ ?_ T
    ⟨hx.2, le_rfl⟩
  · rw [seenMat, gen_off _ _ _ hij]; exact seenSwitch_nonneg hT.le hM hE y hy i j hij
  · rw [hf0, Pi.single_apply]; split_ifs <;> norm_num
  · rw [hf0]; simp
  · refine Relation.ReflTransGen.mono (fun k l hkl => ?_) o m (seen_connected hT.le hM hE o m)
    refine ⟨hkl.1, fun y hy => ?_⟩
    rw [seenMat, gen_off _ _ _ hkl.1]; exact hkl.2 y hy

/-- Density of ((j,k) at y, l) at x, as a function of y, is continuous. -/
lemma phi_cont {T : ℝ} {b : ℝ → σ → ℝ} {N : ℝ → σ → σ → ℝ} {U W : ℝ → Matrix σ σ ℝ}
    (h : Fd T b N U W) (x : ℝ) (o j k l : σ) :
    ContinuousOn (fun y => ∑ m, (U T * W x) o m * (b x m *
      (∑ n, (U x * W y) m n * (b y n * U y n j * U y n k)) * U x m l)) (Icc 0 T) := by
  refine continuousOn_finsetSum _ fun m _ => continuousOn_const.mul ((continuousOn_const.mul
    (continuousOn_finsetSum _ fun n _ => ContinuousOn.mul ?_
      (((h.b_C1 n).continuousOn.mul (h.U_cont n j)).mul (h.U_cont n k)))).mul continuousOn_const)
  simp only [Matrix.mul_apply]
  exact continuousOn_finsetSum _ fun p _ => continuousOn_const.mul (h.W_cont p n)

lemma tree_data {T : ℝ} (hT : 0 < T) {o : σ} {M M' : Model σ} (hM : Valid T M)
    (hM' : Valid T M') {E E' : ℝ → σ → ℝ} (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (hS : SameLaw T o M E M' E') {U W U' W' : ℝ → Matrix σ σ ℝ}
    (h : Fd T (seenSplit M E) (seenMat (seenSplit M E) (seenSwitch M E)) U W)
    (h' : Fd T (seenSplit M' E') (seenMat (seenSplit M' E') (seenSwitch M' E')) U' W') :
    ∀ x ∈ Ioo 0 T, ∃ δ δ' : σ → ℝ, (∀ m, δ' m ≠ 0) ∧
      (∀ j k, ∑ m, δ m * U x m j * U x m k = ∑ m, δ' m * U' x m j * U' x m k) ∧
      ∀ j k l, ∑ m, δ m * (seenSplit M E x m * U x m l) * U x m j * U x m k
        = ∑ m, δ' m * (seenSplit M' E' x m * U' x m l) * U' x m j * U' x m k := by
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have hTT : T ∈ Icc x T := ⟨hx.2.le, le_rfl⟩
  refine ⟨fun m => (U T * W x) o m * seenSplit M E x m,
    fun m => (U' T * W' x) o m * seenSplit M' E' x m, fun m => ?_, fun j k => ?_, fun j k l => ?_⟩
  · exact (mul_pos (d_pos hT hM' hE' h' o m x ⟨hx.1.le, hx.2⟩)
      (seenSplit_pos hT.le hM' hE' x hx' m)).ne'
  · obtain ⟨F, F', hF, hF', he⟩ := same_seen hT hM hM' hE hE' hS (.node x (.tip j) (.tip k))
      ⟨hx.1, hx.1, trivial, trivial⟩ hx.2
    obtain ⟨Fl, Fr, hl, hr, hv⟩ := seen_node h hx.1.le hF
    obtain ⟨Fl', Fr', hl', hr', hv'⟩ := seen_node h' hx.1.le hF'
    rw [hv T hTT, hv' T hTT] at he
    simp only [seen_tip h hl x hx', seen_tip h hr x hx', seen_tip h' hl' x hx',
      seen_tip h' hr' x hx'] at he
    simpa only [mul_assoc] using he
  · have heq : EqOn (fun y => ∑ m, (U T * W x) o m * (seenSplit M E x m *
          (∑ n, (U x * W y) m n * (seenSplit M E y n * U y n j * U y n k)) * U x m l))
        (fun y => ∑ m, (U' T * W' x) o m * (seenSplit M' E' x m *
          (∑ n, (U' x * W' y) m n * (seenSplit M' E' y n * U' y n j * U' y n k)) * U' x m l))
        (Ioo 0 x) := by
      intro y hy
      have hy' : y ∈ Icc 0 T := ⟨hy.1.le, hy.2.le.trans hx.2.le⟩
      obtain ⟨F, F', hF, hF', he⟩ := same_seen hT hM hM' hE hE' hS
        (.node x (.node y (.tip j) (.tip k)) (.tip l))
        ⟨hy.2, hx.1, ⟨hy.1, hy.1, trivial, trivial⟩, trivial⟩ hx.2
      obtain ⟨Fl, Fr, hl, hr, hv⟩ := seen_node h hx.1.le hF
      obtain ⟨Fl', Fr', hl', hr', hv'⟩ := seen_node h' hx.1.le hF'
      obtain ⟨F1, F2, h1, h2, hw⟩ := seen_node h hy.1.le hl
      obtain ⟨F1', F2', h1', h2', hw'⟩ := seen_node h' hy.1.le hl'
      rw [hv T hTT, hv' T hTT] at he
      simp only [hw x ⟨hy.2.le, hx.2.le⟩, hw' x ⟨hy.2.le, hx.2.le⟩, seen_tip h hr x hx',
        seen_tip h' hr' x hx', seen_tip h h1 y hy', seen_tip h h2 y hy', seen_tip h' h1' y hy',
        seen_tip h' h2' y hy'] at he
      exact he
    have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc le_rfl hx.2.le
    have := heq.of_subset_closure ((phi_cont h x o j k l).mono hsub)
      ((phi_cont h' x o j k l).mono hsub) Ioo_subset_Icc_self
      (by rw [closure_Ioo hx.1.ne]) (right_mem_Icc.2 hx.1.le)
    simp only [h.UW x hx', h'.UW x hx', Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
      (this.trans (Finset.sum_congr rfl fun m _ => ?_)) <;> ring

/-- The survivors determine the seen rates and the founder's chance, and nothing else. -/
theorem same_law_iff {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E') :
    SameLaw T o M E M' E' ↔
      E T o = E' T o ∧ ∀ x ∈ Icc 0 T, ∀ i, seenSplit M E x i = seenSplit M' E' x i ∧
        ∀ j, i ≠ j → seenSwitch M E x i j = seenSwitch M' E' x i j := by
  refine ⟨fun hS => ⟨hS.1, ?_⟩, fun h => same_law_of_seen hT o M M' hM hM' E E' hE hE' h.1 h.2⟩
  obtain ⟨U, W, h⟩ := fd_exists hT hM hE
  obtain ⟨U', W', h'⟩ := fd_exists hT hM' hE'
  exact recover hT h h' (rigid hT h h' (tree_data hT hM hM' hE hE' hS h h'))

/-! ## Part E: histories from (b, a, w) -/

/-- The model with seen rates b, a and loss odds w. -/
def histModel (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (w : ℝ → σ → ℝ) : Model σ where
  lam x i := b x i * (1 + w x i)
  mu x i := (derivWithin (fun y => w y i) (Icc 0 T) x - switching (a x) (w x) i
    + b x i * w x i * (1 + w x i)) / (1 + w x i)
  q x i j := a x i j * (1 + w x j) / (1 + w x i)

def histE (w : ℝ → σ → ℝ) (x : ℝ) (i : σ) : ℝ := w x i / (1 + w x i)

lemma switching_cont {T : ℝ} {a : ℝ → σ → σ → ℝ} {w : ℝ → σ → ℝ}
    (ha : ∀ i j, i ≠ j → ContinuousOn (fun x => a x i j) (Icc 0 T))
    (hw : ∀ i, ContinuousOn (fun x => w x i) (Icc 0 T)) (i : σ) :
    ContinuousOn (fun x => switching (a x) (w x) i) (Icc 0 T) :=
  continuousOn_finsetSum _ fun j hj =>
    (ha i j (Finset.ne_of_mem_erase hj).symm).mul ((hw j).sub (hw i))

lemma hist {T : ℝ} (hT : 0 < T) {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ} {w : ℝ → σ → ℝ}
    (hb1 : ∀ i, ContDiffOn ℝ 1 (fun x => b x i) (Icc 0 T))
    (hb0 : ∀ x ∈ Icc 0 T, ∀ i, 0 < b x i)
    (hac : ∀ i j, i ≠ j → ContinuousOn (fun x => a x i j) (Icc 0 T))
    (ha0 : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ a x i j)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun k l => k ≠ l ∧ ∀ x ∈ Icc 0 T, 0 < a x k l) i j)
    (hw1 : ∀ i, ContDiffOn ℝ 1 (fun x => w x i) (Icc 0 T)) (hw0 : ∀ i, w 0 i = 0)
    (hwn : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ w x i)
    (hineq : ∀ x ∈ Icc 0 T, ∀ i, switching (a x) (w x) i - b x i * w x i * (1 + w x i)
      ≤ derivWithin (fun y => w y i) (Icc 0 T) x) :
    Valid T (histModel T b a w) ∧ IsExtinction T (histModel T b a w) (histE w) ∧
      ∀ x ∈ Icc 0 T, ∀ i, lossOdds (histE w) x i = w x i ∧
        seenSplit (histModel T b a w) (histE w) x i = b x i ∧
        ∀ j, seenSwitch (histModel T b a w) (histE w) x i j = a x i j := by
  have hu := uniqueDiffOn_Icc hT
  have hr : ∀ x ∈ Icc 0 T, ∀ i, 0 < 1 + w x i := fun x hx i => by linarith [hwn x hx i]
  have hwc := fun i => (hw1 i).continuousOn
  have hrc : ∀ i, ContinuousOn (fun x => 1 + w x i) (Icc 0 T) := fun i =>
    continuousOn_const.add (hwc i)
  have hs : ∀ x ∈ Icc 0 T, ∀ i, 1 - histE w x i = 1 / (1 + w x i) := fun x hx i => by
    have := (hr x hx i).ne'
    simp only [histE]; field_simp; ring
  refine ⟨⟨fun i => (hb1 i).mul (contDiffOn_const.add (hw1 i)), fun x hx i =>
      mul_pos (hb0 x hx i) (hr x hx i), fun i => ?_, fun x hx i => ?_, fun i j hij => ?_,
      fun x hx i j hij => ?_, fun i j => ?_⟩, ⟨fun i => ?_, fun x hx i => ?_⟩,
      fun x hx i => ⟨?_, ?_, fun j => ?_⟩⟩
  · exact ((((hw1 i).continuousOn_derivWithin hu le_rfl).sub (switching_cont hac hwc i)).add
      (((hb1 i).continuousOn.mul (hwc i)).mul (hrc i))).div (hrc i) fun x hx => (hr x hx i).ne'
  · exact div_nonneg (by linarith [hineq x hx i]) (hr x hx i).le
  · exact ((hac i j hij).mul (hrc j)).div (hrc i) fun x hx => (hr x hx i).ne'
  · exact div_nonneg (mul_nonneg (ha0 x hx i j hij) (hr x hx j).le) (hr x hx i).le
  · refine Relation.ReflTransGen.mono (fun k l hkl => ?_) i j (hconn i j)
    exact ⟨hkl.1, fun x hx => div_pos (mul_pos (hkl.2 x hx) (hr x hx l)) (hr x hx k)⟩
  · simp [histE, hw0]
  · have hd := ((hw1 i).differentiableOn one_ne_zero x hx).hasDerivWithinAt
    refine (hd.div (hd.const_add 1) (hr x hx i).ne').congr_deriv ?_
    have h1 : switching ((histModel T b a w).q x) (histE w x) i
        = switching (a x) (w x) i / (1 + w x i) ^ 2 := by
      simp only [switching, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hi := (hr x hx i).ne'
      have hj := (hr x hx j).ne'
      simp only [histModel, histE]
      field_simp
      ring
    rw [h1]
    have hi := (hr x hx i).ne'
    simp only [histModel, histE]
    field_simp
    ring
  · have hi := (hr x hx i).ne'
    rw [lossOdds, hs x hx i, histE]
    field_simp
  · have hi := (hr x hx i).ne'
    rw [seenSplit, hs x hx i]
    simp only [histModel]
    field_simp
  · have hi := (hr x hx i).ne'
    have hj := (hr x hx j).ne'
    rw [seenSwitch, hs x hx i, hs x hx j]
    simp only [histModel]
    field_simp

/-- Equation (3) for the loss odds. -/
lemma odds_ode {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) : ∀ x ∈ Icc 0 T, ∀ i,
    HasDerivWithinAt (fun y => lossOdds E y i) (switching (seenSwitch M E x) (lossOdds E x) i
      - seenSplit M E x i * lossOdds E x i * (1 + lossOdds E x i)
      + M.mu x i * (1 + lossOdds E x i)) (Icc 0 T) x := by
  intro x hx i
  have hs : ∀ i, 1 - E x i ≠ 0 := fun i => by linarith [(ext_bounds hT.le hM hE x hx i).2]
  have hd := hE.ode x hx i
  refine (hd.div (hd.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E x) (lossOdds E x) i
      = switching (M.q x) (E x) i / (1 - E x i) ^ 2 := by
    simp only [switching, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hs i
    have hj := hs j
    simp only [seenSwitch, lossOdds]
    field_simp
    ring
  rw [h1]
  have hi := hs i
  simp only [seenSplit, lossOdds]
  field_simp
  ring

lemma odds_inv {e w : ℝ} (he : 1 - e ≠ 0) (h : e / (1 - e) = w) : e = w / (1 + w) := by
  subst h
  have : 1 + e / (1 - e) = 1 / (1 - e) := by field_simp; ring
  rw [this]; field_simp

/-- All histories with the same survivors, described by their loss odds w. -/
theorem all_histories {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (w : ℝ → σ → ℝ) :
    (∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      ∀ x ∈ Icc 0 T, ∀ i, lossOdds E' x i = w x i) ↔
    ((∀ i, ContDiffOn ℝ 1 (fun x => w x i) (Icc 0 T)) ∧ (∀ i, w 0 i = 0) ∧
      w T o = lossOdds E T o ∧ ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ w x i ∧
        switching (seenSwitch M E x) (w x) i - seenSplit M E x i * w x i * (1 + w x i)
          ≤ derivWithin (fun y => w y i) (Icc 0 T) x) := by
  have hu := uniqueDiffOn_Icc hT
  have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  constructor
  · rintro ⟨M', E', hM', hE', hS, hw⟩
    obtain ⟨ho, hseen⟩ := (same_law_iff hT o M M' hM hM' E E' hE hE').1 hS
    have hb := ext_bounds hT.le hM' hE'
    refine ⟨fun i => ?_, fun i => ?_, ?_, fun x hx i => ⟨?_, ?_⟩⟩
    · exact ((ext_C1 hT hM' hE' i).div (contDiffOn_const.sub (ext_C1 hT hM' hE' i))
        fun x hx => by linarith [(hb x hx i).2]).congr fun x hx => (hw x hx i).symm
    · rw [← hw 0 ⟨le_rfl, hT.le⟩ i]; simp [lossOdds, hE'.today]
    · rw [← hw T hTm o]; simp only [lossOdds, ho]
    · rw [← hw x hx i]
      exact div_nonneg (hb x hx i).1 (by linarith [(hb x hx i).2])
    · have hd := (odds_ode hT hM' hE' x hx i).derivWithin (hu x hx)
      rw [derivWithin_congr (f := fun y => lossOdds E' y i) (fun y hy => (hw y hy i).symm)
        (hw x hx i).symm, hd]
      have h1 : switching (seenSwitch M E x) (w x) i
          = switching (seenSwitch M' E' x) (lossOdds E' x) i := by
        simp only [switching]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [(hseen x hx i).2 j (Finset.ne_of_mem_erase hj).symm, hw x hx i, hw x hx j]
      rw [h1, (hseen x hx i).1, ← hw x hx i]
      have h2 : 0 ≤ lossOdds E' x i :=
        div_nonneg (hb x hx i).1 (by linarith [(hb x hx i).2])
      have := mul_nonneg (hM'.mu_nonneg x hx i) (by linarith : 0 ≤ 1 + lossOdds E' x i)
      linarith
  · rintro ⟨hw1, hw0, hwT, hw⟩
    obtain ⟨hV, hX, hseen⟩ := hist hT (b := seenSplit M E) (a := seenSwitch M E) (w := w)
      (fun i => (hM.lam_smooth i).mul (contDiffOn_const.sub (ext_C1 hT hM hE i)))
      (seenSplit_pos hT.le hM hE) (seenSwitch_cont hT.le hM hE) (seenSwitch_nonneg hT.le hM hE)
      (seen_connected hT.le hM hE) hw1 hw0 (fun x hx i => (hw x hx i).1)
      (fun x hx i => (hw x hx i).2)
    refine ⟨_, _, hV, hX, same_law_of_seen hT o M _ hM hV E _ hE hX ?_ fun x hx i =>
      ⟨(hseen x hx i).2.1.symm, fun j _ => ((hseen x hx i).2.2 j).symm⟩,
      fun x hx i => (hseen x hx i).1⟩
    exact odds_inv (by linarith [(ext_bounds hT.le hM hE T hTm o).2]) hwT.symm

/-- Within the class, the loss odds determine all rates. -/
theorem history_unique {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (hw : ∀ x ∈ Icc 0 T, ∀ i, lossOdds E x i = lossOdds E' x i) :
    ∀ x ∈ Icc 0 T, ∀ i, M.lam x i = M'.lam x i ∧ M.mu x i = M'.mu x i ∧
      ∀ j, i ≠ j → M.q x i j = M'.q x i j := by
  obtain ⟨_, hseen⟩ := (same_law_iff hT o M M' hM hM' E E' hE hE').1 h
  have hs : ∀ x ∈ Icc 0 T, ∀ i, 1 - E x i ≠ 0 := fun x hx i => by
    linarith [(ext_bounds hT.le hM hE x hx i).2]
  have hs' : ∀ x ∈ Icc 0 T, ∀ i, 1 - E' x i ≠ 0 := fun x hx i => by
    linarith [(ext_bounds hT.le hM' hE' x hx i).2]
  have hEE : ∀ x ∈ Icc 0 T, ∀ i, E' x i = E x i := fun x hx i =>
    (odds_inv (hs' x hx i) rfl).trans
      ((congrArg (fun w => w / (1 + w)) (hw x hx i).symm).trans (odds_inv (hs x hx i) rfl).symm)
  intro x hx i
  have hl : M.lam x i = M'.lam x i := by
    have := (hseen x hx i).1
    simp only [seenSplit, hEE x hx i] at this
    exact mul_right_cancel₀ (hs x hx i) this
  have hq : ∀ j, i ≠ j → M.q x i j = M'.q x i j := by
    intro j hij
    have := (hseen x hx i).2 j hij
    simp only [seenSwitch, hEE x hx i, hEE x hx j] at this
    exact mul_right_cancel₀ (hs x hx j) ((div_left_inj' (hs x hx i)).1 this)
  refine ⟨hl, ?_, hq⟩
  have d1 := hE.ode x hx i
  have d2 := (hE'.ode x hx i).congr (f₁ := fun y => E y i) (fun y hy => (hEE y hy i).symm)
    (hEE x hx i).symm
  have d3 := (uniqueDiffOn_Icc hT x hx).eq_deriv _ d1 d2
  have h1 : switching (M'.q x) (E' x) i = switching (M.q x) (E x) i := by
    simp only [switching]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hq j (Finset.ne_of_mem_erase hj).symm, hEE x hx i, hEE x hx j]
  rw [h1, hEE x hx i, ← hl] at d3
  apply mul_right_cancel₀ (hs x hx i)
  linarith

/-- If a founder can fail at all, then at any one past age the survivors allow every
composition v of the lost lineages. -/
theorem any_composition {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hp : 0 < E T o) (x : ℝ) (hx : x ∈ Ioo 0 T)
    (v : σ → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧
      SameLaw T o M E M' E' ∧ ∀ i, lossOdds E' x i = ε * v i := by
  have hu := uniqueDiffOn_Icc hT
  have hx0 : 0 < x := hx.1
  have hc : 0 < lossOdds E T o :=
    div_pos hp (by linarith [(ext_bounds hT.le hM hE T ⟨hT.le, le_rfl⟩ o).2])
  set c := lossOdds E T o with hcdef
  obtain ⟨K, hK0, hK⟩ := bdd_coeff (fun u i => switching (seenSwitch M E u) v i / v i)
    (fun i => (switching_cont (w := fun _ => v) (seenSwitch_cont hT.le hM hE)
      (fun _ => continuousOn_const) i).div_const _)
  have hTx : 1 < T / x := (one_lt_div hx0).2 hx.2
  have hTx0 : 0 < T / x := by linarith
  have hlog : 0 < Real.log (T / x) := Real.log_pos hTx
  set N := max 2 (T * K) with hN
  have hpw : 0 < (T / x) ^ N := Real.rpow_pos_of_pos hTx0 _
  refine ⟨c / (v o * (T / x) ^ N), div_pos hc (mul_pos (hv o) hpw), fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hevo : 0 < ε * v o := mul_pos hε0 (hv o)
  set n := Real.log (c / (ε * v o)) / Real.log (T / x) with hn
  have hNn : N ≤ n := by
    rw [hn, le_div_iff₀ hlog, ← Real.log_rpow hTx0]
    apply Real.log_le_log hpw
    have h1 := (lt_div_iff₀ (mul_pos (hv o) hpw)).1 hε.2
    rw [le_div_iff₀ hevo]
    linarith
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hNn
  have hnK : T * K ≤ n := (le_max_right _ _).trans hNn
  have hpT : (T / x) ^ n = c / (ε * v o) := by
    rw [Real.rpow_def_of_pos hTx0, hn, mul_div_cancel₀ _ hlog.ne', Real.exp_log (div_pos hc hevo)]
  have hd : ∀ u i, HasDerivAt (fun u => (u / x) ^ n * (ε * v i))
      (1 / x * n * (u / x) ^ (n - 1) * (ε * v i)) u := fun u i =>
    (((hasDerivAt_id u).div_const x).rpow_const (Or.inr (by linarith))).mul_const _
  refine Exists.elim ((all_histories hT o M hM E hE
    (fun u i => (u / x) ^ n * (ε * v i))).2
      ⟨fun i => ?_, fun i => ?_, ?_, fun u hu' i => ⟨?_, ?_⟩⟩) ?_
  · have h1 : ContDiff ℝ 1 (fun u : ℝ => u ^ n) :=
      Real.contDiff_rpow_const_of_le (n := 1) (by push_cast; linarith)
    exact ((h1.comp (contDiff_id.div_const x)).mul contDiff_const).contDiffOn
  · simp only [zero_div]
    rw [Real.zero_rpow (by linarith), zero_mul]
  · simp only [hpT]
    exact div_mul_cancel₀ c hevo.ne'
  · exact mul_nonneg (Real.rpow_nonneg (div_nonneg hu'.1 hx0.le) _) (mul_nonneg hε0.le (hv i).le)
  · have ht0 : 0 ≤ u / x := div_nonneg hu'.1 hx0.le
    rw [(hd u i).hasDerivWithinAt.derivWithin (hu u hu')]
    have h1 : switching (seenSwitch M E u) (fun i => (u / x) ^ n * (ε * v i)) i
        = (u / x) ^ n * ε * switching (seenSwitch M E u) v i := by
      simp only [switching, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : (u / x) ^ n = (u / x) ^ (n - 1) * (u / x) := by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h, Real.zero_rpow (by linarith), mul_zero]
      · rw [← Real.rpow_add_one h.ne']; congr 1; ring
    have h3 : switching (seenSwitch M E u) v i ≤ K * v i :=
      (div_le_iff₀ (hv i)).1 ((le_abs_self _).trans (hK u hu' i))
    have h4 : u * switching (seenSwitch M E u) v i ≤ n * v i := by
      calc u * switching (seenSwitch M E u) v i ≤ u * (K * v i) :=
            mul_le_mul_of_nonneg_left h3 hu'.1
        _ ≤ T * (K * v i) := mul_le_mul_of_nonneg_right hu'.2 (mul_nonneg hK0 (hv i).le)
        _ = T * K * v i := by ring
        _ ≤ n * v i := mul_le_mul_of_nonneg_right hnK (hv i).le
    have hp1 : 0 ≤ (u / x) ^ (n - 1) := Real.rpow_nonneg ht0 _
    have hpn : 0 ≤ (u / x) ^ n := Real.rpow_nonneg ht0 _
    have h5 : 0 ≤ seenSplit M E u i * ((u / x) ^ n * (ε * v i))
        * (1 + (u / x) ^ n * (ε * v i)) := by
      have := (seenSplit_pos hT.le hM hE u hu' i).le
      have := (hv i).le
      positivity
    have h6 : (u / x) ^ n * ε * switching (seenSwitch M E u) v i
        ≤ 1 / x * n * (u / x) ^ (n - 1) * (ε * v i) := by
      rw [h2]
      calc (u / x) ^ (n - 1) * (u / x) * ε * switching (seenSwitch M E u) v i
          = (u / x) ^ (n - 1) * ε / x * (u * switching (seenSwitch M E u) v i) := by ring
        _ ≤ (u / x) ^ (n - 1) * ε / x * (n * v i) := by
            apply mul_le_mul_of_nonneg_left h4; positivity
        _ = _ := by ring
    rw [h1]
    linarith
  · rintro M' ⟨E', hV, hX, hS, hw⟩
    refine ⟨M', E', hV, hX, hS, fun i => ?_⟩
    rw [hw x ⟨hx0.le, hx.2.le⟩ i, div_self hx0.ne', Real.one_rpow, one_mul]

lemma q_of_seen {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (x : ℝ) (hx : x ∈ Icc 0 T) (i j : σ) :
    M.q x i j = seenSwitch M E x i j * ((1 - E x i) / (1 - E x j)) := by
  have hi : 1 - E x i ≠ 0 := by linarith [(ext_bounds hT.le hM hE x hx i).2]
  have hj : 1 - E x j ≠ 0 := by linarith [(ext_bounds hT.le hM hE x hx j).2]
  simp only [seenSwitch]
  field_simp

lemma prod_tel (s : ℕ → ℝ) (h : ∀ k, s k ≠ 0) (n : ℕ) :
    ∏ k ∈ Finset.range n, s k / s (k + 1) = s 0 / s n := by
  induction n with
  | zero => simp [h 0]
  | succ n ih =>
    have h1 := h n
    have h2 := h (n + 1)
    rw [Finset.prod_range_succ, ih]
    field_simp

lemma cycle_aux {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (n : ℕ) (c : ℕ → σ) (hc : c n = c 0) (x : ℝ) (hx : x ∈ Icc 0 T) :
    ∏ k ∈ Finset.range n, M.q x (c k) (c (k + 1)) =
      ∏ k ∈ Finset.range n, seenSwitch M E x (c k) (c (k + 1)) := by
  have h0 : ∀ k, 1 - E x (c k) ≠ 0 := fun k => by
    linarith [(ext_bounds hT.le hM hE x hx (c k)).2]
  rw [Finset.prod_congr rfl fun k _ => q_of_seen hT hM hE x hx (c k) (c (k + 1)),
    Finset.prod_mul_distrib, prod_tel (fun k => 1 - E x (c k)) h0, hc, div_self (h0 0),
    mul_one]

/-- What is protected: products of switching rates around closed routes, at one age. -/
theorem cycle_products {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (n : ℕ) (c : ℕ → σ) (hc : c n = c 0)
    (hstep : ∀ k < n, c k ≠ c (k + 1)) (x : ℝ) (hx : x ∈ Icc 0 T) :
    ∏ k ∈ Finset.range n, M.q x (c k) (c (k + 1)) =
      ∏ k ∈ Finset.range n, M'.q x (c k) (c (k + 1)) := by
  obtain ⟨_, hseen⟩ := (same_law_iff hT o M M' hM hM' E E' hE hE').1 h
  rw [cycle_aux hT hM hE n c hc x hx, cycle_aux hT hM' hE' n c hc x hx]
  exact Finset.prod_congr rfl fun k hk =>
    (hseen x hx (c k)).2 _ (hstep k (Finset.mem_range.1 hk))

/-- If splitting does not depend on the state, the switching rates are determined. -/
theorem equal_splitting {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (hl : ∀ x ∈ Icc 0 T, ∀ i j, M.lam x i = M.lam x j)
    (hl' : ∀ x ∈ Icc 0 T, ∀ i j, M'.lam x i = M'.lam x j) :
    ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → M.q x i j = M'.q x i j := by
  obtain ⟨_, hseen⟩ := (same_law_iff hT o M M' hM hM' E E' hE hE').1 h
  intro x hx i j hij
  have e : ∀ (M : Model σ) (E : ℝ → σ → ℝ), Valid T M → M.lam x i = M.lam x j →
      (1 - E x i) / (1 - E x j) = seenSplit M E x i / seenSplit M E x j := by
    intro M E hM hl
    rw [seenSplit, seenSplit, hl, mul_div_mul_left _ _ (hM.lam_pos x hx j).ne']
  rw [q_of_seen hT hM hE x hx i j, q_of_seen hT hM' hE' x hx i j, e M E hM (hl x hx i j),
    e M' E' hM' (hl' x hx i j), (hseen x hx i).1, (hseen x hx j).1, (hseen x hx i).2 j hij]

/-! ### Two states -/

lemma switching_zero (r : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ) :
    switching r f 0 = r 0 1 * (f 1 - f 0) := by
  have : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp [switching, this]

lemma switching_one (r : Fin 2 → Fin 2 → ℝ) (f : Fin 2 → ℝ) :
    switching r f 1 = r 1 0 * (f 0 - f 1) := by
  have : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp [switching, this]

lemma conn_two {R : Fin 2 → Fin 2 → Prop} (h01 : R 0 1) (h10 : R 1 0) (i j : Fin 2) :
    Relation.ReflTransGen R i j := by
  fin_cases i <;> fin_cases j
  · exact .refl
  · exact .single h01
  · exact .single h10
  · exact .refl

/-- Two-state seen switching rates g (from 0) and l (from 1). -/
def twoA (g l : ℝ) (_ : ℝ) (i _ : Fin 2) : ℝ := if i = 0 then g else l

/-- Construction for two states with constant seen rates and odds (w0, w1). -/
lemma hist_two {T b g l : ℝ} (hT : 0 < T) (hb : 0 < b) (hg : 0 < g) (hl : 0 < l)
    {w : ℝ → Fin 2 → ℝ} {w' : ℝ → Fin 2 → ℝ}
    (hw1 : ∀ i, ContDiffOn ℝ 1 (fun x => w x i) (Icc 0 T)) (hw0 : ∀ i, w 0 i = 0)
    (hwn : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ w x i)
    (hd : ∀ x ∈ Icc 0 T, ∀ i, HasDerivAt (fun y => w y i) (w' x i) x)
    (h0 : ∀ x ∈ Icc 0 T, g * (w x 1 - w x 0) - b * w x 0 * (1 + w x 0) ≤ w' x 0)
    (h1 : ∀ x ∈ Icc 0 T, l * (w x 0 - w x 1) - b * w x 1 * (1 + w x 1) ≤ w' x 1) :
    let M := histModel T (fun _ _ => b) (twoA g l) w
    Valid T M ∧ IsExtinction T M (histE w) ∧
      (∀ x ∈ Icc 0 T, ∀ i, seenSplit M (histE w) x i = b ∧
        ∀ j, seenSwitch M (histE w) x i j = twoA g l x i j) ∧
      ∀ x ∈ Icc 0 T,
        M.mu x 0 = (w' x 0 - g * (w x 1 - w x 0) + b * w x 0 * (1 + w x 0)) / (1 + w x 0) ∧
        M.mu x 1 = (w' x 1 - l * (w x 0 - w x 1) + b * w x 1 * (1 + w x 1)) / (1 + w x 1) := by
  intro M
  have hu := uniqueDiffOn_Icc hT
  have hder : ∀ x ∈ Icc 0 T, ∀ i, derivWithin (fun y => w y i) (Icc 0 T) x = w' x i :=
    fun x hx i => (hd x hx i).hasDerivWithinAt.derivWithin (hu x hx)
  obtain ⟨hV, hX, hs⟩ := hist hT (b := fun _ _ => b) (a := twoA g l) (w := w)
    (fun i => contDiffOn_const) (fun _ _ _ => hb) (fun i j _ => continuousOn_const)
    (fun x _ i j _ => by unfold twoA; split_ifs <;> linarith)
    (conn_two ⟨by decide, fun x _ => by simpa [twoA] using hg⟩
      ⟨by decide, fun x _ => by simpa [twoA] using hl⟩) hw1 hw0 hwn (by
      intro x hx i
      rw [hder x hx i]
      fin_cases i
      · simpa [switching_zero, twoA] using h0 x hx
      · simpa [switching_one, twoA] using h1 x hx)
  refine ⟨hV, hX, fun x hx i => (hs x hx i).2, fun x hx => ⟨?_, ?_⟩⟩
  · simp only [M, histModel, hder x hx, switching_zero, twoA, ite_true]
  · simp only [M, histModel, hder x hx, switching_one, twoA, one_ne_zero, ite_false]

def revW (d : ℝ) (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then 3 * x else d * x

lemma rev_hist {d : ℝ} (hd : d = 1 ∨ d = 6) :
    let M := histModel 3 (fun _ _ => (1 : ℝ)) (twoA 2 1) (revW d)
    Valid 3 M ∧ IsExtinction 3 M (histE (revW d)) ∧
      ∀ x ∈ Icc (0 : ℝ) 3, ∀ i, seenSplit M (histE (revW d)) x i = 1 ∧
        ∀ j, seenSwitch M (histE (revW d)) x i j = twoA 2 1 x i j := by
  have hd0 : 0 < d := by rcases hd with h | h <;> rw [h] <;> norm_num
  obtain ⟨h1, h2, h3, _⟩ := hist_two (T := 3) (b := 1) (g := 2) (l := 1) (w := revW d)
    (w' := fun _ i => if i = 0 then 3 else d) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (fun i => by unfold revW; split_ifs <;> exact (contDiff_const.mul contDiff_id).contDiffOn)
    (fun i => by simp [revW])
    (fun x hx i => by unfold revW; split_ifs <;> nlinarith [hx.1])
    (fun x _ i => by
      unfold revW
      split_ifs
      · simpa using (hasDerivAt_id x).const_mul (3 : ℝ)
      · simpa using (hasDerivAt_id x).const_mul d)
    (fun x hx => by
      simp only [revW, ite_true, one_ne_zero, ite_false]
      rcases hd with h | h <;> rw [h] <;> nlinarith [hx.1, sq_nonneg (x - 1 / 6)])
    (fun x hx => by
      simp only [revW, ite_true, one_ne_zero, ite_false]
      rcases hd with h | h <;> rw [h] <;> nlinarith [hx.1, sq_nonneg (x - 1 / 2)])
  exact ⟨h1, h2, h3⟩

/-- Same survivors, opposite direction of evolution. -/
theorem reversal_example :
    ∃ (M M' : Model (Fin 2)) (E E' : ℝ → Fin 2 → ℝ), Valid 3 M ∧ Valid 3 M' ∧
      IsExtinction 3 M E ∧ IsExtinction 3 M' E' ∧ SameLaw 3 0 M E M' E' ∧ E 3 0 = 9 / 10 ∧
      (∀ x ∈ Icc (1 / 2) 3, M.q x 0 1 < M.q x 1 0 ∧ M'.q x 1 0 < M'.q x 0 1) ∧
      M.q 1 0 1 = 1 ∧ M.q 1 1 0 = 2 ∧ M'.q 1 0 1 = 7 / 2 ∧ M'.q 1 1 0 = 4 / 7 := by
  obtain ⟨hV, hX, hs⟩ := rev_hist (d := 1) (Or.inl rfl)
  obtain ⟨hV', hX', hs'⟩ := rev_hist (d := 6) (Or.inr rfl)
  refine ⟨_, _, _, _, hV, hV', hX, hX', same_law_of_seen (by norm_num) 0 _ _ hV hV' _ _ hX hX' ?_
    fun x hx i => ⟨(hs x hx i).1.trans (hs' x hx i).1.symm, fun j _ =>
      ((hs x hx i).2 j).trans ((hs' x hx i).2 j).symm⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [histE, revW]
  · simp only [histE, revW, ite_true]; norm_num
  · intro x hx
    have hx0 : (1 : ℝ) / 2 ≤ x := hx.1
    simp only [histModel, twoA, revW, ite_true, one_ne_zero, ite_false]
    constructor
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  all_goals
    simp only [histModel, twoA, revW, ite_true, one_ne_zero, ite_false]
    norm_num

/-! ## Part F: hazards -/

lemma int_deriv {T : ℝ} (hT : 0 ≤ T) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc 0 T)) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ (∀ y ∈ Icc 0 T, HasDerivWithinAt G (m y) (Icc 0 T) y) ∧
      ∀ y ∈ Icc 0 T, G y = ∫ t in (0 : ℝ)..y, m t := by
  set m' : ℝ → ℝ := IccExtend hT ((Icc 0 T).domRestrict m) with hm'
  have hc : Continuous m' := (continuousOn_iff_continuous_domRestrict.1 hm).Icc_extend'
  have he : ∀ y ∈ Icc 0 T, m' y = m y := fun y hy => by
    rw [hm', IccExtend_of_mem _ _ hy]; rfl
  refine ⟨fun y => ∫ t in (0 : ℝ)..y, m' t, by simp, fun y hy => ?_, fun y hy => ?_⟩
  · rw [← he y hy]
    exact (hc.integral_hasStrictDerivAt 0 y).hasDerivAt.hasDerivWithinAt
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hy.1] at ht
    exact he t ⟨ht.1, ht.2.trans hy.2⟩

/-- With equal seen splitting, hiding a tie or a reversal needs this much extra death. -/
theorem hazard_threshold {T : ℝ} (M : Model (Fin 2)) (hM : Valid T M) (E : ℝ → Fin 2 → ℝ)
    (hE : IsExtinction T M E) (x : ℝ) (hx : x ∈ Ioc 0 T)
    (hb : ∀ y ∈ Icc 0 x, seenSplit M E y 0 = seenSplit M E y 1)
    (hseen : seenSwitch M E x 1 0 < seenSwitch M E x 0 1) (htrue : M.q x 0 1 ≤ M.q x 1 0) :
    Real.log (seenSwitch M E x 0 1 / seenSwitch M E x 1 0) / 2 <
      ∫ y in (0 : ℝ)..x, max (M.mu y 0 - M.mu y 1) 0 := by
  have hT : 0 < T := hx.1.trans_le hx.2
  have hxT : x ∈ Icc 0 T := ⟨hx.1.le, hx.2⟩
  have hbd := ext_bounds hT.le hM hE
  have hs : ∀ y ∈ Icc 0 T, ∀ i, 0 < 1 - E y i := fun y hy i => by linarith [(hbd y hy i).2]
  have hq10 : 0 < M.q x 1 0 := by
    rcases Relation.ReflTransGen.cases_head (hM.connected 1 0) with h | ⟨c, hc, _⟩
    · exact absurd h (by decide)
    · have : c = 0 := by
        have := hc.1
        omega
      rw [← this]; exact hc.2 x hxT
  -- z = log (s₁ / s₀)
  set z : ℝ → ℝ := fun y => Real.log (1 - E y 1) - Real.log (1 - E y 0) with hz
  set z' : ℝ → ℝ := fun y => (M.mu y 0 - M.mu y 1) - (M.lam y 0 * E y 0 - M.lam y 1 * E y 1)
    - (M.q y 0 1 / (1 - E y 0) + M.q y 1 0 / (1 - E y 1)) * (E y 0 - E y 1) with hz'
  have hzd : ∀ y ∈ Icc 0 T, HasDerivWithinAt z (z' y) (Icc 0 T) y := by
    intro y hy
    have h0 := (hs y hy 0).ne'
    have h1 := (hs y hy 1).ne'
    refine ((((hE.ode y hy 1).const_sub 1).log h1).sub
      (((hE.ode y hy 0).const_sub 1).log h0)).congr_deriv ?_
    rw [switching_zero, switching_one, hz']
    field_simp
    ring
  have hzc : ContinuousOn z (Icc 0 T) := fun y hy => (hzd y hy).continuousWithinAt
  have hz0 : z 0 = 0 := by simp [hz, hE.today]
  have hpos_iff : ∀ y ∈ Icc 0 T, 0 < z y → E y 1 < E y 0 := by
    intro y hy h
    have := (Real.log_lt_log_iff (hs y hy 0) (hs y hy 1)).1 (by simpa [hz] using h)
    linarith
  -- the size of z at x
  have hs0 := hs x hxT 0
  have hs1 := hs x hxT 1
  have hlt : 1 - E x 0 < 1 - E x 1 := by
    by_contra hcon
    push Not at hcon
    apply absurd hseen
    push Not
    simp only [seenSwitch]
    rw [div_le_div_iff₀ hs0 hs1]
    have h1 : M.q x 0 1 * ((1 - E x 1) * (1 - E x 1)) ≤ M.q x 1 0 * ((1 - E x 0) * (1 - E x 0)) :=
      mul_le_mul htrue (mul_le_mul hcon hcon hs1.le hs0.le) (by positivity) hq10.le
    linarith
  have hzx : 0 < z x := by
    have := Real.log_lt_log hs0 hlt
    simp only [hz]; linarith
  have ha10 : 0 < seenSwitch M E x 1 0 := div_pos (mul_pos hq10 hs0) hs1
  have hzge : Real.log (seenSwitch M E x 0 1 / seenSwitch M E x 1 0) / 2 ≤ z x := by
    have h1 : seenSwitch M E x 0 1 / seenSwitch M E x 1 0 ≤ ((1 - E x 1) / (1 - E x 0)) ^ 2 := by
      rw [div_le_iff₀ ha10]
      have e : ((1 - E x 1) / (1 - E x 0)) ^ 2 * seenSwitch M E x 1 0
          = M.q x 1 0 * (1 - E x 1) / (1 - E x 0) := by
        simp only [seenSwitch]; field_simp
      rw [e]
      simp only [seenSwitch]
      gcongr
    have h2 := Real.log_le_log (div_pos (ha10.trans hseen) ha10) h1
    rw [Real.log_pow, Real.log_div hs1.ne' hs0.ne'] at h2
    push_cast at h2
    simp only [hz]; linarith
  -- last zero of z before x
  have hsub : Icc 0 x ⊆ Icc 0 T := Icc_subset_Icc le_rfl hx.2
  have hcp : IsCompact (Icc 0 x ∩ z ⁻¹' (Iic 0)) :=
    isCompact_Icc.of_isClosed_subset
      ((hzc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨u, ⟨hu, hzu⟩, hmax⟩ := hcp.exists_isGreatest ⟨0, ⟨le_rfl, hx.1.le⟩, hz0.le⟩
  have hzu' : z u ≤ 0 := hzu
  have hux : u < x := by
    refine lt_of_le_of_ne hu.2 ?_
    rintro rfl
    linarith
  have hafter : ∀ y ∈ Ioo u x, 0 < z y := by
    intro y hy
    by_contra hcon
    exact absurd (hmax ⟨⟨hu.1.trans hy.1.le, hy.2.le⟩, not_lt.1 hcon⟩) (not_le.2 hy.1)
  have hmc : ContinuousOn (fun y => max (M.mu y 0 - M.mu y 1) 0) (Icc 0 T) :=
    ((hM.mu_cont 0).sub (hM.mu_cont 1)).sup continuousOn_const
  obtain ⟨G, hG0, hGd, hGi⟩ := int_deriv hT.le hmc
  have hGu : G 0 ≤ G u := mono_of_hd le_rfl hu.1 (hu.2.trans hx.2) hGd
    fun y _ => le_max_right _ _
  have key := strict_of_hd (f := fun y => G y - z y) hu.1 hux hx.2
    (fun y hy => (hGd y hy).sub (hzd y hy)) (by
      intro y hy
      have hyT : y ∈ Icc 0 T := ⟨hu.1.trans hy.1.le, hy.2.le.trans hx.2⟩
      have hEE := hpos_iff y hyT (hafter y hy)
      have h0 := hs y hyT 0
      have h1 := hs y hyT 1
      have hbb := hb y ⟨hyT.1, hy.2.le⟩
      simp only [seenSplit] at hbb
      have hl0 := hM.lam_pos y hyT 0
      have hl1 := hM.lam_pos y hyT 1
      -- λ₁ < λ₀, hence λ₁ E₁ < λ₀ E₀
      have hll : M.lam y 1 < M.lam y 0 := by
        by_contra hcon
        push Not at hcon
        nlinarith
      have hlE : M.lam y 1 * E y 1 < M.lam y 0 * E y 0 := by linarith
      have hqq : 0 ≤ (M.q y 0 1 / (1 - E y 0) + M.q y 1 0 / (1 - E y 1)) * (E y 0 - E y 1) := by
        have := hM.q_nonneg y hyT 0 1 (by decide)
        have := hM.q_nonneg y hyT 1 0 (by decide)
        have : 0 ≤ E y 0 - E y 1 := by linarith
        positivity
      have := le_max_left (M.mu y 0 - M.mu y 1) 0
      simp only [hz']
      linarith)
  rw [← hGi x hxT]
  linarith

theorem hazard_sharp {T x b g l ε : ℝ} (hx : x ∈ Ioo 0 T) (hb : 0 < b) (hl : 0 < l) (hg : l < g)
    (hε : 0 < ε) :
    ∃ (M : Model (Fin 2)) (E : ℝ → Fin 2 → ℝ), Valid T M ∧ IsExtinction T M E ∧
      (∀ y ∈ Icc 0 T, seenSplit M E y 0 = b ∧ seenSplit M E y 1 = b ∧
        seenSwitch M E y 0 1 = g ∧ seenSwitch M E y 1 0 = l) ∧
      M.q x 0 1 ≤ M.q x 1 0 ∧
      ∫ y in (0 : ℝ)..x, max (M.mu y 0 - M.mu y 1) 0 < Real.log (g / l) / 2 + ε := by
  have hx0 : 0 < x := hx.1
  have hT : 0 < T := hx.1.trans hx.2
  have hg0 : 0 < g := hl.trans hg
  have hgl : 1 < g / l := (one_lt_div hl).2 hg
  set κ := Real.sqrt (g / l) with hκ
  have hκ1 : 1 < κ := by rw [hκ, Real.lt_sqrt (by norm_num)]; simpa using hgl
  have hκ2 : κ ^ 2 = g / l := Real.sq_sqrt (by linarith)
  -- c = 2κ - 1
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * κ - 1 := ⟨_, rfl⟩
  have hc1 : 1 < c := by linarith
  set K := (b + g + l) * (c - 1) with hK
  have hK0 : 0 ≤ K := mul_nonneg (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (l * (c - 1) * T + K * x / ε)
  have hk1 : l * (c - 1) * T ≤ k := by
    have : 0 ≤ K * x / ε := by positivity
    linarith
  have hk2 : K * x / (k + 1 + 1) < ε := by
    have h1 : 0 ≤ l * (c - 1) * T := mul_nonneg (mul_nonneg hl.le (by linarith)) hT.le
    have h2 : K * x / ε < k := by linarith
    rw [div_lt_iff₀ hε] at h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  -- τ and its derivative
  set τ : ℝ → ℝ := fun y => (y / x) ^ (k + 1) with hτ
  set τ' : ℝ → ℝ := fun y => (k + 1) * (y / x) ^ k * (1 / x) with hτ'
  have hτd : ∀ y, HasDerivAt τ (τ' y) y := fun y => by
    refine (((hasDerivAt_id y).div_const x).pow (k + 1)).congr_deriv ?_
    simp [hτ']
  have hτ0 : τ 0 = 0 := by simp [hτ]
  have hτx : τ x = 1 := by simp [hτ, hx0.ne']
  have hτn : ∀ y ∈ Icc 0 T, 0 ≤ τ y := fun y hy => pow_nonneg (div_nonneg hy.1 hx0.le) _
  have hτn' : ∀ y ∈ Icc 0 T, 0 ≤ τ' y := fun y hy => by
    have := div_nonneg hy.1 hx0.le
    simp only [hτ']; positivity
  have hττ : ∀ y ∈ Icc 0 T, l * (c - 1) * τ y ≤ τ' y := by
    intro y hy
    have h1 := div_nonneg hy.1 hx0.le
    have h2 : l * (c - 1) * y ≤ k + 1 := by
      have : l * (c - 1) * y ≤ l * (c - 1) * T :=
        mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hl.le (by linarith))
      linarith
    calc l * (c - 1) * τ y = (l * (c - 1) * y) * ((y / x) ^ k * (1 / x)) := by
          simp only [hτ]; ring
      _ ≤ (k + 1) * ((y / x) ^ k * (1 / x)) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = τ' y := by simp only [hτ']; ring
  have hτC : ContDiff ℝ 1 τ := (contDiff_id.div_const x).pow (k + 1)
  let w : ℝ → Fin 2 → ℝ := fun y i => if i = 0 then c * τ y else τ y
  have hw0 : ∀ y, w y 0 = c * τ y := fun y => by simp [w]
  have hw1 : ∀ y, w y 1 = τ y := fun y => by simp [w]
  obtain ⟨hV, hX, hs, hmu⟩ := hist_two (T := T) (b := b) (g := g) (l := l) (w := w)
    (w' := fun y i => if i = 0 then c * τ' y else τ' y) hT hb hg0 hl
    (fun i => by
      simp only [w]
      split_ifs
      · exact (contDiff_const.mul hτC).contDiffOn
      · exact hτC.contDiffOn)
    (fun i => by simp [w, hτ0])
    (fun y hy i => by
      have := hτn y hy
      simp only [w]
      split_ifs
      · exact mul_nonneg (by linarith) this
      · exact this)
    (fun y _ i => by
      simp only [w]
      split_ifs
      · exact (hτd y).const_mul c
      · exact hτd y)
    (fun y hy => by
      have h1 := hτn y hy
      have h2 := hτn' y hy
      rw [hw0, hw1]
      simp only [ite_true]
      have h3 : 0 ≤ c * τ' y := mul_nonneg (by linarith) h2
      have h4 : 0 ≤ b * (c * τ y) * (1 + c * τ y) := by
        have : 0 < c := by linarith
        positivity
      have h5 : 0 ≤ g * ((c - 1) * τ y) := mul_nonneg hg0.le (mul_nonneg (by linarith) h1)
      linarith)
    (fun y hy => by
      have h1 := hτn y hy
      rw [hw0, hw1]
      simp only [one_ne_zero, ite_false]
      have h4 : 0 ≤ b * τ y * (1 + τ y) := by positivity
      linarith [hττ y hy])
  refine ⟨_, _, hV, hX, fun y hy => ⟨(hs y hy 0).1, (hs y hy 1).1, ?_, ?_⟩, ?_, ?_⟩
  · rw [(hs y hy 0).2 1]; simp [twoA]
  · rw [(hs y hy 1).2 0]; simp [twoA]
  · simp only [histModel, hw0, hw1, hτx, twoA, ite_true, one_ne_zero, ite_false]
    have e1 : 1 + c * 1 = 2 * κ := by rw [hc]; ring
    have hlk : l * κ ^ 2 = g := by rw [hκ2]; field_simp
    rw [e1, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  · have hxT : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le⟩
    have hmc : ContinuousOn (fun y => max ((histModel T (fun _ _ => b) (twoA g l) w).mu y 0
        - (histModel T (fun _ _ => b) (twoA g l) w).mu y 1) 0) (Icc 0 T) :=
      ((hV.mu_cont 0).sub (hV.mu_cont 1)).sup continuousOn_const
    obtain ⟨G, hG0, hGd, hGi⟩ := int_deriv hT.le hmc
    have hr : ∀ y ∈ Icc 0 T, 0 < 1 + c * τ y ∧ 0 < 1 + τ y := fun y hy => by
      have h1 := hτn y hy
      have h2 : 0 ≤ c * τ y := mul_nonneg (by linarith) h1
      constructor <;> linarith
    -- comparison function
    have hQ : ∀ y ∈ Icc 0 T, HasDerivWithinAt (fun y => Real.log (1 + c * τ y)
        - Real.log (1 + τ y) + K * (x * (y / x) ^ (k + 1 + 1) / (k + 1 + 1)) - G y)
        (c * τ' y / (1 + c * τ y) - τ' y / (1 + τ y) + K * τ y
          - max ((histModel T (fun _ _ => b) (twoA g l) w).mu y 0
            - (histModel T (fun _ _ => b) (twoA g l) w).mu y 1) 0) (Icc 0 T) y := by
      intro y hy
      have d1 := (((hτd y).const_mul c).const_add 1).log (hr y hy).1.ne'
      have d2 := ((hτd y).const_add 1).log (hr y hy).2.ne'
      have d3 : HasDerivAt (fun y => K * (x * (y / x) ^ (k + 1 + 1) / (k + 1 + 1))) (K * τ y) y := by
        refine ((((((hasDerivAt_id y).div_const x).pow (k + 1 + 1)).const_mul x).div_const
          ((k : ℝ) + 1 + 1)).const_mul K).congr_deriv ?_
        have : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        simp only [hτ, id]
        push_cast
        field_simp
      exact ((d1.sub d2).add d3).hasDerivWithinAt.sub (hGd y hy)
    have key := mono_of_hd le_rfl hx0.le hx.2.le hQ (by
      intro y hy
      have hyT : y ∈ Icc 0 T := ⟨hy.1.le, hy.2.le.trans hx.2.le⟩
      obtain ⟨hr0, hr1⟩ := hr y hyT
      have ht := hτn y hyT
      have ht' := hτn' y hyT
      have hz : 0 ≤ c * τ' y / (1 + c * τ y) - τ' y / (1 + τ y) := by
        rw [sub_nonneg, div_le_div_iff₀ hr1 hr0]
        nlinarith [mul_nonneg (by linarith : 0 ≤ c - 1) ht']
      rw [sub_nonneg]
      apply max_le
      · obtain ⟨m0, m1⟩ := hmu y hyT
        rw [m0, m1, hw0, hw1]
        simp only [ite_true, one_ne_zero, ite_false]
        have hD : 0 ≤ (c - 1) * τ y := mul_nonneg (by linarith) ht
        have e0 : (c * τ' y - g * (τ y - c * τ y) + b * (c * τ y) * (1 + c * τ y)) / (1 + c * τ y)
            = c * τ' y / (1 + c * τ y) + g * ((c - 1) * τ y) / (1 + c * τ y) + b * (c * τ y) := by
          field_simp; ring
        have e1 : (τ' y - l * (c * τ y - τ y) + b * τ y * (1 + τ y)) / (1 + τ y)
            = τ' y / (1 + τ y) - l * ((c - 1) * τ y) / (1 + τ y) + b * τ y := by
          field_simp
        have h1 : g * ((c - 1) * τ y) / (1 + c * τ y) ≤ g * ((c - 1) * τ y) :=
          div_le_self (mul_nonneg hg0.le hD) (by nlinarith)
        have h2 : l * ((c - 1) * τ y) / (1 + τ y) ≤ l * ((c - 1) * τ y) :=
          div_le_self (mul_nonneg hl.le hD) (by linarith)
        rw [e0, e1, hK]
        linarith
      · exact add_nonneg hz (mul_nonneg hK0 ht))
    simp only [hτ0, hτx, hG0, mul_zero, mul_one, add_zero, Real.log_one, sub_self, zero_div,
      div_self hx0.ne', one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow] at key
    rw [← hGi x hxT]
    have e1 : Real.log (1 + c) - Real.log (1 + 1) = Real.log (g / l) / 2 := by
      rw [← Real.log_div (by linarith) (by norm_num), ← Real.log_sqrt (by linarith)]
      congr 1
      rw [hc]; ring
    have e2 : K * (x / (k + 1 + 1)) = K * x / (k + 1 + 1) := by ring
    linarith

end LostLineages
