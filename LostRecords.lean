module
public import Mathlib
public import LostLineages
public import LostTotals
@[expose] public section
noncomputable section
namespace LostRecords

open LostLineages LostTotals Set MeasureTheory Filter

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Independent present sampling probabilities conditional on the demographic history. -/
def Sampling (ρ : σ → ℝ) : Prop :=
  ∀ i, 0 < ρ i ∧ ρ i ≤ 1

/-- A continuous nonnegative rate of nondestructive Poisson recording. -/
def MarkRate (T : ℝ) (ψ : ℝ → σ → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun x => ψ x i) (Icc 0 T)) ∧
  ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ ψ x i

/-- Raw probability of no sampled present descendant. Sampling is independent of recording. -/
def SampleEmpty (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ) : Prop :=
  (∀ i, E 0 i = 1 - ρ i) ∧
  ∀ x ∈ Icc 0 T, ∀ i, HasDerivWithinAt (fun y => E y i)
    (M.mu x i - (M.lam x i + M.mu x i) * E x i + M.lam x i * E x i ^ 2
      + switching (M.q x) (E x) i) (Icc 0 T) x

/-- Raw continuous density of the ordered dated tree, with error-free sampled-tip states. -/
def SampleLike (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ) :
    LostLineages.Tree σ → (ℝ → σ → ℝ) → Prop
  | .tip j, F => (∀ i, F 0 i = if i = j then ρ i else 0) ∧ Evolves T M E 0 F
  | .node x l r, F =>
      (∃ L R, SampleLike T M ρ E l L ∧ SampleLike T M ρ E r R ∧
        ∀ i, F x i = M.lam x i * L x i * R x i) ∧ Evolves T M E x F

/-- Raw probabilities or densities indexed by age, initial state and count. -/
abbrev Counts (σ : Type) := ℝ → σ → ℕ → ℝ

/-- Independent daughters contribute the sum of their counts. -/
def joinCounts (p q : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), p k * q (n - k)

/-- One additional record increments the count by one. -/
def oneMore (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => p n

/-- At age a a lineage with no sampled descendant contributes d i units.
Above a all lineages record independently at the same state-and-age rate ψ,
conditional on the complete demographic history and sampling outcomes.
P x i n is the joint probability of no sampled descendant and count n. -/
def CountEmpty (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (a : ℝ) (d : σ → ℕ)
    (ψ : ℝ → σ → ℝ) (P : Counts σ) : Prop :=
  (∀ i n, P a i n = if n = d i then E a i else 0) ∧
  ∀ x ∈ Icc a T, ∀ i n, HasDerivWithinAt (fun y => P y i n)
    ((if n = 0 then M.mu x i else 0) - (M.lam x i + M.mu x i) * P x i n
      + M.lam x i * joinCounts (P x i) (P x i) n
      + switching (M.q x) (fun j => P x j n) i
      + ψ x i * (oneMore (P x i) n - P x i n)) (Icc a T) x

/-- A visible branch can have a hidden split with either daughter empty. -/
def CountBranch (T : ℝ) (M : Model σ) (ψ : ℝ → σ → ℝ) (P : Counts σ)
    (u : ℝ) (D : Counts σ) : Prop :=
  ∀ x ∈ Icc u T, ∀ i n, HasDerivWithinAt (fun y => D y i n)
    (-(M.lam x i + M.mu x i) * D x i n
      + 2 * M.lam x i * joinCounts (P x i) (D x i) n
      + switching (M.q x) (fun j => D x j n) i
      + ψ x i * (oneMore (D x i) n - D x i n)) (Icc u T) x

/-- A visible subtree already assembled at a contributes its ordinary density and count zero. -/
def CountStart (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ) (a : ℝ)
    (t : LostLineages.Tree σ) (D : Counts σ) : Prop :=
  ∃ F, SampleLike T M ρ E t F ∧ ∀ i n, D a i n = if n = 0 then F a i else 0

/-- Raw joint density of a specified tree and each count. Only lost ancestors receive
census contributions. Sampled present tips never count as records. -/
def CountLike (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ)
    (a : ℝ) (ψ : ℝ → σ → ℝ) (P : Counts σ) : LostLineages.Tree σ → Counts σ → Prop
  | .tip j, D => CountStart T M ρ E a (.tip j) D ∧ CountBranch T M ψ P a D
  | .node x l r, D =>
      (if x ≤ a then CountStart T M ρ E a (.node x l r) D
       else ∃ L R, CountLike T M ρ E a ψ P l L ∧ CountLike T M ρ E a ψ P r R ∧
         ∀ i n, D x i n = M.lam x i * joinCounts (L x i) (R x i) n) ∧
      CountBranch T M ψ P (max a x) D

/-- The ordinary density chosen from its raw likelihood equation. -/
def plain (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ)
    (t : LostLineages.Tree σ) : ℝ → σ → ℝ :=
  Classical.epsilon (SampleLike T M ρ E t)

/-- The count densities chosen from the two raw count equations. -/
def counted (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ)
    (a : ℝ) (d : σ → ℕ) (ψ : ℝ → σ → ℝ) (t : LostLineages.Tree σ) : Counts σ :=
  Classical.epsilon (CountLike T M ρ E a ψ
    (Classical.epsilon (CountEmpty T M E a d ψ)) t)

/-- Number of sampled present tips. -/
def tips : LostLineages.Tree σ → ℕ
  | .tip _ => 1
  | .node _ l r => tips l + tips r

/-- A demographic model, sampling probabilities, recording rates and raw empty probability. -/
structure RecordModel (σ : Type) where
  dem : Model σ
  rho : σ → ℝ
  psi : ℝ → σ → ℝ
  E : ℝ → σ → ℝ

/-- The record experiment requires strictly positive recording on the closed interval. -/
structure RecordValid (T : ℝ) (R : RecordModel σ) : Prop where
  valid : Valid T R.dem
  sampling : Sampling R.rho
  continuous : ∀ i, ContinuousOn (fun x => R.psi x i) (Icc 0 T)
  positive : ∀ x ∈ Icc 0 T, ∀ i, 0 < R.psi x i
  empty : SampleEmpty T R.dem R.rho R.E

/-- The observed tree marginal and bit-yes densities agree up to one common multiplier.
The bit is N ∈ S, equivalently its complement. Use independent fair ordering, counting
measure on ordered topologies and tip states, and Lebesgue measure on admissible split
ages with the continuous density versions. No probability of inclusion is supplied. -/
def SameBit (T : ℝ) (o : σ) (sizes : ℕ → Prop) (S : Finset ℕ) (c : ℝ)
    (R R' : RecordModel σ) : Prop :=
  ∀ t : LostLineages.Tree σ, t.Dated → t.age < T → sizes (tips t) →
    plain T R.dem R.rho R.E t T o = c * plain T R'.dem R'.rho R'.E t T o ∧
    (∑ n ∈ S, counted T R.dem R.rho R.E 0 0 R.psi t T o n) =
      c * (∑ n ∈ S, counted T R'.dem R'.rho R'.E 0 0 R'.psi t T o n)

/-- With complete sampling, the joint probability given survival of a singleton tip j
and exactly one lineage in total at x. The census sees lost lineages without error.
On a singleton tree its yes event is precisely zero lost lineages of all states. -/
def censusYes (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) (j : σ) : ℝ :=
  counted T M (fun _ => 1) E x (fun _ => 1) 0 (.tip j) T o 0 / (1 - E T o)

/-- No visible split takes place at the census age. -/
def Away (x : ℝ) : LostLineages.Tree σ → Prop
  | .tip _ => True
  | .node y l r => y ≠ x ∧ Away x l ∧ Away x r

/-- Given this nonempty tree, the probability of at most N lost lineages in state i at x. -/
def atMost (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ)
    (t : LostLineages.Tree σ) (x : ℝ) (i : σ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (N + 1), counted T M (fun _ => 1) E x
    (fun j => if j = i then 1 else 0) 0 t T o n) / plain T M (fun _ => 1) E t T o

/-- The k census ages are x 1 through x k, with x 0 reserved for today. -/
def CensusDates (T : ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ (∀ j < k, x j < x (j + 1)) ∧ x k < T

/-- The upper end of the interval beginning at x j, for j ≤ k. -/
def intervalEnd (T : ℝ) (k : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < k then x (j + 1) else T

/-- A generating-function weight in the unit interval for each census and state. -/
def CensusWeights (k : ℕ) (z : ℕ → σ → ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, ∀ i, z j i ∈ Icc (0 : ℝ) 1

/-- Raw probability of extinction and passing all independent census tests.
Each lost lineage in state i at census j passes with probability z j i.
P j is the solution after census j and before the next census. -/
def WeightedEmpty (T : ℝ) (M : Model σ) (k : ℕ) (x : ℕ → ℝ)
    (z : ℕ → σ → ℝ) (P : ℕ → ℝ → σ → ℝ) : Prop :=
  P 0 0 = 0 ∧
  (∀ j < k, ∀ i, P (j + 1) (x (j + 1)) i = z (j + 1) i * P j (x (j + 1)) i) ∧
  ∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j), ∀ i,
    HasDerivWithinAt (fun v => P j v i)
      (M.mu u i - (M.lam u i + M.mu u i) * P j u i + M.lam u i * P j u i ^ 2
        + switching (M.q u) (P j u) i) (Icc (x j) (intervalEnd T k x j)) u

/-- A visible branch receives no census weight and has the ordinary raw branch
 equation using the weighted empty probabilities on each successive interval. -/
def WeightedEdge (T : ℝ) (M : Model σ) (k : ℕ) (x : ℕ → ℝ)
    (P : ℕ → ℝ → σ → ℝ) (u : ℝ) (F : ℝ → σ → ℝ) : Prop :=
  ∀ j ≤ k, Evolves (intervalEnd T k x j) M (P j) (max u (x j)) F

/-- A tree likelihood assembled from a branch rule and a splitting factor.
The tip input is the observed state under complete present sampling. -/
def TreeRule (b : ℝ → σ → ℝ) (edge : ℝ → (ℝ → σ → ℝ) → Prop) :
    LostLineages.Tree σ → (ℝ → σ → ℝ) → Prop
  | .tip j, F => (∀ i, F 0 i = if i = j then 1 else 0) ∧ edge 0 F
  | .node u l r, F =>
      (∃ L R, TreeRule b edge l L ∧ TreeRule b edge r R ∧
        ∀ i, F u i = b u i * L u i * R u i) ∧ edge u F

/-- Conditional generating function from the raw weighted likelihoods.
The denominator is the density of the specified nonempty tree. -/
def jointPGF (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ)
    (t : LostLineages.Tree σ) (k : ℕ) (x : ℕ → ℝ) (z : ℕ → σ → ℝ) : ℝ :=
  let P := Classical.epsilon (WeightedEmpty T M k x z)
  let F := Classical.epsilon (TreeRule M.lam (WeightedEdge T M k x P) t)
  F T o / plain T M (fun _ => 1) E t T o

/-- The proposed deterministic reconstruction by carrying between census ages
and updating the vector at each census. -/
def CensusJumps (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (k : ℕ)
    (x : ℕ → ℝ) (z : ℕ → σ → ℝ) (d : ℕ → ℝ → σ → ℝ) : Prop :=
  d 0 0 = 0 ∧
  (∀ j < k, ∀ i, d (j + 1) (x (j + 1)) i =
    (1 - z (j + 1) i) * lossOdds E (x (j + 1)) i +
      z (j + 1) i * d j (x (j + 1)) i) ∧
  ∀ j ≤ k, Carried (intervalEnd T k x j) M E (x j) (d j (x j)) (d j)

/-- The exponential holding factor for a segment without a switch or visible split.
The extra diagonal rate is 2 b d. -/
def noSwitchWeight (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ)
    (d : ℝ → σ → ℝ) (i : σ) (s u : ℝ) : ℝ :=
  Real.exp (-(∫ v in s..u, (b v i * (1 + 2 * d v i) +
    ∑ l ∈ Finset.univ.erase i, a v i l)))

/-- First-switch integral equations on a visible branch. Values are shared at censuses. -/
def PathEdge (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ)
    (k : ℕ) (x : ℕ → ℝ) (d : ℕ → ℝ → σ → ℝ) (u : ℝ) (F : ℝ → σ → ℝ) : Prop :=
  (∀ i, ContinuousOn (fun v => F v i) (Icc u T)) ∧
  ∀ j ≤ k, ∀ s ∈ Icc (max u (x j)) (intervalEnd T k x j),
    ∀ r ∈ Icc s (intervalEnd T k x j), ∀ i,
      F r i = noSwitchWeight b a (d j) i s r * F s i +
        ∫ v in s..r, noSwitchWeight b a (d j) i v r *
          (∑ l ∈ Finset.univ.erase i, a v i l * F v l)

/-- A mass function with the raw joint generating function above.
Coordinate (j,i) counts state i at age x (j.val + 1). -/
def JointMass (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ)
    (t : LostLineages.Tree σ) (k : ℕ) (x : ℕ → ℝ)
    (p : (Fin k × σ → ℕ) → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
  ∀ z : ℕ → σ → ℝ, CensusWeights k z →
    HasSum (fun n : Fin k × σ → ℕ =>
      p n * ∏ a : Fin k × σ, (z (a.1.val + 1) a.2) ^ (n a))
      (jointPGF T o M E t k x z)

/-- Nonempty dated trees on which all the scheduled conditional laws are defined. -/
abbrev CensusTree (σ : Type) (T : ℝ) (k : ℕ) (x : ℕ → ℝ) :=
  {t : LostLineages.Tree σ // t.Dated ∧ t.age < T ∧
    ∀ j ∈ Finset.Icc 1 k, Away (x j) t}

set_option linter.unusedSectionVars false

/-! ## Generic Riccati tools: P' = g - c P + l P² + Q P -/

/-- The generic Riccati field. -/
def ricF (g c l : ℝ → σ → ℝ) (q : ℝ → σ → σ → ℝ) (x : ℝ) (p : σ → ℝ) (i : σ) : ℝ :=
  g x i - c x i * p i + l x i * p i ^ 2 + switching (q x) p i

/-- P solves the generic Riccati equation on [a,t]. -/
def Ric (g c l : ℝ → σ → ℝ) (q : ℝ → σ → σ → ℝ) (a t : ℝ) (P : ℝ → σ → ℝ) : Prop :=
  ∀ x ∈ Icc a t, ∀ i, HasDerivWithinAt (fun y => P y i) (ricF g c l q x (P x) i) (Icc a t) x

lemma Ric.cont {g c l : ℝ → σ → ℝ} {q : ℝ → σ → σ → ℝ} {a t : ℝ} {P : ℝ → σ → ℝ}
    (h : Ric g c l q a t P) (i : σ) : ContinuousOn (fun x => P x i) (Icc a t) :=
  fun x hx => (h x hx i).continuousWithinAt

lemma Ric.mono {g c l : ℝ → σ → ℝ} {q : ℝ → σ → σ → ℝ} {a t : ℝ} {P : ℝ → σ → ℝ}
    (h : Ric g c l q a t P) {a' t' : ℝ} (ha : a ≤ a') (ht : t' ≤ t) : Ric g c l q a' t' P :=
  fun x hx i => (h x ⟨ha.trans hx.1, hx.2.trans ht⟩ i).mono (Icc_subset_Icc ha ht)

lemma ric0 {τ : ℝ} (hτ : 0 ≤ τ) (g c l : ℝ → σ → ℝ) (q : ℝ → σ → σ → ℝ)
    (hg : ∀ i, ContinuousOn (fun x => g x i) (Icc 0 τ))
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc 0 τ))
    (hl : ∀ i, ContinuousOn (fun x => l x i) (Icc 0 τ))
    (hq : ∀ i j, i ≠ j → ContinuousOn (fun x => q x i j) (Icc 0 τ))
    (hg0 : ∀ x ∈ Icc 0 τ, ∀ i, 0 ≤ g x i)
    (hface : ∀ x ∈ Icc 0 τ, ∀ i, g x i - c x i + l x i ≤ 0)
    (hq0 : ∀ x ∈ Icc 0 τ, ∀ i j, i ≠ j → 0 ≤ q x i j)
    (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∃ P, P 0 = v ∧ Ric g c l q 0 τ P ∧ ∀ x ∈ Icc 0 τ, ∀ i, 0 ≤ P x i ∧ P x i ≤ 1 := by
  obtain ⟨cl, hcb, hcl, hc0, hc1, hcid⟩ : ∃ cl : ℝ → ℝ, (∀ y, 0 ≤ cl y ∧ cl y ≤ 1) ∧
      (∀ y z, |cl y - cl z| ≤ |y - z|) ∧ (∀ y ≤ 0, cl y = 0) ∧ (∀ y, 1 ≤ y → cl y = 1) ∧
      (∀ y, 0 ≤ y → y ≤ 1 → cl y = y) := by
    refine ⟨fun y => max 0 (min 1 y), fun y => ⟨le_max_left _ _,
      max_le zero_le_one (min_le_left _ _)⟩, fun y z => clamp_lip 0 1 y z, fun y hy => ?_,
      fun y hy => ?_, fun y h0 h1 => ?_⟩
    · simp only [min_eq_right (hy.trans zero_le_one), max_eq_left hy]
    · simp only [min_eq_left hy, max_eq_right zero_le_one]
    · simp only [min_eq_right h1, max_eq_right h0]
  obtain ⟨E, hE0, hE⟩ := ode_clamp hτ g l (gen (fun x i => - c x i) q) hg hl
    (gen_cont (fun i => (hc i).neg) hq) cl (R := 1) zero_le_one
    (fun y => abs_le.2 ⟨by linarith [(hcb y).1], (hcb y).2⟩) hcl v
  have hE' : ∀ x ∈ Icc 0 τ, ∀ i, HasDerivWithinAt (fun y => E y i)
      (g x i + (-c x i * cl (E x i) + switching (q x) (fun j => cl (E x j)) i)
        + l x i * cl (E x i) ^ 2) (Icc 0 τ) x := fun x hx i => (hE x hx i).congr_deriv (by
    rw [gen_sum (fun x i => - c x i) q x (fun j => cl (E x j)) i])
  have hnn : ∀ x ∈ Icc 0 τ, ∀ i, 0 ≤ E x i := by
    intro x hx i
    refine nonneg_of_deriv (fun x hx => hE' x hx i) (by rw [hE0]; exact (hv i).1) ?_ x hx
    intro y hy hneg
    have h1 : 0 ≤ switching (q y) (fun j => cl (E y j)) i := by
      apply Finset.sum_nonneg
      intro j hj
      apply mul_nonneg (hq0 y hy i j (Finset.ne_of_mem_erase hj).symm)
      simp only [hc0 _ hneg.le, sub_zero]
      exact (hcb _).1
    have h2 := hg0 y hy i
    rw [hc0 _ hneg.le]
    nlinarith
  have hle : ∀ x ∈ Icc 0 τ, ∀ i, E x i ≤ 1 := by
    intro x hx i
    have := nonneg_of_deriv (f := fun x => 1 - E x i) (fun x hx => (hE' x hx i).const_sub 1)
      (by simp [hE0, (hv i).2]) ?_ x hx
    · linarith
    · intro y hy hneg
      have hy1 : 1 ≤ E y i := by linarith
      have h1 : switching (q y) (fun j => cl (E y j)) i ≤ 0 := by
        apply Finset.sum_nonpos
        intro j hj
        apply mul_nonpos_of_nonneg_of_nonpos (hq0 y hy i j (Finset.ne_of_mem_erase hj).symm)
        simp only [hc1 _ hy1]
        linarith [(hcb (E y j)).2]
      rw [hc1 _ hy1]
      have := hface y hy i
      linarith
  refine ⟨E, hE0, fun x hx i => (hE' x hx i).congr_deriv ?_, fun x hx i => ⟨hnn x hx i, hle x hx i⟩⟩
  have e : ∀ j, cl (E x j) = E x j := fun j => hcid _ (hnn x hx j) (hle x hx j)
  simp only [e, ricF]
  have : (fun j => E x j) = E x := rfl
  rw [this]
  ring

/-- Existence from any start in the unit cube at any age a. -/
lemma ric_exists {a T : ℝ} (_ha : 0 ≤ a) (haT : a ≤ T) (g c l : ℝ → σ → ℝ) (q : ℝ → σ → σ → ℝ)
    (hg : ∀ i, ContinuousOn (fun x => g x i) (Icc a T))
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a T))
    (hl : ∀ i, ContinuousOn (fun x => l x i) (Icc a T))
    (hq : ∀ i j, i ≠ j → ContinuousOn (fun x => q x i j) (Icc a T))
    (hg0 : ∀ x ∈ Icc a T, ∀ i, 0 ≤ g x i)
    (hface : ∀ x ∈ Icc a T, ∀ i, g x i - c x i + l x i ≤ 0)
    (hq0 : ∀ x ∈ Icc a T, ∀ i j, i ≠ j → 0 ≤ q x i j)
    (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    ∃ P, P a = v ∧ Ric g c l q a T P ∧ ∀ x ∈ Icc a T, ∀ i, 0 ≤ P x i ∧ P x i ≤ 1 := by
  have hm : MapsTo (fun y : ℝ => y + a) (Icc 0 (T - a)) (Icc a T) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hm' : MapsTo (fun y : ℝ => y - a) (Icc a T) (Icc 0 (T - a)) := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hct : ContinuousOn (fun y : ℝ => y + a) (Icc 0 (T - a)) := by fun_prop
  obtain ⟨P, hP0, hP, hb⟩ := ric0 (τ := T - a) (by linarith) (fun y i => g (y + a) i)
    (fun y i => c (y + a) i) (fun y i => l (y + a) i) (fun y => q (y + a))
    (fun i => (hg i).comp hct hm) (fun i => (hc i).comp hct hm) (fun i => (hl i).comp hct hm)
    (fun i j hij => (hq i j hij).comp hct hm) (fun y hy => hg0 _ (hm hy))
    (fun y hy => hface _ (hm hy)) (fun y hy => hq0 _ (hm hy)) v hv
  refine ⟨fun y => P (y - a), by simpa using hP0, fun x hx i => ?_, fun x hx i => ?_⟩
  · have h1 := (hP (x - a) (hm' hx) i).comp x (((hasDerivAt_id x).sub_const a).hasDerivWithinAt) hm'
    simp only [ricF, sub_add_cancel, mul_one] at h1
    exact h1
  · exact hb (x - a) (hm' hx) i

/-- Comparison of two solutions. -/
lemma ric_cmp {a t : ℝ} {g c l : ℝ → σ → ℝ} {q : ℝ → σ → σ → ℝ}
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a t))
    (hl : ∀ i, ContinuousOn (fun x => l x i) (Icc a t))
    (hq0 : ∀ x ∈ Icc a t, ∀ i j, i ≠ j → 0 ≤ q x i j)
    {P P' : ℝ → σ → ℝ} (hP : Ric g c l q a t P) (hP' : Ric g c l q a t P')
    (h0 : ∀ i, P' a i ≤ P a i) : ∀ x ∈ Icc a t, ∀ i, P' x i ≤ P x i := by
  have hL : LinF q (fun x i => c x i - l x i * (P x i + P' x i)) a t (fun x i => P x i - P' x i)
      (fun _ _ => 0) := by
    intro x hx i
    refine ((hP x hx i).sub (hP' x hx i)).congr_deriv ?_
    simp only [ricF]
    rw [switching_sub]
    ring
  intro x hx i
  have := linF_nonneg hq0 (fun i => (hc i).sub ((hl i).mul ((hP.cont i).add (hP'.cont i)))) hL
    (fun _ _ _ => le_rfl) (fun i => sub_nonneg.2 (h0 i)) x hx i
  linarith

lemma ric_unique {a t : ℝ} {g c l : ℝ → σ → ℝ} {q : ℝ → σ → σ → ℝ}
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a t))
    (hl : ∀ i, ContinuousOn (fun x => l x i) (Icc a t))
    (hq0 : ∀ x ∈ Icc a t, ∀ i j, i ≠ j → 0 ≤ q x i j)
    {P P' : ℝ → σ → ℝ} (hP : Ric g c l q a t P) (hP' : Ric g c l q a t P')
    (h0 : P' a = P a) : ∀ x ∈ Icc a t, P' x = P x := fun x hx => funext fun i =>
  le_antisymm (ric_cmp hc hl hq0 hP hP' (fun i => by rw [h0]) x hx i)
    (ric_cmp hc hl hq0 hP' hP (fun i => by rw [h0]) x hx i)

/-- 1 - P solves a linear equation with forcing c - g - l. -/
lemma ric_one_sub {a t : ℝ} {g c l : ℝ → σ → ℝ} {q : ℝ → σ → σ → ℝ} {P : ℝ → σ → ℝ}
    (hP : Ric g c l q a t P) :
    LinF q (fun x i => c x i - 2 * l x i + l x i * (1 - P x i)) a t (fun x i => 1 - P x i)
      (fun x i => c x i - g x i - l x i) := by
  intro x hx i
  refine ((hP x hx i).const_sub 1).congr_deriv ?_
  have : switching (q x) (fun j => 1 - P x j) i = - switching (q x) (P x) i := by
    have := switching_sub (q x) (fun _ => (1 : ℝ)) (P x) i
    simp only [switching, sub_self, mul_zero, Finset.sum_const_zero] at this ⊢
    linarith
  rw [this, ricF]
  ring

/-! ## A -/

lemma sampleEmpty_ric {T : ℝ} {M : Model σ} {ρ : σ → ℝ} {E : ℝ → σ → ℝ} :
    SampleEmpty T M ρ E ↔ (∀ i, E 0 i = 1 - ρ i) ∧
      Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q 0 T E := by
  simp only [SampleEmpty, Ric, ricF]

lemma SampleEmpty.cont {T : ℝ} {M : Model σ} {ρ : σ → ℝ} {E : ℝ → σ → ℝ}
    (hE : SampleEmpty T M ρ E) (i : σ) : ContinuousOn (fun x => E x i) (Icc 0 T) :=
  fun x hx => (hE.2 x hx i).continuousWithinAt

lemma sample_bounds {T : ℝ} (M : Model σ) (hM : Valid T M) (ρ : σ → ℝ) (hρ : Sampling ρ)
    {E : ℝ → σ → ℝ} (hE : SampleEmpty T M ρ E) (hb : ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i ≤ 1) :
    ∀ x ∈ Icc 0 T, ∀ i, E x i < 1 := by
  have hR := (sampleEmpty_ric.1 hE).2
  have hL := ric_one_sub hR
  intro x hx i
  have := linF_stay (c := fun x i => (M.lam x i + M.mu x i) - 2 * M.lam x i +
      M.lam x i * (1 - E x i)) hM.q_nonneg hM.q_cont
    (fun i => (((hM.lam_cont i).add (hM.mu_cont i)).sub (continuousOn_const.mul (hM.lam_cont i))).add
      ((hM.lam_cont i).mul (continuousOn_const.sub (hE.cont i)))) hL
    (fun x hx i => by simp) (fun x hx i => by linarith [(hb x hx i).2]) (r := 0)
    ⟨le_rfl, hx.1.trans hx.2⟩ i (by rw [hE.1 i]; linarith [(hρ i).1]) x ⟨hx.1, hx.2⟩
  linarith

/-- A. The sampled-empty probabilities exist, are strictly below one and are unique. -/
theorem sample_empty_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) :
    ∃ E, SampleEmpty T M ρ E ∧
      (∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i < 1) ∧
      ∀ E', SampleEmpty T M ρ E' → ∀ x ∈ Icc 0 T, E' x = E x := by
  obtain ⟨E, hE0, hE, hb⟩ := ric_exists le_rfl hT.le M.mu (fun x i => M.lam x i + M.mu x i)
    M.lam M.q hM.mu_cont (fun i => (hM.lam_cont i).add (hM.mu_cont i)) hM.lam_cont hM.q_cont
    hM.mu_nonneg (fun x hx i => by linarith) hM.q_nonneg (fun i => 1 - ρ i)
    (fun i => ⟨by linarith [(hρ i).2], by linarith [(hρ i).1]⟩)
  have hS : SampleEmpty T M ρ E := sampleEmpty_ric.2 ⟨fun i => by rw [hE0], hE⟩
  refine ⟨E, hS, fun x hx i => ⟨(hb x hx i).1, sample_bounds M hM ρ hρ hS hb x hx i⟩,
    fun E' hE' => ?_⟩
  exact ric_unique (fun i => (hM.lam_cont i).add (hM.mu_cont i)) hM.lam_cont hM.q_nonneg hE
    (sampleEmpty_ric.1 hE').2 (by funext i; rw [hE'.1, hE0])

/-! ## B -/

lemma evoMat_cont' {T : ℝ} {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : ∀ i, ContinuousOn (fun x => E x i) (Icc 0 T)) (i j : σ) :
    ContinuousOn (fun x => evoMat M E x i j) (Icc 0 T) :=
  gen_cont (fun i => ((hM.lam_cont i).add (hM.mu_cont i)).neg.add
    ((continuousOn_const.mul (hM.lam_cont i)).mul (hE i))) hM.q_cont i j

lemma evoMat_off {T : ℝ} {M : Model σ} (hM : Valid T M) (E : ℝ → σ → ℝ) :
    ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ evoMat M E x i j := fun x hx i j hij => by
  rw [evoMat, gen_off _ _ _ hij]; exact hM.q_nonneg x hx i j hij

lemma evo_conn {T : ℝ} {M : Model σ} (hM : Valid T M) (E : ℝ → σ → ℝ) (o k : σ) :
    Relation.ReflTransGen (fun i j => i ≠ j ∧ ∀ x ∈ Icc 0 T, 0 < evoMat M E x i j) o k :=
  Relation.ReflTransGen.mono (fun k l hkl => ⟨hkl.1, fun x hx => by
    rw [evoMat, gen_off _ _ _ hkl.1]; exact hkl.2 x hx⟩) o k (hM.connected o k)

lemma evo_pos {T : ℝ} {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : ∀ i, ContinuousOn (fun x => E x i) (Icc 0 T)) {a : ℝ} (ha : 0 ≤ a) {F : ℝ → σ → ℝ}
    (hF : Evolves T M E a F) (h0 : ∀ i, 0 ≤ F a i) (k : σ) (hk : 0 < F a k) :
    ∀ x ∈ Ioc a T, ∀ i, 0 < F x i := fun x hx o =>
  lin_pos_all ha (evoMat_cont' hM hE) (evoMat_off hM E) (evolves_iff.1 hF) h0 o k hk
    (evo_conn hM E o k) x hx

lemma evo_nonneg {T : ℝ} {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : ∀ i, ContinuousOn (fun x => E x i) (Icc 0 T)) {a : ℝ} (ha : 0 ≤ a) {F : ℝ → σ → ℝ}
    (hF : Evolves T M E a F) (h0 : ∀ i, 0 ≤ F a i) : ∀ x ∈ Icc a T, ∀ i, 0 ≤ F x i :=
  lin_nonneg' ha (evoMat_cont' hM hE) (evoMat_off hM E) (evolves_iff.1 hF) h0

/-- B. Every admissible sampled tree has a unique density, positive above its root. -/
theorem sample_like_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T) :
    ∃ F, SampleLike T M ρ E t F ∧
      (∀ x ∈ Icc t.age T, ∀ i, 0 ≤ F x i) ∧
      (∀ x ∈ Ioc t.age T, ∀ i, 0 < F x i) ∧
      ∀ F', SampleLike T M ρ E t F' → ∀ x ∈ Icc t.age T, F' x = F x := by
  have hEc := hE.cont
  have hB := evoMat_cont' hM hEc
  induction t with
  | tip k =>
    obtain ⟨D, hD0, hD⟩ := lin_exists' le_rfl hT.le hB (fun i => if i = k then ρ i else 0)
    have h0 : ∀ i, 0 ≤ D 0 i := fun i => by
      rw [hD0]; dsimp only; split_ifs
      · exact (hρ i).1.le
      · exact le_rfl
    refine ⟨D, ⟨fun i => by rw [hD0], evolves_iff.2 hD⟩,
      evo_nonneg hM hEc le_rfl (evolves_iff.2 hD) h0,
      evo_pos hM hEc le_rfl (evolves_iff.2 hD) h0 k (by rw [hD0]; simp [(hρ k).1]),
      fun D' hD' => ?_⟩
    exact lin_unique le_rfl hB (evolves_iff.1 hD'.2) hD (by funext i; rw [hD'.1, hD0])
  | node x l r ihl ihr =>
    have hx : x < T := hage
    have h0x : 0 ≤ x := Tree.age_nonneg _ ht
    obtain ⟨Dl, hDl, -, hpl, hul⟩ := ihl ht.2.2.1 (ht.1.trans hx)
    obtain ⟨Dr, hDr, -, hpr, hur⟩ := ihr ht.2.2.2 (ht.2.1.trans hx)
    obtain ⟨D, hD0, hD⟩ := lin_exists' h0x hx.le hB (fun i => M.lam x i * Dl x i * Dr x i)
    have hpx : ∀ i, 0 < D x i := fun i => by
      rw [hD0]
      exact mul_pos (mul_pos (hM.lam_pos x ⟨h0x, hx.le⟩ i) (hpl x ⟨ht.1, hx.le⟩ i))
        (hpr x ⟨ht.2.1, hx.le⟩ i)
    refine ⟨D, ⟨⟨Dl, Dr, hDl, hDr, fun i => by rw [hD0]⟩, evolves_iff.2 hD⟩,
      evo_nonneg hM hEc h0x (evolves_iff.2 hD) (fun i => (hpx i).le),
      fun y hy i => evo_pos hM hEc h0x (evolves_iff.2 hD) (fun i => (hpx i).le) i (hpx i) y hy i,
      ?_⟩
    rintro D' ⟨⟨Dl', Dr', hDl', hDr', h'⟩, hev⟩
    exact lin_unique h0x hB (evolves_iff.1 hev) hD (by
      funext i
      rw [h', hD0, hul Dl' hDl' x ⟨ht.1.le, hx.le⟩, hur Dr' hDr' x ⟨ht.2.1.le, hx.le⟩])

/-! ## C -/

lemma evolves_sum {T a : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {ι : Type} (s : Finset ι)
    {F : ι → ℝ → σ → ℝ} (hF : ∀ j ∈ s, Evolves T M E a (F j)) :
    Evolves T M E a (fun x i => ∑ j ∈ s, F j x i) := by
  rw [evolves_iff]
  intro x hx i
  refine (HasDerivWithinAt.fun_sum fun j hj => evolves_iff.1 (hF j hj) x hx i).congr_deriv ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- C. The singleton probabilities together have mass at most the sampling probability. -/
theorem singleton_bound {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (F : σ → ℝ → σ → ℝ) (hF : ∀ j, SampleLike T M ρ E (.tip j) (F j)) :
    ∀ x ∈ Icc 0 T, ∀ i, (∑ j, F j x i) ≤ 1 - E x i := by
  have hR := (sampleEmpty_ric.1 hE).2
  have hS := evolves_sum Finset.univ (fun j _ => (hF j).2)
  have hL : LinF M.q (fun x i => M.lam x i + M.mu x i - 2 * M.lam x i * E x i) 0 T
      (fun x i => (1 - E x i) - ∑ j, F j x i) (fun x i => M.lam x i * (1 - E x i) ^ 2) := by
    intro x hx i
    refine ((hR x hx i).const_sub 1 |>.sub (hS x hx i)).congr_deriv ?_
    have h1 : switching (M.q x) (fun i => (1 - E x i) - ∑ j, F j x i) i
        = - switching (M.q x) (E x) i - switching (M.q x) (fun i => ∑ j, F j x i) i := by
      rw [switching_sub]
      have := switching_sub (M.q x) (fun _ => (1 : ℝ)) (E x) i
      simp only [switching, sub_self, mul_zero, Finset.sum_const_zero] at this ⊢
      linarith
    rw [h1, ricF]
    ring
  intro x hx i
  have := linF_nonneg hM.q_nonneg (fun i => ((hM.lam_cont i).add (hM.mu_cont i)).sub
    ((continuousOn_const.mul (hM.lam_cont i)).mul (hE.cont i))) hL
    (fun x hx i => mul_nonneg (hM.lam_pos x hx i).le (sq_nonneg _)) (fun i => by
      simp only [hE.1 i, (hF _).1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      linarith) x hx i
  linarith

/-! ## Linear tools with forcing -/

section LinTools
variable {q : ℝ → σ → σ → ℝ} {c d d' φ φ' : ℝ → σ → ℝ} {a t : ℝ}

lemma LinF.cont' (h : LinF q c a t d φ) (i : σ) : ContinuousOn (fun x => d x i) (Icc a t) :=
  fun x hx => (h x hx i).continuousWithinAt

lemma linF_congr (h : LinF q c a t d φ) (hφ : ∀ x ∈ Icc a t, ∀ i, φ x i = φ' x i) :
    LinF q c a t d φ' := fun x hx i => (h x hx i).congr_deriv (by rw [hφ x hx i])

lemma linF_sub (h : LinF q c a t d φ) (h' : LinF q c a t d' φ') :
    LinF q c a t (fun x i => d x i - d' x i) (fun x i => φ x i - φ' x i) := by
  intro x hx i
  refine ((h x hx i).sub (h' x hx i)).congr_deriv ?_
  rw [switching_sub]; ring

lemma linF_cmp (hq0 : ∀ x ∈ Icc a t, ∀ i j, i ≠ j → 0 ≤ q x i j)
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a t))
    (h : LinF q c a t d φ) (h' : LinF q c a t d' φ') (hφ : ∀ x ∈ Icc a t, ∀ i, φ' x i ≤ φ x i)
    (h0 : ∀ i, d' a i ≤ d a i) : ∀ x ∈ Icc a t, ∀ i, d' x i ≤ d x i := by
  intro x hx i
  have := linF_nonneg hq0 hc (linF_sub h h') (fun x hx i => sub_nonneg.2 (hφ x hx i))
    (fun i => sub_nonneg.2 (h0 i)) x hx i
  linarith

lemma linF_unique' (hq0 : ∀ x ∈ Icc a t, ∀ i j, i ≠ j → 0 ≤ q x i j)
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a t))
    (h : LinF q c a t d φ) (h' : LinF q c a t d' φ) (h0 : d a = d' a) :
    ∀ x ∈ Icc a t, d x = d' x := fun x hx => funext fun i =>
  le_antisymm (linF_cmp hq0 hc h' h (fun _ _ _ => le_rfl) (fun i => by rw [h0]) x hx i)
    (linF_cmp hq0 hc h h' (fun _ _ _ => le_rfl) (fun i => by rw [h0]) x hx i)

/-- Existence for a forced linear system on [a,T], by adding a coordinate constantly one. -/
lemma linF_exists (ha : 0 ≤ a) (haT : a ≤ t)
    (hq : ∀ i j, i ≠ j → ContinuousOn (fun x => q x i j) (Icc a t))
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a t))
    (hφ : ∀ i, ContinuousOn (fun x => φ x i) (Icc a t)) (v : σ → ℝ) :
    ∃ d, d a = v ∧ LinF q c a t d φ := by
  have hm : MapsTo (fun x : ℝ => max a x) (Icc 0 t) (Icc a t) := fun x hx =>
    ⟨le_max_left _ _, max_le haT hx.2⟩
  have hmc : ContinuousOn (fun x : ℝ => max a x) (Icc 0 t) :=
    (continuous_const.max continuous_id).continuousOn
  let B : ℝ → Option σ → Option σ → ℝ := fun x o o' => match o, o' with
    | some i, some j => gen (fun x i => - c (max a x) i) (fun x => q (max a x)) x i j
    | some i, none => φ (max a x) i
    | none, _ => 0
  have hB : ∀ o o', ContinuousOn (fun x => B x o o') (Icc 0 t) := by
    rintro (_ | i) (_ | j)
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (hφ i).comp hmc hm
    · exact gen_cont (d := fun x i => - c (max a x) i) (r := fun x => q (max a x))
        (fun i => ((hc i).comp hmc hm).neg) (fun i j hij => (hq i j hij).comp hmc hm) i j
  obtain ⟨f, hf0, hf⟩ := lin_exists' ha haT hB (fun o => Option.elim o 1 v)
  have hnone : ∀ x ∈ Icc a t, f x none = 1 := by
    have h := const_of_hd (f := fun x => f x none) (a := a) (T := t) (fun x hx => by
      have := hf x hx none
      simpa [B] using this)
    intro x hx
    rw [h x hx, hf0]
    rfl
  refine ⟨fun x i => f x (some i), by funext i; simp [hf0], fun x hx i => ?_⟩
  refine (hf x hx (some i)).congr_deriv ?_
  rw [Fintype.sum_option]
  have hmx : max a x = x := max_eq_right hx.1
  simp only [B, hnone x hx, mul_one]
  rw [gen_sum (fun x i => - c (max a x) i) (fun x => q (max a x)) x (fun j => f x (some j)) i]
  simp only [hmx]
  ring

/-- A state-constant exponential supersolution. -/
lemma linF_exp (A L : ℝ) :
    LinF q c a t (fun x _ => A * Real.exp (L * (x - a)))
      (fun x i => (L + c x i) * (A * Real.exp (L * (x - a)))) := by
  intro x hx i
  have h1 : HasDerivAt (fun y => A * Real.exp (L * (y - a)))
      (A * (Real.exp (L * (x - a)) * L)) x := by
    have := (((hasDerivAt_id x).sub_const a).const_mul L).exp.const_mul A
    simpa using this
  refine h1.hasDerivWithinAt.congr_deriv ?_
  have : switching (q x) (fun _ => A * Real.exp (L * (x - a))) i = 0 := by simp [switching]
  rw [this]
  ring

end LinTools

/-! ## Triangular systems indexed by ℕ -/

/-- Hypotheses for a triangular linear system: row n is LinF with forcing Φ D n, which only
depends on the rows below n. -/
structure TriHyp (q : ℝ → σ → σ → ℝ) (c : ℝ → σ → ℝ)
    (Φ : (ℕ → ℝ → σ → ℝ) → ℕ → ℝ → σ → ℝ) (a T : ℝ) : Prop where
  ha : 0 ≤ a
  haT : a ≤ T
  hq : ∀ i j, i ≠ j → ContinuousOn (fun x => q x i j) (Icc a T)
  hq0 : ∀ x ∈ Icc a T, ∀ i j, i ≠ j → 0 ≤ q x i j
  hc : ∀ i, ContinuousOn (fun x => c x i) (Icc a T)
  loc : ∀ D D' n, (∀ k < n, ∀ x ∈ Icc a T, D k x = D' k x) →
    ∀ x ∈ Icc a T, Φ D n x = Φ D' n x
  cont : ∀ D n, (∀ k < n, ∀ i, ContinuousOn (fun x => D k x i) (Icc a T)) →
    ∀ i, ContinuousOn (fun x => Φ D n x i) (Icc a T)

section Tri
variable {q : ℝ → σ → σ → ℝ} {c : ℝ → σ → ℝ} {Φ : (ℕ → ℝ → σ → ℝ) → ℕ → ℝ → σ → ℝ} {a T : ℝ}

lemma tri_prefix (H : TriHyp q c Φ a T) {D D' : ℕ → ℝ → σ → ℝ} (h0 : ∀ n, D n a = D' n a)
    (N : ℕ) (hD : ∀ n ≤ N, LinF q c a T (D n) (Φ D n))
    (hD' : ∀ n ≤ N, LinF q c a T (D' n) (Φ D' n)) :
    ∀ n ≤ N, ∀ x ∈ Icc a T, D n x = D' n x := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hloc := H.loc D D' n (fun k hk x hx => ih k hk (by omega) x hx)
    exact linF_unique' H.hq0 H.hc (hD n hn)
      (linF_congr (hD' n hn) (fun x hx i => (congrFun (hloc x hx) i).symm)) (h0 n)

lemma tri_exists_fin (H : TriHyp q c Φ a T) (v : ℕ → σ → ℝ) (N : ℕ) :
    ∃ D : ℕ → ℝ → σ → ℝ, (∀ n, D n a = v n) ∧ ∀ n ≤ N, LinF q c a T (D n) (Φ D n) := by
  induction N with
  | zero =>
    let D₀ : ℕ → ℝ → σ → ℝ := fun n _ => v n
    obtain ⟨d, hd0, hd⟩ := linF_exists H.ha H.haT H.hq H.hc
      (H.cont D₀ 0 (fun k hk => by omega)) (v 0)
    refine ⟨fun n => if n = 0 then d else D₀ n, fun n => ?_, fun n hn => ?_⟩
    · by_cases h : n = 0
      · subst h; simp [hd0]
      · simp [h, D₀]
    · obtain rfl : n = 0 := by omega
      simp only [ite_true]
      exact linF_congr hd (fun x hx i => congrFun (H.loc _ _ 0 (fun k hk => by omega) x hx) i)
  | succ N ih =>
    obtain ⟨D, hD0, hD⟩ := ih
    obtain ⟨d, hd0, hd⟩ := linF_exists H.ha H.haT H.hq H.hc
      (H.cont D (N + 1) (fun k hk i => LinF.cont' (hD k (by omega)) i)) (v (N + 1))
    refine ⟨fun n => if n = N + 1 then d else D n, fun n => ?_, fun n hn => ?_⟩
    · by_cases h : n = N + 1
      · subst h; simp [hd0]
      · simp [h, hD0]
    · have hagree : ∀ k < n, ∀ x ∈ Icc a T,
          (fun n => if n = N + 1 then d else D n) k x = D k x := fun k hk x hx => by
        have : k ≠ N + 1 := by omega
        simp [this]
      by_cases h : n = N + 1
      · subst h
        simp only [ite_true]
        exact linF_congr hd (fun x hx i => congrFun (H.loc _ _ _ hagree x hx).symm i)
      · simp only [h, ite_false]
        exact linF_congr (hD n (by omega)) (fun x hx i => congrFun (H.loc _ _ _ hagree x hx).symm i)

theorem tri_exists (H : TriHyp q c Φ a T) (v : ℕ → σ → ℝ) :
    ∃ D : ℕ → ℝ → σ → ℝ, (∀ n, D n a = v n) ∧ (∀ n, LinF q c a T (D n) (Φ D n)) ∧
      ∀ D' : ℕ → ℝ → σ → ℝ, (∀ n, D' n a = v n) → (∀ n, LinF q c a T (D' n) (Φ D' n)) →
        ∀ n, ∀ x ∈ Icc a T, D' n x = D n x := by
  choose Df hDf0 hDf using tri_exists_fin H v
  have hagree : ∀ n, ∀ k ≤ n, ∀ x ∈ Icc a T, Df k k x = Df n k x := fun n k hk x hx =>
    tri_prefix H (fun m => by rw [hDf0, hDf0]) k (fun m hm => hDf k m hm)
      (fun m hm => hDf n m (by omega)) k le_rfl x hx
  have hlin : ∀ n, LinF q c a T (Df n n) (Φ (fun k => Df k k) n) := fun n =>
    linF_congr (hDf n n le_rfl) (fun x hx i => congrFun (H.loc _ _ n
      (fun k hk x hx => (hagree n k hk.le x hx).symm) x hx) i)
  refine ⟨fun n => Df n n, fun n => hDf0 n n, hlin, fun D' hD'0 hD' n x hx => ?_⟩
  exact tri_prefix H (fun m => by rw [hD'0, hDf0]) n (fun m _ => hD' m) (fun m _ => hlin m) n
    le_rfl x hx

end Tri

/-! ## Count algebra -/

lemma join_split (p q : ℕ → ℝ) (n : ℕ) :
    joinCounts p q n = p 0 * q n + ∑ k ∈ Finset.Ico 1 (n + 1), p k * q (n - k) := by
  rw [joinCounts, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right,
    add_comm]
  simp only [Nat.sub_zero]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [add_comm 1 k]

lemma join_self_split (p : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    joinCounts p p n = 2 * p 0 * p n + ∑ k ∈ Finset.Ico 1 n, p k * p (n - k) := by
  rw [join_split, Finset.sum_Ico_succ_top hn, Nat.sub_self]
  ring

lemma sum_oneMore (p : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), oneMore p n = ∑ n ∈ Finset.range N, p n := by
  rw [Finset.sum_range_succ']; simp [oneMore]

lemma sum_n_oneMore (p : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * oneMore p n =
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * p n := by
  rw [Finset.sum_range_succ']; simp [oneMore]

lemma sum_join (p q : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), joinCounts p q n =
      ∑ m ∈ Finset.range (N + 1), p m * ∑ k ∈ Finset.range (N + 1 - m), q k := by
  simp only [joinCounts, Finset.mul_sum]
  exact Finset.sum_range_diag_flip (N + 1) (fun k l => p k * q l)

lemma sum_mul_add_sum (p : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ((m : ℝ) + k) * (p m * p k) =
      2 * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n) * ∑ n ∈ Finset.range (N + 1), p n := by
  have : ∀ m k : ℕ, ((m : ℝ) + k) * (p m * p k) = (m * p m) * p k + p m * (k * p k) :=
    fun m k => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  ring

lemma gap_nonneg (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (N : ℕ) :
    0 ≤ (∑ n ∈ Finset.range (N + 1), p n) ^ 2 -
      ∑ n ∈ Finset.range (N + 1), joinCounts p p n ∧
    (∑ n ∈ Finset.range (N + 1), p n) ^ 2 - ∑ n ∈ Finset.range (N + 1), joinCounts p p n ≤
      2 * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n) *
        (∑ n ∈ Finset.range (N + 1), p n) / (N + 1) := by
  set S := ∑ n ∈ Finset.range (N + 1), p n with hS
  have key : ∀ m ∈ Finset.range (N + 1), S - ∑ k ∈ Finset.range (N + 1 - m), p k =
      ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), p k := by
    intro m _
    rw [hS, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le (N + 1) m)]
    ring
  have h1 : S ^ 2 - ∑ n ∈ Finset.range (N + 1), joinCounts p p n =
      ∑ m ∈ Finset.range (N + 1), p m * ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), p k := by
    rw [sum_join, sq]
    conv_lhs => rw [show S * S = ∑ m ∈ Finset.range (N + 1), p m * S by
      rw [hS, Finset.sum_mul]]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← key m hm]
    ring
  rw [h1]
  have hN : (0 : ℝ) < N + 1 := by positivity
  refine ⟨Finset.sum_nonneg fun m _ => mul_nonneg (hp m) (Finset.sum_nonneg fun k _ => hp k), ?_⟩
  calc ∑ m ∈ Finset.range (N + 1), p m * ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), p k
      ≤ ∑ m ∈ Finset.range (N + 1), p m *
          ∑ k ∈ Finset.range (N + 1), p k * (((m : ℝ) + k) / (N + 1)) := by
        refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hp m)
        have hm' := Finset.mem_range.1 hm
        calc ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), p k
            ≤ ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), p k * (((m : ℝ) + k) / (N + 1)) := by
              refine Finset.sum_le_sum fun k hk => le_mul_of_one_le_right (hp k) ?_
              have hk' := Finset.mem_Ico.1 hk
              rw [one_le_div hN]
              have : N + 1 ≤ m + k := by omega
              exact_mod_cast this
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
              (fun k _ _ => mul_nonneg (hp k) (by positivity))
    _ = (∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ((m : ℝ) + k) * (p m * p k))
          / (N + 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by rw [sum_mul_add_sum]

lemma n_join_le (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts p p n ≤
      2 * (∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n) * ∑ n ∈ Finset.range (N + 1), p n := by
  have h1 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts p p n =
      ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (p k * p (n - k)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [joinCounts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Nat.cast_sub hk']
    ring
  rw [h1, Finset.sum_range_diag_flip (N + 1) (fun k l => ((k : ℝ) + l) * (p k * p l)),
    ← sum_mul_add_sum]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (Nat.sub_le _ _)) (fun k _ _ => ?_)
  exact mul_nonneg (by positivity) (mul_nonneg (hp m) (hp k))

lemma switching_wsum (r : σ → σ → ℝ) {ι : Type} (s : Finset ι) (w : ι → ℝ) (f : ι → σ → ℝ)
    (i : σ) : switching r (fun j => ∑ n ∈ s, w n * f n j) i =
      ∑ n ∈ s, w n * switching r (f n) i := by
  simp only [switching, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The CountEmpty right side, as a function of a sequence. -/
def ceRHS (M : Model σ) (ψ : ℝ → σ → ℝ) (D : ℕ → ℝ → σ → ℝ) (x : ℝ) (i : σ) (n : ℕ) : ℝ :=
  (if n = 0 then M.mu x i else 0) - (M.lam x i + M.mu x i) * D n x i
    + M.lam x i * joinCounts (fun m => D m x i) (fun m => D m x i) n
    + switching (M.q x) (fun j => D n x j) i
    + ψ x i * (oneMore (fun m => D m x i) n - D n x i)

/-- Finite sums and finite first moments of a sequence. -/
def psum (D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) : ℝ := ∑ n ∈ Finset.range (N + 1), D n x i
def pmom (D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (n : ℝ) * D n x i

lemma sum_ceRHS (M : Model σ) (ψ : ℝ → σ → ℝ) (D : ℕ → ℝ → σ → ℝ) (x : ℝ) (i : σ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), ceRHS M ψ D x i n =
      M.mu x i - (M.lam x i + M.mu x i) * psum D N x i
      + M.lam x i * ∑ n ∈ Finset.range (N + 1),
          joinCounts (fun m => D m x i) (fun m => D m x i) n
      + switching (M.q x) (psum D N x) i
      - ψ x i * D N x i := by
  have hs : switching (M.q x) (psum D N x) i =
      switching (M.q x) (fun j => ∑ n ∈ Finset.range (N + 1), (1 : ℝ) * D n x j) i := by
    simp only [one_mul]; rfl
  rw [hs, switching_wsum]
  simp only [ceRHS, psum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, ite_true, sum_oneMore, one_mul,
    Finset.sum_range_succ (fun n => D n x i) N]
  ring

lemma sum_n_ceRHS (M : Model σ) (ψ : ℝ → σ → ℝ) (D : ℕ → ℝ → σ → ℝ) (x : ℝ) (i : σ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ceRHS M ψ D x i n =
      - (M.lam x i + M.mu x i) * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * D n x i
      + M.lam x i * ∑ n ∈ Finset.range (N + 1),
          (n : ℝ) * joinCounts (fun m => D m x i) (fun m => D m x i) n
      + switching (M.q x) (pmom D N x) i
      + ψ x i * (psum D N x i - (N + 1) * D N x i) := by
  have hs : switching (M.q x) (pmom D N x) i =
      switching (M.q x) (fun j => ∑ n ∈ Finset.range (N + 1), (n : ℝ) * D n x j) i := rfl
  rw [hs, switching_wsum, psum]
  have e1 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if n = 0 then M.mu x i else 0) = 0 :=
    Finset.sum_eq_zero fun n _ => by split_ifs with h <;> simp [h]
  have e2 := sum_n_oneMore (fun m => D m x i) N
  have e3 : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * D n x i =
      ∑ n ∈ Finset.range N, (n : ℝ) * D n x i + ∑ n ∈ Finset.range N, D n x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  have pt : ∀ n : ℕ, (n : ℝ) * ceRHS M ψ D x i n =
      (n : ℝ) * (if n = 0 then M.mu x i else 0) - (M.lam x i + M.mu x i) * ((n : ℝ) * D n x i)
      + M.lam x i * ((n : ℝ) * joinCounts (fun m => D m x i) (fun m => D m x i) n)
      + (n : ℝ) * switching (M.q x) (D n x) i
      + ψ x i * ((n : ℝ) * oneMore (fun m => D m x i) n - (n : ℝ) * D n x i) := by
    intro n; simp only [ceRHS]; ring
  rw [Finset.sum_congr rfl (fun n _ => pt n)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e1, e2, e3, Finset.sum_range_succ (fun n => (n : ℝ) * D n x i) N,
    Finset.sum_range_succ (fun n => D n x i) N]
  ring

lemma gap_psum (D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) (hp : ∀ n, 0 ≤ D n x i) :
    0 ≤ psum D N x i ^ 2 -
      ∑ n ∈ Finset.range (N + 1), joinCounts (fun m => D m x i) (fun m => D m x i) n ∧
    psum D N x i ^ 2 -
      ∑ n ∈ Finset.range (N + 1), joinCounts (fun m => D m x i) (fun m => D m x i) n ≤
      2 * pmom D N x i * psum D N x i / (N + 1) :=
  gap_nonneg (fun m => D m x i) hp N

lemma njoin_psum (D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) (hp : ∀ n, 0 ≤ D n x i) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts (fun m => D m x i) (fun m => D m x i) n ≤
      2 * pmom D N x i * psum D N x i :=
  n_join_le (fun m => D m x i) hp N

lemma last_le_pmom (D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) (hp : ∀ n, 0 ≤ D n x i) :
    (N : ℝ) * D N x i ≤ pmom D N x i :=
  Finset.single_le_sum (f := fun n : ℕ => (n : ℝ) * D n x i)
    (fun n _ => mul_nonneg (Nat.cast_nonneg n) (hp n)) (Finset.mem_range.2 (Nat.lt_succ_self N))

/-- D with uniform moment bounds and a 1/N rate for the deficit. -/
theorem count_empty_core {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (a : ℝ) (ha : a ∈ Ico 0 T) (d : σ → ℕ) (ψ : ℝ → σ → ℝ) (hψ : MarkRate T ψ) :
    ∃ P, CountEmpty T M E a d ψ P ∧
      (∀ x ∈ Icc a T, ∀ i, (∀ n, 0 ≤ P x i n) ∧ HasSum (P x i) (E x i)) ∧
      (∀ P', CountEmpty T M E a d ψ P' → ∀ x ∈ Icc a T, P' x = P x) ∧
      ∃ B C : ℝ, ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N ≥ N0, ∀ x ∈ Icc a T, ∀ i,
        pmom (fun n x i => P x i n) N x i ≤ B ∧
        E x i - psum (fun n x i => P x i n) N x i ≤ C / N := by
  obtain ⟨E₀, -, hb₀, hu₀⟩ := sample_empty_exists hT M hM ρ hρ
  have haT : a ≤ T := ha.2.le
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have hb : ∀ x ∈ Icc a T, ∀ i, 0 ≤ E x i ∧ E x i < 1 := fun x hx i => by
    rw [hu₀ E hE x (hsub hx)]; exact hb₀ x (hsub hx) i
  have haa : a ∈ Icc a T := ⟨le_rfl, haT⟩
  obtain ⟨hψc, hψ0'⟩ := hψ
  have hψ0 : ∀ x ∈ Icc a T, ∀ i, 0 ≤ ψ x i := fun x hx => hψ0' x (hsub hx)
  have hl : ∀ i, ContinuousOn (fun x => M.lam x i) (Icc a T) := fun i =>
    (hM.lam_cont i).mono hsub
  have hl0 : ∀ x ∈ Icc a T, ∀ i, 0 ≤ M.lam x i := fun x hx i => (hM.lam_pos x (hsub hx) i).le
  have hmu : ∀ i, ContinuousOn (fun x => M.mu x i) (Icc a T) := fun i => (hM.mu_cont i).mono hsub
  have hq : ∀ i j, i ≠ j → ContinuousOn (fun x => M.q x i j) (Icc a T) := fun i j hij =>
    (hM.q_cont i j hij).mono hsub
  have hq0 : ∀ x ∈ Icc a T, ∀ i j, i ≠ j → 0 ≤ M.q x i j := fun x hx => hM.q_nonneg x (hsub hx)
  have hps : ∀ i, ContinuousOn (fun x => ψ x i) (Icc a T) := fun i => (hψc i).mono hsub
  have hEc : ∀ i, ContinuousOn (fun x => E x i) (Icc a T) := fun i => (hE.cont i).mono hsub
  have hEd : ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => E y i)
      (M.mu x i - (M.lam x i + M.mu x i) * E x i + M.lam x i * E x i ^ 2
        + switching (M.q x) (E x) i) (Icc a T) x := fun x hx i => (hE.2 x (hsub hx) i).mono hsub
  obtain ⟨P0, hP00, hP0, hP0b⟩ := ric_exists ha.1 haT M.mu
    (fun x i => M.lam x i + M.mu x i + ψ x i) M.lam M.q hmu
    (fun i => ((hl i).add (hmu i)).add (hps i)) hl hq (fun x hx i => hM.mu_nonneg x (hsub hx) i)
    (fun x hx i => by linarith [hψ0 x hx i]) hq0 (fun i => if 0 = d i then E a i else 0)
    (fun i => by
      split_ifs
      · exact ⟨(hb a haa i).1, (hb a haa i).2.le⟩
      · exact ⟨le_rfl, zero_le_one⟩)
  set c : ℝ → σ → ℝ := fun x i => M.lam x i + M.mu x i + ψ x i - 2 * M.lam x i * P0 x i
    with hcdef
  set Φ : (ℕ → ℝ → σ → ℝ) → ℕ → ℝ → σ → ℝ := fun D n x i =>
    if n = 0 then M.mu x i - M.lam x i * P0 x i ^ 2
    else M.lam x i * ∑ k ∈ Finset.Ico 1 n, D k x i * D (n - k) x i + ψ x i * D (n - 1) x i
    with hΦdef
  have hcc : ∀ i, ContinuousOn (fun x => c x i) (Icc a T) := fun i =>
    (((hl i).add (hmu i)).add (hps i)).sub ((continuousOn_const.mul (hl i)).mul (hP0.cont i))
  have H : TriHyp M.q c Φ a T := by
    refine ⟨ha.1, haT, hq, hq0, hcc, ?_, ?_⟩
    · intro D D' n h x hx
      funext i
      simp only [hΦdef]
      split_ifs with hn
      · rfl
      · have e : ∀ k ∈ Finset.Ico 1 n, D k x i * D (n - k) x i = D' k x i * D' (n - k) x i :=
          fun k hk => by
            have := Finset.mem_Ico.1 hk
            rw [h k (by omega) x hx, h (n - k) (by omega) x hx]
        rw [Finset.sum_congr rfl e, h (n - 1) (by omega) x hx]
    · intro D n h i
      simp only [hΦdef]
      split_ifs with hn
      · exact (hmu i).sub ((hl i).mul ((hP0.cont i).pow 2))
      · exact ((hl i).mul (continuousOn_finsetSum _ fun k hk => by
          have := Finset.mem_Ico.1 hk
          exact (h k (by omega) i).mul (h (n - k) (by omega) i))).add
          ((hps i).mul (h (n - 1) (by omega) i))
  set v : ℕ → σ → ℝ := fun n i => if n = d i then E a i else 0 with hvdef
  obtain ⟨Ds, hDs0, hDs, hDsu⟩ := tri_exists H v
  have hP0lin : LinF M.q c a T P0 (Φ Ds 0) := fun x hx i =>
    (hP0 x hx i).congr_deriv (by simp only [ricF, hΦdef, hcdef, ite_true]; ring)
  have hrhs : ∀ D : ℕ → ℝ → σ → ℝ, (∀ x ∈ Icc a T, D 0 x = P0 x) → ∀ x ∈ Icc a T, ∀ i n,
      ceRHS M ψ D x i n = switching (M.q x) (D n x) i - c x i * D n x i + Φ D n x i := by
    intro D h0 x hx i n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ceRHS, hΦdef, hcdef, ite_true, joinCounts, oneMore, zero_add, Finset.range_one,
        Finset.sum_singleton, Nat.sub_zero]
      rw [h0 x hx]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm0 : m + 1 ≠ 0 := by omega
      rw [ceRHS, join_self_split _ _ hn]
      simp only [hΦdef, hcdef, oneMore, hm0, ite_false, Nat.add_sub_cancel]
      rw [h0 x hx]
      ring
  have hD0 : ∀ x ∈ Icc a T, Ds 0 x = P0 x :=
    linF_unique' hq0 hcc (hDs 0) hP0lin (by rw [hDs0, hP00])
  have hder : ∀ n, ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => Ds n y i)
      (ceRHS M ψ Ds x i n) (Icc a T) x := fun n x hx i =>
    (hDs n x hx i).congr_deriv (hrhs Ds hD0 x hx i n).symm
  have hCE : CountEmpty T M E a d ψ (fun x i n => Ds n x i) :=
    ⟨fun i n => by simp only [hDs0, hvdef], fun x hx i n => hder n x hx i⟩
  have hnn : ∀ n, ∀ x ∈ Icc a T, ∀ i, 0 ≤ Ds n x i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx i
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [hD0 x hx]; exact (hP0b x hx i).1
      · refine linF_nonneg hq0 hcc (hDs n) (fun y hy j => ?_) (fun j => ?_) x hx i
        · simp only [hΦdef, hn.ne', ite_false]
          exact add_nonneg (mul_nonneg (hl0 y hy j) (Finset.sum_nonneg fun k hk => by
            have := Finset.mem_Ico.1 hk
            exact mul_nonneg (ih k (by omega) y hy j) (ih (n - k) (by omega) y hy j)))
            (mul_nonneg (hψ0 y hy j) (ih (n - 1) (by omega) y hy j))
        · rw [hDs0]; simp only [hvdef]; split_ifs
          · exact (hb a haa j).1
          · exact le_rfl
  have huniq : ∀ P', CountEmpty T M E a d ψ P' → ∀ x ∈ Icc a T,
      P' x = (fun x i n => Ds n x i) x := by
    intro P' hP'
    have hric : Ric M.mu (fun x i => M.lam x i + M.mu x i + ψ x i) M.lam M.q a T
        (fun x i => P' x i 0) := fun x hx i =>
      (hP'.2 x hx i 0).congr_deriv (by
        simp only [ricF, joinCounts, oneMore, ite_true, zero_add, Finset.range_one,
          Finset.sum_singleton, Nat.sub_zero]
        ring)
    have h0' : ∀ x ∈ Icc a T, (fun n x i => P' x i n) 0 x = P0 x :=
      ric_unique (fun i => ((hl i).add (hmu i)).add (hps i)) hl hq0 hP0 hric
        (by funext i; simp only [hP'.1, hP00])
    have hlin' : ∀ n, LinF M.q c a T ((fun n x i => P' x i n) n) (Φ (fun n x i => P' x i n) n) :=
      fun n x hx i => (hP'.2 x hx i n).congr_deriv (hrhs (fun n x i => P' x i n) h0' x hx i n)
    have := hDsu (fun n x i => P' x i n) (fun n => by funext i; simp only [hP'.1, hvdef]) hlin'
    intro x hx
    funext i n
    exact congrFun (this n x hx) i
  -- finite sums and moments
  have hSd : ∀ N, ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => psum Ds N y i)
      (∑ n ∈ Finset.range (N + 1), ceRHS M ψ Ds x i n) (Icc a T) x := fun N x hx i =>
    HasDerivWithinAt.fun_sum (fun n _ => hder n x hx i)
  have hMd : ∀ N, ∀ x ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => pmom Ds N y i)
      (∑ n ∈ Finset.range (N + 1), (n : ℝ) * ceRHS M ψ Ds x i n) (Icc a T) x := fun N x hx i =>
    HasDerivWithinAt.fun_sum (fun n _ => (hder n x hx i).const_mul (n : ℝ))
  have hSc : ∀ N i, ContinuousOn (fun x => psum Ds N x i) (Icc a T) := fun N i x hx =>
    (hSd N x hx i).continuousWithinAt
  have hR : ∀ N, LinF M.q (fun x i => M.lam x i + M.mu x i - M.lam x i * (E x i + psum Ds N x i))
      a T (fun x i => E x i - psum Ds N x i)
      (fun x i => M.lam x i * (psum Ds N x i ^ 2 - ∑ n ∈ Finset.range (N + 1),
        joinCounts (fun m => Ds m x i) (fun m => Ds m x i) n) + ψ x i * Ds N x i) := by
    intro N x hx i
    refine ((hEd x hx i).sub (hSd N x hx i)).congr_deriv ?_
    beta_reduce
    rw [sum_ceRHS, switching_sub]
    ring
  have hMo : ∀ N, LinF M.q (fun x i => M.lam x i + M.mu x i - 2 * M.lam x i * E x i) a T
      (pmom Ds N)
      (fun x i => M.lam x i * (∑ n ∈ Finset.range (N + 1), (n : ℝ) *
        joinCounts (fun m => Ds m x i) (fun m => Ds m x i) n - 2 * E x i * pmom Ds N x i)
        + ψ x i * (psum Ds N x i - (N + 1) * Ds N x i)) := by
    intro N x hx i
    refine (hMd N x hx i).congr_deriv ?_
    rw [sum_n_ceRHS]
    simp only [pmom]
    ring
  have hR0 : ∀ N, ∀ x ∈ Icc a T, ∀ i, 0 ≤ E x i - psum Ds N x i := by
    intro N
    refine linF_nonneg hq0 (fun i => ((hl i).add (hmu i)).sub ((hl i).mul ((hEc i).add
      (hSc N i)))) (hR N) (fun x hx i => ?_) (fun i => ?_)
    · exact add_nonneg (mul_nonneg (hl0 x hx i) (gap_psum Ds N x i (fun n => hnn n x hx i)).1)
        (mul_nonneg (hψ0 x hx i) (hnn N x hx i))
    · show 0 ≤ E a i - psum Ds N a i
      have : psum Ds N a i ≤ E a i := by
        simp only [psum, hDs0, hvdef, Finset.sum_ite_eq']
        split_ifs
        · exact le_rfl
        · exact (hb a haa i).1
      linarith
  obtain ⟨Kl, hKl0, hKl⟩ := bdd_on (fun x i => M.lam x i) hl
  obtain ⟨Km, hKm0, hKm⟩ := bdd_on (fun x i => M.mu x i) hmu
  obtain ⟨Kp, hKp0, hKp⟩ := bdd_on (fun x i => ψ x i) hps
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 3 * Kl + Km + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Kp + ∑ i, (d i : ℝ) + 1 := ⟨_, rfl⟩
  have hLpos : 0 ≤ L := by rw [hL]; positivity
  have hApos : 0 < A := by rw [hA]; positivity
  have hexp1 : ∀ x ∈ Icc a T, 1 ≤ Real.exp (L * (x - a)) := fun x hx =>
    Real.one_le_exp (mul_nonneg hLpos (by linarith [hx.1]))
  have hexpT : ∀ x ∈ Icc a T, Real.exp (L * (x - a)) ≤ Real.exp (L * (T - a)) := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hLpos)
  have hdA : ∀ i, (d i : ℝ) ≤ A := fun i => by
    have := Finset.single_le_sum (f := fun i => (d i : ℝ)) (fun i _ => Nat.cast_nonneg _)
      (Finset.mem_univ i)
    rw [hA]
    linarith
  have hMob : ∀ N, ∀ x ∈ Icc a T, ∀ i, pmom Ds N x i ≤ A * Real.exp (L * (x - a)) := by
    intro N
    refine linF_cmp hq0 (fun i => ((hl i).add (hmu i)).sub ((continuousOn_const.mul
      (hl i)).mul (hEc i))) (linF_exp A L) (hMo N) (fun x hx i => ?_) (fun i => ?_)
    · have h1 := njoin_psum Ds N x i (fun n => hnn n x hx i)
      have h2 := hR0 N x hx i
      have hM0 : 0 ≤ pmom Ds N x i :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hnn n x hx i)
      have hS0 : 0 ≤ psum Ds N x i := Finset.sum_nonneg fun n _ => hnn n x hx i
      have hlam := hl0 x hx i
      have hpsi := hψ0 x hx i
      have hDN := hnn N x hx i
      have hEb := hb x hx i
      have hlK := abs_lt.1 (hKl x hx i)
      have hmK := abs_lt.1 (hKm x hx i)
      have hpK := abs_lt.1 (hKp x hx i)
      have hY := hexp1 x hx
      have e1 : M.lam x i * (∑ n ∈ Finset.range (N + 1), (n : ℝ) *
          joinCounts (fun m => Ds m x i) (fun m => Ds m x i) n - 2 * E x i * pmom Ds N x i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam (by nlinarith)
      have e2 : ψ x i * (psum Ds N x i - (N + 1) * Ds N x i) ≤ Kp := by
        have hND : 0 ≤ ((N : ℝ) + 1) * Ds N x i := by positivity
        calc ψ x i * (psum Ds N x i - (N + 1) * Ds N x i) ≤ ψ x i * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) hpsi
          _ ≤ Kp := by linarith
      have e3 : 1 ≤ L + (M.lam x i + M.mu x i - 2 * M.lam x i * E x i) := by
        have := mul_le_mul_of_nonneg_left hEb.2.le hlam
        rw [hL]; nlinarith
      have hsd : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
      calc _ ≤ Kp := by linarith
        _ ≤ A := by rw [hA]; linarith
        _ ≤ A * Real.exp (L * (x - a)) := le_mul_of_one_le_right hApos.le hY
        _ ≤ _ := le_mul_of_one_le_left (by positivity) e3
    · show pmom Ds N a i ≤ A * Real.exp (L * (a - a))
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      simp only [pmom, hDs0, hvdef, mul_ite, mul_zero, Finset.sum_ite_eq']
      split_ifs
      · calc (d i : ℝ) * E a i ≤ d i :=
              mul_le_of_le_one_right (Nat.cast_nonneg _) (hb a haa i).2.le
          _ ≤ A := hdA i
      · exact hApos.le
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = A * Real.exp (L * (T - a)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (2 * Kl + Kp) * B := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hRb : ∀ N : ℕ, 1 ≤ N → (∀ i, d i ≤ N) → ∀ x ∈ Icc a T, ∀ i,
      E x i - psum Ds N x i ≤ C / N * Real.exp (L * (x - a)) := by
    intro N hN hdN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    refine linF_cmp hq0 (fun i => ((hl i).add (hmu i)).sub ((hl i).mul ((hEc i).add
      (hSc N i)))) (linF_exp (C / N) L) (hR N) (fun x hx i => ?_) (fun i => ?_)
    · have hg := gap_psum Ds N x i (fun n => hnn n x hx i)
      have hlast := last_le_pmom Ds N x i (fun n => hnn n x hx i)
      have hMb : pmom Ds N x i ≤ B := by
        rw [hB]; exact (hMob N x hx i).trans (mul_le_mul_of_nonneg_left (hexpT x hx) hApos.le)
      have hS1 : psum Ds N x i ≤ 1 := by linarith [hR0 N x hx i, (hb x hx i).2]
      have hS0 : 0 ≤ psum Ds N x i := Finset.sum_nonneg fun n _ => hnn n x hx i
      have hM0 : 0 ≤ pmom Ds N x i :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hnn n x hx i)
      have hlK := abs_lt.1 (hKl x hx i)
      have hmK := abs_lt.1 (hKm x hx i)
      have hpK := abs_lt.1 (hKp x hx i)
      have hlam := hl0 x hx i
      have t1 : M.lam x i * (psum Ds N x i ^ 2 - ∑ n ∈ Finset.range (N + 1),
          joinCounts (fun m => Ds m x i) (fun m => Ds m x i) n) ≤ Kl * (2 * B / N) := by
        have : psum Ds N x i ^ 2 - ∑ n ∈ Finset.range (N + 1),
            joinCounts (fun m => Ds m x i) (fun m => Ds m x i) n ≤ 2 * B / N := by
          calc _ ≤ 2 * pmom Ds N x i * psum Ds N x i / (N + 1) := hg.2
            _ ≤ 2 * B * 1 / N := by
              apply div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul_of_nonneg_left hMb
                (by norm_num)) hS1 hS0 (by positivity)) hNpos (by linarith)
            _ = 2 * B / N := by ring
        exact mul_le_mul hlK.2.le this hg.1 hKl0.le
      have t2 : ψ x i * Ds N x i ≤ Kp * (B / N) := by
        have : Ds N x i ≤ B / N := by
          rw [le_div_iff₀ hNpos]; linarith [mul_comm (N : ℝ) (Ds N x i)]
        exact mul_le_mul hpK.2.le this (hnn N x hx i) hKp0.le
      have e3 : 1 ≤ L + (M.lam x i + M.mu x i - M.lam x i * (E x i + psum Ds N x i)) := by
        have := mul_le_mul_of_nonneg_left (show E x i + psum Ds N x i ≤ 2 by
          linarith [(hb x hx i).2]) hlam
        rw [hL]; nlinarith
      have hZ : C / N ≤ C / N * Real.exp (L * (x - a)) :=
        le_mul_of_one_le_right (by positivity) (hexp1 x hx)
      calc _ ≤ Kl * (2 * B / N) + Kp * (B / N) := add_le_add t1 t2
        _ = C / N := by rw [hC]; ring
        _ ≤ C / N * Real.exp (L * (x - a)) := hZ
        _ ≤ _ := le_mul_of_one_le_left (by positivity) e3
    · show E a i - psum Ds N a i ≤ C / N * Real.exp (L * (a - a))
      have : psum Ds N a i = E a i := by
        simp only [psum, hDs0, hvdef, Finset.sum_ite_eq', Finset.mem_range]
        rw [if_pos (by have := hdN i; omega)]
      rw [this, sub_self]
      positivity
  refine ⟨fun x i n => Ds n x i, hCE, fun x hx i => ⟨fun n => hnn n x hx i, ?_⟩, huniq,
    A * Real.exp (L * (T - a)), C * Real.exp (L * (T - a)), ∑ j, d j + 1, by omega,
    fun N hN x hx i => ⟨(hMob N x hx i).trans (mul_le_mul_of_nonneg_left (hexpT x hx)
      hApos.le), ?_⟩⟩
  rotate_left
  · have hN1 : 1 ≤ N := by omega
    have hdN : ∀ j, d j ≤ N := fun j => by
      have := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    calc E x i - psum Ds N x i ≤ C / N * Real.exp (L * (x - a)) := hRb N hN1 hdN x hx i
      _ ≤ C / N * Real.exp (L * (T - a)) :=
          mul_le_mul_of_nonneg_left (hexpT x hx) (by positivity)
      _ = C * Real.exp (L * (T - a)) / N := by ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => hnn n x hx i)]
  have hev1 : ∀ᶠ m : ℕ in atTop, 0 ≤ E x i - ∑ n ∈ Finset.range m, Ds n x i := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    exact hR0 N x hx i
  have hev2 : ∀ᶠ m : ℕ in atTop, E x i - ∑ n ∈ Finset.range m, Ds n x i ≤
      (2 * (C * Real.exp (L * (T - a)))) / m := by
    filter_upwards [eventually_ge_atTop (∑ j, d j + 2)] with m hm
    obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    have hN : 1 ≤ N := by omega
    have hdN : ∀ j, d j ≤ N := fun j => by
      have := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have h1 := hRb N hN hdN x hx i
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hCe : 0 ≤ C * Real.exp (L * (T - a)) := by positivity
    calc E x i - ∑ n ∈ Finset.range (N + 1), Ds n x i = E x i - psum Ds N x i := rfl
      _ ≤ C / N * Real.exp (L * (x - a)) := h1
      _ ≤ C / N * Real.exp (L * (T - a)) :=
          mul_le_mul_of_nonneg_left (hexpT x hx) (by positivity)
      _ ≤ 2 * (C * Real.exp (L * (T - a))) / ((N + 1 : ℕ) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hNpos (by positivity)]
        push_cast
        nlinarith
  have hg : Tendsto (fun m : ℕ => E x i - ∑ n ∈ Finset.range m, Ds n x i) atTop (nhds 0) :=
    squeeze_zero' hev1 hev2 (tendsto_const_div_atTop_nhds_zero_nat _)
  have := (tendsto_const_nhds (x := E x i)).sub hg
  simpa using this

/-- D. Empty-family count probabilities exist uniquely and sum to the ordinary empty mass. -/
theorem count_empty_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (a : ℝ) (ha : a ∈ Ico 0 T) (d : σ → ℕ) (ψ : ℝ → σ → ℝ) (hψ : MarkRate T ψ) :
    ∃ P, CountEmpty T M E a d ψ P ∧
      (∀ x ∈ Icc a T, ∀ i, (∀ n, 0 ≤ P x i n) ∧ HasSum (P x i) (E x i)) ∧
      ∀ P', CountEmpty T M E a d ψ P' → ∀ x ∈ Icc a T, P' x = P x := by
  obtain ⟨P, h1, h2, h3, -⟩ := count_empty_core hT M hM ρ hρ E hE a ha d ψ hψ
  exact ⟨P, h1, h2, h3⟩

/-! ## E: tree counts -/

lemma sum_mul_add_sum2 (p q : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ((m : ℝ) + k) * (p m * q k) =
      (∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n) * (∑ n ∈ Finset.range (N + 1), q n) +
      (∑ n ∈ Finset.range (N + 1), p n) * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * q n := by
  have : ∀ m k : ℕ, ((m : ℝ) + k) * (p m * q k) = (m * p m) * q k + p m * (k * q k) :=
    fun m k => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul_sum]

lemma gap2 (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (N : ℕ) :
    0 ≤ (∑ n ∈ Finset.range (N + 1), p n) * (∑ n ∈ Finset.range (N + 1), q n) -
      ∑ n ∈ Finset.range (N + 1), joinCounts p q n ∧
    (∑ n ∈ Finset.range (N + 1), p n) * (∑ n ∈ Finset.range (N + 1), q n) -
      ∑ n ∈ Finset.range (N + 1), joinCounts p q n ≤
      ((∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n) * (∑ n ∈ Finset.range (N + 1), q n) +
      (∑ n ∈ Finset.range (N + 1), p n) * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * q n) / (N + 1) := by
  set S := ∑ n ∈ Finset.range (N + 1), q n with hS
  have key : ∀ m ∈ Finset.range (N + 1), S - ∑ k ∈ Finset.range (N + 1 - m), q k =
      ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), q k := by
    intro m _
    rw [hS, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le (N + 1) m)]
    ring
  have h1 : (∑ n ∈ Finset.range (N + 1), p n) * S - ∑ n ∈ Finset.range (N + 1), joinCounts p q n =
      ∑ m ∈ Finset.range (N + 1), p m * ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), q k := by
    rw [sum_join, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← key m hm]
    ring
  rw [h1]
  have hN : (0 : ℝ) < N + 1 := by positivity
  refine ⟨Finset.sum_nonneg fun m _ => mul_nonneg (hp m) (Finset.sum_nonneg fun k _ => hq k), ?_⟩
  calc ∑ m ∈ Finset.range (N + 1), p m * ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), q k
      ≤ ∑ m ∈ Finset.range (N + 1), p m *
          ∑ k ∈ Finset.range (N + 1), q k * (((m : ℝ) + k) / (N + 1)) := by
        refine Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left ?_ (hp m)
        have hm' := Finset.mem_range.1 hm
        calc ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), q k
            ≤ ∑ k ∈ Finset.Ico (N + 1 - m) (N + 1), q k * (((m : ℝ) + k) / (N + 1)) := by
              refine Finset.sum_le_sum fun k hk => le_mul_of_one_le_right (hq k) ?_
              have hk' := Finset.mem_Ico.1 hk
              rw [one_le_div hN]
              have : N + 1 ≤ m + k := by omega
              exact_mod_cast this
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
              (fun k _ _ => mul_nonneg (hq k) (by positivity))
    _ = (∑ m ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), ((m : ℝ) + k) * (p m * q k))
          / (N + 1) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by rw [sum_mul_add_sum2]

lemma njoin2 (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts p q n ≤
      (∑ n ∈ Finset.range (N + 1), (n : ℝ) * p n) * (∑ n ∈ Finset.range (N + 1), q n) +
      (∑ n ∈ Finset.range (N + 1), p n) * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * q n := by
  have h1 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts p q n =
      ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
        ((k : ℝ) + ((n - k : ℕ) : ℝ)) * (p k * q (n - k)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [joinCounts, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [Nat.cast_sub hk']
    ring
  rw [h1, Finset.sum_range_diag_flip (N + 1) (fun k l => ((k : ℝ) + l) * (p k * q l)),
    ← sum_mul_add_sum2]
  refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.2 (Nat.sub_le _ _)) (fun k _ _ => ?_)
  exact mul_nonneg (by positivity) (mul_nonneg (hp m) (hq k))

/-- The CountBranch right side for sequences. -/
def cbRHS (M : Model σ) (ψ : ℝ → σ → ℝ) (Pq D : ℕ → ℝ → σ → ℝ) (x : ℝ) (i : σ) (n : ℕ) : ℝ :=
  -(M.lam x i + M.mu x i) * D n x i
    + 2 * M.lam x i * joinCounts (fun m => Pq m x i) (fun m => D m x i) n
    + switching (M.q x) (fun j => D n x j) i
    + ψ x i * (oneMore (fun m => D m x i) n - D n x i)

lemma sum_cbRHS (M : Model σ) (ψ : ℝ → σ → ℝ) (Pq D : ℕ → ℝ → σ → ℝ) (x : ℝ) (i : σ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), cbRHS M ψ Pq D x i n =
      -(M.lam x i + M.mu x i) * psum D N x i
      + 2 * M.lam x i * ∑ n ∈ Finset.range (N + 1),
          joinCounts (fun m => Pq m x i) (fun m => D m x i) n
      + switching (M.q x) (psum D N x) i
      - ψ x i * D N x i := by
  have hs : switching (M.q x) (psum D N x) i =
      switching (M.q x) (fun j => ∑ n ∈ Finset.range (N + 1), (1 : ℝ) * D n x j) i := by
    simp only [one_mul]; rfl
  rw [hs, switching_wsum]
  simp only [cbRHS, psum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_oneMore, one_mul, Finset.sum_range_succ (fun n => D n x i) N]
  ring

lemma sum_n_cbRHS (M : Model σ) (ψ : ℝ → σ → ℝ) (Pq D : ℕ → ℝ → σ → ℝ) (x : ℝ) (i : σ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * cbRHS M ψ Pq D x i n =
      - (M.lam x i + M.mu x i) * pmom D N x i
      + 2 * M.lam x i * ∑ n ∈ Finset.range (N + 1),
          (n : ℝ) * joinCounts (fun m => Pq m x i) (fun m => D m x i) n
      + switching (M.q x) (pmom D N x) i
      + ψ x i * (psum D N x i - (N + 1) * D N x i) := by
  have hs : switching (M.q x) (pmom D N x) i =
      switching (M.q x) (fun j => ∑ n ∈ Finset.range (N + 1), (n : ℝ) * D n x j) i := rfl
  rw [hs, switching_wsum, psum, pmom]
  have e2 := sum_n_oneMore (fun m => D m x i) N
  have e3 : ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * D n x i =
      ∑ n ∈ Finset.range N, (n : ℝ) * D n x i + ∑ n ∈ Finset.range N, D n x i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  have pt : ∀ n : ℕ, (n : ℝ) * cbRHS M ψ Pq D x i n =
      - (M.lam x i + M.mu x i) * ((n : ℝ) * D n x i)
      + 2 * M.lam x i * ((n : ℝ) * joinCounts (fun m => Pq m x i) (fun m => D m x i) n)
      + (n : ℝ) * switching (M.q x) (D n x) i
      + ψ x i * ((n : ℝ) * oneMore (fun m => D m x i) n - (n : ℝ) * D n x i) := by
    intro n; simp only [cbRHS]; ring
  rw [Finset.sum_congr rfl (fun n _ => pt n)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e2, e3, Finset.sum_range_succ (fun n => (n : ℝ) * D n x i) N,
    Finset.sum_range_succ (fun n => D n x i) N]
  ring

/-- Partial sums with a 1/N rate give the sum. -/
lemma hasSum_of_rate (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (F C : ℝ) (N0 : ℕ) (hN0 : 1 ≤ N0)
    (h : ∀ N ≥ N0, 0 ≤ F - ∑ n ∈ Finset.range (N + 1), f n ∧
      F - ∑ n ∈ Finset.range (N + 1), f n ≤ C / N) : HasSum f F := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hf]
  have hev1 : ∀ᶠ m : ℕ in atTop, 0 ≤ F - ∑ n ∈ Finset.range m, f n := by
    filter_upwards [eventually_ge_atTop (N0 + 1)] with m hm
    obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    exact (h N (by omega)).1
  have hev2 : ∀ᶠ m : ℕ in atTop, F - ∑ n ∈ Finset.range m, f n ≤ (2 * |C|) / m := by
    filter_upwards [eventually_ge_atTop (N0 + 1)] with m hm
    obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
    have hN : N0 ≤ N := by omega
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    calc F - ∑ n ∈ Finset.range (N + 1), f n ≤ C / N := (h N hN).2
      _ ≤ |C| / N := div_le_div_of_nonneg_right (le_abs_self C) hNpos.le
      _ ≤ 2 * |C| / ((N + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hNpos (by positivity)]
        push_cast
        nlinarith [abs_nonneg C]
  have hg : Tendsto (fun m : ℕ => F - ∑ n ∈ Finset.range m, f n) atTop (nhds 0) :=
    squeeze_zero' hev1 hev2 (tendsto_const_div_atTop_nhds_zero_nat _)
  have := (tendsto_const_nhds (x := F)).sub hg
  simpa using this

lemma gap2_psum (Pq D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) (hp : ∀ n, 0 ≤ Pq n x i)
    (hq : ∀ n, 0 ≤ D n x i) :
    0 ≤ psum Pq N x i * psum D N x i -
      ∑ n ∈ Finset.range (N + 1), joinCounts (fun m => Pq m x i) (fun m => D m x i) n ∧
    psum Pq N x i * psum D N x i -
      ∑ n ∈ Finset.range (N + 1), joinCounts (fun m => Pq m x i) (fun m => D m x i) n ≤
      (pmom Pq N x i * psum D N x i + psum Pq N x i * pmom D N x i) / (N + 1) :=
  gap2 (fun m => Pq m x i) (fun m => D m x i) hp hq N

lemma njoin2_psum (Pq D : ℕ → ℝ → σ → ℝ) (N : ℕ) (x : ℝ) (i : σ) (hp : ∀ n, 0 ≤ Pq n x i)
    (hq : ∀ n, 0 ≤ D n x i) :
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts (fun m => Pq m x i) (fun m => D m x i) n ≤
      pmom Pq N x i * psum D N x i + psum Pq N x i * pmom D N x i :=
  njoin2 (fun m => Pq m x i) (fun m => D m x i) hp hq N

/-- The standing hypotheses for tree counts. -/
structure CSet (T : ℝ) (M : Model σ) (ρ : σ → ℝ) (E : ℝ → σ → ℝ) (a : ℝ) (d : σ → ℕ)
    (ψ : ℝ → σ → ℝ) (P : Counts σ) : Prop where
  hT : 0 < T
  hM : Valid T M
  hρ : Sampling ρ
  hE : SampleEmpty T M ρ E
  ha : a ∈ Ico 0 T
  hψ : MarkRate T ψ
  hP : CountEmpty T M E a d ψ P
  hPn : ∀ x ∈ Icc a T, ∀ i n, 0 ≤ P x i n
  hPle : ∀ N, ∀ x ∈ Icc a T, ∀ i, psum (fun n x i => P x i n) N x i ≤ E x i
  hb : ∀ x ∈ Icc a T, ∀ i, 0 ≤ E x i ∧ E x i < 1
  rate : ∃ B C : ℝ, ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N ≥ N0, ∀ x ∈ Icc a T, ∀ i,
    pmom (fun n x i => P x i n) N x i ≤ B ∧ E x i - psum (fun n x i => P x i n) N x i ≤ C / N

/-- The branch equations for sequences on [u,T]. -/
def CBq (M : Model σ) (ψ : ℝ → σ → ℝ) (Pq : ℕ → ℝ → σ → ℝ) (u T : ℝ) (D : ℕ → ℝ → σ → ℝ) :
    Prop :=
  ∀ n, ∀ x ∈ Icc u T, ∀ i, HasDerivWithinAt (fun y => D n y i) (cbRHS M ψ Pq D x i n) (Icc u T) x

lemma countBranch_iff {T : ℝ} {M : Model σ} {ψ : ℝ → σ → ℝ} {P : Counts σ} {u : ℝ}
    {D : Counts σ} : CountBranch T M ψ P u D ↔
      CBq M ψ (fun n x i => P x i n) u T (fun n x i => D x i n) :=
  ⟨fun h n x hx i => h x hx i n, fun h x hx i n => h n x hx i⟩

section CS
variable {T : ℝ} {M : Model σ} {ρ : σ → ℝ} {E : ℝ → σ → ℝ} {a : ℝ} {d : σ → ℕ}
  {ψ : ℝ → σ → ℝ} {P : Counts σ}

lemma CSet.sub (S : CSet T M ρ E a d ψ P) {u : ℝ} (hau : a ≤ u) : Icc u T ⊆ Icc 0 T :=
  Icc_subset_Icc (S.ha.1.trans hau) le_rfl

lemma CSet.Pcont (S : CSet T M ρ E a d ψ P) {u : ℝ} (hau : a ≤ u) (k : ℕ) (i : σ) :
    ContinuousOn (fun x => P x i k) (Icc u T) := fun x hx =>
  ((S.hP.2 x ⟨hau.trans hx.1, hx.2⟩ i k).continuousWithinAt).mono
    (Icc_subset_Icc hau le_rfl)

lemma branch_exists (S : CSet T M ρ E a d ψ P) {u : ℝ} (hau : a ≤ u) (huT : u ≤ T)
    (w : ℕ → σ → ℝ) :
    ∃ D : ℕ → ℝ → σ → ℝ, (∀ n, D n u = w n) ∧ CBq M ψ (fun n x i => P x i n) u T D ∧
      (∀ D', (∀ n, D' n u = w n) → CBq M ψ (fun n x i => P x i n) u T D' →
        ∀ n, ∀ x ∈ Icc u T, D' n x = D n x) ∧
      ((∀ n i, 0 ≤ w n i) → ∀ n, ∀ x ∈ Icc u T, ∀ i, 0 ≤ D n x i) ∧
      ((∀ n i, 0 ≤ w n i) → ∀ k, 0 < w 0 k → ∀ x ∈ Ioc u T, ∀ i, 0 < D 0 x i) := by
  have hsub := S.sub hau
  have hsubA : Icc u T ⊆ Icc a T := Icc_subset_Icc hau le_rfl
  have hM := S.hM
  have hl : ∀ i, ContinuousOn (fun x => M.lam x i) (Icc u T) := fun i => (hM.lam_cont i).mono hsub
  have hmu : ∀ i, ContinuousOn (fun x => M.mu x i) (Icc u T) := fun i => (hM.mu_cont i).mono hsub
  have hq : ∀ i j, i ≠ j → ContinuousOn (fun x => M.q x i j) (Icc u T) := fun i j hij =>
    (hM.q_cont i j hij).mono hsub
  have hq0 : ∀ x ∈ Icc u T, ∀ i j, i ≠ j → 0 ≤ M.q x i j := fun x hx => hM.q_nonneg x (hsub hx)
  have hps : ∀ i, ContinuousOn (fun x => ψ x i) (Icc u T) := fun i => (S.hψ.1 i).mono hsub
  have hψ0 : ∀ x ∈ Icc u T, ∀ i, 0 ≤ ψ x i := fun x hx => S.hψ.2 x (hsub hx)
  have hl0 : ∀ x ∈ Icc u T, ∀ i, 0 ≤ M.lam x i := fun x hx i => (hM.lam_pos x (hsub hx) i).le
  set c : ℝ → σ → ℝ := fun x i => M.lam x i + M.mu x i + ψ x i - 2 * M.lam x i * P x i 0
    with hcdef
  set Φ : (ℕ → ℝ → σ → ℝ) → ℕ → ℝ → σ → ℝ := fun D n x i =>
    2 * M.lam x i * ∑ k ∈ Finset.Ico 1 (n + 1), P x i k * D (n - k) x i
      + ψ x i * oneMore (fun m => D m x i) n with hΦdef
  have hcc : ∀ i, ContinuousOn (fun x => c x i) (Icc u T) := fun i =>
    (((hl i).add (hmu i)).add (hps i)).sub ((continuousOn_const.mul (hl i)).mul (S.Pcont hau 0 i))
  have H : TriHyp M.q c Φ u T := by
    refine ⟨S.ha.1.trans hau, huT, hq, hq0, hcc, ?_, ?_⟩
    · intro D D' n h x hx
      funext i
      simp only [hΦdef]
      have e : ∀ k ∈ Finset.Ico 1 (n + 1), P x i k * D (n - k) x i = P x i k * D' (n - k) x i :=
        fun k hk => by
          have := Finset.mem_Ico.1 hk
          rw [h (n - k) (by omega) x hx]
      rw [Finset.sum_congr rfl e]
      congr 2
      rcases n with _ | m
      · rfl
      · simp only [oneMore]; rw [h m (by omega) x hx]
    · intro D n h i
      simp only [hΦdef]
      refine ((continuousOn_const.mul (hl i)).mul (continuousOn_finsetSum _ fun k hk => ?_)).add
        ((hps i).mul ?_)
      · have := Finset.mem_Ico.1 hk
        exact (S.Pcont hau k i).mul (h (n - k) (by omega) i)
      · rcases n with _ | m
        · exact continuousOn_const
        · exact h m (by omega) i
  obtain ⟨Dq, hDq0, hDq, hDqu⟩ := tri_exists H w
  have hrhs : ∀ D : ℕ → ℝ → σ → ℝ, ∀ x ∈ Icc u T, ∀ i n,
      cbRHS M ψ (fun n x i => P x i n) D x i n =
        switching (M.q x) (D n x) i - c x i * D n x i + Φ D n x i := by
    intro D x hx i n
    simp only [cbRHS, hΦdef, hcdef]
    rw [join_split]
    ring
  have hCB : ∀ D : ℕ → ℝ → σ → ℝ, CBq M ψ (fun n x i => P x i n) u T D ↔
      ∀ n, LinF M.q c u T (D n) (Φ D n) := fun D =>
    ⟨fun h n x hx i => (h n x hx i).congr_deriv (hrhs D x hx i n),
     fun h n x hx i => (h n x hx i).congr_deriv (hrhs D x hx i n).symm⟩
  have hnn : (∀ n i, 0 ≤ w n i) → ∀ n, ∀ x ∈ Icc u T, ∀ i, 0 ≤ Dq n x i := by
    intro hw n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      refine linF_nonneg hq0 hcc (hDq n) (fun y hy j => ?_) (fun j => by rw [hDq0]; exact hw n j)
      simp only [hΦdef]
      refine add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hl0 y hy j))
        (Finset.sum_nonneg fun k hk => ?_)) (mul_nonneg (hψ0 y hy j) ?_)
      · have := Finset.mem_Ico.1 hk
        exact mul_nonneg (S.hPn y (hsubA hy) j k) (ih (n - k) (by omega) y hy j)
      · rcases n with _ | m
        · exact le_rfl
        · exact ih m (by omega) y hy j
  refine ⟨Dq, hDq0, (hCB Dq).2 hDq, fun D' hD'0 hD' => hDqu D' hD'0 ((hCB D').1 hD'), hnn, ?_⟩
  intro hw k hk x hx o
  have hΦ0 : ∀ y ∈ Icc u T, ∀ j, 0 ≤ Φ Dq 0 y j := fun y hy j => by
    simp only [hΦdef, zero_add, Finset.Ico_self, Finset.sum_empty, mul_zero, oneMore, zero_add]
    norm_num
  exact linF_spread hq0 hq hcc (hDq 0) hΦ0 (hnn hw 0) ⟨le_rfl, huT⟩ k (by rw [hDq0]; exact hk) o
    (Relation.ReflTransGen.mono (fun k l hkl => ⟨hkl.1, fun y hy => hkl.2 y (hsub hy)⟩) o k
      (hM.connected o k)) x hx

set_option maxHeartbeats 2000000 in
lemma branch_rates (S : CSet T M ρ E a d ψ P) {s : ℝ} (has : a ≤ s) (hsT : s ≤ T)
    {Dq : ℕ → ℝ → σ → ℝ} (hD : CBq M ψ (fun n x i => P x i n) s T Dq)
    (hnn : ∀ n, ∀ x ∈ Icc s T, ∀ i, 0 ≤ Dq n x i) {F : ℝ → σ → ℝ} (hF : Evolves T M E s F)
    (hF0 : ∀ x ∈ Icc s T, ∀ i, 0 ≤ F x i) (B0 C0 : ℝ) (N0 : ℕ)
    (h0 : ∀ N ≥ N0, ∀ i, pmom Dq N s i ≤ B0 ∧ 0 ≤ F s i - psum Dq N s i ∧
      F s i - psum Dq N s i ≤ C0 / N) :
    ∃ N1 : ℕ, 1 ≤ N1 ∧ N0 ≤ N1 ∧ ∃ B C : ℝ, ∀ N ≥ N1, ∀ x ∈ Icc s T, ∀ i,
      pmom Dq N x i ≤ B ∧ 0 ≤ F x i - psum Dq N x i ∧ F x i - psum Dq N x i ≤ C / N := by
  set Pq : ℕ → ℝ → σ → ℝ := fun n x i => P x i n with hPq
  have hsub := S.sub has
  have hsubA : Icc s T ⊆ Icc a T := Icc_subset_Icc has le_rfl
  have hM := S.hM
  have hl : ∀ i, ContinuousOn (fun x => M.lam x i) (Icc s T) := fun i => (hM.lam_cont i).mono hsub
  have hmu : ∀ i, ContinuousOn (fun x => M.mu x i) (Icc s T) := fun i => (hM.mu_cont i).mono hsub
  have hq0 : ∀ x ∈ Icc s T, ∀ i j, i ≠ j → 0 ≤ M.q x i j := fun x hx => hM.q_nonneg x (hsub hx)
  have hps : ∀ i, ContinuousOn (fun x => ψ x i) (Icc s T) := fun i => (S.hψ.1 i).mono hsub
  have hψ0 : ∀ x ∈ Icc s T, ∀ i, 0 ≤ ψ x i := fun x hx => S.hψ.2 x (hsub hx)
  have hl0 : ∀ x ∈ Icc s T, ∀ i, 0 ≤ M.lam x i := fun x hx i => (hM.lam_pos x (hsub hx) i).le
  have hEc : ∀ i, ContinuousOn (fun x => E x i) (Icc s T) := fun i => (S.hE.cont i).mono hsub
  have hFc : ∀ i, ContinuousOn (fun x => F x i) (Icc s T) := fun i x hx =>
    (hF x hx i).continuousWithinAt
  have hPn : ∀ x ∈ Icc s T, ∀ i n, 0 ≤ Pq n x i := fun x hx i n => S.hPn x (hsubA hx) i n
  have hb : ∀ x ∈ Icc s T, ∀ i, 0 ≤ E x i ∧ E x i < 1 := fun x hx => S.hb x (hsubA hx)
  have hSP : ∀ N, ∀ x ∈ Icc s T, ∀ i, psum Pq N x i ≤ E x i := fun N x hx => S.hPle N x (hsubA hx)
  have hSPc : ∀ N i, ContinuousOn (fun x => psum Pq N x i) (Icc s T) := fun N i =>
    continuousOn_finsetSum _ fun n _ => S.Pcont has n i
  obtain ⟨BP, CP, NP, hNP, hPr⟩ := S.rate
  have hSd : ∀ N, ∀ x ∈ Icc s T, ∀ i, HasDerivWithinAt (fun y => psum Dq N y i)
      (∑ n ∈ Finset.range (N + 1), cbRHS M ψ Pq Dq x i n) (Icc s T) x := fun N x hx i =>
    HasDerivWithinAt.fun_sum (fun n _ => hD n x hx i)
  have hMd : ∀ N, ∀ x ∈ Icc s T, ∀ i, HasDerivWithinAt (fun y => pmom Dq N y i)
      (∑ n ∈ Finset.range (N + 1), (n : ℝ) * cbRHS M ψ Pq Dq x i n) (Icc s T) x :=
    fun N x hx i => HasDerivWithinAt.fun_sum (fun n _ => (hD n x hx i).const_mul (n : ℝ))
  have hSc : ∀ N i, ContinuousOn (fun x => psum Dq N x i) (Icc s T) := fun N i x hx =>
    (hSd N x hx i).continuousWithinAt
  have hR : ∀ N, LinF M.q (fun x i => M.lam x i + M.mu x i - 2 * M.lam x i * psum Pq N x i)
      s T (fun x i => F x i - psum Dq N x i)
      (fun x i => 2 * M.lam x i * ((E x i - psum Pq N x i) * F x i +
        (psum Pq N x i * psum Dq N x i - ∑ n ∈ Finset.range (N + 1),
          joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n)) + ψ x i * Dq N x i) := by
    intro N x hx i
    refine ((hF x hx i).sub (hSd N x hx i)).congr_deriv ?_
    beta_reduce
    rw [sum_cbRHS, switching_sub]
    ring
  have hMo : ∀ N, LinF M.q (fun x i => M.lam x i + M.mu x i - 2 * M.lam x i * E x i) s T
      (pmom Dq N)
      (fun x i => 2 * M.lam x i * (∑ n ∈ Finset.range (N + 1), (n : ℝ) *
        joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n - E x i * pmom Dq N x i)
        + ψ x i * (psum Dq N x i - (N + 1) * Dq N x i)) := by
    intro N x hx i
    refine (hMd N x hx i).congr_deriv ?_
    rw [sum_n_cbRHS]
    ring
  have hRc : ∀ N i, ContinuousOn (fun x => M.lam x i + M.mu x i - 2 * M.lam x i * psum Pq N x i)
      (Icc s T) := fun N i => ((hl i).add (hmu i)).sub ((continuousOn_const.mul (hl i)).mul
        (hSPc N i))
  have hR0 : ∀ N ≥ N0, ∀ x ∈ Icc s T, ∀ i, 0 ≤ F x i - psum Dq N x i := by
    intro N hN
    refine linF_nonneg hq0 (hRc N) (hR N) (fun x hx i => ?_) (fun i => (h0 N hN i).2.1)
    have g := (gap2_psum Pq Dq N x i (hPn x hx i) (fun n => hnn n x hx i)).1
    have e := sub_nonneg.2 (hSP N x hx i)
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (hl0 x hx i))
      (add_nonneg (mul_nonneg e (hF0 x hx i)) g)) (mul_nonneg (hψ0 x hx i) (hnn N x hx i))
  obtain ⟨Kl, hKl0, hKl⟩ := bdd_on (fun x i => M.lam x i) hl
  obtain ⟨Km, hKm0, hKm⟩ := bdd_on (fun x i => M.mu x i) hmu
  obtain ⟨Kp, hKp0, hKp⟩ := bdd_on (fun x i => ψ x i) hps
  obtain ⟨KF, hKF0, hKF⟩ := bdd_on F hFc
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 3 * Kl + Km + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |B0| + 2 * Kl * |BP| * KF + Kp * KF + 1 := ⟨_, rfl⟩
  have hLpos : 0 ≤ L := by rw [hL]; positivity
  have hApos : 0 < A := by rw [hA]; positivity
  have hexp1 : ∀ x ∈ Icc s T, 1 ≤ Real.exp (L * (x - s)) := fun x hx =>
    Real.one_le_exp (mul_nonneg hLpos (by linarith [hx.1]))
  have hexpT : ∀ x ∈ Icc s T, Real.exp (L * (x - s)) ≤ Real.exp (L * (T - s)) := fun x hx =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hLpos)
  have hN1 : 1 ≤ max N0 NP := le_max_of_le_right hNP
  have hMob : ∀ N ≥ max N0 NP, ∀ x ∈ Icc s T, ∀ i, pmom Dq N x i ≤ A * Real.exp (L * (x - s)) := by
    intro N hN
    have hN0 : N0 ≤ N := le_of_max_le_left hN
    have hNP' : NP ≤ N := le_of_max_le_right hN
    refine linF_cmp hq0 (fun i => ((hl i).add (hmu i)).sub ((continuousOn_const.mul
      (hl i)).mul (hEc i))) (linF_exp A L) (hMo N) (fun x hx i => ?_) (fun i => ?_)
    · have h1 := njoin2_psum Pq Dq N x i (hPn x hx i) (fun n => hnn n x hx i)
      have hR0' := hR0 N hN0 x hx i
      have hMD : 0 ≤ pmom Dq N x i :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hnn n x hx i)
      have hSD : 0 ≤ psum Dq N x i := Finset.sum_nonneg fun n _ => hnn n x hx i
      have hMP : 0 ≤ pmom Pq N x i :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hPn x hx i n)
      have hMPb := (hPr N hNP' x (hsubA hx) i).1
      have hSPE := hSP N x hx i
      have hlam := hl0 x hx i
      have hpsi := hψ0 x hx i
      have hDN := hnn N x hx i
      have hEb := hb x hx i
      have hlK := abs_lt.1 (hKl x hx i)
      have hmK := abs_lt.1 (hKm x hx i)
      have hpK := abs_lt.1 (hKp x hx i)
      have hFK := abs_lt.1 (hKF x hx i)
      have hY := hexp1 x hx
      have hSDF : psum Dq N x i ≤ KF := by linarith
      have e0 : pmom Pq N x i * psum Dq N x i ≤ |BP| * KF :=
        mul_le_mul (hMPb.trans (le_abs_self _)) hSDF hSD (abs_nonneg _)
      have e1 : 2 * M.lam x i * (∑ n ∈ Finset.range (N + 1), (n : ℝ) *
          joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n - E x i * pmom Dq N x i) ≤
          2 * Kl * |BP| * KF := by
        have t : ∑ n ∈ Finset.range (N + 1), (n : ℝ) *
            joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n - E x i * pmom Dq N x i ≤
            |BP| * KF := by nlinarith
        have t' : 0 ≤ |BP| * KF := by positivity
        nlinarith
      have e2 : ψ x i * (psum Dq N x i - (N + 1) * Dq N x i) ≤ Kp * KF := by
        have hND : 0 ≤ ((N : ℝ) + 1) * Dq N x i := by positivity
        calc ψ x i * (psum Dq N x i - (N + 1) * Dq N x i) ≤ ψ x i * KF :=
              mul_le_mul_of_nonneg_left (by linarith) hpsi
          _ ≤ Kp * KF := mul_le_mul_of_nonneg_right hpK.2.le hKF0.le
      have e3 : 1 ≤ L + (M.lam x i + M.mu x i - 2 * M.lam x i * E x i) := by
        have := mul_le_mul_of_nonneg_left hEb.2.le hlam
        rw [hL]; nlinarith
      calc _ ≤ 2 * Kl * |BP| * KF + Kp * KF := add_le_add e1 e2
        _ ≤ A := by rw [hA]; linarith [abs_nonneg B0]
        _ ≤ A * Real.exp (L * (x - s)) := le_mul_of_one_le_right hApos.le hY
        _ ≤ _ := le_mul_of_one_le_left (by positivity) e3
    · show pmom Dq N s i ≤ A * Real.exp (L * (s - s))
      rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      calc pmom Dq N s i ≤ B0 := (h0 N hN0 i).1
        _ ≤ |B0| := le_abs_self _
        _ ≤ A := by
          rw [hA]
          have : 0 ≤ 2 * Kl * |BP| * KF := by positivity
          have : 0 ≤ Kp * KF := by positivity
          linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = A * Real.exp (L * (T - s)) := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C : ℝ, C = 2 * Kl * (|CP| * KF + |BP| * KF + B) + Kp * B := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hRb : ∀ N ≥ max N0 NP, ∀ x ∈ Icc s T, ∀ i,
      F x i - psum Dq N x i ≤ (|C0| + C1) / N * Real.exp (L * (x - s)) := by
    intro N hN
    have hN0 : N0 ≤ N := le_of_max_le_left hN
    have hNP' : NP ≤ N := le_of_max_le_right hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    refine linF_cmp hq0 (hRc N) (linF_exp ((|C0| + C1) / N) L) (hR N) (fun x hx i => ?_)
      (fun i => ?_)
    · have hg := gap2_psum Pq Dq N x i (hPn x hx i) (fun n => hnn n x hx i)
      have hlast := last_le_pmom Dq N x i (fun n => hnn n x hx i)
      have hMb : pmom Dq N x i ≤ B := by
        rw [hB]; exact (hMob N hN x hx i).trans (mul_le_mul_of_nonneg_left (hexpT x hx) hApos.le)
      have hMD : 0 ≤ pmom Dq N x i :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hnn n x hx i)
      have hSD : 0 ≤ psum Dq N x i := Finset.sum_nonneg fun n _ => hnn n x hx i
      have hSP0 : 0 ≤ psum Pq N x i := Finset.sum_nonneg fun n _ => hPn x hx i n
      have hMP : 0 ≤ pmom Pq N x i :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hPn x hx i n)
      have hMPb := (hPr N hNP' x (hsubA hx) i).1
      have hEP := (hPr N hNP' x (hsubA hx) i).2
      have hSPE := hSP N x hx i
      have hEb := hb x hx i
      have hFK := abs_lt.1 (hKF x hx i)
      have hF0' := hF0 x hx i
      have hSDF : psum Dq N x i ≤ KF := by linarith [hR0 N hN0 x hx i]
      have hlK := abs_lt.1 (hKl x hx i)
      have hmK := abs_lt.1 (hKm x hx i)
      have hpK := abs_lt.1 (hKp x hx i)
      have hlam := hl0 x hx i
      have u1 : (E x i - psum Pq N x i) * F x i ≤ |CP| * KF / N := by
        have : E x i - psum Pq N x i ≤ |CP| / N :=
          hEP.trans (div_le_div_of_nonneg_right (le_abs_self _) hNpos.le)
        calc (E x i - psum Pq N x i) * F x i ≤ |CP| / N * KF :=
              mul_le_mul this hFK.2.le hF0' (by positivity)
          _ = |CP| * KF / N := by ring
      have u2 : psum Pq N x i * psum Dq N x i - ∑ n ∈ Finset.range (N + 1),
          joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n ≤ (|BP| * KF + B) / N := by
        calc _ ≤ (pmom Pq N x i * psum Dq N x i + psum Pq N x i * pmom Dq N x i) / (N + 1) := hg.2
          _ ≤ (|BP| * KF + B) / N := by
            apply div_le_div₀ (by positivity) ?_ hNpos (by linarith)
            have e0 : pmom Pq N x i * psum Dq N x i ≤ |BP| * KF :=
              mul_le_mul (hMPb.trans (le_abs_self _)) hSDF hSD (abs_nonneg _)
            have e1 : psum Pq N x i * pmom Dq N x i ≤ B := by
              calc psum Pq N x i * pmom Dq N x i ≤ 1 * B :=
                    mul_le_mul (by linarith) hMb hMD zero_le_one
                _ = B := one_mul B
            linarith
      have t1 : 2 * M.lam x i * ((E x i - psum Pq N x i) * F x i +
          (psum Pq N x i * psum Dq N x i - ∑ n ∈ Finset.range (N + 1),
            joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n)) ≤
          2 * Kl * ((|CP| * KF + (|BP| * KF + B)) / N) := by
        have hin : (E x i - psum Pq N x i) * F x i +
            (psum Pq N x i * psum Dq N x i - ∑ n ∈ Finset.range (N + 1),
              joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n) ≤
            (|CP| * KF + (|BP| * KF + B)) / N := by
          rw [add_div]; exact add_le_add u1 u2
        have hin0 : 0 ≤ (E x i - psum Pq N x i) * F x i +
            (psum Pq N x i * psum Dq N x i - ∑ n ∈ Finset.range (N + 1),
              joinCounts (fun m => Pq m x i) (fun m => Dq m x i) n) :=
          add_nonneg (mul_nonneg (by linarith) hF0') hg.1
        exact mul_le_mul (by linarith) hin hin0 (by positivity)
      have t2 : ψ x i * Dq N x i ≤ Kp * (B / N) := by
        have : Dq N x i ≤ B / N := by
          rw [le_div_iff₀ hNpos]; linarith [mul_comm (N : ℝ) (Dq N x i)]
        exact mul_le_mul hpK.2.le this (hnn N x hx i) hKp0.le
      have e3 : 1 ≤ L + (M.lam x i + M.mu x i - 2 * M.lam x i * psum Pq N x i) := by
        have := mul_le_mul_of_nonneg_left (show psum Pq N x i ≤ 1 by linarith) hlam
        rw [hL]; nlinarith
      have hZ : (|C0| + C1) / N ≤ (|C0| + C1) / N * Real.exp (L * (x - s)) :=
        le_mul_of_one_le_right (by positivity) (hexp1 x hx)
      calc _ ≤ 2 * Kl * ((|CP| * KF + (|BP| * KF + B)) / N) + Kp * (B / N) := add_le_add t1 t2
        _ = C1 / N := by rw [hC1]; ring
        _ ≤ (|C0| + C1) / N := div_le_div_of_nonneg_right (by linarith [abs_nonneg C0]) hNpos.le
        _ ≤ (|C0| + C1) / N * Real.exp (L * (x - s)) := hZ
        _ ≤ _ := le_mul_of_one_le_left (by positivity) e3
    · show F s i - psum Dq N s i ≤ (|C0| + C1) / N * Real.exp (L * (s - s))
      rw [sub_self, mul_zero, Real.exp_zero, mul_one]
      calc F s i - psum Dq N s i ≤ C0 / N := (h0 N hN0 i).2.2
        _ ≤ (|C0| + C1) / N := div_le_div_of_nonneg_right (by linarith [le_abs_self C0])
            hNpos.le
  refine ⟨max N0 NP, hN1, le_max_left _ _, B, (|C0| + C1) * Real.exp (L * (T - s)),
    fun N hN x hx i => ⟨?_, hR0 N (le_of_max_le_left hN) x hx i, ?_⟩⟩
  · rw [hB]; exact (hMob N hN x hx i).trans (mul_le_mul_of_nonneg_left (hexpT x hx) hApos.le)
  · have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hc0 : (0 : ℝ) ≤ (|C0| + C1) / (N : ℝ) := div_nonneg (by positivity) hNpos.le
    have h1 := hRb N hN x hx i
    have h2 : (|C0| + C1) / (N : ℝ) * Real.exp (L * (x - s)) ≤
        (|C0| + C1) / (N : ℝ) * Real.exp (L * (T - s)) :=
      mul_le_mul_of_nonneg_left (hexpT x hx) hc0
    have h3 : (|C0| + C1) / (N : ℝ) * Real.exp (L * (T - s)) =
        (|C0| + C1) * Real.exp (L * (T - s)) / (N : ℝ) := div_mul_eq_mul_div _ _ _
    linarith

lemma branch_package (S : CSet T M ρ E a d ψ P) {s : ℝ} (has : a ≤ s) (hsT : s ≤ T)
    (w : ℕ → σ → ℝ) (hw : ∀ n i, 0 ≤ w n i) (k : σ) (hk : 0 < w 0 k) {F : ℝ → σ → ℝ}
    (hF : Evolves T M E s F) (hF0 : ∀ x ∈ Icc s T, ∀ i, 0 ≤ F x i) (B0 C0 : ℝ) (N0 : ℕ)
    (h0 : ∀ N ≥ N0, ∀ i, ∑ n ∈ Finset.range (N + 1), (n : ℝ) * w n i ≤ B0 ∧
      0 ≤ F s i - ∑ n ∈ Finset.range (N + 1), w n i ∧
      F s i - ∑ n ∈ Finset.range (N + 1), w n i ≤ C0 / N) :
    ∃ D : Counts σ, (∀ i n, D s i n = w n i) ∧ CountBranch T M ψ P s D ∧
      (∀ D' : Counts σ, (∀ i n, D' s i n = w n i) → CountBranch T M ψ P s D' →
        ∀ x ∈ Icc s T, D' x = D x) ∧
      (∀ x ∈ Icc s T, ∀ i n, 0 ≤ D x i n) ∧ (∀ x ∈ Ioc s T, ∀ i, 0 < D x i 0) ∧
      ∃ N1 : ℕ, 1 ≤ N1 ∧ ∃ B C : ℝ, ∀ N ≥ N1, ∀ x ∈ Icc s T, ∀ i,
        pmom (fun n x i => D x i n) N x i ≤ B ∧ 0 ≤ F x i - psum (fun n x i => D x i n) N x i ∧
        F x i - psum (fun n x i => D x i n) N x i ≤ C / N := by
  obtain ⟨Dq, hD0, hD, hU, hN, hPos⟩ := branch_exists S has hsT w
  have hnn := hN hw
  have h0' : ∀ N ≥ N0, ∀ i, pmom Dq N s i ≤ B0 ∧ 0 ≤ F s i - psum Dq N s i ∧
      F s i - psum Dq N s i ≤ C0 / N := by
    intro N hN i
    simp only [pmom, psum, hD0]
    exact h0 N hN i
  obtain ⟨N1, hN1, -, B, C, hr⟩ := branch_rates S has hsT hD hnn hF hF0 B0 C0 N0 h0'
  refine ⟨fun x i n => Dq n x i, fun i n => by simp only [hD0], countBranch_iff.2 hD,
    fun D' h0' hb' x hx => ?_, fun x hx i n => hnn n x hx i, fun x hx i => hPos hw k hk x hx i,
    N1, hN1, B, C, hr⟩
  funext i
  have := hU (fun n x i => D' x i n) (fun n => funext fun i => h0' i n) (countBranch_iff.1 hb')
  exact funext fun n => congrFun (this n x hx) i

/-- Some state occurring at a tip. -/
def treeState : LostLineages.Tree σ → σ
  | .tip j => j
  | .node _ l _ => treeState l

lemma like_facts (S : CSet T M ρ E a d ψ P) {t : LostLineages.Tree σ} (ht : t.Dated)
    (hage : t.age < T) {F : ℝ → σ → ℝ} (hF : SampleLike T M ρ E t F) :
    (∀ x ∈ Icc t.age T, ∀ i, 0 ≤ F x i) ∧ ∀ s ∈ Icc t.age T, ∃ k, 0 < F s k := by
  obtain ⟨F₀, -, hn, hp, hu⟩ := sample_like_exists S.hT M S.hM ρ S.hρ E S.hE t ht hage
  refine ⟨fun x hx i => by rw [hu F hF x hx]; exact hn x hx i, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h
    cases t with
    | tip j => exact ⟨j, by show 0 < F 0 j; rw [hF.1 j]; simp [(S.hρ j).1]⟩
    | node x l r =>
      obtain ⟨⟨L, R, hL, hR, hx⟩, -⟩ := hF
      obtain ⟨L₀, -, -, hpL, huL⟩ := sample_like_exists S.hT M S.hM ρ S.hρ E S.hE l ht.2.2.1
        (ht.1.trans hage)
      obtain ⟨R₀, -, -, hpR, huR⟩ := sample_like_exists S.hT M S.hM ρ S.hρ E S.hE r ht.2.2.2
        (ht.2.1.trans hage)
      refine ⟨treeState l, ?_⟩
      show 0 < F x (treeState l)
      have hxT : x ≤ T := hage.le
      rw [hx, huL L hL x ⟨ht.1.le, hxT⟩, huR R hR x ⟨ht.2.1.le, hxT⟩]
      exact mul_pos (mul_pos (S.hM.lam_pos x ⟨Tree.age_nonneg _ ht, hxT⟩ _)
        (hpL x ⟨ht.1, hxT⟩ _)) (hpR x ⟨ht.2.1, hxT⟩ _)
  · exact ⟨treeState t, by rw [hu F hF s hs]; exact hp s ⟨h, hs.2⟩ _⟩

lemma like_evolves {t : LostLineages.Tree σ} {F : ℝ → σ → ℝ} (hF : SampleLike T M ρ E t F) :
    Evolves T M E t.age F := by
  cases t with
  | tip j => exact hF.2
  | node x l r => exact hF.2

lemma evolves_mono {s s' : ℝ} {F : ℝ → σ → ℝ} (hss : s ≤ s') (hF : Evolves T M E s F) :
    Evolves T M E s' F := fun x hx i =>
  (hF x ⟨hss.trans hx.1, hx.2⟩ i).mono (Icc_subset_Icc hss le_rfl)

lemma start_case (S : CSet T M ρ E a d ψ P) {t : LostLineages.Tree σ} (ht : t.Dated)
    (hage : t.age < T) (hta : t.age ≤ a) {F : ℝ → σ → ℝ} (hF : SampleLike T M ρ E t F) :
    ∃ D : Counts σ, (CountStart T M ρ E a t D ∧ CountBranch T M ψ P a D) ∧
      (∀ x ∈ Icc a T, ∀ i n, 0 ≤ D x i n) ∧ (∀ x ∈ Ioc a T, ∀ i, 0 < D x i 0) ∧
      (∀ D', (CountStart T M ρ E a t D' ∧ CountBranch T M ψ P a D') →
        ∀ x ∈ Icc a T, D' x = D x) ∧
      ∃ N1 : ℕ, 1 ≤ N1 ∧ ∃ B C : ℝ, ∀ N ≥ N1, ∀ x ∈ Icc a T, ∀ i,
        pmom (fun n x i => D x i n) N x i ≤ B ∧ 0 ≤ F x i - psum (fun n x i => D x i n) N x i ∧
        F x i - psum (fun n x i => D x i n) N x i ≤ C / N := by
  have haT : a ≤ T := S.ha.2.le
  obtain ⟨hF0, hFp⟩ := like_facts S ht hage hF
  obtain ⟨k, hk⟩ := hFp a ⟨hta, haT⟩
  have hFa : ∀ x ∈ Icc a T, ∀ i, 0 ≤ F x i := fun x hx => hF0 x ⟨hta.trans hx.1, hx.2⟩
  have h0 : ∀ N ≥ 0, ∀ i,
      ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (fun n i => if n = 0 then F a i else 0) n i ≤ 0 ∧
      0 ≤ F a i - ∑ n ∈ Finset.range (N + 1), (fun n i => if n = 0 then F a i else 0) n i ∧
      F a i - ∑ n ∈ Finset.range (N + 1), (fun n i => if n = 0 then F a i else 0) n i ≤
        0 / N := by
    intro N _ i
    have e1 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if n = 0 then F a i else 0) = 0 :=
      Finset.sum_eq_zero fun n _ => by split_ifs with h <;> simp [h]
    have e2 : ∑ n ∈ Finset.range (N + 1), (if n = 0 then F a i else 0) = F a i := by
      rw [Finset.sum_ite_eq']; simp
    simp only [e1, e2, sub_self, zero_div, le_refl, and_self]
  obtain ⟨D, hD0, hDb, hDu, hDn, hDp, N1, hN1, B, C, hr⟩ := branch_package S le_rfl haT
    (fun n i => if n = 0 then F a i else 0)
    (fun n i => by split_ifs; exacts [hFa a ⟨le_rfl, haT⟩ i, le_rfl]) k
    (by simpa using hk) (evolves_mono hta (like_evolves hF)) hFa 0 0 0 h0
  refine ⟨D, ⟨⟨F, hF, fun i n => hD0 i n⟩, hDb⟩, hDn, hDp,
    fun D' ⟨⟨F', hF', h0'⟩, hb'⟩ => hDu D' (fun i n => ?_) hb', N1, hN1, B, C, hr⟩
  obtain ⟨F₀, -, -, -, hu⟩ := sample_like_exists S.hT M S.hM ρ S.hρ E S.hE t ht hage
  rw [h0' i n, hu F' hF' a ⟨hta, haT⟩, hu F hF a ⟨hta, haT⟩]

lemma countLike_node {x : ℝ} {l r : LostLineages.Tree σ} {D : Counts σ} :
    CountLike T M ρ E a ψ P (.node x l r) D ↔
      (if x ≤ a then CountStart T M ρ E a (.node x l r) D
       else ∃ L R, CountLike T M ρ E a ψ P l L ∧ CountLike T M ρ E a ψ P r R ∧
         ∀ i n, D x i n = M.lam x i * joinCounts (L x i) (R x i) n) ∧
      CountBranch T M ψ P (max a x) D := Iff.rfl

theorem count_like_core (S : CSet T M ρ E a d ψ P) (t : LostLineages.Tree σ) :
    ∀ F : ℝ → σ → ℝ, t.Dated → t.age < T → SampleLike T M ρ E t F →
    ∃ D, CountLike T M ρ E a ψ P t D ∧
      (∀ x ∈ Icc (max a t.age) T, ∀ i n, 0 ≤ D x i n) ∧
      (∀ x ∈ Ioc (max a t.age) T, ∀ i, 0 < D x i 0) ∧
      (∀ D', CountLike T M ρ E a ψ P t D' → ∀ x ∈ Icc (max a t.age) T, D' x = D x) ∧
      ∃ N1 : ℕ, 1 ≤ N1 ∧ ∃ B C : ℝ, ∀ N ≥ N1, ∀ x ∈ Icc (max a t.age) T, ∀ i,
        pmom (fun n x i => D x i n) N x i ≤ B ∧ 0 ≤ F x i - psum (fun n x i => D x i n) N x i ∧
        F x i - psum (fun n x i => D x i n) N x i ≤ C / N := by
  have ha0 : 0 ≤ a := S.ha.1
  induction t with
  | tip j =>
    intro F ht hage hF
    have hm : max a (LostLineages.Tree.tip j : LostLineages.Tree σ).age = a := max_eq_left ha0
    rw [hm]
    exact start_case S ht hage ha0 hF
  | node x l r ihl ihr =>
    intro F ht hage hF
    have hx : x < T := hage
    by_cases hxa : x ≤ a
    · have key : ∀ D, CountLike T M ρ E a ψ P (.node x l r) D ↔
          CountStart T M ρ E a (.node x l r) D ∧ CountBranch T M ψ P a D := fun D => by
        rw [countLike_node, if_pos hxa, max_eq_left hxa]
      have hm : max a (LostLineages.Tree.node x l r).age = a := max_eq_left hxa
      rw [hm]
      obtain ⟨D, hD, h1, h2, h3, h4⟩ := start_case S ht hage hxa hF
      exact ⟨D, (key D).2 hD, h1, h2, fun D' hD' => h3 D' ((key D').1 hD'), h4⟩
    · have hax : a < x := not_le.1 hxa
      have key : ∀ D, CountLike T M ρ E a ψ P (.node x l r) D ↔
          (∃ L R, CountLike T M ρ E a ψ P l L ∧ CountLike T M ρ E a ψ P r R ∧
            ∀ i n, D x i n = M.lam x i * joinCounts (L x i) (R x i) n) ∧
          CountBranch T M ψ P x D := fun D => by
        rw [countLike_node, if_neg hxa, max_eq_right hax.le]
      have hm : max a (LostLineages.Tree.node x l r).age = x := max_eq_right hax.le
      rw [hm]
      have hF' := hF
      obtain ⟨⟨FL, FR, hFL, hFR, hFx⟩, hev⟩ := hF'
      obtain ⟨L, hL, hLn, hLp, hLu, NL, hNL, BL, CL, hLr⟩ := ihl FL ht.2.2.1 (ht.1.trans hx) hFL
      obtain ⟨R, hR, hRn, hRp, hRu, NR, hNR, BR, CR, hRr⟩ :=
        ihr FR ht.2.2.2 (ht.2.1.trans hx) hFR
      have hxl : x ∈ Icc (max a l.age) T := ⟨max_le hax.le ht.1.le, hx.le⟩
      have hxl' : x ∈ Ioc (max a l.age) T := ⟨max_lt hax ht.1, hx.le⟩
      have hxr : x ∈ Icc (max a r.age) T := ⟨max_le hax.le ht.2.1.le, hx.le⟩
      have hxr' : x ∈ Ioc (max a r.age) T := ⟨max_lt hax ht.2.1, hx.le⟩
      have hx0 : x ∈ Icc 0 T := ⟨ha0.trans hax.le, hx.le⟩
      have hlam : ∀ i, 0 < M.lam x i := fun i => S.hM.lam_pos x hx0 i
      have hFLx : ∀ i, 0 ≤ FL x i := fun i =>
        (like_facts S ht.2.2.1 (ht.1.trans hx) hFL).1 x ⟨ht.1.le, hx.le⟩ i
      have hFRx : ∀ i, 0 ≤ FR x i := fun i =>
        (like_facts S ht.2.2.2 (ht.2.1.trans hx) hFR).1 x ⟨ht.2.1.le, hx.le⟩ i
      have hF0 : ∀ y ∈ Icc x T, ∀ i, 0 ≤ F y i := fun y hy => (like_facts S ht hage hF).1 y hy
      have hw0 : ∀ n i, 0 ≤ M.lam x i * joinCounts (L x i) (R x i) n := fun n i =>
        mul_nonneg (hlam i).le (Finset.sum_nonneg fun k _ =>
          mul_nonneg (hLn x hxl i k) (hRn x hxr i _))
      have hk : 0 < M.lam x (treeState l) *
          joinCounts (L x (treeState l)) (R x (treeState l)) 0 := by
        simp only [joinCounts, zero_add, Finset.sum_range_one, Nat.sub_self]
        exact mul_pos (hlam _) (mul_pos (hLp x hxl' _) (hRp x hxr' _))
      obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = ∑ i, M.lam x i * (|BL| * FR x i + FL x i * |BR|) :=
        ⟨_, rfl⟩
      obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ,
          C0 = ∑ i, M.lam x i * ((|CL| + |BL|) * FR x i + FL x i * (|CR| + |BR|)) := ⟨_, rfl⟩
      have h0 : ∀ N ≥ max NL NR, ∀ i,
          ∑ n ∈ Finset.range (N + 1), (n : ℝ) *
            (fun n i => M.lam x i * joinCounts (L x i) (R x i) n) n i ≤ B0 ∧
          0 ≤ F x i - ∑ n ∈ Finset.range (N + 1),
            (fun n i => M.lam x i * joinCounts (L x i) (R x i) n) n i ∧
          F x i - ∑ n ∈ Finset.range (N + 1),
            (fun n i => M.lam x i * joinCounts (L x i) (R x i) n) n i ≤ C0 / N := by
        intro N hN i
        have hNL' : NL ≤ N := le_of_max_le_left hN
        have hNR' : NR ≤ N := le_of_max_le_right hN
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        obtain ⟨hl1, hl2, hl3⟩ := hLr N hNL' x hxl i
        obtain ⟨hr1, hr2, hr3⟩ := hRr N hNR' x hxr i
        simp only [pmom, psum] at hl1 hl2 hl3 hr1 hr2 hr3
        obtain ⟨g1, g2⟩ := gap2 (L x i) (R x i) (hLn x hxl i) (hRn x hxr i) N
        have nj := njoin2 (L x i) (R x i) (hLn x hxl i) (hRn x hxr i) N
        have hSp0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), L x i n :=
          Finset.sum_nonneg fun n _ => hLn x hxl i n
        have hSq0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), R x i n :=
          Finset.sum_nonneg fun n _ => hRn x hxr i n
        have hMq0 : 0 ≤ ∑ n ∈ Finset.range (N + 1), (n : ℝ) * R x i n :=
          Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hRn x hxr i n)
        have e1 : ∑ n ∈ Finset.range (N + 1), (n : ℝ) *
            (fun n i => M.lam x i * joinCounts (L x i) (R x i) n) n i =
            M.lam x i * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts (L x i) (R x i) n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        have e2 : ∑ n ∈ Finset.range (N + 1),
            (fun n i => M.lam x i * joinCounts (L x i) (R x i) n) n i =
            M.lam x i * ∑ n ∈ Finset.range (N + 1), joinCounts (L x i) (R x i) n :=
          (Finset.mul_sum _ _ _).symm
        rw [e1, e2, hFx i]
        generalize ∑ n ∈ Finset.range (N + 1), L x i n = Sp at *
        generalize ∑ n ∈ Finset.range (N + 1), R x i n = Sq at *
        generalize ∑ n ∈ Finset.range (N + 1), (n : ℝ) * L x i n = Mp at *
        generalize ∑ n ∈ Finset.range (N + 1), (n : ℝ) * R x i n = Mq at *
        generalize ∑ n ∈ Finset.range (N + 1), joinCounts (L x i) (R x i) n = J at *
        generalize ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts (L x i) (R x i) n = NJ at *
        have hFL := hFLx i
        have hFR := hFRx i
        have hMS : Mp * Sq + Sp * Mq ≤ |BL| * FR x i + FL x i * |BR| :=
          add_le_add (mul_le_mul (hl1.trans (le_abs_self _)) (by linarith) hSq0 (abs_nonneg _))
            (mul_le_mul (by linarith) (hr1.trans (le_abs_self _)) hMq0 hFL)
        have hC1 : FL x i * FR x i - J ≤
            ((|CL| + |BL|) * FR x i + FL x i * (|CR| + |BR|)) / N := by
          have a1 : FL x i * FR x i - Sp * Sq = (FL x i - Sp) * FR x i + Sp * (FR x i - Sq) := by
            ring
          have a2 : (FL x i - Sp) * FR x i ≤ |CL| / N * FR x i :=
            mul_le_mul_of_nonneg_right
              (hl3.trans (div_le_div_of_nonneg_right (le_abs_self _) hNpos.le)) hFR
          have a3 : Sp * (FR x i - Sq) ≤ FL x i * (|CR| / N) :=
            mul_le_mul (by linarith)
              (hr3.trans (div_le_div_of_nonneg_right (le_abs_self _) hNpos.le)) hr2 hFL
          have a4 : Sp * Sq - J ≤ (|BL| * FR x i + FL x i * |BR|) / N :=
            g2.trans (div_le_div₀ (by positivity) hMS hNpos (by linarith))
          have a5 : |CL| / N * FR x i + FL x i * (|CR| / N) +
              (|BL| * FR x i + FL x i * |BR|) / N =
              ((|CL| + |BL|) * FR x i + FL x i * (|CR| + |BR|)) / N := by ring
          linarith
        have hJ0 : 0 ≤ FL x i * FR x i - J := by
          have := mul_le_mul (show Sp ≤ FL x i by linarith) (show Sq ≤ FR x i by linarith)
            hSq0 hFL
          linarith
        have e3 : M.lam x i * FL x i * FR x i - M.lam x i * J =
            M.lam x i * (FL x i * FR x i - J) := by ring
        rw [e3]
        refine ⟨?_, mul_nonneg (hlam i).le hJ0, ?_⟩
        · calc M.lam x i * NJ ≤ M.lam x i * (|BL| * FR x i + FL x i * |BR|) :=
                mul_le_mul_of_nonneg_left (nj.trans hMS) (hlam i).le
            _ ≤ B0 := by
              rw [hB0]
              exact Finset.single_le_sum
                (f := fun i => M.lam x i * (|BL| * FR x i + FL x i * |BR|))
                (fun j _ => mul_nonneg (hlam j).le (add_nonneg
                  (mul_nonneg (abs_nonneg _) (hFRx j)) (mul_nonneg (hFLx j) (abs_nonneg _))))
                (Finset.mem_univ i)
        · calc M.lam x i * (FL x i * FR x i - J) ≤
                M.lam x i * (((|CL| + |BL|) * FR x i + FL x i * (|CR| + |BR|)) / N) :=
                mul_le_mul_of_nonneg_left hC1 (hlam i).le
            _ = (M.lam x i * ((|CL| + |BL|) * FR x i + FL x i * (|CR| + |BR|))) / N := by ring
            _ ≤ C0 / N := by
              rw [hC0]
              refine div_le_div_of_nonneg_right (Finset.single_le_sum
                (f := fun i => M.lam x i * ((|CL| + |BL|) * FR x i + FL x i * (|CR| + |BR|)))
                (fun j _ => mul_nonneg (hlam j).le (add_nonneg
                  (mul_nonneg (by positivity) (hFRx j)) (mul_nonneg (hFLx j) (by positivity))))
                (Finset.mem_univ i)) hNpos.le
      obtain ⟨D, hD0, hDb, hDu, hDn, hDp, N1, hN1, B, C, hr⟩ := branch_package S hax.le hx.le
        (fun n i => M.lam x i * joinCounts (L x i) (R x i) n) hw0 (treeState l) hk hev hF0
        B0 C0 (max NL NR) h0
      refine ⟨D, (key D).2 ⟨⟨L, R, hL, hR, hD0⟩, hDb⟩, hDn, hDp, fun D' hD' => ?_, N1, hN1,
        B, C, hr⟩
      obtain ⟨⟨L', R', hL', hR', h'⟩, hb'⟩ := (key D').1 hD'
      exact hDu D' (fun i n => by rw [h' i n, hLu L' hL' x hxl, hRu R' hR' x hxr]) hb'

end CS

/-- E. Count densities exist uniquely, sum to the ordinary density and give positive
zero-count density strictly above the start of the visible branch. -/
theorem count_like_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (a : ℝ) (ha : a ∈ Ico 0 T) (d : σ → ℕ) (ψ : ℝ → σ → ℝ) (hψ : MarkRate T ψ)
    (P : Counts σ) (hP : CountEmpty T M E a d ψ P)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (F : ℝ → σ → ℝ) (hF : SampleLike T M ρ E t F) :
    ∃ D, CountLike T M ρ E a ψ P t D ∧
      (∀ x ∈ Icc (max a t.age) T, ∀ i, (∀ n, 0 ≤ D x i n) ∧ HasSum (D x i) (F x i)) ∧
      (∀ x ∈ Ioc (max a t.age) T, ∀ i, 0 < D x i 0) ∧
      ∀ D', CountLike T M ρ E a ψ P t D' → ∀ x ∈ Icc (max a t.age) T, D' x = D x := by
  obtain ⟨P₀, -, hP₀s, hP₀u, BP, CP, NP, hNP, hP₀r⟩ :=
    count_empty_core hT M hM ρ hρ E hE a ha d ψ hψ
  have heq := hP₀u P hP
  obtain ⟨E₀, -, hb₀, hu₀⟩ := sample_empty_exists hT M hM ρ hρ
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha.1 le_rfl
  have S : CSet T M ρ E a d ψ P := by
    refine ⟨hT, hM, hρ, hE, ha, hψ, hP, fun x hx i n => ?_, fun N x hx i => ?_,
      fun x hx i => ?_, ⟨BP, CP, NP, hNP, fun N hN x hx i => ?_⟩⟩
    · rw [heq x hx]; exact (hP₀s x hx i).1 n
    · simp only [psum]
      rw [heq x hx]
      exact sum_le_hasSum _ (fun n _ => (hP₀s x hx i).1 n) (hP₀s x hx i).2
    · rw [hu₀ E hE x (hsub hx)]; exact hb₀ x (hsub hx) i
    · have := hP₀r N hN x hx i
      simp only [psum, pmom] at this ⊢
      rw [heq x hx]
      exact this
  obtain ⟨D, hD, hn, hp, hu, N1, hN1, B, C, hr⟩ := count_like_core S t F ht hage hF
  exact ⟨D, hD, fun x hx i => ⟨hn x hx i, hasSum_of_rate (D x i) (hn x hx i) (F x i) C N1 hN1
    (fun N hN => ⟨(hr N hN x hx i).2.1, (hr N hN x hx i).2.2⟩)⟩, hp, hu⟩

section SamplingSeen

variable {T : ℝ} {R R' : RecordModel σ}

abbrev RecordModel.b (R : RecordModel σ) := seenSplit R.dem R.E
abbrev RecordModel.a (R : RecordModel σ) := seenSwitch R.dem R.E
abbrev RecordModel.s (R : RecordModel σ) (u : ℝ) (i : σ) := 1 - R.E u i
abbrev RecordModel.F (R : RecordModel σ) (T : ℝ) := plain T R.dem R.rho R.E

structure RV (T : ℝ) (R : RecordModel σ) : Prop extends RecordValid T R where
  hT : 0 < T

lemma sample_C1 {T : ℝ} (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    {ρ : σ → ℝ} (hE : SampleEmpty T M ρ E) (i : σ) : ContDiffOn ℝ 1 (fun x => E x i) (Icc 0 T) := by
  have hu := uniqueDiffOn_Icc hT
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun x hx => (hE.2 x hx i).differentiableWithinAt, ?_⟩
  have hc : ContinuousOn (fun x => M.mu x i - (M.lam x i + M.mu x i) * E x i
      + M.lam x i * E x i ^ 2 + switching (M.q x) (E x) i) (Icc 0 T) := by
    refine (((hM.mu_cont i).sub (((hM.lam_cont i).add (hM.mu_cont i)).mul (hE.cont i))).add
      ((hM.lam_cont i).mul ((hE.cont i).pow 2))).add (continuousOn_finsetSum _ fun j hj => ?_)
    exact (hM.q_cont i j (Finset.ne_of_mem_erase hj).symm).mul ((hE.cont j).sub (hE.cont i))
  exact hc.congr fun x hx => (hE.2 x hx i).derivWithin (hu x hx)

lemma sample_evo_seen {T a : ℝ} {E : ℝ → σ → ℝ} (hb : ∀ x ∈ Icc 0 T, ∀ i, E x i < 1) (ha : 0 ≤ a) {M : Model σ} (hM : Valid T M)
    {ρ : σ → ℝ} (hE : SampleEmpty T M ρ E) {D : ℝ → σ → ℝ} (hD : Evolves T M E a D) :
    Lin T (seenMat (seenSplit M E) (seenSwitch M E)) a (fun x i => D x i / (1 - E x i)) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha le_rfl
  have hs : ∀ x ∈ Icc a T, ∀ i, 1 - E x i ≠ 0 := fun x hx i => by
    linarith [hb x (hsub hx) i]
  refine Lin.of_eq (fun x hx i => (hD x hx i).div
    (((hE.2 x (hsub hx) i).mono hsub).const_sub 1) (hs x hx i)) fun x hx i => ?_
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

variable (A : RV T R)
include A

lemma RV.bounds : ∀ u ∈ Icc 0 T, ∀ i, 0 ≤ R.E u i ∧ R.E u i < 1 := by
  obtain ⟨E,_,hb,hu⟩ := sample_empty_exists A.hT _ A.valid _ A.sampling
  intro u h
  rw [hu _ A.empty u h]
  exact hb _ h

lemma RV.surv (u : ℝ) (hu : u ∈ Icc 0 T) (i : σ) : 0 < R.s u i :=
  sub_pos.mpr (A.bounds u hu i).2

lemma RV.s0 (i : σ) : R.s 0 i = R.rho i := by simp [RecordModel.s,A.empty.1]

lemma RV.sys : Sys T R.b R.a := by
  refine ⟨A.hT,fun i => (A.valid.lam_cont i).mul (continuousOn_const.sub (A.empty.cont i)),
    fun u hu i => mul_pos (A.valid.lam_pos u hu i) (A.surv u hu i),?_,?_,?_⟩
  · intro i j hij
    exact ((A.valid.q_cont i j hij).mul (continuousOn_const.sub (A.empty.cont j))).div
      (continuousOn_const.sub (A.empty.cont i)) (fun u hu => (A.surv u hu i).ne')
  · intro u hu i j hij
    exact div_nonneg (mul_nonneg (A.valid.q_nonneg u hu i j hij) (A.surv u hu j).le)
      (A.surv u hu i).le
  · intro i j
    exact Relation.ReflTransGen.mono (fun k l h => ⟨h.1,fun u hu =>
      div_pos (mul_pos (h.2 u hu) (A.surv u hu l)) (A.surv u hu k)⟩) i j (A.valid.connected i j)


lemma RV.fd {N : ℝ → σ → σ → ℝ} (hc : ∀ i j, ContinuousOn (fun x => N x i j) (Icc 0 T)) :
    ∃ U W, Fd T R.b N U W := by
  obtain ⟨U,W,h0,h1,h2,h3⟩ := fund A.hT.le hc
  exact ⟨U,W,fun i => (A.valid.lam_smooth i).mul (contDiffOn_const.sub
    (sample_C1 A.hT A.valid A.empty i)), A.sys.bp,hc,h0,h1,h2,
    fun x hx => (h3 x hx).1,fun x hx => (h3 x hx).2⟩

lemma RV.spec {t : LostLineages.Tree σ} (ht : t.Dated) (ha : t.age < T) :
    SampleLike T R.dem R.rho R.E t (R.F T t) :=
  Classical.epsilon_spec ⟨_, (sample_like_exists A.hT _ A.valid _ A.sampling _ A.empty _ ht ha).choose_spec.1⟩

lemma RV.seen {t : LostLineages.Tree σ} (ht : t.Dated) (ha : t.age < T) :
    ∀ D, SampleLike T R.dem R.rho R.E t D →
      IsSeen T R.b (seenMat R.b R.a) t (fun x i => D x i / R.s x i) := by
  have hb := fun x hx i => (A.bounds x hx i).2
  induction t with
  | tip k =>
    intro D hD
    refine ⟨fun i => ?_, sample_evo_seen hb le_rfl A.valid A.empty hD.2⟩
    change D 0 i / R.s 0 i = _
    rw [A.s0,hD.1]
    split <;> simp [(A.sampling i).1.ne']
  | node x l r ihl ihr =>
    have hx : x < T := ha
    have h0x : 0 ≤ x := Tree.age_nonneg _ ht
    rintro D ⟨⟨Dl,Dr,hl,hr,h⟩,hev⟩
    refine ⟨⟨_,_,ihl ht.2.2.1 (ht.1.trans hx) _ hl,ihr ht.2.2.2 (ht.2.1.trans hx) _ hr,
      fun i => ?_⟩,sample_evo_seen hb h0x A.valid A.empty hev⟩
    have hi : 1 - R.E x i ≠ 0 := (A.surv _ ⟨h0x,hx.le⟩ i).ne'
    simp only [h,RecordModel.s,RecordModel.b,seenSplit]
    field_simp

lemma RV.stem {u : ℝ → σ → ℝ} {U W : ℝ → Matrix σ σ ℝ} (h : Fd T R.b (gen u R.a) U W)
    (o m : σ) (x : ℝ) (hx : x ∈ Ico 0 T) : 0 < (U T * W x) o m := by
  obtain ⟨f,hf0,hf⟩ := lin_exists' hx.1 hx.2.le h.N_cont (Pi.single m 1)
  have h1 := lin_rep hx.1 h.N_cont h.U_lin h.UW hf T ⟨hx.2.le,le_rfl⟩ o
  have h2 : f T o = (U T * W x) o m := by
    rw [h1,hf0]; simp [Pi.single_apply]
  rw [← h2]
  refine lin_pos_all hx.1 h.N_cont (fun y hy i j hij => ?_) hf (fun i => ?_) o m ?_ ?_ T
    ⟨hx.2,le_rfl⟩
  · rw [gen_off _ _ _ hij]; exact A.sys.an y hy i j hij
  · rw [hf0,Pi.single_apply]; split_ifs <;> norm_num
  · rw [hf0]; simp
  · refine Relation.ReflTransGen.mono (fun k l hkl => ?_) o m (A.sys.conn o m)
    refine ⟨hkl.1,fun y hy => ?_⟩
    rw [gen_off _ _ _ hkl.1]; exact hkl.2 y hy

lemma RV.ordinary_fd : ∃ U W, Fd T R.b (seenMat R.b R.a) U W :=
  A.fd (gen_cont (fun i => (A.sys.bc i).neg) A.sys.ac)

omit A in
lemma rigid_ratio {u u' : ℝ → σ → ℝ} {U W U' W' : ℝ → Matrix σ σ ℝ}
    (B : RV T R') (h : Fd T R.b (gen u R.a) U W) (h' : Fd T R'.b (gen u' R'.a) U' W')
    {c : ℝ} (hc : 0 < c) (o : σ)
    (hs : ∀ (t : LostLineages.Tree σ), t.Dated → t.age < T → tips t ≤ 3 →
      ∃ F F', IsSeen T R.b (gen u R.a) t F ∧ IsSeen T R'.b (gen u' R'.a) t F' ∧
        F T o = c * F' T o) :
    ∀ x ∈ Icc 0 T, ∀ i j, R.b x i * U x i j = R'.b x i * U' x i j := by
  apply rigid B.hT h h'

  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have hTT : T ∈ Icc x T := ⟨hx.2.le, le_rfl⟩
  refine ⟨fun m => (U T * W x) o m * R.b x m,
    fun m => c * (U' T * W' x) o m * R'.b x m, fun m => ?_, fun j k => ?_, fun j k l => ?_⟩
  · exact (mul_pos (mul_pos hc (B.stem h' o m x ⟨hx.1.le,hx.2⟩))
      (B.sys.bp x hx' m)).ne'
  · obtain ⟨F, F', hF, hF', he⟩ := hs (.node x (.tip j) (.tip k))
      ⟨hx.1, hx.1, trivial, trivial⟩ hx.2 (by simp [tips])
    obtain ⟨Fl, Fr, hl, hr, hv⟩ := seen_node h hx.1.le hF
    obtain ⟨Fl', Fr', hl', hr', hv'⟩ := seen_node h' hx.1.le hF'
    rw [hv T hTT, hv' T hTT] at he
    simp only [seen_tip h hl x hx', seen_tip h hr x hx', seen_tip h' hl' x hx',
      seen_tip h' hr' x hx'] at he
    simpa only [Finset.mul_sum,mul_assoc] using he
  · have heq : EqOn (fun y => ∑ m, (U T * W x) o m * (R.b x m *
          (∑ n, (U x * W y) m n * (R.b y n * U y n j * U y n k)) * U x m l))
        (fun y => c * ∑ m, (U' T * W' x) o m * (R'.b x m *
          (∑ n, (U' x * W' y) m n * (R'.b y n * U' y n j * U' y n k)) * U' x m l))
        (Ioo 0 x) := by
      intro y hy
      have hy' : y ∈ Icc 0 T := ⟨hy.1.le, hy.2.le.trans hx.2.le⟩
      obtain ⟨F, F', hF, hF', he⟩ := hs
        (.node x (.node y (.tip j) (.tip k)) (.tip l))
        ⟨hy.2, hx.1, ⟨hy.1, hy.1, trivial, trivial⟩, trivial⟩ hx.2 (by simp [tips])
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
      (continuousOn_const.mul ((phi_cont h' x o j k l).mono hsub)) Ioo_subset_Icc_self
      (by rw [closure_Ioo hx.1.ne]) (right_mem_Icc.2 hx.1.le)
    simp only [h.UW x hx', h'.UW x hx', Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
    rw [Finset.mul_sum] at this
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
      (this.trans (Finset.sum_congr rfl fun m _ => ?_)) <;> ring


structure VisibleEq (T : ℝ) (o : σ) (R R' : RecordModel σ) (c : ℝ) : Prop where
  split : ∀ x ∈ Icc 0 T, ∀ i, R.b x i = R'.b x i
  sw : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → R.a x i j = R'.a x i j
  scale : R.s T o = c * R'.s T o
  tip : ∀ j, ∀ x ∈ Icc 0 T, ∀ i, R.dem.lam x i * R.F T (.tip j) x i =
    R'.dem.lam x i * R'.F T (.tip j) x i

set_option maxHeartbeats 900000 in
lemma RV.ordinary (B : RV T R') {c : ℝ} (hc : 0 < c) (o : σ)
    (hs : ∀ (t : LostLineages.Tree σ), t.Dated → t.age < T → tips t ≤ 3 →
      R.F T t T o = c * R'.F T t T o) : VisibleEq T o R R' c := by
  obtain ⟨U,W,h⟩ := A.ordinary_fd
  obtain ⟨U',W',h'⟩ := B.ordinary_fd
  have hT := A.hT
  have ht : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have ha := A.surv T ht o
  have hb := B.surv T ht o
  have hv : ∀ x ∈ Icc 0 T, ∀ i j, R.b x i * U x i j = R'.b x i * U' x i j := by
    refine rigid_ratio B h h' (div_pos (mul_pos hc hb) ha) o ?_
    intro t hd he hn
    refine ⟨_,_,A.seen hd he _ (A.spec hd he),B.seen hd he _ (B.spec hd he),?_⟩
    rw [hs _ hd he hn]
    field_simp
  have hrec := recover hT h h' hv
  have tip : ∀ j, ∀ x ∈ Icc 0 T, ∀ i, R.dem.lam x i * R.F T (.tip j) x i =
      R'.dem.lam x i * R'.F T (.tip j) x i := by
    intro j x hx i
    have e := hv x hx i j
    have hd : (LostLineages.Tree.tip j).Dated := trivial
    rw [← seen_tip h (A.seen hd hT _ (A.spec hd hT)) x hx i,
      ← seen_tip h' (B.seen hd hT _ (B.spec hd hT)) x hx i] at e
    have h1 := A.surv x hx i
    have h2 := B.surv x hx i
    change R.dem.lam x i * R.s x i * _ = R'.dem.lam x i * R'.s x i * _ at e
    field_simp at e
    exact e
  refine ⟨fun x hx i => (hrec x hx i).1,fun x hx i => (hrec x hx i).2,?_,tip⟩
  have hd : (LostLineages.Tree.tip o).Dated := trivial
  have e := tip o T ht o
  rw [hs _ hd hT (by simp [tips])] at e
  obtain ⟨G,_,_,hp,hu⟩ := sample_like_exists hT _ B.valid _ B.sampling _ B.empty _ hd hT
  have hg : 0 < R'.F T (.tip o) T o := by
    rw [hu _ (B.spec hd hT) T ht]
    exact hp T ⟨hT,le_rfl⟩ o
  have hl : R.dem.lam T o * c = R'.dem.lam T o :=
    mul_right_cancel₀ hg.ne' (by rw [mul_assoc]; exact e)
  have he : R.dem.lam T o * R.s T o = R'.dem.lam T o * R'.s T o := (hrec T ht o).1
  rw [← hl,mul_assoc] at he
  exact mul_left_cancel₀ (A.valid.lam_pos T ht o).ne' he

end SamplingSeen




section CountTransport
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ}

abbrev RecordModel.P (R : RecordModel σ) (T : ℝ) : Counts σ :=
  Classical.epsilon (CountEmpty T R.dem R.E 0 0 R.psi)

abbrev RecordModel.D (R : RecordModel σ) (T : ℝ) := counted T R.dem R.rho R.E 0 0 R.psi
abbrev RecordModel.branch (R : RecordModel σ) (T u : ℝ) :=
  CountBranch T R.dem R.psi (R.P T) u

lemma RV.mark (A : RV T R) : MarkRate T R.psi :=
  ⟨A.continuous,fun x hx i => (A.positive x hx i).le⟩

lemma RV.Pspec (A : RV T R) : CountEmpty T R.dem R.E 0 0 R.psi (R.P T) :=
  Classical.epsilon_spec ⟨_,(count_empty_exists A.hT _ A.valid _ A.sampling _ A.empty 0
    ⟨le_rfl,A.hT⟩ 0 _ A.mark).choose_spec.1⟩

lemma RV.Dspec (A : RV T R) {t : LostLineages.Tree σ} (ht : t.Dated) (ha : t.age < T) :
    CountLike T R.dem R.rho R.E 0 R.psi (R.P T) t (R.D T t) ∧
    (∀ x ∈ Icc t.age T, ∀ i n, 0 ≤ R.D T t x i n) ∧
    (∀ x ∈ Ioc t.age T, ∀ i, 0 < R.D T t x i 0) ∧
    ∀ D, CountLike T R.dem R.rho R.E 0 R.psi (R.P T) t D →
      ∀ x ∈ Icc t.age T, D x = R.D T t x := by
  obtain ⟨G,hg,hn,hp,hu⟩ := count_like_exists A.hT _ A.valid _ A.sampling _ A.empty 0
    ⟨le_rfl,A.hT⟩ 0 _ A.mark _ A.Pspec _ ht ha _ (A.spec ht ha)
  rw [max_eq_right (Tree.age_nonneg _ ht)] at hn hp hu
  have hf : CountLike T R.dem R.rho R.E 0 R.psi (R.P T) t (R.D T t) :=
    Classical.epsilon_spec ⟨G,hg⟩
  refine ⟨hf,fun x hx i => ?_,fun x hx i => ?_,fun D hd x hx => ?_⟩
  · rw [hu _ hf x hx]; exact (hn x hx i).1
  · rw [hu _ hf x (Ioc_subset_Icc_self hx)]; exact hp x hx i
  · rw [hu _ hf x hx,hu _ hd x hx]

lemma RV.Dedge (A : RV T R) {t : LostLineages.Tree σ} (ht : t.Dated) (ha : t.age < T) :
    R.branch T t.age (R.D T t) := by
  have h := (A.Dspec ht ha).1
  cases t with
  | tip => exact h.2
  | node u l r =>
    have hu : 0 ≤ u := Tree.age_nonneg _ ht
    have hh := h.2
    rw [max_eq_right hu] at hh
    exact hh

lemma RV.Dtip (A : RV T R) (j i : σ) (n : ℕ) :
    R.D T (.tip j) 0 i n = if n = 0 then (if i = j then R.rho i else 0) else 0 := by
  obtain ⟨F,hf,h⟩ := (A.Dspec (t := .tip j) trivial A.hT).1.1
  rw [h,hf.1]

lemma RV.Dnode (A : RV T R) {l r : LostLineages.Tree σ} (ht : (LostLineages.Tree.node u l r).Dated)
    (ha : u < T) (i : σ) (n : ℕ) :
    R.D T (.node u l r) u i n = R.dem.lam u i * joinCounts (R.D T l u i) (R.D T r u i) n := by
  have hu := (Tree.age_nonneg _ ht.2.2.1).trans_lt ht.1
  have h := (A.Dspec ht ha).1.1
  rw [if_neg hu.not_ge] at h
  obtain ⟨L,Q,hL,hQ,he⟩ := h
  rw [he,(A.Dspec ht.2.2.1 (ht.1.trans ha)).2.2.2 L hL u ⟨ht.1.le,ha.le⟩,
    (A.Dspec ht.2.2.2 (ht.2.1.trans ha)).2.2.2 Q hQ u ⟨ht.2.1.le,ha.le⟩]


abbrev CountIx (σ : Type) (n : ℕ) := σ × Fin (n+1)

def countMat (T : ℝ) (R : RecordModel σ) (n : ℕ) (x : ℝ) (p q : CountIx σ n) : ℝ :=
  (if p.2 = q.2 then gen (fun y i => -(R.dem.lam y i + R.dem.mu y i + R.psi y i))
    R.dem.q x p.1 q.1 else 0) +
  (∑ m ∈ Finset.range (p.2.val+1), if p.1 = q.1 ∧ p.2.val-m = q.2.val then
    2 * R.dem.lam x p.1 * R.P T x p.1 m else 0) +
  (if p.1 = q.1 ∧ p.2.val = q.2.val+1 then R.psi x p.1 else 0)

lemma RV.mat_cont (A : RV T R) (n : ℕ) (p q : CountIx σ n) :
    ContinuousOn (fun x => countMat T R n x p q) (Icc 0 T) := by
  unfold countMat
  refine ContinuousOn.add (ContinuousOn.add ?_ (continuousOn_finsetSum _ fun m _ => ?_)) ?_
  · split_ifs
    · exact gen_cont (fun i => (((A.valid.lam_cont i).add (A.valid.mu_cont i)).add
        (A.continuous i)).neg) A.valid.q_cont _ _
    · exact continuousOn_const
  · split_ifs
    · exact (continuousOn_const.mul (A.valid.lam_cont _)).mul
        (fun x hx => (A.Pspec.2 x hx _ m).continuousWithinAt)
    · exact continuousOn_const
  · split_ifs
    · exact A.continuous _
    · exact continuousOn_const

lemma count_sel (i : σ) {n m : ℕ} (hm : m ≤ n) (D : σ → ℕ → ℝ) (b : ℝ) :
    (∑ q : CountIx σ n, (if i = q.1 ∧ m = q.2.val then b else 0) * D q.1 q.2.val) =
      b * D i m := by
  rw [Finset.sum_eq_single (i,⟨m,Nat.lt_succ_of_le hm⟩)]
  · simp
  · rintro ⟨j,l⟩ _ h
    rw [if_neg (fun e => h (Prod.ext e.1.symm (Fin.ext e.2.symm))),zero_mul]
  · simp

variable {D G : Counts σ}
lemma count_lin (h : R.branch T u D) (n : ℕ) :
    Lin T (countMat T R n) u (fun x p => D x p.1 p.2.val) := by
  intro x hx p
  rcases p with ⟨i,l⟩
  refine (h x hx i l.val).congr_deriv ?_
  simp only [countMat,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  let d := fun y i => -(R.dem.lam y i + R.dem.mu y i + R.psi y i)
  have hg : (∑ q : CountIx σ n, (if l = q.2 then gen d R.dem.q x i q.1 else 0) *
      D x q.1 q.2.val) = d x i * D x i l.val + switching (R.dem.q x) (fun j => D x j l.val) i := by
    rw [Fintype.sum_prod_type,← gen_sum d R.dem.q x (fun j => D x j l.val) i]
    simp
  have hc : (∑ q : CountIx σ n, ∑ m ∈ Finset.range (l.val+1),
      (if i = q.1 ∧ l.val-m = q.2.val then 2 * R.dem.lam x i * R.P T x i m else 0) *
      D x q.1 q.2.val) = 2 * R.dem.lam x i * joinCounts (R.P T x i) (D x i) l.val := by
    rw [Finset.sum_comm,joinCounts,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [count_sel i ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ l.isLt)),mul_assoc]
  have hp : (∑ q : CountIx σ n, (if i = q.1 ∧ l.val = q.2.val+1 then R.psi x i else 0) *
      D x q.1 q.2.val) = R.psi x i * oneMore (D x i) l.val := by
    cases he : l.val with
    | zero => simp [oneMore]
    | succ m =>
      simp only [Nat.succ.injEq,oneMore]
      exact count_sel i (by omega) _ _
  rw [hg,hc,hp]
  unfold d
  ring

set_option maxHeartbeats 600000 in
lemma RV.transport (A : RV T R) {s : ℝ → ℝ} {D' : ℝ → Counts σ} {v : ℝ}
    (hu : 0 ≤ u) (hv : v ∈ Icc u T) (h : R.branch T u D)
    (hs : Tendsto s (𝓝[>] 0) (𝓝 u))
    (hb : ∀ᶠ e in 𝓝[>] (0:ℝ), s e ∈ Icc 0 v ∧ R.branch T (s e) (D' e))
    (hd : ∀ i n, Tendsto (fun e => D' e (s e) i n) (𝓝[>] 0) (𝓝 (D u i n)))
    (i : σ) (n : ℕ) :
    Tendsto (fun e => D' e v i n) (𝓝[>] 0) (𝓝 (D v i n)) := by
  obtain ⟨U,W,_,hU,hW,huw⟩ := fund A.hT.le (A.mat_cont n)
  have hrep := fun {a} {G : Counts σ} (ha : 0 ≤ a) (he : R.branch T a G) (ht : v ∈ Icc a T) =>
    lin_rep ha (A.mat_cont n) hU (fun x hx => (huw x hx).2) (count_lin he n) v ht (i,Fin.last n)
  have hsc : Tendsto s (𝓝[>] 0) (𝓝[Icc 0 T] u) := tendsto_nhdsWithin_iff.mpr
    ⟨hs,hb.mono fun e he => ⟨he.1.1,he.1.2.trans hv.2⟩⟩
  change Tendsto _ _ (𝓝 (D v i (Fin.last n).val))
  rw [hrep hu h hv]
  have ht : Tendsto (fun e => ∑ q : CountIx σ n,
      (U v * W (s e)) (i,Fin.last n) q * D' e (s e) q.1 q.2.val) (𝓝[>] 0)
      (𝓝 (∑ q : CountIx σ n, (U v * W u) (i,Fin.last n) q * D u q.1 q.2.val)) := by
    refine tendsto_finsetSum _ fun q _ => Tendsto.mul ?_ (hd q.1 q.2.val)
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul
      ((hW l q u ⟨hu,hv.1.trans hv.2⟩).tendsto.comp hsc)
  exact ht.congr' (hb.mono fun e he => (hrep he.1.1 he.2 ⟨he.1.2,hv.2⟩).symm)


lemma more_join (p q : ℕ → ℝ) : joinCounts (oneMore p) q = oneMore (joinCounts p q) := by
  funext n
  cases n with
  | zero => simp [joinCounts,oneMore]
  | succ n =>
    rw [oneMore,joinCounts,Finset.sum_range_succ']
    simp [oneMore,joinCounts]

lemma join_more (p q : ℕ → ℝ) : joinCounts p (oneMore q) = oneMore (joinCounts p q) := by
  funext n
  cases n with
  | zero => simp [joinCounts,oneMore]
  | succ n =>
    rw [oneMore,joinCounts,Finset.sum_range_succ]
    simp only [Nat.sub_self,oneMore,mul_zero,add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    rw [show n+1-k=n-k+1 by omega] <;> rfl

lemma branch_more (h : R.branch T u D) : R.branch T u (fun x i => oneMore (D x i)) := by
  intro x hx i n
  rw [join_more]
  cases n with
  | zero =>
    simp only [oneMore,mul_zero,add_zero,neg_mul,neg_zero,sub_zero,switching,sub_self,Finset.sum_const_zero]
    exact hasDerivWithinAt_const _ _ _
  | succ n => exact h x hx i n

lemma branch_lin (h : R.branch T u D) (g : R.branch T u G) (c d : ℝ) :
    R.branch T u (fun x i n => c * D x i n + d * G x i n) := by
  intro x hx i n
  refine (((h x hx i n).const_mul c).add ((g x hx i n).const_mul d)).congr_deriv ?_
  have hj : joinCounts (R.P T x i) (fun n => c * D x i n + d * G x i n) n =
      c * joinCounts (R.P T x i) (D x i) n + d * joinCounts (R.P T x i) (G x i) n := by
    simp only [joinCounts,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : switching (R.dem.q x) (fun j => c * D x j n + d * G x j n) i =
      c * switching (R.dem.q x) (fun j => D x j n) i +
      d * switching (R.dem.q x) (fun j => G x j n) i := by
    simp only [switching,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hj,hs]
  cases n <;> simp only [oneMore] <;> ring

lemma branch_sum {L : σ → Counts σ} (h : ∀ j, R.branch T u (L j)) (w : σ → ℝ) :
    R.branch T u (fun x i n => ∑ j, w j * L j x i n) := by
  suffices ∀ s : Finset σ, R.branch T u (fun x i n => ∑ j ∈ s, w j * L j x i n) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx i n
    have he : oneMore (fun _ => 0) n = 0 := by cases n <;> rfl
    simpa [joinCounts,switching,he] using (hasDerivWithinAt_const x (Icc u T) (0:ℝ))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    simpa only [one_mul] using branch_lin (h j) ih (w j) 1

lemma branch_mono {v : ℝ} (h : R.branch T u D) (hv : u ≤ v) : R.branch T v D :=
  fun x hx i n => (h x ⟨hv.trans hx.1,hx.2⟩ i n).mono (Icc_subset_Icc hv le_rfl)

end CountTransport




section Cherry
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

def spike (a : ℝ) (n : ℕ) : ℝ := if n = 0 then a else 0

lemma spike_join (b : ℝ) (p : ℕ → ℝ) (n : ℕ) : joinCounts (spike b) p n = b * p n := by
  simp [joinCounts,spike,ite_mul]

lemma join_spike (b : ℝ) (p : ℕ → ℝ) (n : ℕ) : joinCounts p (spike b) n = p n * b := by
  rw [joinCounts,Finset.sum_eq_single n]
  · simp [spike]
  · intro m hm hn
    have h : n - m ≠ 0 := by have := Finset.mem_range.mp hm; omega
    simp [spike,h]
  · simp

lemma join_deriv {v : ℝ → ℕ → ℝ} {w : ℕ → ℝ}
    (hv : ∀ n, HasDerivWithinAt (fun x => v x n) (w n) (Icc 0 T) 0)
    {b : ℝ} (h0 : v 0 = spike b) (n : ℕ) :
    HasDerivWithinAt (fun x => joinCounts (v x) (v x) n) (2*b*w n) (Icc 0 T) 0 := by
  have h := HasDerivWithinAt.fun_sum (u := Finset.range (n+1)) (fun m _ =>
    (hv m).mul (hv (n-m)))
  refine h.congr_deriv ?_
  rw [Finset.sum_add_distrib,h0]
  change joinCounts w (spike b) n + joinCounts (spike b) w n = _
  rw [join_spike,spike_join]
  ring

def RecordModel.V (R : RecordModel σ) (T : ℝ) (j i : σ) (x : ℝ) (n : ℕ) :=
  R.dem.lam x i * R.D T (.tip j) x i n

def RecordModel.Vd (R : RecordModel σ) (T : ℝ) (j i : σ) :=
  derivWithin (fun x => R.dem.lam x i * R.F T (.tip j) x i) (Icc 0 T) 0

def RecordModel.Y (R : RecordModel σ) (T : ℝ) (j i : σ) :=
  (2 * (if i = j then R.b 0 j else 0) - R.b 0 j) * R.Vd T j i / R.b 0 i

def RecordModel.V1 (R : RecordModel σ) (T : ℝ) (j i : σ) (n : ℕ) :=
  spike (R.Vd T j i) n + R.psi 0 j * (oneMore (spike (if i = j then R.b 0 j else 0)) n -
    spike (if i = j then R.b 0 j else 0) n)

lemma VisibleEq.Yeq {c : ℝ} {o : σ} (e : VisibleEq T o R R' c) (ht : 0 < T) (j : σ) :
    R.Y T j = R'.Y T j := by
  funext i
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.le⟩
  unfold RecordModel.Y RecordModel.Vd
  rw [e.split _ h0 j,e.split _ h0 i,derivWithin_congr (fun x hx => e.tip j x hx i) (e.tip j _ h0 i)]

variable (A : RV T R)
include A

lemma RV.b0 (i : σ) : R.b 0 i = R.dem.lam 0 i * R.rho i :=
  congrArg (R.dem.lam 0 i * ·) (A.s0 i)

lemma RV.V0 (j i : σ) : R.V T j i 0 = spike (if i = j then R.b 0 j else 0) := by
  funext n
  by_cases h : i = j
  · subst i; simp [RecordModel.V,A.Dtip,spike,A.b0]
  · simp [RecordModel.V,A.Dtip,spike,h]

set_option maxHeartbeats 900000 in
lemma RV.Vder (j i : σ) (n : ℕ) :
    HasDerivWithinAt (fun x => R.V T j i x n) (R.V1 T j i n) (Icc 0 T) 0 := by
  have ht : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,A.hT.le⟩
  have hl := ((A.valid.lam_smooth i).differentiableOn one_ne_zero _ ht).hasDerivWithinAt
  have hf := A.spec (t := .tip j) trivial A.hT
  have hd := A.Dedge (t := .tip j) trivial A.hT
  have hvd := (hl.mul (hf.2 0 ht i)).derivWithin (uniqueDiffOn_Icc A.hT 0 ht)
  have hp : R.P T 0 i = spike (R.E 0 i) := by funext m; simp [A.Pspec.1,spike]
  have hu : ∀ l, R.D T (.tip j) 0 l = spike (if l = j then R.rho l else 0) :=
    fun l => funext (A.Dtip j l)
  refine (hl.mul (hd 0 ht i n)).congr_deriv ?_
  unfold RecordModel.V1 RecordModel.Vd
  change derivWithin (fun x => R.dem.lam x i * R.F T (.tip j) x i) (Icc 0 T) 0 = _ at hvd
  rw [hvd,hp,spike_join]
  cases n with
  | zero =>
    simp only [hu,show R.F T (.tip j) 0 = _ from funext hf.1,spike,oneMore,ite_true]
    by_cases h : i = j
    · subst i; rw [A.b0]; simp only [ite_true]; ring
    · simp only [h,ite_false]; ring
  | succ n =>
    simp only [hu,spike,Nat.succ_ne_zero,ite_false,oneMore,mul_zero,add_zero]
    simp only [switching,sub_self,mul_zero,Finset.sum_const_zero]
    by_cases h : i = j
    · subst i; rw [A.b0]; split_ifs <;> ring
    · simp [h]


def react (b z : ℝ) (y : σ → ℝ) (D : Counts σ) (L : σ → Counts σ) : Counts σ :=
  fun x i n => (∑ l, y l * L l x i n) + b*z*(oneMore (D x i) n - D x i n)

def variation (b e : ℝ) (D G : Counts σ) : Counts σ :=
  fun x i n => (G x i n - b * D x i n) / e

omit A in
lemma react_branch (b z : ℝ) (y : σ → ℝ) {L : σ → Counts σ}
    (h : R.branch T u D) (hl : ∀ l, R.branch T u (L l)) :
    R.branch T u (react b z y D L) := by
  unfold react
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,react] using
    branch_lin (branch_sum hl y) (branch_lin (branch_more h) h 1 (-1)) 1 (b*z)

omit A in
lemma variation_branch (b e : ℝ) (h : R.branch T u D) (hg : R.branch T u G) :
    R.branch T u (variation b e D G) := by
  have he : variation b e D G = (fun x i n => (1/e) * G x i n + (-b/e) * D x i n) := by
    funext x i n; unfold variation; ring
  rw [he]; exact branch_lin hg h _ _

lemma RV.react0 (j i : σ) (n : ℕ) :
    (2 * (if i = j then R.b 0 j else 0) - R.b 0 j) * R.V1 T j i n / R.dem.lam 0 i =
    react (R.b 0 j) (R.psi 0 j) (R.Y T j) (R.D T (.tip j)) (fun l => R.D T (.tip l)) 0 i n := by
  have hl := A.valid.lam_pos 0 ⟨le_rfl,A.hT.le⟩ i
  have hr := (A.sampling i).1
  unfold react
  rw [Finset.sum_eq_single i]
  · have hh : R.D T (.tip j) 0 i = spike (if i = j then R.rho i else 0) :=
      funext (A.Dtip j i)
    simp only [hh,A.Dtip]
    unfold RecordModel.V1 RecordModel.Y
    by_cases h : i = j
    · subst i
      rw [A.b0]
      cases n <;> simp only [spike,oneMore,ite_true] <;> (try split_ifs) <;> field_simp <;> ring
    · rw [A.b0,A.b0]
      cases n <;> simp [spike,oneMore,h] <;> field_simp <;> ring
  · intro l _ h; simp [A.Dtip,h.symm]
  · simp


def cherry (j : σ) (u : ℝ) : LostLineages.Tree σ := .node u (.tip j) (.tip j)

set_option maxHeartbeats 1000000 in
lemma RV.cherry_start (j i : σ) (n : ℕ) :
    Tendsto (fun e => variation (R.b 0 j) e (R.D T (.tip j)) (R.D T (cherry j e)) e i n)
      (𝓝[>] 0) (𝓝 (react (R.b 0 j) (R.psi 0 j) (R.Y T j) (R.D T (.tip j))
        (fun l => R.D T (.tip l)) 0 i n)) := by
  let f := fun e => joinCounts (R.V T j i e) (R.V T j i e) n - R.b 0 j * R.V T j i e n
  have hf : HasDerivWithinAt f ((2 * (if i = j then R.b 0 j else 0) - R.b 0 j) *
      R.V1 T j i n) (Icc 0 T) 0 := by
    rw [sub_mul]
    exact (join_deriv (A.Vder j i) (A.V0 j i) n).sub ((A.Vder j i n).const_mul _)
  have hf0 : f 0 = 0 := by
    unfold f
    rw [A.V0,spike_join]
    split_ifs <;> simp [spike]
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,A.hT.le⟩
  have ht : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 T \ {0}] 0 := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT A.hT] with e he
    exact ⟨Ioo_subset_Icc_self he,he.1.ne'⟩
  have hl := ((A.valid.lam_cont i) 0 h0).tendsto.mono_left
    (ht.trans (nhdsWithin_mono _ sdiff_subset))
  rw [← A.react0 j i n]
  refine (((hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left ht).div hl
    (A.valid.lam_pos 0 h0 i).ne').congr' ?_
  filter_upwards [Ioo_mem_nhdsGT A.hT] with e he
  have hd : (cherry j e).Dated := ⟨he.1,he.1,trivial,trivial⟩
  have hn := (A.valid.lam_pos e (Ioo_subset_Icc_self he) i).ne'
  have hj : joinCounts (R.V T j i e) (R.V T j i e) n = (R.dem.lam e i)^2 *
      joinCounts (R.D T (.tip j) e i) (R.D T (.tip j) e i) n := by
    simp only [joinCounts,RecordModel.V,Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp only [slope_def_field,hf0,sub_zero,variation,Pi.div_apply]
  unfold f
  rw [hj,cherry,A.Dnode hd he.2]
  unfold RecordModel.V
  field_simp


def Response (T : ℝ) (R : RecordModel σ) (j : σ) (t : LostLineages.Tree σ)
    (L : σ → LostLineages.Tree σ) (g : ℝ → LostLineages.Tree σ) : Prop :=
  ∀ v ∈ Ioc t.age T, ∀ i n,
    Tendsto (fun e => variation (R.b 0 j) e (R.D T t) (R.D T (g e)) v i n) (𝓝[>] 0)
      (𝓝 (react (R.b 0 j) (R.psi 0 j) (R.Y T j) (R.D T t) (fun l => R.D T (L l)) v i n))

lemma RV.tip_response (j : σ) : Response T R j (.tip j) LostLineages.Tree.tip (cherry j) := by
  intro v hv i n
  have h := A.Dedge (t := .tip j) trivial A.hT
  have hh := fun l => A.Dedge (t := .tip l) trivial A.hT
  refine A.transport (D' := fun e => variation (R.b 0 j) e (R.D T (.tip j)) (R.D T (cherry j e))) le_rfl (Ioc_subset_Icc_self hv)
    (react_branch _ _ _ h hh) (s := id) nhdsWithin_le_nhds ?_ (A.cherry_start j) i n
  filter_upwards [Ioo_mem_nhdsGT (show 0 < v from hv.1)] with e he
  have hd : (cherry j e).Dated := ⟨he.1,he.1,trivial,trivial⟩
  exact ⟨Ioo_subset_Icc_self he,variation_branch _ _ (branch_mono h he.1.le)
    (A.Dedge hd (he.2.trans_le hv.2))⟩

end Cherry




section Slots
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

abbrev Shape := LostLineages.Tree
variable {t q : Shape σ} {j : σ} {L : σ → Shape σ} {g : ℝ → Shape σ}

def graft (a : Bool) (u : ℝ) (q t : Shape σ) : Shape σ :=
  if a then .node u t q else .node u q t

lemma graft_age (a : Bool) : (graft a u q t).age = u := by cases a <;> rfl

lemma graft_dated (a : Bool) (ht : t.Dated) (hq : q.Dated) (h1 : t.age < u)
    (h2 : q.age < u) : (graft a u q t).Dated := by
  cases a
  · exact ⟨h2,h1,hq,ht⟩
  · exact ⟨h1,h2,ht,hq⟩

lemma join_comm (p q : ℕ → ℝ) (n : ℕ) : joinCounts p q n = joinCounts q p n := by
  unfold joinCounts
  rw [← Finset.sum_range_reflect (fun m => p m * q (n-m))]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := Finset.mem_range.mp hm
  simp only [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ h),mul_comm]

def joinOp (c : ℝ) (q : ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun p n := c * joinCounts p q n
  map_add' p r := by
    funext n; simp [joinCounts,add_mul,Finset.sum_add_distrib,mul_add]
  map_smul' a p := by
    funext n; simp [joinCounts, mul_assoc,← Finset.mul_sum]; ring

lemma op_more (c : ℝ) (q p : ℕ → ℝ) :
    joinOp c q (oneMore p) = oneMore (joinOp c q p) := by
  funext n
  change c * joinCounts (oneMore p) q n = _
  rw [more_join]
  cases n <;> simp [oneMore,joinOp]

lemma op_var (b e c : ℝ) (q : ℕ → ℝ) (x y : Counts σ) (v : ℝ) (i : σ) :
    joinOp c q (variation b e x y v i) =
      fun n => (joinOp c q (y v i) n - b * joinOp c q (x v i) n) / e := by
  have h : variation b e x y v i = e⁻¹ • (y v i - b • x v i) := by
    funext n; simp [variation,div_eq_inv_mul]
  rw [h,map_smul,map_sub,map_smul]
  funext n; simp [div_eq_inv_mul]

lemma op_react (b z c : ℝ) (y : σ → ℝ) (q : ℕ → ℝ) (D : Counts σ)
    (L : σ → Counts σ) (v : ℝ) (i : σ) :
    joinOp c q (react b z y D L v i) = fun n =>
      (∑ l, y l * joinOp c q (L l v i) n) +
      b*z*(oneMore (joinOp c q (D v i)) n - joinOp c q (D v i) n) := by
  have h : react b z y D L v i = (∑ l, y l • L l v i) +
      (b*z) • (oneMore (D v i) - D v i) := by
    funext n; simp [react,Finset.sum_apply]
  rw [h,map_add,map_sum,map_smul,map_sub,op_more]
  funext n; simp [Finset.sum_apply]

lemma RV.graft_D (A : RV T R) (a : Bool) (ht : t.Dated) (hq : q.Dated)
    (h1 : t.age < u) (h2 : q.age < u) (hu : u < T) (i : σ) :
    R.D T (graft a u q t) u i = joinOp (R.dem.lam u i) (R.D T q u i) (R.D T t u i) := by
  funext n
  have hd := graft_dated a ht hq h1 h2
  cases a with
  | true => exact A.Dnode hd hu i n
  | false =>
    change R.D T (.node u q t) u i n = _
    rw [A.Dnode hd hu,join_comm]
    rfl

set_option maxHeartbeats 900000 in
lemma RV.graft_response (A : RV T R) (a : Bool) (ht : t.Dated) (hq : q.Dated)
    (h1 : t.age < u) (h2 : q.age < u) (hu : u < T)
    (hL : ∀ l, (L l).Dated ∧ (L l).age < u)
    (hg : ∀ᶠ e in 𝓝[>] (0:ℝ), (g e).Dated ∧ (g e).age < u)
    (hr : Response T R j t L g) :
    Response T R j (graft a u q t) (fun l => graft a u q (L l)) (fun e => graft a u q (g e)) := by
  intro v hv i n
  rw [graft_age] at hv
  have h0 := (Tree.age_nonneg _ ht).trans h1.le
  have he : ∀ {p : Shape σ}, p.Dated → p.age < u → R.branch T u (R.D T (graft a u q p)) := by
    intro p hp ha
    have hh := graft_dated a hp hq ha h2
    have hm := A.Dedge hh (by rw [graft_age]; exact hu)
    rw [graft_age] at hm
    exact hm
  have h := he ht h1
  refine A.transport (D' := fun e => variation (R.b 0 j) e (R.D T (graft a u q t))
      (R.D T (graft a u q (g e)))) h0 (Ioc_subset_Icc_self hv)
    (react_branch _ _ _ h (fun l => he (hL l).1 (hL l).2))
    (s := fun _ => u) tendsto_const_nhds ?_ ?_ i n
  · exact hg.mono fun e hh => ⟨⟨h0,hv.1.le⟩,variation_branch _ _ h (he hh.1 hh.2)⟩
  intro m k
  let p := R.D T q u m
  let c := R.dem.lam u m
  let hv' := fun e => variation (R.b 0 j) e (R.D T t) (R.D T (g e)) u m
  let y := react (R.b 0 j) (R.psi 0 j) (R.Y T j) (R.D T t) (fun l => R.D T (L l)) u m
  have lim : Tendsto (fun e => joinOp c p (hv' e) k) (𝓝[>] 0) (𝓝 (joinOp c p y k)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum _ fun l _ =>
      (hr u ⟨h1,hu.le⟩ m l).mul (tendsto_const_nhds (x := p (k-l))))
  have hL' := fun l => A.graft_D a (hL l).1 hq (hL l).2 h2 hu m
  have heq : joinOp c p y k = react (R.b 0 j) (R.psi 0 j) (R.Y T j) (R.D T (graft a u q t))
      (fun l => R.D T (graft a u q (L l))) u m k := by
    unfold y
    rw [op_react]
    simp only [react,hL',A.graft_D a ht hq h1 h2 hu m,c,p]
  rw [heq] at lim
  refine lim.congr' (hg.mono fun e hh => ?_)
  unfold hv'
  rw [op_var]
  simp only [variation,A.graft_D a ht hq h1 h2 hu m,A.graft_D a hh.1 hq hh.2 h2 hu m,c,p]


def slots (p : σ → Bool) : Shape σ → ℕ
  | .tip j => if p j then 1 else 0
  | .node _ l r => slots p l + slots p r

lemma slots_all (t : Shape σ) : slots (fun _ => true) t = tips t := by
  induction t with
  | tip => rfl
  | node _ _ _ hl hr => simp [slots,tips,hl,hr]

structure Slot (p : σ → Bool) (T : ℝ) (t : Shape σ) (j : σ)
    (L : σ → Shape σ) (g : ℝ → Shape σ) : Prop where
  ok : p j = true
  rel : ∀ l, (L l).Dated ∧ (L l).age = t.age ∧ tips (L l) = tips t ∧
    slots p t ≤ slots p (L l) + 1
  rep : ∀ v, t.age < v → ∀ᶠ e in 𝓝[>] (0:ℝ), (g e).Dated ∧ (g e).age < v ∧
    tips (g e) = tips t + 1 ∧ slots p (g e) = slots p t + 1
  resp : ∀ {R : RecordModel σ}, RV T R → Response T R j t L g

lemma graft_slots (a : Bool) (p : σ → Bool) : slots p (graft a u q t) = slots p t + slots p q := by
  cases a <;> simp [graft,slots,add_comm]

lemma graft_tips (a : Bool) : tips (graft a u q t) = tips t + tips q := by
  cases a <;> simp [graft,tips,add_comm]

lemma Slot.graft_slot {p : σ → Bool} (h : Slot p T t j L g) (a : Bool) (ht : t.Dated)
    (hq : q.Dated) (h1 : t.age < u) (h2 : q.age < u) (hu : u < T) :
    Slot p T (graft a u q t) j (fun l => graft a u q (L l)) (fun e => graft a u q (g e)) := by
  have hl : ∀ l, (L l).Dated ∧ (L l).age < u :=
    fun l => ⟨(h.rel l).1,by rw [(h.rel l).2.1]; exact h1⟩
  refine ⟨h.ok,?_,?_,fun A => A.graft_response a ht hq h1 h2 hu hl
    ((h.rep u h1).mono fun _ hh => ⟨hh.1,hh.2.1⟩) (h.resp A)⟩
  · intro l
    obtain ⟨hl',_,he,hb⟩ := h.rel l
    refine ⟨graft_dated a hl' hq (hl l).2 h2,by rw [graft_age,graft_age],?_,?_⟩
    · rw [graft_tips,graft_tips,he]
    · rw [graft_slots,graft_slots]; omega
  · intro v hv
    rw [graft_age] at hv
    filter_upwards [h.rep u h1] with e he
    refine ⟨graft_dated a he.1 hq he.2.1 h2,by rw [graft_age]; exact hv,?_,?_⟩
    · rw [graft_tips,graft_tips,he.2.2.1]; omega
    · rw [graft_slots,graft_slots,he.2.2.2]; omega

lemma slot_exists {p : σ → Bool} (ht : t.Dated) (ha : t.age < T) (hs : 0 < slots p t) :
    ∃ j L g, Slot p T t j L g := by
  induction t with
  | tip j =>
    have h : p j = true := by cases hj : p j <;> simp [slots,hj] at hs ⊢
    refine ⟨j, LostLineages.Tree.tip,cherry j,h,fun l => ⟨trivial,rfl,rfl,?_⟩,
      ?_,fun A => A.tip_response j⟩
    · simp [slots,h]
    · intro v hv
      filter_upwards [Ioo_mem_nhdsGT (show 0 < v from hv)] with e he
      exact ⟨⟨he.1,he.1,trivial,trivial⟩,he.2,rfl,by simp [cherry,slots,h]⟩
  | node u l r ihl ihr =>
    rw [slots] at hs
    by_cases hl : 0 < slots p l
    · obtain ⟨j,L,g,h⟩ := ihl ht.2.2.1 (ht.1.trans ha) hl
      exact ⟨_,_,_,h.graft_slot true ht.2.2.1 ht.2.2.2 ht.1 ht.2.1 ha⟩
    · obtain ⟨j,L,g,h⟩ := ihr ht.2.2.2 (ht.2.1.trans ha) (by omega)
      exact ⟨_,_,_,h.graft_slot false ht.2.2.2 ht.2.2.1 ht.2.1 ht.1 ha⟩

end Slots




section Tests
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

abbrev BitFn := (ℕ → ℝ) →L[ℝ] ℝ

def incr : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ) where
  toFun := oneMore
  map_add' f g := by funext n; cases n <;> simp [oneMore]
  map_smul' a f := by funext n; cases n <;> simp [oneMore]
  cont := continuous_pi fun n => by cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_apply n

def readSet (S : Finset ℕ) : BitFn :=
  ∑ n ∈ S, ContinuousLinearMap.proj n

lemma read_apply (S : Finset ℕ) (p : ℕ → ℝ) :
    readSet S p = ∑ n ∈ S, p n := by simp [readSet]

variable {j : σ} {t : Shape σ} {L : σ → Shape σ} {g : ℝ → Shape σ}
  {o : σ} {p : σ → Bool} {m N : ℕ} {c : ℝ} {f f' : BitFn}

def Compare (T : ℝ) (o : σ) (c : ℝ) (R R' : RecordModel σ) (p : σ → Bool)
    (m N : ℕ) (f f' : BitFn) : Prop :=
  ∀ (t : Shape σ), t.Dated → t.age < T → m ≤ slots p t → tips t ≤ N →
    f (R.D T t T o) = c * f' (R'.D T t T o)

lemma Response.value (h : Response T R j t L g) (ha : t.age < T) (f : BitFn) (o : σ) :
    Tendsto (fun e => (f (R.D T (g e) T o) - R.b 0 j * f (R.D T t T o))/e) (𝓝[>] 0)
      (𝓝 ((∑ l, R.Y T j l * f (R.D T (L l) T o)) + R.b 0 j * R.psi 0 j *
        (f (oneMore (R.D T t T o)) - f (R.D T t T o)))) := by
  let Q := fun t => R.D T t T o
  have hs : Tendsto (fun e => e⁻¹ • (Q (g e) - R.b 0 j • Q t)) (𝓝[>] (0:ℝ))
      (𝓝 ((∑ l, R.Y T j l • Q (L l)) + (R.b 0 j * R.psi 0 j) • (oneMore (Q t) - Q t))) := by
    refine tendsto_pi_nhds.mpr fun n => ?_
    simpa [Q,variation,react,Finset.sum_apply,div_eq_inv_mul] using h T ⟨ha,le_rfl⟩ o n
  simpa [Q,Function.comp_def,div_eq_inv_mul] using (f.continuous.tendsto _).comp hs

lemma Compare.step (h : Compare T o c R R' p m (N+1) f f')
    (A : RV T R) (B : RV T R') (e : VisibleEq T o R R' c)
    (ht : t.Dated) (ha : t.age < T) (hs : m+1 ≤ slots p t) (hn : tips t ≤ N) :
    ∃ j, p j = true ∧
      R.psi 0 j * (f (oneMore (R.D T t T o)) - f (R.D T t T o)) =
        c * (R'.psi 0 j * (f' (oneMore (R'.D T t T o)) - f' (R'.D T t T o))) := by
  obtain ⟨j,L,g,w⟩ := slot_exists ht ha (show 0 < slots p t by omega)
  have hm := h t ht ha (by omega) (by omega)
  have he := e.split 0 ⟨le_rfl,A.hT.le⟩ j
  have hl := (w.resp A).value ha f o
  have hr := ((w.resp B).value ha f' o).const_mul c
  have hlim := tendsto_nhds_unique_of_eventuallyEq hl hr (by
    filter_upwards [w.rep T ha] with u hu
    have hv := h (g u) hu.1 hu.2.1 (by rw [hu.2.2.2]; omega) (by rw [hu.2.2.1]; omega)
    rw [hv,hm,he]
    ring)
  have hy : (∑ l, R.Y T j l * f (R.D T (L l) T o)) =
      c * ∑ l, R'.Y T j l * f' (R'.D T (L l) T o) := by
    rw [Finset.mul_sum,e.Yeq A.hT j]
    refine Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨hd,heq,hn',hs'⟩ := w.rel l
    rw [h _ hd (heq.trans_lt ha) (by omega) (by omega)]
    ring
  refine ⟨j,w.ok,mul_left_cancel₀ (A.sys.bp 0 ⟨le_rfl,A.hT.le⟩ j).ne' ?_⟩
  rw [hy,← he] at hlim
  linear_combination hlim

def actBit (x z : ℝ) : (ℕ → ℝ) →L[ℝ] (ℕ → ℝ) :=
  (x-z) • ContinuousLinearMap.id ℝ _ + z • incr

lemma act_eval (x z : ℝ) (q : ℕ → ℝ) (n : ℕ) :
    actBit x z q n = (x-z)*q n + z*oneMore q n := rfl

lemma act_read (x z : ℝ) (q : ℕ → ℝ) (f : BitFn) :
    f (actBit x z q) = x * f q + z * (f (oneMore q) - f q) := by
  change f ((x-z) • q + z • oneMore q) = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

def raised (x z : ℝ) (f : BitFn) : ℕ → BitFn
  | 0 => f
  | m+1 => (raised x z f m).comp (actBit x z)

def acted (x z : ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, q => q
  | m+1, q => actBit x z (acted x z m q)

lemma acted_succ (x z : ℝ) (m : ℕ) (q : ℕ → ℝ) :
    acted x z m (actBit x z q) = acted x z (m+1) q := by
  induction m with
  | zero => rfl
  | succ m ih => rw [acted,ih]; rfl

lemma raised_apply (x z : ℝ) (f : BitFn) (m : ℕ) (q : ℕ → ℝ) :
    raised x z f m q = f (acted x z m q) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => rw [raised,ContinuousLinearMap.comp_apply,ih,acted_succ]

lemma Compare.raise (A : RV T R) (B : RV T R') (e : VisibleEq T o R R' c)
    (h : Compare T o c R R' p 0 (N+m) f f') {z z' : ℝ}
    (hz : ∀ j, p j = true → R.psi 0 j = z ∧ R'.psi 0 j = z') (x : ℝ) :
    Compare T o c R R' p m N (raised x z f m) (raised x z' f' m) := by
  induction m generalizing N with
  | zero => exact h
  | succ m ih =>
    rw [show N + (m+1) = N+1+m by omega] at h
    have g := ih h
    intro t ht ha hs hn
    obtain ⟨j,hj,hj'⟩ := g.step A B e ht ha hs hn
    rw [(hz j hj).1,(hz j hj).2] at hj'
    rw [raised,raised,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,act_read,
      act_read,hj',g t ht ha (by omega) (by omega)]
    ring

lemma acted_zero (z : ℝ) (m : ℕ) (q : ℕ → ℝ) (n : ℕ) (hn : n < m) :
    acted z z m q n = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [acted,act_eval,sub_self,zero_mul,zero_add]
    cases n with
    | zero => simp [oneMore]
    | succ n => rw [oneMore,ih _ (by omega),mul_zero]

lemma acted_pos {z x : ℝ} (hz : 0 < z) (hx : z < x) (m : ℕ)
    {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) (hp : 0 < q 0) :
    (∀ n, 0 ≤ acted x z m q n) ∧ (∀ n ≤ m, 0 < acted x z m q n) := by
  induction m with
  | zero => exact ⟨hq,fun n hn => by rw [Nat.eq_zero_of_le_zero hn]; exact hp⟩
  | succ m ih =>
    have hn : ∀ n, 0 ≤ z * oneMore (acted x z m q) n := by
      intro n
      exact mul_nonneg hz.le (by cases n with
        | zero => exact le_rfl
        | succ n => exact ih.1 n)
    simp only [acted,act_eval]
    refine ⟨fun n => add_nonneg (mul_nonneg (sub_pos.mpr hx).le (ih.1 n)) (hn n),?_⟩
    intro n h
    cases n with
    | zero =>
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hx) (ih.2 0 (Nat.zero_le _))) (hn 0)
    | succ n =>
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_pos.mpr hx).le (ih.1 _)) (mul_pos hz (ih.2 n (by omega)))


lemma repeat_label (j : σ) (hT : 0 < T) (m : ℕ) :
    ∃ t : Shape σ, t.Dated ∧ t.age < T ∧ tips t = m+1 ∧
      slots (fun l => decide (l=j)) t = m+1 := by
  induction m generalizing T with
  | zero => exact ⟨.tip j,trivial,hT,rfl,by simp [slots]⟩
  | succ m ih =>
    have h : 0 < T/2 := by linarith
    obtain ⟨t,hd,ha,ht,hs⟩ := ih h
    exact ⟨.node (T/2) t (.tip j),⟨ha,h,hd,trivial⟩,show T/2 < T by linarith,
      by rw [tips,ht]; rfl,by simp [slots,hs]⟩

variable {K : ℕ} {S : Finset ℕ}
lemma acted_read_zero (hmax : ∀ n ∈ S, n ≤ K) (z : ℝ) (q : ℕ → ℝ) :
    raised z z (readSet S) (K+1) q = 0 := by
  rw [raised_apply,read_apply]
  exact Finset.sum_eq_zero fun n hn => acted_zero _ _ _ _ (Nat.lt_succ_of_le (hmax n hn))

lemma acted_read_pos (hmem : K ∈ S) {z x : ℝ} (hz : 0 < z) (hx : z < x)
    {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) (hp : 0 < q 0) :
    0 < raised x z (readSet S) (K+1) q := by
  rw [raised_apply,read_apply]
  have h := acted_pos hz hx (K+1) hq hp
  exact Finset.sum_pos' (fun n _ => h.1 n) ⟨K,hmem,h.2 K (by omega)⟩


structure BitData (T : ℝ) (o : σ) (c : ℝ) (R R' : RecordModel σ) (K : ℕ) (S : Finset ℕ) : Prop where
  A : RV T R
  B : RV T R'
  hc : 0 < c
  e : VisibleEq T o R R' c
  hK : 1 ≤ K
  mem : K ∈ S
  mx : ∀ n ∈ S, n ≤ K
  start : ∀ p, Compare T o c R R' p 0 (2*K+2) (readSet S) (readSet S)

variable (H : BitData T o c R R' K S)
include H

lemma BitData.calibrate (j : σ) : R.psi 0 j = R'.psi 0 j := by
  let P := fun l => decide (l=j)
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,H.A.hT.le⟩
  obtain ⟨t,ht,ha,hn,hp⟩ := repeat_label j H.A.hT K
  have h := H.start P
  rw [show 2*K+2 = K+1+(K+1) by omega] at h
  have eq := fun x => Compare.raise (m := K+1) (N := K+1) H.A H.B H.e h
    (z := R.psi 0 j) (z' := R'.psi 0 j) (fun l hl => by
      have : l = j := of_decide_eq_true hl; subst l; exact ⟨rfl,rfl⟩)
    x t ht ha hp.ge hn.le
  have hT : T ∈ Ioc t.age T := ⟨ha,le_rfl⟩
  rcases lt_trichotomy (R.psi 0 j) (R'.psi 0 j) with hlt|heq|hgt
  · have he := eq (R'.psi 0 j)
    rw [acted_read_zero H.mx,mul_zero] at he
    have d := (H.A.Dspec ht ha).2
    exact False.elim ((acted_read_pos H.mem (H.A.positive _ h0 j) hlt
      (d.1 T (Ioc_subset_Icc_self hT) o) (d.2.1 T hT o)).ne' he)
  · exact heq
  · have he := eq (R.psi 0 j)
    rw [acted_read_zero H.mx] at he
    have d := (H.B.Dspec ht ha).2
    exact False.elim ((mul_pos H.hc (acted_read_pos H.mem (H.B.positive _ h0 j) hgt
      (d.1 T (Ioc_subset_Icc_self hT) o) (d.2.1 T hT o))).ne he)


lemma BitData.shift (m N : ℕ) (hm : N+m ≤ 2*K+2) :
    Compare T o c R R' (fun _ => true) m N (raised 1 1 (readSet S) m)
      (raised 1 1 (readSet S) m) := by
  induction m generalizing N with
  | zero =>
    intro t ht ha _ hn
    exact H.start (fun _ => true) _ ht ha (Nat.zero_le _) (by omega)
  | succ m ih =>
    have g := ih (N+1) (by omega)
    intro t ht ha hs hn
    obtain ⟨j,_,he⟩ := g.step H.A H.B H.e ht ha hs hn
    rw [← H.calibrate j,mul_left_comm c] at he
    have hh := mul_left_cancel₀ (H.A.positive 0 ⟨le_rfl,H.A.hT.le⟩ j).ne' he
    rw [raised,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,act_read,act_read]
    have h0 := g t ht ha (by omega) (by omega)
    linear_combination hh + h0

omit H in
lemma acted_shift (m : ℕ) (q : ℕ → ℝ) (n : ℕ) :
    acted 1 1 m q (m+n) = q n := by
  induction m with
  | zero => simp [acted]
  | succ m ih =>
    rw [acted,act_eval,sub_self,zero_mul,zero_add,one_mul,Nat.succ_add,oneMore,ih]

lemma BitData.read0 (q : ℕ → ℝ) :
    raised 1 1 (readSet S) K q = q 0 := by
  rw [raised_apply,read_apply,Finset.sum_eq_single K]
  · exact acted_shift K q 0
  · intro n hn h
    exact acted_zero _ _ _ _ (lt_of_le_of_ne (H.mx n hn) h)
  · exact fun h => (h H.mem).elim

lemma BitData.read1 (q : ℕ → ℝ) :
    raised 1 1 (readSet S) (K-1) q = q 1 + if K-1 ∈ S then q 0 else 0 := by
  have hk := H.hK
  rw [raised_apply,read_apply,← Finset.add_sum_erase _ _ H.mem]
  have h1 : acted 1 1 (K-1) q K = q 1 := by
    simpa [Nat.sub_add_cancel hk] using acted_shift (K-1) q 1
  rw [h1]
  congr 1
  by_cases hmem : K-1 ∈ S
  · rw [if_pos hmem,Finset.sum_eq_single (K-1)]
    · exact acted_shift (K-1) q 0
    · intro n hn h
      have hm := H.mx n (Finset.mem_of_mem_erase hn)
      have hne := Finset.ne_of_mem_erase hn
      exact acted_zero _ _ _ _ (by omega)
    · exact fun h => (h (Finset.mem_erase.mpr ⟨by omega,hmem⟩)).elim
  · rw [if_neg hmem]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hm := H.mx n (Finset.mem_of_mem_erase hn)
    have hne := Finset.ne_of_mem_erase hn
    have hne' : n ≠ K-1 := fun he => hmem (he ▸ Finset.mem_of_mem_erase hn)
    exact acted_zero _ _ _ _ (by omega)

lemma BitData.separate (ht : t.Dated) (ha : t.age < T) (h1 : K ≤ tips t) (h2 : tips t ≤ K+2) :
    R.D T t T o 0 = c * R'.D T t T o 0 ∧ R.D T t T o 1 = c * R'.D T t T o 1 := by
  have h := H.shift K (K+2) (by omega) _ ht ha (by rwa [slots_all]) h2
  have h' := H.shift (K-1) (K+2) (by omega) _ ht ha (by rw [slots_all]; omega) h2
  rw [H.read0,H.read0] at h
  rw [H.read1,H.read1] at h'
  refine ⟨h,?_⟩
  rw [h] at h'
  split_ifs at h' <;> linarith


omit H in
lemma Response.zero_limit (h : Response T R j t L g) (ha : t.age < T) (o : σ) (n : ℕ) :
    Tendsto (fun e => R.D T (g e) T o n) (𝓝[>] 0) (𝓝 (R.b 0 j * R.D T t T o n)) := by
  have hs := ((h T ⟨ha,le_rfl⟩ o n).mul (tendsto_id.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))).add_const (R.b 0 j * R.D T t T o n)
  rw [mul_zero,zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  simp only [variation,id,div_mul_cancel₀ _ (show (0:ℝ) < e from he).ne',sub_add_cancel]

lemma BitData.small (ht : t.Dated) (ha : t.age < T) (hn : tips t ≤ 3) :
    R.D T t T o 0 = c * R'.D T t T o 0 ∧ R.D T t T o 1 = c * R'.D T t T o 1 := by
  have hk := H.hK
  have aux : ∀ m : ℕ, ∀ (q : Shape σ), q.Dated → q.age < T → K ≤ tips q + m → tips q ≤ K+2 →
      ∀ n ≤ 1, R.D T q T o n = c * R'.D T q T o n := by
    intro m
    induction m with
    | zero =>
      intro q hd he h1 h2 n hn
      have hh := H.separate hd he h1 h2
      interval_cases n
      · exact hh.1
      · exact hh.2
    | succ m ih =>
      intro q hd he h1 h2 n hn
      by_cases hs : K ≤ tips q
      · exact ih q hd he (by omega) h2 n hn
      have hpos : 0 < slots (fun _ => true) q := by
        rw [slots_all]
        suffices ∀ t : Shape σ, 0 < tips t from this q
        intro t
        induction t with
        | tip => exact Nat.zero_lt_one
        | node _ _ _ hl hr => rw [tips]; omega
      obtain ⟨j,L,g,w⟩ := slot_exists hd he hpos
      have hh := tendsto_nhds_unique_of_eventuallyEq ((w.resp H.A).zero_limit he o n)
        (((w.resp H.B).zero_limit he o n).const_mul c) (by
          filter_upwards [w.rep T he] with e h
          exact ih (g e) h.1 h.2.1 (by rw [h.2.2.1]; omega) (by rw [h.2.2.1]; omega) n hn)
      have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,H.A.hT.le⟩
      rw [← H.e.split 0 h0 j,mul_left_comm c] at hh
      exact mul_left_cancel₀ (H.A.sys.bp 0 h0 j).ne' hh
  have hh := aux K t ht ha (by omega) (by omega)
  exact ⟨hh 0 (by omega),hh 1 le_rfl⟩

end Tests




section NormCounts
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

variable {o : σ} {K : ℕ} {S : Finset ℕ} {c : ℝ} {t : Shape σ} {x : ℝ}

def RecordModel.gap (R : RecordModel σ) (T x : ℝ) (i : σ) := (R.E x i - R.P T x i 0) / R.s x i
def RecordModel.first (R : RecordModel σ) (T x : ℝ) (i : σ) := R.P T x i 1 / R.s x i
def RecordModel.C (R : RecordModel σ) (T x : ℝ) (i : σ) := 2 * R.b x i * R.gap T x i + R.psi x i
def RecordModel.J (R : RecordModel σ) (T x : ℝ) (i : σ) := 2 * R.b x i * R.first T x i + R.psi x i
def RecordModel.diagZ (R : RecordModel σ) (T x : ℝ) (i : σ) := - R.b x i - R.C T x i
def RecordModel.Z (R : RecordModel σ) (T : ℝ) := gen (R.diagZ T) R.a
def RecordModel.normD (R : RecordModel σ) (T : ℝ) (t : Shape σ) (n : ℕ) (x : ℝ) (i : σ) :=
  R.D T t x i n / R.s x i

variable (A : RV T R)
include A

lemma RV.norm_ode {v : ℝ → σ → ℝ} {w : ℝ} (hu : 0 ≤ u) (hx : x ∈ Icc u T) (i : σ)
    (h : HasDerivWithinAt (fun y => v y i)
      (-(R.dem.lam x i + R.dem.mu x i) * v x i + 2*R.dem.lam x i * R.P T x i 0 * v x i +
       switching (R.dem.q x) (v x) i - R.psi x i * v x i + w) (Icc u T) x) :
    HasDerivWithinAt (fun y => v y i / R.s y i)
      (R.diagZ T x i * (v x i / R.s x i) + switching (R.a x) (fun j => v x j / R.s x j) i +
        w / R.s x i) (Icc u T) x := by
  have hs := fun l => (A.surv x (Icc_subset_Icc hu le_rfl hx) l).ne'
  have he := (A.empty.2 x (Icc_subset_Icc hu le_rfl hx) i).mono (Icc_subset_Icc hu le_rfl)
  refine (h.div (he.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (R.a x) (fun j => v x j / R.s x j) i =
      switching (R.dem.q x) (v x) i / R.s x i +
        v x i * switching (R.dem.q x) (R.E x) i / R.s x i ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hi := hs i
    have hj := hs j
    simp only [RecordModel.a,seenSwitch,RecordModel.s] at *
    field_simp
    ring
  rw [h1]
  have hi := hs i
  simp only [RecordModel.diagZ,RecordModel.C,RecordModel.gap,RecordModel.b,seenSplit,RecordModel.s] at hi ⊢
  field_simp
  ring

lemma RV.norm0 (ht : t.Dated) (ha : t.age < T) : Lin T (R.Z T) t.age (R.normD T t 0) := by
  intro x hx i
  have h := A.norm_ode (v := fun y j => R.D T t y j 0) (w := 0) (Tree.age_nonneg _ ht) hx i
    (((A.Dedge ht ha) x hx i 0).congr_deriv (by simp [joinCounts,oneMore]; ring))
  refine h.congr_deriv ?_
  rw [RecordModel.Z,gen_sum]
  simp [RecordModel.normD]
  rfl

lemma RV.norm1 (ht : t.Dated) (ha : t.age < T) (hx : x ∈ Icc t.age T) (i : σ) :
    HasDerivWithinAt (fun y => R.normD T t 1 y i)
      (R.diagZ T x i * R.normD T t 1 x i + switching (R.a x) (R.normD T t 1 x) i +
        R.J T x i * R.normD T t 0 x i) (Icc t.age T) x := by
  have h := A.norm_ode (v := fun y j => R.D T t y j 1)
    (w := (2 * R.dem.lam x i * R.P T x i 1 + R.psi x i) * R.D T t x i 0)
    (Tree.age_nonneg _ ht) hx i (((A.Dedge ht ha) x hx i 1).congr_deriv (by
      simp [joinCounts,oneMore,Finset.sum_range_succ]; ring))
  refine h.congr_deriv ?_
  have hi := (A.surv _ (Icc_subset_Icc (Tree.age_nonneg _ ht) le_rfl hx) i).ne'
  unfold RecordModel.normD
  simp only [RecordModel.J,RecordModel.first,RecordModel.b,seenSplit,RecordModel.s,RecordModel.normD] at hi ⊢
  field_simp

lemma RV.norm_seen (ht : t.Dated) (ha : t.age < T) :
    IsSeen T R.b (R.Z T) t (R.normD T t 0) := by
  induction t with
  | tip j =>
    refine ⟨fun i => ?_,A.norm0 ht ha⟩
    rw [RecordModel.normD,A.Dtip,A.s0,if_pos rfl]
    split_ifs <;> simp [(A.sampling i).1.ne']
  | node u l q ihl ihq =>
    refine ⟨⟨_,_,ihl ht.2.2.1 (ht.1.trans ha),ihq ht.2.2.2 (ht.2.1.trans ha),
      fun i => ?_⟩,A.norm0 ht ha⟩
    have hi : 1 - R.E u i ≠ 0 := (A.surv u ⟨Tree.age_nonneg _ ht,ha.le⟩ i).ne'
    simp only [RecordModel.normD,A.Dnode ht ha,joinCounts,zero_add,Finset.sum_range_one,
      Nat.sub_zero,RecordModel.b,seenSplit,RecordModel.s]
    field_simp

lemma RV.fdZ : ∃ U W, Fd T R.b (R.Z T) U W := by
  refine A.fd (gen_cont (fun i => (A.sys.bc i).neg.sub ?_) A.sys.ac)
  have hc : ContinuousOn (fun x => R.gap T x i) (Icc 0 T) :=
    ((A.empty.cont i).sub (fun x hx => (A.Pspec.2 x hx i 0).continuousWithinAt)).div
      (continuousOn_const.sub (A.empty.cont i)) (fun x hx => (A.surv _ hx i).ne')
  exact ((continuousOn_const.mul (A.sys.bc i)).mul hc).add (A.continuous i)


lemma RV.norm_pos (i : σ) (hx : x ∈ Icc 0 T) : 0 < R.normD T (.tip i) 0 x i := by
  refine div_pos ?_ (A.surv _ hx i)
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,A.Dtip,if_pos rfl,if_pos rfl]; exact (A.sampling i).1
  · exact (A.Dspec (t := .tip i) trivial A.hT).2.2.1 x ⟨h,hx.2⟩ i

omit A in
lemma norm_der_eq {f g : ℝ → ℝ} {v w : ℝ} (ht : 0 < T) (hx : x ∈ Icc 0 T)
    (h : HasDerivWithinAt f v (Icc 0 T) x) (h' : HasDerivWithinAt g w (Icc 0 T) x)
    (he : ∀ y ∈ Icc 0 T, f y = g y) : v = w := by
  rw [← h.derivWithin (uniqueDiffOn_Icc ht x hx),← h'.derivWithin (uniqueDiffOn_Icc ht x hx)]
  exact derivWithin_congr he (he _ hx)

omit A in
lemma VisibleEq.switch {o : σ} (e : VisibleEq T o R R' c) (hx : x ∈ Icc 0 T)
    (v : σ → ℝ) (i : σ) : switching (R.a x) v i = switching (R'.a x) v i := by
  exact Finset.sum_congr rfl fun j hj => by rw [e.sw x hx i j (Finset.ne_of_mem_erase hj).symm]

omit A in
lemma BitData.eq0 (H : BitData T o c R R' K S) (j : σ) (hx : x ∈ Icc 0 T) (i : σ) :
    R.normD T (.tip j) 0 x i = R'.normD T (.tip j) 0 x i := by
  obtain ⟨U,W,h⟩ := H.A.fdZ
  obtain ⟨U',W',h'⟩ := H.B.fdZ
  have hv := rigid_ratio H.B h h' one_pos o (by
    intro t ht ha hn
    refine ⟨_,_,H.A.norm_seen ht ha,H.B.norm_seen ht ha,?_⟩
    rw [one_mul,RecordModel.normD,RecordModel.normD,(H.small ht ha hn).1,H.e.scale]
    exact mul_div_mul_left _ _ H.hc.ne') x hx i j
  have hd : (LostLineages.Tree.tip j).Dated := trivial
  rw [H.e.split x hx i] at hv
  rw [seen_tip h (H.A.norm_seen hd H.A.hT) x hx i,seen_tip h' (H.B.norm_seen hd H.B.hT) x hx i]
  exact mul_left_cancel₀ (H.B.sys.bp x hx i).ne' hv


omit A in
lemma BitData.eqC (H : BitData T o c R R' K S) (hx : x ∈ Icc 0 T) (i : σ) :
    R.C T x i = R'.C T x i := by
  have hd : (LostLineages.Tree.tip i).Dated := trivial
  have hh := norm_der_eq H.A.hT hx (H.A.norm0 hd H.A.hT x hx i)
    (H.B.norm0 hd H.B.hT x hx i) (fun _ hy => H.eq0 i hy i)
  rw [RecordModel.Z,RecordModel.Z,gen_sum,gen_sum,H.e.switch hx,
    show R.normD T (.tip i) 0 x = _ from funext (H.eq0 i hx),
    RecordModel.diagZ,RecordModel.diagZ,H.e.split x hx i] at hh
  apply mul_right_cancel₀ (H.B.norm_pos i hx).ne'
  linarith

omit A in
lemma BitData.eqJ_of_one (H : BitData T o c R R' K S)
    (h1 : ∀ j, ∀ y ∈ Icc 0 T, ∀ l, R.normD T (.tip j) 1 y l = R'.normD T (.tip j) 1 y l)
    (hx : x ∈ Icc 0 T) (i : σ) : R.J T x i = R'.J T x i := by
  have hd : (LostLineages.Tree.tip i).Dated := trivial
  have hh := norm_der_eq H.A.hT hx (H.A.norm1 hd H.A.hT hx i)
    (H.B.norm1 hd H.B.hT hx i) (fun _ hy => h1 i _ hy i)
  rw [H.e.switch hx,show R.normD T (.tip i) 1 x = _ from funext (h1 i x hx),
    H.eq0 i hx i,RecordModel.diagZ,RecordModel.diagZ,H.e.split x hx i,H.eqC hx i] at hh
  exact mul_right_cancel₀ (H.B.norm_pos i hx).ne' (add_left_cancel hh)

end NormCounts




section Cluster
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

variable {o : σ} {K : ℕ} {S : Finset ℕ} {c : ℝ} {t : Shape σ} {x : ℝ}

variable {w : σ → ℝ} {y : ℝ} {i j l : σ}

def prTree (x : ℝ) (j k : σ) : Shape σ :=
  .node x (.tip j) (.tip k)

def trTree (x y : ℝ) (l j k : σ) : Shape σ :=
  .node x (prTree y j k) (.tip l)

def mixD (w : σ → ℝ) (D : σ → σ → Counts σ) : Counts σ :=
  fun v i n => ∑ j, w j * ∑ k, w k * D j k v i n

def RecordModel.pairD (R : RecordModel σ) (T : ℝ) (w : σ → ℝ) (x : ℝ) :=
  mixD w (fun j k => R.D T (prTree x j k))

def RecordModel.trD (R : RecordModel σ) (T : ℝ) (w : σ → ℝ) (x y : ℝ) (l : σ) :=
  mixD w (fun j k => R.D T (trTree x y l j k))

lemma mix_branch {p : σ → σ → Counts σ} (h : ∀ j k, R.branch T u (p j k)) (w : σ → ℝ) :
    R.branch T u (mixD w p) :=
  branch_sum (L := fun j v i n => ∑ k, w k * p j k v i n)
    (fun j => branch_sum (h j) w) w

lemma pr_dated (hx : 0 < x) (j k : σ) : (prTree x j k).Dated := ⟨hx,hx,trivial,trivial⟩

lemma tr_dated (hy : y ∈ Ioo 0 x) (l j k : σ) : (trTree x y l j k).Dated :=
  ⟨hy.2,hy.1.trans hy.2,pr_dated hy.1 j k,trivial⟩

variable (A : RV T R)
include A

lemma RV.pair_branch (hx : x ∈ Ioo 0 T) (w : σ → ℝ) : R.branch T x (R.pairD T w x) :=
  mix_branch (fun j k => A.Dedge (t := prTree x j k) (pr_dated hx.1 j k) hx.2) w

lemma RV.tr_branch (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 x) (w : σ → ℝ) (l : σ) :
    R.branch T x (R.trD T w x y l) :=
  mix_branch (fun j k => A.Dedge (t := trTree x y l j k) (tr_dated hy l j k) hx.2) w

lemma RV.pair_in (hx : x ∈ Ioo 0 T) (w : σ → ℝ) (i : σ) (n : ℕ) :
    R.pairD T w x x i n = R.dem.lam x i * joinCounts
      (fun m => ∑ j, w j * R.D T (.tip j) x i m)
      (fun m => ∑ j, w j * R.D T (.tip j) x i m) n := by
  unfold RecordModel.pairD mixD
  simp only [prTree,A.Dnode (pr_dated hx.1 _ _) hx.2,joinCounts,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun m _ => by ring

lemma RV.tr_in (hx : x ∈ Ioo 0 T) (hy : y ∈ Ioo 0 x) (w : σ → ℝ) (l i : σ) (n : ℕ) :
    R.trD T w x y l x i n = R.dem.lam x i *
      joinCounts (R.pairD T w y x i) (R.D T (.tip l) x i) n := by
  unfold RecordModel.pairD RecordModel.trD mixD
  simp only [trTree,A.Dnode (tr_dated hy _ _ _) hx.2,joinCounts,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := Finset.range (n+1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun m _ => by ring


set_option maxHeartbeats 600000 in
lemma RV.transport_to {x : ℝ} (N : ℕ) {s : ℝ → ℝ} {D' : ℝ → Counts σ} {v : ℝ}
    (hu : 0 ≤ u) (hv : v ∈ Icc u T) (h : R.branch T u D)
    (hs : Tendsto s (𝓝[<] x) (𝓝 u))
    (hb : ∀ᶠ e in 𝓝[<] x, s e ∈ Icc 0 v ∧ R.branch T (s e) (D' e))
    (hd : ∀ i n, n ≤ N → Tendsto (fun e => D' e (s e) i n) (𝓝[<] x) (𝓝 (D u i n)))
    (i : σ) :
    Tendsto (fun e => D' e v i N) (𝓝[<] x) (𝓝 (D v i N)) := by

  obtain ⟨U,W,_,hU,hW,huw⟩ := fund A.hT.le (A.mat_cont N)
  have hrep := fun {a} {G : Counts σ} (ha : 0 ≤ a) (he : R.branch T a G) (ht : v ∈ Icc a T) =>
    lin_rep ha (A.mat_cont N) hU (fun x hx => (huw x hx).2) (count_lin he N) v ht (i,Fin.last N)
  have hsc : Tendsto s (𝓝[<] x) (𝓝[Icc 0 T] u) := tendsto_nhdsWithin_iff.mpr
    ⟨hs,hb.mono fun e he => ⟨he.1.1,he.1.2.trans hv.2⟩⟩
  change Tendsto _ _ (𝓝 (D v i (Fin.last N).val))
  rw [hrep hu h hv]
  have ht : Tendsto (fun e => ∑ q : CountIx σ N,
      (U v * W (s e)) (i,Fin.last N) q * D' e (s e) q.1 q.2.val) (𝓝[<] x)
      (𝓝 (∑ q : CountIx σ N, (U v * W u) (i,Fin.last N) q * D u q.1 q.2.val)) := by
    refine tendsto_finsetSum _ fun q _ => Tendsto.mul ?_ (hd q.1 q.2.val (Nat.le_of_lt_succ q.2.isLt))
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _ => tendsto_const_nhds.mul
      ((hW l q u ⟨hu,hv.1.trans hv.2⟩).tendsto.comp hsc)
  exact ht.congr' (hb.mono fun e he => (hrep he.1.1 he.2 ⟨he.1.2,hv.2⟩).symm)



lemma RV.pair_lim (hx : x ∈ Ioo 0 T) (w : σ → ℝ) (i : σ) (n : ℕ) :
    Tendsto (fun y => R.pairD T w y x i n) (𝓝[<] x) (𝓝 (R.pairD T w x x i n)) := by
  have hsub : 𝓝[<] x ≤ 𝓝[Icc 0 T] x := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact ⟨hy.1.le,hy.2.le.trans hx.2.le⟩
  have ht := Ioo_subset_Icc_self hx
  have hd : ∀ j k m, Tendsto (fun y => R.D T (.tip j) y k m) (𝓝[<] x)
      (𝓝 (R.D T (.tip j) x k m)) := fun j k m =>
    (((A.Dedge (t := .tip j) trivial A.hT) x ht k m).continuousWithinAt.tendsto).mono_left hsub
  refine A.transport_to n (x := x) (s := id) (D' := fun y => R.pairD T w y) hx.1.le
    ⟨le_rfl,hx.2.le⟩ (A.pair_branch hx w) nhdsWithin_le_nhds ?_ ?_ i
  · filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact ⟨Ioo_subset_Icc_self hy,A.pair_branch ⟨hy.1,hy.2.trans hx.2⟩ w⟩
  intro k m _
  rw [A.pair_in hx]
  have hc := ((A.valid.lam_cont k) x ht).tendsto.mono_left hsub
  have hsum := fun m => tendsto_finsetSum (Finset.univ : Finset σ)
    (fun j _ => (hd j k m).const_mul (w j))
  refine (hc.mul (tendsto_finsetSum (Finset.range (m+1)) (fun l _ =>
    (hsum l).mul (hsum (m-l))))).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
  exact (A.pair_in ⟨hy.1,hy.2.trans hx.2⟩ w k m).symm


def Select (T : ℝ) (R : RecordModel σ) (w : σ → ℝ) (x : ℝ) (i : σ) :=
  ∀ m, ∑ j, w j * R.normD T (.tip j) 0 x m = if m = i then 1 else 0

lemma RV.select (hx : x ∈ Ioo 0 T) (i : σ) : ∃ w, Select T R w x i := by
  obtain ⟨U,W,h⟩ := A.fdZ
  refine ⟨fun j => W x j i,fun m => ?_⟩
  have he := congrArg (fun Z : Matrix σ σ ℝ => Z m i) (h.UW x (Ioo_subset_Icc_self hx))
  simp only [Matrix.mul_apply,Matrix.one_apply] at he
  rw [← he]
  exact Finset.sum_congr rfl fun j _ => by
    rw [seen_tip h (A.norm_seen (t := .tip j) trivial A.hT) x (Ioo_subset_Icc_self hx),mul_comm]

lemma RV.pair_values (hx : x ∈ Ioo 0 T) (hw : Select T R w x i) (m : σ) :
    (R.pairD T w x x m 0 = if m = i then R.dem.lam x m * (R.s x m)^2 else 0) ∧
    (m ≠ i → R.pairD T w x x m 1 = 0) := by
  have hs : (∑ j, w j * R.D T (.tip j) x m 0) = (if m = i then 1 else 0) * R.s x m := by
    rw [← hw m,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RecordModel.normD,mul_assoc,div_mul_cancel₀ _ (A.surv _ (Ioo_subset_Icc_self hx) m).ne']
  rw [A.pair_in hx,A.pair_in hx]
  by_cases he : m = i
  · subst m; simp [joinCounts,hs,pow_two]
  · simp [joinCounts,Finset.sum_range_succ,hs,he]

lemma RV.pair_pos (hx : x ∈ Ioo 0 T) (hw : Select T R w x i) (o : σ) :
    0 < R.pairD T w x T o 0 := by
  have he := A.pair_branch hx w
  have hl : Lin T (R.Z T) x (fun y m => R.pairD T w x y m 0 / R.s y m) := by
    intro y hy m
    have h := A.norm_ode (v := fun y m => R.pairD T w x y m 0) (w := 0) hx.1.le hy m
      ((he y hy m 0).congr_deriv (by simp [joinCounts,oneMore]; ring))
    refine h.congr_deriv ?_
    rw [RecordModel.Z,gen_sum]
    simp
  obtain ⟨U,W,h⟩ := A.fdZ
  have hp := lin_rep hx.1.le h.N_cont h.U_lin h.UW hl T ⟨hx.2.le,le_rfl⟩ o
  rw [Finset.sum_eq_single i] at hp
  · rw [(A.pair_values hx hw i).1,if_pos rfl] at hp
    have hv := A.stem h o i x ⟨hx.1.le,hx.2⟩
    have hs := A.surv x (Ioo_subset_Icc_self hx) i
    have hlam := A.valid.lam_pos x (Ioo_subset_Icc_self hx) i
    have hT := A.surv T ⟨A.hT.le,le_rfl⟩ o
    rw [div_eq_iff hT.ne'] at hp
    rw [hp]; positivity
  · intro m _ hmi
    rw [(A.pair_values hx hw m).1,if_neg hmi,zero_div,mul_zero]
  · simp

def RecordModel.subD (R : RecordModel σ) (T : ℝ) (w : σ → ℝ) (x y : ℝ) (i l : σ) : Counts σ :=
  fun v m n => R.trD T w x y l v m n -
    R.V T l i x 0 * R.pairD T w x v m n

lemma RV.sub_lim (hx : x ∈ Ioo 0 T) (hw : Select T R w x i) (l o : σ) :
    Tendsto (fun y => R.subD T w x y i l T o 1) (𝓝[<] x)
      (𝓝 (R.V T l i x 1 * R.pairD T w x T o 0)) := by
  let P := R.pairD T w x
  let G : Counts σ := fun v m n => R.V T l i x 1 * oneMore (P v m) n
  have hp := A.pair_branch hx w
  have hg : R.branch T x G := by
    unfold G P
    simpa only [zero_mul,add_zero] using
      branch_lin (branch_more hp) hp (R.V T l i x 1) 0
  refine A.transport_to 1 (x := x) (s := fun _ => x) (D' := fun y => R.subD T w x y i l)
    hx.1.le ⟨hx.2.le,le_rfl⟩ hg tendsto_const_nhds ?_ ?_ o
  · filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    refine ⟨Ioo_subset_Icc_self hx,?_⟩
    unfold RecordModel.subD
    simpa only [one_mul,neg_mul,← sub_eq_add_neg] using
      branch_lin (A.tr_branch hx hy w l) hp 1 (-R.V T l i x 0)
  intro m n hn
  have htr : Tendsto (fun y => R.trD T w x y l x m n) (𝓝[<] x)
      (𝓝 (R.dem.lam x m * joinCounts (P x m) (R.D T (.tip l) x m) n)) := by
    refine ((tendsto_finsetSum (Finset.range (n+1)) fun k _ =>
      (A.pair_lim hx w m k).mul_const (R.D T (.tip l) x m (n-k))).const_mul
      (R.dem.lam x m)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact (A.tr_in hx hy w l m n).symm
  have he : R.dem.lam x m * joinCounts (P x m) (R.D T (.tip l) x m) n -
      R.V T l i x 0 * P x m n = G x m n := by
    unfold G P RecordModel.V
    by_cases h : m = i
    · subst m
      interval_cases n <;> simp [joinCounts,oneMore,Finset.sum_range_succ] <;> ring
    · obtain ⟨h0,h1⟩ := A.pair_values hx hw m
      interval_cases n <;> simp [joinCounts,oneMore,Finset.sum_range_succ,h0,h1 h,h]
  rw [← he]
  exact htr.sub_const _


lemma RV.Vnorm (hx : x ∈ Icc 0 T) (i l : σ) (n : ℕ) :
    R.V T l i x n = R.b x i * R.normD T (.tip l) n x i := by
  change R.dem.lam x i * _ = R.dem.lam x i * R.s x i * (_ / R.s x i)
  have := (A.surv _ hx i).ne'
  field_simp

omit A in
lemma mixD_eq {p : σ → σ → Shape σ} (H : BitData T o c R R' K S)
    (hd : ∀ j k, (p j k).Dated) (ha : ∀ j k, (p j k).age < T)
    (hn : ∀ j k, tips (p j k) ≤ 3) (w : σ → ℝ) (n : ℕ) (h : n ≤ 1) :
    mixD w (fun j k => R.D T (p j k)) T o n =
      c * mixD w (fun j k => R'.D T (p j k)) T o n := by
  unfold mixD
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hh := H.small (hd j k) (ha j k) (hn j k)
  interval_cases n
  · rw [hh.1]; ring
  · rw [hh.2]; ring

omit A in
lemma BitData.eq1_inner (H : BitData T o c R R' K S) (l : σ) (hx : x ∈ Ioo 0 T) (i : σ) :
    R.normD T (.tip l) 1 x i = R'.normD T (.tip l) 1 x i := by
  obtain ⟨w,hw⟩ := H.A.select hx i
  have hw' : Select T R' w x i := by
    intro m
    simp_rw [← H.eq0 _ (Ioo_subset_Icc_self hx)]
    exact hw m
  have ep : ∀ n ≤ 1, R.pairD T w x T o n = c * R'.pairD T w x T o n :=
    mixD_eq (p := prTree x) H (pr_dated hx.1) (fun _ _ => hx.2) (fun _ _ => by
      simp [prTree,tips]) w
  have h := Ioo_subset_Icc_self hx
  have h0 : R.V T l i x 0 = R'.V T l i x 0 := by
    rw [H.A.Vnorm h,H.B.Vnorm h,H.eq0 _ h,H.e.split x h]
  have he := tendsto_nhds_unique_of_eventuallyEq (H.A.sub_lim hx hw l o)
    ((H.B.sub_lim hx hw' l o).const_mul c) (by
      filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
      have eq : R.trD T w x y l T o 1 = c * R'.trD T w x y l T o 1 :=
        mixD_eq (p := trTree x y l) H (tr_dated hy l) (fun _ _ => hx.2)
          (fun _ _ => by simp [trTree,prTree,tips]) w 1 le_rfl
      unfold RecordModel.subD
      rw [ep 1 le_rfl,eq,h0]
      ring)
  rw [mul_left_comm c,← ep 0 (by omega)] at he
  have hh := mul_right_cancel₀ (H.A.pair_pos hx hw o).ne' he
  rw [H.A.Vnorm h,H.B.Vnorm h,H.e.split x h] at hh
  exact mul_left_cancel₀ (H.B.sys.bp _ h i).ne' hh

lemma RV.norm_cont (l : σ) (n : ℕ) (i : σ) :
    ContinuousOn (fun x => R.normD T (.tip l) n x i) (Icc 0 T) := by
  have hd := A.Dedge (t := .tip l) trivial A.hT
  exact ContinuousOn.div (fun x hx => (hd x hx i n).continuousWithinAt)
    (continuousOn_const.sub (A.empty.cont i)) (fun y hy => (A.surv _ hy i).ne')

omit A in
lemma BitData.eq1 (H : BitData T o c R R' K S) (l : σ) (x : ℝ) (hx : x ∈ Icc 0 T) (i : σ) :
    R.normD T (.tip l) 1 x i = R'.normD T (.tip l) 1 x i := by
  have h : EqOn (fun x => R.normD T (.tip l) 1 x i) (fun x => R'.normD T (.tip l) 1 x i)
      (Ioo 0 T) := fun _ hy => H.eq1_inner l hy i
  exact h.of_subset_closure (H.A.norm_cont l 1 i) (H.B.norm_cont l 1 i) Ioo_subset_Icc_self
    (by rw [closure_Ioo H.A.hT.ne]) hx

omit A in
lemma BitData.eqJ (H : BitData T o c R R' K S) (hx : x ∈ Icc 0 T) (i : σ) :
    R.J T x i = R'.J T x i := H.eqJ_of_one H.eq1 hx i

end Cluster


section Eliminate
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

variable {o : σ} {K : ℕ} {S : Finset ℕ} {c : ℝ} {t : Shape σ} {x : ℝ}

def RecordModel.delta (R : RecordModel σ) (T x : ℝ) (i : σ) := R.first T x i - R.gap T x i

variable (A : RV T R)
include A

lemma RV.gap_der (hx : x ∈ Icc 0 T) (i : σ) :
    HasDerivWithinAt (fun y => R.gap T y i)
      (R.diagZ T x i * R.gap T x i + switching (R.a x) (R.gap T x) i +
        (R.b x i * R.gap T x i ^ 2 + R.psi x i * lossOdds R.E x i)) (Icc 0 T) x := by
  have he := A.empty.2 x hx i
  have hp := A.Pspec.2 x hx i 0
  have hd := A.norm_ode (v := fun y j => R.E y j - R.P T y j 0)
    (w := R.dem.lam x i * (R.E x i - R.P T x i 0)^2 + R.psi x i * R.E x i)
    le_rfl hx i ((he.sub hp).congr_deriv (by
      rw [switching_sub (R.dem.q x) (R.E x) (fun j => R.P T x j 0)]
      simp [joinCounts,oneMore]; ring))
  refine hd.congr_deriv ?_
  unfold RecordModel.gap
  congr 1
  have hi := (A.surv _ hx i).ne'
  simp only [RecordModel.b,seenSplit,RecordModel.s,lossOdds] at hi ⊢
  field_simp

lemma RV.first_der (hx : x ∈ Icc 0 T) (i : σ) :
    HasDerivWithinAt (fun y => R.first T y i)
      (R.diagZ T x i * R.first T x i + switching (R.a x) (R.first T x) i +
        R.psi x i * (lossOdds R.E x i - R.gap T x i)) (Icc 0 T) x := by
  have hd := A.norm_ode (v := fun y j => R.P T y j 1) (w := R.psi x i * R.P T x i 0)
    le_rfl hx i ((A.Pspec.2 x hx i 1).congr_deriv (by
      simp [joinCounts,oneMore,Finset.sum_range_succ]; ring))
  refine hd.congr_deriv ?_
  unfold RecordModel.first
  congr 1
  have hi := (A.surv _ hx i).ne'
  simp only [RecordModel.gap,RecordModel.s,lossOdds] at hi ⊢
  field_simp
  ring

lemma RV.delta_der (hx : x ∈ Icc 0 T) (i : σ) :
    HasDerivWithinAt (fun y => R.delta T y i)
      (R.diagZ T x i * R.delta T x i + switching (R.a x) (R.delta T x) i -
        (R.b x i * R.gap T x i ^ 2 + R.psi x i * R.gap T x i)) (Icc 0 T) x := by
  refine ((A.first_der hx i).sub (A.gap_der hx i)).congr_deriv ?_
  unfold RecordModel.delta
  rw [switching_sub (R.a x) (R.first T x) (R.gap T x)]
  ring

omit A in
lemma delta_rel (R : RecordModel σ) (T x : ℝ) (i : σ) :
    2 * R.b x i * R.delta T x i = R.J T x i - R.C T x i := by
  unfold RecordModel.delta RecordModel.J RecordModel.C
  ring

omit A in
lemma square_rel (R : RecordModel σ) (T x : ℝ) (i : σ) :
    R.psi x i ^ 2 = R.C T x i ^ 2 -
      4 * R.b x i * (R.b x i * R.gap T x i ^ 2 + R.psi x i * R.gap T x i) := by
  unfold RecordModel.C
  ring

end Eliminate

section Identification
open Topology

variable {T : ℝ} {R R' : RecordModel σ} {u : ℝ} {D G : Counts σ}

variable {o : σ} {K : ℕ} {S : Finset ℕ} {c : ℝ} {t : Shape σ} {x : ℝ}

variable (H : BitData T o c R R' K S)
include H

lemma BitData.eq_delta (hx : x ∈ Icc 0 T) (i : σ) :
    R.delta T x i = R'.delta T x i := by
  apply mul_left_cancel₀ (mul_pos (show (0:ℝ) < 2 by norm_num) (H.A.sys.bp _ hx i)).ne'
  rw [delta_rel,H.eqJ hx,H.eqC hx,H.e.split x hx,delta_rel]

lemma BitData.eq_diag (hx : x ∈ Icc 0 T) (i : σ) :
    R.diagZ T x i = R'.diagZ T x i := by
  rw [RecordModel.diagZ,RecordModel.diagZ,H.e.split x hx,H.eqC hx]

lemma BitData.eq_psi (hx : x ∈ Icc 0 T) (i : σ) : R.psi x i = R'.psi x i := by
  have h := norm_der_eq H.A.hT hx (H.A.delta_der hx i) (H.B.delta_der hx i)
    (fun _ hy => H.eq_delta hy i)
  rw [H.e.switch hx,show R.delta T x = _ from funext (H.eq_delta hx),H.eq_diag hx] at h
  have hh := sub_right_inj.mp h
  have he : R.psi x i ^ 2 = R'.psi x i ^ 2 := by
    rw [square_rel R T,square_rel R' T,hh,H.eqC hx,H.e.split x hx]
  nlinarith [H.A.positive x hx i,H.B.positive x hx i]

lemma BitData.eq_gap (hx : x ∈ Icc 0 T) (i : σ) : R.gap T x i = R'.gap T x i := by
  have h := H.eqC hx i
  rw [RecordModel.C,RecordModel.C,H.e.split x hx,H.eq_psi hx] at h
  exact mul_left_cancel₀ (mul_pos (show (0:ℝ) < 2 by norm_num) (H.B.sys.bp _ hx i)).ne'
    (add_right_cancel h)

lemma BitData.eq_E (hx : x ∈ Icc 0 T) (i : σ) : R.E x i = R'.E x i := by
  have h := norm_der_eq H.A.hT hx (H.A.gap_der hx i) (H.B.gap_der hx i)
    (fun _ hy => H.eq_gap hy i)
  rw [H.e.switch hx,show R.gap T x = _ from funext (H.eq_gap hx),H.eq_diag hx,
    H.e.split x hx,H.eq_psi hx] at h
  have he : lossOdds R.E x i = lossOdds R'.E x i :=
    mul_left_cancel₀ (H.B.positive x hx i).ne' (add_left_cancel (add_left_cancel h))
  exact (odds_inv (H.A.surv _ hx i).ne' he).trans
    (odds_inv (H.B.surv _ hx i).ne' (show R'.E x i / (1 - R'.E x i) = lossOdds R'.E x i from rfl)).symm

lemma BitData.eq_lam (hx : x ∈ Icc 0 T) (i : σ) :
    R.dem.lam x i = R'.dem.lam x i := by
  have h := H.e.split x hx i
  unfold RecordModel.b seenSplit at h
  rw [H.eq_E hx] at h
  exact mul_right_cancel₀ (H.B.surv x hx i).ne' h

lemma BitData.eq_q (hx : x ∈ Icc 0 T) (i j : σ) (hij : i ≠ j) :
    R.dem.q x i j = R'.dem.q x i j := by
  have h := H.e.sw x hx i j hij
  unfold RecordModel.a seenSwitch at h
  rw [H.eq_E hx i,H.eq_E hx j] at h
  have hi : 1 - R'.E x i ≠ 0 := (H.B.surv _ hx i).ne'
  have hj : 1 - R'.E x j ≠ 0 := (H.B.surv _ hx j).ne'
  field_simp at h
  exact h

lemma BitData.eq_mu (hx : x ∈ Icc 0 T) (i : σ) :
    R.dem.mu x i = R'.dem.mu x i := by
  have h := norm_der_eq H.A.hT hx (H.A.empty.2 x hx i) (H.B.empty.2 x hx i)
    (fun _ hy => H.eq_E hy i)
  have he : switching (R.dem.q x) (R.E x) i = switching (R'.dem.q x) (R'.E x) i := by
    unfold switching
    exact Finset.sum_congr rfl fun j hj => by
      rw [H.eq_q hx i j (Finset.ne_of_mem_erase hj).symm,H.eq_E hx i,H.eq_E hx j]
  rw [he,H.eq_lam hx,H.eq_E hx] at h
  apply mul_right_cancel₀ (show 1 - R'.E x i ≠ 0 from (H.B.surv x hx i).ne')
  linear_combination h

lemma BitData.eq_c : c = 1 := by
  have h := H.e.scale
  have ht : T ∈ Icc 0 T := ⟨H.A.hT.le,le_rfl⟩
  unfold RecordModel.s at h
  rw [H.eq_E ht] at h
  exact mul_right_cancel₀ (H.B.surv _ ht o).ne' (by rw [one_mul]; exact h.symm)

lemma BitData.eq_rho : R.rho = R'.rho := by
  funext i
  rw [← H.A.s0,← H.B.s0,RecordModel.s,RecordModel.s,H.eq_E ⟨le_rfl,H.A.hT.le⟩]

end Identification

/-- G. Any known finite count set of positive maximum K suffices through size 2K+2. -/
theorem finite_bit {T : ℝ} (hT : 0 < T) (o : σ) (R R' : RecordModel σ)
    (hR : RecordValid T R) (hR' : RecordValid T R') (S : Finset ℕ) (K : ℕ)
    (hK : 1 ≤ K) (hmem : K ∈ S) (hmax : ∀ n ∈ S, n ≤ K)
    (c : ℝ) (hc : 0 < c)
    (h : SameBit T o (fun n => n ≤ 2 * K + 2) S c R R') :
    c = 1 ∧ R.rho = R'.rho ∧
      ∀ x ∈ Icc 0 T, ∀ i, R.E x i = R'.E x i ∧ R.psi x i = R'.psi x i ∧
        R.dem.lam x i = R'.dem.lam x i ∧ R.dem.mu x i = R'.dem.mu x i ∧
        ∀ j, i ≠ j → R.dem.q x i j = R'.dem.q x i j := by
  let A : RV T R := ⟨hR,hT⟩
  let B : RV T R' := ⟨hR',hT⟩
  have e := A.ordinary B hc o (fun t ht ha hn => (h t ht ha (by omega)).1)
  have H : BitData T o c R R' K S := by
    refine ⟨A,B,hc,e,hK,hmem,hmax,?_⟩
    intro p t ht ha _ hn
    rw [read_apply,read_apply]
    exact (h t ht ha hn).2
  exact ⟨H.eq_c,H.eq_rho,fun _ hx i => ⟨H.eq_E hx i,H.eq_psi hx i,H.eq_lam hx i,
    H.eq_mu hx i,H.eq_q hx i⟩⟩

/-- F. The tree and the bit N ≥ 2 identify all parameters using sizes one through four. -/
theorem four_tips {T : ℝ} (hT : 0 < T) (o : σ) (R R' : RecordModel σ)
    (hR : RecordValid T R) (hR' : RecordValid T R') (c : ℝ) (hc : 0 < c)
    (h : SameBit T o (fun n => n ≤ 4) {0, 1} c R R') :
    c = 1 ∧ R.rho = R'.rho ∧
      ∀ x ∈ Icc 0 T, ∀ i, R.E x i = R'.E x i ∧ R.psi x i = R'.psi x i ∧
        R.dem.lam x i = R'.dem.lam x i ∧ R.dem.mu x i = R'.dem.mu x i ∧
        ∀ j, i ≠ j → R.dem.q x i j = R'.dem.q x i j := by
  exact finite_bit hT o R R' hR hR' {0, 1} 1 le_rfl (by simp)
    (by intro n hn; simp at hn; omega) c hc h

/-! ## H: explicit counterexamples -/

section HP

def Hphi (t : ℝ) : ℝ := t ^ 2 - 2 * t ^ 3 + t ^ 4
def Hdphi (t : ℝ) : ℝ := 2 * t - 6 * t ^ 2 + 4 * t ^ 3
def Hddphi (t : ℝ) : ℝ := 2 - 12 * t + 12 * t ^ 2
def HD (e t : ℝ) : ℝ := t ^ 2 / 5 + e * Hphi t
def HdD (e t : ℝ) : ℝ := 2 * t / 5 + e * Hdphi t
def HddD (e t : ℝ) : ℝ := 2 / 5 + e * Hddphi t
def Hpsi (e t : ℝ) : ℝ := 4 / 5 - 2 * e * Hphi t
def Hdpsi (e t : ℝ) : ℝ := -(2 * e * Hdphi t)
def HN (e t : ℝ) : ℝ := HdD e t + HD e t + HD e t ^ 2
def HdN (e t : ℝ) : ℝ := HddD e t + (HdD e t + 2 * HD e t ^ (2 - 1) * HdD e t)
def Hw (e t : ℝ) : ℝ := HD e t + HN e t / Hpsi e t
def Hdw (e t : ℝ) : ℝ := HdD e t + (HdN e t * Hpsi e t - HN e t * Hdpsi e t) / Hpsi e t ^ 2

lemma hphi_d (t : ℝ) : HasDerivAt Hphi (Hdphi t) t := by
  have h := ((hasDerivAt_pow 2 t).sub ((hasDerivAt_pow 3 t).const_mul 2)).add (hasDerivAt_pow 4 t)
  refine h.congr_deriv ?_
  simp only [Hdphi]; norm_num; ring

lemma hdphi_d (t : ℝ) : HasDerivAt Hdphi (Hddphi t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).sub ((hasDerivAt_pow 2 t).const_mul 6)).add
    ((hasDerivAt_pow 3 t).const_mul 4)
  refine h.congr_deriv ?_
  simp only [Hddphi]; norm_num; ring

lemma hD_d (e t : ℝ) : HasDerivAt (HD e) (HdD e t) t := by
  have h := ((hasDerivAt_pow 2 t).div_const 5).add ((hphi_d t).const_mul e)
  refine h.congr_deriv ?_
  simp only [HdD]; norm_num

lemma hdD_d (e t : ℝ) : HasDerivAt (HdD e) (HddD e t) t := by
  have h := (((hasDerivAt_id' t).const_mul 2).div_const 5).add ((hdphi_d t).const_mul e)
  refine h.congr_deriv ?_
  simp only [HddD]; ring

lemma hpsi_d (e t : ℝ) : HasDerivAt (Hpsi e) (Hdpsi e t) t := by
  have h := ((hphi_d t).const_mul (2 * e)).const_sub (4 / 5)
  refine h.congr_deriv ?_
  simp only [Hdpsi]

lemma hN_d (e t : ℝ) : HasDerivAt (HN e) (HdN e t) t := by
  have h := ((hdD_d e t).add (hD_d e t)).add ((hD_d e t).pow 2)
  refine h.congr_deriv ?_
  simp only [HdN]; push_cast; ring

lemma hw_d {e t : ℝ} (hne : Hpsi e t ≠ 0) : HasDerivAt (Hw e) (Hdw e t) t :=
  (hD_d e t).add ((hN_d e t).div (hpsi_d e t) hne)

lemma hb_bounds {e t : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ HD e t ∧ 3 / 4 ≤ Hpsi e t ∧ 0 ≤ HdD e t ∧ 0 ≤ HN e t ∧ 0 < Hdw e t ∧ 0 ≤ Hw e t := by
  have hp0 : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hp1 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have hphi : Hphi t = (t * (1 - t)) ^ 2 := by simp only [Hphi]; ring
  have hphi0 : 0 ≤ Hphi t := by rw [hphi]; positivity
  have hphi1 : Hphi t ≤ 1 / 16 := by rw [hphi]; nlinarith
  have hdp : Hdphi t = 2 * (t * (1 - t)) * (1 - 2 * t) := by simp only [Hdphi]; ring
  have hdp1 : Hdphi t ≤ 1 / 2 := by
    rw [hdp]; nlinarith [mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 2 * t)]
  have hdp2 : -(1 / 2) ≤ Hdphi t := by
    rw [hdp]; nlinarith [mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 2 - 2 * t)]
  have hdp3 : 0 ≤ Hdphi t + 2 * t := by
    have : Hdphi t + 2 * t = 2 * (t * ((1 - t) * (2 - 2 * t))) + 2 * (t * t) := by
      simp only [Hdphi]; ring
    rw [this]
    have h1 : 0 ≤ t * ((1 - t) * (2 - 2 * t)) :=
      mul_nonneg ht0 (mul_nonneg (by linarith) (by linarith))
    nlinarith [mul_nonneg ht0 ht0]
  have hddp : -1 ≤ Hddphi t := by
    have : Hddphi t = 2 - 12 * (t * (1 - t)) := by simp only [Hddphi]; ring
    rw [this]; linarith
  have hD0 : 0 ≤ HD e t := by
    simp only [HD]; have := mul_nonneg he0 hphi0; positivity
  have hD1 : HD e t ≤ 1 / 4 := by
    simp only [HD]; nlinarith [mul_le_mul_of_nonneg_left hphi1 he0]
  have hpsi : 3 / 4 ≤ Hpsi e t := by
    simp only [Hpsi]; nlinarith [mul_le_mul_of_nonneg_left hphi1 he0]
  have hdD0 : 0 ≤ HdD e t := by
    simp only [HdD]
    nlinarith [mul_nonneg he0 hdp3, mul_nonneg ht0 (by linarith : (0:ℝ) ≤ 2 / 5 - 2 * e)]
  have hdD1 : HdD e t ≤ 1 / 2 := by
    simp only [HdD]; nlinarith [mul_le_mul_of_nonneg_left hdp1 he0]
  have hN0 : 0 ≤ HN e t := by simp only [HN]; positivity
  have hN1 : HN e t ≤ 1 := by simp only [HN]; nlinarith
  have hddD : 2 / 5 - e ≤ HddD e t := by
    simp only [HddD]; nlinarith [mul_le_mul_of_nonneg_left hddp he0]
  have hdN : 2 / 5 - e ≤ HdN e t := by
    simp only [HdN]; norm_num
    nlinarith [mul_nonneg hD0 hdD0]
  have hdpsi1 : Hdpsi e t ≤ e := by
    simp only [Hdpsi]; nlinarith [mul_le_mul_of_nonneg_left hdp2 he0]
  have hdpsi2 : -e ≤ Hdpsi e t := by
    simp only [Hdpsi]; nlinarith [mul_le_mul_of_nonneg_left hdp1 he0]
  have hnum : 0 < HdN e t * Hpsi e t - HN e t * Hdpsi e t := by
    have h1 : (2 / 5 - e) * (3 / 4) ≤ HdN e t * Hpsi e t :=
      mul_le_mul hdN hpsi (by norm_num) (by linarith)
    have h2 : HN e t * Hdpsi e t ≤ HN e t * e := mul_le_mul_of_nonneg_left hdpsi1 hN0
    have h3 : HN e t * e ≤ 1 * e := mul_le_mul_of_nonneg_right hN1 he0
    nlinarith
  have hpsi0 : 0 < Hpsi e t := by linarith
  refine ⟨hD0, hpsi, hdD0, hN0, ?_, ?_⟩
  · simp only [Hdw]
    have := div_pos hnum (pow_pos hpsi0 2)
    linarith
  · simp only [Hw]; have := div_nonneg hN0 hpsi0.le; linarith

lemma hw_cdiff {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) :
    ContDiffOn ℝ 1 (fun x => Hw e x) (Icc 0 1) := by
  have hD : ContDiff ℝ 1 (HD e) := by unfold HD Hphi; fun_prop
  have hN : ContDiff ℝ 1 (HN e) := by unfold HN HdD HD Hdphi Hphi; fun_prop
  have hP : ContDiff ℝ 1 (Hpsi e) := by unfold Hpsi Hphi; fun_prop
  exact hD.contDiffOn.add (hN.contDiffOn.div hP.contDiffOn fun x hx =>
    (by linarith [(hb_bounds he0 he1 hx.1 hx.2).2.1] : Hpsi e x ≠ 0))

lemma hpsi_cont (e : ℝ) : Continuous (Hpsi e) := by unfold Hpsi Hphi; fun_prop

lemma hD_cont (e : ℝ) : Continuous (HD e) := by unfold HD Hphi; fun_prop

end HP

section HZ
variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ}

lemma like_of_sample1 {t : LostLineages.Tree σ} :
    ∀ F, SampleLike T M (fun _ => 1) E t F → IsLikelihood T M E t F := by
  induction t with
  | tip j => intro F hF; exact hF
  | node x l r ihl ihr =>
    rintro F ⟨⟨L, R, hL, hR, h⟩, hev⟩
    exact ⟨⟨L, R, ihl L hL, ihr R hR, h⟩, hev⟩

lemma fz_ode (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc 0 T) {Q F ψ : ℝ → σ → ℝ}
    (hF : ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => F y i)
      (-(M.lam y i + M.mu y i) * F y i + 2 * M.lam y i * Q y i * F y i
        + switching (M.q y) (F y) i - ψ y i * F y i) (Icc a b) y) :
    ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => F y i / (1 - E y i))
      (switching (seenSwitch M E y) (fun l => F y l / (1 - E y l)) i -
        (seenSplit M E y i * (1 + 2 * ((E y i - Q y i) / (1 - E y i))) + ψ y i) *
          (F y i / (1 - E y i))) (Icc a b) y := by
  intro y hy i
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => by
    linarith [(ext_bounds hT.le hM hE y (hsub hy) i).2]
  have hE' := (hE.ode y (hsub hy) i).mono hsub
  refine ((hF y hy i).div (hE'.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (fun l => F y l / (1 - E y l)) i
      = switching (M.q y) (F y) i / (1 - E y i)
        + F y i * switching (M.q y) (E y) i / (1 - E y i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    have hl := hs l
    simp only [seenSwitch]
    field_simp
    ring
  rw [h1, seenSplit]
  have hi := hs i
  field_simp
  ring

lemma dz_ode (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc 0 T) {Q ψ : ℝ → σ → ℝ}
    (hQ : ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => Q y i)
      (M.mu y i - (M.lam y i + M.mu y i) * Q y i + M.lam y i * Q y i ^ 2
        + switching (M.q y) (Q y) i - ψ y i * Q y i) (Icc a b) y) :
    ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => (E y i - Q y i) / (1 - E y i))
      (switching (seenSwitch M E y) (fun l => (E y l - Q y l) / (1 - E y l)) i -
        seenSplit M E y i * ((E y i - Q y i) / (1 - E y i)) *
          (1 + (E y i - Q y i) / (1 - E y i)) +
        ψ y i * (lossOdds E y i - (E y i - Q y i) / (1 - E y i))) (Icc a b) y := by
  intro y hy i
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => by
    linarith [(ext_bounds hT.le hM hE y (hsub hy) i).2]
  have hE' := (hE.ode y (hsub hy) i).mono hsub
  refine ((hE'.sub (hQ y hy i)).div (hE'.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (fun l => (E y l - Q y l) / (1 - E y l)) i
      = switching (M.q y) (fun l => E y l - Q y l) i / (1 - E y i)
        + (E y i - Q y i) * switching (M.q y) (E y) i / (1 - E y i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    have hl := hs l
    simp only [seenSwitch]
    field_simp
    ring
  rw [h1, switching_sub, seenSplit, lossOdds]
  have hi := hs i
  simp only [Pi.sub_apply]
  field_simp
  ring

/-- The normalized zero-count densities solve a seen system with an extra diagonal term. -/
def zMat (M : Model σ) (E : ℝ → σ → ℝ) (ψ : ℝ → σ → ℝ) (P : Counts σ) : ℝ → σ → σ → ℝ :=
  gen (fun y i => -(seenSplit M E y i * (1 + 2 * ((E y i - P y i 0) / (1 - E y i))) + ψ y i))
    (seenSwitch M E)

lemma zero_lin (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) {ψ : ℝ → σ → ℝ}
    {P : Counts σ} {u : ℝ} (hu : 0 ≤ u) {D : Counts σ} (hD : CountBranch T M ψ P u D) :
    Lin T (zMat M E ψ P) u (fun y i => D y i 0 / (1 - E y i)) := by
  intro y hy i
  have h := fz_ode hT hM hE (Icc_subset_Icc hu le_rfl) (Q := fun y i => P y i 0)
    (F := fun y i => D y i 0) (ψ := ψ) (fun y hy i => (hD y hy i 0).congr_deriv (by
      simp only [joinCounts, oneMore, zero_add, Finset.sum_range_one, Nat.sub_zero]; ring)) y hy i
  refine h.congr_deriv ?_
  rw [zMat, gen_sum]
  ring

lemma zero_seen (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) {ψ : ℝ → σ → ℝ}
    {P : Counts σ} (hP : CountEmpty T M E 0 0 ψ P) (t : LostLineages.Tree σ) (ht : t.Dated)
    (hage : t.age < T) :
    ∀ D, CountLike T M (fun _ => 1) E 0 ψ P t D →
      IsSeen T (seenSplit M E) (zMat M E ψ P) t (fun y i => D y i 0 / (1 - E y i)) := by
  induction t with
  | tip j =>
    rintro D ⟨⟨F, hF, h0⟩, hb⟩
    refine ⟨fun i => ?_, zero_lin hT hM hE le_rfl hb⟩
    show D 0 i 0 / (1 - E 0 i) = _
    rw [h0 i 0, if_pos rfl, hF.1 i, hE.today i]
    split_ifs <;> simp
  | node x l r ihl ihr =>
    rintro D ⟨hD, hb⟩
    have hx0 : 0 < x := (LostLineages.Tree.age_nonneg _ ht.2.2.1).trans_lt ht.1
    have hxT : x < T := hage
    rw [if_neg (not_le.mpr hx0)] at hD
    obtain ⟨L, R, hL, hR, h⟩ := hD
    refine ⟨⟨_, _, ihl ht.2.2.1 (ht.1.trans hxT) L hL, ihr ht.2.2.2 (ht.2.1.trans hxT) R hR,
      fun i => ?_⟩, ?_⟩
    · have hs : 1 - E x i ≠ 0 := by
        linarith [(ext_bounds hT.le hM hE x ⟨hx0.le, hxT.le⟩ i).2]
      show D x i 0 / (1 - E x i) =
        seenSplit M E x i * (L x i 0 / (1 - E x i)) * (R x i 0 / (1 - E x i))
      rw [h i 0, seenSplit]
      simp only [joinCounts, zero_add, Finset.sum_range_one, Nat.sub_zero]
      field_simp
    · rw [max_eq_right hx0.le] at hb
      exact zero_lin hT hM hE hx0.le hb

end HZ

section HR

lemma hw_zero (e : ℝ) : Hw e 0 = 0 := by
  simp [Hw, HD, HN, HdD, Hpsi, Hphi, Hdphi]

lemma hw_one (e : ℝ) : Hw e 1 = 1 := by
  norm_num [Hw, HD, HN, HdD, Hpsi, Hphi, Hdphi]

lemma hdw_zero (e : ℝ) : Hdw e 0 = 1 / 2 + 5 * e / 2 := by
  norm_num [Hdw, HdD, HdN, HddD, HN, HD, Hpsi, Hdpsi, Hphi, Hdphi, Hddphi] <;> ring

lemma hw_half (e : ℝ) : Hw e (1 / 2) = (1 / 20 + e / 16) +
    (1 / 5 + (1 / 20 + e / 16) + (1 / 20 + e / 16) ^ 2) / (4 / 5 - e / 8) := by
  have h1 : HD e (1 / 2) = 1 / 20 + e / 16 := by simp only [HD, Hphi]; ring
  have h2 : HdD e (1 / 2) = 1 / 5 := by simp only [HdD, Hdphi]; ring
  have h3 : Hpsi e (1 / 2) = 4 / 5 - e / 8 := by simp only [Hpsi, Hphi]; ring
  rw [Hw, HN, h1, h2, h3]

lemma frac_mono {a b p q : ℝ} (ha : 0 ≤ a) (hab : a < b) (hq : 0 < q) (hqp : q ≤ p) :
    a / p < b / q := by
  rw [div_lt_div_iff₀ (by linarith) hq]
  calc a * q ≤ a * p := mul_le_mul_of_nonneg_left hqp ha
    _ < b * p := mul_lt_mul_of_pos_right hab (by linarith)

lemma hw_half_mono {e1 e2 : ℝ} (h0 : 0 ≤ e1) (h12 : e1 < e2) (h2 : e2 ≤ 1 / 1000) :
    Hw e1 (1 / 2) < Hw e2 (1 / 2) := by
  rw [hw_half, hw_half]
  have hD : 1 / 20 + e1 / 16 < 1 / 20 + e2 / 16 := by linarith
  have hD0 : 0 ≤ 1 / 20 + e1 / 16 := by linarith
  have hN : 1 / 5 + (1 / 20 + e1 / 16) + (1 / 20 + e1 / 16) ^ 2 <
      1 / 5 + (1 / 20 + e2 / 16) + (1 / 20 + e2 / 16) ^ 2 := by nlinarith
  have := frac_mono (by positivity) hN (by linarith : (0:ℝ) < 4 / 5 - e2 / 8)
    (by linarith : 4 / 5 - e2 / 8 ≤ 4 / 5 - e1 / 8)
  linarith

lemma hderiv {e x : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) (hx : x ∈ Icc (0:ℝ) 1) :
    derivWithin (fun y => Hw e y) (Icc 0 1) x = Hdw e x :=
  (hw_d (by linarith [(hb_bounds he0 he1 hx.1 hx.2).2.1])).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc one_pos x hx)

lemma hderiv' {e x : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) (hx : x ∈ Icc (0:ℝ) 1) :
    derivWithin (Hw e) (Icc 0 1) x = Hdw e x := hderiv he0 he1 hx

lemma rh_hist {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) :
    Valid 1 (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw e x)) ∧
    IsExtinction 1 (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw e x))
      (histE (fun x (_ : σ) => Hw e x)) ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∀ i, lossOdds (histE (fun x (_ : σ) => Hw e x)) x i = Hw e x ∧
      seenSplit (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw e x))
        (histE (fun x (_ : σ) => Hw e x)) x i = 1 ∧
      ∀ j, seenSwitch (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw e x))
        (histE (fun x (_ : σ) => Hw e x)) x i j = 1 := by
  refine hist one_pos (fun i => contDiffOn_const) (fun _ _ _ => one_pos)
    (fun _ _ _ => continuousOn_const) (fun _ _ _ _ _ => zero_le_one) (fun i j => ?_)
    (fun i => hw_cdiff he0 he1) (fun i => hw_zero e)
    (fun x hx i => (hb_bounds he0 he1 hx.1 hx.2).2.2.2.2.2) (fun x hx i => ?_)
  · by_cases h : i = j
    · subst h; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨h, fun _ _ => one_pos⟩
  · have hb := hb_bounds he0 he1 hx.1 hx.2
    simp only [switching, sub_self, mul_zero, Finset.sum_const_zero]
    refine le_of_le_of_eq (b := Hdw e x) ?_ (hderiv he0 he1 hx).symm
    nlinarith [hb.2.2.2.2.1, hb.2.2.2.2.2]

lemma rh_mu {e x : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) (hx : x ∈ Icc (0:ℝ) 1) (i : σ) :
    (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw e x)).mu x i =
      (Hdw e x + Hw e x * (1 + Hw e x)) / (1 + Hw e x) := by
  simp only [histModel, switching, sub_self, mul_zero, Finset.sum_const_zero, sub_zero, one_mul]
  first | rw [hderiv he0 he1 hx] | rw [hderiv' he0 he1 hx]

def N0 : ℝ → σ → σ → ℝ := gen (fun y _ => -(1 + (2 * y ^ 2 / 5 + 4 / 5))) (fun _ _ _ => 1)
def Np0 : ℝ → σ → σ → ℝ := gen (fun _ _ => -1) (fun _ _ _ => 1)

lemma gen_cont1 {d : ℝ → σ → ℝ} (hd : ∀ i, Continuous fun y => d y i) (i j : σ) :
    ContinuousOn (fun x => gen d (fun _ _ _ => (1:ℝ)) x i j) (Icc 0 1) := by
  by_cases hij : i = j
  · subst hij
    simp only [gen, eq_self_iff_true, ↓reduceIte]
    exact ((hd i).continuousOn).sub continuousOn_const
  · simp only [gen, hij, ↓reduceIte]
    exact continuousOn_const

lemma pmat_eq {M : Model σ} {E : ℝ → σ → ℝ}
    (hs : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, seenSplit M E x i = 1 ∧ ∀ j, seenSwitch M E x i j = 1) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ i j, seenMat (seenSplit M E) (seenSwitch M E) x i j = Np0 x i j := by
  intro x hx i j
  simp only [seenMat, Np0, gen]
  split_ifs
  · rw [(hs x hx i).1, Finset.sum_congr rfl fun k _ => (hs x hx i).2 k]
  · exact (hs x hx i).2 j

lemma zmat_eq {M : Model σ} {E : ℝ → σ → ℝ} {e : ℝ} {P : Counts σ}
    (hs : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, lossOdds E x i = Hw e x ∧ seenSplit M E x i = 1 ∧
      ∀ j, seenSwitch M E x i j = 1)
    (hY : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, (E x i - P x i 0) / (1 - E x i) = HD e x) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ i j, zMat M E (fun x _ => Hpsi e x) P x i j = N0 x i j := by
  intro x hx i j
  simp only [zMat, N0, gen]
  split_ifs
  · rw [(hs x hx i).2.1, hY x hx i, Finset.sum_congr rfl fun k _ => (hs x hx i).2.2 k]
    simp only [HD, Hpsi]; ring
  · exact (hs x hx i).2.2 j

lemma y_eq {M : Model σ} {E : ℝ → σ → ℝ} (hM : Valid 1 M) (hE : IsExtinction 1 M E) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000)
    (hs : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, lossOdds E x i = Hw e x ∧ seenSplit M E x i = 1 ∧
      ∀ j, seenSwitch M E x i j = 1)
    {P : Counts σ} (hP : CountEmpty 1 M E 0 0 (fun x _ => Hpsi e x) P) :
    ∀ x ∈ Icc (0:ℝ) 1, ∀ i, (E x i - P x i 0) / (1 - E x i) = HD e x := by
  have hQ : ∀ y ∈ Icc (0:ℝ) 1, ∀ i, HasDerivWithinAt (fun y => P y i 0)
      (M.mu y i - (M.lam y i + M.mu y i) * P y i 0 + M.lam y i * P y i 0 ^ 2
        + switching (M.q y) (fun j => P y j 0) i - Hpsi e y * P y i 0) (Icc 0 1) y :=
    fun y hy i => (hP.2 y hy i 0).congr_deriv (by
      simp only [joinCounts, oneMore, zero_add, Finset.sum_range_one, Nat.sub_zero, ↓reduceIte]
      ring)
  have hYd := dz_ode one_pos hM hE subset_rfl (Q := fun y i => P y i 0)
    (ψ := fun y _ => Hpsi e y) hQ
  have hYc : ∀ i, ContinuousOn (fun y => (E y i - P y i 0) / (1 - E y i)) (Icc 0 1) :=
    fun i y hy => (hYd y hy i).continuousWithinAt
  have hL1 : Lin 1 (gen (fun y i => -(1 + (E y i - P y i 0) / (1 - E y i) + HD e y + Hpsi e y))
      (fun _ _ _ => 1)) 0 (fun y i => (E y i - P y i 0) / (1 - E y i) - HD e y) := by
    intro y hy i
    have hψ : Hpsi e y ≠ 0 := by linarith [(hb_bounds he0 he1 hy.1 hy.2).2.1]
    have hdD : HdD e y = -(HD e y * (1 + HD e y)) + Hpsi e y * (Hw e y - HD e y) := by
      simp only [Hw, HN]; field_simp; ring
    refine ((hYd y hy i).sub (hD_d e y).hasDerivWithinAt).congr_deriv ?_
    rw [gen_sum]
    have hS : switching (seenSwitch M E y) (fun l => (E y l - P y l 0) / (1 - E y l)) i =
        switching (fun _ _ => (1:ℝ)) (fun l => (E y l - P y l 0) / (1 - E y l) - HD e y) i := by
      simp only [switching]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hs y hy i).2.2 l]; ring
    beta_reduce
    rw [(hs y hy i).1, (hs y hy i).2.1]
    linear_combination (-1:ℝ) * hdD + hS
  have hL0 : Lin 1 (gen (fun y i => -(1 + (E y i - P y i 0) / (1 - E y i) + HD e y + Hpsi e y))
      (fun _ _ _ => 1)) 0 (fun _ _ => (0:ℝ)) := fun y hy i => by
    simpa using hasDerivWithinAt_const y (Icc (0:ℝ) 1) (0:ℝ)
  have hB : ∀ i j, ContinuousOn (fun x => gen (fun y i =>
      -(1 + (E y i - P y i 0) / (1 - E y i) + HD e y + Hpsi e y)) (fun _ _ _ => (1:ℝ)) x i j)
      (Icc 0 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [gen, eq_self_iff_true, ↓reduceIte]
      exact ((((continuousOn_const.add (hYc i)).add (hD_cont e).continuousOn).add
        (hpsi_cont e).continuousOn).neg).sub continuousOn_const
    · simp only [gen, hij, ↓reduceIte]
      exact continuousOn_const
  intro x hx i
  have h := lin_unique le_rfl hB hL1 hL0 (by
    funext i
    simp [hE.today, hP.1, HD, Hphi]) x hx
  have h2 := congrFun h i
  linarith

lemma samp1 : Sampling (fun _ : σ => (1:ℝ)) := fun _ => ⟨one_pos, le_rfl⟩

lemma se1 {M : Model σ} {E : ℝ → σ → ℝ} (hE : IsExtinction 1 M E) :
    SampleEmpty 1 M (fun _ => 1) E := ⟨fun i => by simp [hE.today], hE.ode⟩

lemma plain_spec1 {M : Model σ} {E : ℝ → σ → ℝ} (hM : Valid 1 M) (hE : IsExtinction 1 M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < 1) :
    SampleLike 1 M (fun _ => 1) E t (plain 1 M (fun _ => 1) E t) :=
  Classical.epsilon_spec ⟨_, (sample_like_exists one_pos M hM _ samp1 E (se1 hE) t ht
    hage).choose_spec.1⟩

lemma plain_eq {M M' : Model σ} {E E' : ℝ → σ → ℝ} (hM : Valid 1 M) (hM' : Valid 1 M')
    (hE : IsExtinction 1 M E) (hE' : IsExtinction 1 M' E')
    (hs : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, seenSplit M E x i = 1 ∧ ∀ j, seenSwitch M E x i j = 1)
    (hs' : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, seenSplit M' E' x i = 1 ∧ ∀ j, seenSwitch M' E' x i j = 1)
    (o : σ) (h1 : E 1 o = E' 1 o) (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < 1) :
    plain 1 M (fun _ => 1) E t 1 o = plain 1 M' (fun _ => 1) E' t 1 o := by
  have hS := like_seen zero_le_one hM hE t ht hage _
    (like_of_sample1 _ (plain_spec1 hM hE t ht hage))
  have hS' := like_seen zero_le_one hM' hE' t ht hage _
    (like_of_sample1 _ (plain_spec1 hM' hE' t ht hage))
  have hN := pmat_eq hs
  have hN' := pmat_eq hs'
  have heq := seen_unique (fun x hx i => ((hs x hx i).1.trans (hs' x hx i).1.symm))
    (fun x hx i j => (hN x hx i j).trans (hN' x hx i j).symm)
    (fun i j => (gen_cont1 (fun _ => continuous_const) i j).congr (fun x hx => hN x hx i j))
    t ht hage _ _ hS hS' 1 ⟨hage.le, le_rfl⟩
  have h2 := congrFun heq o
  have hne : 1 - E' 1 o ≠ 0 := by
    linarith [(ext_bounds zero_le_one hM' hE' 1 ⟨zero_le_one, le_rfl⟩ o).2]
  rw [h1] at h2
  exact (div_left_inj' hne).mp h2

lemma zero_eq {M M' : Model σ} {E E' : ℝ → σ → ℝ} (hM : Valid 1 M) (hM' : Valid 1 M')
    (hE : IsExtinction 1 M E) (hE' : IsExtinction 1 M' E') {e e' : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 1000) (he0' : 0 ≤ e') (he1' : e' ≤ 1 / 1000)
    (hs : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, lossOdds E x i = Hw e x ∧ seenSplit M E x i = 1 ∧
      ∀ j, seenSwitch M E x i j = 1)
    (hs' : ∀ x ∈ Icc (0:ℝ) 1, ∀ i, lossOdds E' x i = Hw e' x ∧ seenSplit M' E' x i = 1 ∧
      ∀ j, seenSwitch M' E' x i j = 1)
    (o : σ) (h1 : E 1 o = E' 1 o) (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < 1) :
    counted 1 M (fun _ => 1) E 0 0 (fun x _ => Hpsi e x) t 1 o 0 =
      counted 1 M' (fun _ => 1) E' 0 0 (fun x _ => Hpsi e' x) t 1 o 0 := by
  have hψ : MarkRate 1 (fun x (_ : σ) => Hpsi e x) := ⟨fun _ => (hpsi_cont e).continuousOn,
    fun x hx _ => by linarith [(hb_bounds he0 he1 hx.1 hx.2).2.1]⟩
  have hψ' : MarkRate 1 (fun x (_ : σ) => Hpsi e' x) := ⟨fun _ => (hpsi_cont e').continuousOn,
    fun x hx _ => by linarith [(hb_bounds he0' he1' hx.1 hx.2).2.1]⟩
  have ha : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl, one_pos⟩
  have hP : CountEmpty 1 M E 0 0 (fun x _ => Hpsi e x)
      (Classical.epsilon (CountEmpty 1 M E 0 0 (fun x _ => Hpsi e x))) :=
    Classical.epsilon_spec ⟨_, (count_empty_exists one_pos M hM _ samp1 E (se1 hE) 0 ha 0 _
      hψ).choose_spec.1⟩
  have hP' : CountEmpty 1 M' E' 0 0 (fun x _ => Hpsi e' x)
      (Classical.epsilon (CountEmpty 1 M' E' 0 0 (fun x _ => Hpsi e' x))) :=
    Classical.epsilon_spec ⟨_, (count_empty_exists one_pos M' hM' _ samp1 E' (se1 hE') 0 ha 0 _
      hψ').choose_spec.1⟩
  have hD : CountLike 1 M (fun _ => 1) E 0 (fun x _ => Hpsi e x)
      (Classical.epsilon (CountEmpty 1 M E 0 0 (fun x _ => Hpsi e x))) t
      (counted 1 M (fun _ => 1) E 0 0 (fun x _ => Hpsi e x) t) :=
    Classical.epsilon_spec ⟨_, (count_like_exists one_pos M hM _ samp1 E (se1 hE) 0 ha 0 _ hψ _
      hP t ht hage _ (plain_spec1 hM hE t ht hage)).choose_spec.1⟩
  have hD' : CountLike 1 M' (fun _ => 1) E' 0 (fun x _ => Hpsi e' x)
      (Classical.epsilon (CountEmpty 1 M' E' 0 0 (fun x _ => Hpsi e' x))) t
      (counted 1 M' (fun _ => 1) E' 0 0 (fun x _ => Hpsi e' x) t) :=
    Classical.epsilon_spec ⟨_, (count_like_exists one_pos M' hM' _ samp1 E' (se1 hE') 0 ha 0 _
      hψ' _ hP' t ht hage _ (plain_spec1 hM' hE' t ht hage)).choose_spec.1⟩
  have hS := zero_seen one_pos hM hE hP t ht hage _ hD
  have hS' := zero_seen one_pos hM' hE' hP' t ht hage _ hD'
  have hN := zmat_eq hs (y_eq hM hE he0 he1 hs hP)
  have hN' := zmat_eq hs' (y_eq hM' hE' he0' he1' hs' hP')
  have heq := seen_unique (fun x hx i => ((hs x hx i).2.1.trans (hs' x hx i).2.1.symm))
    (fun x hx i j => (hN x hx i j).trans (hN' x hx i j).symm)
    (fun i j => (gen_cont1 (fun _ => by fun_prop) i j).congr (fun x hx => hN x hx i j))
    t ht hage _ _ hS hS' 1 ⟨hage.le, le_rfl⟩
  have h2 := congrFun heq o
  have hne : 1 - E' 1 o ≠ 0 := by
    linarith [(ext_bounds zero_le_one hM' hE' 1 ⟨zero_le_one, le_rfl⟩ o).2]
  rw [h1] at h2
  exact (div_left_inj' hne).mp h2

def RH (u : ℝ) : RecordModel σ where
  dem := histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x _ => Hw (u / 1000) x)
  rho := fun _ => 1
  psi := fun x _ => Hpsi (u / 1000) x
  E := histE (fun x (_ : σ) => Hw (u / 1000) x)

end HR

/-- H. A continuum of distinct histories with identical first-threshold data at every size,
complete sampling, fixed survival and fixed switching, in any finite state space. -/
theorem first_threshold (o : σ) :
    ∃ R : ℝ → RecordModel σ,
      (∀ u ∈ Icc (0 : ℝ) 1, RecordValid 1 (R u) ∧
        (∀ i, (R u).rho i = 1 ∧ (R u).E 1 i = 1 / 2) ∧
        ∀ x ∈ Icc (0 : ℝ) 1, ∀ i, 0 < (R u).dem.mu x i ∧
          ∀ j, i ≠ j → (R u).dem.q x i j = 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        SameBit 1 o (fun _ => True) {0} 1 (R u) (R v)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, u < v → ∀ i,
        (R u).dem.lam (1 / 2) i < (R v).dem.lam (1 / 2) i ∧
        (R u).dem.mu 0 i < (R v).dem.mu 0 i ∧
        (R v).psi (1 / 2) i < (R u).psi (1 / 2) i := by
  have he : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ u / 1000 ∧ u / 1000 ≤ 1 / 1000 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hE1 : ∀ e : ℝ, ∀ i : σ, histE (fun x (_ : σ) => Hw e x) 1 i = 1 / 2 := fun e i => by
    simp only [histE, hw_one]; norm_num
  refine ⟨fun u => RH u, fun u hu => ?_, fun u hu v hv => ?_, fun u hu v hv huv i => ?_⟩
  · obtain ⟨h0, h1⟩ := he u hu
    obtain ⟨hM, hE, -⟩ := rh_hist (σ := σ) h0 h1
    refine ⟨⟨hM, samp1, fun _ => (hpsi_cont _).continuousOn, fun x hx _ => ?_, se1 hE⟩,
      fun i => ⟨rfl, hE1 _ i⟩, fun x hx i => ⟨?_, fun j hij => ?_⟩⟩
    · show 0 < Hpsi (u / 1000) x
      linarith [(hb_bounds h0 h1 hx.1 hx.2).2.1]
    · show 0 < (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw (u / 1000) x)).mu
        x i
      rw [rh_mu h0 h1 hx]
      have hb := hb_bounds h0 h1 hx.1 hx.2
      exact div_pos (by nlinarith [hb.2.2.2.2.1, hb.2.2.2.2.2]) (by linarith [hb.2.2.2.2.2])
    · show (1:ℝ) * (1 + Hw (u / 1000) x) / (1 + Hw (u / 1000) x) = 1
      have hb := hb_bounds h0 h1 hx.1 hx.2
      rw [one_mul, div_self (by linarith [hb.2.2.2.2.2])]
  · obtain ⟨hu0, hu1⟩ := he u hu
    obtain ⟨hv0, hv1⟩ := he v hv
    obtain ⟨hMu, hEu, hsu⟩ := rh_hist (σ := σ) hu0 hu1
    obtain ⟨hMv, hEv, hsv⟩ := rh_hist (σ := σ) hv0 hv1
    intro t ht hage _
    have h1 : histE (fun x (_ : σ) => Hw (u / 1000) x) 1 o =
        histE (fun x (_ : σ) => Hw (v / 1000) x) 1 o := by rw [hE1, hE1]
    constructor
    · rw [one_mul]
      exact plain_eq hMu hMv hEu hEv (fun x hx i => (hsu x hx i).2) (fun x hx i => (hsv x hx i).2)
        o h1 t ht hage
    · rw [Finset.sum_singleton, Finset.sum_singleton, one_mul]
      exact zero_eq hMu hMv hEu hEv hu0 hu1 hv0 hv1 hsu hsv o h1 t ht hage
  · obtain ⟨hu0, hu1⟩ := he u hu
    obtain ⟨hv0, hv1⟩ := he v hv
    have hlt : u / 1000 < v / 1000 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · show (1:ℝ) * (1 + Hw (u / 1000) (1 / 2)) < 1 * (1 + Hw (v / 1000) (1 / 2))
      have := hw_half_mono hu0 hlt hv1
      linarith
    · show (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw (u / 1000) x)).mu
        0 i < (histModel 1 (fun _ _ => 1) (fun _ _ _ => 1) (fun x (_ : σ) => Hw (v / 1000) x)).mu
        0 i
      rw [rh_mu hu0 hu1 ⟨le_rfl, zero_le_one⟩, rh_mu hv0 hv1 ⟨le_rfl, zero_le_one⟩, hw_zero,
        hw_zero, hdw_zero, hdw_zero]
      norm_num
      linarith
    · show Hpsi (v / 1000) (1 / 2) < Hpsi (u / 1000) (1 / 2)
      simp only [Hpsi, Hphi]
      nlinarith

/-! ## I: census gradient -/

section CI
variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ}

lemma dq_ode (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc 0 T) {Q : ℝ → σ → ℝ}
    (hQ : ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => Q y i)
      (M.mu y i - (M.lam y i + M.mu y i) * Q y i + M.lam y i * Q y i ^ 2
        + switching (M.q y) (Q y) i) (Icc a b) y) :
    ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => (E y i - Q y i) / (1 - E y i))
      (switching (seenSwitch M E y) (fun l => (E y l - Q y l) / (1 - E y l)) i -
        seenSplit M E y i * ((E y i - Q y i) / (1 - E y i)) *
          (1 + (E y i - Q y i) / (1 - E y i))) (Icc a b) y := by
  intro y hy i
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => by
    linarith [(ext_bounds hT.le hM hE y (hsub hy) i).2]
  have hE' := (hE.ode y (hsub hy) i).mono hsub
  refine ((hE'.sub (hQ y hy i)).div (hE'.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (fun l => (E y l - Q y l) / (1 - E y l)) i
      = switching (M.q y) (fun l => E y l - Q y l) i / (1 - E y i)
        + (E y i - Q y i) * switching (M.q y) (E y) i / (1 - E y i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    have hl := hs l
    simp only [seenSwitch]
    field_simp
    ring
  rw [h1, switching_sub, seenSplit]
  have hi := hs i
  simp only [Pi.sub_apply]
  field_simp
  ring

lemma fq_ode (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) {a b : ℝ}
    (hsub : Icc a b ⊆ Icc 0 T) {Q F : ℝ → σ → ℝ} (hF : Evolves b M Q a F) :
    ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => F y i / (1 - E y i))
      (switching (seenSwitch M E y) (fun l => F y l / (1 - E y l)) i -
        seenSplit M E y i * (1 + 2 * ((E y i - Q y i) / (1 - E y i))) *
          (F y i / (1 - E y i))) (Icc a b) y := by
  intro y hy i
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => by
    linarith [(ext_bounds hT.le hM hE y (hsub hy) i).2]
  have hE' := (hE.ode y (hsub hy) i).mono hsub
  refine ((hF y hy i).div (hE'.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (fun l => F y l / (1 - E y l)) i
      = switching (M.q y) (F y) i / (1 - E y i)
        + F y i * switching (M.q y) (E y) i / (1 - E y i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    have hl := hs l
    simp only [seenSwitch]
    field_simp
    ring
  rw [h1, seenSplit]
  have hi := hs i
  field_simp
  ring

end CI

section CI2
variable {T : ℝ} {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ}

lemma lin_comb {x : ℝ} {c : ℝ → σ → ℝ} {H : σ → ℝ → σ → ℝ}
    (hH : ∀ i, LinF a c x T (H i) (fun _ _ => 0)) (w : σ → ℝ) :
    LinF a c x T (fun y l => ∑ i, w i * H i y l) (fun _ _ => 0) := by
  intro y hy l
  refine (HasDerivWithinAt.fun_sum fun i _ => ((hH i) y hy l).const_mul (w i)).congr_deriv ?_
  beta_reduce
  rw [switching_wsum, Finset.mul_sum, ← Finset.sum_sub_distrib, add_zero]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma lin_basis (S : Sys T b a) {x : ℝ} (hx : x ∈ Ico 0 T) {c : ℝ → σ → ℝ}
    (hc : ∀ i, ContinuousOn (fun y => c y i) (Icc x T)) :
    ∃ H : σ → ℝ → σ → ℝ, (∀ i, H i x = fun l => if l = i then 1 else 0) ∧
      (∀ i, LinF a c x T (H i) (fun _ _ => 0)) ∧ (∀ i o, 0 < H i T o) ∧
      ∀ Y, LinF a c x T Y (fun _ _ => 0) → ∀ o, Y T o = ∑ i, Y x i * H i T o := by
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1 le_rfl
  have hq : ∀ i l, i ≠ l → ContinuousOn (fun y => a y i l) (Icc x T) := fun i l h =>
    (S.ac i l h).mono hsub
  have hq0 : ∀ y ∈ Icc x T, ∀ i l, i ≠ l → 0 ≤ a y i l := fun y hy => S.an y (hsub hy)
  choose H hH0 hH using fun i => linF_exists (φ := fun _ _ => 0) hx.1 hx.2.le hq hc
    (fun _ => continuousOn_const) (fun l => if l = i then (1 : ℝ) else 0)
  refine ⟨H, hH0, hH, fun i o => ?_, fun Y hY o => ?_⟩
  · have hnn := linF_nonneg hq0 hc (hH i) (fun _ _ _ => le_rfl) (fun l => by
      rw [hH0 i]; dsimp only; split_ifs <;> norm_num)
    exact linF_spread hq0 hq hc (hH i) (fun _ _ _ => le_rfl) hnn ⟨le_rfl, hx.2.le⟩ i
      (by rw [hH0 i]; simp) o (Relation.ReflTransGen.mono
        (fun k l hkl => ⟨hkl.1, fun y hy => hkl.2 y (hsub hy)⟩) o i (S.conn o i)) T
      ⟨hx.2, le_rfl⟩
  · have hL := lin_comb hH (fun i => Y x i)
    have := linF_unique' hq0 hc hY hL (funext fun l => by simp [hH0]) T ⟨hx.2.le, le_rfl⟩
    exact congrFun this o

lemma gap_lemma (S : Sys T b a) {x : ℝ} (hx : x ∈ Ico 0 T) {w0 : σ → ℝ} (hw0 : ∀ i, 0 ≤ w0 i)
    {H : σ → ℝ → σ → ℝ} (hH0 : ∀ i, H i x = fun l => if l = i then 1 else 0)
    (hH : ∀ i, LinF a (fun y i => b y i * (1 + 2 * flow T b a x w0 y i)) x T (H i)
      (fun _ _ => 0))
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ y ∈ Icc 0 T, ∀ i, b y i ≤ K) (o : σ)
    {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    0 ≤ (∑ i, (v i - w0 i) * H i T o) - (flow T b a x v T o - flow T b a x w0 T o) ∧
    (∑ i, (v i - w0 i) * H i T o) - (flow T b a x v T o - flow T b a x w0 T o) ≤
      K * (T - x) * ‖v - w0‖ ^ 2 ∧
    (v ≠ w0 → 0 < (∑ i, (v i - w0 i) * H i T o) -
      (flow T b a x v T o - flow T b a x w0 T o)) := by
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1 le_rfl
  have hq : ∀ i l, i ≠ l → ContinuousOn (fun y => a y i l) (Icc x T) := fun i l h =>
    (S.ac i l h).mono hsub
  have hq0 : ∀ y ∈ Icc x T, ∀ i l, i ≠ l → 0 ≤ a y i l := fun y hy => S.an y (hsub hy)
  obtain ⟨hZ0, hZ⟩ := flow_spec S hx.1 hx.2.le hw0
  rw [forced_zero_iff] at hZ
  obtain ⟨hY0, hY⟩ := flow_spec S hx.1 hx.2.le hv
  rw [forced_zero_iff] at hY
  have hZn := flow_nonneg S hx.1 hx.2.le hw0
  have hc : ∀ i, ContinuousOn (fun y => b y i * (1 + 2 * flow T b a x w0 y i)) (Icc x T) :=
    fun i => ((S.bc i).mono hsub).mul (continuousOn_const.add (continuousOn_const.mul
      (fun y hy => (hZ y hy i).continuousWithinAt)))
  have hlin := lin_comb hH (fun i => v i - w0 i)
  have he : LinF a (fun y i => b y i * (1 + 2 * flow T b a x w0 y i)) x T
      (fun y l => (∑ i, (v i - w0 i) * H i y l) - (flow T b a x v y l - flow T b a x w0 y l))
      (fun y l => b y l * (flow T b a x v y l - flow T b a x w0 y l) ^ 2) := by
    intro y hy l
    refine ((hlin y hy l).sub ((hY y hy l).sub (hZ y hy l))).congr_deriv ?_
    beta_reduce
    rw [switching_sub, switching_sub]
    ring
  have hφ0 : ∀ y ∈ Icc x T, ∀ l, 0 ≤ b y l * (flow T b a x v y l - flow T b a x w0 y l) ^ 2 :=
    fun y hy l => mul_nonneg (S.bp y (hsub hy) l).le (sq_nonneg _)
  have he0 : ∀ l, (∑ i, (v i - w0 i) * H i x l) - (flow T b a x v x l - flow T b a x w0 x l)
      = 0 := fun l => by
    rw [hY0, hZ0]; simp [hH0]
  have hen := linF_nonneg hq0 hc he hφ0 (fun l => (he0 l).ge)
  have hTm : T ∈ Icc x T := ⟨hx.2.le, le_rfl⟩
  refine ⟨hen T hTm o, ?_, fun hne => ?_⟩
  · set δ := ‖v - w0‖ with hδ
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hcomp : ∀ i, |v i - w0 i| ≤ δ := fun i => by
      have := norm_le_pi_norm (v - w0) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    have h1 := flow_add S hx.1 hx.2.le hv hw0 hδ0 (fun i => by
      linarith [(abs_le.1 (hcomp i)).2])
    have h2 := flow_add S hx.1 hx.2.le hw0 hv hδ0 (fun i => by
      linarith [(abs_le.1 (hcomp i)).1])
    have hw : LinF a (fun y i => b y i * (1 + 2 * flow T b a x w0 y i)) x T
        (fun y _ => K * δ ^ 2 * (y - x))
        (fun y l => K * δ ^ 2 + b y l * (1 + 2 * flow T b a x w0 y l) * (K * δ ^ 2 * (y - x))) := by
      intro y hy l
      refine (((hasDerivWithinAt_id y _).sub_const x).const_mul (K * δ ^ 2)).congr_deriv ?_
      simp [switching]
    have := linF_cmp hq0 hc hw he (fun y hy l => ?_) (fun l => by rw [he0 l]; simp) T hTm o
    · calc _ ≤ K * δ ^ 2 * (T - x) := this
        _ = K * (T - x) * δ ^ 2 := by ring
    · have hd2 : (flow T b a x v y l - flow T b a x w0 y l) ^ 2 ≤ δ ^ 2 :=
        sq_le_sq' (by linarith [h2 y hy l]) (by linarith [h1 y hy l])
      have hb0 := (S.bp y (hsub hy) l).le
      have t1 : b y l * (flow T b a x v y l - flow T b a x w0 y l) ^ 2 ≤ K * δ ^ 2 :=
        mul_le_mul (hK y (hsub hy) l) hd2 (sq_nonneg _) hK0
      have t2 : 0 ≤ b y l * (1 + 2 * flow T b a x w0 y l) * (K * δ ^ 2 * (y - x)) :=
        mul_nonneg (mul_nonneg hb0 (by linarith [hZn y hy l]))
          (mul_nonneg (mul_nonneg hK0 (sq_nonneg _)) (by linarith [hy.1]))
      show b y l * (flow T b a x v y l - flow T b a x w0 y l) ^ 2 ≤
        K * δ ^ 2 + b y l * (1 + 2 * flow T b a x w0 y l) * (K * δ ^ 2 * (y - x))
      linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hxm : x ∈ Icc x T := ⟨le_rfl, hx.2.le⟩
    have hcont : ContinuousWithinAt (fun y => flow T b a x v y i - flow T b a x w0 y i)
        (Icc x T) x := ((hY x hxm i).continuousWithinAt).sub ((hZ x hxm i).continuousWithinAt)
    have hne0 : (fun y => flow T b a x v y i - flow T b a x w0 y i) x ≠ 0 := by
      beta_reduce; rw [hY0, hZ0]; exact sub_ne_zero.2 hi
    have hev := hcont.eventually_ne hne0
    have hev2 := hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
    haveI := left_nhdsWithin_Ioo_neBot hx.2
    obtain ⟨r, hr1, hr2⟩ := (hev2.and self_mem_nhdsWithin).exists
    have hrpos : 0 < (∑ l, (v l - w0 l) * H l r i) -
        (flow T b a x v r i - flow T b a x w0 r i) :=
      linF_inner hq0 he hφ0 hen hr2 i (Or.inl (mul_pos (S.bp r (hsub (Ioo_subset_Icc_self hr2)) i)
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hr1)))))
    exact linF_spread hq0 hq hc he hφ0 hen (Ioo_subset_Icc_self hr2) i hrpos o
      (Relation.ReflTransGen.mono (fun k l hkl => ⟨hkl.1, fun y hy => hkl.2 y (hsub hy)⟩) o i
        (S.conn o i)) T ⟨hr2.2, le_rfl⟩

end CI2

/-- I. The census row is the gradient of the carried founder odds times the younger
singleton matrix. A quadratic bound specifies the gradient even at the boundary. -/
theorem census_gradient {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (x : ℝ) (hx : x ∈ Ioo 0 T) :
    ∃ (g : σ → ℝ) (C : ℝ), 0 < C ∧ (∀ i, 0 < g i) ∧
      (∀ j, censusYes T o M E x j =
        ∑ i, g i * (plain T M (fun _ => 1) E (.tip j) x i / (1 - E x i))) ∧
      ∀ v : σ → ℝ, (∀ i, 0 ≤ v i) →
        let gap := carry T M E x (lossOdds E x) T o +
          (∑ i, g i * (v i - lossOdds E x i)) - carry T M E x v T o
        0 ≤ gap ∧ gap ≤ C * ‖v - lossOdds E x‖ ^ 2 ∧
          (v ≠ lossOdds E x → 0 < gap) := by
  have S := sys_seen hT hM hE
  have hx0 : 0 ≤ x := hx.1.le
  have hxT : x < T := hx.2
  have hxI : x ∈ Ico 0 T := ⟨hx0, hxT⟩
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx0 le_rfl
  have hb := ext_bounds hT.le hM hE
  have hw0 : ∀ i, 0 ≤ lossOdds E x i := fun i =>
    div_nonneg (hb x ⟨hx0, hxT.le⟩ i).1 (by linarith [(hb x ⟨hx0, hxT.le⟩ i).2])
  obtain ⟨hZ0, hZ⟩ := flow_spec S hx0 hxT.le hw0
  rw [forced_zero_iff] at hZ
  have hc : ∀ i, ContinuousOn (fun y => seenSplit M E y i *
      (1 + 2 * flow T (seenSplit M E) (seenSwitch M E) x (lossOdds E x) y i)) (Icc x T) :=
    fun i => ((S.bc i).mono hsub).mul (continuousOn_const.add (continuousOn_const.mul
      (fun y hy => (hZ y hy i).continuousWithinAt)))
  obtain ⟨H, hH0, hH, hpos, hrep⟩ := lin_basis S hxI hc
  obtain ⟨K, hK0, hK⟩ := exists_K S
  have hbK : ∀ y ∈ Icc 0 T, ∀ i, seenSplit M E y i ≤ K := fun y hy i => by
    have := Finset.sum_nonneg (s := Finset.univ.erase i)
      (fun l hl => S.an y hy i l (Finset.ne_of_mem_erase hl).symm)
    linarith [hK y hy i]
  refine ⟨fun i => H i T o, K * (T - x), mul_pos hK0 (sub_pos.2 hxT), fun i => hpos i o,
    fun j => ?_, fun v hv => ?_⟩
  · have hρ1 : Sampling (fun _ : σ => (1 : ℝ)) := fun _ => ⟨zero_lt_one, le_rfl⟩
    have hS1 : SampleEmpty T M (fun _ => 1) E := ⟨fun i => by simp [hE.today], hE.ode⟩
    have hψ0 : MarkRate T (0 : ℝ → σ → ℝ) :=
      ⟨fun i => by simp only [Pi.zero_apply]; exact continuousOn_const, fun _ _ _ => by simp⟩
    obtain ⟨P₁, hP₁, -⟩ := count_empty_exists hT M hM _ hρ1 E hS1 x hxI (fun _ => 1) 0 hψ0
    have hPe := Classical.epsilon_spec (p := CountEmpty T M E x (fun _ => 1) 0) ⟨P₁, hP₁⟩
    obtain ⟨F₀, hF₀, -, -, hF₀u⟩ := sample_like_exists hT M hM _ hρ1 E hS1 (.tip j) trivial hT
    obtain ⟨D₁, hD₁, -⟩ := count_like_exists hT M hM _ hρ1 E hS1 x hxI (fun _ => 1) 0 hψ0 _ hPe
      (.tip j) trivial hT F₀ hF₀
    have hDe := Classical.epsilon_spec (p := CountLike T M (fun _ => 1) E x 0
      (Classical.epsilon (CountEmpty T M E x (fun _ => 1) 0)) (.tip j)) ⟨D₁, hD₁⟩
    set Pe := Classical.epsilon (CountEmpty T M E x (fun _ => 1) 0) with hPedef
    set D := Classical.epsilon (CountLike T M (fun _ => 1) E x 0 Pe (.tip j)) with hDdef
    obtain ⟨⟨F', hF', hD0⟩, hDb⟩ := hDe
    have hev : Evolves T M (fun y i => Pe y i 0) x (fun y i => D y i 0) := fun y hy i =>
      (hDb y hy i 0).congr_deriv (by
        simp only [joinCounts, zero_add, Finset.sum_range_one, Nat.sub_self, Pi.zero_apply,
          zero_mul, add_zero]
        ring)
    have hRic : ∀ y ∈ Icc x T, ∀ i, HasDerivWithinAt (fun y => Pe y i 0)
        (M.mu y i - (M.lam y i + M.mu y i) * Pe y i 0 + M.lam y i * Pe y i 0 ^ 2
          + switching (M.q y) (fun l => Pe y l 0) i) (Icc x T) y := fun y hy i =>
      (hPe.2 y hy i 0).congr_deriv (by
        rw [if_pos rfl]
        simp only [joinCounts, zero_add, Finset.sum_range_one, Nat.sub_self, Pi.zero_apply,
          zero_mul, add_zero]
        ring)
    have hP0 : ∀ i, Pe x i 0 = 0 := fun i => by rw [hPe.1 i 0]; simp
    have hCar : Carried T M E x (lossOdds E x) (fun y i => (E y i - Pe y i 0) / (1 - E y i)) :=
      ⟨funext fun i => by
        show (E x i - Pe x i 0) / (1 - E x i) = lossOdds E x i
        rw [hP0, sub_zero]; rfl, dq_ode hT hM hE hsub hRic⟩
    have hzc : ∀ y ∈ Icc x T, ∀ i, (E y i - Pe y i 0) / (1 - E y i) =
        flow T (seenSplit M E) (seenSwitch M E) x (lossOdds E x) y i := fun y hy i =>
      congrFun ((carry_spec M hM E hE hxI (lossOdds E x) hw0).2.2 _ hCar y hy) i
    have hY : LinF (seenSwitch M E) (fun y i => seenSplit M E y i *
        (1 + 2 * flow T (seenSplit M E) (seenSwitch M E) x (lossOdds E x) y i)) x T
        (fun y i => D y i 0 / (1 - E y i)) (fun _ _ => 0) := by
      intro y hy l
      refine (fq_ode hT hM hE hsub hev y hy l).congr_deriv ?_
      beta_reduce
      rw [hzc y hy l]
      ring
    have hrep' := hrep _ hY o
    have hplain : SampleLike T M (fun _ => 1) E (.tip j) (plain T M (fun _ => 1) E (.tip j)) :=
      Classical.epsilon_spec ⟨F₀, hF₀⟩
    have hxm : x ∈ Icc (LostLineages.Tree.tip j : LostLineages.Tree σ).age T := ⟨hx0, hxT.le⟩
    show D T o 0 / (1 - E T o) =
      ∑ i, H i T o * (plain T M (fun _ => 1) E (.tip j) x i / (1 - E x i))
    rw [hrep']
    refine Finset.sum_congr rfl fun i _ => ?_
    show D x i 0 / (1 - E x i) * H i T o =
      H i T o * (plain T M (fun _ => 1) E (.tip j) x i / (1 - E x i))
    rw [hD0 i 0, if_pos rfl, hF₀u F' hF' x hxm, hF₀u _ hplain x hxm]
    ring
  · obtain ⟨g1, g2, g3⟩ := gap_lemma S hxI hw0 hH0 hH hK0.le hbK o hv
    have e : carry T M E x (lossOdds E x) T o + (∑ i, H i T o * (v i - lossOdds E x i)) -
        carry T M E x v T o = (∑ i, (v i - lossOdds E x i) * H i T o) -
        (flow T (seenSplit M E) (seenSwitch M E) x v T o -
          flow T (seenSplit M E) (seenSwitch M E) x (lossOdds E x) T o) := by
      simp only [carry_eq]
      rw [Finset.sum_congr rfl fun i _ => mul_comm (H i T o) (v i - lossOdds E x i)]
      ring
    dsimp only
    rw [e]
    exact ⟨g1, g2, g3⟩

/-! ## J -/

lemma same_seen' {T : ℝ} (hT : 0 < T) {o : σ} {M M' : Model σ} (hM : Valid T M)
    (hM' : Valid T M') {E E' : ℝ → σ → ℝ} (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameGivenSurvival T o M E M' E') (t : LostLineages.Tree σ) (ht : t.Dated)
    (hage : t.age < T) :
    ∃ F F', IsSeen T (seenSplit M E) (seenMat (seenSplit M E) (seenSwitch M E)) t F ∧
      IsSeen T (seenSplit M' E') (seenMat (seenSplit M' E') (seenSwitch M' E')) t F' ∧
      F T o = F' T o := by
  obtain ⟨D, hD, _⟩ := likelihood_exists hT M hM E hE t ht hage
  obtain ⟨D', hD', _⟩ := likelihood_exists hT M' hM' E' hE' t ht hage
  exact ⟨_, _, like_seen hT.le hM hE t ht hage D hD, like_seen hT.le hM' hE' t ht hage D' hD',
    h t ht hage D D' hD hD'⟩

lemma tree_data' {T : ℝ} (hT : 0 < T) {o : σ} {M M' : Model σ} (hM : Valid T M)
    (hM' : Valid T M') {E E' : ℝ → σ → ℝ} (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (hS : SameGivenSurvival T o M E M' E') {U W U' W' : ℝ → Matrix σ σ ℝ}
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
  · obtain ⟨F, F', hF, hF', he⟩ := same_seen' hT hM hM' hE hE' hS (.node x (.tip j) (.tip k))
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
      obtain ⟨F, F', hF, hF', he⟩ := same_seen' hT hM hM' hE hE' hS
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

/-- J. A fixed census identifies the loss-odds vector at its age without knowing survival. -/
theorem census_at_age {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ)
    (hM : Valid T M) (hM' : Valid T M') (E E' : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (htrees : SameGivenSurvival T o M E M' E') (x : ℝ) (hx : x ∈ Ioo 0 T)
    (hbit : ∀ j, censusYes T o M E x j = censusYes T o M' E' x j) :
    lossOdds E x = lossOdds E' x := by
  obtain ⟨U, W, h⟩ := fd_exists hT hM hE
  obtain ⟨U', W', h'⟩ := fd_exists hT hM' hE'
  have hrec := recover hT h h' (rigid hT h h' (tree_data' hT hM hM' hE hE' htrees h h'))
  have hx' : x ∈ Icc 0 T := Ioo_subset_Icc_self hx
  have hxI : x ∈ Ico 0 T := ⟨hx.1.le, hx.2⟩
  have hxT : x < T := hx.2
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1.le le_rfl
  have hN : ∀ y ∈ Icc 0 T, ∀ i j, seenMat (seenSplit M E) (seenSwitch M E) y i j =
      seenMat (seenSplit M' E') (seenSwitch M' E') y i j := by
    intro y hy i j
    simp only [seenMat, gen]
    split_ifs with hij
    · rw [(hrec y hy i).1, Finset.sum_congr rfl fun k hk =>
        (hrec y hy i).2 k (Finset.ne_of_mem_erase hk).symm]
    · exact (hrec y hy i).2 j hij
  have hsw : ∀ y ∈ Icc 0 T, ∀ (f : σ → ℝ) i,
      switching (seenSwitch M E y) f i = switching (seenSwitch M' E' y) f i := by
    intro y hy f i
    simp only [switching]
    exact Finset.sum_congr rfl fun l hl => by
      rw [(hrec y hy i).2 l (Finset.ne_of_mem_erase hl).symm]
  have hρ1 : Sampling (fun _ : σ => (1 : ℝ)) := fun _ => ⟨zero_lt_one, le_rfl⟩
  have hS1 : SampleEmpty T M (fun _ => 1) E := ⟨fun i => by simp [hE.today], hE.ode⟩
  have hS1' : SampleEmpty T M' (fun _ => 1) E' := ⟨fun i => by simp [hE'.today], hE'.ode⟩
  have hplain : ∀ j, IsLikelihood T M E (.tip j) (plain T M (fun _ => 1) E (.tip j)) := by
    intro j
    obtain ⟨F₀, hF₀, -⟩ := sample_like_exists hT M hM _ hρ1 E hS1 (.tip j) trivial hT
    have hpl : SampleLike T M (fun _ => 1) E (.tip j) (plain T M (fun _ => 1) E (.tip j)) :=
      Classical.epsilon_spec ⟨F₀, hF₀⟩
    exact ⟨hpl.1, hpl.2⟩
  have hplain' : ∀ j, IsLikelihood T M' E' (.tip j) (plain T M' (fun _ => 1) E' (.tip j)) := by
    intro j
    obtain ⟨F₀, hF₀, -⟩ := sample_like_exists hT M' hM' _ hρ1 E' hS1' (.tip j) trivial hT
    have hpl : SampleLike T M' (fun _ => 1) E' (.tip j) (plain T M' (fun _ => 1) E' (.tip j)) :=
      Classical.epsilon_spec ⟨F₀, hF₀⟩
    exact ⟨hpl.1, hpl.2⟩
  have hsing : ∀ j i, plain T M (fun _ => 1) E (.tip j) x i / (1 - E x i) = U x i j :=
    fun j i => seen_tip h (like_seen hT.le hM hE (.tip j) trivial hT _ (hplain j)) x hx' i
  have hcol : ∀ j i, plain T M (fun _ => 1) E (.tip j) x i / (1 - E x i) =
      plain T M' (fun _ => 1) E' (.tip j) x i / (1 - E' x i) := fun j i =>
    congrFun (seen_unique (fun y hy i => (hrec y hy i).1) hN h.N_cont (.tip j) trivial hT _ _
      (like_seen hT.le hM hE (.tip j) trivial hT _ (hplain j))
      (like_seen hT.le hM' hE' (.tip j) trivial hT _ (hplain' j)) x hx') i
  obtain ⟨g, C, hC, hg, hrow, hgap⟩ := census_gradient hT o M hM E hE x hx
  obtain ⟨g', C', hC', hg', hrow', hgap'⟩ := census_gradient hT o M' hM' E' hE' x hx
  have hgg : ∀ k, g k = g' k := by
    have := row_zero (h.UW x hx') (fun k => g k - g' k) (fun l => by
      have e1 : censusYes T o M E x l = ∑ k, g k * U x k l := by
        rw [hrow l]; exact Finset.sum_congr rfl fun k _ => by rw [hsing l k]
      have e2 : censusYes T o M' E' x l = ∑ k, g' k * U x k l := by
        rw [hrow' l]; exact Finset.sum_congr rfl fun k _ => by rw [← hcol l k, hsing l k]
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← e1, ← e2, hbit l, sub_self])
    exact fun k => sub_eq_zero.1 (this k)
  have hb := ext_bounds hT.le hM hE
  have hb' := ext_bounds hT.le hM' hE'
  have hw0 : ∀ i, 0 ≤ lossOdds E x i := fun i =>
    div_nonneg (hb x hx' i).1 (by linarith [(hb x hx' i).2])
  have hw1 : ∀ i, 0 ≤ lossOdds E' x i := fun i =>
    div_nonneg (hb' x hx' i).1 (by linarith [(hb' x hx' i).2])
  have hG : ∀ v : σ → ℝ, (∀ i, 0 ≤ v i) → carry T M' E' x v T o = carry T M E x v T o := by
    intro v hv
    have hc' := (carry_spec M' hM' E' hE' hxI v hv).1
    have : Carried T M E x v (carry T M' E' x v) := ⟨hc'.1, fun y hy i =>
      (hc'.2 y hy i).congr_deriv (by rw [hsw y (hsub hy), (hrec y (hsub hy) i).1])⟩
    exact congrFun ((carry_spec M hM E hE hxI v hv).2.2 _ this T ⟨hxT.le, le_rfl⟩) o
  by_contra hne
  have g1 := (hgap (lossOdds E' x) hw1).2.2 (Ne.symm hne)
  have g2 := (hgap' (lossOdds E x) hw0).2.2 hne
  rw [hG _ hw0, hG _ hw1] at g2
  have hs : (∑ i, g i * (lossOdds E' x i - lossOdds E x i)) +
      (∑ i, g' i * (lossOdds E x i - lossOdds E' x i)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [hgg i]; ring
  linarith

/-- K. One observed age per family is drawn independently of the complete family,
including its lost part, with common law ν. The joint law given survival supplies
the tree marginal and the bit-and-singleton densities with respect to ν almost everywhere. -/
theorem census_full_support {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ)
    (hM : Valid T M) (hM' : Valid T M') (E E' : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ Ioo 0 T)
    (hsupp : ∀ a b : ℝ, 0 < a → a < b → b < T → 0 < ν (Ioo a b))
    (htrees : SameGivenSurvival T o M E M' E')
    (hbit : ∀ᵐ x ∂ν, ∀ j, censusYes T o M E x j = censusYes T o M' E' x j) :
    (∀ x ∈ Icc 0 T, lossOdds E x = lossOdds E' x ∧ E x = E' x) ∧
    ∀ x ∈ Icc 0 T, ∀ i, M.lam x i = M'.lam x i ∧ M.mu x i = M'.mu x i ∧
      ∀ j, i ≠ j → M.q x i j = M'.q x i j := by
  have hb := ext_bounds hT.le hM hE
  have hb' := ext_bounds hT.le hM' hE'
  have hlo : ∀ i, ContinuousOn (fun y => lossOdds E y i) (Icc 0 T) := fun i =>
    (hE.cont i).div (continuousOn_const.sub (hE.cont i)) (fun y hy => (sub_pos.2 (hb y hy i).2).ne')
  have hlo' : ∀ i, ContinuousOn (fun y => lossOdds E' y i) (Icc 0 T) := fun i =>
    (hE'.cont i).div (continuousOn_const.sub (hE'.cont i))
      (fun y hy => (sub_pos.2 (hb' y hy i).2).ne')
  have hA : ∀ a b, 0 < a → a < b → b < T → ∃ x ∈ Ioo a b, lossOdds E x = lossOdds E' x := by
    intro a b ha hab hbT
    have hall : ∀ᵐ x ∂ν, x ∈ Ioo 0 T ∧ ∀ j, censusYes T o M E x j = censusYes T o M' E' x j :=
      hν.and hbit
    by_contra hcon
    have hsub : Ioo a b ⊆
        {x | ¬ (x ∈ Ioo 0 T ∧ ∀ j, censusYes T o M E x j = censusYes T o M' E' x j)} :=
      fun x hx hP => hcon ⟨x, hx, census_at_age hT o M M' hM hM' E E' hE hE' htrees x hP.1 hP.2⟩
    exact (hsupp a b ha hab hbT).ne' (measure_mono_null hsub (ae_iff.1 hall))
  have hmid : ∀ y ∈ Ioo 0 T, ∀ i, lossOdds E y i = lossOdds E' y i := by
    intro y hy i
    by_contra hne
    have hcont : ContinuousAt (fun z => lossOdds E z i - lossOdds E' z i) y :=
      ((hlo i).sub (hlo' i)).continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hne0 : (fun z => lossOdds E z i - lossOdds E' z i) y ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hcont.eventually_ne hne0)
    obtain ⟨x, hx, hxe⟩ := hA (max l (y / 2)) (min u ((y + T) / 2))
      (lt_max_of_lt_right (by linarith [hy.1]))
      (max_lt (lt_min (hlu.1.trans hlu.2) (by linarith [hlu.1, hy.2]))
        (lt_min (by linarith [hlu.2, hy.1]) (by linarith [hy.2])))
      (min_lt_of_right_lt (by linarith [hy.2]))
    have hx' : x ∈ Ioo l u := ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
    exact hsub hx' (show lossOdds E x i - lossOdds E' x i = 0 by rw [hxe]; ring)
  have hall : ∀ x ∈ Icc 0 T, ∀ i, lossOdds E x i = lossOdds E' x i := fun x hx i =>
    (show EqOn (fun y => lossOdds E y i) (fun y => lossOdds E' y i) (Ioo 0 T) from
      fun y hy => hmid y hy i).of_subset_closure (hlo i) (hlo' i) Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne]) hx
  have hEE : ∀ x ∈ Icc 0 T, E x = E' x := fun x hx => funext fun i => by
    have h1 := odds_inv (sub_pos.2 (hb x hx i).2).ne' (rfl : E x i / (1 - E x i) = lossOdds E x i)
    have h2 := odds_inv (sub_pos.2 (hb' x hx i).2).ne'
      (rfl : E' x i / (1 - E' x i) = lossOdds E' x i)
    have hl : E x i / (1 - E x i) = E' x i / (1 - E' x i) := hall x hx i
    rw [h1, h2, hl]
  have hTm : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hET : E T o = E' T o := by rw [hEE T hTm]
  have hSL : SameLaw T o M E M' E' := by
    refine ⟨hET, fun t ht hage D D' hD hD' => ?_⟩
    have := htrees t ht hage D D' hD hD'
    rw [← hET] at this
    exact (div_left_inj' (sub_pos.2 (hb T hTm o).2).ne').1 this
  exact ⟨fun x hx => ⟨funext fun i => hall x hx i, hEE x hx⟩,
    history_unique hT o M M' hM hM' E E' hE hE' hSL hall⟩

/-! ## Pieces of L (the history construction and the union bound) -/

lemma union_bound {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (s : Finset ℕ) (L : ℕ → σ → Ω → ℕ) (N : ℕ → σ → ℕ)
    (hm : ∀ j ∈ s, ∀ i, Measurable (L j i)) :
    1 - ∑ j ∈ s, ∑ i, ν.real {ω | L j i ω ≤ N j i} ≤
      ν.real {ω | ∀ j ∈ s, ∀ i, N j i < L j i ω} := by
  have hU : {ω | ∀ j ∈ s, ∀ i, N j i < L j i ω} =
      (⋃ p ∈ s ×ˢ (Finset.univ : Finset σ), {ω | L p.1 p.2 ω ≤ N p.1 p.2})ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
      Finset.mem_product, Finset.mem_univ, and_true, not_exists, not_and, not_le, Prod.forall]
    exact ⟨fun h a b ha => h a ha b, fun h j hj i => h j i hj⟩
  have hmeas : MeasurableSet (⋃ p ∈ s ×ˢ (Finset.univ : Finset σ),
      {ω | L p.1 p.2 ω ≤ N p.1 p.2}) :=
    Finset.measurableSet_biUnion _ fun p hp =>
      measurableSet_le (hm p.1 (Finset.mem_product.1 hp).1 p.2) measurable_const
  have hle := measureReal_biUnion_finset_le (μ := ν) (s ×ˢ (Finset.univ : Finset σ))
    (fun p => {ω | L p.1 p.2 ω ≤ N p.1 p.2})
  rw [Finset.sum_product] at hle
  rw [hU, measureReal_compl hmeas, probReal_univ]
  linarith

lemma ages_facts (k : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0) (hx : ∀ j < k, x j < x (j + 1)) :
    (∀ j ≤ k, 0 ≤ x j ∧ (1 ≤ j → 0 < x j)) ∧ ∀ j ≤ k, x j ≤ x k := by
  have h1 : ∀ j ≤ k, 0 ≤ x j ∧ (1 ≤ j → 0 < x j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hx0.ge, fun h => absurd h (by norm_num)⟩
    | succ j ih =>
      intro hj
      have a := (ih (by omega)).1
      have b := hx j (by omega)
      exact ⟨by linarith, fun _ => by linarith⟩
  have h2 : ∀ n, ∀ j, j + n = k → x j ≤ x k := by
    intro n
    induction n with
    | zero => intro j h; rw [← h]; simp
    | succ n ih =>
      intro j h
      exact (hx j (by omega)).le.trans (ih (j + 1) (by omega))
  exact ⟨h1, fun j hj => h2 (k - j) j (by omega)⟩

/-- One history with loss odds L in every state at all census ages x 1, …, x k. -/
lemma large_hist {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (k : ℕ) (hk : 0 < k) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T)
    (hc : cutoff T o M E (x k) ≤ lossOdds E T o) (L : ℝ) (hL : 0 < L) :
    ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      ∀ j ∈ Finset.Icc 1 k, ∀ i, lossOdds E' (x j) i = L := by
  obtain ⟨h1, h2⟩ := ages_facts k x hx0 hx
  have hT : 0 < T := ((h1 k le_rfl).2 hk).trans hxT
  have S := sys_seen hT hM hE
  set v : ℕ → σ → ℝ := fun n => if n = 0 then 0 else fun _ => L with hv
  have hv0 : v 0 = 0 := by simp [hv]
  have hvs : ∀ n, n ≠ 0 → v n = fun _ => L := fun n hn => by simp [hv, hn]
  have hA : ∀ j < k, v (j + 1) = carry T M E (x j) (v j) (x (j + 1)) ∨
      ∀ i, carry T M E (x j) (v j) (x (j + 1)) i < v (j + 1) i := by
    intro j hj
    right
    rw [hvs (j + 1) (by omega)]
    have hxj0 := (h1 j (by omega)).1
    have hxj1T : x (j + 1) ≤ T := (h2 (j + 1) (by omega)).trans hxT.le
    have hxjT : x j ≤ T := (hx j hj).le.trans hxj1T
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · intro i
      rw [hv0]
      show flow T (seenSplit M E) (seenSwitch M E) (x 0) 0 (x (0 + 1)) i < L
      rw [flow_zero S hxj0 hxjT (x (0 + 1)) ⟨(hx 0 hk).le, hxj1T⟩]
      exact hL
    · rw [hvs j hjpos.ne']
      intro i
      obtain ⟨hf0, hfF⟩ := flow_spec S hxj0 hxjT (v := fun _ => L) (fun _ => hL.le)
      have hy := hfF.mono le_rfl hxj1T
      have hsub : Icc (x j) (x (j + 1)) ⊆ Icc 0 T := Icc_subset_Icc hxj0 hxj1T
      have hz : Forced (seenSplit M E) (seenSwitch M E) (x j) (x (j + 1)) (fun _ _ => L)
          (fun y i => seenSplit M E y i * L * (1 + L)) := by
        intro y _ i
        refine (hasDerivWithinAt_const _ _ L).congr_deriv ?_
        simp [Fl, switching]
      have hpos : ∀ y ∈ Icc (x j) (x (j + 1)), ∀ i, 0 < seenSplit M E y i * L * (1 + L) :=
        fun y hy i => mul_pos (mul_pos (S.bp y (hsub hy) i) hL) (by linarith)
      exact cmp_forced S hxj0 hxj1T (hx j hj) hz hy
        (fun y hy i => by simp only [Pi.zero_apply]; exact (hpos y hy i).le)
        (fun i => by rw [hf0]) o
        (by simp only [Pi.zero_apply, sub_zero]
            exact (((S.bc o).mono hsub).mul continuousOn_const).mul continuousOn_const)
        (r := x j) ⟨le_rfl, (hx j hj).le⟩
        (by simp only [Pi.zero_apply]; exact hpos (x j) ⟨le_rfl, (hx j hj).le⟩ o) i
  have hB : carry T M E (x k) (v k) T o ≤ lossOdds E T o := by
    rw [hvs k hk.ne']
    exact (le_cut S ⟨(h1 k le_rfl).2 hk, hxT⟩ o (fun _ => hL.le)).trans hc
  obtain ⟨M', E', hM', hE', hS, hodds⟩ :=
    (several_ages o M hM E hE k x hx0 hx hxT v hv0).2 ⟨hA, hB⟩
  refine ⟨M', E', hM', hE', hS, fun j hj i => ?_⟩
  have hj := Finset.mem_Icc.1 hj
  rw [hodds j hj.2 i, hvs j (by omega)]

/-! ## M: uniform first-moment bounds below the cutoff -/

lemma ext_cont {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hE : IsExtinction T M E) (j : σ) :
    ContinuousOn (fun y => E y j) (Icc 0 T) := fun y hy => (hE.ode y hy j).continuousWithinAt

lemma sw_affine (r : σ → σ → ℝ) (f : σ → ℝ) (W C : ℝ) (j : σ) :
    switching r (fun k => W * (C - f k)) j = -(W * switching r f j) := by
  simp only [switching, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma sw_smul (r : σ → σ → ℝ) (f : σ → ℝ) (W : ℝ) (j : σ) :
    switching r (fun k => W * f k) j = W * switching r f j := by
  simp only [switching, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma tips_pos (t : LostLineages.Tree σ) : 1 ≤ tips t := by
  induction t with
  | tip _ => simp [tips]
  | node _ l r ihl _ => simp only [tips]; omega

lemma momP {T x : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hT : 0 < T) (hM : Valid T M)
    (hE : IsExtinction T M E) (hx0 : 0 ≤ x) (hxT : x ≤ T) {d : σ → ℕ} {P : Counts σ}
    (hP : CountEmpty T M E x d 0 P) (hPn : ∀ y ∈ Icc x T, ∀ j n, 0 ≤ P y j n)
    (hPs : ∀ N, ∀ y ∈ Icc x T, ∀ j, psum (fun n y j => P y j n) N y j ≤ E y j)
    (W : ℝ) (hW0 : 0 ≤ W) (hW : ∀ j, (d j : ℝ) * E x j ≤ W * (1 - E x j)) :
    ∀ N, ∀ y ∈ Icc x T, ∀ j, pmom (fun n y j => P y j n) N y j ≤ W * (1 - E y j) := by
  intro N
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx0 le_rfl
  have hb := ext_bounds hT.le hM hE
  have hq0 : ∀ y ∈ Icc x T, ∀ j k, j ≠ k → 0 ≤ M.q y j k := fun y hy => hM.q_nonneg y (hsub hy)
  have hc : ∀ j, ContinuousOn (fun y => M.lam y j + M.mu y j - 2 * M.lam y j * E y j)
      (Icc x T) :=
    fun j => (((hM.lam_cont j).add (hM.mu_cont j)).sub
      ((continuousOn_const.mul (hM.lam_cont j)).mul (ext_cont hE j))).mono hsub
  set Pq : ℕ → ℝ → σ → ℝ := fun n y j => P y j n with hPq
  have hmom : LinF M.q (fun y j => M.lam y j + M.mu y j - 2 * M.lam y j * E y j) x T
      (pmom Pq N) (fun y j => M.lam y j * (∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * joinCounts (fun m => Pq m y j) (fun m => Pq m y j) n
        - 2 * E y j * pmom Pq N y j)) := by
    intro y hy j
    have h : HasDerivWithinAt (fun z => pmom Pq N z j)
        (∑ n ∈ Finset.range (N + 1), (n : ℝ) * ceRHS M 0 Pq y j n) (Icc x T) y :=
      HasDerivWithinAt.fun_sum (fun n _ => (hP.2 y hy j n).const_mul (n : ℝ))
    refine h.congr_deriv ?_
    rw [sum_n_ceRHS]
    simp only [pmom, Pi.zero_apply, zero_mul, add_zero]
    ring
  have hsup : LinF M.q (fun y j => M.lam y j + M.mu y j - 2 * M.lam y j * E y j) x T
      (fun y j => W * (1 - E y j)) (fun y j => W * (M.lam y j * (1 - E y j) ^ 2)) := by
    intro y hy j
    refine (((hE.ode y (hsub hy) j).mono hsub).const_sub 1).const_mul W |>.congr_deriv ?_
    rw [sw_affine]
    ring
  refine linF_cmp hq0 hc hsup hmom (fun y hy j => ?_) (fun j => ?_)
  · have h1 := njoin2_psum Pq Pq N y j (fun n => hPn y hy j n) (fun n => hPn y hy j n)
    have hm0 : 0 ≤ pmom Pq N y j :=
      Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hPn y hy j n)
    have hs := hPs N y hy j
    have hl := (hM.lam_pos y (hsub hy) j).le
    have h2 : ∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * joinCounts (fun m => Pq m y j) (fun m => Pq m y j) n
        - 2 * E y j * pmom Pq N y j ≤ 0 := by nlinarith
    have h3 : 0 ≤ W * (M.lam y j * (1 - E y j) ^ 2) := by positivity
    have h4 := mul_nonpos_of_nonneg_of_nonpos hl h2
    linarith
  · show pmom Pq N x j ≤ W * (1 - E x j)
    have e : pmom Pq N x j = ∑ n ∈ Finset.range (N + 1),
        (if d j = n then (d j : ℝ) * E x j else 0) := by
      simp only [pmom, hPq, hP.1]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases h : n = d j
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [e, Finset.sum_ite_eq]
    have := (hb x ⟨hx0, hxT⟩ j).2
    split_ifs
    · exact hW j
    · exact mul_nonneg hW0 (by linarith)

lemma ext_se {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hE : IsExtinction T M E) :
    SampleEmpty T M (fun _ => 1) E := ⟨fun i => by simp [hE.today], hE.ode⟩

lemma mark0 (T : ℝ) : MarkRate T (0 : ℝ → σ → ℝ) :=
  ⟨fun i => by simp only [Pi.zero_apply]; exact continuousOn_const, fun _ _ _ => by simp⟩

lemma dfacts {T x : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hT : 0 < T) (hM : Valid T M)
    (hE : IsExtinction T M E) (hx0 : 0 ≤ x) (hxT : x < T) {d : σ → ℕ} {P : Counts σ}
    (hP : CountEmpty T M E x d 0 P) {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {D : Counts σ} {F : ℝ → σ → ℝ} (hD : CountLike T M (fun _ => 1) E x 0 P t D)
    (hF : SampleLike T M (fun _ => 1) E t F) :
    (∀ y ∈ Icc (max x t.age) T, ∀ j n, 0 ≤ D y j n) ∧
    (∀ N, ∀ y ∈ Icc (max x t.age) T, ∀ j, psum (fun n y j => D y j n) N y j ≤ F y j) ∧
    (∀ y ∈ Icc t.age T, ∀ j, 0 ≤ F y j) := by
  obtain ⟨D₀, -, hD₀, -, hu⟩ := count_like_exists hT M hM _ samp1 E (ext_se hE) x ⟨hx0, hxT⟩ d 0
    (mark0 T) P hP t ht hage F hF
  obtain ⟨F₀, -, hn, -, hFu⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) t ht hage
  refine ⟨fun y hy j n => ?_, fun N y hy j => ?_, fun y hy j => ?_⟩
  · rw [hu D hD y hy]; exact (hD₀ y hy j).1 n
  · simp only [psum]
    rw [hu D hD y hy]
    exact sum_le_hasSum _ (fun n _ => (hD₀ y hy j).1 n) (hD₀ y hy j).2
  · rw [hFu F hF y hy]; exact hn y hy j

lemma momBranch {T x : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hT : 0 < T) (hM : Valid T M)
    (hE : IsExtinction T M E) (hx0 : 0 ≤ x) {P : Counts σ}
    (hPn : ∀ y ∈ Icc x T, ∀ j n, 0 ≤ P y j n)
    (hPs : ∀ N, ∀ y ∈ Icc x T, ∀ j, psum (fun n y j => P y j n) N y j ≤ E y j)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hPm : ∀ N, ∀ y ∈ Icc x T, ∀ j, 2 * M.lam y j * pmom (fun n y j => P y j n) N y j ≤ C)
    {s : ℝ} (hxs : x ≤ s) {D : Counts σ} {F : ℝ → σ → ℝ}
    (hDb : CountBranch T M 0 P s D) (hFe : Evolves T M E s F)
    (hDn : ∀ y ∈ Icc s T, ∀ j n, 0 ≤ D y j n)
    (hDs : ∀ N, ∀ y ∈ Icc s T, ∀ j, psum (fun n y j => D y j n) N y j ≤ F y j)
    (hF0 : ∀ y ∈ Icc s T, ∀ j, 0 ≤ F y j) (m : ℝ) (hm : 1 ≤ m) (N : ℕ)
    (h0 : ∀ j, pmom (fun n y j => D y j n) N s j ≤ m * C * (s - x) * F s j) :
    ∀ y ∈ Icc s T, ∀ j, pmom (fun n y j => D y j n) N y j ≤ m * C * (y - x) * F y j := by
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc (hx0.trans hxs) le_rfl
  have hsubx : Icc s T ⊆ Icc x T := Icc_subset_Icc hxs le_rfl
  have hq0 : ∀ y ∈ Icc s T, ∀ j k, j ≠ k → 0 ≤ M.q y j k := fun y hy => hM.q_nonneg y (hsub hy)
  have hc : ∀ j, ContinuousOn (fun y => M.lam y j + M.mu y j - 2 * M.lam y j * E y j)
      (Icc s T) :=
    fun j => (((hM.lam_cont j).add (hM.mu_cont j)).sub
      ((continuousOn_const.mul (hM.lam_cont j)).mul (ext_cont hE j))).mono hsub
  set Pq : ℕ → ℝ → σ → ℝ := fun n y j => P y j n with hPq
  set Dq : ℕ → ℝ → σ → ℝ := fun n y j => D y j n with hDq
  have hmom : LinF M.q (fun y j => M.lam y j + M.mu y j - 2 * M.lam y j * E y j) s T
      (pmom Dq N) (fun y j => 2 * M.lam y j * (∑ n ∈ Finset.range (N + 1),
        (n : ℝ) * joinCounts (fun m => Pq m y j) (fun m => Dq m y j) n
        - E y j * pmom Dq N y j)) := by
    intro y hy j
    have h : HasDerivWithinAt (fun z => pmom Dq N z j)
        (∑ n ∈ Finset.range (N + 1), (n : ℝ) * cbRHS M 0 Pq Dq y j n) (Icc s T) y :=
      HasDerivWithinAt.fun_sum (fun n _ => (hDb y hy j n).const_mul (n : ℝ))
    refine h.congr_deriv ?_
    rw [sum_n_cbRHS]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    ring
  have hsup : LinF M.q (fun y j => M.lam y j + M.mu y j - 2 * M.lam y j * E y j) s T
      (fun y j => m * C * (y - x) * F y j) (fun y j => m * C * F y j) := by
    intro y hy j
    have h1 : HasDerivWithinAt (fun z => z - x) 1 (Icc s T) y :=
      (hasDerivWithinAt_id y _).sub_const x
    refine ((h1.mul (hFe y hy j)).const_mul (m * C)).congr_deriv ?_ |>.congr_of_mem
      (fun z _ => by simp only [Pi.mul_apply]; ring) hy
    have e : switching (M.q y) (fun k => m * C * (y - x) * F y k) j =
        m * C * (y - x) * switching (M.q y) (F y) j := sw_smul _ _ _ _
    rw [e]
    ring
  refine linF_cmp hq0 hc hsup hmom (fun y hy j => ?_) h0
  have hyx := hsubx hy
  have h1 := njoin2_psum Pq Dq N y j (fun n => hPn y hyx j n) (fun n => hDn y hy j n)
  have hm0 : 0 ≤ pmom Pq N y j :=
    Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hPn y hyx j n)
  have hd0 : 0 ≤ pmom Dq N y j :=
    Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hDn y hy j n)
  have hs := hPs N y hyx j
  have hsD := hDs N y hy j
  have hF := hF0 y hy j
  have hPm' := hPm N y hyx j
  have h2 : ∑ n ∈ Finset.range (N + 1),
      (n : ℝ) * joinCounts (fun m => Pq m y j) (fun m => Dq m y j) n
      - E y j * pmom Dq N y j ≤ pmom Pq N y j * F y j := by
    have : psum Pq N y j * pmom Dq N y j ≤ E y j * pmom Dq N y j :=
      mul_le_mul_of_nonneg_right hs hd0
    have : pmom Pq N y j * psum Dq N y j ≤ pmom Pq N y j * F y j :=
      mul_le_mul_of_nonneg_left hsD hm0
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2
    (by linarith [(hM.lam_pos y (hsub hy) j).le] : (0 : ℝ) ≤ 2 * M.lam y j)
  have h4 : 2 * M.lam y j * (pmom Pq N y j * F y j) ≤ C * F y j := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hPm' hF
  have h5 : C * F y j ≤ m * C * F y j := by
    have := mul_nonneg hC0 hF
    nlinarith
  linarith

lemma momD {T x : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} (hT : 0 < T) (hM : Valid T M)
    (hE : IsExtinction T M E) (hx0 : 0 ≤ x) (hxT : x < T) {d : σ → ℕ} {P : Counts σ}
    (hP : CountEmpty T M E x d 0 P)
    (hPn : ∀ y ∈ Icc x T, ∀ j n, 0 ≤ P y j n)
    (hPs : ∀ N, ∀ y ∈ Icc x T, ∀ j, psum (fun n y j => P y j n) N y j ≤ E y j)
    (C : ℝ) (hC0 : 0 ≤ C)
    (hPm : ∀ N, ∀ y ∈ Icc x T, ∀ j, 2 * M.lam y j * pmom (fun n y j => P y j n) N y j ≤ C)
    (t : LostLineages.Tree σ) : t.Dated → t.age < T → ∀ (D : Counts σ) (F : ℝ → σ → ℝ),
      CountLike T M (fun _ => 1) E x 0 P t D → SampleLike T M (fun _ => 1) E t F →
      ∀ N, ∀ y ∈ Icc (max x t.age) T, ∀ j,
        pmom (fun n y j => D y j n) N y j ≤ (tips t : ℝ) * C * (y - x) * F y j := by
  have hstart : ∀ (t : LostLineages.Tree σ), t.Dated → t.age < T → t.age ≤ x →
      ∀ (D : Counts σ) (F : ℝ → σ → ℝ), CountStart T M (fun _ => 1) E x t D →
      CountBranch T M 0 P x D → CountLike T M (fun _ => 1) E x 0 P t D →
      SampleLike T M (fun _ => 1) E t F → ∀ N, ∀ y ∈ Icc x T, ∀ j,
        pmom (fun n y j => D y j n) N y j ≤ (tips t : ℝ) * C * (y - x) * F y j := by
    intro t ht hage htx D F hDs hDb hD hF N
    obtain ⟨hDn, hDps, hF0⟩ := dfacts hT hM hE hx0 hxT hP ht hage hD hF
    rw [max_eq_left htx] at hDn hDps
    obtain ⟨F', -, hF'⟩ := hDs
    refine momBranch hT hM hE hx0 hPn hPs C hC0 hPm le_rfl hDb
      (evolves_mono htx (like_evolves hF)) hDn hDps
      (fun y hy => hF0 y ⟨htx.trans hy.1, hy.2⟩) _ (by exact_mod_cast tips_pos t) N (fun j => ?_)
    have : pmom (fun n y j => D y j n) N x j = 0 := Finset.sum_eq_zero fun n _ => by
      simp only [hF']; split_ifs with h <;> simp [h]
    rw [this]; simp
  induction t with
  | tip k =>
    intro ht hage D F hD hF N
    have hm : max x (LostLineages.Tree.tip k : LostLineages.Tree σ).age = x := max_eq_left hx0
    rw [hm]
    exact hstart _ ht hage hx0 D F hD.1 hD.2 hD hF N
  | node y0 l r ihl ihr =>
    intro ht hage D F hD hF N
    by_cases hyx : y0 ≤ x
    · have hm : max x (LostLineages.Tree.node y0 l r).age = x := max_eq_left hyx
      rw [hm]
      have hD' := hD
      rw [countLike_node, if_pos hyx, max_eq_left hyx] at hD'
      exact hstart _ ht hage hyx D F hD'.1 hD'.2 hD hF N
    · rw [not_le] at hyx
      have hm : max x (LostLineages.Tree.node y0 l r).age = y0 := max_eq_right hyx.le
      obtain ⟨hDn, hDps, hF0⟩ := dfacts hT hM hE hx0 hxT hP ht hage hD hF
      rw [hm] at hDn hDps ⊢
      have hD' := hD
      rw [countLike_node, if_neg (not_le.2 hyx), max_eq_right hyx.le] at hD'
      obtain ⟨⟨L, R, hL, hR, hDy⟩, hDb⟩ := hD'
      obtain ⟨⟨FL, FR, hFL, hFR, hFy⟩, hFe⟩ := hF
      have hy0 : y0 ∈ Icc (max x l.age) T := ⟨max_le hyx.le ht.1.le, hage.le⟩
      have hy0r : y0 ∈ Icc (max x r.age) T := ⟨max_le hyx.le ht.2.1.le, hage.le⟩
      have hageL : l.age < T := ht.1.trans hage
      have hageR : r.age < T := ht.2.1.trans hage
      obtain ⟨hLn, hLs, hFL0⟩ := dfacts hT hM hE hx0 hxT hP ht.2.2.1 hageL hL hFL
      obtain ⟨hRn, hRs, hFR0⟩ := dfacts hT hM hE hx0 hxT hP ht.2.2.2 hageR hR hFR
      have a1 := ihl ht.2.2.1 hageL L FL hL hFL N y0 hy0
      have a2 := ihr ht.2.2.2 hageR R FR hR hFR N y0 hy0r
      refine momBranch hT hM hE hx0 hPn hPs C hC0 hPm hyx.le hDb hFe hDn hDps
        (fun y hy => hF0 y hy) _ (by exact_mod_cast tips_pos _) N (fun j => ?_)
      have e : pmom (fun n y j => D y j n) N y0 j = M.lam y0 j * ∑ n ∈ Finset.range (N + 1),
          (n : ℝ) * joinCounts (L y0 j) (R y0 j) n := by
        simp only [pmom, hDy, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      have hj : ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts (L y0 j) (R y0 j) n ≤
          pmom (fun n y j => L y j n) N y0 j * psum (fun n y j => R y j n) N y0 j +
          psum (fun n y j => L y j n) N y0 j * pmom (fun n y j => R y j n) N y0 j :=
        njoin2 (L y0 j) (R y0 j) (fun n => hLn y0 hy0 j n) (fun n => hRn y0 hy0r j n) N
      have b1 := hLs N y0 hy0 j
      have b2 := hRs N y0 hy0r j
      have sR0 : 0 ≤ psum (fun n y j => R y j n) N y0 j :=
        Finset.sum_nonneg fun n _ => hRn y0 hy0r j n
      have pR0 : 0 ≤ pmom (fun n y j => R y j n) N y0 j :=
        Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg n) (hRn y0 hy0r j n)
      have fL : 0 ≤ FL y0 j := hFL0 y0 ⟨ht.1.le, hage.le⟩ j
      have hl : 0 ≤ M.lam y0 j := (hM.lam_pos y0 ⟨hx0.trans hyx.le, hage.le⟩ j).le
      have k1 : 0 ≤ (tips l : ℝ) * C * (y0 - x) * FL y0 j :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) (by linarith)) fL
      have c1 := mul_le_mul (a1 j) b2 sR0 k1
      have c2 := mul_le_mul b1 (a2 j) pR0 fL
      rw [e, hFy j]
      simp only [tips, Nat.cast_add]
      calc M.lam y0 j * ∑ n ∈ Finset.range (N + 1), (n : ℝ) * joinCounts (L y0 j) (R y0 j) n
          ≤ M.lam y0 j * (pmom (fun n y j => L y j n) N y0 j * psum (fun n y j => R y j n) N y0 j +
            psum (fun n y j => L y j n) N y0 j * pmom (fun n y j => R y j n) N y0 j) :=
            mul_le_mul_of_nonneg_left hj hl
        _ ≤ M.lam y0 j * ((tips l : ℝ) * C * (y0 - x) * FL y0 j * FR y0 j +
            FL y0 j * ((tips r : ℝ) * C * (y0 - x) * FR y0 j)) :=
            mul_le_mul_of_nonneg_left (add_le_add c1 c2) hl
        _ = _ := by ring

lemma tight_one {T x : ℝ} (o : σ) {M : Model σ} {E : ℝ → σ → ℝ} (hT : 0 < T) (hM : Valid T M)
    (hE : IsExtinction T M E) (hx0 : 0 ≤ x) (hxT : x < T)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T) (i : σ) (W B : ℝ)
    (hW0 : 0 ≤ W) (hW : lossOdds E x i ≤ W)
    (hB : ∀ y ∈ Icc 0 T, ∀ j, M.lam y j * (1 - E y j) ≤ B) (N : ℕ) :
    ((N : ℝ) + 1) * (1 - atMost T o M E t x i N) ≤ (tips t : ℝ) * (2 * B * W) * (T - x) := by
  set d : σ → ℕ := fun j => if j = i then 1 else 0 with hd
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx0 le_rfl
  have hb := ext_bounds hT.le hM hE
  obtain ⟨P₀, hP₀, hP₀f, hPu⟩ := count_empty_exists hT M hM _ samp1 E (ext_se hE) x ⟨hx0, hxT⟩ d 0
    (mark0 T)
  have hP : CountEmpty T M E x d 0 (Classical.epsilon (CountEmpty T M E x d 0)) :=
    Classical.epsilon_spec ⟨P₀, hP₀⟩
  set P := Classical.epsilon (CountEmpty T M E x d 0) with hPdef
  have hPn : ∀ y ∈ Icc x T, ∀ j n, 0 ≤ P y j n := fun y hy j n => by
    rw [hPu P hP y hy]; exact (hP₀f y hy j).1 n
  have hPs : ∀ N, ∀ y ∈ Icc x T, ∀ j, psum (fun n y j => P y j n) N y j ≤ E y j :=
    fun N y hy j => by
      simp only [psum]; rw [hPu P hP y hy]
      exact sum_le_hasSum _ (fun n _ => (hP₀f y hy j).1 n) (hP₀f y hy j).2
  have hW' : ∀ j, (d j : ℝ) * E x j ≤ W * (1 - E x j) := by
    intro j
    have h1 := hb x (hsub ⟨le_rfl, hxT.le⟩) j
    have hpos : 0 < 1 - E x j := by linarith [h1.2]
    by_cases hj : j = i
    · subst hj
      have hW2 : E x j / (1 - E x j) ≤ W := hW
      have := (div_le_iff₀ hpos).1 hW2
      simp only [hd, if_true, Nat.cast_one, one_mul]
      linarith
    · simp only [hd, hj, if_false, Nat.cast_zero, zero_mul]
      exact mul_nonneg hW0 hpos.le
  have hPm0 := momP hT hM hE hx0 hxT.le hP hPn hPs W hW0 hW'
  have hB0 : 0 ≤ B := by
    have h1 := hb x (hsub ⟨le_rfl, hxT.le⟩) i
    have := mul_pos (hM.lam_pos x (hsub ⟨le_rfl, hxT.le⟩) i) (by linarith [h1.2] : 0 < 1 - E x i)
    linarith [hB x (hsub ⟨le_rfl, hxT.le⟩) i]
  have hC0 : 0 ≤ 2 * B * W := by positivity
  have hPm : ∀ N, ∀ y ∈ Icc x T, ∀ j,
      2 * M.lam y j * pmom (fun n y j => P y j n) N y j ≤ 2 * B * W := by
    intro N y hy j
    have hl := (hM.lam_pos y (hsub hy) j).le
    have h2 := mul_le_mul_of_nonneg_left (hPm0 N y hy j) hl
    have h3 := mul_le_mul_of_nonneg_right (hB y (hsub hy) j) hW0
    have e : M.lam y j * (W * (1 - E y j)) = M.lam y j * (1 - E y j) * W := by ring
    linarith
  obtain ⟨F₀, hF₀, -, hFp, hFu⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) t ht hage
  have hF : SampleLike T M (fun _ => 1) E t (plain T M (fun _ => 1) E t) :=
    Classical.epsilon_spec ⟨F₀, hF₀⟩
  obtain ⟨D₀, hD₀, hD₀f, -, hDu⟩ := count_like_exists hT M hM _ samp1 E (ext_se hE) x
    ⟨hx0, hxT⟩ d 0 (mark0 T) P hP t ht hage _ hF
  have hD : CountLike T M (fun _ => 1) E x 0 P t (counted T M (fun _ => 1) E x d 0 t) :=
    Classical.epsilon_spec ⟨D₀, hD₀⟩
  set D := counted T M (fun _ => 1) E x d 0 t with hDdef
  set F := plain T M (fun _ => 1) E t with hFdef
  have hTm : T ∈ Icc (max x t.age) T := ⟨max_le hxT.le hage.le, le_rfl⟩
  have hmom := momD hT hM hE hx0 hxT hP hPn hPs (2 * B * W) hC0 hPm t ht hage D F hD hF
  have hFT : 0 < F T o := by rw [hFu F hF T ⟨hage.le, le_rfl⟩]; exact hFp T ⟨hage, le_rfl⟩ o
  have hsum : HasSum (D T o) (F T o) := by rw [hDu D hD T hTm]; exact (hD₀f T hTm o).2
  have hDn : ∀ n, 0 ≤ D T o n := by rw [hDu D hD T hTm]; exact (hD₀f T hTm o).1
  set G := (tips t : ℝ) * (2 * B * W) * (T - x) * F T o with hG
  have hG0 : 0 ≤ G := le_trans (Finset.sum_nonneg fun n _ =>
    mul_nonneg (Nat.cast_nonneg n) (hDn n)) (hmom 0 T hTm o)
  have key : ((N : ℝ) + 1) * (F T o - ∑ n ∈ Finset.range (N + 1), D T o n) ≤ G := by
    have ht' : Tendsto (fun K => ((N : ℝ) + 1) * (∑ n ∈ Finset.range K, D T o n -
        ∑ n ∈ Finset.range (N + 1), D T o n)) atTop
        (nhds (((N : ℝ) + 1) * (F T o - ∑ n ∈ Finset.range (N + 1), D T o n))) :=
      (hsum.tendsto_sum_nat.sub_const _).const_mul _
    refine le_of_tendsto' ht' fun K => ?_
    by_cases hK : K ≤ N + 1
    · have h1 : ∑ n ∈ Finset.range K, D T o n ≤ ∑ n ∈ Finset.range (N + 1), D T o n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun n _ _ => hDn n)
      have h2 : ((N : ℝ) + 1) * (∑ n ∈ Finset.range K, D T o n -
          ∑ n ∈ Finset.range (N + 1), D T o n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    · have hK' : N + 1 ≤ K := by omega
      rw [← Finset.sum_Ico_eq_sub _ hK']
      calc ((N : ℝ) + 1) * ∑ n ∈ Finset.Ico (N + 1) K, D T o n
          = ∑ n ∈ Finset.Ico (N + 1) K, ((N : ℝ) + 1) * D T o n := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.Ico (N + 1) K, (n : ℝ) * D T o n :=
            Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
              (by exact_mod_cast (Finset.mem_Ico.1 hn).1) (hDn n)
        _ ≤ ∑ n ∈ Finset.range (K + 1), (n : ℝ) * D T o n :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun n hn => Finset.mem_range.2 (by have := (Finset.mem_Ico.1 hn).2; omega))
              (fun n _ _ => mul_nonneg (Nat.cast_nonneg n) (hDn n))
        _ ≤ G := hmom K T hTm o
  show ((N : ℝ) + 1) * (1 - (∑ n ∈ Finset.range (N + 1), D T o n) / F T o) ≤ _
  have e : 1 - (∑ n ∈ Finset.range (N + 1), D T o n) / F T o =
      (F T o - ∑ n ∈ Finset.range (N + 1), D T o n) / F T o := by
    field_simp
  rw [e, mul_div_assoc', div_le_iff₀ hFT]
  exact key

theorem tight_counts' {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (x : ℝ) (hx : x ∈ Ioo 0 T) (_ha : Away x t)
    (hc : lossOdds E T o < cutoff T o M E x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M' E', Valid T M' → IsExtinction T M' E' → SameLaw T o M E M' E' →
      ∀ i, 1 - atMost T o M' E' t x i N < ε := by
  have hA : ∀ i, ∃ A : ℝ, 0 ≤ A ∧ lossOdds E T o < carry T M E x (Pi.single i A) T o :=
    fun i => ((((cutoff_spec o M hM E hE hx).2.2 i).eventually (lt_mem_nhds hc)).and
      (eventually_ge_atTop 0)).exists.imp fun A h => ⟨h.2, h.1⟩
  choose A hA0 hA using hA
  set W := ∑ i, A i with hWdef
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => hA0 i
  have hAW : ∀ i, A i ≤ W := fun i =>
    Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_univ i)
  have S := sys_seen hT hM hE
  obtain ⟨K, hK0, hK⟩ := bdd_on (fun y j => seenSplit M E y j) S.bc
  obtain ⟨N, hN⟩ := exists_nat_gt ((tips t : ℝ) * (2 * K * W) * (T - x) / ε)
  refine ⟨N, fun M' E' hM' hE' hS i => ?_⟩
  have hb' := ext_bounds hT.le hM' hE'
  have hxI : x ∈ Icc 0 T := ⟨hx.1.le, hx.2.le⟩
  have hv0 : ∀ j, 0 ≤ lossOdds E' x j := fun j =>
    div_nonneg (hb' x hxI j).1 (by linarith [(hb' x hxI j).2])
  have hposs : Possible T o M E x (lossOdds E' x) := ⟨M', E', hM', hE', hS, fun j => rfl⟩
  have hcv := ((one_age o M hM E hE hx _).1 hposs).2
  have hvi : lossOdds E' x i ≤ W := by
    by_contra hlt
    rw [not_le] at hlt
    have hle : ∀ j, (Pi.single i (A i) : σ → ℝ) j ≤ lossOdds E' x j := fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; linarith [hAW j]
      · simp only [Pi.single_apply, hj, if_false]; exact hv0 j
    have hnn : ∀ j, 0 ≤ (Pi.single i (A i) : σ → ℝ) j := fun j => by
      by_cases hj : j = i
      · subst hj; simp only [Pi.single_eq_same]; exact hA0 j
      · simp only [Pi.single_apply, hj, if_false]; exact le_rfl
    have h2 : carry T M E x (Pi.single i (A i)) T o ≤ carry T M E x (lossOdds E' x) T o :=
      flow_mono S hx.1.le hx.2.le hnn hle T ⟨hx.2.le, le_rfl⟩ o
    linarith [hA i]
  have hB : ∀ y ∈ Icc 0 T, ∀ j, M'.lam y j * (1 - E' y j) ≤ K := fun y hy j => by
    have e := (((same_law_iff hT o M M' hM hM' E E' hE hE').1 hS).2 y hy j).1
    have h := (abs_lt.1 (hK y hy j)).2
    simp only [seenSplit] at e h
    linarith
  have h1 := tight_one o hT hM' hE' hx.1.le hx.2 t ht hage i W K hW0 hvi hB N
  have hNpos : (0 : ℝ) < N + 1 := by positivity
  have h3 : (tips t : ℝ) * (2 * K * W) * (T - x) < ((N : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hε).1 hN
    nlinarith
  by_contra hcon
  rw [not_lt] at hcon
  have := mul_le_mul_of_nonneg_left hcon hNpos.le
  linarith

/-- M. Below the cutoff the lost count at that age is uniformly tight over histories,
for each fixed nonempty tree. The same bound works for all its states. -/
theorem tight_counts {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (x : ℝ) (hx : x ∈ Ioo 0 T) (ha : Away x t)
    (hc : lossOdds E T o < cutoff T o M E x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M' E', Valid T M' → IsExtinction T M' E' → SameLaw T o M E M' E' →
      ∀ i, 1 - atMost T o M' E' t x i N < ε :=
  tight_counts' hT o M hM E hE t ht hage x hx ha hc ε hε

/-! ## N: weighted empty probabilities -/

section WN
variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ} {z : ℕ → σ → ℝ}

/-- A chosen empty-family solution on [s,T] from the vector v. -/
def solR (T : ℝ) (M : Model σ) (s : ℝ) (v : σ → ℝ) : ℝ → σ → ℝ :=
  Classical.epsilon (fun P => P s = v ∧
    Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q s T P ∧
    ∀ y ∈ Icc s T, ∀ i, 0 ≤ P y i ∧ P y i ≤ 1)

lemma solR_spec (hM : Valid T M) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (v : σ → ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) :
    solR T M s v s = v ∧
    Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q s T (solR T M s v) ∧
    ∀ y ∈ Icc s T, ∀ i, 0 ≤ solR T M s v y i ∧ solR T M s v y i ≤ 1 := by
  have hsub : Icc s T ⊆ Icc 0 T := Icc_subset_Icc hs le_rfl
  exact Classical.epsilon_spec (p := fun P => P s = v ∧
    Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q s T P ∧
    ∀ y ∈ Icc s T, ∀ i, 0 ≤ P y i ∧ P y i ≤ 1)
    (ric_exists hs hsT _ _ _ _ (fun i => (hM.mu_cont i).mono hsub)
      (fun i => ((hM.lam_cont i).add (hM.mu_cont i)).mono hsub)
      (fun i => (hM.lam_cont i).mono hsub) (fun i j h => (hM.q_cont i j h).mono hsub)
      (fun y hy i => hM.mu_nonneg y (hsub hy) i)
      (fun y _ i => by show M.mu y i - (M.lam y i + M.mu y i) + M.lam y i ≤ 0; linarith)
      (fun y hy => hM.q_nonneg y (hsub hy)) v hv)

/-- The weighted empty probabilities, built interval by interval. -/
def wSeq (T : ℝ) (M : Model σ) (x : ℕ → ℝ) (z : ℕ → σ → ℝ) : ℕ → ℝ → σ → ℝ
  | 0 => solR T M 0 0
  | j + 1 => solR T M (x (j + 1)) (fun i => z (j + 1) i * wSeq T M x z j (x (j + 1)) i)

lemma cd_le (hx : CensusDates T k x) : ∀ j ≤ k, ∀ i ≤ j, x i ≤ x j := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [Nat.le_zero.1 hi]
  | succ j ih =>
    intro hj i hi
    rcases Nat.lt_or_eq_of_le hi with h | h
    · exact (ih (by omega) i (by omega)).trans (hx.2.1 j (by omega)).le
    · rw [h]

lemma cd_range (hx : CensusDates T k x) : ∀ j ≤ k,
    0 ≤ x j ∧ x j < intervalEnd T k x j ∧ intervalEnd T k x j ≤ T := by
  intro j hj
  have h0 : 0 ≤ x j := by
    have := cd_le hx j hj 0 (Nat.zero_le _); rw [hx.1] at this; exact this
  refine ⟨h0, ?_, ?_⟩
  · unfold intervalEnd; split_ifs with h
    · exact hx.2.1 j h
    · have : j = k := by omega
      subst this; exact hx.2.2
  · unfold intervalEnd; split_ifs with h
    · exact (cd_le hx k le_rfl (j + 1) h).trans hx.2.2.le
    · exact le_rfl

lemma iend_lt {j : ℕ} (h : j < k) : intervalEnd T k x j = x (j + 1) := by
  simp [intervalEnd, h]

lemma ext_ric (hE : IsExtinction T M E) :
    Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q 0 T E := fun y hy i => hE.ode y hy i

lemma wSeq_spec (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    (hx : CensusDates T k x) (hz : CensusWeights k z) : ∀ j ≤ k,
    Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q (x j) T (wSeq T M x z j) ∧
    ∀ u ∈ Icc (x j) T, ∀ i, 0 ≤ wSeq T M x z j u i ∧ wSeq T M x z j u i ≤ E u i ∧
      wSeq T M x z j u i ≤ 1 := by
  have hc : ∀ s, 0 ≤ s → ∀ i, ContinuousOn (fun y => M.lam y i + M.mu y i) (Icc s T) :=
    fun s hs i => ((hM.lam_cont i).add (hM.mu_cont i)).mono (Icc_subset_Icc hs le_rfl)
  have hl : ∀ s, 0 ≤ s → ∀ i, ContinuousOn (fun y => M.lam y i) (Icc s T) :=
    fun s hs i => (hM.lam_cont i).mono (Icc_subset_Icc hs le_rfl)
  have hq0 : ∀ s, 0 ≤ s → ∀ y ∈ Icc s T, ∀ i j, i ≠ j → 0 ≤ M.q y i j :=
    fun s hs y hy => hM.q_nonneg y ⟨hs.trans hy.1, hy.2⟩
  intro j
  induction j with
  | zero =>
    intro _
    rw [hx.1]
    obtain ⟨h0, hR, hb⟩ := solR_spec hM le_rfl hT.le (0 : σ → ℝ)
      (fun i => ⟨le_rfl, zero_le_one⟩)
    refine ⟨hR, fun u hu i => ⟨(hb u hu i).1, ric_cmp (hc 0 le_rfl) (hl 0 le_rfl)
      (hq0 0 le_rfl) (ext_ric hE) hR (fun i => by simp [h0, hE.today]) u hu i,
      (hb u hu i).2⟩⟩
  | succ j ih =>
    intro hj
    obtain ⟨-, hb⟩ := ih (by omega)
    have hjr := cd_range hx j (by omega)
    have hj1 := cd_range hx (j + 1) hj
    have hxx : x j ≤ x (j + 1) := (hx.2.1 j (by omega)).le
    have hmem : x (j + 1) ∈ Icc (x j) T := ⟨hxx, hj1.2.2.trans' hj1.2.1.le⟩
    have hzb := fun i => hz (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩) i
    have hv : ∀ i, 0 ≤ z (j + 1) i * wSeq T M x z j (x (j + 1)) i ∧
        z (j + 1) i * wSeq T M x z j (x (j + 1)) i ≤ 1 := fun i =>
      ⟨mul_nonneg (hzb i).1 (hb _ hmem i).1,
        mul_le_one₀ (hzb i).2 (hb _ hmem i).1 (hb _ hmem i).2.2⟩
    obtain ⟨h0, hR, hb'⟩ := solR_spec hM hj1.1 hmem.2 _ hv
    refine ⟨hR, fun u hu i => ⟨(hb' u hu i).1, ric_cmp (hc _ hj1.1) (hl _ hj1.1)
      (hq0 _ hj1.1) ((ext_ric hE).mono hj1.1 le_rfl) hR (fun i => ?_) u hu i,
      (hb' u hu i).2⟩⟩
    show solR T M (x (j + 1)) _ (x (j + 1)) i ≤ E (x (j + 1)) i
    rw [h0]
    calc z (j + 1) i * wSeq T M x z j (x (j + 1)) i ≤ 1 * wSeq T M x z j (x (j + 1)) i :=
          mul_le_mul_of_nonneg_right (hzb i).2 (hb _ hmem i).1
      _ ≤ E (x (j + 1)) i := by rw [one_mul]; exact (hb _ hmem i).2.1

end WN

/-- N. The raw empty-family census equations have unique solutions between pulses. -/
theorem weighted_empty_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (z : ℕ → σ → ℝ) (hz : CensusWeights k z) :
    ∃ P, WeightedEmpty T M k x z P ∧
      (∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j), ∀ i,
        0 ≤ P j u i ∧ P j u i ≤ E u i) ∧
      ∀ P', WeightedEmpty T M k x z P' → ∀ j ≤ k,
        ∀ u ∈ Icc (x j) (intervalEnd T k x j), P' j u = P j u := by
  have hS := wSeq_spec hT hM hE hx hz
  have hzb : ∀ j < k, ∀ i, z (j + 1) i ∈ Icc (0 : ℝ) 1 := fun j hj i =>
    hz (j + 1) (Finset.mem_Icc.2 ⟨by omega, hj⟩) i
  have hpulse : ∀ j < k, ∀ i, wSeq T M x z (j + 1) (x (j + 1)) i =
      z (j + 1) i * wSeq T M x z j (x (j + 1)) i := by
    intro j hj i
    have hjr := cd_range hx j hj.le
    have hj1 := cd_range hx (j + 1) hj
    have hmem : x (j + 1) ∈ Icc (x j) T := ⟨(hx.2.1 j hj).le, hj1.2.2.trans' hj1.2.1.le⟩
    have hb := (hS j hj.le).2 _ hmem
    have hv : ∀ i, 0 ≤ z (j + 1) i * wSeq T M x z j (x (j + 1)) i ∧
        z (j + 1) i * wSeq T M x z j (x (j + 1)) i ≤ 1 := fun i =>
      ⟨mul_nonneg (hzb j hj i).1 (hb i).1, mul_le_one₀ (hzb j hj i).2 (hb i).1 (hb i).2.2⟩
    exact congrFun (solR_spec hM hj1.1 hmem.2 _ hv).1 i
  have hR : ∀ j ≤ k, Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q (x j)
      (intervalEnd T k x j) (wSeq T M x z j) := fun j hj =>
    (hS j hj).1.mono le_rfl (cd_range hx j hj).2.2
  have hc : ∀ j ≤ k, ∀ i, ContinuousOn (fun y => M.lam y i + M.mu y i)
      (Icc (x j) (intervalEnd T k x j)) := fun j hj i =>
    ((hM.lam_cont i).add (hM.mu_cont i)).mono
      (Icc_subset_Icc (cd_range hx j hj).1 (cd_range hx j hj).2.2)
  have hl : ∀ j ≤ k, ∀ i, ContinuousOn (fun y => M.lam y i)
      (Icc (x j) (intervalEnd T k x j)) := fun j hj i =>
    (hM.lam_cont i).mono (Icc_subset_Icc (cd_range hx j hj).1 (cd_range hx j hj).2.2)
  have hq0 : ∀ j ≤ k, ∀ y ∈ Icc (x j) (intervalEnd T k x j), ∀ i l, i ≠ l → 0 ≤ M.q y i l :=
    fun j hj y hy => hM.q_nonneg y ⟨(cd_range hx j hj).1.trans hy.1,
      hy.2.trans (cd_range hx j hj).2.2⟩
  have h00 : wSeq T M x z 0 0 = 0 :=
    (solR_spec hM le_rfl hT.le (0 : σ → ℝ) (fun i => ⟨le_rfl, zero_le_one⟩)).1
  refine ⟨wSeq T M x z, ⟨h00, hpulse, fun j hj u hu i => hR j hj u hu i⟩,
    fun j hj u hu i => ?_, fun P' hP' => ?_⟩
  · have := (hS j hj).2 u ⟨hu.1, hu.2.trans (cd_range hx j hj).2.2⟩ i
    exact ⟨this.1, this.2.1⟩
  · have hR' : ∀ j ≤ k, Ric M.mu (fun x i => M.lam x i + M.mu x i) M.lam M.q (x j)
        (intervalEnd T k x j) (P' j) := fun j hj u hu i => hP'.2.2 j hj u hu i
    intro j
    induction j with
    | zero =>
      intro hj
      exact ric_unique (hc 0 hj) (hl 0 hj) (hq0 0 hj) (hR 0 hj) (hR' 0 hj)
        (by rw [hx.1, hP'.1, h00])
    | succ j ih =>
      intro hj
      have hjk : j < k := by omega
      refine ric_unique (hc _ hj) (hl _ hj) (hq0 _ hj) (hR _ hj) (hR' _ hj) (funext fun i => ?_)
      have hmem : x (j + 1) ∈ Icc (x j) (intervalEnd T k x j) := by
        rw [iend_lt hjk]; exact ⟨(hx.2.1 j hjk).le, le_rfl⟩
      rw [hP'.2.1 j hjk i, hpulse j hjk i, ih hjk.le _ hmem]

/-! ## O: weighted tree densities -/

section WO
variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ} {z : ℕ → σ → ℝ}
  {P : ℕ → ℝ → σ → ℝ}

/-- Standing hypotheses for O. -/
structure OSet (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (k : ℕ) (x : ℕ → ℝ) (z : ℕ → σ → ℝ)
    (P : ℕ → ℝ → σ → ℝ) : Prop where
  hT : 0 < T
  hM : Valid T M
  hE : IsExtinction T M E
  hx : CensusDates T k x
  hP : WeightedEmpty T M k x z P
  hPb : ∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j), ∀ i, 0 ≤ P j u i ∧ P j u i ≤ E u i

lemma deriv_singleton (f : ℝ → ℝ) (f' y : ℝ) : HasDerivWithinAt f f' (Icc y y) y := by
  rw [Icc_self]
  refine HasFDerivWithinAt.of_not_accPt ?_
  rw [accPt_iff_clusterPt, inf_principal]
  simp [ClusterPt]

lemma evolves_trivial {a b : ℝ} {Q F : ℝ → σ → ℝ} (h : b ≤ a) : Evolves b M Q a F := by
  intro y hy i
  have h1 : a = y := le_antisymm hy.1 (hy.2.trans h)
  have h2 : b = y := le_antisymm (h.trans hy.1) hy.2
  rw [h1, h2]
  exact deriv_singleton _ _ _

lemma evolves_congr {a b : ℝ} {Q F F1 : ℝ → σ → ℝ} (h : Evolves b M Q a F1)
    (he : ∀ y ∈ Icc a b, F y = F1 y) : Evolves b M Q a F := by
  intro y hy i
  have e := he y hy
  refine ((h y hy i).congr (fun w hw => by simp only [he w hw]) (by simp only [e])).congr_deriv ?_
  rw [e]

lemma evolves_start {a a' b : ℝ} {Q F : ℝ → σ → ℝ} (ha : a ≤ a') (h : Evolves b M Q a F) :
    Evolves b M Q a' F := fun y hy i =>
  (h y ⟨ha.trans hy.1, hy.2⟩ i).mono (Icc_subset_Icc ha le_rfl)

lemma evolves_end {a b b' : ℝ} {Q F : ℝ → σ → ℝ} (hb : b' ≤ b) (h : Evolves b M Q a F) :
    Evolves b' M Q a F := fun y hy i =>
  (h y ⟨hy.1, hy.2.trans hb⟩ i).mono (Icc_subset_Icc le_rfl hb)

lemma wedge_mono {s s' : ℝ} {F : ℝ → σ → ℝ} (hs : s ≤ s') (h : WeightedEdge T M k x P s F) :
    WeightedEdge T M k x P s' F := fun j hj => evolves_start (max_le_max hs le_rfl) (h j hj)

lemma evo_linF {a b : ℝ} {Q F : ℝ → σ → ℝ} : Evolves b M Q a F ↔
    LinF M.q (fun y i => M.lam y i + M.mu y i - 2 * M.lam y i * Q y i) a b F (fun _ _ => 0) := by
  constructor
  · intro h y hy i; exact (h y hy i).congr_deriv (by beta_reduce; ring)
  · intro h y hy i; exact (h y hy i).congr_deriv (by beta_reduce; ring)

lemma iend_k : intervalEnd T k x k = T := by simp [intervalEnd]

lemma seg (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (ha : x j ≤ a) (hab : a ≤ b)
    (hb : b ≤ intervalEnd T k x j) (v : σ → ℝ) :
    ∃ F1 : ℝ → σ → ℝ, F1 a = v ∧ Evolves b M (P j) a F1 ∧
      (∀ F', F' a = v → Evolves b M (P j) a F' → ∀ y ∈ Icc a b, F' y = F1 y) ∧
      ((∀ i, 0 ≤ v i) → ∀ y ∈ Icc a b, ∀ i, 0 ≤ F1 y i) ∧
      ((∀ i, 0 ≤ v i) → ∀ i0, 0 < v i0 → ∀ y ∈ Ioc a b, ∀ i, 0 < F1 y i) ∧
      (∀ G, Evolves b M E a G → (∀ y ∈ Icc a b, ∀ i, 0 ≤ G y i) → (∀ i, v i ≤ G a i) →
        ∀ y ∈ Icc a b, ∀ i, F1 y i ≤ G y i) := by
  obtain ⟨h0j, -, hjT⟩ := cd_range O.hx j hj
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc (h0j.trans ha) (hb.trans hjT)
  have hsubj : Icc a b ⊆ Icc (x j) (intervalEnd T k x j) := Icc_subset_Icc ha hb
  have hPc : ∀ i, ContinuousOn (fun y => P j y i) (Icc a b) := fun i y hy =>
    ((O.hP.2.2 j hj y (hsubj hy) i).continuousWithinAt).mono hsubj
  have hc : ∀ i, ContinuousOn (fun y => M.lam y i + M.mu y i - 2 * M.lam y i * P j y i)
      (Icc a b) := fun i =>
    (((O.hM.lam_cont i).add (O.hM.mu_cont i)).mono hsub).sub
      ((continuousOn_const.mul ((O.hM.lam_cont i).mono hsub)).mul (hPc i))
  have hq : ∀ i l, i ≠ l → ContinuousOn (fun y => M.q y i l) (Icc a b) := fun i l h =>
    (O.hM.q_cont i l h).mono hsub
  have hq0 : ∀ y ∈ Icc a b, ∀ i l, i ≠ l → 0 ≤ M.q y i l := fun y hy => O.hM.q_nonneg y (hsub hy)
  obtain ⟨F1, hF0, hF⟩ := linF_exists (φ := fun _ _ => 0) (h0j.trans ha) hab hq hc
    (fun i => continuousOn_const) v
  have hnn : (∀ i, 0 ≤ v i) → ∀ y ∈ Icc a b, ∀ i, 0 ≤ F1 y i := fun hv =>
    linF_nonneg hq0 hc hF (fun _ _ _ => le_rfl) (fun i => by rw [hF0]; exact hv i)
  refine ⟨F1, hF0, evo_linF.2 hF, fun F' h0' hF' y hy =>
    ((linF_unique' hq0 hc hF (evo_linF.1 hF') (by rw [hF0, h0'])) y hy).symm, hnn,
    fun hv i0 hi0 y hy o => ?_, fun G hG hG0 hvG => ?_⟩
  · exact linF_spread hq0 hq hc hF (fun _ _ _ => le_rfl) (hnn hv) ⟨le_rfl, hab⟩ i0
      (by rw [hF0]; exact hi0) o (Relation.ReflTransGen.mono
        (fun k l hkl => ⟨hkl.1, fun y hy => hkl.2 y (hsub hy)⟩) o i0 (O.hM.connected o i0)) y hy
  · have hGl : LinF M.q (fun y i => M.lam y i + M.mu y i - 2 * M.lam y i * P j y i) a b G
        (fun y i => 2 * M.lam y i * (E y i - P j y i) * G y i) := fun y hy i =>
      (hG y hy i).congr_deriv (by beta_reduce; ring)
    refine linF_cmp hq0 hc hGl hF (fun y hy i => ?_) (fun i => by rw [hF0]; exact hvG i)
    show (0 : ℝ) ≤ 2 * M.lam y i * (E y i - P j y i) * G y i
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (O.hM.lam_pos y (hsub hy) i).le)
      (sub_nonneg.2 (O.hPb j hj y (hsubj hy) i).2)) (hG0 y hy i)

/-- Existence, uniqueness and bounds for a weighted branch from s with initial vector v. -/
def WGoal (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (k : ℕ) (x : ℕ → ℝ) (P : ℕ → ℝ → σ → ℝ)
    (s : ℝ) (v : σ → ℝ) : Prop :=
  ∃ F : ℝ → σ → ℝ, F s = v ∧ WeightedEdge T M k x P s F ∧
    (∀ F', F' s = v → WeightedEdge T M k x P s F' → ∀ y ∈ Icc s T, F' y = F y) ∧
    ((∀ i, 0 ≤ v i) → ∀ y ∈ Icc s T, ∀ i, 0 ≤ F y i) ∧
    ((∀ i, 0 ≤ v i) → ∀ i0, 0 < v i0 → ∀ y ∈ Ioc s T, ∀ i, 0 < F y i) ∧
    (∀ G, Evolves T M E s G → (∀ i, 0 ≤ v i) → (∀ i, v i ≤ G s i) →
      ∀ y ∈ Icc s T, ∀ i, F y i ≤ G y i)

lemma wgoal_all (O : OSet T M E k x z P) : ∀ n m, m ≤ k → k = m + n →
    ∀ s ∈ Icc (x m) T, ∀ v, WGoal T M E k x P s v := by
  have hEc := O.hE.cont
  intro n
  induction n with
  | zero =>
    intro m hm hkm s hs v
    have hmk : m = k := by omega
    have hs' : s ∈ Icc (x k) T := by rw [← hmk]; exact hs
    have hk0 : 0 ≤ x k := (cd_range O.hx k le_rfl).1
    have hS0 : 0 ≤ s := hk0.trans hs'.1
    obtain ⟨F1, hF0, hF, hu, hn, hp, hc⟩ := seg O le_rfl hs'.1 hs'.2 iend_k.ge v
    refine ⟨F1, hF0, fun j hj => ?_, fun F' h0' hF' => hu F' h0' ?_, hn, hp,
      fun G hG hv hvG => hc G hG (evo_nonneg O.hM hEc hS0 hG ?_) hvG⟩
    · rcases Nat.lt_or_eq_of_le hj with hjk | hjk
      · apply evolves_trivial
        rw [iend_lt hjk]
        exact (cd_le O.hx k le_rfl (j + 1) hjk).trans (hs'.1.trans (le_max_left _ _))
      · rw [hjk, iend_k, max_eq_left hs'.1]; exact hF
    · have := hF' k le_rfl
      rwa [iend_k, max_eq_left hs'.1] at this
    · exact fun i => (hv i).trans (hvG i)
  | succ n ih =>
    intro m hm hkm s hs v
    by_cases hsm : x (m + 1) ≤ s
    · exact ih (m + 1) (by omega) (by omega) s ⟨hsm, hs.2⟩ v
    · push_neg at hsm
      have hmk : m < k := by omega
      have hm1 : x (m + 1) ≤ T :=
        (cd_range O.hx (m + 1) (by omega)).2.1.le.trans (cd_range O.hx (m + 1) (by omega)).2.2
      have hend : intervalEnd T k x m = x (m + 1) := iend_lt hmk
      have hS0 : 0 ≤ s := (cd_range O.hx m hm).1.trans hs.1
      obtain ⟨F1, hF0, hF1, hu1, hn1, hp1, hc1⟩ := seg O hm hs.1 hsm.le hend.ge v
      obtain ⟨F2, hF20, hF2, hu2, hn2, hp2, hc2⟩ :=
        ih (m + 1) (by omega) (by omega) (x (m + 1)) ⟨le_rfl, hm1⟩ (F1 (x (m + 1)))
      obtain ⟨F, hFdef⟩ : ∃ F : ℝ → σ → ℝ,
          F = fun y => if y < x (m + 1) then F1 y else F2 y := ⟨_, rfl⟩
      have hFa : ∀ y ∈ Icc s (x (m + 1)), F y = F1 y := fun y hy => by
        rw [hFdef]; dsimp only
        split_ifs with h
        · rfl
        · rw [le_antisymm hy.2 (not_lt.1 h)]; exact hF20
      have hFb : ∀ y, x (m + 1) ≤ y → F y = F2 y := fun y hy => by
        rw [hFdef]; dsimp only; rw [if_neg (not_lt.2 hy)]
      have hWE : WeightedEdge T M k x P s F := by
        intro j hj
        rcases lt_trichotomy j m with hjm | hjm | hjm
        · apply evolves_trivial
          rw [iend_lt (hjm.trans hmk)]
          exact (cd_le O.hx m hm (j + 1) hjm).trans (hs.1.trans (le_max_left _ _))
        · rw [hjm, hend, max_eq_left hs.1]
          exact evolves_congr hF1 hFa
        · have hxj : x (m + 1) ≤ x j := cd_le O.hx j hj (m + 1) hjm
          rw [max_eq_right (hsm.le.trans hxj)]
          have := hF2 j hj
          rw [max_eq_right hxj] at this
          exact evolves_congr this (fun y hy => hFb y (hxj.trans hy.1))
      refine ⟨F, ?_, hWE, ?_, ?_, ?_, ?_⟩
      · rw [hFa s ⟨le_rfl, hsm.le⟩, hF0]
      · intro F' h0' hF' y hy
        have e1 : ∀ y ∈ Icc s (x (m + 1)), F' y = F1 y := by
          refine hu1 F' h0' ?_
          have := hF' m hm
          rwa [hend, max_eq_left hs.1] at this
        have e2 : ∀ y ∈ Icc (x (m + 1)) T, F' y = F2 y :=
          hu2 F' (by rw [e1 _ ⟨hsm.le, le_rfl⟩]) (wedge_mono hsm.le hF')
        rcases lt_or_ge y (x (m + 1)) with h | h
        · rw [e1 y ⟨hy.1, h.le⟩, hFa y ⟨hy.1, h.le⟩]
        · rw [e2 y ⟨h, hy.2⟩, hFb y h]
      · intro hv y hy i
        rcases lt_or_ge y (x (m + 1)) with h | h
        · rw [hFa y ⟨hy.1, h.le⟩]; exact hn1 hv y ⟨hy.1, h.le⟩ i
        · rw [hFb y h]; exact hn2 (fun i => hn1 hv _ ⟨hsm.le, le_rfl⟩ i) y ⟨h, hy.2⟩ i
      · intro hv i0 hi0 y hy i
        have hpos1 := hp1 hv i0 hi0
        rcases le_or_gt y (x (m + 1)) with h | h
        · rw [hFa y ⟨hy.1.le, h⟩]; exact hpos1 y ⟨hy.1, h⟩ i
        · rw [hFb y h.le]
          exact hp2 (fun i => hn1 hv _ ⟨hsm.le, le_rfl⟩ i) i (hpos1 _ ⟨hsm, le_rfl⟩ i) y
            ⟨h, hy.2⟩ i
      · intro G hG hv hvG y hy i
        have hG0 := evo_nonneg O.hM hEc hS0 hG (fun i => (hv i).trans (hvG i))
        have hc1' := hc1 G (evolves_end hm1 hG) (fun y hy => hG0 y ⟨hy.1, hy.2.trans hm1⟩) hvG
        rcases lt_or_ge y (x (m + 1)) with h | h
        · rw [hFa y ⟨hy.1, h.le⟩]; exact hc1' y ⟨hy.1, h.le⟩ i
        · rw [hFb y h]
          exact hc2 G (evolves_start hsm.le hG) (fun i => hn1 hv _ ⟨hsm.le, le_rfl⟩ i)
            (fun i => hc1' _ ⟨hsm.le, le_rfl⟩ i) y ⟨h, hy.2⟩ i

lemma wtree (O : OSet T M E k x z P) : ∀ t : LostLineages.Tree σ, t.Dated → t.age < T →
    ∃ F, TreeRule M.lam (WeightedEdge T M k x P) t F ∧ (∀ u ∈ Icc t.age T, ∀ i, 0 ≤ F u i) ∧
      (∀ G, SampleLike T M (fun _ => 1) E t G → ∀ u ∈ Icc t.age T, ∀ i, F u i ≤ G u i) ∧
      (∀ u ∈ Ioc t.age T, ∀ i, 0 < F u i) ∧
      (∀ F', TreeRule M.lam (WeightedEdge T M k x P) t F' → ∀ u ∈ Icc t.age T, F' u = F u) := by
  intro t
  induction t with
  | tip j =>
    intro _ _
    obtain ⟨F, hF0, hW, hu, hn, hp, hc⟩ := wgoal_all O k 0 (Nat.zero_le _) (by omega) 0
      ⟨O.hx.1.le, O.hT.le⟩ (fun i => if i = j then 1 else 0)
    have hv : ∀ i, 0 ≤ (fun i => if i = j then (1 : ℝ) else 0) i := fun i => by
      dsimp only; split_ifs <;> norm_num
    refine ⟨F, ⟨fun i => by rw [hF0], hW⟩, hn hv,
      fun G hG => hc G hG.2 hv (fun i => le_of_eq (by rw [hG.1 i])), hp hv j (by simp),
      fun F' hF' => hu F' (funext hF'.1) hF'.2⟩
  | node u l r ihl ihr =>
    intro ht hage
    have hu : u < T := hage
    have hu0 : 0 ≤ u := Tree.age_nonneg _ ht
    obtain ⟨L, hL, -, hLc, hLp, hLu⟩ := ihl ht.2.2.1 (ht.1.trans hu)
    obtain ⟨R, hR, -, hRc, hRp, hRu⟩ := ihr ht.2.2.2 (ht.2.1.trans hu)
    have hlam : ∀ i, 0 < M.lam u i := fun i => O.hM.lam_pos u ⟨hu0, hu.le⟩ i
    have hLx : ∀ i, 0 < L u i := fun i => hLp u ⟨ht.1, hu.le⟩ i
    have hRx : ∀ i, 0 < R u i := fun i => hRp u ⟨ht.2.1, hu.le⟩ i
    obtain ⟨F, hF0, hW, huq, hn, hp, hc⟩ := wgoal_all O k 0 (Nat.zero_le _) (by omega) u
      (by rw [O.hx.1]; exact ⟨hu0, hu.le⟩) (fun i => M.lam u i * L u i * R u i)
    have hv : ∀ i, 0 ≤ (fun i => M.lam u i * L u i * R u i) i := fun i =>
      (mul_pos (mul_pos (hlam i) (hLx i)) (hRx i)).le
    refine ⟨F, ⟨⟨L, R, hL, hR, fun i => by rw [hF0]⟩, hW⟩, hn hv, fun G hG => ?_,
      hp hv (treeState l) (mul_pos (mul_pos (hlam _) (hLx _)) (hRx _)), fun F' hF' => ?_⟩
    · obtain ⟨⟨Gl, Gr, hGl, hGr, hGx⟩, hGe⟩ := hG
      refine hc G hGe hv (fun i => ?_)
      rw [hGx i]
      have h1 := hLc Gl hGl u ⟨ht.1.le, hu.le⟩ i
      have h2 := hRc Gr hGr u ⟨ht.2.1.le, hu.le⟩ i
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (hlam i).le) h2 (hRx i).le
        (mul_nonneg (hlam i).le ((hLx i).le.trans h1))
    · obtain ⟨⟨L', R', hL', hR', h'⟩, hW'⟩ := hF'
      exact huq F' (funext fun i => by
        rw [h' i, hLu L' hL' u ⟨ht.1.le, hu.le⟩, hRu R' hR' u ⟨ht.2.1.le, hu.le⟩]) hW'

end WO

/-- O. The weighted tree density exists uniquely and lies between zero and the
ordinary density. It is strictly positive above the root. -/
theorem weighted_like_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (z : ℕ → σ → ℝ) (hz : CensusWeights k z)
    (P : ℕ → ℝ → σ → ℝ) (hP : WeightedEmpty T M k x z P)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t) :
    ∃ F, TreeRule M.lam (WeightedEdge T M k x P) t F ∧
      (∀ u ∈ Icc t.age T, ∀ i, 0 ≤ F u i ∧ F u i ≤ plain T M (fun _ => 1) E t u i) ∧
      (∀ u ∈ Ioc t.age T, ∀ i, 0 < F u i) ∧
      ∀ F', TreeRule M.lam (WeightedEdge T M k x P) t F' →
        ∀ u ∈ Icc t.age T, F' u = F u := by
  obtain ⟨P₀, -, hb₀, hu₀⟩ := weighted_empty_exists hT M hM E hE k x hx z hz
  have O : OSet T M E k x z P := ⟨hT, hM, hE, hx, hP, fun j hj u hu i => by
    rw [hu₀ P hP j hj u hu]; exact hb₀ j hj u hu i⟩
  have hS1 : SampleEmpty T M (fun _ => 1) E := ⟨fun i => by simp [hE.today], hE.ode⟩
  have hρ1 : Sampling (fun _ : σ => (1 : ℝ)) := fun _ => ⟨zero_lt_one, le_rfl⟩
  obtain ⟨F₀, hF₀, -, -, -⟩ := sample_like_exists hT M hM _ hρ1 E hS1 t ht hage
  have hpl : SampleLike T M (fun _ => 1) E t (plain T M (fun _ => 1) E t) :=
    Classical.epsilon_spec ⟨F₀, hF₀⟩
  obtain ⟨F, hF, hn, hc, hp, hu⟩ := wtree O t ht hage
  exact ⟨F, hF, fun u hu i => ⟨hn u hu i, hc _ hpl u hu i⟩, hp, hu⟩

/-! ## P: integral representation -/

lemma int_deriv' {s t : ℝ} (hst : s ≤ t) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc s t)) :
    ∀ y ∈ Icc s t, HasDerivWithinAt (fun y => ∫ v in s..y, m v) (m y) (Icc s t) y := by
  set m' : ℝ → ℝ := IccExtend hst ((Icc s t).domRestrict m) with hm'
  have hc : Continuous m' := (continuousOn_iff_continuous_domRestrict.1 hm).Icc_extend'
  have he : ∀ y ∈ Icc s t, m' y = m y := fun y hy => by
    rw [hm', IccExtend_of_mem _ _ hy]; rfl
  have hI : ∀ y ∈ Icc s t, ∫ v in s..y, m v = ∫ v in s..y, m' v := fun y hy =>
    intervalIntegral.integral_congr fun v hv => by
      rw [uIcc_of_le hy.1] at hv; exact (he v ⟨hv.1, hv.2.trans hy.2⟩).symm
  intro y hy
  have hd := (hc.integral_hasStrictDerivAt s y).hasDerivAt.hasDerivWithinAt (s := Icc s t)
  rw [he y hy] at hd
  exact hd.congr (fun w hw => hI w hw) (hI y hy)

lemma int_split {s t : ℝ} {h : ℝ → ℝ} (hh : ContinuousOn h (Icc s t)) {v r : ℝ}
    (hv : s ≤ v) (hvr : v ≤ r) (hr : r ≤ t) :
    ∫ w in v..r, h w = (∫ w in s..r, h w) - ∫ w in s..v, h w := by
  have h1 : IntervalIntegrable h MeasureTheory.volume s v :=
    (hh.mono (by rw [uIcc_of_le hv]; exact Icc_subset_Icc le_rfl (hvr.trans hr))).intervalIntegrable
  have h2 : IntervalIntegrable h MeasureTheory.volume v r :=
    (hh.mono (by rw [uIcc_of_le hvr]; exact Icc_subset_Icc hv hr)).intervalIntegrable
  have := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

lemma duhamel_rw {s t : ℝ} {h q : ℝ → ℝ} (hh : ContinuousOn h (Icc s t)) {r : ℝ}
    (hr : r ∈ Icc s t) :
    ∫ v in s..r, Real.exp (-∫ w in v..r, h w) * q v =
      Real.exp (-∫ w in s..r, h w) * ∫ v in s..r, Real.exp (∫ w in s..v, h w) * q v := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hr.1] at hv
  rw [int_split hh hv.1 hv.2 hr.2, show -((∫ w in s..r, h w) - ∫ w in s..v, h w) =
    -(∫ w in s..r, h w) + ∫ w in s..v, h w by ring, Real.exp_add]
  ring

lemma duhamel_fwd {s t : ℝ} (hst : s ≤ t) {h q f : ℝ → ℝ} (hh : ContinuousOn h (Icc s t))
    (hq : ContinuousOn q (Icc s t))
    (hf : ∀ y ∈ Icc s t, HasDerivWithinAt f (-h y * f y + q y) (Icc s t) y) :
    ∀ r ∈ Icc s t, f r = Real.exp (-∫ v in s..r, h v) * f s +
      ∫ v in s..r, Real.exp (-∫ w in v..r, h w) * q v := by
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun y => ∫ v in s..y, h v := ⟨_, rfl⟩
  have hH : ∀ y ∈ Icc s t, HasDerivWithinAt H (h y) (Icc s t) y := by
    rw [hHdef]; exact int_deriv' hst hh
  have hHc : ContinuousOn H (Icc s t) := fun y hy => (hH y hy).continuousWithinAt
  have heq : ContinuousOn (fun v => Real.exp (H v) * q v) (Icc s t) :=
    (Real.continuous_exp.comp_continuousOn hHc).mul hq
  have hI := int_deriv' hst heq
  have hΦ : ∀ y ∈ Icc s t, HasDerivWithinAt
      (fun y => Real.exp (H y) * f y - ∫ v in s..y, Real.exp (H v) * q v) 0 (Icc s t) y := by
    intro y hy
    exact ((((hH y hy).exp).mul (hf y hy)).sub (hI y hy)).congr_deriv (by ring)
  have hc := const_of_hd hΦ
  intro r hr
  have e := hc r hr
  beta_reduce at e
  have hs0 : H s = 0 := by rw [hHdef]; exact intervalIntegral.integral_same
  rw [hs0, intervalIntegral.integral_same, Real.exp_zero, one_mul, sub_zero] at e
  rw [duhamel_rw hh hr]
  have hHr : (∫ v in s..r, h v) = H r := by rw [hHdef]
  have hHv : (fun v => Real.exp (∫ w in s..v, h w) * q v) = fun v => Real.exp (H v) * q v := by
    rw [hHdef]
  rw [hHr, hHv, Real.exp_neg]
  have hpos := Real.exp_pos (H r)
  field_simp
  linarith

lemma duhamel_bwd {s t : ℝ} (hst : s ≤ t) {h q f : ℝ → ℝ} (hh : ContinuousOn h (Icc s t))
    (hq : ContinuousOn q (Icc s t))
    (hrep : ∀ r ∈ Icc s t, f r = Real.exp (-∫ v in s..r, h v) * f s +
      ∫ v in s..r, Real.exp (-∫ w in v..r, h w) * q v) :
    ∀ y ∈ Icc s t, HasDerivWithinAt f (-h y * f y + q y) (Icc s t) y := by
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ℝ, H = fun y => ∫ v in s..y, h v := ⟨_, rfl⟩
  have hH : ∀ y ∈ Icc s t, HasDerivWithinAt H (h y) (Icc s t) y := by
    rw [hHdef]; exact int_deriv' hst hh
  have hHc : ContinuousOn H (Icc s t) := fun y hy => (hH y hy).continuousWithinAt
  have heq : ContinuousOn (fun v => Real.exp (H v) * q v) (Icc s t) :=
    (Real.continuous_exp.comp_continuousOn hHc).mul hq
  have hI := int_deriv' hst heq
  have hg : ∀ r ∈ Icc s t, f r =
      Real.exp (-H r) * (f s + ∫ v in s..r, Real.exp (H v) * q v) := by
    intro r hr
    rw [hrep r hr, duhamel_rw hh hr]
    have hHr : (∫ v in s..r, h v) = H r := by rw [hHdef]
    have hHv : (fun v => Real.exp (∫ w in s..v, h w) * q v) = fun v => Real.exp (H v) * q v := by
      rw [hHdef]
    rw [hHr, hHv]
    ring
  intro y hy
  have hd := (((hH y hy).neg).exp).mul ((hI y hy).const_add (f s))
  refine (hd.congr (fun w hw => hg w hw) (hg y hy)).congr_deriv ?_
  rw [hg y hy]
  have : Real.exp (-H y) * Real.exp (H y) = 1 := by rw [← Real.exp_add]; simp
  linear_combination q y * this

section WP
variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ} {z : ℕ → σ → ℝ}
  {P : ℕ → ℝ → σ → ℝ}

/-- The normalized empty differences. -/
def dOf (E : ℝ → σ → ℝ) (P : ℕ → ℝ → σ → ℝ) (j : ℕ) (u : ℝ) (i : σ) : ℝ :=
  (E u i - P j u i) / (1 - E u i)

lemma OSet.sub (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) :
    Icc (x j) (intervalEnd T k x j) ⊆ Icc 0 T :=
  Icc_subset_Icc (cd_range O.hx j hj).1 (cd_range O.hx j hj).2.2

lemma OSet.surv (O : OSet T M E k x z P) : ∀ y ∈ Icc 0 T, ∀ i, 0 < 1 - E y i := fun y hy i => by
  linarith [(ext_bounds O.hT.le O.hM O.hE y hy i).2]

lemma d_ode (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) :
    ∀ y ∈ Icc (x j) (intervalEnd T k x j), ∀ i, HasDerivWithinAt (fun y => dOf E P j y i)
      (switching (seenSwitch M E y) (dOf E P j y) i -
        seenSplit M E y i * dOf E P j y i * (1 + dOf E P j y i))
      (Icc (x j) (intervalEnd T k x j)) y := by
  intro y hy i
  have hsub := O.sub hj
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => (O.surv y (hsub hy) i).ne'
  have hE' := (O.hE.ode y (hsub hy) i).mono hsub
  have hP' := O.hP.2.2 j hj y hy i
  refine ((hE'.sub hP').div (hE'.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (dOf E P j y) i
      = switching (M.q y) (fun l => E y l - P j y l) i / (1 - E y i)
        + (E y i - P j y i) * switching (M.q y) (E y) i / (1 - E y i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    have hl := hs l
    simp only [seenSwitch, dOf]
    field_simp
    ring
  rw [h1, switching_sub, seenSplit]
  have hi := hs i
  simp only [dOf, Pi.sub_apply]
  field_simp
  ring

lemma f_ode (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (ha : x j ≤ a)
    (hb : b ≤ intervalEnd T k x j) {F : ℝ → σ → ℝ} (hF : Evolves b M (P j) a F) :
    ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => F y i / (1 - E y i))
      (switching (seenSwitch M E y) (fun l => F y l / (1 - E y l)) i -
        seenSplit M E y i * (1 + 2 * dOf E P j y i) * (F y i / (1 - E y i))) (Icc a b) y := by
  intro y hy i
  have hsub : Icc a b ⊆ Icc 0 T := (Icc_subset_Icc ha hb).trans (O.sub hj)
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => (O.surv y (hsub hy) i).ne'
  have hE' := (O.hE.ode y (hsub hy) i).mono hsub
  refine ((hF y hy i).div (hE'.const_sub 1) (hs i)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (fun l => F y l / (1 - E y l)) i
      = switching (M.q y) (F y) i / (1 - E y i)
        + F y i * switching (M.q y) (E y) i / (1 - E y i) ^ 2 := by
    simp only [switching, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    have hl := hs l
    simp only [seenSwitch]
    field_simp
    ring
  rw [h1, seenSplit]
  have hi := hs i
  simp only [dOf]
  field_simp
  ring

lemma g_ode (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (ha : x j ≤ a)
    (hb : b ≤ intervalEnd T k x j) {f : ℝ → σ → ℝ}
    (hf : ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => f y i)
      (switching (seenSwitch M E y) (f y) i -
        seenSplit M E y i * (1 + 2 * dOf E P j y i) * f y i) (Icc a b) y) :
    Evolves b M (P j) a (fun y i => f y i * (1 - E y i)) := by
  intro y hy i
  have hsub : Icc a b ⊆ Icc 0 T := (Icc_subset_Icc ha hb).trans (O.sub hj)
  have hs : ∀ i, 1 - E y i ≠ 0 := fun i => (O.surv y (hsub hy) i).ne'
  have hE' := (O.hE.ode y (hsub hy) i).mono hsub
  refine ((hf y hy i).mul (hE'.const_sub 1)).congr_deriv ?_
  have h1 : switching (seenSwitch M E y) (f y) i * (1 - E y i) =
      switching (M.q y) (fun l => f y l * (1 - E y l)) i + f y i * switching (M.q y) (E y) i := by
    simp only [switching, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hi := hs i
    simp only [seenSwitch]
    field_simp
    ring
  have hdm : dOf E P j y i * (1 - E y i) = E y i - P j y i := div_mul_cancel₀ _ (hs i)
  simp only [seenSplit]
  linear_combination h1 + (-2 * M.lam y i * (1 - E y i) * f y i) * hdm

lemma wedge_cont (O : OSet T M E k x z P) {F : ℝ → σ → ℝ} : ∀ n m, m ≤ k → k = m + n →
    ∀ s ∈ Icc (x m) T, WeightedEdge T M k x P s F →
    ∀ i, ContinuousOn (fun y => F y i) (Icc s T) := by
  intro n
  induction n with
  | zero =>
    intro m hm hkm s hs hW i
    have hmk : m = k := by omega
    have hs' : s ∈ Icc (x k) T := by rw [← hmk]; exact hs
    have := hW k le_rfl
    rw [iend_k, max_eq_left hs'.1] at this
    exact fun y hy => (this y hy i).continuousWithinAt
  | succ n ih =>
    intro m hm hkm s hs hW i
    by_cases hsm : x (m + 1) ≤ s
    · exact ih (m + 1) (by omega) (by omega) s ⟨hsm, hs.2⟩ hW i
    · have hsm' : s < x (m + 1) := not_le.1 hsm
      have hmk : m < k := by omega
      have hm1 : x (m + 1) ≤ T :=
        (cd_range O.hx (m + 1) (by omega)).2.1.le.trans (cd_range O.hx (m + 1) (by omega)).2.2
      have h1 := hW m hm
      rw [iend_lt hmk, max_eq_left hs.1] at h1
      have c1 : ContinuousOn (fun y => F y i) (Icc s (x (m + 1))) := fun y hy =>
        (h1 y hy i).continuousWithinAt
      have c2 := ih (m + 1) (by omega) (by omega) (x (m + 1)) ⟨le_rfl, hm1⟩
        (wedge_mono hsm'.le hW) i
      rw [← Icc_union_Icc_eq_Icc hsm'.le hm1]
      exact c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc

lemma ss_cont (O : OSet T M E k x z P) {S : Set ℝ} (hS : S ⊆ Icc 0 T) (i : σ) :
    ContinuousOn (fun y => seenSplit M E y i) S :=
  ((O.hM.lam_cont i).mul (continuousOn_const.sub (O.hE.cont i))).mono hS

lemma sw_cont (O : OSet T M E k x z P) {S : Set ℝ} (hS : S ⊆ Icc 0 T) {i l : σ} (h : i ≠ l) :
    ContinuousOn (fun y => seenSwitch M E y i l) S :=
  (((O.hM.q_cont i l h).mul (continuousOn_const.sub (O.hE.cont l))).div
    (continuousOn_const.sub (O.hE.cont i)) (fun y hy => (O.surv y hy i).ne')).mono hS

lemma d_cont (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {S : Set ℝ}
    (hS : S ⊆ Icc (x j) (intervalEnd T k x j)) (i : σ) :
    ContinuousOn (fun y => dOf E P j y i) S := by
  have hPc : ContinuousOn (fun y => P j y i) (Icc (x j) (intervalEnd T k x j)) := fun y hy =>
    (O.hP.2.2 j hj y hy i).continuousWithinAt
  exact ((((O.hE.cont i).mono (O.sub hj)).sub hPc).div
    ((continuousOn_const.sub (O.hE.cont i)).mono (O.sub hj))
    (fun y hy => (O.surv y (O.sub hj hy) i).ne')).mono hS

lemma sw_form (r : σ → σ → ℝ) (g : σ → ℝ) (i : σ) :
    switching r g i = ∑ l ∈ Finset.univ.erase i, r i l * g l -
      (∑ l ∈ Finset.univ.erase i, r i l) * g i := by
  simp only [switching, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

lemma path_of_ode (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (ha : x j ≤ a)
    (hb : b ≤ intervalEnd T k x j) {f : ℝ → σ → ℝ}
    (hfc : ∀ i, ContinuousOn (fun y => f y i) (Icc a b))
    (hf : ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => f y i)
      (switching (seenSwitch M E y) (f y) i -
        seenSplit M E y i * (1 + 2 * dOf E P j y i) * f y i) (Icc a b) y) :
    ∀ s ∈ Icc a b, ∀ r ∈ Icc s b, ∀ i,
      f r i = noSwitchWeight (seenSplit M E) (seenSwitch M E) (dOf E P j) i s r * f s i +
        ∫ v in s..r, noSwitchWeight (seenSplit M E) (seenSwitch M E) (dOf E P j) i v r *
          (∑ l ∈ Finset.univ.erase i, seenSwitch M E v i l * f v l) := by
  intro s hs r hr i
  have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
  have hsubj : Icc a b ⊆ Icc (x j) (intervalEnd T k x j) := Icc_subset_Icc ha hb
  have hT0 : Icc a b ⊆ Icc 0 T := hsubj.trans (O.sub hj)
  have hh : ContinuousOn (fun v => seenSplit M E v i * (1 + 2 * dOf E P j v i) +
      ∑ l ∈ Finset.univ.erase i, seenSwitch M E v i l) (Icc s b) :=
    (((ss_cont O hT0 i).mul (continuousOn_const.add (continuousOn_const.mul
      (d_cont O hj hsubj i)))).add (continuousOn_finsetSum _ fun l hl =>
        sw_cont O hT0 (Finset.ne_of_mem_erase hl).symm)).mono hsub
  have hq : ContinuousOn (fun v => ∑ l ∈ Finset.univ.erase i, seenSwitch M E v i l * f v l)
      (Icc s b) :=
    (continuousOn_finsetSum _ fun l hl =>
      (sw_cont O hT0 (Finset.ne_of_mem_erase hl).symm).mul (hfc l)).mono hsub
  exact duhamel_fwd hs.2 hh hq (f := fun y => f y i)
    (fun y hy => ((hf y (hsub hy) i).mono hsub).congr_deriv (by rw [sw_form]; ring)) r hr

lemma ode_of_path (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {a b : ℝ} (ha : x j ≤ a)
    (hb : b ≤ intervalEnd T k x j) (hab : a ≤ b) {f : ℝ → σ → ℝ}
    (hfc : ∀ i, ContinuousOn (fun y => f y i) (Icc a b))
    (hrep : ∀ r ∈ Icc a b, ∀ i,
      f r i = noSwitchWeight (seenSplit M E) (seenSwitch M E) (dOf E P j) i a r * f a i +
        ∫ v in a..r, noSwitchWeight (seenSplit M E) (seenSwitch M E) (dOf E P j) i v r *
          (∑ l ∈ Finset.univ.erase i, seenSwitch M E v i l * f v l)) :
    ∀ y ∈ Icc a b, ∀ i, HasDerivWithinAt (fun y => f y i)
      (switching (seenSwitch M E y) (f y) i -
        seenSplit M E y i * (1 + 2 * dOf E P j y i) * f y i) (Icc a b) y := by
  intro y hy i
  have hsubj : Icc a b ⊆ Icc (x j) (intervalEnd T k x j) := Icc_subset_Icc ha hb
  have hT0 : Icc a b ⊆ Icc 0 T := hsubj.trans (O.sub hj)
  have hh : ContinuousOn (fun v => seenSplit M E v i * (1 + 2 * dOf E P j v i) +
      ∑ l ∈ Finset.univ.erase i, seenSwitch M E v i l) (Icc a b) :=
    ((ss_cont O hT0 i).mul (continuousOn_const.add (continuousOn_const.mul
      (d_cont O hj hsubj i)))).add (continuousOn_finsetSum _ fun l hl =>
        sw_cont O hT0 (Finset.ne_of_mem_erase hl).symm)
  have hq : ContinuousOn (fun v => ∑ l ∈ Finset.univ.erase i, seenSwitch M E v i l * f v l)
      (Icc a b) :=
    continuousOn_finsetSum _ fun l hl =>
      (sw_cont O hT0 (Finset.ne_of_mem_erase hl).symm).mul (hfc l)
  exact (duhamel_bwd hab hh hq (f := fun y => f y i) (fun r hr => hrep r hr i) y hy).congr_deriv
    (by rw [sw_form]; ring)

lemma edge_path (O : OSet T M E k x z P) {u : ℝ} (hu0 : 0 ≤ u) (huT : u ≤ T) {F : ℝ → σ → ℝ}
    (hW : WeightedEdge T M k x P u F) :
    PathEdge T (seenSplit M E) (seenSwitch M E) k x (dOf E P) u
      (fun y i => F y i / (1 - E y i)) := by
  have hFc := wedge_cont O k 0 (Nat.zero_le _) (by omega) u (by rw [O.hx.1]; exact ⟨hu0, huT⟩) hW
  have hfc : ∀ i, ContinuousOn (fun y => F y i / (1 - E y i)) (Icc u T) := fun i =>
    (hFc i).div (continuousOn_const.sub ((O.hE.cont i).mono (Icc_subset_Icc hu0 le_rfl)))
      (fun y hy => (O.surv y ⟨hu0.trans hy.1, hy.2⟩ i).ne')
  refine ⟨hfc, fun j hj s hs r hr i => ?_⟩
  exact path_of_ode O hj (le_max_right _ _) le_rfl
    (fun i => (hfc i).mono (Icc_subset_Icc (le_max_left _ _) (cd_range O.hx j hj).2.2))
    (f_ode O hj (le_max_right _ _) le_rfl (hW j hj)) s hs r hr i

lemma edge_back (O : OSet T M E k x z P) {u : ℝ} {f : ℝ → σ → ℝ}
    (hpe : PathEdge T (seenSplit M E) (seenSwitch M E) k x (dOf E P) u f) :
    WeightedEdge T M k x P u (fun y i => f y i * (1 - E y i)) := by
  intro j hj
  by_cases hab : max u (x j) ≤ intervalEnd T k x j
  · have hfc : ∀ i, ContinuousOn (fun y => f y i) (Icc (max u (x j)) (intervalEnd T k x j)) :=
      fun i => (hpe.1 i).mono (Icc_subset_Icc (le_max_left _ _) (cd_range O.hx j hj).2.2)
    exact g_ode O hj (le_max_right _ _) le_rfl (ode_of_path O hj (le_max_right _ _) le_rfl hab
      hfc (fun r hr i => hpe.2 j hj _ ⟨le_rfl, hab⟩ r hr i))
  · exact evolves_trivial (not_le.1 hab).le

lemma path_tree (O : OSet T M E k x z P) : ∀ t : LostLineages.Tree σ, t.Dated → t.age < T →
    ∀ F, TreeRule M.lam (WeightedEdge T M k x P) t F →
    TreeRule (seenSplit M E) (PathEdge T (seenSplit M E) (seenSwitch M E) k x (dOf E P)) t
      (fun y i => F y i / (1 - E y i)) := by
  intro t
  induction t with
  | tip j =>
    intro _ _ F hF
    refine ⟨fun i => ?_, edge_path O le_rfl O.hT.le hF.2⟩
    show F 0 i / (1 - E 0 i) = _
    rw [hF.1 i, O.hE.today i, sub_zero, div_one]
  | node u l r ihl ihr =>
    intro ht hage F hF
    obtain ⟨⟨L, R, hL, hR, hu⟩, hW⟩ := hF
    have huT : u < T := hage
    have hu0 : 0 ≤ u := Tree.age_nonneg _ ht
    refine ⟨⟨_, _, ihl ht.2.2.1 (ht.1.trans huT) L hL, ihr ht.2.2.2 (ht.2.1.trans huT) R hR,
      fun i => ?_⟩, edge_path O hu0 huT.le hW⟩
    have hs := (O.surv u ⟨hu0, huT.le⟩ i).ne'
    show F u i / (1 - E u i) = seenSplit M E u i * (L u i / (1 - E u i)) * (R u i / (1 - E u i))
    rw [hu i, seenSplit]
    field_simp

lemma path_back (O : OSet T M E k x z P) : ∀ t : LostLineages.Tree σ, ∀ f,
    TreeRule (seenSplit M E) (PathEdge T (seenSplit M E) (seenSwitch M E) k x (dOf E P)) t f →
    TreeRule M.lam (WeightedEdge T M k x P) t (fun y i => f y i * (1 - E y i)) := by
  intro t
  induction t with
  | tip j =>
    intro f hf
    refine ⟨fun i => ?_, edge_back O hf.2⟩
    show f 0 i * (1 - E 0 i) = _
    rw [hf.1 i, O.hE.today i, sub_zero, mul_one]
  | node u l r ihl ihr =>
    intro f hf
    obtain ⟨⟨L, R, hL, hR, hu⟩, hW⟩ := hf
    refine ⟨⟨_, _, ihl L hL, ihr R hR, fun i => ?_⟩, edge_back O hW⟩
    show f u i * (1 - E u i) = M.lam u i * (L u i * (1 - E u i)) * (R u i * (1 - E u i))
    rw [hu i, seenSplit]
    ring

lemma carried_le (O : OSet T M E k x z P) {j : ℕ} (hj : j ≤ k) {u v : ℝ → σ → ℝ}
    (hu : Carried (intervalEnd T k x j) M E (x j) (u (x j)) u)
    (hv : Carried (intervalEnd T k x j) M E (x j) (v (x j)) v)
    (h0 : ∀ i, v (x j) i ≤ u (x j) i) :
    ∀ y ∈ Icc (x j) (intervalEnd T k x j), ∀ i, v y i ≤ u y i := by
  have hsub := O.sub hj
  have hL : LinF (seenSwitch M E) (fun y i => seenSplit M E y i * (1 + u y i + v y i))
      (x j) (intervalEnd T k x j) (fun y i => u y i - v y i) (fun _ _ => 0) := fun y hy i =>
    ((hu.2 y hy i).sub (hv.2 y hy i)).congr_deriv (by beta_reduce; rw [switching_sub]; ring)
  have hc : ∀ i, ContinuousOn (fun y => seenSplit M E y i * (1 + u y i + v y i))
      (Icc (x j) (intervalEnd T k x j)) := fun i =>
    (ss_cont O hsub i).mul ((continuousOn_const.add (fun y hy => (hu.2 y hy i).continuousWithinAt)).add
      (fun y hy => (hv.2 y hy i).continuousWithinAt))
  have hq0 : ∀ y ∈ Icc (x j) (intervalEnd T k x j), ∀ i l, i ≠ l → 0 ≤ seenSwitch M E y i l :=
    fun y hy i l h => div_nonneg (mul_nonneg (O.hM.q_nonneg y (hsub hy) i l h)
      (O.surv y (hsub hy) l).le) (O.surv y (hsub hy) i).le
  intro y hy i
  exact sub_nonneg.1 (linF_nonneg hq0 hc hL (fun _ _ _ => le_rfl)
    (fun i => sub_nonneg.2 (h0 i)) y hy i)

lemma wedge_transfer {P' : ℕ → ℝ → σ → ℝ}
    (heq : ∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j), P' j u = P j u) {u : ℝ}
    {F : ℝ → σ → ℝ} (hW : WeightedEdge T M k x P' u F) : WeightedEdge T M k x P u F :=
  fun j hj y hy i => (hW j hj y hy i).congr_deriv (by
    rw [heq j hj y ⟨(le_max_right _ _).trans hy.1, hy.2⟩])

lemma treeRule_mono {b : ℝ → σ → ℝ} {e e' : ℝ → (ℝ → σ → ℝ) → Prop}
    (h : ∀ u F, e u F → e' u F) : ∀ t F, TreeRule b e t F → TreeRule b e' t F := by
  intro t
  induction t with
  | tip j => exact fun F hF => ⟨hF.1, h _ _ hF.2⟩
  | node u l r ihl ihr =>
    rintro F ⟨⟨L, R, hL, hR, hx⟩, hW⟩
    exact ⟨⟨L, R, ihl L hL, ihr R hR, hx⟩, h _ _ hW⟩

end WP

/-- P. The unique carried vectors and first-switch equations recover the joint
generating function. The extinction-conditioned formula holds when defined. -/
theorem census_paths {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t)
    (z : ℕ → σ → ℝ) (hz : CensusWeights k z)
    (P : ℕ → ℝ → σ → ℝ) (hP : WeightedEmpty T M k x z P) :
    ∃ d F, CensusJumps T M E k x z d ∧
      (∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j), ∀ i,
        0 ≤ d j u i ∧ d j u i = (E u i - P j u i) / (1 - E u i)) ∧
      (∀ d', CensusJumps T M E k x z d' → ∀ j ≤ k,
        ∀ u ∈ Icc (x j) (intervalEnd T k x j), d' j u = d j u) ∧
      TreeRule (seenSplit M E)
        (PathEdge T (seenSplit M E) (seenSwitch M E) k x d) t F ∧
      (∀ F', TreeRule (seenSplit M E)
        (PathEdge T (seenSplit M E) (seenSwitch M E) k x d) t F' →
          ∀ u ∈ Icc t.age T, F' u = F u) ∧
      jointPGF T o M E t k x z =
        F T o / (plain T M (fun _ => 1) E t T o / (1 - E T o)) ∧
      (0 < E T o → P k T o / E T o = 1 - d k T o / lossOdds E T o) := by
  obtain ⟨P₀, -, hb₀, hu₀⟩ := weighted_empty_exists hT M hM E hE k x hx z hz
  have O : OSet T M E k x z P := ⟨hT, hM, hE, hx, hP, fun j hj u hu i => by
    rw [hu₀ P hP j hj u hu]; exact hb₀ j hj u hu i⟩
  obtain ⟨F, hF, -, -, -, hFu⟩ := wtree O t ht hage
  have hsurv := O.surv
  have hCJ : CensusJumps T M E k x z (dOf E P) := by
    refine ⟨funext fun i => ?_, fun j hj i => ?_, fun j hj => ⟨rfl, d_ode O hj⟩⟩
    · simp [dOf, hE.today, hP.1]
    · simp only [dOf, lossOdds]; rw [hP.2.1 j hj i]; ring
  refine ⟨dOf E P, fun y i => F y i / (1 - E y i), hCJ, fun j hj u hu i => ⟨?_, rfl⟩,
    fun d' hd' => ?_, path_tree O t ht hage F hF, fun F' hF' u hu => ?_, ?_, fun he => ?_⟩
  · exact div_nonneg (sub_nonneg.2 (O.hPb j hj u hu i).2) (hsurv u (O.sub hj hu) i).le
  · have key : ∀ j ≤ k, d' j (x j) = dOf E P j (x j) →
        ∀ u ∈ Icc (x j) (intervalEnd T k x j), d' j u = dOf E P j u := fun j hj h0 u hu =>
      funext fun i => le_antisymm
        (carried_le O hj (hCJ.2.2 j hj) (hd'.2.2 j hj) (fun i => by rw [h0]) u hu i)
        (carried_le O hj (hd'.2.2 j hj) (hCJ.2.2 j hj) (fun i => by rw [h0]) u hu i)
    intro j
    induction j with
    | zero => intro hj; exact key 0 hj (by rw [hx.1, hd'.1, hCJ.1])
    | succ j ih =>
      intro hj
      have hjk : j < k := by omega
      refine key (j + 1) hj (funext fun i => ?_)
      have hmem : x (j + 1) ∈ Icc (x j) (intervalEnd T k x j) := by
        rw [iend_lt hjk]; exact ⟨(hx.2.1 j hjk).le, le_rfl⟩
      rw [hd'.2.1 j hjk i, hCJ.2.1 j hjk i, ih hjk.le _ hmem]
  · have hG := path_back O t F' hF'
    have := hFu _ hG u hu
    funext i
    have hs := (hsurv u ⟨(Tree.age_nonneg t ht).trans hu.1, hu.2⟩ i).ne'
    have e : F' u i * (1 - E u i) = F u i := congrFun this i
    show F' u i = F u i / (1 - E u i)
    rw [← e]
    field_simp
  · have hPe : WeightedEmpty T M k x z (Classical.epsilon (WeightedEmpty T M k x z)) :=
      Classical.epsilon_spec ⟨P, hP⟩
    have O' : OSet T M E k x z (Classical.epsilon (WeightedEmpty T M k x z)) :=
      ⟨hT, hM, hE, hx, hPe, fun j hj u hu i => by
        rw [hu₀ _ hPe j hj u hu]; exact hb₀ j hj u hu i⟩
    obtain ⟨F₁, hF₁, -⟩ := wtree O' t ht hage
    have hFe := Classical.epsilon_spec (p := TreeRule M.lam
      (WeightedEdge T M k x (Classical.epsilon (WeightedEmpty T M k x z))) t) ⟨F₁, hF₁⟩
    have heqP : ∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j),
        Classical.epsilon (WeightedEmpty T M k x z) j u = P j u := fun j hj u hu =>
      (hu₀ _ hPe j hj u hu).trans (hu₀ P hP j hj u hu).symm
    have hT' := hFu _ (treeRule_mono (fun u F hW => wedge_transfer heqP hW) t _ hFe) T
      ⟨hage.le, le_rfl⟩
    have hs := (hsurv T ⟨hT.le, le_rfl⟩ o).ne'
    show Classical.epsilon (TreeRule M.lam
        (WeightedEdge T M k x (Classical.epsilon (WeightedEmpty T M k x z))) t) T o /
        plain T M (fun _ => 1) E t T o =
      F T o / (1 - E T o) / (plain T M (fun _ => 1) E t T o / (1 - E T o))
    rw [hT', div_div_div_cancel_right₀ hs]
  · have hs := (hsurv T ⟨hT.le, le_rfl⟩ o).ne'
    have hE0 := he.ne'
    simp only [dOf, lossOdds]
    rw [div_div_div_cancel_right₀ hs, sub_div, div_self hE0]
    ring

section MassTools
open Topology

/-- Monomial `z^n`. -/
def mono {I : Type} [Fintype I] (z : I → ℝ) (n : I → ℕ) : ℝ := ∏ a, z a ^ n a

/-- One-variable identity theorem on `[0,1)`. -/
lemma pow_series_zero (a : ℕ → ℝ) (ha : Summable a)
    (h : ∀ u ∈ Ico (0 : ℝ) 1, ∑' k, a k * u ^ k = 0) : ∀ m, a m = 0 := by
  have habs : Summable (fun k => |a k|) := ha.abs
  have hsu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, Summable (fun k => a (k + j) * u ^ k) := by
    intro u hu j
    refine Summable.of_norm_bounded ((summable_nat_add_iff j).2 habs) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1 hu.2)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    -- for u ∈ (0,1): ∑ a (k+m) u^k = 0
    have key : ∀ u ∈ Ioo (0 : ℝ) 1, ∑' k, a (k + m) * u ^ k = 0 := by
      intro u hu
      have h0 := h u ⟨hu.1.le, hu.2⟩
      have hs : Summable (fun k => a k * u ^ k) := by
        simpa using hsu u ⟨hu.1.le, hu.2.le⟩ 0
      rw [← hs.sum_add_tsum_nat_add m] at h0
      have hz : ∑ i ∈ Finset.range m, a i * u ^ i = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.1 hi), zero_mul]
      rw [hz, zero_add] at h0
      have : ∑' k, a (k + m) * u ^ (k + m) = u ^ m * ∑' k, a (k + m) * u ^ k := by
        rw [← tsum_mul_left]; congr 1; ext k; ring
      rw [this] at h0
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hu.1.ne')
    set C := ∑' k, |a k|
    have hb : ∀ u ∈ Ioo (0 : ℝ) 1, |a m| ≤ u * C := by
      intro u hu
      have e := key u hu
      have hs := hsu u ⟨hu.1.le, hu.2.le⟩ m
      rw [← hs.sum_add_tsum_nat_add 1] at e
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_zero, mul_one] at e
      have : ∑' k, a (k + 1 + m) * u ^ (k + 1) = u * ∑' k, a (k + 1 + m) * u ^ k := by
        rw [← tsum_mul_left]; congr 1; ext k; ring
      rw [this] at e
      have hs1 := hsu u ⟨hu.1.le, hu.2.le⟩ (1 + m)
      have hle : |∑' k, a (k + 1 + m) * u ^ k| ≤ C := by
        calc |∑' k, a (k + 1 + m) * u ^ k| ≤ ∑' k, |a (k + 1 + m) * u ^ k| := by
              have := norm_tsum_le_tsum_norm (f := fun k => a (k + 1 + m) * u ^ k)
                (by simpa [add_assoc, add_comm 1 m] using hs1.norm)
              simpa [Real.norm_eq_abs] using this
          _ ≤ ∑' k, |a (k + (1 + m))| := by
              refine Summable.tsum_le_tsum (fun k => ?_) ?_ ((summable_nat_add_iff _).2 habs)
              · rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _), add_assoc]
                exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hu.1.le hu.2.le)
              · simpa [add_assoc, add_comm 1 m] using hs1.abs
          _ ≤ C := by
              have := habs.sum_add_tsum_nat_add (1 + m)
              have h2 : 0 ≤ ∑ i ∈ Finset.range (1 + m), |a i| :=
                Finset.sum_nonneg fun _ _ => abs_nonneg _
              change _ ≤ ∑' k, |a k|
              linarith
      have : a m = -(u * ∑' k, a (k + 1 + m) * u ^ k) := by linarith
      rw [this, abs_neg, abs_mul, abs_of_pos hu.1]
      exact mul_le_mul_of_nonneg_left hle hu.1.le
    have hC : 0 ≤ C := tsum_nonneg fun _ => abs_nonneg _
    by_contra hne
    have hpos : 0 < |a m| := abs_pos.2 hne
    set u := min (1 / 2) (|a m| / (2 * (C + 1)))
    have hu0 : 0 < u := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hu1 : u < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h1 := hb u ⟨hu0, hu1⟩
    have h2 : u * C ≤ |a m| / (2 * (C + 1)) * C :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hC
    have h3 : |a m| / (2 * (C + 1)) * C < |a m| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith

lemma mono_abs_le {I : Type} [Fintype I] (z : I → ℝ) (hz : ∀ a, z a ∈ Icc (0 : ℝ) 1)
    (n : I → ℕ) : 0 ≤ mono z n ∧ mono z n ≤ 1 :=
  ⟨Finset.prod_nonneg fun a _ => pow_nonneg (hz a).1 _,
    Finset.prod_le_one₀ (fun a _ => pow_nonneg (hz a).1 _)
      fun a _ => pow_le_one₀ (hz a).1 (hz a).2⟩

lemma summable_mono {I : Type} [Fintype I] (c : (I → ℕ) → ℝ) (hc : Summable c)
    (z : I → ℝ) (hz : ∀ a, z a ∈ Icc (0 : ℝ) 1) : Summable (fun n => c n * mono z n) := by
  refine Summable.of_norm_bounded hc.abs fun n => ?_
  have := mono_abs_le z hz n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this.1]
  exact mul_le_of_le_one_right (abs_nonneg _) this.2

lemma mono_unique_fin : ∀ (m : ℕ) (c : (Fin m → ℕ) → ℝ), Summable c →
    (∀ z : Fin m → ℝ, (∀ a, z a ∈ Ico (0 : ℝ) 1) → ∑' n, c n * mono z n = 0) → c = 0 := by
  intro m
  induction m with
  | zero =>
    intro c _ h
    have h0 := h (fun _ => 0) (fun a => a.elim0)
    rw [tsum_fintype, Fintype.sum_unique] at h0
    simp only [mono, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    funext n
    rw [Pi.zero_apply, Subsingleton.elim n (fun _ => 0)]
    convert h0
  | succ m ih =>
    intro c hc h
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
    set f : ℕ × (Fin m → ℕ) → ℝ := fun p => c (e p) with hfdef
    have hf : Summable f := hc.comp_injective e.injective
    have hmc : ∀ (u : ℝ) (z' : Fin m → ℝ) (k : ℕ) (n' : Fin m → ℕ),
        mono (Fin.cons u z' : Fin (m + 1) → ℝ) (e (k, n')) = u ^ k * mono z' n' := by
      intro u z' k n'
      simp only [mono, Fin.prod_univ_succ, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero,
        Fin.cons_succ]
    have hb : ∀ z' : Fin m → ℝ, (∀ a, z' a ∈ Ico (0 : ℝ) 1) → ∀ k,
        ∑' n', f (k, n') * mono z' n' = 0 := by
      intro z' hz'
      have hz'c : ∀ a, z' a ∈ Icc (0 : ℝ) 1 := fun a => ⟨(hz' a).1, (hz' a).2.le⟩
      apply pow_series_zero (fun k => ∑' n', f (k, n') * mono z' n')
      · refine Summable.of_norm_bounded hf.abs.prod fun k => ?_
        rw [Real.norm_eq_abs]
        calc |∑' n', f (k, n') * mono z' n'| ≤ ∑' n', |f (k, n') * mono z' n'| := by
              simpa [Real.norm_eq_abs] using
                norm_tsum_le_tsum_norm (summable_mono _ (hf.prod_factor k) z' hz'c).norm
          _ ≤ ∑' n', |f (k, n')| := by
              refine Summable.tsum_le_tsum (fun n' => ?_)
                (summable_mono _ (hf.prod_factor k) z' hz'c).abs (hf.prod_factor k).abs
              have := mono_abs_le z' hz'c n'
              rw [abs_mul, abs_of_nonneg this.1]
              exact mul_le_of_le_one_right (abs_nonneg _) this.2
      · intro u hu
        have hzc : ∀ a, (Fin.cons u z' : Fin (m + 1) → ℝ) a ∈ Ico (0 : ℝ) 1 := by
          intro a
          refine Fin.cases ?_ (fun b => ?_) a
          · simpa using hu
          · simpa using hz' b
        have h0 := h _ hzc
        rw [← e.tsum_eq] at h0
        simp only [hmc] at h0
        have hs : Summable (fun p : ℕ × (Fin m → ℕ) => c (e p) * (u ^ p.1 * mono z' p.2)) := by
          refine Summable.of_norm_bounded hf.abs fun p => ?_
          have := mono_abs_le z' hz'c p.2
          have hu1 : u ^ p.1 ≤ 1 := pow_le_one₀ hu.1 hu.2.le
          have hu0 : 0 ≤ u ^ p.1 := pow_nonneg hu.1 _
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hu0 this.1)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (by nlinarith [this.1, this.2])
        rw [hs.tsum_prod' (fun k => hs.prod_factor k)] at h0
        rw [← h0]
        congr 1; funext k
        rw [← tsum_mul_right]
        congr 1; funext n'
        simp only [hfdef]; ring
    funext n
    obtain ⟨⟨k, n'⟩, rfl⟩ := e.surjective n
    have := ih (fun n' => f (k, n')) (hf.prod_factor k) (fun z' hz' => hb z' hz' k)
    exact congrFun this n'

lemma mono_unique {I : Type} [Fintype I] (c : (I → ℕ) → ℝ) (hc : Summable c)
    (h : ∀ z : I → ℝ, (∀ a, z a ∈ Ico (0 : ℝ) 1) → ∑' n, c n * mono z n = 0) : c = 0 := by
  let e := Fintype.equivFin I
  let E : (Fin (Fintype.card I) → ℕ) ≃ (I → ℕ) :=
    { toFun := fun n' a => n' (e a), invFun := fun n b => n (e.symm b),
      left_inv := fun n' => by funext b; simp,
      right_inv := fun n => by funext a; simp }
  have key := mono_unique_fin _ (fun n' => c (E n')) (hc.comp_injective E.injective)
    (fun z' hz' => by
      have h0 := h (fun a => z' (e a)) (fun a => hz' _)
      rw [← E.tsum_eq] at h0
      rw [← h0]
      congr 1; funext n'
      congr 1
      exact (e.prod_comp (fun b => z' b ^ n' b)).symm)
  funext n
  have := congrFun key (E.symm n)
  simpa using this

lemma mass_unique {I : Type} [Fintype I] (p q : (I → ℕ) → ℝ) (hp : Summable p)
    (hq : Summable q)
    (h : ∀ z : I → ℝ, (∀ a, z a ∈ Ico (0 : ℝ) 1) →
      ∑' n, p n * mono z n = ∑' n, q n * mono z n) : p = q := by
  have := mono_unique (fun n => p n - q n) (hp.sub hq) (fun z hz => by
    have hzc : ∀ a, z a ∈ Icc (0 : ℝ) 1 := fun a => ⟨(hz a).1, (hz a).2.le⟩
    simp only [sub_mul]
    rw [(summable_mono p hp z hzc).tsum_sub (summable_mono q hq z hzc), h z hz, sub_self])
  funext n
  exact sub_eq_zero.1 (congrFun this n)

/-- Uniform limits on the cube of nonnegative combinations of monomials. -/
def Approx {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∃ (s : Finset (I → ℕ)) (c : (I → ℕ) → ℝ), (∀ n, 0 ≤ c n) ∧
    ∀ z : I → ℝ, (∀ a, z a ∈ Icc (0 : ℝ) 1) → |f z - ∑ n ∈ s, c n * mono z n| ≤ ε

lemma mono_one {I : Type} [Fintype I] (n : I → ℕ) : mono (fun _ => (1 : ℝ)) n = 1 := by
  simp [mono]

/-- Tail splitting for a finitely supported nonnegative coefficient function. -/
lemma tail_split {I : Type} [Fintype I] (s A : Finset (I → ℕ)) (q : (I → ℕ) → ℝ)
    (hq0 : ∀ n, 0 ≤ q n) (hqs : ∀ n ∉ s, q n = 0) (z : I → ℝ)
    (hz : ∀ a, z a ∈ Icc (0 : ℝ) 1) (β : ℝ) (hβ : ∀ n ∉ A, mono z n ≤ β) :
    ∑ n ∈ A, q n * mono z n ≤ ∑ n ∈ s, q n * mono z n ∧
    ∑ n ∈ s, q n * mono z n - ∑ n ∈ A, q n * mono z n ≤
      β * (∑ n ∈ s, q n - ∑ n ∈ A, q n) := by
  have hsub : ∀ g : (I → ℕ) → ℝ, ∑ n ∈ s, q n * g n = ∑ n ∈ s ∪ A, q n * g n := by
    intro g
    refine Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_
    rw [hqs n hn, zero_mul]
  have hsd : ∀ g : (I → ℕ) → ℝ, ∑ n ∈ s ∪ A, q n * g n =
      ∑ n ∈ (s ∪ A) \ A, q n * g n + ∑ n ∈ A, q n * g n := fun g =>
    (Finset.sum_sdiff Finset.subset_union_right).symm
  have e1 := hsub (mono z)
  have e2 := hsub (fun _ => 1)
  rw [hsd] at e1 e2
  simp only [mul_one] at e2
  have hnn : 0 ≤ ∑ n ∈ (s ∪ A) \ A, q n * mono z n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (hq0 n) (mono_abs_le z hz n).1
  have hle : ∑ n ∈ (s ∪ A) \ A, q n * mono z n ≤ β * ∑ n ∈ (s ∪ A) \ A, q n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_comm β]
    exact mul_le_mul_of_nonneg_left (hβ n (Finset.mem_sdiff.1 hn).2) (hq0 n)
  constructor
  · linarith
  · rw [e1, e2]; linarith

theorem approx_mass {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) (hf : Approx f)
    (h1 : f (fun _ => 1) = 1) :
    ∃ p : (I → ℕ) → ℝ, (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
      ∀ z : I → ℝ, (∀ a, z a ∈ Icc (0 : ℝ) 1) → HasSum (fun n => p n * mono z n) (f z) := by
  classical
  choose s c hc0 hcf using fun m : ℕ => hf (1 / ((m : ℝ) + 1)) (by positivity)
  set q : ℕ → (I → ℕ) → ℝ := fun m n => if n ∈ s m then c m n else 0 with hqdef
  have hq0 : ∀ m n, 0 ≤ q m n := fun m n => by
    simp only [hqdef]; split_ifs
    · exact hc0 m n
    · exact le_refl 0
  have hqs : ∀ m, ∀ n ∉ s m, q m n = 0 := fun m n hn => by simp [hqdef, hn]
  set G : ℕ → (I → ℝ) → ℝ := fun m z => ∑ n ∈ s m, q m n * mono z n with hGdef
  have hG : ∀ m z, (∀ a, z a ∈ Icc (0 : ℝ) 1) → |f z - G m z| ≤ 1 / ((m : ℝ) + 1) := by
    intro m z hz
    have : G m z = ∑ n ∈ s m, c m n * mono z n :=
      Finset.sum_congr rfl fun n hn => by simp [hqdef, hn]
    rw [this]; exact hcf m z hz
  have one_cube : ∀ a : I, (fun _ => (1 : ℝ)) a ∈ Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hG1 : ∀ m, G m (fun _ => 1) = ∑ n ∈ s m, q m n := fun m => by
    simp only [hGdef, mono_one, mul_one]
  have hqle : ∀ m n, q m n ≤ 2 := by
    intro m n
    have h := hG m _ one_cube
    rw [h1, hG1] at h
    have hm : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have htot : ∑ n ∈ s m, q m n ≤ 2 := by linarith [(abs_le.1 h).1]
    by_cases hn : n ∈ s m
    · exact le_trans (Finset.single_le_sum (fun n _ => hq0 m n) hn) htot
    · rw [hqs m n hn]; norm_num
  have hK : IsCompact (Set.pi univ fun _ : (I → ℕ) => Icc (0 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, -, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := q)
    (fun m => fun n _ => ⟨hq0 m n, hqle m n⟩)
  have hpn : ∀ n, Tendsto (fun m => q (φ m) n) atTop (𝓝 (p n)) := fun n =>
    tendsto_pi_nhds.1 hlim n
  have hGlim : ∀ z, (∀ a, z a ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun m => G (φ m) z) atTop (𝓝 (f z)) := by
    intro z hz
    have h0 : Tendsto (fun m => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have : Tendsto (fun m => G (φ m) z - f z) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => ?_) h0
      rw [Real.norm_eq_abs, abs_sub_comm]; exact hG (φ m) z hz
    simpa using this.add_const (f z)
  have hp0 : ∀ n, 0 ≤ p n := fun n => ge_of_tendsto' (hpn n) fun m => hq0 _ n
  have hsumlim : ∀ (A : Finset (I → ℕ)) (z : I → ℝ),
      Tendsto (fun m => ∑ n ∈ A, q (φ m) n * mono z n) atTop
        (𝓝 (∑ n ∈ A, p n * mono z n)) := fun A z =>
    tendsto_finset_sum A fun n _ => (hpn n).mul_const _
  -- the two limit inequalities
  have L1 : ∀ (A : Finset (I → ℕ)) z, (∀ a, z a ∈ Icc (0 : ℝ) 1) →
      ∑ n ∈ A, p n * mono z n ≤ f z := fun A z hz =>
    le_of_tendsto_of_tendsto' (hsumlim A z) (hGlim z hz) fun m =>
      (tail_split (s (φ m)) A (q (φ m)) (hq0 _) (hqs _) z hz 1
        (fun n _ => (mono_abs_le z hz n).2)).1
  have L2 : ∀ (A : Finset (I → ℕ)) z, (∀ a, z a ∈ Icc (0 : ℝ) 1) → ∀ β : ℝ,
      (∀ n ∉ A, mono z n ≤ β) →
      f z - ∑ n ∈ A, p n * mono z n ≤ β * (1 - ∑ n ∈ A, p n) := by
    intro A z hz β hβ
    have hA1 := hsumlim A (fun _ => 1)
    simp only [mono_one, mul_one] at hA1
    have hr := ((hGlim z hz).sub (hsumlim A z))
    have hr' := ((hGlim _ one_cube).sub hA1).const_mul β
    rw [h1] at hr'
    refine le_of_tendsto_of_tendsto' hr hr' fun m => ?_
    have := (tail_split (s (φ m)) A (q (φ m)) (hq0 _) (hqs _) z hz β hβ).2
    simpa only [hGdef, mono_one, mul_one] using this
  have hsum : Summable p := summable_of_sum_le hp0 (c := 1) fun A => by
    have := L1 A _ one_cube
    simpa only [mono_one, mul_one, h1] using this
  have htle : ∑' n, p n ≤ 1 := hsum.tsum_le_of_sum_le fun A => by
    have := L1 A _ one_cube
    simpa only [mono_one, mul_one, h1] using this
  -- f (r·1) ≤ ∑' p for r ∈ [0,1)
  have hray : ∀ r ∈ Ico (0 : ℝ) 1, f (fun _ => r) ≤ ∑' n, p n := by
    intro r hr
    have hrc : ∀ a : I, (fun _ => r) a ∈ Icc (0 : ℝ) 1 := fun _ => ⟨hr.1, hr.2.le⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hcon) hr.2
    set A := Fintype.piFinset fun _ : I => Finset.range (N + 1)
    have hβ : ∀ n ∉ A, mono (fun _ => r) n ≤ r ^ N := by
      intro n hn
      simp only [A, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hn
      obtain ⟨a, ha⟩ := hn
      simp only [mono]
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one hr.1 hr.2.le
        (le_trans (by omega) (Finset.single_le_sum (fun b _ => Nat.zero_le (n b))
          (Finset.mem_univ a)))
    have h2 := L2 A _ hrc (r ^ N) hβ
    have h3 : ∑ n ∈ A, p n * mono (fun _ => r) n ≤ ∑' n, p n :=
      le_trans (Finset.sum_le_sum fun n _ =>
        mul_le_of_le_one_right (hp0 n) (mono_abs_le _ hrc n).2)
        (hsum.sum_le_tsum A fun n _ => hp0 n)
    have h4 : 0 ≤ ∑ n ∈ A, p n := Finset.sum_nonneg fun n _ => hp0 n
    have h5 : 0 ≤ r ^ N := pow_nonneg hr.1 N
    nlinarith
  have htge : 1 ≤ ∑' n, p n := by
    by_contra hcon
    push_neg at hcon
    set δ := 1 - ∑' n, p n
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨s0, c0, -, hc0f⟩ := hf (δ / 3) (by positivity)
    have hcont : Continuous (fun r : ℝ => ∑ n ∈ s0, c0 n * mono (fun _ => r) n) := by
      simp only [mono]; fun_prop
    obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hcont 1 (δ / 3) (by positivity)
    set r := max 0 (1 - η / 2)
    have hr : r ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
    have hdist : dist r 1 < η := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right 0 (1 - η / 2); linarith
      · linarith [hr.2]
    have e1 := hηc r hdist
    rw [Real.dist_eq, abs_lt] at e1
    have hrc : ∀ a : I, (fun _ => r) a ∈ Icc (0 : ℝ) 1 := fun _ => ⟨hr.1, hr.2.le⟩
    have e2 := abs_le.1 (hc0f _ hrc)
    have e3 := abs_le.1 (hc0f _ one_cube)
    have e4 := hray r hr
    rw [h1] at e3
    simp only [δ] at *
    linarith [e1.1, e2.1, e3.2]
  have hp1 : HasSum p 1 := by
    have := hsum.hasSum
    rwa [le_antisymm htle htge] at this
  refine ⟨p, hp0, hp1, fun z hz => ?_⟩
  have ht : Tendsto (fun A : Finset (I → ℕ) => ∑ n ∈ A, p n) atTop (𝓝 1) := hp1
  show Tendsto (fun A : Finset (I → ℕ) => ∑ n ∈ A, p n * mono z n) atTop (𝓝 (f z))
  have hlow : Tendsto (fun A : Finset (I → ℕ) => f z - (1 - ∑ n ∈ A, p n)) atTop
      (𝓝 (f z)) := by
    simpa using (tendsto_const_nhds (x := f z)).sub ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun A => ?_)
    (fun A => L1 A z hz)
  have := L2 A z hz 1 fun n _ => (mono_abs_le z hz n).2
  simp only [one_mul] at this
  show f z - (1 - ∑ n ∈ A, p n) ≤ ∑ n ∈ A, p n * mono z n
  linarith

/-! Closure properties of `Approx` (§15 of proof.md). -/

lemma mono_add {I : Type} [Fintype I] (z : I → ℝ) (n m : I → ℕ) :
    mono z (n + m) = mono z n * mono z m := by
  simp only [mono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Regroup a finite nonnegative family of monomials into one coefficient function. -/
lemma regroup {I α : Type} [Fintype I] (J : Finset α) (w : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ν : α → (I → ℕ)) : ∃ (s : Finset (I → ℕ)) (c : (I → ℕ) → ℝ), (∀ n, 0 ≤ c n) ∧
      ∀ z : I → ℝ, ∑ j ∈ J, w j * mono z (ν j) = ∑ n ∈ s, c n * mono z n := by
  classical
  refine ⟨J.image ν, fun k => ∑ j ∈ J.filter (fun j => ν j = k), w j,
    fun k => Finset.sum_nonneg fun j _ => hw j, fun z => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := ν) (t := J.image ν)
    (fun j hj => Finset.mem_image_of_mem ν hj)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.1 hj).2]

lemma approx_bdd {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) (hf : Approx f) :
    ∃ B, 0 ≤ B ∧ ∀ z : I → ℝ, (∀ a, z a ∈ Icc (0 : ℝ) 1) → |f z| ≤ B := by
  obtain ⟨s, c, hc, h⟩ := hf 1 one_pos
  refine ⟨∑ n ∈ s, c n + 1, by linarith [Finset.sum_nonneg fun n (_ : n ∈ s) => hc n],
    fun z hz => ?_⟩
  have h1 := h z hz
  have h2 : |∑ n ∈ s, c n * mono z n| ≤ ∑ n ∈ s, c n := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (hc n) (mono_abs_le z hz n).1)]
    exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_right (hc n) (mono_abs_le z hz n).2
  have := abs_sub_abs_le_abs_sub (f z) (∑ n ∈ s, c n * mono z n)
  linarith

lemma approx_const {I : Type} [Fintype I] (r : ℝ) (hr : 0 ≤ r) :
    Approx (fun _ : I → ℝ => r) := fun ε hε =>
  ⟨{0}, fun _ => r, fun _ => hr, fun z _ => by simp [mono, hε.le]⟩

lemma approx_coord {I : Type} [Fintype I] [DecidableEq I] (a : I) :
    Approx (fun z : I → ℝ => z a) := fun ε hε =>
  ⟨{Pi.single a 1}, fun _ => 1, fun _ => zero_le_one, fun z _ => by
    have : mono z (Pi.single a 1) = z a := by
      simp only [mono]
      rw [Finset.prod_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp
    simp [this, hε.le]⟩

lemma approx_add {I : Type} [Fintype I] (f g : (I → ℝ) → ℝ) (hf : Approx f)
    (hg : Approx g) : Approx (fun z => f z + g z) := by
  intro ε hε
  obtain ⟨s, c, hc, h1⟩ := hf (ε / 2) (by positivity)
  obtain ⟨t, d, hd, h2⟩ := hg (ε / 2) (by positivity)
  classical
  obtain ⟨u, e, he, heq⟩ := regroup (α := Bool × (I → ℕ))
    ((s.image fun n => (true, n)) ∪ (t.image fun n => (false, n)))
    (fun j => if j.1 then c j.2 else d j.2)
    (fun j => by split_ifs; exacts [hc _, hd _]) (fun j => j.2)
  refine ⟨u, e, he, fun z hz => ?_⟩
  rw [← heq z, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro j h h'
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨_, -, h3⟩ := Finset.mem_image.1 h'
      simp at h3),
    Finset.sum_image (fun _ _ _ _ h => by simpa using h),
    Finset.sum_image (fun _ _ _ _ h => by simpa using h)]
  simp only [if_true, Bool.false_eq_true, if_false]
  have := h1 z hz; have := h2 z hz
  rw [abs_le] at *
  constructor <;> linarith

lemma approx_smul {I : Type} [Fintype I] (r : ℝ) (hr : 0 ≤ r) (f : (I → ℝ) → ℝ)
    (hf : Approx f) : Approx (fun z => r * f z) := by
  intro ε hε
  obtain ⟨s, c, hc, h1⟩ := hf (ε / (r + 1)) (by positivity)
  refine ⟨s, fun n => r * c n, fun n => mul_nonneg hr (hc n), fun z hz => ?_⟩
  have e : r * f z - ∑ n ∈ s, r * c n * mono z n = r * (f z - ∑ n ∈ s, c n * mono z n) := by
    rw [mul_sub, Finset.mul_sum]; simp only [mul_assoc]
  rw [e, abs_mul, abs_of_nonneg hr]
  have h2 := h1 z hz
  calc r * |f z - ∑ n ∈ s, c n * mono z n| ≤ r * (ε / (r + 1)) :=
        mul_le_mul_of_nonneg_left h2 hr
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

lemma approx_mul {I : Type} [Fintype I] (f g : (I → ℝ) → ℝ) (hf : Approx f)
    (hg : Approx g) : Approx (fun z => f z * g z) := by
  intro ε hε
  obtain ⟨Bf, hBf0, hBf⟩ := approx_bdd f hf
  obtain ⟨Bg, hBg0, hBg⟩ := approx_bdd g hg
  set δ := min 1 (ε / (Bf + Bg + 1))
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (Bf + Bg + 1) ≤ ε := by
    have := min_le_right 1 (ε / (Bf + Bg + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨s, c, hc, h1⟩ := hf δ hδ0
  obtain ⟨t, d, hd, h2⟩ := hg δ hδ0
  classical
  obtain ⟨u, e, he, heq⟩ := regroup (s ×ˢ t) (fun j => c j.1 * d j.2)
    (fun j => mul_nonneg (hc _) (hd _)) (fun j => j.1 + j.2)
  refine ⟨u, e, he, fun z hz => ?_⟩
  have hprod : ∑ n ∈ u, e n * mono z n =
      (∑ n ∈ s, c n * mono z n) * (∑ m ∈ t, d m * mono z m) := by
    rw [← heq z, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mono_add]; ring
  rw [hprod]
  set G := ∑ n ∈ s, c n * mono z n
  set H := ∑ m ∈ t, d m * mono z m
  have e1 := h1 z hz
  have e2 := h2 z hz
  have hf' := hBf z hz
  have hg' := hBg z hz
  have hH : |H| ≤ Bg + δ := by
    have := abs_sub_abs_le_abs_sub H (g z)
    rw [abs_sub_comm] at e2
    linarith
  have key : f z * g z - G * H = f z * (g z - H) + H * (f z - G) := by ring
  rw [key]
  calc |f z * (g z - H) + H * (f z - G)| ≤ |f z| * |g z - H| + |H| * |f z - G| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ Bf * δ + (Bg + δ) * δ := by
        gcongr
    _ ≤ δ * (Bf + Bg + 1) := by nlinarith
    _ ≤ ε := hδε

lemma approx_of_close {I : Type} [Fintype I] (f : (I → ℝ) → ℝ)
    (h : ∀ ε > 0, ∃ g, Approx g ∧
      ∀ z : I → ℝ, (∀ a, z a ∈ Icc (0 : ℝ) 1) → |f z - g z| ≤ ε) : Approx f := by
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := h (ε / 2) (by positivity)
  obtain ⟨s, c, hc, h1⟩ := hg (ε / 2) (by positivity)
  refine ⟨s, c, hc, fun z hz => ?_⟩
  have := abs_sub_le (f z) (g z) (∑ n ∈ s, c n * mono z n)
  linarith [hfg z hz, h1 z hz]

/-- §15b + §15c: an approximable function with value 1 at the all-ones point is the
generating function of exactly one probability mass. -/
theorem approx_exists_unique {I : Type} [Fintype I] (f : (I → ℝ) → ℝ) (hf : Approx f)
    (h1 : f (fun _ => 1) = 1) :
    ∃! p : (I → ℕ) → ℝ, (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
      ∀ z : I → ℝ, (∀ a, z a ∈ Icc (0 : ℝ) 1) → HasSum (fun n => p n * mono z n) (f z) := by
  obtain ⟨p, hp0, hp1, hpz⟩ := approx_mass f hf h1
  refine ⟨p, ⟨hp0, hp1, hpz⟩, fun q ⟨_, hq1, hqz⟩ => ?_⟩
  refine mass_unique q p hq1.summable hp1.summable fun z hz => ?_
  have hzc : ∀ a, z a ∈ Icc (0 : ℝ) 1 := fun a => ⟨(hz a).1, (hz a).2.le⟩
  rw [(hqz z hzc).tsum_eq, (hpz z hzc).tsum_eq]

end MassTools



section Euler
variable {I J : Type} [Fintype I] [Fintype J] {s : Set ℝ} {R : ℝ}

/-- Positive expressions evaluated along an Euler mesh. -/
structure PositiveField (s : Set ℝ) (R : ℝ) (f : ℝ → (J → ℝ) → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × (J → ℝ) => f p.1 p.2) (s ×ˢ Metric.closedBall 0 R)
  lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ s, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
    |f t u - f t v| ≤ K * ‖u - v‖
  pos : ∀ {A : Type} [Fintype A], ∀ t ∈ s, ∀ u : (A → ℝ) → J → ℝ,
    (∀ i, Approx (fun z => u z i)) → Approx (fun z => f t (u z))

variable {f g : ℝ → (J → ℝ) → ℝ}

lemma pf_rate (a : ℝ → ℝ) (ha : ContinuousOn a s) (h : ∀ t ∈ s, 0 ≤ a t) :
    PositiveField s R (fun t (_ : J → ℝ) => a t) := by
  refine ⟨ha.comp continuousOn_fst (fun _ hp => hp.1), ⟨0, le_rfl, ?_⟩, ?_⟩
  · intros; simp
  · intro A _ t ht u _; exact approx_const _ (h t ht)

lemma pf_var (i : J) : PositiveField s R (fun _ u => u i) := by
  refine ⟨((continuous_apply i).comp continuous_snd).continuousOn, ⟨1, zero_le_one, ?_⟩, ?_⟩
  · intro t ht u v _ _
    rw [one_mul]
    exact norm_le_pi_norm (u - v) i
  · intro A _ t ht u hu; exact hu i

lemma PositiveField.add (hf : PositiveField s R f) (hg : PositiveField s R g) :
    PositiveField s R (fun t u => f t u + g t u) := by
  obtain ⟨K, hK, hk⟩ := hf.lip
  obtain ⟨L, hL, hl⟩ := hg.lip
  refine ⟨hf.cont.add hg.cont, ⟨K+L, add_nonneg hK hL, ?_⟩, ?_⟩
  · intro t ht u v hu hv
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hk t ht u v hu hv) (hl t ht u v hu hv))
  · intro A _ t ht u hu
    exact approx_add _ _ (hf.pos t ht u hu) (hg.pos t ht u hu)

lemma pf_sum {α : Type} (d : Finset α) (a : α → ℝ → (J → ℝ) → ℝ)
    (ha : ∀ i ∈ d, PositiveField s R (a i)) :
    PositiveField s R (fun t u => ∑ i ∈ d, a i t u) := by
  classical
  induction d using Finset.induction_on with
  | empty => simpa using (pf_rate (J := J) (R := R) (s := s) (fun _ => 0)
      continuousOn_const (fun _ _ => le_rfl))
  | @insert i d hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (by simp [hj]))

lemma PositiveField.bound (hs : IsCompact s) (hf : PositiveField s R f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ s, ∀ u, ‖u‖ ≤ R → |f t u| ≤ K := by
  obtain ⟨K,hK⟩ := (hs.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hf.cont
  exact ⟨max K 0, le_max_right _ _, fun t ht u hu =>
    (hK (t,u) ⟨ht, by simpa using hu⟩).trans (le_max_left _ _)⟩

lemma PositiveField.mul (hs : IsCompact s) (hf : PositiveField s R f) (hg : PositiveField s R g) :
    PositiveField s R (fun t u => f t u * g t u) := by
  obtain ⟨K, hK, hk⟩ := hf.lip
  obtain ⟨L, hL, hl⟩ := hg.lip
  obtain ⟨A, hA, ha⟩ := hf.bound hs
  obtain ⟨B, hB, hb⟩ := hg.bound hs
  refine ⟨hf.cont.mul hg.cont, ⟨A*L+K*B, by positivity, ?_⟩, ?_⟩
  · intro t ht u v hu hv
    rw [show f t u * g t u - f t v * g t v =
      f t u * (g t u - g t v) + (f t u - f t v) * g t v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_right_comm K]
    exact add_le_add (mul_le_mul (ha t ht u hu) (hl t ht u v hu hv) (abs_nonneg _) hA)
      (mul_le_mul (hk t ht u v hu hv) (hb t ht v hv) (abs_nonneg _) (by positivity))
  · intro A _ t ht u hu
    exact approx_mul _ _ (hf.pos t ht u hu) (hg.pos t ht u hu)

variable {a b : ℝ}

lemma mesh_error {X : Type} (Z : X → Prop) (y : X → ℝ → J → ℝ)
    (F : ℝ → (J → ℝ) → J → ℝ)
    (hc : ContinuousOn (fun p : ℝ × (J → ℝ) => F p.1 p.2)
      (Icc a b ×ˢ Metric.closedBall 0 R))
    (hy : ∀ z, Z z → ∀ t ∈ Icc a b, ‖y z t‖ ≤ R)
    (hd : ∀ z, Z z → ∀ t ∈ Icc a b, HasDerivWithinAt (y z) (F t (y z t)) (Icc a b) t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, Z z → ∀ t ∈ Icc a b, ∀ r ∈ Icc t b, r-t ≤ δ →
      ‖y z r - (y z t + (r-t) • F t (y z t))‖ ≤ ε * (r-t) := by
  have hcomp := (isCompact_Icc (a := a) (b := b)).prod
    (isCompact_closedBall (0 : J → ℝ) R)
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hc
  obtain ⟨d, hd0, hδ⟩ := Metric.uniformContinuousOn_iff.1
    (hcomp.uniformContinuousOn_of_continuous hc) ε hε
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨d / (2*C), by positivity, ?_⟩
  intro z hz t ht r hr hrt
  have hm : ∀ u ∈ Icc a b, (u, y z u) ∈ Icc a b ×ˢ Metric.closedBall 0 R :=
    fun u hu => ⟨hu, by simpa using hy z hz u hu⟩
  have sub : Icc t r ⊆ Icc a b := Icc_subset_Icc ht.1 hr.2
  let v := F t (y z t)
  have hlin : ∀ u ∈ Icc t r, HasDerivWithinAt (fun x => y z x - (x-t) • v)
      (F u (y z u) - v) (Icc t r) u := by
    intro u hu
    have H := (((hasDerivAt_id' u).sub_const t).smul_const v).hasDerivWithinAt
      (s := Icc t r)
    simpa only [one_smul] using! ((hd z hz u (sub hu)).mono sub).sub H
  have hsmall : ∀ u ∈ Icc t r, ‖F u (y z u) - v‖ ≤ ε := by
    intro u hu
    have hdist : C * (u-t) < d := by
      have := (le_div_iff₀ (by positivity : 0 < 2*C)).1 hrt
      nlinarith [mul_le_mul_of_nonneg_left hu.2 hC.le]
    have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hd z hz) (fun x hx => (hB _ (hm x hx)).trans (le_max_left B 1)) ht (sub hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)] at h1
    have h2 := hδ _ (hm u (sub hu)) _ (hm t ht) (by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact max_lt (lt_of_le_of_lt (le_mul_of_one_le_left (sub_nonneg.mpr hu.1)
        (le_max_right B 1)) hdist) (h1.trans_lt hdist))
    rw [dist_eq_norm] at h2
    exact h2.le
  have h := (convex_Icc t r).norm_image_sub_le_of_norm_hasDerivWithin_le hlin hsmall
    (left_mem_Icc.mpr hr.1) (right_mem_Icc.mpr hr.1)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.1)] at h
  simp only [sub_self, zero_smul, sub_zero, sub_sub, add_comm _ (y z t)] at h
  exact h


lemma euler_bound (F : J → ℝ → (J → ℝ) → ℝ) (D : ℝ → J → ℝ)
    (hf : ∀ i, PositiveField (Icc a b) R (F i)) (hD : ∀ t ∈ Icc a b, ∀ i, 0 ≤ D t i)
    (K : ℝ) (hK : 0 ≤ K)
    (hl : ∀ i, ∀ t ∈ Icc a b, ∀ u v, ‖u‖ ≤ R → ‖v‖ ≤ R →
      |F i t u - F i t v| ≤ K * ‖u-v‖)
    (t : ℝ) (ht : t ∈ Icc a b) (h : ℝ) (hh : 0 ≤ h) (hstep : ∀ i, h * D t i ≤ 1)
    (v : (I → ℝ) → J → ℝ) (hv : ∀ i, Approx (fun z => v z i)) :
    ∃ w : (I → ℝ) → J → ℝ, (∀ i, Approx (fun z => w z i)) ∧
      ∀ z u, ‖u‖ ≤ R → ‖v z‖ ≤ R →
        ‖u + h • (fun i => F i t u - D t i * u i) - w z‖ ≤ (1+h*K)*‖u-v z‖ := by
  let w := fun z i => (1-h*D t i)*v z i + h*F i t (v z)
  refine ⟨w, fun i => approx_add _ _ (approx_smul _ (sub_nonneg.mpr (hstep i)) _ (hv i))
    (approx_smul h hh _ ((hf i).pos t ht v hv)), ?_⟩
  intro z u hu hvz
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, w]
  rw [show u i + h * (F i t u - D t i * u i) - ((1 - h * D t i) * v z i + h * F i t (v z)) =
    (1-h*D t i)*(u i - v z i) + h*(F i t u - F i t (v z)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg (sub_nonneg.mpr (hstep i)),
    add_mul, mul_assoc]
  exact add_le_add (mul_le_mul (sub_le_self _ (mul_nonneg hh (hD t ht i)))
    (norm_le_pi_norm (u-v z) i) (abs_nonneg _) zero_le_one)
    (mul_le_mul_of_nonneg_left (hl i t ht _ _ hu hvz) hh)

set_option maxHeartbeats 1000000 in
lemma approx_euler (hab : a ≤ b) (y : (I → ℝ) → ℝ → J → ℝ)
    (F : J → ℝ → (J → ℝ) → ℝ) (D : ℝ → J → ℝ)
    (hf : ∀ i, PositiveField (Icc a b) (R+1) (F i))
    (hc : ∀ i, ContinuousOn (fun t => D t i) (Icc a b))
    (hD : ∀ t ∈ Icc a b, ∀ i, 0 ≤ D t i)
    (hy : ∀ z, (∀ i, z i ∈ Icc (0 : ℝ) 1) → ∀ t ∈ Icc a b, ‖y z t‖ ≤ R)
    (hd : ∀ z, (∀ i, z i ∈ Icc (0 : ℝ) 1) → ∀ t ∈ Icc a b, ∀ i,
      HasDerivWithinAt (fun r => y z r i) (F i t (y z t) - D t i * y z t i) (Icc a b) t)
    (h0 : ∀ i, Approx (fun z => y z a i)) (i : J) : Approx (fun z => y z b i) := by
  classical
  let Z := fun z : I → ℝ => ∀ i, z i ∈ Icc (0 : ℝ) 1
  let G := fun t u i => F i t u - D t i * u i
  have hG : ContinuousOn (fun p : ℝ × (J → ℝ) => G p.1 p.2)
      (Icc a b ×ˢ Metric.closedBall 0 (R+1)) :=
    continuousOn_pi.mpr fun j => (hf j).cont.sub
      (((hc j).comp continuousOn_fst (fun _ hp => hp.1)).mul (pf_var j).cont)
  obtain ⟨B,hB,hbd⟩ := bdd_on D hc
  choose L hL hl using fun j => (hf j).lip
  let K := ∑ j, L j
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => hL j)
  have hl' : ∀ j, ∀ t ∈ Icc a b, ∀ u v, ‖u‖ ≤ R+1 → ‖v‖ ≤ R+1 →
      |F j t u - F j t v| ≤ K * ‖u-v‖ := fun j t ht u v hu hv =>
    (hl j t ht u v hu hv).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := L) (fun j _ => hL j) (Finset.mem_univ j)) (norm_nonneg _))
  refine approx_of_close _ fun ε hε => ?_
  let η := min ε 1 / Real.exp ((K+1)*(b-a))
  have hη : 0 < η := by unfold η; positivity
  let e := fun t => η * Real.exp ((K+1)*(t-a))
  have he : ∀ t ∈ Icc a b, η ≤ e t ∧ e t ≤ min ε 1 := by
    intro t ht
    constructor
    · exact le_mul_of_one_le_right hη.le (Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity) (sub_nonneg.mpr ht.1)))
    · unfold e η
      have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show t-a ≤ b-a by linarith [ht.2]) (by positivity : 0 ≤ K+1))
      exact (mul_le_mul_of_nonneg_left hh hη.le).trans_eq (div_mul_cancel₀ _ (Real.exp_pos _).ne')
  obtain ⟨δ,hδ,hm⟩ := mesh_error Z y G hG (fun z hz t ht => (hy z hz t ht).trans
    (le_add_of_nonneg_right zero_le_one)) (fun z hz t ht =>
      hasDerivWithinAt_pi.mpr (hd z hz t ht)) η hη
  let d := min δ (1/B)
  have hd0 : 0 < d := by unfold d; positivity
  have H : ∀ n : ℕ, ∀ r ∈ Icc a b, r-a ≤ n*d →
      ∃ w : (I → ℝ) → J → ℝ, (∀ j, Approx (fun z => w z j)) ∧
        ∀ z, Z z → ‖y z r - w z‖ ≤ e r := by
    intro n
    induction n with
    | zero =>
      intro r hr hrn
      have hra : r = a := by norm_num at hrn; linarith [hr.1]
      subst r
      exact ⟨fun z => y z a, h0, fun z _ => by simp; exact hη.le.trans (he a hr).1⟩
    | succ n ih =>
      intro r hr hrn
      let t := max a (r-d)
      have ht : t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith [hr.2])⟩
      have htr : t ≤ r := max_le hr.1 (by linarith)
      have hh : 0 ≤ r-t := sub_nonneg.mpr htr
      have hh' : r-t ≤ d := by linarith [show r-d ≤ t from le_max_right _ _]
      obtain ⟨v,hv,herr⟩ := ih t ht (by
        rw [sub_le_iff_le_add]; apply max_le
        · exact le_add_of_nonneg_left (by positivity)
        · push_cast at hrn; linarith)
      have hstep : ∀ j, (r-t)*D t j ≤ 1 := fun j =>
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hbd t ht j).le) hh).trans
          ((le_div_iff₀ hB).mp (hh'.trans (min_le_right _ _)))
      obtain ⟨w,hw,hw'⟩ := euler_bound F D hf hD K hK hl' t ht (r-t) hh hstep v hv
      refine ⟨w, hw, fun z hz => ?_⟩
      have hvz : ‖v z‖ ≤ R+1 := by
        rw [← norm_neg, show -v z = y z t - v z - y z t by abel, add_comm R]
        exact (norm_sub_le _ _).trans (add_le_add ((herr z hz).trans
          ((he t ht).2.trans (min_le_right _ _))) (hy z hz t ht))
      refine (norm_sub_le_norm_sub_add_norm_sub _ (y z t + (r-t) • G t (y z t)) _).trans
        ((add_le_add (hm z hz t ht r ⟨htr,hr.2⟩ (hh'.trans (min_le_left _ _)))
          ((hw' z _ ((hy z hz t ht).trans (le_add_of_nonneg_right zero_le_one)) hvz).trans
            (mul_le_mul_of_nonneg_left (herr z hz) (by positivity)))).trans ?_)
      calc
        _ ≤ e t * ((K+1)*(r-t)+1) := by nlinarith [mul_le_mul_of_nonneg_right (he t ht).1 hh]
        _ ≤ e t * Real.exp ((K+1)*(r-t)) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (hη.le.trans (he t ht).1)
        _ = e r := by unfold e; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  have hb := right_mem_Icc.mpr hab
  obtain ⟨w,hw,hw'⟩ := H n b hb ((div_lt_iff₀ hd0).mp hn).le
  exact ⟨fun z => w z i, hw i, fun z hz => (norm_le_pi_norm (y z b - w z) i).trans
    ((hw' z hz).trans ((he b hb).2.trans (min_le_left _ _)))⟩

end Euler



section JointODE

variable {I : Type} [Fintype I] {a b T : ℝ} {M : Model σ}

def inCube (z : I → ℝ) := ∀ i, z i ∈ Icc (0 : ℝ) 1

lemma approx_congr {f g : (I → ℝ) → ℝ} (hf : Approx f) (h : ∀ z, inCube z → g z = f z) :
    Approx g := approx_of_close g fun _ hε =>
  ⟨f,hf,fun z hz => by rw [h z hz, sub_self, abs_zero]; exact hε.le⟩

set_option maxHeartbeats 1000000 in
lemma coupled (hM : Valid T M) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (P F : (I → ℝ) → ℝ → σ → ℝ)
    (hp : ∀ z, inCube z → Ric M.mu (fun t i => M.lam t i + M.mu t i) M.lam M.q a b (P z))
    (hf : ∀ z, inCube z → Evolves b M (P z) a (F z))
    (R : ℝ) (hR : 0 ≤ R)
    (hB : ∀ z, inCube z → ∀ t ∈ Icc a b, ∀ i, |P z t i| ≤ R ∧ |F z t i| ≤ R)
    (hp0 : ∀ i, Approx (fun z => P z a i)) (hf0 : ∀ i, Approx (fun z => F z a i)) :
    (∀ i, Approx (fun z => P z b i)) ∧ (∀ i, Approx (fun z => F z b i)) := by
  let y := fun z t (j : Bool × σ) => if j.1 then F z t j.2 else P z t j.2
  let D := fun t (j : Bool × σ) =>
    M.lam t j.2 + M.mu t j.2 + ∑ l ∈ Finset.univ.erase j.2, M.q t j.2 l
  let H := fun (j : Bool × σ) t (v : Bool × σ → ℝ) =>
    (if j.1 then 2*M.lam t j.2 * v (false,j.2) * v j
     else M.mu t j.2 + M.lam t j.2 * v j * v j) +
      ∑ l ∈ Finset.univ.erase j.2, M.q t j.2 l * v (j.1,l)
  have sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hH : ∀ j, PositiveField (Icc a b) (R+1) (H j) := by
    intro j
    have hL : PositiveField (Icc a b) (R+1)
        (fun t (_ : Bool × σ → ℝ) => M.lam t j.2) :=
      pf_rate _ ((hM.lam_cont _).mono sub) fun t ht => (hM.lam_pos t (sub ht) _).le
    apply PositiveField.add
    · cases j with
      | mk m i =>
        cases m
        · exact (pf_rate _ ((hM.mu_cont i).mono sub)
            (fun t ht => hM.mu_nonneg t (sub ht) i)).add
            ((hL.mul isCompact_Icc (pf_var _)).mul isCompact_Icc (pf_var _))
        · exact (((pf_rate (fun _ => 2) continuousOn_const (fun _ _ => by norm_num)).mul
            isCompact_Icc hL).mul isCompact_Icc (pf_var _)).mul isCompact_Icc (pf_var _)
    · refine pf_sum _ (fun l t v => M.q t j.2 l * v (j.1,l)) ?_
      intro l hl
      have ne := (Finset.mem_erase.mp hl).1.symm
      exact (pf_rate _ ((hM.q_cont _ _ ne).mono sub)
        (fun t ht => hM.q_nonneg t (sub ht) _ _ ne)).mul isCompact_Icc (pf_var _)
  have H' : ∀ j, Approx (fun z => y z b j) := by
    refine approx_euler hab y H D hH ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (((hM.lam_cont _).add (hM.mu_cont _)).mono sub).add
        (continuousOn_finsetSum _ fun l hl =>
          (hM.q_cont _ _ (Finset.mem_erase.mp hl).1.symm).mono sub)
    · intro t ht j
      exact add_nonneg (add_nonneg (hM.lam_pos t (sub ht) _).le (hM.mu_nonneg t (sub ht) _))
        (Finset.sum_nonneg fun l hl => hM.q_nonneg t (sub ht) _ _ (Finset.mem_erase.mp hl).1.symm)
    · intro z hz t ht
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      rintro ⟨_|_,i⟩
      · exact (hB z hz t ht i).1
      · exact (hB z hz t ht i).2
    · rintro z hz t ht ⟨_|_,i⟩
      · refine (hp z hz t ht i).congr_deriv ?_
        simp only [Bool.false_eq_true,ite_false,ite_true,H,D,y,ricF,switching,add_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
        ring
      · refine (hf z hz t ht i).congr_deriv ?_
        simp only [Bool.false_eq_true,ite_false,ite_true,H,D,y,switching,add_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
        ring
    · rintro ⟨_|_,i⟩
      · exact hp0 i
      · exact hf0 i
  exact ⟨fun i => H' (false,i), fun i => H' (true,i)⟩

end JointODE


section JointSchedule

variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ}

def extendZ (z : Fin k × σ → ℝ) (m : ℕ) (i : σ) : ℝ :=
  if h : m-1 < k then z (⟨m-1,h⟩,i) else 1

def activeZ (k : ℕ) (z : ℕ → σ → ℝ) (p : Fin k × σ) := z (p.1.val + 1) p.2

lemma extendZ_succ (z : Fin k × σ → ℝ) {j : ℕ} (hj : j < k) (i : σ) :
    extendZ z (j+1) i = z (⟨j,hj⟩,i) := by simp [extendZ,hj]

lemma extendZ_good {z : Fin k × σ → ℝ} (hz : inCube z) : CensusWeights k (extendZ z) := by
  intro m hm i
  simp only [Finset.mem_Icc] at hm
  cases m with
  | zero => omega
  | succ j => rw [extendZ_succ z (by omega)]; exact hz _

lemma activeZ_good {z : ℕ → σ → ℝ} (hz : CensusWeights k z) : inCube (activeZ k z) :=
  fun p => hz _ (Finset.mem_Icc.mpr ⟨by omega,p.1.isLt⟩) p.2

lemma active_extend (z : Fin k × σ → ℝ) : activeZ k (extendZ z) = z :=
  funext fun ⟨j,i⟩ => extendZ_succ z j.isLt i

lemma empty_active {z : ℕ → σ → ℝ} {P : ℕ → ℝ → σ → ℝ} (hp : WeightedEmpty T M k x z P) :
    WeightedEmpty T M k x (extendZ (activeZ k z)) P :=
  ⟨hp.1,fun j hj i => by rw [extendZ_succ _ hj]; exact hp.2.1 j hj i, hp.2.2⟩

def pulseSol (T : ℝ) (M : Model σ) (x : ℕ → ℝ) (z : Fin k × σ → ℝ) :=
  Classical.epsilon (WeightedEmpty T M k x (extendZ z))

structure Schedule (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop where
  hT : 0 < T
  hM : Valid T M
  hE : IsExtinction T M E
  hx : CensusDates T k x

variable (S : Schedule T M E k x)
include S

lemma Schedule.os {z : Fin k × σ → ℝ} (hz : inCube z) :
    OSet T M E k x (extendZ z) (pulseSol T M x z) := by
  obtain ⟨P,hP,hb,hu⟩ := weighted_empty_exists S.hT M S.hM E S.hE k x S.hx _ (extendZ_good hz)
  have he : WeightedEmpty T M k x (extendZ z) (pulseSol T M x z) :=
    Classical.epsilon_spec ⟨P,hP⟩
  exact ⟨S.hT,S.hM,S.hE,S.hx,he,fun j hj t ht i => by
    rw [hu _ he j hj t ht]; exact hb j hj t ht i⟩

lemma Schedule.p_eq {z : ℕ → σ → ℝ} (hz : CensusWeights k z) {P : ℕ → ℝ → σ → ℝ}
    (hp : WeightedEmpty T M k x z P) (j : ℕ) (hj : j ≤ k)
    (u : ℝ) (hu : u ∈ Icc (x j) (intervalEnd T k x j)) :
    P j u = pulseSol T M x (activeZ k z) j u := by
  have h := activeZ_good hz
  obtain ⟨Q,_,_,hQ⟩ := weighted_empty_exists S.hT M S.hM E S.hE k x S.hx _ (extendZ_good h)
  exact (hQ P (empty_active hp) j hj u hu).trans (hQ _ (S.os h).hP j hj u hu).symm

lemma Schedule.p_bound {z : Fin k × σ → ℝ} (hz : inCube z) {j : ℕ} (hj : j ≤ k)
    {u : ℝ} (hu : u ∈ Icc (x j) (intervalEnd T k x j)) (i : σ) :
    |pulseSol T M x z j u i| ≤ 1 := by
  have h := (S.os hz).hPb j hj u hu i
  rw [abs_of_nonneg h.1]
  exact h.2.trans (ext_bounds S.hT.le S.hM S.hE u ((S.os hz).sub hj hu) i).2.le

lemma Schedule.p_approx : ∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j), ∀ i,
    Approx (fun z : Fin k × σ → ℝ => pulseSol T M x z j u i) := by
  have step : ∀ j ≤ k, (∀ i, Approx (fun z : Fin k × σ → ℝ => pulseSol T M x z j (x j) i)) →
      ∀ u ∈ Icc (x j) (intervalEnd T k x j), ∀ i,
        Approx (fun z : Fin k × σ → ℝ => pulseSol T M x z j u i) := by
    intro j hj h0 u hu
    obtain ⟨ha,_,hb⟩ := cd_range S.hx j hj
    have sub : Icc (x j) u ⊆ Icc (x j) (intervalEnd T k x j) := Icc_subset_Icc le_rfl hu.2
    refine (coupled S.hM ha hu.1 (hu.2.trans hb)
      (fun z : Fin k × σ → ℝ => pulseSol T M x z j) (fun _ _ _ => 0)
      (fun z hz r hr i => ((S.os hz).hP.2.2 j hj r (sub hr) i).mono sub)
      ?_ 1 zero_le_one (fun z hz t ht i => ⟨S.p_bound hz hj (sub ht) i, by simp⟩)
      h0 (fun _ => approx_const _ le_rfl)).1
    intro z hz t ht i
    simpa [switching] using hasDerivWithinAt_const t (Icc (x j) u) (0 : ℝ)
  intro j
  induction j with
  | zero =>
    intro hj
    refine step _ hj (fun i => approx_congr (approx_const 0 le_rfl) ?_)
    intro z hz
    rw [S.hx.1, (S.os hz).hP.1]; rfl
  | succ j ih =>
    intro hj
    have hj' : j < k := hj
    have hm : x (j+1) ∈ Icc (x j) (intervalEnd T k x j) := by
      rw [iend_lt hj']; exact ⟨(S.hx.2.1 j hj').le,le_rfl⟩
    refine step _ hj (fun i => approx_congr (approx_mul _ _
      (approx_coord (⟨j,hj'⟩,i)) (ih hj'.le _ hm i)) ?_)
    intro z hz
    rw [(S.os hz).hP.2.1 j hj' i,extendZ_succ _ hj']

lemma Schedule.p_one : ∀ j ≤ k, ∀ u ∈ Icc (x j) (intervalEnd T k x j),
    E u = pulseSol T M x (fun _ : Fin k × σ => 1) j u := by
  have hp : WeightedEmpty T M k x (fun _ _ => 1) (fun _ => E) := by
    refine ⟨funext S.hE.today, fun _ _ _ => (one_mul _).symm, ?_⟩
    intro j hj u hu i
    obtain ⟨ha,_,hb⟩ := cd_range S.hx j hj
    have sub := Icc_subset_Icc ha hb
    exact (S.hE.ode u (sub hu) i).mono sub
  exact S.p_eq (fun _ _ _ => ⟨zero_le_one,le_rfl⟩) hp

end JointSchedule

section JointTree

variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ}
variable (S : Schedule T M E k x)
include S

lemma Schedule.edge {s : ℝ} (hs : 0 ≤ s) (F : (Fin k × σ → ℝ) → ℝ → σ → ℝ)
    (hf : ∀ z, inCube z → WeightedEdge T M k x (pulseSol T M x z) s (F z))
    {R : ℝ} (hR : 1 ≤ R)
    (hB : ∀ z, inCube z → ∀ u ∈ Icc s T, ∀ i, |F z u i| ≤ R)
    (h0 : ∀ i, Approx (fun z => F z s i)) :
    ∀ u ∈ Icc s T, ∀ i, Approx (fun z => F z u i) := by
  have step : ∀ j ≤ k, ∀ u ∈ Icc (max s (x j)) (intervalEnd T k x j),
      (∀ i, Approx (fun z => F z (max s (x j)) i)) → ∀ i, Approx (fun z => F z u i) := by
    intro j hj u hu hv
    obtain ⟨ha,_,hb⟩ := cd_range S.hx j hj
    have hxj : x j ≤ max s (x j) := le_max_right _ _
    have hs' : s ≤ max s (x j) := le_max_left _ _
    have sub := Icc_subset_Icc hxj hu.2
    refine (coupled S.hM (ha.trans hxj) hu.1 (hu.2.trans hb)
      (fun z => pulseSol T M x z j) F
      (fun z hz t ht i => ((S.os hz).hP.2.2 j hj t (sub ht) i).mono sub)
      (fun z hz => evolves_end hu.2 (hf z hz j hj)) R (zero_le_one.trans hR)
      (fun z hz t ht i => ⟨(S.p_bound hz hj (sub ht) i).trans hR,
        hB z hz t ⟨hs'.trans ht.1,ht.2.trans (hu.2.trans hb)⟩ i⟩)
      (S.p_approx j hj _ ⟨hxj,hu.1.trans hu.2⟩) hv).2
  have H : ∀ j ≤ k, ∀ u ∈ Icc s (intervalEnd T k x j), ∀ i, Approx (fun z => F z u i) := by
    intro j
    induction j with
    | zero =>
      intro hj u hu
      have h := max_eq_left (S.hx.1.le.trans hs)
      exact step _ hj u (by rwa [h]) (by rw [h]; exact h0)
    | succ j ih =>
      intro hj u hu
      have hj' : j < k := hj
      have prev := ih hj'.le
      rw [iend_lt hj'] at prev
      by_cases h : u ≤ x (j+1)
      · exact prev u ⟨hu.1,h⟩
      refine step _ hj u ⟨max_le hu.1 (le_of_not_ge h),hu.2⟩ ?_
      rcases le_total s (x (j+1)) with h'|h'
      · rw [max_eq_right h']; exact prev _ ⟨h',le_rfl⟩
      · rw [max_eq_left h']; exact h0
  simpa only [iend_k] using H k le_rfl

lemma Schedule.tree : ∀ t : LostLineages.Tree σ, t.Dated → t.age < T →
    ∀ F : (Fin k × σ → ℝ) → ℝ → σ → ℝ,
      (∀ z, inCube z → TreeRule M.lam (WeightedEdge T M k x (pulseSol T M x z)) t (F z)) →
      ∀ u ∈ Icc t.age T, ∀ i, Approx (fun z => F z u i) := by
  have edge : ∀ t : LostLineages.Tree σ, t.Dated → t.age < T →
      ∀ F : (Fin k × σ → ℝ) → ℝ → σ → ℝ,
        (∀ z, inCube z → TreeRule M.lam (WeightedEdge T M k x (pulseSol T M x z)) t (F z)) →
        (∀ i, Approx (fun z => F z t.age i)) →
        ∀ u ∈ Icc t.age T, ∀ i, Approx (fun z => F z u i) := by
    intro t ht hage F hf h0
    obtain ⟨G,hg,_⟩ := sample_like_exists S.hT M S.hM _ samp1 E (ext_se S.hE) t ht hage
    obtain ⟨B,hB,hb⟩ := bdd_on G (evolves_iff.mp (like_evolves hg)).cont
    refine S.edge (Tree.age_nonneg _ ht) F ?_ (le_max_left 1 B) ?_ h0
    · intro z hz
      have H := hf z hz
      cases t <;> exact H.2
    · intro z hz u hu i
      obtain ⟨H,_,hn,hc,_,heq⟩ := wtree (S.os hz) t ht hage
      rw [heq _ (hf z hz) u hu, abs_of_nonneg (hn u hu i)]
      exact (hc _ hg u hu i).trans (((le_abs_self _).trans (hb u hu i).le).trans (le_max_right _ _))
  intro t
  induction t with
  | tip j =>
    intro ht hage F hf
    refine edge _ ht hage F hf (fun i => approx_congr (approx_const (if i=j then 1 else 0)
      (by split <;> norm_num)) ?_)
    exact fun z hz => (hf z hz).1 i
  | node a l r ihl ihr =>
    intro ht hage F hf
    have ha : a < T := hage
    have ha0 : 0 ≤ a := Tree.age_nonneg _ ht
    choose! L R hL hR he using fun z hz => (hf z hz).1
    have hl := ihl ht.2.2.1 (ht.1.trans ha) L hL a ⟨ht.1.le,ha.le⟩
    have hr := ihr ht.2.2.2 (ht.2.1.trans ha) R hR a ⟨ht.2.1.le,ha.le⟩
    refine edge _ ht hage F hf (fun i => approx_congr (approx_mul _ _
      (approx_smul _ (S.hM.lam_pos a ⟨ha0,ha.le⟩ i).le _ (hl i)) (hr i)) ?_)
    exact fun z hz => he z hz i

lemma Schedule.eval (o : σ) {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {z : ℕ → σ → ℝ} (hz : CensusWeights k z)
    {P : ℕ → ℝ → σ → ℝ} (hp : WeightedEmpty T M k x z P)
    {F : ℝ → σ → ℝ} (hf : TreeRule M.lam (WeightedEdge T M k x P) t F) :
    jointPGF T o M E t k x z = F T o / plain T M (fun _ => 1) E t T o := by
  let Q := Classical.epsilon (WeightedEmpty T M k x z)
  have hq : WeightedEmpty T M k x z Q := Classical.epsilon_spec ⟨P,hp⟩
  have heq := fun j hj u hu =>
    (S.p_eq hz hp j hj u hu).trans (S.p_eq hz hq j hj u hu).symm
  have hf' := treeRule_mono (fun _ _ h => wedge_transfer heq h) t F hf
  obtain ⟨_,_,hb,hu⟩ := weighted_empty_exists S.hT M S.hM E S.hE k x S.hx _ hz
  have H : OSet T M E k x z Q := ⟨S.hT,S.hM,S.hE,S.hx,hq,fun j hj u h i => by
    rw [hu _ hq j hj u h]; exact hb j hj u h i⟩
  obtain ⟨G,_,_,_,_,hg⟩ := wtree H t ht hage
  have hF := Classical.epsilon_spec (p := TreeRule M.lam (WeightedEdge T M k x Q) t) ⟨F,hf'⟩
  unfold jointPGF
  change Classical.epsilon (TreeRule M.lam (WeightedEdge T M k x Q) t) T o / _ = _
  rw [hg _ hF T ⟨hage.le,le_rfl⟩, hg _ hf' T ⟨hage.le,le_rfl⟩]

lemma Schedule.ones {t : LostLineages.Tree σ} {F : ℝ → σ → ℝ}
    (hf : SampleLike T M (fun _ => 1) E t F) :
    TreeRule M.lam (WeightedEdge T M k x (fun _ => E)) t F := by
  have edge : ∀ u, ∀ G, Evolves T M E u G → WeightedEdge T M k x (fun _ => E) u G :=
    fun _ _ hg j hj => evolves_end (cd_range S.hx j hj).2.2 (evolves_start (le_max_left _ _) hg)
  induction t generalizing F with
  | tip j => exact ⟨hf.1,edge _ _ hf.2⟩
  | node a l r ihl ihr =>
    obtain ⟨⟨L,R,hL,hR,he⟩,hg⟩ := hf
    exact ⟨⟨L,R,ihl hL,ihr hR,he⟩,edge _ _ hg⟩

end JointTree

/-- Q. The raw generating function determines a genuine unique joint count law. -/
theorem joint_mass_exists {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t) :
    ∃! p, JointMass T o M E t k x p := by
  let S : Schedule T M E k x := ⟨hT,hM,hE,hx⟩
  obtain ⟨G,hG,_,hpos,huni⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) t ht hage
  let B := plain T M (fun _ => 1) E t
  have hB : SampleLike T M (fun _ => 1) E t B := Classical.epsilon_spec ⟨G,hG⟩
  have hb : 0 < B T o := by rw [huni _ hB T ⟨hage.le,le_rfl⟩]; exact hpos T ⟨hage,le_rfl⟩ o
  choose! F hf using fun (z : Fin k × σ → ℝ) (hz : inCube z) =>
    (show ∃ F, TreeRule M.lam (WeightedEdge T M k x (pulseSol T M x z)) t F from
      ⟨_,(wtree (S.os hz) t ht hage).choose_spec.1⟩)
  let f := fun z => F z T o / B T o
  have happ : Approx f := by
    simpa only [f,div_eq_inv_mul] using approx_smul _ (inv_nonneg.mpr hb.le) _
      (S.tree t ht hage F hf T ⟨hage.le,le_rfl⟩ o)
  have heval : ∀ z, CensusWeights k z → jointPGF T o M E t k x z = f (activeZ k z) := by
    intro z hz
    obtain ⟨P,hp,_⟩ := weighted_empty_exists hT M hM E hE k x hx z hz
    have he := fun j hj u hu => (S.p_eq hz hp j hj u hu).symm
    exact S.eval o ht hage hz hp (treeRule_mono (fun _ _ h => wedge_transfer he h) t _
      (hf _ (activeZ_good hz)))
  have h1 : f (fun _ => 1) = 1 := by
    have hz : CensusWeights k (fun _ (_ : σ) => 1) := fun _ _ _ => ⟨zero_le_one,le_rfl⟩
    have hp : WeightedEmpty T M k x (fun _ _ => 1) (fun _ => E) := by
      refine ⟨funext hE.today, fun _ _ _ => (one_mul _).symm, ?_⟩
      intro j hj u hu i
      obtain ⟨ha',_,hb'⟩ := cd_range hx j hj
      exact (hE.ode u (Icc_subset_Icc ha' hb' hu) i).mono (Icc_subset_Icc ha' hb')
    exact (heval _ hz).symm.trans ((S.eval o ht hage hz hp (S.ones hB)).trans (div_self hb.ne'))
  obtain ⟨p,⟨hp,hp1,hpz⟩,hu⟩ := approx_exists_unique f happ h1
  refine ⟨p, ⟨hp,hp1,?_⟩, ?_⟩
  · intro z hz
    rw [heval z hz]
    exact hpz _ (activeZ_good hz)
  · rintro q ⟨hq,hq1,hqz⟩
    refine hu q ⟨hq,hq1,fun z hz => ?_⟩
    have h := hqz (extendZ z) (extendZ_good hz)
    rw [heval _ (extendZ_good hz)] at h
    change HasSum (fun n => q n * mono (activeZ k (extendZ z)) n) (f (activeZ k (extendZ z))) at h
    rwa [active_extend] at h

section Families

variable {T : ℝ} {o : σ} {M M' : Model σ} {E E' : ℝ → σ → ℝ} {k : ℕ} {x : ℕ → ℝ}

lemma plain_data (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T) :
    IsLikelihood T M E t (plain T M (fun _ => 1) E t) ∧
    ∀ i, 0 < plain T M (fun _ => 1) E t T i := by
  obtain ⟨G,hG,_,hp,hu⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) t ht hage
  have h : SampleLike T M (fun _ => 1) E t (plain T M (fun _ => 1) E t) :=
    Classical.epsilon_spec ⟨G,hG⟩
  refine ⟨like_of_sample1 _ h, ?_⟩
  rw [hu _ h T ⟨hage.le,le_rfl⟩]
  exact hp T ⟨hage,le_rfl⟩

def skipAge (m : ℕ) (n : ℕ) (_ : σ) : ℝ := if n = m then 0 else 1

lemma skip_ok (k m : ℕ) : CensusWeights k (skipAge (σ := σ) m) := by
  intro j hj i
  unfold skipAge; split <;> simp

lemma scheduled_mem (hx : CensusDates T k x) {m : ℕ} (hm : m ∈ Finset.Icc 1 k) :
    x m ∈ Ioo 0 T := by
  have h := ages_facts k x hx.1 hx.2.1
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hm
  exact ⟨(h.1 m h2).2 h1,(h.2 m h2).trans_lt hx.2.2⟩

set_option maxHeartbeats 800000 in
lemma yes_pgf (hT : 0 < T) (o : σ) (hM : Valid T M) (hE : IsExtinction T M E)
    (hx : CensusDates T k x) {m : ℕ} (hm : m ∈ Finset.Icc 1 k) (j : σ) :
    censusYes T o M E (x m) j =
      jointPGF T o M E (.tip j) k x (skipAge m) *
        plain T M (fun _ => 1) E (.tip j) T o / (1-E T o) := by
  let a := x m
  have ha : a ∈ Ioo 0 T := scheduled_mem hx hm
  have hxI : a ∈ Ico 0 T := ⟨ha.1.le, ha.2⟩
  obtain ⟨hm1,hmk⟩ := Finset.mem_Icc.mp hm
  obtain ⟨P₁, hP₁, -⟩ := count_empty_exists hT M hM _ samp1 E (ext_se hE) a hxI (fun _ => 1) 0 (mark0 T)
  have hPe := Classical.epsilon_spec (p := CountEmpty T M E a (fun _ => 1) 0) ⟨P₁, hP₁⟩
  obtain ⟨F₀, hF₀, -, -, -⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) (.tip j) trivial hT
  obtain ⟨D₁, hD₁, -⟩ := count_like_exists hT M hM _ samp1 E (ext_se hE) a hxI (fun _ => 1) 0 (mark0 T) _ hPe
    (.tip j) trivial hT F₀ hF₀
  have hDe := Classical.epsilon_spec (p := CountLike T M (fun _ => 1) E a 0
    (Classical.epsilon (CountEmpty T M E a (fun _ => 1) 0)) (.tip j)) ⟨D₁, hD₁⟩
  set Pe := Classical.epsilon (CountEmpty T M E a (fun _ => 1) 0) with hPedef
  set D := Classical.epsilon (CountLike T M (fun _ => 1) E a 0 Pe (.tip j)) with hDdef
  obtain ⟨⟨F', hF', hD0⟩, hDb⟩ := hDe
  have hev : Evolves T M (fun y i => Pe y i 0) a (fun y i => D y i 0) := fun y hy i =>
    (hDb y hy i 0).congr_deriv (by
      simp only [joinCounts, zero_add, Finset.sum_range_one, Nat.sub_self, Pi.zero_apply,
        zero_mul, add_zero]
      ring)
  have hRic : ∀ y ∈ Icc a T, ∀ i, HasDerivWithinAt (fun y => Pe y i 0)
      (M.mu y i - (M.lam y i + M.mu y i) * Pe y i 0 + M.lam y i * Pe y i 0 ^ 2
        + switching (M.q y) (fun l => Pe y l 0) i) (Icc a T) y := fun y hy i =>
    (hPe.2 y hy i 0).congr_deriv (by
      rw [if_pos rfl]
      simp only [joinCounts, zero_add, Finset.sum_range_one, Nat.sub_self, Pi.zero_apply,
        zero_mul, add_zero]
      ring)
  have hP0 : ∀ i, Pe a i 0 = 0 := fun i => by rw [hPe.1 i 0]; simp

  let P := fun (n : ℕ) (t : ℝ) (i : σ) => if n < m then E t i else Pe t i 0
  have hp : WeightedEmpty T M k x (skipAge m) P := by
    refine ⟨funext fun i => by simp [P,show 0 < m by omega,hE.today], ?_, ?_⟩
    · intro n hn i
      by_cases h : n+1 = m
      · subst m; simp [P,skipAge,show Pe (x (n+1)) i 0 = 0 from hP0 i]
      · simp [P,skipAge,h,show (n+1 < m) = (n < m) by exact propext (by omega)]
    · intro n hn t ht i
      obtain ⟨h0,_,hb⟩ := cd_range hx n hn
      by_cases h : n < m
      · simp only [P,h,ite_true]
        exact (hE.ode t (Icc_subset_Icc h0 hb ht) i).mono (Icc_subset_Icc h0 hb)
      · simp only [P,h,ite_false]
        have sub := Icc_subset_Icc (cd_le hx n hn m (le_of_not_gt h)) hb
        exact (hRic t (sub ht) i).mono sub
  let F := fun t i => if t ≤ a then F' t i else D t i 0
  have hF : TreeRule M.lam (WeightedEdge T M k x P) (.tip j) F := by
    refine ⟨fun i => by simp only [F,ha.1.le,ite_true]; exact hF'.1 i, ?_⟩
    intro n hn
    obtain ⟨h0,_,hb⟩ := cd_range hx n hn
    rw [max_eq_right h0]
    by_cases h : n < m
    · have end_le : intervalEnd T k x n ≤ a := by
        rw [iend_lt (show n < k by omega)]; exact cd_le hx m hmk (n+1) h
      simp only [P,h,ite_true]
      exact evolves_congr (evolves_end hb (evolves_start h0 hF'.2)) fun t ht =>
        funext fun i => if_pos (ht.2.trans end_le)
    · have hle : a ≤ x n := cd_le hx n hn m (le_of_not_gt h)
      simp only [P,h,ite_false]
      refine evolves_congr (evolves_end hb (evolves_start hle hev)) (fun t ht => funext fun i => ?_)
      unfold F
      split_ifs with he
      · have hta := le_antisymm he (hle.trans ht.1)
        subst t
        rw [hD0 i 0,if_pos rfl]
      · rfl
  have S : Schedule T M E k x := ⟨hT,hM,hE,hx⟩
  rw [S.eval o (t := .tip j) trivial hT (skip_ok _ _) hp hF,
    div_mul_cancel₀ _ ((plain_data hT hM hE (t := .tip j) trivial hT).2 o).ne']
  unfold F
  rw [if_neg (not_le.mpr ha.2)]
  rfl


def AgreeRates (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (M' : Model σ) (E' : ℝ → σ → ℝ) :=
  ∀ y ∈ Icc 0 T, ∀ i, seenSplit M E y i = seenSplit M' E' y i ∧
    ∀ j, i ≠ j → seenSwitch M E y i j = seenSwitch M' E' y i j

lemma jumps_move (hx : CensusDates T k x) (h : AgreeRates T M E M' E')
    (hw : ∀ j ∈ Finset.Icc 1 k, lossOdds E (x j) = lossOdds E' (x j))
    {z : ℕ → σ → ℝ} {d : ℕ → ℝ → σ → ℝ} (hd : CensusJumps T M E k x z d) :
    CensusJumps T M' E' k x z d := by
  refine ⟨hd.1,fun j hj i => ?_, fun j hj => ⟨rfl,?_⟩⟩
  · rw [hd.2.1 j hj i,hw _ (Finset.mem_Icc.mpr ⟨by omega,hj⟩)]
  · intro y hy i
    obtain ⟨h0,_,hb⟩ := cd_range hx j hj
    have e := h y (Icc_subset_Icc h0 hb hy) i
    refine ((hd.2.2 j hj).2 y hy i).congr_deriv ?_
    rw [e.1]
    unfold switching
    rw [Finset.sum_congr rfl
      (fun l hl => congrArg (fun r => r * (d j y l - d j y i))
        (e.2 l (Finset.ne_of_mem_erase hl).symm))]

lemma path_move (hx : CensusDates T k x) (h : AgreeRates T M E M' E')
    {d d' : ℕ → ℝ → σ → ℝ}
    (hd : ∀ j ≤ k, ∀ y ∈ Icc (x j) (intervalEnd T k x j), d j y = d' j y)
    {u : ℝ} {F : ℝ → σ → ℝ}
    (hf : PathEdge T (seenSplit M E) (seenSwitch M E) k x d u F) :
    PathEdge T (seenSplit M' E') (seenSwitch M' E') k x d' u F := by
  refine ⟨hf.1,?_⟩
  intro j hj s hs r hr i
  obtain ⟨h0,_,hb⟩ := cd_range hx j hj
  have sub := Icc_subset_Icc ((le_max_right u (x j)).trans hs.1) hr.2
  have sub' := sub.trans (Icc_subset_Icc h0 hb)
  have H : ∀ v ∈ Icc s r,
      noSwitchWeight (seenSplit M E) (seenSwitch M E) (d j) i v r =
      noSwitchWeight (seenSplit M' E') (seenSwitch M' E') (d' j) i v r := by
    intro v hv
    unfold noSwitchWeight
    apply congrArg Real.exp
    apply congrArg Neg.neg
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hv.2] at hy
    have hy' : y ∈ Icc s r := ⟨hv.1.trans hy.1,hy.2⟩
    have e := h y (sub' hy') i
    rw [e.1,hd j hj y (sub hy')]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l hl =>
      e.2 l (Finset.ne_of_mem_erase hl).symm)
  rw [hf.2 j hj s hs r hr i,H s (left_mem_Icc.mpr hr.1)]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hr.1] at hy
  rw [H y hy]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun l hl => by
    rw [(h y (sub' hy) i).2 l (Finset.ne_of_mem_erase hl).symm])

lemma tree_move (hx : CensusDates T k x) (h : AgreeRates T M E M' E')
    {d d' : ℕ → ℝ → σ → ℝ}
    (hd : ∀ j ≤ k, ∀ y ∈ Icc (x j) (intervalEnd T k x j), d j y = d' j y)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T) {F : ℝ → σ → ℝ}
    (hf : TreeRule (seenSplit M E) (PathEdge T (seenSplit M E) (seenSwitch M E) k x d) t F) :
    TreeRule (seenSplit M' E') (PathEdge T (seenSplit M' E') (seenSwitch M' E') k x d') t F := by
  induction t generalizing F with
  | tip i => exact ⟨hf.1,path_move hx h hd hf.2⟩
  | node a l r ihl ihr =>
    have ha : a < T := hage
    have ha0 : 0 ≤ a := Tree.age_nonneg _ ht
    obtain ⟨⟨L,R,hL,hR,he⟩,hg⟩ := hf
    refine ⟨⟨L,R,ihl ht.2.2.1 (ht.1.trans ha) hL,ihr ht.2.2.2 (ht.2.1.trans ha) hR,
      fun i => ?_⟩, path_move hx h hd hg⟩
    rw [he i,(h a ⟨ha0,ha.le⟩ i).1]


lemma family_eq_iff (hT : 0 < T) (hM : Valid T M) (hM' : Valid T M')
    (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (hx : CensusDates T k x) (hs : SameLaw T o M E M' E') :
    (∀ t : CensusTree σ T k x, ∀ p,
        JointMass T o M E t.val k x p ↔ JointMass T o M' E' t.val k x p) ↔
      ∀ j ∈ Finset.Icc 1 k, lossOdds E (x j) = lossOdds E' (x j) := by
  have hp : ∀ t : LostLineages.Tree σ, t.Dated → t.age < T →
      plain T M (fun _ => 1) E t T o = plain T M' (fun _ => 1) E' t T o :=
    fun t ht ha => hs.2 t ht ha _ _ (plain_data hT hM hE ht ha).1 (plain_data hT hM' hE' ht ha).1
  constructor
  · intro h m hm
    have hsurv : SameGivenSurvival T o M E M' E' := by
      intro t ht ha D D' hD hD'
      rw [hs.1,hs.2 t ht ha D D' hD hD']
    refine census_at_age hT o M M' hM hM' E E' hE hE' hsurv _ (scheduled_mem hx hm) ?_
    intro j
    let t : CensusTree σ T k x := ⟨.tip j,trivial,hT,fun _ _ => trivial⟩
    obtain ⟨p,hp1,_⟩ := joint_mass_exists hT o M hM E hE t.val t.property.1 t.property.2.1
      k x hx t.property.2.2
    have hp2 := (h t p).mp hp1
    have he := (hp1.2.2 _ (skip_ok k m)).unique (hp2.2.2 _ (skip_ok k m))
    rw [yes_pgf hT o hM hE hx hm, yes_pgf hT o hM' hE' hx hm, hs.1,
      hp (.tip j) trivial hT]
    exact congrArg (fun a => a * plain T M' (fun _ => 1) E' (.tip j) T o / (1-E' T o)) he
  · intro hw t p
    have H : ∀ z, CensusWeights k z →
        jointPGF T o M E t.val k x z = jointPGF T o M' E' t.val k x z := by
      intro z hz
      obtain ⟨P,hP,_⟩ := weighted_empty_exists hT M hM E hE k x hx z hz
      obtain ⟨Q,hQ,_⟩ := weighted_empty_exists hT M' hM' E' hE' k x hx z hz
      obtain ⟨ht,ha,haway⟩ := t.property
      obtain ⟨d,F,hd,_,_,hf,_,he,_⟩ :=
        census_paths hT o M hM E hE t.val ht ha k x hx haway z hz P hP
      obtain ⟨d',G,_,_,hu,_,hg,he',_⟩ :=
        census_paths hT o M' hM' E' hE' t.val ht ha k x hx haway z hz Q hQ
      have hr : AgreeRates T M E M' E' :=
        ((same_law_iff hT o M M' hM hM' E E' hE hE').mp hs).2
      have heq := hu d (jumps_move hx hr hw hd)
      have hFG := hg F (tree_move hx hr heq ht ha hf) T ⟨ha.le,le_rfl⟩
      rw [he,he',hFG,hp _ ht ha,hs.1]
    exact ⟨fun h => ⟨h.1,h.2.1,fun z hz => by rw [← H z hz]; exact h.2.2 z hz⟩,
      fun h => ⟨h.1,h.2.1,fun z hz => by rw [H z hz]; exact h.2.2 z hz⟩⟩

end Families

/-- W. Within a survivor-law class, two histories give the same joint count laws
on every admissible tree exactly when their scheduled odds agree. Each feasible
odds tuple gives exactly one family of laws realized by a single history. -/
theorem joint_family_classification {T : ℝ} (hT : 0 < T) (o : σ)
    (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x) :
    (∀ (M' : Model σ) (E' : ℝ → σ → ℝ), Valid T M' → IsExtinction T M' E' →
      SameLaw T o M E M' E' →
      ((∀ t : CensusTree σ T k x, ∀ p,
          JointMass T o M E t.val k x p ↔ JointMass T o M' E' t.val k x p) ↔
        ∀ j ∈ Finset.Icc 1 k, lossOdds E (x j) = lossOdds E' (x j))) ∧
    ∀ v : ℕ → σ → ℝ, v 0 = 0 →
      ((∃! f : CensusTree σ T k x → (Fin k × σ → ℕ) → ℝ,
          ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
            (∀ j ≤ k, ∀ i, lossOdds E' (x j) i = v j i) ∧
            ∀ t : CensusTree σ T k x, JointMass T o M' E' t.val k x (f t)) ↔
        (∀ j < k, v (j + 1) = carry T M E (x j) (v j) (x (j + 1)) ∨
          ∀ i, carry T M E (x j) (v j) (x (j + 1)) i < v (j + 1) i) ∧
        carry T M E (x k) (v k) T o ≤ lossOdds E T o) := by
  refine ⟨fun M' E' hM' hE' hs => family_eq_iff hT hM hM' hE hE' hx hs, ?_⟩
  intro v hv
  rw [← several_ages o M hM E hE k x hx.1 hx.2.1 hx.2.2 v hv]
  constructor
  · rintro ⟨f,⟨A,B,hA,hB,hs,hw,_⟩,_⟩
    exact ⟨A,B,hA,hB,hs,hw⟩
  · rintro ⟨A,B,hA,hB,hs,hw⟩
    have H := fun t : CensusTree σ T k x =>
      joint_mass_exists hT o A hA B hB t.val t.property.1 t.property.2.1 k x hx t.property.2.2
    choose f hf using fun t => (H t).exists
    refine ⟨f,⟨A,B,hA,hB,hs,hw,hf⟩,?_⟩
    rintro g ⟨A',B',hA',hB',hs',hw',hg⟩
    have he : SameLaw T o A B A' B' := by
      refine ⟨hs.1.symm.trans hs'.1,?_⟩
      intro t ht ha F G hF hG
      have hp := (plain_data hT hM hE ht ha).1
      exact (hs.2 t ht ha _ F hp hF).symm.trans (hs'.2 t ht ha _ G hp hG)
    have h := (family_eq_iff hT hA hA' hB hB' hx he).mpr (fun j hj =>
      funext fun i => (hw j (Finset.mem_Icc.mp hj).2 i).trans (hw' j (Finset.mem_Icc.mp hj).2 i).symm)
    exact funext fun t => (H t).unique ((h t _).mpr (hg t)) (hf t)

section Power
open Topology
variable {a b u : ℝ} {p q : ℕ → ℝ} {A B : ℝ}

def pg (u : ℝ) (p : ℕ → ℝ) := ∑' n, p n * u ^ n

lemma power_sum (hu : u ∈ Ico (0 : ℝ) 1) (hp : Summable p) :
    HasSum (fun n => p n * u ^ n) (pg u p) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded hp.norm fun n => ?_
  rw [norm_mul,Real.norm_eq_abs (u ^ n), abs_of_nonneg (pow_nonneg hu.1 _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hu.1 hu.2.le)

lemma join_sum (hp : HasSum p A) (hq : HasSum q B) : HasSum (joinCounts p q) (A*B) := by
  simpa only [hp.tsum_eq,hq.tsum_eq,joinCounts] using!
    hasSum_sum_range_mul_of_summable_norm hp.summable.norm hq.summable.norm

lemma power_product (hp : HasSum (fun n => p n * u ^ n) A)
    (hq : HasSum (fun n => q n * u ^ n) B) :
    HasSum (fun n => joinCounts p q n * u ^ n) (A*B) := by
  convert join_sum hp hq using 1
  ext n
  simp only [joinCounts,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have he : j + (n-j) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [show p j * u^j * (q (n-j) * u^(n-j)) = p j * q (n-j) * (u^j * u^(n-j)) by ring,
    ← pow_add, he]

structure PowerOn (u a b : ℝ) (p : ℝ → ℕ → ℝ) (P : ℝ → ℝ) : Prop where
  sum : ∀ x ∈ Icc a b, HasSum (fun n => p x n * u ^ n) (P x)
  bdd : ∃ C, ∀ x ∈ Icc a b, ∀ n, |p x n| ≤ C

variable {f g : ℝ → ℕ → ℝ} {F G : ℝ → ℝ}

lemma power_nn (hu : u ∈ Ico (0 : ℝ) 1) (hF : ContinuousOn F (Icc a b))
    (hf : ∀ x ∈ Icc a b, (∀ n, 0 ≤ f x n) ∧ HasSum (f x) (F x)) :
    PowerOn u a b f (fun x => pg u (f x)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨fun x hx => power_sum hu (hf x hx).2.summable, C, fun x hx n => ?_⟩
  obtain ⟨hn,hs⟩ := hf x hx
  rw [abs_of_nonneg (hn n)]
  exact (le_hasSum hs n (fun j _ => hn j)).trans ((le_abs_self _).trans (hC x hx))

lemma power_join (hu : u ∈ Ico (0 : ℝ) 1) (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b))
    (hf : ∀ x ∈ Icc a b, (∀ n, 0 ≤ f x n) ∧ HasSum (f x) (F x))
    (hg : ∀ x ∈ Icc a b, (∀ n, 0 ≤ g x n) ∧ HasSum (g x) (G x)) :
    PowerOn u a b (fun x => joinCounts (f x) (g x)) (fun x => pg u (f x) * pg u (g x)) := by
  refine ⟨fun x hx => power_product (power_sum hu (hf x hx).2.summable)
    (power_sum hu (hg x hx).2.summable), ?_⟩
  exact (power_nn (f := fun x => joinCounts (f x) (g x)) hu (hF.mul hG)
    (fun x hx => ⟨fun n => Finset.sum_nonneg fun j _ =>
      mul_nonneg ((hf x hx).1 _) ((hg x hx).1 _),join_sum (hf x hx).2 (hg x hx).2⟩)).bdd

lemma PowerOn.add (hf : PowerOn u a b f F) (hg : PowerOn u a b g G) :
    PowerOn u a b (fun x n => f x n + g x n) (fun x => F x + G x) := by
  obtain ⟨C,hC⟩ := hf.bdd
  obtain ⟨D,hD⟩ := hg.bdd
  refine ⟨fun x hx => ?_, C+D, fun x hx n => (abs_add_le _ _).trans
    (add_le_add (hC x hx n) (hD x hx n))⟩
  simpa only [add_mul] using (hf.sum x hx).add (hg.sum x hx)

lemma PowerOn.sub (hf : PowerOn u a b f F) (hg : PowerOn u a b g G) :
    PowerOn u a b (fun x n => f x n - g x n) (fun x => F x - G x) := by
  obtain ⟨C,hC⟩ := hf.bdd
  obtain ⟨D,hD⟩ := hg.bdd
  refine ⟨fun x hx => ?_, C+D, fun x hx n => (abs_sub _ _).trans
    (add_le_add (hC x hx n) (hD x hx n))⟩
  simpa only [sub_mul] using (hf.sum x hx).sub (hg.sum x hx)

lemma PowerOn.scale (hc : ContinuousOn G (Icc a b)) (hf : PowerOn u a b f F) :
    PowerOn u a b (fun x n => G x * f x n) (fun x => G x * F x) := by
  obtain ⟨C,hC⟩ := hf.bdd
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨fun x hx => ?_, D*C, fun x hx n => ?_⟩
  · simpa only [mul_assoc] using (hf.sum x hx).mul_left (G x)
  · rw [abs_mul]
    exact mul_le_mul (hD x hx) (hC x hx n) (abs_nonneg _) ((norm_nonneg _).trans (hD x hx))

lemma power_base (u : ℝ) (hc : ContinuousOn F (Icc a b)) :
    PowerOn u a b (fun x n => if n = 0 then F x else 0) F := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨fun x hx => ?_, D, fun x hx n => ?_⟩
  · simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then F x else 0) * u ^ n) 0 (fun n hn => by simp [hn])
  · split
    · exact hD x hx
    · rw [abs_zero]; exact (norm_nonneg _).trans (hD x hx)


lemma PowerOn.deriv (hu : u ∈ Ico (0 : ℝ) 1) (hf : PowerOn u a b f F) (hg : PowerOn u a b g G)
    (hd : ∀ x ∈ Icc a b, ∀ n, HasDerivWithinAt (fun t => f t n) (g x n) (Icc a b) x)
    (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt F (G x) (Icc a b) x := by
  obtain ⟨C,hC⟩ := hg.bdd
  let H := fun n t => f t n * u^n
  have hH : ∀ n, ∀ y ∈ Icc a b, HasDerivWithinAt (H n) (g y n * u^n) (Icc a b) y :=
    fun n y hy => (hd y hy n).mul_const _
  rw [hasDerivWithinAt_iff_tendsto_slope, ← (hg.sum x hx).tsum_eq]
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun t n => slope (H n) x t) (g := fun n => g x n * u^n)
    ((summable_geometric_of_lt_one hu.1 hu.2).mul_left C)
    (fun n => hasDerivWithinAt_iff_tendsto_slope.mp (hH n x hx)) (by
      filter_upwards [self_mem_nhdsWithin] with t ht n
      have hb := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (hH n)
        (C := C*u^n) (fun y hy => by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hu.1 n)]
          exact mul_le_mul_of_nonneg_right (hC y hy n) (pow_nonneg hu.1 n)) hx ht.1
      rw [slope_def_field,norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (show t ≠ x from ht.2)))).mpr hb)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope_def_field,H,tsum_div_const]
  rw [Summable.tsum_sub (hf.sum t ht.1).summable (hf.sum x hx).summable,
    (hf.sum t ht.1).tsum_eq,(hf.sum x hx).tsum_eq]

lemma power_fin {α : Type} (s : Finset α) (c : α → ℝ → ℕ → ℝ) (v : α → ℝ → ℝ)
    (h : ∀ i ∈ s, PowerOn u a b (c i) (v i)) :
    PowerOn u a b (fun x n => ∑ i ∈ s, c i x n) (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ => by simp, 0, fun _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))


variable {T : ℝ} {M : Model σ} {E : ℝ → σ → ℝ}

lemma power_switch (hM : Valid T M) (ha : 0 ≤ a) {P : Counts σ} {V : ℝ → σ → ℝ}
    (h : ∀ i, PowerOn u a T (fun x => P x i) (fun x => V x i)) (i : σ) :
    PowerOn u a T (fun x n => switching (M.q x) (fun l => P x l n) i)
      (fun x => switching (M.q x) (V x) i) := by
  exact power_fin (Finset.univ.erase i) (fun j x n => M.q x i j * (P x j n - P x i n))
    (fun j x => M.q x i j * (V x j - V x i))
    (fun j hj => ((h j).sub (h i)).scale
      ((hM.q_cont i j (Finset.ne_of_mem_erase hj).symm).mono (Icc_subset_Icc ha le_rfl)))


structure Pulse (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (a u : ℝ)
    (d : σ → ℕ) (P : Counts σ) : Prop where
  hT : 0 < T
  hM : Valid T M
  hE : IsExtinction T M E
  ha : a ∈ Ioo 0 T
  hu : u ∈ Ico (0 : ℝ) 1
  hp : CountEmpty T M E a d 0 P

variable {d : σ → ℕ} {P : Counts σ} (S : Pulse T M E a u d P)
include S

lemma Pulse.pdata {s : ℝ} (hs : a ≤ s) (i : σ) :
    ∀ x ∈ Icc s T, (∀ n, 0 ≤ P x i n) ∧ HasSum (P x i) (E x i) := by
  obtain ⟨_,_,hb,he⟩ := count_empty_exists S.hT M S.hM _ samp1 E (ext_se S.hE)
    a ⟨S.ha.1.le,S.ha.2⟩ d 0 (mark0 T)
  intro x hx
  have hm : x ∈ Icc a T := ⟨hs.trans hx.1,hx.2⟩
  rw [he _ S.hp x hm]; exact hb x hm i

def aggregate (u : ℝ) (P : Counts σ) (t : ℝ) (i : σ) := pg u (P t i)

lemma Pulse.ric :
    Ric M.mu (fun t i => M.lam t i + M.mu t i) M.lam M.q a T (aggregate u P) := by
  have sub := Icc_subset_Icc S.ha.1.le (le_refl T)
  have ec := fun i => (ext_cont S.hE i).mono sub
  have h : ∀ i, PowerOn u a T (fun t => P t i) (fun t => aggregate u P t i) :=
    fun i => power_nn S.hu (ec i) (S.pdata le_rfl i)
  intro t ht i
  have hL := (S.hM.lam_cont i).mono sub
  have hM := (S.hM.mu_cont i).mono sub
  have hc := power_join S.hu (ec i) (ec i) (S.pdata le_rfl i) (S.pdata le_rfl i)
  have H := (((power_base u hM).sub ((h i).scale (hL.add hM))).add
    (hc.scale hL)).add (power_switch S.hM S.ha.1.le h i)
  refine ((h i).deriv S.hu H (fun y hy n => (S.hp.2 y hy i n).congr_deriv ?_) t ht).congr_deriv ?_
  · simp only [Pi.zero_apply,zero_mul,add_zero,Pi.add_apply]
  · simp only [aggregate,ricF,pow_two,Pi.add_apply]

lemma Pulse.ddata {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {D : Counts σ} (hd : CountLike T M (fun _ => 1) E a 0 P t D) :
    ∃ G, SampleLike T M (fun _ => 1) E t G ∧
      ∀ x ∈ Icc (max a t.age) T, ∀ i, (∀ n, 0 ≤ D x i n) ∧ HasSum (D x i) (G x i) := by
  obtain ⟨G,hG,_⟩ := sample_like_exists S.hT M S.hM _ samp1 E (ext_se S.hE) t ht hage
  obtain ⟨_,_,hb,_,he⟩ := count_like_exists S.hT M S.hM _ samp1 E (ext_se S.hE)
    a ⟨S.ha.1.le,S.ha.2⟩ d 0 (mark0 T) P S.hp t ht hage G hG
  exact ⟨G,hG,fun x hx i => by rw [he _ hd x hx]; exact hb x hx i⟩

lemma Pulse.evo {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {D : Counts σ} (hd : CountLike T M (fun _ => 1) E a 0 P t D) :
    Evolves T M (aggregate u P) (max a t.age) (aggregate u D) := by
  have he : CountBranch T M 0 P (max a t.age) D := by
    cases t with
    | tip j => rw [Tree.age,max_eq_left S.ha.1.le]; exact hd.2
    | node _ _ _ => exact hd.2
  obtain ⟨G,hG,hb⟩ := S.ddata ht hage hd
  have hs := le_max_left a t.age
  have hs0 := S.ha.1.le.trans hs
  have sub := Icc_subset_Icc hs0 (le_refl T)
  have ec := fun i => (ext_cont S.hE i).mono sub
  have gc := fun i => ((evolves_iff.mp (like_evolves hG)).cont i).mono
    (Icc_subset_Icc (le_max_right a t.age) le_rfl)
  have h : ∀ i, PowerOn u (max a t.age) T (fun x => D x i) (fun x => aggregate u D x i) :=
    fun i => power_nn S.hu (gc i) (fun x hx => hb x hx i)
  intro x hx i
  have hL := (S.hM.lam_cont i).mono sub
  have hM := (S.hM.mu_cont i).mono sub
  have hc := power_join S.hu (ec i) (gc i) (S.pdata hs i) (fun x hx => hb x hx i)
  have H := (((h i).scale (hL.add hM).neg).add
    (hc.scale (continuousOn_const.mul hL : ContinuousOn (fun y => 2*M.lam y i) _))).add
      (power_switch S.hM hs0 h i)
  refine ((h i).deriv S.hu H (fun y hy n => (he y hy i n).congr_deriv ?_) x hx).congr_deriv ?_
  · simp only [Pi.zero_apply,zero_mul,add_zero,Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
  · simp only [aggregate,mul_assoc,Pi.add_apply,Pi.neg_apply,Pi.mul_apply]

end Power


section SinglePulse

variable {T a u : ℝ} {M : Model σ} {E : ℝ → σ → ℝ}
variable {d : σ → ℕ} {P : Counts σ} (S : Pulse T M E a u d P)

def pulseEdge (T : ℝ) (M : Model σ) (E V : ℝ → σ → ℝ) (a s : ℝ) (F : ℝ → σ → ℝ) : Prop :=
  Evolves a M E s F ∧ Evolves T M V (max a s) F

include S

lemma Pulse.continueAt (v : σ → ℝ) :
    ∃ F, F a = v ∧ Evolves T M (aggregate u P) a F := by
  have sub := Icc_subset_Icc S.ha.1.le (le_refl T)
  have hc : ∀ i, ContinuousOn (fun y => M.lam y i + M.mu y i -
      2 * M.lam y i * aggregate u P y i) (Icc a T) := fun i =>
    (((S.hM.lam_cont i).add (S.hM.mu_cont i)).mono sub).sub
      ((continuousOn_const.mul ((S.hM.lam_cont i).mono sub)).mul (S.ric.cont i))
  obtain ⟨F,hF,h⟩ := linF_exists (q := M.q) (φ := fun _ _ => 0) S.ha.1.le S.ha.2.le
    (fun i j hij => (S.hM.q_cont i j hij).mono sub)
    hc (fun _ => continuousOn_const) v
  exact ⟨F,hF,evo_linF.mpr h⟩

lemma Pulse.splice {t : LostLineages.Tree σ} (ht : t.Dated) (hle : t.age ≤ a)
    {F G : ℝ → σ → ℝ} (hF : SampleLike T M (fun _ => 1) E t F)
    (hG : Evolves T M (aggregate u P) a G) (he : G a = F a) :
    TreeRule M.lam (pulseEdge T M E (aggregate u P) a) t
      (fun y => if y ≤ a then F y else G y) := by
  have branch : ∀ {s : ℝ} {L H : ℝ → σ → ℝ}, s ≤ a → Evolves T M E s L →
      Evolves T M (aggregate u P) a H → H a = L a →
      pulseEdge T M E (aggregate u P) a s (fun y => if y ≤ a then L y else H y) := by
    intro s L H hs hl hh heq
    unfold pulseEdge
    rw [max_eq_left hs]
    refine ⟨evolves_congr (evolves_end S.ha.2.le hl) (fun y hy => ite_eq_left hy.2),
      evolves_congr hh (fun y hy => ?_)⟩
    split_ifs with h
    · rw [le_antisymm h hy.1,heq]
    · rfl
  induction t generalizing F G with
  | tip j =>
    exact ⟨fun i => by simp only [ite_eq_left S.ha.1.le]; exact hF.1 i,branch hle hF.2 hG he⟩
  | node y l r ihl ihr =>
    obtain ⟨⟨L,R,hL,hR,hy⟩,hf⟩ := hF
    obtain ⟨U,hu,hU⟩ := S.continueAt (L a)
    obtain ⟨V,hv,hV⟩ := S.continueAt (R a)
    have hya : y ≤ a := hle
    exact ⟨⟨_,_,ihl ht.2.2.1 (ht.1.le.trans hya) hL hU hu,
      ihr ht.2.2.2 (ht.2.1.le.trans hya) hR hV hv,
      fun i => by simp only [ite_eq_left hya]; exact hy i⟩, branch hya hf hG he⟩

lemma Pulse.tree {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {D : Counts σ} (hd : CountLike T M (fun _ => 1) E a 0 P t D) :
    ∃ F, TreeRule M.lam (pulseEdge T M E (aggregate u P) a) t F ∧
      ∀ y ∈ Icc (max a t.age) T, F y = aggregate u D y := by
  have start : ∀ {w : LostLineages.Tree σ} {C : Counts σ}, w.Dated → w.age ≤ a →
      CountStart T M (fun _ => 1) E a w C →
      Evolves T M (aggregate u P) (max a w.age) (aggregate u C) →
      ∃ F, TreeRule M.lam (pulseEdge T M E (aggregate u P) a) w F ∧
        ∀ y ∈ Icc (max a w.age) T, F y = aggregate u C y := by
    rintro w C hw hwa ⟨F,hF,hc⟩ he
    rw [max_eq_left hwa] at he ⊢
    have heq : aggregate u C a = F a := by
      funext i
      simp [aggregate,pg,hc,ite_mul]
    refine ⟨_,S.splice hw hwa hF he heq,fun y hy => ?_⟩
    split_ifs with h
    · rw [le_antisymm h hy.1,heq]
    · rfl
  induction t generalizing D with
  | tip j => exact start ht S.ha.1.le hd.1 (S.evo ht hage hd)
  | node y l r ihl ihr =>
    have h := hd.1
    have he := S.evo ht hage hd
    split_ifs at h with hy
    · exact start ht hy h he
    have hyT : y < T := hage
    have hay := le_of_not_ge hy
    obtain ⟨L,R,hL,hR,hd0⟩ := h
    obtain ⟨U,hU,hu⟩ := ihl ht.2.2.1 (ht.1.trans hyT) hL
    obtain ⟨V,hV,hv⟩ := ihr ht.2.2.2 (ht.2.1.trans hyT) hR
    have hyl : y ∈ Icc (max a l.age) T := ⟨max_le hay ht.1.le,hyT.le⟩
    have hyr : y ∈ Icc (max a r.age) T := ⟨max_le hay ht.2.1.le,hyT.le⟩
    obtain ⟨_,_,hbL⟩ := S.ddata ht.2.2.1 (ht.1.trans hyT) hL
    obtain ⟨_,_,hbR⟩ := S.ddata ht.2.2.2 (ht.2.1.trans hyT) hR
    refine ⟨aggregate u D,⟨⟨U,V,hU,hV,?_⟩,evolves_trivial hay,he⟩,fun _ _ => rfl⟩
    intro i
    rw [hu y hyl,hv y hyr]
    have hprod := power_product (power_sum S.hu (hbL y hyl i).2.summable)
      (power_sum S.hu (hbR y hyr i).2.summable)
    simp only [aggregate,pg,hd0,mul_assoc,tsum_mul_left]
    exact congrArg (M.lam y i * ·) hprod.tsum_eq


variable {k m : ℕ} {x : ℕ → ℝ}

def oneTest (m : ℕ) (d : σ → ℕ) (u : ℝ) (n : ℕ) (i : σ) :=
  if n = m then u ^ d i else 1

omit S in
lemma test_ok (k m : ℕ) (d : σ → ℕ) (hu : u ∈ Ico (0 : ℝ) 1) :
    CensusWeights k (oneTest m d u) := by
  intro n hn i
  unfold oneTest
  split
  · exact ⟨pow_nonneg hu.1 _,pow_le_one₀ hu.1 hu.2.le⟩
  · exact ⟨zero_le_one,le_rfl⟩

def pieces (m : ℕ) (E : ℝ → σ → ℝ) (u : ℝ) (P : Counts σ) (n : ℕ) : ℝ → σ → ℝ :=
  if n < m then E else aggregate u P

lemma Pulse.empty (hx : CensusDates T k x) (hm : m ∈ Finset.Icc 1 k) (he : x m = a) :
    WeightedEmpty T M k x (oneTest m d u) (pieces m E u P) := by
  obtain ⟨hm1,hmk⟩ := Finset.mem_Icc.mp hm
  refine ⟨funext fun i => by simp [pieces,show 0 < m by omega,S.hE.today], ?_, ?_⟩
  · intro n hn i
    by_cases h : n+1 = m
    · subst m
      simp [pieces,oneTest,he,aggregate,pg,S.hp.1,ite_mul,mul_comm]
    · simp [pieces,oneTest,h,show (n+1 < m) = (n < m) by exact propext (by omega)]
  · intro n hn t ht i
    obtain ⟨h0,_,hb⟩ := cd_range hx n hn
    by_cases h : n < m
    · simp only [pieces,h,ite_true]
      exact (S.hE.ode t (Icc_subset_Icc h0 hb ht) i).mono (Icc_subset_Icc h0 hb)
    · simp only [pieces,h,ite_false]
      have sub := Icc_subset_Icc (he.ge.trans (cd_le hx n hn m (le_of_not_gt h))) hb
      exact (S.ric t (sub ht) i).mono sub

omit S in
lemma pieces_edge (hx : CensusDates T k x) (hm : m ∈ Finset.Icc 1 k) (he : x m = a)
    {s : ℝ} {G : ℝ → σ → ℝ} (hg : pulseEdge T M E (aggregate u P) a s G) :
    WeightedEdge T M k x (pieces m E u P) s G := by
  intro n hn
  have hmk := (Finset.mem_Icc.mp hm).2
  unfold pieces
  split_ifs with h
  · have hb : intervalEnd T k x n ≤ a := by
      rw [iend_lt (show n < k by omega)]
      exact (cd_le hx m hmk (n+1) h).trans he.le
    exact evolves_end hb (evolves_start (le_max_left _ _) hg.1)
  · have ha := he.ge.trans (cd_le hx n hn m (le_of_not_gt h))
    exact evolves_end (cd_range hx n hn).2.2 (evolves_start
      (max_le (ha.trans (le_max_right _ _)) (le_max_left _ _)) hg.2)

lemma Pulse.pgf (hx : CensusDates T k x) (hm : m ∈ Finset.Icc 1 k) (he : x m = a)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    {D : Counts σ} (hd : CountLike T M (fun _ => 1) E a 0 P t D) (o : σ) :
    jointPGF T o M E t k x (oneTest m d u) =
      pg u (D T o) / plain T M (fun _ => 1) E t T o := by
  obtain ⟨F,hF,hf⟩ := S.tree ht hage hd
  have H : Schedule T M E k x := ⟨S.hT,S.hM,S.hE,hx⟩
  rw [H.eval o ht hage (test_ok k m d S.hu) (S.empty hx hm he)
    (treeRule_mono (fun _ _ h => pieces_edge hx hm he h) t F hF),
    hf T ⟨max_le S.ha.2.le hage.le,le_rfl⟩]
  rfl

end SinglePulse


section Marginal

lemma marginal_of_powers {Ω : Type} (p : Ω → ℝ) (hp : Summable p)
    (g : Ω → ℕ) (q : ℕ → ℝ) (hq : Summable q)
    (he : ∀ u ∈ Ico (0 : ℝ) 1, HasSum (fun w => p w * u ^ g w) (pg u q)) (N : ℕ) :
    (∑' w, if g w ≤ N then p w else 0) = ∑ m ∈ Finset.range (N+1), q m := by
  let c := fun m => ∑' w : g ⁻¹' {m}, p w
  have hc : Summable c := (hp.hasSum.tsum_fiberwise g).summable
  have heq : ∀ m, c m - q m = 0 := by
    apply pow_series_zero (fun m => c m - q m) (hc.sub hq)
    intro u hu
    have hu' := (he u hu).tsum_fiberwise g
    have he' : HasSum (fun m => c m * u^m) (pg u q) := by
      convert hu' using 1
      ext m
      unfold c
      rw [← tsum_mul_right]
      exact tsum_congr fun w => by rw [show g w.val = m from w.property]
    simp only [sub_mul]
    rw [he'.summable.tsum_sub (power_sum hu hq).summable,he'.tsum_eq]
    exact sub_self _
  have H : ∀ m, HasSum (fun w => if g w = m then p w else 0) (q m) := by
    intro m
    rw [← sub_eq_zero.mp (heq m)]
    unfold c
    rw [tsum_subtype]
    convert (hp.indicator (g ⁻¹' {m})).hasSum using 1
    ext w
    simp [Set.indicator]
  have H' := hasSum_sum (s := Finset.range (N+1)) (f := fun m w => if g w = m then p w else 0)
    (fun m _ => H m)
  simpa only [Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff] using H'.tsum_eq


lemma test_mono {k : ℕ} (j : Fin k) (i : σ) (u : ℝ) (n : Fin k × σ → ℕ) :
    (∏ a : Fin k × σ,
      (oneTest (j.val+1) (fun l => if l = i then 1 else 0) u (a.1.val+1) a.2) ^ (n a)) =
      u ^ n (j,i) := by
  rw [Finset.prod_eq_single (j,i)]
  · simp [oneTest]
  · rintro ⟨m,l⟩ _ h
    by_cases hm : m = j
    · subst m
      have hl : l ≠ i := by rintro rfl; exact h rfl
      simp [oneTest,hl]
    · have hne : m.val ≠ j.val := fun e => hm (Fin.ext e)
      simp [oneTest,hne]
  · simp

end Marginal

/-- R. The marginals of the joint count law agree with the one-census raw count equations. -/
theorem joint_marginals {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t)
    (p : (Fin k × σ → ℕ) → ℝ) (hp : JointMass T o M E t k x p) :
    ∀ (j : Fin k) (i : σ) (N : ℕ),
      (∑' n : Fin k × σ → ℕ, if n (j, i) ≤ N then p n else 0) =
        atMost T o M E t (x (j.val + 1)) i N := by
  intro j i N
  let a := x (j.val+1)
  let d : σ → ℕ := fun l => if l = i then 1 else 0
  have hm : j.val+1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega,j.isLt⟩
  have ha' : a ∈ Ioo 0 T := scheduled_mem hx hm
  have hai : a ∈ Ico 0 T := ⟨ha'.1.le,ha'.2⟩
  let P := Classical.epsilon (CountEmpty T M E a d 0)
  let D := counted T M (fun _ => 1) E a d 0 t
  let B := plain T M (fun _ => 1) E t
  obtain ⟨P₀,hP₀,_⟩ := count_empty_exists hT M hM _ samp1 E (ext_se hE) a hai d 0 (mark0 T)
  have hP : CountEmpty T M E a d 0 P := Classical.epsilon_spec ⟨P₀,hP₀⟩
  obtain ⟨F,hF,_⟩ := sample_like_exists hT M hM _ samp1 E (ext_se hE) t ht hage
  obtain ⟨D₀,hD₀,hb,_,he⟩ := count_like_exists hT M hM _ samp1 E (ext_se hE) a hai d 0
    (mark0 T) P hP t ht hage F hF
  have hD : CountLike T M (fun _ => 1) E a 0 P t D := Classical.epsilon_spec ⟨D₀,hD₀⟩
  have hmem : T ∈ Icc (max a t.age) T := ⟨max_le ha'.2.le hage.le,le_rfl⟩
  have hs : Summable (D T o) := by rw [he _ hD T hmem]; exact (hb T hmem o).2.summable
  change _ = (∑ m ∈ Finset.range (N+1), D T o m) / B T o
  rw [Finset.sum_div]
  refine marginal_of_powers p hp.2.1.summable (fun n => n (j,i))
    (fun m => D T o m / B T o) (hs.div_const _) ?_ N
  intro u hu
  have S : Pulse T M E a u d P := ⟨hT,hM,hE,ha',hu,hP⟩
  have h := hp.2.2 _ (test_ok k (j.val+1) d hu)
  rw [S.pgf hx hm rfl ht hage hD o] at h
  have e : pg u (fun m => D T o m / B T o) = pg u (D T o) / B T o := by
    unfold pg
    simp only [div_mul_eq_mul_div,tsum_div_const]
  rw [e]
  simpa only [d,test_mono] using h

open scoped Classical

section Large

variable {T a u : ℝ} {M M' : Model σ} {E E' : ℝ → σ → ℝ}
variable {d : σ → ℕ} {P : Counts σ}

lemma pg_bounds {p : ℕ → ℝ} {A : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hn : ∀ n, 0 ≤ p n) (hs : HasSum p A) :
    0 ≤ pg u p ∧ pg u p ≤ A := by
  refine ⟨tsum_nonneg (fun n => mul_nonneg (hn n) (pow_nonneg hu.1 n)), ?_⟩
  exact hasSum_le (fun n => mul_le_of_le_one_right (hn n) (pow_le_one₀ hu.1 hu.2.le))
    (power_sum hu hs.summable) hs

lemma Pulse.bounds (S : Pulse T M E a u d P) (y : ℝ) (hy : y ∈ Icc a T) (i : σ) :
    0 ≤ aggregate u P y i ∧ aggregate u P y i ≤ E y i :=
  pg_bounds S.hu (S.pdata le_rfl i y hy).1 (S.pdata le_rfl i y hy).2

lemma Pulse.propagate (S : Pulse T M E a u d P) {s : ℝ} (hs : a ≤ s)
    {C H : ℝ} (hC : 0 ≤ C) {D : ℝ → σ → ℝ} (hd : Evolves T M (aggregate u P) s D)
    (h0 : ∀ i, H * D s i ≤ C * (E s i - aggregate u P s i)) :
    ∀ y ∈ Icc s T, ∀ i, H * D y i ≤ C * (E y i - aggregate u P y i) := by
  let V := aggregate u P
  let c := fun y i => M.lam y i + M.mu y i - 2*M.lam y i * V y i
  have sub := Icc_subset_Icc (S.ha.1.le.trans hs) (le_refl T)
  have sub' := Icc_subset_Icc hs (le_refl T)
  have hc : ∀ i, ContinuousOn (fun y => c y i) (Icc s T) := fun i =>
    (((S.hM.lam_cont i).add (S.hM.mu_cont i)).mono sub).sub
      ((continuousOn_const.mul ((S.hM.lam_cont i).mono sub)).mul ((S.ric.cont i).mono sub'))
  have h1 : LinF M.q c s T (fun y i => C * (E y i - V y i))
      (fun y i => C * M.lam y i * (E y i - V y i)^2) := by
    intro y hy i
    have hV := (S.ric y (sub' hy) i).mono sub'
    refine ((((S.hE.ode y (sub hy) i).mono sub).sub hV).const_mul C).congr_deriv ?_
    rw [sw_smul, switching_sub]
    unfold c V ricF
    ring
  have h2 : LinF M.q c s T (fun y i => H * D y i) (fun _ _ => 0) := by
    intro y hy i
    refine ((hd y hy i).const_mul H).congr_deriv ?_
    rw [sw_smul]
    unfold c V
    ring
  exact linF_cmp (fun y hy => S.hM.q_nonneg y (sub hy)) hc h1 h2
    (fun y hy i => mul_nonneg (mul_nonneg hC (S.hM.lam_pos y (sub hy) i).le) (sq_nonneg _)) h0

lemma uniform_tree_bound (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M' : Model σ} {E' a u d P}, Pulse T M' E' a u d P →
      AgreeRates T M E M' E' → ∀ {D}, CountLike T M' (fun _ => 1) E' a 0 P t D →
      ∀ y ∈ Icc (max a t.age) T, ∀ i, 0 ≤ aggregate u D y i ∧
        aggregate u D y i ≤ B * (1-E' y i) ∧ M'.lam y i * aggregate u D y i ≤ B := by
  let G := plain T M (fun _ => 1) E t
  have hG := like_seen hT.le hM hE t ht hage G (plain_data hT hM hE ht hage).1
  have hlin : Lin T (seenMat (seenSplit M E) (seenSwitch M E)) t.age
      (fun y i => G y i / (1-E y i)) := by cases t <;> exact hG.2
  obtain ⟨A,hA,ha⟩ := bdd_on _ hlin.cont
  obtain ⟨K,hK,hk⟩ := bdd_on (seenSplit M E) (seenSplit_cont hM hE)
  refine ⟨max A (K*A),hA.le.trans (le_max_left _ _),?_⟩
  intro M' E' a u d P S hr D hd y hy i
  obtain ⟨G',hg',hb⟩ := S.ddata ht hage hd
  have hG' := like_seen hT.le S.hM S.hE t ht hage G' (like_of_sample1 _ hg')
  have hy' : y ∈ Icc t.age T := ⟨(le_max_right _ _).trans hy.1,hy.2⟩
  have hy0 : y ∈ Icc 0 T := ⟨(Tree.age_nonneg _ ht).trans hy'.1,hy.2⟩
  have hN : ∀ x ∈ Icc 0 T, ∀ i j, seenMat (seenSplit M E) (seenSwitch M E) x i j =
      seenMat (seenSplit M' E') (seenSwitch M' E') x i j := by
    intro x hx i j
    apply gen_congr
    · intro l; exact congrArg Neg.neg (hr x hx l).1
    · exact fun l => (hr x hx l).2
  have he : G y i / (1-E y i) = G' y i / (1-E' y i) :=
    congrFun (seen_unique (fun x hx j => (hr x hx j).1) hN
      (seenMat_cont hT.le hM hE) t ht hage _ _ hG hG' y hy') i
  have hsurv := sub_pos.mpr (ext_bounds hT.le S.hM S.hE y hy0 i).2
  have h1 : G' y i ≤ A*(1-E' y i) :=
    (div_le_iff₀ hsurv).mp (he.symm.le.trans ((le_abs_self _).trans (ha y hy' i).le))
  have h2 := pg_bounds S.hu (hb y hy i).1 (hb y hy i).2
  have h3 := h2.2.trans h1
  refine ⟨h2.1,h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsurv.le),?_⟩
  calc
    _ ≤ M'.lam y i * (A*(1-E' y i)) := mul_le_mul_of_nonneg_left h3 (S.hM.lam_pos y hy0 i).le
    _ = seenSplit M' E' y i * A := by unfold seenSplit; ring
    _ ≤ K*A := mul_le_mul_of_nonneg_right
      ((hr y hy0 i).1.symm.le.trans ((le_abs_self _).trans (hk y hy0 i).le)) hA.le
    _ ≤ _ := le_max_right _ _


lemma pg_split {L R : ℕ → ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hl : Summable L) (hr : Summable R)
    {q : ℕ → ℝ} {c : ℝ} (h : ∀ n, q n = c * joinCounts L R n) :
    pg u q = (pg u L) * (c * pg u R) := by
  have hs := power_product (power_sum hu hl) (power_sum hu hr)
  calc
    _ = c * (pg u L * pg u R) := by
      rw [← hs.tsum_eq,← tsum_mul_left]
      exact tsum_congr (fun n => by rw [h,mul_assoc])
    _ = _ := by ring

lemma small_tree (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M' : Model σ} {E' a u d P}, Pulse T M' E' a u d P →
      AgreeRates T M E M' E' → ∀ {D}, CountLike T M' (fun _ => 1) E' a 0 P t D →
      ∀ {r}, r ∈ Icc a T → ∀ {H : ℝ}, 0 ≤ H →
      (∀ i, H*(1-E' r i) ≤ E' r i - aggregate u P r i) →
      ∀ y ∈ Icc (max r t.age) T, ∀ i,
        H * aggregate u D y i ≤ C * (E' y i - aggregate u P y i) := by
  induction t with
  | tip j =>
    obtain ⟨B,hB,hb⟩ := uniform_tree_bound hT hM hE ht hage
    refine ⟨B,hB,?_⟩
    intro M' E' a u d P S hr D hd r hm H hH h0
    have hle : (Tree.tip j).age ≤ r := S.ha.1.le.trans hm.1
    rw [max_eq_left hle]
    refine S.propagate hm.1 hB (evolves_start (max_le hm.1 hle) (S.evo ht hage hd)) ?_
    intro i
    have hh := (hb S hr hd r ⟨max_le hm.1 hle,hm.2⟩ i).2.1
    exact (mul_le_mul_of_nonneg_left hh hH).trans (by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (h0 i) hB)
  | node s l q ihl _ =>
    have hs : s < T := hage
    obtain ⟨A,hA,ha⟩ := uniform_tree_bound hT hM hE ht hage
    obtain ⟨B,hB,hb⟩ := uniform_tree_bound hT hM hE ht.2.2.2 (ht.2.1.trans hs)
    obtain ⟨C,hC,hc⟩ := ihl ht.2.2.1 (ht.1.trans hs)
    refine ⟨max A (C*B),hA.trans (le_max_left _ _),?_⟩
    intro M' E' a u d P S hr D hd r hm H hH h0
    refine S.propagate (hm.1.trans (le_max_left _ _)) (hA.trans (le_max_left _ _))
      (evolves_start (max_le_max hm.1 le_rfl) (S.evo ht hage hd)) ?_
    intro i
    change H * aggregate u D (max r s) i ≤ _ * (E' (max r s) i - aggregate u P (max r s) i)
    rcases le_or_gt s r with h | h
    · rw [max_eq_left h]
      have hh := (ha S hr hd r ⟨max_le hm.1 h,hm.2⟩ i).2.1
      refine (mul_le_mul_of_nonneg_left hh hH).trans ?_
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (h0 i) hA).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (S.bounds r hm i).2))
    rw [max_eq_right h.le]
    have hsa := hm.1.trans_lt h
    have hstart := hd.1
    rw [if_neg (not_le.mpr hsa)] at hstart
    obtain ⟨L,R,hL,hR,he⟩ := hstart
    have hls : s ∈ Icc (max a l.age) T := ⟨max_le hsa.le ht.1.le,hs.le⟩
    have hrs : s ∈ Icc (max a q.age) T := ⟨max_le hsa.le ht.2.1.le,hs.le⟩
    obtain ⟨_,_,hl⟩ := S.ddata ht.2.2.1 (ht.1.trans hs) hL
    obtain ⟨_,_,hq⟩ := S.ddata ht.2.2.2 (ht.2.1.trans hs) hR
    have e : aggregate u D s i = aggregate u L s i * (M'.lam s i * aggregate u R s i) :=
      pg_split S.hu (hl s hls i).2.summable (hq s hrs i).2.summable (he i)
    have hh := hc S hr hL hm hH h0 s ⟨max_le h.le ht.1.le,hs.le⟩ i
    have hpos := sub_nonneg.mpr (S.bounds s ⟨hsa.le,hs.le⟩ i).2
    have hR' := hb S hr hR s hrs i
    have hs0 : 0 ≤ s := S.ha.1.le.trans hsa.le
    rw [e,← mul_assoc]
    refine (mul_le_mul hh hR'.2.2
      (mul_nonneg (S.hM.lam_pos s ⟨hs0,hs.le⟩ i).le hR'.1) (mul_nonneg hC hpos)).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos


lemma overload_all {b : ℝ → σ → ℝ} {q : ℝ → σ → σ → ℝ} (S : Sys T b q)
    (ha : a ∈ Ioo 0 T) (j : σ) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ L : ℝ in atTop, ∃ r ∈ Icc a T, ∀ i, H ≤ flow T b q a (Pi.single j (L/2)) r i := by
  obtain ⟨A,hA,δ,hδ,hfall⟩ := slow_fall S H hH
  let η := min δ (T-a)
  have hη : 0 < η := lt_min hδ (sub_pos.mpr ha.2)
  have hr : a+η ≤ T := by unfold η; linarith [min_le_right δ (T-a)]
  have H' : ∀ i, ∀ᶠ L : ℝ in atTop, H ≤ flow T b q a (Pi.single j (L/2)) (a+η) i := by
    intro i
    obtain ⟨B,hB⟩ := overload S ha.1.le j i A hA η hη hr
    filter_upwards [eventually_ge_atTop (2*B),eventually_ge_atTop (0:ℝ)] with L hL h0
    have hL0 : 0 ≤ L/2 := by positivity
    obtain ⟨s,hs,hs'⟩ := hB (L/2) (by linarith) hL0
    exact hfall a _ ha.1.le (single_nonneg' S hL0 j) s (a+η) hs.1 hs.2 hr
      (by linarith [hs.1,show η ≤ δ from min_le_left _ _]) i hs'
  filter_upwards [eventually_all.mpr H'] with L hL
  exact ⟨a+η,⟨by linarith,hr⟩,hL⟩

lemma pulse_large (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    (ha : a ∈ Ioo 0 T) (j : σ) {H : ℝ} (hH : 0 < H) :
    ∀ᶠ L : ℝ in atTop, ∀ {M' : Model σ} {E' P},
      Pulse T M' E' a (1/2) (fun i => if i = j then 1 else 0) P →
      AgreeRates T M E M' E' → lossOdds E' a j = L →
      ∃ r ∈ Icc a T, ∀ i, H*(1-E' r i) ≤ E' r i - aggregate (1/2) P r i := by
  have B := sys_seen hT hM hE
  filter_upwards [overload_all B ha j hH,eventually_ge_atTop (0:ℝ)] with L hL h0
  intro M' E' P S hr he
  obtain ⟨r,hm,hbig⟩ := hL
  let y := fun t i => (E' t i - aggregate (1/2) P t i) / (1-E' t i)
  have hy : Forced (seenSplit M E) (seenSwitch M E) a T y 0 := by
    rw [forced_zero_iff]
    intro t ht i
    have sub := Icc_subset_Icc ha.1.le (le_refl T)
    have e := hr t (sub ht) i
    refine (dq_ode hT S.hM S.hE sub (Q := aggregate (1/2) P) S.ric t ht i).congr_deriv ?_
    have hsw : switching (seenSwitch M E t) (y t) i =
        switching (seenSwitch M' E' t) (y t) i := Finset.sum_congr rfl fun l hl => by
      rw [e.2 l (Finset.ne_of_mem_erase hl).symm]
    rw [e.1,hsw]
  have hy0 : y a = Pi.single j (L/2) := by
    funext i
    rw [Pi.single_apply]
    by_cases h : i = j
    · subst i
      simp [y,aggregate,pg,S.hp.1,ite_mul,← he,lossOdds]
      ring
    · simp [y,aggregate,pg,S.hp.1,h,ite_mul]
  have heq := flow_uniq B ha.1.le ha.2.le le_rfl
    (single_nonneg' B (show 0 ≤ L/2 by positivity) j) hy hy0 r hm
  refine ⟨r,hm,fun i => ?_⟩
  have hs := sub_pos.mpr (ext_bounds hT.le S.hM S.hE r ⟨ha.1.le.trans hm.1,hm.2⟩ i).2
  exact (le_div_iff₀ hs).mp ((hbig i).trans_eq (congrFun heq.symm i))


lemma large_one (hT : 0 < T) (o : σ) (hM : Valid T M) (hE : IsExtinction T M E)
    {t : LostLineages.Tree σ} (ht : t.Dated) (hage : t.age < T)
    (ha : a ∈ Ioo 0 T) (i : σ) (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∀ M' E', Valid T M' → IsExtinction T M' E' →
      SameLaw T o M E M' E' → lossOdds E' a i = L →
      atMost T o M' E' t a i N < δ := by
  obtain ⟨C,hC,hc⟩ := small_tree hT hM hE ht hage
  let B := plain T M (fun _ => 1) E t T o
  have hB : 0 < B := (plain_data hT hM hE ht hage).2 o
  let v : ℝ := 1/2
  have hv : 0 < v := by unfold v; norm_num
  let H := C / (v^N * (δ*B)) + 1
  have hH : 0 < H := by unfold H; positivity
  have hlt : C < H * (v^N * (δ*B)) :=
    (div_lt_iff₀ (by positivity)).mp (lt_add_one _)
  filter_upwards [pulse_large hT hM hE ha i hH] with L hL
  intro M' E' hM' hE' hS hw
  have hr : AgreeRates T M E M' E' :=
    ((same_law_iff hT o M M' hM hM' E E' hE hE').mp hS).2
  have eqB : plain T M' (fun _ => 1) E' t T o = B :=
    (hS.2 t ht hage _ _ (plain_data hT hM hE ht hage).1 (plain_data hT hM' hE' ht hage).1).symm
  let d : σ → ℕ := fun j => if j = i then 1 else 0
  let P := Classical.epsilon (CountEmpty T M' E' a d 0)
  let D := counted T M' (fun _ => 1) E' a d 0 t
  have hai : a ∈ Ico 0 T := ⟨ha.1.le,ha.2⟩
  obtain ⟨P₀,hP₀,_⟩ := count_empty_exists hT M' hM' _ samp1 E' (ext_se hE') a hai d 0 (mark0 T)
  have hp : CountEmpty T M' E' a d 0 P := Classical.epsilon_spec ⟨P₀,hP₀⟩
  have S : Pulse T M' E' a v d P := ⟨hT,hM',hE',ha,by unfold v; constructor <;> norm_num,hp⟩
  obtain ⟨F,hF,_⟩ := sample_like_exists hT M' hM' _ samp1 E' (ext_se hE') t ht hage
  obtain ⟨D₀,hD₀,_⟩ := count_like_exists hT M' hM' _ samp1 E' (ext_se hE') a hai d 0
    (mark0 T) P hp t ht hage F hF
  have hd : CountLike T M' (fun _ => 1) E' a 0 P t D := Classical.epsilon_spec ⟨D₀,hD₀⟩
  obtain ⟨r,hm,hbig⟩ := hL S hr hw
  have h1 := hc S hr hd hm hH.le hbig T ⟨max_le hm.2 hage.le,le_rfl⟩ o
  have h2 : H * aggregate v D T o ≤ C :=
    h1.trans (mul_le_of_le_one_right hC ((sub_le_self _ (S.bounds T ⟨ha.2.le,le_rfl⟩ o).1).trans
      (ext_bounds hT.le hM' hE' T ⟨hT.le,le_rfl⟩ o).2.le))
  obtain ⟨_,_,hb⟩ := S.ddata ht hage hd
  obtain ⟨hn,hs⟩ := hb T ⟨max_le ha.2.le hage.le,le_rfl⟩ o
  have h3 : v^N * (∑ n ∈ Finset.range (N+1), D T o n) ≤ aggregate v D T o := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum (g := fun n => D T o n * v^n) ?_).trans
      (sum_le_hasSum _ (fun n _ => mul_nonneg (hn n) (pow_nonneg hv.le n))
        (power_sum S.hu hs.summable))
    intro n hn'
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hv.le S.hu.2.le (Nat.le_of_lt_succ (Finset.mem_range.mp hn'))) (hn n)
  unfold atMost
  rw [eqB]
  exact (div_lt_iff₀ hB).mpr (lt_of_mul_lt_mul_left
    (h3.trans_lt (lt_of_mul_lt_mul_left (h2.trans_lt hlt) hH.le)) (pow_nonneg hv.le N))

end Large

/-- L. At or above the last-age cutoff one history makes the sum of all failure
probabilities arbitrarily small. The union bound works for every dependence structure. -/
theorem large_counts {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (k : ℕ) (hk : 0 < k) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t)
    (hc : cutoff T o M E (x k) ≤ lossOdds E T o)
    (N : ℕ → σ → ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      (∑ j ∈ Finset.Icc 1 k, ∑ i, atMost T o M' E' t (x j) i (N j i)) < ε ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (L : ℕ → σ → Ω → ℕ),
        (∀ j ∈ Finset.Icc 1 k, ∀ i, Measurable (L j i) ∧
          ν.real {ω | L j i ω ≤ N j i} = atMost T o M' E' t (x j) i (N j i)) →
        1 - ε < ν.real {ω | ∀ j ∈ Finset.Icc 1 k, ∀ i, N j i < L j i ω} := by
  let s := Finset.Icc 1 k
  have hne : s.Nonempty := ⟨k,Finset.mem_Icc.mpr ⟨hk,le_rfl⟩⟩
  haveI : Nonempty σ := ⟨o⟩
  let δ := ε / ((s.card : ℝ) * Fintype.card σ)
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hδ : 0 < δ := by unfold δ; positivity
  have H : ∀ᶠ L : ℝ in atTop, ∀ j ∈ s, ∀ i : σ, ∀ M' E',
      Valid T M' → IsExtinction T M' E' → SameLaw T o M E M' E' → lossOdds E' (x j) i = L →
      atMost T o M' E' t (x j) i (N j i) < δ :=
    (eventually_all_finset s).mpr fun j hj => eventually_all.mpr fun i =>
      large_one hT o hM hE ht hage (scheduled_mem ⟨hx0,hx,hxT⟩ hj) i (N j i) hδ
  obtain ⟨L,hL,hL0⟩ := (H.and (eventually_gt_atTop 0)).exists
  obtain ⟨M',E',hM',hE',hs,he⟩ := large_hist o M hM E hE k hk x hx0 hx hxT hc L hL0
  have hsum : (∑ j ∈ s, ∑ i, atMost T o M' E' t (x j) i (N j i)) < ε := by
    calc
      _ < ∑ _j ∈ s, ∑ _i : σ, δ := Finset.sum_lt_sum_of_nonempty hne fun j hj =>
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
          hL j hj i M' E' hM' hE' hs (he j hj i)
      _ = ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        exact mul_div_cancel₀ _ (by positivity : (s.card : ℝ) * Fintype.card σ ≠ 0)
  refine ⟨M',E',hM',hE',hs,hsum,?_⟩
  intro Ω _ ν _ Y hY
  have h := union_bound ν s Y N (fun j hj i => (hY j hj i).1)
  rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun i _ => (hY j hj i).2))] at h
  exact lt_of_lt_of_le (sub_lt_sub_left hsum 1) h

open scoped Classical

lemma simultaneous_bound {Ω ι : Type} (p : Ω → ℝ) (hn : ∀ n, 0 ≤ p n) (hp : HasSum p 1)
    (s : Finset ι) (bad : ι → Ω → Prop) (good : Ω → Prop) [∀ i, DecidablePred (bad i)] [DecidablePred good]
    (cover : ∀ n, ¬ good n → ∃ i ∈ s, bad i n) :
    1 ≤ (∑' n, if good n then p n else 0) + ∑ i ∈ s, ∑' n, if bad i n then p n else 0 := by
  have hs : ∀ (A : Ω → Prop) [DecidablePred A], Summable (fun n => if A n then p n else 0) := by
    intro A _
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hp.summable
    · split <;> simp [hn]
    · split <;> simp [hn]
  have H := hasSum_sum (s := s) (f := fun i n => if bad i n then p n else 0)
    (fun i _ => (hs (bad i)).hasSum)
  refine hasSum_le (fun n => ?_) hp ((hs good).hasSum.add H)
  have h : ∀ i ∈ s, 0 ≤ (if bad i n then p n else 0) := fun i _ => by split <;> simp [hn]
  split_ifs with hg
  · exact le_add_of_nonneg_right (Finset.sum_nonneg h)
  · obtain ⟨i,hi,hb⟩ := cover n hg
    rw [zero_add]
    exact (ite_eq_left hb).symm.le.trans (Finset.single_le_sum h hi)

/-- S. At and above the cutoff the actual joint law can give simultaneous strict
exceedance of every target with probability arbitrarily close to one. -/
theorem joint_large_counts {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (k : ℕ) (hk : 0 < k) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t)
    (hc : cutoff T o M E (x k) ≤ lossOdds E T o)
    (N : ℕ → σ → ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M' E' p, Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      JointMass T o M' E' t k x p ∧
      1 - ε < (∑' n : Fin k × σ → ℕ,
        if (∀ j : Fin k, ∀ i : σ, N (j.val + 1) i < n (j, i)) then p n else 0) := by
  obtain ⟨A,B,hA,hB,hs,hsmall,_⟩ := large_counts hT o M hM E hE t ht hage k hk x
    hx.1 hx.2.1 hx.2.2 ha hc N ε hε
  obtain ⟨p,hp,_⟩ := joint_mass_exists hT o A hA B hB t ht hage k x hx ha
  have hm := joint_marginals hT o A hA B hB t ht hage k x hx ha p hp
  refine ⟨A,B,p,hA,hB,hs,hp,?_⟩
  let count := fun (n : Fin k × σ → ℕ) (j : ℕ) (i : σ) =>
    if h : j-1 < k then n (⟨j-1,h⟩,i) else 0
  let bad := fun (a : ℕ × σ) (n : Fin k × σ → ℕ) => count n a.1 a.2 ≤ N a.1 a.2
  let good := fun (n : Fin k × σ → ℕ) => ∀ j : Fin k, ∀ i, N (j.val+1) i < n (j,i)
  let s := Finset.Icc 1 k ×ˢ (Finset.univ : Finset σ)
  have cover : ∀ n, ¬good n → ∃ a ∈ s, bad a n := by
    intro n h
    unfold good at h
    push Not at h
    obtain ⟨j,i,hji⟩ := h
    refine ⟨(j.val+1,i), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,j.isLt⟩,
      Finset.mem_univ i⟩,?_⟩
    simpa [bad,count,j.isLt] using hji
  have h := simultaneous_bound p hp.1 hp.2.1 s bad good cover
  have he : (∑ a ∈ s, ∑' n, if bad a n then p n else 0) =
      ∑ j ∈ Finset.Icc 1 k, ∑ i, atMost T o A B t (x j) i (N j i) := by
    unfold s
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
    cases j with
    | zero => omega
    | succ j =>
      have hjk : j < k := h2
      simpa [bad,count,hjk] using hm ⟨j,hjk⟩ i (N (j+1) i)
  rw [he] at h
  change 1 - ε < ∑' n, if good n then p n else 0
  linarith

/-- The schedule with one census at x. -/
def singleAge (x : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else x

/-- The mass at n of a Poisson distribution with nonnegative mean r. -/
def poissonMass (r : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-r) * r ^ n / (n.factorial : ℝ)



section Mixing
open Topology


abbrev MixCube (σ : Type) := σ → Icc (0 : ℝ) 1

def mixTest (v : σ → ℝ) (y : MixCube σ) : ℝ := ∏ i, (y i : ℝ) ^ v i

lemma mixTest_cont {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) : Continuous (mixTest v) :=
  continuous_finsetProd _ fun i _ =>
    (continuous_subtype_val.comp (continuous_apply i)).rpow_const (fun _ => Or.inr (hv i))

lemma mixTest_bounds {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (y : MixCube σ) :
    mixTest v y ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => Real.rpow_nonneg (y i).property.1 _,
    Finset.prod_le_one₀ (fun i _ => Real.rpow_nonneg (y i).property.1 _)
      (fun i _ => Real.rpow_le_one (y i).property.1 (y i).property.2 (hv i))⟩

def scaledCount (m : ℝ) (hm : 0 < m) (n : Fin 1 × σ → ℕ) (i : σ) : Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-(n (0,i) : ℝ) / m), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hm.le)⟩

lemma scaled_integral (m : ℝ) (hm : 0 < m) (p : (Fin 1 × σ → ℕ) → ℝ)
    (hn : ∀ n, 0 ≤ p n) (hp : HasSum p 1) :
    ∃ μ : ProbabilityMeasure (MixCube σ), ∀ v : σ → ℝ, (∀ i, 0 ≤ v i) →
      (∫ y, mixTest v y ∂(μ : Measure (MixCube σ))) =
        ∑' n, p n * ∏ i, Real.exp (-v i/m) ^ n (0,i) := by
  let q : PMF (Fin 1 × σ → ℕ) := ⟨fun n => ENNReal.ofReal (p n), by
    have h := ENNReal.summable.hasSum (f := fun n => ENNReal.ofReal (p n))
    rwa [← ENNReal.ofReal_tsum_of_nonneg hn hp.summable,hp.tsum_eq,ENNReal.ofReal_one] at h⟩
  have hsc : Measurable (scaledCount (σ := σ) m hm) := measurable_of_countable _
  refine ⟨⟨q.toMeasure.map (scaledCount m hm),by constructor; rw [Measure.map_apply hsc MeasurableSet.univ]; simp⟩,?_⟩
  intro v hv
  have hc := mixTest_cont hv
  change (∫ y, mixTest v y ∂q.toMeasure.map (scaledCount m hm)) = _
  rw [integral_map hsc.aemeasurable hc.aestronglyMeasurable,
    q.integral_eq_tsum (fun n => mixTest v (scaledCount m hm n)) ((integrable_map_measure hc.aestronglyMeasurable hsc.aemeasurable).mp
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))]
  apply tsum_congr
  intro n
  change (ENNReal.ofReal (p n)).toReal * mixTest v (scaledCount m hm n) = _
  rw [ENNReal.toReal_ofReal (hn n)]
  refine congrArg (p n * ·) (Finset.prod_congr rfl fun i _ => ?_)
  simp only [scaledCount,← Real.exp_mul,← Real.exp_nat_mul]
  congr 1
  ring

lemma compact_mixing (μ : ℕ → ProbabilityMeasure (MixCube σ)) :
    ∃ ν : Measure (MixCube σ), IsProbabilityMeasure ν ∧
      ∀ v : σ → ℝ, (∀ i, 0 ≤ v i) → ∀ r : ℝ,
        Tendsto (fun n => ∫ y, mixTest v y ∂(μ n : Measure (MixCube σ))) atTop (𝓝 r) →
        (∫ y, mixTest v y ∂ν) = r := by
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨ν,_,hν⟩ := isCompact_univ.ultrafilter_le_nhds (l.map μ) (by simp)
  have h : Tendsto μ (l : Filter ℕ) (𝓝 ν) := hν
  refine ⟨ν,ν.property,?_⟩
  intro v hv r hr
  exact tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
      (BoundedContinuousFunction.mkOfCompact ⟨mixTest v,mixTest_cont hv⟩))
    (hr.mono_left (Ultrafilter.of_le _))

def sizeM (n : ℕ) : ℝ := n + 1

lemma sizeM_pos (n : ℕ) : 0 < sizeM n := by unfold sizeM; positivity

lemma approx_exp (w z : ℝ) :
    Tendsto (fun n => sizeM n * (1 - Real.exp (-(w*(1-z))/sizeM n))) atTop (𝓝 (w*(1-z))) := by
  have ht : Tendsto sizeM atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n => (sizeM n)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_inf.mpr ⟨(tendsto_inv_atTop_zero.comp ht),
      tendsto_principal.mpr (Eventually.of_forall fun n => inv_ne_zero (sizeM_pos n).ne')⟩
  have hd : HasDerivAt (fun t : ℝ => 1-Real.exp (-(w*(1-z))*t)) (w*(1-z)) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-(w*(1-z)))).exp.const_sub 1)
  simpa only [Function.comp_def,inv_inv,zero_add,mul_zero,Real.exp_zero,sub_self,sub_zero,
    smul_eq_mul,div_eq_mul_inv] using hd.tendsto_slope_zero.comp hi

end Mixing


section OneAge
open Topology

variable {T x : ℝ} {M M' : Model σ} {E E' : ℝ → σ → ℝ} {o : σ} {t : LostLineages.Tree σ}

lemma single_dates (hx : x ∈ Ioo 0 T) : CensusDates T 1 (singleAge x) := by
  refine ⟨rfl,fun j hj => ?_,hx.2⟩
  rw [show j = 0 by omega]
  exact hx.1

lemma single_away (ha : Away x t) : ∀ j ∈ Finset.Icc 1 1, Away (singleAge x j) t := by
  intro j hj; simp at hj; subst j; exact ha

lemma survival_rates (hT : 0 < T) (hM : Valid T M) (hM' : Valid T M')
    (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (hs : SameGivenSurvival T o M E M' E') : AgreeRates T M E M' E' := by
  obtain ⟨_,_,h⟩ := fd_exists hT hM hE
  obtain ⟨_,_,h'⟩ := fd_exists hT hM' hE'
  exact recover hT h h' (rigid hT h h' (tree_data' hT hM hM' hE hE' hs h h'))

lemma first_zero (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    (hx : x ∈ Ioo 0 T) {z : σ → ℝ} {d : ℕ → ℝ → σ → ℝ}
    (hd : CensusJumps T M E 1 (singleAge x) (fun _ => z) d) : d 0 x = 0 := by
  have S := sys_seen hT hM hE
  have hz : ∀ i : σ, 0 ≤ (0 : σ → ℝ) i := fun _ => le_rfl
  have hf : Forced (seenSplit M E) (seenSwitch M E) 0 x (d 0) 0 :=
    forced_zero_iff.mpr (hd.2.2 0 (by decide)).2
  exact (flow_uniq S le_rfl hT.le hx.2.le hz hf hd.1 x ⟨hx.1.le,le_rfl⟩).trans
    (flow_zero S le_rfl hT.le x ⟨hx.1.le,hx.2.le⟩)

lemma single_transfer (hT : 0 < T) (hM : Valid T M) (hM' : Valid T M')
    (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (hs : SameGivenSurvival T o M E M' E')
    (ht : t.Dated) (hage : t.age < T) (hx : x ∈ Ioo 0 T) (ha : Away x t)
    {z z' : σ → ℝ} (hz : inCube z) (hz' : inCube z')
    (heq : ∀ i, lossOdds E x i * (1-z i) = lossOdds E' x i * (1-z' i)) :
    jointPGF T o M E t 1 (singleAge x) (fun _ => z) =
    jointPGF T o M' E' t 1 (singleAge x) (fun _ => z') := by
  have H := single_dates hx
  have h := survival_rates hT hM hM' hE hE' hs
  obtain ⟨P,hP,_⟩ := weighted_empty_exists hT M hM E hE _ _ H (fun _ => z) (fun _ _ => hz)
  obtain ⟨Q,hQ,_⟩ := weighted_empty_exists hT M' hM' E' hE' _ _ H (fun _ => z') (fun _ _ => hz')
  obtain ⟨d,F,hd,_,_,hf,_,he,_⟩ := census_paths hT o M hM E hE t ht hage _ _ H
    (single_away ha) (fun _ => z) (fun _ _ => hz) P hP
  obtain ⟨d',G,_,_,hu,_,hg,he',_⟩ := census_paths hT o M' hM' E' hE' t ht hage _ _ H
    (single_away ha) (fun _ => z') (fun _ _ => hz') Q hQ
  have hj : CensusJumps T M' E' 1 (singleAge x) (fun _ => z') d := by
    refine ⟨hd.1,?_,?_⟩
    · intro j hji i
      rw [show j = 0 by omega,hd.2.1 0 (by decide)]
      change (1-z i) * lossOdds E x i + z i * d 0 x i =
        (1-z' i) * lossOdds E' x i + z' i * d 0 x i
      rw [first_zero hT hM hE hx hd,Pi.zero_apply,mul_zero,mul_zero,mul_comm,heq,mul_comm]
    · intro j hj
      refine ⟨rfl,?_⟩
      intro y hy i
      obtain ⟨h0,_,hb⟩ := cd_range H j hj
      have e := h y (Icc_subset_Icc h0 hb hy) i
      refine ((hd.2.2 j hj).2 y hy i).congr_deriv ?_
      rw [e.1]
      unfold switching
      rw [Finset.sum_congr rfl (fun l hl => congrArg (fun r => r * (d j y l - d j y i))
        (e.2 l (Finset.ne_of_mem_erase hl).symm))]
  have hFG := hg F (tree_move H h (hu _ hj) ht hage hf) T ⟨hage.le,le_rfl⟩
  rw [he,he',hFG,hs t ht hage _ _ (plain_data hT hM hE ht hage).1
    (plain_data hT hM' hE' ht hage).1]


lemma single_sum {p : (Fin 1 × σ → ℕ) → ℝ} (hp : JointMass T o M E t 1 (singleAge x) p)
    {z : σ → ℝ} (hz : inCube z) :
    HasSum (fun n => p n * ∏ i, z i ^ n (0,i))
      (jointPGF T o M E t 1 (singleAge x) (fun _ => z)) := by
  simpa only [Fintype.prod_prod_type,Fintype.prod_unique,Fin.default_eq_zero] using
    hp.2.2 (fun _ => z) (fun _ _ => hz)

lemma single_cont {p : (Fin 1 × σ → ℕ) → ℝ} (hp : JointMass T o M E t 1 (singleAge x) p)
    {z : σ → ℝ} (hz : inCube z) {f : ℕ → σ → ℝ} (hf : ∀ n, inCube (f n))
    (hl : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (z i))) :
    Tendsto (fun n => jointPGF T o M E t 1 (singleAge x) (fun _ => f n)) atTop
      (𝓝 (jointPGF T o M E t 1 (singleAge x) (fun _ => z))) := by
  simp_rw [← (single_sum hp hz).tsum_eq]
  have h := tendsto_tsum_of_dominated_convergence
    (f := fun m n => p n * ∏ i, f m i ^ n (0,i)) (g := fun n => p n * ∏ i, z i ^ n (0,i))
    hp.2.1.summable (fun n => tendsto_const_nhds.mul
      (tendsto_finsetProd _ fun i _ => (hl i).pow _)) (by
        filter_upwards with m n
        have hnn : ∀ i ∈ (Finset.univ : Finset σ), 0 ≤ f m i ^ n (0,i) :=
          fun i _ => pow_nonneg (hf m i).1 _
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp.1 n) (Finset.prod_nonneg hnn))]
        exact mul_le_of_le_one_right (hp.1 n) (Finset.prod_le_one₀ hnn
          (fun i _ => pow_le_one₀ (hf m i).1 (hf m i).2)))
  exact h.congr' (Eventually.of_forall fun n => (single_sum hp (hf n)).tsum_eq)

lemma adjust_weight {w z : ℝ} (hw : 0 ≤ w) (hz : z ∈ Icc (0 : ℝ) 1) :
    ∃ f : ℕ → ℝ, (∀ n, f n ∈ Icc (0 : ℝ) 1) ∧ Tendsto f atTop (𝓝 z) ∧
      ∀ n, w * (1-f n) = sizeM n * (1-Real.exp (-(w*(1-z))/sizeM n)) := by
  rcases hw.eq_or_lt with rfl | h
  · exact ⟨fun _ => z, fun _ => hz,tendsto_const_nhds,fun n => by simp⟩
  let g := fun n => sizeM n * (1-Real.exp (-(w*(1-z))/sizeM n))
  refine ⟨fun n => 1-g n/w, ?_, ?_, ?_⟩
  · intro n
    have hm := sizeM_pos n
    have h1 := mul_nonneg hw (sub_nonneg.mpr hz.2)
    have hg0 : 0 ≤ g n := mul_nonneg hm.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h1) hm.le)))
    refine ⟨sub_nonneg.mpr ((div_le_iff₀ h).mpr ?_),sub_le_self _ (div_nonneg hg0 hw)⟩
    unfold g
    have ht := Real.add_one_le_exp (-(w*(1-z))/sizeM n)
    have := (div_le_iff₀ hm).mp (show -(w*(1-z))/sizeM n ≤
      Real.exp (-(w*(1-z))/sizeM n) - 1 by linarith)
    nlinarith [mul_nonneg hw hz.1]
  · have h' : Tendsto g atTop (𝓝 (w*(1-z))) := approx_exp w z
    have e : 1-w*(1-z)/w = z := by field_simp; ring
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (h'.div_const w)
    rw [e] at ht
    exact ht
  · intro n
    change w * (1-(1-g n/w)) = g n
    field_simp
    ring


lemma odds_nn (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E) (hx : x ∈ Ioo 0 T)
    (i : σ) : 0 ≤ lossOdds E x i :=
  have h := ext_bounds hT.le hM hE x (Ioo_subset_Icc_self hx) i
  div_nonneg h.1 (sub_nonneg.mpr h.2.le)

def MixIdentity (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (t : LostLineages.Tree σ)
    (x : ℝ) (ν : Measure (MixCube σ)) : Prop :=
  ∀ M' E', Valid T M' → IsExtinction T M' E' → SameGivenSurvival T o M E M' E' →
    ∀ z, inCube z → jointPGF T o M' E' t 1 (singleAge x) (fun _ => z) =
      ∫ y, mixTest (fun i => lossOdds E' x i * (1-z i)) y ∂ν

lemma mix_identity (hT : 0 < T) (o : σ) (hM : Valid T M) (hE : IsExtinction T M E)
    (ht : t.Dated) (hage : t.age < T) (hx : x ∈ Ioo 0 T) (ha : Away x t) :
    ∃ ν, IsProbabilityMeasure ν ∧ MixIdentity T o M E t x ν := by
  choose A B hv he hs hw using fun n =>
    unknown_survival o M hM E hE hx (fun _ => sizeM n) (fun _ => sizeM_pos n)
  choose p hp using fun n => (joint_mass_exists hT o (A n) (hv n) (B n) (he n) t ht hage
    1 (singleAge x) (single_dates hx) (single_away ha)).exists
  choose μ hμ using fun n => scaled_integral _ (sizeM_pos n) (p n) (hp n).1 (hp n).2.1
  obtain ⟨ν,hν,H⟩ := compact_mixing μ
  refine ⟨ν,hν,?_⟩
  intro M' E' hM' hE' hS z hz
  have hs' : ∀ n, SameGivenSurvival T o M' E' (A n) (B n) := by
    intro n w ht' ha' F G hF hG
    obtain ⟨D,hD,_⟩ := likelihood_exists hT M hM E hE w ht' ha'
    exact (hS w ht' ha' D F hD hF).symm.trans (hs n w ht' ha' D G hD hG)
  let v := fun i => lossOdds E' x i * (1-z i)
  have hv0 : ∀ i, 0 ≤ v i := fun i =>
    mul_nonneg (odds_nn hT hM' hE' hx i) (sub_nonneg.mpr (hz i).2)
  symm
  apply H v hv0
  choose f hf htend heq using fun i => adjust_weight (odds_nn hT hM' hE' hx i) (hz i)
  obtain ⟨q,hq,_⟩ := joint_mass_exists hT o M' hM' E' hE' t ht hage
    1 (singleAge x) (single_dates hx) (single_away ha)
  refine (single_cont hq hz (f := fun n i => f i n) (fun n i => hf i n) htend).congr'
    (Eventually.of_forall fun n => ?_)
  have hg : inCube (fun i => Real.exp (-v i/sizeM n)) := fun i =>
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv0 i)) (sizeM_pos n).le)⟩
  beta_reduce; rw [hμ n v hv0,(single_sum (hp n) hg).tsum_eq]
  exact single_transfer hT hM' (hv n) hE' (he n) (hs' n) ht hage hx ha (fun i => hf i n) hg
    (fun i => by rw [hw n i]; exact heq i n)

end OneAge





set_option linter.unusedSectionVars false
section Boundary
open Topology

variable {T a : ℝ} {M : Model σ} {E : ℝ → σ → ℝ} {o : σ} {t : LostLineages.Tree σ}
variable {ν : Measure (MixCube σ)} [IsProbabilityMeasure ν]

lemma normalized_gap {u β : ℝ} {d : σ → ℕ} {P : Counts σ} (S : Pulse T M E a u d P)
    (hβ : 0 < β) (hb : ∀ r ∈ Icc 0 T, ∀ i, β ≤ seenSplit M E r i) (o : σ) :
    (E T o - aggregate u P T o)/(1-E T o) ≤ 1/(Real.exp (β*(T-a))-1) := by
  let y := fun r i => (E r i - aggregate u P r i)/(1-E r i)
  have H := sys_seen S.hT S.hM S.hE
  have hy : Forced (seenSplit M E) (seenSwitch M E) a T y 0 :=
    forced_zero_iff.mpr (dq_ode S.hT S.hM S.hE (Icc_subset_Icc S.ha.1.le le_rfl)
      (Q := aggregate u P) S.ric)
  have h0 : ∀ i, 0 ≤ y a i := fun i =>
    div_nonneg (sub_nonneg.mpr (S.bounds a ⟨le_rfl,S.ha.2.le⟩ i).2)
      (sub_nonneg.mpr (ext_bounds S.hT.le S.hM S.hE a (Ioo_subset_Icc_self S.ha) i).2.le)
  have he := flow_uniq H S.ha.1.le S.ha.2.le le_rfl h0 hy rfl T ⟨S.ha.2.le,le_rfl⟩
  exact (congrFun he o).le.trans (flow_bound H hβ hb S.ha.1.le S.ha.2.le h0 ⟨S.ha.2,le_rfl⟩ o)

lemma tiny_test (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    (ht : t.Dated) (hage : t.age < T) (ha : a ∈ Ioo 0 T) (haway : Away a t)
    (hν : MixIdentity T o M E t a ν) (i : σ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : σ → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j, j ≠ i → w j = 0) ∧
      (∫ y, mixTest w y ∂ν) < δ := by
  obtain ⟨C,hC,hc⟩ := small_tree hT hM hE ht hage
  obtain ⟨β,hβ,hb⟩ := exists_beta (sys_seen hT hM hE) o
  let B := plain T M (fun _ => 1) E t T o / (1-E T o)
  have hB : 0 < B := div_pos ((plain_data hT hM hE ht hage).2 o)
    (sub_pos.mpr (ext_bounds hT.le hM hE T ⟨hT.le,le_rfl⟩ o).2)
  let K := 1/(Real.exp (β*(T-a))-1)
  have hK : 0 < K := one_div_pos.mpr (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos hβ (sub_pos.mpr ha.2))))
  let H := C*K/(δ*B)+1
  have hH : 0 < H := by unfold H; positivity
  have hlt : C*K < H*(δ*B) := (div_lt_iff₀ (by positivity)).mp (lt_add_one _)
  obtain ⟨L,hL,hL0⟩ := ((pulse_large hT hM hE ha i hH).and (eventually_gt_atTop 0)).exists
  obtain ⟨M',E',hM',hE',hs,hw⟩ := unknown_survival o M hM E hE ha (fun _ => L) (fun _ => hL0)
  have hr := survival_rates hT hM hM' hE hE' hs
  let v : ℝ := 1/2
  let d : σ → ℕ := fun j => if j = i then 1 else 0
  let P := Classical.epsilon (CountEmpty T M' E' a d 0)
  let D := counted T M' (fun _ => 1) E' a d 0 t
  have hai : a ∈ Ico 0 T := ⟨ha.1.le,ha.2⟩
  obtain ⟨P₀,hP₀,_⟩ := count_empty_exists hT M' hM' _ samp1 E' (ext_se hE') a hai d 0 (mark0 T)
  have hp : CountEmpty T M' E' a d 0 P := Classical.epsilon_spec ⟨P₀,hP₀⟩
  have S : Pulse T M' E' a v d P := ⟨hT,hM',hE',ha,by unfold v; constructor <;> norm_num,hp⟩
  obtain ⟨F,hF,_⟩ := sample_like_exists hT M' hM' _ samp1 E' (ext_se hE') t ht hage
  obtain ⟨D₀,hD₀,_⟩ := count_like_exists hT M' hM' _ samp1 E' (ext_se hE') a hai d 0
    (mark0 T) P hp t ht hage F hF
  have hd : CountLike T M' (fun _ => 1) E' a 0 P t D := Classical.epsilon_spec ⟨D₀,hD₀⟩
  obtain ⟨r,hm,hbig⟩ := hL S hr (hw i)
  have h1 := hc S hr hd hm hH.le hbig T ⟨max_le hm.2 hage.le,le_rfl⟩ o
  have h2 := normalized_gap S hβ (fun r h j => (hb r h j).trans_eq (hr r h j).1) o
  have hsurv := sub_pos.mpr (ext_bounds hT.le hM' hE' T ⟨hT.le,le_rfl⟩ o).2
  have h3 : H * (aggregate v D T o / (1-E' T o)) ≤ C*K := by
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right h1 hsurv.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h2 hC
  let z := fun j => v ^ d j
  have hz : inCube z := fun j => ⟨pow_nonneg S.hu.1 _,pow_le_one₀ S.hu.1 S.hu.2.le⟩
  refine ⟨fun j => lossOdds E' a j * (1-z j),fun j => mul_nonneg (odds_nn hT hM' hE' ha j)
    (sub_nonneg.mpr (hz j).2),fun j hj => by simp [z,d,hj],?_⟩
  rw [← hν M' E' hM' hE' hs z hz]
  obtain ⟨p,hp',_⟩ := joint_mass_exists hT o M' hM' E' hE' t ht hage 1 (singleAge a)
    (single_dates ha) (single_away haway)
  have e : jointPGF T o M' E' t 1 (singleAge a) (fun _ => z) =
      jointPGF T o M' E' t 1 (singleAge a) (oneTest 1 d v) := by
    have H' := hp'.2.2 _ (test_ok 1 1 d S.hu)
    simp only [Fintype.prod_prod_type,Fintype.prod_unique,Fin.default_eq_zero,oneTest,
      zero_add,ite_true] at H'
    exact (single_sum hp' hz).unique H'
  rw [e,S.pgf (single_dates ha) (Finset.mem_Icc.mpr ⟨le_rfl,le_rfl⟩) rfl ht hage hd o]
  have heq : B = plain T M' (fun _ => 1) E' t T o / (1-E' T o) :=
    hs t ht hage _ _ (plain_data hT hM hE ht hage).1 (plain_data hT hM' hE' ht hage).1
  have hh := (div_lt_iff₀ hB).mpr (lt_of_mul_lt_mul_left (h3.trans_lt hlt) hH.le)
  rw [heq,div_div_div_cancel_right₀ hsurv.ne'] at hh
  exact hh


lemma boundary_null (i : σ) (c : ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ f : MixCube σ → ℝ, Continuous f ∧ (∀ y, 0 ≤ f y) ∧
      (∀ y, (y i : ℝ) = c → 1 ≤ f y) ∧ (∫ y, f y ∂ν) < δ) :
    ∀ᵐ y ∂ν, (y i : ℝ) ≠ c := by
  let s := {y : MixCube σ | (y i : ℝ) = c}
  have hs : MeasurableSet s := measurableSet_eq_fun (by fun_prop) measurable_const
  let f := s.indicator (fun _ => (1 : ℝ))
  have hf : Integrable f ν := (integrable_const _).indicator hs
  have hp : 0 ≤ f := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have e : (∫ y, f y ∂ν) = 0 := by
    refine le_antisymm (le_of_not_gt ?_) (integral_nonneg hp)
    intro hpos
    obtain ⟨g,hg,h0,h1,h2⟩ := h _ hpos
    refine h2.not_ge (integral_mono hf
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_)
    intro y
    by_cases hy : y ∈ s
    · exact (Set.indicator_of_mem hy _).le.trans (h1 y hy)
    · exact (Set.indicator_of_notMem hy _).le.trans (h0 y)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hf).mp e] with y hy
  intro he
  have hm : y ∈ s := he
  simp [f,hm] at hy

lemma interior_mix (hT : 0 < T) (hM : Valid T M) (hE : IsExtinction T M E)
    (ht : t.Dated) (hage : t.age < T) (ha : a ∈ Ioo 0 T) (haway : Away a t)
    (hν : MixIdentity T o M E t a ν) :
    ∀ᵐ y ∂ν, ∀ i, (y i : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨A,B,hA,hB,hs,hw⟩ :=
    unknown_survival o M hM E hE ha (fun _ => 1) (fun _ => zero_lt_one)
  obtain ⟨p,hp,_⟩ := joint_mass_exists hT o A hA B hB t ht hage 1 (singleAge a)
    (single_dates ha) (single_away haway)
  let z := fun n (_ : σ) => 1-(sizeM n)⁻¹
  have hz : ∀ n, inCube (z n) := fun n i =>
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by unfold sizeM; simp)),
      sub_le_self _ (inv_nonneg.mpr (sizeM_pos n).le)⟩
  have htend : Tendsto sizeM atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hl : ∀ i, Tendsto (fun n => z n i) atTop (𝓝 1) := fun i => by
    simpa [z,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_inv_atTop_zero.comp htend)
  have h1 : inCube (fun _ : σ => (1:ℝ)) := fun _ => ⟨zero_le_one,le_rfl⟩
  have hpg : jointPGF T o A B t 1 (singleAge a) (fun _ _ => 1) = 1 := by
    rw [← (single_sum hp h1).tsum_eq]
    simpa using hp.2.1.tsum_eq
  have hlim := single_cont hp h1 hz hl
  rw [hpg] at hlim
  refine ae_all_iff.mpr fun i => ?_
  have hzero : ∀ᵐ y ∂ν, (y i : ℝ) ≠ 0 := by
    refine boundary_null i 0 (fun δ hδ => ?_)
    obtain ⟨n,hn⟩ := (hlim.eventually (lt_mem_nhds (show 1-δ < 1 by linarith))).exists
    let w := fun j => lossOdds B a j * (1-z n j)
    have hw' : ∀ j, 0 < w j := by
      intro j; unfold w z; rw [hw,one_mul,sub_sub_cancel]; exact inv_pos.mpr (sizeM_pos n)
    have hc := mixTest_cont (fun j => (hw' j).le)
    refine ⟨fun y => 1-mixTest w y,continuous_const.sub hc,
      fun y => sub_nonneg.mpr (mixTest_bounds (fun j => (hw' j).le) y).2,?_,?_⟩
    · intro y hy
      have h0 : mixTest w y = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [hy,Real.zero_rpow (hw' i).ne'])
      beta_reduce; rw [h0,sub_zero]
    · change 1-δ < jointPGF T o A B t 1 (singleAge a) (fun _ => z n) at hn
      rw [hν A B hA hB hs _ (hz n)] at hn
      rw [integral_sub (integrable_const _)
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),integral_const,
        probReal_univ,one_smul]
      unfold w; linarith
  have hone : ∀ᵐ y ∂ν, (y i : ℝ) ≠ 1 := by
    refine boundary_null i 1 (fun δ hδ => ?_)
    obtain ⟨w,hw0,hw',h⟩ := tiny_test hT hM hE ht hage ha haway hν i hδ
    refine ⟨mixTest w,mixTest_cont hw0,fun y => (mixTest_bounds hw0 y).1,?_,h⟩
    intro y hy
    apply le_of_eq
    symm
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = i
    · subst j; rw [hy,Real.one_rpow]
    · rw [hw' j hj,Real.rpow_zero]
  filter_upwards [hzero,hone] with y hy hy'
  exact ⟨lt_of_le_of_ne (y i).property.1 hy.symm,lt_of_le_of_ne (y i).property.2 hy'⟩


lemma positive_mix (hT : 0 < T) (o : σ) (hM : Valid T M) (hE : IsExtinction T M E)
    (ht : t.Dated) (hage : t.age < T) (ha : a ∈ Ioo 0 T) (haway : Away a t) :
    ∃ μ : Measure (σ → ℝ), IsProbabilityMeasure μ ∧ (∀ᵐ l ∂μ, ∀ i, 0 < l i) ∧
      ∀ M' E', Valid T M' → IsExtinction T M' E' → SameGivenSurvival T o M E M' E' →
        ∀ z, inCube z → jointPGF T o M' E' t 1 (singleAge a) (fun _ => z) =
          ∫ l, ∏ i, Real.exp (lossOdds E' a i * l i * (z i - 1)) ∂μ := by
  obtain ⟨κ,hκ,H⟩ := mix_identity hT o hM hE ht hage ha haway
  have hint := interior_mix hT hM hE ht hage ha haway H
  let f := fun (y : MixCube σ) i => -Real.log (y i)
  have hf : Measurable f := by unfold f; fun_prop
  refine ⟨κ.map f,⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩,?_,?_⟩
  · rw [ae_map_iff hf.aemeasurable (by
      simp only [setOf_forall]; exact MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const (measurable_pi_apply _))]
    filter_upwards [hint] with y hy i
    exact neg_pos.mpr (Real.log_neg (hy i).1 (hy i).2)
  · intro M' E' hM' hE' hs z hz
    rw [H M' E' hM' hE' hs z hz,integral_map hf.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae ?_
    filter_upwards [hint] with y hy
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_def_of_pos (hy i).1]
    unfold f
    congr 1
    ring

end Boundary



section Poisson


set_option maxHeartbeats 1800000 in
lemma product_fin_sum : ∀ (m : ℕ) (p : Fin m → ℕ → ℝ) (q : Fin m → ℝ),
    (∀ i n, 0 ≤ p i n) → (∀ i, HasSum (p i) (q i)) →
    HasSum (fun n : Fin m → ℕ => ∏ i, p i (n i)) (∏ i, q i) := by
  intro m
  induction m with
  | zero =>
    intro p q _ _
    simpa using hasSum_fintype (fun n : Fin 0 → ℕ => ∏ i, p i (n i))
  | succ m ih =>
    intro p q hn hs
    let e := Fin.consEquiv (fun _ : Fin (m+1) => ℕ)
    have h := ih (fun i => p i.succ) (fun i => q i.succ) (fun i => hn _) (fun i => hs _)
    have h' := (hs 0).mul h ((hs 0).summable.mul_of_nonneg h.summable
      (hn 0) (fun n => Finset.prod_nonneg fun _ _ => hn _ _))
    apply e.hasSum_iff.mp
    simpa only [Fin.prod_univ_succ,e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,
      Fin.cons_succ,Function.comp_def] using h'

lemma product_sum (p : σ → ℕ → ℝ) (q : σ → ℝ)
    (hn : ∀ i n, 0 ≤ p i n) (hs : ∀ i, HasSum (p i) (q i)) :
    HasSum (fun n : σ → ℕ => ∏ i, p i (n i)) (∏ i, q i) := by
  let e := (Fintype.equivFin σ).symm
  let E : (Fin (Fintype.card σ) → ℕ) ≃ (σ → ℕ) :=
    { toFun := fun n i => n (e.symm i), invFun := fun n j => n (e j),
      left_inv := fun n => by ext i; simp, right_inv := fun n => by ext i; simp }
  apply E.hasSum_iff.mp
  rw [← e.prod_comp q]
  convert product_fin_sum _ (fun j => p (e j)) (fun j => q (e j))
    (fun j => hn _) (fun j => hs _) using 1
  ext n
  change (∏ i, p i (n (e.symm i))) = _
  rw [← e.prod_comp (fun i => p i (n (e.symm i)))]
  simp

lemma poisson_series (r z : ℝ) :
    HasSum (fun n => poissonMass r n * z^n) (Real.exp (r*(z-1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (r*z)).mul_left (Real.exp (-r))
  rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,show -r+r*z = r*(z-1) by ring] at h
  convert h using 1
  ext n
  rw [poissonMass,mul_pow]
  ring

def poi (v : σ → ℝ) (n : Fin 1 × σ → ℕ) := ∏ i, poissonMass (v i) (n (0,i))

lemma poi_nonneg {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (n : Fin 1 × σ → ℕ) :
    0 ≤ poi v n := Finset.prod_nonneg fun i _ => by
  unfold poissonMass
  have := hv i
  positivity

lemma poi_hasSum {v z : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (hz : inCube z) :
    HasSum (fun n : Fin 1 × σ → ℕ => poi v n * ∏ i, z i ^ n (0,i))
      (∏ i, Real.exp (v i*(z i-1))) := by
  let e : (σ → ℕ) ≃ (Fin 1 × σ → ℕ) :=
    { toFun := fun n j => n j.2, invFun := fun n i => n (0,i),
      left_inv := fun _ => rfl, right_inv := fun n => by
        funext ⟨j,i⟩; rw [Subsingleton.elim j (0 : Fin 1)] }
  apply e.hasSum_iff.mp
  simp only [poi,← Finset.prod_mul_distrib,Function.comp_def,e,Equiv.coe_fn_mk]
  apply product_sum (fun i n => poissonMass (v i) n * z i ^ n) _ _ (fun i => poisson_series _ _)
  intro i n
  unfold poissonMass
  have := hv i
  have := (hz i).1
  positivity

lemma poi_total {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) : HasSum (poi v) 1 := by
  simpa using poi_hasSum (z := fun _ => 1) hv (fun _ => ⟨zero_le_one,le_rfl⟩)

lemma integrate_coeff {X I : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    [Countable I] (b : I → X → ℝ) (c : I → ℝ) (g : X → ℝ)
    (hm : ∀ n, Measurable (b n)) (hc : ∀ n, c n ∈ Icc (0 : ℝ) 1)
    (hn : ∀ᵐ x ∂μ, ∀ n, 0 ≤ b n x)
    (hs : ∀ᵐ x ∂μ, HasSum (fun n => b n x) 1)
    (hg : ∀ᵐ x ∂μ, HasSum (fun n => b n x * c n) (g x)) :
    HasSum (fun n => (∫ x, b n x ∂μ) * c n) (∫ x, g x ∂μ) := by
  have hb : Integrable (fun x => ∑' n, b n x) μ :=
    (integrable_const (1:ℝ)).congr (hs.mono fun x hx => hx.tsum_eq.symm)
  have hle : ∀ n, ∀ᵐ x ∂μ, ‖b n x * c n‖ ≤ b n x := by
    intro n
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hx n) (hc n).1)]
    exact mul_le_of_le_one_right (hx n) (hc n).2
  have H := hasSum_integral_of_dominated_convergence (F := fun n x => b n x * c n)
    (f := g) b (fun n => ((hm n).mul measurable_const).aestronglyMeasurable)
    hle (hs.mono fun _ hl => hl.summable) hb hg
  simpa only [integral_mul_const] using H

set_option maxHeartbeats 500000 in
lemma poi_integral {w z : σ → ℝ} (hw : ∀ i, 0 ≤ w i) (hz : inCube z)
    {μ : Measure (σ → ℝ)} [IsProbabilityMeasure μ] (hμ : ∀ᵐ l ∂μ, ∀ i, 0 < l i) :
    HasSum (fun n : Fin 1 × σ → ℕ => (∫ l, poi (fun i => w i * l i) n ∂μ) * ∏ i, z i ^ n (0,i))
      (∫ l, ∏ i, Real.exp (w i * l i * (z i - 1)) ∂μ) := by
  let v : (σ → ℝ) → σ → ℝ := fun l i => w i * l i
  have h : ∀ᵐ l ∂μ, ∀ i, 0 ≤ v l i := by
    filter_upwards [hμ] with l hl i using mul_nonneg (hw i) (hl i).le
  refine integrate_coeff (μ := μ) (fun n l => poi (v l) n)
    (fun n => ∏ i, z i ^ n (0,i)) (fun l => ∏ i, Real.exp (v l i * (z i - 1))) ?_ ?_ ?_ ?_ ?_
  · intro n
    unfold poi poissonMass v
    fun_prop
  · intro n
    have hp : ∀ i ∈ (Finset.univ : Finset σ), 0 ≤ z i ^ n (0,i) :=
      fun i _ => pow_nonneg (hz i).1 _
    exact ⟨Finset.prod_nonneg hp,Finset.prod_le_one₀ hp fun i _ => pow_le_one₀ (hz i).1 (hz i).2⟩
  · filter_upwards [h] with l hl n
    exact poi_nonneg (v := v l) hl n
  · filter_upwards [h] with l hl
    exact poi_total (v := v l) hl
  · filter_upwards [h] with l hl
    exact poi_hasSum (v := v l) (z := z) hl hz

end Poisson

/-- T. At one age the same almost surely strictly positive mixing vector works for
all histories with the same conditional survivor law, even with different survival
probabilities. Given the vector the count distribution is a product of Poisson laws. -/
theorem one_age_mixture {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (x : ℝ) (hx : x ∈ Ioo 0 T) (ha : Away x t) :
    ∃ ν : Measure (σ → ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ l ∂ν, ∀ i, 0 < l i) ∧
      ∀ (M' : Model σ) (E' : ℝ → σ → ℝ), Valid T M' → IsExtinction T M' E' →
        SameGivenSurvival T o M E M' E' →
        (∀ z : σ → ℝ, (∀ i, z i ∈ Icc (0 : ℝ) 1) →
          jointPGF T o M' E' t 1 (singleAge x) (fun _ => z) =
            ∫ l : σ → ℝ, (∏ i, Real.exp (lossOdds E' x i * l i * (z i - 1))) ∂ν) ∧
        ∀ p, JointMass T o M' E' t 1 (singleAge x) p → ∀ n,
          p n = ∫ l : σ → ℝ,
            (∏ i, poissonMass (lossOdds E' x i * l i) (n (0, i))) ∂ν := by
  obtain ⟨ν,hν,hpos,H⟩ := positive_mix hT o hM hE ht hage hx ha
  refine ⟨ν,hν,hpos,?_⟩
  intro M' E' hM' hE' hs
  have h := H M' E' hM' hE' hs
  refine ⟨h,?_⟩
  intro p hp n
  let q := fun n => ∫ l, poi (fun i => lossOdds E' x i * l i) n ∂ν
  have hw := odds_nn hT hM' hE' hx
  have h1 : inCube (fun _ : σ => (1:ℝ)) := fun _ => ⟨zero_le_one,le_rfl⟩
  have hq : Summable q := by simpa [q] using (poi_integral hw h1 hpos).summable
  suffices he : p = q from congrFun he n
  refine mass_unique _ _ hp.2.1.summable hq fun z hz => ?_
  have hz' : inCube (fun i => z (0,i)) := fun i => ⟨(hz _).1,(hz _).2.le⟩
  simp only [mono,Fintype.prod_prod_type,Fintype.prod_unique,Fin.default_eq_zero]
  exact (single_sum hp hz').tsum_eq.trans
    ((h _ hz').trans (poi_integral hw hz' hpos).tsum_eq.symm)

/-- A finite sequence of switch ages and destination states in decreasing age order.
The first component is the length. Entries beyond the length are ignored. -/
abbrev SwitchWord (σ : Type) := ℕ × (ℕ → ℝ × σ)

/-- One switch sequence per edge, addressed from the root using false for left and
true for right. Only addresses belonging to the specified tree are used. -/
abbrev SurvivorPaths (σ : Type) := List Bool → SwitchWord σ

/-- Prepend a switch at the older end of an edge. -/
def pushSwitch (p : (ℝ × σ) × SwitchWord σ) : SwitchWord σ :=
  (p.2.1 + 1, fun n => if n = 0 then p.1 else p.2.2 (n - 1))

/-- The reference measure discounts each switch by the reciprocal of this constant.
The compensating factor in the path density restores ordinary Lebesgue and counting measure. -/
def wordScale (T : ℝ) (α : Type) [Fintype α] : ℝ :=
  1 + 2 * T * (Fintype.card α : ℝ)

/-- Attach the first sequence and the two independent descendant path assignments. -/
def forkPaths (p : SwitchWord σ × SurvivorPaths σ × SurvivorPaths σ) : SurvivorPaths σ
  | [] => p.1
  | false :: v => p.2.1 v
  | true :: v => p.2.2 v

/-- The state at the younger end after all switches in the sequence. -/
def lowerState (i : σ) (w : SwitchWord σ) : σ :=
  if w.1 = 0 then i else (w.2 (w.1 - 1)).2

/-- Ordinary survivor holding and switch factors on one edge. Invalid switch sequences
have density zero. C compensates the reference measure's discount per switch. -/
def edgeWeight (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (C s : ℝ) :
    ℕ → (ℕ → ℝ × σ) → ℝ → σ → ℝ
  | 0, _, r, i => noSwitchWeight b a 0 i s r
  | n + 1, w, r, i =>
      let v := (w 0).1
      let l := (w 0).2
      if s < v ∧ v < r ∧ i ≠ l then
        noSwitchWeight b a 0 i v r * (C * a v i l) *
          edgeWeight b a C s n (fun m => w (m + 1)) v l
      else 0

/-- The density of the survivor state paths, with the split factors and observed tip
states included. Neither census weights nor loss odds are inputs. -/
def pathWeight (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) :
    LostLineages.Tree σ → ℝ → σ → SurvivorPaths σ → ℝ
  | .tip j, r, i, p =>
      let w := p []
      edgeWeight b a (wordScale T σ) 0 w.1 w.2 r i *
        (if lowerState i w = j then 1 else 0)
  | .node s l q, r, i, p =>
      let w := p []
      let h := lowerState i w
      edgeWeight b a (wordScale T σ) s w.1 w.2 r i * b s h *
        pathWeight T b a l s h (fun v => p (false :: v)) *
        pathWeight T b a q s h (fun v => p (true :: v))

/-- Number of segments on one edge in state j at age y. Segments use (young,old]. -/
def edgeCount (s y : ℝ) (j : σ) : ℕ → (ℕ → ℝ × σ) → ℝ → σ → ℕ
  | 0, _, r, i => if s < y ∧ y ≤ r ∧ i = j then 1 else 0
  | n + 1, w, r, i =>
      let v := (w 0).1
      let l := (w 0).2
      (if v < y ∧ y ≤ r ∧ i = j then 1 else 0) +
        edgeCount s y j n (fun m => w (m + 1)) v l

/-- S_j(y), the number of visible branches in state j at age y on the given paths. -/
def occupation : LostLineages.Tree σ → ℝ → σ → SurvivorPaths σ → ℝ → σ → ℕ
  | .tip _, r, i, p, y, j =>
      edgeCount 0 y j (p []).1 (p []).2 r i
  | .node s l q, r, i, p, y, j =>
      let w := p []
      let h := lowerState i w
      edgeCount s y j w.1 w.2 r i +
        occupation l s h (fun v => p (false :: v)) y j +
        occupation q s h (fun v => p (true :: v)) y j

/-- The exponential of minus the integrated extra killing along all visible paths.
Splitting the integral at censuses keeps both one-sided values of the carried vectors. -/
def pathTest (T : ℝ) (o : σ) (b : ℝ → σ → ℝ) (t : LostLineages.Tree σ)
    (k : ℕ) (x : ℕ → ℝ) (d : ℕ → ℝ → σ → ℝ) (p : SurvivorPaths σ) : ℝ :=
  Real.exp (-(∑ j ∈ Finset.range (k + 1),
    ∫ u in (x j)..(intervalEnd T k x j),
      2 * ∑ i, b u i * (occupation t T o p u i : ℝ) * d j u i))

section PathMeasures

variable [MeasurableSpace σ] [MeasurableSingletonClass σ]

/-- Product Lebesgue measure on n potential ages in (0,T) and counting measure on
n destination states, encoded as a switch sequence. The padding state is o. -/
def wordPart (T : ℝ) (o : σ) : ℕ → Measure (SwitchWord σ)
  | 0 => Measure.dirac ((0, fun _ => ((0 : ℝ), o)) : SwitchWord σ)
  | n + 1 => Measure.map pushSwitch
      ((((volume : Measure ℝ).restrict (Ioo 0 T)).prod (Measure.count : Measure σ)).prod
        (wordPart T o n))

/-- A finite reference measure on all finite switch sequences. -/
def wordBase (T : ℝ) (o : σ) : Measure (SwitchWord σ) :=
  Measure.sum (fun n : ℕ =>
    ENNReal.ofReal ((wordScale T σ)⁻¹ ^ n) • wordPart T o n)

/-- Independent reference sequences on the finitely many edges of the observed tree. -/
def treeBase (T : ℝ) (o : σ) : LostLineages.Tree σ → Measure (SurvivorPaths σ)
  | .tip _ => Measure.map (fun w : SwitchWord σ => fun _ : List Bool => w) (wordBase T o)
  | .node _ l r => Measure.map forkPaths
      ((wordBase T o).prod ((treeBase T o l).prod (treeBase T o r)))

/-- Normalize the explicit unweighted path density for the given survivor rates,
founder and dated tree. The normalization is proved positive and finite in U. -/
def survivorMeasure (T : ℝ) (o : σ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ)
    (t : LostLineages.Tree σ) : Measure (SurvivorPaths σ) :=
  let μ := treeBase T o t
  let W := pathWeight T b a t T o
  μ.withDensity (fun p => ENNReal.ofReal (W p / (∫ q, W q ∂μ)))




section Words
open scoped ENNReal
open Topology

variable {T s : ℝ} {o : σ}

lemma measurable_select {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Countable Y] [MeasurableSingletonClass Y] {g : X → Y} (hg : Measurable g)
    (f : Y → X → Z) (hf : ∀ i, Measurable (f i)) : Measurable (fun x => f (g x) x) :=
  (measurable_from_prod_countable_left (f := fun p : X × Y => f p.2 p.1) hf).comp
    (measurable_id.prodMk hg)

lemma push_meas : Measurable (pushSwitch (σ := σ)) := by
  unfold pushSwitch
  refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun n => ?_)
  by_cases h : n = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma fork_meas : Measurable (forkPaths (σ := σ)) := by
  apply Measurable.of_eval
  rintro (_|⟨_|_,v⟩) <;> simp only [forkPaths] <;> fun_prop

lemma lower_meas (i : σ) : Measurable (lowerState i) := by
  refine measurable_from_prod_countable_right (fun n => ?_)
  unfold lowerState
  by_cases h : n = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop

lemma lower_push (i : σ) (p : ℝ × σ) (w : SwitchWord σ) :
    lowerState i (pushSwitch (p,w)) = lowerState p.2 w := by
  rcases w with ⟨_|n,v⟩ <;> simp [pushSwitch,lowerState]

lemma part_sf (T : ℝ) (o : σ) (n : ℕ) : SFinite (wordPart T o n) := by
  induction n with
  | zero => rw [wordPart]; infer_instance
  | succ n ih => rw [wordPart]; infer_instance

def wordTerm (T : ℝ) (o : σ) (n : ℕ) :=
  ENNReal.ofReal ((wordScale T σ)⁻¹ ^ n) • wordPart T o n

lemma base_sf (T : ℝ) (o : σ) : SFinite (wordBase T o) := by
  letI := part_sf T o
  unfold wordBase
  infer_instance

lemma tree_sf (T : ℝ) (o : σ) (t : LostLineages.Tree σ) : SFinite (treeBase T o t) := by
  letI := base_sf T o
  induction t with
  | tip j => rw [treeBase]; infer_instance
  | node s l r ihl ihr => rw [treeBase]; infer_instance

def wordCut (T : ℝ) (o : σ) (n : ℕ) : Measure (SwitchWord σ) :=
  ∑ m ∈ Finset.range n, wordTerm T o m

lemma cut_sf (T : ℝ) (o : σ) (n : ℕ) : SFinite (wordCut T o n) := by
  letI := part_sf T o
  induction n with
  | zero => simp [wordCut]; infer_instance
  | succ n ih =>
    rw [wordCut,Finset.sum_range_succ]
    change SFinite (wordCut T o n + ENNReal.ofReal _ • wordPart T o n)
    infer_instance

def nextMeasure (T : ℝ) (μ : Measure (SwitchWord σ)) :=
  ENNReal.ofReal (wordScale T σ)⁻¹ •
    Measure.map pushSwitch ((((volume : Measure ℝ).restrict (Ioo 0 T)).prod
      (Measure.count : Measure σ)).prod μ)

lemma scale_pos (hT : 0 < T) (σ : Type) [Fintype σ] : 0 < wordScale T σ := by
  unfold wordScale; positivity

lemma cut_succ (hT : 0 < T) (o : σ) (n : ℕ) :
    wordCut T o (n+1) = wordPart T o 0 + nextMeasure T (wordCut T o n) := by
  have step : ∀ m, nextMeasure T (wordTerm T o m) = wordTerm T o (m+1) := by
    intro m
    letI := part_sf T o m
    unfold nextMeasure wordTerm
    rw [Measure.prod_smul_right,Measure.map_smul,smul_smul,← ENNReal.ofReal_mul
      (inv_nonneg.mpr (scale_pos hT σ).le),← pow_succ',wordPart]
    exact push_meas.aemeasurable
  have hh : nextMeasure T (wordCut T o n) =
      ∑ m ∈ Finset.range n, wordTerm T o (m+1) := by
    induction n with
    | zero => simp [nextMeasure,wordCut]
    | succ n ih =>
      letI := cut_sf T o n
      haveI : SFinite (wordTerm T o n) := by
        letI := part_sf T o n
        unfold wordTerm
        infer_instance
      rw [Finset.sum_range_succ,← ih,← step]
      have e : wordCut T o (n+1) = wordCut T o n + wordTerm T o n := Finset.sum_range_succ _ _
      rw [e]
      unfold nextMeasure
      rw [Measure.prod_add,Measure.map_add _ _ push_meas,smul_add]
  rw [hh,wordCut,Finset.sum_range_succ',add_comm]
  simp [wordTerm]

lemma cut_lim (T : ℝ) (o : σ) (f : SwitchWord σ → ℝ≥0∞) :
    Tendsto (fun n => ∫⁻ w, f w ∂wordCut T o n) atTop (𝓝 (∫⁻ w, f w ∂wordBase T o)) := by
  unfold wordCut wordBase
  simp only [lintegral_sum_measure,lintegral_finsetSum_measure]
  exact (ENNReal.summable (f := fun n => ∫⁻ w, f w ∂wordTerm T o n)).hasSum.tendsto_sum_nat


variable {b : ℝ → σ → ℝ} {a : ℝ → σ → σ → ℝ} {H : σ → ℝ → ℝ → ℝ}
  {W : ℝ → σ → SwitchWord σ → ℝ} {F : ℝ → σ → ℝ}

def swOp (s : ℝ) (a : ℝ → σ → σ → ℝ) (H : σ → ℝ → ℝ → ℝ)
    (f : ℝ → σ → ℝ≥0∞) (r : ℝ) (i : σ) : ℝ≥0∞ :=
  ∫⁻ v in Ioo s r, ∑ l ∈ Finset.univ.erase i, ENNReal.ofReal (H i v r * a v i l) * f v l

def cutAvg (T : ℝ) (o : σ) (W : ℝ → σ → SwitchWord σ → ℝ) (n : ℕ) (r : ℝ) (i : σ) :=
  ∫⁻ w, ENNReal.ofReal (W r i w) ∂wordCut T o n

set_option maxHeartbeats 800000 in
lemma avg_next (S : Sys T b a) (hs : 0 ≤ s) (o : σ) (n : ℕ) {r : ℝ} (hr : r ∈ Icc s T)
    (i : σ) (hh : ∀ v ∈ Ioo s r, 0 ≤ H i v r) (hm : Measurable (W r i))
    (hw : ∀ v l w, W r i (pushSwitch ((v,l),w)) =
      if s < v ∧ v < r ∧ i ≠ l then
        H i v r * (wordScale T σ * a v i l) * W v l w else 0) :
    (∫⁻ w, ENNReal.ofReal (W r i w) ∂nextMeasure T (wordCut T o n)) =
      swOp s a H (cutAvg T o W n) r i := by
  letI := cut_sf T o n
  have pc := scale_pos S.hT σ
  have hm' : Measurable (fun p => ENNReal.ofReal (W r i (pushSwitch p))) := hm.ennreal_ofReal.comp push_meas
  have sub : Ioo s r ⊆ Ioo 0 T := Ioo_subset_Ioo hs hr.2
  unfold nextMeasure swOp
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_map hm.ennreal_ofReal push_meas,
    lintegral_prod _ hm'.aemeasurable,
    lintegral_prod _ (hm'.lintegral_prod_right' (ν := wordCut T o n)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_rhs =>
    rw [← inter_eq_left.mpr sub, ← Measure.restrict_restrict measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun v => ?_
  rw [lintegral_count,tsum_fintype,Finset.mul_sum]
  by_cases hv : v ∈ Ioo s r
  · rw [indicator_of_mem hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [hw, hv.1, hv.2, ne_eq, not_true_eq_false, and_false, if_false,
      ENNReal.ofReal_zero,lintegral_zero,mul_zero,zero_add]
    refine Finset.sum_congr rfl fun l hl => ?_
    have ne := (Finset.ne_of_mem_erase hl).symm
    have ha := S.an v (Ioo_subset_Icc_self (sub hv)) i l ne
    have h0 := hh v hv
    simp only [ne,not_false_eq_true,and_self,ite_true, true_and]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,cutAvg,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    exact ENNReal.ofReal_mul (by positivity)
  · rw [indicator_of_notMem hv]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h : ¬ (s < v ∧ v < r ∧ i ≠ l) := fun h => hv ⟨h.1,h.2.1⟩
    simp [hw,h]


structure Hold (T : ℝ) (H : σ → ℝ → ℝ → ℝ) : Prop where
  hc : ∀ r ∈ Icc 0 T, ∀ i, ContinuousOn (fun v => H i v r) (Icc 0 r)
  hb : ∀ r ∈ Icc 0 T, ∀ i, ∀ v ∈ Icc 0 r, H i v r ∈ Icc 0 1

def swR (a : ℝ → σ → σ → ℝ) (H : σ → ℝ → ℝ → ℝ) (F : ℝ → σ → ℝ) (r : ℝ) (i : σ)
    (v : ℝ) := H i v r * (∑ l ∈ Finset.univ.erase i, a v i l * F v l)

lemma swR_cont (S : Sys T b a) (D : Hold T H) (hs : 0 ≤ s)
    (hf : ∀ i, ContinuousOn (fun v => F v i) (Icc s T))
    {r : ℝ} (hr : r ∈ Icc s T) (i : σ) :
    ContinuousOn (swR a H F r i) (Icc s r) :=
  ((D.hc r ⟨hs.trans hr.1,hr.2⟩ i).mono (Icc_subset_Icc hs le_rfl)).mul
    (continuousOn_finsetSum _ fun l hl =>
      ((S.ac i l (Finset.ne_of_mem_erase hl).symm).mono (Icc_subset_Icc hs hr.2)).mul
        ((hf l).mono (Icc_subset_Icc le_rfl hr.2)))

lemma sw_nonneg (S : Sys T b a) (D : Hold T H) (hs : 0 ≤ s)
    (hp : ∀ v ∈ Icc s T, ∀ i, 0 ≤ F v i) {r : ℝ} (hr : r ∈ Icc s T) (i : σ)
    (v : ℝ) (hv : v ∈ Icc s r) : 0 ≤ swR a H F r i v :=
  mul_nonneg (D.hb r ⟨hs.trans hr.1,hr.2⟩ i v ⟨hs.trans hv.1,hv.2⟩).1
    (Finset.sum_nonneg fun l hl => mul_nonneg
      (S.an v ⟨hs.trans hv.1,hv.2.trans hr.2⟩ i l (Finset.ne_of_mem_erase hl).symm)
      (hp v ⟨hv.1,hv.2.trans hr.2⟩ l))

lemma sw_real (S : Sys T b a) (D : Hold T H) (hs : 0 ≤ s)
    (hf : ∀ i, ContinuousOn (fun v => F v i) (Icc s T))
    (hp : ∀ v ∈ Icc s T, ∀ i, 0 ≤ F v i) {r : ℝ} (hr : r ∈ Icc s T) (i : σ) :
    ENNReal.ofReal (∫ v in s..r, swR a H F r i v) =
      swOp s a H (fun v l => ENNReal.ofReal (F v l)) r i := by
  unfold swOp
  rw [restrict_Ioo_eq_restrict_Ioc, intervalIntegral.integral_of_le hr.1,
    ofReal_integral_eq_lintegral_ofReal ((swR_cont S D hs hf hr i).integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  · refine setLIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    have hv' := Ioc_subset_Icc_self hv
    have ha := S.an v ⟨hs.trans hv'.1,hv'.2.trans hr.2⟩ i
    have hh := (D.hb r ⟨hs.trans hr.1,hr.2⟩ i v ⟨hs.trans hv'.1,hv'.2⟩).1
    unfold swR
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [ENNReal.ofReal_sum_of_nonneg (fun l hl => mul_nonneg
      (mul_nonneg hh (ha l (Finset.ne_of_mem_erase hl).symm)) (hp v ⟨hv'.1,hv'.2.trans hr.2⟩ l))]
    exact Finset.sum_congr rfl fun l hl =>
      ENNReal.ofReal_mul (mul_nonneg hh (ha l (Finset.ne_of_mem_erase hl).symm))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact sw_nonneg S D hs hp hr i _ (Ioc_subset_Icc_self hv)


def swErr (K B : ℝ) (n : ℕ) (v : ℝ) := B * (1/2)^n * Real.exp (2*K*v)

lemma sw_mono {f g : ℝ → σ → ℝ≥0∞} {r : ℝ} (i : σ)
    (h : ∀ v ∈ Icc s r, ∀ l, f v l ≤ g v l) :
    swOp s a H f r i ≤ swOp s a H g r i :=
  setLIntegral_mono' measurableSet_Ioo fun v hv => Finset.sum_le_sum fun l _ =>
    mul_le_mul_right (h v (Ioo_subset_Icc_self hv) l) _

set_option maxHeartbeats 800000 in
lemma sw_err (S : Sys T b a) (D : Hold T H) (hs : 0 ≤ s)
    {K B : ℝ} (hk : 0 < K) (hb : 0 < B)
    (hK : ∀ x ∈ Icc 0 T, ∀ i, b x i + ∑ j ∈ Finset.univ.erase i, a x i j ≤ K)
    {f g : ℝ → σ → ℝ≥0∞} {r : ℝ} (hr : r ∈ Icc s T) (i : σ) (n : ℕ)
    (h : ∀ v ∈ Icc s r, ∀ l, f v l ≤ g v l + ENNReal.ofReal (swErr K B n v)) :
    swOp s a H f r i ≤ swOp s a H g r i + ENNReal.ofReal (swErr K B (n+1) r) := by
  let d := fun v => K * swErr K B n v
  have dc : Continuous d := by unfold d swErr; fun_prop
  have dp : ∀ v, 0 ≤ d v := by intro v; unfold d swErr; positivity
  have der : ∀ v, HasDerivAt (swErr K B (n+1)) (d v) v := by
    intro v
    convert (((hasDerivAt_id' v).const_mul (2*K)).exp.const_mul (B*(1/2)^(n+1))) using 1
    · rfl
    unfold d swErr; ring
  have bd : (∫⁻ v in Ioo s r, ENNReal.ofReal (d v)) ≤ ENNReal.ofReal (swErr K B (n+1) r) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      (dc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall dp),
      ← intervalIntegral.integral_of_le hr.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => der v) (dc.intervalIntegrable _ _)]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by unfold swErr; positivity))
  refine le_trans ?_ (add_le_add_right bd _)
  unfold swOp
  rw [← lintegral_add_right _ dc.measurable.ennreal_ofReal]
  refine setLIntegral_mono' measurableSet_Ioo fun v hv => ?_
  have hvt : v ∈ Icc 0 T := ⟨hs.trans hv.1.le,hv.2.le.trans hr.2⟩
  have hh := D.hb r ⟨hs.trans hr.1,hr.2⟩ i v ⟨hvt.1,hv.2.le⟩
  have he : 0 ≤ swErr K B n v := by unfold swErr; positivity
  have ha : ∀ l ∈ Finset.univ.erase i, 0 ≤ a v i l :=
    fun l hl => S.an _ hvt _ _ (Finset.ne_of_mem_erase hl).symm
  refine le_trans (Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun l _ => mul_le_mul_right (h v (Ioo_subset_Icc_self hv) l)
      (ENNReal.ofReal (H i v r * a v i l)))) ?_
  simp only [mul_add,Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun l hl => mul_nonneg hh.1 (ha l hl)),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun l hl => mul_nonneg hh.1 (ha l hl))]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ he)
  refine le_trans (Finset.sum_le_sum fun l hl => mul_le_of_le_one_left (ha l hl) hh.2) ?_
  exact (le_add_of_nonneg_left (S.bp v hvt i).le).trans (hK v hvt i)


set_option maxHeartbeats 800000 in
lemma word_avg (S : Sys T b a) (D : Hold T H) (hs : 0 ≤ s) (o : σ)
    (hf : ∀ i, ContinuousOn (fun v => F v i) (Icc s T))
    (hp : ∀ v ∈ Icc s T, ∀ i, 0 ≤ F v i)
    (he : ∀ r ∈ Icc s T, ∀ i, F r i = H i s r * F s i + ∫ v in s..r, swR a H F r i v)
    (hm : ∀ r ∈ Icc s T, ∀ i, Measurable (W r i))
    (hz : ∀ r ∈ Icc s T, ∀ i, W r i (0,fun _ => (0,o)) = H i s r * F s i)
    (hw : ∀ r ∈ Icc s T, ∀ i v l w, W r i (pushSwitch ((v,l),w)) =
      if s < v ∧ v < r ∧ i ≠ l then
        H i v r * (wordScale T σ * a v i l) * W v l w else 0)
    {r : ℝ} (hr : r ∈ Icc s T) (i : σ) :
    (∫⁻ w, ENNReal.ofReal (W r i w) ∂wordBase T o) = ENNReal.ofReal (F r i) := by
  obtain ⟨K,hk,hK⟩ := exists_K S
  obtain ⟨B,hb,hB⟩ := bdd_on F hf
  let G := fun v l => ENNReal.ofReal (F v l)
  have aux : ∀ n r, r ∈ Icc s T → ∀ i, cutAvg T o W n r i ≤ G r i ∧
      G r i ≤ cutAvg T o W n r i + ENNReal.ofReal (swErr K B n r) := by
    intro n
    induction n with
    | zero =>
      intro t ht j
      simp only [cutAvg,wordCut,Finset.range_zero,Finset.sum_empty,lintegral_zero_measure,
        zero_le,zero_add,true_and]
      refine ENNReal.ofReal_le_ofReal ((abs_lt.mp (hB t ht j)).2.le.trans ?_)
      simp only [swErr,pow_zero,mul_one]
      have := hs.trans ht.1
      exact le_mul_of_one_le_right hb.le (Real.one_le_exp (by positivity))
    | succ n ih =>
      intro t ht j
      have hh := D.hb t ⟨hs.trans ht.1,ht.2⟩ j
      have h1 : G t j = ENNReal.ofReal (H j s t * F s j) + swOp s a H G t j := by
        unfold G
        rw [he t ht j,ENNReal.ofReal_add (mul_nonneg (hh s ⟨hs,ht.1⟩).1
          (hp s ⟨le_rfl,ht.1.trans ht.2⟩ j))
          (intervalIntegral.integral_nonneg ht.1 (sw_nonneg S D hs hp ht j)),
          sw_real S D hs hf hp ht j]
      have h2 : cutAvg T o W (n+1) t j = ENNReal.ofReal (H j s t * F s j) +
          swOp s a H (cutAvg T o W n) t j := by
        rw [cutAvg,cut_succ S.hT,lintegral_add_measure,wordPart,lintegral_dirac,hz t ht j,
          avg_next S hs o n ht j (fun v hv => (hh v ⟨hs.trans hv.1.le,hv.2.le⟩).1)
            (hm t ht j) (hw t ht j)]
      rw [h2,h1,add_assoc]
      exact ⟨add_le_add le_rfl (sw_mono j fun v hv l => (ih v ⟨hv.1,hv.2.trans ht.2⟩ l).1),
        add_le_add le_rfl (sw_err S D hs hk hb hK ht j n fun v hv l =>
          (ih v ⟨hv.1,hv.2.trans ht.2⟩ l).2)⟩
  have hl := cut_lim T o (fun w => ENNReal.ofReal (W r i w))
  have h0 : Tendsto (fun n => ENNReal.ofReal (swErr K B n r)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1:ℝ)/2 < 1 by norm_num)
    simpa only [swErr,mul_zero,zero_mul,ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal ((h.const_mul B).mul_const (Real.exp (2*K*r))))
  have hsum := hl.add h0
  rw [add_zero] at hsum
  exact le_antisymm (le_of_tendsto' hl fun n => (aux n r hr i).1)
    (ge_of_tendsto' hsum fun n => (aux n r hr i).2)

end Words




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
