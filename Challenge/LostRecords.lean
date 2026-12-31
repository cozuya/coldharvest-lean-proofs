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

/-- A. The sampled-empty probabilities exist, are strictly below one and are unique. -/
theorem sample_empty_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) :
    ∃ E, SampleEmpty T M ρ E ∧
      (∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i < 1) ∧
      ∀ E', SampleEmpty T M ρ E' → ∀ x ∈ Icc 0 T, E' x = E x := by
  sorry

/-- B. Every admissible sampled tree has a unique density, positive above its root. -/
theorem sample_like_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T) :
    ∃ F, SampleLike T M ρ E t F ∧
      (∀ x ∈ Icc t.age T, ∀ i, 0 ≤ F x i) ∧
      (∀ x ∈ Ioc t.age T, ∀ i, 0 < F x i) ∧
      ∀ F', SampleLike T M ρ E t F' → ∀ x ∈ Icc t.age T, F' x = F x := by
  sorry

/-- C. The singleton probabilities together have mass at most the sampling probability. -/
theorem singleton_bound {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (F : σ → ℝ → σ → ℝ) (hF : ∀ j, SampleLike T M ρ E (.tip j) (F j)) :
    ∀ x ∈ Icc 0 T, ∀ i, (∑ j, F j x i) ≤ 1 - E x i := by
  sorry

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

/-- D. Empty-family count probabilities exist uniquely and sum to the ordinary empty mass. -/
theorem count_empty_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (ρ : σ → ℝ) (hρ : Sampling ρ) (E : ℝ → σ → ℝ) (hE : SampleEmpty T M ρ E)
    (a : ℝ) (ha : a ∈ Ico 0 T) (d : σ → ℕ) (ψ : ℝ → σ → ℝ) (hψ : MarkRate T ψ) :
    ∃ P, CountEmpty T M E a d ψ P ∧
      (∀ x ∈ Icc a T, ∀ i, (∀ n, 0 ≤ P x i n) ∧ HasSum (P x i) (E x i)) ∧
      ∀ P', CountEmpty T M E a d ψ P' → ∀ x ∈ Icc a T, P' x = P x := by
  sorry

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
  sorry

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

/-- F. The tree and the bit N ≥ 2 identify all parameters using sizes one through four. -/
theorem four_tips {T : ℝ} (hT : 0 < T) (o : σ) (R R' : RecordModel σ)
    (hR : RecordValid T R) (hR' : RecordValid T R') (c : ℝ) (hc : 0 < c)
    (h : SameBit T o (fun n => n ≤ 4) {0, 1} c R R') :
    c = 1 ∧ R.rho = R'.rho ∧
      ∀ x ∈ Icc 0 T, ∀ i, R.E x i = R'.E x i ∧ R.psi x i = R'.psi x i ∧
        R.dem.lam x i = R'.dem.lam x i ∧ R.dem.mu x i = R'.dem.mu x i ∧
        ∀ j, i ≠ j → R.dem.q x i j = R'.dem.q x i j := by
  sorry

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
  sorry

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
  sorry

/-- With complete sampling, the joint probability given survival of a singleton tip j
and exactly one lineage in total at x. The census sees lost lineages without error.
On a singleton tree its yes event is precisely zero lost lineages of all states. -/
def censusYes (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) (j : σ) : ℝ :=
  counted T M (fun _ => 1) E x (fun _ => 1) 0 (.tip j) T o 0 / (1 - E T o)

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
  sorry

/-- J. A fixed census identifies the loss-odds vector at its age without knowing survival. -/
theorem census_at_age {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ)
    (hM : Valid T M) (hM' : Valid T M') (E E' : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (htrees : SameGivenSurvival T o M E M' E') (x : ℝ) (hx : x ∈ Ioo 0 T)
    (hbit : ∀ j, censusYes T o M E x j = censusYes T o M' E' x j) :
    lossOdds E x = lossOdds E' x := by
  sorry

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
  sorry

/-- No visible split takes place at the census age. -/
def Away (x : ℝ) : LostLineages.Tree σ → Prop
  | .tip _ => True
  | .node y l r => y ≠ x ∧ Away x l ∧ Away x r

/-- Given this nonempty tree, the probability of at most N lost lineages in state i at x. -/
def atMost (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ)
    (t : LostLineages.Tree σ) (x : ℝ) (i : σ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (N + 1), counted T M (fun _ => 1) E x
    (fun j => if j = i then 1 else 0) 0 t T o n) / plain T M (fun _ => 1) E t T o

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
  sorry

/-- M. Below the cutoff the lost count at that age is uniformly tight over histories,
for each fixed nonempty tree. The same bound works for all its states. -/
theorem tight_counts {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (x : ℝ) (hx : x ∈ Ioo 0 T) (ha : Away x t)
    (hc : lossOdds E T o < cutoff T o M E x) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ M' E', Valid T M' → IsExtinction T M' E' → SameLaw T o M E M' E' →
      ∀ i, 1 - atMost T o M' E' t x i N < ε := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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

/-- Q. The raw generating function determines a genuine unique joint count law. -/
theorem joint_mass_exists {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E)
    (t : LostLineages.Tree σ) (ht : t.Dated) (hage : t.age < T)
    (k : ℕ) (x : ℕ → ℝ) (hx : CensusDates T k x)
    (ha : ∀ j ∈ Finset.Icc 1 k, Away (x j) t) :
    ∃! p, JointMass T o M E t k x p := by
  sorry

/-- Nonempty dated trees on which all the scheduled conditional laws are defined. -/
abbrev CensusTree (σ : Type) (T : ℝ) (k : ℕ) (x : ℕ → ℝ) :=
  {t : LostLineages.Tree σ // t.Dated ∧ t.age < T ∧
    ∀ j ∈ Finset.Icc 1 k, Away (x j) t}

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
  sorry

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
  sorry

open scoped Classical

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
  sorry

/-- The schedule with one census at x. -/
def singleAge (x : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else x

/-- The mass at n of a Poisson distribution with nonnegative mean r. -/
def poissonMass (r : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-r) * r ^ n / (n.factorial : ℝ)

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
  sorry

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
  sorry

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
  sorry

end LostRecords
