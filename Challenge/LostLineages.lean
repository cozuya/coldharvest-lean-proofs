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

theorem extinction_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M) :
    ∃ E, IsExtinction T M E ∧ (∀ x ∈ Icc 0 T, ∀ i, 0 ≤ E x i ∧ E x i < 1) ∧
      ∀ E', IsExtinction T M E' → ∀ x ∈ Icc 0 T, E' x = E x := by
  sorry

theorem likelihood_exists {T : ℝ} (hT : 0 < T) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (t : Tree σ) (ht : t.Dated) (hage : t.age < T) :
    ∃ D, IsLikelihood T M E t D ∧
      ∀ D', IsLikelihood T M E t D' → ∀ x ∈ Icc t.age T, D' x = D x := by
  sorry

/-- The survivors determine the seen rates and the founder's chance, and nothing else. -/
theorem same_law_iff {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E') :
    SameLaw T o M E M' E' ↔
      E T o = E' T o ∧ ∀ x ∈ Icc 0 T, ∀ i, seenSplit M E x i = seenSplit M' E' x i ∧
        ∀ j, i ≠ j → seenSwitch M E x i j = seenSwitch M' E' x i j := by
  sorry

/-- All histories with the same survivors, described by their loss odds w. -/
theorem all_histories {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (w : ℝ → σ → ℝ) :
    (∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      ∀ x ∈ Icc 0 T, ∀ i, lossOdds E' x i = w x i) ↔
    ((∀ i, ContDiffOn ℝ 1 (fun x => w x i) (Icc 0 T)) ∧ (∀ i, w 0 i = 0) ∧
      w T o = lossOdds E T o ∧ ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ w x i ∧
        switching (seenSwitch M E x) (w x) i - seenSplit M E x i * w x i * (1 + w x i)
          ≤ derivWithin (fun y => w y i) (Icc 0 T) x) := by
  sorry

/-- Within the class, the loss odds determine all rates. -/
theorem history_unique {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (hw : ∀ x ∈ Icc 0 T, ∀ i, lossOdds E x i = lossOdds E' x i) :
    ∀ x ∈ Icc 0 T, ∀ i, M.lam x i = M'.lam x i ∧ M.mu x i = M'.mu x i ∧
      ∀ j, i ≠ j → M.q x i j = M'.q x i j := by
  sorry

/-- If a founder can fail at all, then at any one past age the survivors allow every
composition v of the lost lineages. -/
theorem any_composition {T : ℝ} (hT : 0 < T) (o : σ) (M : Model σ) (hM : Valid T M)
    (E : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hp : 0 < E T o) (x : ℝ) (hx : x ∈ Ioo 0 T)
    (v : σ → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧
      SameLaw T o M E M' E' ∧ ∀ i, lossOdds E' x i = ε * v i := by
  sorry

/-- What is protected: products of switching rates around closed routes, at one age. -/
theorem cycle_products {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (n : ℕ) (c : ℕ → σ) (hc : c n = c 0)
    (hstep : ∀ k < n, c k ≠ c (k + 1)) (x : ℝ) (hx : x ∈ Icc 0 T) :
    ∏ k ∈ Finset.range n, M.q x (c k) (c (k + 1)) =
      ∏ k ∈ Finset.range n, M'.q x (c k) (c (k + 1)) := by
  sorry

/-- If splitting does not depend on the state, the switching rates are determined. -/
theorem equal_splitting {T : ℝ} (hT : 0 < T) (o : σ) (M M' : Model σ) (hM : Valid T M)
    (hM' : Valid T M') (E E' : ℝ → σ → ℝ) (hE : IsExtinction T M E) (hE' : IsExtinction T M' E')
    (h : SameLaw T o M E M' E') (hl : ∀ x ∈ Icc 0 T, ∀ i j, M.lam x i = M.lam x j)
    (hl' : ∀ x ∈ Icc 0 T, ∀ i j, M'.lam x i = M'.lam x j) :
    ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → M.q x i j = M'.q x i j := by
  sorry

/-- Same survivors, opposite direction of evolution. -/
theorem reversal_example :
    ∃ (M M' : Model (Fin 2)) (E E' : ℝ → Fin 2 → ℝ), Valid 3 M ∧ Valid 3 M' ∧
      IsExtinction 3 M E ∧ IsExtinction 3 M' E' ∧ SameLaw 3 0 M E M' E' ∧ E 3 0 = 9 / 10 ∧
      (∀ x ∈ Icc (1 / 2) 3, M.q x 0 1 < M.q x 1 0 ∧ M'.q x 1 0 < M'.q x 0 1) ∧
      M.q 1 0 1 = 1 ∧ M.q 1 1 0 = 2 ∧ M'.q 1 0 1 = 7 / 2 ∧ M'.q 1 1 0 = 4 / 7 := by
  sorry

/-- With equal seen splitting, hiding a tie or a reversal needs this much extra death. -/
theorem hazard_threshold {T : ℝ} (M : Model (Fin 2)) (hM : Valid T M) (E : ℝ → Fin 2 → ℝ)
    (hE : IsExtinction T M E) (x : ℝ) (hx : x ∈ Ioc 0 T)
    (hb : ∀ y ∈ Icc 0 x, seenSplit M E y 0 = seenSplit M E y 1)
    (hseen : seenSwitch M E x 1 0 < seenSwitch M E x 0 1) (htrue : M.q x 0 1 ≤ M.q x 1 0) :
    Real.log (seenSwitch M E x 0 1 / seenSwitch M E x 1 0) / 2 <
      ∫ y in (0 : ℝ)..x, max (M.mu y 0 - M.mu y 1) 0 := by
  sorry

theorem hazard_sharp {T x b g l ε : ℝ} (hx : x ∈ Ioo 0 T) (hb : 0 < b) (hl : 0 < l) (hg : l < g)
    (hε : 0 < ε) :
    ∃ (M : Model (Fin 2)) (E : ℝ → Fin 2 → ℝ), Valid T M ∧ IsExtinction T M E ∧
      (∀ y ∈ Icc 0 T, seenSplit M E y 0 = b ∧ seenSplit M E y 1 = b ∧
        seenSwitch M E y 0 1 = g ∧ seenSwitch M E y 1 0 = l) ∧
      M.q x 0 1 ≤ M.q x 1 0 ∧
      ∫ y in (0 : ℝ)..x, max (M.mu y 0 - M.mu y 1) 0 < Real.log (g / l) / 2 + ε := by
  sorry

end LostLineages
