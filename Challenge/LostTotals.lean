module
public import Mathlib
public import LostLineages
@[expose] public section

noncomputable section

namespace LostTotals

open LostLineages Set Filter Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Loss odds carried from age s back to the founder's age T if nothing dies at the ages in
between: start with v at age s and let only the rates seen on the tree of survivors act. -/
def Carried (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (s : ℝ) (v : σ → ℝ) (z : ℝ → σ → ℝ) : Prop :=
  z s = v ∧ ∀ x ∈ Icc s T, ∀ i, HasDerivWithinAt (fun y => z y i)
    (switching (seenSwitch M E x) (z x) i - seenSplit M E x i * z x i * (1 + z x i)) (Icc s T) x

/-- The solution of `Carried`. By `carry_spec` it exists and is the only one. -/
def carry (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (s : ℝ) (v : σ → ℝ) : ℝ → σ → ℝ :=
  Classical.epsilon (Carried T M E s v)

/-- Some history with the same survivors as (M, E) has loss odds v at age x. -/
def Possible (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) (v : σ → ℝ) : Prop :=
  ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
    ∀ i, lossOdds E' x i = v i

/-- What the founder's loss odds would have to be for unbounded losses at age x. -/
def cutoff (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) : ℝ :=
  ⨆ n : ℕ, carry T M E x (fun _ => (n : ℝ)) T o

/-- The same densities for all trees of survivors, given that something survives. The founder's
chance of leaving survivors may differ. -/
def SameGivenSurvival (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (M' : Model σ)
    (E' : ℝ → σ → ℝ) : Prop :=
  ∀ t : LostLineages.Tree σ, t.Dated → t.age < T → ∀ D D',
    IsLikelihood T M E t D → IsLikelihood T M' E' t D' →
      D T o / (1 - E T o) = D' T o / (1 - E' T o)

theorem carry_spec {T : ℝ} (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {s : ℝ} (hs : s ∈ Ico 0 T) (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Carried T M E s v (carry T M E s v) ∧ (∀ x ∈ Icc s T, ∀ i, 0 ≤ carry T M E s v x i) ∧
      ∀ z, Carried T M E s v z → ∀ x ∈ Icc s T, z x = carry T M E s v x := by
  sorry

/-- Several past ages at once. The loss odds v 1, …, v k are possible together exactly if each is
either just carried over from the one before or larger than that in every state, and the last one
carries over to no more than the founder's odds. -/
theorem several_ages {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (k : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T) (v : ℕ → σ → ℝ) (hv0 : v 0 = 0) :
    (∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      ∀ j ≤ k, ∀ i, lossOdds E' (x j) i = v j i) ↔
    (∀ j < k, v (j + 1) = carry T M E (x j) (v j) (x (j + 1)) ∨
      ∀ i, carry T M E (x j) (v j) (x (j + 1)) i < v (j + 1) i) ∧
      carry T M E (x k) (v k) T o ≤ lossOdds E T o := by
  sorry

/-- One past age. -/
theorem one_age {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (v : σ → ℝ) :
    Possible T o M E x v ↔
      (v = 0 ∨ ∀ i, 0 < v i) ∧ carry T M E x v T o ≤ lossOdds E T o := by
  sorry

/-- Any proportions q at finitely many ages together, with totals as small as we like. -/
theorem any_proportions {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (h0 : 0 < E T o) (k : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T) (q : ℕ → σ → ℝ) (hq : ∀ j i, 0 < q j i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j ∧ ε j < δ) ∧ ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧
      SameLaw T o M E M' E' ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ i, lossOdds E' (x j) i = ε j * q j i := by
  sorry

/-- The cutoff is positive and finite, and it is the same if only one state is overloaded. -/
theorem cutoff_spec {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    0 < cutoff T o M E x ∧
    Tendsto (fun L : ℝ => carry T M E x (fun _ => L) T o) atTop (𝓝 (cutoff T o M E x)) ∧
    ∀ i, Tendsto (fun L : ℝ => carry T M E x (Pi.single i L) T o) atTop
      (𝓝 (cutoff T o M E x)) := by
  sorry

/-- Every positive vector of loss odds is possible exactly if the founder's odds reach the
cutoff. -/
theorem any_number {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    (∀ v : σ → ℝ, (∀ i, 0 < v i) → Possible T o M E x v) ↔
      cutoff T o M E x ≤ lossOdds E T o := by
  sorry

/-- Below the cutoff there is a sharp cap. R i is the limit if only state i has losses. The m i are
any positive weights, for example the expected numbers of surviving lineages at age x; then
∑ m i * v i is the expected number of lost lineages. The cap is reached only with one state. -/
theorem sharp_cap {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (h0 : 0 < E T o)
    (hc : lossOdds E T o < cutoff T o M E x) :
    ∃ R : σ → ℝ, (∀ i, 0 < R i ∧ ∀ r, 0 ≤ r →
        (carry T M E x (Pi.single i r) T o = lossOdds E T o ↔ r = R i)) ∧
      ∀ (m : σ → ℝ) (C : ℝ), (∀ i, 0 < m i) → IsGreatest (range fun i => m i * R i) C →
        IsLUB {n | ∃ v, Possible T o M E x v ∧ n = ∑ i, m i * v i} C ∧
        ((∃ v, Possible T o M E x v ∧ C = ∑ i, m i * v i) ↔ Subsingleton σ) := by
  sorry

/-- If the founder's chance of leaving survivors isn't known, nothing bounds the losses. -/
theorem unknown_survival {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (v : σ → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameGivenSurvival T o M E M' E' ∧
      ∀ i, lossOdds E' x i = v i := by
  sorry

/-- If all states have the same seen splitting rate b, every positive vector is possible exactly if
the founder leaves no survivors with probability at least exp(-∫ b). -/
theorem equal_splitting_rule {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (b : ℝ → ℝ)
    (hb : ∀ y ∈ Icc x T, ∀ i, seenSplit M E y i = b y) :
    (∀ v : σ → ℝ, (∀ i, 0 < v i) → Possible T o M E x v) ↔
      Real.exp (-∫ y in x..T, b y) ≤ E T o := by
  sorry

end LostTotals
