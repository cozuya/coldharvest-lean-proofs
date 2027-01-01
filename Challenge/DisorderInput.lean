module
public import Mathlib
public import HiddenDisorder
@[expose] public section
noncomputable section

namespace DisorderInput

open Filter HiddenDisorder
open scoped Classical Topology

/-- Vertices reachable from the root in at most the specified number of edges. -/
def ball {U : Type} (E : U → U → Prop) (x : U) : ℕ → Set U
  | 0 => {x}
  | r + 1 => {v | v ∈ ball E x r ∨ ∃ u ∈ ball E x r, E u v}

/-- Adjacency in the disjoint union of A-indexed copies of G. -/
def copyAdj {V : Type} (G : SimpleGraph V) (A : Type) (x y : V × A) : Prop :=
  G.Adj x.1 y.1 ∧ x.2 = y.2

/-- Rooted induced balls are isomorphic via a bijection of the ambient vertex sets.
The ambient sets in this application always have equal finite cardinality. -/
def BallMatch {U W : Type} (E : U → U → Prop) (D : W → W → Prop)
    (r : ℕ) (x : U) (y : W) : Prop :=
  ∃ e : U ≃ W, e x = y ∧
    (∀ u, u ∈ ball E x r ↔ e u ∈ ball D y r) ∧
    ∀ u ∈ ball E x r, ∀ v ∈ ball E x r, E u v ↔ D (e u) (e v)

/-- Roots whose radius-r balls disagree under a proposed pairing of uniform roots.
The witnessing isomorphism of balls may be different at each root. -/
def badRoots {U W : Type} [Fintype U] (E : U → U → Prop) (D : W → W → Prop)
    (r : ℕ) (p : U ≃ W) : Finset U :=
  Finset.univ.filter fun x => ¬ BallMatch E D r x (p x)

/-- Common local limit in the Cauchy formulation for rooted-ball frequencies.
Replicate each graph by the order of the other to give equally many roots.
The minimum fraction of unmatched ball types is their total variation distance. -/
def CommonLocalLimit {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Bool → SimpleGraph (V n)) : Prop :=
  ∀ (r : ℕ) (ε : ℝ), 0 < ε →
    ∃ M : ℕ, ∀ n ≥ M, ∀ m ≥ M,
      ∃ p : (V n × V m) ≃ (V m × V n),
        ((badRoots (copyAdj (G n false) (V m))
          (copyAdj (G m true) (V n)) r p).card : ℝ) ≤
          ε * (Fintype.card (V n × V m) : ℝ)

/-- Adjacency rank over the binary field, divided in the reals by the vertex count. -/
def normalizedAdjRank {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  ((G.adjMatrix (ZMod 2)).rank : ℝ) / (Fintype.card V : ℝ)

/-- Proposition prop:input. Equal-order subcubic graphs with a common local limit
and distinct limiting binary adjacency ranks give a one-bit matching parity system. -/
theorem input {V : ℕ → Type} [∀ n, Fintype (V n)]
    (G : ∀ n, Bool → SimpleGraph (V n)) (a₀ a₁ : ℝ)
    (hdeg : ∀ (n : ℕ) (i : Bool) (v : V n), (G n i).degree v ≤ 3)
    (hgrow : Tendsto (fun n => Fintype.card (V n)) atTop atTop)
    (hlocal : CommonLocalLimit G)
    (hrank₀ : Tendsto (fun n => normalizedAdjRank (G n false)) atTop (𝓝 a₀))
    (hrank₁ : Tendsto (fun n => normalizedAdjRank (G n true)) atTop (𝓝 a₁))
    (hlt : a₀ < a₁) :
    ∃ X : PairData, Fintype.card X.InBit = 1 ∧ Fintype.card X.OutBit = 1 ∧
      Tendsto (siteCount X) atTop atTop ∧ Matching X ∧
      Tendsto (rankGap X) atTop (𝓝 ((a₁ - a₀) / 2)) := by
  sorry

end DisorderInput
