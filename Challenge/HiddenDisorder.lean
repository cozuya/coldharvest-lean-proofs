module
public import Mathlib
@[expose] public section
noncomputable section

namespace HiddenDisorder

open Filter
open scoped Classical Topology

/-- Two colourings of the same finite permutation systems, and one binary linear rule.
The rule reads an input vector at each port, whose position is specified by a word.
The root colour selects the linear map applied to the tuple of readings. -/
structure PairData where
  Name : Type
  Colour : Type
  InBit : Type
  OutBit : Type
  Port : Type
  Site : ℕ → Type
  finName : Fintype Name
  finColour : Fintype Colour
  finIn : Fintype InBit
  finOut : Fintype OutBit
  finPort : Fintype Port
  finSite : ∀ n, Fintype (Site n)
  inhabitedSite : ∀ n, Nonempty (Site n)
  step : ∀ n, Name → Equiv.Perm (Site n)
  colour : ∀ n, Bool → Site n → Colour
  portWord : Port → List (Name × Bool)
  row : Colour → (Port → InBit → ZMod 2) →ₗ[ZMod 2] (OutBit → ZMod 2)

attribute [instance] PairData.finName PairData.finColour PairData.finIn PairData.finOut
  PairData.finPort PairData.finSite PairData.inhabitedSite

/-- Number of sites on either side. -/
def siteCount (X : PairData) (n : ℕ) : ℕ := Fintype.card (X.Site n)

/-- Follow a word from left to right, with true indicating an inverse step. -/
def walk (X : PairData) (n : ℕ) (v : X.Site n) (w : List (X.Name × Bool)) : X.Site n :=
  w.foldl (fun u a => if a.2 then (X.step n a.1).symm u else X.step n a.1 u) v

/-- There is a walk of length at most r between the two sites. -/
def Within (X : PairData) (n r : ℕ) (u v : X.Site n) : Prop :=
  ∃ w : List (X.Name × Bool), w.length ≤ r ∧ walk X n u w = v

/-- A finite labelled observation records endpoint colours and all endpoint identifications. -/
abbrev View (X : PairData) (k : ℕ) :=
  (Fin k → X.Colour) × (Fin k → Fin k → Bool)

/-- The observation at a specified root for a specified list of words. -/
def viewAt (X : PairData) (n : ℕ) (i : Bool) {k : ℕ}
    (w : Fin k → List (X.Name × Bool)) (v : X.Site n) : View X k :=
  (fun a => X.colour n i (walk X n v (w a)),
   fun a b => decide (walk X n v (w a) = walk X n v (w b)))

/-- Average over a uniformly chosen site. -/
def rootMean (X : PairData) (n : ℕ) (f : X.Site n → ℝ) : ℝ :=
  (∑ v, f v) / (siteCount X n : ℝ)

/-- The two coloured rooted laws approach each other on every finite list of words.
The bound is uniform over all tests bounded by one. -/
def Matching (X : PairData) : Prop :=
  ∀ (k : ℕ) (w : Fin k → List (X.Name × Bool)) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ F : View X k → ℝ, (∀ p, |F p| ≤ 1) →
      |rootMean X n (fun v => F (viewAt X n false w v)) -
       rootMean X n (fun v => F (viewAt X n true w v))| ≤ ε

/-- The finite spin alphabet consists of all vectors of input bits. -/
abbrev Spin (X : PairData) := X.InBit → ZMod 2

/-- All spin configurations on a sample. -/
abbrev Config (X : PairData) (n : ℕ) := X.Site n → Spin X

/-- A vector of check results at every site. -/
abbrev Syndrome (X : PairData) (n : ℕ) := X.Site n → X.OutBit → ZMod 2

/-- Apply the same local parity rule at every site, using the indicated colouring. -/
def checks (X : PairData) (n : ℕ) (i : Bool) :
    Config X n →ₗ[ZMod 2] Syndrome X n where
  toFun x v := X.row (X.colour n i v) (fun j => x (walk X n v (X.portWord j)))
  map_add' x y := funext fun v =>
    map_add (X.row (X.colour n i v))
      (fun j => x (walk X n v (X.portWord j)))
      (fun j => y (walk X n v (X.portWord j)))
  map_smul' a x := funext fun v =>
    map_smul (X.row (X.colour n i v)) a
      (fun j => x (walk X n v (X.portWord j)))

/-- Number of independent binary solution coordinates. -/
def nullity (X : PairData) (n : ℕ) (i : Bool) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (checks X n i))

/-- Difference of nullities per site, subtracting in the reals. -/
def rankGap (X : PairData) (n : ℕ) : ℝ :=
  ((nullity X n false : ℝ) - (nullity X n true : ℝ)) / (siteCount X n : ℝ)

/-- On a growing length scale d, a syndrome in one d-ball is attainable if it is
attainable separately on every fixed R-ball. Each connected component has diameter at most Kd. -/
def LocalImage (X : PairData) : Prop :=
  ∃ (R K : ℕ) (d : ℕ → ℕ), 0 < K ∧ Tendsto d atTop atTop ∧
    ∀ᶠ n : ℕ in atTop,
      (∀ u v : X.Site n, (∃ r : ℕ, Within X n r u v) → Within X n (K * d n) u v) ∧
      ∀ (i : Bool) (y : Syndrome X n),
        (∃ v : X.Site n, ∀ u : X.Site n, y u ≠ 0 → Within X n (d n) v u) →
        (∀ v : X.Site n, ∃ x : Config X n,
          ∀ u : X.Site n, Within X n R v u → checks X n i x u = y u) →
        ∃ x : Config X n, checks X n i x = y

/-- On each bounded number of sites, an assignment passing the checks in a sufficiently
large fixed neighbourhood agrees there with a global zero-check configuration. -/
def LocalExtension (X : PairData) : Prop :=
  ∀ m : ℕ, ∃ L : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (i : Bool) (A : Finset (X.Site n)) (x : Config X n), A.card ≤ m →
      (∀ v ∈ A, ∀ u : X.Site n, Within X n L v u → checks X n i x u = 0) →
      ∃ z : Config X n, checks X n i z = 0 ∧ ∀ v ∈ A, z v = x v

/-- Count sites with a nonzero vector of check results, charging each site once. -/
def violations (X : PairData) (n : ℕ) (i : Bool) (x : Config X n) : ℕ :=
  (Finset.univ.filter (fun v => checks X n i x v ≠ 0)).card

/-- Temperature-one Boltzmann weight with finite penalty J at each violating site. -/
def weight (X : PairData) (n : ℕ) (i : Bool) (J : ℝ) (x : Config X n) : ℝ :=
  Real.exp (-(J * (violations X n i x : ℝ)))

/-- The partition function sums over all spin configurations. -/
def partition (X : PairData) (n : ℕ) (i : Bool) (J : ℝ) : ℝ :=
  ∑ x : Config X n, weight X n i J x

/-- Gibbs probability of an individual configuration. -/
def probability (X : PairData) (n : ℕ) (i : Bool) (J : ℝ) (x : Config X n) : ℝ :=
  weight X n i J x / partition X n i J

/-- Finite Gibbs expectation. -/
def expect (X : PairData) (n : ℕ) (i : Bool) (J : ℝ) (f : Config X n → ℝ) : ℝ :=
  ∑ x : Config X n, probability X n i J x * f x

/-- Shannon entropy of the whole configuration, in natural logarithms. -/
def entropy (X : PairData) (n : ℕ) (i : Bool) (J : ℝ) : ℝ :=
  -(∑ x : Config X n, probability X n i J x * Real.log (probability X n i J x))

/-- Difference in log partition functions divided by the common number of sites. -/
def pressureGap (X : PairData) (J : ℝ) (n : ℕ) : ℝ :=
  (Real.log (partition X n false J) - Real.log (partition X n true J)) /
    (siteCount X n : ℝ)

/-- Difference in Shannon entropies divided by the common number of sites. -/
def entropyGap (X : PairData) (J : ℝ) (n : ℕ) : ℝ :=
  (entropy X n false J - entropy X n true J) / (siteCount X n : ℝ)

/-- Expectation of a joint test of the typed labelled pattern and the endpoint spins. -/
def rootedSpinMean (X : PairData) (n : ℕ) (i : Bool) (J : ℝ) {k : ℕ}
    (w : Fin k → List (X.Name × Bool)) (F : View X k → (Fin k → Spin X) → ℝ) : ℝ :=
  rootMean X n fun v => expect X n i J fun x =>
    F (viewAt X n i w v) (fun a => x (walk X n v (w a)))

/-- The joint rooted pattern and spin laws approach each other in total variation
on every finite list of words, expressed by the uniform bound on tests. -/
def MatchingSpins (X : PairData) (J : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → List (X.Name × Bool)) (ε : ℝ), 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ F : View X k → (Fin k → Spin X) → ℝ,
      (∀ p s, |F p s| ≤ 1) →
      |rootedSpinMean X n false J w F - rootedSpinMean X n true J w F| ≤ ε

/-- A real observable bounded by one and determined by the spins on A. -/
def Observable (X : PairData) (n : ℕ) (A : Finset (X.Site n))
    (f : Config X n → ℝ) : Prop :=
  (∀ x, |f x| ≤ 1) ∧
    ∀ x y : Config X n, (∀ v ∈ A, x v = y v) → f x = f y

/-- Covariance in one finite Gibbs system. -/
def covariance (X : PairData) (n : ℕ) (i : Bool) (J : ℝ)
    (f g : Config X n → ℝ) : ℝ :=
  expect X n i J (fun x => f x * g x) - expect X n i J f * expect X n i J g

/-- One exponential rate works for every fixed support-size bound. A distance lower
bound D is valid if every walk joining the supports has length at least D. -/
def Clustering (X : PairData) (J : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (i : Bool) (A B : Finset (X.Site n)) (D : ℕ) (f g : Config X n → ℝ),
      A.card ≤ m → B.card ≤ m → Observable X n A f → Observable X n B g →
      (∀ a ∈ A, ∀ b ∈ B, ∀ w : List (X.Name × Bool),
        walk X n a w = b → D ≤ w.length) →
      |covariance X n i J f g| ≤ C * Real.exp (-(c * (D : ℝ)))

/-- Thermal conversion for a parity rule with local image and extension properties. -/
theorem thermal_of_local (X : PairData) (κ : ℝ)
    (hgrow : Tendsto (siteCount X) atTop atTop) (hmatch : Matching X)
    (him : LocalImage X) (hext : LocalExtension X)
    (hgap : Tendsto (rankGap X) atTop (𝓝 κ)) :
    ∃ J : ℝ, 0 < J ∧ MatchingSpins X J ∧ Clustering X J ∧
      Tendsto (pressureGap X J) atTop (𝓝 (κ * Real.log 2)) ∧
      Tendsto (entropyGap X J) atTop (𝓝 (κ * Real.log 2)) := by
  sorry

/-- Any positive hidden parity-nullity gap admits a finite-range thermal realization.
The new systems preserve the normalized nullity difference even before taking limits. -/
theorem hidden_entropy (X : PairData) (κ : ℝ) (hκ : 0 < κ)
    (hgrow : Tendsto (siteCount X) atTop atTop) (hmatch : Matching X)
    (hgap : Tendsto (rankGap X) atTop (𝓝 κ)) :
    ∃ Y : PairData, Tendsto (siteCount Y) atTop atTop ∧ Matching Y ∧
      (∀ n, rankGap Y n = rankGap X n) ∧ LocalImage Y ∧ LocalExtension Y ∧
      ∃ J : ℝ, 0 < J ∧ MatchingSpins Y J ∧ Clustering Y J ∧
        Tendsto (pressureGap Y J) atTop (𝓝 (κ * Real.log 2)) ∧
        Tendsto (entropyGap Y J) atTop (𝓝 (κ * Real.log 2)) := by
  sorry

end HiddenDisorder
