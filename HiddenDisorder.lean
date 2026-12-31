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

/-! ## Walks and Gibbs weights on a set of charged sites -/
open Finset
variable {X : PairData} {n : ℕ} {i : Bool} {t : ℝ}
abbrev V (X : PairData) (n : ℕ) := X.Site n
abbrev Cfg (X : PairData) (n : ℕ) := Config X n
abbrev Wd (X : PairData) := List (X.Name × Bool)

lemma twice (x : Cfg X n) : x + x = 0 := by
  funext v j
  exact CharTwo.add_self_eq_zero _

def words (X : PairData) : ℕ → Finset (Wd X)
  | 0 => {[]}
  | r+1 => insert [] (univ.biUnion fun a : X.Name × Bool =>
      (words X r).image (List.cons a))

@[simp] lemma mem_words {w : Wd X} {r : ℕ} : w ∈ words X r ↔ w.length ≤ r := by
  induction r generalizing w with
  | zero => simp [words]
  | succ r ih => cases w <;> simp [words, ih]

variable {r s : ℕ} {u v w : V X n}

lemma stay (v : V X n) (r : ℕ) : Within X n r v v := ⟨[], Nat.zero_le _, rfl⟩

lemma Within.mono (a : Within X n r u v) (b : r ≤ s) : Within X n s u v := by
  obtain ⟨l,h,e⟩ := a
  exact ⟨l,h.trans b,e⟩

lemma Within.trans (a : Within X n r u v) (b : Within X n s v w) :
    Within X n (r+s) u w := by
  obtain ⟨l,h,rfl⟩ := a
  obtain ⟨k,g,rfl⟩ := b
  exact ⟨l++k, by simpa using Nat.add_le_add h g, by simp [walk]⟩

lemma Within.rev (a : Within X n r u v) : Within X n r v u := by
  obtain ⟨l,h,rfl⟩ := a
  induction l generalizing u r with
  | nil => exact stay _ _
  | cons a l ih =>
    have b : Within X n 1 (walk X n u [a]) u :=
      ⟨[(a.1,!a.2)], le_rfl, by cases a with | mk j z => cases z <;> simp [walk]⟩
    exact ((ih (u := walk X n u [a]) le_rfl).trans b).mono h

def around (A : Finset (V X n)) (r : ℕ) : Finset (V X n) :=
  A.biUnion fun v => (words X r).image (walk X n v)

@[simp] lemma mem_around {A : Finset (V X n)} :
    u ∈ around A r ↔ ∃ v ∈ A, Within X n r v u := by
  simp [around, Within]

lemma around_size (A : Finset (V X n)) (r : ℕ) :
    (around A r).card ≤ A.card * (words X r).card := by
  apply card_biUnion_le.trans
  simpa using sum_le_card_nsmul A
    (fun v => ((words X r).image (walk X n v)).card) (words X r).card
      (fun _ _ => card_image_le)

def wt (i : Bool) (t : ℝ) (U : Finset (V X n)) (x : Cfg X n) : ℝ :=
  ∏ v ∈ U, if checks X n i x v = 0 then 1 else Real.exp (-t)

lemma wt_pos (i : Bool) (t : ℝ) (U : Finset (V X n)) (x : Cfg X n) :
    0 < wt i t U x := by
  apply prod_pos
  intro v _
  split <;> positivity

lemma wt_full (i : Bool) (t : ℝ) (x : Cfg X n) :
    wt i t univ x = weight X n i t x := by
  unfold wt weight violations
  rw [← prod_filter_of_ne (p := fun v => checks X n i x v ≠ 0)
    (by intro v _ h; simp at h; exact h.1)]
  rw [prod_congr rfl (g := fun _ => Real.exp (-t)) (by
    intro v hv
    exact ite_eq_right (mem_filter.mp hv).2), prod_const, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Charge the sites in U and require the checks in S to vanish. -/
def zsum (i : Bool) (t : ℝ) (U S : Finset (V X n)) : ℝ :=
  ∑ x : Cfg X n with ∀ v ∈ S, checks X n i x v = 0, wt i t U x

def bits (X : PairData) : ℝ := Fintype.card (X.OutBit → ZMod 2)
lemma bits_pos (X : PairData) : 0 < bits X := by unfold bits; positivity

variable {U S : Finset (V X n)}

lemma zstep (h : v ∉ U) (S : Finset (V X n)) :
    zsum i t (insert v U) S = Real.exp (-t) * zsum i t U S +
      (1 - Real.exp (-t)) * zsum i t U (insert v S) := by
  unfold zsum
  simp only [sum_filter, mul_sum, ← sum_add_distrib, wt, prod_insert h, forall_mem_insert]
  apply sum_congr rfl
  intro x _
  split_ifs <;> first | ring1 | grind

/-- Imposing one more zero costs at most the size of the output alphabet.
In the unweighted case, translation embeds each nonempty fibre into the zero fibre.
The induction uses the two nonnegative terms of `zstep`. -/
lemma zbound (ht : 0 ≤ t) (U S : Finset (V X n)) (v : V X n) :
    zsum i t U S ≤ bits X * zsum i t U (insert v S) := by
  induction U using Finset.induction_on generalizing S with
  | empty =>
    let A := univ.filter fun x : Cfg X n => ∀ u ∈ S, checks X n i x u = 0
    let B := univ.filter fun x : Cfg X n => ∀ u ∈ insert v S, checks X n i x u = 0
    let f := fun x : Cfg X n => checks X n i x v
    have bound (b : X.OutBit → ZMod 2) : (A.filter fun x => f x = b).card ≤ B.card := by
      rcases (A.filter fun x => f x = b).eq_empty_or_nonempty with e | ⟨x,hx⟩
      · simp [e]
      obtain ⟨hx,e⟩ := mem_filter.mp hx
      apply card_le_card_of_injOn (fun y => y + x) _ (add_left_injective x).injOn
      intro y hy
      obtain ⟨hy,g⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      intro u hu
      rw [map_add, Pi.add_apply]
      rcases mem_insert.mp hu with rfl|hu
      · change f y + f x = 0
        rw [g,e]
        funext j
        exact CharTwo.add_self_eq_zero _
      rw [(mem_filter.mp hx).2 u hu, (mem_filter.mp hy).2 u hu, zero_add]
    have hh := sum_le_card_nsmul univ (fun b => (A.filter fun x => f x = b).card)
      B.card (fun b _ => bound b)
    rw [← card_eq_sum_card_fiberwise (show Set.MapsTo f (A : Set _) (↑(univ : Finset (X.OutBit → ZMod 2))) from fun _ _ => mem_univ _)] at hh
    simp only [zsum, wt, prod_empty, sum_const, nsmul_eq_mul, mul_one, bits]
    exact_mod_cast (show A.card ≤ Fintype.card (X.OutBit → ZMod 2) * B.card by simpa using hh)
  | @insert u U h ih =>
    rw [zstep h, zstep h, insert_comm u v S]
    have he : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    linarith only [mul_le_mul_of_nonneg_left (ih S) (Real.exp_pos (-t)).le,
      mul_le_mul_of_nonneg_left (ih (insert u S)) he]

def Z (i : Bool) (t : ℝ) (U : Finset (V X n)) : ℝ := ∑ x, wt i t U x
lemma Zpos (i : Bool) (t : ℝ) (U : Finset (V X n)) : 0 < Z i t U :=
  sum_pos (fun _ _ => wt_pos _ _ _ _) univ_nonempty

lemma remove (ht : 0 ≤ t) (hv : v ∉ U) :
    Z i t U ≤ bits X * Z i t (insert v U) := by
  have h := zbound (i := i) ht U ∅ v
  simp only [zsum, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true,
    insert_empty_eq, mem_singleton, forall_eq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (bits_pos X).le
  unfold Z
  rw [sum_filter]
  apply sum_le_sum
  intro x _
  split
  next e => simp [wt, prod_insert hv, e]
  next => exact (wt_pos ..).le

abbrev Duo (X : PairData) (n : ℕ) := Config X n × Config X n

def joint (i : Bool) (t : ℝ) (U S : Finset (V X n)) (p : Duo X n) :=
  wt i t U p.1 * wt i t S p.2

def occ (i : Bool) (x : Config X n) := univ.filter fun v => checks X n i x v ≠ 0

lemma joint_sum : ∑ p, joint i t U S p = Z i t U * Z i t S := by
  simp only [Fintype.sum_prod_type, joint, Z, sum_mul, mul_sum]
  exact sum_comm

/-- For a violation in the sum, at least one sample pays the penalty.
Removing the charge from both samples costs at most `bits X ^ 2` per site. -/
lemma rare (ht : 0 ≤ t) (I : Finset (V X n)) (hU : I ⊆ U) (hS : I ⊆ S) :
    (∑ p : Duo X n with I ⊆ occ i (p.1+p.2), joint i t U S p) ≤
      (Real.exp (-t) * bits X ^ 2) ^ I.card * (Z i t U * Z i t S) := by
  induction I using Finset.induction_on generalizing U S with
  | empty => simp [joint_sum]
  | @insert v I hv ih =>
    obtain ⟨hu,hU⟩ := insert_subset_iff.mp hU
    obtain ⟨hs,hS⟩ := insert_subset_iff.mp hS
    have hu' := remove (i := i) ht (notMem_erase v U)
    have hs' := remove (i := i) ht (notMem_erase v S)
    rw [insert_erase hu] at hu'
    rw [insert_erase hs] at hs'
    have g := ih (U := U.erase v) (S := S.erase v)
      (fun a ha => mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hv,hU ha⟩)
      (fun a ha => mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hv,hS ha⟩)
    apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left g (Real.exp_pos (-t)).le) _)
    · rw [sum_filter, mul_sum, sum_filter]
      apply sum_le_sum
      intro p _
      split
      next h =>
        obtain ⟨a,b⟩ := insert_subset_iff.mp h
        rw [ite_eq_left_iff.mpr (fun hn => (hn b).elim)]
        have e := (mem_filter.mp a).2
        rw [map_add, Pi.add_apply] at e
        unfold joint
        have he := Real.exp_le_one_iff.mpr (show -t ≤ 0 by linarith)
        have hp := wt_pos i t (U.erase v) p.1
        have hq := wt_pos i t (S.erase v) p.2
        conv_lhs =>
          arg 1; rw [← insert_erase hu, wt, prod_insert (notMem_erase _ _)]
        conv_lhs =>
          arg 2; rw [← insert_erase hs, wt, prod_insert (notMem_erase _ _)]
        unfold wt at hp hq ⊢
        split_ifs with c d
        · exact (e (by rw [c,d,zero_add])).elim
        · exact le_of_eq (by ring)
        · exact le_of_eq (by ring)
        · have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ Real.exp (-t) *
            wt i t (U.erase v) p.1 * wt i t (S.erase v) p.2 by exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hp.le) hq.le)
          unfold wt at hh
          linarith only [hh]
      next =>
        split
        case isFalse => simp
        exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (wt_pos ..).le (wt_pos ..).le)
    · rw [card_insert_of_notMem hv, pow_succ _ I.card]
      have h := mul_le_mul hu' hs' (Zpos ..).le (mul_nonneg (bits_pos _).le (Zpos ..).le)
      have b := mul_le_mul_of_nonneg_left h
        (show 0 ≤ Real.exp (-t) * (Real.exp (-t) * bits X ^ 2) ^ I.card by positivity)
      linarith only [b]

variable {h k L R d m : ℕ} {A B T : Finset (V X n)}

/-- Sets of vertices of simple paths of k vertices starting in S.
A filtered insertion at the head enforces distinctness. -/
def paths (h : ℕ) : ℕ → Finset (V X n) → Finset (Finset (V X n))
  | 0, _ => {∅}
  | k+1, S => S.biUnion fun v =>
    ((paths h k (around {v} h)).filter fun I => v ∉ I).image (insert v)

lemma paths_size (h k : ℕ) (S : Finset (V X n)) :
    (paths h k S).card ≤ (S.card+1) * ((words X h).card+1)^k := by
  induction k generalizing S with
  | zero => simp [paths]
  | succ k ih =>
    rw [paths, pow_succ, mul_comm (_ ^ k), ← mul_assoc, mul_assoc]
    refine card_biUnion_le.trans ?_
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ S.card))
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro v _
    apply card_image_le.trans
    apply (card_filter_le ..).trans
    apply (ih _).trans
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (by simpa using around_size {v} h) _)

lemma path_info {I : Finset (V X n)} (a : I ∈ paths h k S) :
    I.card = k ∧ I ⊆ around S (h*k) := by
  induction k generalizing S I with
  | zero => simp [paths] at a; simp [a]
  | succ k ih =>
    rw [paths] at a
    obtain ⟨v,hv,b⟩ := mem_biUnion.mp a
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp b
    obtain ⟨c,e⟩ := mem_filter.mp hJ
    obtain ⟨g,f⟩ := ih c
    refine ⟨by rw [card_insert_of_notMem e,g], insert_subset_iff.mpr
      ⟨mem_around.mpr ⟨v,hv,stay ..⟩, ?_⟩⟩
    intro u hu
    obtain ⟨w,hw,hu'⟩ := mem_around.mp (f hu)
    simp only [mem_around,mem_singleton,exists_eq_left] at hw
    exact mem_around.mpr ⟨v,hv,(hw.trans hu').mono (by rw [Nat.mul_succ, add_comm])⟩

def Good (h k : ℕ) (S T : Finset (V X n)) : Prop :=
  ∀ I ∈ paths h k S, ¬ I ⊆ T

def ClosedIn (h : ℕ) (T Q : Finset (V X n)) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ T, Within X n h u v → v ∈ Q

/-- If there is no occupied path of length k in vertices, the occupied seeds
lie in a bounded region closed under taking occupied neighbours. -/
lemma isolate (g : Good h k S T) :
    ∃ Q ⊆ around S (h*k), ClosedIn h T Q ∧ ∀ v ∈ S, v ∈ T → v ∈ Q := by
  induction k generalizing S T with
  | zero => exact (g ∅ (by simp [paths]) (empty_subset _)).elim
  | succ k ih =>
    have one (v : V X n) (hv : v ∈ S) :
        ∃ Q ⊆ around {v} (h*(k+1)), ClosedIn h T Q ∧ (v ∈ T → v ∈ Q) := by
      by_cases a : v ∈ T
      · have f : Good h k (around {v} h) (T.erase v) := by
          intro I hi b
          have c : v ∉ I := fun z => notMem_erase v T (b z)
          apply g (insert v I)
          · rw [paths]
            exact mem_biUnion.mpr ⟨v,hv,mem_image_of_mem _ (mem_filter.mpr ⟨hi,c⟩)⟩
          exact insert_subset_iff.mpr ⟨a,b.trans (erase_subset ..)⟩
        obtain ⟨Q,b,c,e⟩ := ih f
        refine ⟨insert v Q, ?_, ?_, fun _ => mem_insert_self ..⟩
        · intro u hu
          refine mem_around.mpr ⟨v,mem_singleton_self _,?_⟩
          rcases mem_insert.mp hu with rfl|hu
          · exact stay ..
          obtain ⟨w,hw,hu'⟩ := mem_around.mp (b hu)
          simp only [mem_around,mem_singleton,exists_eq_left] at hw
          exact (hw.trans hu').mono (by rw [Nat.mul_succ,add_comm])
        intro u hu w hw z
        by_cases y : w = v
        · exact mem_insert.mpr (.inl y)
        have j := mem_erase.mpr ⟨y,hw⟩
        apply mem_insert_of_mem
        rcases mem_insert.mp hu with rfl|hu
        · exact e w (mem_around.mpr ⟨_,mem_singleton_self _,z⟩) j
        exact c u hu w j z
      exact ⟨∅,empty_subset _, by simp [ClosedIn], by simp [a]⟩
    choose! Q b c e using one
    refine ⟨S.biUnion Q, ?_, ?_, fun v hv a => mem_biUnion.mpr ⟨v,hv,e v hv a⟩⟩
    · intro u hu
      obtain ⟨v,hv,z⟩ := mem_biUnion.mp hu
      have j := b v hv z
      simp only [mem_around,mem_singleton,exists_eq_left] at j
      exact mem_around.mpr ⟨v,hv,j⟩
    intro u hu w hw z
    obtain ⟨v,hv,y⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨v,hv,c v hv u y w hw z⟩

def ImageOK (X : PairData) (n R d : ℕ) : Prop :=
  ∀ (i : Bool) (y : Syndrome X n),
    (∃ v, ∀ u, y u ≠ 0 → Within X n d v u) →
    (∀ v, ∃ x : Config X n, ∀ u, Within X n R v u → checks X n i x u = y u) →
    ∃ x, checks X n i x = y

def ExtOK (X : PairData) (n m L : ℕ) : Prop :=
  ∀ (i : Bool) (A : Finset (V X n)) (x : Config X n), A.card ≤ m →
    (∀ v ∈ A, ∀ u, Within X n L v u → checks X n i x u = 0) →
    ∃ z, checks X n i z = 0 ∧ ∀ v ∈ A, z v = x v

/-- Add one seed at a time. Only the part of its region outside the previous
union needs a new filling. Closure prevents a check ball from crossing the cut
at two occupied sites. -/
lemma extract_part (im : ImageOK X n R d) (hr : 2*R ≤ h) (hd : h*k ≤ d)
    (x : Config X n) (g : Good h k S (occ i x)) :
    ∃ Q ⊆ around S (h*k), ClosedIn h (occ i x) Q ∧ (∀ v ∈ S, v ∈ occ i x → v ∈ Q) ∧
      ∃ z, ∀ u, checks X n i z u = if u ∈ Q then checks X n i x u else 0 := by
  cases k with
  | zero => exact (g ∅ (by simp [paths]) (empty_subset _)).elim
  | succ k =>
    have sub (A : Finset (V X n)) (a : A ⊆ S) : Good h (k+1) A (occ i x) := by
      intro I b
      apply g
      rw [paths] at b ⊢
      obtain ⟨v,hv,e⟩ := mem_biUnion.mp b
      exact mem_biUnion.mpr ⟨v,a hv,e⟩
    clear g
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, empty_subset _, by simp [ClosedIn], by simp, 0, by simp⟩
    | @insert v S hv ih =>
      obtain ⟨Q,b,c,e,z,hz⟩ := ih (fun A a => sub A (a.trans (subset_insert ..)))
      obtain ⟨P,f,j,l⟩ := isolate (sub {v} (by simp))
      have near (u) (a : u ∈ P) : Within X n (h*(k+1)) v u := by
        simpa using f a
      let y : Syndrome X n := fun u =>
        if u ∈ P ∧ u ∉ Q then checks X n i x u else 0
      have localY (o : V X n) : ∃ w, ∀ u, Within X n R o u → checks X n i w u = y u := by
        by_cases a : ∃ u, Within X n R o u ∧ y u ≠ 0
        · obtain ⟨u,hu,hy⟩ := a
          simp [y] at hy
          refine ⟨x, fun w hw => ?_⟩
          by_cases hw' : checks X n i x w = 0
          · simp [y,hw']
          have uw := (hu.rev.trans hw).mono (show R+R ≤ h by omega)
          have pw := j u hy.1 w (mem_filter.mpr ⟨mem_univ _,hw'⟩) uw
          have qw : w ∉ Q := fun b' => hy.2.1
            (c w b' u (mem_filter.mpr ⟨mem_univ _,hy.2.2⟩) uw.rev)
          simp [y,pw,qw]
        push Not at a
        exact ⟨0, fun u hu => by simp [a u hu]⟩
      obtain ⟨w,hw⟩ := im i y ⟨v, fun u hu => (near u (by
        by_contra a; simp [y,a] at hu)).mono hd⟩ localY
      refine ⟨P ∪ Q, ?_, ?_, ?_, w+z, ?_⟩
      · intro u hu
        rcases mem_union.mp hu with a|a
        · exact mem_around.mpr ⟨v,mem_insert_self ..,near u a⟩
        obtain ⟨r,hr',s⟩ := mem_around.mp (b a)
        exact mem_around.mpr ⟨r,mem_insert_of_mem hr',s⟩
      · intro u hu r hr' s
        exact mem_union.mpr ((mem_union.mp hu).imp (fun a => j u a r hr' s)
          (fun a => c u a r hr' s))
      · intro u hu a
        rcases mem_insert.mp hu with rfl|hu
        · exact mem_union_left _ (l _ (mem_singleton_self _) a)
        exact mem_union_right _ (e _ hu a)
      intro u
      rw [map_add,Pi.add_apply,hw,hz]
      by_cases a : u ∈ P <;> by_cases b' : u ∈ Q <;> simp [a,b',y]

def radius (X : PairData) := univ.sup fun j => (X.portWord j).length

lemma check_eq {x y : Config X n}
    (e : ∀ w, Within X n (radius X) v w → x w = y w) :
    checks X n i x v = checks X n i y v := by
  change X.row _ _ = X.row _ _
  congr 1
  funext j
  exact e _ ⟨X.portWord j,le_sup (f := fun j => (X.portWord j).length) (mem_univ j),rfl⟩

/-- A translation depending on the sum x exchanges spins on A, fixes B and
exchanges checks only at sites charged in both samples. -/
def Can (i : Bool) (U A B : Finset (V X n)) (x : Config X n) : Prop :=
  ∃ z : Config X n, (∀ u ∈ A, z u = x u) ∧ (∀ u ∈ B, z u = 0) ∧
    ∀ u, checks X n i z u = 0 ∨ u ∈ U ∧ checks X n i z u = checks X n i x u

lemma can_switch (im : ImageOK X n R d) (ex : ExtOK X n (m+m) L)
    (a : A.card ≤ m) (b : B.card ≤ m) (hr : 2*R ≤ h) (hd : h*k ≤ d)
    (sep : ∀ u ∈ A, ∀ v ∈ B, ¬Within X n (2*(L+radius X)+h*k) u v)
    (inside : around (around A L) (h*k) ⊆ U)
    (x : Config X n) (g : Good h k (around A L) (occ i x)) : Can i U A B x := by
  obtain ⟨Q,q,_,e,z,hz⟩ := extract_part im hr hd x g
  let P := around A (L+radius X)
  let y : Config X n := fun u => if u ∈ P then x u - z u else -z u
  have left (u) (hu : u ∈ A) (v) (hv : Within X n L u v) :
      checks X n i y v = 0 := by
    rw [check_eq (v := v) (x := y) (y := x-z) (fun w hw => ite_eq_left_iff.mpr
      (fun hn => (hn (mem_around.mpr ⟨u,hu,hv.trans hw⟩)).elim)),
      map_sub,Pi.sub_apply,hz]
    by_cases c : checks X n i x v = 0
    · simp [c]
    simp [e v (mem_around.mpr ⟨u,hu,hv⟩) (mem_filter.mpr ⟨mem_univ _,c⟩)]
  have away (u) (hu : u ∈ B) (v) (hv : Within X n (L+radius X) u v) : v ∉ P := by
    intro j
    obtain ⟨w,hw,k'⟩ := mem_around.mp j
    exact sep w hw u hu ((k'.trans hv.rev).mono (by omega))
  have right (u) (hu : u ∈ B) (v) (hv : Within X n L u v) :
      checks X n i y v = 0 := by
    have nq : v ∉ Q := by
      intro j
      obtain ⟨w,hw,k'⟩ := mem_around.mp (q j)
      obtain ⟨o,ho,ko⟩ := mem_around.mp hw
      exact sep o ho u hu (((ko.trans k').trans hv.rev).mono (by omega))
    rw [check_eq (v := v) (x := y) (y := -z) (fun w hw => by simp [y,away u hu w (hv.trans hw)]),
      map_neg,Pi.neg_apply,hz]
    simp [nq]
  obtain ⟨w,hw,hw'⟩ := ex i (A ∪ B) y ((card_union_le ..).trans (Nat.add_le_add a b))
    (fun u hu => (mem_union.mp hu).elim (left u) (right u))
  refine ⟨w+z, ?_, ?_, ?_⟩
  · intro u hu
    have j : u ∈ P := mem_around.mpr ⟨u,hu,stay ..⟩
    simp [hw' u (mem_union_left B hu),y,j]
  · intro u hu
    simp [hw' u (mem_union_right A hu),y,away u hu u (stay ..)]
  intro u
  rw [map_add,hw,zero_add,hz]
  split
  next j => exact .inr ⟨inside (q j),rfl⟩
  next => exact .inl rfl

def avg (i : Bool) (t : ℝ) (U : Finset (V X n)) (f : Config X n → ℝ) :=
  (∑ x, wt i t U x * f x) / Z i t U

lemma avg_full (f : Config X n → ℝ) : avg i t univ f = expect X n i t f := by
  simp only [avg, Z, wt_full, expect, probability, partition, sum_div,div_mul_eq_mul_div]

lemma avg_one : avg i t U (fun _ => 1) = 1 := by
  simpa [avg,Z] using div_self (Zpos i t U).ne'

lemma avg_bound {f : Config X n → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |avg i t U f| ≤ 1 := by
  rw [avg,abs_div,abs_of_pos (Zpos ..), div_le_iff₀ (Zpos ..),one_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro x _
  rw [abs_mul, abs_of_pos (wt_pos ..)]
  exact mul_le_of_le_one_right (wt_pos ..).le (hf x)

variable {f g : Config X n → ℝ}

def shift (p : Duo X n) (z : Config X n) : Duo X n := (p.1+z,p.2+z)

lemma preserve (p : Duo X n) (z : Config X n)
    (a : ∀ u, checks X n i z u = 0 ∨ u ∈ U ∧
      checks X n i z u = checks X n i (p.1+p.2) u) :
    joint i t univ U (shift p z) = joint i t univ U p := by
  let F := fun (x : Config X n) v => if checks X n i x v = 0 then (1:ℝ) else Real.exp (-t)
  have rep (x : Config X n) : wt i t U x = ∏ v, if v ∈ U then F x v else 1 := by
    rw [← prod_filter]
    simp [wt,F]
  unfold joint
  rw [rep,rep p.2]
  change (∏ v, F (p.1+z) v) * _ = (∏ v, F p.1 v) * _
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro u _
  rcases a u with e|⟨b,e⟩
  · simp [F,shift,map_add,e]
  · have j (x : Config X n) : checks X n i x u + checks X n i x u = 0 := by
      rw [← Pi.add_apply, ← map_add, twice,map_zero, Pi.zero_apply]
    rw [map_add,Pi.add_apply] at e
    simp only [shift,F,map_add,Pi.add_apply,b,ite_true,e]
    rw [← add_assoc, j, zero_add, add_left_comm, j, add_zero, mul_comm]

def fails (i : Bool) (U A B : Finset (V X n)) (p : Duo X n) :=
  ¬ Can i U A B (p.1+p.2)

/-- Cancel the good pairs in the integral of (f(x) - f(y)) g(x).
The same translation applied to both configurations preserves their sum,
so the choice of translation is unchanged on the return trip. -/
lemma compare_avg (hf : Observable X n A f) (hg : Observable X n B g)
    {c : ℝ} (hc : (∑ p with fails i U A B p, joint i t univ U p) ≤
      c * (Z i t (univ : Finset (V X n)) * Z i t U)) :
    |expect X n i t (fun x => f x * g x) - avg i t U f * expect X n i t g| ≤ 2*c := by
  let W := joint i t univ U
  let H := fun p : Duo X n => W p * ((f p.1 - f p.2) * g p.1)
  let P := fun p => fails i U A B p
  have choiceZ (x : Config X n) : ∃ z : Config X n, Can i U A B x →
      (∀ u ∈ A, z u = x u) ∧ (∀ u ∈ B, z u = 0) ∧
      ∀ u, checks X n i z u = 0 ∨ u ∈ U ∧ checks X n i z u = checks X n i x u := by
    by_cases a : Can i U A B x
    · obtain ⟨z,b⟩ := a
      exact ⟨z,fun _ => b⟩
    exact ⟨0,fun h => (a h).elim⟩
  choose z hz using choiceZ
  let τ := fun p : Duo X n => shift p (z (p.1+p.2))
  have es (p) : (τ p).1 + (τ p).2 = p.1 + p.2 := by
    simp only [τ,shift,add_add_add_comm p.1 _ p.2, twice,add_zero]
  have inv : Function.Involutive τ := by
    intro p
    change shift (τ p) (z ((τ p).1+(τ p).2)) = p
    rw [es]
    simp [τ,shift,add_assoc,twice]
  have cancel : (∑ p with ¬ P p, H p) = 0 := by
    suffices e : (∑ p with ¬ P p, H p) = -(∑ p with ¬ P p, H p) by linarith
    rw [← sum_neg_distrib,sum_filter,sum_filter]
    apply Fintype.sum_bijective τ inv.bijective
    intro p
    have ep : P (τ p) = P p := by unfold P fails; rw [es]
    rw [ep]
    split
    next a =>
      obtain ⟨b,c',e⟩ := hz _ (not_not.mp a)
      have e1 : f (τ p).1 = f p.2 := hf.2 _ _ (fun u hu => by
        change (p.1+z (p.1+p.2)) u = _
        rw [Pi.add_apply,b u hu,← Pi.add_apply,← add_assoc,twice,zero_add])
      have e2 : f (τ p).2 = f p.1 := hf.2 _ _ (fun u hu => by
        change (p.2+z (p.1+p.2)) u = _
        rw [Pi.add_apply,b u hu,← Pi.add_apply,add_left_comm,twice,add_zero])
      have e3 : g (τ p).1 = g p.1 := hg.2 _ _ (fun u hu => by simp [τ,shift,c' u hu])
      have e4 : W (τ p) = W p := preserve p _ e
      unfold H
      rw [e1,e2,e3,e4]
      ring
    rfl
  have est : |∑ p, H p| ≤ 2*c * (Z i t (univ : Finset (V X n)) * Z i t U) := by
    rw [← sum_filter_add_sum_filter_not univ P, cancel,add_zero,mul_assoc]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2))
    rw [mul_sum]
    apply sum_le_sum
    intro p _
    have hw : 0 < W p := mul_pos (wt_pos ..) (wt_pos ..)
    have e := (abs_sub ..).trans (add_le_add (hf.1 p.1) (hf.1 p.2))
    rw [show H p = _ from rfl, abs_mul,abs_of_pos hw,abs_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hg.1 _)).trans
      (by linarith)) hw.le
  rw [← avg_full, ← avg_full]
  unfold avg
  have hU := Zpos i t U
  have hV := Zpos i t (univ : Finset (V X n))
  apply (mul_le_mul_iff_left₀ (mul_pos hV hU)).mp
  convert est using 1
  conv_lhs => arg 2; rw [← abs_of_pos (mul_pos hV hU)]
  rw [← abs_mul]
  congr 1
  field_simp
  simp only [H,W,joint,Fintype.sum_prod_type,Z]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  ring

def cost (X : PairData) (h : ℕ) (t : ℝ) :=
  ((words X h).card + 1 : ℝ) * (Real.exp (-t) * bits X ^ 2)

def scale (X : PairData) (L m : ℕ) : ℝ :=
  (m : ℝ) * (words X L).card + 1

lemma comparison (im : ImageOK X n R d) (ex : ExtOK X n (m+m) L)
    (ht : 0 ≤ t) (low : cost X h t ≤ Real.exp (-1))
    (a : A.card ≤ m) (b : B.card ≤ m) (hr : 2*R ≤ h) (hd : h*k ≤ d)
    (sep : ∀ u ∈ A, ∀ v ∈ B, ¬Within X n (2*(L+radius X)+h*k) u v)
    (inside : around (around A L) (h*k) ⊆ U)
    (hf : Observable X n A f) (hg : Observable X n B g) :
    |expect X n i t (fun x => f x * g x) - avg i t U f * expect X n i t g| ≤
      2*(scale X L m * Real.exp (-(k:ℝ))) := by
  apply compare_avg hf hg
  let P := paths h k (around A L)
  let W := joint i t univ U
  let z := Z i t (univ : Finset (V X n)) * Z i t U
  have zp : 0 < z := mul_pos (Zpos ..) (Zpos ..)
  have wp (p) : 0 ≤ W p := mul_nonneg (wt_pos ..).le (wt_pos ..).le
  calc
    _ ≤ ∑ I ∈ P, ∑ p : Duo X n with I ⊆ occ i (p.1+p.2), W p := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro p _
      have nn (I : Finset (V X n)) (_ : I ∈ P) :
          0 ≤ if I ⊆ occ i (p.1+p.2) then W p else 0 := by split; exact wp _; exact le_rfl
      split
      next j =>
        have ng : ¬ Good h k (around A L) (occ i (p.1+p.2)) :=
          fun g => j (can_switch im ex a b hr hd sep inside _ g)
        unfold Good at ng
        push Not at ng
        obtain ⟨I,hi,e⟩ := ng
        exact le_trans (le_of_eq (ite_eq_left_iff.mpr (fun hn => (hn e).elim)).symm)
          (single_le_sum nn hi)
      next => exact sum_nonneg nn
    _ ≤ P.card • ((Real.exp (-t)*bits X^2)^k*z) := by
      apply sum_le_card_nsmul
      intro I hi
      obtain ⟨e,b'⟩ := path_info hi
      rw [← e]
      exact rare ht I (subset_univ _) (b'.trans inside)
    _ ≤ scale X L m * Real.exp (-(k:ℝ)) * z := by
      have size : (P.card : ℝ) ≤ scale X L m * ((words X h).card + 1 : ℝ)^k := by
        unfold scale
        exact_mod_cast (paths_size h k (around A L)).trans
          (Nat.mul_le_mul_right _ (Nat.add_le_add_right ((around_size A L).trans
            (Nat.mul_le_mul_right _ a)) 1))
      rw [nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ zp.le
      apply (mul_le_mul_of_nonneg_right size (by positivity :
        0 ≤ (Real.exp (-t) * bits X ^ 2)^k)).trans
      rw [mul_assoc,← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
      simpa [cost,← Real.exp_nat_mul] using pow_le_pow_left₀
        (show 0 ≤ cost X h t by unfold cost; positivity) low k

/-- Bundle the eventual geometric estimates with a common penalty threshold. -/
structure Reg (X : PairData) (J : ℝ) where
  R : ℕ
  K : ℕ
  d : ℕ → ℕ
  pos : 0 < K
  grow : Tendsto d atTop atTop
  ok : ∀ᶠ n in atTop, (∀ u v : V X n, (∃ r, Within X n r u v) →
      Within X n (K * d n) u v) ∧ ImageOK X n R (d n)
  ext : ∀ m, ∃ L, ∀ᶠ n in atTop, ExtOK X n (m+m) L
  temp : 0 < J
  low : ∀ t, J ≤ t → cost X (2*R+1) t ≤ Real.exp (-1)

lemma regular (him : LocalImage X) (hext : LocalExtension X) :
    ∃ J, Nonempty (Reg X J) := by
  obtain ⟨R,K,d,hK,g,o⟩ := him
  let a := ((words X (2*R+1)).card + 1 : ℝ) * bits X ^ 2
  refine ⟨max 1 (1 + Real.log a), ⟨⟨R,K,d,hK,g,o,fun m => hext (m+m),
    lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩⟩⟩
  intro t ht
  have ha : 0 < a := by unfold a; have := bits_pos X; positivity
  have e := (le_max_right ..).trans ht
  rw [show cost X (2*R+1) t = a * Real.exp (-t) by unfold cost a; ring,
    ← Real.exp_log ha,← Real.exp_add,Real.exp_le_exp]
  linarith

lemma far_can (sep : ∀ u ∈ A, ∀ v ∈ B, ¬∃ r, Within X n r u v)
    (x : Config X n) : Can i univ A B x := by
  let P := fun v => ∃ u ∈ A, ∃ r, Within X n r u v
  have cl (v w) (hv : P v) (e : Within X n (radius X) v w) : P w := by
    obtain ⟨u,hu,r,g⟩ := hv
    exact ⟨u,hu,_,g.trans e⟩
  let z : Config X n := fun v => if P v then x v else 0
  refine ⟨z, fun u hu => by simp [z,show P u from ⟨u,hu,0,stay ..⟩], ?_, ?_⟩
  · intro v hv
    have a : ¬ P v := fun ⟨u,hu,e⟩ => sep u hu v hv e
    simp [z,a]
  intro v
  by_cases a : P v
  · exact .inr ⟨mem_univ _,check_eq (fun w e => by simp [z,cl v w a e])⟩
  left
  rw [check_eq (x := z) (v := v) (y := 0) (fun w e => by
    simp [z,show ¬ P w from fun b => a (cl w v b e.rev)]),map_zero,Pi.zero_apply]

variable {J : ℝ}

lemma cluster (reg : Reg X J) : Clustering X J := by
  let h := 2*reg.R+1
  let M := h*reg.K
  have hp : 0 < h := by unfold h; omega
  have mp : 0 < M := Nat.mul_pos hp reg.pos
  let c : ℝ := (M : ℝ)⁻¹
  have cp : 0 < c := by unfold c; positivity
  have cm : c * (M : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨c,cp,?_⟩
  intro m
  obtain ⟨L,el⟩ := reg.ext m
  let p := 2*(L+radius X)+1
  let a := scale X L m
  have ha : 1 ≤ a := by unfold a scale; simp; positivity
  have ap : 0 < a := by linarith
  refine ⟨2*a*Real.exp (c*p+1),by positivity,?_⟩
  filter_upwards [reg.ok,el] with n ok ex
  intro i A B D f g hA hB hf hg sep
  let k := (D-p)/M
  have up : D ≤ p+(k+1)*M := by
    have e : D-p < (k+1)*M := (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self k)
    omega
  have bound : 2*(a*Real.exp (-(k:ℝ))) ≤
      2*a*Real.exp (c*p+1)*Real.exp (-(c*D)) := by
    rw [← mul_assoc, mul_assoc (2*a) (Real.exp _), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have b : (D:ℝ) ≤ p+((k:ℝ)+1)*M := by exact_mod_cast up
    have e := mul_le_mul_of_nonneg_left b cp.le
    linarith only [e,cm,congrArg (fun x : ℝ => x * k) cm]
  apply le_trans _ bound
  unfold covariance
  rw [← avg_full (f := f)]
  by_cases far : ∀ u ∈ A, ∀ v ∈ B, ¬∃ r, Within X n r u v
  · apply compare_avg hf hg
    have no (p : Duo X n) : ¬fails i univ A B p := not_not.mpr (far_can far _)
    simp [no]
    have := Zpos i J (univ : Finset (V X n))
    positivity
  by_cases small : D < p
  · have ek : k = 0 := by simp [k,Nat.sub_eq_zero_of_le small.le]
    apply compare_avg hf hg
    rw [ek,Nat.cast_zero,neg_zero,Real.exp_zero,mul_one]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun _ _ _ => mul_nonneg (wt_pos ..).le (wt_pos ..).le))
    change (∑ p : Duo X n, joint i J univ univ p) ≤ _
    rw [joint_sum]
    exact le_mul_of_one_le_left (mul_nonneg (Zpos ..).le (Zpos ..).le) ha
  push Not at far
  obtain ⟨u,hu,v,hv,e⟩ := far
  obtain ⟨w,hw,ew⟩ := ok.1 u v e
  have dmax := (sep u hu v hv w ew).trans hw
  have q : k*M ≤ D-p := Nat.div_mul_le_self ..
  have hd : h*k ≤ reg.d n := by
    apply le_of_mul_le_mul_right _ reg.pos
    rw [mul_comm h,mul_assoc,mul_comm (reg.d n)]
    exact q.trans ((Nat.sub_le ..).trans dmax)
  have l : h*k ≤ D-p := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right h reg.pos)).trans q
  apply comparison ok.2 ex reg.temp.le (reg.low J le_rfl) hA hB
    (Nat.le_succ _) hd _ (subset_univ _) hf hg
  rintro u hu v hv ⟨w,hw,ew⟩
  have := sep u hu v hv w ew
  unfold p at small l
  unfold h at l
  omega

variable {j : Bool} {J : ℝ}

lemma extend_pair {α β : Type} [Finite β] (f g : α → β)
    (e : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ σ : Equiv.Perm β, ∀ a, σ (f a) = g a := by
  let l := fun a : Set.range f => a.property.choose
  have hl (a) : f (l a) = a.val := a.property.choose_spec
  have hg : Function.Injective (fun a => g (l a)) := by
    intro a b h
    exact Subtype.ext (by rw [← hl,← hl b]; exact (e ..).mpr h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : Set.range f => a.val)
    _ Subtype.val_injective hg
  exact ⟨σ,fun a => (hσ (Set.rangeFactorization f a)).trans ((e ..).mp (hl _))⟩

def scan (X : PairData) (r : ℕ) : Fin (Fintype.card (words X r)) → Wd X :=
  fun a => ((Fintype.equivFin (words X r)).symm a).val

lemma scans {l : Wd X} (hl : l.length ≤ r) : ∃ a, scan X r a = l := by
  exact ⟨Fintype.equivFin (words X r) ⟨l,mem_words.mpr hl⟩, by simp [scan]⟩

def value (i : Bool) (v : V X n) (w : Fin m → Wd X)
    (F : View X m → (Fin m → Spin X) → ℝ) (x : Config X n) :=
  F (viewAt X n i w v) (fun a => x (walk X n v (w a)))

/-- A permutation extending the correspondence of observed endpoints reindexes
the full configuration sum, including all spins outside the charged ball. -/
lemma local_same {w : Fin m → Wd X} (hw : ∀ a, (w a).length ≤ r)
    (F : View X m → (Fin m → Spin X) → ℝ)
    (e : viewAt X n i (scan X (r+radius X)) u =
      viewAt X n j (scan X (r+radius X)) v) :
    avg i t (around {u} r) (value i u w F) =
      avg j t (around {v} r) (value j v w F) := by
  let l := scan X (r+radius X)
  obtain ⟨σ,hσ⟩ := extend_pair (fun a => walk X n u (l a)) (fun a => walk X n v (l a))
    (fun a b => by
      have j' := congrArg (fun p => p.2 a b) e
      simpa [viewAt,l,decide_eq_decide] using j')
  have fixw (a : Wd X) (ha : a.length ≤ r+radius X) :
      σ (walk X n u a) = walk X n v a ∧
      X.colour n i (walk X n u a) = X.colour n j (walk X n v a) := by
    obtain ⟨b,rfl⟩ := scans ha
    exact ⟨hσ b,congrArg (fun p => p.1 b) e⟩
  have fw (a) := fixw (w a) ((hw a).trans (Nat.le_add_right ..))
  have ev : viewAt X n i w u = viewAt X n j w v := by
    refine Prod.ext (funext fun a => (fw a).2) ?_
    funext a b
    simp only [viewAt,← (fw a).1,← (fw b).1,σ.injective.eq_iff]
  let E : Equiv.Perm (Config X n) := σ.arrowCongr (Equiv.refl _)
  have spin (x : Config X n) (a : Wd X) (ha : a.length ≤ r+radius X) :
      E x (walk X n v a) = x (walk X n u a) := by
    rw [← (fixw a ha).1]
    simp [E]
  have same (x) : wt i t (around {u} r) x = wt j t (around {v} r) (E x) := by
    apply prod_bij (fun a _ => σ a) _ (fun _ _ _ _ e => σ.injective e)
    · intro b hb
      simp only [mem_around,mem_singleton,exists_eq_left] at hb
      obtain ⟨a,ha,rfl⟩ := hb
      exact ⟨_,mem_around.mpr ⟨_,mem_singleton_self _,a,ha,rfl⟩,
        (fixw a (ha.trans (Nat.le_add_right ..))).1⟩
    · intro b hb
      simp only [mem_around,mem_singleton,exists_eq_left] at hb
      obtain ⟨a,ha,rfl⟩ := hb
      obtain ⟨ea,ca⟩ := fixw a (ha.trans (Nat.le_add_right ..))
      rw [ea]
      have z : checks X n i x (walk X n u a) = checks X n j (E x) (walk X n v a) := by
        change X.row _ _ = X.row _ _
        rw [ca]
        congr 1
        funext b
        have g := spin x (a ++ X.portWord b) (by
          rw [List.length_append]
          exact Nat.add_le_add ha (le_sup (f := fun j => (X.portWord j).length) (mem_univ b)))
        simpa [walk] using g.symm
      rw [z]
    · intro b hb
      simp only [mem_around,mem_singleton,exists_eq_left] at hb ⊢
      obtain ⟨a,ha,rfl⟩ := hb
      exact ⟨a,ha,(fixw a (ha.trans (Nat.le_add_right ..))).1.symm⟩
  unfold avg Z
  congr 1
  · apply Fintype.sum_equiv E
    intro x
    rw [same, value,value,ev]
    congr 2
    funext a
    exact (spin x _ ((hw a).trans (Nat.le_add_right ..))).symm
  exact Fintype.sum_equiv E _ _ same

lemma site_pos (X : PairData) (n : ℕ) : 0 < (siteCount X n : ℝ) := by
  unfold siteCount
  positivity

lemma mean_close {f g : V X n → ℝ} {c : ℝ} (h : ∀ v, |f v - g v| ≤ c) :
    |rootMean X n f - rootMean X n g| ≤ c := by
  rw [rootMean,rootMean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (site_pos ..),
    div_le_iff₀ (site_pos ..),mul_comm]
  exact (abs_sum_le_sum_abs ..).trans (by
    simpa [siteCount] using sum_le_card_nsmul univ _ c (fun v _ => h v))

lemma factor_test {α β : Type} (f : α → β) (g : α → ℝ) (a : ∀ x, |g x| ≤ 1)
    (b : ∀ x y, f x = f y → g x = g y) :
    ∃ G : β → ℝ, (∀ y, |G y| ≤ 1) ∧ ∀ x, G (f x) = g x := by
  have h (y : β) : ∃ r : ℝ, |r| ≤ 1 ∧ ∀ x, f x = y → r = g x := by
    by_cases c : ∃ x, f x = y
    · obtain ⟨x,rfl⟩ := c
      exact ⟨_,a x,fun z e => b x z e.symm⟩
    exact ⟨0,by simp,fun z e => (c ⟨z,e⟩).elim⟩
  choose G hG using h
  exact ⟨G,fun y => (hG y).1,fun x => (hG _).2 x rfl⟩

def Uniform (X : PairData) (J : ℝ) : Prop :=
  ∀ (m : ℕ) (w : Fin m → Wd X) (ε : ℝ), 0 < ε →
    ∀ᶠ n in atTop, ∀ t, J ≤ t → ∀ F : View X m → (Fin m → Spin X) → ℝ,
      (∀ p s, |F p s| ≤ 1) →
      |rootedSpinMean X n false t w F - rootedSpinMean X n true t w F| ≤ ε

lemma uniform_match (reg : Reg X J) (hm : Matching X) : Uniform X J := by
  intro m w ε he
  obtain ⟨L,el⟩ := reg.ext m
  let h := 2*reg.R+1
  have lim : Tendsto (fun k : ℕ => 2*(scale X L m * Real.exp (-(k:ℝ)))) atTop (𝓝 0) := by
    simpa using (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (scale X L m)).const_mul 2)
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  let l := univ.sup fun a => (w a).length
  let r := l+L+h*k
  have len (a) : (w a).length ≤ l := le_sup (f := fun a => (w a).length) (mem_univ a)
  have len' (a) : (w a).length ≤ r := (len a).trans (by unfold r; omega)
  let W := scan X (r+radius X)
  filter_upwards [reg.ok,el,reg.grow.eventually (eventually_ge_atTop (h*k)),
    hm _ W (ε/2) (by positivity)] with n ok ex hd match'
  intro t ht F hf
  let P := fun p : Bool × V X n => viewAt X n p.1 W p.2
  let G := fun p : Bool × V X n => avg p.1 t (around {p.2} r) (value p.1 p.2 w F)
  obtain ⟨H,hh,eh⟩ := factor_test P G (fun _ => avg_bound (fun _ => hf ..))
    (fun _ _ e => local_same len' F e)
  have approx (i : Bool) : |rootedSpinMean X n i t w F -
      rootMean X n (fun v => H (viewAt X n i W v))| ≤ ε/4 := by
    apply mean_close
    intro v
    rw [show H (viewAt X n i W v) = _ from eh (i,v)]
    let A := univ.image fun a => walk X n v (w a)
    have size : A.card ≤ m := card_image_le.trans (by simp)
    have inside : around (around A L) (h*k) ⊆ around {v} r := by
      intro u hu
      obtain ⟨b,hb,hbu⟩ := mem_around.mp hu
      obtain ⟨c,hc,hcb⟩ := mem_around.mp hb
      obtain ⟨a,_,rfl⟩ := mem_image.mp hc
      have e : Within X n l v (walk X n v (w a)) := ⟨_,len a,rfl⟩
      exact mem_around.mpr ⟨v,mem_singleton_self _,(e.trans hcb).trans hbu⟩
    have obs : Observable X n A (value i v w F) := by
      refine ⟨fun _ => hf ..,fun x y e => ?_⟩
      exact congrArg (F _) (funext fun a => e _ (mem_image_of_mem _ (mem_univ a)))
    have one : Observable X n ∅ (fun _ => 1) := ⟨by simp,by simp⟩
    have j := comparison (i := i) ok.2 ex (reg.temp.le.trans ht) (reg.low t ht)
      size (by simp) (Nat.le_succ _) hd (by simp) inside obs one
    have e1 : expect X n i t (fun _ => 1) = 1 := by rw [← avg_full,avg_one]
    simp only [mul_one,e1] at j
    exact j.trans hk.le
  have f := abs_le.mp (approx false)
  have g := abs_le.mp (approx true)
  have a := abs_le.mp (match' H hh)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {J : ℝ}

lemma z_nonneg (S U : Finset (V X n)) : 0 ≤ zsum i t U S :=
  sum_nonneg (fun _ _ => (wt_pos ..).le)

/-- Remove charges successively while requiring zeros at the removed sites. -/
lemma z_upper (ht : 0 ≤ t) (U S : Finset (V X n)) :
    zsum i t U S ≤ (1+bits X * Real.exp (-t))^U.card * zsum i t ∅ (U ∪ S) := by
  induction U using Finset.induction_on generalizing S with
  | empty => simp
  | @insert v U hv ih =>
    have hb := bits_pos X
    rw [zstep hv,card_insert_of_notMem hv,insert_union,← union_insert,
      pow_succ, mul_comm (_ ^ U.card),mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (insert v S)) (by positivity :
      0 ≤ 1 + bits X * Real.exp (-t)))
    linarith only [mul_le_mul_of_nonneg_left (zbound (i := i) ht U S v)
      (Real.exp_pos (-t)).le, mul_nonneg (Real.exp_pos (-t)).le
      (z_nonneg (i := i) (t := t) (insert v S) U)]

lemma z_zero (U : Finset (V X n)) :
    zsum i t U univ = (2:ℝ) ^ nullity X n i := by
  let K := LinearMap.ker (checks X n i)
  have card : (univ.filter (fun x : Config X n => ∀ v ∈ univ, checks X n i x v = 0)).card =
      Fintype.card K := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun x => by simp [K,funext_iff])
  have h : Fintype.card K = 2 ^ nullity X n i := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]; rfl
  unfold zsum
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (by
    intro x hx
    apply prod_eq_one
    intro v _
    exact ite_eq_left_iff.mpr (fun hn => (hn ((mem_filter.mp hx).2 v (mem_univ _))).elim)),
    sum_const,nsmul_eq_mul,mul_one,card,h]
  norm_cast

lemma part_pos (X : PairData) (n : ℕ) (i : Bool) (t : ℝ) : 0 < partition X n i t := by
  simpa [Z,wt_full,partition] using Zpos i t (univ : Finset (V X n))

lemma free_bounds (ht : 0 ≤ t) :
    0 ≤ Real.log (partition X n i t) - (nullity X n i : ℝ)*Real.log 2 ∧
    Real.log (partition X n i t) - (nullity X n i : ℝ)*Real.log 2 ≤
      siteCount X n * (bits X * Real.exp (-t)) := by
  have lo : (2:ℝ)^nullity X n i ≤ partition X n i t := by
    rw [← z_zero (t := t) univ, zsum, partition]
    simp only [wt_full]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => (Real.exp_pos _).le)
  have hi := z_upper (i := i) ht (univ : Finset (V X n)) ∅
  rw [union_empty,z_zero] at hi
  have hid : zsum i t (univ : Finset (V X n)) ∅ = partition X n i t := by
    simp [zsum,wt_full,partition]
  rw [hid] at hi
  have b := bits_pos X
  have l := Real.log_le_log (by positivity) lo
  have u := Real.log_le_log (part_pos ..) hi
  rw [Real.log_pow] at l
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at u
  refine ⟨sub_nonneg.mpr l, (sub_le_iff_le_add.mpr u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (by simpa [siteCount] using Real.log_le_sub_one_of_pos
              (show 0 < 1 + bits X * Real.exp (-t) by positivity)) (site_pos X n).le

lemma tail_bound (ht : 0 ≤ t) (n : ℕ) (X : PairData) :
    |pressureGap X t n - rankGap X n * Real.log 2| ≤ bits X * Real.exp (-t) := by
  rw [pressureGap,rankGap,div_mul_eq_mul_div,← sub_div,abs_div,
    abs_of_pos (site_pos ..), div_le_iff₀ (site_pos ..)]
  have f := free_bounds (X := X) (n := n) (i := false) ht
  have g := free_bounds (X := X) (n := n) (i := true) ht
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def energy (X : PairData) (n : ℕ) (i : Bool) (t : ℝ) :=
  expect X n i t (fun x => (violations X n i x : ℝ))

def delta (X : PairData) (n : ℕ) (t : ℝ) :=
  (energy X n false t - energy X n true t) / siteCount X n

lemma delta_small (un : Uniform X J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, J ≤ t → |delta X n t| ≤ ε := by
  let m := Fintype.card (Option X.Port)
  let E := Fintype.equivFin (Option X.Port)
  let w : Fin m → Wd X := fun a => (E.symm a).elim [] X.portWord
  let F : View X m → (Fin m → Spin X) → ℝ := fun p s =>
    if X.row (p.1 (E none)) (fun j => s (E (some j))) ≠ 0 then 1 else 0
  have hv (n : ℕ) (t : ℝ) (i : Bool) :
      rootedSpinMean X n i t w F = energy X n i t / siteCount X n := by
    unfold rootedSpinMean rootMean energy expect
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← mul_sum]
    unfold violations
    dsimp only
    rw [← sum_boole]
    apply congrArg
    apply sum_congr rfl
    intro v _
    simp [F,viewAt,w,checks,walk]; split <;> simp_all only [not_true_eq_false,ite_false,ite_true,not_false_eq_true]
  filter_upwards [un m w ε he] with n h t ht
  have b := h t ht F (by intro p s; unfold F; split <;> simp)
  rw [hv,hv,← sub_div] at b
  exact b

lemma deriv_free (X : PairData) (n : ℕ) (i : Bool) (t : ℝ) :
    HasDerivAt (fun s => Real.log (partition X n i s)) (-energy X n i t) t := by
  have e (x : Config X n) : HasDerivAt (fun s => weight X n i s x)
      (-(weight X n i t x * (violations X n i x : ℝ))) t := by
    simpa [weight] using (((hasDerivAt_id' t).mul_const
      (violations X n i x : ℝ)).neg.exp)
  have j := (HasDerivAt.fun_sum (u := univ) (fun x _ => e x)).log (part_pos X n i t).ne'
  simpa only [energy,expect,probability,div_mul_eq_mul_div,← sum_div, sum_neg_distrib,
    neg_div,partition] using j

lemma deriv_gap (X : PairData) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => pressureGap X s n) (-delta X n t) t := by
  simpa only [pressureGap,delta,neg_sub_neg,← neg_div,neg_sub,Pi.sub_apply] using
    ((deriv_free X n false t).sub (deriv_free X n true t)).div_const (siteCount X n : ℝ)

lemma entropy_id (X : PairData) (n : ℕ) (i : Bool) (t : ℝ) :
    entropy X n i t = Real.log (partition X n i t) + t * energy X n i t := by
  have e : ∑ x, probability X n i t x = 1 := by
    unfold probability
    rw [← sum_div]
    exact div_self (part_pos ..).ne'
  unfold entropy energy expect
  have hp (x) : Real.log (probability X n i t x) =
      -(t * (violations X n i x : ℝ)) - Real.log (partition X n i t) := by
    rw [probability,weight,Real.log_div (Real.exp_pos _).ne' (part_pos ..).ne', Real.log_exp]
  conv_rhs => lhs; rw [← one_mul (Real.log _), ← e]
  simp only [hp, sum_mul,mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  ring

/-- Use the derivative on a fixed finite interval and the uniform tail estimate
at its upper endpoint. The endpoint is chosen before the sample size. -/
lemma pressure_limit {κ : ℝ} (un : Uniform X J)
    (gap : Tendsto (rankGap X) atTop (𝓝 κ)) :
    Tendsto (pressureGap X J) atTop (𝓝 (κ * Real.log 2)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have e : 0 < ε/4 := by positivity
  have lim : Tendsto (fun t : ℝ => bits X * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (bits X)
  obtain ⟨T,hT,hJ,h0⟩ := ((lim.eventually (gt_mem_nhds e)).and
    ((eventually_gt_atTop J).and (eventually_ge_atTop (0:ℝ)))).exists
  have p := sub_pos.mpr hJ
  filter_upwards [delta_small un (div_pos e p),
    Metric.tendsto_nhds.mp (gap.mul_const (Real.log 2)) _ e] with n h g
  obtain ⟨t,ht,j⟩ := exists_hasDerivAt_eq_slope (fun t => pressureGap X t n)
    (fun t => -delta X n t) hJ (fun t _ => (deriv_gap X n t).continuousAt.continuousWithinAt)
    (fun t _ => deriv_gap X n t)
  have a := h t ht.1.le
  rw [← abs_neg, j, abs_div,abs_of_pos p,div_le_div_iff_of_pos_right p] at a
  rw [Real.dist_eq] at g ⊢
  have b := tail_bound h0 n X
  change bits X * Real.exp (-T) < ε/4 at hT
  change |rankGap X n * Real.log 2 - κ * Real.log 2| < ε/4 at g
  obtain ⟨a₁,a₂⟩ := abs_le.mp a
  obtain ⟨b₁,b₂⟩ := abs_le.mp b
  obtain ⟨g₁,g₂⟩ := abs_lt.mp g
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma entropy_limit {κ : ℝ} (un : Uniform X J)
    (gap : Tendsto (rankGap X) atTop (𝓝 κ)) :
    Tendsto (entropyGap X J) atTop (𝓝 (κ * Real.log 2)) := by
  have d : Tendsto (fun n => delta X n J) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [delta_small un (half_pos he)] with n h
    simpa [Real.dist_eq] using (h J le_rfl).trans_lt (half_lt_self he)
  have l := (pressure_limit un gap).add (d.const_mul J)
  rw [mul_zero,add_zero] at l
  apply l.congr'
  filter_upwards with n
  simp only [entropyGap,pressureGap,delta,entropy_id]
  ring
/-- Thermal conversion for a parity rule with local image and extension properties. -/
theorem thermal_of_local (X : PairData) (κ : ℝ)
    (hgrow : Tendsto (siteCount X) atTop atTop) (hmatch : Matching X)
    (him : LocalImage X) (hext : LocalExtension X)
    (hgap : Tendsto (rankGap X) atTop (𝓝 κ)) :
    ∃ J : ℝ, 0 < J ∧ MatchingSpins X J ∧ Clustering X J ∧
      Tendsto (pressureGap X J) atTop (𝓝 (κ * Real.log 2)) ∧
      Tendsto (entropyGap X J) atTop (𝓝 (κ * Real.log 2)) := by
  -- The local scale in him already tends to infinity.
  clear hgrow
  obtain ⟨J,⟨reg⟩⟩ := regular him hext
  have un := uniform_match reg hmatch
  refine ⟨J, reg.temp, ?_, cluster reg, pressure_limit un hgap, entropy_limit un hgap⟩
  intro k w ε he
  filter_upwards [un k w ε he] with n h
  exact h J le_rfl

namespace Aux
abbrev F := ZMod 2
variable {Q : Type} {G : Q → Q → Prop} {o u v w : Q} {l r d : ℕ}

/-- Reachability in at most the indicated number of steps in the auxiliary graph. -/
inductive Near (G : Q → Q → Prop) (o : Q) : ℕ → Q → Prop
  | here (r : ℕ) : Near G o r o
  | step {r : ℕ} {u v : Q} : Near G o r u → G u v → Near G o (r+1) v

lemma Near.mono (e : Near G o r v) (h : r ≤ l) : Near G o l v := by
  induction e generalizing l with
  | here => exact .here _
  | step _ b ih =>
    cases l with
    | zero => omega
    | succ => exact .step (ih (by omega)) b

lemma Near.trans (a : Near G o r v) (b : Near G v l u) : Near G o (r+l) u := by
  induction b with
  | here => exact a.mono (by omega)
  | step _ e ih => exact .step ih e

lemma Near.rev (s : ∀ x y, G x y → G y x) (a : Near G o r v) : Near G v r o := by
  induction a with
  | here => exact .here _
  | @step r u v _ e ih =>
    rw [Nat.add_comm]
    exact (Near.step (.here 0) (s _ _ e)).trans ih

variable [Fintype Q]

def nbr (G : Q → Q → Prop) (u : Q) := univ.filter (G u)
def ball (G : Q → Q → Prop) (o : Q) (r : ℕ) := univ.filter (Near G o r)
@[simp] lemma mem_nbr : v ∈ nbr G u ↔ G u v := by simp [nbr]
@[simp] lemma mem_ball : v ∈ ball G o r ↔ Near G o r v := by simp [ball]

lemma volume (h : ∀ v, (nbr G v).card ≤ 7) (o : Q) (r : ℕ) :
    (ball G o r).card ≤ 8^r := by
  induction r with
  | zero =>
    rw [pow_zero,card_le_one_iff]
    simp only [mem_ball]
    intro a b ha hb
    cases ha; cases hb; rfl
  | succ r ih =>
    have sub : ball G o (r+1) ⊆ (ball G o r).biUnion fun z => insert z (nbr G z) := by
      intro v hv
      apply mem_biUnion.mpr
      cases mem_ball.mp hv with
      | here => exact ⟨_,mem_ball.mpr (.here _),mem_insert_self ..⟩
      | step e a => exact ⟨_,mem_ball.mpr e,mem_insert_of_mem (mem_nbr.mpr a)⟩
    rw [pow_succ]
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right 8 ih)
    simpa using sum_le_card_nsmul (ball G o r) (fun z => (insert z (nbr G z)).card)
      8 (fun z _ => (card_insert_le ..).trans (Nat.add_le_add_right (h z) 1))

omit [Fintype Q]
def link (G : Q → Q → Prop) (a b x y : Q) :=
  G x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)

lemma split_path {a b : Q} (e : Near (link G a b) o r v) :
    Near G o r v ∨ (Near G o r a ∧ Near G b r v) ∨ (Near G o r b ∧ Near G a r v) := by
  induction e with
  | here => exact .inl (.here _)
  | @step r u v _ j ih =>
    rcases j with j|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rcases ih with h|⟨h,k⟩|⟨h,k⟩
      · exact .inl (.step h j)
      · exact .inr (.inl ⟨h.mono (by omega),.step k j⟩)
      · exact .inr (.inr ⟨h.mono (by omega),.step k j⟩)
    · rcases ih with h|⟨h,k⟩|⟨h,k⟩
      · exact .inr (.inl ⟨h.mono (by omega),.here _⟩)
      · exact .inr (.inl ⟨h.mono (by omega),.here _⟩)
      · exact .inl (h.mono (by omega))
    · rcases ih with h|⟨h,k⟩|⟨h,k⟩
      · exact .inr (.inr ⟨h.mono (by omega),.here _⟩)
      · exact .inl (h.mono (by omega))
      · exact .inr (.inr ⟨h.mono (by omega),.here _⟩)

/-- Prescribed edge differences at the vertices of one ball can be realized
by a single potential. Reversing a difference preserves it in characteristic two. -/
def Fit (G : Q → Q → Prop) (d : ℕ) :=
  ∀ o (f : Q → Q → F), (∀ x y, f x y = f y x) → (∀ x, f x x = 0) →
    ∃ p : Q → F, ∀ x y, Near G o d x → G x y → p x - p y = f x y

/-- An added edge with separated endpoints can split a new ball across two old
balls. Adjust the potential on the far side by a constant to fit this edge. -/
lemma glue (s : ∀ x y, G x y → G y x) (fit : Fit G d) {a b : Q}
    (far : ¬Near G a (3*d+3) b) (oa : Near G o d a)
    (f : Q → Q → F) (sym : ∀ x y, f x y = f y x) (loop : ∀ x, f x x = 0) :
    ∃ p : Q → F, ∀ x y, Near (link G a b) o d x → link G a b x y → p x - p y = f x y := by
  obtain ⟨p,hp⟩ := fit o f sym loop
  obtain ⟨q,hq⟩ := fit b f sym loop
  have dis (v) (h : Near G o (d+1) v) : ¬ Near G b (d+1) v := fun j =>
    far (((oa.rev s).trans h |>.trans (j.rev s)).mono (by omega))
  let P := fun x => Near G o (d+1) x
  let z := fun x => if P x then p x else q x + (p a - q b - f a b)
  have za (x) (h : Near G o (d+1) x) : z x = p x := ite_eq_left h
  have zb (x) (h : Near G b (d+1) x) : z x = q x + (p a - q b - f a b) :=
    ite_eq_right (fun e => dis x e h)
  refine ⟨z,fun x y hx xy => ?_⟩
  rcases xy with g|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases split_path hx with h|⟨_,h⟩|⟨h,_⟩
    · rw [za x (h.mono (by omega)),za y (.step h g),hp _ _ h g]
    · rw [zb x (h.mono (by omega)),zb y (.step h g), add_sub_add_right_eq_sub,hq _ _ h g]
    · exact (dis _ (h.mono (by omega)) (.here _)).elim
  · rw [za _ (oa.mono (by omega)),zb _ (.here _)]
    ring
  · rw [za _ (oa.mono (by omega)),zb _ (.here _),sym x y]
    have minus (a : F) : -a = a := neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero _)
    linear_combination minus (f y x)

lemma fit_link (s : ∀ x y, G x y → G y x) (fit : Fit G d) {a b : Q}
    (far : ¬Near G a (3*d+3) b) : Fit (link G a b) d := by
  intro o f sym loop
  by_cases oa : Near G o d a
  · exact glue s fit far oa f sym loop
  by_cases ob : Near G o d b
  · have e : link G a b = link G b a := by funext x y; simp [link,or_comm]
    rw [e]
    exact glue s fit (fun h => far (h.rev s)) ob f sym loop
  obtain ⟨p,hp⟩ := fit o f sym loop
  refine ⟨p,fun x y hx h => ?_⟩
  have e : Near G o d x := (split_path hx).resolve_right
    (by rintro (⟨h,_⟩|⟨h,_⟩); exact oa h; exact ob h)
  rcases h with h|⟨rfl,_⟩|⟨rfl,_⟩
  · exact hp x y e h
  · exact (oa e).elim
  exact (ob e).elim

variable {q : ℕ} [NeZero q]
def par (x : Fin q) : Fin q := ⟨x.val / 2, by omega⟩

def solveTree (f : Fin q → F) (x : Fin q) : F :=
  if _h : x = 0 then f x else f x + solveTree f (par x)
termination_by x.val
decreasing_by have := Fin.val_zero (n := q); simp [par]; omega

lemma treeSolve (f : Fin q → F) : ∃! p : Fin q → F,
    ∀ x, (if x = 0 then p x else p x - p (par x)) = f x := by
  let go := solveTree f
  have ok (x : Fin q) : (if x = 0 then go x else go x - go (par x)) = f x := by
    unfold go; rw [solveTree]
    by_cases h : x = 0 <;> simp [h]
  refine ⟨go,ok,?_⟩
  intro p hp
  funext x
  induction x using WellFounded.induction (measure (fun z : Fin q => z.val)).wf with
  | h x ih =>
    have a := hp x
    have b := ok x
    by_cases c : x = 0
    · simpa [c] using a.trans b.symm
    have e := ih (par x) (by change x.val/2 < x.val; have := Fin.val_zero (n := q); omega)
    simpa [c,e] using a.trans b.symm

def edges (S : Finset (Fin q)) (a : Fin q → Fin q) (x y : Fin q) :=
  par x = y ∨ par y = x ∨ (x ∈ S ∧ a x = y) ∨ (y ∈ S ∧ a y = x)

omit [NeZero q] in
lemma edges_sym (S : Finset (Fin q)) (a : Fin q → Fin q) (x y) :
    edges S a x y → edges S a y x := by unfold edges; tauto

lemma treeFit (d) (a : Fin q → Fin q) : Fit (edges ∅ a) d := by
  intro o f sym loop
  obtain ⟨p,hp,_⟩ := treeSolve (fun x => f x (par x))
  have h (x : Fin q) : p x - p (par x) = f x (par x) := by
    by_cases z : x = 0
    · subst x
      have j : par (0 : Fin q) = 0 := Fin.ext (by simp [par])
      simp [j,loop]
    simpa [z] using hp x
  refine ⟨p,fun x y _ e => ?_⟩
  simp [edges] at e
  rcases e with rfl|rfl
  · exact h x
  rw [sym, ← h,← neg_sub,neg_eq_of_add_eq_zero_right (CharTwo.add_self_eq_zero _)]

def light (S : Finset (Fin q)) (a : Fin q → Fin q) :=
  ∀ x, (S.filter fun y => a y = x).card ≤ 2

omit [NeZero q] in
lemma degree {S : Finset (Fin q)} {a : Fin q → Fin q} (ha : light S a) (x) :
    (nbr (edges S a) x).card ≤ 7 := by
  let C := univ.filter fun y : Fin q => par y = x
  have c : C.card ≤ 2 := by
    rw [← card_range 2]
    apply card_le_card_of_injOn (fun z => z.val % 2)
    · intro z _; exact mem_range.mpr (Nat.mod_lt _ (by decide))
    intro z hz w hw e
    have g := congrArg Fin.val (mem_filter.mp hz).2
    have j := congrArg Fin.val (mem_filter.mp hw).2
    simp [par] at g j
    change z.val%2 = w.val%2 at e
    omega
  have b : nbr (edges S a) x ⊆ insert (par x) (insert (a x) (C ∪
      S.filter fun y => a y = x)) := by
    intro y hy
    simp [C]
    rw [mem_nbr,edges] at hy
    grind
  apply (card_le_card b).trans
  have e := card_union_le C (S.filter fun y => a y = x)
  specialize ha x
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (by omega)) 1)

def clean (S : Finset (Fin q)) (a : Fin q → Fin q) :=
  ∀ x ∈ S, par x ≠ a x ∧ par (a x) ≠ x ∧ a x ≠ x ∧ (a x ∈ S → a (a x) ≠ x)

/-- Start with the parent edges. At each insertion avoid the large ball and
the vertices already used twice as destinations. -/
lemma greedy (d : ℕ) (big : 2*8^(3*d+3) < q) (S : Finset (Fin q)) :
    ∃ a : Fin q → Fin q, light S a ∧ clean S a ∧ Fit (edges S a) d := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id,by simp [light],by simp [clean],treeFit _ _⟩
  | @insert v S hv ih =>
    obtain ⟨a,ha,c,h⟩ := ih
    let G := edges S a
    let counts := fun x => (S.filter fun y => a y = x).card
    let B := univ.filter fun x => 2 ≤ counts x
    have b : B.card*2 ≤ q := by
      have j : ∑ x, counts x = S.card := by
        exact (card_eq_sum_card_fiberwise (show Set.MapsTo a (↑S) (↑(univ : Finset (Fin q)))
          from fun _ _ => mem_univ _)).symm
      have g : ∑ _ ∈ B, 2 ≤ ∑ x, counts x :=
        (sum_le_sum (fun x (hx : x ∈ B) => (mem_filter.mp hx).2)).trans
          (sum_le_sum_of_subset (subset_univ _))
      rw [j,sum_const,smul_eq_mul] at g
      exact g.trans (by simpa using card_le_univ S)
    have size := volume (degree ha) v (3*d+3)
    obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card
      (show (B ∪ ball G v (3*d+3)).card < (univ : Finset (Fin q)).card by
        apply (card_union_le ..).trans_lt
        rw [card_univ,Fintype.card_fin]; unfold G; omega)
    simp only [mem_union,mem_ball,not_or] at hu
    have far := hu.2
    have low : counts u < 2 := lt_of_not_ge (fun e => hu.1 (mem_filter.mpr ⟨mem_univ _,e⟩))
    have ne : v ≠ u := by rintro rfl; exact far (.here _)
    have notedge : ¬ edges S a v u := fun e => far ((Near.step (.here 0) e).mono (by omega))
    let a' := Function.update a v u
    have av : a' v = u := by simp [a']
    have rest (x) (hx : x ∈ S) : a' x = a x := Function.update_of_ne (ne_of_mem_of_not_mem hx hv) ..
    refine ⟨a',?_,?_,?_⟩
    · intro x
      have e : S.filter (fun y => a' y = x) = S.filter (fun y => a y = x) :=
        filter_congr (fun y hy => by rw [rest _ hy])
      rw [filter_insert,e,av]
      split
      next eq =>
        subst x
        exact (card_insert_le ..).trans (show counts u+1 ≤ 2 by omega)
      next => exact ha x
    · intro x hx
      unfold edges at notedge
      rcases mem_insert.mp hx with rfl|hx
      · rw [av]
        grind
      rw [rest x hx]
      obtain ⟨a1,a2,a3,a4⟩ := c x hx
      refine ⟨a1,a2,a3,?_⟩
      intro hx'
      rcases mem_insert.mp hx' with e|e
      · rw [e,av]; grind
      rw [rest _ e]
      exact a4 e
    have eq : edges (insert v S) a' = link (edges S a) v u := by
      funext x y
      simp only [edges,link,mem_insert]
      grind
    rw [eq]
    exact fit_link (edges_sym S a) h far

lemma depth {l : ℕ} (a : Fin q → Fin q) (x : Fin q) (h : x.val < 2^l) :
    Near (edges univ a) 0 l x := by
  induction l generalizing x with
  | zero =>
    have e : x = 0 := Fin.ext (by simp at h; simpa using h)
    subst x; exact .here _
  | succ l ih =>
    apply Near.step (u := par x) _ (.inr (.inl rfl))
    apply ih
    simp only [par]
    rw [pow_succ] at h
    omega

omit [NeZero q] in
lemma par_drop (x : Fin q) : (par x).val ≤ x.val := Nat.div_le_self ..

omit [NeZero q] in
lemma par_pair {x y : Fin q} (e : par x = y) (f : par y = x) : x = y :=
  Fin.ext (by have a : y.val ≤ x.val := e ▸ par_drop x
              have b : x.val ≤ y.val := f ▸ par_drop y
              omega)

def diff (a : Fin q → Fin q) (p : Fin q → F) (x : Fin q) : Bool → F
  | false => if x = 0 then p x else p x - p (par x)
  | true => p x - p (a x)

lemma onto_ball {a : Fin q → Fin q} (c : clean univ a) (h : Fit (edges univ a) d)
    (o : Fin q) (y : Fin q → Bool → F) :
    ∃ p, ∀ x, Near (edges univ a) o d x → diff a p x = y x := by
  let f := fun x z => if x = z then (0:F) else if par x = z then y x false else
    if par z = x then y z false else if a x = z then y x true else
    if a z = x then y z true else 0
  have sym (x z) : f x z = f z x := by
    have e := c x (mem_univ _)
    have j := c z (mem_univ _)
    simp only [mem_univ,true_implies] at e j
    unfold f
    have := @par_pair q x z
    grind
  obtain ⟨p,hp⟩ := h o f sym (by simp [f])
  refine ⟨fun x => p x + (y 0 false - p 0),fun x hx => ?_⟩
  funext b
  cases b with
  | false =>
    by_cases e : x = 0
    · subst x; simp [diff]
    have j : x ≠ par x := by
      intro l
      have ep := congrArg Fin.val l
      have := Fin.val_zero (n := q)
      simp only [par] at ep
      omega
    simpa [diff,e,f,j] using hp x (par x) hx (.inl rfl)
  | true =>
    obtain ⟨e,j,l,_⟩ := c x (mem_univ _)
    simpa [diff,f,l.symm,e,j] using hp x (a x) hx (.inr (.inr (.inl ⟨mem_univ _,rfl⟩)))
end Aux
namespace Aux
variable {Q : Type} [Fintype Q] {G : Q → Q → Prop}

/-- Each endpoint of a directed edge meets at most fourteen directed edges. -/
abbrev Ink := Fin 29

def incident (G : Q → Q → Prop) (x : Q) :=
  ((nbr G x).image fun y => (x,y)) ∪ ((nbr G x).image fun y => (y,x))

lemma paint (sym : ∀ x y, G x y → G y x) (deg : ∀ x, (nbr G x).card ≤ 7) (S : Finset (Q × Q)) (ok : ∀ e ∈ S, G e.1 e.2) :
    ∃ c : Q × Q → Ink, ∀ e ∈ S, ∀ f ∈ S, f ∈ incident G e.1 ∪ incident G e.2 →
      e ≠ f → c e ≠ c f ∧ c f ≠ c e := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert e S he ih =>
    obtain ⟨c,hc⟩ := ih (fun e h => ok e (mem_insert_of_mem h))
    have b (x : Q) : (incident G x).card ≤ 14 :=
      (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans (deg x))
        (card_image_le.trans (deg x)))
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show ((incident G e.1 ∪ incident G e.2).image c).card < (univ : Finset Ink).card by
        apply card_image_le.trans_lt
        apply (card_union_le ..).trans_lt
        apply (Nat.add_le_add (b _) (b _)).trans_lt
        decide)
    refine ⟨Function.update c e j,?_⟩
    intro x hx y hy g ne
    suffices m : Function.update c e j x ≠ Function.update c e j y from ⟨m,m.symm⟩
    rcases mem_insert.mp hx with rfl|hx
    · rw [Function.update_self,Function.update_of_ne ne.symm]
      exact fun f => hj (mem_image.mpr ⟨y,g,f.symm⟩)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hx he)]
    rcases mem_insert.mp hy with rfl|hy
    · rw [Function.update_self]
      apply fun h => hj (mem_image.mpr ⟨x,?_,h⟩)
      have gx := ok x hx
      have gy := sym _ _ gx
      simp [incident,Prod.ext_iff] at g ⊢
      grind
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hy he)]
    exact (hc x hx y hy g ne).1

lemma perms (sym : ∀ x y, G x y → G y x) (deg : ∀ x, (nbr G x).card ≤ 7) :
    ∃ σ : Ink → Equiv.Perm Q, (∀ x y, G x y → ∃ j, σ j x = y) ∧
      (∀ j x, σ j x = x ∨ G x (σ j x)) ∧ ∀ j x, σ j (σ j x) = x := by
  obtain ⟨c,hc⟩ := paint sym deg (univ.filter fun e => G e.1 e.2)
    (fun _ h => (mem_filter.mp h).2)
  let P := fun j x y => G x y ∧ (c (x,y) = j ∨ c (y,x) = j)
  have unique (j x y z) (hy : P j x y) (hz : P j x z) : y = z := by
    by_contra h
    have b (e f : Q × Q) (he : G e.1 e.2) (hf : G f.1 f.2)
        (a : f ∈ incident G e.1 ∪ incident G e.2) (ne : e ≠ f) : c e ≠ c f :=
      (hc _ (mem_filter.mpr ⟨mem_univ _,he⟩) _ (mem_filter.mpr ⟨mem_univ _,hf⟩) a ne).1
    obtain ⟨gy,ey⟩ := hy
    obtain ⟨gz,ez⟩ := hz
    rcases ey with ey|ey <;> rcases ez with ez|ez
    · exact b (x,y) (x,z) gy gz (by simp [incident,gz]) (by simp [h]) (ey.trans ez.symm)
    · exact b (x,y) (z,x) gy (sym _ _ gz) (by simp [incident,gz]) (by grind) (ey.trans ez.symm)
    · exact b (y,x) (x,z) (sym _ _ gy) gz (by simp [incident,gz]) (by grind) (ey.trans ez.symm)
    exact b (y,x) (z,x) (sym _ _ gy) (sym _ _ gz) (by simp [incident,gz]) (by simp [h])
      (ey.trans ez.symm)
  let f := fun j x => if e : ∃ y, P j x y then e.choose else x
  have act (j x y) (a : P j x y) : f j x = y := by
    unfold f
    split
    next h => exact unique j x _ y h.choose_spec a
    next h => exact (h ⟨y,a⟩).elim
  have step (j x) : f j x = x ∨ P j x (f j x) := by
    unfold f
    split
    next h => exact .inr h.choose_spec
    next => exact .inl rfl
  have inv (j x) : f j (f j x) = x := by
    rcases step j x with h|⟨a,b⟩
    · rw [h,h]
    exact act _ _ _ ⟨sym _ _ a,b.symm⟩
  exact ⟨fun j => ⟨f j,f j,inv j,inv j⟩,fun x y g => ⟨c (x,y),act _ _ _ ⟨g,.inl rfl⟩⟩,
    fun j x => (step j x).imp_right And.left,inv⟩
end Aux

namespace Aux
open Matrix
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def RightOn (M : Matrix B A F) (s : B → Prop) :=
  ∃ P : Matrix A B F, ∀ x : B → F, ∀ b, s b → (M *ᵥ (P *ᵥ x)) b = x b

def LeftOn (M : Matrix B A F) (s : A → Prop) :=
  ∃ P : Matrix A B F, ∀ x : A → F, (∀ a, ¬s a → x a = 0) → P *ᵥ (M *ᵥ x) = x

lemma right_on (M : Matrix B A F) (s : B → Prop)
    (h : ∀ y : B → F, ∃ x, ∀ b, s b → (M *ᵥ x) b = y b) : RightOn M s := by
  let L : (A → F) →ₗ[F] (Subtype s → F) :=
    LinearMap.pi fun b => (LinearMap.proj b.val).comp M.mulVecLin
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨x,hx⟩ := h (fun b => if hb : s b then y ⟨b,hb⟩ else 0)
    exact ⟨x,funext fun b => (hx b b.property).trans (dite_eq_left b.property)⟩
  obtain ⟨P,hp⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let r : (B → F) →ₗ[F] (Subtype s → F) := LinearMap.pi fun b => LinearMap.proj b.val
  refine ⟨LinearMap.toMatrix' (P.comp r), fun y b hb => ?_⟩
  rw [← Matrix.toLin'_apply,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  exact congrFun (LinearMap.congr_fun hp (r y)) ⟨b,hb⟩

lemma left_on (M : Matrix B A F) (h : Function.Injective M.mulVecLin) (s : A → Prop) :
    LeftOn M s := by
  obtain ⟨P,hp⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  refine ⟨LinearMap.toMatrix' P,fun x _ => ?_⟩
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  exact LinearMap.congr_fun hp x

lemma dual_right {M : Matrix B A F} {s : B → Prop} (h : RightOn M s) :
    LeftOn Mᵀ s := by
  obtain ⟨P,hp⟩ := h
  refine ⟨Pᵀ,fun x hx => ?_⟩
  rw [mulVec_mulVec,← transpose_mul]
  have id' (b) (hb : s b) (j) : (M*P) b j = if b = j then 1 else 0 := by
    have z := hp (Pi.single j 1) b hb
    rw [mulVec_mulVec,mulVec_single] at z
    simpa [Pi.single_apply] using z
  funext j
  rw [mulVec,dotProduct]
  calc
    _ = ∑ b, if b = j then x b else 0 := by
      apply sum_congr rfl
      intro b _
      by_cases e : s b
      · simp [id' b e j,ite_mul]
      simp [hx b e]
    _ = x j := by simp

lemma dual_left {M : Matrix B A F} (h : LeftOn M (fun _ => True)) (s : A → Prop) :
    RightOn Mᵀ s := by
  obtain ⟨P,hp⟩ := h
  refine ⟨Pᵀ,fun x a _ => ?_⟩
  rw [mulVec_mulVec,← transpose_mul]
  have j : P * M = 1 := by
    ext i k
    have z := congrFun (hp (Pi.single k 1) (by simp)) i
    rw [mulVec_mulVec,mulVec_single] at z
    simpa [Pi.single_apply,Matrix.one_apply] using z
  simp [j]

variable {q : ℕ} [NeZero q]

def grad (a : Fin q → Fin q) : ((Fin q × Unit) → F) →ₗ[F] ((Fin q × Bool) → F) where
  toFun x b := diff a (fun v => x (v,())) b.1 b.2
  map_add' x y := by
    funext ⟨v,b⟩
    cases b <;> simp [diff] <;> (try split) <;> ring
  map_smul' c x := by
    funext ⟨v,b⟩
    cases b <;> simp [diff] <;> (try split) <;> ring

def mat (a : Fin q → Fin q) := LinearMap.toMatrix' (grad a)

lemma mat_act (a : Fin q → Fin q) (x : (Fin q × Unit) → F) :
    mat a *ᵥ x = grad a x := by
  rw [mat,← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']

lemma mat_inj (a : Fin q → Fin q) : Function.Injective (mat a).mulVecLin := by
  intro x y e
  change mat a *ᵥ x = mat a *ᵥ y at e
  rw [mat_act,mat_act] at e
  obtain ⟨p,hp,h⟩ := treeSolve (fun v => grad a y (v,false))
  have l := h (fun v => x (v,())) (fun v => by simpa [grad,diff] using congrFun e (v,false))
  have r := h (fun v => y (v,())) (fun v => by simp [grad,diff])
  funext ⟨v,⟨⟩⟩
  exact congrFun (l.trans r.symm) v

lemma mat_local (a : Fin q → Fin q) (b : Fin q × Bool) (x : Fin q × Unit)
    (h : mat a b x ≠ 0) : edges univ a b.1 x.1 ∨ b.1 = x.1 := by
  by_contra g
  obtain ⟨b,j⟩ := b
  obtain ⟨x,⟨⟩⟩ := x
  simp [edges] at g
  apply h
  cases j <;> simp [mat, LinearMap.toMatrix'_apply,grad,diff,g.1.1,g.1.2.2.1,g.2]

/-- An auxiliary graph and matrix at scale d. The local inverses are only
required on the indicated rows or on inputs supported on the indicated columns. -/
structure Tile (A B : Type) [Fintype A] [Fintype B] (d : ℕ) where
  Q : Type
  fin : Fintype Q
  inh : Nonempty Q
  G : Q → Q → Prop
  sym : ∀ x y, G x y → G y x
  σ : Ink → Equiv.Perm Q
  cover : ∀ x y, G x y → ∃ j, σ j x = y
  step : ∀ j x, σ j x = x ∨ G x (σ j x)
  diam : ∀ x y, Near G x (24*(d+1)) y
  M : Matrix (Q × B) (Q × A) F
  loc : ∀ b a, M b a ≠ 0 → G b.1 a.1 ∨ b.1 = a.1
  left : ∀ o, LeftOn M (fun a => Near G o d a.1)
  right : ∀ o, RightOn M (fun b => Near G o d b.1)

attribute [instance] Tile.fin Tile.inh

variable {d : ℕ}
def Up (t : Tile A B d) := LeftOn t.M (fun _ => True) ∧
  Fintype.card A = 1 ∧ Fintype.card B = 2

def Down (t : Tile A B d) := RightOn t.M (fun _ => True) ∧
  Fintype.card A = 2 ∧ Fintype.card B = 1

theorem tiles (d : ℕ) :
    (∃ t : Tile Unit Bool d, Up t) ∧ (∃ t : Tile Bool Unit d, Down t) := by
  let q := 2^(12*(d+1))
  have : NeZero q := ⟨by unfold q; positivity⟩
  have big : 2*8^(3*d+3) < q := by
    rw [show 8 = 2^3 by decide,← pow_mul,← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨a,b,c,h⟩ := greedy d big (univ : Finset (Fin q))
  let G := edges univ a
  have s := edges_sym univ a
  obtain ⟨σ,j,k,_⟩ := perms s (degree b)
  have diam (x y : Fin q) : Near G x (24*(d+1)) y := by
    rw [show 24*(d+1) = 12*(d+1)+12*(d+1) by omega]
    exact ((depth a x x.isLt).rev s).trans (depth a y y.isLt)
  have l := left_on (mat a) (mat_inj a) (fun _ => True)
  have r (o) : RightOn (mat a) (fun b => Near G o d b.1) := by
    apply right_on
    intro y
    obtain ⟨p,hp⟩ := onto_ball c h o (fun x j => y (x,j))
    refine ⟨fun z => p z.1,fun b hb => ?_⟩
    rw [mat_act]
    exact congrFun (hp b.1 hb) b.2
  exact ⟨⟨⟨Fin q,inferInstance,inferInstance,G,s,σ,j,k,diam,mat a,mat_local a,
    fun _ => left_on _ (mat_inj a) _,r⟩,l,rfl,rfl⟩,
    ⟨⟨Fin q,inferInstance,inferInstance,G,s,σ,j,k,diam,(mat a)ᵀ,
      fun z w e => (mat_local a w z e).imp (s _ _) Eq.symm,
      fun o => dual_right (r o),fun _ => dual_left l _⟩,dual_left l _,rfl,rfl⟩⟩
end Aux

namespace Build
open Aux Matrix Module
variable {A B C I O H W : Type} [Fintype A] [Fintype B] [Fintype C]


abbrev Vec (W I : Type) := W → I → F

def mix (M : Matrix B A F) (x : A → Vec W I) : B → Vec W I :=
  fun b => ∑ a, M b a • x a

omit [Fintype B] in
lemma mix_eval (M : Matrix B A F) (x : A → Vec W I) b w j :
    mix M x b w j = (M *ᵥ fun a => x a w j) b := by
  simp [mix,Finset.sum_apply,mulVec,dotProduct]

omit [Fintype B] in
lemma mix_comm (D : Vec W I →ₗ[F] Vec W O) (M : Matrix B A F) (x : A → Vec W I) b :
    D (mix M x b) = mix M (fun a => D (x a)) b := by simp [mix,map_sum]

omit [Fintype B] in
lemma mix_add (M : Matrix B A F) (x y : A → Vec W I) :
    mix M (x+y) = mix M x + mix M y := by
  funext b
  simp [mix,smul_add,sum_add_distrib]

lemma mix_left {M : Matrix B A F} {s : A → Prop} (h : LeftOn M s) :
    ∃ P : Matrix A B F, ∀ (W I : Type) (x : A → Vec W I),
      (∀ a, ¬s a → x a = 0) → mix P (mix M x) = x := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P,fun W I x hx => ?_⟩
  funext a w j
  simp only [mix_eval]
  exact congrFun (hp _ (fun b hb => by simp [hx b hb])) a

lemma mix_right {M : Matrix B A F} {s : B → Prop} (h : RightOn M s) :
    ∃ P : Matrix A B F, ∀ (W I : Type) (x : B → Vec W I), ∀ b, s b →
      mix M (mix P x) b = x b := by
  obtain ⟨P,hp⟩ := h
  refine ⟨P,fun W I x b hb => ?_⟩
  funext w j
  simp only [mix_eval]
  exact hp _ b hb

/-- The two rows are Dx and Mx - Gy. Arrays index copies of the old spaces. -/
def block (M : Matrix B A F) (G : Vec W H →ₗ[F] Vec W I) (D : Vec W I →ₗ[F] Vec W O) :
    ((A → Vec W I) × (B → Vec W H)) →ₗ[F] ((A → Vec W O) × (B → Vec W I)) where
  toFun p := (fun a => D (p.1 a),fun b => mix M p.1 b - G (p.2 b))
  map_add' x y := by
    ext <;> simp [mix_add]; abel
  map_smul' c x := by
    apply Prod.ext
    · funext a; simp
    funext b
    simp [mix,smul_sub,smul_sum,smul_comm c]

omit [Fintype B] in
lemma block_zero (M : Matrix B A F) (G : Vec W H →ₗ[F] Vec W I)
    (D : Vec W I →ₗ[F] Vec W O) (p : (A → Vec W I) × (B → Vec W H)) :
    block M G D p = 0 ↔ (∀ a, D (p.1 a) = 0) ∧ (∀ b, mix M p.1 b = G (p.2 b)) := by
  simp [block,Prod.ext_iff,funext_iff,sub_eq_zero]

variable {M : Matrix B A F} {G : Vec W H →ₗ[F] Vec W I} {D : Vec W I →ₗ[F] Vec W O}

lemma pi_dim {R : Type} [AddCommGroup R] [Module F R] [Module.Finite F R] :
    finrank F (A → R) = Fintype.card A * finrank F R := by
  simp [Module.finrank_pi_fintype]

abbrev nul {P Q : Type} [AddCommGroup P] [Module F P] [AddCommGroup Q] [Module F Q]
    (D : P →ₗ[F] Q) := finrank F (LinearMap.ker D)

variable [Fintype I] [Fintype H] [Fintype W]
/-- With a left inverse, projection onto x maps the kernel onto copies of
the range of G. Its kernel consists of copies of the kernel of G. -/
lemma dim_up (h : LeftOn M (fun _ => True)) (dg : ∀ x, D (G x) = 0) :
    nul (block M G D) = Fintype.card A * finrank F (LinearMap.range G) +
      Fintype.card B * nul G := by
  obtain ⟨P,hp⟩ := mix_left h
  let K := LinearMap.ker (block M G D)
  have cond (p : K) := (block_zero M G D p.val).mp p.property
  have eq (p : K) (a : A) : G (mix P p.val.2 a) = p.val.1 a := by
    rw [mix_comm,show (fun b => G (p.val.2 b)) = mix M p.val.1 from
      (funext (cond p).2).symm,hp _ _ _ (by simp)]
  let L : K →ₗ[F] (A → LinearMap.range G) :=
    { toFun := fun p a => ⟨p.val.1 a,_,eq p a⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sur : Function.Surjective L := by
    intro x
    choose y hy using fun a => (x a).property
    refine ⟨⟨(fun a => G (y a),mix M y), (block_zero ..).mpr
      ⟨fun _ => dg _,fun b => (mix_comm G M y b).symm⟩⟩,?_⟩
    exact funext fun a => Subtype.ext (hy a)
  let E : LinearMap.ker L ≃ₗ[F] (B → LinearMap.ker G) :=
    { toFun := fun p b => ⟨p.val.val.2 b,by
        have e : p.val.val.1 = 0 := funext fun a => congrArg Subtype.val
          (congrFun (show L p.val = 0 from p.property) a)
        rw [LinearMap.mem_ker,← (cond p.val).2,e]
        simp [mix]⟩
      invFun := fun y => ⟨⟨(0,fun b => (y b).val), (block_zero ..).mpr
        ⟨by simp,fun b => by simp [mix,show G (y b).val = 0 from (y b).property]⟩⟩,rfl⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (funext fun a => congrArg Subtype.val (congrFun (show L p.val = 0 from p.property) a).symm) rfl))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have z := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,E.finrank_eq,pi_dim,pi_dim] at z
  exact z.symm

/-- With a right inverse, the second row on the kernel of the first row
maps onto copies of the kernel of D. -/
lemma dim_down (h : RightOn M (fun _ => True)) (dg : ∀ x, D (G x) = 0) :
    Fintype.card B * nul D + nul (block M G D) =
    Fintype.card A * nul D + Fintype.card B * finrank F (Vec W H) := by
  let K := LinearMap.ker D
  let P := (A → K) × (B → Vec W H)
  let R : P →ₗ[F] ((A → Vec W I) × (B → Vec W H)) :=
    { toFun := fun p => (fun a => (p.1 a).val, p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : P →ₗ[F] (B → K) :=
    { toFun := fun p b => ⟨(block M G D (R p)).2 b,by
        change D (mix M (R p).1 b - G (p.2 b)) = 0
        have e : (fun a => D ((R p).1 a)) = 0 := funext fun a => (p.1 a).property
        rw [map_sub,mix_comm,e,dg]
        simp [mix]⟩
      map_add' := by
        intro x y; ext; simp [map_add]
      map_smul' := by
        intro c x; ext; simp }
  obtain ⟨T,ht⟩ := mix_right h
  have sur : Function.Surjective L := by
    intro x
    let f := fun b => (x b).val
    have k (a) : mix T f a ∈ K := by
      change D _ = 0
      rw [mix_comm,show (fun b => D (f b)) = 0 from funext fun b => (x b).property]
      simp [mix]
    refine ⟨(fun a => ⟨_,k a⟩,0),funext fun b => Subtype.ext ?_⟩
    change mix M (mix T f) b - G 0 = f b
    rw [ht _ _ _ _ trivial,map_zero,sub_zero]
  let E : LinearMap.ker L ≃ₗ[F] LinearMap.ker (block M G D) :=
    { toFun := fun p => ⟨R p.val,Prod.ext (funext fun a => (p.val.1 a).property)
        (funext fun b => congrArg Subtype.val (congrFun (show L p.val = 0 from p.property) b))⟩
      invFun := fun y => ⟨(fun a => ⟨_,((block_zero ..).mp y.property).1 a⟩, y.val.2),
        funext fun b => Subtype.ext (show mix M y.val.1 b - G (y.val.2 b) = 0 from
          sub_eq_zero.mpr (((block_zero ..).mp y.property).2 b))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have z := L.finrank_range_add_finrank_ker
  unfold P at z
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,E.finrank_eq,finrank_prod,pi_dim,pi_dim,pi_dim] at z
  exact z
end Build

namespace Build
open Aux Matrix
variable {A B I O H : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype O] [Fintype H]
  {d : ℕ → ℕ}

abbrev Rule (X : PairData) (I O : Type) := X.Colour → (X.Port → I → F) →ₗ[F] (O → F)

def replace (D : Rule X I O) : PairData :=
  { X with InBit := I, OutBit := O, finIn := inferInstance, finOut := inferInstance, row := D }

abbrev run (D : Rule X I O) (n : ℕ) (i : Bool) :
    Vec (X.Site n) I →ₗ[F] Vec (X.Site n) O := checks (replace D) n i

abbrev Fam (A B : Type) [Fintype A] [Fintype B] (d : ℕ → ℕ) := ∀ n, Tile A B (d n)

variable (T : Fam A B d)

def hop (n : ℕ) (q : (T n).Q) (j : Option Ink) :=
  j.elim q (fun i => (T n).σ i q)

def slot (n : ℕ) (q r : (T n).Q) : Option Ink :=
  if h : (T n).G q r then some ((T n).cover q r h).choose else none

def table (n : ℕ) (q : (T n).Q) : B → A → Option Ink → F :=
  fun b a j => ∑ r with slot T n q r = j, (T n).M (q,b) (r,a)

/-- Product geometry and shared ports for all degrees of the lifted complex.
`replace` installs the rule of a chosen degree on this geometry. -/
def world (X : PairData) (T : Fam A B d) : PairData where
  Name := X.Name ⊕ Ink
  Colour := X.Colour × (B → A → Option Ink → F)
  InBit := Empty
  OutBit := Empty
  Port := X.Port ⊕ Option Ink
  Site n := X.Site n × (T n).Q
  finName := inferInstance
  finColour := inferInstance
  finIn := inferInstance
  finOut := inferInstance
  finPort := inferInstance
  finSite _ := inferInstance
  inhabitedSite _ := inferInstance
  step n := Sum.elim (fun j => (X.step n j).prodCongr (Equiv.refl _))
    (fun j => (Equiv.refl _).prodCongr ((T n).σ j))
  colour n i v := (X.colour n i v.1,table T n v.2)
  portWord := Sum.elim (fun j => (X.portWord j).map fun a => (Sum.inl a.1,a.2))
    (fun j => j.elim [] (fun l => [(Sum.inr l,false)]))
  row := fun _ => 0

def old (w : Wd (world X T)) : Wd X :=
  w.filterMap fun a => Sum.elim (fun j => some (j,a.2)) (fun _ => none) a.1

def auxWalk (n : ℕ) (q : (T n).Q) (w : Wd (world X T)) :=
  w.foldl (fun r a => Sum.elim (fun _ => r) (fun j =>
    if a.2 then ((T n).σ j).symm r else (T n).σ j r) a.1) q

lemma walk_pair (x : X.Site n) (q : (T n).Q) (w : Wd (world X T)) :
    walk (world X T) n (x,q) w = (walk X n x (old T w),auxWalk T n q w) := by
  induction w generalizing x q with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    change X.Name ⊕ Ink at j
    cases j <;> cases b <;> simp [walk,old,auxWalk,world] at ih ⊢ <;> apply ih

lemma walk_initial (x : X.Site n) (q : (T n).Q) (w : Wd X) :
    walk (world X T) n (x,q) (w.map fun a => (Sum.inl a.1,a.2)) = (walk X n x w,q) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => cases a with | mk j b =>
    cases b <;> simp [walk,world] at ih ⊢ <;> apply ih

lemma within_left {x y : X.Site n} (q : (T n).Q) (h : Within X n r x y) :
    Within (world X T) n r (x,q) (y,q) := by
  obtain ⟨w,e,rfl⟩ := h
  exact ⟨_,by simpa using e,walk_initial T x q w⟩

lemma within_right (x : X.Site n) {q z : (T n).Q} (h : Near (T n).G q r z) :
    Within (world X T) n r (x,q) (x,z) := by
  induction h with
  | here => exact stay ..
  | @step r u v _ e ih =>
    obtain ⟨j,hj⟩ := (T n).cover u v e
    exact ih.trans ⟨[(Sum.inr j,false)],le_rfl,Prod.ext rfl hj⟩

lemma near_walk (q : (T n).Q) (w : Wd (world X T)) :
    Near (T n).G q w.length (auxWalk T n q w) := by
  induction w generalizing q with
  | nil => exact .here _
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    change X.Name ⊕ Ink at j
    cases j with
    | inl j => exact (ih q).mono (by simp)
    | inr j =>
      rw [List.length_cons,Nat.add_comm]
      cases b
      · apply Near.trans (v := (T n).σ j q) _ (ih _)
        rcases (T n).step j q with e|e
        · rw [e]; exact .here _
        exact .step (.here 0) e
      · apply Near.trans (v := ((T n).σ j).symm q) _ (ih _)
        have a := (T n).step j (((T n).σ j).symm q)
        rw [Equiv.apply_symm_apply] at a
        rcases a with e|e
        · exact e ▸ Near.here 1
        exact .step (.here 0) ((T n).sym _ _ e)

lemma project {x y : X.Site n} {q z : (T n).Q}
    (h : Within (world X T) n r (x,q) (y,z)) :
    Within X n r x y ∧ Near (T n).G q r z := by
  obtain ⟨w,e,h⟩ := h
  rw [walk_pair] at h
  replace h := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨⟨_,(List.length_filterMap_le _ _).trans e,rfl⟩,(near_walk T q w).mono e⟩

lemma match_world (hm : Matching X) : Matching (world X T) := by
  intro m w ε he
  let l := fun j => old T (w j)
  filter_upwards [hm m l ε he] with n e
  intro F hf
  let G := fun (q : (T n).Q) (p : View X m) =>
    F (fun j => (p.1 j,table T n (auxWalk T n q (w j))),
      fun j k => p.2 j k && decide (auxWalk T n q (w j) = auxWalk T n q (w k)))
  have pair (i : Bool) (x : X.Site n) (q : (T n).Q) :
      F (viewAt (world X T) n i w (x,q)) = G q (viewAt X n i l x) := by
    apply congrArg F
    refine Prod.ext (funext fun j => ?_) (funext fun j => funext fun k => ?_)
    · simp only [viewAt,walk_pair]; rfl
    simp only [viewAt,walk_pair]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.and_eq_true]
    exact Prod.mk.injEq .. |>.to_iff
  let R := fun i q => rootMean X n (fun v => G q (viewAt X n i l v))
  have mean (i) : rootMean (world X T) n (fun v => F (viewAt (world X T) n i w v)) =
      (∑ q, R i q) / Fintype.card (T n).Q := by
    change (∑ v : X.Site n × (T n).Q, F (viewAt (world X T) n i w v)) /
      (Fintype.card (X.Site n × (T n).Q) : ℝ) = _
    rw [Fintype.sum_prod_type,sum_comm,Fintype.card_prod,Nat.cast_mul,div_mul_eq_div_div]
    simp only [R,rootMean,siteCount,pair,sum_div]
  rw [mean,mean,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity :
    (0:ℝ) < Fintype.card (T n).Q), div_le_iff₀ (by positivity),mul_comm]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using sum_le_card_nsmul univ (fun q => |R false q - R true q|) ε
    (fun q _ => e (G q) (fun _ => hf _))

def Short (X : PairData) (d : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ᶠ n in atTop, ∀ u v : V X n,
    (∃ r, Within X n r u v) → Within X n (K*d n) u v

lemma short_world (hd : Tendsto d atTop atTop) (s : Short X d) : Short (world X T) d := by
  obtain ⟨K,hK,k⟩ := s
  refine ⟨K+48,by omega,?_⟩
  filter_upwards [k,hd.eventually (eventually_ge_atTop 1)] with n e z
  rintro ⟨x,q⟩ ⟨y,u⟩ ⟨l,h⟩
  have a := e x y ⟨l,(project T h).1⟩
  exact ((within_left T q a).trans (within_right T y ((T n).diam q u))).mono
    (by rw [add_mul]; omega)

lemma short_initial (X : PairData) : Short X (siteCount X) := by
  refine ⟨1,by decide,Eventually.of_forall ?_⟩
  intro n x y h
  rw [one_mul]
  by_contra far
  have f (k) (hk : k < siteCount X n) :
      around {x} k ⊂ around {x} (k+1) := by
    refine ⟨fun z hz => ?_,fun b => ?_⟩
    · simp only [mem_around,mem_singleton,exists_eq_left] at *
      exact hz.mono (by omega)
    have c (w : Wd X) : walk X n x w ∈ around {x} k := by
      induction w using List.reverseRecOn with
      | nil => exact mem_around.mpr ⟨x,mem_singleton_self _,stay ..⟩
      | append_singleton w a ih =>
        apply b
        obtain ⟨u,hu,e⟩ := mem_around.mp ih
        exact mem_around.mpr ⟨u,hu,e.trans ⟨[a],le_rfl,by simp [walk]⟩⟩
    obtain ⟨_,w,_,rfl⟩ := h
    have j := c w
    simp only [mem_around,mem_singleton,exists_eq_left] at j
    exact far (j.mono hk.le)
  have l (k) (hk : k ≤ siteCount X n) : k < (around {x} k).card := by
    induction k with
    | zero => exact card_pos.mpr ⟨x,mem_around.mpr ⟨_,mem_singleton_self _,stay ..⟩⟩
    | succ k ih => exact lt_of_le_of_lt (ih (by omega)) (card_lt_card (f k hk))
  exact (l _ le_rfl).not_ge (card_le_univ _)

end Build

namespace Build
open Aux Matrix Module
variable {A B Q I O H W : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype O] [Fintype H]
  {d : ℕ → ℕ}

abbrev Slots (A B H I : Type) := (A × I) ⊕ (B × H)

/-- Reorder the slots at product sites into two arrays of old configurations. -/
def splitVec : Vec (W × Q) (Slots A B H I) ≃ₗ[F]
    (((Q × A) → Vec W I) × ((Q × B) → Vec W H)) where
  toFun p := (fun a w j => p (w,a.1) (.inl (a.2,j)),fun b w j => p (w,b.1) (.inr (b.2,j)))
  invFun p v := Sum.elim (fun i => p.1 (v.2,i.1) v.1 i.2) (fun j => p.2 (v.2,j.1) v.1 j.2)
  left_inv x := by funext ⟨w,q⟩ j; cases j <;> rfl
  right_inv x := rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def liftRow (G : Rule X H I) (D : Rule X I O) (c : X.Colour × (B → A → Option Ink → F)) :
    ((X.Port ⊕ Option Ink) → Slots A B H I → F) →ₗ[F] (Slots A B I O → F) where
  toFun p := Sum.elim
    (fun a => D c.1 (fun l j => p (.inl l) (.inl (a.1,j))) a.2)
    (fun b => (∑ a, ∑ j, c.2 b.1 a j * p (.inr j) (.inl (a,b.2))) -
      G c.1 (fun l j => p (.inl l) (.inr (b.1,j))) b.2)
  map_add' p q := by
    funext z
    cases z with
    | inl a =>
      exact congrFun (map_add (D c.1) (fun l j => p (.inl l) (.inl (a.1,j)))
        (fun l j => q (.inl l) (.inl (a.1,j)))) a.2
    | inr b =>
      have e := congrFun (map_add (G c.1) (fun l j => p (.inl l) (.inr (b.1,j)))
        (fun l j => q (.inl l) (.inr (b.1,j)))) b.2
      simp only [Pi.add_apply] at e
      simp only [Sum.elim_inr, Pi.add_apply, mul_add, sum_add_distrib]
      rw [sub_add_sub_comm,← e]
      rfl
  map_smul' c' p := by
    funext z
    cases z with
    | inl a =>
      exact congrFun (map_smul (D c.1) c' (fun l j => p (.inl l) (.inl (a.1,j)))) a.2
    | inr b =>
      have e := congrFun (map_smul (G c.1) c' (fun l j => p (.inl l) (.inr (b.1,j)))) b.2
      simp only [Pi.smul_apply,smul_eq_mul] at e
      simp only [Sum.elim_inr, Pi.smul_apply, RingHom.id_apply,smul_eq_mul,mul_sub,
        mul_sum,mul_left_comm c']
      exact congrArg (_ - ·) e

variable (T : Fam A B d)

def lift (G : Rule X H I) (D : Rule X I O) :
    Rule (world X T) (Slots A B H I) (Slots A B I O) := liftRow G D

lemma table_eval (q : (T n).Q) (b : B) (x : (T n).Q × A → F) :
    (∑ a, ∑ j, table T n q b a j * x (hop T n q j,a)) = ((T n).M *ᵥ x) (q,b) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,sum_comm (s := (univ : Finset (T n).Q))]
  apply sum_congr rfl
  intro a _
  rw [← sum_fiberwise univ (slot T n q)]
  apply sum_congr rfl
  intro j _
  rw [table,sum_mul]
  apply sum_congr rfl
  intro r hr
  by_cases e : (T n).M (q,b) (r,a) = 0
  · rw [e,zero_mul,zero_mul]
  rw [← (mem_filter.mp hr).2]
  have h : hop T n q (slot T n q r) = r := by
    unfold slot
    split
    next g => exact ((T n).cover q r g).choose_spec
    next g => exact ((T n).loc _ _ e).resolve_left g
  rw [h]

abbrev parts (n : ℕ) (X : PairData) (H I : Type) :
    Vec ((world X T).Site n) (Slots A B H I) ≃ₗ[F]
      (((T n).Q × A → Vec (X.Site n) I) × ((T n).Q × B → Vec (X.Site n) H)) :=
  splitVec

lemma lift_eq (G : Rule X H I) (D : Rule X I O) (x) :
    parts T n X I O (run (lift T G D) n i x) =
      block (T n).M (run G n i) (run D n i) (parts T n X H I x) := by
  have oldp (w : X.Site n) (q : (T n).Q) (j : X.Port) :
      walk (replace (lift T G D)) n (w,q) ((world X T).portWord (Sum.inl j)) =
        (walk X n w (X.portWord j),q) := walk_initial T w q _
  have newp (w : X.Site n) (q : (T n).Q) (j : Option Ink) :
      walk (replace (lift T G D)) n (w,q) ((world X T).portWord (Sum.inr j)) =
        (w,hop T n q j) := by cases j <;> rfl
  apply Prod.ext
  · funext ⟨q,a⟩ w j
    change D (X.colour n i w) (fun l k => x (walk (replace (lift T G D)) n (w,q)
      ((world X T).portWord (Sum.inl l))) (.inl (a,k))) j = _
    simp only [oldp]
    rfl
  funext ⟨q,b⟩ w j
  change (∑ a, ∑ z, table T n q b a z * x (walk (replace (lift T G D)) n (w,q)
      ((world X T).portWord (Sum.inr z))) (.inl (a,j))) -
    G (X.colour n i w) (fun l k => x (walk (replace (lift T G D)) n (w,q)
      ((world X T).portWord (Sum.inl l))) (.inr (b,k))) j =
    mix (T n).M (parts T n X H I x).1 (q,b) w j - _
  simp only [oldp,newp,mix_eval]
  exact congrArg (fun z : F => z - run G n i ((parts T n X H I x).2 (q,b)) w j)
    (table_eval T q b (fun a => (parts T n X H I x).1 a w j))

def Cycle (G : Rule X H I) (D : Rule X I O) :=
  ∀ n i x, run D n i (run G n i x) = 0

lemma lift_cycle {E : Type} [Fintype E] {G : Rule X H I} {D : Rule X I O}
    {L : Rule X O E} (h : Cycle G D) (k : Cycle D L) :
    Cycle (lift T G D) (lift T D L) := by
  intro n i x
  apply (parts T n X O E).injective
  rw [lift_eq,lift_eq,map_zero,block_zero]
  refine ⟨fun a => k n i _,fun b => ?_⟩
  change mix _ (fun a => run D n i _) b = run D n i (mix _ _ b - run G n i _)
  rw [map_sub,mix_comm,h,sub_zero]

lemma lift_nul (G : Rule X H I) (D : Rule X I O) :
    nul (run (lift T G D) n i) = nul (block (T n).M (run G n i) (run D n i)) := by
  let E := parts T n X H I
  let K := LinearMap.ker (block (T n).M (run G n i) (run D n i))
  have e : LinearMap.ker (run (lift T G D) n i) = K.comap E.toLinearMap := by
    ext x
    simp only [LinearMap.mem_ker,Submodule.mem_comap,K,E,LinearEquiv.coe_coe,← lift_eq,
      map_eq_zero_iff _ (parts T n X I O).injective]
  unfold nul
  rw [e]
  exact (E.ofSubmodule' K).finrank_eq

lemma lift_scale {G : Rule X H I} {D : Rule X I O} (h : Cycle G D)
    (u : Bool) (a : ∀ n, if u then Up (T n) else Down (T n)) :
    rankGap (replace (lift T G D)) n =
      if u then rankGap (replace G) n else rankGap (replace D) n := by
  let q := Fintype.card (T n).Q
  have eq (i) : nul (run (lift T G D) n i) = q *
      ((if u then nul (run G n i) else nul (run D n i)) + finrank F (Vec (X.Site n) H)) := by
    rw [lift_nul]
    specialize a n
    cases u
    · obtain ⟨p,e,f⟩ := (show Down (T n) from a)
      have z := dim_down p (h n i)
      rw [Fintype.card_prod,Fintype.card_prod,e,f] at z
      simp only [Bool.false_eq_true,ite_false,q]
      nlinarith
    · obtain ⟨p,e,f⟩ := (show Up (T n) from a)
      rw [dim_up p (h n i),Fintype.card_prod,Fintype.card_prod,e,f]
      simp only [ite_true,q,nul]
      rw [← (run G n i).finrank_range_add_finrank_ker]
      ring
  change ((nul (run (lift T G D) n false) : ℝ) - nul (run (lift T G D) n true)) /
    (Fintype.card (X.Site n × (T n).Q) : ℝ) = _
  rw [eq,eq,Fintype.card_prod]
  have p : (Fintype.card (T n).Q : ℝ) ≠ 0 := by positivity
  have r : (Fintype.card (X.Site n) : ℝ) ≠ 0 := by positivity
  cases u <;> simp only [ite_true,Bool.false_eq_true,ite_false,rankGap,siteCount,nullity,
    nul,run,q,Nat.cast_mul,Nat.cast_add] <;> change _ = (_ / (Fintype.card (X.Site n) : ℝ)) <;>
    field_simp <;> ring_nf <;> rfl
end Build

namespace Build
open Aux Matrix
variable {A B I O H E W : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype O] [Fintype H]
  [Fintype E] {d : ℕ → ℕ}

/-- A cycle supported in a growing ball is a global boundary. -/
def Fill (G : Rule X H I) (D : Rule X I O) (d : ℕ → ℕ) :=
  ∀ n i (v : X.Site n) (x : Vec (X.Site n) I),
    (∀ w, ¬Within X n (d n) v w → x w = 0) → run D n i x = 0 →
      ∃ y, run G n i y = x

/-- A cycle on a sufficiently large fixed ball agrees with a boundary on
the smaller ball. The radii are independent of the sample size. -/
def Extend (G : Rule X H I) (D : Rule X I O) :=
  ∀ r : ℕ, ∃ s : ℕ, ∀ᶠ n in atTop, ∀ i (v : X.Site n) (x : Vec (X.Site n) I),
    (∀ w, Within X n s v w → run D n i x w = 0) →
      ∃ y, ∀ w, Within X n r v w → run G n i y w = x w

variable (T : Fam A B d)

omit [Fintype I] in
lemma mix_at {Q R : Type} [Fintype Q] (M : Matrix R Q F) (x y : Q → Vec W I) (w : W) b
    (e : ∀ a, M b a ≠ 0 → x a w = y a w) : mix M x b w = mix M y b w := by
  simp only [mix,Finset.sum_apply,Pi.smul_apply]
  apply sum_congr rfl
  intro a _
  by_cases z : M b a = 0
  · simp [z]
  rw [e a z]

omit [Fintype I] in
lemma mix_vanish {Q R : Type} [Fintype Q] (M : Matrix R Q F) (x : Q → Vec W I) (w : W) b
    (e : ∀ a, x a w = 0) : mix M x b w = 0 := by
  simp [mix,Finset.sum_apply,e]

omit [Fintype I] [Fintype H] in
lemma parts_zero (p : Vec ((world X T).Site n) (Slots A B H I)) (w : X.Site n)
    (q : (T n).Q) (e : p (w,q) = 0) :
    (∀ a, (parts T n X H I p).1 (q,a) w = 0) ∧
    (∀ b, (parts T n X H I p).2 (q,b) w = 0) :=
  ⟨fun a => funext fun j => congrFun e (.inl (a,j)),
    fun b => funext fun j => congrFun e (.inr (b,j))⟩

omit [Fintype I] [Fintype H] in
lemma parts_ext (p z : Vec ((world X T).Site n) (Slots A B H I)) (w : X.Site n)
    (q : (T n).Q)
    (l : ∀ a, (parts T n X H I p).1 (q,a) w = (parts T n X H I z).1 (q,a) w)
    (r : ∀ b, (parts T n X H I p).2 (q,b) w = (parts T n X H I z).2 (q,b) w) :
    p (w,q) = z (w,q) := by
  funext j
  rcases j with ⟨a,j⟩|⟨b,j⟩
  · exact congrFun (l a) j
  exact congrFun (r b) j

/-- A left inverse on the auxiliary ball recovers the first row. Each residual
slice stays inside the projected old ball and is filled by the old assertion. -/
lemma fill_lift {G : Rule X H I} {D : Rule X I O} (L : Rule X O E) (h : Fill G D d) :
    Fill (lift T G D) (lift T D L) d := by
  rintro n i ⟨w,q⟩ p supp ker
  let x := (parts T n X I O p).1
  let y := (parts T n X I O p).2
  obtain ⟨P,hP⟩ := mix_left ((T n).left q)
  have px : mix P (mix (T n).M x) = x := by
    apply hP
    rintro ⟨u,a⟩ e
    funext v
    exact (parts_zero T p v u (supp _ (fun j => e (project T j).2))).1 a
  have eq : mix (T n).M x = fun b => run D n i (y b) := by
    have j := congrArg (parts T n X O E) ker
    rw [lift_eq,map_zero,block_zero] at j
    exact funext j.2
  let z := mix P y
  have dz : (fun a => run D n i (z a)) = x := by
    simp only [z,mix_comm,← eq,px]
  have pre (b) : ∃ u, run G n i u = mix (T n).M z b - y b := by
    apply h n i w
    · intro v hv
      have j (b : (T n).Q × B) : y b v = 0 :=
        (parts_zero T p v b.1 (supp _ (fun g => hv (project T g).1))).2 b.2
      rw [Pi.sub_apply,j,mix_vanish _ z _ _ (fun a => mix_vanish _ y _ a j),sub_zero]
    rw [map_sub,mix_comm,dz,eq,sub_self]
  choose u hu using pre
  refine ⟨(parts T n X H I).symm (z,u), (parts T n X I O).injective ?_⟩
  rw [lift_eq,LinearEquiv.apply_symm_apply]
  exact Prod.ext dz (funext fun b => by
    change mix (T n).M z b - run G n i (u b) = y b
    rw [hu,sub_sub_cancel])

/-- Solve the old problem in the slices up to one step beyond the target ball.
Correct the second row using a right inverse, setting its residual to zero
outside the ball before applying the inverse. This preserves the first row. -/
lemma extend_lift {G : Rule X H I} {D : Rule X I O} (L : Rule X E H) (h : Extend G D)
    (hd : Tendsto d atTop atTop) :
    Extend (lift T L G) (lift T G D) := by
  intro r
  obtain ⟨s,hs⟩ := h r
  refine ⟨s+r+1+r,?_⟩
  filter_upwards [hs,hd.eventually (eventually_ge_atTop r)] with n hn hr
  rintro i ⟨w,q⟩ p hp
  let x := (parts T n X H I p).1
  let y := (parts T n X H I p).2
  have box (v : X.Site n) (u : (T n).Q) (e : Within X n (s+r) w v)
      (j : Near (T n).G q (r+1) u) :
      (∀ a, run D n i (x (u,a)) v = 0) ∧
      (∀ b, mix (T n).M x (u,b) v = run G n i (y (u,b)) v) := by
    have a := hp (v,u) (((within_left T q e).trans (within_right T v j)).mono (by omega))
    have b := parts_zero T _ v u a
    rw [lift_eq] at b
    exact ⟨b.1,fun k => sub_eq_zero.mp (b.2 k)⟩
  have pre (a : (T n).Q × A) : ∃ z, Near (T n).G q (r+1) a.1 →
      ∀ v, Within X n r w v → run G n i z v = x a v := by
    by_cases j : Near (T n).G q (r+1) a.1
    · obtain ⟨z,hz⟩ := hn i w (x a) (fun v e =>
        (box v a.1 (e.mono (by omega)) j).1 a.2)
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun e => (j e).elim⟩
  choose z hz using pre
  let f := fun b : (T n).Q × B =>
    if Near (T n).G q r b.1 then y b - mix (T n).M z b else 0
  have gf (v : X.Site n) (hv : Within X n r w v) (b : (T n).Q × B) :
      run G n i (f b) v = 0 := by
    unfold f
    split
    next j =>
      rw [map_sub,Pi.sub_apply,mix_comm,sub_eq_zero]
      rw [← (box v b.1 (hv.mono (by omega)) (j.mono (by omega))).2 b.2]
      apply mix_at
      intro a ha
      apply (hz a _ v hv).symm
      rcases (T n).loc b a ha with e|e
      · exact .step j e
      rw [← e]; exact j.mono (by omega)
    next => simp
  obtain ⟨P,hP⟩ := mix_right ((T n).right q)
  let z' := z + mix P f
  refine ⟨(parts T n X E H).symm (z',0),?_⟩
  rintro ⟨v,u⟩ hv
  obtain ⟨e,j⟩ := project T hv
  apply parts_ext T
  · intro a
    rw [lift_eq,LinearEquiv.apply_symm_apply]
    change run G n i (z (u,a) + mix P f (u,a)) v = x (u,a) v
    rw [map_add,Pi.add_apply,mix_comm,mix_vanish _ _ _ _ (gf v e),add_zero]
    exact hz (u,a) (j.mono (by omega)) v e
  intro b
  rw [lift_eq,LinearEquiv.apply_symm_apply]
  change (mix (T n).M z' (u,b) - run L n i 0) v = y (u,b) v
  unfold z'
  rw [map_zero,sub_zero,mix_add,Pi.add_apply,hP _ _ _ _ (j.mono hr)]
  simp [f,j]

end Build

namespace Build
open Aux
variable {H I O E : Type} [Fintype H] [Fintype I] [Fintype O] [Fintype E]
  {G : Rule X H I} {D : Rule X I O} {L : Rule X O E} {d : ℕ → ℕ}

lemma image_of_fill (cy : Cycle D L) (f : Fill D L d)
    (s : Short X d) (hd : Tendsto d atTop atTop) : LocalImage (replace D) := by
  obtain ⟨K,k,b⟩ := s
  refine ⟨radius X,K,d,k,hd,?_⟩
  filter_upwards [b] with n bn
  refine ⟨bn,?_⟩
  rintro i y ⟨v,hv⟩ h
  apply f n i v y (fun w e => by_contra fun a => e (hv w a))
  funext w
  obtain ⟨x,hx⟩ := h w
  exact (check_eq (X := replace L) (n := n) (i := i) (x := y)
    (y := run D n i x) (v := w) (fun a e => (hx a e).symm)).trans (congrFun (cy n i x) w)

/-- Separate a bounded support into regions more than twice the port radius
apart. The preimages can then be spliced without affecting either region. -/
lemma combine (m : ℕ) (s : ℕ) (i : Bool) (x : Vec (X.Site n) I)
    (e : ∀ (v : X.Site n), (∀ w, Within X n s v w → run D n i x w = 0) →
      ∃ y, ∀ w, Within X n (2*radius X*(m+1)) v w → run G n i y w = x w)
    (A : Finset (X.Site n)) (ha : A.card ≤ m)
    (ok : ∀ v ∈ A, ∀ w, Within X n s v w → run D n i x w = 0) :
    ∃ y, ∀ w ∈ A, run G n i y w = x w := by
  induction A using Finset.strongInductionOn
  · rename_i A ih
    rcases A.eq_empty_or_nonempty with j|⟨v,hv⟩
    · exact ⟨0,by simp [j]⟩
    have g : Good (2*radius X) (m+1) {v} A := by
      intro I h b
      have := card_le_card b
      have := (path_info h).1
      omega
    obtain ⟨Q,hQ,cl,j⟩ := isolate g
    obtain ⟨y,hy⟩ := e v (ok v hv)
    have ss : A \ Q ⊂ A := ⟨sdiff_subset,fun h =>
      (mem_sdiff.mp (h hv)).2 (j v (mem_singleton_self _) hv)⟩
    obtain ⟨z,hz⟩ := ih _ ss ((card_le_card ss.1).trans ha) (fun w hw => ok w (ss.1 hw))
    let P := around Q (radius X)
    let t := fun w => if w ∈ P then y w else z w
    refine ⟨t,fun w hw => ?_⟩
    by_cases a : w ∈ Q
    · have b : Within X n (2*radius X*(m+1)) v w := by simpa using hQ a
      exact (check_eq (X := replace G) (n := n) (i := i) (x := t) (y := y) (v := w)
        (fun u hu => ite_eq_left (mem_around.mpr ⟨w,a,hu⟩))).trans (hy w b)
    have out (u) (hu : Within X n (radius X) w u) : u ∉ P := by
      intro b
      obtain ⟨o,ho,h'⟩ := mem_around.mp b
      exact a (cl o ho w hw ((h'.trans hu.rev).mono (by omega)))
    exact (check_eq (X := replace G) (n := n) (i := i) (x := t) (y := z) (v := w)
      (fun u hu => ite_eq_right (out u hu))).trans (hz w (mem_sdiff.mpr ⟨hw,a⟩))

lemma extension_of_extend (cy : Cycle G D) (e : Extend G D) : LocalExtension (replace D) := by
  intro m
  obtain ⟨s,h⟩ := e (2*radius X*(m+1))
  refine ⟨s,?_⟩
  filter_upwards [h] with n hn
  intro i A x a h
  obtain ⟨y,hy⟩ := combine (G := G) (D := D) m s i x (fun v => hn i v x) A a h
  exact ⟨_,cy n i y,hy⟩

structure Chain (X : PairData) where
  sp : ℕ → Type
  fin : ∀ j, Fintype (sp j)
  arrow : ∀ j, Rule X (sp j) (sp (j+1))
  cycle : letI := fin; ∀ j, Cycle (arrow j) (arrow (j+1))

attribute [instance] Chain.fin

variable {A B : Type} [Fintype A] [Fintype B] (T : Fam A B d) (C : Chain X)

def nextChain : Chain (world X T) where
  sp j := Slots A B (C.sp j) (C.sp (j+1))
  fin _ := inferInstance
  arrow j := lift T (C.arrow j) (C.arrow (j+1))
  cycle j := lift_cycle T (C.cycle j) (C.cycle (j+1))

def initialSpace (X : PairData) : ℕ → Type
  | 3 => X.InBit
  | 4 => X.OutBit
  | _ => Empty

instance initialFin (X : PairData) (j : ℕ) : Fintype (initialSpace X j) := by
  unfold initialSpace
  split <;> infer_instance

def initialArrow (X : PairData) (j : ℕ) : Rule X (initialSpace X j) (initialSpace X (j+1)) :=
  if h : j = 3 then by subst j; exact X.row else 0

lemma zero_run (n : ℕ) (i : Bool) (x : Vec (X.Site n) I) :
    run (0 : Rule X I O) n i x = 0 := rfl

def initial (X : PairData) : Chain X where
  sp := initialSpace X
  fin := initialFin X
  arrow := initialArrow X
  cycle := by
    intro j n i x
    by_cases e : j = 3
    · rw [show initialArrow X (j+1) = 0 by simp [initialArrow,show j+1 ≠ 3 by omega]]
      rfl
    rw [show initialArrow X j = 0 by simp [initialArrow,e],zero_run,map_zero]
end Build

namespace Build
open Aux

/-- Track the gap at arrow j, filling at arrow 1, and local agreement at arrow k.
The input rule starts at arrow 3. Each lift decreases k, and each downward
lift also decreases j, so the final three arrows have indices 0, 1, 2. -/
def Stage (X : PairData) (j k : ℕ) : Prop :=
  ∃ (Y : PairData) (C : Chain Y),
    Tendsto (siteCount Y) atTop atTop ∧ Matching Y ∧ Short Y (siteCount X) ∧
    (∀ n, rankGap (replace (C.arrow j)) n = rankGap X n) ∧
    Fill (C.arrow 1) (C.arrow 2) (siteCount X) ∧ Extend (C.arrow k) (C.arrow (k+1))

lemma start_stage (hg : Tendsto (siteCount X) atTop atTop) (hm : Matching X) :
    Stage X 3 4 := by
  refine ⟨X,initial X,hg,hm,short_initial X,?_,?_,?_⟩
  · intro n
    rfl
  · intro n i v x _ _
    refine ⟨0,?_⟩
    rw [map_zero]
    funext w b
    exact Empty.elim b
  intro r
  refine ⟨0,Eventually.of_forall ?_⟩
  intro n i v x _
  refine ⟨0,?_⟩
  intro w _
  funext b
  exact Empty.elim b

lemma next_stage {A B : Type} [Fintype A] [Fintype B]
    (hg : Tendsto (siteCount X) atTop atTop)
    (T : Fam A B (siteCount X)) (u : Bool)
    (a : ∀ n, if u then Up (T n) else Down (T n))
    (j k : ℕ) (e : Stage X (if u then j else j+1) (k+1)) : Stage X j k := by
  obtain ⟨Y,C,g,hm,s,r,f,b⟩ := e
  refine ⟨world Y T,nextChain T C,?_,match_world T hm,short_world T hg s,?_,
    fill_lift T (C.arrow 3) f,extend_lift T (C.arrow k) b hg⟩
  · apply tendsto_atTop_mono _ g
    intro n
    change Fintype.card (Y.Site n) ≤ Fintype.card (Y.Site n × (T n).Q)
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  intro n
  apply (lift_scale (n := n) T (C.cycle j) u a).trans
  cases u <;> exact r n

lemma final_stage (hg : Tendsto (siteCount X) atTop atTop) (hm : Matching X) :
    Stage X 1 0 := by
  choose U hu using fun n => (tiles (siteCount X n)).1
  choose V hv using fun n => (tiles (siteCount X n)).2
  have s₁ := next_stage hg V false hv 2 3 (start_stage hg hm)
  have s₂ := next_stage hg V false hv 1 2 s₁
  have s₃ := next_stage hg U true hu 1 1 s₂
  exact next_stage hg U true hu 1 0 s₃
end Build

open Build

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
  -- The construction preserves gaps of either sign.
  clear hκ
  obtain ⟨Z,C,hg,hm,hs,eq,hf,he⟩ := final_stage hgrow hmatch
  let Y := replace (C.arrow 1)
  have im : LocalImage Y := image_of_fill (C.cycle 1) hf hs hgrow
  have ex : LocalExtension Y := extension_of_extend (C.cycle 0) he
  have gap : Tendsto (rankGap Y) atTop (𝓝 κ) := (funext eq).symm ▸ hgap
  exact ⟨Y,hg,hm,eq,im,ex,thermal_of_local Y κ hg hm im ex gap⟩

end HiddenDisorder
