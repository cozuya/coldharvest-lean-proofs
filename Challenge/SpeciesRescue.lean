module
public import Mathlib
@[expose] public section

noncomputable section

namespace SpeciesRescue

open Filter Topology

variable {N S : ℕ}

abbrev Population (N S : ℕ) := Fin N → Fin S

def count (x : Population N S) (i : Fin S) : ℕ :=
  (Finset.univ.filter fun v => x v = i).card

def live (x : Population N S) : Prop := ∀ i, 0 < count x i

/-- Newest event first. Each entry records the old population, victim, draft and final label. -/
abbrev History (N S : ℕ) :=
  List (Population N S × Fin N × Fin N × Fin S)

/-- Conditional probabilities of each final label, with both current sites supplied. -/
abbrev Rule (N S : ℕ) :=
  History N S → Population N S → Fin N → Fin N → Fin S → ℝ

def valid (r : Rule N S) : Prop :=
  ∀ h x v p, (∀ i, 0 ≤ r h x v p i) ∧ (∑ i, r h x v p i) = 1 ∧
    ∀ i, count x i = 0 → r h x v p i = 0

/-- Both sites are independent uniform draws from x, including the diagonal v = p. -/
def step (r : Rule N S) (f : History N S → Population N S → ℝ)
    (h : History N S) (x : Population N S) : ℝ :=
  (∑ v, ∑ p, ∑ i, r h x v p i *
    f ((x, v, p, i) :: h) (Function.update x v i)) / (N : ℝ)^2

def expect (r : Rule N S) (x : Population N S) :
    ℕ → (History N S → Population N S → ℝ) → ℝ
  | 0, f => f [] x
  | t + 1, f => expect r x t (step r f)

/-- Average over the draft inside TV and over the victim outside TV. -/
def price (r : Rule N S) (h : History N S) (x : Population N S) : ℝ :=
  (∑ v : Fin N, (∑ i : Fin S,
    |(∑ p : Fin N, r h x v p i) / (N : ℝ) - (count x i : ℝ) / N|) / 2) / N

def average (r : Rule N S) (x : Population N S) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, expect r x t (price r)) / T

def permanent (r : Rule N S) (x : Population N S) : Prop :=
  ∀ t, expect r x t (fun _ y => if ∀ i, 0 < count y i then 1 else 0) = 1

def cost (r : Rule N S) (x : Population N S) : ℝ :=
  limsup (average r x) atTop

def optimum (x : Population N S) : ℝ :=
  sInf {c : ℝ | ∃ r : Rule N S, valid r ∧ permanent r x ∧ cost r x = c}

/-- Terms with j ≥ K vanish, also when K is an integer. -/
def denominator (N : ℕ) (K : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 N, max 0 (1 - (j : ℝ) / K) * (N : ℝ)^2 /
    ((j : ℝ) * ((N : ℝ) - j))

def lowerBound (N S : ℕ) (K : ℝ) : ℝ :=
  ((S : ℝ) - (N : ℝ) / K) / denominator N K

theorem finite_lower (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S)
    (r : Rule N S) (hr : valid r) (hs : permanent r x)
    (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) (T : ℕ) (ht : 0 < T) :
    lowerBound N S K - (N : ℝ) / T ≤ average r x T := by
  sorry

theorem long_lower (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) :
    (∀ r : Rule N S, valid r → permanent r x →
      lowerBound N S K ≤ liminf (average r x) atTop) ∧
    lowerBound N S K ≤ optimum x := by
  sorry

def singletonGuard : Rule N S := fun _ x v p i =>
  if i = (if count x (x v) = 1 then x v else x p) then 1 else 0

def guardFormula (N S : ℕ) : ℝ :=
  ((N : ℝ) - 1) / N * ((Nat.stirlingFirst (N - 1) (S - 1) : ℝ) /
    (Nat.stirlingFirst N S : ℝ))

theorem guard_exact (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x) :
    valid (singletonGuard : Rule N S) ∧ permanent singletonGuard x ∧
    Tendsto (average singletonGuard x) atTop (𝓝 (guardFormula N S)) := by
  sorry

theorem one_in_thousand (hS : 2 ≤ S) (hN : 145 * S ≤ N)
    (x : Population N S) (hx : live x) :
    cost singletonGuard x < 1 / 1000 := by
  sorry

def leadingCost (N S : ℕ) : ℝ :=
  ((S : ℝ) - 1) / ((N : ℝ) * Real.log ((N : ℝ) / S))

def ratioBound (u : ℝ) : ℝ :=
  (Real.log u + Real.log (Real.log u) + 1) / (Real.log u - 1)

theorem comparison (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hu : 1 < Real.log ((N : ℝ) / S)) :
    0 < optimum x ∧ leadingCost N S / ratioBound ((N : ℝ) / S) ≤ optimum x ∧
    optimum x ≤ cost singletonGuard x ∧ cost singletonGuard x ≤ leadingCost N S ∧
    1 ≤ cost singletonGuard x / optimum x ∧
    cost singletonGuard x / optimum x ≤ ratioBound ((N : ℝ) / S) := by
  sorry

theorem uniform_limit :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ {N S : ℕ}, 2 ≤ S → S ≤ N →
      ∀ x : Population N S, live x → R ≤ (N : ℝ) / S →
        |cost singletonGuard x / optimum x - 1| < ε ∧
        |optimum x / leadingCost N S - 1| < ε ∧
        |cost singletonGuard x / leadingCost N S - 1| < ε := by
  sorry

/- Fixed samples. A response gives the acceptance probability for each possible
   number of matches with the victim among k distinct survivors. -/
abbrev Response (k : ℕ) := Fin (k + 1) → ℝ

variable {k : ℕ}

def acceptance (N a : ℕ) (q : Response k) : ℝ :=
  (∑ l : Fin (k + 1), q l * ((a - 1).choose l.val : ℝ) *
    ((N - a).choose (k - l.val) : ℝ)) / ((N - 1).choose k : ℝ)

/-- On a mismatch either keep the parent or restore the victim.
    The independent sample may include a surviving parent. -/
def veto (q : Response k) : Rule N S := fun _ x v p i =>
  let w := acceptance N (count x (x v)) q
  if x p = x v then (if i = x v then 1 else 0)
  else if i = x p then w else if i = x v then 1 - w else 0

def sampleOpt (k : ℕ) (allowed : Response k → Prop) (x : Population N S) : ℝ :=
  sInf {c : ℝ | ∃ q : Response k, (∀ l, 0 ≤ q l ∧ q l ≤ 1) ∧ allowed q ∧
    permanent (veto q) x ∧ cost (veto q) x = c}

def passPositive (k : ℕ) : Response k := fun l => if l.val = 0 then 0 else 1

def passOne (k : ℕ) : Response k := fun l => if l.val = 1 then 1 else 0

theorem sample_protection (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hk : k < N) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (hzero : q 0 = 0) :
    valid (veto q : Rule N S) ∧ permanent (veto q) x := by
  sorry

/-- Index by copies per species. Only the tail S*m > k matters for these limits. -/
theorem fixed_sample (hS : 2 ≤ S) (hk : 1 ≤ k)
    (x : ∀ m : ℕ, Population (S * m) S) (hx : ∀ m i, count (x m) i = m) :
    Tendsto (fun m => sampleOpt k Monotone (x m)) atTop
      (𝓝 ((1 - 1 / (S : ℝ))^(k + 1))) ∧
    Tendsto (fun m => cost (veto (passPositive k)) (x m)) atTop
      (𝓝 ((1 - 1 / (S : ℝ))^(k + 1))) := by
  sorry

theorem unrestricted_sample (hS : 2 ≤ S)
    (x : ∀ m : ℕ, Population (S * m) S) (hx : ∀ m i, count (x m) i = m) :
    Tendsto (fun m => ((S * m : ℕ) : ℝ) *
      sampleOpt (S + 1) (fun _ => True) (x m)) atTop (𝓝 (2 * ((S : ℝ) - 1))) ∧
    Tendsto (fun m => ((S * m : ℕ) : ℝ) *
      cost (veto (passOne (S + 1))) (x m)) atTop (𝓝 (2 * ((S : ℝ) - 1))) := by
  sorry

end SpeciesRescue
