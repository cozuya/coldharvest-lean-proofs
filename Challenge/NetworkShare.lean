module
public import Mathlib
@[expose] public section

noncomputable section

open scoped BigOperators

namespace NetworkShare

/-- A finite network. `c x y` is the strength of the link between `x` and `y` (zero means no link),
`T` is the set of terminals, and every vertex is linked, perhaps through others, to a terminal. -/
structure IsNetwork {V : Type} [Fintype V]
    (c : V → V → ℝ) (T : Finset V) : Prop where
  symm : ∀ x y, c x y = c y x
  nonneg : ∀ x y, 0 ≤ c x y
  diag : ∀ x, c x x = 0
  reach : ∀ x, ∃ t ∈ T, Relation.ReflTransGen (fun u v => 0 < c u v) x t

/-- `h x` is the chance that a walk from `x`, stepping along links in proportion to their strength,
meets the terminal `b` before any other terminal. -/
def IsPotential {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (b : V) (h : V → ℝ) : Prop :=
  (∀ t ∈ T, h t = if t = b then 1 else 0) ∧
  ∀ x, x ∉ T → ∑ y, c x y * (h x - h y) = 0

def potential {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (b : V) : V → ℝ :=
  Classical.epsilon (fun h : V → ℝ => IsPotential c T b h)

/-- Equilibrium conversions from terminal `a` whose next terminal is `b`. -/
def traffic {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (a b : V) : ℝ :=
  ∑ y, c a y * potential c T b y

/-- All conversions from `a` to other terminals. -/
def total {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (a : V) : ℝ :=
  ∑ b ∈ T.erase a, traffic c T a b

/-- Geometric mean of the fraction of conversions from `a` that end at `b` and the reverse one. -/
def share {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (a b : V) : ℝ :=
  Real.sqrt ((traffic c T a b / total c T a) * (traffic c T b a / total c T b))

/-- The number `d ≥ 0` with `cosh d = 1 / p`. -/
def loss (p : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (1 - p ^ 2)) / p)

def Within {V : Type} (K : ℝ) (c c' : V → V → ℝ) : Prop :=
  ∀ x y, c' x y ≤ K * c x y ∧ c x y ≤ K * c' x y

/-- A route from `a` to `b` without repeated vertices that passes no other terminal. -/
def IsRoute {V : Type}
    (c : V → V → ℝ) (T : Finset V) (a b : V) (l : List V) : Prop :=
  l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup ∧
  l.IsChain (fun u v => 0 < c u v) ∧
  ∀ x ∈ l, x ∈ T → x = a ∨ x = b

def RoutesAtMost {V : Type}
    (c : V → V → ℝ) (T : Finset V) (a b : V) (N : ℕ) : Prop :=
  ∀ l : List V, IsRoute c T a b l → l.length ≤ N + 1

theorem potential_exists_unique {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (hc : IsNetwork c T) (b : V) :
    ∃! h : V → ℝ, IsPotential c T b h := by
  sorry

theorem share_basics {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (hc : IsNetwork c T)
    (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b) :
    traffic c T a b = traffic c T b a ∧ 0 ≤ traffic c T a b ∧
    0 ≤ share c T a b ∧ share c T a b ≤ 1 := by
  sorry

theorem share_comparison {V : Type} [Fintype V] [DecidableEq V]
    (K : ℝ) (hK : 1 ≤ K) (c c' : V → V → ℝ) (T : Finset V)
    (hc : IsNetwork c T) (hc' : IsNetwork c' T) (hK' : Within K c c')
    (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b) :
    0 < total c' T a ∧ 0 < total c' T b ∧
    (share c' T a b = 0 ↔ share c T a b = 0) ∧
    (share c' T a b = 1 ↔ share c T a b = 1) ∧
    (0 < share c T a b → share c T a b < 1 →
      loss (share c' T a b) ≤ K * loss (share c T a b)) := by
  sorry

theorem share_comparison_short_routes {V : Type} [Fintype V] [DecidableEq V]
    (K : ℝ) (hK : 1 ≤ K) (c c' : V → V → ℝ) (T : Finset V)
    (hc : IsNetwork c T) (hc' : IsNetwork c' T) (hK' : Within K c c')
    (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b)
    (N : ℕ) (hN : 1 ≤ N) (hroutes : RoutesAtMost c T a b N)
    (hp₀ : 0 < share c T a b) (hp₁ : share c T a b < 1) :
    Real.sinh (loss (share c' T a b) / (2 * N)) ≤
      K * Real.sinh (loss (share c T a b) / (2 * N)) := by
  sorry

theorem exact_realization {I : Type}
    (K : I → I → ℝ) (hK : ∀ i j, K i j = K j i)
    (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ i j, Real.sinh (loss (p j) / (2 * N)) ≤
      K i j * Real.sinh (loss (p i) / (2 * N))) :
    ∃ (m : ℕ) (c : I → Fin (m + 3) → Fin (m + 3) → ℝ),
      (∀ i, IsNetwork (c i) {0, 1, 2}) ∧
      (∀ i j x y, c j x y ≤ K i j * c i x y) ∧
      (∀ i, RoutesAtMost (c i) {0, 1, 2} 0 1 N) ∧
      ∀ i, 0 < total (c i) {0, 1, 2} 0 ∧ 0 < total (c i) {0, 1, 2} 1 ∧
        share (c i) {0, 1, 2} 0 1 = p i := by
  sorry

theorem approximate_realization {I : Type} [Finite I]
    (K : I → I → ℝ) (hK : ∀ i j, K i j = K j i)
    (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (h : ∀ i j, loss (p j) ≤ K i j * loss (p i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (c : I → Fin (m + 3) → Fin (m + 3) → ℝ),
      (∀ i, IsNetwork (c i) {0, 1, 2}) ∧
      (∀ i j x y, c j x y ≤ K i j * c i x y) ∧
      ∀ i, 0 < total (c i) {0, 1, 2} 0 ∧ 0 < total (c i) {0, 1, 2} 1 ∧
        |share (c i) {0, 1, 2} 0 1 - p i| < ε := by
  sorry

theorem lower_bound_is_sharp
    (K : ℝ) (hK : 1 ≤ K) (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (c c' : Fin (m + 3) → Fin (m + 3) → ℝ),
      IsNetwork c {0, 1, 2} ∧ IsNetwork c' {0, 1, 2} ∧ Within K c c' ∧
      0 < total c {0, 1, 2} 0 ∧ 0 < total c {0, 1, 2} 1 ∧
      share c {0, 1, 2} 0 1 = p ∧
      share c' {0, 1, 2} 0 1 < 1 / Real.cosh (K * loss p) + ε := by
  sorry

theorem half_stays_above_one_seventh :
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      (c c' : V → V → ℝ) (T : Finset V) (a b : V),
      IsNetwork c T → IsNetwork c' T → Within 2 c c' →
      a ∈ T → b ∈ T → a ≠ b →
      0 < total c T a → 0 < total c T b →
      share c T a b = 1 / 2 → 1 / 7 ≤ share c' T a b) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (c c' : Fin (m + 3) → Fin (m + 3) → ℝ),
        IsNetwork c {0, 1, 2} ∧ IsNetwork c' {0, 1, 2} ∧ Within 2 c c' ∧
        0 < total c {0, 1, 2} 0 ∧ 0 < total c {0, 1, 2} 1 ∧
        share c {0, 1, 2} 0 1 = 1 / 2 ∧
        share c' {0, 1, 2} 0 1 < 1 / 7 + ε) := by
  sorry

end NetworkShare

end
