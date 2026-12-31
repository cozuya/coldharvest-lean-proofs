module
public import Mathlib
@[expose] public section
noncomputable section

namespace LastingHeat

open Polynomial

/-- A finite transition matrix with bidirectional support and a strictly positive power,
with its strictly positive stationary probability vector. -/
def IsChain {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧
  (∀ i, ∑ j, P i j = 1) ∧
  (∀ i j, 0 < P i j ↔ 0 < P j i) ∧
  (∃ h : ℕ, 1 ≤ h ∧ ∀ i j, 0 < (P ^ h) i j) ∧
  (∀ i, 0 < p i) ∧
  (∑ i, p i = 1) ∧
  (∀ j, ∑ i, p i * P i j = p j)

/-- Total return probability at time k, summed over the starting states. -/
def returns {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : ℝ :=
  (P ^ k).trace

/-- Equality of the complete nonzero eigenvalue lists, counting algebraic multiplicities.
Equivalently, all positive power traces agree. The two orders may differ. -/
def SameModes {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → returns P k = returns Q k

/-- Stationary probability of a particular directed step. -/
def flow {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (i j : Fin n) : ℝ := p i * P i j

/-- Entropy production per step. Absent edges contribute zero. -/
def cost {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if 0 < flow P p i j then
    flow P p i j * Real.log (flow P p i j / flow P p j i) else 0

/-- A lower bound applying to every realization, of every finite order. -/
def CostFloor {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  ∀ m : ℕ, ∀ Q : Matrix (Fin m) (Fin m) ℝ, ∀ q : Fin m → ℝ,
    IsChain Q q → SameModes P Q → c ≤ cost Q q

/-- The quadratic form of a real matrix. -/
def quad {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * S i j * x j

/-- Symmetry and entrywise nonnegativity. -/
def SymNonneg {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, S i j = S j i) ∧ (∀ i j, 0 ≤ S i j)

/-- A symmetric comparison matrix. There is deliberately no first-trace constraint. -/
def Comparison {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  SymNonneg S ∧ ∀ k : ℕ, 2 ≤ k → returns S k ≤ returns P k

/-- A common upper bound on the largest eigenvalue of every comparison matrix. -/
def Ceiling {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) : Prop :=
  ∀ m : ℕ, ∀ S : Matrix (Fin m) (Fin m) ℝ, Comparison P S →
    ∀ x : Fin m → ℝ, (∑ i, x i ^ 2) = 1 → quad S x ≤ r

/-- Comparison Rayleigh quotients can be found above every number below one. -/
def NearOne {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ r : ℝ, r < 1 → ¬ Ceiling P r

/-- The entropy bound as a function of the comparison ceiling, used for 0 < r < 1. -/
def heatBound (r : ℝ) : ℝ :=
  let u := Real.sqrt (1 - r ^ 2)
  u * Real.log ((1 + u) / (1 - u))

/-- The finite comparison test. The top Rayleigh quotient is exactly one.
A zero return budget must be met exactly, even with the stated tolerance. -/
def Passes {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ^ 100 ∧
    ∃ S : Matrix (Fin m) (Fin m) ℝ,
      SymNonneg S ∧ (∀ i, S i i = 0) ∧
      (∀ x : Fin m → ℝ, (∑ i, x i ^ 2) = 1 → quad S x ≤ 1) ∧
      (∃ x : Fin m → ℝ, (∑ i, x i ^ 2) = 1 ∧ quad S x = 1) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ N →
        returns S k ≤ returns P k + 1 / (N : ℝ) ^ 6 ∧
        (returns P k = 0 → returns S k = 0)

/-- A reversible chain and a possibly empty strictly substochastic nonnegative
block whose positive power traces add up to the specified ones. -/
def SplitWitness {n a b : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin a) (Fin a) ℝ) (p : Fin a → ℝ)
    (D : Matrix (Fin b) (Fin b) ℝ) : Prop :=
  IsChain A p ∧ (∀ i j, p i * A i j = p j * A j i) ∧
  (∀ i j, 0 ≤ D i j) ∧ (∀ i, ∑ j, D i j < 1) ∧
  ∀ k : ℕ, 1 ≤ k → returns P k = returns A k + returns D k

/-- A split with at most M states altogether. -/
def SplitsWithin {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (M : ℕ) : Prop :=
  ∃ a b : ℕ, a + b ≤ M ∧
    ∃ A : Matrix (Fin a) (Fin a) ℝ, ∃ p : Fin a → ℝ,
      ∃ D : Matrix (Fin b) (Fin b) ℝ, SplitWitness P A p D

/-- A rational four-state chain with modes 1, 1/5 and a conjugate pair
of modulus 19/100 at angles plus and minus π/3. -/
def oddExample : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 400 : ℝ) • !![139, 101, 99, 61; 101, 139, 61, 99;
                       23, 137, 139, 101; 137, 23, 101, 139]

/-- A rational four-state chain with a nonreal pair and a reversible singleton split. -/
def cheapExample : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 8 : ℝ) • !![5, 1, 1, 1; 1, 2, 3, 2; 1, 2, 2, 3; 1, 3, 2, 2]

/-- A rational four-state chain with modes 1, 1/4 and −3/20 ± i/40. -/
def nonsplitExample : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 80 : ℝ) • !![19, 31, 16, 14; 31, 19, 14, 16;
                     14, 16, 19, 31; 16, 14, 31, 19]

/-- A real quartic specified by two linear factors and a monic quadratic factor. -/
def fourModes (b a c : ℝ) : Polynomial ℝ :=
  (X - 1) * (X - C b) * (X ^ 2 + C a * X + C c)

/-- A common comparison ceiling below one gives the sharp affinity bound
on the cost of every competitor, including competitors of unbounded order. -/
theorem entropy_floor {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) {r : ℝ} (hr : r < 1) (h : Ceiling P r) :
    0 < r ∧ 0 < heatBound r ∧ CostFloor P (heatBound r) := by
  sorry

/-- A strictly positive reversible part permits exact, strictly positive
realizations of arbitrarily small cost, with no extra states beyond the split. -/
theorem positive_split_converse {n a b : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin a) (Fin a) ℝ} {p : Fin a → ℝ}
    {D : Matrix (Fin b) (Fin b) ℝ} (hs : SplitWitness P A p D)
    (ha : ∀ i j, 0 < A i j) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin (a + b)) (Fin (a + b)) ℝ,
      ∃ q : Fin (a + b) → ℝ, IsChain Q q ∧ (∀ i j, 0 < Q i j) ∧
        SameModes P Q ∧ cost Q q < ε := by
  sorry

/-- Bounded finite tests characterize approach to one on the comparison side.
A single failure also certifies a dimension-independent entropy floor. -/
theorem finite_tests {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) :
    (NearOne P ↔ ∀ N : ℕ, 100 ≤ N → returns P 2 ≤ (N : ℝ) → Passes P N) ∧
    (∀ N : ℕ, 100 ≤ N → returns P 2 ≤ (N : ℝ) → ¬ Passes P N →
      Ceiling P (1 - 1 / (N : ℝ) ^ 15) ∧ CostFloor P (1 / (N : ℝ) ^ 15)) := by
  sorry

/-- Three finite moment obstructions, using an even trace, a midpoint of two
even orders, or the second trace and one higher trace. -/
theorem moment_obstructions {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : (∃ k : ℕ, 1 ≤ k ∧ returns P (2 * k) ≤ r ^ (2 * k)) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        returns P (a + b) + Real.sqrt ((returns P (2 * a) - r ^ (2 * a)) *
          (returns P (2 * b) - r ^ (2 * b))) ≤ r ^ (a + b)) ∨
      (∃ k : ℕ, 2 ≤ k ∧
        returns P k + (Real.sqrt (returns P 2 - r ^ 2)) ^ k ≤ r ^ k)) :
    Ceiling P r ∧ CostFloor P (heatBound r) := by
  sorry

/-- Positive power traces remember exactly the characteristic polynomial
up to zero roots, for arbitrary real square matrices, including order zero. -/
theorem sameModes_iff_charpoly {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    SameModes P Q ↔ P.charpoly * (X : Polynomial ℝ) ^ m =
      Q.charpoly * (X : Polynomial ℝ) ^ n := by
  sorry

/-- If costs tend to zero at bounded order, the modes split at that order.
The transient block can be chosen with every row sum strictly below one. -/
theorem bounded_size_split {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) {M : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, m ≤ M ∧
      ∃ Q : Matrix (Fin m) (Fin m) ℝ, ∃ q : Fin m → ℝ,
        IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε) :
    SplitsWithin P M := by
  sorry

/-- Every positive even trace exceeds one, yet the third trace forces a cost
above 0.0068. The best comparison ceiling is specified exactly. -/
theorem odd_example :
    IsChain oddExample (fun _ => 1 / 4) ∧
    oddExample.charpoly = fourModes (1 / 5) (-(19 / 100)) ((19 / 100) ^ 2) ∧
    (∀ j : ℕ, 1 ≤ j → 1 < returns oddExample (2 * j)) ∧
    (∃ x : ℝ, 99829 / 100000 < x ∧ x < 9983 / 10000 ∧
      x ^ 3 - (Real.sqrt (10039 / 10000 - x ^ 2)) ^ 3 = 497141 / 500000 ∧
      ∀ r : ℝ, Ceiling oddExample r ↔ x ≤ r) ∧
    (∃ c : ℝ, 17 / 2500 < c ∧ CostFloor oddExample c) := by
  sorry

/-- A nonreal pair can coexist with arbitrarily small entropy production
even in strictly positive four-state realizations of exactly the same modes. -/
theorem cheap_example :
    IsChain cheapExample (fun _ => 1 / 4) ∧
    cheapExample.charpoly = fourModes (1 / 2) (1 / 8) (1 / 64) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, ∃ q : Fin 4 → ℝ,
      IsChain Q q ∧ (∀ i j, 0 < Q i j) ∧ SameModes cheapExample Q ∧ cost Q q < ε) := by
  sorry

/-- The scalar comparison works, and all the bounded tests pass, but no split
exists and every fixed bound on the number of states entails a positive floor. -/
theorem nonsplit_example :
    IsChain nonsplitExample (fun _ => 1 / 4) ∧
    nonsplitExample.charpoly = fourModes (1 / 4) (3 / 10) (37 / 1600) ∧
    (∀ k : ℕ, 2 ≤ k → 1 < returns nonsplitExample k) ∧
    NearOne nonsplitExample ∧
    (∀ N : ℕ, 100 ≤ N → Passes nonsplitExample N) ∧
    (∀ M : ℕ, ¬ SplitsWithin nonsplitExample M) ∧
    (∀ M : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, m ≤ M →
      ∀ Q : Matrix (Fin m) (Fin m) ℝ, ∀ q : Fin m → ℝ,
        IsChain Q q → SameModes nonsplitExample Q → c ≤ cost Q q) := by
  sorry

end LastingHeat
