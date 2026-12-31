module
public import Mathlib
@[expose] public section
noncomputable section

namespace LinkedAncestry

/-- Instantaneous backward rates. The merger rates are `a` in A and `d` in B.
The movement rates are `m` from A to B and `n` from B to A, per lineage.
A lineage carrying both positions splits at rate `r * q` at spacing `r`. -/
structure Rates where
  a : ℝ
  d : ℝ
  m : ℝ
  n : ℝ
  q : ℝ

/-- Smoothness of a real curve, using extensions past the observation interval. -/
def SmoothCurve (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ContDiff ℝ k f

/-- A smooth rate that is strictly positive throughout the observation interval. -/
def PositiveRate (L : ℝ) (f : ℝ → ℝ) : Prop :=
  SmoothCurve f ∧ ∀ t ∈ Set.Icc 0 L, 0 < f t

/-- The five rates are smooth and strictly positive on the closed interval. -/
structure Admissible (L : ℝ) (h : ℝ → Rates) : Prop where
  a_pos : PositiveRate L (fun t => (h t).a)
  d_pos : PositiveRate L (fun t => (h t).d)
  m_pos : PositiveRate L (fun t => (h t).m)
  n_pos : PositiveRate L (fun t => (h t).n)
  q_pos : PositiveRate L (fun t => (h t).q)

/-- Generator for an unresolved pair at one position, in order AA, AB, BB.
Merger removes the pair from these three states. -/
def pairQ (c : Rates) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(2 * c.m + c.a), 2 * c.m, 0;
     c.n, -(c.n + c.m), c.m;
     0, 2 * c.n, -(2 * c.n + c.d)]

/-- Resolution rates of a single pair in states AA, AB, BB. -/
def hazard (c : Rates) : Fin 3 → ℝ := ![c.a, 0, c.d]

/-- Generator on test functions while neither position has resolved.
Copies within a position are unordered. The two positions are interchangeable.
The state order is as follows.
0,1,2 are two double carriers in AA, AB, BB.
3,4,5 are a double in A and two singles in AA, AB, BB.
6,7,8 are a double in B and two singles in AA, AB, BB.
9,10,11,12,13,14 are four singles, with the two pairs respectively in
(AA,AA), (AA,AB), (AA,BB), (AB,AB), (AB,BB), (BB,BB).
A double carries both positions. The two singles in a three-lineage state
carry different positions. Each term `rate * (y j - y i)` is an event
from i to j. A term `-rate * y i` removes the state upon resolution.
Disjoint material can merge, including all four cross-position choices
in a four-lineage state. -/
def linkedQ (c : Rates) (r : ℝ) (y : Fin 15 → ℝ) : Fin 15 → ℝ :=
  let a := c.a
  let d := c.d
  let m := c.m
  let n := c.n
  let b := r * c.q
  ![2*m*(y 1-y 0) + 2*b*(y 3-y 0) - a*y 0,
    m*(y 2-y 1) + n*(y 0-y 1) + b*(y 5-y 1) + b*(y 6-y 1),
    2*n*(y 1-y 2) + 2*b*(y 8-y 2) - d*y 2,
    m*(y 6-y 3) + 2*m*(y 4-y 3) + a*(y 0-y 3) + b*(y 9-y 3) - 2*a*y 3,
    m*(y 7-y 4) + m*(y 5-y 4) + n*(y 3-y 4) + b*(y 10-y 4) - a*y 4,
    m*(y 8-y 5) + 2*n*(y 4-y 5) + d*(y 1-y 5) + b*(y 12-y 5),
    n*(y 3-y 6) + 2*m*(y 7-y 6) + a*(y 1-y 6) + b*(y 12-y 6),
    n*(y 4-y 7) + n*(y 6-y 7) + m*(y 8-y 7) + b*(y 13-y 7) - d*y 7,
    n*(y 5-y 8) + 2*n*(y 7-y 8) + d*(y 2-y 8) + b*(y 14-y 8) - 2*d*y 8,
    4*m*(y 10-y 9) + 4*a*(y 3-y 9) - 2*a*y 9,
    2*m*(y 12-y 10) + m*(y 11-y 10) + n*(y 9-y 10) + 2*a*(y 4-y 10) - a*y 10,
    2*m*(y 13-y 11) + 2*n*(y 10-y 11) - (a+d)*y 11,
    2*m*(y 13-y 12) + 2*n*(y 10-y 12) + a*(y 5-y 12) + d*(y 6-y 12),
    2*n*(y 12-y 13) + n*(y 11-y 13) + m*(y 14-y 13) + 2*d*(y 7-y 13) - d*y 13,
    4*n*(y 13-y 14) + 4*d*(y 8-y 14) - 2*d*y 14]

/-- Flux resolving one specified position alone, weighted by `y` of the
remaining pair. The two orientations of a mixed state have equal weight.
This same column applies with the two positions interchanged. -/
def firstExit (c : Rates) (y : Fin 3 → ℝ) : Fin 15 → ℝ :=
  let a := c.a
  let d := c.d
  ![0, 0, 0, a*y 0, a*y 1/2, 0, 0, d*y 1/2, d*y 2,
    a*y 0, a*y 1/2, (a*y 2+d*y 0)/2, 0, d*y 1/2, d*y 2]

/-- A rate history and its ordinary finite-state forward equations.
`U` is the single-pair fundamental matrix. `V` solves the backward
matrix equation from the identity. `P r` starts with two double carriers
in A, for every positive spacing. Its equation is tested against every
fixed column. Only the equations on the observation interval are imposed. -/
structure Model (L : ℝ) where
  rate : ℝ → Rates
  allowed : Admissible L rate
  U : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  V : ℝ → Matrix (Fin 3) (Fin 3) ℝ
  P : ℝ → ℝ → Fin 15 → ℝ
  U_smooth : ∀ i j, SmoothCurve (fun t => U t i j)
  V_smooth : ∀ i j, SmoothCurve (fun t => V t i j)
  P_smooth : ∀ r : ℝ, 0 < r → ∀ i, SmoothCurve (fun t => P r t i)
  U_zero : U 0 = 1
  V_zero : V 0 = 1
  P_zero : ∀ r : ℝ, 0 < r → P r 0 = fun i => if i = 0 then 1 else 0
  U_eq : ∀ t ∈ Set.Icc 0 L, ∀ i j,
    HasDerivAt (fun s => U s i j) ((U t * pairQ (rate t)) i j) t
  V_eq : ∀ t ∈ Set.Icc 0 L, ∀ i j,
    HasDerivAt (fun s => V s i j) (-(pairQ (rate t) * V t) i j) t
  P_eq : ∀ r : ℝ, 0 < r → ∀ t ∈ Set.Icc 0 L, ∀ y : Fin 15 → ℝ,
    HasDerivAt (fun s => dotProduct (P r s) y)
      (dotProduct (P r t) (linkedQ (rate t) r y)) t

/-- Density along the diagonal of the two ancestry times. -/
def simultaneous {L : ℝ} (M : Model L) (r t : ℝ) : ℝ :=
  M.P r t 0 * (M.rate t).a + M.P r t 2 * (M.rate t).d

/-- For s < t, the density of (T₁,T₂) at (s,t), also its density at (t,s).
The second equality of orientations comes from interchange of the positions.
This is the density for each order separately. -/
def ordered {L : ℝ} (M : Model L) (r s t : ℝ) : ℝ :=
  dotProduct (M.P r s) (firstExit (M.rate s)
    (Matrix.mulVec (M.V s * M.U t) (hazard (M.rate t))))

/-- Density at s for one specified position resolving at s and the other
still unresolved at L. It applies to either choice of the first position. -/
def oneLater {L : ℝ} (M : Model L) (r s : ℝ) : ℝ :=
  dotProduct (M.P r s) (firstExit (M.rate s)
    (Matrix.mulVec (M.V s * M.U L) (fun _ => 1)))

/-- Both ancestry times are recorded as later than L. -/
def bothLater {L : ℝ} (M : Model L) (r : ℝ) : ℝ :=
  ∑ i : Fin 15, M.P r L i

/-- Equality of all components of the censored joint law at a known spacing.
Densities are compared on the open parts of their domains. -/
def SameLaw {L : ℝ} (M N : Model L) (r : ℝ) : Prop :=
  (∀ t ∈ Set.Ioo 0 L, simultaneous M r t = simultaneous N r t) ∧
  (∀ s t : ℝ, 0 < s → s < t → t < L → ordered M r s t = ordered N r s t) ∧
  (∀ s ∈ Set.Ioo 0 L, oneLater M r s = oneLater N r s) ∧
  bothLater M r = bothLater N r

/-- Positive observed spacings with a finite accumulation point, possibly zero. -/
def Spacings (S : Set ℝ) : Prop :=
  (∀ r ∈ S, 0 < r) ∧
  ∃ x : ℝ, ∀ ε : ℝ, 0 < ε → ∃ r ∈ S, r ≠ x ∧ |r-x| < ε

/-- A. The model class is nonempty, and every admissible history has the
required solutions of the finite forward and backward equations. -/
theorem models_exist (L : ℝ) (hL : 0 < L) :
    Nonempty (Model L) ∧
    ∀ h : ℝ → Rates, Admissible L h → ∃ M : Model L, M.rate = h := by
  sorry

/-- B. A single known positive spacing identifies all five constant rates. -/
theorem constant_identification {L : ℝ} (hL : 0 < L) (M N : Model L)
    (hM : ∀ t ∈ Set.Icc 0 L, M.rate t = M.rate 0)
    (hN : ∀ t ∈ Set.Icc 0 L, N.rate t = N.rate 0)
    (r : ℝ) (hr : 0 < r) (hdata : SameLaw M N r) :
    Set.EqOn M.rate N.rate (Set.Icc 0 L) := by
  sorry

/-- C. Smooth identification under a local condition on the first history.
Whenever merger rates agree at an interior time, movement rates or the
slopes of the merger rates must differ there. -/
theorem identification_off_balance {L : ℝ} (hL : 0 < L) (M N : Model L)
    (S : Set ℝ) (hS : Spacings S) (hdata : ∀ r ∈ S, SameLaw M N r)
    (hoff : ∀ t ∈ Set.Ioo 0 L, (M.rate t).a = (M.rate t).d →
      (M.rate t).m ≠ (M.rate t).n ∨
      deriv (fun u => (M.rate u).a) t ≠ deriv (fun u => (M.rate u).d) t) :
    Set.EqOn M.rate N.rate (Set.Icc 0 L) := by
  sorry

/-- D. Full smooth identification, including equal community rates, tangencies,
and histories with linearly dependent single-position density curves.
Only the two chromosomes initially in A are observed. -/
theorem smooth_identification {L : ℝ} (hL : 0 < L) (M N : Model L)
    (S : Set ℝ) (hS : Spacings S) (hdata : ∀ r ∈ S, SameLaw M N r) :
    Set.EqOn M.rate N.rate (Set.Icc 0 L) := by
  sorry

end LinkedAncestry
