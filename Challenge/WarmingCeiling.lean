module
public import Mathlib
@[expose] public section
noncomputable section

namespace WarmingCeiling

/-- The response of one decay mode to heating κ t^m, starting from zero. -/
def response (m : ℕ) (κ r t : ℝ) : ℝ :=
  κ * (∫ u in (0 : ℝ)..t, (t - u) ^ m * Real.exp (-(r * u)))

/-- A finite network in capacity coordinates. The capacity of box i is
`sqrtCap i ^ 2`. The columns of `mode` are the normal modes. -/
structure Network (n : ℕ) where
  area : Fin n → ℝ
  sqrtCap : Fin n → ℝ
  rate : Fin n → ℝ
  mode : Fin n → Fin n → ℝ

/-- The physical heat-loss matrix K, including exchange and local feedback. -/
def Network.loss {n : ℕ} (W : Network n) (i j : Fin n) : ℝ :=
  W.sqrtCap i * W.sqrtCap j *
    (∑ k, W.rate k * W.mode i k * W.mode j k)

/-- Positive capacities, normalized nonnegative areas, orthogonal modes,
positive decay rates, connected symmetric exchange, and zero feedback on
hidden boxes. Surface feedback may have either sign. -/
def Network.physical {n : ℕ} (W : Network n) : Prop :=
  (∀ i, 0 < W.sqrtCap i) ∧
  (∀ i, 0 ≤ W.area i) ∧
  (∑ i, W.area i) = 1 ∧
  (∀ k, 0 < W.rate k) ∧
  (∀ i j, (∑ k, W.mode i k * W.mode j k) = if i = j then 1 else 0) ∧
  (∀ k l, (∑ i, W.mode i k * W.mode i l) = if k = l then 1 else 0) ∧
  (∀ i j, i ≠ j → W.loss i j ≤ 0) ∧
  (∀ i, W.area i = 0 → (∑ j, W.loss i j) = 0) ∧
  (∀ E : Finset (Fin n), E.Nonempty → E ≠ Finset.univ →
    ∃ i ∈ E, ∃ j, j ∉ E ∧ W.loss i j < 0)

/-- The projection of area-distributed unit heating on mode k. -/
def Network.amplitude {n : ℕ} (W : Network n) (k : Fin n) : ℝ :=
  ∑ i, W.mode i k * (W.area i / W.sqrtCap i)

/-- Equilibrium temperature in box i under constant unit heating. -/
def Network.equilibrium {n : ℕ} (W : Network n) (i : Fin n) : ℝ :=
  (∑ k, W.mode i k * (W.amplitude k / W.rate k)) / W.sqrtCap i

/-- Eventual area-weighted mean warming per unit of constant heating. -/
def Network.sensitivity {n : ℕ} (W : Network n) : ℝ :=
  ∑ i, W.area i * W.equilibrium i

/-- Temperature in box i at time t under heating κ t^m from zero. -/
def Network.temperature {n : ℕ} (W : Network n) (m : ℕ) (κ t : ℝ)
    (i : Fin n) : ℝ :=
  (∑ k, W.mode i k * W.amplitude k * response m κ (W.rate k) t) /
    W.sqrtCap i

/-- The area-weighted mean temperature at a reading time. -/
def Network.warming {n : ℕ} (W : Network n) (m : ℕ) (κ t : ℝ) : ℝ :=
  ∑ i, W.area i * W.temperature m κ t i

/-- Total heat storage rate, summing capacity times the temperature
 derivative over all boxes. -/
def Network.storage {n : ℕ} (W : Network n) (m : ℕ) (κ t : ℝ) : ℝ :=
  ∑ i, W.sqrtCap i *
    (∑ k, W.mode i k * W.amplitude k *
      (κ * t ^ m - W.rate k * response m κ (W.rate k) t))

/-- Physical constraints, total capacity budget, regional cap, exact closed
warming intervals and storage upper limits. The two time lists may differ. -/
def Fits {J K n : ℕ} (m : ℕ) (κ C A : ℝ) (t lo hi : Fin J → ℝ)
    (s q : Fin K → ℝ) (W : Network n) : Prop :=
  W.physical ∧
  (∑ i, W.sqrtCap i ^ 2) ≤ C ∧
  (∀ i, W.equilibrium i ≤ A * W.sensitivity) ∧
  (∀ j, W.warming m κ (t j) ∈ Set.Icc (lo j) (hi j)) ∧
  (∀ i, W.storage m κ (s i) ≤ q i)

/-- All sensitivities attained by fitting finite networks of any size. -/
def attainable {J K : ℕ} (m : ℕ) (κ C A : ℝ) (t lo hi : Fin J → ℝ)
    (s q : Fin K → ℝ) : Set ℝ :=
  {S | ∃ (n : ℕ) (W : Network n), Fits m κ C A t lo hi s q W ∧
    W.sensitivity = S}

/-- Constant unit heating, one warming interval [a,b] at t and one storage
upper limit q at s. -/
def singleReading (C A t s a b q : ℝ) : Set ℝ :=
  attainable (J := 1) (K := 1) 0 1 C A (fun _ => t) (fun _ => a)
    (fun _ => b) (fun _ => s) (fun _ => q)

/-- The dimensionless capacity function used in the simultaneous-reading
sharpness criterion, evaluated for 0 < r < 1. -/
def sharpCost (r : ℝ) : ℝ :=
  if r ≤ Real.exp (-1) then Real.exp 1 * r * (1 - r)
  else (1 - r) / (-Real.log r)

/-- Nonnegative sums of J finite-rate response columns, allowing rate zero,
and the limiting fast column. Zero weights allow padding. -/
def responseCone {J : ℕ} (m : ℕ) (κ : ℝ) (t : Fin J → ℝ) : Set (Fin J → ℝ) :=
  {y | ∃ (d : ℝ) (r w : Fin J → ℝ), 0 ≤ d ∧
    (∀ k, 0 ≤ r k ∧ 0 ≤ w k) ∧
    ∀ j, y j = d * (κ * (t j) ^ m) +
      ∑ k, w k * response m κ (r k) (t j)}

/-- The warming box meets the ordinary interior of the response cone
in the full J-dimensional space. -/
def InteriorFit {J : ℕ} (m : ℕ) (κ : ℝ) (t lo hi : Fin J → ℝ) : Prop :=
  ∃ y ∈ Set.Icc lo hi, y ∈ interior (responseCone m κ t)

/-- The nonnegative weights that can be reserved on the zero-decay record
while the residual record is in the cone and the total fits the box. -/
def zeroWeights {J : ℕ} (m : ℕ) (κ : ℝ) (t lo hi : Fin J → ℝ) : Set ℝ :=
  {β | 0 ≤ β ∧ ∃ y ∈ Set.Icc lo hi,
    y - β • (fun j => response m κ 0 (t j)) ∈ responseCone m κ t}

/-- The polynomial response column for a common time unit Δ and
observation times k j times Δ. -/
def polyColumn {J : ℕ} (Δ : ℝ) (k : Fin J → ℕ) (z : ℝ) : Fin J → ℝ :=
  fun j => Δ * (∑ i ∈ Finset.range (k j), z ^ i)

/-- Sums of at most J nonnegative multiples of polynomial columns with
parameters in [0,1], padded with zero weights if necessary. -/
def polyRemainders {J : ℕ} (Δ : ℝ) (k : Fin J → ℕ) : Set (Fin J → ℝ) :=
  {y | ∃ z w : Fin J → ℝ,
    (∀ i, z i ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ w i) ∧
    y = ∑ i, w i • polyColumn Δ k (z i)}

/-- A. The inclusive cutoff for one warming interval and one storage limit,
including readings made at different positive times. -/
theorem single_threshold (C A t s a b q : ℝ) (hC : 0 < C)
    (ht : 0 < t) (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) :
    (¬ BddAbove (singleReading C A t s a b q)) ↔
      1 ≤ A ∧ 1 ≤ A * q ∧ t ≤ A ^ 2 * C * b := by
  sorry

/-- B. For simultaneous readings the energy-budget ceiling holds when Aq < 1.
The capacity condition is necessary and sufficient for that ceiling to be
the least upper bound, even for an exact warming reading. -/
theorem single_sharp (C A t a b q : ℝ) (hC : 0 < C) (hA : 1 ≤ A)
    (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (hq : 0 < q) (hr : A * q < 1) :
    (∀ S ∈ singleReading C A t t a b q, S ≤ b / (1 - A * q)) ∧
    (IsLUB (singleReading C A t t a b q) (b / (1 - A * q)) ↔
      t * sharpCost (A * q) ≤ A ^ 2 * C * b) := by
  sorry

/-- C. The exact finite-record threshold. An interior fit guarantees a
positive attained maximum zero-rate weight. All inequalities on the cap
include equality and the readings are not widened. -/
theorem finite_threshold {J K : ℕ} (m : ℕ) (κ C A : ℝ)
    (t lo hi : Fin J → ℝ) (s q : Fin K → ℝ)
    (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C)
    (ht : ∀ j, 0 < t j) (hdist : Function.Injective t)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j, lo j ≤ hi j)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i) :
    (InteriorFit m κ t lo hi →
      ∃ β : ℝ, 0 < β ∧ IsGreatest (zeroWeights m κ t lo hi) β) ∧
    ((¬ BddAbove (attainable m κ C A t lo hi s q)) ↔
      InteriorFit m κ t lo hi ∧ 1 ≤ A ∧
      (∀ i, κ * (s i) ^ m ≤ A * q i) ∧
      ∃ β : ℝ, IsGreatest (zeroWeights m κ t lo hi) β ∧
        1 ≤ A ^ 2 * C * β) := by
  sorry

/-- D. Unbounded sensitivity can be witnessed using at most 2J+2 surface
boxes, no hidden boxes and positive exchange between every distinct pair. -/
theorem small_witnesses {J K : ℕ} (m : ℕ) (κ C A : ℝ)
    (t lo hi : Fin J → ℝ) (s q : Fin K → ℝ)
    (hJ : 0 < J) (hκ : 0 < κ) (hC : 0 < C)
    (ht : ∀ j, 0 < t j) (hdist : Function.Injective t)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j, lo j ≤ hi j)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i)
    (hu : ¬ BddAbove (attainable m κ C A t lo hi s q)) :
    ∀ B : ℝ, ∃ (n : ℕ) (W : Network n), n ≤ 2 * J + 2 ∧
      (∀ i, 0 < W.area i) ∧ (∀ i j, i ≠ j → W.loss i j < 0) ∧
      Fits m κ C A t lo hi s q W ∧ B < W.sensitivity := by
  sorry

/-- E. A finite polynomial test for constant unit heating at integer
multiples of a common time unit. The matrix P certifies independence of
the J columns in the first record. The second record may be different. -/
theorem polynomial_threshold {J K : ℕ} (Δ C A : ℝ) (k : Fin J → ℕ)
    (lo hi : Fin J → ℝ) (s q : Fin K → ℝ)
    (hJ : 0 < J) (hΔ : 0 < Δ) (hC : 0 < C)
    (hk : ∀ j, 0 < k j) (hdist : Function.Injective k)
    (hlo : ∀ j, 0 ≤ lo j) (hbox : ∀ j, lo j ≤ hi j)
    (hs : ∀ i, 0 < s i) (hq : ∀ i, 0 < q i) :
    (¬ BddAbove (attainable 0 1 C A (fun j => (k j : ℝ) * Δ) lo hi s q)) ↔
      1 ≤ A ∧ (∀ i, 1 ≤ A * q i) ∧
      (∃ x w : Fin J → ℝ,
        (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < w i) ∧
        (∃ P : Fin J → Fin J → ℝ, ∀ i j,
          (∑ l, P i l * polyColumn Δ k (x j) l) = if i = j then 1 else 0) ∧
        ∃ y ∈ polyRemainders Δ k,
          (∑ i, w i • polyColumn Δ k (x i)) + y ∈ Set.Icc lo hi) ∧
      (∃ β : ℝ, 0 ≤ β ∧ 1 ≤ A ^ 2 * C * β ∧
        ∃ y ∈ polyRemainders Δ k,
          β • polyColumn Δ k 1 + y ∈ Set.Icc lo hi) := by
  sorry

/-- F. Exact warming of 1 and 3/2 at times 1 and 2 gives an interior
record with greatest zero-rate weight 1/2 and an explicit inclusive cutoff. -/
theorem two_exact_readings (C A s q : ℝ) (hC : 0 < C)
    (hs : 0 < s) (hq : 0 < q) :
    InteriorFit (J := 2) 0 1 ![1, 2] ![1, 3 / 2] ![1, 3 / 2] ∧
    IsGreatest (zeroWeights (J := 2) 0 1 ![1, 2] ![1, 3 / 2] ![1, 3 / 2])
      (1 / 2) ∧
    ((¬ BddAbove (attainable (J := 2) (K := 1) 0 1 C A
      ![1, 2] ![1, 3 / 2] ![1, 3 / 2] (fun _ => s) (fun _ => q))) ↔
      1 ≤ A ∧ 1 ≤ A * q ∧ 2 ≤ A ^ 2 * C) := by
  sorry

/-- G. The formulas above are the physics: box temperatures start at zero and
solve capacity * dT/dt = heating - exchange and feedback, and the equilibrium
temperatures balance constant unit heating. -/
theorem energy_balance {n : ℕ} (W : Network n) (hW : W.physical)
    (m : ℕ) (κ t : ℝ) (i : Fin n) :
    W.temperature m κ 0 i = 0 ∧
    HasDerivAt (fun x => W.temperature m κ x i)
      ((W.area i * (κ * t ^ m) - ∑ j, W.loss i j * W.temperature m κ t j) /
        W.sqrtCap i ^ 2) t ∧
    (∑ j, W.loss i j * W.equilibrium j) = W.area i := by
  sorry

/-- H. Normal-mode coordinates lose nothing: any positive capacities c, any
areas p and any symmetric positive definite heat-loss matrix K come from a
network in the form used here. -/
theorem every_network {n : ℕ} (c p : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i, 0 < c i) (hK : K.PosDef) :
    ∃ W : Network n, W.area = p ∧ (∀ i, 0 < W.sqrtCap i) ∧
      (∀ i, W.sqrtCap i ^ 2 = c i) ∧ (∀ k, 0 < W.rate k) ∧
      (∀ i j, (∑ k, W.mode i k * W.mode j k) = if i = j then 1 else 0) ∧
      (∀ k l, (∑ i, W.mode i k * W.mode i l) = if k = l then 1 else 0) ∧
      ∀ i j, W.loss i j = K i j := by
  sorry

end WarmingCeiling
