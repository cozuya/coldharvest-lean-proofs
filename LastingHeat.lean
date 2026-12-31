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

section
open Real Set
variable {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ} {q : Fin m → ℝ}

/-- The geometric mean of opposite transition probabilities compares closed walks.
Cauchy–Schwarz propagates the comparison one step at a time. -/
def affinity (Q : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => √(Q i j * Q j i)

lemma powNN (h : ∀ i j, 0 ≤ Q i j) (k : ℕ) (i j : Fin m) :
    0 ≤ (Q^k) i j := by
  induction k generalizing j with
  | zero => simp [Matrix.one_apply]; split <;> simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih l) (h l j)

lemma affinityPow (h : ∀ i j, 0 ≤ Q i j) (k : ℕ) (i j : Fin m) :
    (affinity Q ^ k) i j ≤ √((Q^k) i j * (Q^k) j i) := by
  induction k generalizing i j with
  | zero =>
    by_cases e : i = j <;> simp [e,Ne.symm]
  | succ k ih =>
    have a (l : Fin m) := mul_nonneg (powNN h k i l) (h l j)
    have b (l : Fin m) := mul_nonneg (h j l) (powNN h k l i)
    rw [pow_succ, Matrix.mul_apply, sqrt_mul (powNN h _ _ _)]
    conv_rhs =>
      lhs; rw [pow_succ, Matrix.mul_apply]
    conv_rhs =>
      rhs; rw [pow_succ', Matrix.mul_apply]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) (sum_sqrt_mul_sqrt_le _ a b)
    change _ * √(Q l j * Q j l) ≤ _
    refine (mul_le_mul_of_nonneg_right (ih i l) (sqrt_nonneg _)).trans_eq ?_
    rw [← sqrt_mul (mul_nonneg (powNN h _ _ _) (powNN h _ _ _)), ← sqrt_mul (a l)]
    congr 1
    ring

lemma affinityCmp (h : ∀ i j, 0 ≤ Q i j) : Comparison Q (affinity Q) := by
  refine ⟨⟨fun i j => by simp [affinity,mul_comm], fun i j => sqrt_nonneg _⟩, ?_⟩
  intro k _
  simp only [returns, Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_le_sum
  intro i _
  exact (affinityPow h k i i).trans_eq (sqrt_mul_self (powNN h _ _ _))

lemma flowSum (h : IsChain Q q) : ∑ i, ∑ j, flow Q q i j = 1 := by
  simp only [flow, ← Finset.mul_sum, h.2.1, mul_one, h.2.2.2.2.2.1]

lemma flowPos (h : IsChain Q q) (i j : Fin m) :
    0 < flow Q q i j ↔ 0 < flow Q q j i := by
  simp only [flow, mul_pos_iff_of_pos_left (h.2.2.2.2.1 _), h.2.2.1 i j]

lemma affinityBound (h : IsChain Q q) {r : ℝ} (hc : Ceiling Q r) :
    0 < (∑ i, ∑ j, √(flow Q q i j * flow Q q j i)) ∧
    (∑ i, ∑ j, √(flow Q q i j * flow Q q j i)) ≤ r := by
  have hp := h.2.2.2.2.1
  constructor
  · by_contra! hn
    have hz : (∑ i, ∑ j, flow Q q i j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      by_contra! hf
      have hij := sqrt_pos.mpr (mul_pos hf ((flowPos h i j).mp hf))
      exact (not_lt.mpr hn) (lt_of_lt_of_le hij <|
        (Finset.single_le_sum (f := fun l => √(flow Q q i l * flow Q q l i))
          (fun _ _ => sqrt_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun l => ∑ j, √(flow Q q l j * flow Q q j l)) (fun _ _ => Finset.sum_nonneg fun _ _ => sqrt_nonneg _)
            (Finset.mem_univ i)))
    rw [flowSum h] at hz
    exact one_pos.not_ge hz
  · have d := hc m _ (affinityCmp h.1) (fun i => √(q i))
      (by simp only [sq_sqrt (hp _).le, h.2.2.2.2.2.1])
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq ?_) d
    change √(q i * Q i j * (q j * Q j i)) = √(q i) * √(Q i j * Q j i) * √(q j)
    rw [← sqrt_mul (hp i).le, ← sqrt_mul (mul_nonneg (hp i).le (mul_nonneg (h.1 _ _) (h.1 _ _)))]
    congr 1
    ring
/-- The variable t is the absolute flow difference divided by total flow.
The derivative of t ↦ t * ell t + slopeB u * rad t changes sign at u. -/
def ell (t : ℝ) := log ((1+t)/(1-t))
def rad (t : ℝ) := √(1-t^2)
def slopeB (t : ℝ) := 2 / rad t + rad t * ell t / t

lemma ellD {t : ℝ} (h : 0 ≤ t) (ht : t < 1) :
    HasDerivAt ell (2 / (1-t^2)) t := by
  have a : 0 < 1+t := by linarith
  have b : 0 < 1-t := by linarith
  have d := (((hasDerivAt_id' t).const_add 1).div
    ((hasDerivAt_id' t).const_sub 1) b.ne').log (div_pos a b).ne'
  convert d using 1 <;> try rfl
  simp only [Pi.div_apply]
  rw [show 1-t^2 = (1+t)*(1-t) by ring]
  field_simp
  ring

lemma radD {t : ℝ} (h : 0 ≤ t) (ht : t < 1) :
    HasDerivAt rad (-t / rad t) t := by
  have a : 0 < 1-t^2 := by nlinarith
  convert (((hasDerivAt_id' t).pow 2).const_sub 1).sqrt a.ne' using 1 <;> try rfl
  unfold rad
  norm_num [Pi.pow_apply]
  ring

lemma rising {f g : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Ioo a b, 0 ≤ g t) : f a ≤ f b := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  obtain ⟨c,hc',e⟩ := exists_hasDerivAt_eq_slope f g lt hc hd
  have := hp c hc'
  rw [e] at this
  exact sub_nonneg.mp ((le_div_iff₀ (sub_pos.mpr lt)).mp this |>.trans' (by simp))

lemma ellUpper {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    0 ≤ 2*u-(1-u^2)*ell u := by
  let f := fun t => 2*t-(1-t^2)*ell t
  have d (t : ℝ) (h : 0 ≤ t) (ht : t < 1) :
      HasDerivAt f (2*t*ell t) t := by
    have a : 0 < 1-t^2 := by nlinarith
    convert ((hasDerivAt_id' t).const_mul 2).sub
      ((((hasDerivAt_id' t).pow 2).const_sub 1).mul (ellD h ht)) using 1
    norm_num
    field_simp
    ring
  have e := rising (g := fun t => 2*t*ell t) hu.le
    (fun t ht => (d t ht.1 (ht.2.trans_lt hu1)).continuousAt.continuousWithinAt)
    (fun t ht => d t ht.1.le (ht.2.trans hu1)) (by
      intro t ht
      exact mul_nonneg (by have := ht.1; positivity) (log_nonneg
        ((one_le_div (by linarith [ht.2] : 0 < 1-t)).2 (by linarith [ht.1]))))
  simpa [f,ell] using e

lemma slopeD {t : ℝ} (h : 0 < t) (ht : t < 1) :
    HasDerivAt slopeB ((2*t-(1-t^2)*ell t)/(rad t^3*t^2)) t := by
  have a : 0 < 1-t^2 := by nlinarith
  have b : 0 < rad t := sqrt_pos.2 a
  have c : rad t ^ 2 = 1-t^2 := sq_sqrt a.le
  have d := radD h.le ht
  convert ((hasDerivAt_const t (2:ℝ)).div d b.ne').add
    (((d.mul (ellD h.le ht))).div (hasDerivAt_id' t) h.ne') using 1 <;> try rfl
  simp only [Pi.mul_apply]
  rw [← c]
  field_simp
  linear_combination (rad t^2 * ell t - 2*t) * c

lemma slopeMono {u v : ℝ} (hu : 0 < u) (hv : v < 1) (h : u ≤ v) :
    slopeB u ≤ slopeB v := by
  apply rising (g := fun t => (2*t-(1-t^2)*ell t)/(rad t^3*t^2)) h
  · exact fun t ht => (slopeD (hu.trans_le ht.1) (ht.2.trans_lt hv)).continuousAt.continuousWithinAt
  · exact fun t ht => slopeD (hu.trans ht.1) (ht.2.trans hv)
  · intro t ht
    exact div_nonneg (ellUpper (hu.trans ht.1) (ht.2.trans hv)) (by unfold rad; positivity)

lemma supportLine {u t : ℝ} (hu : 0 < u) (hu1 : u < 1) (ht : 0 ≤ t) (ht1 : t < 1) :
    u * ell u + slopeB u * rad u ≤ t * ell t + slopeB u * rad t := by
  let f := fun x => x * ell x + slopeB u * rad x
  have d (x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1) :
      HasDerivAt f (ell x + x*(2/(1-x^2)) + slopeB u * (-x / rad x)) x := by
    simpa only [one_mul, f] using! ((hasDerivAt_id' x).mul (ellD hx hx1)).add
      ((radD hx hx1).const_mul (slopeB u))
  let g := fun x => x / rad x * (slopeB x - slopeB u)
  have e (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : HasDerivAt f (g x) x := by
    have a : 0 < 1-x^2 := by nlinarith
    have b : 0 < rad x := sqrt_pos.2 a
    have c : rad x ^ 2 = 1-x^2 := sq_sqrt a.le
    convert d x hx.le hx1 using 1
    unfold g
    rw [← c, slopeB]
    field_simp
    ring
  change f u ≤ f t
  rcases le_total u t with h | h
  · apply rising (g := g) h
    · exact fun x hx => (d x (hu.le.trans hx.1) (hx.2.trans_lt ht1)).continuousAt.continuousWithinAt
    · exact fun x hx => e x (hu.trans hx.1) (hx.2.trans ht1)
    · intro x hx
      exact mul_nonneg (div_nonneg (hu.trans hx.1).le (sqrt_nonneg _))
        (sub_nonneg.mpr (slopeMono hu (hx.2.trans ht1) hx.1.le))
  · apply neg_le_neg_iff.mp
    apply rising (f := fun x => -f x) (g := fun x => -g x) h
    · exact fun x hx => (d x (ht.trans hx.1) (hx.2.trans_lt hu1)).neg.continuousAt.continuousWithinAt
    · exact fun x hx => (e x (ht.trans_lt hx.1) (hx.2.trans hu1)).neg
    · intro x hx
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (ht.trans hx.1.le) (sqrt_nonneg _))
        (sub_nonpos.mpr (slopeMono (ht.trans_lt hx.1) hu1 hx.2.le)))

lemma ellLower {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    2*u+2*u^3/3 ≤ ell u := by
  let f := fun t => ell t - (2*t+2*t^3/3)
  have d (t : ℝ) (h : 0 ≤ t) (ht : t < 1) :
      HasDerivAt f (2*t^4/(1-t^2)) t := by
    have a : 0 < 1-t^2 := by nlinarith
    convert (ellD h ht).sub (((hasDerivAt_id' t).const_mul 2).add
      ((((hasDerivAt_id' t).pow 3).const_mul 2).div_const 3)) using 1
    norm_num
    field_simp
    ring
  have e := rising (g := fun t => 2*t^4/(1-t^2)) hu.le
    (fun t ht => (d t ht.1 (ht.2.trans_lt hu1)).continuousAt.continuousWithinAt)
    (fun t ht => d t ht.1.le (ht.2.trans hu1)) (by
      intro t ht
      exact div_nonneg (by positivity) (by nlinarith [ht.1, ht.2]))
  apply sub_nonneg.mp
  simpa [f,ell] using e

lemma pairLine {x y u : ℝ} (hu : 0 < u) (hu1 : u < 1) (hy : 0 < y) (h : y ≤ x) :
    (x+y)*(u*ell u + slopeB u*rad u) ≤
      x*log (x/y) + y*log (y/x) + 2*slopeB u*√(x*y) := by
  have hx := hy.trans_le h
  let t := (x-y)/(x+y)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h) (by positivity)
  have ht1 : t < 1 := (div_lt_one (by positivity : 0 < x+y)).2 (by linarith)
  have he : ell t = log (x/y) := by
    unfold ell t
    congr 1
    have e : 1-(x-y)/(x+y) = 2*y/(x+y) := by field_simp; ring
    rw [e]
    field_simp
    ring
  have hr : (x+y)*rad t = 2*√(x*y) := by
    have a : 0 ≤ 1-t^2 := by nlinarith
    apply (sq_eq_sq₀ (by unfold rad; positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, rad, sq_sqrt a, sq_sqrt (by positivity)]
    unfold t
    field_simp
    ring
  have d := mul_le_mul_of_nonneg_left (supportLine hu hu1 ht ht1)
    (by positivity : 0 ≤ x+y)
  rw [he] at d
  have e : (x+y)*t = x-y := by unfold t; field_simp
  rw [show y/x = (x/y)⁻¹ by rw [inv_div], log_inv]
  linarith only [d, congrArg (· * log (x/y)) e, congrArg (· * slopeB u) hr]

lemma pairFlow (h : IsChain Q q) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (i j : Fin m) :
    (flow Q q i j + flow Q q j i)*(u*ell u + slopeB u*rad u) ≤
    (if 0 < flow Q q i j then flow Q q i j * log (flow Q q i j / flow Q q j i) else 0) +
    (if 0 < flow Q q j i then flow Q q j i * log (flow Q q j i / flow Q q i j) else 0) +
    2*slopeB u*√(flow Q q i j * flow Q q j i) := by
  by_cases x : 0 < flow Q q i j
  · have y := (flowPos h i j).mp x
    rw [ite_eq_left x,ite_eq_left y]
    rcases le_total (flow Q q j i) (flow Q q i j) with a|a
    · exact pairLine hu hu1 y a
    · rw [add_comm (flow _ _ i j), add_comm (_ * log _), mul_comm (flow _ _ i j) (flow _ _ j i)]
      exact pairLine hu hu1 x a
  · have y := mt (flowPos h i j).mpr x
    have nn (a b : Fin m) : 0 ≤ flow Q q a b :=
      mul_nonneg (h.2.2.2.2.1 a).le (h.1 a b)
    simp [(nn i j).antisymm (le_of_not_gt x) |>.symm, (nn j i).antisymm (le_of_not_gt y) |>.symm]

lemma chainHeat (h : IsChain Q q) {r : ℝ} (hr : r < 1) (hc : Ceiling Q r) :
    0 < r ∧ 0 < heatBound r ∧ heatBound r ≤ cost Q q := by
  obtain ⟨a,b⟩ := affinityBound h hc
  have rp := a.trans_le b
  let u := rad r
  have c : 0 < 1-r^2 := by nlinarith
  have up : 0 < u := sqrt_pos.2 c
  have e : u^2 = 1-r^2 := sq_sqrt c.le
  have ul : u < 1 := by nlinarith
  have ru : rad u = r := by unfold rad; rw [e,sub_sub_cancel,sqrt_sq rp.le]
  have lp : 0 < ell u := lt_of_lt_of_le (by positivity) (ellLower up ul)
  have bp : 0 < slopeB u := by unfold slopeB; rw [ru]; positivity
  refine ⟨rp, mul_pos up lp, ?_⟩
  have d := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => pairFlow h up ul i j
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ru, flowSum h] at d
  rw [Finset.sum_comm (f := fun i j => flow Q q j i), flowSum h,
    Finset.sum_comm (f := fun i j => if 0 < flow Q q j i then
      flow Q q j i * log (flow Q q j i / flow Q q i j) else 0)] at d
  change u * ell u ≤ cost Q q
  unfold cost
  linarith only [d, mul_le_mul_of_nonneg_left b bp.le]

end

/-- A common comparison ceiling below one gives the sharp affinity bound
on the cost of every competitor, including competitors of unbounded order. -/
theorem entropy_floor {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) {r : ℝ} (hr : r < 1) (h : Ceiling P r) :
    0 < r ∧ 0 < heatBound r ∧ CostFloor P (heatBound r) := by
  obtain ⟨a,b,_⟩ := chainHeat hP hr h
  refine ⟨a,b,?_⟩
  intro m Q q hQ hs
  apply (chainHeat hQ hr ?_).2.2
  intro l S hS
  exact h l S ⟨hS.1, fun k hk => (hS.2 k hk).trans_eq (hs k (by omega)).symm⟩

section
open Matrix Filter Topology Real
variable {a b n : ℕ} {D : Matrix (Fin b) (Fin b) ℝ}

lemma deficitRow (hn : ∀ i j, 0 ≤ D i j) (hs : ∀ i, ∑ j, D i j < 1) :
    ∃ w : Fin b → ℝ, (∀ i, 0 < w i) ∧ ∀ j, ∑ i, w i * D i j < w j := by
  by_cases hb : b = 0
  · subst b
    exact ⟨0,fun i => Fin.elim0 i,fun j => Fin.elim0 j⟩
  have : NeZero b := ⟨hb⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ (fun i => ∑ j, D i j) Finset.univ_nonempty
  let d := ∑ j, D l j
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => hn _ _
  have bound (k : ℕ) (i j : Fin b) : 0 ≤ (D^k) i j ∧ (D^k) i j ≤ d^k := by
    induction k generalizing i with
    | zero => by_cases e : i = j <;> simp [e]
    | succ k ih =>
      rw [pow_succ',Matrix.mul_apply,pow_succ']
      refine ⟨Finset.sum_nonneg fun u _ => mul_nonneg (hn _ _) (ih u).1,?_⟩
      apply le_trans _ (mul_le_mul_of_nonneg_right (hl i (Finset.mem_univ i)) (pow_nonneg hd k))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ih u).2 (hn _ _)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1/(b:ℝ)) (hs l)
  have small : d^(k+1)*(b:ℝ) < 1 :=
    (lt_div_iff₀ (by positivity : (0:ℝ) < b)).mp
      ((pow_le_pow_of_le_one hd (hs l).le (Nat.le_succ k)).trans_lt hk)
  let f := fun (k : ℕ) (i : Fin b) => ∑ u, (D^k) u i
  have f0 (i) : f 0 i = 1 := by simp [f,Matrix.one_apply]
  let w := fun i => ∑ t ∈ Finset.range (k+1), f t i
  refine ⟨w,fun i => ?_,fun j => ?_⟩
  · unfold w
    rw [Finset.sum_range_succ',f0]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun t _ =>
      Finset.sum_nonneg fun u _ => (bound _ _ _).1) one_pos
  · have e (t : ℕ) : ∑ i, f t i * D i j = f (t+1) j := by
      simp only [f,pow_succ,Matrix.mul_apply,Finset.sum_mul]
      rw [Finset.sum_comm]
    have h : f (k+1) j < 1 := by
      apply lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (bound (k+1) i j).2)
      simpa [mul_comm] using small
    unfold w
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [e]
    have t := Finset.sum_range_sub (fun t => f t j) (k+1)
    rw [Finset.sum_sub_distrib,f0] at t
    linarith

/-- Adding the same zero-sum row to each row preserves power traces.
Both matrices fix the perturbation under left multiplication. -/
lemma perturbTrace {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ)
    (ht : ∀ i, ∑ j, T i j = 1) (u : ι → ℝ) (hu : ∑ i, u i = 0) (k : ℕ) :
    ((T + Matrix.of (fun _ j => u j))^k).trace = (T^k).trace := by
  let U : Matrix ι ι ℝ := Matrix.of fun _ j => u j
  let Q := T+U
  have tu : T*U = U := by
    ext i j
    simp [Matrix.mul_apply,U,← Finset.sum_mul,ht]
  have qu : Q*U = U := by
    ext i j
    simp [Matrix.mul_apply,Q,U,← Finset.sum_mul,Finset.sum_add_distrib,ht,hu]
  have pu (n : ℕ) : Q^n*U = U := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Matrix.mul_assoc,qu,ih]
  have d (n l : ℕ) : (Q^n*T^l).trace = (T^(n+l)).trace := by
    induction n generalizing l with
    | zero => simp
    | succ n ih =>
      have z : (U*T^l).trace = 0 := by
        rw [trace_mul_comm]
        have h : T^l*U = U := by
          induction l with
          | zero => simp
          | succ l h => rw [pow_succ,Matrix.mul_assoc,tu,h]
        rw [h]
        exact hu
      rw [pow_succ,show Q^n*Q = Q^n*T+U by rw [show Q = T+U from rfl, mul_add]; exact congrArg _ (pu n),
        add_mul,trace_add,z,add_zero,Matrix.mul_assoc,← pow_succ',ih]
      congr 2
      omega
  simpa [Q,U] using d k 0

lemma lowerTrace (A : Matrix (Fin a) (Fin a) ℝ) (C : Matrix (Fin b) (Fin a) ℝ)
    (D : Matrix (Fin b) (Fin b) ℝ) (k : ℕ) :
    ((fromBlocks A 0 C D)^k).trace = returns A k + returns D k := by
  have e : ∃ B, (fromBlocks A 0 C D)^k = fromBlocks (A^k) 0 B (D^k) := by
    induction k with
    | zero => exact ⟨0,by simp [fromBlocks_one]⟩
    | succ k ih =>
      obtain ⟨B,h⟩ := ih
      exact ⟨B*A+D^k*C,by simp [pow_succ,h,fromBlocks_multiply]⟩
  obtain ⟨B,h⟩ := e
  simp [h,returns,Matrix.trace,Fintype.sum_sum_type]

/-- A vanishing logarithm argument contributes a factor log x.
The prefactor then vanishes as well, so continuity of x * log x suffices. -/
lemma crossCont (a b c d e f : ℝ) (h : e = 0 → a*c = 0) :
    ContinuousAt (fun x => (a+x*b)*(c+x*d)*log (e+x*f)) 0 := by
  by_cases he : e = 0
  · have hz := h he
    subst e
    have hlog : ContinuousAt (fun x => x * log (x*f)) 0 := by
      by_cases hf : f = 0
      · simp [hf,continuousAt_const]
      have eq : (fun x => x * log (x*f)) = fun x => x*log x + x*log f := by
        funext x
        by_cases hx : x = 0
        · simp [hx]
        rw [log_mul hx hf,mul_add]
      rw [eq]
      exact continuous_mul_log.continuousAt.add (by fun_prop)
    have eq : (fun x => (0+x*b+a)*(c+x*d)*log (0+x*f)) =
        fun x => (a*d+b*c+x*b*d)*(x*log (x*f)) := by
      funext x
      simp only [zero_add]
      linear_combination log (x*f) * hz
    simp only [zero_add,add_comm (_ * b) a] at eq
    simp only [zero_add]
    rw [eq]
    exact ContinuousAt.mul (by fun_prop) hlog
  · exact ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) (by simpa using he))

lemma edgeLimit (a b c d e f g h : ℝ) (bal : a*c = e*g)
    (pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < a+x*b ∧ 0 < c+x*d ∧ 0 < e+x*f ∧ 0 < g+x*h) :
    Tendsto (fun x => if 0 < (a+x*b)*(c+x*d) then
      (a+x*b)*(c+x*d)*log (((a+x*b)*(c+x*d))/((e+x*f)*(g+x*h))) else 0)
      (𝓝[>] 0) (𝓝 0) := by
  have h1 := continuous_mul_log.continuousAt.comp
    (show ContinuousAt (fun x => (a+x*b)*(c+x*d)) 0 by fun_prop)
  have h2 := crossCont a b c d e f (by intro he; rw [bal,he,zero_mul])
  have h3 := crossCont a b c d g h (by intro hg; rw [bal,hg,mul_zero])
  have lim := ((h1.sub (h2.add h3)).tendsto).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [Function.comp_def, Pi.sub_apply,Pi.add_apply,zero_mul,add_zero] at lim
  have hz : a*c*log (a*c) - (a*c*log e + a*c*log g) = 0 := by
    rw [bal]
    by_cases he : e = 0
    · simp [he]
    by_cases hg : g = 0
    · simp [hg]
    rw [log_mul he hg,mul_add,sub_self]
  rw [hz] at lim
  apply lim.congr'
  filter_upwards [pos] with x hx
  obtain ⟨p,q,r,s⟩ := hx
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [ite_eq_left (mul_pos p q), log_div (mul_pos p q).ne' (mul_pos r s).ne',
    log_mul r.ne' s.ne']
  ring

lemma realizePerturb {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (E : ι ≃ Fin m)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (T : Matrix ι ι ℝ) (s d u : ι → ℝ)
    (rows : ∀ i, ∑ j, T i j = 1) (us : ∑ j, u j = 0)
    (bal : ∀ i j, s i*T i j = s j*T j i)
    (mass : ∀ x : ℝ, ∑ i, (s i+x*d i) = 1)
    (stat : ∀ (x : ℝ) j, ∑ i, (s i+x*d i)*(T i j+x*u j) = s j+x*d j)
    (pos : ∀ᶠ x in 𝓝[>] (0:ℝ), (∀ i, 0 < s i+x*d i) ∧ ∀ i j, 0 < T i j+x*u j)
    (tr : ∀ k, 1 ≤ k → returns P k = (T^k).trace)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Q : Matrix (Fin m) (Fin m) ℝ, ∃ q : Fin m → ℝ,
      IsChain Q q ∧ (∀ i j, 0 < Q i j) ∧ SameModes P Q ∧ cost Q q < ε := by
  let M := fun (x : ℝ) => T + Matrix.of (fun _ j => x*u j)
  let Q := fun x => reindexAlgEquiv ℝ ℝ E (M x)
  let q := fun x (i : Fin m) => s (E.symm i)+x*d (E.symm i)
  have lim : Tendsto (fun x => cost (Q x) (q x)) (𝓝[>] 0) (𝓝 0) := by
    unfold cost
    have z : (0 : ℝ) = ∑ _ : Fin m, ∑ _ : Fin m, (0:ℝ) := by simp
    conv_rhs => rw [z]
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro j _
    exact edgeLimit _ _ _ _ _ _ _ _ (bal (E.symm i) (E.symm j)) (by
      filter_upwards [pos] with x hx
      exact ⟨hx.1 _,hx.2 _ _,hx.1 _,hx.2 _ _⟩)
  obtain ⟨x,⟨hp,ht⟩,hc⟩ := (pos.and (lim.eventually (gt_mem_nhds he))).exists
  have qp (i j) : 0 < Q x i j := ht _ _
  refine ⟨Q x,q x,⟨fun i j => (qp i j).le,?_,fun i j => iff_of_true (qp i j) (qp j i),
    ⟨1,le_rfl,by rw [pow_one]; exact qp⟩, fun i => hp _,?_,?_⟩,qp,?_,hc⟩
  · intro i
    change ∑ j, (T (E.symm i) (E.symm j) + x*u (E.symm j)) = _
    rw [Equiv.sum_comp E.symm (fun j => T (E.symm i) j + x*u j)]
    simp [Finset.sum_add_distrib,← Finset.mul_sum,rows,us]
  · exact (Equiv.sum_comp E.symm (fun i => s i+x*d i)).trans (mass x)
  · intro j
    exact (Equiv.sum_comp E.symm (fun i => (s i+x*d i)*(T i (E.symm j)+x*u (E.symm j)))).trans
      (stat x _)
  · intro k hk
    unfold Q
    rw [tr k hk, returns,← map_pow]
    have hz : ∑ i, x*u i = 0 := by rw [← Finset.mul_sum,us,mul_zero]
    rw [← perturbTrace T rows (fun i => x*u i) hz k]
    exact (Equiv.sum_comp E.symm (fun i => (M x ^ k) i i)).symm

lemma posAffine (a b : ℝ) (h : 0 < a ∨ 0 ≤ a ∧ 0 < b) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < a+x*b := by
  rcases h with ha | ⟨ha,hb⟩
  · have c : ContinuousAt (fun x => a+x*b) 0 := by fun_prop
    exact (c.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simpa using ha : 0 < a+0*b))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact add_pos_of_nonneg_of_pos ha (mul_pos hx hb)

end

/-- A strictly positive reversible part permits exact, strictly positive
realizations of arbitrarily small cost, with no extra states beyond the split. -/
theorem positive_split_converse {n a b : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {A : Matrix (Fin a) (Fin a) ℝ} {p : Fin a → ℝ}
    {D : Matrix (Fin b) (Fin b) ℝ} (hs : SplitWitness P A p D)
    (ha : ∀ i j, 0 < A i j) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin (a + b)) (Fin (a + b)) ℝ,
      ∃ q : Fin (a + b) → ℝ, IsChain Q q ∧ (∀ i j, 0 < Q i j) ∧
        SameModes P Q ∧ cost Q q < ε := by
  intro ε he
  obtain ⟨hA,hbal,hn,hsum,ht⟩ := hs
  obtain ⟨w,hw,hwD⟩ := deficitRow hn hsum
  let c := fun i => 1-∑ j, D i j
  let B := Matrix.of (fun i j => c i * p j)
  let T := Matrix.fromBlocks A 0 B D
  let s : Fin a ⊕ Fin b → ℝ := Sum.elim p (fun _ => 0)
  let d : Fin a ⊕ Fin b → ℝ := Sum.elim (fun i => -(∑ j, w j)*p i) w
  let u := fun j => d j - ∑ i, d i*T i j
  have hp := hA.2.2.2.2.1
  have ps := hA.2.2.2.2.2.1
  have rows (i) : ∑ j, T i j = 1 := by
    cases i <;> simp [T,B,Fintype.sum_sum_type,← Finset.mul_sum,ps,c,hA.2.1]
  have bal (i j) : s i*T i j = s j*T j i := by
    cases i <;> cases j <;> simp [s,T,hbal]
  have mass (x : ℝ) : ∑ i, (s i+x*d i) = 1 := by
    simp [Finset.sum_add_distrib,← Finset.mul_sum, Fintype.sum_sum_type,s,d,ps]
  refine realizePerturb finSumFinEquiv P T s d u rows ?_ bal mass ?_ ?_
    (fun k hk => (ht k hk).trans (lowerTrace A B D k).symm) ε he
  · simp only [u, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,rows]
  · intro x j
    simp only [mul_add (s _ + _), Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul]
    have st : ∑ i, s i*T i j = s j := by
      simp_rw [fun i => bal i j]
      rw [← Finset.mul_sum,rows,mul_one]
    simp only [add_mul,Finset.sum_add_distrib,st,mul_assoc,← Finset.mul_sum,u]
    ring
  · apply Filter.Eventually.and
    · apply Filter.eventually_all.mpr
      intro i
      apply posAffine
      cases i with
      | inl i => exact Or.inl (hp i)
      | inr i => exact Or.inr ⟨le_rfl,hw i⟩
    · apply Filter.eventually_all.mpr
      intro i
      apply Filter.eventually_all.mpr
      intro j
      apply posAffine
      cases j with
      | inl j =>
        left
        cases i with
        | inl i => exact ha i j
        | inr i => exact mul_pos (sub_pos.mpr (hsum i)) (hp j)
      | inr j =>
        right
        constructor
        · cases i with
          | inl i => exact le_rfl
          | inr i => exact hn i j
        · simp [u,T,d,Fintype.sum_sum_type,sub_pos,hwD j]

section
open Matrix Real

/-- Use the real orthonormal eigenbasis for both traces and Rayleigh quotients. -/
lemma spectralData {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (h : SymNonneg S) :
    ∃ v : Fin m → ℝ, (∀ k, returns S k = ∑ i, v i ^ k) ∧
    (∀ j, ∃ x : Fin m → ℝ, (∑ i, x i ^ 2) = 1 ∧ ∀ i, ∑ l, S i l * x l = v j * x i) ∧
    ∀ x, (∑ i, x i ^ 2) = 1 → ∀ r : ℝ, (∀ i, v i ≤ r) → quad S x ≤ r := by
  have hs : S.IsHermitian := IsHermitian.ext fun i j => by simpa using h.1 j i
  let U := hs.eigenvectorUnitary
  let v := hs.eigenvalues
  have e : S = Unitary.conjStarAlgAut ℝ _ U (diagonal v) := by
    simpa [Function.comp_def,v,U] using hs.spectral_theorem
  refine ⟨v,fun k => ?_,?_,?_⟩
  · rw [returns,e,← map_pow, Unitary.conjStarAlgAut_apply,trace_mul_cycle,
      Unitary.coe_star_mul_self,one_mul,diagonal_pow,trace_diagonal]
    simp
  · intro j
    refine ⟨fun i => U.val i j,?_,?_⟩
    · have z := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j j) U.property.1
      simpa [Matrix.mul_apply,star_eq_conjTranspose,pow_two] using z
    · intro i
      exact congrFun (hs.mulVec_eigenvectorBasis j) i
  intro x hx r hr
  let y := x ᵥ* (U.val)
  have ye : star U.val *ᵥ x = y := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact (vecMul_transpose U.valᵀ x).symm.trans (by simp [y])
  have yn : y ⬝ᵥ y = 1 := by
    conv_lhs => rhs; rw [← ye]
    change (x ᵥ* U.val) ⬝ᵥ _ = _
    rw [← dotProduct_mulVec, mulVec_mulVec, U.property.2,one_mulVec]
    simpa [dotProduct, pow_two] using hx
  have q : quad S x = x ⬝ᵥ S *ᵥ x := by
    simp [quad,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [q,e,Unitary.conjStarAlgAut_apply,← mulVec_mulVec,← mulVec_mulVec, dotProduct_mulVec, ye]
  change y ⬝ᵥ diagonal v *ᵥ y ≤ r
  calc
    _ ≤ r * (y ⬝ᵥ y) := by
      rw [dotProduct, dotProduct,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mulVec_diagonal]
      nlinarith only [mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (y i))]
    _ = r := by rw [yn,mul_one]

lemma eigenQuad {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} {x : Fin m → ℝ}
    {a : ℝ} (hx : ∑ i, x i ^ 2 = 1) (h : ∀ i, ∑ j, S i j*x j = a*x i) :
    quad S x = a := by
  simp only [quad,mul_assoc,← Finset.mul_sum,h]
  simp_rw [mul_left_comm (x _) a,← sq]
  rw [← Finset.mul_sum,hx,mul_one]

lemma quadAbs {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (h : SymNonneg S) (x : Fin m → ℝ) :
    |quad S x| ≤ quad S (fun i => |x i|) := by
  unfold quad
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul,abs_mul,abs_of_nonneg (h.2 i j)]

lemma topEigen {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (h : SymNonneg S)
    (hm : 0 < m) :
    ∃ a : ℝ, (∀ x, (∑ i, x i^2) = 1 → quad S x ≤ a) ∧
      ∃ v : Fin m → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i^2) = 1 ∧ quad S v = a ∧
      ∀ i, v i * (∑ j, S i j*v j) = a * v i^2 := by
  obtain ⟨w,_,ev,b⟩ := spectralData h
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  obtain ⟨x,hx,e⟩ := ev l
  let v := fun i => |x i|
  have hv : ∑ i, v i^2 = 1 := by simpa [v] using hx
  have q : quad S v = w l := le_antisymm (b v hv _ fun i => hl i (Finset.mem_univ i))
    ((eigenQuad hx e).symm.trans_le ((le_abs_self _).trans (quadAbs h x)))
  refine ⟨w l,fun y hy => b y hy _ fun i => hl i (Finset.mem_univ i),
    v,fun _ => abs_nonneg _,hv,q,?_⟩
  have le (i) : w l * v i^2 ≤ v i * ∑ j, S i j * v j := by
    have a : w l * v i ≤ ∑ j, S i j * v j := by
      calc
        _ ≤ |w l * x i| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ = |∑ j, S i j * x j| := by rw [e]
        _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul,abs_of_nonneg (h.2 i j)])
    nlinarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ v i from abs_nonneg _)]
  have z : ∑ i, (v i * (∑ j, S i j*v j) - w l*v i^2) = 0 := by
    simp only [quad,mul_assoc,← Finset.mul_sum] at q
    rw [Finset.sum_sub_distrib,q,← Finset.mul_sum,hv,mul_one,sub_self]
  exact fun i => sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sub_nonneg.mpr (le i))).mp z i (Finset.mem_univ i))

lemma traceHigher {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (h : SymNonneg S)
    (hmax : ∀ x, (∑ i, x i^2) = 1 → quad S x ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    returns S k ≤ returns S 2 := by
  obtain ⟨w,e,ev,_⟩ := spectralData h
  rw [e,e]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨x,hx,he⟩ := ev i
  have a : |w i| ≤ 1 := by
    rw [← eigenQuad hx he]
    exact (quadAbs h x).trans (hmax _ (by simpa using hx))
  exact (le_abs_self _).trans (by rw [abs_pow,← sq_abs]; exact pow_le_pow_of_le_one (abs_nonneg _) a hk)

lemma heatEstimate {r : ℝ} (hp : 0 < r) (hr : r < 1) :
    2*(1-r^2)+2*(1-r^2)^2/3 ≤ heatBound r := by
  let u := rad r
  have h : 0 < 1-r^2 := by nlinarith
  have a : 0 < u := sqrt_pos.mpr h
  have b : u^2 = 1-r^2 := sq_sqrt h.le
  have c : u < 1 := by nlinarith
  change _ ≤ u*ell u
  rw [← b]
  linarith only [mul_le_mul_of_nonneg_left (ellLower a c) a.le]

end

section
variable {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
def stochastic (T : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  (∀ i j, 0 ≤ T i j) ∧ ∀ i, ∑ j, T i j = 1

lemma stochPow (ht : stochastic T) (k : ℕ) : stochastic (T^k) := by
  refine ⟨powNN ht.1 k,?_⟩
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    intro i
    simp only [pow_succ,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum,ht.2,ih]

lemma stochLe (ht : stochastic T) (i j) : T i j ≤ 1 :=
  (Finset.single_le_sum (f := T i) (fun l _ => ht.1 i l) (Finset.mem_univ j)).trans_eq (ht.2 i)

end

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def avg (p f : ι → ℝ) := ∑ i, p i * f i

def prob (p : ι → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

lemma avg_const {p : ι → ℝ} (hp : prob p) (c : ℝ) : avg p (fun _ => c) = c := by
  simp [avg,← Finset.sum_mul,hp.2]

lemma avg_add (p f g : ι → ℝ) : avg p (fun i => f i+g i) = avg p f + avg p g := by
  simp [avg,mul_add,Finset.sum_add_distrib]

lemma avg_sub (p f g : ι → ℝ) : avg p (fun i => f i-g i) = avg p f - avg p g := by
  simp [avg,mul_sub,Finset.sum_sub_distrib]

lemma avg_mul (p f : ι → ℝ) (c : ℝ) : avg p (fun i => c*f i) = c*avg p f := by
  simp [avg,Finset.mul_sum,mul_left_comm]

omit [Fintype κ] in
lemma avg_sum (p : ι → ℝ) (s : Finset κ) (f : ι → κ → ℝ) :
    avg p (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg p (fun i => f i j) := by
  simp only [avg,Finset.mul_sum]; rw [Finset.sum_comm]

lemma avg_comm (p : ι → ℝ) (q : κ → ℝ) (f : ι → κ → ℝ) :
    avg p (fun i => avg q (f i)) = avg q (fun j => avg p (fun i => f i j)) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

lemma avg_le {p f g : ι → ℝ} (hp : prob p) (h : ∀ i, f i ≤ g i) : avg p f ≤ avg p g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

lemma avg_bound {p f : ι → ℝ} {c : ℝ} (hp : prob p) (h : ∀ i, f i ≤ c) : avg p f ≤ c :=
  (avg_le hp h).trans_eq (avg_const hp c)

lemma avg_nn {p f : ι → ℝ} (hp : prob p) (h : ∀ i, 0 ≤ f i) : 0 ≤ avg p f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (h i)

lemma avg_pick {p f : ι → ℝ} {c : ℝ} (hp : prob p) (h : avg p f ≤ c) : ∃ i, f i ≤ c := by
  by_contra! a
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    have b := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [hp.2] at b; exact one_pos.not_ge b
  have e : avg p (fun _ => c) < avg p f := Finset.sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (a i).le (hp.1 i))
    ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (a j) hj⟩
  rw [avg_const hp] at e
  exact h.not_gt e

variable {m : ℕ}

def uniform (m : ℕ) : Fin m → ℝ := fun _ => 1/m

lemma uniform_prob (hm : 0 < m) : prob (uniform m) := by
  constructor
  · intro; unfold uniform; positivity
  · simp [uniform,hm.ne']

def law (p : ι → ℝ) (X : Fin m → ι) := ∏ i, p (X i)

variable {p : ι → ℝ}

lemma law_prob (hp : prob p) : prob (law (m := m) p) := by
  refine ⟨fun X => Finset.prod_nonneg fun _ _ => hp.1 _,?_⟩
  unfold law
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : ι) => p i)]
  simp [hp.2]

/-- Swap sample coordinate i with one independent observation. The swap preserves
the product weight and is its own inverse. -/
lemma refresh (hp : prob p) (i : Fin m) (f : (Fin m → ι) → ℝ) :
    avg (law p) f = avg (law p) (fun X => avg p (fun y => f (Function.update X i y))) := by
  let g := fun z : (Fin m → ι) × ι => (Function.update z.1 i z.2,z.1 i)
  have inv : Function.Involutive g := fun z => by simp [g]
  let e := inv.toPerm
  have eq : (∑ z : (Fin m → ι) × ι, law p z.1 * (p z.2 * f z.1)) =
      ∑ z : (Fin m → ι) × ι, law p z.1 * (p z.2 * f (Function.update z.1 i z.2)) := by
    apply Fintype.sum_equiv e
    rintro ⟨X,y⟩
    simp only [e,Function.Involutive.coe_toPerm,g,Function.update_idem,Function.update_eq_self,
      law]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),← Finset.mul_prod_erase _
      (fun j => p (Function.update X i y j)) (Finset.mem_univ i)]
    have a : ∏ j ∈ Finset.univ.erase i, p (Function.update X i y j) =
        ∏ j ∈ Finset.univ.erase i, p (X j) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [a,Function.update_self]
    ring
  simp only [Fintype.sum_prod_type,← Finset.mul_sum] at eq
  simpa [avg,← Finset.sum_mul,hp.2] using eq

/-- In the centered second moment, refreshing l kills the mixed term unless
l coincides with a parameter position or the other summation index. -/
lemma sampleError (hp : prob p) (hm : 0 < m) (i j : Fin m)
    (f : ι → ι → ι → ℝ) {C δ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a b c, 0 ≤ f a b c ∧ f a b c ≤ C)
    (hd : 0 ≤ δ) (hs : 3*(1/(m:ℝ))*C^2 ≤ δ^2) :
    avg (law p) (fun X => |avg (uniform m) (fun l => f (X i) (X j) (X l)) -
        avg p (f (X i) (X j))|) ≤ δ := by
  let U := uniform m
  let W := law (m := m) p
  have hu := uniform_prob hm
  have hw : prob W := law_prob hp
  let g := fun a b c => f a b c - avg p (f a b)
  let F := fun (X : Fin m → ι) l => g (X i) (X j) (X l)
  have bd (X l) : |F X l| ≤ C := by
    have a := avg_nn hp (fun c => (hf (X i) (X j) c).1)
    have b := avg_bound hp (fun c => (hf (X i) (X j) c).2)
    unfold F g
    exact abs_le.mpr ⟨by linarith [(hf (X i) (X j) (X l)).1],
      by linarith [(hf (X i) (X j) (X l)).2]⟩
  have off (l k : Fin m) (a : i ≠ l) (b : j ≠ l) (c : k ≠ l) :
      avg W (fun X => F X k * F X l) = 0 := by
    rw [refresh hp l]
    have z (X : Fin m → ι) :
        avg p (fun y => F (Function.update X l y) k * F (Function.update X l y) l) = 0 := by
      simp only [F,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c,
        Function.update_self]
      rw [avg_mul]
      simp only [g,avg_sub,avg_const hp,sub_self,mul_zero]
    simp_rw [z]
    exact avg_const hw _
  let ind := fun (a l : Fin m) => if a = l then C^2 else 0
  have nn (a l) : 0 ≤ ind a l := by unfold ind; split <;> positivity
  have cov (k l : Fin m) : avg W (fun X => F X k * F X l) ≤ ind i l + ind j l + ind k l := by
    have d : avg W (fun X => F X k * F X l) ≤ C^2 := by
      apply avg_bound hw
      intro X
      rw [sq]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (bd X k) (bd X l) (abs_nonneg _) hC)
    by_cases a : i = l
    · exact d.trans (by rw [show ind i l = C^2 by simp [ind,a]]; linarith [nn j l,nn k l])
    by_cases b : j = l
    · exact d.trans (by rw [show ind j l = C^2 by simp [ind,b]]; linarith [nn i l,nn k l])
    by_cases c : k = l
    · exact d.trans (by rw [show ind k l = C^2 by simp [ind,c]]; linarith [nn i l,nn j l])
    rw [off l k a b c]
    exact add_nonneg (add_nonneg (nn _ _) (nn _ _)) (nn _ _)
  let Y := fun X => |avg U (F X)|
  have sqle : avg W (fun X => Y X ^ 2) ≤ δ^2 := by
    have eq (X) : Y X ^ 2 = avg U (fun k => avg U (fun l => F X k * F X l)) := by
      simp only [Y,sq_abs,avg_mul]
      rw [sq]
      unfold avg
      simp only [Finset.sum_mul,mul_assoc]
    simp_rw [eq]
    rw [avg_comm]
    apply avg_bound hu
    intro k
    rw [avg_comm]
    refine (avg_le hu (cov k)).trans ?_
    have val (a) : avg U (ind a) = 1/(m:ℝ)*C^2 := by
      simp [avg,U,uniform,ind]
    rw [avg_add,avg_add,val,val,val]
    linarith only [hs]
  have hz := avg_nn hw (f := fun X => Y X^2 + (avg W Y)^2 - (2*avg W Y)*Y X)
    (fun X => by nlinarith [sq_nonneg (Y X-avg W Y)])
  rw [avg_sub,avg_add,avg_const hw,avg_mul] at hz
  have y : avg W Y ≤ δ := by nlinarith only [sqle,hz,hd]
  simpa only [Y,F,g,avg_sub,avg_const hu,U] using y
end

section
variable {ι : Type} [Fintype ι] {m : ℕ}

def discrepancy (p : ι → ℝ) (X : Fin m → ι) (f : ι → ℝ) :=
  |avg (uniform m) (fun i => f (X i)) - avg p f|

lemma simultaneous {p : ι → ℝ} (hp : prob p) (hm : 0 < m)
    (N : ℕ) (f : ℕ → ι → ι → ι → ℝ) (g : ℕ → ι → ℝ)
    {C δ E : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k a b c, 0 ≤ f k a b c ∧ f k a b c ≤ C)
    (hg : ∀ k a, 0 ≤ g k a ∧ g k a ≤ C)
    (hd : 0 ≤ δ) (hs : 3*(1/(m:ℝ))*C^2 ≤ δ^2) (he : ((N:ℝ)+1)*(δ+δ+δ) ≤ E) :
    ∃ X : Fin m → ι, ∀ k ≤ N,
      discrepancy p X (g k) ≤ E ∧
      avg (uniform m) (fun i => discrepancy p X (f k (X i) (X i))) ≤ E ∧
      avg (uniform m) (fun i => avg (uniform m) (fun j =>
        discrepancy p X (f k (X i) (X j)))) ≤ E := by
  let U := uniform m
  have hu : prob U := uniform_prob hm
  let W := law (m := m) p
  let d := fun k (X : Fin m → ι) i j => discrepancy p X (f k (X i) (X j))
  let a := fun k (X : Fin m → ι) => discrepancy p X (g k)
  let b := fun k X => avg U (fun i => d k X i i)
  let c := fun k X => avg U (fun i => avg U (d k X i))
  let L := fun X k => a k X + b k X + c k X
  have nn (X k) : 0 ≤ a k X ∧ 0 ≤ b k X ∧ 0 ≤ c k X :=
    ⟨abs_nonneg _,avg_nn hu fun _ => abs_nonneg _,avg_nn hu fun _ =>
      avg_nn hu fun _ => abs_nonneg _⟩
  have bd (k) : avg W (fun X => L X k) ≤ δ+δ+δ := by
    have h (i j) : avg W (fun X => d k X i j) ≤ δ :=
      sampleError hp hm i j (f k) hC (hf k) hd hs
    have h1 : avg W (a k) ≤ δ :=
      sampleError hp hm ⟨0,hm⟩ ⟨0,hm⟩ (fun _ _ => g k) hC (fun _ _ => hg k) hd hs
    unfold L
    rw [avg_add,avg_add]
    refine add_le_add (add_le_add h1 ?_) ?_
    · unfold b
      rw [avg_comm]
      exact avg_bound hu fun i => h i i
    · unfold c
      rw [avg_comm]
      apply avg_bound hu
      intro i
      rw [avg_comm]
      exact avg_bound hu fun j => h i j
  have lt : avg W (fun X => ∑ k ∈ Finset.range (N+1), L X k) ≤ E := by
    rw [avg_sum]
    refine (Finset.sum_le_sum fun k _ => bd k).trans ?_
    simpa [mul_add] using he
  obtain ⟨X,hX⟩ := avg_pick (law_prob hp) lt
  refine ⟨X,fun k hk => ?_⟩
  have z := (Finset.single_le_sum (f := L X)
    (fun l _ => add_nonneg (add_nonneg (nn X l).1 (nn X l).2.1) (nn X l).2.2)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hX
  change a k X ≤ E ∧ b k X ≤ E ∧ c k X ≤ E
  unfold L at z
  obtain ⟨ha,hb,hc⟩ := nn X k
  exact ⟨by linarith,by linarith,by linarith⟩
end

section
open Real Matrix
variable {m n : ℕ}

/-- The zeroth kernel is a constant auxiliary function for the row estimates.
Positive indices give the actual kernel powers with respect to p. -/
def kernelPowers (p : Fin m → ℝ) (W : Fin m → Fin m → ℝ) :
    ℕ → Fin m → Fin m → ℝ
  | 0 => fun _ _ => 1
  | 1 => W
  | k+2 => fun i j => avg p fun l => W i l * kernelPowers p W (k+1) l j

structure Kernel (P : Matrix (Fin n) (Fin n) ℝ) (p : Fin m → ℝ)
    (K : ℕ → Fin m → Fin m → ℝ) (B : ℝ) : Prop where
  hp : prob p
  bd : ∀ k i j, 0 ≤ K k i j ∧ K k i j ≤ B
  sy : ∀ i j, K 1 i j = K 1 j i
  row : ∀ i, avg p (K 1 i) ≤ 1
  init : ∀ i j, K 0 i j = 1
  step : ∀ k, 1 ≤ k → ∀ i j, K (k+1) i j = avg p (fun l => K 1 i l*K k l j)
  tr : ∀ k, 2 ≤ k → avg p (fun i => K k i i) ≤ returns P k
  path : ∀ k, 1 ≤ k → ∀ i j l, 0 < K 1 i l → 0 < K k l j → 0 < K (k+1) i j
  support : ∀ k, 1 ≤ k → ∀ i j, 0 < K k i j → 0 < p i ∧ 0 < p j

/-- Weight index i by the square of its eigenvector coordinate. At a zero
coordinate the quotient is zero, and positive kernel entries have positive-mass endpoints. -/
lemma makeKernel {P : Matrix (Fin n) (Fin n) ℝ} {S : Matrix (Fin m) (Fin m) ℝ}
    (h : Comparison P S) (B : ℝ) (hb : 1 ≤ B)
    {v : Fin m → ℝ} (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i^2 = 1) {a : ℝ}
    (ha : a ≤ 1) (hq : quad S v = a)
    (he : ∀ i, v i * (∑ j, S i j*v j) = a * v i^2) :
    ∃ p : Fin m → ℝ, ∃ K, Kernel P p K B ∧ a-returns P 2/B ≤ avg p (fun i => avg p (K 1 i)) := by
  let p := fun i => v i^2
  have hp : prob p := ⟨fun _ => sq_nonneg _,hs⟩
  let W := fun i j => min (S i j / (v i*v j)) B
  let K := kernelPowers p W
  have bp : 0 < B := by linarith
  have w (i j) : 0 ≤ W i j := le_min (div_nonneg (h.1.2 i j) (mul_nonneg (hv _) (hv _))) bp.le
  have prod (i j) : v i*W i j*v j ≤ S i j := by
    rcases (mul_nonneg (hv i) (hv j)).eq_or_lt with z|u
    · rw [mul_right_comm,← z,zero_mul]; exact h.1.2 i j
    rw [mul_right_comm,mul_comm]
    exact (le_div_iff₀ u).mp (min_le_left _ _)
  have row (i) : avg p (W i) ≤ 1 := by
    rcases (hv i).eq_or_lt with z|u
    · simp [avg,W,← z,min_eq_left bp.le]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos u)
    calc
      _ ≤ v i * (∑ j, S i j*v j) := by
        simp only [avg,p,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        nlinarith only [mul_le_mul_of_nonneg_right (prod i j) (mul_nonneg (hv i) (hv j))]
      _ = _ := he i
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (v i))]
  have step (k : ℕ) (hk : 1 ≤ k) (i j) : K (k+1) i j = avg p (fun l => W i l*K k l j) := by
    cases k with
    | zero => omega
    | succ => rfl
  have bd (k : ℕ) (i j) : 0 ≤ K k i j ∧ K k i j ≤ B := by
    induction k generalizing i with
    | zero => exact ⟨zero_le_one,hb⟩
    | succ k ih =>
      by_cases hk : k = 0
      · subst k; exact ⟨w i j,min_le_right _ _⟩
      rw [step k (by omega)]
      refine ⟨avg_nn hp fun l => mul_nonneg (w _ _) (ih l).1,?_⟩
      calc
        _ ≤ avg p (fun l => B*W i l) := avg_le hp fun l => by
          rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (ih l).2 (w _ _)
        _ ≤ _ := by rw [avg_mul]; exact mul_le_of_le_one_right bp.le (row i)
  have dom (k : ℕ) (hk : 1 ≤ k) (i j) : v i*K k i j*v j ≤ (S^k) i j := by
    induction k,hk using Nat.le_induction generalizing i with
    | base => rw [pow_one]; exact prod i j
    | succ k hk ih =>
      rw [step k hk,pow_succ',Matrix.mul_apply]
      simp only [avg,p,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro l _
      have b := mul_le_mul (prod i l) (ih l)
        (mul_nonneg (mul_nonneg (hv l) (bd k l j).1) (hv j)) (h.1.2 i l)
      linarith only [b]
  have supp (k : ℕ) (hk : 1 ≤ k) (i j) (hij : 0 < K k i j) : 0 < p i ∧ 0 < p j := by
    induction k,hk using Nat.le_induction generalizing i with
    | base =>
      change 0 < W i j at hij
      have a := hij.trans_le (min_le_left _ _)
      exact ⟨sq_pos_of_ne_zero (by intro e; simp [e] at a),
        sq_pos_of_ne_zero (by intro e; simp [e] at a)⟩
    | succ k hk ih =>
      rw [step k hk] at hij
      obtain ⟨l,hl⟩ : ∃ l, 0 < W i l*K k l j := by
        by_contra! u; exact hij.not_ge (avg_bound hp u)
      have a := pos_of_mul_pos_left hl (bd k l j).1
      have d := a.trans_le (min_le_left _ _)
      exact ⟨sq_pos_of_ne_zero (by intro e; simp [e] at d),
        (ih l (pos_of_mul_pos_right hl (w i l))).2⟩
  refine ⟨p,K,⟨hp,bd,?_,row,fun _ _ => rfl,step,?_,?_,supp⟩,?_⟩
  · intro i j
    change W i j = W j i
    unfold W
    rw [h.1.1,mul_comm (v i)]
  · intro k hk
    refine le_trans ?_ (h.2 k hk)
    simp only [avg,p,returns,Matrix.trace,diag_apply]
    exact Finset.sum_le_sum fun i _ => by linarith only [dom k (by omega) i i]
  · intro k hk i j l u d
    rw [step k hk]
    exact (mul_pos (supp k hk l j d).1 (mul_pos u d)).trans_le
      (Finset.single_le_sum (f := fun r => p r * (W i r*K k r j))
        (fun r _ => mul_nonneg (hp.1 _) (mul_nonneg (w _ _) (bd _ _ _).1)) (Finset.mem_univ l))
  · apply sub_le_iff_le_add.mpr
    rw [← hq]
    apply le_trans _ (add_le_add_right (div_le_div_of_nonneg_right (h.2 2 le_rfl) bp.le) _)
    simp only [quad,returns,pow_two S,Matrix.trace,diag_apply,Matrix.mul_apply,
      Finset.sum_div,avg,p,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [h.1.1 j i]
    change _ ≤ v i^2*(v j^2*W i j) + S i j*S i j/B
    by_cases z : v i*v j = 0
    · rw [mul_right_comm, z,zero_mul]; exact add_nonneg
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (w _ _))) (div_nonneg (mul_self_nonneg _) bp.le)
    have vp := (mul_nonneg (hv i) (hv j)).lt_of_ne (Ne.symm z)
    unfold W
    rcases le_total (S i j/(v i*v j)) B with l|l
    · rw [min_eq_left l,show v i^2*(v j^2*(S i j/(v i*v j))) = v i*S i j*v j by
        have hi := left_ne_zero_of_mul z
        have hj := right_ne_zero_of_mul z
        field_simp]
      exact le_add_of_nonneg_right (div_nonneg (mul_self_nonneg _) bp.le)
    · rw [min_eq_right l]
      apply le_trans _ (le_add_of_nonneg_left (by positivity))
      rw [le_div_iff₀ bp]
      linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ vp).mp l) (h.1.2 i j)]
end

section
open Matrix Real
variable {m : ℕ}

def mean (f : Fin m → ℝ) := avg (uniform m) f

lemma mean_def (f : Fin m → ℝ) : mean f = (1/(m:ℝ)) * ∑ i, f i := by
  simp [mean,avg,uniform,Finset.mul_sum]

/-- Remove the diagonal and multiply both ends of each edge by the inverse
of the row mean whenever that mean exceeds one. -/
lemma trim (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ) (ha : SymNonneg A)
    (r : Fin m → ℝ) (hr : ∀ i, r i ≤ 1) {B E : ℝ}
    (hb : ∀ i, A i i ≤ B) (he : mean (fun i => |mean (A i)-r i|) ≤ E) :
    ∃ M : Matrix (Fin m) (Fin m) ℝ, SymNonneg M ∧ (∀ i, M i i = 0) ∧
      (∀ i j, M i j ≤ A i j) ∧ (∀ i, mean (M i) ≤ 1) ∧
      mean r - 3*E - 1/(m:ℝ)*B ≤ mean (fun i => mean (M i)) := by
  let U := uniform m
  have hu : prob U := uniform_prob hm
  let t := fun i => mean (A i)
  let b := fun i => 1/max 1 (t i)
  have mp (i) : 0 < max 1 (t i) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have bp (i) : 0 ≤ b i := div_nonneg zero_le_one (mp i).le
  have bl (i) : b i ≤ 1 := (div_le_one (mp i)).2 (le_max_left _ _)
  let M := Matrix.of fun i j => if i = j then 0 else b i*A i j*b j
  have ma (i j) : M i j ≤ b i*A i j := by
    have a := mul_nonneg (bp i) (ha.2 i j)
    simp only [M,of_apply]
    split
    · exact a
    · exact mul_le_of_le_one_right a (bl j)
  have mb (i) : mean (M i) ≤ 1 := by
    apply (avg_le hu (ma i)).trans
    rw [avg_mul]
    change 1/max 1 (t i)*t i ≤ 1
    rw [one_div,inv_mul_le_iff₀ (mp i),mul_one]
    exact le_max_right _ _
  refine ⟨M,⟨?_,?_⟩,by simp [M],fun i j =>
    (ma i j).trans (mul_le_of_le_one_left (ha.2 i j) (bl i)),mb,?_⟩
  · intro i j
    by_cases e : i = j
    · rw [e]
    simp [M,e,Ne.symm e,ha.1 i j]
    ring
  · intro i j
    simp only [M,of_apply]
    split
    · exact le_rfl
    exact mul_nonneg (mul_nonneg (bp _) (ha.2 _ _)) (bp _)
  let d := fun i => |t i-r i|
  let f := fun i j => (1-b i)*A i j
  have loss (i) : mean (f i) ≤ d i := by
    unfold mean f
    rw [avg_mul]
    change (1-b i)*t i ≤ d i
    unfold b
    rcases le_total (t i) 1 with h|h
    · rw [max_eq_left h]; simp [d]
    rw [max_eq_right h,sub_mul,one_div,inv_mul_cancel₀ (by linarith : t i ≠ 0),one_mul]
    exact le_trans (by linarith [hr i] : t i-1 ≤ t i-r i) (le_abs_self _)
  have a (i j) : A i j ≤ M i j + f i j + f j i + (if i = j then B else 0) := by
    have pos (i j) : 0 ≤ f i j := mul_nonneg (sub_nonneg.mpr (bl i)) (ha.2 _ _)
    by_cases e : i = j
    · subst j
      simp only [M,of_apply,ite_true]
      linarith [pos i i,hb i]
    simp only [M,f,of_apply,ite_eq_right e,ha.1 j i]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (bl i)) (sub_nonneg.mpr (bl j))) (ha.2 i j)]
  have l := (avg_le hu loss).trans he
  have t1 : mean r ≤ mean t + mean d := by
    rw [mean,mean,mean,← avg_add]
    exact avg_le hu fun i => by unfold d; linarith [neg_le_abs (t i-r i)]
  have z (i) : avg U (fun j => if i = j then B else 0) = 1/(m:ℝ)*B := by
    simp [avg,U,uniform]
  have t2 := avg_le hu fun i => avg_le hu (a i)
  simp only [avg_add,z,avg_const hu] at t2
  rw [avg_comm U U (fun i j => f j i)] at t2
  change avg U r - 3*E - 1/(m:ℝ)*B ≤ avg U (fun i => avg U (M i))
  change avg U (fun i => avg U (f i)) ≤ E at l
  change avg U d ≤ E at he
  change avg U r ≤ avg U (fun i => avg U (A i)) + avg U d at t1
  linarith only [l,he,t1,t2]
end

section
open Matrix
variable {m n d : ℕ}

/-- Y denotes powers on the sample and Z denotes samples of the true powers.
The mean positive discrepancy J grows by at most E per step. On the diagonal
use the entry bound B. A separate support argument handles exact zero budgets. -/
lemma empiricalTrace {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin d → ℝ}
    {K : ℕ → Fin d → Fin d → ℝ} {B : ℝ} (h : Kernel P p K B)
    {N : ℕ} (hm : 0 < m) (X : Fin m → Fin d) (M : Matrix (Fin m) (Fin m) ℝ)
    (sy : SymNonneg M) (row : ∀ i, mean (M i) ≤ 1)
    (ma : ∀ i j, M i j ≤ K 1 (X i) (X j))
    {E : ℝ} (ep : 0 ≤ E)
    (dg : ∀ k, 2 ≤ k → k ≤ N → discrepancy p X (fun i => K k i i) ≤ E)
    (er : ∀ k, 1 ≤ k → k ≤ N →
      let F := fun i j => discrepancy p X (fun l => K 1 (X i) l*K k l (X j))
      mean (fun i => F i i) ≤ E ∧ mean (fun i => mean (F i)) ≤ E)
    {k : ℕ} (hk : 2 ≤ k) (kn : k ≤ N) :
    returns ((1/(m:ℝ)) • M) k ≤ returns P k + (2+B*N)*E ∧
    (returns P k = 0 → returns ((1/(m:ℝ)) • M) k = 0) := by
  let U := uniform m
  have hu : prob U := uniform_prob hm
  let Y := kernelPowers U (fun i j => M i j)
  let Z := fun k i j => K k (X i) (X j)
  let A := Z 1
  let F := fun k i j => discrepancy p X (fun l => K 1 (X i) l*K k l (X j))
  let D := fun k i j => max (Y k i j-Z k i j) 0
  let J := fun k => avg U (fun i => avg U (D k i))
  have dp (l i j) : 0 ≤ D l i j := le_max_right _ _
  have fp (l i j) : 0 ≤ F l i j := abs_nonneg _
  have zp (l i j) : 0 ≤ Z l i j := (h.bd _ _ _).1
  have ys (l : ℕ) (hl : 1 ≤ l) (i j) :
      Y (l+1) i j = avg U (fun u => M i u*Y l u j) := by
    cases l with
    | zero => omega
    | succ => rfl
  have eq (l : ℕ) (hl : 1 ≤ l) (i j) :
      (((1/(m:ℝ)) • M)^l) i j = 1/(m:ℝ)*Y l i j := by
    induction l,hl using Nat.le_induction generalizing i with
    | base => rw [pow_one]; rfl
    | succ l hl ih =>
      rw [pow_succ',Matrix.mul_apply,ys l hl]
      simp only [avg,U,uniform,Finset.mul_sum,ih,Matrix.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
  have ret : returns ((1/(m:ℝ)) • M) k = avg U (fun i => Y k i i) := by
    simp only [returns,Matrix.trace,diag_apply,eq k (by omega),avg,U,uniform]
  rw [ret]
  have supY (l : ℕ) (hl : 1 ≤ l) (i j) (hy : 0 < Y l i j) : 0 < Z l i j := by
    induction l,hl using Nat.le_induction generalizing i with
    | base => exact hy.trans_le (ma i j)
    | succ l hl ih =>
      rw [ys l hl] at hy
      obtain ⟨u,hpos⟩ : ∃ u, 0 < M i u * Y l u j := by
        by_contra! a; exact hy.not_ge (avg_bound hu a)
      have b := pos_of_mul_pos_right hpos (sy.2 i u)
      exact h.path l hl _ _ (X u) ((pos_of_mul_pos_left hpos b.le).trans_le (ma i u)) (ih u b)
  constructor
  · let L := fun l i j => avg U (fun u => M i u * D l u j)
    have lp (l i j) : 0 ≤ L l i j := avg_nn hu fun u => mul_nonneg (sy.2 _ _) (dp _ _ _)
    have step (l : ℕ) (hl : 1 ≤ l) (i j) :
        D (l+1) i j ≤ F l i j + L l i j := by
      apply max_le _ (add_nonneg (fp _ _ _) (lp _ _ _))
      have a : Y (l+1) i j ≤ avg U (fun u => A i u * Z l u j) + L l i j := by
        rw [ys l hl]
        unfold L
        rw [← avg_add]
        apply avg_le hu
        intro u
        have d := le_max_left (Y l u j - Z l u j) (0:ℝ)
        change Y l u j - Z l u j ≤ D l u j at d
        have b : M i u ≤ A i u := ma _ _
        linarith only [mul_le_mul_of_nonneg_left d (sy.2 i u),mul_le_mul_of_nonneg_right b (zp l u j)]
      have b : avg U (fun u => A i u * Z l u j) - Z (l+1) i j ≤ F l i j := by
        unfold Z
        rw [h.step l hl]
        exact le_abs_self _
      linarith only [a,b]
    have acc (l : ℕ) (hl : 1 ≤ l) (hn : l ≤ N) : J l ≤ l*E := by
      induction l,hl using Nat.le_induction with
      | base =>
        have z (i j) : D 1 i j = 0 := max_eq_right (sub_nonpos.mpr (ma i j))
        simp [J,show D 1 = fun _ _ => 0 by funext i j; exact z i j,avg,ep]
      | succ l hl ih =>
        have c : avg U (fun i => avg U (L l i)) ≤ J l := by
          rw [avg_comm]
          unfold J
          rw [avg_comm U U (D l)]
          apply avg_le hu
          intro j
          unfold L
          rw [avg_comm]
          apply avg_le hu
          intro u
          simp_rw [fun i => sy.1 i u,mul_comm _ (D l u j)]
          rw [avg_mul]
          exact mul_le_of_le_one_right (dp _ _ _) (row u)
        have e : avg U (fun i => avg U (F l i)) ≤ E := (er l hl (by omega)).2
        have a := avg_le hu fun i => avg_le hu (step l hl i)
        simp only [avg_add] at a
        unfold J
        push_cast
        linarith only [c,e,a,ih (by omega)]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hl : 1 ≤ l := by omega
    have b : 0 ≤ B := (h.bd 0 (X ⟨0,hm⟩) (X ⟨0,hm⟩)).1.trans (h.bd _ _ _).2
    have c : avg U (fun i => L l i i) ≤ B*((N:ℝ)*E) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left
        ((acc l hl (by omega)).trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show l ≤ N by omega)) ep)) b)
      unfold J
      rw [avg_comm U U (D l),← avg_mul]
      apply avg_le hu
      intro i
      rw [← avg_mul]
      exact avg_le hu fun u => mul_le_mul_of_nonneg_right ((ma _ _).trans (h.bd _ _ _).2) (dp _ _ _)
    have e : avg U (fun i => F l i i) ≤ E := (er l hl (by omega)).1
    have t := avg_le hu fun i => step l hl i i
    rw [avg_add] at t
    have u : avg U (fun i => Y (l+1) i i) - avg U (fun i => Z (l+1) i i) ≤
        avg U (fun i => D (l+1) i i) := by
      rw [← avg_sub]
      exact avg_le hu fun _ => le_max_left _ _
    have z : avg U (fun i => Z (l+1) i i) - avg p (fun i => K (l+1) i i) ≤ E :=
      (le_abs_self _).trans (dg _ hk kn)
    linarith only [c,e,t,u,z,h.tr _ hk]
  · intro hz
    have e (i) : Y k i i = 0 := by
      have a : 0 ≤ Y k i i := by
        have b := powNN (Q := (1/(m:ℝ)) • M)
          (fun i j => by simp only [Matrix.smul_apply,smul_eq_mul]; exact mul_nonneg (by positivity) (sy.2 _ _)) k i i
        rw [eq k (by omega)] at b
        exact nonneg_of_mul_nonneg_right b (by positivity)
      apply le_antisymm _ a
      by_contra! y
      have z := supY k (by omega) i i y
      have lt := mul_pos (h.support k (by omega) _ _ z).1 z
      exact lt.not_ge ((Finset.single_le_sum (f := fun j => p j*K k j j)
        (fun j _ => mul_nonneg (h.hp.1 _) (h.bd _ _ _).1) (Finset.mem_univ (X i))).trans
          ((h.tr k hk).trans_eq hz))
    simp [avg,e]
end

section
open Matrix Real
variable {m n d : ℕ}

lemma scaleQuad (S : Matrix (Fin m) (Fin m) ℝ) (b : ℝ) (x : Fin m → ℝ) :
    quad (b • S) x = b * quad S x := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma scaleTrace (S : Matrix (Fin m) (Fin m) ℝ) (b : ℝ) (k : ℕ) :
    returns (b • S) k = b^k * returns S k := by
  simp [returns,_root_.smul_pow,trace_smul]

lemma scaleSym {S : Matrix (Fin m) (Fin m) ℝ} (h : SymNonneg S) {b : ℝ} (hb : 0 ≤ b) :
    SymNonneg (b • S) :=
  ⟨fun i j => by simp [h.1 i j],fun i j => mul_nonneg hb (h.2 i j)⟩

/-- Use index zero for the two row errors, then positive indices for diagonal
and matrix product errors. All estimates hold for the same sample. -/
lemma kernelSample {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin d → ℝ}
    {K : ℕ → Fin d → Fin d → ℝ} {B : ℝ} (h : Kernel P p K B)
    (hb : 1 ≤ B) (N : ℕ) (hm : 0 < m)
    {δ E : ℝ} (ep : 0 ≤ E)
    (hd : 0 ≤ δ) (hs : 3*(1/(m:ℝ))*(B^2)^2 ≤ δ^2) (he : ((N:ℝ)+1)*(δ+δ+δ) ≤ E) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, SymNonneg S ∧ (∀ i, S i i = 0) ∧
      (∃ x, (∑ i, x i^2) = 1 ∧ avg p (fun i => avg p (K 1 i))-4*E-1/(m:ℝ)*B ≤ quad S x) ∧
      ∀ k, 2 ≤ k → k ≤ N → returns S k ≤ returns P k + (2+B*N)*E ∧
        (returns P k = 0 → returns S k = 0) := by
  let f := fun k i j l => K 1 i l*K k l j
  let g := fun k i => if k = 0 then avg p (K 1 i) else K k i i
  have hf (k i j l) : 0 ≤ f k i j l ∧ f k i j l ≤ B^2 := by
    have a := h.bd 1 i l
    have b := h.bd k l j
    exact ⟨mul_nonneg a.1 b.1,by rw [sq]; exact mul_le_mul a.2 b.2 b.1 (by linarith)⟩
  have hg (k i) : 0 ≤ g k i ∧ g k i ≤ B^2 := by
    unfold g
    split
    · exact ⟨avg_nn h.hp fun j => (h.bd _ _ _).1,(h.row i).trans (by nlinarith)⟩
    exact ⟨(h.bd _ _ _).1,(h.bd _ _ _).2.trans (by nlinarith)⟩
  obtain ⟨X,hX⟩ := simultaneous h.hp hm N f g (sq_nonneg B) hf hg hd hs he
  let A := Matrix.of fun i j => K 1 (X i) (X j)
  let r := fun i => avg p (K 1 (X i))
  have ha : SymNonneg A := ⟨fun i j => h.sy _ _,fun _ _ => (h.bd _ _ _).1⟩
  have ht : mean (fun i => |mean (A i)-r i|) ≤ E := by
    simpa only [discrepancy,f,h.init,mul_one] using! (hX 0 (Nat.zero_le _)).2.1
  have hr : avg p (fun i => avg p (K 1 i)) - mean r ≤ E := by
    rw [← neg_sub]
    apply (neg_le_abs _).trans
    simpa only [g,ite_true,discrepancy] using! (hX 0 (Nat.zero_le _)).1
  obtain ⟨M,sy,z,ma,row,a⟩ := trim hm A ha r (fun i => h.row _) (fun i => (h.bd _ _ _).2) ht
  refine ⟨(1/(m:ℝ)) • M,scaleSym sy (by positivity),by simp [z],?_,?_⟩
  · let v := √(1/(m:ℝ))
    have vs : v^2 = 1/(m:ℝ) := sq_sqrt (by positivity)
    refine ⟨fun _ => v,by simp [vs,hm.ne'],?_⟩
    have e : quad ((1/(m:ℝ)) • M) (fun _ => v) = mean (fun i => mean (M i)) := by
      simp only [quad,Matrix.smul_apply,smul_eq_mul,mean_def,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      linarith only [congrArg (· * (1/(m:ℝ)*M i j)) vs]
    rw [e]
    linarith only [hr,a]
  · intro k hk kn
    apply empiricalTrace h hm X M sy row ma ep _ _ hk kn
    · intro l hl ln
      simpa only [g,ite_eq_right (show l ≠ 0 by omega)] using! (hX l ln).1
    · intro l _ ln
      exact (hX l ln).2
end

lemma powersLarge {x : ℝ} (h : 100 ≤ x) (n : ℕ) (hn : 1 ≤ n) : 100 ≤ x^n :=
  h.trans ((pow_one x).symm.trans_le (pow_le_pow_right₀ (by linarith : 1 ≤ x) hn))

lemma sampleNumbers {x : ℝ} (h : 100 ≤ x) :
    3*(1/x^100)*((x^10)^2)^2 ≤ (2/x^30)^2 ∧
    (x+1)*(2/x^30+2/x^30+2/x^30) ≤ 1/x^27 ∧
    1-2/x^9 ≤ 1-1/x^15-x/x^10-4*(1/x^27)-1/x^100*x^10 ∧
    (2+x^10*x)*(1/x^27) ≤ 1/x^7 := by
  have xp : 0 < x := by linarith
  have one : 1 ≤ x := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    norm_num
  · field_simp
    have a := mul_le_mul_of_nonneg_right (powersLarge h 2 (by decide)) xp.le
    linarith
  · have a : 1/x^15 ≤ 1/(4*x^9) := by field_simp; linarith [powersLarge h 6 (by decide)]
    have b : 4*(1/x^27) ≤ 1/(4*x^9) := by field_simp; linarith [powersLarge h 18 (by decide)]
    have c : 1/x^100*x^10 ≤ 1/(4*x^9) := by field_simp; linarith [powersLarge h 81 (by decide)]
    have d : x/x^10 = 1/x^9 := by field_simp
    have e : 1/(4*x^9) = 1/x^9/4 := by ring
    have u : 0 ≤ 1/x^9 := by positivity
    rw [e] at a b c
    simp only [div_eq_mul_inv] at *
    linarith
  · field_simp
    have a := mul_le_mul_of_nonneg_right (powersLarge h 9 (by decide)) (pow_nonneg xp.le 11)
    linarith [powersLarge h 11 (by decide)]

lemma normalizedBound {x a s : ℝ} (h : 100 ≤ x) (ha : 1-2/x^9 ≤ a)
    (hs : 0 ≤ s) (hu : s ≤ x) {k : ℕ} (hk : (k:ℝ) ≤ x) :
    (1/a)^k*(s+1/x^7) ≤ s+1/x^6 := by
  have xp : 0 < x := by linarith
  have d : 2/x^9 < 1 := (div_lt_one (by positivity)).2 (by linarith [powersLarge h 9 (by decide)])
  have ap : 0 < a := by linarith
  have b : 1-2/x^8 ≤ a^k := by
    calc
      _ = 1+x*(-(2/x^9)) := by field_simp; ring
      _ ≤ 1+(k:ℝ)*(-(2/x^9)) := by
        have t : 0 ≤ 2/x^9 := by positivity
        linarith only [mul_le_mul_of_nonneg_right hk t]
      _ ≤ (1+(-(2/x^9)))^k := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right b (by positivity))
  have e : 2/x^8*(s+1/x^6) ≤ 4/x^7 := by
    have f : s+1/x^6 ≤ 2*x := by
      have t : 1/x^6 ≤ 1 := (div_le_one (by positivity)).2 (by linarith [powersLarge h 6 (by decide)])
      linarith
    apply (mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 2/x^8)).trans_eq
    field_simp; norm_num
  have g : 5/x^7 ≤ 1/x^6 := by field_simp; linarith
  simp only [div_eq_mul_inv] at e g ⊢
  linarith only [g,e]

section
variable {m n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}

lemma returnsNN {S : Matrix (Fin m) (Fin m) ℝ} (h : ∀ i j, 0 ≤ S i j) (k : ℕ) :
    0 ≤ returns S k := by
  simp only [returns,Matrix.trace,Matrix.diag_apply]
  exact Finset.sum_nonneg fun i _ => powNN h k i i

lemma chainCeiling (hp : IsChain P p) : Ceiling P 1 := by
  intro d S h x hx
  obtain ⟨v,ev,_,q⟩ := spectralData h.1
  apply q x hx
  intro i
  by_contra! a
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((n:ℝ)+1) a
  have b : 1 ≤ k := by
    by_contra! c
    rw [show k = 0 by omega,pow_zero] at hk
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have z := stochPow (T := P) ⟨hp.1,hp.2.1⟩ (2*k)
  have u : returns P (2*k) ≤ n := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun j _ => stochLe z j j)
    simp
  have t := (h.2 (2*k) (by omega)).trans u
  rw [ev] at t
  have e := (Finset.single_le_sum (f := fun j => v j^(2*k)) (fun j _ => by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _) (Finset.mem_univ i)).trans t
  linarith [pow_le_pow_right₀ a.le (by omega : k ≤ 2*k)]

lemma sampledPass (hp : IsChain P p) {N : ℕ} (hn : 100 ≤ N) (h2 : returns P 2 ≤ N)
    (hc : ¬ Ceiling P (1-1/(N:ℝ)^15)) : Passes P N := by
  unfold Ceiling at hc
  push Not at hc
  obtain ⟨d,S,cmp,x,hx,ex⟩ := hc
  have dp : 0 < d := by
    by_contra! e
    have z : d = 0 := by omega
    subst d; simp at hx
  have hN : (100:ℝ) ≤ N := by exact_mod_cast hn
  have np : 0 < N := by omega
  have mp : 0 < N^100 := pow_pos np _
  have maxS := chainCeiling hp d S cmp
  obtain ⟨a,ma,v,hv,vs,vq,ve⟩ := topEigen cmp.1 dp
  have al := ex.trans_le (ma x hx)
  have au := vq.symm.trans_le (maxS v vs)
  have big : (1:ℝ) ≤ (N:ℝ)^10 := one_le_pow₀ (by linarith)
  obtain ⟨w,K,hK,avgK⟩ := makeKernel (P := S) ⟨cmp.1,fun _ _ => le_rfl⟩ _ big hv vs au vq ve
  obtain ⟨s1,s2,s3,s4⟩ := sampleNumbers hN
  obtain ⟨M,sy,z,⟨y,hy,yl⟩,ht⟩ := kernelSample hK big N mp (by positivity : 0 ≤ 1/(N:ℝ)^27)
    (by positivity : 0 ≤ 2/(N:ℝ)^30) (by simpa using s1) s2
  obtain ⟨b,mb,u,_,us,uq,_⟩ := topEigen sy mp
  have hl : 1-2/(N:ℝ)^9 ≤ b := by
    have r := div_le_div_of_nonneg_right ((cmp.2 2 le_rfl).trans h2)
      (by positivity : 0 ≤ (N:ℝ)^10)
    rw [Nat.cast_pow] at yl
    linarith only [s3,al,r,avgK,yl,mb y hy]
  have bp : 0 < b := by
    have e : 2/(N:ℝ)^9 < 1 := (div_lt_one (by positivity)).2
      (by linarith [powersLarge hN 9 (by decide)])
    linarith
  refine ⟨_,mp,le_rfl,(1/b) • M,scaleSym sy (by positivity),by simp [z],?_,⟨u,us,?_⟩,?_⟩
  · intro u hu
    rw [scaleQuad,one_div,inv_mul_le_iff₀ bp,mul_one]
    exact mb u hu
  · rw [scaleQuad,uq,one_div,inv_mul_cancel₀ bp.ne']
  · intro k hk kn
    obtain ⟨upper,zero⟩ := ht k hk kn
    have r := returnsNN cmp.1.2 k
    have sm := (traceHigher cmp.1 maxS hk).trans ((cmp.2 2 le_rfl).trans h2)
    rw [scaleTrace]
    constructor
    · calc
        _ ≤ (1/b)^k*(returns S k + 1/(N:ℝ)^7) :=
          mul_le_mul_of_nonneg_left (upper.trans (add_le_add_right s4 _)) (by positivity)
        _ ≤ _ := (normalizedBound hN hl r sm (by exact_mod_cast kn : (k:ℝ) ≤ N)).trans
          (add_le_add_left (cmp.2 k hk) _)
    · intro he
      rw [zero (le_antisymm ((cmp.2 k hk).trans_eq he) r),mul_zero]
end

section
variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}

lemma traceGap (hP : IsChain P p) :
    ∃ c : ℝ, 0 < c ∧ ∃ h : ℕ, ∀ k, (h ≤ k ∨ returns P k ≠ 0) → c ≤ returns P k := by
  have ne : Nonempty (Fin n) := by
    by_contra! e
    have hp := hP.2.2.2.2.2.1
    simp at hp
  obtain ⟨h,_,hp⟩ := hP.2.2.2.1
  obtain ⟨⟨i,j⟩,_,hl⟩ := Finset.exists_min_image Finset.univ
    (fun x : Fin n × Fin n => (P^h) x.1 x.2) Finset.univ_nonempty
  let d := (P^h) i j
  let f := fun k : Fin (h+1) => if returns P k = 0 then d else returns P k
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have dp : 0 < d := hp i j
  have fp : 0 < f k := by
    unfold f
    split
    · exact dp
    · exact lt_of_le_of_ne (returnsNN hP.1 _) (Ne.symm ‹_›)
  refine ⟨min d (f k),lt_min dp fp,h,fun l he => ?_⟩
  rcases le_or_gt h l with a|a
  · apply le_trans (min_le_left _ _)
    have b : d ≤ (P^l) i i := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a
      rw [Nat.add_comm,pow_add,Matrix.mul_apply]
      have t := stochPow (T := P) ⟨hP.1,hP.2.1⟩ u
      calc
        d = ∑ j, (P^u) i j * d := by rw [← Finset.sum_mul,t.2,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (hl (j,i) (Finset.mem_univ _)) (t.1 i j)
    exact b.trans (Finset.single_le_sum (f := fun j => (P^l) j j)
      (fun j _ => powNN hP.1 _ _ _) (Finset.mem_univ i))
  · have nz := he.resolve_left a.not_ge
    exact (min_le_right _ _).trans ((hk ⟨l,by omega⟩ (Finset.mem_univ _)).trans_eq
      (ite_eq_right nz))

/-- Scale one passing matrix by t. The test controls early traces and geometric
decay controls the tail, using a uniform lower bound on positive budgets. -/
lemma nearFromPass (hP : IsChain P p)
    (tests : ∀ N : ℕ, 100 ≤ N → returns P 2 ≤ (N : ℝ) → Passes P N) :
    NearOne P := by
  intro r hr hc
  obtain ⟨t,ht,tu⟩ := exists_between (show max 0 r < 1 from max_lt one_pos hr)
  have tp := (max_lt_iff.mp ht).1
  have rt := (max_lt_iff.mp ht).2
  obtain ⟨c,cp,h,lower⟩ := traceGap hP
  let B := returns P 2 + 1
  have bp : 0 < B := add_pos_of_nonneg_of_pos (returnsNN hP.1 _) one_pos
  obtain ⟨l,hl⟩ := exists_pow_lt_of_lt_one (div_pos cp bp) tu
  obtain ⟨u,hu⟩ := exists_nat_gt (1/((1-t)*c))
  obtain ⟨v,hv⟩ := exists_nat_gt (returns P 2)
  let N := 100+h+l+u+v
  have np : 100 ≤ N := by unfold N; omega
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have nu : 1/((1-t)*c) ≤ N := hu.le.trans (by exact_mod_cast (show u ≤ N by unfold N; omega))
  have sm : 1/(N:ℝ)^6 ≤ (1-t)*c := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    apply le_trans ((div_le_iff₀ (mul_pos (sub_pos.mpr tu) cp)).mp nu)
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ n1 (by decide : 6 ≠ 0))
      (mul_pos (sub_pos.mpr tu) cp).le
  obtain ⟨m,_,_,S,sy,_,mx,⟨x,hx,qx⟩,tr⟩ := tests N np
    (hv.le.trans (by exact_mod_cast (show v ≤ N by unfold N; omega)))
  have cmp : Comparison P (t • S) := by
    refine ⟨scaleSym sy tp.le,?_⟩
    intro k hk
    rw [scaleTrace]
    have sn := returnsNN sy.2 k
    by_cases kn : k ≤ N
    · obtain ⟨a,b⟩ := tr k hk kn
      by_cases z : returns P k = 0
      · rw [b z,z,mul_zero]
      have e := lower k (.inr z)
      have y := pow_le_pow_of_le_one tp.le tu.le (by omega : 1 ≤ k)
      rw [pow_one] at y
      calc
        _ ≤ t*returns S k := mul_le_mul_of_nonneg_right y sn
        _ ≤ t*(returns P k+1/(N:ℝ)^6) := mul_le_mul_of_nonneg_left a tp.le
        _ ≤ returns P k := by
          linarith only [sm,mul_nonneg (sub_nonneg.mpr tu.le) (sub_nonneg.mpr e),
            mul_le_of_le_one_left (by positivity : 0 ≤ 1/(N:ℝ)^6) tu.le]
    · have ub : returns S k ≤ B := by
        apply (traceHigher sy mx hk).trans
        exact (tr 2 le_rfl (by omega)).1.trans (add_le_add_right
          ((div_le_one (by positivity)).mpr (one_le_pow₀ n1)) _)
      have e := lower k (.inl (by unfold N at kn; omega))
      exact (mul_le_mul (pow_le_pow_of_le_one tp.le tu.le (by unfold N at kn; omega : l ≤ k))
        ub sn (pow_nonneg tp.le _)).trans (((lt_div_iff₀ bp).mp hl).le.trans e)
  have bad := hc m _ cmp x hx
  rw [scaleQuad,qx,mul_one] at bad
  exact rt.not_ge bad
end

/-- Bounded finite tests characterize approach to one on the comparison side.
A single failure also certifies a dimension-independent entropy floor. -/
theorem finite_tests {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) :
    (NearOne P ↔ ∀ N : ℕ, 100 ≤ N → returns P 2 ≤ (N : ℝ) → Passes P N) ∧
    (∀ N : ℕ, 100 ≤ N → returns P 2 ≤ (N : ℝ) → ¬ Passes P N →
      Ceiling P (1 - 1 / (N : ℝ) ^ 15) ∧ CostFloor P (1 / (N : ℝ) ^ 15)) := by
  have fail (N : ℕ) (hn : 100 ≤ N) (h2 : returns P 2 ≤ N) (hf : ¬ Passes P N) :
      Ceiling P (1-1/(N:ℝ)^15) := by
    by_contra hc
    exact hf (sampledPass hP hn h2 hc)
  constructor
  · refine ⟨?_,nearFromPass hP⟩
    intro h N hn h2
    have np : 0 < N := by omega
    exact sampledPass hP hn h2 (h _ (sub_lt_self _ (by positivity)))
  intro N hn h2 hf
  have hc := fail N hn h2 hf
  have np : 0 < N := by omega
  have hr : 1-1/(N:ℝ)^15 < 1 := sub_lt_self _ (by positivity)
  obtain ⟨rp,_,floor⟩ := entropy_floor hP hr hc
  refine ⟨hc,?_⟩
  intro m Q q hq hm
  apply le_trans _ (floor m Q q hq hm)
  apply le_trans _ (heatEstimate rp hr)
  nlinarith [sq_nonneg (1-(1-1/(N:ℝ)^15)^2)]

section
open Matrix Real

/-- Erase the eigenvalue exceeding r and estimate the remaining moments. -/
lemma momentBound {m : ℕ} (v : Fin m → ℝ) (s : ℕ → ℝ)
    (h : ∀ k, 2 ≤ k → ∑ i, v i ^ k ≤ s k) {r : ℝ} (hr : 0 < r)
    (j : Fin m) (hj : r < v j) :
    (∀ k : ℕ, 1 ≤ k → r ^ (2*k) < s (2*k)) ∧
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → r^(a+b) <
      s (a+b) + √((s (2*a)-r^(2*a))*(s (2*b)-r^(2*b)))) ∧
    (∀ k : ℕ, 2 ≤ k → r^k < s k + (√(s 2-r^2))^k) := by
  let I := Finset.univ.erase j
  have t (k : ℕ) (hk : 2 ≤ k) : r^k + ∑ i ∈ I, v i ^ k < s k := by
    have e := h k hk
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
    exact (add_lt_add_left (pow_lt_pow_left₀ hj hr.le (by omega : k ≠ 0)) _).trans_le e
  have evenSum (k : ℕ) (hk : 1 ≤ k) :
      (∑ i ∈ I, (|v i|^k)^2) < s (2*k) - r^(2*k) := by
    simp only [← pow_mul, Nat.mul_comm k 2]
    simp only [pow_mul, sq_abs]
    have e := t (2*k) (by omega)
    rw [add_comm] at e
    simpa only [pow_mul] using lt_sub_iff_add_lt.mpr e
  have pos (k : ℕ) (hk : 1 ≤ k) : 0 < s (2*k) - r^(2*k) :=
    lt_of_le_of_lt (Finset.sum_nonneg fun i _ => sq_nonneg _) (evenSum k hk)
  have base (k : ℕ) (hk : 2 ≤ k) : r^k < s k + ∑ i ∈ I, |v i|^k := by
    have neg : -(∑ i ∈ I, v i^k) ≤ ∑ i ∈ I, |v i|^k := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ => by rw [← abs_pow]; exact neg_le_abs _
    linarith only [neg, t k hk]
  refine ⟨fun k hk => sub_pos.mp (pos k hk), ?_, ?_⟩
  · intro a b ha hb
    apply (base (a+b) (by omega)).trans_le
    apply add_le_add_right
    simp_rw [pow_add]
    rw [sqrt_mul (pos a ha).le]
    refine (sum_mul_le_sqrt_mul_sqrt I (fun i => |v i|^a) (fun i => |v i|^b)).trans ?_
    exact mul_le_mul (sqrt_le_sqrt (evenSum a ha).le) (sqrt_le_sqrt (evenSum b hb).le)
      (sqrt_nonneg _) (sqrt_nonneg _)
  · intro k hk
    apply (base k hk).trans_le
    apply add_le_add_right
    let L := √(s 2-r^2)
    have lp : 0 ≤ L := sqrt_nonneg _
    have b : ∑ i ∈ I, |v i|^2 ≤ L^2 := by
      unfold L
      rw [sq_sqrt (show 0 ≤ s 2-r^2 from (pos 1 le_rfl).le)]
      simpa using (evenSum 1 le_rfl).le
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_nonneg lp d))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [pow_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (sq_le_sq₀ (abs_nonneg _) lp).mp ((Finset.single_le_sum
      (f := fun l => |v l|^2) (fun _ _ => sq_nonneg _) hi).trans b)

lemma momentsCeiling {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {r : ℝ} (hr : 0 < r)
    (ht : (∃ k : ℕ, 1 ≤ k ∧ returns P (2 * k) ≤ r ^ (2 * k)) ∨
      (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        returns P (a + b) + Real.sqrt ((returns P (2 * a) - r ^ (2 * a)) *
          (returns P (2 * b) - r ^ (2 * b))) ≤ r ^ (a + b)) ∨
      (∃ k : ℕ, 2 ≤ k ∧
        returns P k + (Real.sqrt (returns P 2 - r ^ 2)) ^ k ≤ r ^ k)) :
    Ceiling P r := by
  intro m S h x hx
  obtain ⟨v,ev,_,q⟩ := spectralData h.1
  apply q x hx
  intro j
  by_contra! hj
  obtain ⟨a,b,c⟩ := momentBound v (returns P)
    (fun k hk => (ev k).symm.trans_le (h.2 k hk)) hr j hj
  rcases ht with ⟨k,hk,hk'⟩ | ⟨i,l,hi,hl,d⟩ | ⟨k,hk,hk'⟩
  · exact (a k hk).not_ge hk'
  · exact (b i l hi hl).not_ge d
  · exact (c k hk).not_ge hk'

end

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
  have hc := momentsCeiling hr ht
  exact ⟨hc, (entropy_floor hP hr1 hc).2.2⟩

section
open Matrix

/-- Split f into linear factors over the complex numbers and use multiplicativity
of the determinant. Applying this to C t - X^k yields the roots of the kth power. -/
lemma detEval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f : ℂ[X]) :
    (aeval A f).det = (A.charpoly.roots.map (fun z => eval z f)).prod := by
  have card : A.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots]
    simp
  have hf := IsAlgClosed.splits f
  induction hf using Submonoid.closure_induction with
  | one => simp
  | mul p q _ _ ih jh =>
    simp only [map_mul, det_mul, ih, jh, eval_mul, Multiset.prod_map_mul]
  | mem p hp =>
    rcases hp with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · simp [Algebra.algebraMap_eq_smul_one,card]
    · have e := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic A.charpoly_monic (-a)
      rw [Matrix.eval_charpoly, map_neg,show -scalar (Fin n) (a) - A =
        -(A + scalar (Fin n) a) by simp [add_comm,sub_eq_add_neg]] at e
      simp only [map_add,aeval_X,aeval_C,eval_add,eval_X,eval_C]
      have h : (fun z : ℂ => -a-z) = Neg.neg ∘ (fun z => z+a) := by
        funext z; simp [sub_eq_add_neg,add_comm]
      rw [h, ← Multiset.map_map, Multiset.prod_map_neg,Multiset.card_map,card,
        det_neg,Fintype.card_fin] at e
      exact mul_left_cancel₀ (by simp : (-1:ℂ)^n ≠ 0) e

lemma tracePower {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    (A^k).trace = (A.charpoly.roots.map (fun z => z^k)).sum := by
  have e : (A^k).charpoly =
      ((A.charpoly.roots.map (fun z => z^k)).map (fun z => X-C z)).prod := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, eval_multiset_prod]
    have d := detEval A (C t-X^k)
    rw [_root_.map_sub, aeval_C, map_pow, aeval_X] at d
    simpa [eval_sub,Function.comp_def,Multiset.map_map,Matrix.algebraMap_eq_diagonal,
      Matrix.scalar_apply] using! d
  rw [trace_eq_sum_roots_charpoly,e,roots_multiset_prod_X_sub_C]

/-- Test each multiplicity with a polynomial vanishing on the remaining support. -/
lemma powerExt (s t : Multiset ℂ)
    (h : ∀ k : ℕ, (s.map (fun z => z^k)).sum = (t.map (fun z => z^k)).sum) :
    s = t := by
  classical
  have e (f : ℂ[X]) : (s.map (fun z => eval z f)).sum =
      (t.map (fun z => eval z f)).sum := by
    induction f using Polynomial.induction_on' with
    | add f g a b => simp only [eval_add,Multiset.sum_map_add,a,b]
    | monomial k a => simp only [eval_monomial,Multiset.sum_map_mul_left,h]
  apply Multiset.ext.mpr
  intro z
  let I := (s.toFinset ∪ t.toFinset).erase z
  let f := ∏ w ∈ I, (X-C w)
  have nz : eval z f ≠ 0 := by
    simp only [f, eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun w hw =>
      sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm
  have zero (w : ℂ) (hw : w ≠ z) (hm : w ∈ s ∨ w ∈ t) : eval w f = 0 := by
    simp only [f,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (i := w) (by simp [I,hw,hm]) (sub_self _)
  have d := e f
  rw [Multiset.sum_map_eq_nsmul_single z (fun w hw hm => zero w hw (.inl hm)),
      Multiset.sum_map_eq_nsmul_single z (fun w hw hm => zero w hw (.inr hm)),
      nsmul_eq_mul,nsmul_eq_mul] at d
  exact_mod_cast mul_right_cancel₀ nz d

def padded {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :=
  Polynomial.map Complex.ofRealHom (P.charpoly * X^m)

lemma padMonic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    (padded P m).Monic :=
  (P.charpoly_monic.mul (monic_X_pow m)).map _

lemma padPower {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (m k : ℕ) :
    ((padded P m).roots.map (fun z => z^k)).sum = (returns P k : ℂ) + m • (0:ℂ)^k := by
  let f := Complex.ofRealHom
  have e : padded P m = (f.mapMatrix P).charpoly * X^m := by
    simp [padded,f, RingHom.mapMatrix_apply, Matrix.charpoly_map]
  rw [e,roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (pow_ne_zero _ X_ne_zero)),
    roots_X_pow,Multiset.map_add,Multiset.sum_add,← tracePower,
    ← map_pow]
  simp [RingHom.mapMatrix_apply,returns,f,Matrix.trace,Multiset.map_nsmul,Multiset.sum_nsmul]

end

/-- Positive power traces remember exactly the characteristic polynomial
up to zero roots, for arbitrary real square matrices, including order zero. -/
theorem sameModes_iff_charpoly {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    SameModes P Q ↔ P.charpoly * (X : Polynomial ℝ) ^ m =
      Q.charpoly * (X : Polynomial ℝ) ^ n := by
  constructor
  · intro h
    have e : (padded P m).roots = (padded Q n).roots := by
      apply powerExt
      intro k
      rw [padPower,padPower]
      cases k with
      | zero => simp [returns,add_comm]
      | succ k => simp [h _ (Nat.succ_pos k)]
    apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    change padded P m = padded Q n
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (padMonic P m),
        (IsAlgClosed.splits _).eq_prod_roots_of_monic (padMonic Q n),e]
  · intro h k hk
    have e : padded P m = padded Q n := congrArg (Polynomial.map Complex.ofRealHom) h
    have d := padPower P m k
    rw [e,padPower,zero_pow (by omega : k ≠ 0)] at d
    simpa using d.symm

section
open Matrix Real Filter Topology Set
variable {m n : ℕ} {T : Matrix (Fin m) (Fin m) ℝ} {w : Fin m → ℝ}

lemma lawLe (h : ∀ i, 0 ≤ w i) (s : ∑ i, w i = 1) (i) : w i ≤ 1 :=
  (Finset.single_le_sum (f := w) (fun l _ => h l) (Finset.mem_univ i)).trans_eq s

lemma stationaryPow (h : ∀ j, ∑ i, w i*T i j = w j) (k : ℕ) (j) :
    ∑ i, w i*(T^k) i j = w j := by
  induction k with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ',Matrix.mul_apply,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,h,ih]

lemma flowGap (hc : IsChain T w) (i j) :
    (flow T w i j - flow T w j i)^2 ≤ 2*cost T w := by
  let f := flow T w
  let g := fun i j => if 0 < f i j then f i j*log (f i j/f j i) else 0
  have hp := hc.2.2.2.2.1
  have nn (i j) : 0 ≤ f i j := mul_nonneg (hp i).le (hc.1 i j)
  have le (i j) : f i j ≤ 1 :=
    (mul_le_of_le_one_right (hp i).le (stochLe ⟨hc.1,hc.2.1⟩ i j)).trans
      (lawLe (fun l => (hp l).le) hc.2.2.2.2.2.1 i)
  have one (x y : ℝ) (hy : 0 < y) (hl : y ≤ x) (hu : x ≤ 1) :
      (x-y)^2 ≤ x*log (x/y)+y*log (y/x) := by
    have hx := hy.trans_le hl
    have a := log_le_sub_one_of_pos (div_pos hy hx)
    have e : log (y/x) = -log (x/y) := by rw [← log_inv,inv_div]
    rw [e] at a ⊢
    have b : x-y ≤ 1-y/x := by
      have d := le_div_iff₀ hx |>.mpr (show (x-y)*x ≤ x-y by nlinarith)
      rw [sub_div,div_self hx.ne'] at d
      exact d
    nlinarith only [mul_le_mul_of_nonneg_left (show x-y ≤ log (x/y) by linarith)
      (sub_nonneg.mpr hl)]
  have pair (i j) : (f i j - f j i)^2 ≤ g i j + g j i := by
    by_cases h : 0 < f i j
    · have h' : 0 < f j i := (flowPos hc i j).mp h
      simp only [g,ite_eq_left h,ite_eq_left h']
      rcases le_total (f i j) (f j i) with a|a
      · rw [add_comm,sub_sq_comm]
        exact one _ _ h a (le _ _)
      exact one _ _ h' a (le _ _)
    have h' : ¬0 < f j i := mt (flowPos hc i j).mpr h
    simp [g,(nn i j).antisymm (le_of_not_gt h) |>.symm,(nn j i).antisymm (le_of_not_gt h') |>.symm]
  have a (i j) : 0 ≤ g i j + g j i := (sq_nonneg _).trans (pair i j)
  calc
    _ ≤ g i j + g j i := pair i j
    _ ≤ ∑ l, (g i l + g l i) := Finset.single_le_sum (f := fun l => g i l + g l i)
        (fun _ _ => a _ _) (Finset.mem_univ j)
    _ ≤ ∑ u, ∑ l, (g u l + g l u) := Finset.single_le_sum (f := fun u => ∑ l, (g u l + g l u))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => a _ _)) (Finset.mem_univ i)
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun u l => g l u),← two_mul]; rfl

lemma traceLimit (hc : IsChain T w) :
    ∃ h : ℕ, 1 ≤ h ∧ Tendsto (fun k : ℕ => returns T (h*k)) atTop (𝓝 1) := by
  obtain ⟨h,hh,hpos⟩ := hc.2.2.2.1
  have hw := hc.2.2.2.2.1
  have hs := hc.2.2.2.2.2.1
  have st : stochastic T := ⟨hc.1,hc.2.1⟩
  have : Nonempty (Fin m) := by
    by_contra! e
    simp at hs
  obtain ⟨⟨i,j⟩,_,hl⟩ := Finset.exists_min_image Finset.univ
    (fun p : Fin m × Fin m => (T^h) p.1 p.2) Finset.univ_nonempty
  let d := 1-(T^h) i j
  have dp : 0 ≤ d := sub_nonneg.mpr (stochLe (stochPow st h) i j)
  have dl : d < 1 := sub_lt_self _ (hpos i j)
  have delta : 1-d = (T^h) i j := by unfold d; ring
  have low (k : ℕ) (i j : Fin m) : (1-d^k)*w j ≤ (T^(h*k)) i j := by
    induction k generalizing j with
    | zero => simpa using powNN hc.1 (h*0) i j
    | succ k ih =>
      let f := fun l => (T^(h*k)) i l - (1-d^k)*w l
      have fs : ∑ l, f l = d^k := by
        simp [f,Finset.sum_sub_distrib,← Finset.mul_sum,(stochPow st _).2,hs]
      have g : ∑ l, f l * ((1-d)*w j) ≤ ∑ l, f l * (T^h) l j := by
        apply Finset.sum_le_sum
        intro l _
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (ih l))
        rw [delta]
        exact (mul_le_of_le_one_right (powNN hc.1 _ _ _) (lawLe (fun u => (hw u).le) hs j)).trans
          (hl (l,j) (Finset.mem_univ _))
      rw [← Finset.sum_mul,fs] at g
      simp only [f,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
        stationaryPow hc.2.2.2.2.2.2] at g
      rw [Nat.mul_succ,pow_add T,Matrix.mul_apply,pow_succ]
      linarith only [g]
  have bound (k : ℕ) : 1-d^k ≤ returns T (h*k) ∧ returns T (h*k) ≤ 1+(m:ℝ)*d^k := by
    have h1 (i : Fin m) : (T^(h*k)) i i - (1-d^k)*w i ≤ d^k := by
      have z := Finset.single_le_sum (f := fun j => (T^(h*k)) i j - (1-d^k)*w j)
        (fun j _ => sub_nonneg.mpr (low k i j)) (Finset.mem_univ i)
      simpa [Finset.sum_sub_distrib,← Finset.mul_sum,(stochPow st _).2,hs] using z
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => h1 i
    have h3 := Finset.sum_le_sum (s := Finset.univ) fun i _ => low k i i
    simp [Finset.sum_sub_distrib,← Finset.mul_sum,hs] at h2 h3
    simp only [returns,Matrix.trace,diag_apply]
    exact ⟨by linarith,by linarith [pow_nonneg dp k]⟩
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one dp dl
  refine ⟨h,hh,tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_
    (fun k => (bound k).1) (fun k => (bound k).2)⟩
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub lim
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).add (lim.const_mul (m:ℝ))

lemma continuousReturns (k : ℕ) : Continuous (fun S : Matrix (Fin m) (Fin m) ℝ => returns S k) :=
  (continuous_id.pow k).matrix_trace

lemma matrixFirst (d : ℕ) : FirstCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin d → Fin d → ℝ))

/-- Pass to a limit of competitors of a fixed order. The squared flow gap is
continuous even at absent edges, so the limiting flows are symmetric. -/
lemma fixedLimit (P : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin m) (Fin m) ℝ, ∃ q,
      IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, ∃ s : Fin m → ℝ, stochastic S ∧ (∀ i, 0 ≤ s i) ∧
      (∑ i, s i = 1) ∧ (∀ i j, s i*S i j = s j*S j i) ∧ SameModes P S := by
  choose Q q hc hm he using fun k : ℕ => h (1/(k+1:ℝ)) (by positivity)
  let K : Set (Matrix (Fin m) (Fin m) ℝ) := (Icc (0:ℝ) 1).matrix
  let W : Set (Fin m → ℝ) := Icc (fun _ => 0) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc.matrix
  have hW : IsCompact W := isCompact_Icc
  have hq (k : ℕ) (i) := ((hc k).2.2.2.2.1 i).le
  have mem (k) : (Q k,q k) ∈ K ×ˢ W := by
    have a : stochastic (Q k) := ⟨(hc k).1,(hc k).2.1⟩
    exact ⟨fun i j => ⟨a.1 i j,stochLe a i j⟩,hq k,lawLe (hq k) (hc k).2.2.2.2.2.1⟩
  have := matrixFirst m
  obtain ⟨⟨S,s⟩,hs,φ,hφ,hl⟩ := (hK.prod hW).tendsto_subseq (x := fun k => (Q k,q k)) mem
  have lQ : Tendsto (Q ∘ φ) atTop (𝓝 S) := (continuous_fst.tendsto (S,s)).comp hl
  have lq : Tendsto (q ∘ φ) atTop (𝓝 s) := (continuous_snd.tendsto (S,s)).comp hl
  have u (i j) : Tendsto (fun k => Q (φ k) i j) atTop (𝓝 (S i j)) :=
    ((continuous_apply_apply i j).tendsto S).comp lQ
  have v (i) : Tendsto (fun k => q (φ k) i) atTop (𝓝 (s i)) :=
    ((continuous_apply i).tendsto s).comp lq
  refine ⟨S,s,⟨fun i j => (hs.1 i j).1,fun i => ?_⟩,hs.2.1,?_,?_,?_⟩
  · exact tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => u i j))
      (by simp only [(hc _).2.1]; exact tendsto_const_nhds)
  · exact tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => v i))
      (by simp only [(hc _).2.2.2.2.2.1]; exact tendsto_const_nhds)
  · intro i j
    have lt := (((v i).mul (u i j)).sub ((v j).mul (u j i))).pow 2
    have hg : (s i*S i j - s j*S j i)^2 ≤ 2*(0:ℝ) :=
      le_of_tendsto_of_tendsto' lt
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul 2)
        (fun k => (flowGap (hc (φ k)) i j).trans (by
          exact mul_le_mul_of_nonneg_left (he _).le (by norm_num)))
    nlinarith
  · intro k hk
    exact (tendsto_nhds_unique (((continuousReturns k).tendsto S).comp lQ)
      (show Tendsto _ atTop (𝓝 (returns P k)) by
        simp only [Function.comp_def,← hm _ k hk]; exact tendsto_const_nhds)).symm

lemma projPow (ht : stochastic T) (hs : ∑ i, w i = 1)
    (hw : ∀ j, ∑ i, w i*T i j = w j) {k : ℕ} (hk : 1 ≤ k) :
    (T - Matrix.of (fun _ j => w j)) ^ k = T^k - Matrix.of (fun _ j => w j) := by
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ j => w j
  have a (l : ℕ) : T^l * U = U := by
    ext i j
    simp [U,Matrix.mul_apply,← Finset.sum_mul,(stochPow ht l).2]
  have b : U*T = U := by ext i j; simp [U,Matrix.mul_apply,hw]
  have c : U*U = U := by ext i j; simp [U,Matrix.mul_apply,← Finset.sum_mul,hs]
  change (T-U)^k = T^k-U
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [pow_succ,ih,sub_mul,mul_sub,mul_sub,a,b,c,sub_self,sub_zero,pow_succ]

/-- Subtracting the stationary projection removes one from each positive trace.
The characteristic polynomial identity and Cayley–Hamilton then give nilpotence. -/
lemma projExact (ht : stochastic T) (hs : ∑ i, w i = 1)
    (hw : ∀ j, ∑ i, w i*T i j = w j)
    (h : ∀ k : ℕ, 1 ≤ k → returns T k = 1) :
    T^(m+1) = Matrix.of (fun _ j => w j) := by
  let U : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ j => w j
  have e : SameModes (T-U) (0 : Matrix (Fin m) (Fin m) ℝ) := by
    intro k hk
    rw [returns,returns,projPow ht hs hw hk,trace_sub,zero_pow (by omega : k ≠ 0),trace_zero]
    exact sub_eq_zero.mpr ((h k hk).trans hs.symm)
  have a := mul_right_cancel₀ (pow_ne_zero m X_ne_zero) ((sameModes_iff_charpoly _ _).mp e)
  have d := Matrix.aeval_self_charpoly (T-U)
  rw [a,Matrix.charpoly_zero,Fintype.card_fin,map_pow,aeval_X] at d
  have z : (T-U)^(m+1) = 0 := by rw [pow_succ,d,zero_mul]
  rw [projPow ht hs hw (Nat.succ_pos m)] at z
  exact sub_eq_zero.mp z

/-- A limit of powers has all positive traces equal to one. A fixed power of
that limit is the stationary projection, which is positive on every column of positive mass. -/
lemma supportPower {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) (ht : stochastic T) (hs : ∑ i, w i = 1)
    (hw : ∀ j, ∑ i, w i*T i j = w j) (hm : SameModes P T) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ i j, 0 < w j → 0 < (T^k) i j := by
  obtain ⟨h,hh,lim⟩ := traceLimit hP
  let Q := fun k : ℕ => T^(h*k)
  have mem (k : ℕ) : Q k ∈ (Icc (0:ℝ) 1).matrix :=
    fun i j => ⟨(stochPow ht _).1 _ _,stochLe (stochPow ht _) _ _⟩
  have := matrixFirst m
  obtain ⟨S,hS,φ,hφ,l⟩ := isCompact_Icc.matrix.tendsto_subseq (x := Q) mem
  have u (i j) : Tendsto (fun k => Q (φ k) i j) atTop (𝓝 (S i j)) :=
    ((continuous_apply_apply i j).tendsto S).comp l
  have st : stochastic S := by
    refine ⟨fun i j => (hS i j).1,fun i => ?_⟩
    exact tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => u i j))
      (by simp only [Q,(stochPow ht _).2]; exact tendsto_const_nhds)
  have sw (j) : ∑ i, w i*S i j = w j := by
    exact tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => (u i j).const_mul (w i)))
      (by simp only [Q,stationaryPow hw]; exact tendsto_const_nhds)
  have tr (k : ℕ) (hk : 1 ≤ k) : returns S k = 1 := by
    have d : Tendsto (fun i => φ i*k) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (φ i) hk) hφ.tendsto_atTop
    apply tendsto_nhds_unique (((continuousReturns k).tendsto S).comp l)
    apply (lim.comp d).congr'
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)] with i hi
    simp only [Function.comp_apply, Q]
    rw [hm _ (by exact Nat.mul_pos hh (Nat.mul_pos hi hk)),returns,returns,← pow_mul,mul_assoc]
  have eq := projExact st hs sw tr
  have ev : ∀ᶠ k in atTop, ∀ i j, 0 < w j → 0 < ((Q (φ k))^(m+1)) i j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases a : 0 < w j
    · have v := ((continuous_apply_apply i j).tendsto _).comp (l.pow (m+1))
      rw [eq] at v
      exact (v.eventually (lt_mem_nhds a)).mono fun k e _ => e
    · exact Eventually.of_forall fun k h => (a h).elim
  obtain ⟨k,hk,e⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop 1)).and ev).exists
  exact ⟨h*φ k*(m+1), Nat.mul_pos (Nat.mul_pos hh hk) (Nat.succ_pos _), by rw [pow_mul]; exact e⟩

/-- The vector z sums the first k row-sum vectors. Its image under T is strictly
smaller, so diagonal conjugation by z makes all row sums strictly less than one. -/
lemma strictScale (ht : ∀ i j, 0 ≤ T i j) {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ i, ∑ j, (T^k) i j < 1) :
    ∃ D : Matrix (Fin m) (Fin m) ℝ, (∀ i j, 0 ≤ D i j) ∧ (∀ i, ∑ j, D i j < 1) ∧
      SameModes T D := by
  let f := fun (l : ℕ) (i : Fin m) => ∑ j, (T^l) i j
  let z := fun i => ∑ l ∈ Finset.range k, f l i
  have e (i) : f 0 i = 1 := by simp [f,Matrix.one_apply]
  have zp (i) : 0 < z i := by
    apply lt_of_lt_of_le (show 0 < f 0 i by rw [e]; norm_num)
    exact Finset.single_le_sum (f := fun l => f l i)
      (fun l _ => Finset.sum_nonneg fun j _ => powNN ht l i j) (Finset.mem_range.mpr hk)
  let D := Matrix.of fun i j => T i j * z j / z i
  refine ⟨D,fun i j => div_nonneg (mul_nonneg (ht _ _) (zp j).le) (zp i).le,?_,?_⟩
  · intro i
    have a (l : ℕ) : ∑ j, T i j * f l j = f (l+1) i := by
      simp only [f,pow_succ',Matrix.mul_apply,Finset.mul_sum]
      rw [Finset.sum_comm]
    simp only [D,Matrix.of_apply,← Finset.sum_div]
    apply (div_lt_one (zp i)).mpr
    simp only [z,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [a]
    have t := Finset.sum_range_sub (fun l => f l i) k
    rw [Finset.sum_sub_distrib,e] at t
    linarith only [t,show f k i < 1 from h i]
  · intro l hl
    clear hl
    have d (i j) : (D^l) i j = (T^l) i j * z j / z i := by
      induction l generalizing j with
      | zero =>
        by_cases h : i = j
        · subst j; simp [(zp i).ne']
        · simp [h]
      | succ l ih =>
        rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul,Finset.sum_div]
        apply Finset.sum_congr rfl
        intro u _
        rw [ih]
        simp only [D,Matrix.of_apply]
        have := zp u
        have := zp i
        field_simp
    simp [returns,Matrix.trace,d,(zp _).ne']

/-- The two summands index positive and zero mass. Detailed balance makes the
upper-right block zero, and the two diagonal blocks retain their powers. -/
lemma makeSplit {a b : ℕ} (ht : stochastic T) (_hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (bal : ∀ i j, w i*T i j = w j*T j i)
    (E : Fin a ⊕ Fin b ≃ Fin m)
    (pos : ∀ i, 0 < w (E (.inl i))) (zero : ∀ i, w (E (.inr i)) = 0)
    {k : ℕ} (hk : 1 ≤ k) (hp : ∀ i j, 0 < w j → 0 < (T^k) i j) :
    SplitsWithin T m := by
  let L := fun i => E (.inl i)
  let R := fun i => E (.inr i)
  let A := T.submatrix L L
  let D := T.submatrix R R
  let p := w ∘ L
  have sum (f : Fin m → ℝ) : ∑ i, f i = (∑ i, f (L i)) + ∑ i, f (R i) :=
    (E.sum_comp f).symm.trans (Fintype.sum_sum_type _)
  have z (i j) : T (L i) (R j) = 0 := by
    have d := bal (L i) (R j)
    rw [show w (R j) = 0 from zero j, zero_mul] at d
    exact (mul_eq_zero.mp d).resolve_left (pos i).ne'
  have pow (l : ℕ) : (T^l).submatrix L L = A^l ∧ (T^l).submatrix R R = D^l ∧
      ∀ i j, (T^l) (L i) (R j) = 0 := by
    induction l with
    | zero =>
      have li : Function.Injective L := E.injective.comp Sum.inl_injective
      have ri : Function.Injective R := E.injective.comp Sum.inr_injective
      refine ⟨?_,?_,?_⟩
      · ext i j; simp [Matrix.one_apply,li.eq_iff]
      · ext i j; simp [Matrix.one_apply,ri.eq_iff]
      · simp [L,R]
    | succ l ih =>
      obtain ⟨u,v,t⟩ := ih
      have u' (i j) : (T^l) (L i) (L j) = (A^l) i j := congrFun (congrFun u i) j
      have v' (i j) : (T^l) (R i) (R j) = (D^l) i j := congrFun (congrFun v i) j
      refine ⟨?_,?_,?_⟩
      · ext i j
        rw [pow_succ,submatrix_apply,Matrix.mul_apply,sum,pow_succ,Matrix.mul_apply]
        simp only [u',t,zero_mul,Finset.sum_const_zero,add_zero]; rfl
      · ext i j
        rw [pow_succ,submatrix_apply,Matrix.mul_apply,sum,pow_succ,Matrix.mul_apply]
        simp only [v',z,mul_zero,Finset.sum_const_zero,zero_add]; rfl
      · intro i j
        rw [pow_succ,Matrix.mul_apply,sum]
        simp [z,t]
  have ps : ∑ i, p i = 1 := by
    rw [sum w] at hs
    simpa [R,zero,p,Function.comp_def] using hs
  have rows (i) : ∑ j, A i j = 1 := by
    have d := ht.2 (L i)
    rw [sum] at d
    simpa [A,z] using d
  have ba (i j) : p i*A i j = p j*A j i := bal _ _
  have ch : IsChain A p := by
    refine ⟨fun _ _ => ht.1 _ _,rows,?_,⟨k,hk,?_⟩,pos,ps,?_⟩
    · intro i j
      rw [← mul_pos_iff_of_pos_left (show 0 < p i from pos i),ba,
        mul_pos_iff_of_pos_left (show 0 < p j from pos j)]
    · rw [← (pow k).1]
      exact fun i j => hp _ _ (pos j)
    · intro j
      simp_rw [fun i => ba i j]
      rw [← Finset.mul_sum,rows,mul_one]
  have strict (i) : ∑ j, (D^k) i j < 1 := by
    have hn : Nonempty (Fin a) := by by_contra! e; simp at ps
    have h1 : 0 < ∑ j, (T^k) (R i) (L j) :=
      Finset.sum_pos (fun j _ => hp _ _ (pos j)) Finset.univ_nonempty
    have d := (stochPow ht k).2 (R i)
    rw [sum] at d
    rw [← (pow k).2.1]
    simp only [submatrix_apply]
    linarith
  obtain ⟨B,hn,hb,he⟩ := strictScale (T := D) (fun _ _ => ht.1 _ _) hk strict
  have card : a+b = m := by simpa using Fintype.card_congr E
  refine ⟨a,b,card.le,A,p,B,ch,ba,hn,hb,?_⟩
  intro l hl
  rw [← he l hl,returns,returns,returns,← (pow l).1,← (pow l).2.1]
  exact sum (fun i => (T^l) i i)

lemma fixedOrder (P : Matrix (Fin n) (Fin n) ℝ) (M : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, m ≤ M ∧
      ∃ Q : Matrix (Fin m) (Fin m) ℝ, ∃ q, IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε) :
    ∃ m : ℕ, m ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin m) (Fin m) ℝ,
      ∃ q, IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε := by
  induction M with
  | zero =>
    refine ⟨0,le_rfl,fun ε he => ?_⟩
    obtain ⟨m,hm,d⟩ := h ε he
    rwa [Nat.eq_zero_of_le_zero hm] at d
  | succ M ih =>
    by_cases e : ∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin (M+1)) (Fin (M+1)) ℝ,
        ∃ q, IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε
    · exact ⟨M+1,le_rfl,e⟩
    push Not at e
    obtain ⟨δ,hd,d⟩ := e
    suffices ∃ m : ℕ, m ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin m) (Fin m) ℝ,
        ∃ q, IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε by
      obtain ⟨m,hm,u⟩ := this
      exact ⟨m,by omega,u⟩
    apply ih
    intro ε he
    obtain ⟨m,hm,Q,q,hc,hq,hε⟩ := h (min ε δ) (lt_min he hd)
    rcases hm.eq_or_lt with rfl|lt
    · exact ((d Q q hc hq).not_gt (hε.trans_le (min_le_right _ _))).elim
    · exact ⟨m,by omega,Q,q,hc,hq,hε.trans_le (min_le_left _ _)⟩

end

/-- If costs tend to zero at bounded order, the modes split at that order.
The transient block can be chosen with every row sum strictly below one. -/
theorem bounded_size_split {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hP : IsChain P p) {M : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, m ≤ M ∧
      ∃ Q : Matrix (Fin m) (Fin m) ℝ, ∃ q : Fin m → ℝ,
        IsChain Q q ∧ SameModes P Q ∧ cost Q q < ε) :
    SplitsWithin P M := by
  obtain ⟨m,hm,hh⟩ := fixedOrder P M h
  obtain ⟨T,w,ht,hw,hs,bal,he⟩ := fixedLimit P hh
  have st (j) : ∑ i, w i*T i j = w j := by
    simp_rw [fun i => bal i j]
    rw [← Finset.mul_sum,ht.2,mul_one]
  obtain ⟨k,hk,hp⟩ := supportPower hP ht hs st he
  let I := fun i => 0 < w i
  let E := (Equiv.sumCongr (Fintype.equivFin (Subtype I)).symm
    (Fintype.equivFin {i // ¬ I i}).symm).trans (Equiv.sumCompl I)
  have pos (i) : 0 < w (E (.inl i)) := ((Fintype.equivFin (Subtype I)).symm i).property
  have z (i) : w (E (.inr i)) = 0 :=
    le_antisymm (le_of_not_gt ((Fintype.equivFin {i // ¬ I i}).symm i).property) (hw _)
  obtain ⟨a,b,hab,A,q,D,hc,hd,hn,hr,htr⟩ := makeSplit ht hw hs bal E pos z hk hp
  exact ⟨a,b,hab.trans hm,A,q,D,hc,hd,hn,hr,fun l hl => (he l hl).trans (htr l hl)⟩

section
open Matrix

lemma uniformFour (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ i j, 0 < M i j) (r : ∀ i, ∑ j, M i j = 1) (c : ∀ j, ∑ i, M i j = 1) :
    IsChain M (fun _ => 1/4) := by
  refine ⟨fun i j => (h i j).le,r,fun i j => iff_of_true (h i j) (h j i),
    ⟨1,le_rfl,by rw [pow_one]; exact h⟩,fun _ => by norm_num,by norm_num,fun j => ?_⟩
  rw [← Finset.mul_sum,c,mul_one]

lemma cheapChain : IsChain cheapExample (fun _ => 1/4) := by
  apply uniformFour
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cheapExample]
  · intro i; fin_cases i <;> norm_num [cheapExample,Fin.sum_univ_succ]
  · intro j; fin_cases j <;> norm_num [cheapExample,Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
lemma cheapPoly : cheapExample.charpoly = fourModes (1/2) (1/8) (1/64) := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly,det_succ_row_zero,Fin.sum_univ_four]
  simp only [fourModes,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_add,eval_pow,
    det_fin_three,submatrix_apply,Matrix.sub_apply,scalar_apply,diagonal_apply]
  norm_num [cheapExample,Fin.succAbove,Fin.lt_def]
  ring

def cheapD : Matrix (Fin 3) (Fin 3) ℝ := (1/8:ℝ) • !![1,2,1;1,1,2;2,1,1]

lemma cheapFactor :
    cheapExample.charpoly = (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly * cheapD.charpoly := by
  rw [cheapPoly]
  apply Polynomial.funext
  intro x
  simp only [fourModes,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_add,eval_pow,
    eval_charpoly,det_fin_three,det_unique,Matrix.sub_apply,scalar_apply,diagonal_apply]
  norm_num [cheapD]
  ring
lemma oddChain : IsChain oddExample (fun _ => 1/4) := by
  apply uniformFour
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [oddExample]
  · intro i; fin_cases i <;> norm_num [oddExample,Fin.sum_univ_succ]
  · intro j; fin_cases j <;> norm_num [oddExample,Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
lemma oddPoly : oddExample.charpoly = fourModes (1/5) (-(19/100)) ((19/100)^2) := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly,det_succ_row_zero,Fin.sum_univ_four]
  simp only [fourModes,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_add,eval_pow,
    det_fin_three,submatrix_apply,Matrix.sub_apply,scalar_apply,diagonal_apply]
  norm_num [oddExample,Fin.succAbove,Fin.lt_def]
  ring

lemma nonsplitChain : IsChain nonsplitExample (fun _ => 1/4) := by
  apply uniformFour
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [nonsplitExample]
  · intro i; fin_cases i <;> norm_num [nonsplitExample,Fin.sum_univ_succ]
  · intro j; fin_cases j <;> norm_num [nonsplitExample,Fin.sum_univ_succ]

set_option maxHeartbeats 2000000 in
lemma nonsplitPoly : nonsplitExample.charpoly = fourModes (1/4) (3/10) (37/1600) := by
  apply Polynomial.funext
  intro x
  rw [eval_charpoly,det_succ_row_zero,Fin.sum_univ_four]
  simp only [fourModes,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_add,eval_pow,
    det_fin_three,submatrix_apply,Matrix.sub_apply,scalar_apply,diagonal_apply]
  norm_num [nonsplitExample,Fin.succAbove,Fin.lt_def]
  ring

lemma blocksModes {a b n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin a) (Fin a) ℝ) (D : Matrix (Fin b) (Fin b) ℝ) :
    (∀ k, 1 ≤ k → returns P k = returns A k + returns D k) ↔
    P.charpoly * X^(a+b) = A.charpoly * D.charpoly * X^n := by
  let E : Fin a ⊕ Fin b ≃ Fin (a+b) := finSumFinEquiv
  let B := fromBlocks A 0 0 D
  let Q := reindexAlgEquiv ℝ ℝ E B
  have h (k : ℕ) : returns Q k = returns A k + returns D k := by
    unfold returns Q
    rw [← map_pow]
    exact (Equiv.sum_comp E.symm (fun i => (B^k) i i)).trans (lowerTrace A 0 D k)
  have e : Q.charpoly = A.charpoly * D.charpoly := by
    change (Matrix.reindex E E B).charpoly = _
    rw [charpoly_reindex,charpoly_fromBlocks_zero₁₂]
  simpa only [SameModes,h,e] using sameModes_iff_charpoly P Q

lemma cheapSplit : SplitWitness cheapExample (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (fun _ => 1) cheapD := by
  refine ⟨?_,?_,?_,?_,(blocksModes _ _ _).mpr (by rw [cheapFactor])⟩
  · refine ⟨?_,?_,?_,⟨1,le_rfl,?_⟩,?_,?_,?_⟩ <;> simp [Matrix.one_apply]
  · intro i j; rw [Subsingleton.elim i j]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cheapD]
  · intro i; fin_cases i <;> norm_num [cheapD,Fin.sum_univ_succ]

end

section
open Matrix Real

def oddG : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,1]

lemma twoModes {P : Matrix (Fin 4) (Fin 4) ℝ} {b a c : ℝ} (hp : P.charpoly = fourModes b a c)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (hd : D.charpoly = X^2 + C a * X + C c)
    {k : ℕ} (hk : 1 ≤ k) : returns P k = 1 + b^k + returns D k := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,b]
  have h : A.charpoly = (X-1)*(X-C b) := by simp [A,charpoly_diagonal,Fin.prod_univ_two]
  rw [(blocksModes P A D).mpr (by rw [h,hp,hd]; rfl) k hk]
  simp [returns,A,diagonal_pow,trace_diagonal,Fin.sum_univ_two]

lemma oddReturns {k : ℕ} (hk : 1 ≤ k) :
    returns oddExample k = 1 + (1/5:ℝ)^k + (19/100:ℝ)^k * returns oddG k := by
  have h : ((19/100:ℝ) • oddG).charpoly = X^2+C (-(19/100:ℝ))*X+C ((19/100:ℝ)^2) := by
    apply Polynomial.funext
    intro x
    norm_num [eval_charpoly,det_fin_two,oddG,scalar_apply,diagonal_apply]
    ring
  rw [twoModes oddPoly _ h hk]
  simp [returns,_root_.smul_pow,trace_smul]

lemma oddPeriod (k : ℕ) : returns oddG k = returns oddG (k%6) := by
  have h : oddG^3 = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [oddG,pow_succ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  have e : oddG^6 = 1 := by rw [show 6 = 3*2 by decide,pow_mul,h]; simp
  unfold returns
  conv_lhs => rw [← Nat.mod_add_div k 6,pow_add,pow_mul,e,one_pow,mul_one]

lemma oddEven (j : ℕ) (hj : 1 ≤ j) : 1 < returns oddExample (2*j) := by
  have h : -1 ≤ returns oddG (2*j) := by
    rw [oddPeriod]
    have e : 2*j%6 = 0 ∨ 2*j%6 = 2 ∨ 2*j%6 = 4 := by omega
    rcases e with h|h|h <;> rw [h] <;>
      norm_num [returns,oddG,pow_succ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Matrix.one_apply]
  rw [oddReturns (by omega)]
  have lt := pow_lt_pow_left₀ (by norm_num : (19/100:ℝ)<1/5) (by norm_num) (by omega : 2*j ≠ 0)
  linarith only [lt, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (19/100:ℝ)^(2*j))]

lemma oddSecond : returns oddExample 2 = 10039/10000 := by
  rw [oddReturns (by decide)]
  norm_num [returns,oddG,pow_succ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Matrix.one_apply]

lemma oddThird : returns oddExample 3 = 497141/500000 := by
  rw [oddReturns (by decide)]
  norm_num [returns,oddG,pow_succ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Matrix.one_apply]

lemma oddLarge (k : ℕ) (h : 4 ≤ k) :
    (999/1000:ℝ)^4 + (9/100:ℝ)^4 ≤ returns oddExample k := by
  have b : -2 ≤ returns oddG k := by
    rw [oddPeriod]
    generalize he : k%6 = l
    have hl : l < 6 := he ▸ Nat.mod_lt _ (by decide)
    interval_cases l <;>
      norm_num [returns,oddG,pow_succ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace,Matrix.one_apply]
  rw [oddReturns (by omega)]
  have p := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 19/100) (by norm_num) h
  linarith only [p, mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (19/100:ℝ)^k),
    show 0 ≤ (1/5:ℝ)^k by positivity]

/-- Use a polynomial for the endpoint calculations. The sign of the cubic
difference selects the positive square root after the intermediate value step. -/
lemma oddRoot : ∃ x : ℝ, 99829/100000 < x ∧ x < 9983/10000 ∧
    x^3 - (√(10039/10000-x^2))^3 = 497141/500000 := by
  let f := fun x : ℝ => (x^3 - 497141/500000)^2 - (10039/10000-x^2)^3
  have a : f (99829/100000) < 0 := by norm_num [f]
  have b : 0 < f (9983/10000) := by norm_num [f]
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (by norm_num : (99829/100000:ℝ) ≤ 9983/10000)
    (show ContinuousOn f _ by unfold f; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨a.le,b.le⟩)
  have l := hx.1.lt_of_ne (by intro h; rw [h,e] at a; exact lt_irrefl _ a)
  have r := hx.2.lt_of_ne (by intro h; rw [← h,e] at b; exact lt_irrefl _ b)
  refine ⟨x,l,r,?_⟩
  have d : 0 ≤ 10039/10000-x^2 := by nlinarith
  have g : 0 ≤ x^3-497141/500000 := by
    linarith [pow_le_pow_left₀ (by norm_num) l.le 3]
  suffices x^3-497141/500000 = (√(10039/10000-x^2))^3 by linarith
  apply (sq_eq_sq₀ g (by positivity)).mp
  rw [← pow_mul, show 3*2 = 2*3 by decide,pow_mul,sq_sqrt d]
  exact sub_eq_zero.mp e

def twoBy (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(x+y)/2,(x-y)/2;(x-y)/2,(x+y)/2]

lemma twoReturn (x y : ℝ) (k : ℕ) : returns (twoBy x y) k = x^k + y^k := by
  have e : twoBy x y ^ k = twoBy (x^k) (y^k) := by
    induction k with
    | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [twoBy,Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ,ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twoBy,Matrix.mul_apply,Fin.sum_univ_two,pow_succ] <;> ring
  rw [returns,e]
  simp [twoBy,Matrix.trace,Fin.sum_univ_two]

lemma oddCeiling {x : ℝ} (hl : 99829/100000 < x) (hu : x < 9983/10000)
    (eq : x^3 - (√(10039/10000-x^2))^3 = 497141/500000) :
    ∀ r : ℝ, Ceiling oddExample r ↔ x ≤ r := by
  let z := √(10039/10000-x^2)
  have xp : 0 < x := by linarith
  have zp : 0 ≤ z := sqrt_nonneg _
  have zs : z^2 = 10039/10000-x^2 := sq_sqrt (by nlinarith)
  have zu : z ≤ 9/100 := by nlinarith
  have cmp : Comparison oddExample (twoBy x (-z)) := by
    constructor
    · constructor
      · intro i j; fin_cases i <;> fin_cases j <;> rfl
      · intro i j; fin_cases i <;> fin_cases j <;> simp [twoBy] <;> linarith
    intro k hk
    rw [twoReturn]
    by_cases h2 : k = 2
    · rw [h2,oddSecond]; nlinarith
    by_cases h3 : k = 3
    · rw [h3,oddThird]; unfold z; linarith
    have hk4 : 4 ≤ k := by omega
    apply le_trans _ (oddLarge k hk4)
    apply add_le_add
    · exact (pow_le_pow_of_le_one xp.le (by linarith) hk4).trans
        (pow_le_pow_left₀ xp.le (by linarith) _)
    · calc
        _ ≤ |(-z)^k| := le_abs_self _
        _ = z^k := by rw [abs_pow,abs_neg,abs_of_nonneg zp]
        _ ≤ z^4 := pow_le_pow_of_le_one zp (by linarith) hk4
        _ ≤ _ := pow_le_pow_left₀ zp zu _
  have h : Ceiling oddExample x := by
    apply momentsCeiling xp
    right; right
    refine ⟨3,by decide,?_⟩
    rw [oddSecond,oddThird]
    linarith
  intro r
  constructor
  · intro hc
    let v := √(1/2:ℝ)
    have vs : v^2 = 1/2 := sq_sqrt (by norm_num)
    have hv := hc 2 _ cmp (fun _ => v) (by norm_num [vs])
    simp [quad,Fin.sum_univ_two,twoBy] at hv
    linarith only [hv,congrArg (· * (2*x)) vs]
  · exact fun le m S hs y hy => (h m S hs y hy).trans le

end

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
  obtain ⟨x,hl,hu,e⟩ := oddRoot
  have hc := oddCeiling hl hu e
  refine ⟨oddChain,oddPoly,oddEven,⟨x,hl,hu,e,hc⟩,heatBound (9983/10000),?_,
    (entropy_floor oddChain (by norm_num) ((hc _).mpr hu.le)).2.2⟩
  exact lt_of_lt_of_le (by norm_num) (heatEstimate (by norm_num) (by norm_num))

/-- A nonreal pair can coexist with arbitrarily small entropy production
even in strictly positive four-state realizations of exactly the same modes. -/
theorem cheap_example :
    IsChain cheapExample (fun _ => 1 / 4) ∧
    cheapExample.charpoly = fourModes (1 / 2) (1 / 8) (1 / 64) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : Matrix (Fin 4) (Fin 4) ℝ, ∃ q : Fin 4 → ℝ,
      IsChain Q q ∧ (∀ i j, 0 < Q i j) ∧ SameModes cheapExample Q ∧ cost Q q < ε) := by
  exact ⟨cheapChain,cheapPoly, positive_split_converse cheapSplit
    (by intro i j; rw [Subsingleton.elim i j]; simp)⟩

section
open Matrix Real

def nonB : Matrix (Fin 2) (Fin 2) ℝ := !![-6/40,-1/40;1/40,-6/40]

lemma nonReturns (k : ℕ) (hk : 2 ≤ k) : 1 < returns nonsplitExample k := by
  have h : nonB.charpoly = X^2+C (3/10:ℝ)*X+C (37/1600:ℝ) := by
    apply Polynomial.funext
    intro x
    norm_num [eval_charpoly,det_fin_two,nonB,scalar_apply,diagonal_apply]
    ring
  rw [twoModes nonsplitPoly _ h (by omega)]
  have e (l : ℕ) (j : Fin 2) :
      (nonB^l) 0 j ^ 2 + (nonB^l) 1 j ^ 2 = (37/1600:ℝ)^l := by
    induction l with
    | zero => fin_cases j <;> norm_num [Matrix.one_apply]
    | succ l ih =>
      rw [pow_succ' nonB,pow_succ (37/1600:ℝ),Matrix.mul_apply,Matrix.mul_apply,← ih]
      simp only [Fin.sum_univ_two]
      norm_num [nonB]
      ring
  let t : ℝ := 4/25
  have tl : 37/1600 ≤ t^2 := by norm_num [t]
  have tp : 0 < t := by norm_num [t]
  have bound : (37/1600:ℝ)^k ≤ (t^k)^2 := by
    rw [← pow_mul,mul_comm k,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) tl k
  have a : -(t^k) ≤ (nonB^k) 0 0 := by
    nlinarith [e k 0, sq_nonneg ((nonB^k) 1 0),pow_pos tp k]
  have b : -(t^k) ≤ (nonB^k) 1 1 := by
    nlinarith [e k 1, sq_nonneg ((nonB^k) 0 1),pow_pos tp k]
  have lt : 2*t^k < (1/4:ℝ)^k := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add,pow_add,← mul_assoc]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by norm_num [t])
      (pow_le_pow_left₀ tp.le (by norm_num [t]) d) (by norm_num [t]) (by positivity)
  simp only [returns,Matrix.trace,diag_apply,Fin.sum_univ_two]
  linarith only [lt,a,b]

lemma revPoly {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hc : IsChain A p) (hb : ∀ i j, p i*A i j = p j*A j i) :
    ∃ S : Matrix (Fin m) (Fin m) ℝ, S.IsHermitian ∧ S.charpoly = A.charpoly := by
  let B := Matrix.of fun i j => A i j / √(p j)
  let V := diagonal (fun i => √(p i))
  have h (i) := sqrt_pos.mpr (hc.2.2.2.2.1 i)
  have e : B * V = A := by
    ext i j
    simp [B,V,mul_diagonal,(h j).ne']
  refine ⟨V*B,IsHermitian.ext fun i j => ?_,by rw [Matrix.charpoly_mul_comm,e]⟩
  simp only [V,B,diagonal_mul,Matrix.of_apply,star_trivial]
  have hi := h i
  have hj := h j
  field_simp
  nlinarith only [hb i j,congrArg (· * A i j) (sq_sqrt (hc.2.2.2.2.1 i).le),
    congrArg (· * A j i) (sq_sqrt (hc.2.2.2.2.1 j).le)]

/-- The reversible block has only real roots, hence no negative eigenvalues here.
Its root at one already exceeds the first-trace budget. -/
lemma noSplit (M : ℕ) : ¬ SplitsWithin nonsplitExample M := by
  rintro ⟨a,b,_,A,p,D,hc,hb,hn,_,hm⟩
  obtain ⟨S,hs,eq⟩ := revPoly hc hb
  have h := (blocksModes nonsplitExample A D).mp hm
  rw [nonsplitPoly,← eq,hs.charpoly_eq] at h
  have a1 : ∃ i, hs.eigenvalues i = 1 := by
    have ne : Nonempty (Fin a) := by
      by_contra! e
      have d := hc.2.2.2.2.2.1
      simp at d
    have e : eval 1 A.charpoly = 0 := by
      rw [eval_charpoly]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨fun _ => 1,by exact one_ne_zero,?_⟩
      rw [map_one,sub_mulVec,one_mulVec]
      ext i; simp [Matrix.mulVec,dotProduct,hc.2.1]
    rw [← eq,hs.charpoly_eq,eval_prod] at e
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp e
    exact ⟨i,by simp at hi; linarith⟩
  have nn (i) : 0 ≤ hs.eigenvalues i := by
    by_contra! neg
    let x := hs.eigenvalues i
    have xn : x < 0 := neg
    have e := congrArg (eval x) h
    have z : (∏ j, eval x (X - C (RCLike.ofReal (hs.eigenvalues j) : ℝ))) = 0 :=
      Finset.prod_eq_zero (i := i) (Finset.mem_univ _) (by simp [x])
    simp only [eval_mul,eval_prod, z,zero_mul,eval_pow,eval_X] at e
    have t : 0 < x^2+3/10*x+37/1600 := by nlinarith [sq_nonneg (x+3/20)]
    have l : eval x (fourModes (1/4) (3/10) (37/1600)) ≠ 0 := by
      simp only [fourModes,eval_mul,eval_sub,eval_X,eval_one,eval_C,eval_add,eval_pow]
      exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) t.ne'
    exact mul_ne_zero l (pow_ne_zero _ xn.ne) e
  obtain ⟨i,hi⟩ := a1
  have tr : 1 ≤ returns A 1 := by
    rw [returns,pow_one,trace_eq_sum_roots_charpoly_of_splits (eq ▸ hs.splits_charpoly),← eq,
      hs.roots_charpoly_eq_eigenvalues]
    simpa [hi,List.sum_ofFn] using Finset.single_le_sum (f := hs.eigenvalues)
      (fun j _ => nn j) (Finset.mem_univ i)
  have td : 0 ≤ returns D 1 := by
    rw [returns,pow_one]
    exact Finset.sum_nonneg fun i _ => hn i i
  have e : returns nonsplitExample 1 = 19/20 := by
    norm_num [returns,nonsplitExample,Matrix.trace,Fin.sum_univ_four]
  linarith only [tr,td,e,hm 1 le_rfl]

lemma constantNear {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → 1 < returns P k) : NearOne P := by
  intro r hr hc
  have a : Comparison P (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine ⟨⟨?_,?_⟩,fun k hk => ?_⟩
    · intro i j; rw [Subsingleton.elim i j]
    · intro i j; rw [Subsingleton.elim i j]; simp
    · simpa [returns] using (h k hk).le
  have b := hc _ _ a (fun _ => 1) (by simp)
  exact hr.not_ge (by simpa [quad] using b)

lemma stochQuad {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (h : SymNonneg S)
    (hs : ∀ i, ∑ j, S i j = 1) (x : Fin m → ℝ) (hx : ∑ i, x i^2 = 1) : quad S x ≤ 1 := by
  have a : quad S x ≤ ∑ i, ∑ j, (x i^2/2*S i j + x j^2/2*S j i) := by
    unfold quad
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    rw [h.1 j i]
    nlinarith only [mul_nonneg (h.2 i j) (sq_nonneg (x i-x j))]
  simp only [Finset.sum_add_distrib] at a
  rw [Finset.sum_comm (f := fun i j => x j^2/2*S j i)] at a
  norm_num [← Finset.mul_sum,hs,← Finset.sum_div,hx] at a; exact a

/-- The complete graph on N^6 + 1 vertices has uniform off-diagonal transition
probabilities. The same entry bound holds for every positive power. -/
lemma constantPass {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ k : ℕ, 2 ≤ k → 1 < returns P k) (N : ℕ) (hn : 100 ≤ N) : Passes P N := by
  let m := N^6+1
  have mm : m ≤ N^100 := by
    exact Nat.succ_le_of_lt (pow_lt_pow_right₀ (by omega : 1 < N) (by decide : 6 < 100))
  let c : ℝ := 1/(N:ℝ)^6
  have np : 0 < N := by omega
  have cp : 0 ≤ c := by unfold c; positivity
  let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => if i = j then 0 else c
  have sy : SymNonneg S := by
    constructor
    · intro i j; simp [S,eq_comm]
    · intro i j; simp only [S,Matrix.of_apply]; split <;> first | exact le_rfl | exact cp
  have row (i) : ∑ j, S i j = 1 := by
    have e (j) : S i j = c - if j = i then c else 0 := by
      by_cases hij : i = j <;> simp [S,hij,Ne.symm]
    simp only [e,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,nsmul_eq_mul]
    simp only [c,m,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
    field_simp
    ring
  refine ⟨m,Nat.succ_pos _,mm,S,sy,by simp [S],stochQuad sy row,?_,?_⟩
  · let v := √(1/(m:ℝ))
    have mp : 0 < (m:ℝ) := by unfold m; positivity
    have vv : (m:ℝ)*v^2 = 1 := by rw [show v^2 = _ from sq_sqrt (by positivity : 0 ≤ 1/(m:ℝ))]; field_simp
    refine ⟨fun _ => v,by simpa using vv,?_⟩
    simp [quad,← Finset.sum_mul,← Finset.mul_sum,row,← pow_two,vv]
  · intro k hk _
    have a (i j) : (S^k) i j ≤ c := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ,Matrix.mul_apply]
      have ht := stochPow (T := S) ⟨sy.2,row⟩ l
      calc
        _ ≤ ∑ u, (S^l) i u*c := Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (by simp only [S,Matrix.of_apply]; split <;> first | exact cp | exact le_rfl) (ht.1 i u)
        _ = _ := by rw [← Finset.sum_mul,ht.2,one_mul]
    refine ⟨?_,fun e => by linarith [h k hk]⟩
    calc
      _ ≤ ∑ _ : Fin m, c := Finset.sum_le_sum fun i _ => a i i
      _ = 1+c := by simp [m,c,add_mul]; field_simp
      _ ≤ _ := add_le_add_left (h k hk).le _

end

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
  refine ⟨nonsplitChain,nonsplitPoly,nonReturns,constantNear nonReturns,
    constantPass nonReturns,noSplit,?_⟩
  intro M
  by_contra! h
  apply noSplit M
  apply bounded_size_split nonsplitChain
  intro ε he
  obtain ⟨m,hm,Q,q,hQ,hP,hle⟩ := h ε he
  exact ⟨m,hm,Q,q,hQ,hP,hle⟩

end LastingHeat
