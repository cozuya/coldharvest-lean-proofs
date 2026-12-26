module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Green's Problem 56

The digit example rules out a uniform exponent across primes for the inverse theorem
for the Gowers U³ norm. See `Green56.green_56_claim` for the exact values.
-/

@[expose] public section

namespace Green56

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-- `𝔽 p n` is the vector space `(Z/pZ)^n`. When `p` is prime, this is $\mathbb{F}_p^n$. -/
abbrev 𝔽 (p n : ℕ) := Fin n → ZMod p

/--
The multiplicative derivative $\Delta_h f(x) = f(x) \overline{f(x+h)}$.
-/
noncomputable def multiplicativeDerivative {G : Type*} [AddGroup G] (h : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f x * star (f (x + h))

/--
`iterDeriv k h f` is the iterated multiplicative derivative
$\Delta_{h_1} \Delta_{h_2} \cdots \Delta_{h_k} f$ of $f : G \to \mathbb{C}$, where
$\Delta_h f(x) = f(x) \overline{f(x + h)}$ (`multiplicativeDerivative`) and `h : Fin k → G`.
The derivatives commute, so the order of the steps is immaterial.
-/
noncomputable def iterDeriv {G : Type*} [AddCommGroup G] :
    (k : ℕ) → (Fin k → G) → (G → ℂ) → (G → ℂ)
  | 0, _, f => f
  | k + 1, h, f => multiplicativeDerivative (h 0) (iterDeriv k (Fin.tail h) f)

/--
`gowersNormPow k f` is $\lVert f \rVert_{U^k}^{2^k}$ for $f : G \to \mathbb{C}$ on a finite
abelian group $G$, namely
$\mathbb{E}_{x, h_1, \dots, h_k \in G} \Delta_{h_1} \cdots \Delta_{h_k} f(x)$
(the real part of this average, which is a non-negative real number). We work with the
$2^k$-th power so that no roots are needed: $\lVert f \rVert_{U^k} \ge \delta$ for
$\delta \ge 0$ is the same as `δ ^ 2 ^ k ≤ gowersNormPow k f`.
-/
noncomputable def gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℂ) :
    ℝ :=
  (((Fintype.card G : ℂ) ^ (k + 1))⁻¹ * ∑ x : G, ∑ h : Fin k → G, iterDeriv k h f x).re

/--
`phaseCorrelation p n f ψ` is $\left|\mathbb{E}_{x \in \mathbb{F}_p^n} f(x) e(-\psi(x)/p)\right|$
for a polynomial $\psi \in \mathbb{F}_p[x_1, \dots, x_n]$ evaluated at $x$, where
$e(t/p) = \exp(2 \pi i t / p)$ (`ZMod.stdAddChar`).
-/
noncomputable def phaseCorrelation (p n : ℕ) [Fact p.Prime] (f : 𝔽 p n → ℂ)
    (ψ : MvPolynomial (Fin n) (ZMod p)) : ℝ :=
  ‖(1 / (p ^ n : ℂ)) * ∑ x : 𝔽 p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

/-!
## The full digit box

The cube computation uses four character sums to count lifts to the digit graph.
For correlation, the inner quadratic sums have constant magnitude on an affine
set. Slicing that set by coordinates gives the bound on its intersection with
the box. Finally we let the dimension grow at a fixed prime.
-/

open Finset
noncomputable section

variable {p m L d : ℕ} [Fact p.Prime]

/-- The example of run 254: on `(x, y)`, the character of `y` whose frequency is the upper base-`L` digit of `x`,
with `L = ⌊√p⌋`, on the `x` whose coordinates are all below `L ^ 2`; zero elsewhere. -/
noncomputable def digitFun (p m : ℕ) [Fact p.Prime] (x : 𝔽 p (m + m)) : ℂ :=
  if ∀ i : Fin m, (x (Fin.castAdd m i)).val < p.sqrt ^ 2 then
    ZMod.stdAddChar (∑ i : Fin m,
      (((x (Fin.castAdd m i)).val / p.sqrt : ℕ) : ZMod p) * x (Fin.natAdd m i))
  else 0

section Polynomial
open MvPolynomial
variable {n : ℕ}

def cross (P : MvPolynomial (Fin n) (ZMod p)) (x y : 𝔽 p n) :=
  eval (x+y) P - eval x P - eval y P + eval 0 P

lemma degree_induct {k : ℕ} (R : MvPolynomial (Fin n) (ZMod p) → Prop)
    (hc : ∀ a, R (C a)) (ha : ∀ f g, R f → R g → R (f+g))
    (hm : ∀ f i, f.totalDegree ≤ k → R (f * X i))
    (P : MvPolynomial (Fin n) (ZMod p)) (hp : P.totalDegree ≤ k+1) : R P := by
  induction P using induction_on'' with
  | C a => exact hc _
  | monomial_add a b f h hb hf hg =>
    apply ha
    · apply hg
      apply le_trans (totalDegree_le_of_support_subset _) hp
      apply Subset.trans _ (support_sdiff_support_subset_support_add _ _)
      simp [support_monomial, hb, show a ∉ f.support from h]
    · apply hf
      rw [add_comm] at hp
      apply le_trans (totalDegree_le_of_support_subset _) hp
      apply Subset.trans _ (support_sdiff_support_subset_support_add _ _)
      intro i hi
      refine mem_sdiff.mpr ⟨hi, ?_⟩
      simpa [support_monomial, hb] using (show i ≠ a by rintro rfl; exact h hi)
  | mul_X f i _ =>
    by_cases hf : f = 0
    · simpa [hf] using hc 0
    rw [totalDegree_mul_of_isDomain hf (X_ne_zero _), totalDegree_X] at hp
    exact hm _ _ (by omega)

lemma affine (P : MvPolynomial (Fin n) (ZMod p)) (hp : P.totalDegree ≤ 1)
    (x y : 𝔽 p n) : eval (x+y) P = eval x P + eval y P - eval 0 P := by
  refine degree_induct (k := 0) (fun Q => eval (x+y) Q = eval x Q + eval y Q - eval 0 Q)
    ?_ ?_ ?_ P hp
  · intro a; simp
  · intro f g hf hg; simp only [map_add, hf, hg]; ring
  · intro f i h
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)]
    simp [mul_add]

lemma cross_add (P : MvPolynomial (Fin n) (ZMod p)) (hp : P.totalDegree ≤ 2)
    (x y z : 𝔽 p n) : cross P (x+y) z = cross P x z + cross P y z := by
  refine degree_induct (k := 1) (fun Q => cross Q (x+y) z = cross Q x z + cross Q y z)
    ?_ ?_ ?_ P hp
  · intro a; simp [cross]
  · intro f g hf hg
    unfold cross at *
    simp only [map_add]
    linear_combination hf + hg
  · intro f i h
    simp only [cross, map_mul, eval_X, Pi.zero_apply, Pi.add_apply, affine f h]
    ring

end Polynomial

/-! Digit coordinates and the split into two blocks. -/
def high (L : ℕ) (x : 𝔽 p m) : 𝔽 p m := fun i => ((x i).val / L : ℕ)
def small (d : ℕ) (x : 𝔽 p m) := ∀ i, (x i).val < d

lemma decode (hp : L*L ≤ p) {u v : 𝔽 p m} (hu : small L u) (hv : small L v) :
    high L (u + L • v) = v := by
  funext i
  have a := hu i
  have b := hv i
  have h : (u i).val + L * (v i).val < p := by
    nlinarith [Nat.mul_le_mul_left L b]
  have e : (u + L • v) i = (↑((u i).val + L * (v i).val) : ZMod p) := by
    simp [nsmul_eq_mul]
  simp only [high, e, ZMod.val_natCast_of_lt h, Nat.add_mul_div_left _ _ (by omega : 0 < L),
    Nat.div_eq_of_lt a, zero_add, ZMod.natCast_zmod_val]

def joinV (x y : 𝔽 p m) : 𝔽 p (m+m) := Fin.append x y
def leftV (x : 𝔽 p (m+m)) : 𝔽 p m := fun i => x (Fin.castAdd m i)
def rightV (x : 𝔽 p (m+m)) : 𝔽 p m := fun i => x (Fin.natAdd m i)

lemma join_add (x y z w : 𝔽 p m) : joinV (x+y) (z+w) = joinV x z + joinV y w := by
  funext i
  induction i using Fin.addCases <;> simp only [joinV, Pi.add_apply, Fin.append_left, Fin.append_right]

lemma join_zero : joinV (0 : 𝔽 p m) 0 = 0 := by
  have t := join_add (0 : 𝔽 p m) 0 0 0
  simpa using t.symm

lemma sum_split {A : Type} [AddCommMonoid A] (f : 𝔽 p (m+m) → A) :
    ∑ x, f x = ∑ x : 𝔽 p m, ∑ y : 𝔽 p m, f (joinV x y) := by
  rw [← (Fin.appendEquiv m m).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fact p.Prime] in
lemma left_join (x y : 𝔽 p m) : leftV (joinV x y) = x := by
  funext i; exact Fin.append_left x y i

omit [Fact p.Prime] in
lemma right_join (x y : 𝔽 p m) : rightV (joinV x y) = y := by
  funext i; exact Fin.append_right x y i

section Frequencies
variable (P : MvPolynomial (Fin (m+m)) (ZMod p)) (hp : P.totalDegree ≤ 2)

def mix (x y : 𝔽 p m) := cross P (joinV x 0) (joinV 0 y)
include hp in
lemma mix_add (x z y : 𝔽 p m) : mix P (x+z) y = mix P x y + mix P z y := by
  unfold mix
  rw [← cross_add P hp, ← join_add, add_zero]

end Frequencies

lemma sizeV (p m : ℕ) [Fact p.Prime] : Fintype.card (𝔽 p m) = p ^ m := by
  simp [𝔽, ZMod.card]

/-! Scalar cube counts by successive intersections. -/
def interval (n : ℕ) (x : ZMod p) : ℂ := if x.val < n then 1 else 0

lemma sum_initial {n : ℕ} (h : n ≤ p) (f : ℕ → ℂ) :
    (∑ x : ZMod p, if x.val < n then f x.val else 0) = ∑ i ∈ range n, f i := by
  rw [← sum_filter]
  apply sum_bij (fun x _ => x.val)
  · intro x hx; exact mem_range.mpr (mem_filter.mp hx).2
  · intro x _ y _ e; simpa using congrArg (Nat.cast : ℕ → ZMod p) e
  · intro i hi
    have a := mem_range.mp hi
    have b := ZMod.val_natCast_of_lt (a.trans_le h)
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, b.trans_lt a⟩, b⟩
  · intros; rfl

def cubes {G : Type} [AddCommGroup G] [Fintype G] : ℕ → (G → ℂ) → ℂ
  | 0, f => ∑ x, f x
  | k+1, f => ∑ h, cubes k (fun x => f x * f (x+h))

lemma cubes_shift {G : Type} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℂ) (a : G) :
    cubes k (fun x => f (x+a)) = cubes k f := by
  induction k generalizing f with
  | zero => exact Equiv.sum_comp (Equiv.addRight a) f
  | succ k ih =>
    rw [cubes, cubes]
    apply sum_congr rfl
    intro h _
    simpa only [add_right_comm _ a h] using ih (fun x => f x * f (x+h))

def countI (p : ℕ) [Fact p.Prime] (k n : ℕ) := cubes k (interval n : ZMod p → ℂ)

lemma count_zero (k : ℕ) : countI p k 0 = 0 := by
  induction k with
  | zero => simp [countI, cubes, interval]
  | succ k ih =>
    unfold countI at *
    simp only [cubes]
    apply sum_eq_zero
    intro h _
    rw [← ih]; congr 1
    funext x
    simp [interval]

-- For step h the two lengths are n - val h and n - val (-h), truncated at zero.
-- Only h = 0 contributes twice, so subtract one copy of the full interval.
lemma count_rec (k n : ℕ) (hn : 2*n ≤ p) :
    countI p (k+1) n = 2 * (∑ i ∈ range (n+1), countI p k i) - countI p k n := by
  let F := fun h : ZMod p => cubes k (fun x => interval n x * interval n (x+h))
  let A := fun h : ZMod p => countI p k (n-h.val)
  have pos (h : ZMod p) (hh : h.val < n) : F h = A h := by
    unfold F A countI
    congr 1
    funext x
    by_cases hx : x.val < n
    · rw [interval, interval, interval, ZMod.val_add_of_lt (by omega), ite_eq_left hx, one_mul]
      split <;> split <;> first | rfl | omega
    · simp [interval, hx, show ¬x.val < n-h.val by omega]
  have big (h : ZMod p) (hh : n ≤ h.val) : A h = 0 := by
    simp [A, Nat.sub_eq_zero_of_le hh, count_zero]
  have eq (h : ZMod p) : F h = A h + A (-h) - if h = 0 then countI p k n else 0 := by
    by_cases e : h = 0
    · subst h
      have b : F 0 = countI p k n := by
        unfold F countI
        congr 1
        funext x
        simp [interval]
      simp [b, A]
    rw [ite_eq_right e, sub_zero]
    let : NeZero h := ⟨e⟩
    have v := ZMod.val_neg_of_ne_zero h
    by_cases u : h.val < n
    · rw [pos h u, big (-h) (by omega), add_zero]
    rw [big h (by omega), zero_add]
    by_cases w : (-h).val < n
    · rw [← pos _ w]
      unfold F
      rw [← cubes_shift k (fun x => interval n x * interval n (x+-h)) h]
      simp [mul_comm]
    rw [big _ (by omega), ← count_zero (p := p) k]
    unfold F countI
    congr 1
    funext x
    by_cases hx : x.val < n
    · simp [interval, ZMod.val_add_of_lt (show x.val + h.val < p by omega),
        show ¬ x.val + h.val < n by omega]
    · simp [interval, hx]
  have sa : ∑ h, A h = ∑ i ∈ range (n+1), countI p k i := by
    rw [← sum_range_reflect, ← sum_initial (p := p) (show n+1 ≤ p by
      have := (Fact.out : p.Prime).pos; omega)]
    apply sum_congr rfl
    intro h _
    split
    · simp [A]
    · exact big h (by omega)
  change ∑ h, F h = _
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, show ∑ x, A (-x) = ∑ x, A x from Equiv.sum_comp (Equiv.neg _) A, sa]
  simp [two_mul]

lemma count_succ (k n : ℕ) (hn : 2*(n+1) ≤ p) :
    countI p (k+1) (n+1) = countI p (k+1) n + countI p k n + countI p k (n+1) := by
  rw [count_rec k (n+1) hn, count_rec k n (by omega), sum_range_succ]
  ring

lemma count_base (n : ℕ) (hn : n ≤ p) : countI p 0 n = n := by
  unfold countI
  rw [cubes]
  simpa [interval] using sum_initial hn (fun _ => 1)

lemma count_scalar (n : ℕ) (hn : 2*n ≤ p) :
    countI p 1 n = (n:ℂ)^2 ∧
    countI p 2 n = (n:ℂ)*(2*(n:ℂ)^2+1)/3 ∧
    countI p 3 n = (n:ℂ)^2*((n:ℂ)^2+2)/3 := by
  induction n with
  | zero => simp [count_zero]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    rw [count_succ 2 _ hn, count_succ 1 _ hn, count_succ 0 _ hn, a,b,c,
      count_base n (by omega), count_base (n+1) (by omega)]
    push_cast
    exact ⟨by ring, by ring, by ring⟩

lemma cubes_pi (k : ℕ) (f : Fin m → ZMod p → ℂ) :
    cubes k (fun x : 𝔽 p m => ∏ i, f i (x i)) = ∏ i, cubes k (f i) := by
  induction k generalizing f with
  | zero => simp only [cubes, Fintype.prod_sum]
  | succ k ih =>
    simp only [cubes]
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro h _
    simpa only [prod_mul_distrib, Pi.add_apply] using
      ih (fun i x => f i x * f i (x + h i))

def ind (n : ℕ) (x : 𝔽 p m) : ℂ := ∏ i, interval n (x i)

omit [Fact p.Prime] in
lemma ind_value (n : ℕ) (x : 𝔽 p m) [Decidable (small n x)] :
    ind n x = if small n x then 1 else 0 := by
  split
  · next h => exact prod_eq_one (fun i _ => ite_eq_left (h i))
  · next h =>
    unfold small at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [interval, hi])

lemma sum_ind (hn : L ≤ p) : ∑ x : 𝔽 p m, ind L x = (L:ℂ)^m := by
  have h := count_base L hn
  unfold countI at h
  simpa only [← cubes.eq_1, ind, h, prod_const, card_univ,
    Fintype.card_fin] using cubes_pi (m := m) 0 (fun _ => (interval L : ZMod p → ℂ))

lemma ind_cubes (hn : 2*L ≤ p) :
    cubes 3 (ind L : 𝔽 p m → ℂ) = ((L:ℂ)^2*((L:ℂ)^2+2)/3)^m := by
  have h := (count_scalar L hn).2.2
  unfold countI at h
  simpa only [h,prod_const,card_univ,Fintype.card_fin] using!
    cubes_pi (m := m) 3 (fun _ => (interval L : ZMod p → ℂ))

lemma sum_linear (f : 𝔽 p m → ZMod p) (hf : ∀ y z, f (y+z) = f y + f z)
    [Decidable (∀ z, f z = 0)] :
    ∑ y, ZMod.stdAddChar (f y) = if ∀ z, f z = 0 then (p:ℂ)^m else 0 := by
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨z,hz⟩ := not_forall.mp h
    have e : ZMod.stdAddChar (f z) * ∑ y, ZMod.stdAddChar (f y) =
        ∑ y, ZMod.stdAddChar (f y) := by
      rw [mul_sum]
      simpa only [Equiv.coe_addLeft, hf, AddChar.map_add_eq_mul] using
        Equiv.sum_comp (Equiv.addLeft z) (fun y => ZMod.stdAddChar (f y))
    by_contra ne
    apply hz
    exact ZMod.injective_stdAddChar ((mul_right_cancel₀ ne (e.trans (one_mul _).symm)).trans
      (AddChar.map_zero_eq_one _).symm)

lemma char_sum (u : 𝔽 p m) :
    ∑ y, ZMod.stdAddChar (u ⬝ᵥ y) = if u = 0 then (p:ℂ)^m else 0 := by
  rw [sum_linear (fun y => u ⬝ᵥ y) (dotProduct_add u)]
  have h : (∀ y, u ⬝ᵥ y = 0) ↔ u = 0 := by
    simpa only [zero_dotProduct] using (dotProduct_eq_iff (v := u) (w := 0))
  simp only [h]

def graph (L : ℕ) (x v : 𝔽 p m) := ind L (x - L • v) * ind L v

omit [Fact p.Prime] in
lemma val_le_cast (a p : ℕ) : (a : ZMod p).val ≤ a := by
  rw [ZMod.val_natCast]; exact Nat.mod_le _ _

lemma graph_eq (hl : L*L ≤ p) (hp : 0 < L) (x v : 𝔽 p m) :
    graph L x v = if high L x = v then ind (L^2) x else 0 := by
  classical
  have forward (a : small L (x-L • v)) (b : small L v) :
      high L x = v ∧ small (L^2) x := by
    have e := decode hl a b
    rw [sub_add_cancel] at e
    refine ⟨e, fun i => ?_⟩
    have le := ZMod.val_add_le ((x-L • v) i) ((L • v) i)
    rw [← Pi.add_apply, sub_add_cancel] at le
    have t : ((L • v) i).val ≤ L * (v i).val := by
      simpa [nsmul_eq_mul] using (val_le_cast (L * (v i).val) p)
    nlinarith [a i, Nat.mul_le_mul_left L (b i)]
  unfold graph
  rw [ind_value, ind_value, ind_value]
  by_cases h : small L (x-L • v) ∧ small L v
  · obtain ⟨a,b⟩ := forward h.1 h.2
    rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left a, ite_eq_left b, one_mul]
  have e : ¬ (high L x = v ∧ small (L^2) x) := by
    rintro ⟨rfl,hx⟩
    apply h
    constructor
    · intro i
      have a : (x - L • high L x) i = ((x i).val % L : ℕ) := by
        have t := congrArg (Nat.cast : ℕ → ZMod p) (Nat.mod_add_div (x i).val L)
        push_cast at t
        rw [ZMod.natCast_zmod_val] at t
        rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul]
        exact sub_eq_of_eq_add t.symm
      rw [a]
      exact lt_of_le_of_lt (val_le_cast _ _) (Nat.mod_lt _ hp)
    · intro i
      exact lt_of_le_of_lt (val_le_cast _ _)
        ((Nat.div_lt_iff_lt_mul hp).mpr (by simpa [sq] using hx i))
  split_ifs <;> simp_all

lemma digit_join (x y : 𝔽 p m) :
    digitFun p m (joinV x y) =
    ind (p.sqrt^2) x * ZMod.stdAddChar (high p.sqrt x ⬝ᵥ y) := by
  classical
  simp only [digitFun, joinV, high, dotProduct, Fin.append_left, Fin.append_right]
  rw [ind_value]
  by_cases h : small (p.sqrt^2) x
  · rw [ite_eq_left h]; unfold small at h; rw [ite_eq_left h,one_mul]
  · rw [ite_eq_right h]; unfold small at h; rw [ite_eq_right h,zero_mul]

lemma digit_bound (x : 𝔽 p (m+m)) : ‖digitFun p m x‖ ≤ 1 := by
  unfold digitFun
  split <;> simp [AddChar.norm_apply]

/-! Reindexing the four parameters of an ordered cube. -/
section Four
variable {G : Type} [AddCommGroup G] [Fintype G]

def four {A : Type} [Fintype A] (f : A → A → A → A → ℂ) :=
  ∑ x, ∑ a, ∑ b, ∑ c, f x a b c

omit [AddCommGroup G] in
lemma four_comm (f : G → G → G → G → G → G → G → G → ℂ) :
    (four fun x a b c => four (f x a b c)) =
    four fun y u v w => four fun x a b c => f x a b c y u v w := by
  let g := fun (s t : G × G × G × G) =>
    f s.1 s.2.1 s.2.2.1 s.2.2.2 t.1 t.2.1 t.2.2.1 t.2.2.2
  simpa only [g,four,Fintype.sum_prod_type] using
    (sum_comm (s := univ) (t := univ) (f := g))

lemma four_shift (f : G → G → G → G → ℂ) (x a b c : G) :
    (four fun y u v w => f (y-x) (u-a) (v-b) (w-c)) = four f := by
  unfold four
  refine Fintype.sum_equiv (Equiv.addRight (-x)) _ _ fun y => ?_
  refine Fintype.sum_equiv (Equiv.addRight (-a)) _ _ fun u => ?_
  refine Fintype.sum_equiv (Equiv.addRight (-b)) _ _ fun v => ?_
  refine Fintype.sum_equiv (Equiv.addRight (-c)) _ _ fun w => ?_
  simp only [sub_eq_add_neg,Equiv.coe_addRight]

def eight (f : G → ℂ) (x a b c : G) :=
  (f x * f (x+c) * (f (x+b) * f (x+b+c))) *
  (f (x+a) * f (x+a+c) * (f (x+a+b) * f (x+a+b+c)))

lemma four_eight (f : G → ℂ) : four (eight f) = cubes 3 f := by
  let e : G × G × G × G ≃ G × G × G × G :=
    ⟨fun t => (t.2.2.2,t.2.2.1,t.2.1,t.1), fun t => (t.2.2.2,t.2.2.1,t.2.1,t.1),
      fun _ => rfl, fun _ => rfl⟩
  simpa only [e,Equiv.coe_fn_mk,Fintype.sum_prod_type,four,cubes,eight] using
    (Equiv.sum_comp e (fun t => eight f t.1 t.2.1 t.2.2.1 t.2.2.2)).symm

def deriv3 (f : G → ℂ) (x a b c : G) :=
  multiplicativeDerivative a (multiplicativeDerivative b (multiplicativeDerivative c f)) x

lemma four_deriv (f : G → ℂ) :
    (∑ x, ∑ h : Fin 3 → G, iterDeriv 3 h f x) = four (deriv3 f) := by
  unfold four
  apply sum_congr rfl
  intro x _
  let e : (G × G × G) ≃ (Fin 3 → G) :=
    { toFun := fun t => ![t.1,t.2.1,t.2.2]
      invFun := fun h => (h 0,h 1,h 2)
      left_inv := fun _ => rfl
      right_inv := by intro h; funext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e (fun h => iterDeriv 3 h f x), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

end Four

lemma four_split (f : 𝔽 p (m+m) → 𝔽 p (m+m) → 𝔽 p (m+m) → 𝔽 p (m+m) → ℂ) :
    four f = four fun x a b c => four fun y u v w =>
      f (joinV x y) (joinV a u) (joinV b v) (joinV c w) := by
  unfold four
  simp_rw [sum_split (m := m)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs => enter [2,y]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  conv_lhs => enter [2,y,2,u]; rw [sum_comm]
  conv_lhs => enter [2,y]; rw [sum_comm]
  rw [sum_comm]

def graphCube (L : ℕ) (x a b c y u v w : 𝔽 p m) :=
  (graph L x y * graph L (x+c) (y+w) * (graph L (x+b) (y+v) * graph L (x+b+c) (y+v+w))) *
  (graph L (x+a) (y+u) * graph L (x+a+c) (y+u+w) *
    (graph L (x+a+b) (y+u+v) * graph L (x+a+b+c) (y+u+v+w)))

lemma four_congr {G : Type} [Fintype G] {f g : G → G → G → G → ℂ}
    (h : ∀ x a b c, f x a b c = g x a b c) : four f = four g := by
  rw [show f = g by funext x a b c; exact h x a b c]

/-- For fixed upper digits, translate each of the four parameters by its
upper-digit contribution. The two resulting cube counts are independent. -/
lemma graph_total (L : ℕ) :
    (four fun x a b c : 𝔽 p m => four (graphCube L x a b c)) =
      (cubes 3 (ind L : 𝔽 p m → ℂ))^2 := by
  rw [four_comm, sq, ← four_eight, sum_mul_four]
  apply four_congr
  intro y u v w
  rw [← four_shift (eight (ind L)) (L • y) (L • u) (L • v) (L • w)]
  simp only [four, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [graphCube, graph, eight,smul_add,← add_sub_add_comm]
  ring
where
  sum_mul_four {G : Type} [Fintype G] (f : G → G → G → G → ℂ) (z : ℂ) :
      four f * z = four fun x a b c => f x a b c * z := by simp only [four, sum_mul]

def gate (x y : 𝔽 p m) : ℂ := if x = y then 1 else 0

/-- The first four frequencies force the base and increments. The remaining
four values agree precisely when all four character coefficients vanish. -/
lemma lifted (t a b c d e f g : 𝔽 p m) :
    (four fun y u v w =>
      (gate t y * gate c (y+w) * (gate b (y+v) * gate f (y+v+w))) *
      (gate a (y+u) * gate e (y+u+w) * (gate d (y+u+v) * gate g (y+u+v+w)))) =
    gate (t-a-b-c+d+e+f-g) 0 * gate (-a+d+e-g) 0 *
      gate (-b+d+f-g) 0 * gate (-c+e+f-g) 0 := by
  unfold four
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · rw [sum_eq_single_of_mem (a-t) (mem_univ _)]
    · rw [sum_eq_single_of_mem (b-t) (mem_univ _)]
      · rw [sum_eq_single_of_mem (c-t) (mem_univ _)]
        · simp only [gate, add_sub_cancel, ite_true, one_mul, mul_one]
          have eq : (f = b+(c-t) ∧ e = a+(c-t) ∧ d = a+(b-t) ∧ g = a+(b-t)+(c-t)) ↔
              (t-a-b-c+d+e+f-g = 0 ∧ -a+d+e-g = 0 ∧ -b+d+f-g = 0 ∧ -c+e+f-g = 0) := by
            constructor
            · rintro ⟨rfl,rfl,rfl,rfl⟩; exact ⟨by abel,by abel,by abel,by abel⟩
            · rintro ⟨h,i,j,k⟩
              exact ⟨by linear_combination (norm := abel) h - i,
                by linear_combination (norm := abel) h - j,
                by linear_combination (norm := abel) h - k,
                by linear_combination (norm := abel) h+h-i-j-k⟩
          simp only [ite_mul, zero_mul, one_mul, ← ite_and]
          simp only [and_assoc, eq]
        · intro w _ hw
          simp [gate, show c ≠ t+w by intro q; apply hw; rw [q]; abel]
      · intro v _ hv
        simp [gate, show b ≠ t+v by intro q; apply hv; rw [q]; abel]
    · intro u _ hu
      simp [gate, show a ≠ t+u by intro q; apply hu; rw [q]; abel]
  · intro y _ hy
    simp [gate, Ne.symm hy]

lemma gate_sum (t : 𝔽 p m) :
    ∑ y, ZMod.stdAddChar (t ⬝ᵥ y) = (p:ℂ)^m * gate t 0 := by
  rw [char_sum]
  simp [gate, mul_ite]

lemma four_char (t a b c : 𝔽 p m) :
    (four fun y u v w => ZMod.stdAddChar (t ⬝ᵥ y + a ⬝ᵥ u + b ⬝ᵥ v + c ⬝ᵥ w)) =
    ((p:ℂ)^m)^4 * (gate t 0 * gate a 0 * gate b 0 * gate c 0) := by
  simp only [four, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, gate_sum]
  ring

omit [Fact p.Prime] in
lemma ind_star (n : ℕ) (x : 𝔽 p m) : star (ind n x) = ind n x := by
  classical
  rw [ind_value]
  split <;> simp

lemma graph_gate (hl : L*L ≤ p) (hp : 0 < L) (x v : 𝔽 p m) :
    graph L x v = ind (L^2) x * gate (high L x) v := by
  rw [graph_eq hl hp]
  simp [gate,mul_ite]

lemma factor_eight (a b c d e f g h i j k l r s t u : ℂ) :
    (a*i*(b*j)*(c*k*(d*l))) * (e*r*(f*s)*(g*t*(h*u))) =
    (a*b*(c*d)*(e*f*(g*h))) * (i*j*(k*l)*(r*s*(t*u))) := by ring

lemma cube_phase (x a b c y u v w : 𝔽 p m) :
    deriv3 (digitFun p m) (joinV x y) (joinV a u) (joinV b v) (joinV c w) =
    let H := high p.sqrt (p := p) (m := m)
    let t := H x
    let r := H (x+a)
    let s := H (x+b)
    let q := H (x+c)
    let d := H (x+a+b)
    let e := H (x+a+c)
    let f := H (x+b+c)
    let g := H (x+a+b+c)
    eight (ind (p.sqrt^2)) x a b c *
      ZMod.stdAddChar ((t-r-s-q+d+e+f-g) ⬝ᵥ y + (-r+d+e-g) ⬝ᵥ u +
        (-s+d+f-g) ⬝ᵥ v + (-q+e+f-g) ⬝ᵥ w) := by
  simp only [deriv3, multiplicativeDerivative, ← join_add, digit_join, star_mul',
    star_star, ind_star, eight]
  simp only [Complex.star_def, ← AddChar.map_neg_eq_conj]
  rw [factor_eight]
  simp only [← AddChar.map_add_eq_mul, add_dotProduct, sub_dotProduct, neg_dotProduct,
    dotProduct_add]
  congr 2
  ring

lemma four_mul {A : Type} [Fintype A] (z : ℂ) (f : A → A → A → A → ℂ) :
    (four fun x a b c => z * f x a b c) = z * four f := by simp only [four,mul_sum]

lemma cube_inner (hp : 0 < p.sqrt) (x a b c : 𝔽 p m) :
    (four fun y u v w =>
      deriv3 (digitFun p m) (joinV x y) (joinV a u) (joinV b v) (joinV c w)) =
      ((p:ℂ)^m)^4 * four (graphCube p.sqrt x a b c) := by
  rw [show graphCube p.sqrt x a b c = fun y u v w => graphCube p.sqrt x a b c y u v w from rfl]
  simp only [cube_phase, four_mul, four_char, graphCube, graph_gate (Nat.sqrt_le p) hp]
  conv_rhs => enter [2,1, y, u, v, w]; rw [factor_eight]
  rw [four_mul, lifted]
  unfold eight
  ring

lemma exact_cubes (h : 5 ≤ p) :
    gowersNormPow 3 (digitFun p m) =
      ((p.sqrt : ℝ)^2 * ((p.sqrt : ℝ)^2+2)/(3*(p:ℝ)^2))^(2*m) := by
  have hl : 2 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hb : 2*p.sqrt ≤ p := by nlinarith [Nat.sqrt_le p]
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold gowersNormPow
  rw [four_deriv, four_split]
  simp_rw [cube_inner (by omega : 0 < p.sqrt)]
  rw [four_mul, graph_total, ind_cubes hb, sizeV]
  refine (congrArg Complex.re ?_).trans (Complex.ofReal_re _)
  push_cast
  rw [pow_add]
  conv_rhs => rw [← div_div, div_pow, Nat.mul_comm 2 m, pow_mul, pow_mul,
    ← pow_mul (p:ℂ), Nat.mul_comm 2 m, pow_mul (p:ℂ)]
  field_simp

/-! A coordinate bound for an affine set. Choose the largest slice of the
restricted set. Its ambient slice has p disjoint translates in the affine set. -/
lemma affine_box {n : ℕ} (S T : Finset (𝔽 p n)) (hs : S.Nonempty)
    (ha : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + (y-z) ∈ S)
    (ht : T ⊆ S) (hb : ∀ x ∈ T, small L x) :
    ∃ d : ℕ, p^d ≤ S.card ∧ T.card ≤ L^d := by
  induction T using Finset.strongInductionOn generalizing S with
  | _ T ih =>
    by_cases h : T.card ≤ 1
    · exact ⟨0,by simpa using card_pos.mpr hs, by simpa⟩
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (by omega : 1 < T.card)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    let F := fun z : 𝔽 p n => (z i).val
    let slice := fun t => T.filter (fun z => F z = t)
    obtain ⟨t,ht',hmax⟩ := exists_max_image (T.image F) (fun t => (slice t).card)
      (Nonempty.image ⟨x,hx⟩ F)
    have less : slice t ⊂ T := by
      refine ⟨filter_subset _ _, fun k => hi ?_⟩
      have e : (x i).val = (y i).val :=
        (show F x = t from (mem_filter.mp (k hx)).2).trans (mem_filter.mp (k hy)).2.symm
      simpa using congrArg (Nat.cast : ℕ → ZMod p) e
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ht'
    let R := S.filter (fun z => z i = a i)
    have sub : slice (F a) ⊆ R := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨ht hz, ?_⟩
      simpa [F] using congrArg (Nat.cast : ℕ → ZMod p) e
    have ar : ∀ u ∈ R, ∀ v ∈ R, ∀ w ∈ R, u + (v-w) ∈ R := by
      intro u hu v hv w hw
      simp only [R, mem_filter] at *
      exact ⟨ha u hu.1 v hv.1 w hw.1, by simp [hu.2,hv.2,hw.2]⟩
    obtain ⟨d,hd,he⟩ := ih _ less R ⟨a,mem_filter.mpr ⟨ht ha',rfl⟩⟩ ar sub
      (fun z hz => hb z (less.1 hz))
    refine ⟨d+1,?_,?_⟩
    · rw [pow_succ]
      refine (Nat.mul_le_mul_right p hd).trans ?_
      conv_lhs => rhs; rw [← ZMod.card p, ← card_univ]
      rw [← card_product]
      apply card_le_card_of_injOn (fun q => q.1 + q.2 • (x-y))
      · rintro ⟨z,r⟩ hz
        have hz' := (mem_filter.mp (mem_product.mp hz).1).1
        change z + r • (x-y) ∈ S
        have step (k : ℕ) : z + k • (x-y) ∈ S := by
          induction k with
          | zero => simpa using hz'
          | succ k hk =>
            rw [succ_nsmul, ← add_assoc]
            exact ha _ hk _ (ht hx) _ (ht hy)
        have hh := step r.val
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] at hh
        exact hh
      · rintro ⟨u,r⟩ hu ⟨v,s⟩ hv (e : u+r • (x-y) = v+s • (x-y))
        have hu' := (mem_filter.mp (mem_product.mp hu).1).2
        have hv' := (mem_filter.mp (mem_product.mp hv).1).2
        change u i = a i at hu'
        change v i = a i at hv'
        have eq := congrFun e i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hu',hv',
          add_right_inj] at eq
        have er := mul_right_cancel₀ (sub_ne_zero.mpr hi) eq
        subst s
        exact Prod.ext (add_right_cancel e) rfl
    · rw [pow_succ]
      refine (card_le_mul_card_image (f := F) T _ hmax).trans (Nat.mul_le_mul he ?_)
      rw [← card_range L]
      apply card_le_card
      intro j hj
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hb z hz i)

/-! Quadratic character sums. -/
lemma norm_sum_diff (f : 𝔽 p m → ZMod p) :
    (↑(‖∑ y, ZMod.stdAddChar (f y)‖ ^ 2) : ℂ) =
    ∑ h, ∑ y, ZMod.stdAddChar (f (y+h) - f y) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun h y => ZMod.stdAddChar (f (y+h)-f y))]
  apply sum_congr rfl
  intro y _
  rw [sum_mul, ← Equiv.sum_comp (Equiv.addLeft y) (fun z =>
    ZMod.stdAddChar (f z) * (starRingEnd ℂ) (ZMod.stdAddChar (f y)))]
  simp [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]

section Rows
open MvPolynomial
variable (P : MvPolynomial (Fin (m+m)) (ZMod p)) (hp : P.totalDegree ≤ 2)

def enc (L : ℕ) (z : 𝔽 p (m+m)) := leftV z + L • rightV z

def phase (L : ℕ) (z : 𝔽 p (m+m)) (y : 𝔽 p m) :=
  rightV z ⬝ᵥ y - eval (joinV (enc L z) y) P

def row (L : ℕ) (z : 𝔽 p (m+m)) := ∑ y, ZMod.stdAddChar (phase P L z y)

def bil (y h : 𝔽 p m) := - cross P (joinV 0 y) (joinV 0 h)

def slope (L : ℕ) (z : 𝔽 p (m+m)) (h : 𝔽 p m) :=
  rightV z ⬝ᵥ h - mix P (enc L z) h - eval (joinV 0 h) P + eval 0 P

include hp in
lemma phase_diff (z : 𝔽 p (m+m)) (y h : 𝔽 p m) :
    phase P L z (y+h) - phase P L z y = slope P L z h + bil P y h := by
  have e := cross_add P hp (joinV (enc L z) 0) (joinV 0 y) (joinV 0 h)
  simp only [phase,slope,mix,bil,cross, ← join_add,zero_add,add_zero,dotProduct_add] at *
  linear_combination -e

include hp in
lemma slope_affine (x y z : 𝔽 p (m+m)) (h : 𝔽 p m) :
    slope P L (x+(y-z)) h = slope P L x h + (slope P L y h - slope P L z h) := by
  have e : enc L (x+(y-z)) + enc L z = enc L x + enc L y := by
    unfold enc
    change (leftV x + (leftV y-leftV z) + L • (rightV x + (rightV y-rightV z))) + _ = _
    rw [smul_add,smul_sub]
    abel
  have t := congrArg (fun u => mix P u h) e
  simp only [mix_add P hp] at t
  unfold slope
  rw [show rightV (x+(y-z)) = rightV x + (rightV y-rightV z) by rfl,
    add_dotProduct,sub_dotProduct]
  linear_combination -t

-- On the radical of the second-block quadratic form the phase difference
-- is constant in y. Any nonzero constant forces the row sum to vanish.
def radical := univ.filter (fun h : 𝔽 p m => ∀ y, bil P y h = 0)
def live (L : ℕ) (z : 𝔽 p (m+m)) := ∀ h ∈ radical P, slope P L z h = 0

include hp in
lemma row_sq (z : 𝔽 p (m+m)) :
    (↑(‖row P L z‖ ^ 2) : ℂ) =
      ∑ h ∈ radical P, ZMod.stdAddChar (slope P L z h) * (p:ℂ)^m := by
  unfold row radical
  rw [norm_sum_diff, sum_filter]
  apply sum_congr rfl
  intro h _
  have a (y t : 𝔽 p m) : bil P (y+t) h = bil P y h + bil P t h := by
    unfold bil
    rw [← neg_add, ← cross_add P hp, ← join_add, add_zero]
  simp only [phase_diff P hp, AddChar.map_add_eq_mul, ← mul_sum]
  rw [sum_linear _ a]
  simp [mul_ite]

include hp in
lemma dead_row {z : 𝔽 p (m+m)} (hz : ¬live P L z) : row P L z = 0 := by
  unfold live at hz
  push Not at hz
  obtain ⟨h,hh,ne⟩ := hz
  have e : ZMod.stdAddChar (slope P L z h) * row P L z = row P L z := by
    unfold row
    rw [mul_sum]
    refine Eq.trans (sum_congr rfl ?_) (Equiv.sum_comp (Equiv.addRight h)
      (fun y => ZMod.stdAddChar (phase P L z y)))
    intro y _
    rw [Equiv.coe_addRight, ← AddChar.map_add_eq_mul]
    congr 1
    have t := phase_diff P hp (L := L) z y h
    rw [(mem_filter.mp hh).2 y,add_zero] at t
    exact (eq_add_of_sub_eq t).symm
  by_contra hn
  exact ne (ZMod.injective_stdAddChar ((mul_right_cancel₀ hn (e.trans (one_mul _).symm)).trans
    (AddChar.map_zero_eq_one _).symm))

include hp in
lemma live_sq {z : 𝔽 p (m+m)} (hz : live P L z) :
    ‖row P L z‖ ^ 2 = (radical P).card * (p:ℝ)^m := by
  apply Complex.ofReal_injective
  rw [row_sq P hp]
  rw [sum_congr rfl (g := fun _ => (p:ℂ)^m) (by
    intro h hh; rw [hz h hh,AddChar.map_zero_eq_one,one_mul])]
  simp

lemma sum_shear (L : ℕ) (f : 𝔽 p m → 𝔽 p m → ℂ) :
    ∑ z : 𝔽 p (m+m), f (enc L z) (rightV z) = ∑ x, ∑ v, f x v := by
  rw [sum_split, sum_comm, sum_comm (f := f)]
  apply sum_congr rfl
  intro v _
  simp only [enc,left_join,right_join]
  exact Equiv.sum_comp (Equiv.addRight (L • v)) (fun x => f x v)

lemma slope_sum (L : ℕ) (h : 𝔽 p m) :
    ∑ z, ZMod.stdAddChar (slope P L z h) = if h = 0 then ((p:ℂ)^m)^2 else 0 := by
  let B := fun x => -mix P x h - eval (joinV 0 h) P + eval 0 P
  have e (z : 𝔽 p (m+m)) : slope P L z h = h ⬝ᵥ rightV z + B (enc L z) := by
    unfold slope B
    rw [dotProduct_comm]
    ring
  simp_rw [e, AddChar.map_add_eq_mul]
  rw [sum_shear L (fun x v => ZMod.stdAddChar (h ⬝ᵥ v) * ZMod.stdAddChar (B x))]
  simp only [← sum_mul,char_sum]
  split
  · next he =>
    simp [B,he,join_zero,mix,cross,sq]
  · simp

include hp in
lemma energy (L : ℕ) : ∑ z, ‖row P L z‖ ^ 2 = ((p:ℝ)^m)^3 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [row_sq P hp]
  rw [sum_comm]
  simp only [← sum_mul, slope_sum]
  have hz : (0 : 𝔽 p m) ∈ radical P := by
    simp [radical, bil, join_zero, cross]
  rw [sum_eq_single_of_mem 0 hz]
  · simp; ring
  · intro h _ hn; simp [hn]

end Rows

lemma row_estimate {M : ℝ} (hM : 0 ≤ M) (hL : L*L ≤ p) (h1 : 1 ≤ L)
    (hb : M ≤ (p:ℝ)^m) (he : (p:ℝ)^d * M^2 ≤ ((p:ℝ)^m)^3) :
    (L:ℝ)^d * M ≤ (L:ℝ)^m * (p:ℝ)^m := by
  rcases le_total d m with h|h
  · exact mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast h1) h) hb hM (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have pos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [pow_add, mul_assoc] at he ⊢
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [mul_pow, ← pow_mul, Nat.mul_comm k, pow_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (show (L:ℝ)^2 ≤ p by rw [sq]; exact_mod_cast hL) k)
    (sq_nonneg M)).trans ?_
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^m)
  exact he.trans_eq (by ring)

section Correlation
open MvPolynomial
variable (P : MvPolynomial (Fin (m+m)) (ZMod p)) (hp : P.totalDegree ≤ 2)

include hp in
lemma restricted_sum (hL : L*L ≤ p) (h1 : 1 ≤ L) :
    ‖∑ z, ind L z * row P L z‖ ≤ (L:ℝ)^m * (p:ℝ)^m := by
  classical
  let S := univ.filter (live P L)
  let T := S.filter (small L)
  let M := Real.sqrt ((radical P).card * (p:ℝ)^m)
  have nn : 0 ≤ M := Real.sqrt_nonneg _
  have live_norm (z) (hz : z ∈ S) : ‖row P L z‖ = M := by
    unfold M
    rw [← live_sq P hp ((mem_filter.mp hz).2), Real.sqrt_sq (norm_nonneg _)]
  have rest : ∑ z, ind L z * row P L z = ∑ z ∈ T, row P L z := by
    unfold T S
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro z _
    rw [ind_value]
    by_cases h : live P L z
    · simp [h,ite_mul]
    · simp [h,dead_row P hp h]
  rw [rest]
  have tri := norm_sum_le T (row P L)
  refine tri.trans ?_
  rw [sum_congr rfl (g := fun _ => M) (fun z hz => live_norm z (mem_filter.mp hz).1),
    sum_const,nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs]; positivity
  have aff : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+(y-z) ∈ S := by
    simp only [S,mem_filter,mem_univ,true_and]
    intro x hx y hy z hz h hh
    rw [slope_affine P hp, hx h hh,hy h hh,hz h hh]
    ring
  obtain ⟨d,hd,ht⟩ := affine_box S T hs aff (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have hb : M ≤ (p:ℝ)^m := by
    apply Real.sqrt_le_iff.mpr
    rw [sq]
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
    exact_mod_cast (card_le_univ (radical P)).trans_eq (sizeV p m)
  have he : (p:ℝ)^d * M^2 ≤ ((p:ℝ)^m)^3 := by
    rw [← energy P hp L]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => sq_nonneg _))
    rw [sum_congr rfl (g := fun _ => M^2) (fun z hz => by rw [live_norm z hz]),
      sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg M)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (T.card:ℝ) ≤ (L:ℝ)^d) nn).trans
    (row_estimate nn hL h1 hb he)

omit [Fact p.Prime] in
lemma ind_join (x y : 𝔽 p m) : ind L (joinV x y) = ind L x * ind L y := by
  unfold ind
  rw [Fin.prod_univ_add]
  simp only [joinV,Fin.append_left,Fin.append_right]

lemma corr_sum (h : 0 < p.sqrt) :
    (∑ x, digitFun p m x * ZMod.stdAddChar (-(eval x P))) =
    ∑ z, ind p.sqrt z * row P p.sqrt z := by
  let L := p.sqrt
  let K := fun x v : 𝔽 p m => ∑ y, ZMod.stdAddChar (v ⬝ᵥ y - eval (joinV x y) P)
  have e (z : 𝔽 p (m+m)) : ind L z * row P L z =
      graph L (enc L z) (rightV z) * K (enc L z) (rightV z) := by
    have a : joinV (leftV z) (rightV z) = z := by
      funext i
      induction i using Fin.addCases <;>
        simp only [joinV,leftV,rightV,Fin.append_left,Fin.append_right]
    unfold graph
    rw [show enc L z - L • rightV z = leftV z by simp only [enc,add_sub_cancel_right],
      ← ind_join,a]
    rfl
  rw [sum_split]
  change _ = ∑ z, ind L z * row P L z
  simp_rw [e]
  rw [sum_shear L (fun x v => graph L x v * K x v)]
  apply sum_congr rfl
  intro x _
  simp only [L, graph_eq (Nat.sqrt_le p) h, ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  simp only [K, digit_join, sub_eq_add_neg, AddChar.map_add_eq_mul,mul_sum,mul_assoc]

lemma zero_sum (h : 0 < L) (hl : L ≤ p) :
    (∑ z, ind L z * row (0 : MvPolynomial (Fin (m+m)) (ZMod p)) L z) =
    (L:ℂ)^m * (p:ℂ)^m := by
  rw [sum_split]
  simp only [ind_join,row,phase,map_zero,sub_zero,right_join,char_sum]
  have e : ind L (0 : 𝔽 p m) = 1 := by simp [ind,interval,h]
  simp [mul_ite,e,← sum_mul,sum_ind hl]

lemma exact_max (h : 5 ≤ p) :
    IsGreatest {r : ℝ | ∃ ψ : MvPolynomial (Fin (m + m)) (ZMod p), ψ.totalDegree ≤ 2 ∧
        r = phaseCorrelation p (m + m) (digitFun p m) ψ} (((p.sqrt : ℝ) / p) ^ m) := by
  have hl : 0 < p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hle : p.sqrt ≤ p := by nlinarith [Nat.sqrt_le p]
  have pos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have normed : 1/(p:ℝ)^(m+m) * ((p.sqrt:ℝ)^m * p^m) = ((p.sqrt : ℝ) / p)^m := by
    rw [pow_add,div_pow]
    field_simp
  constructor
  · refine ⟨0,by simp,?_⟩
    unfold phaseCorrelation
    rw [corr_sum _ hl,zero_sum hl hle,norm_mul,norm_div,norm_one,norm_mul]
    simp only [norm_pow,Complex.norm_natCast,normed]
  · rintro _ ⟨Q,hQ,rfl⟩
    unfold phaseCorrelation
    rw [corr_sum _ hl,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (restricted_sum Q hQ (Nat.sqrt_le p) hl)
      (by positivity)).trans_eq normed

end Correlation

/-! At m = 2k the maximum correlation is at most p⁻ᵏ, while
the U³ norm is at least (1/16)ᵏ independently of p. -/
lemma norm_lower (h : 5 ≤ p) (k : ℕ) :
    ((1/16:ℝ)^k)^2^3 ≤ gowersNormPow 3 (digitFun p (2*k)) := by
  have hl : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have hb : p ≤ 4 * p.sqrt^2 := by nlinarith [Nat.lt_succ_sqrt p]
  have hsq := pow_le_pow_left₀ (by positivity)
    (show (p:ℝ) ≤ 4 * (p.sqrt:ℝ)^2 by exact_mod_cast hb) 2
  have pos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have he : (1/16:ℝ)^2 ≤ (p.sqrt:ℝ)^2 * ((p.sqrt:ℝ)^2+2) / (3*(p:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((p.sqrt:ℝ)^2)]
  rw [exact_cubes h]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) he (2*(2*k)))
  simp only [← pow_mul]
  congr 1
  ring

lemma corr_upper (k : ℕ) : ((p.sqrt:ℝ)/p)^(2*k) ≤ (1/(p:ℝ))^k := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_pow, div_le_div_iff₀ (by positivity) pos,one_mul,sq (p:ℝ)]
  exact mul_le_mul_of_nonneg_right (by rw [sq]; exact_mod_cast Nat.sqrt_le p) pos.le

lemma decay (C c : ℝ) (hc : 0 < c) (hp : 1 / ((1/16:ℝ)^C) < p) :
    ∃ k : ℕ, (1/(p:ℝ))^k < c * ((1/16:ℝ)^k)^C := by
  let a := (1/16:ℝ)^C
  have ha : 0 < a := by unfold a; positivity
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr : 1/(p:ℝ)/a < 1 := by
    rw [div_lt_iff₀ ha, one_mul, div_lt_iff₀ hpp, mul_comm]
    exact (div_lt_iff₀ ha).mp hp
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  change (1/(p:ℝ)/a)^k < c at hk
  rw [div_pow, div_lt_iff₀ (by positivity)] at hk
  refine ⟨k, ?_⟩
  rw [← Real.rpow_natCast_mul (by positivity),
    mul_comm (k : ℝ), Real.rpow_mul_natCast (by positivity)]
  exact hk

lemma order_two : ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (2 + 1) ≤ gowersNormPow (2 + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ := by
  rintro ⟨C, _, H⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ((1/16:ℝ)^C))
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N+5)
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨c,hc,Hc⟩ := H p (by omega)
  obtain ⟨k,hk⟩ := decay (p := p) C c hc (hN.trans_le (by exact_mod_cast (show N ≤ p by omega)))

  have h5 : 5 ≤ p := by omega
  obtain ⟨P,hP,hcorr⟩ := Hc (2*k+2*k) (digitFun p (2*k)) digit_bound
    ((1/16:ℝ)^k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    (norm_lower h5 k)
  have ub := (exact_max (m := 2*k) h5).2 (show phaseCorrelation p (2*k+2*k)
    (digitFun p (2*k)) P ∈ _ from ⟨P,hP,rfl⟩)
  exact (not_lt_of_ge (hcorr.trans (ub.trans (corr_upper k)))) hk

theorem green_56_claim :
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ m : ℕ, 1 ≤ m →
      (∀ x, ‖digitFun p m x‖ ≤ 1) ∧
      gowersNormPow 3 (digitFun p m) =
        ((p.sqrt : ℝ) ^ 2 * ((p.sqrt : ℝ) ^ 2 + 2) / (3 * (p : ℝ) ^ 2)) ^ (2 * m) ∧
      IsGreatest {r : ℝ | ∃ ψ : MvPolynomial (Fin (m + m)) (ZMod p), ψ.totalDegree ≤ 2 ∧
        r = phaseCorrelation p (m + m) (digitFun p m) ψ} (((p.sqrt : ℝ) / p) ^ m)) ∧
    (¬ ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], 2 < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (2 + 1) ≤ gowersNormPow (2 + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) ∧
    ¬ (∀ s : ℕ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ) (f : 𝔽 p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ ^ 2 ^ (s + 1) ≤ gowersNormPow (s + 1) f →
            ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧
              c * δ ^ C ≤ phaseCorrelation p n f ψ) := by
  refine ⟨?_,order_two,fun h => order_two (h 2 (by decide))⟩
  intro p inst h m _
  exact ⟨digit_bound, exact_cubes h, exact_max h⟩

end
end Green56

