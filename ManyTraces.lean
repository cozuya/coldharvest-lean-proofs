module
public import Mathlib
@[expose] public section
noncomputable section

namespace ManyTraces

open scoped ComplexOrder

/-- A preparation is a positive semidefinite density matrix of trace one. -/
def IsPreparation {I : Type} [Fintype I] (ρ : Matrix I I ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A sharp question consists of orthogonal self-adjoint projections summing to one. -/
def IsQuestion {I : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (P : Fin a → Matrix I I ℂ) : Prop :=
  (∀ b, (P b).conjTranspose = P b ∧ P b * P b = P b) ∧
  (∀ b c, b ≠ c → P b * P c = 0) ∧ (∑ b, P b) = 1

/-- The Born probability of an effect on a preparation. -/
def born {I : Type} [Fintype I] (ρ E : Matrix I I ℂ) : ℝ :=
  (Matrix.trace (ρ * E)).re

/-- The probability of a set of answers to a question. -/
def eventProb {I : Type} [Fintype I] {a : ℕ} (ρ : Matrix I I ℂ)
    (P : Fin a → Matrix I I ℂ) (s : Finset (Fin a)) : ℝ :=
  ∑ b ∈ s, born ρ (P b)

/-- Apply a matrix on part i and the identity on every other part, in the product basis. -/
def onPart {B : Type} [DecidableEq B] {r : ℕ} (i : Fin r) (T : Matrix B B ℂ) :
    Matrix (Fin r → B) (Fin r → B) ℂ :=
  Matrix.of fun x y => ∏ j : Fin r,
    if j = i then T (x j) (y j) else if x j = y j then 1 else 0

/-- The event probability obtained by encoding and measuring just one part. -/
def readProb {I B : Type} [Fintype I] [Fintype B] [DecidableEq B] {r a : ℕ}
    (V : Matrix (Fin r → B) I ℂ) (ρ : Matrix I I ℂ) (i : Fin r)
    (T : Fin a → Matrix B B ℂ) (s : Finset (Fin a)) : ℝ :=
  eventProb (V * ρ * V.conjTranspose) (fun b => onPart i (T b)) s

/-- An advance record is a single POVM M, followed by a stochastic answer rule d
which may depend on both the written outcome and the subsequently revealed question. -/
def IsRecord {I Q Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] {a : ℕ}
    (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ) : Prop :=
  (∀ y, (M y).PosSemidef) ∧ (∑ y, M y) = 1 ∧
  (∀ y q b, 0 ≤ d y q b ∧ d y q b ≤ 1) ∧ (∀ y q, (∑ b, d y q b) = 1)

/-- The probability that the record and its answer rule report an answer in s. -/
def recordProb {I Q Y : Type} [Fintype I] [Fintype Y] {a : ℕ}
    (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ)
    (ρ : Matrix I I ℂ) (q : Q) (s : Finset (Fin a)) : ℝ :=
  ∑ b ∈ s, ∑ y, born ρ (M y) * d y q b

/-- The real sign character of the two-element field, regarded as a complex number. -/
def bitSign (u : ZMod 2) : ℂ := if u = 0 then 1 else -1

/-- Binary matrix multiplication. Each marker row selects a sum of parameter rows. -/
def mixRows {J A L : Type} [Fintype A] (c : J → A → ZMod 2)
    (p : A → L → ZMod 2) : J → L → ZMod 2 :=
  fun j l => ∑ k, c j k * p k l

open Matrix Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
open scoped MatrixOrder
lemma factor {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}
    (h : M.PosSemidef) : ∃ B : Matrix I I ℂ, M = Bᴴ * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg

lemma born_sum {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]
    {ρ : Matrix I I ℂ} (hρ : IsPreparation ρ)
    {M : Y → Matrix I I ℂ} (h : ∑ y, M y = 1) : ∑ y, born ρ (M y) = 1 := by
  simp only [born, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, h, Matrix.mul_one,
    hρ.2, Complex.one_re]

lemma born_pos {I : Type} [Fintype I] [DecidableEq I] {ρ E : Matrix I I ℂ}
    (h : ρ.PosSemidef) (he : E.PosSemidef) : 0 ≤ born ρ E := by
  obtain ⟨B,rfl⟩ := factor h
  unfold born
  rw [Matrix.mul_assoc, trace_mul_comm]
  exact (Complex.nonneg_iff.mp (he.mul_mul_conjTranspose_same B).trace_nonneg).1

/-- Uniform guessing from a one-outcome record attains the matching universal
upper bound on the error of every event, on every preparation. -/
theorem guessing {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (ha : 2 ≤ a) (P : Q → Fin a → Matrix I I ℂ) (hP : ∀ q, IsQuestion (P q)) :
    ∃ (M : Unit → Matrix I I ℂ) (d : Unit → Q → Fin a → ℝ),
      IsRecord M d ∧ (∀ y q b, d y q b = 1 / (a : ℝ)) ∧
      ∀ (q : Q) (ρ : Matrix I I ℂ), IsPreparation ρ → ∀ s : Finset (Fin a),
        |recordProb M d ρ q s - eventProb ρ (P q) s| ≤ 1 - 1 / (a : ℝ) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hpos : (0 : ℝ) < a := by linarith
  have hu : 1 / (a : ℝ) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  refine ⟨fun _ => 1, fun _ _ _ => 1 / (a : ℝ), ⟨fun _ => PosSemidef.one,
    by simp, fun _ _ _ => ⟨by positivity, hu⟩, fun _ _ => ?_⟩, fun _ _ _ => rfl, ?_⟩
  · simp [hpos.ne']
  intro q ρ hρ s
  have ht := born_sum hρ (hP q).2.2
  have hn (b) : 0 ≤ born ρ (P q b) := by
    apply born_pos hρ.1
    simpa only [((hP q).1 b).1, ((hP q).1 b).2] using
      posSemidef_conjTranspose_mul_self (P q b)
  have he : 0 ≤ eventProb ρ (P q) s := Finset.sum_nonneg fun i _ => hn i
  have hl : eventProb ρ (P q) s ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hn i)).trans ht.le
  have hb : born ρ 1 = 1 := by simp [born, hρ.2]
  simp only [recordProb, Finset.card_univ, Fintype.card_unit, Nat.cast_one, hb, one_mul, Finset.sum_const, nsmul_eq_mul]
  by_cases hs : s = ∅
  · simp [hs, eventProb, (show (a : ℝ)⁻¹ ≤ 1 by simpa using hu)]
  by_cases hf : s = Finset.univ
  · simp [hf, eventProb, ht, hpos.ne', (show (a : ℝ)⁻¹ ≤ 1 by simpa using hu)]
  have h1 : (1 : ℝ) ≤ s.card := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
  have h2 : (s.card : ℝ) + 1 ≤ a := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ s,hf⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    exact_mod_cast hlt
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

/-! ## Binary characters and the second moment -/

abbrev F := ZMod 2

lemma ff (x : F) : x + x = 0 := by revert x; decide
lemma fsq (x : F) : x * x = x := by revert x; decide
lemma fone {x : F} (h : x ≠ 0) : x = 1 := by revert h x; decide
lemma sign_add (x y : F) : bitSign (x+y) = bitSign x * bitSign y := by
  by_cases hx : x = 0
  · simp [hx, bitSign]
  by_cases hy : y = 0
  · simp [hy, bitSign]
  rw [fone hx, fone hy, ff]
  simp [bitSign]
@[simp] lemma sign_star (x : F) : star (bitSign x) = bitSign x := by
  unfold bitSign; split <;> simp
@[simp] lemma sign_norm (x : F) : ‖bitSign x‖ = 1 := by
  unfold bitSign; split <;> simp

lemma cancel_sign {U : Type} [Fintype U] [AddCommGroup U] (b : U → F)
    (h : ∀ x y, b (x+y) = b x + b y) (z : U) (hz : b z = 1) :
    ∑ u, bitSign (b u) = 0 := by
  have he := Equiv.sum_comp (Equiv.addRight z) (fun u => bitSign (b u))
  simp only [Equiv.coe_addRight, h, hz, sign_add, show bitSign 1 = -1 by simp [bitSign],
    mul_neg, mul_one, sum_neg_distrib] at he
  exact neg_eq_self.mp he

lemma cnorm_sq (z : ℂ) : ‖z‖^2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

section
variable {U X W : Type} [Fintype U] [Fintype X] [DecidableEq W]
/-- Summing over phases removes cross terms between distinct fibres of D.
Pair the remaining terms with their transposes before applying AM–GM. -/
lemma phase_bound (D : X → W) (b : X → U → F)
    (hb : ∀ x y, D x ≠ D y → (∑ v, bitSign (b x v + b y v)) = 0)
    (f g : X → ℂ) :
    (∑ v, ‖∑ x, star (f x) * g x * bitSign (b x v)‖^2) ≤
    (Fintype.card U : ℝ) * ∑ x, ∑ y, if D x = D y then ‖f x‖^2 * ‖g y‖^2 else 0 := by
  let R := fun x y => if D x = D y then ‖f x‖^2 * ‖g y‖^2 else 0
  let K := fun x y => ∑ v, bitSign (b x v + b y v)
  let t := fun x => star (f x) * g x
  have hex (v : U) : ‖∑ x, t x * bitSign (b x v)‖^2 =
      ∑ x, ∑ y, (t x * star (t y) * bitSign (b x v + b y v)).re := by
    rw [cnorm_sq, star_sum, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [star_mul, sign_star, sign_add]
    congr 1; ring
  change (∑ v, ‖∑ x, t x * bitSign (b x v)‖^2) ≤ _ * ∑ x, ∑ y, R x y
  simp_rw [hex]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, (Fintype.card U : ℝ) * (R x y + R y x) / 2 := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [← Complex.re_sum, ← mul_sum]
      by_cases h : D x = D y
      · have hk : ‖K x y‖ ≤ (Fintype.card U : ℝ) :=
          (norm_sum_le _ _).trans (by simp)
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans ?_
        simp only [R, h, ite_true, t, norm_mul, norm_star]
        have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card U))
          (sq_nonneg (‖f x‖ * ‖g y‖ - ‖f y‖ * ‖g x‖))
        linarith
      · simp [hb x y h, R, h, Ne.symm h]
    _ = _ := by
      simp only [← sum_div, ← mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun x y => R y x)]
      ring

variable [AddCommGroup U] [AddCommGroup X] [AddCommGroup W] [Fintype W]
/-- Count shifts by averaging over translations by e w. Exactly one w matches each data pair. -/
lemma transport_sum (C : U → X) (D : X → W) (e : W → U)
    (h : ∀ p w, D (C (p + e w)) = D (C p) + w)
    (hd : ∀ x y, D (x+y) = D x + D y)
    (f g : X → ℂ) :
    (Fintype.card W : ℝ) * (∑ p, ∑ x, ∑ y,
      if D x = D y then ‖f x‖^2 * ‖g (y+C p)‖^2 else 0) =
      (Fintype.card U : ℝ) * (∑ x, ‖f x‖^2) * (∑ y, ‖g y‖^2) := by
  let R := fun p => ∑ x, ∑ y, if D x + D (C p) = D y then ‖f x‖^2 * ‖g y‖^2 else 0
  have he (p) : (∑ x, ∑ y, if D x = D y then ‖f x‖^2 * ‖g (y+C p)‖^2 else 0) = R p := by
    refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addRight (C p)) _ _ fun y => ?_
    simp [hd]
  simp_rw [he]
  calc
    _ = ∑ w : W, ∑ p, R (p + e w) := by
      simp_rw [show ∀ w, (∑ p, R (p + e w)) = ∑ p, R p from
        fun w => Equiv.sum_comp (Equiv.addRight (e w)) R]
      simp
    _ = ∑ _ : U, (∑ x, ‖f x‖^2) * (∑ y, ‖g y‖^2) := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      unfold R
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp only [h, ← add_assoc, add_comm (D x + D (C p)), ← eq_sub_iff_add_eq]
      simp
    _ = _ := by simp [mul_assoc]
end
abbrev Arr (J L : Type) := J → L → F
section
variable {J A L : Type} [Fintype J] [Fintype A] [Fintype L]
def dot (x y : Arr J L) := ∑ j, ∑ l, x j l * y j l
lemma dot_add (x y z : Arr J L) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]
lemma dot_add' (x y z : Arr J L) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]
lemma mix_add (c : Arr J A) (p v : Arr A L) :
    mixRows c (p+v) = mixRows c p + mixRows c v := by
  funext j l; simp [mixRows, mul_add, sum_add_distrib]
lemma mix_add' (c d : Arr J A) (p : Arr A L) :
    mixRows (c+d) p = mixRows c p + mixRows d p := by
  funext j l; simp [mixRows, add_mul, sum_add_distrib]

def pick (c : Arr J A) (k : A) (x : Arr J L) : L → F := fun l => ∑ j, x j l * c j k
lemma pick_add (c : Arr J A) (k : A) (x z : Arr J L) :
    pick c k (x+z) = pick c k x + pick c k z := by
  funext l; simp [pick, add_mul, sum_add_distrib]
variable [DecidableEq A] [DecidableEq L]
lemma mix_one (c : Arr J A) (k : A) (w : L → F) (j l) :
    mixRows c (fun a => if a = k then w else 0) j l = c j k * w l := by
  simp [mixRows, ite_apply]
lemma odd_phase (c : Arr J A) (k : A) (x y : Arr J L)
    (hne : pick c k x ≠ pick c k y) :
    (∑ v, bitSign (dot x (mixRows c v) + dot y (mixRows c v))) = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  let w : L → F := fun t => if t = l then 1 else 0
  apply cancel_sign (fun v => dot x (mixRows c v) + dot y (mixRows c v))
    _ (fun a => if a = k then w else 0)
  · have hh : pick c k x l + pick c k y l ≠ 0 := fun h =>
      hl (add_right_cancel (h.trans (ff _).symm))
    simpa [dot, mix_one, w, pick] using fone hh
  · intro u v; rw [mix_add, dot_add, dot_add]; abel
end

/-- The finite second moment used in the separation. An odd column gives a full
factor equal to the size of one data word, even for two different vectors. -/
theorem shift_phase_moment {J A L : Type} [Fintype J] [Fintype A] [Fintype L]
    [DecidableEq J] [DecidableEq A] [DecidableEq L]
    (c : J → A → ZMod 2) (hc : ∃ k : A, (∑ j, c j k) = 1)
    (f g : (J → L → ZMod 2) → ℂ) :
    (Fintype.card (L → ZMod 2) : ℝ) *
      (∑ p : A → L → ZMod 2, ∑ v : A → L → ZMod 2,
        ‖∑ x : J → L → ZMod 2, star (f x) * g (x + mixRows c p) *
          bitSign (∑ j, ∑ l, x j l * mixRows c v j l)‖ ^ 2) ≤
    (Fintype.card (A → L → ZMod 2) : ℝ) ^ 2 *
      (∑ x, ‖f x‖ ^ 2) * (∑ x, ‖g x‖ ^ 2) := by
  obtain ⟨k,hk⟩ := hc
  let e := fun (w : L → F) (a : A) => if a = k then w else 0
  have hs (p : Arr A L) (w : L → F) :
      pick c k (mixRows c (p + e w)) = pick c k (mixRows c p) + w := by
    rw [mix_add, pick_add]
    congr 1
    funext l
    change ∑ j, mixRows c (e w) j l * c j k = w l
    simp only [e, mix_one, mul_right_comm (c _ _) (w l), fsq, ← sum_mul, hk, one_mul]
  have ht := transport_sum (mixRows c) (pick c k) e hs (pick_add c k) f g
  have hp := sum_le_sum (s := univ) (fun (p : Arr A L) _ =>
    phase_bound (pick c k) (fun x v => dot x (mixRows c v)) (odd_phase c k)
      f (fun x => g (x + mixRows c p)))
  refine (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum, mul_left_comm, ht]
  exact le_of_eq (by ring)

/-! ## The decoding transform and sharp questions -/

abbrev Space (J A L : Type) := Arr J A × Arr J L
abbrev Query (A L : Type) := Arr A L × Arr A L
def size (X : Type) [Fintype X] : ℝ := Fintype.card X
lemma size_pos (X : Type) [Fintype X] [Nonempty X] : 0 < size X := by
  unfold size; positivity
def scale (X : Type) [Fintype X] : ℂ := ↑((Real.sqrt (size X))⁻¹)
lemma scale_sq (X : Type) [Fintype X] : scale X * scale X = ↑((size X)⁻¹) := by
  unfold scale; rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by unfold size; positivity)]
@[simp] lemma scale_star (X : Type) [Fintype X] : star (scale X) = scale X := by simp [scale]
lemma scale_card (X : Type) [Fintype X] [Nonempty X] :
    scale X * scale X * (Fintype.card X : ℂ) = 1 := by
  rw [scale_sq]; simp [size, Fintype.card_ne_zero]
lemma arr_cancel {J A : Type} (x y : Arr J A) : x + y + y = x := by
  funext j a; simp [add_assoc, ff]
lemma arr_eq {J A : Type} (x y : Arr J A) : x + y = 0 ↔ x = y := by
  have h : y+y = 0 := by funext j a; simp [ff]
  exact ⟨fun e => add_right_cancel (e.trans h.symm), fun e => e.symm ▸ (by funext j a; simp [ff])⟩
section
variable {J A L : Type} [Fintype J] [Fintype A] [Fintype L]
  [DecidableEq J] [DecidableEq A] [DecidableEq L]
lemma walsh (z t : Arr J A) :
    ∑ y, bitSign (dot y z + dot y t) =
      if z = t then (Fintype.card (Arr J A) : ℂ) else 0 := by
  simp_rw [← dot_add]
  split
  next h => rw [(arr_eq _ _).2 h]; simp [dot, bitSign]
  next h =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (mt (arr_eq z t).mp h)
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hj
    apply cancel_sign (fun y => dot y (z+t)) (fun _ _ => dot_add' _ _ _)
      (fun i b => if i = j ∧ b = a then 1 else 0)
    simpa [dot, ite_mul, ← ite_and, and_assoc, ite_and] using fone ha

def wave (q : Query A L) (y : Arr J A) (x : Arr J L) (z : Arr J A) : ℂ :=
  scale (Arr J A) * bitSign (dot y z + dot x (mixRows y q.2))
/-- The adjoint of the transform in equation (8) of proof.md. Its rows index decoded outcomes. -/
def W (J : Type) [Fintype J] [DecidableEq J] (q : Query A L) :
    Matrix (Space J A L) (Space J A L) ℂ := Matrix.of fun t u =>
  if t.2 = u.2 + mixRows u.1 q.1 then wave q u.1 u.2 t.1 else 0

lemma W_rows (q : Query A L) : W J q * (W J q)ᴴ = 1 := by
  ext ⟨z,x⟩ ⟨t,u⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have step (y : Arr J A) :
      (∑ v, W J q (z,x) (y,v) * (W J q)ᴴ (y,v) (t,u)) =
      if x = u then scale (Arr J A) * scale (Arr J A) * bitSign (dot y z + dot y t) else 0 := by
    rw [sum_eq_single (x + mixRows y q.1)]
    · simp only [W, of_apply, conjTranspose_apply, arr_cancel, ite_true]
      by_cases h : x = u
      · subst u
        simp only [ite_true, wave, star_mul, scale_star, sign_star]
        rw [mul_comm (bitSign (dot y t + _)) (scale _), mul_mul_mul_comm,
          show ∀ a b c : F, bitSign (a+c) * bitSign (b+c) = bitSign (a+b) from
          fun a b c => by rw [← sign_add, add_add_add_comm, ff, add_zero]]
      · simp [Ne.symm h,h]
    · intro v _ hv
      have hn : x ≠ v + mixRows y q.1 := fun h => hv (by rw [h, arr_cancel])
      simp [W, hn]
    · simp
  simp_rw [step]
  by_cases h : x = u
  · subst u
    simp only [ite_true, ← Finset.mul_sum, walsh, Prod.mk.injEq, and_true]
    split <;> simp only [scale_card, mul_zero]
  · simp [h]
lemma W_cols (q : Query A L) : (W J q)ᴴ * W J q = 1 :=
  mul_eq_one_comm.mp (W_rows q)
end
section
variable {X : Type} [Fintype X] [DecidableEq X]
def mask (p : X → Prop) [DecidablePred p] : Matrix X X ℂ :=
  diagonal fun x => if p x then 1 else 0
lemma mask_left {Y : Type} (p : X → Prop) [DecidablePred p] (B : Matrix X Y ℂ) (x y) :
    (mask p * B) x y = if p x then B x y else 0 := by simp [mask, ite_mul]
lemma mask_right {Y : Type} (p : X → Prop) [DecidablePred p] (B : Matrix Y X ℂ) (x y) :
    (B * mask p) x y = if p y then B x y else 0 := by simp [mask, mul_ite]
@[simp] lemma mask_star (p : X → Prop) [DecidablePred p] : (mask p)ᴴ = mask p := by
  ext x y; by_cases h : x = y <;> simp [mask, Ne.symm, *]
lemma mask_mul (p t : X → Prop) [DecidablePred p] [DecidablePred t] (h : ∀ x, t x → p x) :
    mask p * mask t = mask t := by
  ext x y; rw [mask_left]; split
  · rfl
  next hp => simp [mask, diagonal_apply, mt (h x) hp]
def rot (B : Matrix X X ℂ) (P : Matrix X X ℂ) := Bᴴ * P * B
lemma rot_mul {B : Matrix X X ℂ} (h : B * Bᴴ = 1) (P R : Matrix X X ℂ) :
    rot B P * rot B R = rot B (P * R) := by
  simp only [rot, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ, h, Matrix.one_mul]
lemma rot_question {a : ℕ} (b : X → Fin a) {B : Matrix X X ℂ} (h : B * Bᴴ = 1) :
    IsQuestion (fun i => rot B (mask fun x => b x = i)) := by
  refine ⟨fun i => ⟨by simp [rot,Matrix.mul_assoc], by rw [rot_mul h, mask_mul _ _ (fun _ => id)]⟩,
    fun i j hij => ?_, ?_⟩
  · rw [rot_mul h]
    have he : (mask fun x => b x = i) * (mask fun x => b x = j) = 0 := by
      ext x y; rw [mask_left]; split
      next hx => simp [mask, diagonal_apply, hx, hij]
      · rfl
    simp [he,rot]
  · have he : (∑ i, mask fun x => b x = i) = 1 := by
      ext x y; by_cases hxy : x = y <;> simp [Matrix.sum_apply,mask, one_apply,hxy]
    simp only [rot, ← Matrix.sum_mul, ← Matrix.mul_sum, he, Matrix.mul_one,
      mul_eq_one_comm.mp h]
end

/-! ## Distinguishing two constant markers on the full space -/

def mass {X : Type} [Fintype X] (h : X → ℂ) := ∑ x, ‖h x‖^2
lemma mass_nn {X : Type} [Fintype X] (h : X → ℂ) : 0 ≤ mass h := by unfold mass; positivity
lemma sum_const_size {X : Type} [Fintype X] (x : ℝ) : ∑ _ : X, x = size X * x := by
  rw [sum_const, card_univ, nsmul_eq_mul]; rfl
section
variable {J A L : Type} [Fintype J] [Fintype A] [Fintype L]
  [DecidableEq J] [DecidableEq A] [DecidableEq L]
def sector (z : Arr J A) (q : Query A L) :=
  rot (W J q) (mask fun t => t.1 = z)
lemma sector_entry (z y t : Arr J A) (q : Query A L) (x u : Arr J L) :
    sector z q (y,x) (t,u) =
    if u = x + mixRows (y+t) q.1 then wave q y x z * wave q t u z else 0 := by
  unfold sector rot
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [mask_left, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq',
    mem_univ, ite_true, conjTranspose_apply, W, of_apply]
  have he : u + mixRows t q.1 = x + mixRows y q.1 ↔ u = x + mixRows (y+t) q.1 := by
    rw [mix_add', ← add_assoc]
    constructor
    · intro h; rw [← h, arr_cancel]
    · intro h; rw [h, arr_cancel]
  simp only [he]; split <;> simp [wave,mul_comm]
def corr (c : Arr J A) (f g : Arr J L → ℂ) (q : Query A L) :=
  ∑ x, star (f x) * g (x + mixRows c q.1) * bitSign (dot x (mixRows c q.2))
lemma corr_bound (c : Arr J A) (hc : ∃ k, (∑ j, c j k) = 1) (f g : Arr J L → ℂ)
    {δ : ℝ} (hp : 0 < δ) (hd : 1 ≤ δ^2 * size (L → F)) :
    (∑ q, ‖corr c f g q‖) ≤ size (Query A L) * δ * (mass f + mass g) := by
  have hs : size (L → F) * (∑ q, ‖corr c f g q‖^2) ≤ size (Query A L) * mass f * mass g := by
    rw [Fintype.sum_prod_type]
    simpa only [corr, dot, size, mass, Fintype.card_prod, Nat.cast_mul, sq] using
      shift_phase_moment c hc f g
  have hc' := sum_mul_sq_le_sq_mul_sq univ (fun _ : Query A L => (1:ℝ)) (fun q => ‖corr c f g q‖)
  simp only [one_mul, one_pow, sum_const_size] at hc'
  have hq := size_pos (Query A L)
  have hf := mass_nn f
  have hg := mass_nn g
  apply le_of_sq_le_sq _ (by positivity)
  refine hc'.trans ?_
  have hm : mass f * mass g ≤ (mass f + mass g)^2 := by nlinarith
  calc
    _ ≤ (size (Query A L) * 1 * ∑ q, ‖corr c f g q‖^2) * (δ^2 * size (L → F)) :=
      le_mul_of_one_le_right (by positivity) hd
    _ = size (Query A L) * δ^2 * (size (L → F) * ∑ q, ‖corr c f g q‖^2) := by ring
    _ ≤ size (Query A L) * δ^2 * (size (Query A L) * (mass f + mass g)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hs.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm hq.le)
    _ = _ := by ring

def stripe (h : Space J A L → ℂ) (y : Arr J A) (x : Arr J L) := h (y,x)
def blockVal (h : Space J A L → ℂ) (y t : Arr J A) (q : Query A L) (z : Arr J A) :=
  ∑ x, ∑ u, star (h (y,x)) * sector z q (y,x) (t,u) * h (t,u)
/-- A pair of marker rows contributes a correlation times two signs and the normalization.
Only the first sign depends on the sector label. -/
lemma block_eq (h : Space J A L → ℂ) (y t : Arr J A) (q : Query A L) (z : Arr J A) :
    blockVal h y t q z =
    ((size (Arr J A))⁻¹ : ℝ) * bitSign (dot (y+t) z) *
    bitSign (dot (mixRows (y+t) q.1) (mixRows t q.2)) *
    corr (y+t) (stripe h y) (stripe h t) q := by
  unfold blockVal corr
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [sector_entry, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ,
    ite_true, wave, stripe, ← scale_sq, mix_add' y t q.2, dot_add, dot_add', sign_add]
  ring

lemma block_bound (h : Space J A L → ℂ) (y t : Arr J A) (b c : A → F)
    {δ : ℝ} (hp : 0 < δ) (hd : 1 ≤ δ^2 * size (L → F)) :
    (∑ q, ‖blockVal h y t q (fun _ => b) - blockVal h y t q (fun _ => c)‖) ≤
      2 * (size (Arr J A))⁻¹ * (size (Query A L) * δ) *
        (mass (stripe h y) + mass (stripe h t)) := by
  have hm := size_pos (Arr J A)
  have hq := size_pos (Query A L)
  by_cases ho : ∃ k, (∑ j, (y+t) j k) = 1
  · have he (q : Query A L) (z) : ‖blockVal h y t q z‖ =
        (size (Arr J A))⁻¹ * ‖corr (y+t) (stripe h y) (stripe h t) q‖ := by
      rw [block_eq]; simp [abs_of_pos hm]
    calc
      _ ≤ ∑ q, 2 * (size (Arr J A))⁻¹ * ‖corr (y+t) (stripe h y) (stripe h t) q‖ := by
        refine sum_le_sum fun q _ => (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [he, he]; ring
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_assoc (2 * _)]
        exact mul_le_mul_of_nonneg_left (corr_bound _ ho _ _ hp hd) (by positivity)
  · have he (z : A → F) : dot (y+t) (fun _ => z) = 0 := by
      unfold dot
      rw [sum_comm]
      apply sum_eq_zero
      intro k _
      rw [← Finset.sum_mul, show (∑ j, (y+t) j k) = 0 by
        by_contra hn; exact ho ⟨k,fone hn⟩, zero_mul]
    simp only [block_eq, he, sub_self, norm_zero, sum_const_zero]
    have := mass_nn (stripe h y)
    have := mass_nn (stripe h t)
    positivity

def quad {X : Type} [Fintype X] (h : X → ℂ) (M : Matrix X X ℂ) :=
  ∑ x, ∑ y, star (h x) * M x y * h y
lemma quad_sector (h : Space J A L → ℂ) (z : Arr J A) (q : Query A L) :
    quad h (sector z q) = ∑ y, ∑ t, blockVal h y t q z := by
  simp only [quad, Fintype.sum_prod_type, blockVal]
  exact sum_congr rfl fun _ _ => sum_comm

lemma quad_bound (h : Space J A L → ℂ) (b c : A → F)
    {δ : ℝ} (hp : 0 < δ) (hd : 1 ≤ δ^2 * size (L → F)) :
    (∑ q, ‖quad h (sector (fun _ => b) q) - quad h (sector (fun _ => c) q)‖) ≤
      size (Query A L) * (4 * δ) * mass h := by
  simp only [quad_sector, ← sum_sub_distrib]
  let K := 2 * (size (Arr J A))⁻¹ * (size (Query A L) * δ)
  let n := fun y => mass (stripe h y)
  calc
    _ ≤ ∑ q, ∑ y, ∑ t, ‖blockVal h y t q (fun _ => b) - blockVal h y t q (fun _ => c)‖ :=
      sum_le_sum fun _ _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ y, ∑ t, K * (n y + n t) := by
      rw [sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun t _ => block_bound h y t b c hp hd
    _ = _ := by
      have he : (∑ y, n y) = mass h := by rw [mass, Fintype.sum_prod_type]; rfl
      simp only [← Finset.mul_sum, sum_add_distrib, sum_const_size, he]
      unfold K
      have hm := size_pos (Arr J A)
      field_simp
      ring
end

/-! ## From vector estimates to records and pure witnesses -/

section
variable {I X Q Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Q] [Fintype Y] {a : ℕ}

lemma trace_quad (B : Matrix X I ℂ) (P : Matrix X X ℂ) :
    (Bᴴ * P * B).trace = ∑ i, quad (fun x => B x i) P := by
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  simp only [diag_apply, Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply, quad]
  exact sum_comm
lemma trace_mass (B : Matrix X I ℂ) :
    (Bᴴ * B).trace.re = ∑ i, mass (fun x => B x i) := by
  simp only [Matrix.trace, Complex.re_sum, diag_apply, Matrix.mul_apply, conjTranspose_apply, mass,
    cnorm_sq, mul_comm (star _)]
/-- Factor a positive effect and apply the vector bound to each lifted column. -/
lemma compress_bound (V : Matrix X I ℂ) (hv : Vᴴ * V = 1) (P R : Q → Matrix X X ℂ)
    (k : ℝ) (h : ∀ f, (∑ q, ‖quad f (P q) - quad f (R q)‖) ≤ k * mass f)
    {M : Matrix I I ℂ} (hm : M.PosSemidef) :
    (∑ q, |born (Vᴴ * P q * V) M - born (Vᴴ * R q * V) M|) ≤ k * M.trace.re := by
  obtain ⟨B,rfl⟩ := factor hm
  let C := V * Bᴴ
  have he (T : Matrix X X ℂ) : born (Vᴴ * T * V) (Bᴴ * B) =
      (∑ i, quad (fun x => C x i) T).re := by
    rw [← trace_quad, born, ← Matrix.mul_assoc, trace_mul_cycle]
    simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have ht : (Bᴴ * B).trace = (Cᴴ * C).trace := by
    unfold C
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
        hv, Matrix.one_mul, trace_mul_comm]
  simp only [he, ← Complex.sub_re, ← sum_sub_distrib, ht, trace_mass, Finset.mul_sum]
  calc
    _ ≤ ∑ q, ∑ i, ‖quad (fun x => C x i) (P q) - quad (fun x => C x i) (R q)‖ :=
      sum_le_sum fun _ _ => (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
    _ ≤ _ := by rw [sum_comm]; exact sum_le_sum fun i _ => h _

def ensemble (B : Matrix I I ℂ) (s : Finset I) : Matrix I I ℂ :=
  (s.card : ℝ)⁻¹ • rot B (mask fun i => i ∈ s)
lemma rot_prep {B : Matrix I I ℂ} (h : B * Bᴴ = 1) (s : Finset I) (hs : s.Nonempty)
    (b : I → Fin a) (j : Fin a) (hj : ∀ i ∈ s, b i = j) :
    IsPreparation (ensemble B s) ∧ born (ensemble B s) (rot B (mask fun i => b i = j)) = 1 := by
  have hp : (mask fun i => i ∈ s).PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i; split <;> simp
  have ht : (ensemble B s).trace = 1 := by
    unfold ensemble rot
    rw [trace_smul, trace_mul_cycle, h, Matrix.one_mul, mask, trace_diagonal, Complex.real_smul]
    simp [(card_pos.mpr hs).ne']
  refine ⟨⟨(hp.conjTranspose_mul_mul_same B).smul (by positivity),ht⟩, ?_⟩
  rw [born, trace_mul_comm, ensemble, Matrix.mul_smul, rot_mul h, mask_mul _ _ hj]
  change (ensemble B s).trace.re = 1
  rw [ht, Complex.one_re]

lemma pure_select {B : Matrix I I ℂ} (h : B * Bᴴ = 1) (s : Finset I) (hs : s.Nonempty)
    (b : I → Fin a) (j : Fin a) (hj : ∀ i ∈ s, b i = j)
    (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ) (q : Q) (u : ℝ)
    (hu : recordProb M d (ensemble B s) q {j} < u) :
    ∃ ρ, IsPreparation ρ ∧ ρ * ρ = ρ ∧ born ρ (rot B (mask fun i => b i = j)) = 1 ∧
      recordProb M d ρ q {j} < u := by
  have he : (∑ i ∈ s, ensemble B {i}) = rot B (mask fun i => i ∈ s) := by
    simp only [ensemble, card_singleton, Nat.cast_one, inv_one, one_smul, rot,
      ← Matrix.sum_mul, ← Matrix.mul_sum]
    congr 2
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.sum_apply,mask,hxy]
  have hh : (∑ i ∈ s, recordProb M d (ensemble B {i}) q {j}) < ∑ _ ∈ s, u := by
    have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
    simp only [recordProb, sum_singleton, born, sum_const, nsmul_eq_mul] at hu ⊢
    rw [sum_comm]
    simp only [← Finset.sum_mul, ← Complex.re_sum, ← trace_sum, he]
    simp only [ensemble, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
      mul_assoc, ← Finset.mul_sum] at hu
    exact (inv_mul_lt_iff₀ hp).mp hu
  obtain ⟨i,hi,hlt⟩ := exists_lt_of_sum_lt hh
  obtain ⟨hp,hb⟩ := rot_prep h {i} (singleton_nonempty _) b j (by simpa using hj i hi)
  refine ⟨_, hp, ?_, hb,hlt⟩
  simp only [ensemble, card_singleton, Nat.cast_one, inv_one, one_smul, rot_mul h,
    mask_mul _ _ (fun _ => id)]

lemma record_limit [Nonempty Q] (ha : 2 ≤ a) (γ : ℝ) (U : Q → Matrix I I ℂ)
    (hu : ∀ q, U q * (U q)ᴴ = 1) (s : Fin a → Finset I) (b : I → Fin a)
    (hs : ∀ j, (s j).Nonempty) (hb : ∀ j i, i ∈ s j → b i = j)
    (k : ℝ) (hk : k * size I < size Q * γ)
    (h : ∀ (j l : Fin a) (N : Matrix I I ℂ), N.PosSemidef →
      (∑ q, |born (ensemble (U q) (s j)) N - born (ensemble (U q) (s l)) N|) ≤ k * N.trace.re)
    (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ) (hr : IsRecord M d) :
    (∑ q, ∑ j, recordProb M d (ensemble (U q) (s j)) q {j}) <
      (Fintype.card Q : ℝ) * (a : ℝ) * (1 / (a : ℝ) + γ) ∧
    ∃ q j ρ, IsPreparation ρ ∧ ρ * ρ = ρ ∧ born ρ (rot (U q) (mask fun i => b i = j)) = 1 ∧
      1 - 1 / (a : ℝ) - γ <
      |recordProb M d ρ q {j} - eventProb ρ (fun t => rot (U q) (mask fun i => b i = t)) {j}| := by
  have : NeZero a := ⟨by omega⟩
  let l : Fin a := ⟨0,by omega⟩
  let p := fun q j => ensemble (U q) (s j)
  let v := fun q j => recordProb M d (p q j) q {j}
  let w := fun q j => recordProb M d (p q l) q {j}
  have hw (q) : ∑ j, w q j = 1 := by
    simp only [w,recordProb,sum_singleton]
    rw [sum_comm]
    simp only [← Finset.mul_sum,hr.2.2.2, mul_one]
    exact born_sum (rot_prep (hu q) _ (hs l) b l (hb l)).1 hr.2.1
  have hj (j) : (∑ q, (v q j - w q j)) < size Q * γ := by
    simp only [v,w,recordProb,sum_singleton,← sum_sub_distrib, ← sub_mul]
    rw [sum_comm]
    refine lt_of_le_of_lt ?_ hk
    have ht : size I = ∑ y, (M y).trace.re := by
      rw [← Complex.re_sum, ← trace_sum,hr.2.1,trace_one,Complex.natCast_re]; rfl
    rw [ht, Finset.mul_sum]
    refine sum_le_sum fun y _ => le_trans (sum_le_sum fun q _ => ?_) (h j l _ (hr.1 y))
    have hd := hr.2.2.1 y q j
    exact le_trans (le_abs_self _) (by rw [abs_mul, abs_of_nonneg hd.1];
                                        exact mul_le_of_le_one_right (abs_nonneg _) hd.2)
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ht : (∑ q, ∑ j, v q j) < (Fintype.card Q : ℝ) * a * (1/(a:ℝ) + γ) := by
    have he := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin a)) (fun j _ => hj j)
    rw [sum_comm] at he
    simp only [sum_sub_distrib, hw, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, size] at he
    refine lt_of_lt_of_eq (sub_lt_iff_lt_add.mp he) ?_
    field_simp; ring
  refine ⟨ht, ?_⟩
  have hex : ∃ q j, v q j < 1/(a:ℝ) + γ := by
    by_contra! hn
    have he := sum_le_sum (s := univ) fun q _ => sum_le_sum (s := univ) fun j _ => hn q j
    simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin, ← mul_assoc] at he
    exact ht.not_ge he
  obtain ⟨q,j,hj'⟩ := hex
  obtain ⟨ρ,hρ,hi,hc,hl⟩ := pure_select (hu q) _ (hs j) b j (hb j) M d q _ hj'
  refine ⟨q,j,ρ,hρ,hi,hc,?_⟩
  rw [eventProb, sum_singleton,hc]
  exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
end

/-! ## Binary symmetries and the isometry of orbit indicators -/

section
variable {J A L : Type} [Fintype J]
def form (x y : J → F) := ∑ j, x j * y j
def SymmG (J : Type) [Fintype J] :=
  {g : Equiv.Perm (J → F) // (∀ x y, g (x+y) = g x + g y) ∧
    (∀ x y, form (g x) (g y) = form x y) ∧ ∀ a, g (fun _ => a) = fun _ => a}
instance : Fintype (SymmG J) := by classical unfold SymmG; exact Fintype.ofFinite _
def identG : SymmG J := ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
instance : Nonempty (SymmG J) := ⟨identG⟩
def compG (g h : SymmG J) : SymmG J :=
  ⟨g.val.trans h.val, by simp [g.property.1,h.property.1,g.property.2.1,h.property.2.1,
    g.property.2.2,h.property.2.2]⟩
def invG (g : SymmG J) : SymmG J :=
  ⟨g.val.symm, by
    refine ⟨fun x y => g.val.injective ?_,fun x y => ?_,fun a => g.val.injective ?_⟩
    · simp [g.property.1]
    · rw [← g.property.2.1]; simp
    · simp [g.property.2.2]⟩

def act (g : SymmG J) (y : Arr J A) : Arr J A := fun j a => g.val (fun i => y i a) j
@[simp] lemma act_const (g : SymmG J) (w : A → F) :
    act g (fun _ => w) = fun _ => w := by funext j a; simp [act,g.property.2.2]
lemma act_add (g : SymmG J) (x y : Arr J A) : act g (x+y) = act g x + act g y := by
  funext j a
  exact congrFun (g.property.1 (fun i => x i a) (fun i => y i a)) j
lemma act_inj (g : SymmG J) : Function.Injective (act (A := A) g) := by
  intro x y h
  funext j a
  exact congrFun (g.val.injective (a₁ := fun i => x i a) (a₂ := fun i => y i a)
    (funext fun i => congrFun (congrFun h i) a)) j
lemma act_dot [Fintype A] (g : SymmG J) (x y : Arr J A) :
    dot (act g x) (act g y) = dot x y := by
  unfold dot
  rw [sum_comm, sum_comm (f := fun j a => x j a * y j a)]
  exact sum_congr rfl fun a _ => g.property.2.1 (fun i => x i a) (fun i => y i a)
lemma act_mix [Fintype A] (g : SymmG J) (y : Arr J A) (p : Arr A L) :
    mixRows (act g y) p = act g (mixRows y p) := by
  let f : (J → F) →+ (J → F) := ⟨⟨g.val,g.property.2.2 0⟩,g.property.1⟩
  funext j l
  have he : (fun i => mixRows y p i l) = ∑ a, fun i => y i a * p a l := by
    funext i; simp [mixRows,Finset.sum_apply]
  change (∑ a, act g y j a * p a l) = f (fun i => mixRows y p i l) j
  rw [he,map_sum,Finset.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : p a l = 0
  · simp [h,show (fun _ : J => (0:F)) = 0 by rfl]
  · simp [fone h]; rfl

def move (g : SymmG J) : Equiv.Perm (Space J A L) where
  toFun u := (act g u.1, act g u.2)
  invFun u := (act (invG g) u.1, act (invG g) u.2)
  left_inv u := by ext <;> simp [act,invG]
  right_inv u := by ext <;> simp [act,invG]
lemma W_move [Fintype A] [Fintype L] [DecidableEq J] [DecidableEq A] [DecidableEq L]
    (g : SymmG J) (q : Query A L) (x y : Space J A L) :
    W J q (move g x) (move g y) = W J q x y := by
  simp only [W,of_apply,move,Equiv.coe_fn_mk,wave,act_mix,← act_add,act_dot,(act_inj g).eq_iff]

def orbitRel (J A L : Type) [Fintype J] : Setoid (Space J A L) where
  r x y := ∃ g : SymmG J, move g x = y
  iseqv := by
    refine ⟨fun x => ⟨identG,rfl⟩, ?_, ?_⟩
    · rintro x _ ⟨g,rfl⟩; exact ⟨invG g,(move g).symm_apply_apply x⟩
    · rintro x _ _ ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨compG g h,rfl⟩
abbrev Orb (J A L : Type) [Fintype J] := Quotient (orbitRel J A L)
def cl (u : Space J A L) : Orb J A L := Quotient.mk _ u
lemma cl_eq (x y : Space J A L) : cl x = cl y ↔ ∃ g : SymmG J, move g x = y :=
  Quotient.eq
@[simp] lemma cl_move (g : SymmG J) (x : Space J A L) : cl (move g x) = cl x :=
  ((cl_eq _ _).2 ⟨g,rfl⟩).symm
lemma cl_onto : Function.Surjective (cl (J := J) (A := A) (L := L)) :=
  Quotient.mk_surjective
end
section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I]
def fiber (f : X → I) (i : I) := univ.filter fun x => f x = i
/-- One unit column per fibre, with disjoint supports. -/
def liftV (f : X → I) : Matrix X I ℂ := Matrix.of fun x i =>
  if f x = i then scale (fiber f i) else 0
lemma lift_iso {f : X → I} (h : Function.Surjective f) :
    (liftV f)ᴴ * liftV f = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases he : i = j
  · subst j
    obtain ⟨x,hx⟩ := h i
    have : Nonempty (fiber f i) := ⟨⟨x,by simp [fiber,hx]⟩⟩
    simp only [conjTranspose_apply,liftV,of_apply,apply_ite star,scale_star,star_zero,
      ite_mul,zero_mul,mul_ite,mul_zero,ite_true, filter_filter,and_self,← sum_filter,sum_const,nsmul_eq_mul]
    have hc := scale_card (fiber f i)
    rw [Fintype.card_coe, mul_comm _ (↑(fiber f i).card : ℂ)] at hc
    exact hc
  · rw [ite_eq_right he]
    apply sum_eq_zero
    intro x _
    by_cases hi : f x = i <;> simp [liftV,hi,he]
lemma lift_range {f : X → I} (h : Function.Surjective f) (B : Matrix X I ℂ)
    (hb : ∀ x y, f x = f y → ∀ i, B x i = B y i) :
    liftV f * ((liftV f)ᴴ * B) = B := by
  choose t ht using (show ∀ i, ∃ x, f x = i from h)
  let C : Matrix I I ℂ := Matrix.of fun i j => B (t i) j / scale (fiber f i)
  have he : liftV f * C = B := by
    ext x j
    have : Nonempty (fiber f (f x)) := ⟨⟨x,by simp [fiber]⟩⟩
    have hn : scale (fiber f (f x)) ≠ 0 := by
      have hh := scale_card (fiber f (f x))
      intro hz; simp [hz] at hh
    simp [Matrix.mul_apply,liftV,C,ite_mul,hb (t (f x)) x (ht _) j]
    field_simp
  rw [← he, ← Matrix.mul_assoc (liftV f)ᴴ, lift_iso h, Matrix.one_mul]
lemma lift_mask [DecidableEq X] (f : X → I) (p : X → Prop) (t : I → Prop)
    [DecidablePred p] [DecidablePred t] (h : ∀ x, p x ↔ t (f x)) :
    mask p * liftV f = liftV f * mask t := by
  ext x i
  rw [mask_left,mask_right]
  by_cases he : f x = i <;> simp [liftV,h,he]
end

/-! ## Compressed decoding and the constant-marker sectors -/

section
variable {J A L : Type} [Fintype J] [Fintype A] [Fintype L]
  [DecidableEq J] [DecidableEq A] [DecidableEq L]
instance orbFin : Fintype (Orb J A L) := by classical exact Fintype.ofSurjective _ cl_onto
instance orbDec : DecidableEq (Orb J A L) := Classical.typeDecidableEq _
instance orbNonempty : Nonempty (Orb J A L) := ⟨cl (0,0)⟩
abbrev V0 (J A L : Type) [Fintype J] [Fintype A] [Fintype L]
    [DecidableEq J] [DecidableEq A] [DecidableEq L] :=
  liftV (cl (J := J) (A := A) (L := L))
lemma Viso : (V0 J A L)ᴴ * V0 J A L = 1 := lift_iso cl_onto
lemma Vinv (g : SymmG J) (x : Space J A L) (i) :
    V0 J A L (move g x) i = V0 J A L x i := by simp [V0,liftV]
/-- The decoder in the orbit basis. The identity in decode shows that compression loses no mass. -/
def U0 (J : Type) [Fintype J] [DecidableEq J] (q : Query A L) :=
  (V0 J A L)ᴴ * (W J q * V0 J A L)
lemma decode_inv (q : Query A L) (g : SymmG J) (x : Space J A L) (i) :
    (W J q * V0 J A L) (move g x) i = (W J q * V0 J A L) x i := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  exact Fintype.sum_equiv (move g) _ _ fun y => by rw [W_move,Vinv]
lemma decode (q : Query A L) : V0 J A L * U0 J q = W J q * V0 J A L := by
  apply lift_range cl_onto
  intro x y he
  obtain ⟨g,rfl⟩ := (cl_eq x y).mp he
  exact fun i => (decode_inv q g x i).symm
lemma Uunit (q : Query A L) : U0 J q * (U0 J q)ᴴ = 1 := by
  apply mul_eq_one_comm.mp
  have he := congrArg (fun B => Bᴴ * B) (decode (J := J) q)
  simp only [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (V0 J A L)ᴴ (V0 J A L),
    ← Matrix.mul_assoc (W J q)ᴴ (W J q),Viso,W_cols,Matrix.one_mul] at he
  exact he

def cells (J L : Type) [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    (w : A → F) : Finset (Orb J A L) := univ.image fun x => cl (fun _ => w,x)
lemma cells_ne (w : A → F) : (cells J L w).Nonempty := ⟨cl (fun _ => w,0),mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
lemma in_cells (x : Space J A L) (w : A → F) :
    cl x ∈ cells J L w ↔ x.1 = fun _ => w := by
  constructor
  · intro hx
    obtain ⟨y,_,hy⟩ := mem_image.mp hx
    obtain ⟨g,rfl⟩ := (cl_eq _ _).mp hy
    exact act_const g w
  · intro hx
    exact mem_image.mpr ⟨x.2,mem_univ _,by rw [← hx]⟩
@[simp] lemma cl_out (i : Orb J A L) : cl i.out = i := Quotient.out_eq _
lemma change_cell (i : Orb J A L) (w : A → F) :
    ∃ g : SymmG J, act g i.out.2 = (cl (fun _ => w,i.out.2)).out.2 := by
  obtain ⟨g,hg⟩ := (cl_eq _ _).mp (cl_out (cl (fun _ => w,i.out.2))).symm
  exact ⟨g,congrArg Prod.snd hg⟩
lemma cell_back (b c : A → F) (i : Orb J A L) (hi : i ∈ cells J L b) :
    cl (fun _ => b,(cl (fun _ => c,i.out.2)).out.2) = i := by
  have he := (in_cells i.out b).mp (by rwa [cl_out])
  refine Eq.trans ?_ (cl_out i)
  obtain ⟨g,hg⟩ := change_cell i c
  exact ((cl_eq i.out (fun _ => b,(cl (fun _ => c,i.out.2)).out.2)).mpr
    ⟨g,Prod.ext (by change act g i.out.1 = _; rw [he,act_const]) hg⟩).symm
lemma cells_card (b c : A → F) : (cells J L b).card = (cells J L c).card := by
  refine card_bij' (fun i _ => cl (fun _ => c,i.out.2)) (fun i _ => cl (fun _ => b,i.out.2))
    ?_ ?_ (cell_back b c) (cell_back c b)
  all_goals intro i _; rw [in_cells]
lemma dim_bound (b : A → F) :
    size (Orb J A L) ≤ size (Arr J A) * size (SymmG J) * (cells J L b).card := by
  let f := fun t : SymmG J × ↥(cells J L b) => act t.1 t.2.val.out.2
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g,hg⟩ := (cl_eq _ _).mp (cl_out (cl (fun _ => b,x)))
    exact ⟨(g,⟨cl (fun _ => b,x),by rw [in_cells]⟩),congrArg Prod.snd hg⟩
  have hh := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_prod,Fintype.card_coe] at hh
  have ht := Fintype.card_le_of_surjective (cl (J := J) (A := A) (L := L)) cl_onto
  unfold Space at ht
  rw [Fintype.card_prod] at ht
  unfold size
  rw [mul_assoc]
  exact_mod_cast ht.trans (Nat.mul_le_mul_left _ hh)
lemma decode_mask (q : Query A L) (p : Space J A L → Prop) (t : Orb J A L → Prop)
    [DecidablePred p] [DecidablePred t] (h : ∀ x, p x ↔ t (cl x)) :
    (V0 J A L)ᴴ * rot (W J q) (mask p) * V0 J A L = rot (U0 J q) (mask t) := by
  let V := V0 J A L
  have he : mask p * V = V * mask t := lift_mask cl p t h
  calc
    _ = (W J q * V)ᴴ * (mask p * (W J q * V)) := by
      simp only [V,rot,conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by
      change (W J q * V0 J A L)ᴴ * (mask p * (W J q * V0 J A L)) = _
      rw [← decode,conjTranspose_mul,← Matrix.mul_assoc (mask p),he]
      unfold V
      simp only [rot,Matrix.mul_assoc,← Matrix.mul_assoc (V0 J A L)ᴴ (V0 J A L),Viso,Matrix.one_mul]
lemma ens_bound (b c : A → F) {δ : ℝ} (hp : 0 < δ) (hd : 1 ≤ δ^2 * size (L → F))
    (M : Matrix (Orb J A L) (Orb J A L) ℂ) (hm : M.PosSemidef) :
    (∑ q, |born (ensemble (U0 J q) (cells J L b)) M - born (ensemble (U0 J q) (cells J L c)) M|) ≤
      ((cells J L c).card : ℝ)⁻¹ * (size (Query A L) * (4 * δ)) * M.trace.re := by
  have he (w : A → F) (q : Query A L) :
      born (ensemble (U0 J q) (cells J L w)) M =
        ((cells J L c).card : ℝ)⁻¹ * born ((V0 J A L)ᴴ * sector (J := J) (fun _ => w) q * V0 J A L) M := by
    unfold sector
    rw [decode_mask q _ (fun i => i ∈ cells J L w) (fun x => (in_cells x w).symm)]
    simp only [ensemble,born,Matrix.smul_mul,trace_smul,Complex.real_smul, Complex.re_ofReal_mul,
      cells_card (J := J) (L := L) w c]
  simp only [he,← mul_sub,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (cells J L c).card),← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (compress_bound _ Viso _ _ _ (fun f => quad_bound f b c hp hd) hm)
    (by positivity)
end

/-! ## Four-slot transformations and the local error -/

section
variable {J : Type} [Fintype J] [DecidableEq J]
def flip4 (s : Finset J) (x : J → F) (j : J) := x j + if j ∈ s then ∑ k ∈ s, x k else 0
lemma flip4_sum {s : Finset J} (hs : s.card = 4) (x : J → F) :
    ∑ j ∈ s, flip4 s x j = ∑ j ∈ s, x j := by
  have hf (a : F) : (4:ℕ) • a = 0 := by revert a; decide
  simp only [flip4,sum_add_distrib]
  rw [sum_congr (s₁ := s) (s₂ := s) (f := fun j => if j ∈ s then ∑ k ∈ s, x k else 0)
    (g := fun _ => ∑ k ∈ s, x k) rfl (fun j hj => by simp [hj]),sum_const,hs,hf,add_zero]
def transv (s : Finset J) (hs : s.card = 4) : SymmG J := by
  have hi : Function.Involutive (flip4 s) := by
    intro x; funext j
    rw [flip4, flip4_sum hs,flip4,add_assoc,ff,add_zero]
  refine ⟨hi.toPerm, ?_, ?_, ?_⟩
  · intro x y; funext j
    change flip4 s (x+y) j = flip4 s x j + flip4 s y j
    by_cases hj : j ∈ s <;> simp [flip4,hj,sum_add_distrib]
    abel
  · intro x y
    change form (flip4 s x) (flip4 s y) = _
    have he (x y : J → F) : form (flip4 s x) y = form x y + (∑ k ∈ s, x k) * (∑ k ∈ s, y k) := by
      simp [form,flip4,add_mul,ite_mul,sum_add_distrib,Finset.mul_sum]
    have hc (x y : J → F) : form x y = form y x := by simp [form,mul_comm]
    rw [he,flip4_sum hs,hc x,he,hc y x,mul_comm (∑ k ∈ s, y k),add_assoc,ff,add_zero]
  · intro a; funext j
    change flip4 s (fun _ => a) j = a
    have hf (z : F) : (4:ℕ) • z = 0 := by revert z; decide
    simp [flip4,hs,hf]
def permG (π : Equiv.Perm J) : SymmG J :=
  ⟨⟨fun x j => x (π j),fun x j => x (π.symm j),by intro x; ext; simp,by intro x; ext; simp⟩,
    fun _ _ => rfl,fun x y => Equiv.sum_comp π (fun j => x j * y j),fun _ => rfl⟩
end

abbrev Slot (s : ℕ) := Option (Bool × Fin s)
abbrev Slots (r s : ℕ) := Fin r × Slot s
section
variable {r s : ℕ} {A L : Type}
def four (i : Fin r) (j : Slots r s) (u : Fin s × Fin s) : Finset (Slots r s) :=
  {j,(i,none),(i,some (false,u.1)),(i,some (true,u.2))}
lemma four_card (i : Fin r) (j : Slots r s) (u : Fin s × Fin s) (hj : j.1 ≠ i) :
    (four i j u).card = 4 := by
  obtain ⟨j,k⟩ := j
  change j ≠ i at hj
  simp [four,hj]
def bad (i : Fin r) (j : Slots r s) (b : A → F) (x : Space (Slots r s) A L) : Prop :=
  (∀ k, x.1 (i,k) = b) ∧ x.1 j ≠ b
/-- Inside a constant block, the three selected slots take the marker word from the outside slot. -/
lemma pattern (i : Fin r) (j : Slots r s) (b : A → F) (x : Space (Slots r s) A L)
    (hx : bad i j b x) (hj : j.1 ≠ i) (u : Fin s × Fin s) (k : Slot s) :
    (move (transv (four i j u) (four_card i j u hj)) x).1 (i,k) ≠ b ↔
      (i,k) ∈ four i j u := by
  have he : (move (transv (four i j u) (four_card i j u hj)) x).1 (i,k) =
      if (i,k) ∈ four i j u then x.1 j else b := by
    funext a
    change flip4 (four i j u) (fun l => x.1 l a) (i,k) = _
    rw [flip4,hx.1]
    obtain ⟨j,t⟩ := j
    change j ≠ i at hj
    split
    next h =>
      simp [four,hj,hx.1,ff]
      rw [add_left_comm, ff, add_zero]
    next h => simp
  rw [he]
  split <;> simp_all [hx.2]

lemma disjoint_bad (i : Fin r) (j : Slots r s) (b : A → F) (hj : j.1 ≠ i)
    (x y : Space (Slots r s) A L) (hx : bad i j b x) (hy : bad i j b y)
    (u v : Fin s × Fin s)
    (he : move (transv (four i j u) (four_card i j u hj)) x =
          move (transv (four i j v) (four_card i j v hj)) y) : u = v := by
  have h (k : Slot s) : (i,k) ∈ four i j u ↔ (i,k) ∈ four i j v := by
    rw [← pattern i j b x hx hj u,← pattern i j b y hy hj v,he]
  obtain ⟨j,t⟩ := j
  change j ≠ i at hj
  exact Prod.ext (by simpa [four,hj.symm] using h (some (false,u.1)))
    (by simpa [four,hj.symm] using h (some (true,u.2)))
end

section
open Classical
/-- Disjoint images under measure-preserving permutations bound the mass of Z. -/
lemma packing {X U : Type} [Fintype X] [Fintype U] (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1)
    (Z : X → Prop) (g : U → Equiv.Perm X) (hg : ∀ u x, p (g u x) = p x)
    (hd : ∀ x y, Z x → Z y → ∀ u v, g u x = g v y → u = v) :
    size U * (∑ x, if Z x then p x else 0) ≤ 1 := by
  have he (u : U) : (∑ x, if Z ((g u).symm x) then p x else 0) =
      ∑ x, if Z x then p x else 0 := by
    symm
    exact Fintype.sum_equiv (g u) _ _ fun x => by simp [hg]
  rw [← sum_const_size]
  refine le_trans (le_of_eq (sum_congr rfl (fun u _ => (he u).symm))) ?_

  rw [sum_comm,← ht]
  apply sum_le_sum
  intro x _
  by_cases h : ∃ u, Z ((g u).symm x)
  · obtain ⟨u,hu⟩ := h
    rw [sum_eq_single u]
    · simp [hu]
    · intro v _ hv
      exact ite_eq_right (fun hz => hv (hd _ _ hz hu v u (by simp)))
    · simp
  · push Not at h
    simpa [h] using hp x

variable {r s a : ℕ} {J L : Type}
def code (b : Fin a) : Fin a → F := fun i => if i = b then 1 else 0
def ans (d : Fin a) (y : Arr J (Fin a)) : Fin a :=
  if h : ∃ b, y = fun _ => code b then h.choose else d
lemma ans_code [Nonempty J] (d b : Fin a) :
    ans d (fun _ : J => code b) = b := by
  have h : ∃ c, (fun _ : J => code b) = fun _ => code c := ⟨b,rfl⟩
  rw [ans,dite_eq_left h]
  have he := congrFun (congrFun h.choose_spec (Classical.arbitrary J)) b
  by_contra hn
  simp [code,Ne.symm hn] at he
lemma ans_move [Fintype J] (d : Fin a) (g : SymmG J) (y : Arr J (Fin a)) :
    ans d (act g y) = ans d y := by
  by_cases h : ∃ b, y = fun _ => code b
  · obtain ⟨b,rfl⟩ := h; rw [act_const]
  · have hn : ¬ ∃ b, act g y = fun _ => code b := by
      rintro ⟨b,hb⟩
      exact h ⟨b,act_inj g (hb.trans (act_const _ _).symm)⟩
    rw [ans,ans,dite_eq_right hn,dite_eq_right h]
def answer [Fintype J] (d : Fin a) (i : Orb J (Fin a) L) := ans d i.out.1
lemma answer_cl [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] (d : Fin a) (x : Space J (Fin a) L) :
    answer d (cl x) = ans d x.1 := by
  obtain ⟨g,hg⟩ := (cl_eq _ _).mp (cl_out (cl x)).symm
  unfold answer
  rw [← hg]; exact ans_move d g x.1
lemma mismatch (d : Fin a) (i : Fin r) (x : Space (Slots r s) (Fin a) L)
    (h : ans d (fun k => x.1 (i,k)) ≠ ans d x.1) :
    ∃ b j, bad i j (code b) x := by
  have : Nonempty (Slots r s) := ⟨(i,none)⟩
  have hn : ¬∃ b, x.1 = fun _ => code b := by
    rintro ⟨b,hb⟩
    apply h; simp [hb,ans_code]
  rw [show ans d x.1 = d by rw [ans, dite_eq_right hn]] at h
  unfold ans at h
  split at h
  next he =>
    obtain ⟨b,hb⟩ := he
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (show x.1 ≠ fun _ => code b from fun e => hn ⟨b,e⟩)
    exact ⟨b,j,fun k => congrFun hb k,hj⟩
  · contradiction

lemma local_bad [Fintype L] [DecidableEq L] (d : Fin a) (i : Fin r)
    (p : Space (Slots r s) (Fin a) L → ℝ)
    (hp : ∀ x, 0 ≤ p x) (ht : ∑ x, p x = 1) (hg : ∀ g x, p (move g x) = p x)
    {ε : ℝ} (hs : (a : ℝ) * (r * (2 * (s : ℝ) + 1)) < (s : ℝ)^2 * ε) :
    (∑ x, if ans d (fun k => x.1 (i,k)) = ans d x.1 then 0 else p x) < ε := by
  let z := fun (b : Fin a) (j : Slots r s) x => if bad i j (code b) x then p x else 0
  have hz b j x : 0 ≤ z b j x := by unfold z; split <;> simp [hp]
  have he b (j : Slots r s) : (s : ℝ)^2 * (∑ x, z b j x) ≤ 1 := by
    by_cases hj : j.1 = i
    · obtain ⟨j,k⟩ := j
      change j = i at hj; subst j
      have hno (x : Space (Slots r s) (Fin a) L) : ¬ bad i (i,k) (code b) x := fun h => h.2 (h.1 k)
      simp [z,hno]
    · simpa only [size,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq,z] using
        packing p hp ht (bad i j (code b)) (fun u => move (transv _ (four_card i j u hj)))
          (fun u => hg _) (disjoint_bad i j (code b) hj)
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (s:ℝ))
  refine lt_of_le_of_lt ?_ hs
  calc
    _ ≤ (s:ℝ)^2 * ∑ x, ∑ b, ∑ j, z b j x := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum fun x _ => ?_
      split
      · exact sum_nonneg fun b _ => sum_nonneg fun j _ => hz b j x
      next h =>
        obtain ⟨b,j,hj⟩ := mismatch d i x h
        refine le_trans ?_ (single_le_sum (f := fun b => ∑ j, z b j x)
          (fun b _ => sum_nonneg fun j _ => hz b j x) (mem_univ b))
        refine le_trans ?_ (single_le_sum (f := fun j => z b j x) (fun j _ => hz b j x) (mem_univ j))
        simp [z,hj]
    _ ≤ ∑ _ : Fin a, ∑ _ : Slots r s, (1:ℝ) := by
      rw [sum_comm, Finset.mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm,Finset.mul_sum]
      exact sum_le_sum fun j _ => he b j
    _ = _ := by simp [Slots,Slot]
end

/-! ## Factorization across parts -/

section
variable {r : ℕ} {B : Type} [Fintype B] [DecidableEq B]
def tens (R : Fin r → Matrix B B ℂ) : Matrix (Fin r → B) (Fin r → B) ℂ :=
  Matrix.of fun x y => ∏ i, R i (x i) (y i)
lemma tens_mul (P R : Fin r → Matrix B B ℂ) :
    tens P * tens R = tens (fun i => P i * R i) := by
  ext x y
  simp only [Matrix.mul_apply,tens,of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin r => B)
    (fun i b => P i (x i) b * R i b (y i))).symm
lemma tens_star (R : Fin r → Matrix B B ℂ) :
    (tens R)ᴴ = tens (fun i => (R i)ᴴ) := by
  ext x y; simp [tens]
lemma tens_mask (i : Fin r) (p : B → Prop) [DecidablePred p] :
    (mask fun x : Fin r → B => p (x i)) = tens (fun j => if j = i then mask p else 1) := by
  ext x y
  by_cases h : x = y
  · subst y
    rw [tens,of_apply,prod_eq_single i]
    · simp [mask]
    · intro j _ hj; simp [hj]
    · simp
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    simp only [mask,diagonal_apply, h, tens,of_apply]
    symm
    exact prod_eq_zero (mem_univ j) (by split <;> simp [one_apply,hj])
lemma tens_local (R : Matrix B B ℂ) (hr : Rᴴ * R = 1) (i : Fin r) (p : B → Prop)
    [DecidablePred p] :
    rot (tens fun _ : Fin r => R) (mask fun x => p (x i)) = onPart i (rot R (mask p)) := by
  rw [rot,tens_mask,tens_star,tens_mul,tens_mul]
  ext x y
  simp only [tens,onPart,of_apply]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j = i <;> simp [h,hr,rot,one_apply]
end

section
variable {r : ℕ} {H A L : Type} [Fintype H] [Fintype A] [Fintype L]
  [DecidableEq H] [DecidableEq A] [DecidableEq L]
def flatten (r : ℕ) (H A L : Type) :
    (Fin r → Space H A L) ≃ Space (Fin r × H) A L where
  toFun x := (fun j => (x j.1).1 j.2, fun j => (x j.1).2 j.2)
  invFun x i := (fun k => x.1 (i,k), fun k => x.2 (i,k))
  left_inv _ := rfl
  right_inv _ := rfl
lemma sign_sum {X : Type} (s : Finset X) (f : X → F) :
    bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign]
  | @insert a s h ih => rw [sum_insert h,prod_insert h,sign_add,ih]
lemma scale_slot : scale (Arr (Fin r × H) A) = scale (Arr H A) ^ r := by
  have he (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (x ^ r) = Real.sqrt x ^ r := by
    induction r with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  simp [scale,size,Arr,pow_mul, mul_comm r]
  rw [he _ (by positivity),Complex.ofReal_pow]
lemma W_tensor (q : Query A L) :
    (W (Fin r × H) q).submatrix (flatten r H A L) (flatten r H A L) =
    tens (fun _ => W H q) := by
  ext x y
  let e := flatten r H A L
  have he : (e x).2 = (e y).2 + mixRows (e y).1 q.1 ↔
      ∀ i, (x i).2 = (y i).2 + mixRows (y i).1 q.1 := by
    constructor
    · intro h i; funext k; exact congrFun h (i,k)
    · intro h; funext j; exact congrFun (h j.1) j.2
  rw [submatrix_apply, W, of_apply, tens,of_apply]
  by_cases h : ∀ i, (x i).2 = (y i).2 + mixRows (y i).1 q.1
  · rw [ite_eq_left (he.mpr h)]
    simp only [W,of_apply,h,ite_true,wave, prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,scale_slot]
    congr 1
    unfold dot
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← sum_add_distrib,sign_sum]
    rfl
  · rw [ite_eq_right (mt he.mp h)]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [W,hi])).symm
lemma rot_transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (W : Matrix Y Y ℂ) (p : Y → Prop) [DecidablePred p] :
    (rot W (mask p)).submatrix e e =
      rot (W.submatrix e e) (mask fun x => p (e x)) := by
  have he : (mask p).submatrix e e = mask fun x => p (e x) := by
    ext x y; simp [mask,diagonal_apply]
  rw [rot, Matrix.submatrix_mul _ _ _ e _ e.bijective, Matrix.submatrix_mul _ _ _ e _ e.bijective, he]
  rfl
lemma W_local (q : Query A L) (i : Fin r) (p : Space H A L → Prop) [DecidablePred p] :
    (rot (W (Fin r × H) q) (mask fun x => p ((flatten r H A L).symm x i))).submatrix
      (flatten r H A L) (flatten r H A L) = onPart i (rot (W H q) (mask p)) := by
  rw [rot_transport,W_tensor]
  exact tens_local _ (W_cols q) i p
end

/-! ## Decoding a preparation and comparing events -/

section
variable {I X Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] {a : ℕ}
def distP (B : Matrix X I ℂ) (ρ : Matrix I I ℂ) (x : X) :=
  ((B * ρ * Bᴴ) x x).re
lemma dist_sum {B : Matrix X I ℂ} (hb : Bᴴ * B = 1) {ρ : Matrix I I ℂ} (hρ : IsPreparation ρ) :
    ∑ x, distP B ρ x = 1 := by
  change (∑ x, ((B * ρ * Bᴴ) x x).re) = 1
  rw [← Complex.re_sum]
  change (B * ρ * Bᴴ).trace.re = 1
  rw [trace_mul_cycle,hb,Matrix.one_mul,hρ.2,Complex.one_re]
omit [DecidableEq X] in
lemma born_pull (B : Matrix X I ℂ) (ρ : Matrix I I ℂ) (R : Matrix X X ℂ) :
    born (B * ρ * Bᴴ) R = born ρ (Bᴴ * R * B) := by
  unfold born
  rw [Matrix.mul_assoc,trace_mul_comm (B * ρ)]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm ρ]
  simp only [Matrix.mul_assoc]
lemma born_coord (V : Matrix X I ℂ) (ρ : Matrix I I ℂ) (W : Matrix X X ℂ)
    (p : X → Prop) [DecidablePred p] :
    born ρ (Vᴴ * rot W (mask p) * V) = ∑ x, if p x then distP (W * V) ρ x else 0 := by
  rw [show Vᴴ * rot W (mask p) * V = (W * V)ᴴ * mask p * (W * V) by
    simp only [rot,conjTranspose_mul,Matrix.mul_assoc],← born_pull,born,Matrix.trace,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [diag_apply,mask_right]
  split <;> simp [distP]
omit [DecidableEq Y] in
lemma born_reindex (e : Y ≃ X) (V : Matrix X I ℂ) (ρ : Matrix I I ℂ) (R : Matrix X X ℂ) :
    born (V.submatrix e id * ρ * (V.submatrix e id)ᴴ) (R.submatrix e e) =
      born ρ (Vᴴ * R * V) := by
  rw [born_pull]
  change born ρ (Vᴴ.submatrix id e * R.submatrix e e * V.submatrix e id) = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv]; rfl
omit [DecidableEq I] in
lemma event_dist (ρ : Matrix I I ℂ) (P : Fin a → Matrix I I ℂ)
    (p : X → ℝ) (b : X → Fin a) (h : ∀ j, born ρ (P j) = ∑ x, if b x = j then p x else 0)
    (s : Finset (Fin a)) :
    eventProb ρ P s = ∑ x, if b x ∈ s then p x else 0 := by
  unfold eventProb; simp_rw [h]; rw [sum_comm]; simp
lemma event_gap (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (b c : X → Fin a) (s : Finset (Fin a)) :
    |(∑ x, if b x ∈ s then p x else 0) - ∑ x, if c x ∈ s then p x else 0| ≤
      ∑ x, if b x = c x then 0 else p x := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases h : b x = c x
  · simp [h]
  · rw [ite_eq_right h]
    split_ifs <;> simp [abs_of_nonneg (hp x),hp x]
end
section
variable {r s a : ℕ} {L : Type} [Fintype L] [DecidableEq L]
abbrev Enc (r s a : ℕ) (L : Type) [Fintype L] [DecidableEq L] :=
  (V0 (Slots r s) (Fin a) L).submatrix (flatten r (Slot s) (Fin a) L) id
lemma enc_iso : (Enc r s a L)ᴴ * Enc r s a L = 1 := by
  let V := V0 (Slots r s) (Fin a) L
  let e := flatten r (Slot s) (Fin a) L
  change Vᴴ.submatrix id e * V.submatrix e id = _
  rw [submatrix_mul_equiv,show Vᴴ * V = 1 from Viso]
  rfl
lemma enc_perm (π : Equiv.Perm (Fin r)) (x : Fin r → Space (Slot s) (Fin a) L) (u) :
    Enc r s a L (fun i => x (π i)) u = Enc r s a L x u :=
  Vinv (permG (π.prodCongr (Equiv.refl (Slot s)))) (flatten r (Slot s) (Fin a) L x) u
def direct (J : Type) [Fintype J] [DecidableEq J] (d : Fin a) (q : Query (Fin a) L) (b : Fin a) :=
  rot (U0 J q) (mask fun i => answer d i = b)
def partQ (s : ℕ) (d : Fin a) (q : Query (Fin a) L) (b : Fin a) :=
  rot (W (Slot s) q) (mask fun x => ans d x.1 = b)
/-- Both event probabilities are sums against the same diagonal distribution after decoding. -/
lemma read_good (d : Fin a) (q : Query (Fin a) L) (i : Fin r)
    (ρ : Matrix (Orb (Slots r s) (Fin a) L) (Orb (Slots r s) (Fin a) L) ℂ)
    (hρ : IsPreparation ρ) (S : Finset (Fin a))
    {ε : ℝ} (hs : (a : ℝ) * (r * (2 * (s : ℝ) + 1)) < (s : ℝ)^2 * ε) :
    |readProb (Enc r s a L) ρ i (partQ s d q) S -
      eventProb ρ (direct (Slots r s) d q) S| < ε := by
  let V := V0 (Slots r s) (Fin a) L
  let B := W (Slots r s) q * V
  let p := distP B ρ
  let b := fun x : Space (Slots r s) (Fin a) L => ans d (fun k => x.1 (i,k))
  let c := fun x : Space (Slots r s) (Fin a) L => ans d x.1
  have hp (x) : 0 ≤ p x :=
    (Complex.nonneg_iff.mp ((hρ.1.mul_mul_conjTranspose_same B).diag_nonneg (i := x))).1
  have ht : ∑ x, p x = 1 := by
    apply dist_sum _ hρ
    unfold B V
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W _ _)ᴴ, W_cols,Matrix.one_mul,Viso]
  have hg (g x) : p (move g x) = p x := by
    have he (j) : B (move g x) j = B x j := decode_inv q g x j
    simp only [p,distP,Matrix.mul_apply,conjTranspose_apply,he]
  unfold readProb
  rw [event_dist _ _ p b _ S,event_dist _ _ p c _ S]
  · exact (event_gap p hp b c S).trans_lt (local_bad d i p hp ht hg hs)
  · intro j
    unfold direct
    rw [← decode_mask q (fun x => c x = j) _ (fun x => by rw [answer_cl])]
    exact born_coord _ _ _ _
  · intro j
    unfold partQ Enc
    rw [← W_local q i (fun x : Space (Slot s) (Fin a) L => ans d x.1 = j),born_reindex]
    exact born_coord _ _ _ _
end

/-! ## Parameter choices and construction -/

lemma choose_slots (a r : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ s : ℕ, 0 < s ∧ (a:ℝ) * (r * (2 * (s:ℝ) + 1)) < (s:ℝ)^2 * ε := by
  obtain ⟨s,hs⟩ := exists_nat_gt (max (1:ℝ) (3 * a * r / ε))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hs
  have hp : (0:ℝ) < s := by linarith
  refine ⟨s, by exact_mod_cast hp, ?_⟩
  have ht := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp h2) hp
  have hu := mul_nonneg (show (0:ℝ) ≤ a * (r:ℝ) by positivity) (sub_nonneg.mpr h1.le)
  linarith

/-- Choose the tolerance after fixing the slots. Only the data words grow with n. -/
lemma choose_data (J A : Type) [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]
    {γ : ℝ} (hg : 0 < γ) :
    ∃ (δ : ℝ) (n : ℕ), 0 < δ ∧ 1 ≤ δ^2 * size (Fin n → F) ∧
      4 * δ * (size (Arr J A) * size (SymmG J)) < γ := by
  let m := size (Arr J A) * size (SymmG J)
  have hm : 0 < m := mul_pos (size_pos _) (size_pos _)
  let δ := γ / (8 * m)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / δ^2) (show (1:ℝ) < 2 by norm_num)
  refine ⟨δ,n,hp,?_,?_⟩
  · rw [mul_comm]
    apply (div_le_iff₀ (by positivity : 0 < δ^2)).mp
    simpa [size,F] using hn.le
  · change 4 * (γ / (8 * m)) * m < γ
    field_simp; linarith

lemma rate {J L : Type} [Fintype J] [Fintype L] [DecidableEq J] [DecidableEq L]
    {a : ℕ} (d : Fin a) {δ γ : ℝ} (hp : 0 < δ)
    (hg : 4 * δ * (size (Arr J (Fin a)) * size (SymmG J)) < γ) :
    ((cells J L (code d)).card : ℝ)⁻¹ * (size (Query (Fin a) L) * (4 * δ)) *
      size (Orb J (Fin a) L) < size (Query (Fin a) L) * γ := by
  have hr : (0:ℝ) < (cells J L (code d)).card := by exact_mod_cast card_pos.mpr (cells_ne (J := J) (L := L) (code d))
  have hq := size_pos (Query (Fin a) L)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (dim_bound (J := J) (L := L) (code d))
    (by positivity)) ?_
  convert mul_lt_mul_of_pos_left hg hq using 1
  field_simp

/-- Arbitrarily accurate separate sharp readouts coexist with an advance-record
error arbitrarily close to the guessing bound. The fixed experiment also bounds
average success, and the worst-case witness can be a pure preparation. -/
theorem many_traces (r a : ℕ) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ (I B Q : Type) (fI : Fintype I) (fB : Fintype B) (fQ : Fintype Q)
      (dI : DecidableEq I) (dB : DecidableEq B),
      letI := fI
      letI := fB
      letI := fQ
      letI := dI
      letI := dB
      Nonempty I ∧ Nonempty B ∧ Nonempty Q ∧
      ∃ (V : Matrix (Fin r → B) I ℂ)
        (P : Q → Fin a → Matrix I I ℂ)
        (T : Q → Fin a → Matrix B B ℂ)
        (σ : Q → Fin a → Matrix I I ℂ),
        V.conjTranspose * V = 1 ∧
        (∀ (π : Equiv.Perm (Fin r)) (x : Fin r → B) (u : I),
          V (fun i => x (π i)) u = V x u) ∧
        (∀ q, IsQuestion (P q) ∧ IsQuestion (T q)) ∧
        (∀ q b, IsPreparation (σ q b) ∧ born (σ q b) (P q b) = 1) ∧
        (∀ (q : Q) (i : Fin r) (ρ : Matrix I I ℂ), IsPreparation ρ →
          ∀ s : Finset (Fin a),
            |readProb V ρ i (T q) s - eventProb ρ (P q) s| < ε) ∧
        (∀ (Y : Type) [Fintype Y] (M : Y → Matrix I I ℂ)
          (d : Y → Q → Fin a → ℝ), IsRecord M d →
          (∑ q, ∑ b, recordProb M d (σ q b) q {b}) <
            (Fintype.card Q : ℝ) * (a : ℝ) * (1 / (a : ℝ) + γ) ∧
          ∃ (q : Q) (b : Fin a) (ρ : Matrix I I ℂ),
            IsPreparation ρ ∧ ρ * ρ = ρ ∧ born ρ (P q b) = 1 ∧
            1 - 1 / (a : ℝ) - γ <
              |recordProb M d ρ q {b} - eventProb ρ (P q) {b}|) := by
  obtain ⟨s,_,hs⟩ := choose_slots a r hε
  obtain ⟨δ,n,hp,hd,hg⟩ := choose_data (Slots r s) (Fin a) hγ
  let d : Fin a := ⟨0,by omega⟩
  have : Nonempty (Slots r s) := ⟨(⟨0,by omega⟩,none)⟩
  let I := Orb (Slots r s) (Fin a) (Fin n)
  let B := Space (Slot s) (Fin a) (Fin n)
  let Q := Query (Fin a) (Fin n)
  let S := fun j : Fin a => cells (Slots r s) (Fin n) (code j)
  have hb (j : Fin a) (i : I) (hi : i ∈ S j) : answer d i = j := by
    have he := (in_cells i.out (code j)).mp (by rw [cl_out]; exact hi)
    rw [answer,he,ans_code]
  refine ⟨I,B,Q,orbFin,inferInstance,inferInstance,orbDec,inferInstance,
    inferInstance,inferInstance,inferInstance, Enc r s a (Fin n),
    direct (Slots r s) d, partQ s d, fun q j => ensemble (U0 (Slots r s) q) (S j),
    enc_iso, enc_perm, fun q => ?_, fun q j => ?_, fun q i ρ hρ t => ?_, ?_⟩
  · exact ⟨rot_question (X := I) (B := U0 (Slots r s) q) (answer d) (Uunit (J := Slots r s) q),
      rot_question (X := B) (B := W (Slot s) q) (fun x : B => ans d x.1) (W_rows (J := Slot s) q)⟩
  · exact rot_prep (I := I) (B := U0 (Slots r s) q) (Uunit (J := Slots r s) q) (S j)
      (cells_ne (J := Slots r s) (L := Fin n) (code j)) (answer d) j (hb j)
  · exact read_good d q i ρ hρ t hs
  · intro Y fY M D hM
    refine record_limit (I := I) (Q := Q) (Y := Y) ha γ (U0 (Slots r s))
      (Uunit (J := Slots r s)) S (answer d) (fun j => cells_ne _)
      hb _ (rate (J := Slots r s) (L := Fin n) d hp hg) ?_ M D hM
    intro j l N hN
    have he := ens_bound (J := Slots r s) (L := Fin n) (code j) (code l) hp hd N hN
    rw [cells_card (J := Slots r s) (L := Fin n) (code l) (code d)] at he
    exact he

end ManyTraces
