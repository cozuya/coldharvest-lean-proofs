module
public import Mathlib
public import FamilyLines
@[expose] public section
noncomputable section

namespace FewLines

open FamilyLines

/-- All merger and movement rates are constant in time. -/
def ConstantRates {d : ℕ} (H : History d) : Prop :=
  (∀ (i : Fin d) (t : ℝ), H.c i t = H.c i 0) ∧
  (∀ (i j : Fin d) (t : ℝ), H.m i j t = H.m i j 0)

open scoped ComplexConjugate

section Polygon

def chord (z : ℂ) : ℝ := ‖1 - z‖ ^ 2

lemma unit_mul {z : ℂ} (hz : ‖z‖ = 1) : z * conj z = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]

lemma chord_eq {z : ℂ} (hz : ‖z‖ = 1) : (chord z : ℂ) = 2 - z - conj z := by
  rw [chord, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
  linear_combination unit_mul hz

def mixed (m : ℕ) (w u : ℂ) (a b k : ℕ) : ℂ :=
  ∑ j : Fin m, let z := u * w ^ j.val
               z ^ a * conj z ^ b * (chord z : ℂ) ^ k

lemma mixed_step {m : ℕ} {w u : ℂ} (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (a b k : ℕ) :
    mixed m w u a b (k+1) = 2 * mixed m w u a b k -
      mixed m w u (a+1) b k - mixed m w u a (b+1) k := by
  unfold mixed
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [pow_succ _ k, chord_eq (show ‖u * w ^ j.val‖ = 1 by simp [norm_pow, hu, hw]),
    pow_succ, pow_succ]
  ring

lemma mixed_base {m : ℕ} {w u : ℂ} (hw : IsPrimitiveRoot w m) (hu : ‖u‖ = 1)
    {a b : ℕ} (ha : a < m) (hb : b < m) :
    mixed m w u a b 0 = mixed m w 1 a b 0 := by
  let r := w ^ a * conj w ^ b
  have factor (v : ℂ) : mixed m w v a b 0 =
      v ^ a * conj v ^ b * ∑ j ∈ Finset.range m, r ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => r ^ j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [r]
    rw [map_mul, map_pow, mul_pow, mul_pow, mul_pow, pow_right_comm w j.val a,
      pow_right_comm (conj w) j.val b]
    ring
  rw [factor, factor]
  by_cases h : a = b
  · subst b
    rw [← mul_pow, unit_mul hu]
    simp
  have hr : r ≠ 1 := by
    intro he
    apply h
    apply hw.pow_inj ha hb
    calc
      w ^ a = w ^ a * (w * conj w) ^ b := by
        rw [unit_mul (hw.norm'_eq_one (by omega))]; simp
      _ = r * w ^ b := by rw [mul_pow]; unfold r; ring
      _ = w ^ b := by rw [he, one_mul]
  have hm : r ^ m = 1 := by
    rw [show r = w ^ a * conj w ^ b from rfl, mul_pow, pow_right_comm w,
      pow_right_comm (conj w), ← map_pow, hw.pow_eq_one]
    simp
  have hz := geom_sum_mul r m
  rw [hm, sub_self] at hz
  rw [(mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hr), mul_zero, mul_zero]

/-- Rotating a regular polygon preserves these mixed moments below the polygon order. -/
lemma mixed_eq {m : ℕ} {w u : ℂ} (hw : IsPrimitiveRoot w m) (hu : ‖u‖ = 1)
    (a b k : ℕ) (h : a + b + k < m) : mixed m w u a b k = mixed m w 1 a b k := by
  induction k generalizing a b with
  | zero => exact mixed_base hw hu (by omega) (by omega)
  | succ k ih =>
    have hw' := hw.norm'_eq_one (by omega)
    rw [mixed_step hw' hu, mixed_step hw' (norm_one : ‖(1 : ℂ)‖ = 1),
      ih a b (by omega), ih (a+1) b (by omega), ih a (b+1) (by omega)]

/-- At positive powers the unrotated polygon's zero chord can be dropped. -/
lemma matching_lists (n : ℕ) :
    ∃ (s : Fin n → ℝ) (b : Fin (n+1) → ℝ),
      (∀ i, 0 < s i) ∧ (∀ i, 0 < b i) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, s i ^ k = ∑ j, b j ^ k := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z (2*(n+1)) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
  have hw : IsPrimitiveRoot (z^2) (n+1) := hz.pow (by omega) rfl
  have pos (l : ℕ) (hl : 0 < l) (hm : l < 2*(n+1)) : 0 < chord (z ^ l) := by
    have h : 1 ≠ z ^ l := fun he => by
      have := hz.pow_inj (i := 0) (by omega) hm (by simpa using he)
      omega
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  refine ⟨fun i => chord ((z^2)^(i.val+1)), fun i => chord (z * (z^2)^i.val), ?_, ?_, ?_⟩
  · intro i
    dsimp only
    rw [← pow_mul]
    exact pos _ (by omega) (by omega)
  · intro i
    dsimp only
    rw [← pow_mul, ← pow_succ']
    exact pos _ (by omega) (by omega)
  · intro k hk hn
    have h := (mixed_eq hw (hz.norm'_eq_one (by omega)) 0 0 k (by omega)).symm
    simp only [mixed, pow_zero, one_mul] at h
    rw [Fin.sum_univ_succ] at h
    have h0 : chord 1 = 0 := by simp [chord]
    simp only [Fin.val_zero, pow_zero, h0, Complex.ofReal_zero, zero_pow (by omega : k ≠ 0),
      zero_add, Fin.val_succ] at h
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using h

end Polygon

open scoped Classical
open Finset

/-- Star parameters. The root has weight one and is the unique vertex of color zero. -/
structure Hub (d : ℕ) [NeZero d] where
  q : Fin d → ℝ
  color : Fin d → Fin 3
  pos : ∀ i, 0 < q i
  root : q 0 = 1
  mark : ∀ i, color i = 0 ↔ i = 0

namespace Hub
variable {n d e : ℕ} [NeZero d] [NeZero e] (A : Hub d) (B : Hub e)

/-- Test the power sums against any function of color, so blocks can impose several color constraints. -/
def Moments (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ f : Fin 3 → ℝ,
    ∑ i, A.q i ^ k * f (A.color i) = ∑ i, B.q i ^ k * f (B.color i)

/-- The product includes frozen slots, so a merger leaves this normalization unchanged. -/
def W (x : Config n d) := ∏ a, A.q (x a)

lemma Wpos (x : Config n d) : 0 < A.W x := prod_pos fun _ _ => A.pos _

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)
abbrev Pattern (n : ℕ) := (Fin n → Fin 3) × Edges n

def same (x : Config n d) : Edges n := univ.filter fun p => x p.1 = x p.2

omit [NeZero d] in
@[simp] lemma mem_same (x : Config n d) (p : Fin n × Fin n) :
    p ∈ same x ↔ x p.1 = x p.2 := by simp [same]

def pat (x : Config n d) : Pattern n := (A.color ∘ x, same x)

section Sums

def blockSum (h : Fin n → Fin 3) (I : Finset (Fin n)) :=
  ∑ i, ∏ a ∈ I, (A.q i * (if A.color i = h a then 1 else 0))

lemma block_eq (hm : A.Moments B n) (h : Fin n → Fin 3) (I : Finset (Fin n))
    (hi : I.Nonempty) : A.blockSum h I = B.blockSum h I := by
  have hl : I.card ≤ n := by simpa using card_le_univ I
  simpa only [blockSum, prod_mul_distrib, prod_const] using
    hm I.card (card_pos.mpr hi) hl (fun c => ∏ a ∈ I, if c = h a then 1 else 0)

def colored (h : Fin n → Fin 3) (x : Config n d) :=
  ∏ a, A.q (x a) * (if A.color (x a) = h a then 1 else 0)

lemma colored_eq (h : Fin n → Fin 3) (x : Config n d) :
    A.colored h x = if A.color ∘ x = h then A.W x else 0 := by
  unfold colored W
  split
  next he => simp [← he]
  next he =>
    obtain ⟨a,ha⟩ := Function.ne_iff.mp he
    exact prod_eq_zero (mem_univ a) (by simp [show A.color (x a) ≠ h a from ha])

/-- Factor a constrained sum into independent choices of one location per block. -/
lemma factor (h : Fin n → Fin 3) (R : Edges n)
    {Q : Type} [Fintype Q] [DecidableEq Q] (π : Fin n → Q)
    (surj : Function.Surjective π)
    (eq : ∀ a b, (a,b) ∈ R → π a = π b)
    (lift : ∀ x : Config n d, R ⊆ same x → ∃ y : Q → Fin d, y ∘ π = x) :
    ∏ j, A.blockSum h (univ.filter fun a => π a = j) =
    ∑ x : Config n d with R ⊆ same x, A.colored h x := by
  unfold blockSum
  rw [Fintype.prod_sum (κ := fun _ => Fin d)]
  refine sum_bij (fun y _ => y ∘ π) ?_ ?_ ?_ ?_
  · intro y _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro ⟨a,b⟩ hab
    exact (mem_same _ _).mpr (congrArg y (eq a b hab))
  · exact fun _ _ _ _ he => surj.injective_comp_right he
  · intro x hx
    obtain ⟨y, hy⟩ := lift x (mem_filter.mp hx).2
    exact ⟨y, mem_univ _, hy⟩
  · intro y _
    unfold colored
    rw [← prod_fiberwise univ π]
    refine prod_congr rfl fun j _ => prod_congr rfl fun a ha => ?_
    simp only [Function.comp_apply, (mem_filter.mp ha).2]

/-- Quotient the slots by the required coincidences. Additional coincidences are allowed here. -/
lemma required (hm : A.Moments B n) (h : Fin n → Fin 3) (R : Edges n) :
    ∑ x : Config n d with R ⊆ same x, A.colored h x =
    ∑ y : Config n e with R ⊆ same y, B.colored h y := by
  let r := fun a b : Fin n => (a,b) ∈ R
  let π := Quot.mk r
  have hs : Function.Surjective π := Quot.exists_rep
  let _ := Fintype.ofSurjective π hs
  have he : ∀ a b, (a,b) ∈ R → π a = π b := fun _ _ hab => Quot.sound hab
  have lift {l : ℕ} (x : Config n l) (hx : R ⊆ same x) :
      ∃ y : Quot r → Fin l, y ∘ π = x :=
    ⟨Quot.lift x (fun a b hab => (mem_same x (a,b)).mp (hx hab)), rfl⟩
  rw [← A.factor h R π hs he lift, ← B.factor h R π hs he lift]
  refine prod_congr rfl fun j _ => block_eq A B hm h _ ?_
  obtain ⟨a,ha⟩ := hs j
  exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩

def constrained (h : Fin n → Fin 3) (R V : Edges n) :=
  ∑ x : Config n d, if R ⊆ same x ∧ Disjoint V (same x) then A.colored h x else 0

/-- Subtract the assignments that violate one further inequality. -/
lemma exclude (h : Fin n → Fin 3) (R V : Edges n) (p : Fin n × Fin n) :
    A.constrained h R (insert p V) =
      A.constrained h R V - A.constrained h (insert p R) V := by
  unfold constrained
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : p ∈ same x <;>
    simp only [disjoint_insert_left, insert_subset_iff, hp] <;> simp

lemma constrained_eq (hm : A.Moments B n) (h : Fin n → Fin 3) (R V : Edges n) :
    A.constrained h R V = B.constrained h R V := by
  induction V using Finset.induction_on generalizing R with
  | empty => simpa [constrained, sum_filter] using required A B hm h R
  | @insert p V _ ih => rw [exclude, exclude, ih R, ih (insert p R)]

lemma fiber_formula (h : Fin n → Fin 3) (R : Edges n) :
    ∑ x : Config n d with A.pat x = (h,R), A.W x = A.constrained h R (univ \ R) := by
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have hd : Disjoint (univ \ R) (same x) ↔ same x ⊆ R := by
    rw [disjoint_left]
    exact ⟨fun h p hp => by_contra fun hn => h (mem_sdiff.mpr ⟨mem_univ _, hn⟩) hp,
      fun h _ hp hx => (mem_sdiff.mp hp).2 (h hx)⟩
  simp only [hd, ← Subset.antisymm_iff, pat, Prod.mk.injEq, colored_eq]
  by_cases hr : same x = R
  · simp [hr]
  · simp [hr, Ne.symm hr]

lemma fiber_eq (hm : A.Moments B n) (p : Pattern n) :
    ∑ x : Config n d with A.pat x = p, A.W x =
    ∑ y : Config n e with B.pat y = p, B.W y := by
  obtain ⟨h,R⟩ := p
  rw [fiber_formula, fiber_formula, constrained_eq A B hm]

end Sums

def exitRate (i : Fin d) := if i = 0 then 0 else A.q i

def P := ∑ i, A.exitRate i

def mergeRate (c : Fin 3) : ℝ := if c = 2 then 1/2 else 1

def H : History d where
  c i _ := mergeRate (A.color i)
  m i j _ := if i = 0 then A.exitRate j else 0
  c_pos := by intros; unfold mergeRate; split <;> norm_num
  c_cont _ := continuousOn_const
  c_smooth _ := contDiffOn_const
  m_cont _ _ := continuousOn_const
  m_nonneg := by
    intro i j t ht
    have := A.pos j
    unfold exitRate
    split_ifs <;> positivity
  m_self := by intro i t _; by_cases h : i = 0 <;> simp [exitRate,h]

lemma direct : Direct A.H := by
  intro j hj t _
  simpa [H, exitRate, hj] using A.pos j

lemma constant : ConstantRates A.H := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma P_eq (hn : 1 ≤ n) (hm : A.Moments B n) : A.P = B.P := by
  simpa [P, exitRate, mark, mul_ite] using hm 1 le_rfl hn (fun c => if c = 0 then 0 else 1)

section Related
variable {A B} {x : Config n d} {y : Config n e}

lemma loc (h : A.pat x = B.pat y) (a : Fin n) :
    A.color (x a) = B.color (y a) := congrFun (congrArg Prod.fst h) a

lemma atZero (h : A.pat x = B.pat y) (a : Fin n) :
    x a = 0 ↔ y a = 0 := by rw [← A.mark, ← B.mark, loc h]

lemma coinc (h : A.pat x = B.pat y) (a b : Fin n) :
    x a = x b ↔ y a = y b := by
  have he : same x = same y := congrArg Prod.snd h
  simpa using (show (a,b) ∈ same x ↔ (a,b) ∈ same y by rw [he])

lemma reset (h : A.pat x = B.pat y) (a : Fin n) :
    A.pat (Function.update x a 0) = B.pat (Function.update y a 0) := by
  apply Prod.ext
  · change A.color ∘ _ = B.color ∘ _
    funext i
    by_cases hi : i = a
    · simp [hi, (A.mark 0).mpr rfl, (B.mark 0).mpr rfl]
    · simp [hi, loc h]
  · change same _ = same _
    ext ⟨i,j⟩
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      simp [hi,hj,coinc h, atZero h, eq_comm (a := (0 : Fin d)), eq_comm (a := (0 : Fin e))]

lemma pair (h : A.pat x = B.pat y) (a b : Fin n) (t : ℝ) :
    pairRate A.H t (x a) (x b) = pairRate B.H t (y a) (y b) := by
  simp only [pairRate, coinc h, H, loc h]

end Related

lemma Wreset (x : Config n d) (a : Fin n) :
    A.q (x a) * A.W (Function.update x a 0) = A.W x := by
  unfold W
  rw [← mul_prod_erase _ _ (mem_univ a), Function.update_self, A.root, one_mul,
    ← mul_prod_erase univ (fun i => A.q (x i)) (mem_univ a)]
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]

def normRow (p : Row n d) (x : Config n d) := p x / A.W x

lemma move (t : ℝ) (p : Row n d) (x : Config n d) (a : Fin n) :
    (∑ i, (A.H.m i (x a) t * p (Function.update x a i) - A.H.m (x a) i t * p x)) /
      A.W x = (if x a = 0 then 0 else A.normRow p (Function.update x a 0)) -
      (if x a = 0 then A.P else 0) * A.normRow p x := by
  rw [sum_sub_distrib, ← sum_mul, sub_div]
  by_cases ha : x a = 0
  · simp [ha, H, P, normRow, show A.exitRate 0 = 0 by simp [exitRate], mul_div_assoc]
  · simp only [H, ha, ite_false, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true,
      sum_const_zero, zero_div, sub_zero, normRow]
    rw [show A.exitRate (x a) = A.q (x a) by simp [exitRate,ha], ← A.Wreset x a, mul_div_mul_left _ _ (A.pos _).ne']

def incoming (S : Finset (Fin n)) (p : Row n d) (x : Config n d) :=
  ∑ a ∈ S, if x a = 0 then 0 else A.normRow p (Function.update x a 0)

def loss (S : Finset (Fin n)) (x : Config n d) :=
  (∑ a ∈ S, if x a = 0 then A.P else 0) + killing A.H S 0 x

/-- After normalization every incoming term has coefficient one. -/
lemma norm_rhs (S : Finset (Fin n)) (t : ℝ) (p : Row n d) (x : Config n d) :
    A.normRow (rowRhs A.H S t p) x =
      A.incoming S p x - A.loss S x * A.normRow p x := by
  unfold normRow rowRhs
  rw [sub_div, sum_div]
  simp_rw [A.move t p x]
  rw [sum_sub_distrib, ← sum_mul, loss, add_mul, ← sub_sub, mul_div_assoc]
  rfl

lemma loss_eq {x : Config n d} {y : Config n e} (hp : A.P = B.P)
    (h : A.pat x = B.pat y) (S : Finset (Fin n)) : A.loss S x = B.loss S y := by
  simp only [loss, hp, atZero h, killing, pair h]

def away (x : Config n d) := univ.filter fun a => x a ≠ 0

lemma fewer (x : Config n d) (a : Fin n) (ha : x a ≠ 0) :
    (away (Function.update x a 0)).card < (away x).card := by
  have he : away (Function.update x a 0) = (away x).erase a := by
    ext i
    by_cases hi : i = a <;> simp [away, hi]
  rw [he]
  exact card_erase_lt_of_mem (by simp [away, ha])

lemma scalar_unique {s : ℝ} (L : ℝ) (f : ℝ → ℝ) (hc : Continuous f)
    (hi : ∀ t, t ≤ s → f t = 0)
    (hd : ∀ t, s < t → HasDerivAt f (-(L * f t)) t) (t : ℝ) : f t = 0 := by
  rcases le_or_gt t s with ht|ht
  · exact hi t ht
  let g := fun r => Real.exp (L*r) * f r
  have gc : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul hc
  have gd : ∀ r ∈ Set.Ioo s t, HasDerivAt g 0 r := by
    intro r hr
    have H := (expD L r).mul (hd r hr.1)
    convert H using 1
    ring
  obtain ⟨r,_,he⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) ht gc.continuousOn gd
  have he' := (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr ht.ne')
  simpa [g, hi s le_rfl, Real.exp_ne_zero] using he'

lemma normD {S : Finset (Fin n)} {s : ℝ} {p : Row n d} {u : ℝ → Row n d}
    (hu : Solves A.H S s p u) (x : Config n d) (t : ℝ) (ht : s < t) :
    HasDerivAt (fun r => A.normRow (u r) x)
      (A.incoming S (u t) x - A.loss S x * A.normRow (u t) x) t := by
  rw [← norm_rhs]
  exact (hasDerivAt_pi.mp (hu.2.2 t ht) x).div_const _

def Agree (p : Row n d) (q : Row n e) :=
  ∀ x y, A.pat x = B.pat y → A.normRow p x = B.normRow q y

/-- Incoming terms reset one nonzero slot to zero. Induction leaves a scalar equation for the difference. -/
lemma evolve_agree (hp : A.P = B.P) (S : Finset (Fin n)) {s : ℝ} (hs : 0 ≤ s)
    {p : Row n d} {q : Row n e} (h0 : A.Agree B p q) (t : ℝ) :
    A.Agree B (evolve A.H S s p t) (evolve B.H S s q t) := by
  let u := evolve A.H S s p
  let v := evolve B.H S s q
  have hu : Solves A.H S s p u := (evolution_well_posed A.H S s hs p).1
  have hv : Solves B.H S s q v := (evolution_well_posed B.H S s hs q).1
  intro x
  induction x using (measure (fun z : Config n d => (away z).card)).wf.induction generalizing t with
  | h x ih =>
    intro y h
    apply sub_eq_zero.mp
    apply scalar_unique (s := s) (A.loss S x)
      (fun r => A.normRow (u r) x - B.normRow (v r) y) _ _ _ t
    · exact (((continuous_apply x).comp hu.2.1).div_const _).sub
        (((continuous_apply y).comp hv.2.1).div_const _)
    · intro r hr
      rw [hu.1 r hr, hv.1 r hr, h0 x y h, sub_self]
    · intro r hr
      have hin : A.incoming S (u r) x = B.incoming S (v r) y := by
        refine sum_congr rfl fun a _ => ?_
        by_cases ha : x a = 0
        · simp [ha, (atZero h a).mp ha]
        · simp only [ha, mt (atZero h a).mpr ha, ite_false]
          exact ih _ (fewer x a ha) r _ (reset h a)
      have hd := (A.normD hu x r hr).sub (B.normD hv y r hr)
      rw [hin, loss_eq A B hp h S] at hd
      rw [loss_eq A B hp h S]
      convert hd using 1
      ring

lemma initial : A.Agree B (startRow (n := n)) startRow := by
  intro x y h
  by_cases hx : x = fun _ => 0
  · have hy : y = fun _ => 0 := funext fun a => (atZero h a).mp (congrFun hx a)
    simp [hx, hy, normRow, startRow, W, root]
  · have hy : y ≠ fun _ => 0 :=
      fun he => hx (funext fun a => (atZero h a).mpr (congrFun he a))
    simp [normRow, startRow, hx, hy]

lemma weights_agree (hp : A.P = B.P) (es : List (Merger n)) (h : Legal es) (t : ℝ) :
    A.Agree B (weights A.H es t) (weights B.H es t) := by
  induction es generalizing t with
  | nil =>
    rw [weights, weights]
    exact evolve_agree A B hp univ le_rfl (initial A B) t
  | cons m es ih =>
    rw [Legal] at h
    rw [weights, weights]
    apply evolve_agree A B hp _ ((legalTime h.1).trans h.2.1.le)
    intro x y he
    have hi := ih h.1 m.time x y he
    unfold normRow at hi ⊢
    rw [mul_div_assoc, mul_div_assoc, hi, pair he]

/-- Cross multiply within a pattern and cancel the common weight sum when the pattern occurs. -/
lemma fiber_agree (hm : A.Moments B n) {p : Row n d} {q : Row n e}
    (h : A.Agree B p q) (c : Pattern n) :
    ∑ x with A.pat x = c, p x = ∑ y with B.pat y = c, q y := by
  let X := univ.filter fun x : Config n d => A.pat x = c
  let Y := univ.filter fun y : Config n e => B.pat y = c
  have he : ∑ x ∈ X, A.W x = ∑ y ∈ Y, B.W y := fiber_eq A B hm c
  have hp (hx : X.Nonempty) : 0 < ∑ x ∈ X, A.W x :=
    sum_pos (fun x _ => A.Wpos x) hx
  rcases X.eq_empty_or_nonempty with hx | hx
  · have hy : Y = ∅ := by
      by_contra hn
      have hpos := sum_pos (fun y _ => B.Wpos y) (nonempty_iff_ne_empty.mpr hn)
      rw [← he,hx,sum_empty] at hpos
      exact lt_irrefl _ hpos
    change ∑ x ∈ X, p x = ∑ y ∈ Y, q y
    rw [hx,hy,sum_empty,sum_empty]
  · apply mul_right_cancel₀ (hp hx).ne'
    change (∑ x ∈ X, p x) * _ = (∑ y ∈ Y, q y) * _
    calc
      _ = (∑ x ∈ X, p x) * ∑ y ∈ Y, B.W y := by rw [he]
      _ = _ := by
        rw [sum_mul, mul_comm (∑ y ∈ Y, q y), sum_mul]
        refine sum_congr rfl fun x hX => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun y hY => ?_
        have hc := h x y ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm)
        exact ((div_eq_div_iff (A.Wpos x).ne' (B.Wpos y).ne').mp hc).trans (mul_comm _ _)

/-- Matching color moments through order n suffice for equality of all n-line tree densities. -/
lemma law (hn : 1 ≤ n) (hm : A.Moments B n) : SameTreeLaw n A.H B.H := by
  intro es h t _
  unfold treeDensity
  rw [← sum_fiberwise univ A.pat, ← sum_fiberwise univ B.pat]
  exact sum_congr rfl fun c _ =>
    fiber_agree A B hm (weights_agree A B (P_eq A B hn hm) es h t) c

/-- Add the root to an indexed family of leaves. -/
def withRoot (q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (c : Fin n → Fin 3) (hc : ∀ i, c i ≠ 0) : Hub (n+1) where
  q := Fin.cons 1 q
  color := Fin.cons 0 c
  pos i := by cases i using Fin.cases <;> simp [hq]
  root := by simp
  mark i := by cases i using Fin.cases <;> simp [hc]

lemma withRoot_sum (q : Fin n → ℝ) (hq : ∀ i, 0 < q i)
    (c : Fin n → Fin 3) (hc : ∀ i, c i ≠ 0) (f : ℝ → Fin 3 → ℝ) :
    let D := withRoot q hq c hc
    ∑ i, f (D.q i) (D.color i) = f 1 0 + ∑ i, f (q i) (c i) := by
  dsimp only
  rw [Fin.sum_univ_succ]
  simp [withRoot]

def layout (n : ℕ) : Fin (2*n+1) ≃ Fin n ⊕ Fin (n+1) :=
  Fintype.equivOfCardEq (by simp; omega)

def joined {α : Type} (s : Fin n → α) (b : Fin (n+1) → α) (i : Fin (2*n+1)) :=
  Sum.elim s b (layout n i)

section TwoGroups
variable (s : Fin n → ℝ) (b : Fin (n+1) → ℝ)
  (hs : ∀ i, 0 < s i) (hb : ∀ i, 0 < b i)
  (u v : Fin 3) (hu : u ≠ 0) (hv : v ≠ 0)

def groups (hs : ∀ i, 0 < s i) (hb : ∀ i, 0 < b i)
    (u v : Fin 3) (hu : u ≠ 0) (hv : v ≠ 0) : Hub (2*n+2) :=
  withRoot (joined s b) (by
    intro i
    unfold joined
    cases layout n i <;> simp [hs,hb])
    (joined (fun _ : Fin n => u) (fun _ => v)) (by
      intro i
      unfold joined
      cases layout n i <;> simp [hu,hv])

lemma groups_sum (f : ℝ → Fin 3 → ℝ) :
    let D := groups s b hs hb u v hu hv
    ∑ i, f (D.q i) (D.color i) = f 1 0 + ((∑ i, f (s i) u) + ∑ j, f (b j) v) := by
  dsimp only [groups]
  rw [withRoot_sum]
  let F := fun j : Fin n ⊕ Fin (n+1) =>
    f (Sum.elim s b j) (Sum.elim (fun _ => u) (fun _ => v) j)
  have h := Equiv.sum_comp (layout n) F
  rw [Fintype.sum_sum_type] at h
  exact congrArg (f 1 0 + ·) h

lemma swap_moments (hm : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∑ i, s i ^ k = ∑ j, b j ^ k) :
    (groups s b hs hb u v hu hv).Moments (groups s b hs hb v u hv hu) n := by
  intro k hk hn f
  have hl := groups_sum s b hs hb u v hu hv (fun q c => q^k * f c)
  have hr := groups_sum s b hs hb v u hv hu (fun q c => q^k * f c)
  dsimp only at hl hr
  rw [hl, hr, ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, hm k hk hn, add_comm (_ * f u)]

lemma groups_size (t : ℝ) :
    sizeSum (groups s b hs hb u v hu hv).H t univ =
      1 + (n * (mergeRate u)⁻¹ + ((n : ℝ)+1) * (mergeRate v)⁻¹) := by
  have h := groups_sum s b hs hb u v hu hv (fun _ c => (mergeRate c)⁻¹)
  simpa [sizeSum, H, mergeRate, sum_const, nsmul_eq_mul] using h

end TwoGroups

def plain (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) : Hub (n+1) :=
  withRoot s hs (fun _ => 1) (by intros; decide)

lemma plain_unit (s : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (i : Fin (n+1)) (t : ℝ) : (plain s hs).H.c i t = 1 := by
  cases i using Fin.cases <;> simp [plain, H, withRoot, mergeRate]

lemma plain_sum (s : Fin n → ℝ) (hs : ∀ i, 0 < s i) (k : ℕ) (f : Fin 3 → ℝ) :
    ∑ i, (plain s hs).q i ^ k * f ((plain s hs).color i) =
      f 0 + (∑ i, s i ^ k) * f 1 := by
  simpa only [plain, one_pow, one_mul, sum_mul] using
    withRoot_sum s hs (fun _ => 1) (by intros; decide) (fun q c => q ^ k * f c)

end Hub

open Hub

/-- E. With 2n+2 known communities, even identical movement rates and direct
access allow equal n-line tree laws with total sizes one unit apart. -/
theorem known_count_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ A B : History (2 * n + 2),
      Direct A ∧ Direct B ∧ ConstantRates A ∧ ConstantRates B ∧
      A.m = B.m ∧ SameTreeLaw n A B ∧
      ∀ t : ℝ, 0 ≤ t →
        sizeSum A t Finset.univ = sizeSum B t Finset.univ + 1 := by
  obtain ⟨s,b,hs,hb,hm⟩ := matching_lists n
  let A := groups s b hs hb 1 2 (by decide) (by decide)
  let B := groups s b hs hb 2 1 (by decide) (by decide)
  refine ⟨A.H, B.H, A.direct, B.direct, A.constant, B.constant, rfl,
    A.law B hn (swap_moments s b hs hb 1 2 _ _ hm), ?_⟩
  intro t _
  unfold A B
  rw [groups_size, groups_size]
  norm_num [mergeRate]
  ring

/-- F. With at most n+2 communities, n lines can fail to identify both the
reached count and the reached total, even with unit merger rates and direct access. -/
theorem bounded_count_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ (A : History (n + 1)) (B : History (n + 2)),
      Direct A ∧ Direct B ∧ ConstantRates A ∧ ConstantRates B ∧
      (∀ (i : Fin (n + 1)) (t : ℝ), A.c i t = 1) ∧
      (∀ (i : Fin (n + 2)) (t : ℝ), B.c i t = 1) ∧
      SameTreeLaw n A B ∧
      ∀ t : ℝ, 0 < t →
        reached A t = Finset.univ ∧ reached B t = Finset.univ ∧
        (reached A t).card = n + 1 ∧ (reached B t).card = n + 2 ∧
        sizeSum B t (reached B t) = sizeSum A t (reached A t) + 1 := by
  obtain ⟨s,b,hs,hb,hm⟩ := matching_lists n
  let A := plain s hs
  let B := plain b hb
  have h : A.Moments B n := by
    intro k hk hk' f
    unfold A B
    rw [plain_sum, plain_sum, hm k hk hk']
  refine ⟨A.H, B.H, A.direct, B.direct, A.constant, B.constant,
    plain_unit s hs, plain_unit b hb, A.law B hn h, ?_⟩
  intro t ht
  rw [reachedAll A.H A.direct ht, reachedAll B.H B.direct ht]
  simp [A, B, sizeSum, plain_unit]
  ring

end FewLines
