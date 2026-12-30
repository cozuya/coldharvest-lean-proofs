module
public import Mathlib
@[expose] public section
namespace Heredity
open Finset

/-- Probability that a yes/no trait has value `t` when "yes" has probability `q`. -/
def bern (q : ℝ) (t : Bool) : ℝ := if t then q else 1 - q

/-- A finite Mendelian model of one yes/no trait. Any finite number of genes, any finite number of
versions of each, any linkage, any interaction between genes, and chance in development. -/
structure Model where
  Locus : Type
  [fl : Fintype Locus]
  [dl : DecidableEq Locus]
  Allele : Locus → Type
  [fa : ∀ l, Fintype (Allele l)]
  /-- population frequency of each version of each gene -/
  freq : ∀ l, Allele l → ℝ
  freq_nonneg : ∀ l a, 0 ≤ freq l a
  freq_sum : ∀ l, ∑ a, freq l a = 1
  /-- `mask m` is the chance that a parent passes on, at each gene `l`, the version from its first
  strand when `m l = true` and from its second strand when `m l = false` -/
  mask : (Locus → Bool) → ℝ
  mask_nonneg : ∀ m, 0 ≤ mask m
  mask_sum : ∑ m, mask m = 1
  /-- the two strands of a parent are treated alike -/
  mask_symm : ∀ m, mask (fun l => !(m l)) = mask m
  /-- chance of having the trait, given the two strands a person carries -/
  trait : (∀ l, Allele l) → (∀ l, Allele l) → ℝ
  trait_nonneg : ∀ x y, 0 ≤ trait x y
  trait_le_one : ∀ x y, trait x y ≤ 1
  /-- it doesn't matter which strand came from which parent -/
  trait_symm : ∀ x y, trait x y = trait y x

attribute [instance] Model.fl Model.dl Model.fa

namespace Model
variable (M : Model)

/-- One strand: one version of every gene. -/
abbrev Strand := ∀ l, M.Allele l

/-- Chance of a strand in the population: genes are independent there. -/
def strandProb (x : M.Strand) : ℝ := ∏ l, M.freq l (x l)

/-- The strand passed on by a parent carrying `x` and `y` under the choice `m`. -/
def pass (m : M.Locus → Bool) (x y : M.Strand) : M.Strand := fun l => if m l then x l else y l

/-- Chance that a child of the parents `(x₁, y₁)` and `(x₂, y₂)` has the trait. -/
noncomputable def childProb (x₁ y₁ x₂ y₂ : M.Strand) : ℝ :=
  ∑ m₁, ∑ m₂, M.mask m₁ * M.mask m₂ * M.trait (M.pass m₁ x₁ y₁) (M.pass m₂ x₂ y₂)

/-- Chance that two unrelated parents have traits `t₁`, `t₂` and their two children have `c₁`, `c₂`. -/
noncomputable def family (t₁ t₂ c₁ c₂ : Bool) : ℝ :=
  ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
    M.strandProb x₁ * M.strandProb y₁ * M.strandProb x₂ * M.strandProb y₂ *
    (bern (M.trait x₁ y₁) t₁ * bern (M.trait x₂ y₂) t₂) *
    (bern (M.childProb x₁ y₁ x₂ y₂) c₁ * bern (M.childProb x₁ y₁ x₂ y₂) c₂)

/-- Chance that a parent and a child both have the trait. -/
noncomputable def parentChild : ℝ := ∑ t₂, ∑ c₂, M.family true t₂ true c₂

/-- Chance that two full siblings both have the trait. -/
noncomputable def siblings : ℝ := ∑ t₁, ∑ t₂, M.family t₁ t₂ true true

/-- The two versions at any single gene can be swapped between the strands without effect. -/
def GeneByGene : Prop := ∀ (l : M.Locus) (x y : M.Strand),
  M.trait (Function.update x l (y l)) (Function.update y l (x l)) = M.trait x y

end Model

/-- The rival rule: each child independently has the trait with a chance `b t₁ t₂` that depends only
on whether each parent has it; parents have it independently with chance `p`. -/
def copying (p : ℝ) (b : Bool → Bool → ℝ) (t₁ t₂ c₁ c₂ : Bool) : ℝ :=
  bern p t₁ * bern p t₂ * (bern (b t₁ t₂) c₁ * bern (b t₁ t₂) c₂)

noncomputable section


/- Finite expectations, with zero weights allowed throughout. -/
structure Law (A : Type) [Fintype A] where
  w : A → ℝ
  pos : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

namespace Law
variable {A B : Type} [Fintype A] [Fintype B] (P : Law A) (Q : Law B)

def E (f : A → ℝ) := ∑ a, P.w a * f a

@[simp] lemma const (c : ℝ) : P.E (fun _ => c) = c := by
  simp [E, ← sum_mul, P.total]

lemma add (f g : A → ℝ) :
    P.E (fun a => f a + g a) = P.E f + P.E g := by
  simp [E, mul_add, sum_add_distrib]

lemma sub (f g : A → ℝ) :
    P.E (fun a => f a - g a) = P.E f - P.E g := by
  simp [E, mul_sub, sum_sub_distrib]

lemma left (c : ℝ) (f : A → ℝ) :
    P.E (fun a => c * f a) = c * P.E f := by
  simp [E, mul_sum, mul_left_comm c]

lemma right (f : A → ℝ) (c : ℝ) :
    P.E (fun a => f a * c) = P.E f * c := by
  simp [E, sum_mul, mul_assoc]

lemma swap (f : A → B → ℝ) :
    P.E (fun a => Q.E (f a)) = Q.E (fun b => P.E (fun a => f a b)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

lemma cong {f g : A → ℝ} (h : ∀ a, f a = g a) : P.E f = P.E g := by rw [funext h]

lemma mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : P.E f ≤ P.E g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (P.pos a)

def pair : Law (A × B) where
  w a := P.w a.1 * Q.w a.2
  pos a := mul_nonneg (P.pos _) (Q.pos _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, P.total, Q.total]

lemma pairE (f : A × B → ℝ) : (P.pair Q).E f = P.E (fun a => Q.E (fun b => f (a,b))) := by
  simp [E, pair, Fintype.sum_prod_type, mul_sum, mul_assoc]
end Law

namespace Model
variable (M : Model)
abbrev G := M.Strand × M.Strand
def D : Law M.Strand where
  w := M.strandProb
  pos x := prod_nonneg fun l _ => M.freq_nonneg l _
  total := by
    unfold strandProb
    rw [← Fintype.prod_sum]
    simp [M.freq_sum]
def P := M.D.pair M.D
def R : Law (M.Locus → Bool) := ⟨M.mask, M.mask_nonneg, M.mask_sum⟩
def f (a : M.G) := M.trait a.1 a.2
def H (a b : M.G) := M.childProb a.1 a.2 b.1 b.2

lemma fam (s t u v : Bool) : M.family s t u v =
    M.P.E (fun a => M.P.E (fun b => bern (M.f a) s * bern (M.f b) t *
      (bern (M.H a b) u * bern (M.H a b) v))) := by
  simp [family, P, Law.pair, Fintype.sum_prod_type, Law.E, D, f, H, mul_sum, mul_assoc]

lemma pc : M.parentChild = M.P.E (fun a => M.P.E (fun b => M.f a * M.H a b)) := by
  simp only [parentChild, Fintype.sum_bool, fam, ← Law.add]
  apply Law.cong
  intro a
  apply Law.cong
  intro b
  simp [bern]
  ring

lemma sib : M.siblings = M.P.E (fun a => M.P.E (fun b => M.H a b ^ 2)) := by
  simp only [siblings, Fintype.sum_bool, fam, ← Law.add]
  apply Law.cong
  intro a
  apply Law.cong
  intro b
  simp [bern]
  ring
end Model


/- Each transmitted strand contributes either 0 or 1/2. Averaging the four masks
gives v, so the child probability is a sum of two independent copies of v. -/
namespace Witness
abbrev S := Bool → Bool
def bits (a b : Bool) : S := fun i => if i then a else b

lemma four (f : S → ℝ) : ∑ x, f x =
    f (bits true true) + f (bits true false) + (f (bits false true) + f (bits false false)) := by
  let e : (Bool × Bool) ≃ S :=
    ⟨fun p => bits p.1 p.2, fun x => (x true, x false), fun _ => rfl,
      fun x => by funext i; cases i <;> rfl⟩
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]; rfl

def k (x : S) : ℝ := if x true = x false then 1/2 else 0
def r (x : S) : ℝ := if x true = x false then 3/8 else 1/8
def W : Model where
  Locus := Bool
  Allele := fun _ => Bool
  freq := fun _ _ => 1/2
  freq_nonneg := by intros; norm_num
  freq_sum := by intro; norm_num [Fintype.sum_bool]
  mask := r
  mask_nonneg := by intro; unfold r; split <;> norm_num
  mask_sum := by rw [four]; norm_num [r, bits]
  mask_symm := by intro; simp [r]
  trait := fun x y => k x + k y
  trait_nonneg := by intros; unfold k; split_ifs <;> norm_num
  trait_le_one := by intros; unfold k; split_ifs <;> norm_num
  trait_symm := by intros; apply add_comm

def v (a : W.G) := W.R.E (fun m => k (W.pass m a.1 a.2))

lemma child (a b : W.G) : W.H a b = v a + v b := by
  change (∑ m, ∑ n, W.mask m * W.mask n *
    (k (W.pass m a.1 a.2) + k (W.pass n b.1 b.2))) = _
  simp only [mul_add, sum_add_distrib, v, Law.E, Model.R]
  congr 1
  · apply sum_congr rfl
    intro m _
    rw [← sum_mul, ← mul_sum, W.mask_sum, mul_one]
  · rw [sum_comm]
    apply sum_congr rfl
    intro m _
    rw [← sum_mul, ← sum_mul, W.mask_sum, one_mul]

lemma avg (g : W.G → ℝ) : W.P.E g = ∑ x : S, ∑ y : S, (1/16 : ℝ) * g (x,y) := by
  rw [Model.P, Law.pairE]
  unfold Law.E
  change (∑ x : S, (∏ _i : Bool, (1/2 : ℝ)) * ∑ y : S, (∏ _i : Bool, (1/2 : ℝ)) * g (x,y)) = _
  simp only [mul_sum, ← mul_assoc]
  norm_num

lemma val (x y : S) : v (x,y) = 3/8 * k x + 1/8 * k (bits (x true) (y false)) +
    (1/8 * k (bits (y true) (x false)) + 3/8 * k y) := by
  change (∑ m : S, r m * k (fun i => if m i then x i else y i)) = _
  rw [four]
  simp [r, k, bits]

lemma mean : W.P.E v = 1/4 := by
  rw [avg]
  norm_num [four, val, k, bits]

lemma second : W.P.E (fun a => v a ^ 2) = 21/256 := by
  rw [avg]
  norm_num [four, val, k, bits]

lemma cross : W.P.E (fun a => W.f a * v a) = 11/64 := by
  rw [avg]
  have e (x y : S) : W.f (x,y) = k x + k y := rfl
  norm_num [four, val, e, k, bits]

lemma first : W.P.E W.f = 1/2 := by
  rw [avg]
  have e (x y : S) : W.f (x,y) = k x + k y := rfl
  norm_num [four, e, k, bits]
end Witness

open Witness in
/-- Parent and child can be more alike than full siblings. -/
theorem parent_child_can_beat_siblings : ∃ M : Model, M.siblings < M.parentChild := by
  refine ⟨W, ?_⟩
  rw [Model.pc, Model.sib]
  simp only [child, add_sq, mul_add, Law.add, Law.const, Law.left, Law.right, mean, second, first, cross]
  norm_num

namespace Law
variable {A B : Type} [Fintype A] [Fintype B] (P : Law A) (Q : Law B)

lemma le {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : P.E f ≤ c :=
  (P.mono h).trans_eq (P.const c)
lemma nn {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ P.E f :=
  (P.const 0).symm.le.trans (P.mono h)
lemma absE (f : A → ℝ) : |P.E f| ≤ P.E (fun a => |f a|) := by
  unfold E
  simpa [abs_mul, abs_of_nonneg (P.pos _)] using
    (abs_sum_le_sum_abs (fun a => P.w a * f a) univ)
lemma bound {f : A → ℝ} {c : ℝ} (h : ∀ a, |f a| ≤ c) : |P.E f| ≤ c :=
  (P.absE _).trans (P.le h)
lemma jensen (f : A → ℝ) : P.E f ^ 2 ≤ P.E (fun a => f a ^ 2) := by
  have h := P.nn (fun a => sq_nonneg (f a - P.E f))
  simp only [sub_sq, add, sub, left, right, const] at h
  nlinarith
lemma inv (e : A → A) (i : Function.Involutive e) (w : ∀ a, P.w (e a) = P.w a)
    (f : A → ℝ) : P.E (fun a => f (e a)) = P.E f := by
  unfold E
  have he (x : A) : (Function.Involutive.toPerm e i) x = e x := rfl
  simpa only [he, w] using
    (Equiv.sum_comp i.toPerm (fun a => P.w a * f a))
end Law

namespace Model
variable (M : Model)
abbrev Mask := M.Locus → Bool
def neg (m : M.Mask) : M.Mask := fun i => !(m i)
def mix (m : M.Mask) (a : M.G) : M.G :=
  (M.pass m a.1 a.2, M.pass (M.neg m) a.1 a.2)
lemma negE (f : M.Mask → ℝ) : M.R.E (fun m => f (M.neg m)) = M.R.E f :=
  M.R.inv _ (by intro m; funext l; simp) M.mask_symm f

lemma shuffle (m : M.Mask) (f : M.G → ℝ) : M.P.E (fun a => f (M.mix m a)) = M.P.E f := by
  apply Law.inv
  · intro a
    ext i <;> simp [mix, pass, neg] <;> cases m i <;> simp
  · intro a
    change (∏ i, M.freq i ((M.mix m a).1 i)) * (∏ i, M.freq i ((M.mix m a).2 i)) =
      (∏ i, M.freq i (a.1 i)) * (∏ i, M.freq i (a.2 i))
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp [mix, pass, neg]
    cases m i <;> simp [mul_comm]

lemma exchange (m : M.Mask) (f : M.Strand → M.Strand → ℝ) :
    M.D.E (fun x => M.D.E (fun y => f (M.pass m x y) (M.pass (M.neg m) x y))) =
    M.D.E (fun x => M.D.E (f x)) := by
  simpa only [P, Law.pairE, mix] using M.shuffle m (fun a => f a.1 a.2)
lemma fresh (m : M.Mask) (f : M.Strand → ℝ) :
    M.P.E (fun a => f (M.pass m a.1 a.2)) = M.D.E f := by
  exact (M.shuffle m (fun a => f a.1)).trans (by simp [P, Law.pairE])

abbrev V := M.G → ℝ
abbrev Op := M.V →ₗ[ℝ] M.V
def draw (m n : M.Mask) (a b : M.G) : M.G :=
  (M.pass m a.1 b.1, M.pass n a.2 b.2)

/- Keep the coordinates selected by m and n, redrawing all others independently.
The product law makes these commuting self-adjoint projections, even with zero frequencies. -/
def K (m n : M.Mask) : M.Op where
  toFun f a := M.P.E (fun b => f (M.draw m n a b))
  map_add' f g := by ext; simp [Law.add]
  map_smul' r f := by ext; simp [Law.left]
lemma Kapp (m n : M.Mask) (f : M.V) (a : M.G) :
    M.K m n f a = M.P.E (fun b => f (M.draw m n a b)) := rfl

lemma drawEx (m n : M.Mask) (f : M.G → M.G → ℝ) :
    M.P.E (fun a => M.P.E (fun b => f (M.draw m n a b) (M.draw m n b a))) =
    M.P.E (fun a => M.P.E (f a)) := by
  have e (l : M.Mask) (x y : M.Strand) : M.pass l y x = M.pass (M.neg l) x y := by
    ext i; simp [pass, neg]; cases l i <;> simp
  simp only [P, Law.pairE, draw]
  conv_lhs => arg 2; ext; rw [Law.swap]
  conv_rhs => arg 2; ext; rw [Law.swap]
  have h (l : M.Mask) (g : M.Strand → M.Strand → ℝ) :
      M.D.E (fun a => M.D.E (fun b => g (M.pass l a b) (M.pass l b a))) =
      M.D.E (fun a => M.D.E (g a)) := by
    simpa only [← e] using M.exchange l g
  simp_rw [show ∀ x z, M.D.E (fun y => M.D.E (fun w =>
      f (x, M.pass n y w) (z, M.pass n w y))) =
      M.D.E (fun y => M.D.E (fun w => f (x,y) (z,w))) from
    fun x z => h n (fun y w => f (x,y) (z,w))]
  exact h m (fun x z => M.D.E (fun y => M.D.E (fun w => f (x,y) (z,w))))

lemma KK (m n i j : M.Mask) (f : M.V) :
    M.K m n (M.K i j f) = M.K (m ⊓ i) (n ⊓ j) f := by
  ext a
  have e (b c : M.G) : M.draw i j (M.draw m n a b) c =
      M.draw (m ⊓ i) (n ⊓ j) a (M.draw i j b c) := by
    ext l <;> simp [draw, pass] <;> split_ifs <;> simp_all
  simp only [Kapp, e]
  simpa only [Law.const] using M.drawEx i j
    (fun b _ => f (M.draw (m ⊓ i) (n ⊓ j) a b))

def dot (f g : M.V) := M.P.E (fun a => f a * g a)
lemma adj (m n : M.Mask) (f g : M.V) : M.dot f (M.K m n g) = M.dot (M.K m n f) g := by
  have e (a b : M.G) : M.draw m n (M.draw m n a b) (M.draw m n b a) = a := by
    ext i <;> simp [draw, pass] <;> split <;> simp_all
  simpa only [dot, Kapp, ← Law.left, ← Law.right, e] using
    M.drawEx m n (fun a b => f (M.draw m n a b) * g a)
lemma Kmean (m n : M.Mask) (f : M.V) : M.P.E (M.K m n f) = M.P.E f := by
  change M.P.E (fun a => M.P.E (fun b => f (M.draw m n a b))) = _
  simpa only [Law.const] using M.drawEx m n (fun a _ => f a)
lemma Kbd (m n : M.Mask) {f : M.V} {c : ℝ} (h : ∀ a, |f a| ≤ c) (a : M.G) :
    |M.K m n f a| ≤ c := M.P.bound fun _ => h _

def av (q : M.Mask → M.Op) : M.Op where
  toFun f a := M.R.E (fun m => q m f a)
  map_add' f g := by ext; simp [Law.add]
  map_smul' r f := by ext; simp [Law.left]
lemma avapp (q : M.Mask → M.Op) (f : M.V) (a : M.G) :
    M.av q f a = M.R.E (fun m => q m f a) := rfl

/- L and J redraw on opposite strands. U uses the same mask on both strands.
C removes the additive part, leaving the interaction between the two strands. -/
def L := M.av fun m => M.K m ⊤
def J := M.av fun m => M.K ⊤ (M.neg m)
def U := M.av fun m => M.K m m
def C : M.Op := (LinearMap.id - M.K ⊥ ⊤).comp (LinearMap.id - M.K ⊤ ⊥)
def T (z : M.Strand → ℝ) (a : M.G) := M.R.E fun m => z (M.pass m a.1 a.2)

lemma Kav (q : M.Mask → M.Op) (m n : M.Mask) (f : M.V) :
    M.K m n (M.av q f) = fun a => M.R.E fun i => M.K m n (q i f) a := by
  ext; exact M.P.swap M.R _
lemma commK (i j : M.Mask → M.Mask) (m n : M.Mask) (f : M.V) :
    M.K m n (M.av (fun k => M.K (i k) (j k)) f) =
    M.av (fun k => M.K (i k) (j k)) (M.K m n f) := by
  ext; simp only [Kav, avapp, KK, inf_comm]
lemma commAv (i j s t : M.Mask → M.Mask) (f : M.V) :
    M.av (fun k => M.K (i k) (j k)) (M.av (fun k => M.K (s k) (t k)) f) =
    M.av (fun k => M.K (s k) (t k)) (M.av (fun k => M.K (i k) (j k)) f) := by
  ext a
  simp only [avapp, Kav, KK]
  rw [Law.swap]
  simp only [inf_comm]

lemma Ccomm (m n : M.Mask) (f : M.V) : M.K m n (M.C f) = M.C (M.K m n f) := by
  simp [C, KK]
lemma fixed (m : M.Mask) (z : M.Strand → ℝ) :
    M.K m (M.neg m) (fun a => z (M.pass m a.1 a.2)) = (fun a => z (M.pass m a.1 a.2)) := by
  ext a
  have h (b : M.G) : M.pass m (M.pass m a.1 b.1) (M.pass (M.neg m) a.2 b.2) =
      M.pass m a.1 a.2 := by
    ext i; simp [pass, neg]; cases m i <;> simp
  simp [Kapp, draw, h]

def err (f : M.V) := M.P.E fun a => |f a|
lemma err0 (f : M.V) : 0 ≤ M.err f := M.P.nn fun _ => abs_nonneg _
lemma erradd (f g : M.V) : M.err (f+g) ≤ M.err f + M.err g := by
  unfold err
  rw [← Law.add]
  exact M.P.mono fun a => abs_add_le _ _
lemma errsub (f g : M.V) : M.err (f-g) ≤ M.err f + M.err g := by
  unfold err
  rw [← Law.add]
  exact M.P.mono fun a => abs_sub _ _
lemma errK (m n : M.Mask) (f : M.V) : M.err (M.K m n f) ≤ M.err f :=
  (M.P.mono fun a => M.P.absE fun b => f (M.draw m n a b)).trans_eq (M.Kmean m n fun a => |f a|)
lemma errav (i j : M.Mask → M.Mask) (f : M.V) :
    M.err (M.av (fun m => M.K (i m) (j m)) f) ≤ M.err f := by
  apply le_trans (M.P.mono fun a => M.R.absE fun m => M.K (i m) (j m) f a)
  rw [Law.swap]
  exact M.R.le fun m => M.errK _ _ _

lemma dotav (q : M.Mask → M.Op) (f g : M.V) :
    M.dot f (M.av q g) = M.R.E fun m => M.dot f (q m g) := by
  simp only [dot, avapp, ← Law.left]
  rw [Law.swap]


/- If f is an average of bounded terms Y m fixed by projections q m, then
⟨f,f⟩ is the average of ⟨Y m,q m f⟩. Two applications of Jensen give a
dimension-independent estimate in terms of the mean absolute error. -/
lemma strip (q : M.Mask → M.Op) (hq : ∀ m f g, M.dot f (q m g) = M.dot (q m f) g)
    (hi : ∀ m f, q m (q m f) = q m f)
    (Y : M.Mask → M.V) (hY : ∀ m, q m (Y m) = Y m) {c : ℝ}
    (bd : ∀ m a, |Y m a| ≤ c)
    (f : M.V) (hf : f = fun a => M.R.E fun m => Y m a) :
    M.err f ^ 4 ≤ c ^ 3 * M.err (M.av q f) := by
  have bf (a) : |f a| ≤ c := by rw [hf]; exact M.R.bound fun m => bd m a
  have h1 : M.err f ^ 2 ≤ M.dot f f := by
    simpa only [err, dot, ← sq, sq_abs] using M.P.jensen (fun a => |f a|)
  have h2 : M.dot f f = M.R.E fun m => M.dot (Y m) (q m f) := by
    simp_rw [hq, hY]
    conv_lhs => unfold dot; arg 2; ext; lhs; rw [hf]
    simp only [dot, ← Law.right]
    rw [Law.swap]
  have h3 : M.dot f (M.av q f) ≤ c * M.err (M.av q f) := by
    unfold err dot
    rw [← Law.left]
    exact M.P.mono fun a => (le_abs_self _).trans (by rw [abs_mul]; gcongr; apply bf)
  calc
    _ = (M.err f ^ 2) ^ 2 := by ring
    _ ≤ M.dot f f ^ 2 := by gcongr
    _ ≤ c ^ 2 * M.dot f (M.av q f) := by
      rw [h2, dotav, ← Law.left]
      apply le_trans (M.R.jensen _)
      apply Law.mono
      intro m
      rw [← hi m f, hq m f]
      unfold dot
      rw [← Law.left]
      apply le_trans (M.P.jensen _)
      apply Law.mono
      intro a
      rw [hi, mul_pow, ← sq]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact sq_le_sq.mpr ((bd _ _).trans (le_abs_self _))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg c)]

def gap (m : M.Mask) := M.K m ⊤ - M.K m m
lemma gapAdj (m : M.Mask) (f g : M.V) :
    M.dot f (M.gap m g) = M.dot (M.gap m f) g := by
  have e (x y : M.V) := M.adj m ⊤ x y
  have d (x y : M.V) := M.adj m m x y
  unfold dot at *
  simp only [gap, LinearMap.sub_apply, Pi.sub_apply, mul_sub, sub_mul, Law.sub, e, d]
lemma gapId (m : M.Mask) (f : M.V) : M.gap m (M.gap m f) = M.gap m f := by
  simp [gap, KK]
lemma gapAv (f : M.V) : M.av M.gap f = M.L f - M.U f := by
  ext; simp [gap, L, U, avapp, Law.sub]


/- The mask contribution uses only the selected coordinates and averages to zero
over the second strand. Hence K m m kills it while K m ⊤ fixes it. -/
def Supported (c : ℝ) (f : M.V) := ∃ Y : M.Mask → M.V,
  (∀ m a, |Y m a| ≤ c) ∧ (∀ m, M.K m (M.neg m) (Y m) = Y m) ∧
  (∀ m, M.K ⊤ ⊥ (Y m) = 0) ∧ f = fun a => M.R.E fun m => Y m a

lemma supC {c : ℝ} {z : M.Strand → ℝ} (hz : ∀ x, |z x| ≤ c) :
    M.Supported (4*c) (M.C (M.T z)) := by
  let Y (m : M.Mask) (a : M.G) := z (M.pass m a.1 a.2)
  refine ⟨fun m => M.C (Y m), ?_, ?_, ?_, ?_⟩
  · intro m a
    have h (b) : |(Y m - M.K ⊤ ⊥ (Y m)) b| ≤ c+c :=
      (abs_sub _ _).trans (add_le_add (hz _) (M.Kbd _ _ (fun _ => hz _) b))
    exact (abs_sub _ _).trans ((add_le_add (h a) (M.Kbd ⊥ ⊤ h a)).trans_eq (by ring))
  · intro m; rw [Ccomm, show M.K m (M.neg m) (Y m) = Y m from M.fixed m z]
  · intro m; simp [C, KK]
  · have h (i j : M.Mask) (g : M.Mask → M.V) :
        M.K i j (fun a => M.R.E fun m => g m a) =
        fun a => M.R.E fun m => M.K i j (g m) a := by
      ext; exact M.P.swap M.R _
    change M.C (fun a => M.R.E fun m => Y m a) = _
    ext; simp only [C, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_sub, h, Pi.sub_apply, Law.sub]

lemma supAv {c : ℝ} {f : M.V} (hf : M.Supported c f) (i j : M.Mask → M.Mask) :
    M.Supported c (M.av (fun m => M.K (i m) (j m)) f) := by
  obtain ⟨Y, bd, fix, cent, rfl⟩ := hf
  refine ⟨fun m => M.av (fun k => M.K (i k) (j k)) (Y m), ?_, ?_, ?_, ?_⟩
  · exact fun m a => M.R.bound fun k => M.Kbd _ _ (bd m) a
  · intro m; rw [commK, fix]
  · intro m; rw [commK, cent, map_zero]
  · ext a; simp only [avapp, Kapp]
    rw [Law.swap M.R M.R]
    apply Law.cong; intro m
    rw [Law.swap]

lemma strips {c : ℝ} {f : M.V} (hf : M.Supported c f) :
    (M.err f ^ 4 ≤ c ^ 3 * M.err (M.J f)) ∧
    (M.err f ^ 4 ≤ c ^ 3 * M.err (M.L f)) ∧
    (M.err f ^ 4 ≤ c ^ 3 * M.err (M.L f - M.U f)) := by
  obtain ⟨Y, bd, fix, cent, eq⟩ := hf
  have l (m) : M.K m ⊤ (Y m) = Y m := by
    conv_lhs => arg 2; rw [← fix m]
    rw [KK, inf_idem, top_inf_eq, fix]
  have r (m) : M.K ⊤ (M.neg m) (Y m) = Y m := by
    conv_lhs => arg 2; rw [← fix m]
    rw [KK, top_inf_eq, inf_idem, fix]
  have d (m) : M.gap m (Y m) = Y m := by
    have e : m ⊓ M.neg m = ⊥ := by ext i; simp [neg]
    have h : M.K m m (Y m) = M.K m ⊤ (M.K ⊤ ⊥ (Y m)) := by
      conv_lhs => arg 2; rw [← fix m]
      simp [KK, e]
    simp [gap, l, h, cent]
  rw [← gapAv]
  exact ⟨M.strip (fun m => M.K ⊤ (M.neg m)) (fun _ => M.adj _ _) (by intros; simp [KK])
      Y r bd f eq,
    M.strip (fun m => M.K m ⊤) (fun _ => M.adj _ _) (by intros; simp [KK])
      Y l bd f eq,
    M.strip _ M.gapAdj M.gapId Y d bd f eq⟩

def X (g : M.Strand → ℝ) (a : M.G) := g a.1
def Y (g : M.Strand → ℝ) (a : M.G) := g a.2
def row (f : M.V) (x : M.Strand) := M.D.E fun y => f (x,y)
def col (f : M.V) (y : M.Strand) := M.D.E fun x => f (x,y)
def A : M.Op := M.L.comp M.J
lemma Aapp (f : M.V) : M.A f = M.L (M.J f) := rfl
@[simp] lemma passTop (x y : M.Strand) : M.pass ⊤ x y = x := by ext; simp [pass]
@[simp] lemma passBot (x y : M.Strand) : M.pass ⊥ x y = y := by ext; simp [pass]
lemma Kx (f : M.V) : M.K ⊤ ⊥ f = M.X (M.row f) := by
  ext a; simp [Kapp, P, Law.pairE, X, row, draw]
lemma Ky (f : M.V) : M.K ⊥ ⊤ f = M.Y (M.col f) := by
  ext a; simp [Kapp, P, Law.pairE, Y, col, draw]
lemma Cform (f : M.V) (a : M.G) : M.C f a =
    f a - M.row f a.1 - (M.col f a.2 - M.P.E f) := by
  have h : M.K ⊥ ⊥ f a = M.P.E f := by simp [Kapp, draw]
  simp only [C, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, KK, inf_top_eq, Pi.sub_apply]
  simp [h, Kx, Ky, col, X, Y, row, P, Law.pairE]
  ring
lemma Cy (g : M.Strand → ℝ) : M.C (M.Y g) = 0 := by
  ext; simp [Cform, row, col, Y, P, Law.pairE]
lemma CAv (i j : M.Mask → M.Mask) (f : M.V) :
    M.C (M.av (fun k => M.K (i k) (j k)) f) =
    M.av (fun k => M.K (i k) (j k)) (M.C f) := by
  simp only [C, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub, commK]

lemma UT (z : M.Strand → ℝ) : M.U (M.T z) = M.T (M.row (M.T z)) := by
  ext a
  have e (m n : M.Mask) (b : M.G) :
      M.pass n (M.draw m m a b).1 (M.draw m m a b).2 =
      M.pass m (M.pass n a.1 a.2) (M.pass n b.1 b.2) := by
    ext i; simp [draw, pass]; cases m i <;> cases n i <;> simp
  simp only [U, avapp, Kapp, T, row, e]
  conv_lhs => arg 2; ext; rw [Law.swap]
  rw [Law.swap]
  apply Law.cong; intro n
  rw [Law.swap M.D]
  apply Law.cong; intro m
  exact M.fresh n (fun x => z (M.pass m (M.pass n a.1 a.2) x))

lemma Kleft (m : M.Mask) (f : M.V) (a : M.G) :
    M.K m ⊤ f a = M.D.E fun x => f (M.pass m a.1 x,a.2) := by
  simp [Kapp, draw, P, Law.pairE]
lemma Kright (m : M.Mask) (f : M.V) (a : M.G) :
    M.K ⊤ m f a = M.D.E fun y => f (a.1,M.pass m a.2 y) := by
  simp [Kapp, draw, P, Law.pairE]
lemma Lprod (g h : M.Strand → ℝ) :
    M.L (fun a => g a.1 * h a.2) =
    fun a => M.row (M.T g) a.1 * h a.2 := by
  ext a; simp only [L, avapp, Kleft, Law.right, row, T]
  rw [Law.swap]
lemma Lx (g : M.Strand → ℝ) : M.L (M.X g) = M.X (M.row (M.T g)) := by
  unfold X; simpa using M.Lprod g (fun _ => 1)
def childMean (f : M.V) (a b : M.G) := M.R.E fun m => M.R.E fun n =>
  f (M.pass m a.1 a.2, M.pass n b.1 b.2)
lemma Hdef (a b : M.G) : M.H a b = M.childMean M.f a b := by
  simp [childMean, H, childProb, Law.E, R, f, mul_sum, mul_assoc]
lemma HA (f : M.V) (a : M.G) :
    M.A f a = M.D.E fun x => M.D.E fun y => M.childMean f (a.1,x) (a.2,y) := by
  have e (b : M.G) : M.J f b =
      M.R.E fun m => M.D.E fun y => f (b.1,M.pass m b.2 y) := by
    simp only [J, avapp, Kright]
    exact M.negE (fun m => M.D.E fun y => f (b.1,M.pass m b.2 y))
  simp only [Aapp, L, avapp, Kleft, e, childMean]
  rw [Law.swap]
  apply Law.cong; intro x
  rw [Law.swap M.D]
  apply Law.cong; intro m
  rw [Law.swap]

lemma errT (g : M.Strand → ℝ) :
    M.err (M.T g) ≤ M.D.E (fun x => |g x|) := by
  apply le_trans (M.P.mono fun a => M.R.absE fun m => g (M.pass m a.1 a.2))
  rw [Law.swap]
  exact M.R.le fun m => (M.fresh m (fun x => |g x|)).le
lemma errRow (f : M.V) : M.err (M.T (M.row f)) ≤ M.err f := by
  apply (M.errT _).trans
  exact (M.D.mono fun x => M.D.absE fun y => f (x,y)).trans_eq (M.D.pairE M.D (fun a => |f a|)).symm
lemma errC (f : M.V) : M.err (M.C f) ≤ 4 * M.err f := by
  let g := f - M.K ⊤ ⊥ f
  have h : M.err g ≤ M.err f + M.err f := (M.errsub _ _).trans (by gcongr; apply errK)
  exact (M.errsub g (M.K ⊥ ⊤ g)).trans (by linarith [M.errK ⊥ ⊤ g])
lemma errA (f : M.V) : M.err (M.A f) ≤ M.err f :=
  (M.errav id (fun _ => ⊤) (M.J f)).trans (M.errav (fun _ => ⊤) M.neg f)
lemma errScale (r : ℝ) (f : M.V) : M.err (r • f) = |r| * M.err f := by
  simp [err, abs_mul, Law.left]

def mu := M.P.E M.f
def d := M.row M.f
lemma fp (a : M.G) : 0 ≤ M.f a := M.trait_nonneg _ _
lemma flt (a : M.G) : M.f a ≤ 1 := M.trait_le_one _ _
lemma mp : 0 ≤ M.mu := M.P.nn M.fp
lemma ml : M.mu ≤ 1 := M.P.le M.flt
lemma dp (x : M.Strand) : 0 ≤ M.d x := M.D.nn fun _ => M.fp _
lemma dl1 (x : M.Strand) : M.d x ≤ 1 := M.D.le fun _ => M.flt _

def wt (t : Bool) (a : M.G) := bern (M.f a) t
lemma wp (t : Bool) (a : M.G) : 0 ≤ M.wt t a := by
  cases t <;> simp [wt, bern, fp, flt]
lemma wl (t : Bool) (a : M.G) : M.wt t a ≤ 1 := by
  cases t <;> simp [wt, bern, fp, flt]
lemma wm (t : Bool) : M.P.E (M.wt t) = bern M.mu t := by
  cases t
  · exact (M.P.sub (fun _ => 1) M.f).trans (by simp [bern, mu])
  · rfl

variable (b : Bool → Bool → ℝ)
def predB (t : Bool) (u : ℝ) := b false t + (b true t - b false t) * u
def loss (s t : Bool) := M.P.E fun a => M.P.E fun c =>
  M.wt s a * M.wt t c * (M.H a c - b s t)^2

/- The shared child probability makes this squared loss observable from two siblings. -/
lemma lossFam (s t : Bool) : M.loss b s t =
    (1-b s t)^2 * M.family s t true true -
    (2*b s t*(1-b s t)) * M.family s t true false +
    b s t ^ 2 * M.family s t false false := by
  simp only [loss, fam, ← Law.left, ← Law.add, ← Law.sub]
  apply Law.cong; intro a; apply Law.cong; intro c
  simp only [wt, show ∀ r, bern r true = r from fun _ => rfl, show ∀ r, bern r false = 1-r from fun _ => rfl]; ring
lemma parFam : M.mu = M.family true true true true + M.family true true true false +
    (M.family true true false true + M.family true true false false) +
    (M.family true false true true + M.family true false true false +
    (M.family true false false true + M.family true false false false)) := by
  simp only [fam, ← Law.add]
  apply Law.cong; intro a
  conv_lhs => rw [← M.P.const (M.f a)]
  apply Law.cong; intro c; simp [bern]; ring

def res (t : Bool) (a c : M.G) :=
  M.wt t c * (M.H a c - predB b t (M.f a))
def delta (t : Bool) := M.P.E fun a => M.P.E fun c => |M.res b t a c|
def noise := M.P.E fun a => M.f a * (1-M.f a)
lemma np : 0 ≤ M.noise := M.P.nn fun a => mul_nonneg (M.fp a) (sub_nonneg.mpr (M.flt a))
lemma splitLoss (t : Bool) :
    M.loss b true t + M.loss b false t =
    M.P.E (fun a => M.P.E fun c => M.wt t c * (M.H a c - predB b t (M.f a))^2) +
    (bern M.mu t * (b true t - b false t)^2) * M.noise := by
  have e : (bern M.mu t * (b true t - b false t)^2) * M.noise =
      M.P.E (fun a => M.P.E fun c => M.wt t c * (b true t - b false t)^2 *
        (M.f a * (1-M.f a))) := by
    simp only [Law.right, wm, noise, Law.left]
  rw [e]
  simp only [loss, ← Law.add]
  apply Law.cong; intro a; apply Law.cong; intro c
  cases t <;> simp [wt, predB, bern] <;> ring
lemma lossBound (t : Bool) :
    M.delta b t ^ 2 + (bern M.mu t * (b true t - b false t)^2) * M.noise ≤
    M.loss b true t + M.loss b false t := by
  rw [splitLoss]
  gcongr
  apply le_trans (M.P.jensen _)
  apply Law.mono; intro a
  apply le_trans (M.P.jensen _)
  apply Law.mono; intro c
  rw [sq_abs, res, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (M.wp _ _) (M.wl _ _) (by decide)) (sq_nonneg _)

def signal (t : Bool) (x : M.Strand) :=
  M.P.E fun c => M.wt t c * M.T (fun y => M.trait x y) c
lemma sigBound (t : Bool) (x : M.Strand) : |M.signal t x| ≤ 1 := by
  apply Law.bound; intro a
  rw [abs_mul, abs_of_nonneg (M.wp _ _)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (M.wl _ _)).trans
  exact M.R.bound fun _ => by rw [abs_of_nonneg (M.trait_nonneg _ _)]; apply trait_le_one
lemma sigT (t : Bool) (a : M.G) :
    M.T (M.signal t) a = M.P.E fun c => M.wt t c * M.H a c := by
  simp only [signal, T, Hdef, childMean, f, ← Law.left]
  rw [Law.swap]
lemma Tsum (a : M.G) :
    M.T M.d a = M.T (M.signal true) a + M.T (M.signal false) a := by
  have e (x) : M.d x = M.signal true x + M.signal false x := by
    unfold signal
    rw [← Law.add]
    have h : M.d x = M.P.E (M.T (fun y => M.trait x y)) := by
      change _ = M.P.E (fun c => M.R.E fun n => M.trait x (M.pass n c.1 c.2))
      rw [Law.swap]
      exact (M.R.const _).symm.trans (M.R.cong fun m => (M.fresh m (M.trait x)).symm)
    rw [h]
    apply Law.cong; intro c; simp [wt, bern]; ring
  simp only [T, e, Law.add]
lemma residual (t : Bool) (a : M.G) :
    M.T (M.signal t) a - bern M.mu t * predB b t (M.f a) =
    M.P.E (M.res b t a) := by
  rw [sigT, ← wm]
  change _ = M.P.E (fun c => M.wt t c * (_ - _))
  simp only [mul_sub, Law.sub, Law.right]
lemma sigErr (t : Bool) :
    M.err (fun a => M.T (M.signal t) a - bern M.mu t * predB b t (M.f a)) ≤ M.delta b t := by
  simp only [err, residual]
  exact M.P.mono fun a => M.P.absE _

def slope (u : ℝ) := u * (b true true - b false true) + (1-u) * (b true false - b false false)
def shift (u : ℝ) := u * b false true + (1-u) * b false false
def e := M.delta b true + M.delta b false
def aff (u : ℝ) := shift b M.mu + slope b M.mu * u
def dev : M.V := fun a => M.T M.d a - M.aff b (M.f a)
lemma devErr : M.err (M.dev b) ≤ M.e b := by
  let r (t) (a) := M.T (M.signal t) a - bern M.mu t * predB b t (M.f a)
  have eq : M.dev b = r true + r false := by
    ext a; simp [dev, r, Tsum, aff, shift, slope, bern, predB]; ring
  rw [eq]
  exact (M.erradd _ _).trans (add_le_add (M.sigErr b true) (M.sigErr b false))

def B (a : M.G) := shift b (M.d a.2) + slope b (M.d a.2) * M.d a.1
lemma Berr : M.err (M.A M.f - M.B b) ≤ M.e b := by
  have eq (a : M.G) : (M.A M.f - M.B b) a =
      M.D.E fun x => M.D.E fun y =>
        M.res b true (a.1,x) (a.2,y) + M.res b false (a.1,x) (a.2,y) := by
    have h (u v : M.G) : M.res b true u v + M.res b false u v =
        M.H u v - (shift b (M.f v) + slope b (M.f v) * M.f u) := by
      simp [res, wt, bern, predB, shift, slope]; ring
    simp only [Pi.sub_apply, HA, h, Hdef, B, shift, slope, d, row,
      Law.add, Law.sub, Law.right, Law.left, Law.const]
  have ex (t : Bool) : M.delta b t = M.P.E fun a =>
      M.D.E fun x => M.D.E fun y => |M.res b t (a.1,x) (a.2,y)| := by
    simp only [P, Law.pairE, delta]
    apply Law.cong; intro x; rw [Law.swap]
  simp only [err, eq, e, ex, ← Law.add]
  apply Law.mono; intro a
  apply le_trans (M.D.absE _)
  apply Law.mono; intro x
  exact (M.D.absE _).trans (M.D.mono fun y => abs_add_le _ _)
lemma slopeBound (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : |slope b u| ≤ 1 := by
  have h (t) : |b true t - b false t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hb₀ true t, hb₀ false t, hb₁ true t, hb₁ false t]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hu')]
  nlinarith [h true, h false]

lemma LB (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1) :
    ∃ g, M.err (M.L (M.B b) - slope b M.mu • M.B b - M.Y g) ≤ M.e b := by
  let s (y) := shift b (M.d y)
  let r (y) := slope b (M.d y)
  refine ⟨fun y => s y + shift b M.mu * r y - slope b M.mu * s y, ?_⟩
  have eq : M.B b = M.Y s + (fun a => M.d a.1 * r a.2) := by
    ext; simp [B, Y, s, r, mul_comm]
  have h : M.L (M.Y s) = M.Y s := by ext; simp [L, avapp, Kleft, Y]
  rw [eq, map_add, h, Lprod]
  apply le_trans _ ((M.errK ⊤ ⊥ _).trans (M.devErr b))
  apply Law.mono; intro a
  rw [Kx]
  have t : M.row (M.dev b) a.1 = M.row (M.T M.d) a.1 -
      (shift b M.mu + slope b M.mu * M.d a.1) := by
    simp only [row, dev, aff, Law.sub, Law.add, Law.const, Law.left, d]
  simp only [X, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Y, t]
  convert mul_le_of_le_one_right (abs_nonneg (M.row (M.T M.d) a.1 -
    (shift b M.mu + slope b M.mu * M.d a.1))) (slopeBound b hb₀ hb₁ (M.dp a.2) (M.dl1 a.2)) using 1
  rw [← abs_mul]
  congr 1
  unfold r
  ring

lemma errTriangle (f g h : M.V) : M.err (f-h) ≤ M.err (f-g) + M.err (g-h) := by
  simpa using M.erradd (f-g) (g-h)
lemma errSymm (f g : M.V) : M.err (f-g) = M.err (g-f) := by
  simp only [err, Pi.sub_apply, abs_sub_comm (f _) (g _)]


/- The projected prediction B is affine in the first row mean. Applying L multiplies
its interaction by the slope, up to devErr. Applying U to T z gives T of its row
mean, with the same slope. C cancels the terms depending only on the second strand. -/
lemma gapBound (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1)
    (z : M.Strand → ℝ) :
    M.err (M.L (M.A (M.C (M.T z))) - M.U (M.A (M.C (M.T z)))) ≤
      20 * (M.err (M.T z - M.f) + M.e b) := by
  let F := M.T z
  let α := slope b M.mu
  let β := shift b M.mu
  let k : M.V := fun _ => β
  have hα : |α| ≤ 1 := slopeBound b hb₀ hb₁ M.mp M.ml
  have he : 0 ≤ M.e b := (M.err0 _).trans (M.devErr b)
  have hr := M.err0 (F-M.f)
  have h1 : M.err (M.A F - M.B b) ≤ M.err (F-M.f) + M.e b := by
    apply (M.errTriangle _ (M.A M.f) _).trans
    rw [← map_sub]
    exact add_le_add (M.errA _) (M.Berr b)
  have h2 : M.err (M.U F - (k + α • M.f)) ≤ M.err (F-M.f) + M.e b := by
    rw [show M.U F = M.T (M.row F) from M.UT z]
    apply (M.errTriangle _ (M.T M.d) _).trans
    have e : M.T (M.row F) - M.T M.d = M.T (M.row (F-M.f)) := by
      ext; simp [T, d, row, Law.sub]
    rw [e]
    exact add_le_add (M.errRow _) (M.devErr b)
  obtain ⟨g,hg⟩ := M.LB b hb₀ hb₁
  have h3 : M.err (M.L (M.A F) - M.L (M.B b)) ≤ M.err (F-M.f) + M.e b := by
    rw [← map_sub]
    exact (M.errav id (fun _ => ⊤) _).trans h1
  have h4 : M.err (M.U (M.A F) - (k + α • M.A M.f)) ≤ M.err (F-M.f) + M.e b := by
    have e : M.U (M.A F) = M.A (M.U F) := by
      unfold A U L J
      simp only [LinearMap.comp_apply]
      rw [commAv]
      exact congrArg M.L (M.commAv id id (fun _ => ⊤) M.neg F)
    have ek : M.A k = k := by ext; simp [Aapp, L, J, avapp, Kapp, k]
    rw [e, ← ek, ← map_smul, ← map_add, ← map_sub]
    exact (M.errA _).trans h2
  have h5 : M.err (α • (M.A M.f - M.B b)) ≤ M.e b := by
    rw [errScale]
    exact (mul_le_of_le_one_left (M.err0 _) hα).trans (M.Berr b)
  have heq : M.L (M.A (M.C F)) - M.U (M.A (M.C F)) =
      M.C (((M.L (M.A F) - M.L (M.B b)) + (M.L (M.B b) - α • M.B b - M.Y g)) -
        ((M.U (M.A F) - (k + α • M.A M.f)) + α • (M.A M.f - M.B b))) := by
    have hk : M.C k = 0 := M.Cy (fun _ => β)
    simp only [smul_sub, map_sub, map_add, map_smul, Cy, hk, Aapp, L, J, U, CAv]
    abel
  change M.err (M.L (M.A (M.C F)) - M.U (M.A (M.C F))) ≤ 20 * (M.err (F-M.f) + M.e b)
  rw [heq]
  apply (M.errC _).trans
  have H := M.errsub _ _ |>.trans (add_le_add ((M.erradd _ _).trans (add_le_add h3 hg))
    ((M.erradd _ _).trans (add_le_add h4 h5)))
  exact (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 4)).trans (by linarith)

def addF (a : M.G) := M.d a.1 + M.d a.2 - M.mu
def spread := M.D.E fun x => |M.d x - M.mu|
lemma addDiff (a : M.G) : M.f a - M.addF a = M.C M.f a := by
  have h (y) : M.col M.f y = M.d y :=
    M.D.cong fun x => M.trait_symm _ _
  rw [Cform, h]
  unfold addF d mu; ring
lemma dm : M.D.E M.d = M.mu := (M.D.pairE M.D M.f).symm

/- For an additive trait probability, the interaction of its Bernoulli variance is
exactly minus twice the product of the two centered row means. -/
lemma Cquad (a : M.G) :
    M.C (fun u => M.addF u * (1-M.addF u)) a =
    -2 * ((M.d a.1 - M.mu) * (M.d a.2 - M.mu)) := by
  have h (x y) : M.addF (x,y) * (1-M.addF (x,y)) =
      (M.d x * (1+2*M.mu) - M.d x^2) + (M.d y * (1+2*M.mu) - M.d y^2) -
      2 * (M.d x * M.d y) - (M.mu + M.mu^2) := by unfold addF; ring
  obtain ⟨x,y⟩ := a
  rw [Cform]
  simp only [row, col, P, Law.pairE, h, Law.add, Law.sub, Law.left, Law.right, Law.const, dm]
  ring
lemma spreadBound : 2 * M.spread ^ 2 ≤ 4 * (M.noise + 4 * M.err (M.C M.f)) := by
  let g : M.V := fun u => M.addF u * (1-M.addF u)
  have h : M.err (M.C g) = 2 * M.spread ^ 2 := by
    simp only [err, g, Cquad, P, Law.pairE, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2),
      Law.left, Law.right, spread]
    ring
  rw [← h]
  apply (M.errC _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold noise err
  rw [← Law.left, ← Law.add]
  apply Law.mono; intro a
  rw [← addDiff]
  have hf := M.fp a
  have hl := M.flt a
  have he : |1 - M.f a - M.addF a| ≤ 4 := by
    unfold addF
    rw [abs_le]
    constructor <;> linarith [M.mp, M.ml, M.dp a.1, M.dp a.2, M.dl1 a.1, M.dl1 a.2]
  have e : g a = M.f a * (1-M.f a) - (1-M.f a-M.addF a)*(M.f a-M.addF a) := by
    unfold g; ring
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg hf (sub_nonneg.mpr hl)), abs_mul]
  gcongr

lemma star : M.mu * (1-M.mu) ≤ M.noise + M.err (M.C M.f) + 2*M.spread := by
  have h : M.mu * (1-M.mu) ≤ M.noise + M.P.E (fun a => |M.f a - M.mu|) := by
    unfold noise
    rw [← Law.add, ← M.P.const (M.mu * _)]
    apply Law.mono; intro a
    have h1 : |1-M.mu-M.f a| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [M.mp, M.ml, M.fp a, M.flt a]
    have e := mul_le_of_le_one_right (abs_nonneg (M.f a - M.mu)) h1
    rw [← abs_mul] at e
    linarith [neg_le_abs ((M.f a-M.mu)*(1-M.mu-M.f a))]
  have h2 : M.P.E (fun a => |M.f a - M.mu|) ≤ M.err (M.C M.f) + 2*M.spread := by
    have e : 2*M.spread = M.P.E (fun a => |M.d a.1-M.mu| + |M.d a.2-M.mu|) := by
      simp [P, Law.pairE, Law.add, spread, two_mul]
    rw [e, err, ← Law.add]
    apply Law.mono; intro a
    rw [← addDiff]
    conv_lhs => arg 1; rw [show M.f a - M.mu = M.f a - M.addF a +
      ((M.d a.1-M.mu)+(M.d a.2-M.mu)) by unfold addF; ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  linarith

lemma swapFamily (s t : Bool) : M.family s t true true = M.family t s true true := by
  rw [fam, fam, Law.swap]
  apply Law.cong; intro a; apply Law.cong; intro c
  have h : M.H c a = M.H a c := by
    rw [Hdef, Hdef, childMean, childMean, Law.swap]
    exact M.R.cong fun _ => M.R.cong fun _ => M.trait_symm _ _
  rw [h, mul_comm (bern (M.f c) s)]


/- Fix a column in which the copying rule distinguishes the first parent. Invert
its affine prediction after averaging over the second parent with that trait. -/
def recover (t : Bool) (p : ℝ) (x : M.Strand) :=
  (M.signal t x - bern p t * b false t) / (bern p t * (b true t - b false t))
lemma recBound (t : Bool) (p : ℝ) (x : M.Strand) :
    |M.recover b t p x| ≤ (1 + |bern p t * b false t|) / |bern p t * (b true t - b false t)| := by
  rw [recover, abs_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (M.sigBound t x) le_rfl))
    (abs_nonneg _)

lemma recErr (t : Bool) (p : ℝ) (hn : bern p t * (b true t - b false t) ≠ 0) :
    M.err (M.T (M.recover b t p) - M.f) ≤
    |(bern p t * (b true t - b false t))⁻¹| *
      (M.delta b t + |bern M.mu t - bern p t| * (|b false t| + |b true t - b false t|)) := by
  let q := bern p t * (b true t - b false t)
  let r (a) := M.T (M.signal t) a - bern M.mu t * predB b t (M.f a)
  let v (a) := (bern M.mu t - bern p t) * predB b t (M.f a)
  have e : M.T (M.recover b t p) - M.f = q⁻¹ • (r+v) := by
    ext a
    simp only [T, recover, div_eq_mul_inv, Law.right, Law.sub, Law.const,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, r, v, predB, q]
    linear_combination M.f a * (inv_mul_cancel₀ hn)
  rw [e, errScale]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (M.erradd _ _).trans
  apply add_le_add (M.sigErr b t)
  apply M.P.le; intro a
  unfold v predB
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (M.fp _)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (M.flt _))
end Model

open Filter Topology
variable {F : Filter Model}

lemma powSmall {f g : Model → ℝ} {n : ℕ}
    (hf : ∀ M, 0 ≤ f M) (h : ∀ M, f M ^ n ≤ g M) (hg : Tendsto g F (𝓝 0)) :
    Tendsto f F (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha; exact Eventually.of_forall fun M => ha.trans_le (hf M)
  · intro a ha
    filter_upwards [hg.eventually (gt_mem_nhds (pow_pos ha n))] with M hM
    exact lt_of_not_ge fun h' =>
      (not_lt_of_ge ((pow_le_pow_left₀ ha.le h' n).trans (h M))) hM

def Fits (F : Filter Model) (p : ℝ) (b : Bool → Bool → ℝ) := ∀ s t u v,
  Tendsto (fun M : Model => M.family s t u v) F (𝓝 (copying p b s t u v))

namespace Fits
variable {p : ℝ} {b : Bool → Bool → ℝ} (h : Fits F p b)
include h
lemma mean : Tendsto Model.mu F (𝓝 p) := by
  have e (s t : Bool) := ((h s t true true).add (h s t true false)).add
    ((h s t false true).add (h s t false false))
  have H := (e true true).add (e true false)
  simp only [← Model.parFam] at H
  convert H using 2
  simp [copying, bern]; ring
lemma loss (s t : Bool) : Tendsto (fun M => M.loss b s t) F (𝓝 0) := by
  have H := (((h s t true true).const_mul ((1-b s t)^2)).sub
    ((h s t true false).const_mul (2*b s t*(1-b s t)))).add
    ((h s t false false).const_mul (b s t ^ 2))
  simp only [← Model.lossFam] at H
  convert H using 2
  simp only [copying, show ∀ r, bern r true = r from fun _ => rfl,
    show ∀ r, bern r false = 1-r from fun _ => rfl]
  ring

lemma bernMean (t : Bool) : Tendsto (fun M => bern M.mu t) F (𝓝 (bern p t)) := by
  cases t
  · exact tendsto_const_nhds.sub h.mean
  · exact h.mean

lemma losses (t : Bool) :
    Tendsto (fun M => M.loss b true t + M.loss b false t) F (𝓝 0) := by
  simpa using (h.loss true t).add (h.loss false t)

lemma delta (t : Bool) : Tendsto (fun M => M.delta b t) F (𝓝 0) := by
  apply powSmall (n:=2) (fun M => M.P.nn fun a => M.P.nn fun c => abs_nonneg _) _ (h.losses t)
  intro M
  have hm : 0 ≤ bern M.mu t := by rw [← M.wm t]; exact M.P.nn (M.wp t)
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hm (sq_nonneg _)) M.np)).trans
    (M.lossBound b t)
lemma total : Tendsto (fun M => M.e b) F (𝓝 0) := by
  simpa [Model.e] using (h.delta true).add (h.delta false)

lemma noise (t : Bool) (ht : 0 < bern p t) (hd : b true t ≠ b false t) :
    Tendsto Model.noise F (𝓝 0) := by
  let w (M : Model) := bern M.mu t * (b true t - b false t)^2
  have hp := mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr hd))
  have hw : Tendsto w F (𝓝 (bern p t * (b true t - b false t)^2)) :=
    (h.bernMean t).mul_const _
  have H := (h.losses t).div hw hp.ne'
  rw [zero_div] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Eventually.of_forall Model.np
  filter_upwards [hw.eventually (lt_mem_nhds hp)] with M hM
  apply (le_div_iff₀ hM).mpr
  rw [mul_comm]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (M.lossBound b t)

lemma recovered (t : Bool) (hn : bern p t * (b true t - b false t) ≠ 0) :
    Tendsto (fun M => M.err (M.T (M.recover b t p) - M.f)) F (𝓝 0) := by
  have H := ((h.delta t).add (((h.bernMean t).sub_const (bern p t)).abs.mul_const
    (|b false t| + |b true t - b false t|))).const_mul |(bern p t * (b true t - b false t))⁻¹|
  simp only [sub_self, abs_zero, zero_mul, add_zero, mul_zero] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
    (fun M => M.err0 _) (fun M => M.recErr b t p hn)

omit h in
lemma stripLim {f g : Model → ℝ} (c : ℝ) (hf : ∀ M, 0 ≤ f M)
    (le : ∀ M, f M ^ 4 ≤ c^3 * g M) (hg : Tendsto g F (𝓝 0)) :
    Tendsto f F (𝓝 0) :=
  powSmall (n:=4) hf le (by simpa only [mul_zero] using hg.const_mul (c^3))


/- Remove the averages in order using the same bound on the mask contributions
at every stage. The number of loci can vary along the filter. -/
lemma interaction (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1)
    (t : Bool) (hn : bern p t * (b true t - b false t) ≠ 0) :
    Tendsto (fun M => M.err (M.C M.f)) F (𝓝 0) := by
  let z (M : Model) := M.recover b t p
  let u (M : Model) := M.C (M.T (z M))
  let c := 4 * ((1 + |bern p t * b false t|) / |bern p t * (b true t - b false t)|)
  have hs (M : Model) : M.Supported c (u M) := M.supC (M.recBound b t p)
  have hj (M : Model) : M.Supported c (M.J (u M)) :=
    M.supAv (hs M) (fun _ => ⊤) M.neg
  have ha (M : Model) : M.Supported c (M.A (u M)) :=
    M.supAv (hj M) id (fun _ => ⊤)
  have H := ((h.recovered t hn).add h.total).const_mul 20
  simp only [add_zero, mul_zero] at H
  have lim : Tendsto (fun M => M.err (M.L (M.A (u M)) - M.U (M.A (u M)))) F (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun M => M.err0 _) (fun M => M.gapBound b hb₀ hb₁ (z M))
  have la : Tendsto (fun M => M.err (M.A (u M))) F (𝓝 0) :=
    stripLim c (fun M => M.err0 _) (fun M => (M.strips (ha M)).2.2) lim
  have lj : Tendsto (fun M => M.err (M.J (u M))) F (𝓝 0) :=
    stripLim c (fun M => M.err0 _) (fun M => (M.strips (hj M)).2.1) la
  have lu : Tendsto (fun M => M.err (u M)) F (𝓝 0) :=
    stripLim c (fun M => M.err0 _) (fun M => (M.strips (hs M)).1) lj
  have he := lu.add ((h.recovered t hn).const_mul 4)
  simp only [mul_zero, add_zero] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun M => M.err0 _)
  intro M
  have e := M.errsub (u M) (M.C (M.T (z M) - M.f))
  apply le_trans _ (add_le_add le_rfl (M.errC _))
  simpa only [u, map_sub, sub_sub_cancel] using e

lemma impossible [F.NeBot] (hp₀ : 0 < p) (hp₁ : p < 1)
    (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1)
    (hb : ¬ ∃ c, ∀ s t, b s t = c) : False := by
  have hs := tendsto_nhds_unique (h true false true true)
    (show Tendsto (fun M : Model => M.family true false true true) F
        (𝓝 (copying p b false true true true)) by
      simp_rw [Model.swapFamily _ true false]; exact h false true true true)
  simp [copying, bern] at hs
  have hs' : b true false = b false true := by
    have he : b true false ^ 2 = b false true ^ 2 := by
      apply mul_left_cancel₀ (mul_pos hp₀ (sub_pos.mpr hp₁)).ne'
      linear_combination hs
    nlinarith [hb₀ true false, hb₀ false true]
  obtain ⟨t,hd⟩ : ∃ t, b true t ≠ b false t := by
    by_contra! hh
    apply hb
    refine ⟨b false false, ?_⟩
    intro s t; cases s <;> cases t <;> grind
  have ht : 0 < bern p t := by cases t; exact sub_pos.mpr hp₁; exact hp₀
  have hn := h.noise t ht hd
  have hi := h.interaction hb₀ hb₁ t (mul_ne_zero ht.ne' (sub_ne_zero.mpr hd))
  have he := (hn.add (hi.const_mul 4)).const_mul 4
  simp only [mul_zero, add_zero] at he
  have hdlim : Tendsto Model.spread F (𝓝 0) := by
    apply powSmall (n:=2) (fun M => M.D.nn fun _ => abs_nonneg _) _ he
    intro M; change M.spread ^ 2 ≤ _; linarith [M.spreadBound, sq_nonneg M.spread]
  have hr := (hn.add hi).add (hdlim.const_mul 2)
  simp only [mul_zero, add_zero] at hr
  exact (not_le_of_gt (mul_pos hp₀ (sub_pos.mpr hp₁)))
    (le_of_tendsto_of_tendsto (h.mean.mul (tendsto_const_nhds.sub h.mean)) hr
      (Eventually.of_forall Model.star))
end Fits
/-- No number of genes can imitate a rule that looks only at the parents' traits, even approximately. -/
theorem genes_cannot_copy_traits (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (b : Bool → Bool → ℝ)
    (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1) (hb : ¬ ∃ c, ∀ s t, b s t = c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : Model, ∃ t₁ t₂ c₁ c₂, ε ≤ |M.family t₁ t₂ c₁ c₂ - copying p b t₁ t₂ c₁ c₂| := by
  by_contra! H
  have H' : ∀ r : ℝ, ∃ M : Model, 0 < r → ∀ s t u v,
      |M.family s t u v - copying p b s t u v| < r := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨M,hM⟩ := H r hr
      exact ⟨M,fun _ => hM⟩
    exact ⟨Witness.W, fun h => (hr h).elim⟩
  choose m hm using H'
  have h : Fits (map m (𝓝[>] (0:ℝ))) p b := by
    intro s t u v
    rw [tendsto_map'_iff]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with r hr he
    rw [Real.dist_eq]
    exact (hm r hr s t u v).trans he
  exact h.impossible hp₀ hp₁ hb₀ hb₁ hb

namespace Model
variable (M : Model)
def flip (m n : M.Mask) : M.Mask := fun i => if m i then n i else !(n i)
lemma mix_pass (m n : M.Mask) (a : M.G) :
    M.pass n (M.mix m a).1 (M.mix m a).2 = M.pass (M.flip m n) a.1 a.2 := by
  ext i; simp [mix, flip, pass, neg]; cases m i <;> cases n i <;> simp

lemma single (h : M.GeneByGene) (l : M.Locus) (a : M.G) :
    M.f (M.mix (fun i => decide (i ≠ l)) a) = M.f a := by
  have e : M.mix (fun i => decide (i ≠ l)) a =
      (Function.update a.1 l (a.2 l), Function.update a.2 l (a.1 l)) := by
    ext i <;> by_cases hi : i = l <;> simp [mix, pass, neg, hi] <;> subst i <;> simp
  rw [e]; exact h _ _ _

lemma localF (h : M.GeneByGene) (m : M.Mask) (a : M.G) : M.f (M.mix m a) = M.f a := by
  suffices ∀ s : Finset M.Locus, M.f (M.mix (fun i => if i ∈ s then m i else true) a) = M.f a by
    simpa using this univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    have hn : M.neg ⊤ = ⊥ := by ext; simp [neg]
    change M.f (M.mix _ _) = _
    simp only [notMem_empty, ite_false]
    change M.f (M.mix ⊤ _) = _
    simp [mix, hn]
  | @insert l s hl ih =>
    let n : M.Mask := fun i => if i ∈ s then m i else true
    cases e : m l
    · have eq : M.mix (fun i => if i ∈ insert l s then m i else true) a =
          M.mix (fun i => decide (i ≠ l)) (M.mix n a) := by
        ext i <;> by_cases hi : i = l <;> simp [mix, pass, neg, n, hi, hl, e]
      rw [eq, M.single h]; exact ih
    · have eq : (fun i => if i ∈ insert l s then m i else true) = n := by
        funext i; by_cases hi : i = l <;> simp [hi, e, n]
      rw [eq]; exact ih

lemma pcK (h : M.GeneByGene) : M.parentChild = M.dot M.f (M.K ⊤ ⊥ M.f) := by
  rw [pc, Kx]
  have e (a : M.G) : M.P.E (fun c => M.H a c) = M.T M.d a := by
    rw [Tsum, sigT, sigT, ← Law.add]
    apply Law.cong; intro c; simp [wt, bern]; ring
  simp only [dot, Law.left, e]
  simp only [T, ← Law.left]
  rw [Law.swap]
  exact (M.R.cong fun m => by
    have hm := M.shuffle m (fun a => M.f a * M.X (M.row M.f) a)
    simp only [localF M h] at hm
    exact hm
    ).trans (M.R.const _)


/- Uniformly swapping the strands at each locus averages any transmission law
to the uniform law. Jensen bounds the resulting sibling probability. -/
def fair : Law M.Mask where
  w _ := (Fintype.card M.Mask : ℝ)⁻¹
  pos _ := by positivity
  total := by simp

lemma flipE (n : M.Mask) (g : M.Mask → ℝ) :
    M.fair.E (fun m => g (M.flip m n)) = M.fair.E g := by
  apply Law.inv
  · intro m; funext i; simp [flip]; cases m i <;> cases n i <;> simp
  · intro; rfl
lemma flipE' (n : M.Mask) (g : M.Mask → ℝ) :
    M.fair.E (fun m => g (M.flip n m)) = M.fair.E g := by
  apply Law.inv
  · intro m; funext i; simp [flip]; cases n i <;> simp
  · intro; rfl

def HH (a c : M.G) := M.fair.E fun m => M.fair.E fun n =>
    M.f (M.pass m a.1 a.2, M.pass n c.1 c.2)
lemma Havg (a c : M.G) :
    M.fair.E (fun i => M.fair.E fun j => M.H (M.mix i a) (M.mix j c)) = M.HH a c := by
  simp only [Hdef, childMean, mix_pass]
  conv_lhs =>
    arg 2; ext; rw [Law.swap]
    arg 2; ext; rw [Law.swap]
    arg 2; ext; rw [M.flipE _ (fun n => M.f (_, M.pass n c.1 c.2))]
  simp only [Law.const]
  rw [Law.swap]
  apply Eq.trans _ (M.R.const (M.HH a c))
  apply Law.cong; intro m
  exact M.flipE m (fun i => M.fair.E fun n => M.f (M.pass i a.1 a.2, M.pass n c.1 c.2))

lemma fairLower : M.P.E (fun a => M.P.E (fun c => M.HH a c ^ 2)) ≤ M.siblings := by
  have hh (a c : M.G) : M.HH a c ^ 2 ≤
      M.fair.E (fun i => M.fair.E fun j => M.H (M.mix i a) (M.mix j c) ^ 2) := by
    rw [← Havg]
    exact (M.fair.jensen _).trans (M.fair.mono fun _ => M.fair.jensen _)
  apply (M.P.mono fun a => M.P.mono fun c => hh a c).trans
  rw [sib]
  apply le_of_eq
  conv_lhs =>
    arg 2; ext; rw [Law.swap]
    arg 2; ext; rw [Law.swap]
    arg 2; ext; rw [M.shuffle _ (fun b => M.H _ b ^ 2)]
  simp only [Law.const]
  rw [Law.swap]
  exact (M.fair.cong fun i => M.shuffle i (fun a => M.P.E fun c => M.H a c ^ 2)).trans (M.fair.const _)

lemma HHmix (i j : M.Mask) (a c : M.G) :
    M.HH (M.mix i a) (M.mix j c) = M.HH a c := by
  simp only [HH, mix_pass]
  have h (x : M.Strand) := M.flipE' j (fun n => M.f (x, M.pass n c.1 c.2))
  simp_rw [h]
  exact M.flipE' i (fun m => M.fair.E fun n => M.f (M.pass m a.1 a.2, M.pass n c.1 c.2))

def energy (m n : M.Mask) := M.dot M.f (M.K m n M.f)
lemma fairEq : M.P.E (fun a => M.P.E (fun c => M.HH a c ^ 2)) =
    M.fair.E fun m => M.fair.E fun n => M.energy m n := by
  let g (a c : M.G) := M.f (a.1,c.1) * M.HH a c
  have h (a c : M.G) : M.HH a c ^ 2 =
      M.fair.E fun i => M.fair.E fun j => g (M.mix i a) (M.mix j c) := by
    simp only [g, HHmix, Law.right, sq]; rfl
  simp_rw [h]
  conv_lhs =>
    arg 2; ext; rw [Law.swap]
    arg 2; ext; rw [Law.swap]
    arg 2; ext; rw [M.shuffle _ (g _)]
  simp only [Law.const]
  rw [Law.swap]
  have e := M.fair.cong fun i => M.shuffle i (fun a => M.P.E (g a))
  rw [e, Law.const]
  simp only [g, HH, energy, dot, Kapp, draw, P, Law.pairE, ← Law.left]
  conv_lhs =>
    arg 2; ext; rw [Law.swap]
  have move (v : M.Strand → M.Mask → M.Mask → ℝ) :
      M.D.E (fun x => M.fair.E fun m => M.fair.E fun n => v x m n) =
      M.fair.E (fun m => M.fair.E fun n => M.D.E fun x => v x m n) := by
    rw [Law.swap]; apply Law.cong; intro m; rw [Law.swap]
  simp only [move]

lemma energyInt (m n i j : M.Mask) :
    M.dot (M.K m n M.f) (M.K i j M.f) = M.energy (m ⊓ i) (n ⊓ j) := by
  rw [← adj, KK]; rfl

/- Expand the squared norm of the component retained by the union but missed
by both projections separately. -/
lemma supermod (m n i j : M.Mask) :
    M.energy m n + M.energy i j ≤ M.energy (m ⊔ i) (n ⊔ j) + M.energy (m ⊓ i) (n ⊓ j) := by
  let a := M.K (m ⊔ i) (n ⊔ j) M.f
  let b := M.K m n M.f
  let c := M.K i j M.f
  let d := M.K (m ⊓ i) (n ⊓ j) M.f
  have h : 0 ≤ M.dot (a-b-c+d) (a-b-c+d) := M.P.nn fun x => mul_self_nonneg _
  have add (u v w : M.V) : M.dot (u+v) w = M.dot u w + M.dot v w := by
    simp [dot, add_mul, Law.add]
  have add' (u v w : M.V) : M.dot u (v+w) = M.dot u v + M.dot u w := by
    simp [dot, mul_add, Law.add]
  have sub (u v w : M.V) : M.dot (u-v) w = M.dot u w - M.dot v w := by
    simp [dot, sub_mul, Law.sub]
  have sub' (u v w : M.V) : M.dot u (v-w) = M.dot u v - M.dot u w := by
    simp [dot, mul_sub, Law.sub]
  simp only [add, add', sub, sub', a,b,c,d, energyInt] at h
  simp [inf_comm] at h
  linarith

def setBit (l : M.Locus) (m : M.Mask) (v : Bool) : M.Mask := fun i => if i = l then v else m i

lemma energySwap (h : M.GeneByGene) (l : M.Locus) (m n : M.Mask) :
    M.energy (M.setBit l m true) (M.setBit l n false) =
    M.energy (M.setBit l m false) (M.setBit l n true) := by
  let q : M.Mask := fun i => decide (i ≠ l)
  have e (a b : M.G) : M.draw (M.setBit l m true) (M.setBit l n false)
      (M.mix q a) (M.mix q b) =
      M.mix q (M.draw (M.setBit l m false) (M.setBit l n true) a b) := by
    ext i <;> by_cases hi : i = l <;> simp [mix, draw, pass, neg, setBit, q, hi]
  simp only [energy, dot, Kapp]
  conv_lhs =>
    rw [← M.shuffle q]
    arg 2; ext; rhs; rw [← M.shuffle q]
  simp only [e, localF M h]

lemma fourEnergy (l : M.Locus) (m n : M.Mask) :
    M.energy (M.setBit l m true) (M.setBit l n false) +
      M.energy (M.setBit l m false) (M.setBit l n true) ≤
    M.energy (M.setBit l m true) (M.setBit l n true) +
      M.energy (M.setBit l m false) (M.setBit l n false) := by
  have le (i) : M.setBit l i false ≤ M.setBit l i true := by
    intro j; by_cases hj : j = l <;> simp [setBit, hj]
  simpa only [sup_eq_left.mpr (le m), sup_eq_right.mpr (le n),
    inf_eq_right.mpr (le m), inf_eq_left.mpr (le n)] using
    M.supermod (M.setBit l m true) (M.setBit l n false)
      (M.setBit l m false) (M.setBit l n true)

lemma fairBit (l : M.Locus) (g : M.Mask → ℝ) :
    M.fair.E g = M.fair.E fun m =>
      (g (M.setBit l m true) + g (M.setBit l m false)) / 2 := by
  let q : M.Mask := fun i => decide (i ≠ l)
  have e (m) : g (M.setBit l m true) + g (M.setBit l m false) = g m + g (M.flip q m) := by
    have e1 : M.setBit l m (m l) = m := by ext i; by_cases hi : i = l <;> simp [setBit, hi]
    have e2 : M.setBit l m (!(m l)) = M.flip q m := by
      ext i; by_cases hi : i = l <;> simp [setBit, flip, q, hi]
    cases hm : m l <;> simp [hm] at e1 e2 <;> rw [e1, e2]; ring
  simp only [e, div_eq_mul_inv, Law.right, Law.add, flipE']
  ring

def force (s : Finset M.Locus) (v : Bool) (m : M.Mask) : M.Mask :=
  fun i => if i ∈ s then v else m i
def score (s : Finset M.Locus) :=
  M.fair.E fun m => M.fair.E fun n => M.energy (M.force s true m) (M.force s false n)

/- At one locus the two split choices have equal energy by local symmetry.
Their sum is bounded by the sum for both and neither, so forcing the first
split cannot increase the average energy. -/
lemma step (h : M.GeneByGene) (s : Finset M.Locus) (l : M.Locus) (hl : l ∉ s) :
    M.score (insert l s) ≤ M.score s := by
  have eq (v w : Bool) (m) :
      M.force s v (M.setBit l m w) = M.setBit l (M.force s v m) w := by
    ext i; by_cases hi : i = l <;> simp [force, setBit, hi, hl]
  have e (v : Bool) (m) : M.force (insert l s) v m = M.setBit l (M.force s v m) v := by
    ext i; by_cases hi : i = l <;> simp [force, setBit, hi]
  unfold score
  conv_rhs => rw [M.fairBit l]
  apply Law.mono; intro m
  simp only [div_eq_mul_inv, ← Law.add, ← Law.right]
  conv_rhs => rw [M.fairBit l]
  apply Law.mono; intro n
  simp only [eq, e]
  have h1 := M.energySwap h l (M.force s true m) (M.force s false n)
  have h2 := M.fourEnergy l (M.force s true m) (M.force s false n)
  linarith

lemma allScore (h : M.GeneByGene) : M.energy ⊤ ⊥ ≤
    M.fair.E fun m => M.fair.E fun n => M.energy m n := by
  have hs (s : Finset M.Locus) : M.score s ≤ M.score ∅ := by
    induction s using Finset.induction_on with
    | empty => exact le_rfl
    | @insert i s hi ih => exact (M.step h s i hi).trans ih
  have e (v m) : M.force ∅ v m = m := by ext; simp [force]
  have t (m) : M.force univ true m = ⊤ := by ext; simp [force]
  have f (m) : M.force univ false m = ⊥ := by ext; simp [force]
  simpa only [score, e, t, f, Law.const] using hs univ
end Model


/-- That needs an effect of which versions lie together on a strand. -/
theorem siblings_at_least_parent_child (M : Model) (h : M.GeneByGene) : M.parentChild ≤ M.siblings := by
  rw [M.pcK h]
  exact (M.allScore h).trans (M.fairEq.symm.le.trans M.fairLower)

end
end Heredity
