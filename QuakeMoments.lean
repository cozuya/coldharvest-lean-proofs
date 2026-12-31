module
public import Mathlib
public import QuakeTiming
public import QuakeMoments.Foundations
@[expose] public section
noncomputable section

namespace QuakeMoments

open QuakeTiming MeasureTheory
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'}
variable {B : Ω → ℝ → ℝ} {B' : Ω' → ℝ → ℝ}
variable {h g : ℝ → ℝ}
open Filter Topology


namespace Filters
open QuakeMoments.Filters.Cycle

variable {R Q : ℝ → ℝ} {s x e b p c ε a : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {F G H : Operator} {l u : Operatorˣ} {m : ℕ}

lemma Cycle.turn_twice (r : Resolvent h R) (q : Resolvent g Q) (F : Operator) :
    turn (phase q) (turn (phase r) F) = (rotation r q).val * F := by
  have hi : star (phase r).val = ((phase r)⁻¹).val := congrArg Units.val (phase_reflect r)
  rw [turn,turn,star_mul,star_star,hi,rotation,Units.val_mul]
  ac_rfl

lemma Cycle.step_spin (u : Operatorˣ) (i : ℤ) (F : Operator) :
    u.val * (spin u i * F) = spin u (i+1) * F := by
  rw [spin,spin,zpow_add,zpow_one,Units.val_mul,mul_comm _ u.val,mul_assoc]

lemma mixed_swap (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F G H : Operator) (s x c : ℝ) :
    mixedAt P B r F G H s x c = mixedAt P B r G F H s x c := by
  unfold mixedAt momentAt
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => mul_left_comm _ _ _)

lemma diagonal (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F H : Operator) (s x e : ℝ) :
    mixedAt P B r F F H s x (1/e^4) = pairPower P B r F H s x e 2 2 := by
  rw [mixedAt,momentAt,← integral_const_mul,pairPower]
  exact integral_congr_ae (ae_of_all _ fun ω => by dsimp; simp only [div_eq_mul_inv]; ring)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma mixed_reflect (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (F G H : Operator)
    (hh : H.toProd.1 = 0) (x c : ℝ) :
    mixedAt P B r F G H s x c = mixedAt P B r (turn (phase r) F) (turn (phase r) G)
      (turn (phase r) H) s (-x) c := by
  have h := triple_reflect hB r h0 hs F G H hh x (fun y z v => y*(z*v^2)) (by fun_prop)
  simp only [Even.neg_pow (by decide : Even 2),neg_mul,mul_neg,neg_neg] at h
  exact congrArg (c * ·) h

lemma mixed_sub (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0)
    (F F' G H : Operator) (hh : H.toProd.1 = 0) (x c : ℝ) :
    mixedAt P B r (F-F') G H s x c = mixedAt P B r F G H s x c -
      mixedAt P B r F' G H s x c := by
  rw [mixedAt,mixedAt,mixedAt,moment_sub hB hm r h0 (mixed_square_lp hB hm r h0 G H hh x),mul_sub]

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

variable {R Q : ℝ → ℝ} {s x e b p c ε a : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {F G H : Operator} {l u : Operatorˣ} {m : ℕ}

def crossFour (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (s x c ε : ℝ) (F G H : Operator) : Prop :=
  |mixedAt P B r F G H s x c - mixedAt P' B' q F G H s x c| ≤ ε

/-- For i and j, compare the mixed product before and after reflection
in the first model. Both are ordinary comparisons of two expectations. -/
def compareFour (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (s c ε : ℝ) (m : ℕ) (G : Operator) : Prop :=
  let u := rotation r q
  let l := phase r
  ∀ x, ∀ i ∈ Orbit.band m, ∀ j ∈ Orbit.band (2*m),
    let A := spin u i * G
    let F := spin u j - A
    let H := spin u i * difference l
    crossFour P B P' B' r q s x c ε F A H ∧
    crossFour P B P' B' r q s (-x) c ε (turn l F) (turn l A) (turn l H)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma shift_four (hB : IsBackground P B) (hB' : IsBackground P' B')
    (h0 : Good P B 0) (hs : Good P B s) (h0' : Good P' B' 0) (hs' : Good P' B' s)
    (hh : H.toProd.1 = 0)
    (h1 : crossFour P B P' B' r q s (-x) c ε (turn (phase r) F) (turn (phase r) G)
      (turn (phase r) H))
    (h2 : crossFour P B P' B' r q s x c ε ((rotation r q).val * F)
      ((rotation r q).val * G) ((rotation r q).val * H)) :
    |mixedAt P B r ((rotation r q).val * F) ((rotation r q).val * G) ((rotation r q).val * H)
      s x c - mixedAt P B r F G H s x c| ≤ 2*ε := by
  have hh' : (turn (phase r) H).toProd.1 = 0 := by simp [turn,hh]
  unfold crossFour at h1 h2
  rw [mixed_reflect hB' q h0' hs' _ _ _ hh',turn_twice,turn_twice,turn_twice,neg_neg,
    ← mixed_reflect hB r h0 hs F G H hh] at h1
  rw [abs_sub_comm] at h1
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)

lemma compareFour.walk (hB : IsBackground P B) (hB' : IsBackground P' B')
    (h0 : Good P B 0) (hs : Good P B s) (h0' : Good P' B' 0) (hs' : Good P' B' s)
    (hh : compareFour P B P' B' r q s c ε m G) (hp : 0 ≤ ε)
    (x : ℝ) (i : ℤ) (hi : i ∈ Orbit.band m) :
    let u := rotation r q
    let V := difference (phase r)
    |mixedAt P B r (1-spin u i*G) (spin u i*G) (spin u i*V) s x c -
      mixedAt P B r (spin u (-i)-G) G V s x c| ≤ Orbit.count m * ε := by
  let u := rotation r q
  let V := difference (phase r)
  let f (j : ℤ) := mixedAt P B r (spin u (j-i)-spin u j*G) (spin u j*G) (spin u j*V) s x c
  have hj (j : ℤ) (h : j ∈ Orbit.band m) : j-i ∈ Orbit.band (2*m) := by
    simp only [Orbit.band,Finset.mem_Icc] at h hi ⊢
    omega
  have hstep (j) (h : j ∈ Orbit.band m) (h' : j+1 ∈ Orbit.band m) :
      |f (j+1) - f j| ≤ 2*ε := by
    have h2 := (hh x _ h' _ (hj _ h')).1
    have h1 := (hh x _ h _ (hj _ h)).2
    have he : (spin u j * V).toProd.1 = 0 := spin_difference_fst (phase_fst r) _ _
    have he' : u.val * spin u (j-i) = spin u (j+1-i) := by
      rw [show j+1-i = j-i+1 by ring,spin,spin,zpow_add,zpow_one,Units.val_mul,mul_comm]
    have ht := shift_four hB hB' h0 hs h0' hs' he h1
    change crossFour _ _ _ _ r q s x c ε
      (u.val * (spin u (j-i) - spin u j * G)) (u.val * (spin u j * G))
      (u.val * (spin u j * V)) → _ at ht
    rw [mul_sub,he',step_spin,step_spin] at ht
    exact ht h2
  have h := Orbit.walk hp f hstep i hi
  simpa only [f,sub_self,zero_sub,spin,zpow_zero,Units.val_one,one_mul,u,V] using h

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle
variable {R Q : ℝ → ℝ} {s e ε a : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {m : ℕ} {G : Operator}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma compareFour.many (hB : IsBackground P B) (hm : RateMoment P B) (hB' : IsBackground P' B')
    (h0 : Good P B 0) (hs : Good P B s) (h0' : Good P' B' 0) (hs' : Good P' B' s)
    (hh : compareFour P B P' B' r q s (1/e^4) ε m G) (hp : 0 ≤ ε)
    (x : ℝ) (i : ℤ) (hi : i ∈ Orbit.band m) :
    let u := rotation r q
    let V := difference (phase r)
    let A := spin u i * G
    let H := spin u i * V
    |mixedAt P B r A 1 H s x (1/e^4) - pairPower P B r A H s x e 2 2 -
      mixedAt P B r (spin u (-i)-G) G V s x (1/e^4)| ≤ Orbit.count m * ε := by
  have h := compareFour.walk hB hB' h0 hs h0' hs' hh hp x i hi
  have hr : Regular P B s 0 := ⟨h0.1,by rw [zero_add]; exact hs.1⟩
  dsimp only at h ⊢
  rw [mixed_sub hB.1 hm r hr _ _ _ _ (spin_difference_fst (phase_fst r) _ _),
    diagonal,mixed_swap _ _ _ 1] at h
  exact h

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

variable {R Q : ℝ → ℝ} {s x e b p c ε a : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {F G H : Operator} {l u : Operatorˣ} {m : ℕ}

def compareThree (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (s c ε : ℝ) (m : ℕ) : Prop :=
  ∀ x, ∀ i ∈ Orbit.band (m+1),
    let H := spin (rotation r q) i * difference (phase r)
    ∀ F : Operator, F = 1 ∨ F = (phase q).val →
      |triple P B r F H s x c - triple P' B' q F H s x c| ≤ ε/2

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma triple_add (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0)
    (F G H : Operator) (hh : H.toProd.1 = 0) (x c : ℝ) :
    triple P B r (F+G) H s x c = triple P B r F H s x c + triple P B r G H s x c := by
  have h := moment_add hB hm r h0 (inc_power_sq hB hm r hh s x) F G
  unfold triple
  unfold momentAt at h
  rw [h,mul_add]

lemma triple_next (hB : IsBackground P B) (q : Resolvent g Q) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (x c : ℝ) (i : ℤ) :
    let W j := spin (rotation r q) j * difference (phase r)
    triple P B q 1 (W (1-i)) s (-x) c = -triple P B q (phase q).val (W i) s x c := by
  have ht : turn (phase q) (spin (rotation r q) (1-i) * difference (phase r)) =
      -(spin (rotation r q) i * difference (phase r)) := by
    conv_lhs => arg 1; rw [show phase q = rotation r q * phase r by simp [rotation]]
    rw [turn_mul_next (rotation_reflect r q),difference_turn (phase_reflect r),
      show 1-(1-i) = i by ring,mul_neg]
  have he := triple_reflect hB q h0 hs 1 1 _
    (spin_difference_fst (phase_fst r) (rotation r q) (1-i)) (-x)
    (fun y _ v => y * v^2) (by fun_prop)
  have h1 : turn (phase q) 1 = (phase q).val := by simp [turn]
  simp only [ht,h1,neg_neg,inc_neg,neg_mul,integral_neg] at he
  dsimp only [triple]
  rw [he,mul_neg]

lemma compareThree.step (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (hB' : IsBackground P' B') (h0 : Regular P B s 0) (h0' : Good P' B' 0) (hs' : Good P' B' s)
    (hh : compareThree P B P' B' r q s c ε m) (x : ℝ) (i : ℤ) (hi : i ∈ Orbit.band m) :
    let W j := spin (rotation r q) j * difference (phase r)
    |triple P B r (1+(phase q).val) (W i) s x c -
      (triple P B r 1 (W i) s x c - triple P B r 1 (W (1-i)) s (-x) c)| ≤ ε := by
  have hj : 1-i ∈ Orbit.band (m+1) := by simp only [Orbit.band,Finset.mem_Icc] at *; omega
  have h1 := hh (-x) (1-i) hj 1 (.inl rfl)
  have h2 := hh x i (Orbit.larger hi) (phase q).val (.inr rfl)
  rw [triple_next hB' q r h0' hs' x c i] at h1
  dsimp only
  rw [triple_add hB hm r h0 _ _ _ (spin_difference_fst (phase_fst r) _ _)]
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp h1).1,(abs_le.mp h1).2,
    (abs_le.mp h2).1,(abs_le.mp h2).2])

end Filters

namespace Orbit

/-- Sum adjacent errors along the segment between the endpoints.
Only the two moving indices have to stay in the band. -/
lemma segment {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : ℤ → ℤ → ℝ)
    (hs : ∀ i j, i ∈ band m → j ∈ band m → i+1 ∈ band m → j+1 ∈ band m →
      |f (i+1) (j+1) - f i j| ≤ 2*ε)
    (k : ℤ) (hk : k ∈ band m) :
    |f k 0 - f 0 (-k)| ≤ count m * ε := by
  let c (i : ℤ) := max (min k 0) (min i (max k 0))
  have hc (i) : c i ∈ band m ∧ c i-k ∈ band m := by
    simp only [band,Finset.mem_Icc,c] at *
    omega
  have h := walk hε (fun i => f (c i) (c i-k)) (m := m) (by
    intro i _ _
    have he : c (i+1) = c i ∨ c (i+1) = c i+1 := by unfold c; omega
    rcases he with he|he
    · rw [he,sub_self,abs_zero]; positivity
    have hh := hs (c i) (c i-k) (hc _).1 (hc _).2 (by rw [← he]; exact (hc _).1)
      (by rw [show c i-k+1 = c (i+1)-k by omega]; exact (hc _).2)
    rwa [he,show c i+1-k = c i-k+1 by ring]) k hk
  rwa [show c k = k by unfold c; omega,show c 0 = 0 by unfold c; omega,sub_self,zero_sub] at h

end Orbit

namespace Filters
open QuakeMoments.Filters.Cycle
variable {X Y : Ω → ℝ} {M K : ℝ}

def edge (P : Measure Ω) (X Y : Ω → ℝ) :=
  ∫ ω, X ω * (X ω - Y ω)^255 ∂P

lemma young_endpoint (x y : ℝ) (hM : 0 < M) :
    |x * y^255| ≤ |y|^256/M + M^255 * |x|^256 := by
  have h := Transfer.young (abs_nonneg y) (mul_nonneg hM.le (abs_nonneg x))
    (by decide : 0 < 256)
  rw [abs_mul,abs_pow]
  rw [mul_pow] at h
  apply le_of_mul_le_mul_right _ hM
  rw [add_mul,div_mul_cancel₀ _ hM.ne']
  convert h using 1 <;> ring

variable [IsProbabilityMeasure P]

lemma edge_int (hx : MemLp X 256 P) (hy : MemLp Y 256 P) (hM : 0 < M) :
    Integrable (fun ω => X ω * (X ω - Y ω)^255) P ∧
    |edge P X Y| ≤ (∫ ω, |X ω - Y ω|^256 ∂P)/M + M^255 * (∫ ω, |X ω|^256 ∂P) := by
  have hi : Integrable (fun ω => |X ω - Y ω|^256) P := by
    simp only [Even.pow_abs (by decide : Even 256)]
    exact power_integrable (hx.sub hy) le_rfl
  have hj : Integrable (fun ω => |X ω|^256) P := by
    simp only [Even.pow_abs (by decide : Even 256)]
    exact power_integrable hx le_rfl
  have ha := (hi.div_const M).add (hj.const_mul (M^255))
  have hb : Integrable (fun ω => X ω * (X ω - Y ω)^255) P := by
    apply ha.mono' (hx.aestronglyMeasurable.mul ((hx.sub hy).aestronglyMeasurable.pow _))
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs]
    exact young_endpoint _ _ hM
  refine ⟨hb,abs_integral_le_integral_abs.trans ?_⟩
  apply (integral_mono hb.abs ha (fun ω => young_endpoint _ _ hM)).trans_eq
  rw [integral_add' (hi.div_const _) (hj.const_mul _),integral_div,integral_const_mul]

lemma edge_sum (hx : MemLp X 256 P) (hy : MemLp Y 256 P) :
    edge P X Y + edge P Y X = lpNorm (X-Y) 256 P ^ 256 := by
  have hh : lpNorm (X-Y) 256 P ^ 256 = ∫ ω, |X ω - Y ω|^256 ∂P := by
    simpa using lp_power (by decide : 0 < 256) (hx.sub hy).aestronglyMeasurable
  rw [hh,edge,edge,← integral_add (edge_int hx hy one_pos).1 (edge_int hy hx one_pos).1]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    dsimp only
    rw [← neg_sub (X ω) (Y ω),Odd.neg_pow (by decide : Odd 255),
      Even.pow_abs (by decide : Even 256),mul_neg,← sub_eq_add_neg,← sub_mul,← pow_succ']

lemma edge_bound (hx : MemLp X 256 P) (hy : MemLp Y 256 P)
    (hM : 0 < M) (hK : (∫ ω, |X ω|^256 ∂P) ≤ K)
    (hd : lpNorm (X-Y) 256 P ≤ M) : |edge P X Y| ≤ (1+K)*M^255 := by
  have hh : lpNorm (X-Y) 256 P ^ 256 = ∫ ω, |X ω - Y ω|^256 ∂P := by
    simpa using lp_power (by decide : 0 < 256) (hx.sub hy).aestronglyMeasurable
  apply (edge_int hx hy hM).2.trans
  rw [← hh]
  calc
    _ ≤ M^256/M + M^255*K := by gcongr; exact lpNorm_nonneg
    _ = _ := by field_simp

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b p ε M K : ℝ} {m : ℕ} {u : Operatorˣ}

def edgeAt (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (s : ℝ) (F G : Operator) := edge P (inc B r F s 0) (inc B r G s 0)

def along (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (s : ℝ) (u : Operatorˣ) (i j : ℤ) := edgeAt P B r s (spin u i) (spin u j)

def reach (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (s : ℝ) (u : Operatorˣ) (i : ℤ) :=
  lpNorm (inc B r (spin u i) s 0 - inc B r (spin u 0) s 0) 256 P

def highComparison (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s ε : ℝ) (m : ℕ) :=
  let u := rotation r q
  let l := phase r
  ∀ i ∈ Orbit.band m, ∀ j ∈ Orbit.band m,
    |along P B r s u i j - along P' B' q s u i j| ≤ ε ∧
    |edgeAt P B r s (turn l (spin u i)) (turn l (spin u j)) -
      edgeAt P' B' q s (turn l (spin u i)) (turn l (spin u j))| ≤ ε

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma edge_reflect (hB : IsBackground P B) (r : Resolvent h R)
    (h0 : Good P B 0) (hs : Good P B s) (F G : Operator) :
    edgeAt P B r s F G = edgeAt P B r s (turn (phase r) F) (turn (phase r) G) := by
  have he := triple_reflect hB r h0 hs F G 0 (by simp) 0 (fun y z _ => y * (y-z)^255)
    (by fun_prop)
  simp only [← neg_sub',Odd.neg_pow (by decide : Odd 255),neg_mul_neg] at he
  exact he

lemma highComparison.walk (hB : IsBackground P B) (hB' : IsBackground P' B')
    (h0 : Good P B 0) (hs : Good P B s) (h0' : Good P' B' 0) (hs' : Good P' B' s)
    (he : highComparison P B P' B' r q s ε m) (hp : 0 ≤ ε)
    (k : ℤ) (hk : k ∈ Orbit.band m) :
    |along P B r s (rotation r q) k 0 - along P B r s (rotation r q) 0 (-k)| ≤
      Orbit.count m * ε := by
  apply Orbit.segment hp _ _ k hk
  intro i j hi hj hi' hj'
  have h1 := (he i hi j hj).2
  have h2 := (he _ hi' _ hj').1
  have ht (i : ℤ) : (rotation r q).val * spin (rotation r q) i = spin (rotation r q) (i+1) := by
    rw [spin,spin,zpow_add,zpow_one,Units.val_mul,mul_comm]
  rw [edge_reflect hB' q h0' hs',turn_twice,turn_twice,ht,ht,← edge_reflect hB r h0 hs,
    abs_sub_comm] at h1
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)

lemma spin_lp (hB : IsStationaryBackground P B) (hm : RateMoment P B) (r : Resolvent h R)
    (h0 : Regular P B s 0) (u : Operatorˣ) (i : ℤ) :
    MemLp (inc B r (spin u i) s 0) 256 P := by
  simpa using inc_lp hB (by decide : 0 < 256) hm r (F := spin u i) (t := s) (x := 0) (.inr h0)

lemma reach_eq (hB : IsStationaryBackground P B) (hm : RateMoment P B) (r : Resolvent h R)
    (h0 : Regular P B s 0) (u : Operatorˣ) (i : ℤ) :
    reach P B r s u i ^ 256 = along P B r s u i 0 + along P B r s u 0 i :=
  (edge_sum (spin_lp hB hm r h0 u i) (spin_lp hB hm r h0 u 0)).symm

lemma along_zero (hB : IsStationaryBackground P B) (hm : RateMoment P B) (r : Resolvent h R)
    (h0 : Regular P B s 0) (u : Operatorˣ) (i : ℤ) (hM : 0 < M)
    (hK : (∫ ω, |delta (intensity r B) s ω| ^ 256 ∂P) ≤ K)
    (hd : reach P B r s u i ≤ M) :
    |along P B r s u 0 i| ≤ (1+K) * M^255 := by
  apply edge_bound (spin_lp hB hm r h0 u 0) (spin_lp hB hm r h0 u i) hM
  · simpa only [spin,zpow_zero,Units.val_one,inc_one] using hK
  rw [lpNorm_sub_comm]
  exact hd

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle
variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b p ε M K L : ℝ} {m : ℕ} {t : ℕ → ℝ}

def Covers (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s M : ℝ) (m : ℕ) :=
  ∀ i ∈ Orbit.band m,
    reach P B r s (rotation r q) i ≤ M ∧ reach P' B' q s (rotation r q) i ≤ M

lemma covers_max (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    (r : Resolvent h R) (q : Resolvent g Q) (s : ℝ) (m : ℕ) :
    ∃ M, 1 ≤ M ∧ Covers P B P' B' r q s M m ∧
      (M = 1 ∨ ∃ i ∈ Orbit.band m, M = reach P B r s (rotation r q) i ∨
        M = reach P' B' q s (rotation r q) i) := by
  let u := rotation r q
  let f (i : ℤ) := max (reach P B r s u i) (reach P' B' q s u i)
  obtain ⟨i,hi,hf⟩ := Finset.exists_max_image (Orbit.band m) f ⟨0,by simp [Orbit.band]⟩
  refine ⟨max 1 (f i),le_max_left _ _,fun j hj => max_le_iff.mp ((hf j hj).trans (le_max_right _ _)),?_⟩
  rcases max_choice 1 (f i) with h1|h1
  · exact .inl h1
  exact .inr ⟨i,hi,by rw [h1]; exact max_choice _ _⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma Match.reach_power (d : Match P B P' B' r q p e b t) (n : ℕ)
    (hM : 1 ≤ M) (hd : Covers P B P' B' r q (t n) M m)
    (hK : (∫ ω, |delta (intensity r B) (t n) ω| ^ 256 ∂P) ≤ K)
    (he : highComparison P B P' B' r q (t n) ε m) (hp : 0 ≤ ε)
    (i : ℤ) (hi : i ∈ Orbit.band m) :
    let A := (2*(1+K))*M^255 + (Orbit.count m + 2)*ε
    reach P B r (t n) (rotation r q) i ^ 256 ≤ A ∧
    reach P' B' q (t n) (rotation r q) i ^ 256 ≤ A := by
  let u := rotation r q
  have h0 : Regular P B (t n) 0 := ⟨d.origin.1.1,by rw [zero_add]; exact (d.ends n).1.1⟩
  have h0' : Regular P' B' (t n) 0 := ⟨d.origin.2.1,by rw [zero_add]; exact (d.ends n).2.1⟩
  have hh j hj := along_zero d.larger.bg.1 d.larger.moment r h0 u j
    (zero_lt_one.trans_le hM) hK (hd j hj).1
  have hj : -i ∈ Orbit.band m := by simp only [Orbit.band,Finset.mem_Icc] at *; omega
  have hz : (0:ℤ) ∈ Orbit.band m := by simp [Orbit.band]
  have hw := highComparison.walk d.larger.bg d.smaller.bg d.origin.1 (d.ends n).1
    d.origin.2 (d.ends n).2 he hp i hi
  have ha := (abs_le.mp hw).2
  have hb := (abs_le.mp (hh i hi)).2
  have hc := (abs_le.mp (hh (-i) hj)).2
  have h1 := (abs_le.mp (he i hi 0 hz).1).1
  have h2 := (abs_le.mp (he 0 hz i hi).1).1
  dsimp only
  rw [reach_eq d.larger.bg.1 d.larger.moment r h0,reach_eq d.smaller.bg.1 d.smaller.moment q h0']
  unfold u at hb hc
  constructor <;> linarith only [ha,hb,hc,h1,h2,hp]

lemma count_bound (hL : 1 ≤ L) :
    (Orbit.count (8 * ⌈L^3⌉₊) + 2) ≤ 35 * L^77 := by
  have hp : 0 < L := by linarith
  rw [Orbit.count_eq,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ L^3),one_le_pow₀ hL (n := 3),
    pow_le_pow_right₀ hL (by decide : 3 ≤ 77)]

def High (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s L K : ℝ) :=
  ∀ M : ℝ, 1 ≤ M → Covers P B P' B' r q s M (8*⌈L^3⌉₊) →
    highComparison P B P' B' r q s (K/L^77*M^255) (8*⌈L^3⌉₊)

lemma Match.reach_bound (d : Match P B P' B' r q p e b t) (n : ℕ) {D : ℝ}
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hb : (∫ ω, |delta (intensity r B) (t n) ω| ^ 256 ∂P) ≤ D)
    (hL : 1 ≤ L) (he : High P B P' B' r q (t n) L K) :
    Covers P B P' B' r q (t n) (2*(1+D)+35*K) (8*⌈L^3⌉₊) := by
  let m := 8*⌈L^3⌉₊
  obtain ⟨M,hM,hd,hatt⟩ := covers_max P B P' B' r q (t n) m
  have hp := zero_lt_one.trans_le hM
  have hl := zero_lt_one.trans_le hL
  have hm : M ≤ 2*(1+D)+35*K := by
    rcases hatt with h|⟨i,hi,h⟩
    · linarith
    have hz := d.reach_power n hM hd hb (he M hM hd) (by positivity) i hi
    have ha : M^256 ≤ 2*(1+D)*M^255 + (Orbit.count m+2)*(K/L^77*M^255) := by
      rcases h with h|h
      · exact (congrArg (· ^ 256) h).trans_le hz.1
      · exact (congrArg (· ^ 256) h).trans_le hz.2
    apply le_of_mul_le_mul_right _ (show 0 < M^255 by positivity)
    rw [← pow_succ',add_mul]
    apply ha.trans
    apply add_le_add le_rfl
    calc
      _ ≤ (35 * L^77) * (K/L^77*M^255) :=
        mul_le_mul_of_nonneg_right (count_bound hL) (by positivity)
      _ = _ := by field_simp
  exact fun i hi => ⟨(hd i hi).1.trans hm,(hd i hi).2.trans hm⟩

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

/-- The high moments and the signed mixed coefficient estimates needed
for a single delay, using e as the unit of rate. -/
def Estimates (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (p e s K L : ℝ) : Prop :=
  let l := phase r
  let u := rotation r q
  let m := ⌈L^3⌉₊
  let a := 1/L^2
  let ε := K/L^220
  let G := center l u m a
  let V := difference l
  let W i := spin u i * V
  let A := row P B r l u m a s e
  let A' := row P' B' q l u m a s e
  let D x i := triple P B r 1 (W i) s x ((1-p)/e^3)
  let H x i := mixedAt P B r (spin u i * G) 1 (W i) s x (1/e^4)
  (∀ x i, i ∈ Orbit.band (m+1) →
    boundedPair P B r (spin u i * G) (W i) s x e K ∧
    boundedPair P' B' q (spin u i * G) (W i) s x e K) ∧
  (∀ x i, i ∈ Orbit.band (m+1) → |A' 2 x i - A 2 x i - D x i| ≤ ε) ∧
  (∀ x i, i ∈ Orbit.band m →
    |A' 3 x i - A 3 x i - 3*(1-p)*H x i - (1+(1-p))*D x i| ≤ ε) ∧
  compareThree P B P' B' r q s ((1-p)/e^3) ε m ∧
  compareFour P B P' B' r q s (1/e^4) ε m G ∧
  |pairPower P' B' q G V s 0 e 2 3 - pairPower P B r G V s 0 e 2 3 -
      (1-p)*pairPower P B r 1 V s 0 e 1 3| ≤ ε ∧
  |fourthMoment P' B' q l.val s/e^4 - fourthMoment P B r l.val s/e^4| ≤ ε

variable {R Q : ℝ → ℝ} {s e b p K L : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma Match.comparison (d : Match P B P' B' r q p e b t) (n : ℕ)
    (hL : 1 ≤ L) (he : Estimates P B P' B' r q p e (t n) K L) :
    Orbit.Comparison (1-p) (inverseCost q.curve) L K
      (fourthMoment P B r (phase r).val (t n) / e^4)
      (fourthMoment P' B' q (phase r).val (t n) / e^4) := by
  let l := phase r
  let u := rotation r q
  let m := ⌈L^3⌉₊
  let a := 1/L^2
  let s := t n
  let G := center l u m a
  let V := difference l
  let W i := spin u i * V
  let D x i := triple P B r 1 (W i) s x ((1-p)/e^3)
  let H x i := mixedAt P B r (spin u i * G) 1 (W i) s x (1/e^4)
  let J x i := mixedAt P B r (spin u (-i)-G) G V s x (1/e^4)
  let Z x i := triple P B r (1+(phase q).val) (W i) s x ((1-p)/e^3)
  have h0 : Regular P B s 0 := ⟨d.origin.1.1,by rw [zero_add]; exact (d.ends n).1.1⟩
  have h0' : Regular P' B' s 0 := ⟨d.origin.2.1,by rw [zero_add]; exact (d.ends n).2.1⟩
  have hW (i) : (W i).toProd.1 = 0 := spin_difference_fst (phase_fst r) _ _
  obtain ⟨hu,hq,hc,hs,hm,hv,h4⟩ := he
  have h1 x i hi := (hu x i hi).1.estimates d.larger.bg.1 d.larger.moment h0 (hW i) hL
  have h2 x i hi := (hu x i hi).2.estimates d.smaller.bg.1 d.smaller.moment h0' (hW i) hL
  have ha := first_rows d.larger.bg r d.origin.1 (d.ends n).1 (rotation_reflect r q) m a e
  have hb := second_rows d.smaller.bg q r d.origin.2 (d.ends n).2 m a e
  let z : Orbit.Data m a (1-p) (inverseCost q.curve) L K (K/L^220) :=
    { A := row P B r l u m a s e 2
      B := row P' B' q l u m a s e 2
      D := D
      R := Z
      H := H
      J := J
      T := row P B r l u m a s e 3
      S := row P' B' q l u m a s e 3
      first := fun x i hi => ⟨row_nn _ _ _ _ _ _ _ _ _ _ _,(h1 x i hi).1⟩
      second := fun x i _ => row_nn _ _ _ _ _ _ _ _ _ _ _
      bound := fun x i hi => (h2 x i hi).2.1
      tail := fun x i hi => (h2 x i (Orbit.larger hi)).2.2.1
      reflA := fun x i _ => (ha x i).1
      reflB := fun x i _ => (hb x i).1
      reflT := fun x i _ => (ha x i).2
      reflS := fun x i _ => (hb x i).2
      quad := hq
      cube := hc
      step := compareThree.step d.larger.bg.1 d.larger.moment d.smaller.bg h0
        d.origin.2 (d.ends n).2 hs
      many := compareFour.many d.larger.bg d.larger.moment d.smaller.bg d.origin.1
        (d.ends n).1 d.origin.2 (d.ends n).2 hm ((abs_nonneg _).trans h4)
      cancel := fun x => orbit_cancel d.larger.bg d.larger.moment r d.origin.1
        (d.ends n).1 u m a x (1/e^4)
      inverse := fun _ => orbit_inverse d.larger.bg.1 d.larger.moment r q h0 W hW a ((1-p)/e^3) m }
  refine ⟨z,pairPower P B r G V s 0 e 2 3,pairPower P' B' q G V s 0 e 2 3,?_,?_,?_,h4⟩
  · have hh := (h1 0 0 (by simp only [Orbit.band,Finset.mem_Icc]; omega)).2.2.2
    change |pairPower P B r G V s 0 e 2 3| ≤ L*row P B r l u m a s e 2 0 0 + _
    simpa only [row,spin,zpow_zero,Units.val_one,one_mul,l,u,G,V,m,a,s] using hh
  · have hh := (h2 0 0 (by simp only [Orbit.band,Finset.mem_Icc]; omega)).2.2.2
    change |pairPower P' B' q G V s 0 e 2 3| ≤ L*row P' B' q l u m a s e 2 0 0 + _
    simpa only [row,spin,zpow_zero,Units.val_one,one_mul,l,u,G,V,m,a,s] using hh
  rw [central_fourth d.larger.bg d.larger.moment r d.origin.1 (d.ends n).1] at hv
  exact hv

lemma Match.mixed_of_estimates (d : Match P B P' B' r q p e b t)
    (hK : 0 ≤ K) (he : ∀ᶠ n in atTop, Estimates P B P' B' r q p e (t n) K
      (cutoff (total P B P' B' r q b (t n)))) : Match.Mixed P B P' B' r q p e b t := by
  refine ⟨inverseCost q.curve,K,(inverseCost_pos _).le,hK,?_⟩
  filter_upwards [he,(cutoff_tendsto d.pos d.small).eventually (eventually_ge_atTop 1)] with n hn hl
  exact d.comparison n hl hn

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

/-- Only the triangle inequality and homogeneity are needed to control
the averages. This applies both to random increments and to their tests. -/
structure Sublinear (N : Operator → ℝ) : Prop where
  add : ∀ F G, N (F+G) ≤ N F + N G
  scale : ∀ c : ℝ, ∀ F, N (c • F) = |c| * N F

namespace Sublinear
variable {N : Operator → ℝ} {M : ℝ} {m : ℕ}

lemma zero (h : Sublinear N) : N 0 = 0 := by simpa using h.scale 0 0

lemma sub (h : Sublinear N) (F G : Operator) : N (F-G) ≤ N F + N G := by
  simpa only [h.scale,abs_neg,abs_one,one_mul,neg_one_smul,sub_eq_add_neg] using
    (h.add F ((-1:ℝ) • G)).trans (add_le_add le_rfl (h.scale (-1) G).le)

lemma sum (h : Sublinear N) {ι : Type*} (v : Finset ι) (f : ι → Operator) :
    N (∑ i ∈ v, f i) ≤ ∑ i ∈ v, N (f i) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert i v hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h.add _ _).trans (add_le_add le_rfl ih)

lemma average (h : Sublinear N) (a : ℝ) (f : ℤ → Operator)
    (hf : ∀ i ∈ Orbit.band m, N (f i) ≤ M) :
    N ((weightSum m a)⁻¹ • ∑ i ∈ Orbit.band m, Orbit.w a i • f i) ≤ M := by
  rw [h.scale,abs_of_pos (inv_pos.mpr (weightSum_pos _ _)),inv_mul_le_iff₀ (weightSum_pos _ _)]
  apply (h.sum _ _).trans
  rw [weightSum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [h.scale,abs_of_pos (Orbit.weight_pos _ _)]
  exact mul_le_mul_of_nonneg_left (hf i hi) (Orbit.weight_pos _ _).le

lemma center_le (h : Sublinear N) (l u : Operatorˣ) (hu : star u = u⁻¹)
    (hm : 0 < m) (a : ℝ)
    (hh : ∀ i ∈ Orbit.band (8*m), N (spin u i) ≤ M ∧ N (spin u i*l.val) ≤ M)
    (i : ℤ) (hi : i ∈ Orbit.band (m+1)) :
    N (spin u i * center l u m a) ≤ M := by
  have he : spin u i * center l u m a =
      (2:ℝ)⁻¹ • (((weightSum m a)⁻¹ • ∑ j ∈ Orbit.band m, Orbit.w a j • spin u (i-j)) +
      ((weightSum m a)⁻¹ • ∑ j ∈ Orbit.band m, Orbit.w a j • (spin u (i+j)*l.val))) := by
    have h1 j : spin u i * spin u j = spin u (i+j) := by rw [spin,spin,spin,zpow_add,Units.val_mul]
    have h2 j : turn l (spin u (-j)) = spin u j * l.val := by
      simpa [turn] using turn_mul_spin hu l (-j) 1
    have h3 (f : ℤ → Operator) :
        turn l (∑ j ∈ Orbit.band m, f j) = ∑ j ∈ Orbit.band m, turn l (f j) := by
      simp only [turn,star_sum,Finset.mul_sum]
    simp only [center,blend,turn_scale,h3,h2,mul_smul_comm,mul_add,Finset.mul_sum,
      ← mul_assoc (spin u i),h1,sub_eq_add_neg]
  have hb j (hj : j ∈ Orbit.band m) : i-j ∈ Orbit.band (8*m) ∧ i+j ∈ Orbit.band (8*m) := by
    simp only [Orbit.band,Finset.mem_Icc] at hi hj ⊢
    omega
  have h1 := h.average a (fun j => spin u (i-j)) (m := m) (fun j hj => (hh _ (hb j hj).1).1)
  have h2 := h.average a (fun j => spin u (i+j)*l.val) (m := m) (fun j hj => (hh _ (hb j hj).2).2)
  rw [he,h.scale,abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
  apply (mul_le_mul_of_nonneg_left ((h.add _ _).trans (add_le_add h1 h2)) (by norm_num :
    (0:ℝ) ≤ 2⁻¹)).trans_eq
  ring

end Sublinear

variable {R : ℝ → ℝ} {r : Resolvent h R} {s : ℝ}
def incNorm (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s : ℝ)
    (F : Operator) := lpNorm (inc B r F s 0) 256 P

lemma incNorm_sublinear [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hm : RateMoment P B) (r : Resolvent h R) (h0 : Regular P B s 0) :
    Sublinear (incNorm P B r s) := by
  constructor
  · intro F G
    have he : inc B r (F+G) s 0 =ᵐ[P] inc B r F s 0 + inc B r G s 0 := by
      filter_upwards [inc_sub hB r (F+G) G s 0] with ω hω
      rw [add_sub_cancel_right] at hω
      exact (eq_sub_iff_add_eq.mp hω).symm
    have hi : MemLp (inc B r F s 0) 256 P := by
      simpa using inc_lp hB (by decide : 0 < 256) hm r (F := F) (t := s) (x := 0) (.inr h0)
    rw [incNorm,norm_congr he]
    exact lpNorm_add_le hi (by norm_num)
  intro c F
  rw [incNorm,funext (inc_scaled B r F s 0 c),norm_scale,incNorm]

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b p D M K L : ℝ} {m : ℕ} {u l : Operatorˣ} {F : Operator}

def BasicNorm (P : Measure Ω) (B : Ω → ℝ → ℝ) {h R : ℝ → ℝ} (r : Resolvent h R)
    (l u : Operatorˣ) (s M : ℝ) (m : ℕ) : Prop :=
  ∀ i ∈ Orbit.band m, incNorm P B r s (spin u i) ≤ M ∧ incNorm P B r s (spin u i*l.val) ≤ M

lemma BasicNorm.mono (hh : BasicNorm P B r l u s M m) (h : M ≤ K) :
    BasicNorm P B r l u s K m := fun i hi => ⟨(hh i hi).1.trans h,(hh i hi).2.trans h⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

omit [IsProbabilityMeasure P] in
lemma incNorm_power (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (s : ℝ) (F : Operator) :
    incNorm P B r s F ^ 256 = ∫ ω, |inc B r F s 0 ω| ^ 256 ∂P := by
  simpa only [incNorm,Nat.cast_ofNat] using lp_power (P := P) (by decide : 0 < 256)
    (measurable_inc hB r F s 0).aestronglyMeasurable

lemma basic_norms (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (l : Operatorˣ)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : (∫ ω, |delta (intensity r B) s ω| ^ 256 ∂P) ≤ D)
    (hh : ∀ i ∈ Orbit.band m, reach P B r s u i ≤ M) :
    BasicNorm P B r l u s ((1 + cost l.val) * (M + (1+D))) m := by
  have hn := incNorm_sublinear hB hm r h0
  have hz : incNorm P B r s (spin u 0) ≤ 1+D := by
    apply le_of_pow_le_pow_left₀ (by decide : (256:ℕ) ≠ 0) (by positivity)
    rw [incNorm_power hB,spin,zpow_zero,Units.val_one,inc_one]
    exact hb.trans ((le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (by linarith) (by decide)))
  intro i hi
  have h1 : incNorm P B r s (spin u i - spin u 0) ≤ M := by
    have he : inc B r (spin u i - spin u 0) s 0 =ᵐ[P]
        inc B r (spin u i) s 0 - inc B r (spin u 0) s 0 := inc_sub hB r _ _ _ _
    rw [incNorm,norm_congr he]
    exact hh i hi
  have h2 := (hn.add (spin u i - spin u 0) (spin u 0)).trans (add_le_add h1 hz)
  rw [sub_add_cancel] at h2
  have hc := cost_nn l.val
  constructor
  · exact h2.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [mul_comm]
  have hr : Ready P B (spin u i) s 0 := .inr h0
  have ht : incNorm P B r s (l.val * spin u i) ≤ cost l.val * incNorm P B r s (spin u i) := by
    simpa only [incNorm,Nat.cast_ofNat] using fixed_norm hB r (by decide : 0 < 256) hm hr l.val
  exact ht.trans (mul_le_mul (by linarith) h2 lpNorm_nonneg (by positivity))

lemma raised_eq (hB : IsStationaryBackground P B) (r : Resolvent h R) (s e : ℝ)
    (F : Operator) (x : ℝ) (h0 : Ready P B F s 0) (hx : Ready P B F s x) :
    raisedMoment P B r F s x e = incNorm P B r s F ^ 256 / |e|^256 := by
  rw [incNorm_power hB,raisedMoment]
  simp_rw [abs_div,div_pow,integral_div]
  rw [inc_stationary hB r h0 hx (fun y => |y|^256) (by fun_prop)]

def highCost (M e : ℝ) := 1 + 2 * (M^256/|e|^256 + (M+M)^256/|e|^256)

lemma BasicNorm.bound_pair (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (h0 : Regular P B s 0) (hl : l.val.toProd.1 = 1)
    (hu : star u = u⁻¹) (h : BasicNorm P B r l u s M (8*m)) (hm' : 0 < m)
    (a e x : ℝ) (i : ℤ) (hi : i ∈ Orbit.band (m+1)) :
    boundedPair P B r (spin u i * center l u m a) (spin u i * difference l) s x e
      (highCost M e) := by
  have hn := incNorm_sublinear hB hm r h0
  have hv := spin_difference_fst hl u i
  have h1 := hn.center_le l u hu hm' a h i hi
  have hi' : i ∈ Orbit.band (8*m) := by simp only [Orbit.band,Finset.mem_Icc] at hi ⊢; omega
  have h2 : incNorm P B r s (spin u i * difference l) ≤ M+M := by
    rw [difference,mul_sub,mul_one]
    exact (hn.sub _ _).trans (add_le_add (h i hi').1 (h i hi').2)
  rw [boundedPair,raised_eq hB r _ _ _ _ (.inr h0) (.inr h0),
    raised_eq hB r _ _ _ _ (.inl hv) (.inl hv),highCost]
  gcongr <;> exact lpNorm_nonneg

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle

def Low (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (p e s K L : ℝ) : Prop :=
  let l := phase r
  let u := rotation r q
  let m := ⌈L^3⌉₊
  let a := 1/L^2
  let ε := K/L^220
  let G := center l u m a
  let V := difference l
  let W i := spin u i * V
  let A := row P B r l u m a s e
  let A' := row P' B' q l u m a s e
  let D x i := triple P B r 1 (W i) s x ((1-p)/e^3)
  let H x i := mixedAt P B r (spin u i * G) 1 (W i) s x (1/e^4)
  (∀ x i, i ∈ Orbit.band (m+1) → |A' 2 x i - A 2 x i - D x i| ≤ ε) ∧
  (∀ x i, i ∈ Orbit.band m →
    |A' 3 x i - A 3 x i - 3*(1-p)*H x i - (1+(1-p))*D x i| ≤ ε) ∧
  compareThree P B P' B' r q s ((1-p)/e^3) ε m ∧
  compareFour P B P' B' r q s (1/e^4) ε m G ∧
  |pairPower P' B' q G V s 0 e 2 3 - pairPower P B r G V s 0 e 2 3 -
      (1-p)*pairPower P B r 1 V s 0 e 1 3| ≤ ε ∧
  |fourthMoment P' B' q l.val s/e^4 - fourthMoment P B r l.val s/e^4| ≤ ε

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b p D M K L : ℝ} {t : ℕ → ℝ}

def BothNorms (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s L M : ℝ) :=
  BasicNorm P B r (phase r) (rotation r q) s M (8*⌈L^3⌉₊) ∧
  BasicNorm P' B' q (phase r) (rotation r q) s M (8*⌈L^3⌉₊)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma Match.uniform_basic (d : Match P B P' B' r q p e b t)
    (hK : 0 ≤ K) (hh : ∀ᶠ n in atTop, High P B P' B' r q (t n)
      (cutoff (total P B P' B' r q b (t n))) K) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ n in atTop,
      BothNorms P B P' B' r q (t n) (cutoff (total P B P' B' r q b (t n))) M := by
  obtain ⟨D,hD,h1⟩ := d.larger.high_bound
  obtain ⟨E,hE,h2⟩ := d.smaller.high_bound
  let A := 2*(1+D)+35*K
  have hA : 0 ≤ A := by unfold A; positivity
  have hc := cost_nn (phase r).val
  refine ⟨(1 + cost (phase r).val) * (A + (1+(D+E))),by positivity,?_⟩
  filter_upwards [hh,(cutoff_tendsto d.pos d.small).eventually (eventually_ge_atTop 1)] with n hn hl
  have hx := (d.ends n).1.1
  have hy := (d.ends n).2.1
  have hr : Regular P B (t n) 0 := ⟨d.origin.1.1,by rwa [zero_add]⟩
  have hr' : Regular P' B' (t n) 0 := ⟨d.origin.2.1,by rwa [zero_add]⟩
  have ha := d.reach_bound n hK hD (h1 _ hx) hl hn
  exact ⟨basic_norms d.larger.bg.1 d.larger.moment r hr _ (add_nonneg hD hE) hA
      ((h1 _ hx).trans (le_add_of_nonneg_right hE)) (fun i hi => (ha i hi).1),
    basic_norms d.smaller.bg.1 d.smaller.moment q hr' _ (add_nonneg hD hE) hA
      ((h2 _ hy).trans (le_add_of_nonneg_left hD)) (fun i hi => (ha i hi).2)⟩

lemma Match.estimates_of_low (d : Match P B P' B' r q p e b t) (n : ℕ)
    (hL : 0 < L) (hK : highCost M e ≤ K)
    (hb : BothNorms P B P' B' r q (t n) L M)
    (he : Low P B P' B' r q p e (t n) K L) :
    Estimates P B P' B' r q p e (t n) K L := by
  have hr : Regular P B (t n) 0 := ⟨d.origin.1.1,by rw [zero_add]; exact (d.ends n).1.1⟩
  have hr' : Regular P' B' (t n) 0 := ⟨d.origin.2.1,by rw [zero_add]; exact (d.ends n).2.1⟩
  have hm : 0 < ⌈L^3⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine ⟨?_,he⟩
  intro x i hi
  exact ⟨le_trans (BasicNorm.bound_pair d.larger.bg.1 d.larger.moment r hr
      (phase_fst r) (rotation_reflect r q) hb.1 hm _ e x i hi) hK,
    le_trans (BasicNorm.bound_pair d.smaller.bg.1 d.smaller.moment q hr'
      (phase_fst r) (rotation_reflect r q) hb.2 hm _ e x i hi) hK⟩

def MixedCoefficients (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (p e b : ℝ) (t : ℕ → ℝ) : Prop :=
  let L n := cutoff (total P B P' B' r q b (t n))
  (∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, High P B P' B' r q (t n) (L n) K) ∧
  ∀ M : ℝ, 0 ≤ M → ∃ K, highCost M e ≤ K ∧
    ∀ᶠ n in atTop, BothNorms P B P' B' r q (t n) (L n) M →
      Low P B P' B' r q p e (t n) K (L n)

lemma Match.mixed_of_coefficients (d : Match P B P' B' r q p e b t)
    (h : MixedCoefficients P B P' B' r q p e b t) :
    Match.Mixed P B P' B' r q p e b t := by
  obtain ⟨⟨K,hK,hh⟩,hl⟩ := h
  obtain ⟨M,hM,hm⟩ := d.uniform_basic hK hh
  obtain ⟨A,hA,ha⟩ := hl M hM
  have hp : 0 ≤ highCost M e := by unfold highCost; positivity
  apply d.mixed_of_estimates (hp.trans hA)
  filter_upwards [hm,ha] with n hn he
  exact d.estimates_of_low n (cutoff_pos (d.pos n)) hA hn (he hn)

end Filters

namespace Jets

/-- Polynomial dependence on one real direction parameter, also for fields
and random variables. Only addition and multiplication by the parameter
are needed as constructors. -/
inductive Path {A : Type*} [AddCommGroup A] [Module ℝ A] : (ℝ → A) → Prop
  | const (a : A) : Path (fun _ => a)
  | add {f g : ℝ → A} (hf : Path f) (hg : Path g) : Path (fun t => f t + g t)
  | param {f : ℝ → A} (hf : Path f) : Path (fun t => t • f t)

namespace Path
variable {A C D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]
  [Module ℝ A] [Module ℝ C] [Module ℝ D]
variable {f g : ℝ → A} {u : ℝ → C} {a b : ℝ → ℝ}

lemma congr (hf : Path f) (he : ∀ t, f t = g t) : Path g := funext he ▸ hf

lemma linear (hf : Path f) (T : A → C)
    (ha : ∀ x y, T (x+y) = T x + T y) (hs : ∀ c : ℝ, ∀ x, T (c • x) = c • T x) :
    Path (fun t => T (f t)) := by
  induction hf with
  | const x => exact .const _
  | add _ _ i j => exact (i.add j).congr fun _ => (ha _ _).symm
  | param _ i => exact i.param.congr fun _ => (hs _ _).symm

lemma map (hf : Path f) (T : A →ₗ[ℝ] C) : Path (fun t => T (f t)) :=
  hf.linear T (map_add T) (map_smul T)

lemma bilinear (hf : Path f) (hu : Path u) (T : A → C → D)
    (ha : ∀ x y z, T (x+y) z = T x z + T y z)
    (hb : ∀ x y z, T x (y+z) = T x y + T x z)
    (hs : ∀ c : ℝ, ∀ x y, T (c • x) y = c • T x y)
    (ht : ∀ c : ℝ, ∀ x y, T x (c • y) = c • T x y) :
    Path (fun t => T (f t) (u t)) := by
  induction hf with
  | const x => exact hu.linear (T x) (hb x) (fun c => ht c x)
  | add _ _ i j => exact (i.add j).congr fun _ => (ha _ _ _).symm
  | param _ i => exact i.param.congr fun _ => (hs _ _ _).symm

lemma neg (hf : Path f) : Path (fun t => -f t) :=
  hf.linear Neg.neg (fun _ _ => neg_add _ _) (fun _ _ => (smul_neg _ _).symm)

lemma sub (hf : Path f) (hg : Path g) : Path (fun t => f t - g t) :=
  (hf.add hg.neg).congr fun _ => (sub_eq_add_neg _ _).symm

lemma smul (ha : Path a) (hf : Path f) : Path (fun t => a t • f t) :=
  ha.bilinear hf (· • ·) add_smul smul_add (fun _ _ _ => mul_smul _ _ _)
    (fun _ _ _ => smul_comm _ _ _)

lemma mul (ha : Path a) (hb : Path b) : Path (fun t => a t * b t) := ha.smul hb

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → A}
    (h : ∀ i ∈ s, Path (F i)) : Path (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Path.const (0:A))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma poly (ha : Path a) : ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t := by
  induction ha with
  | const x => exact ⟨Polynomial.C x,fun _ => Polynomial.eval_C.symm⟩
  | add _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨p+q,fun t => by dsimp only; rw [Polynomial.eval_add,hp,hq]⟩
  | param _ i =>
    obtain ⟨p,hp⟩ := i
    exact ⟨Polynomial.X*p,fun t => by dsimp only; rw [Polynomial.eval_mul,Polynomial.eval_X,hp]; rfl⟩

lemma extend (ha : Path a) (hb : Path b) (h : ∀ t, 1 ≤ t → a t = b t) : a = b := by
  obtain ⟨p,hp⟩ := ha.poly
  obtain ⟨q,hq⟩ := hb.poly
  have he : p = q := Polynomial.eq_of_infinite_eval_eq p q
    ((Set.Ici_infinite (1:ℝ)).mono fun x hx => (hp x).symm.trans ((h x hx).trans (hq x)))
  exact funext fun x => by rw [hp,hq,he]

end Path

def integrableSpace (P : Measure Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {f | Integrable f P}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun {_ _} h1 h2 => Integrable.add h1 h2
  smul_mem' := fun c _ h => Integrable.smul c h

lemma exists_linear_integral (P : Measure Ω) :
    ∃ T : (Ω → ℝ) →ₗ[ℝ] ℝ, ∀ f, Integrable f P → T f = ∫ ω, f ω ∂P := by
  let L : integrableSpace P →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ ω, f.val ω ∂P
      map_add' := fun f g => integral_add f.property g.property
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨T,hT⟩ := L.exists_extend
  exact ⟨T,fun f h => LinearMap.congr_fun hT (⟨f,h⟩ : integrableSpace P)⟩

lemma Path.integrate {f : ℝ → Ω → ℝ} (hf : Path f) (hi : ∀ t, Integrable (f t) P) :
    Path (fun t => ∫ ω, f t ω ∂P) := by
  obtain ⟨T,hT⟩ := exists_linear_integral P
  exact (hf.map T).congr fun t => hT _ (hi t)

end Jets

namespace Jets

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- Products of positive-degree series. Neither constant term is used. -/
def conv (T : A → A → A) (f g : ℕ → A) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1), T (f (i+1)) (g (n-(i+1)))

/-- Coefficients of the power with exponent j+1. -/
def positivePower (T : A → A → A) (f : ℕ → A) : ℕ → ℕ → A
  | 0 => f
  | j+1 => conv T f (positivePower T f j)

/-- Coefficients of exp(f)-1-f when f has constant term zero. -/
def tail (T : A → A → A) (f : ℕ → A) (n : ℕ) :=
  ∑ j ∈ Finset.range (n-1), ((j+2).factorial : ℝ)⁻¹ • positivePower T f (j+1) n

lemma tail_zero (T : A → A → A) (f : ℕ → A) : tail T f 0 = 0 := by simp [tail]
lemma tail_one (T : A → A → A) (f : ℕ → A) : tail T f 1 = 0 := by simp [tail]

omit [Module ℝ A] in
lemma power_congr (T : A → A → A) {f g : ℕ → A} {n : ℕ}
    (h : ∀ k ≤ n, f k = g k) (j : ℕ) :
    positivePower T f j n = positivePower T g j n := by
  induction j generalizing n with
  | zero => exact h n le_rfl
  | succ j ih =>
    simp only [positivePower,conv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [h (i+1) (by omega),ih (n := n-(i+1)) (fun k hk => h k (by omega))]

lemma tail_congr (T : A → A → A) {f g : ℕ → A} {n : ℕ} (h : ∀ k < n, f k = g k) :
    tail T f n = tail T g n := by
  unfold tail
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [positivePower,positivePower,conv,conv]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h (i+1) (by omega),power_congr T (f := f) (g := g) (n := n-(i+1))
    (fun k hk => h k (by omega))]

structure Bilinear (T : A → A → A) : Prop where
  left : ∀ x y z, T (x+y) z = T x z + T y z
  right : ∀ x y z, T x (y+z) = T x y + T x z
  first : ∀ c : ℝ, ∀ x y, T (c • x) y = c • T x y
  second : ∀ c : ℝ, ∀ x y, T x (c • y) = c • T x y

lemma real_mul : Bilinear (fun x y : ℝ => x*y) :=
  ⟨add_mul,mul_add,mul_assoc,fun c x y => mul_left_comm x c y⟩

lemma point_mul {Ω : Type*} : Bilinear (fun x y : Ω → ℝ => x*y) := by
  refine ⟨add_mul,mul_add,?_,?_⟩ <;> intro c x y <;> funext ω
  · exact mul_assoc _ _ _
  · exact mul_left_comm _ _ _

namespace Bilinear

variable {T : A → A → A}

lemma path (hT : Bilinear T) {f g : ℝ → A} (hf : Path f) (hg : Path g) :
    Path (fun t => T (f t) (g t)) :=
  hf.bilinear hg T hT.left hT.right hT.first hT.second

lemma power_path (hT : Bilinear T) {f : ℝ → ℕ → A} (hf : ∀ n, Path (fun t => f t n))
    (j n : ℕ) : Path (fun t => positivePower T (f t) j n) := by
  induction j generalizing n with
  | zero => exact hf _
  | succ j ih =>
    simp only [positivePower,conv]
    exact Path.sum _ (fun i _ => hT.path (hf _) (ih _))

lemma tail_path (hT : Bilinear T) {f : ℝ → ℕ → A} (hf : ∀ n, Path (fun t => f t n)) (n : ℕ) :
    Path (fun t => tail T (f t) n) := by
  unfold tail
  exact Path.sum _ (fun j _ => (Path.const _).smul (hT.power_path hf _ _))

end Bilinear

end Jets

namespace Jets
open Filters

/-- Pointwise multiplication of fields, separate from filter convolution. -/
def times (f g : Density) : Density :=
  ⟨fun x => f.val x * g.val x,(Density.meas f).mul (Density.meas g),
    (Density.int f).mul_bdd (c := (Density.bounded g).choose) (Density.meas g).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (Density.bounded g).choose_spec x),
    (Density.bounded f).choose * (Density.bounded g).choose,fun x => by
      rw [abs_mul]
      exact mul_le_mul ((Density.bounded f).choose_spec x) ((Density.bounded g).choose_spec x)
        (abs_nonneg _) ((abs_nonneg _).trans ((Density.bounded f).choose_spec x))⟩

lemma times_linear : Bilinear times := by
  constructor <;> intro a b c <;> ext x
  · exact add_mul _ _ _
  · exact mul_add _ _ _
  · exact mul_assoc _ _ _
  · exact mul_left_comm _ _ _

def atom (a : ℝ) : ℕ → ℝ := fun n => if n = 1 then a else 0

/-- Solve exp(e a + B) - exp B = e u by cancelling the linear terms.
Both tails start in degree two. -/
def mass (e u : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  atom u n + e⁻¹ * (tail (· * ·) b n - tail (· * ·) (fun j => e*a j + b j) n)

def source (f : Density) (b : ℕ → Density) : ℕ → Density
  | 0 => 0
  | n+1 => (if n = 0 then f else 0) +
      times f (tail times (-b) n - b n) - tail times (-b) (n+1)

structure State where
  early : ℕ → ℝ
  late : ℕ → ℝ
  field : ℕ → Density

def State.atPoint (w : State) (x : ℝ) (n : ℕ) := (w.field n).val x

variable {R : ℝ → ℝ}

def step (r : Resolvent h R) (s e u v : ℝ) (f : Density) (w : State) : State :=
  let a := mass e u w.early (w.atPoint 0)
  let c := mass e v w.late (w.atPoint s)
  ⟨a,c,fun n => points (echo r) s (a n) (c n) + star (echo r) * source f w.field n⟩

def stage (r : Resolvent h R) (s e u v : ℝ) (f : Density) : ℕ → State
  | 0 => ⟨0,0,0⟩
  | n+1 => step r s e u v f (stage r s e u v f n)

def solution (r : Resolvent h R) (s e u v : ℝ) (f : Density) : State :=
  ⟨fun n => (stage r s e u v f (n+1)).early n,
   fun n => (stage r s e u v f (n+1)).late n,
   fun n => (stage r s e u v f (n+1)).field n⟩

def Agree (a b : State) (n : ℕ) :=
  a.early n = b.early n ∧ a.late n = b.late n ∧ a.field n = b.field n

lemma mass_congr {a b c d : ℕ → ℝ} {n : ℕ} (e u : ℝ) (ha : ∀ i < n, a i = c i)
    (hb : ∀ i < n, b i = d i) : mass e u a b n = mass e u c d n := by
  rw [mass,mass,tail_congr _ hb,tail_congr _ (f := fun j => e*a j + b j)
    (g := fun j => e*c j + d j) (n := n) (fun i hi => by rw [ha i hi,hb i hi])]

lemma source_congr {b d : ℕ → Density} {n : ℕ} (f : Density)
    (hb : ∀ i < n, b i = d i) : source f b n = source f d n := by
  have hn : ∀ i < n, (-b) i = (-d) i := fun i hi => congrArg Neg.neg (hb i hi)
  cases n with
  | zero => rfl
  | succ n =>
    rw [source,source,hb n (by omega),tail_congr _ hn,
      tail_congr _ (n := n) (f := -b) (g := -d) (fun i hi => hn i (by omega))]

variable (r : Resolvent h R) (s e u v : ℝ) (f : Density)

lemma step_agree {a b : State} {n : ℕ} (ha : ∀ i < n, Agree a b i) :
    Agree (step r s e u v f a) (step r s e u v f b) n := by
  have hx (x : ℝ) (i : ℕ) (hi : i < n) : a.atPoint x i = b.atPoint x i :=
    congrArg (fun g : Density => g.val x) (ha i hi).2.2
  have h1 := mass_congr e u (fun i hi => (ha i hi).1) (hx 0)
  have h2 := mass_congr e v (fun i hi => (ha i hi).2.1) (hx s)
  refine ⟨h1,h2,?_⟩
  simp only [step,h1,h2,source_congr f (fun i hi => (ha i hi).2.2)]

lemma stability (n : ℕ) : ∀ k, n < k → Agree (solution r s e u v f) (stage r s e u v f k) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      change Agree (stage r s e u v f (n+1)) (stage r s e u v f (k+1)) n
      rw [stage,stage]
      apply step_agree
      intro i hi
      have h1 := ih i hi n hi
      have h2 := ih i hi k (by omega)
      exact ⟨h1.1.symm.trans h2.1,h1.2.1.symm.trans h2.2.1,h1.2.2.symm.trans h2.2.2⟩

lemma recursion (n : ℕ) :
    Agree (step r s e u v f (solution r s e u v f)) (solution r s e u v f) n :=
  step_agree r s e u v f (b := stage r s e u v f n)
    (fun i hi => stability r s e u v f i n hi)

end Jets

namespace Jets
open Filters

variable {R : ℝ → ℝ} {u v : ℝ → ℝ} {f : ℝ → Density}
variable {a b : ℝ → ℕ → ℝ} {g₁ : ℝ → ℕ → Density}

lemma mass_path (e : ℝ) (hu : Path u) (ha : ∀ n, Path (fun t => a t n))
    (hb : ∀ n, Path (fun t => b t n)) (n : ℕ) :
    Path (fun t => mass e (u t) (a t) (b t) n) := by
  have h1 : Path (fun t => atom (u t) n) := by
    by_cases h : n = 1
    · simpa [atom,h] using hu
    simp only [atom,h,ite_false]
    exact .const 0
  exact h1.add ((Path.const e⁻¹).mul ((real_mul.tail_path hb n).sub
    (real_mul.tail_path (f := fun t i => e*a t i + b t i)
      (fun i => ((Path.const e).mul (ha i)).add (hb i)) n)))

lemma source_path (hf : Path f) (hb : ∀ n, Path (fun t => g₁ t n)) (n : ℕ) :
    Path (fun t => source (f t) (g₁ t) n) := by
  have hn := times_linear.tail_path (f := fun t => -g₁ t) (fun i => (hb i).neg)
  cases n with
  | zero => exact .const 0
  | succ n =>
    have h0 : Path (fun t => if n = 0 then f t else 0) := by
      by_cases h : n = 0
      · simpa only [h,ite_true] using hf
      simp only [h,ite_false]; exact .const 0
    exact (h0.add (times_linear.path hf ((hn n).sub (hb n)))).sub (hn (n+1))

structure StatePath (w : ℝ → State) : Prop where
  early : ∀ n, Path (fun t => (w t).early n)
  late : ∀ n, Path (fun t => (w t).late n)
  field : ∀ n, Path (fun t => (w t).field n)

lemma StatePath.value {w : ℝ → State} (hw : StatePath w) (x : ℝ) (n : ℕ) :
    Path (fun t => (w t).atPoint x n) :=
  (hw.field n).linear (fun g => g.val x) (fun _ _ => rfl) (fun _ _ => rfl)

lemma StatePath.step_path {w : ℝ → State} (hw : StatePath w) (r : Resolvent h R)
    (s e : ℝ) (hu : Path u) (hv : Path v) (hf : Path f) :
    StatePath (fun t => step r s e (u t) (v t) (f t) (w t)) := by
  have ha := mass_path e hu (a := fun t => (w t).early) hw.early
    (b := fun t => (w t).atPoint 0) (hw.value 0)
  have hc := mass_path e hv (a := fun t => (w t).late) hw.late
    (b := fun t => (w t).atPoint s) (hw.value s)
  refine ⟨ha,hc,fun n => ?_⟩
  have hh := source_path hf (g₁ := fun t => (w t).field) hw.field n
  exact (((ha n).smul (.const (pin (echo r) 0))).add
    ((hc n).smul (.const (pin (echo r) s)))).add
    (hh.linear (fun g => star (echo r)*g) (mul_add _) (fun _ _ => mul_smul_comm _ _ _))

lemma stage_path (r : Resolvent h R) (s e : ℝ) (hu : Path u) (hv : Path v)
    (hf : Path f) (k : ℕ) :
    StatePath (fun t => stage r s e (u t) (v t) (f t) k) := by
  induction k with
  | zero => exact ⟨fun _ => .const 0,fun _ => .const 0,fun _ => .const 0⟩
  | succ k ih => exact ih.step_path r s e hu hv hf

lemma solution_path (r : Resolvent h R) (s e : ℝ) (hu : Path u) (hv : Path v) (hf : Path f) :
    StatePath (fun t => solution r s e (u t) (v t) (f t)) :=
  ⟨fun n => (stage_path r s e hu hv hf (n+1)).early n,
   fun n => (stage_path r s e hu hv hf (n+1)).late n,
   fun n => (stage_path r s e hu hv hf (n+1)).field n⟩

end Jets

namespace Jets
open Filters

/-- Linear representative for a random pairing. Its value is used only
up to almost sure equality on integrable sections. -/
def pairOp (X : Ω → ℝ → ℝ) : Density →ₗ[ℝ] (Ω → ℝ) where
  toFun f ω := (exists_linear_integral (volume : Measure ℝ)).choose (fun x => X ω x * f.val x)
  map_add' f g := by
    funext ω
    have he : (fun x => X ω x * (f+g).val x) =
        (fun x => X ω x * f.val x) + (fun x => X ω x * g.val x) :=
      funext fun x => mul_add _ _ _
    rw [he,map_add]; rfl
  map_smul' c f := by
    funext ω
    have he : (fun x => X ω x * (c • f).val x) = c • (fun x => X ω x * f.val x) :=
      funext fun x => mul_left_comm _ _ _
    rw [he,map_smul]; rfl

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b : ℝ}

def exponent (X : Ω → ℝ → ℝ) (s : ℝ) (f : Density) (w : State) (n : ℕ) : Ω → ℝ :=
  w.early n • (fun ω => X ω 0) + w.late n • (fun ω => X ω s) + pairOp X (source f w.field n)

def transform (Z : ℕ → Ω → ℝ) (n : ℕ) := tail (· * ·) (-Z) n - Z n

def coeff (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (s e u v : ℝ) (f : Density) (n : ℕ) :=
  ∫ ω, transform (exponent (intensity r B) s f (solution r s e u v f)) n ω ∂P

omit [MeasurableSpace Ω] in
lemma transform_path {Z : ℝ → ℕ → Ω → ℝ} (hz : ∀ n, Path (fun t => Z t n)) (n : ℕ) :
    Path (fun t => transform (Z t) n) :=
  (point_mul.tail_path (f := fun t => -Z t) (fun j => (hz j).neg) n).sub (hz n)

omit [MeasurableSpace Ω] in
lemma exponent_path (X : Ω → ℝ → ℝ) (s : ℝ) {f : ℝ → Density} {w : ℝ → State}
    (hf : Path f) (hw : StatePath w) (n : ℕ) :
    Path (fun t => exponent X s (f t) (w t) n) :=
  (((hw.early n).smul (.const (fun ω => X ω 0))).add
    ((hw.late n).smul (.const (fun ω => X ω s)))).add
    ((source_path hf (g₁ := fun t => (w t).field) hw.field n).map (pairOp X))

lemma holder_degree (j : ℕ) :
    ENNReal.HolderTriple 256 (256 / ((j:ENNReal)+1)) (256 / ((j:ENNReal)+1+1)) := by
  constructor
  rw [ENNReal.inv_div (.inr (by norm_num)) (.inr (by norm_num)),
    ENNReal.inv_div (.inr (by norm_num)) (.inr (by norm_num)),add_comm,← one_div,ENNReal.div_add_div_same]

lemma power_lp {Z : ℕ → Ω → ℝ} (hz : ∀ n, MemLp (Z n) 256 P) (j n : ℕ) :
    MemLp (positivePower (· * ·) Z j n) (256/((j:ENNReal)+1)) P := by
  induction j generalizing n with
  | zero => simpa [positivePower] using hz n
  | succ j ih =>
    have := holder_degree j
    rw [Nat.cast_succ,positivePower,conv]
    apply memLp_finsetSum'
    intro i hi
    exact (hz _).mul (ih _)

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma transform_integrable {Z : ℕ → Ω → ℝ} (hz : ∀ n, MemLp (Z n) 256 P)
    {n : ℕ} (hn : n ≤ 256) : Integrable (transform Z n) P := by
  refine Integrable.sub ?_ ((hz _).integrable (by norm_num))
  unfold tail
  apply integrable_finsetSum'
  intro i hi
  rw [Finset.mem_range] at hi
  apply Integrable.smul
  apply (power_lp (Z := -Z) (fun j => (hz j).neg) (i+1) n).integrable
  rw [ENNReal.le_div_iff_mul_le (.inr (by norm_num)) (.inr (by norm_num)),one_mul]
  exact_mod_cast (show i+1+1 ≤ 256 by omega)

lemma pairOp_ae (hB : IsStationaryBackground P B) (r : Resolvent h R) (f : Density) :
    pairOp (intensity r B) f =ᵐ[P] pairing (intensity r B) f.val := by
  rw [intensity_eq]
  filter_upwards [action_dual hB (S r) f] with ω hω
  exact (exists_linear_integral (volume : Measure ℝ)).choose_spec _ hω.1

lemma pairOp_lp (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (r : Resolvent h R) (f : Density) : MemLp (pairOp (intensity r B) f) 256 P := by
  apply (memLp_congr_ae (pairOp_ae hB r f)).mpr
  rw [intensity_eq]
  apply (memLp_congr_ae ((action_dual hB (S r) f).mono fun _ h => h.2)).mpr
  simpa only [Nat.cast_ofNat] using test_lp hB (by decide : 0 < 256) hm
    ((S r).toProd.1 • f + star (S r).toProd.2 * f)

lemma exponent_lp (d : Model P B r e b) (hs : RateTime P B s) (f : Density) (w : State)
    (n : ℕ) : MemLp (exponent (intensity r B) s f w n) 256 P :=
  (((d.lp256 d.start).const_mul (w.early n)).add ((d.lp256 hs).const_mul (w.late n))).add
    (pairOp_lp d.bg.1 d.moment r _)

lemma coeff_path (d : Model P B r e b) (hs : RateTime P B s)
    {u v : ℝ → ℝ} {f : ℝ → Density} (hu : Path u) (hv : Path v) (hf : Path f)
    {n : ℕ} (hn : n ≤ 256) :
    Path (fun t => coeff P B r s e (u t) (v t) (f t) n) := by
  let w t := solution r s e (u t) (v t) (f t)
  let Z t := exponent (intensity r B) s (f t) (w t)
  have hw : StatePath w := solution_path r s e hu hv hf
  have hz := transform_path (Z := Z) (exponent_path (intensity r B) s hf hw) n
  exact hz.integrate (fun t => transform_integrable (exponent_lp d hs _ _) hn)

end Jets

namespace Jets
open Filters

def EqualOnRays (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s e e' : ℝ) :=
  ∀ (u v : ℝ) (f : Density) (_ : 0 ≤ u) (_ : 0 ≤ v) (_ : ∀ x, 0 ≤ f.val x)
    (n : ℕ), 1 ≤ n → n ≤ 256 →
    coeff P B r s e u v f n = coeff P' B' q s e' u v f n

def Equal (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (s e e' : ℝ) :=
  ∀ (u v : ℝ) (f : Density) (n : ℕ), 1 ≤ n → n ≤ 256 →
    coeff P B r s e u v f n = coeff P' B' q s e' u v f n

variable {R Q : ℝ → ℝ} {s e e' b b' : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Extend along the single polynomial path from the signed direction to
that direction plus t times its absolute value. -/
lemma signed (d : Model P B r e b) (d' : Model P' B' q e' b')
    (hs : RateTime P B s) (hs' : RateTime P' B' s)
    (h : EqualOnRays P B P' B' r q s e e') : Equal P B P' B' r q s e e' := by
  intro u v f n hn hk
  let U (x t : ℝ) := x + t*|x|
  let F (t : ℝ) := f + t • magnitude f
  have hu x : Path (U x) := (Path.const x).add (Path.const |x|).param
  have hf : Path F := (Path.const f).add (Path.const (magnitude f)).param
  have hh x t (ht : 1 ≤ t) : 0 ≤ U x t := by
    have ha := le_mul_of_one_le_left (abs_nonneg x) ht
    unfold U
    linarith [neg_le_abs x]
  have he := Path.extend (coeff_path d hs (hu u) (hu v) hf hk)
    (coeff_path d' hs' (hu u) (hu v) hf hk) (fun t ht =>
      h _ _ _ (hh u t ht) (hh v t ht) (fun x => hh (f.val x) t ht) n hn hk)
  simpa [F,U] using congrFun he 0

end Jets

namespace Jets

/-- Remove terms of strictly smaller positive degree and divide by the
current power of the step size. The entry a 0 is ignored. -/
def rem (t x : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => (rem t x a n - if n = 0 then 0 else a n) / t

lemma rem_one (t x : ℝ) (a : ℕ → ℝ) : rem t x a 1 = x/t := by simp [rem]

lemma rem_succ (t x : ℝ) (a : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    rem t x a (n+1) = (rem t x a n - a n)/t := by simp [rem,hn.ne']

lemma rem_add (t x y : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    rem t (x+y) (a+b) n = rem t x a n + rem t y b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rem,rem,rem,ih,Pi.add_apply]
    split <;> ring

lemma rem_sub (t x y : ℝ) (a b : ℕ → ℝ) (n : ℕ) :
    rem t (x-y) (a-b) n = rem t x a n - rem t y b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rem,rem,rem,ih,Pi.sub_apply]
    split <;> ring

lemma rem_mul (t c x : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    rem t (c*x) (c • a) n = c * rem t x a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rem,rem,ih,Pi.smul_apply,smul_eq_mul]
    split <;> ring

lemma rem_zero (t : ℝ) (n : ℕ) : rem t 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rem,ih]

lemma rem_sum {ι : Type*} (t : ℝ) (x : ι → ℝ) (a : ι → ℕ → ℝ) (u : Finset ι) (n : ℕ) :
    rem t (∑ i ∈ u, x i) (∑ i ∈ u, a i) n = ∑ i ∈ u, rem t (x i) (a i) n := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [rem_zero]
  | @insert i u hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,rem_add,ih]

lemma rem_diff (t x y : ℝ) (a : ℕ → ℝ) (n : ℕ) :
    rem t x a n = rem t y a n + (x-y)/t^n := by
  induction n with
  | zero => simp [rem]
  | succ n ih =>
    rw [rem,rem,ih,pow_succ]; ring

lemma rem_congr {n : ℕ} {a b : ℕ → ℝ} (t x : ℝ)
    (h : ∀ k, 0 < k → k < n → a k = b k) : rem t x a n = rem t x b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rem,rem,ih (fun k hk hl => h k hk (by omega))]
    split
    · rfl
    rw [h n (by omega) (by omega)]

lemma rem_product (t x y : ℝ) (a b : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    rem t (x*y) (conv (· * ·) a b) (n+1) =
      rem t x a n * (y/t) +
      ∑ i ∈ Finset.range (n-1), a (i+1) * rem t y b (n-i) := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [rem_succ _ _ _ (by decide),rem_one,rem_one]
    simp [conv]
    ring
  | succ n hn ih =>
    rw [rem_succ _ _ _ (by omega),ih,rem_succ _ _ _ hn]
    have hc : conv (· * ·) a b (n+1) =
        ∑ i ∈ Finset.range n, a (i+1) * b (n-i) := by simp [conv]
    rw [hc,show n+1-1=n by omega]
    have hd : (∑ i ∈ Finset.range n, a (i+1) * b (n-i)) =
        (∑ i ∈ Finset.range (n-1), a (i+1)*b (n-i)) + a n*b 1 := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hn]
      rw [Finset.sum_range_succ,Nat.sub_add_cancel hn,show n-(n-1)=1 by omega]
    have he : (∑ i ∈ Finset.range n, a (i+1)*rem t y b (n+1-i)) =
        (∑ i ∈ Finset.range (n-1), a (i+1)*((rem t y b (n-i)-b (n-i))/t)) +
        a n*((y/t-b 1)/t) := by
      conv_lhs => arg 1; rw [← Nat.sub_add_cancel hn]
      rw [Finset.sum_range_succ,Nat.sub_add_cancel hn,show n+1-(n-1)=2 by omega,
        rem_succ _ _ _ (by decide : 0 < 1),rem_one]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi
        rw [show n+1-i = n-i+1 by omega,rem_succ _ _ _ (by omega)]
    rw [hd,he]
    simp_rw [← mul_div_assoc,mul_sub (a _),← Finset.sum_div,Finset.sum_sub_distrib]
    ring

end Jets

namespace Jets

/-- Families of admissible majorants, graded by the number of factors.
On space use bounded integrable functions at every grade. On probability
space use L^(256/n) majorants at grade n. -/
structure Bounds (α : Type*) where
  atPts : Filter α
  valid : ℕ → (α → ℝ) → Prop
  zero : ∀ n, valid n 0
  add : ∀ {n f g}, valid n f → valid n g → valid n (fun x => f x + g x)
  mul : ∀ {n m f g}, valid n f → valid m g → valid (n+m) (fun x => f x * g x)
  scale : ∀ {n f} (c : ℝ), valid n f → valid n (fun x => c*f x)

variable {α : Type*} {D : Bounds α} {n m : ℕ}
variable {f g : ℕ → α → ℝ} {a b : α → ℝ}

/-- Dominated pointwise convergence with the specified grade. -/
def Controlled (D : Bounds α) (n : ℕ) (f : ℕ → α → ℝ) (a : α → ℝ) :=
  ∃ M, D.valid n M ∧ ∀ᶠ x in D.atPts, Tendsto (fun i => f i x) atTop (𝓝 (a x)) ∧
    ∀ i, |f i x| ≤ M x

namespace Controlled

lemma zero (D : Bounds α) (n : ℕ) : Controlled D n (fun _ _ => 0) (fun _ => 0) :=
  ⟨0,D.zero n,Eventually.of_forall fun _ => ⟨tendsto_const_nhds,fun _ => (abs_zero).le⟩⟩

lemma congr (ha : Controlled D n f a)
    (hh : ∀ᶠ x in D.atPts, (∀ i, f i x = g i x) ∧ a x = b x) :
    Controlled D n g b := by
  obtain ⟨M,hm,h⟩ := ha
  refine ⟨M,hm,?_⟩
  filter_upwards [h,hh] with x hx he
  simp_rw [← he.1,← he.2]
  exact hx

lemma add (ha : Controlled D n f a) (hb : Controlled D n g b) :
    Controlled D n (fun i x => f i x + g i x) (fun x => a x + b x) := by
  obtain ⟨M,hm,h⟩ := ha
  obtain ⟨N,hn,h'⟩ := hb
  refine ⟨_,D.add hm hn,?_⟩
  filter_upwards [h,h'] with x hx hy
  exact ⟨hx.1.add hy.1,fun i => (abs_add_le _ _).trans (add_le_add (hx.2 i) (hy.2 i))⟩

lemma scale (c : ℝ) (ha : Controlled D n f a) :
    Controlled D n (fun i x => c*f i x) (fun x => c*a x) := by
  obtain ⟨M,hm,h⟩ := ha
  refine ⟨_,D.scale |c| hm,?_⟩
  filter_upwards [h] with x hx
  refine ⟨hx.1.const_mul c,fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hx.2 i) (abs_nonneg _)

lemma sub (ha : Controlled D n f a) (hb : Controlled D n g b) :
    Controlled D n (fun i x => f i x - g i x) (fun x => a x - b x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using ha.add (hb.scale (-1))

lemma mul (ha : Controlled D n f a) (hb : Controlled D m g b) :
    Controlled D (n+m) (fun i x => f i x * g i x) (fun x => a x * b x) := by
  obtain ⟨M,hm,h⟩ := ha
  obtain ⟨N,hn,h'⟩ := hb
  refine ⟨_,D.mul hm hn,?_⟩
  filter_upwards [h,h'] with x hx hy
  refine ⟨hx.1.mul hy.1,fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hx.2 i) (hy.2 i) (abs_nonneg _) ((abs_nonneg _).trans (hx.2 i))

lemma limit (ha : Controlled D n f a) : Controlled D n (fun _ => a) a := by
  obtain ⟨M,hm,h⟩ := ha
  refine ⟨M,hm,?_⟩
  filter_upwards [h] with x hx
  exact ⟨tendsto_const_nhds,fun _ => le_of_tendsto hx.1.abs (Eventually.of_forall hx.2)⟩

lemma sum {ι : Type*} (u : Finset ι) {F : ι → ℕ → α → ℝ} {A : ι → α → ℝ}
    (h : ∀ j ∈ u, Controlled D n (F j) (A j)) :
    Controlled D n (fun i x => ∑ j ∈ u, F j i x) (fun x => ∑ j ∈ u, A j x) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using zero D n
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Controlled

def scalar : Bounds Unit where
  atPts := ⊤
  valid _ _ := True
  zero _ := trivial
  add _ _ := trivial
  mul _ _ := trivial
  scale _ _ := trivial

def spatial : Bounds ℝ where
  atPts := ⊤
  valid _ f := f ∈ Filters.densities
  zero _ := Filters.densities.zero_mem
  add hf hg := Filters.densities.add_mem hf hg
  mul := fun {_ _ f g} hf hg => (times ⟨f,hf⟩ ⟨g,hg⟩).property
  scale c hf := Filters.densities.smul_mem c hf

def random (P : Measure Ω) : Bounds Ω where
  atPts := ae P
  valid n f := MemLp f (256/n) P
  zero _ := MemLp.zero
  add hf hg := MemLp.add hf hg
  mul := by
    intro n m f g hf hg
    have ht : ENNReal.HolderTriple (256/n) (256/m) (256/((n+m:ℕ) : ENNReal)) := by
      constructor
      simp only [Nat.cast_add,ENNReal.inv_div (.inr (by norm_num : (256:ENNReal) ≠ ⊤))
        (.inr (by norm_num : (256:ENNReal) ≠ 0)),ENNReal.add_div]
    exact hf.fun_mul hg
  scale c hf := MemLp.const_mul hf c

end Jets

namespace Jets

def Term {α : Type*} (D : Bounds α) (t : ℕ → ℝ) (f : ℕ → α → ℝ)
    (a : α → ℕ → ℝ) (n : ℕ) :=
  Controlled D n (fun i x => rem (t i) (f i x) (a x) n) (fun x => a x n)

variable {α : Type*} {D : Bounds α} {t : ℕ → ℝ} {n m : ℕ}
variable {f g : ℕ → α → ℝ} {a b : α → ℕ → ℝ}

namespace Term

lemma congr (ha : Term D t f a n) (hf : ∀ᶠ x in D.atPts, ∀ i, f i x = g i x)
    (he : ∀ᶠ x in D.atPts, ∀ j, 0 < j → j ≤ n → a x j = b x j) (hn : 0 < n) :
    Term D t g b n := by
  apply Controlled.congr ha
  filter_upwards [hf,he] with x hx hy
  exact ⟨fun i => by rw [hx]; exact rem_congr _ _ fun j hj hl => hy j hj hl.le,hy n hn le_rfl⟩

lemma add (ha : Term D t f a n) (hb : Term D t g b n) :
    Term D t (fun i x => f i x + g i x) (fun x => a x + b x) n := by
  simp only [Term,rem_add,Pi.add_apply]
  exact Controlled.add ha hb

lemma sub (ha : Term D t f a n) (hb : Term D t g b n) :
    Term D t (fun i x => f i x - g i x) (fun x => a x - b x) n := by
  simp only [Term,rem_sub,Pi.sub_apply]
  exact Controlled.sub ha hb

lemma scale (c : ℝ) (ha : Term D t f a n) :
    Term D t (fun i x => c*f i x) (fun x => c • a x) n := by
  simp only [Term,rem_mul,Pi.smul_apply,smul_eq_mul]
  exact Controlled.scale c ha

lemma sum {ι : Type*} (u : Finset ι) {F : ι → ℕ → α → ℝ} {A : ι → α → ℕ → ℝ}
    (h : ∀ j ∈ u, Term D t (F j) (A j) n) :
    Term D t (fun i x => ∑ j ∈ u, F j i x) (fun x => ∑ j ∈ u, A j x) n := by
  simp only [Term,rem_sum,Finset.sum_apply]
  exact Controlled.sum _ (F := fun j i x => rem (t i) (F j i x) (A j x) n)
    (A := fun j x => A j x n) h

lemma product (hn : 0 < n) (ha : Term D t f a n)
    (hl : ∀ j, 0 < j → j < n → (∀ x, a x j = 0) ∨ Term D t f a j)
    (hb : ∀ j, 0 < j → j ≤ n → Term D t g b j) :
    Term D t (fun i x => f i x*g i x) (fun x => conv (· * ·) (a x) (b x)) (n+1) := by
  have h0 := hb 1 one_pos hn
  simp only [Term,rem_one] at h0
  have h1 := Controlled.mul ha h0
  have h2 : ∀ j ∈ Finset.range (n-1), Controlled D (n+1)
      (fun i x => a x (j+1) * rem (t i) (g i x) (b x) (n-j))
      (fun x => a x (j+1)*b x (n-j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rcases hl (j+1) (by omega) (by omega) with hz|hz
    · simp only [hz,zero_mul]; exact .zero _ _
    rw [show n+1 = j+1+(n-j) by omega]
    exact (Controlled.limit hz).mul (hb (n-j) (by omega) (by omega))
  have h3 := Controlled.sum _ (F := fun j i x =>
    a x (j+1) * rem (t i) (g i x) (b x) (n-j)) (A := fun j x => a x (j+1)*b x (n-j)) h2
  apply Controlled.congr (h1.add h3)
  refine Eventually.of_forall fun x => ⟨fun i => (rem_product _ _ _ _ _ hn).symm,?_⟩
  simp only [conv,Nat.add_sub_cancel]
  conv_rhs => arg 1; rw [← Nat.sub_add_cancel hn]
  rw [Finset.sum_range_succ,Nat.sub_add_cancel hn,show n+1-n=1 by omega,add_comm]
  simp

end Term

lemma conv_comm (a b : ℕ → ℝ) (n : ℕ) :
    conv (· * ·) a b n = conv (· * ·) b a n := by
  unfold conv
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show n-1-1-i+1 = n-(i+1) by omega,show n-(n-(i+1)) = i+1 by omega]; exact mul_comm _ _

lemma power_low (a : ℕ → ℝ) {j n : ℕ} (hn : 0 < n) (hj : n ≤ j) :
    positivePower (· * ·) a j n = 0 := by
  induction j generalizing n with
  | zero => omega
  | succ j ih =>
    rw [positivePower,conv]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [ih (n := n-(i+1)) (by omega) (by omega),mul_zero]

lemma term_power (j : ℕ) (hj : j < n) (ha : ∀ k, 0 < k → k ≤ n → (k < n ∨ j = 0) → Term D t f a k) :
    Term D t (fun i x => f i x ^ (j+1)) (fun x => positivePower (· * ·) (a x) j) n := by
  induction j generalizing n with
  | zero => simp only [Nat.zero_add,pow_one,positivePower]; exact ha _ hj le_rfl (.inr rfl)
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hh := ih (n := n) (by omega) (fun k hk hk' _ => ha k hk (by omega) (by omega))
      have hl k (hk : 0 < k) (hk' : k < n) :
          (∀ x, positivePower (· * ·) (a x) j k = 0) ∨
          Term D t (fun i x => f i x ^ (j+1)) (fun x => positivePower (· * ·) (a x) j) k := by
        rcases le_or_gt k j with h|h
        · exact .inl fun x => power_low _ hk h
        exact .inr (ih (n := k) h (fun l hl hl' _ => ha l hl (by omega) (by omega)))
      have he := hh.product (by omega) hl (fun k hk h => ha k hk (by omega) (by omega))
      apply he.congr _ _ (by omega)
      · exact Eventually.of_forall fun _ _ => (pow_succ _ _).symm
      exact Eventually.of_forall fun x k _ _ => conv_comm _ _ _

end Jets

namespace Jets
open Asymptotics

lemma exp_bound (C : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ≤ C,
    |Real.exp z - ∑ i ∈ Finset.range (n+1), z^i / i.factorial| ≤ K*|z|^n := by
  let A : ℝ := (n+1 : ℕ).succ / (((n+1).factorial : ℝ) * (n+1 : ℕ))
  refine ⟨max A (Real.exp C + ↑(n+1)),le_max_of_le_right (by positivity),?_⟩
  intro z hz
  rcases le_total |z| 1 with h|h
  · apply (Real.exp_bound h (Nat.succ_pos n)).trans
    rw [mul_comm]
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_of_le_one (abs_nonneg _) h (by omega))
      (by positivity) (le_max_of_le_right (by positivity))
  apply (abs_sub _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [add_mul,abs_of_pos (Real.exp_pos _)]
  apply add_le_add ((Real.exp_le_exp.mpr hz).trans
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ h)))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (n+1), |z|^n := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg i.factorial : (0:ℝ) ≤ _)]
      exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos i)).trans
        (pow_le_pow_right₀ h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = _ := by simp

variable {α : Type*} {D : Bounds α} {t : ℕ → ℝ} {n : ℕ}
variable {f : ℕ → α → ℝ} {a : α → ℕ → ℝ}

lemma Bounds.power {M : α → ℝ} (hm : D.valid 1 M) (hn : 0 < n) :
    D.valid n (fun x => M x^n) := by
  induction n,hn using Nat.le_induction with
  | base => simpa using hm
  | succ n hn ih => simp_rw [pow_succ]; exact D.mul ih hm

def Capped (D : Bounds α) (t : ℕ → ℝ) (f : ℕ → α → ℝ) :=
  ∃ C : ℝ, ∃ M, D.valid 1 M ∧ ∀ᶠ x in D.atPts, ∀ i, |f i x| ≤ t i*M x ∧ f i x ≤ C

lemma Capped.error (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hc : Capped D t f) (hn : 0 < n) :
    Controlled D n (fun i x => (Real.exp (f i x) -
      ∑ j ∈ Finset.range (n+1), f i x^j / j.factorial) / t i^n) (fun _ => 0) := by
  obtain ⟨C,M,hm,h⟩ := hc
  obtain ⟨K,hK,hk⟩ := exp_bound C n
  refine ⟨_,D.scale K (Bounds.power hm hn),?_⟩
  filter_upwards [h] with x hx
  have ho : (fun i => f i x) =O[atTop] t := isBigO_of_le' (c := M x) _ fun i => by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (hp i),mul_comm]
    exact (hx i).1
  refine ⟨(((Real.exp_sub_sum_range_succ_isLittleO_pow n).comp_tendsto
    (ho.trans_tendsto ht)).trans_isBigO (ho.pow n)).tendsto_div_nhds_zero,fun i => ?_⟩
  rw [abs_div,abs_pow,abs_of_pos (hp i),div_le_iff₀ (pow_pos (hp i) n)]
  exact (hk _ (hx i).2).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (hx i).1 n) hK).trans (by rw [mul_pow]; exact (by ring : _ = _).le))

end Jets

namespace Jets

variable {α : Type*} {D : Bounds α} {t : ℕ → ℝ} {n : ℕ}
variable {f : ℕ → α → ℝ} {a : α → ℕ → ℝ}

def trunc (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n-1), ((j+2).factorial : ℝ)⁻¹ * x^(j+2)

lemma trunc_eq (hn : 0 < n) (x : ℝ) :
    Real.exp x - 1 - x - trunc n x =
    Real.exp x - ∑ i ∈ Finset.range (n+1), x^i / i.factorial := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [trunc,Nat.add_sub_cancel,Nat.factorial_zero,
      Nat.cast_one,pow_zero,div_eq_inv_mul]
    ring

lemma term_trunc (hn : 0 < n) (ha : ∀ k, 0 < k → k < n → Term D t f a k) :
    Term D t (fun i x => trunc n (f i x)) (fun x => tail (· * ·) (a x)) n := by
  have h := Term.sum (D := D) (t := t) (n := n) (Finset.range (n-1))
    (F := fun j i x => ((j+2).factorial : ℝ)⁻¹ * f i x^(j+2))
    (A := fun j x => ((j+2).factorial : ℝ)⁻¹ • positivePower (· * ·) (a x) (j+1))
    (fun j hj => (term_power (j+1) (by rw [Finset.mem_range] at hj; omega)
      (fun k hk _ hl => ha k hk (by omega))).scale _)
  apply h.congr (Eventually.of_forall fun _ _ => rfl) _ hn
  refine Eventually.of_forall fun x k hk hkn => ?_
  simp only [Finset.sum_apply,Pi.smul_apply,tail]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [power_low _ hk (by omega),smul_zero]

lemma term_tail (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hc : Capped D t f) (hn : 0 < n) (ha : ∀ k, 0 < k → k < n → Term D t f a k) :
    Term D t (fun i x => Real.exp (f i x) - 1 - f i x) (fun x => tail (· * ·) (a x)) n := by
  have hh := Controlled.add (term_trunc hn ha) (hc.error hp ht hn)
  apply Controlled.congr hh
  refine Eventually.of_forall fun x => ⟨fun i => ?_,add_zero _⟩
  rw [← trunc_eq hn,← rem_diff]

end Jets

namespace Jets
open Filters PastMap
variable {α : Type*} {D : Bounds α} {t : ℕ → ℝ} {n : ℕ}

lemma rem_atom {x : ℝ} (ht : x ≠ 0) (u : ℝ) (hn : 0 < n) :
    rem x (x*u) (atom u) n = atom u n := by
  induction n,hn using Nat.le_induction with
  | base => rw [rem_one,mul_div_cancel_left₀ _ ht]; simp [atom]
  | succ n hn ih =>
    rw [rem_succ _ _ _ hn,ih,sub_self,zero_div,atom,ite_eq_right (by omega)]

lemma term_atom (hp : ∀ i, 0 < t i) {u : α → ℝ} (hu : D.valid n (fun x => |u x|))
    (hn : 0 < n) : Term D t (fun i x => t i * u x) (fun x => atom (u x)) n := by
  refine ⟨_,hu,Eventually.of_forall fun x => ?_⟩
  simp_rw [rem_atom (hp _).ne' _ hn]
  refine ⟨tendsto_const_nhds,fun _ => ?_⟩
  unfold atom
  split <;> simp

def Scalar (t F a : ℕ → ℝ) (n : ℕ) :=
  Term scalar t (fun i _ => F i) (fun _ => a) n

lemma Scalar.point {f : ℕ → ℝ → ℝ} {a : ℝ → ℕ → ℝ}
    (ha : Term spatial t f a n) (x : ℝ) : Scalar t (fun i => f i x) (a x) n := by
  obtain ⟨M,_,h⟩ := ha
  exact ⟨fun _ => M x,trivial,Eventually.of_forall fun _ => (eventually_top.mp h) x⟩

lemma scalar_cap (hp : ∀ i, 0 < t i) (ht : ∀ i, t i ≤ 1) {F : ℕ → ℝ} {K : ℝ}
    (h : ∀ i, F i ∈ Set.Icc 0 (t i*K)) :
    Capped scalar t (fun i _ => F i) := by
  refine ⟨|K|,fun _ => K,trivial,Eventually.of_forall fun _ i => ?_⟩
  have hi := h i
  rw [abs_of_nonneg hi.1]
  refine ⟨hi.2,hi.2.trans ?_⟩
  have hk := nonneg_of_mul_nonneg_right (hi.1.trans hi.2) (hp i)
  exact (mul_le_of_le_one_left hk (ht i)).trans (le_abs_self _)

lemma amp_eq {e u b : ℝ} (he : 0 < e) (hu : 0 ≤ u) :
    let a := amplitude e (u * Real.exp (-b))
    u + e⁻¹ * (Real.exp b - 1 - b - (Real.exp (e*a+b) - 1 - (e*a+b))) = a := by
  intro a
  have hx : Real.exp (e*a+b) = Real.exp b + e*u := by
    dsimp only [a,amplitude]
    rw [mul_div_cancel₀ _ he.ne',Real.exp_add,Real.exp_log (by positivity),Real.exp_neg]
    field_simp
  rw [hx]
  field_simp
  ring

lemma term_mass {e u : ℝ} {A F a b : ℕ → ℝ}
    (he : 0 < e) (hu : 0 ≤ u) (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (ht' : ∀ i, t i ≤ 1) {K : ℝ} (hF : ∀ i, F i ∈ Set.Icc 0 (t i*K))
    (heq : ∀ i, A i = amplitude e (t i * u * Real.exp (-F i)))
    (hn : 0 < n) (ha : ∀ k, 0 < k → k < n → Scalar t A a k)
    (hb : ∀ k, 0 < k → k < n → Scalar t F b k) :
    Scalar t A (mass e u a b) n := by
  have h1 := term_tail hp ht (scalar_cap hp ht' hF) hn (a := fun _ => b) hb
  have hG i : e*A i+F i ∈ Set.Icc 0 (t i*(e*u+K)) := by
    rw [heq]
    have hh := mul_nonneg (hp i).le hu
    exact ⟨add_nonneg (mul_nonneg he.le (amplitude_nonneg he (by positivity))) (hF i).1,
      (add_le_add (mul_le_mul_of_nonneg_left (Ray.mass_bound he hh (hF i).1) he.le)
        (hF i).2).trans_eq (by ring)⟩
  have h2 := term_tail hp ht (scalar_cap hp ht' hG) hn (a := fun _ => e • a + b)
    (fun k hk hl => ((Term.scale e (ha k hk hl)).add (hb k hk hl)))
  have h3 := (term_atom (D := scalar) hp (u := fun _ => u) trivial hn).add ((h1.sub h2).scale e⁻¹)
  apply h3.congr _ (Eventually.of_forall fun _ _ _ _ => rfl) hn
  refine Eventually.of_forall fun _ i => ?_
  rw [heq i]
  exact amp_eq he (mul_nonneg (hp i).le hu)

end Jets

namespace Jets
open Filters

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

lemma tail_map (L : A →ₗ[ℝ] ℝ) {T : A → A → A} (hm : ∀ x y, L (T x y) = L x * L y)
    (a : ℕ → A) (n : ℕ) : L (tail T a n) = tail (· * ·) (fun j => L (a j)) n := by
  have he j k : L (positivePower T a j k) = positivePower (· * ·) (fun i => L (a i)) j k := by
    induction j generalizing k with
    | zero => rfl
    | succ j ih => simp only [positivePower,conv,map_sum,hm,ih]
  simp only [tail,map_sum,map_smul,he]

def vecRem (t : ℝ) (x : A) (a : ℕ → A) : ℕ → A
  | 0 => x
  | n+1 => t⁻¹ • (vecRem t x a n - if n = 0 then 0 else a n)

lemma rem_map (L : A →ₗ[ℝ] ℝ) (t : ℝ) (x : A) (a : ℕ → A) (n : ℕ) :
    L (vecRem t x a n) = rem t (L x) (fun k => L (a k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vecRem,rem,map_smul,map_sub,ih,smul_eq_mul,div_eq_inv_mul]
    split <;> simp

end

def ev (x : ℝ) : Density →ₗ[ℝ] ℝ where
  toFun f := f.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tail_eval (b : ℕ → Density) (x : ℝ) (n : ℕ) :
    (tail times b n).val x = tail (· * ·) (fun j => (b j).val x) n :=
  tail_map (ev x) (T := times) (fun _ _ => rfl) b n

lemma conv_atom (u : ℝ) (a : ℕ → ℝ) (n : ℕ) (hz : a 0 = 0) :
    conv (· * ·) (atom u) a (n+1) = u * a n := by
  cases n with
  | zero => simp [conv,hz]
  | succ n =>
    simp only [conv,Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp [atom]

variable {t : ℕ → ℝ} {n : ℕ}

def Space (t : ℕ → ℝ) (F a : ℕ → Density) (n : ℕ) :=
  Term spatial t (fun i => (F i).val) (fun x k => (a k).val x) n

lemma Space.control {F a : ℕ → Density} (ha : Space t F a n) :
    ∃ M : Density, ∀ x, Tendsto (fun i => (vecRem (t i) (F i) a n).val x) atTop (𝓝 ((a n).val x)) ∧
      ∀ i, |(vecRem (t i) (F i) a n).val x| ≤ M.val x := by
  obtain ⟨M,hM,h⟩ := ha
  refine ⟨⟨M,hM⟩,fun x => ?_⟩
  have he i : (vecRem (t i) (F i) a n).val x =
      rem (t i) ((F i).val x) (fun k => (a k).val x) n := rem_map (ev x) _ _ _ _
  simp_rw [he]
  exact (eventually_top.mp h) x

lemma Space.pull {F a : ℕ → Density} (ha : Space t F a n) (x : ℝ) :
    Scalar t (fun i => (F i).val x) (fun k => (a k).val x) n :=
  Scalar.point ha x

end Jets

namespace Jets
open Filters
variable {α : Type*} {D : Bounds α} {t : ℕ → ℝ} {n : ℕ}
variable {F : ℕ → α → ℝ} {a : α → ℕ → ℝ}

lemma neg_tail (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hc : Capped D t (-F)) (hn : 0 < n) (ha : ∀ k, 0 < k → k < n → Term D t F a k) :
    Term D t (fun i x => Real.exp (-F i x) - 1 - -F i x)
      (fun x => tail (· * ·) (-a x)) n := by
  apply term_tail hp ht hc hn
  intro k hk hl
  simpa only [neg_one_mul,neg_one_smul,Pi.neg_apply] using! (ha k hk hl).scale (-1)

lemma term_exp (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hc : Capped D t (-F)) (hn : 0 < n) (ha : ∀ k, 0 < k → k ≤ n → Term D t F a k) :
    Term D t (fun i x => Real.exp (-F i x) - 1)
      (fun x => tail (· * ·) (-a x) - a x) n := by
  have hh := neg_tail hp ht hc hn (fun k hk hl => ha k hk hl.le)
  apply (hh.sub (ha n hn le_rfl)).congr _ (Eventually.of_forall fun _ _ _ _ => rfl) hn
  exact Eventually.of_forall fun _ _ => by ring

variable {G b : ℕ → Density} {M : Density}

lemma term_delay {a : ℝ → ℕ → ℝ} (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hb : ∀ i x, (G i).val x ∈ Set.Icc 0 (t i * M.val x))
    (f : Density) (hn : 0 < n) (ha : ∀ k, 0 < k → k < n →
      Term spatial t (fun i x => Real.exp (-(G i).val x) - 1) a k) :
    Term spatial t (fun i x => t i * f.val x * (Real.exp (-(G i).val x) - 1))
      (fun x => conv (· * ·) (atom (f.val x)) (a x)) n := by
  have hf k (hk : 0 < k) := term_atom (D := spatial) hp (u := f.val) (magnitude f).property hk
  rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h|h
  · subst n
    refine ⟨_,(magnitude f).property,Eventually.of_forall fun x => ?_⟩
    have hs : Tendsto (fun i => (G i).val x) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using ht.mul_const (M.val x))
        (fun i => (hb i x).1) (fun i => (hb i x).2)
    simp only [rem_one,conv,Nat.sub_self,Finset.range_zero,Finset.sum_empty,
      mul_assoc,mul_div_cancel_left₀ _ (hp _).ne']
    constructor
    · simpa using ((hs.neg.rexp.sub_const 1).const_mul (f.val x))
    intro i
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [abs_le]
    exact ⟨by linarith [Real.exp_pos (-(G i).val x)],
      by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb i x).1)]⟩
  cases n with
  | zero => omega
  | succ n =>
    exact (hf n (by omega)).product (by omega) (fun j hj _ => .inr (hf _ hj))
      fun j hj hl => ha j hj (by omega)

lemma term_source (hp : ∀ i, 0 < t i) (ht : Tendsto t atTop (𝓝 0))
    (hb : ∀ i x, (G i).val x ∈ Set.Icc 0 (t i * M.val x))
    (f : Density) (hz : b 0 = 0) (hn : 0 < n) (ha : ∀ k, 0 < k → k < n → Space t G b k) :
    Term spatial t (fun i x => t i*f.val x * Real.exp (-(G i).val x) - Ray.remainder ((G i).val x))
      (fun x k => (source f b k).val x) n := by
  let F i := (G i).val
  let a x k := (b k).val x
  have hc : Capped spatial t (-F) := by
    refine ⟨0,_,M.property,Eventually.of_forall fun x i => ?_⟩
    change |-(G i).val x| ≤ _ ∧ -(G i).val x ≤ 0
    rw [abs_neg,abs_of_nonneg (hb i x).1]
    exact ⟨(hb i x).2,neg_nonpos.mpr (hb i x).1⟩
  have h1 := term_atom (D := spatial) hp (u := f.val) (magnitude f).property hn
  have h2 := term_delay hp ht hb f hn (a := fun x => tail (· * ·) (-a x) - a x)
    (fun k hk hl => term_exp hp ht hc hk (fun j hj hj' => ha j hj (by omega)))
  have h3 := neg_tail hp ht hc hn (a := a) ha
  apply ((h1.add h2).sub h3).congr _ _ hn
  · refine Eventually.of_forall fun x i => ?_
    unfold Ray.remainder F
    ring
  refine Eventually.of_forall fun x k hk _ => ?_
  cases k with
  | zero => omega
  | succ k =>
    have h0 : (tail (· * ·) (-a x) - a x) 0 = 0 := by simp [tail_zero,a,hz]
    rw [Pi.sub_apply,Pi.add_apply,conv_atom _ _ _ h0,source]
    change _ = (if k = 0 then f else 0 : Density).val x +
      f.val x * ((tail times (-b) k).val x - (b k).val x) - (tail times (-b) (k+1)).val x
    rw [tail_eval,tail_eval,Pi.sub_apply]
    by_cases he : k = 0
    · subst k; rfl
    rw [atom,ite_eq_right (by omega),ite_eq_right he]; rfl

end Jets

namespace Jets
open Filters
variable {t F a : ℕ → ℝ} {n : ℕ}

lemma Scalar.weight {α : Type*} {D : Bounds α} {u : α → ℝ}
    (ha : Scalar t F a n) (hu : D.valid n (fun x => |u x|)) :
    Term D t (fun i x => F i * u x) (fun x k => a k * u x) n := by
  obtain ⟨M,_,h⟩ := ha
  have hh := (eventually_top.mp h) ()
  refine ⟨_,D.scale (M ()) hu,Eventually.of_forall fun x => ?_⟩
  have he i : rem (t i) (F i*u x) (fun k => a k*u x) n = rem (t i) (F i) a n * u x := by
    rw [mul_comm,show (fun k => a k*u x) = u x • a by funext k; exact mul_comm _ _,rem_mul,mul_comm]
  simp_rw [he]
  refine ⟨hh.1.mul_const _,fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hh.2 i) (abs_nonneg _)

lemma Scalar.density (ha : Scalar t F a n) (u : Density) :
    Space t (fun i => F i • u) (fun k => a k • u) n :=
  ha.weight (D := spatial) (u := u.val) (magnitude u).property

variable {G b : ℕ → Density}

lemma Space.add {H c : ℕ → Density} (ha : Space t G b n) (hb : Space t H c n) :
    Space t (fun i => G i + H i) (fun k => b k + c k) n := Term.add ha hb

lemma Space.convolution (ha : Space t G b n) (u : Density) :
    Space t (fun i => u * G i) (fun k => u * b k) n := by
  obtain ⟨M,hm⟩ := ha.control
  let V i := vecRem (t i) (G i) b n
  refine ⟨_,(magnitude u * M).property,Eventually.of_forall fun x => ?_⟩
  let L : Density →ₗ[ℝ] ℝ :=
    { toFun := fun g => (u*g).val x
      map_add' := fun g k => by rw [mul_add]; rfl
      map_smul' := fun c g => by rw [mul_smul_comm]; rfl }
  have he i : rem (t i) ((u * G i).val x) (fun k => (u * b k).val x) n =
      (u * V i).val x := (rem_map L _ _ _ _).symm
  simp_rw [he]
  have hi : Integrable (fun y => |u.val y| * M.val (x-y)) volume :=
    Density.existsAt (magnitude u) M x
  have hb i y : |u.val y * (V i).val (x-y)| ≤ |u.val y| * M.val (x-y) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hm _).2 i) (abs_nonneg _)
  constructor
  · simp only [Density.mul_apply]
    refine tendsto_integral_of_dominated_convergence _ (fun i => ?_) hi
      (fun i => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hb i y)
      (ae_of_all _ fun y => (hm _).1.const_mul _)
    exact (show Integrable (fun y => u.val y * (V i).val (x-y)) volume from
      Density.existsAt _ _ _).aestronglyMeasurable
  intro i
  rw [Density.mul_apply]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hi (ae_of_all _ (hb i)))

end Jets

namespace Jets
open Filters Atoms

structure Pulse {h R : ℝ → ℝ} (r : Resolvent h R)
    (s e u v : ℝ) (f : Density) (t : ℕ → ℝ) where
  step_pos : ∀ i, 0 < t i
  step_le : ∀ i, t i ≤ 1
  small : Tendsto t atTop (𝓝 0)
  delay : 0 ≤ s
  jump : 0 < e
  first : 0 ≤ u
  second : 0 ≤ v
  fnn : ∀ x, 0 ≤ f.val x
  w : ∀ i, Solution h (fun x => 1-t i*f.val x) s e (t i*u) (t i*v)

namespace Pulse
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e u v : ℝ} {f : Density} {t : ℕ → ℝ}
variable (p : Pulse r s e u v f t)

def envelope (r : Resolvent h R) (s u v : ℝ) (f : Density) :=
  points (echo r) s u v + star (echo r) * f

abbrev force (i : ℕ) := Ray.force r.curve (p.w i)
abbrev residual (i : ℕ) := Ray.residual r.curve (p.w i)

lemma mass_limits (i : ℕ) : (p.w i).a ≤ t i*u ∧ (p.w i).b ≤ t i*v :=
  ⟨(Ray.force_early _ r.curve).trans_le (Ray.mass_bound p.jump
      (mul_nonneg (p.step_pos i).le p.first) (Ray.force_nn _ r.curve _)),
   (Ray.force_late _ r.curve p.delay).trans_le (Ray.mass_bound p.jump
      (mul_nonneg (p.step_pos i).le p.second) (Ray.force_nn _ r.curve _))⟩

lemma residual_eq (i : ℕ) (x : ℝ) :
    (p.residual i).val x =
      t i*f.val x * Real.exp (-(p.force i).val x) - Ray.remainder ((p.force i).val x) := by
  rw [residual,Ray.residual_val,sub_sub_cancel]

lemma residual_le (i : ℕ) (x : ℝ) : (p.residual i).val x ≤ t i*f.val x := by
  rw [p.residual_eq]
  have hx := Ray.force_nn (p.w i) r.curve x
  exact (sub_le_self _ (Ray.rem_bound hx).1).trans
    (mul_le_of_le_one_right (mul_nonneg (p.step_pos i).le (p.fnn x))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)))

lemma force_bound (i : ℕ) (x : ℝ) :
    (p.force i).val x ∈ Set.Icc 0 (t i * (envelope r s u v f).val x) := by
  refine ⟨Ray.force_nn _ r.curve _,?_⟩
  rw [force,Ray.resolved r]
  change field R s (p.w i).a (p.w i).b x + (star (echo r) * p.residual i).val x ≤
    t i * (field R s u v x + (star (echo r)*f).val x)
  rw [mul_add,← Ray.field_scale]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (p.mass_limits i).1 (r.nn _))
    (mul_le_mul_of_nonneg_right (p.mass_limits i).2 (r.nn _))) ?_
  rw [← show (star (echo r) * (t i • f)).val x = t i * (star (echo r)*f).val x by
    rw [mul_smul_comm]; rfl]
  rw [Density.mul_apply,Density.mul_apply]
  apply integral_mono (Density.existsAt _ _ _) (Density.existsAt _ _ _)
  exact fun y => mul_le_mul_of_nonneg_left (p.residual_le i (x-y)) (r.nn _)

lemma solution_zero (r : Resolvent h R) (s e u v : ℝ) (f : Density) :
    (solution r s e u v f).field 0 = 0 := by
  rw [← (recursion r s e u v f 0).2.2]
  simp [step,mass,atom,tail_zero,source,points]

structure Fits (n : ℕ) : Prop where
  early : Scalar t (fun i => (p.w i).a) (solution r s e u v f).early n
  late : Scalar t (fun i => (p.w i).b) (solution r s e u v f).late n
  residual : Space t p.residual (source f (solution r s e u v f).field) n
  field : Space t p.force (solution r s e u v f).field n

lemma fits (n : ℕ) (hn : 0 < n) : p.Fits n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let a := solution r s e u v f
    have eq := recursion r s e u v f
    have ha : Scalar t (fun i => (p.w i).a) a.early n := by
      have hh := term_mass p.jump p.first p.step_pos p.small p.step_le
        (fun i => p.force_bound i 0) (fun i => Ray.force_early (p.w i) r.curve) hn
        (fun k hk hl => (ih k hl hk).early) (fun k hk hl => (ih k hl hk).field.pull 0)
      exact Term.congr hh (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun _ k _ _ => (eq k).1) hn
    have hb : Scalar t (fun i => (p.w i).b) a.late n := by
      have hh := term_mass p.jump p.second p.step_pos p.small p.step_le
        (fun i => p.force_bound i s) (fun i => Ray.force_late (p.w i) r.curve p.delay) hn
        (fun k hk hl => (ih k hl hk).late) (fun k hk hl => (ih k hl hk).field.pull s)
      exact Term.congr hh (Eventually.of_forall fun _ _ => rfl)
        (Eventually.of_forall fun _ k _ _ => (eq k).2.1) hn
    have hc : Space t p.residual (source f a.field) n := by
      have hh := term_source p.step_pos p.small p.force_bound f (solution_zero r s e u v f)
        hn (fun k hk hl => (ih k hl hk).field)
      exact hh.congr (Eventually.of_forall fun x i => (p.residual_eq i x).symm)
        (Eventually.of_forall fun _ _ _ _ => rfl) hn
    refine ⟨ha,hb,hc,?_⟩
    have hd := ((ha.density (pin (echo r) 0)).add (hb.density (pin (echo r) s))).add
      (hc.convolution (star (echo r)))
    apply Term.congr hd _ _ hn
    · exact Eventually.of_forall fun x i => congrArg (fun d : Density => d.val x)
        (Ray.resolved r (p.w i)).symm
    refine Eventually.of_forall fun x k _ _ => ?_
    obtain ⟨he,hl,hh⟩ := eq k
    simp only [step] at he hl hh
    rw [he,hl] at hh
    exact congrArg (fun d : Density => d.val x) hh

end Pulse
end Jets

namespace Jets
open Filters
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e b : ℝ}
variable {t : ℕ → ℝ} {n : ℕ} {G a : ℕ → Density}

lemma grade_le (hn : 0 < n) : (256:ENNReal)/n ≤ 256 := by
  rw [ENNReal.div_le_iff (by positivity) (by simp)]
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)

lemma grade_ge (hn : n ≤ 256) : (1:ENNReal) ≤ 256/n := by
  rw [ENNReal.le_div_iff_mul_le (.inr (by norm_num)) (.inr (by simp)),one_mul]
  exact_mod_cast hn

variable [IsProbabilityMeasure P]

lemma Space.pair (ha : Space t G a n) (d : Model P B r e b) (hn : 0 < n) :
    Term (random P) t (fun i => pairOp (intensity r B) (G i))
      (fun ω k => pairOp (intensity r B) (a k) ω) n := by
  let X := intensity r B
  obtain ⟨M,hm⟩ := ha.control
  let V i := vecRem (t i) (G i) a n
  have hi (f : Density) : ∀ᵐ ω ∂P, Integrable (fun x => X ω x * f.val x) volume := by
    unfold X
    rw [intensity_eq]
    exact (action_dual d.bg.1 (S r) f).mono fun _ h => h.1
  have hv (i : ℕ) := (pairOp_ae d.bg.1 r (V i)).and (hi (V i))
  refine ⟨pairOp X M,(pairOp_lp d.bg.1 d.moment r M).mono_exponent (grade_le hn),?_⟩
  filter_upwards [hi M,pairOp_ae d.bg.1 r M,pairOp_ae d.bg.1 r (a n),ae_all_iff.mpr hv]
    with ω hM hM' ha' hV
  have he i : rem (t i) (pairOp X (G i) ω) (fun k => pairOp X (a k) ω) n =
      ∫ x, X ω x * (V i).val x := by
    let L := (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ).comp (pairOp X)
    exact (rem_map L (t i) (G i) a n).symm.trans (hV i).1
  change Tendsto (fun i => rem (t i) (pairOp X (G i) ω) (fun k => pairOp X (a k) ω) n)
    _ (𝓝 (pairOp X (a n) ω)) ∧ ∀ i, |rem (t i) (pairOp X (G i) ω)
      (fun k => pairOp X (a k) ω) n| ≤ pairOp X M ω
  simp_rw [he]
  have hb i x : |X ω x * (V i).val x| ≤ X ω x * M.val x := by
    have hx : 0 ≤ X ω x := intensity_nn d.bg.1 r _ _
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left ((hm x).2 i) hx
  constructor
  · unfold X
    rw [ha',pairing]
    exact tendsto_integral_of_dominated_convergence _ (fun i => (hV i).2.aestronglyMeasurable)
      hM (fun i => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb i x)
      (ae_of_all _ fun x => (hm x).1.const_mul _)
  intro i
  exact abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) hM (ae_of_all _ (hb i))).trans_eq hM'.symm)

end Jets

namespace Jets
variable {t : ℕ → ℝ} {n : ℕ} {F a : ℕ → Ω → ℝ}

lemma rem_integral (x : ℝ) {f : Ω → ℝ} (hf : Integrable f P)
    (ha : ∀ k, 0 < k → k < n → Integrable (a k) P) :
    Integrable (fun ω => rem x (f ω) (fun k => a k ω) n) P ∧
    (∫ ω, rem x (f ω) (fun k => a k ω) n ∂P) =
      rem x (∫ ω, f ω ∂P) (fun k => ∫ ω, a k ω ∂P) n := by
  induction n with
  | zero => exact ⟨hf,rfl⟩
  | succ n ih =>
    obtain ⟨hi,he⟩ := ih (fun k hk hl => ha k hk (by omega))
    by_cases hn : n = 0
    · subst n
      simp only [rem,ite_true,sub_zero,integral_div]
      exact ⟨hf.div_const _,trivial⟩
    have h := ha n (by omega) (by omega)
    simp only [rem_succ _ _ _ (Nat.pos_of_ne_zero hn),integral_div,integral_sub hi h,he]
    exact ⟨(hi.sub h).div_const _,trivial⟩

lemma Term.integrate [IsProbabilityMeasure P] (h : Term (random P) t F (fun ω k => a k ω) n)
    (hf : ∀ i, Integrable (F i) P)
    (ha : ∀ k, 0 < k → k < n → Integrable (a k) P) (hn : n ≤ 256) :
    Tendsto (fun i => rem (t i) (∫ ω, F i ω ∂P) (fun k => ∫ ω, a k ω ∂P) n)
      atTop (𝓝 (∫ ω, a n ω ∂P)) := by
  have he i := rem_integral (t i) (hf i) ha
  obtain ⟨M,hm,hM⟩ := h
  have hi : Integrable M P := MemLp.integrable (grade_ge hn) hm
  simp_rw [← fun i => (he i).2]
  exact tendsto_integral_of_dominated_convergence _ (fun i => (he i).1.aestronglyMeasurable)
    hi (fun i => hM.mono fun ω hω => by rw [Real.norm_eq_abs]; exact hω.2 i)
    (hM.mono fun _ hω => hω.1)

end Jets

namespace Jets.Pulse
open Filters Atoms

variable {R : ℝ → ℝ} {r : Resolvent h R} {s e u v b : ℝ} {f : Density} {t : ℕ → ℝ}
variable (p : Pulse r s e u v f t)

def cost (B : Ω → ℝ → ℝ) (i : ℕ) (ω : Ω) :=
  B ω 0 * (p.w i).a + B ω s * (p.w i).b + pairing B (p.w i).v ω

lemma cost_nn (d : IsStationaryBackground P B) (i : ℕ) (ω : Ω) : 0 ≤ p.cost B i ω :=
  add_nonneg (add_nonneg (mul_nonneg (d.2.1 _ _) (p.w i).first)
    (mul_nonneg (d.2.1 _ _) (p.w i).second)) ((p.w i).resp.source.pair_nn d ω)

lemma cost_meas (d : IsStationaryBackground P B) (i : ℕ) : Measurable (p.cost B i) :=
  (((rate_meas d 0).mul measurable_const).add ((rate_meas d s).mul
    measurable_const)).add (pair_meas d (p.w i).resp.box.meas)

variable [IsProbabilityMeasure P]

lemma cost_term (d : Model P B r e b) (hs : RateTime P B s) {n : ℕ} (hn : 0 < n) :
    Term (random P) t (p.cost B)
      (fun ω k => exponent (intensity r B) s f (solution r s e u v f) k ω) n := by
  have H := p.fits n hn
  have h1 := H.early.weight (D := random P) (u := fun ω => intensity r B ω 0)
    ((d.lp256 d.start).abs.mono_exponent (grade_le hn))
  have h2 := H.late.weight (D := random P) (u := fun ω => intensity r B ω s)
    ((d.lp256 hs).abs.mono_exponent (grade_le hn))
  apply ((h1.add h2).add (H.residual.pair d hn)).congr _ (Eventually.of_forall fun _ _ _ _ => rfl) hn
  apply ae_all_iff.mpr
  intro i
  filter_upwards [Ray.exponent d.bg.1 r (p.w i),pairOp_ae d.bg.1 r (p.residual i)] with ω he hp
  dsimp only [cost]
  rw [hp,he,mul_comm (intensity r B ω 0),mul_comm (intensity r B ω s)]

lemma cost_cap (d : Model P B r e b) (hs : RateTime P B s) :
    Capped (random P) t (-p.cost B) := by
  obtain ⟨M,hm,h⟩ := p.cost_term d hs one_pos
  refine ⟨0,M,hm,?_⟩
  filter_upwards [h] with ω hω i
  have hi := hω.2 i
  rw [rem_one,abs_div,abs_of_pos (p.step_pos i),div_le_iff₀ (p.step_pos i),mul_comm] at hi
  simp only [Pi.neg_apply,abs_neg]
  exact ⟨hi,neg_nonpos.mpr (p.cost_nn d.bg.1 _ _)⟩

end Jets.Pulse

namespace Jets.Pulse
open Filters Atoms
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e u v b : ℝ} {f : Density} {t : ℕ → ℝ}
variable (p : Pulse r s e u v f t) [IsProbabilityMeasure P]

lemma cost_limit (d : Model P B r e b) (hs : RateTime P B s) {n : ℕ}
    (hn : 0 < n) (hk : n ≤ 256) :
    Tendsto (fun i => rem (t i) ((p.w i).value P B - 1) (coeff P B r s e u v f) n)
      atTop (𝓝 (coeff P B r s e u v f n)) := by
  let Z := exponent (intensity r B) s f (solution r s e u v f)
  let F i ω := Real.exp (-p.cost B i ω)
  have hF i : Integrable (F i) P := by
    refine (integrable_const (1 : ℝ)).mono' ((p.cost_meas d.bg.1 i).neg.exp.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (p.cost_nn d.bg.1 _ _))
  have he i : (p.w i).value P B - 1 = ∫ ω, F i ω - 1 ∂P := by
    rw [integral_sub (hF i) (integrable_const _)]
    simp [Solution.value,F,cost]
  have hh := term_exp p.step_pos p.small (p.cost_cap d hs) hn
    (a := fun ω k => Z k ω) (fun _ hl _ => p.cost_term d hs hl)
  have ha : Term (random P) t (fun i ω => F i ω - 1) (fun ω k => transform Z k ω) n := by
    refine hh.congr (Eventually.of_forall fun _ _ => rfl) ?_ hn
    refine Eventually.of_forall fun ω k _ _ => ?_
    have h := tail_map (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ) (T := (· * ·))
      (fun _ _ => rfl) (-Z) k
    exact congrArg (fun x => x - Z k ω) h.symm
  simp_rw [he]
  exact Term.integrate (a := transform Z) ha (fun i => (hF i).sub (integrable_const _))
    (fun j _ hj => transform_integrable (exponent_lp d hs _ _) (by omega)) hk

end Jets.Pulse

namespace Jets
open Filters Atoms

lemma ray_steps (f : Density) (hf : ∀ x, 0 ≤ f.val x) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ (∀ i, t i ≤ 1) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ i, Inside.Base (fun x => 1 - t i * f.val x) := by
  obtain ⟨K,hK⟩ := Density.bounded f
  have ht : Tendsto Signed.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun i => Signed.width i * K) atTop (𝓝 0) := by
    simpa using ht.mul_const K
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((ht.eventually (gt_mem_nhds zero_lt_one)).and (hm.eventually (gt_mem_nhds zero_lt_one)))
  let t i := Signed.width (i+N)
  have hp i : 0 < t i := by unfold t Signed.width; positivity
  have hl i := hN (i+N) (Nat.le_add_left _ _)
  refine ⟨t,hp,fun i => (hl i).1.le,ht.comp (tendsto_add_atTop_nat _),fun i =>
    ⟨⟨measurable_const.sub (measurable_const.mul (Density.meas f)),?_,?_⟩,?_⟩⟩
  · intro x
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK x))
      (hp i).le).trans (hl i).2.le)
  · exact fun x => sub_le_self _ (mul_nonneg (hp i).le (hf x))
  · unfold complTest; simp only [sub_sub_cancel]; exact (Density.int f).const_mul (t i)

variable {R Q : ℝ → ℝ} {s e e' b b' : ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

theorem equal_on_rays (d : Model P B r e b) (d' : Model P' B' q e' b')
    (hlaw : SameTiming P B h P' B' g) (hs : RateTime P B s) (hs' : RateTime P' B' s)
    (hpos : 0 < s) : EqualOnRays P B P' B' r q s e e' := by
  intro u v f hu hv hf n hn hk
  obtain ⟨t,hp,hle,ht,hz⟩ := ray_steps f hf
  choose w w' he using fun i => two_atom_identity d.bg.1 d'.bg.1 r.curve q.curve hlaw
    d.start hs d'.start hs' d.height d'.height d.initial d'.initial (hz i) hpos
    (mul_nonneg (hp i).le hu) (mul_nonneg (hp i).le hv)
  let p : Pulse r s e u v f t := ⟨hp,hle,ht,hpos.le,d.height,hu,hv,hf,w⟩
  let p' : Pulse q s e' u v f t := ⟨hp,hle,ht,hpos.le,d'.height,hu,hv,hf,w'⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply tendsto_nhds_unique _ (p'.cost_limit d' hs' hn hk)
    refine (p.cost_limit d hs hn hk).congr (fun i => ?_)
    dsimp only [p,p']
    rw [he]
    exact rem_congr _ _ fun j hj hl => ih j hl hj (by omega)

theorem equal (d : Model P B r e b) (d' : Model P' B' q e' b')
    (hlaw : SameTiming P B h P' B' g) (hs : RateTime P B s) (hs' : RateTime P' B' s)
    (hpos : 0 < s) : Equal P B P' B' r q s e e' :=
  signed d d' hs hs' (equal_on_rays d d' hlaw hs hs' hpos)

end Jets

namespace Filters.Match
variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t : ℕ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma equal_coefficients (d : Match P B P' B' r q p e b t) (n : ℕ) :
    Jets.Equal P B P' B' r q (t n) e (p*e) :=
  Jets.equal d.larger d.smaller d.law (d.ends n).1.1 (d.ends n).2.1 (d.delays n)

end Filters.Match

namespace Formal
open PowerSeries

def logStep (k : ℝ) : PowerSeries ℝ := mk fun n => (-k)^(n-1) / (n:ℝ)

lemma log_zero (k : ℝ) : constantCoeff (logStep k) = 0 := by
  simp [← coeff_zero_eq_constantCoeff_apply, logStep]

lemma log_coeff (k : ℝ) (n : ℕ) : coeff n (logStep k) = (-k)^(n-1) / (n:ℝ) :=
  coeff_mk _ _

lemma der_log (k : ℝ) : derivative (logStep k) * (1 + C k * X) = 1 := by
  have h n : coeff n (derivative (logStep k)) = (-k)^n := by
    rw [coeff_derivative,log_coeff,Nat.add_sub_cancel,Nat.cast_succ,div_mul_cancel₀ _ (by positivity)]
  rw [mul_add,mul_one,← mul_assoc]
  ext n
  cases n with
  | zero => rw [map_add,h,coeff_one,coeff_zero_eq_constantCoeff_apply]; simp
  | succ n => rw [map_add,coeff_succ_mul_X,coeff_mul_C,h,h,pow_succ,coeff_one,ite_eq_right (by omega)]; ring

lemma pow_rec (k : ℝ) (j n : ℕ) :
    coeff (n+1) (logStep k ^ j) * ((n:ℝ)+1) + (n:ℝ) * k * coeff n (logStep k ^ j) =
      (j:ℝ) * coeff n (logStep k ^ (j-1)) := by
  have he : derivative (logStep k ^ j) * (1 + C k * X) = (j : PowerSeries ℝ) * logStep k ^ (j-1) := by
    rw [derivative_pow,mul_assoc,der_log,mul_one]
  rw [mul_add,mul_one,← mul_assoc] at he
  have hh := congrArg (coeff n) he
  rw [map_add,coeff_derivative,coeff_natCast_mul] at hh
  cases n with
  | zero =>
    have hz (f : PowerSeries ℝ) : coeff 0 (f*X) = 0 := by simp [coeff_zero_eq_constantCoeff_apply]
    rw [hz,add_zero] at hh
    simpa using hh
  | succ n =>
    rw [coeff_succ_mul_X,coeff_mul_C,coeff_derivative] at hh
    push_cast at *
    linarith only [hh]

lemma mul_conv {F G : PowerSeries ℝ} (hF : constantCoeff F = 0) (hG : constantCoeff G = 0)
    (n : ℕ) :
    coeff n (F*G) = Jets.conv (· * ·) (fun i => coeff i F) (fun i => coeff i G) n := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i F * coeff j G),Finset.sum_range_succ']
  rw [coeff_zero_eq_constantCoeff_apply,hF,zero_mul,add_zero]
  cases n with
  | zero => simp [Jets.conv]
  | succ n =>
    rw [Finset.sum_range_succ]
    simp [Jets.conv,coeff_zero_eq_constantCoeff_apply,hG]

lemma pow_coeff {F : PowerSeries ℝ} (hF : constantCoeff F = 0) (j n : ℕ) :
    coeff n (F^(j+1)) =
      Jets.positivePower (· * ·) (fun i => coeff i F) j n := by
  induction j generalizing n with
  | zero => simp [Jets.positivePower]
  | succ j ih =>
    rw [pow_succ',mul_conv hF (by simp [hF])]
    simp only [Jets.positivePower,ih]

lemma pow_low {F : PowerSeries ℝ} (hF : constantCoeff F = 0) {j n : ℕ} (hj : n < j) :
    coeff n (F ^ j) = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with h|h
    · subst n
      simp [coeff_zero_eq_constantCoeff_apply,hF]
    rw [pow_coeff hF]
    exact Jets.power_low _ h (by omega)

end Formal

namespace Formal
open PowerSeries Certificate

def weight (k : ℝ) (n j : ℕ) : ℝ :=
  ((-1:ℝ)^j / j.factorial) * coeff n (logStep k ^ j)

lemma weight_succ (k : ℝ) (n j : ℕ) :
    (n+1:ℝ) * weight k (n+1) (j+1) =
    -weight k n j - n*k*weight k n (j+1) := by
  have h := pow_rec k (j+1) n
  rw [Nat.add_sub_cancel,Nat.cast_succ] at h
  unfold weight
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ (-1:ℝ)]
  field_simp
  linear_combination -h

lemma weight_zero (k : ℝ) (n : ℕ) :
    (n+1:ℝ) * weight k (n+1) 0 = -(n*k*weight k n 0) := by
  unfold weight
  simp [coeff_one]
  exact fun h => .inl h

def poly (k : ℝ) (v : ℕ → ℝ) (n a : ℕ) :=
  ∑ j ∈ Finset.range (n+1), weight k n j * v (a+j)

lemma poly_succ (k : ℝ) (v : ℕ → ℝ) (n a : ℕ) :
    (n+1:ℝ) * poly k v (n+1) a = -poly k v n (a+1) - n*k*poly k v n a := by
  have hz : weight k n (n+1) = 0 := by
    unfold weight
    rw [pow_low (log_zero _) (by omega),mul_zero]
  have he : (∑ j ∈ Finset.range (n+2), weight k n j * v (a+j)) = poly k v n a := by
    rw [Finset.sum_range_succ,hz,zero_mul,add_zero]; rfl
  rw [← he,poly,poly,Finset.sum_range_succ',Finset.sum_range_succ'
    (f := fun j => weight k n j * v (a+j)) (n := n+1)]
  rw [mul_add,← mul_assoc _ (weight _ _ 0),weight_zero]
  rw [mul_add (n*k),Finset.mul_sum,Finset.mul_sum]
  have hw j : ((n:ℝ)+1)*(weight k (n+1) (j+1)*v (a+(j+1))) =
      -(weight k n j*v (a+1+j)) - n*k*(weight k n (j+1)*v (a+(j+1))) := by
    rw [← mul_assoc,weight_succ,show a+(j+1)=a+1+j by omega]
    ring
  simp_rw [hw, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

lemma falling_eq (k : ℝ) (v : ℕ → ℝ) (n a : ℕ) :
    falling k v n a = n.factorial * poly k v n a := by
  induction n generalizing a with
  | zero => simp [falling,poly,weight]
  | succ n ih =>
    rw [falling,ih,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
      mul_comm ((n:ℝ)+1),mul_assoc (n.factorial:ℝ),poly_succ]
    ring

end Formal

namespace Formal
open PowerSeries Certificate

def w (k : ℝ) (n : ℕ) := coeff n (logStep k)

lemma w_zero (k : ℝ) : w k 0 = 0 := by simp [w,log_coeff]
lemma w_one (k : ℝ) : w k 1 = 1 := by simp [w,log_coeff]

lemma w_factorial (k : ℝ) {n : ℕ} (hn : 0 < n) :
    n.factorial * w k n = k^(n-1) * linearLog n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [w,log_coeff,Nat.factorial_succ,linearLog,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_succ,
      neg_pow]
    field_simp

lemma poly_split (k : ℝ) (v : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    poly k v n 0 = -w k n * v 1 +
      ∑ j ∈ Finset.range (n-1), weight k n (j+2) * v (j+2) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [poly,Finset.sum_range_succ',Finset.sum_range_succ']
    have h0 : weight k (n+1) 0 = 0 := by simp [weight,coeff_one]
    have h1 : weight k (n+1) 1 = -w k (n+1) := by simp [weight,w]
    simp only [h0,h1,zero_mul,add_zero,Nat.zero_add,Nat.add_sub_cancel]
    exact add_comm _ _

lemma tail_scaled (k x : ℝ) {n : ℕ} (hn : 0 < n) :
    Jets.tail (· * ·) (fun j => -x * w k j) n + -x * w k n =
    poly k (fun j => x^j) n 0 := by
  rw [poly_split k _ hn,add_comm]
  congr 1
  · ring
  unfold Jets.tail
  refine Finset.sum_congr rfl fun j hj => ?_
  have hs i : coeff i (C (-x) * logStep k) = -x * w k i := coeff_C_mul _ _ _
  simp_rw [← hs]
  rw [← pow_coeff (by simp [log_zero] : constantCoeff (C (-x) * logStep k) = 0),
    mul_pow,← map_pow,coeff_C_mul,weight,smul_eq_mul,neg_pow]
  ring

lemma tail_log (k : ℝ) (n : ℕ) :
    Jets.tail (· * ·) (fun j => k * w k j) n + k * w k n = Jets.atom k n := by
  rcases n with _|_|n
  · simp [Jets.tail_zero,w_zero,Jets.atom]
  · simp [Jets.tail_one,w_one,Jets.atom]
  have he := falling_monomial k (-k) (n+2) 0
  rw [falling_eq,Finset.prod_eq_zero (i := 1) (by simp) (by norm_num),mul_zero] at he
  have hh := tail_scaled k (-k) (show 0 < n+2 by omega)
  rw [neg_neg] at hh
  rw [hh,(mul_eq_zero.mp he).resolve_left (by positivity),Jets.atom,ite_eq_right (by omega)]

end Formal

namespace Jets
open Filters

lemma tail_nil (n : ℕ) : tail (· * ·) (0 : ℕ → ℝ) n = 0 := by
  unfold tail
  apply Finset.sum_eq_zero
  intro j _
  simp [positivePower,conv]

lemma tail_vanish {a : ℕ → ℝ} {n : ℕ} (h : ∀ k < n, a k = 0) :
    tail (· * ·) a n = 0 := (tail_congr _ (g := 0) h).trans (tail_nil n)

variable {R : ℝ → ℝ}

def pureState (r : Resolvent h R) (s k e : ℝ) : State :=
  solution r s (k*e) (-e⁻¹) e⁻¹ 0

def pureSource (r : Resolvent h R) (s k e : ℝ) :=
  source 0 (pureState r s k e).field

variable (r : Resolvent h R) (s k e : ℝ)

lemma pure_source (n : ℕ) (x : ℝ) :
    (pureSource r s k e n).val x =
      -tail (· * ·) (-(pureState r s k e).atPoint x) n := by
  cases n with
  | zero => rw [tail_zero,neg_zero]; rfl
  | succ n =>
    have hz (g : Density) : times 0 g = 0 := by ext y; exact zero_mul _
    unfold pureSource
    rw [source,ite_self,hz,add_zero,zero_sub]
    exact congrArg Neg.neg (tail_eval _ _ _)

lemma pure_field (n : ℕ) (x : ℝ) :
    let w := pureState r s k e
    w.atPoint x n = w.early n * R (0-x) + w.late n * R (s-x) +
      ∫ y, R (y-x) * (pureSource r s k e n).val y := by
  intro w
  obtain ⟨ha,hb,hf⟩ := recursion r s (k*e) (-e⁻¹) e⁻¹ 0 n
  simp only [step] at ha hb hf
  rw [ha,hb] at hf
  have he : w.field n = points (echo r) s (w.early n) (w.late n) +
      star (echo r) * pureSource r s k e n := hf.symm
  rw [State.atPoint,he]
  exact congrArg (fun y => w.early n * R (0-x) + w.late n * R (s-x) + y)
    (adjoint_formula (echo r) (pureSource r s k e n) x)

lemma pure_off (hs : 0 ≤ s) (n : ℕ) (x : ℝ) (hx : s ≤ x) :
    (pureState r s k e).atPoint x n = 0 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have hv : (∫ y, R (y-x) * (pureSource r s k e n).val y) = 0 := by
      apply integral_eq_zero_of_ae
      refine ae_of_all _ fun y => ?_
      dsimp only [Pi.zero_apply]
      rcases le_total y x with h|h
      · rw [r.off _ (sub_nonpos.mpr h),zero_mul]
      rw [pure_source,tail_vanish (fun j hj => by
        rw [Pi.neg_apply,ih j hj _ (hx.trans h),neg_zero]),neg_zero,mul_zero]
    rw [pure_field,r.off _ (sub_nonpos.mpr (hs.trans hx)),r.off _ (sub_nonpos.mpr hx),hv]
    ring

end Jets

namespace Jets
open Filters

variable {R : ℝ → ℝ} {s k e : ℝ} (r : Resolvent h R)

lemma pure_late (hs : 0 ≤ s) (hk : 0 < k) (he : 0 < e) (n : ℕ) :
    (pureState r s k e).late n = Formal.w k n / e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let w := pureState r s k e
    have eq : mass (k*e) e⁻¹ w.late (w.atPoint s) n = w.late n :=
      (recursion r s (k*e) (-e⁻¹) e⁻¹ 0 n).2.1
    have hz (j : ℕ) : w.atPoint s j = 0 := pure_off r s k e hs j s le_rfl
    have ht : tail (· * ·) (fun j => k*e*w.late j + w.atPoint s j) n =
        tail (· * ·) (fun j => k * Formal.w k j) n := by
      apply tail_congr
      intro j hj
      rw [hz,add_zero,show w.late j = _ from ih j hj]
      field_simp
    have ha : atom e⁻¹ n = atom k n / (k*e) := by
      unfold atom
      split <;> field_simp; ring
    change w.late n = _
    rw [← eq,mass,tail_vanish (fun j _ => hz j),ht,ha,
      ← Formal.tail_log k n]
    field_simp
    ring

lemma pure_early (s k e : ℝ) (n : ℕ) :
    let w := pureState r s k e
    w.early n = mass (k*e) (-e⁻¹) w.early (w.atPoint 0) n :=
  (recursion r s (k*e) (-e⁻¹) e⁻¹ 0 n).1.symm

end Jets

namespace Formal
open Certificate

lemma tail_w (k x : ℝ) {n : ℕ} (hn : 0 < n) :
    Jets.tail (· * ·) (fun j => -x * w k j) n =
      ∑ j ∈ Finset.range (n-1), weight k n (j+2) * x^(j+2) := by
  have h := tail_scaled k x hn
  rw [poly_split _ _ hn,pow_one] at h
  linarith

lemma tail_integral {D : Ω → ℝ} (k : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hi : ∀ j, 2 ≤ j → j ≤ n → Integrable (fun ω => D ω ^ j) P) (I b : ℝ) :
    poly k (higherMoments (moments P D I b)) n 0 =
      (∫ ω, Jets.tail (· * ·) (fun j => -D ω * w k j) n ∂P) / b + weight k n 2 * I := by
  have h : 0 < n := by omega
  rw [poly_split _ _ h]
  simp only [tail_w _ _ h,higherMoments,show ¬2 ≤ 1 by decide,ite_false,mul_zero,zero_add,
    show ∀ j : ℕ, 2 ≤ j+2 by omega,ite_true,moments]
  rw [integral_finsetSum _ (fun j hj => (hi (j+2) (by omega)
    (by rw [Finset.mem_range] at hj; omega)).const_mul _)]
  simp only [integral_const_mul,Finset.sum_div,mul_add,Finset.sum_add_distrib,mul_div_assoc]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj'
    rw [ite_eq_right (by omega),mul_zero]
  · intro h0
    rw [Finset.mem_range] at h0
    omega

/-- The negative of the mean correction divided by the common intensity. -/
def correction (k t d I : ℝ) (n : ℕ) :=
  k * t * w k n + k * d * w k (n-1) + weight k n 2 * I

lemma pulse_eq {D : Ω → ℝ} (k t d I b : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (hi : ∀ j, 2 ≤ j → j ≤ n → Integrable (fun ω => D ω ^ j) P) :
    pulse k t d (higherMoments (moments P D I b)) n =
      n.factorial * ((∫ ω, Jets.tail (· * ·) (fun j => -D ω * w k j) n ∂P) / b +
        correction k t d I n) := by
  rw [pulse,falling_eq,tail_integral k hn hi,correction]
  have h1 : (n.factorial : ℝ) * (k*w k n) = k^n * linearLog n := by
    rw [mul_left_comm,w_factorial k (by omega),← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
  have h2 : (n.factorial : ℝ) * (k*w k (n-1)) = n*k^(n-1)*linearLog (n-1) := by
    have hz : (n.factorial : ℝ) = n * ((n-1).factorial : ℝ) := by
      cases n with
      | zero => omega
      | succ n => simp [Nat.factorial_succ]
    rw [hz,mul_assoc,mul_left_comm ((n-1).factorial : ℝ),w_factorial k (by omega),
      ← mul_assoc k,← pow_succ',Nat.sub_add_cancel (by omega),mul_assoc]
  linear_combination -t*h1 - d*h2

end Formal

namespace Jets
open Asymptotics

lemma holder_real {p q r : ENNReal} [p.HolderTriple q r] {X Y : Ω → ℝ}
    (hx : MemLp X p P) (hy : MemLp Y q P) :
    lpNorm (X*Y) r P ≤ lpNorm X p P * lpNorm Y q P := by
  unfold lpNorm
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hx.ne hy.ne)
    (eLpNorm_smul_le_mul_eLpNorm (r := r) hx.aestronglyMeasurable hy.aestronglyMeasurable)

structure Near (P : Measure Ω) (T : ℕ → ℝ) (p : ENNReal)
    (F G : ℕ → Ω → ℝ) : Prop where
  left : ∀ i, MemLp (F i) p P
  right : ∀ i, MemLp (G i) p P
  small : Tendsto (fun i => lpNorm (G i) p P) atTop (𝓝 0)
  bound : (fun i => lpNorm (F i - G i) p P) =O[atTop] T

structure Closer (P : Measure Ω) (T : ℕ → ℝ) (p : ENNReal)
    (F G : ℕ → Ω → ℝ) : Prop extends Near P T p F G where
  error : (fun i => lpNorm (F i - G i) p P) =o[atTop] T

variable {T : ℕ → ℝ} {p q r : ENNReal} {F G H K : ℕ → Ω → ℝ}

lemma Near.other (h : Near P T p F G) (hp : 1 ≤ p) (ht : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun i => lpNorm (F i) p P) atTop (𝓝 0) := by
  have hi := h.small.add (h.bound.trans_tendsto ht)
  rw [add_zero] at hi
  apply squeeze_zero (fun i => lpNorm_nonneg) _ hi
  intro i
  rw [lpNorm_sub_comm]
  exact lpNorm_le_lpNorm_add_lpNorm_sub (h.right i) hp

lemma Near.mul [p.HolderTriple q r] (ha : Near P T p F G) (hb : Near P T q H K)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ht : Tendsto T atTop (𝓝 0)) :
    Closer P T r (fun i => F i * H i) (fun i => G i * K i) := by
  have h1 := ha.bound.mul_isLittleO ((isLittleO_one_iff ℝ).mpr (hb.other hq ht))
  have h2 := ((isLittleO_one_iff ℝ).mpr ha.small).mul_isBigO hb.bound
  simp only [one_mul,mul_one] at h1 h2
  have he : (fun i => lpNorm (F i * H i - G i * K i) r P) =o[atTop] T := by
    apply IsBigO.trans_isLittleO _ (h1.add h2)
    apply isBigO_of_le
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    rw [show F i*H i - G i*K i = (F i-G i)*H i+G i*(H i-K i) by ring]
    have hx := (ha.left i).sub (ha.right i)
    have hy := (hb.left i).sub (hb.right i)
    exact (lpNorm_add_le (hx.mul (hb.left i)) hr).trans
      (add_le_add (holder_real hx (hb.left i)) (holder_real (ha.right i) hy))
  refine ⟨⟨fun i => (ha.left i).mul (hb.left i),fun i => (ha.right i).mul (hb.right i),?_,he.isBigO⟩,he⟩
  have hh := ha.small.mul hb.small
  rw [mul_zero] at hh
  exact squeeze_zero (fun i => lpNorm_nonneg)
    (fun i => holder_real (ha.right i) (hb.right i)) hh

lemma Closer.add (ha : Closer P T p F G) (hb : Closer P T p H K) (hp : 1 ≤ p) :
    Closer P T p (fun i => F i + H i) (fun i => G i + K i) := by
  have he : (fun i => lpNorm (F i + H i - (G i + K i)) p P) =o[atTop] T := by
    apply IsBigO.trans_isLittleO _ (ha.error.add hb.error)
    apply isBigO_of_le
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,Real.norm_eq_abs,add_sub_add_comm]
    exact (lpNorm_add_le ((ha.left i).sub (ha.right i)) hp).trans (le_abs_self _)
  have hh := ha.small.add hb.small
  rw [add_zero] at hh
  exact ⟨⟨fun i => (ha.left i).add (hb.left i),fun i => (ha.right i).add (hb.right i),
    squeeze_zero (fun i => lpNorm_nonneg) (fun i => lpNorm_add_le (ha.right i) hp) hh,
    he.isBigO⟩,he⟩

end Jets

namespace Jets
open Asymptotics
variable {T : ℕ → ℝ} {p : ENNReal} {F G : ℕ → Ω → ℝ}

lemma Near.neg (ha : Near P T p F G) : Near P T p (fun i => -F i) (fun i => -G i) := by
  refine ⟨fun i => (ha.left i).neg,fun i => (ha.right i).neg,?_,?_⟩
  · simpa using ha.small
  simp only [neg_sub_neg,lpNorm_sub_comm (G _) (F _)]
  exact ha.bound

lemma Closer.smul (c : ℝ) (ha : Closer P T p F G) :
    Closer P T p (fun i => c • F i) (fun i => c • G i) := by
  have he := ha.error.const_mul_left (‖c‖₊ : ℝ)
  refine ⟨⟨fun i => (ha.left i).const_mul c,fun i => (ha.right i).const_mul c,?_,?_⟩,?_⟩
  · simpa only [lpNorm_const_smul,mul_zero] using ha.small.const_mul (‖c‖₊ : ℝ)
  · simp only [← smul_sub,lpNorm_const_smul]; exact he.isBigO
  simp only [← smul_sub,lpNorm_const_smul]; exact he

lemma Closer.sum {ι : Type*} {A B : ι → ℕ → Ω → ℝ}
    (s : Finset ι) (hp : 1 ≤ p) (h : ∀ j ∈ s, Closer P T p (A j) (B j)) :
    Closer P T p (fun i => ∑ j ∈ s, A j i) (fun i => ∑ j ∈ s, B j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨⟨fun _ => MemLp.zero,fun _ => MemLp.zero,?_,?_⟩,?_⟩
    · simp
    · simp; exact isBigO_of_le _ (fun _ => by simp)
    simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih (fun l hl => h l (Finset.mem_insert_of_mem hl))) hp

lemma Closer.integral [IsProbabilityMeasure P] (ha : Closer P T p F G) (hp : 1 ≤ p) :
    (fun i => (∫ ω, F i ω ∂P) - ∫ ω, G i ω ∂P) =o[atTop] T := by
  apply IsBigO.trans_isLittleO _ ha.error
  apply isBigO_of_le
  intro i
  have hi := (ha.left i).sub (ha.right i)
  rw [← integral_sub (ha.left i |>.integrable hp) (ha.right i |>.integrable hp)]
  apply (norm_integral_le_integral_norm _).trans
  rw [Real.norm_eq_abs (lpNorm _ _ _),abs_of_nonneg lpNorm_nonneg]
  change (∫ ω, ‖(F i-G i) ω‖ ∂P) ≤ _
  rw [← lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
  exact ENNReal.toReal_mono hi.ne (eLpNorm_le_eLpNorm_of_exponent_le hp)

end Jets

namespace Jets
open Asymptotics

variable {F G : ℕ → ℕ → Ω → ℝ} {T : ℕ → ℝ} {n : ℕ}

lemma near_power (ht : Tendsto T atTop (𝓝 0))
    (ha : ∀ k, Near P T 256 (fun i => F i k) (fun i => G i k))
    (j : ℕ) (hj : j + 2 ≤ 256) (n : ℕ) :
    Closer P T (256/((j:ENNReal)+1+1))
      (fun i => positivePower (· * ·) (F i) (j+1) n)
      (fun i => positivePower (· * ·) (G i) (j+1) n) := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    have hr : 1 ≤ (256:ENNReal)/(j+1+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using grade_ge (show j+1+1 ≤ 256 from hj)
    have hq : 1 ≤ (256:ENNReal)/(j+1) := by
      simpa only [Nat.cast_add,Nat.cast_one] using grade_ge (show j+1 ≤ 256 by omega)
    have hprev l : Near P T (256/((j:ENNReal)+1))
        (fun i => positivePower (· * ·) (F i) j l)
        (fun i => positivePower (· * ·) (G i) j l) := by
      cases j with
      | zero => simpa [positivePower] using ha l
      | succ j =>
        rw [Nat.cast_succ]
        exact (ih j (by omega) (by omega) l).toNear
    have := holder_degree j
    simp only [positivePower,conv]
    exact Closer.sum _ hr (fun l _ => (ha _).mul (hprev _) hq hr ht)

lemma Closer.lower [IsProbabilityMeasure P] {p q : ENNReal} {X Y : ℕ → Ω → ℝ}
    (h : Closer P T p X Y) (hq : q ≤ p) : Closer P T q X Y := by
  have hle {f : Ω → ℝ} (hf : MemLp f p P) : lpNorm f q P ≤ lpNorm f p P :=
    ENNReal.toReal_mono hf.ne (eLpNorm_le_eLpNorm_of_exponent_le hq)
  have he : (fun i => lpNorm (X i-Y i) q P) =o[atTop] T := by
    apply IsBigO.trans_isLittleO _ h.error
    apply isBigO_of_le
    intro i
    simp only [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg]
    exact hle ((h.left i).sub (h.right i))
  exact ⟨⟨fun i => (h.left i).mono_exponent hq,fun i => (h.right i).mono_exponent hq,
    squeeze_zero (fun _ => lpNorm_nonneg) (fun i => hle (h.right i)) h.small,he.isBigO⟩,he⟩

lemma near_tail [IsProbabilityMeasure P] (ht : Tendsto T atTop (𝓝 0))
    (ha : ∀ k, Near P T 256 (fun i => F i k) (fun i => G i k)) (hn : n ≤ 256) :
    Closer P T 1 (fun i => tail (· * ·) (F i) n) (fun i => tail (· * ·) (G i) n) := by
  unfold tail
  apply Closer.sum _ le_rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hh : j+1+1 ≤ 256 := by omega
  exact ((near_power ht ha j hh n).smul _).lower
    (by simpa only [Nat.cast_add,Nat.cast_one] using grade_ge hh)

end Jets

namespace Jets
open Filters Asymptotics

variable {R : ℝ → ℝ} {r : Resolvent h R} {s e b : ℝ} {T t : ℕ → ℝ}
variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
lemma norm256 {X : Ω → ℝ} (hx : MemLp X 256 P) :
    lpNorm X 256 P ^ 256 = ∫ ω, |X ω| ^ 256 ∂P := by
  simpa using lp_power (by decide : 0 < 256) hx.aestronglyMeasurable

lemma pair_norm (d : Model P B r e b) (f : Density) :
    lpNorm (pairOp (intensity r B) f) 256 P ≤
    2 * Density.mass f * lpNorm (fun ω => intensity r B ω 0) 256 P := by
  have hn := Density.mass_nn f
  apply le_of_pow_le_pow_left₀ (by decide : (256:ℕ) ≠ 0) (mul_nonneg (by positivity) lpNorm_nonneg)
  have he := pairOp_ae d.bg.1 r f
  rw [norm_congr he,norm256 ((pairOp_lp d.bg.1 d.moment r f).ae_eq he),mul_pow,
    norm256 (d.lp256 d.start)]
  apply pair_moment (by decide) (intensity_meas d.bg.1 r)
  obtain ⟨M,hM⟩ := intensity_uniform d.bg.1 r (by decide : 0 < 256) d.moment
  filter_upwards [ae_rate_time d.bg.1] with x hx
  simp only [abs_of_nonneg (intensity_nn d.bg.1 r _ _)]
  exact ⟨(hM x hx).1,(hM x hx).2.trans (hM 0 d.start).2.symm⟩

lemma delta_small (d : Model P B r e b) (hs : ∀ i, RateTime P B (t i))
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => lpNorm (delta (intensity r B) (t i)) 256 P) atTop (𝓝 0) := by
  have hl : Tendsto (fun i => lpNorm (delta (intensity r B) (t i)) 256 P ^ 256)
      atTop (𝓝 0) := by
    simp_rw [fun i => norm256 (d.increment_lp (hs i))]
    exact intensity_shift d.bg.1 r (by decide : 0 < 256) d.moment d.start hs ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hl.eventually (gt_mem_nhds (pow_pos hε 256))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lpNorm_nonneg]
  exact lt_of_pow_lt_pow_left₀ 256 hε.le hi

lemma pair_error (d : Model P B r e b) {A : ℕ → ℝ} {f : ℕ → Density}
    (ha : A =O[atTop] T) (hf : (fun i => Density.mass (f i)) =O[atTop] T) :
    (fun i => lpNorm (A i • (fun ω => intensity r B ω 0) +
      pairOp (intensity r B) (f i)) 256 P) =O[atTop] T := by
  let X := fun ω => intensity r B ω 0
  let M := lpNorm X 256 P
  have hA : (fun i => |A i|) =O[atTop] T :=
    (isBigO_of_le _ (fun i => by simp [Real.norm_eq_abs])).trans ha
  apply IsBigO.trans _ ((hA.const_mul_left M).add ((hf.const_mul_left 2).const_mul_left M))
  apply isBigO_of_le
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [mul_comm M,mul_comm M]
  apply (lpNorm_add_le ((d.lp256 d.start).const_mul (A i)) (by norm_num)).trans
  rw [norm_scale]
  exact add_le_add le_rfl (pair_norm d _)

end Jets

namespace Jets
open Filters Asymptotics

variable {R : ℝ → ℝ} {r : Resolvent h R} {s e k b : ℝ} {T t : ℕ → ℝ}

def sumMass (r : Resolvent h R) (s k e : ℝ) (n : ℕ) :=
  (pureState r s k e).early n + (pureState r s k e).late n

def pureMean (r : Resolvent h R) (s k e : ℝ) (n : ℕ) :=
  sumMass r s k e n + ∫ x, (pureSource r s k e n).val x

structure PureData (r : Resolvent h R) (k e : ℝ) (t T d : ℕ → ℝ) : Prop where
  masses : ∀ n, (fun i => sumMass r (t i) k e n) =O[atTop] T
  sources : ∀ n, (fun i => Density.mass (pureSource r (t i) k e n)) =O[atTop] T
  mean : ∀ n, 2 ≤ n → (fun i => pureMean r (t i) k e n +
    Formal.correction k (t i) (d i) (pastSq R (t i) / e^2) n) =o[atTop] T

def Z (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s k e : ℝ) :=
  exponent (intensity r B) s 0 (pureState r s k e)

def leader (X : Ω → ℝ → ℝ) (s k e : ℝ) (n : ℕ) :=
  (Formal.w k n/e) • delta X s

omit [MeasurableSpace Ω] in
lemma pure_diff (B : Ω → ℝ → ℝ) (r : Resolvent h R) (hs : 0 ≤ s) (hk : 0 < k)
    (he : 0 < e) (n : ℕ) :
    Z B r s k e n - leader (intensity r B) s k e n =
    sumMass r s k e n • (fun ω => intensity r B ω 0) +
      pairOp (intensity r B) (pureSource r s k e n) := by
  funext ω
  simp only [Z,exponent,sumMass,leader,delta,pureSource,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,pure_late r hs hk he]
  ring

variable [IsProbabilityMeasure P]

lemma pure_expect (d : Model P B r (k*e) b) (hs : RateTime P B s) (n : ℕ) :
    (∫ ω, Z B r s k e n ω ∂P) = b * pureMean r s k e n := by
  let f := pureSource r s k e n
  let w := pureState r s k e
  let X := intensity r B
  obtain ⟨hi,ha⟩ := d.mean.endpoint 0 d.start
  obtain ⟨hj,hc⟩ := d.mean.endpoint s hs
  obtain ⟨hf,hg⟩ := d.mean.test f
  change (∫ ω, w.early n * X ω 0 + w.late n * X ω s + pairOp X f ω ∂P) = _
  unfold X
  erw [integral_add ((hi.const_mul (w.early n)).add (hj.const_mul (w.late n)))
    (hf.congr (pairOp_ae d.bg.1 r f).symm),integral_add (hi.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_congr_ae (pairOp_ae d.bg.1 r f)]
  rw [ha,hc,hg]
  unfold pureMean sumMass w f
  ring

variable {D : ℕ → ℝ}

lemma pure_near (d : Model P B r (k*e) b) (hs : ∀ i, RateTime P B (t i))
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 < t i) (hk : 0 < k) (he : 0 < e)
    (ha : PureData r k e t T D) (n : ℕ) :
    Near P T 256 (fun i => Z B r (t i) k e n)
      (fun i => leader (intensity r B) (t i) k e n) := by
  refine ⟨fun i => exponent_lp d (hs i) _ _ n,fun i => (d.increment_lp (hs i)).const_mul _,?_,?_⟩
  · simp only [leader,lpNorm_const_smul]
    simpa only [mul_zero] using (delta_small d hs ht).const_mul (‖Formal.w k n / e‖₊ : ℝ)
  simp_rw [fun i => pure_diff B r (hp i).le hk he n]
  exact pair_error d (ha.masses n) (ha.sources n)

end Jets

namespace Jets
open Filters Asymptotics Certificate
variable {R : ℝ → ℝ} {r : Resolvent h R} {s e k b : ℝ} {T t a : ℕ → ℝ}
variable [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
lemma leader_tail (X : Ω → ℝ → ℝ) (s k e : ℝ) (n : ℕ) (ω : Ω) :
    tail (· * ·) (-leader X s k e) n ω =
      tail (· * ·) (fun j => -D X e s ω * Formal.w k j) n := by
  have h := tail_map (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ) (T := (· * ·))
    (fun _ _ => rfl) (-leader X s k e) n
  refine h.trans ?_
  apply tail_congr
  intro j _
  change -(Formal.w k j / e * delta X s ω) = _
  rw [D]; ring

lemma moment_int (d : Model P B r (k*e) b) (hs : RateTime P B s)
    {j : ℕ} (hj : j ≤ 256) :
    Integrable (fun ω => D (intensity r B) e s ω ^ j) P := by
  have hi : MemLp (D (intensity r B) e s) 256 P := by
    unfold D
    simp only [div_eq_mul_inv]
    exact (d.increment_lp hs).mul_const _
  have hh := hi.mono_exponent (p := (j:ENNReal)) (by exact_mod_cast hj)
  exact hh.integrable_norm_pow'.mono' (hi.aestronglyMeasurable.aemeasurable.pow_const j).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_pow _ _).le)

lemma pure_error (d : Model P B r (k*e) b) (hs : ∀ i, RateTime P B (t i))
    (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ i, 0 < t i) (hk : 0 < k) (he : 0 < e)
    (hT : Tendsto T atTop (𝓝 0)) (ha : PureData r k e t T a) {n : ℕ} (hn : 2 ≤ n)
    (hn' : n ≤ 256) :
    (fun i => pulse k (t i) (a i) (higherMoments (profile P (intensity r B) R b e (t i))) n -
      n.factorial / b * coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ 0 n) =o[atTop] T := by
  let X := intensity r B
  let F i := -Z B r (t i) k e
  let G i := -leader X (t i) k e
  have H := near_tail (P := P) (F := F) (G := G) hT
    (fun j => (pure_near d hs ht hp hk he ha j).neg) hn'
  have h1 := (H.integral le_rfl).const_mul_left (-(n.factorial:ℝ)/b)
  have h2 := (ha.mean n hn).const_mul_left (n.factorial:ℝ)
  apply (h1.add h2).congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  have hc : coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ 0 n =
      (∫ ω, tail (· * ·) (F i) n ω ∂P) - b * pureMean r (t i) k e n := by
    rw [← pure_expect d (hs i),Z,← integral_sub ((H.left i).integrable le_rfl)
      ((exponent_lp d (hs i) 0 (pureState r (t i) k e) n).integrable (by norm_num))]
    rfl
  dsimp only
  rw [hc,profile,Formal.pulse_eq _ _ _ _ _ hn
    (fun _ _ hj => moment_int d (hs i) (hj.trans hn'))]
  simp only [G,X,leader_tail]
  have hb := d.mean.pos
  field_simp
  ring

end Jets

namespace Filters.Match

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma pure_of_data (d : Match P B P' B' r q p e b t)
    (ha : Jets.PureData r 1 e t (fun n => total P B P' B' r q b (t n)) (fun n => (1-h (t n)/e)/e))
    (hb : Jets.PureData q p e t (fun n => total P B P' B' r q b (t n)) (fun n => (1-h (t n)/e)/e)) :
    Pure P B P' B' r q p e b t := by
  intro j hj hj'
  have h1 := Jets.pure_error (k := 1) (e := e) (by simpa using d.larger)
    (fun i => (d.ends i).1.1) d.limit d.delays one_pos d.larger.height d.small ha
    (show 2 ≤ j by omega) (by omega)
  have h2 := Jets.pure_error d.smaller (fun i => (d.ends i).2.1) d.limit d.delays
    d.positive d.larger.height d.small hb (show 2 ≤ j by omega) (by omega)
  apply Tendsto.congr _ (h1.sub h2).tendsto_div_nhds_zero
  intro i
  rw [one_mul,d.equal_coefficients i _ _ _ _ (by omega) (by omega),sub_sub_sub_cancel_right]

end Filters.Match

namespace Jets
open Filters Asymptotics

/-- Deterministic small-delay hypotheses for a single resolvent. -/
structure Regime (R : ℝ → ℝ) (k e : ℝ) (t T d : ℕ → ℝ) : Prop where
  factor : 0 < k
  height : 0 < e
  pos : ∀ i, 0 < t i
  le : ∀ i, t i ≤ T i
  small : Tendsto T atTop (𝓝 0)
  initial : Tendsto R (𝓝[>] 0) (𝓝 (k*e))
  offset : d =O[atTop] T
  slope : (fun i => R (t i) - k*e - ((k*e)^2 * t i - k*e^2*d i)) =o[atTop] T
  space : (fun i => changeSq R (t i)) =O[atTop] T
  uniform : ∃ K, ∀ i x, 0 < x → |R (x+t i) - R x| ≤ K * √(T i)

variable {R Q : ℝ → ℝ} {e b p k : ℝ} {t T : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}

lemma make_regime (r : Resolvent h R) (hk : 0 < k) (he : 0 < e)
    (ht : Tendsto h (𝓝[>] 0) (𝓝 (k*e)))
    (hp : ∀ i, 0 < t i) (hl : ∀ i, t i ≤ T i) (hs : Tendsto T atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : a =O[atTop] T) (hf : ∀ i, h (t i) = k*e - k*e^2*a i)
    (hb : 0 < b) (hc : ∀ i, b*changeSq R (t i) ≤ T i)
    (hu : ∃ K, ∀ i x, 0 < x → |R (x+t i) - R x| ≤ K * √(T i)) :
    Regime R k e t T a := by
  have ho : t =O[atTop] T := IsBigO.of_norm_le fun i => by
    rw [Real.norm_eq_abs,abs_of_pos (hp i)]; exact hl i
  have ht' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ho.trans_tendsto hs,Eventually.of_forall hp⟩
  refine ⟨hk,he,hp,hl,hs,r.initial ht,ha,?_,?_,hu⟩
  · have hh := ((r.slope ht).comp ht').sub_const ((k*e)^2)
    rw [sub_self] at hh
    have hh' := ((isLittleO_one_iff ℝ).mpr hh).mul_isBigO ho
    simp only [one_mul,Function.comp_apply] at hh'
    apply hh'.congr' _ (EventuallyEq.rfl)
    refine Eventually.of_forall fun i => ?_
    dsimp only
    rw [hf,sub_mul,div_mul_cancel₀ _ (hp i).ne']
    ring
  apply isBigO_of_le' (c := b⁻¹)
  intro i
  have hi : 0 ≤ changeSq R (t i) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.norm_eq_abs,abs_of_nonneg hi,le_inv_mul_iff₀ hb]
  exact (hc i).trans (le_abs_self _)

end Jets

namespace Filters.Match
open Asymptotics Jets
variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma regimes (d : Match P B P' B' r q p e b t) :
    let T n := total P B P' B' r q b (t n)
    let a n := (1-h (t n)/e)/e
    Regime R 1 e t T a ∧ Regime Q p e t T a := by
  intro T a
  have he := d.larger.height
  have hb := d.larger.mean.pos
  have hl i : t i ≤ T i := le_add_of_nonneg_right
    (add_nonneg (d.larger.energy_nn _) (d.smaller.energy_nn _))
  obtain ⟨K,hK,hc⟩ := d.height_bound
  have ha : a =O[atTop] T := by
    refine IsBigO.trans (IsBigO.of_norm_eventuallyLE ?_)
      ((isBigO_refl T atTop).const_mul_left (K / e^2))
    filter_upwards [hc] with i hi
    rw [Real.norm_eq_abs,show a i = (e-h (t i))/e^2 by unfold a; field_simp,
      abs_div,abs_of_pos (sq_pos_of_pos he),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hi (sq_nonneg _)
  obtain ⟨C,_,hC⟩ := d.moduli
  have hr i : b * changeSq R (t i) ≤ energy P (intensity r B) R b (t i) :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have hq i : b * changeSq Q (t i) ≤ energy P' (intensity q B') Q b (t i) :=
    le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  constructor
  · refine make_regime r one_pos he (by simpa using d.larger.initial) d.delays hl d.small ha
      (fun i => ?_) hb (fun i => ?_) ⟨C,fun i x hx => ?_⟩
    · unfold a; field_simp; ring
    · exact (hr i).trans ((le_add_of_nonneg_right (d.smaller.energy_nn _)).trans
        (le_add_of_nonneg_left (d.delays i).le))
    exact ((le_add_of_nonneg_right (abs_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))).trans (hC i x hx)
  refine make_regime q d.positive he d.smaller.initial d.delays hl d.small ha
    (fun i => ?_) hb (fun i => ?_) ⟨C,fun i x hx => ?_⟩
  · rw [d.factor _ (d.delays i)]
    unfold a; field_simp; ring
  · exact (hq i).trans ((le_add_of_nonneg_left (d.larger.energy_nn _)).trans
      (le_add_of_nonneg_left (d.delays i).le))
  exact ((le_add_of_nonneg_left (abs_nonneg _)).trans
    (le_add_of_nonneg_right (abs_nonneg _))).trans (hC i x hx)

end Filters.Match

namespace Formal
open Certificate

def phi (k : ℝ) := Jets.tail (· * ·) (fun i => -k * w k i)

lemma geometric (k : ℝ) (n : ℕ) :
    falling k (fun j => k^j) n 0 = n.factorial * (-k)^n := by
  rw [falling_monomial,pow_zero,one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    ring

lemma phi_eq (k : ℝ) {n : ℕ} (hn : 0 < n) :
    phi k n = k * w k n + (-k)^n := by
  have hh := geometric k n
  rw [falling_eq,← tail_scaled k k hn] at hh
  have he := mul_left_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0) hh
  unfold phi
  linarith

lemma phi_rec (k : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    phi k n + k * phi k (n-1) = k*w k n + k^2*w k (n-1) := by
  rw [phi_eq _ (by omega),phi_eq _ (by omega),
    show (-k)^n = (-k)^(n-1)*(-k) by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

end Formal

namespace Jets
open Asymptotics

/-- First-order expansion of a scalar sequence at a fixed base value. -/
structure First (T : ℕ → ℝ) (f : ℕ → ℝ) (a : ℝ) (d : ℕ → ℝ) : Prop where
  bound : (fun i => f i - a) =O[atTop] T
  error : (fun i => f i - a - d i) =o[atTop] T

namespace First
variable {T f g d e : ℕ → ℝ} {a b : ℝ}

lemma self (h : (fun i => f i - a) =O[atTop] T) :
    First T f a (fun i => f i - a) := by
  exact ⟨h,by simp⟩

lemma congr (h : First T f a d) (he : ∀ i, d i = e i) : First T f a e :=
  funext he ▸ h

lemma add (h : First T f a d) (h' : First T g b e) :
    First T (fun i => f i + g i) (a+b) (fun i => d i + e i) := by
  constructor
  · simpa only [add_sub_add_comm] using h.bound.add h'.bound
  apply (h.error.add h'.error).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; ring

lemma scale (c : ℝ) (h : First T f a d) :
    First T (fun i => c*f i) (c*a) (fun i => c*d i) := by
  exact ⟨by simpa only [mul_sub] using h.bound.const_mul_left c,
    by simpa only [mul_sub] using h.error.const_mul_left c⟩

lemma mul (h : First T f a d) (h' : First T g b e) (ht : Tendsto T atTop (𝓝 0)) :
    First T (fun i => f i*g i) (a*b) (fun i => d i*b + a*e i) := by
  have hu := (isLittleO_one_iff ℝ).mpr (h.bound.trans_tendsto ht)
  have hv := hu.mul_isBigO h'.bound
  simp only [one_mul] at hv
  constructor
  · apply (((h.bound.const_mul_left b).add (h'.bound.const_mul_left a)).add
      hv.isBigO).congr' _ (EventuallyEq.rfl)
    exact Eventually.of_forall fun i => by dsimp only; ring
  apply (((h.error.const_mul_left b).add (h'.error.const_mul_left a)).add hv).congr'
    _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; ring

lemma sum {ι : Type*} {F D : ι → ℕ → ℝ} {A : ι → ℝ} (u : Finset ι)
    (h : ∀ j ∈ u, First T (F j) (A j) (D j)) :
    First T (fun i => ∑ j ∈ u, F j i) (∑ j ∈ u, A j) (fun i => ∑ j ∈ u, D j i) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isBigO_of_le _ (fun _ => by simp),by simp⟩
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end First
end Jets

namespace Jets
open PowerSeries

def series (f : ℕ → ℝ) : PowerSeries ℝ := mk fun i => if i = 0 then 0 else f i

lemma series_zero (f : ℕ → ℝ) : constantCoeff (series f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,series,coeff_mk,ite_eq_left rfl]

lemma series_conv (a b : ℕ → ℝ) :
    series (conv (· * ·) a b) = series a * series b := by
  ext n
  rw [Formal.mul_conv (series_zero _) (series_zero _)]
  cases n with
  | zero => simp [series,conv]
  | succ n =>
    simp only [series,coeff_mk,ite_eq_right (Nat.succ_ne_zero _),conv]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [ite_eq_right (by omega : n+1 - (i+1) ≠ 0)]

lemma interchange (a b c : ℕ → ℝ) (n : ℕ) :
    conv (· * ·) a (conv (· * ·) b c) n = conv (· * ·) b (conv (· * ·) a c) n := by
  have he : series (conv (· * ·) a (conv (· * ·) b c)) =
      series (conv (· * ·) b (conv (· * ·) a c)) := by
    simp only [series_conv,mul_left_comm]
  by_cases hn : n = 0
  · simp [hn,conv]
  simpa only [series,coeff_mk,ite_eq_right hn] using congrArg (PowerSeries.coeff n) he

lemma variation_sum (a d : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ Finset.range (n-1), ((j+2).factorial:ℝ)⁻¹ *
      ((j+2:ℝ) * conv (· * ·) d (positivePower (· * ·) a j) n)) =
    conv (· * ·) d (a + tail (· * ·) a) n := by
  have h (j : ℕ) : ((j+2).factorial:ℝ)⁻¹ * (j+2:ℝ) = ((j+1).factorial:ℝ)⁻¹ := by
    rw [Nat.factorial_succ (j+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  simp only [← mul_assoc _ (_+2:ℝ),h,conv,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hne : n - 1 = n-2+1 := by omega
  conv_lhs => arg 1; rw [hne]
  rw [Finset.sum_range_succ',Pi.add_apply,mul_add (d (i+1)),add_comm]
  congr 1
  · simp [positivePower]
  unfold tail
  rw [Finset.mul_sum]
  symm
  have he : ∀ j, d (i+1) * (((j+2).factorial : ℝ)⁻¹ •
      positivePower (· * ·) a (j+1) (n-(i+1))) =
      ((j+2).factorial:ℝ)⁻¹ * (d (i+1)*positivePower (· * ·) a (j+1) (n-(i+1))) :=
    fun _ => mul_left_comm _ _ _
  simp_rw [he]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [power_low _ (by omega) (by omega),mul_zero,mul_zero]

end Jets

namespace Jets
open Asymptotics

variable {T : ℕ → ℝ} {F : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {n : ℕ}

lemma power_first (ht : Tendsto T atTop (𝓝 0)) (j : ℕ)
    (ha : ∀ l < n, (fun i => F i l - a l) =O[atTop] T) :
    First T (fun i => positivePower (· * ·) (F i) (j+1) n)
      (positivePower (· * ·) a (j+1) n)
      (fun i => ((j:ℝ)+2) * conv (· * ·) (F i-a) (positivePower (· * ·) a j) n) := by
  induction j generalizing n with
  | zero =>
    simp only [positivePower,conv]
    have hh := First.sum (Finset.range (n-1))
      (F := fun l i => F i (l+1)*F i (n-(l+1)))
      (A := fun l => a (l+1)*a (n-(l+1)))
      (D := fun l i => (F i (l+1)-a (l+1))*a (n-(l+1)) + a (l+1)*(F i (n-(l+1))-a (n-(l+1))))
      (fun l hl => by
        rw [Finset.mem_range] at hl
        exact (First.self (ha _ (by omega))).mul (First.self (ha _ (by omega))) ht)
    apply hh.congr
    intro i
    rw [Finset.sum_add_distrib]
    change conv (· * ·) (F i-a) a n + conv (· * ·) a (F i-a) n =
      ((0:ℕ)+2:ℝ) * conv (· * ·) (F i-a) a n
    rw [conv_comm a]
    push_cast
    ring
  | succ j ih =>
    let A := positivePower (· * ·) a (j+1)
    let D i := conv (· * ·) (F i-a) (positivePower (· * ·) a j)
    have hh := First.sum (Finset.range (n-1))
      (F := fun l i => F i (l+1)*positivePower (· * ·) (F i) (j+1) (n-(l+1)))
      (A := fun l => a (l+1)*A (n-(l+1)))
      (D := fun l i => (F i (l+1)-a (l+1))*A (n-(l+1)) + a (l+1)*(((j:ℝ)+2)*D i (n-(l+1))))
      (fun l hl => by
        rw [Finset.mem_range] at hl
        exact (First.self (ha _ (by omega))).mul
          (ih (n := n-(l+1)) (fun m hm => ha m (by omega))) ht)
    apply hh.congr
    intro i
    rw [Finset.sum_add_distrib]
    simp_rw [mul_left_comm (a _) ((j:ℝ)+2),← Finset.mul_sum]
    change conv (· * ·) (F i-a) A n + (j+2:ℝ) * conv (· * ·) a (D i) n =
      ((j+1:ℕ)+2:ℝ)*conv (· * ·) (F i-a) A n
    unfold D
    rw [interchange a]
    unfold A
    rw [show positivePower (· * ·) a (j+1) = conv (· * ·) a (positivePower (· * ·) a j) from rfl,Nat.cast_succ]
    ring

lemma tail_first (ht : Tendsto T atTop (𝓝 0)) (hn : 0 < n)
    (ha : ∀ l < n, (fun i => F i l - a l) =O[atTop] T) :
    First T (fun i => tail (· * ·) (F i) n) (tail (· * ·) a n)
      (fun i => conv (· * ·) (F i-a) (a + tail (· * ·) a) n) := by
  simp_rw [← variation_sum _ _ hn,tail,smul_eq_mul]
  exact First.sum _ (fun j _ => (power_first ht j ha).scale _)

end Jets

namespace Jets
open Asymptotics Formal
variable {R : ℝ → ℝ} {r : Resolvent h R} {e k : ℝ} {t T a : ℕ → ℝ}

def earlyField (r : Resolvent h R) (s k e : ℝ) (n : ℕ) :=
  (pureState r s k e).atPoint 0 n

def fieldError (r : Resolvent h R) (s k e : ℝ) (n : ℕ) :=
  earlyField r s k e n - k*w k n

lemma early_zero (r : Resolvent h R) (s k e : ℝ) : earlyField r s k e 0 = 0 := by
  unfold earlyField State.atPoint pureState
  rw [Pulse.solution_zero]; rfl

lemma sum_zero (r : Resolvent h R) (s k e : ℝ) : sumMass r s k e 0 = 0 := by
  unfold sumMass
  rw [pure_early]
  have hl := (recursion r s (k*e) (-e⁻¹) e⁻¹ 0 0).2.1
  simp only [step,mass,atom,tail_zero] at hl
  unfold pureState
  rw [← hl]
  simp [mass,atom,tail_zero]

lemma Regime.mass_first (d : Regime R k e t T a) {n : ℕ}
    (h1 : ∀ j ≤ n, (fun i => sumMass r (t i) k e j) =O[atTop] T)
    (h2 : ∀ j ≤ n, (fun i => fieldError r (t i) k e j) =O[atTop] T) :
    (fun i => sumMass r (t i) k e (n+1) - fieldError r (t i) k e n / e) =o[atTop] T := by
  let B i := earlyField r (t i) k e
  let C i j := k*e*(pureState r (t i) k e).early j + B i j
  let W j := k*w k j
  have he := d.height
  have hk := d.factor
  have ht := tail_first (F := B) (a := W) d.small (Nat.succ_pos n)
    (fun l hl => h2 l (by omega))
  have hu := tail_first (F := C) (a := 0) d.small (Nat.succ_pos n) (fun l hl => by
    apply (((h1 l (by omega)).const_mul_left (k*e)).add (h2 l (by omega))).congr' _ (EventuallyEq.rfl)
    refine Eventually.of_forall fun i => ?_
    simp only [sumMass,fieldError,C,B,pure_late r (d.pos i).le hk he,Pi.zero_apply]
    field_simp
    ring)
  have hv : W + tail (· * ·) W = atom k := by
    funext j
    rw [Pi.add_apply,add_comm]
    exact tail_log k j
  have hz : tail (· * ·) (0 : ℕ → ℝ) = 0 := funext tail_nil
  apply ((ht.error.sub hu.error).const_mul_left ((k*e)⁻¹)).congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  have hw : (B i - W) 0 = 0 := by simp [B,W,w_zero,early_zero]
  rw [hv,hz,zero_add,conv_comm (B i-W),conv_atom k _ n hw]
  have hj : conv (· * ·) (C i - 0) 0 (n+1) = 0 := by simp [conv]
  rw [hj,sumMass,pure_late r (d.pos i).le hk he,pure_early]
  have htail : tail (· * ·) W (n+1) = atom k (n+1) - W (n+1) :=
    eq_sub_of_add_eq (tail_log k _)
  have hneg : atom (-e⁻¹) (n+1) = -(atom k (n+1)) / (k*e) := by
    unfold atom
    split <;> field_simp; ring
  rw [htail,Pi.sub_apply,mass,hneg]
  have hB : B i = (pureState r (t i) k e).atPoint 0 := rfl
  rw [hB]
  simp only [C,B,W,Pi.zero_apply,fieldError,earlyField,State.atPoint,Nat.succ_eq_add_one]
  field_simp
  ring

end Jets

namespace Jets
open Asymptotics Filters

lemma tail_limit {α : Type*} {l : Filter α} {F : α → ℕ → ℝ} {a : ℕ → ℝ} {n : ℕ}
    (h : ∀ j < n, Tendsto (fun x => F x j) l (𝓝 (a j))) :
    Tendsto (fun x => tail (· * ·) (F x) n) l (𝓝 (tail (· * ·) a n)) := by
  have hh (j m : ℕ) (hm : m < n ∨ (m = n ∧ 0 < j)) :
      Tendsto (fun x => positivePower (· * ·) (F x) j m) l
        (𝓝 (positivePower (· * ·) a j m)) := by
    induction j generalizing m with
    | zero => exact h _ (by omega)
    | succ j ih =>
      simp only [positivePower,conv]
      apply tendsto_finsetSum
      intro i hi
      rw [Finset.mem_range] at hi
      exact (h _ (by omega)).mul (ih _ (by omega))
  simp only [tail,smul_eq_mul]
  exact tendsto_finsetSum _ fun j _ => (hh (j+1) n (by omega)).const_mul _

def gapFilter (t : ℕ → ℝ) : Filter (ℕ × ℝ) :=
  comap Prod.fst atTop ⊓ 𝓟 {p | p.2 ∈ Set.Ico 0 (t p.1)}

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k : ℝ} {t T a : ℕ → ℝ}

lemma gap_fst : Tendsto Prod.fst (gapFilter t) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma gap_mem : ∀ᶠ p in gapFilter t, p.2 ∈ Set.Ico 0 (t p.1) :=
  (eventually_mem_set.mpr (mem_principal_self _)).filter_mono inf_le_right

lemma gap_eventually {p : ℕ × ℝ → Prop} (h : ∀ᶠ x in gapFilter t, p x) :
    ∀ᶠ i in atTop, ∀ x ∈ Set.Ico 0 (t i), p (i,x) := by
  rw [gapFilter,eventually_inf_principal,eventually_comap] at h
  filter_upwards [h] with i hi x hx
  exact hi (i,x) rfl hx

namespace Regime
variable (d : Regime R k e t T a)
include d

lemma time : t =O[atTop] T := IsBigO.of_norm_le fun i => by
  rw [Real.norm_eq_abs,abs_of_pos (d.pos i)]; exact d.le i

lemma limit : Tendsto t atTop (𝓝 0) := d.time.trans_tendsto d.small

lemma gap_right : Tendsto (fun p => R (t p.1 - p.2)) (gapFilter t) (𝓝 (k*e)) := by
  apply d.initial.comp
  have hp : ∀ᶠ p in gapFilter t, 0 < t p.1 - p.2 := gap_mem.mono fun _ h => sub_pos.mpr h.2
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (d.limit.comp gap_fst)
    (hp.mono fun _ h => h.le)
  exact gap_mem.mono fun _ h => sub_le_self _ h.1

lemma gap_left : Tendsto (fun p => R p.2) (gapFilter t ⊓ 𝓟 {p | 0 < p.2}) (𝓝 (k*e)) := by
  apply d.initial.comp
  have hp : ∀ᶠ p in gapFilter t ⊓ 𝓟 {p | 0 < p.2}, 0 < p.2 :=
    (eventually_mem_set.mpr (mem_principal_self _)).filter_mono inf_le_right
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((d.limit.comp gap_fst).mono_left inf_le_left) (hp.mono fun _ h => h.le)
  exact (gap_mem.mono fun _ h => h.2.le).filter_mono inf_le_left

end Regime
end Jets

namespace Jets
open Asymptotics Filters

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k : ℝ} {t T a : ℕ → ℝ}

def openGap (t : ℕ → ℝ) := gapFilter t ⊓ 𝓟 {p | 0 < p.2}

lemma open_eventually {p : ℕ × ℝ → Prop} (h : ∀ᶠ x in openGap t, p x) :
    ∀ᶠ i in atTop, ∀ x ∈ Set.Ioo 0 (t i), p (i,x) := by
  rw [openGap,eventually_inf_principal] at h
  filter_upwards [gap_eventually h] with i hi x hx
  exact hi x ⟨hx.1.le,hx.2⟩ hx.1

lemma gap_integral (d : Regime R k e t T a) {f : ℕ → ℝ → ℝ} {z : ℝ}
    (hi : ∀ i, IntegrableOn (f i) (Set.Ioo 0 (t i)))
    (hf : Tendsto (fun p => f p.1 p.2) (openGap t) (𝓝 z)) :
    (fun i => (∫ x in Set.Ioo 0 (t i), f i x) - t i*z) =o[atTop] T := by
  apply isLittleO_iff.mpr
  intro ε hε
  have h := hf.eventually (Metric.ball_mem_nhds z hε)
  filter_upwards [open_eventually h] with i hx
  have hb x (hx' : x ∈ Set.Ioo 0 (t i)) : ‖f i x - z‖ ≤ ε := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      (show dist (f i x) z ≤ ε from (Metric.mem_ball.mp (hx x hx')).le)
  have ha := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (f := fun x => f i x - z) measure_Ioo_lt_top hb
  rw [integral_sub (hi i) (integrableOn_const measure_Ioo_lt_top.ne),setIntegral_const,
    Real.volume_real_Ioo,sub_zero,max_eq_left (d.pos i).le,smul_eq_mul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left ((d.le i).trans (le_abs_self _)) hε.le)

lemma source_off (r : Resolvent h R) {s : ℝ} (hs : 0 ≤ s) (k e : ℝ) (n : ℕ) (x : ℝ) (hx : s ≤ x) :
    (pureSource r s k e n).val x = 0 := by
  rw [pure_source,tail_vanish (fun j _ => by
    rw [Pi.neg_apply,pure_off r s k e hs j x hx,neg_zero]),neg_zero]

lemma future_gap (r : Resolvent h R) {s : ℝ} (hs : 0 ≤ s) (k e : ℝ) (n : ℕ)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ y, R (y-x) * (pureSource r s k e n).val y) =
    ∫ y in Set.Ioo 0 s, R (y-x) * (pureSource r s k e n).val y := by
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  by_cases hy : y ∈ Set.Ioo 0 s
  · rw [Set.indicator_of_mem hy]
  rw [Set.indicator_of_notMem hy]
  rcases le_or_gt y 0 with h|h
  · rw [r.off _ (sub_nonpos.mpr (h.trans hx)),zero_mul]
  rw [source_off r hs k e n y (le_of_not_gt (fun h' => hy ⟨h,h'⟩)),mul_zero]

end Jets

namespace Jets.Regime
open Asymptotics Filters Formal
variable {R : ℝ → ℝ} {e k : ℝ} {t T a : ℕ → ℝ}
variable (d : Regime R k e t T a) (r : Resolvent h R)
include d r

lemma future_small {f : ℕ → ℝ → ℝ} {z : ℝ}
    (hf : Tendsto (fun p => f p.1 p.2) (openGap t) (𝓝 z)) :
    Tendsto (fun p : ℕ × ℝ => ∫ y in Set.Ioo 0 (t p.1), R (y-p.2)*f p.1 y)
      (gapFilter t) (𝓝 0) := by
  obtain ⟨M,hM⟩ := Density.bounded (echo r)
  have hh := hf.abs.eventually (gt_mem_nhds (lt_add_one |z|))
  have hl := (d.limit.comp (gap_fst (t := t))).const_mul (M*(|z|+1))
  rw [mul_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [gap_fst.eventually (open_eventually hh)] with p hp
  have hb y (hy : y ∈ Set.Ioo 0 (t p.1)) : ‖R (y-p.2)*f p.1 y‖ ≤ M*(|z|+1) := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hM _) (hp y hy).le (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
  simpa only [Function.comp_apply,Real.volume_real_Ioo,sub_zero,max_eq_left (d.pos p.1).le]
    using norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun y => R (y-p.2)*f p.1 y) measure_Ioo_lt_top hb

lemma gap_terms (n : ℕ) :
    Tendsto (fun p => (pureState r (t p.1) k e).atPoint p.2 n)
      (gapFilter t) (𝓝 (k*w k n)) ∧
    Tendsto (fun p => (pureSource r (t p.1) k e n).val p.2)
      (gapFilter t) (𝓝 (-phi k n)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hr : Tendsto (fun p => (pureSource r (t p.1) k e n).val p.2)
        (gapFilter t) (𝓝 (-phi k n)) := by
      simp only [pure_source,phi]
      apply Tendsto.neg
      apply tail_limit
      intro j hj
      simpa only [Pi.neg_apply,neg_mul] using (ih j hj).1.neg
    refine ⟨?_,hr⟩
    have hu := d.future_small r (f := fun i => (pureSource r (t i) k e n).val)
      (hr.mono_left inf_le_left)
    have hc := (d.gap_right.const_mul (w k n/e)).add hu
    have he := d.height
    rw [add_zero,show w k n/e*(k*e)= k*w k n by field_simp] at hc
    apply hc.congr'
    filter_upwards [gap_mem] with p hp
    rw [pure_field,r.off _ (sub_nonpos.mpr hp.1),mul_zero,zero_add,
      pure_late r (d.pos p.1).le d.factor d.height,future_gap r (d.pos p.1).le _ _ _ _ hp.1]

lemma gap_source (n : ℕ) :
    (fun i => (∫ y in Set.Ioo 0 (t i), (pureSource r (t i) k e n).val y) -
      t i * (-phi k n)) =o[atTop] T :=
  gap_integral d (fun _ => (Density.int _).restrict)
    ((d.gap_terms r n).2.mono_left inf_le_left)

lemma gap_mass (n : ℕ) :
    (fun i => ∫ y in Set.Ioo 0 (t i), |(pureSource r (t i) k e n).val y|) =O[atTop] T := by
  have hu := gap_integral d (f := fun i y => |(pureSource r (t i) k e n).val y|)
    (fun i => (Density.int _).abs.restrict)
    ((d.gap_terms r n).2.abs.mono_left inf_le_left)
  apply (hu.isBigO.add (d.time.const_mul_left |-phi k n|)).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; ring

lemma gap_weighted (n : ℕ) :
    (fun i => (∫ y, R y * (pureSource r (t i) k e n).val y) -
      t i * (k*e * -phi k n)) =o[atTop] T := by
  have hu := gap_integral d (f := fun i y => R y * (pureSource r (t i) k e n).val y)
    (fun i => (Density.int (times (echo r) (pureSource r (t i) k e n))).restrict)
    (d.gap_left.mul ((d.gap_terms r n).2.mono_left inf_le_left))
  apply hu.congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  simpa only [sub_zero] using congrArg (fun x => x - t i * (k*e * -phi k n))
    (future_gap r (d.pos i).le k e n 0 le_rfl).symm

end Jets.Regime

namespace Jets.Regime
open Asymptotics Filters Formal
variable {R : ℝ → ℝ} {e k : ℝ} {t T a : ℕ → ℝ}
variable (d : Regime R k e t T a) (r : Resolvent h R)
include d r

lemma early_expansion (n : ℕ) :
    (fun i => fieldError r (t i) k e n -
      ((k^2*t i-k*a i)*w k n-k*t i*phi k n)*e) =o[atTop] T := by
  have hh := (d.slope.const_mul_left (w k n / e)).add (d.gap_weighted r n)
  apply hh.congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [fieldError,earlyField,pure_field,pure_late r (d.pos i).le d.factor d.height,
    sub_self,r.off 0 le_rfl]
  simp only [sub_zero]
  have he := d.height
  field_simp
  ring

lemma early_bound (n : ℕ) : (fun i => fieldError r (t i) k e n) =O[atTop] T := by
  have hu := (((d.time.const_mul_left (k^2)).sub (d.offset.const_mul_left k)).const_mul_left
    (w k n)).sub ((d.time.const_mul_left k).const_mul_left (phi k n))
  apply ((d.early_expansion r n).isBigO.add (hu.const_mul_left e)).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; ring

lemma sum_bound (n : ℕ) : (fun i => sumMass r (t i) k e n) =O[atTop] T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact isBigO_of_le _ (fun i => by simp [sum_zero])
    | succ n =>
      have hu := d.mass_first (r := r) (n := n) (fun j hj => ih j (by omega))
        (fun j _ => d.early_bound r j)
      apply (hu.isBigO.add ((d.early_bound r n).const_mul_left e⁻¹)).congr' _ (EventuallyEq.rfl)
      exact Eventually.of_forall fun i => by dsimp only; ring

lemma mass_gap {n : ℕ} (hn : 2 ≤ n) :
    (fun i => sumMass r (t i) k e n +
      (∫ y in Set.Ioo 0 (t i), (pureSource r (t i) k e n).val y) +
      (k*t i*w k n + k*a i*w k (n-1))) =o[atTop] T := by
  cases n with
  | zero => omega
  | succ n =>
    have h1 := d.mass_first (r := r) (n := n) (fun j _ => d.sum_bound r j)
      (fun j _ => d.early_bound r j)
    have h2 := (d.early_expansion r n).const_mul_left e⁻¹
    apply ((h1.add h2).add (d.gap_source r (n+1))).congr' _ (EventuallyEq.rfl)
    refine Eventually.of_forall fun i => ?_
    have hh := phi_rec k hn
    simp only [Nat.add_sub_cancel] at *
    have he := d.height
    field_simp
    linear_combination e*t i*hh

end Jets.Regime

namespace Past
open Filters Density Jets Asymptotics

def norm₁ (f : Density) := ∫ x in Set.Iio (0:ℝ), |f.val x|

def avg : Density →ₗ[ℝ] ℝ where
  toFun f := ∫ x in Set.Iio (0:ℝ), f.val x
  map_add' f g := integral_add (Density.int f).restrict (Density.int g).restrict
  map_smul' _ _ := integral_const_mul _ _

lemma norm_nn (f : Density) : 0 ≤ norm₁ f := integral_nonneg fun _ => abs_nonneg _

lemma avg_abs (f : Density) : |avg f| ≤ norm₁ f := abs_integral_le_integral_abs

lemma norm_add (f g : Density) : norm₁ (f+g) ≤ norm₁ f + norm₁ g := by
  unfold norm₁
  rw [← integral_add (Density.int f).abs.restrict (Density.int g).abs.restrict]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((Density.int f).abs.restrict.add (Density.int g).abs.restrict)
    (ae_of_all _ fun _ => abs_add_le _ _)

lemma norm_scale (c : ℝ) (f : Density) : norm₁ (c • f) = |c| *norm₁ f := by
  change (∫ x in Set.Iio (0:ℝ), |c*f.val x|) = _
  simp only [abs_mul,integral_const_mul,norm₁]

lemma norm_product (f g : Density) : norm₁ (times f g) ≤ size f * size g := by
  have hi := (Density.int (times f g)).abs
  apply (setIntegral_le_integral hi (ae_of_all _ fun _ => abs_nonneg _)).trans
  change (∫ x, |f.val x * g.val x|) ≤ _
  simp only [abs_mul]
  apply (le_abs_self _).trans
  have h := cauchy (Density.lp f).abs (Density.lp g).abs
  simpa only [size,square,Pi.abs_apply,sq_abs] using h

lemma norm_uniform {K : ℝ} (f g : Density) (hf : ∀ x < 0, |f.val x| ≤ K) :
    norm₁ (times f g) ≤ K * norm₁ g := by
  unfold norm₁
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((Density.int g).abs.restrict.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
  change |f.val x*g.val x| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hf x hx) (abs_nonneg _)

variable {R : ℝ → ℝ} (r : Resolvent h R)

def jump (r : Resolvent h R) (s : ℝ) := pin (echo r) s - pin (echo r) 0

lemma jump_val (s x : ℝ) : (jump r s).val x = R (-x+s) - R (-x) := by
  change R (s-x)-R (0-x) = _
  rw [zero_sub,show s-x = -x+s by ring]

lemma jump_size (s : ℝ) : size (jump r s) = √(changeSq R s) := by
  simp only [size,square,jump_val,changeSq]
  rw [integral_neg_eq_self (fun x => (R (x+s)-R x)^2)]

lemma jump_avg (s : ℝ) : avg (times (jump r s) (jump r s)) = pastSq R s := by
  change (∫ x in Set.Iio (0:ℝ), (jump r s).val x * (jump r s).val x) = _
  rw [pastSq,← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
    ← integral_neg_eq_self]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (show -x ∈ Set.Iio 0 from neg_neg_of_pos hx),
      Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx),jump_val,neg_neg,sq]
  rw [Set.indicator_of_notMem (show -x ∉ Set.Iio 0 by simpa using hx),
    Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from hx)]

end Past

namespace Past
open Filters Density Jets Asymptotics

structure Piece (T I : ℕ → ℝ) (f : ℕ → Density) (c : ℝ) : Prop where
  mass : (fun i => norm₁ (f i)) =O[atTop] T
  integral : (fun i => avg (f i) - c * I i) =o[atTop] T

namespace Piece
variable {T I : ℕ → ℝ} {f g : ℕ → Density} {c d : ℝ}

lemma add (hf : Piece T I f c) (hg : Piece T I g d) :
    Piece T I (fun i => f i+g i) (c+d) := by
  constructor
  · apply IsBigO.trans _ (hf.mass.add hg.mass)
    exact IsBigO.of_norm_le fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nn _)]; exact norm_add _ _
  apply (hf.integral.add hg.integral).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by simp only [map_add]; ring

lemma scale (a : ℝ) (hf : Piece T I f c) :
    Piece T I (fun i => a • f i) (a*c) := by
  constructor
  · simp only [norm_scale]; exact hf.mass.const_mul_left _
  simpa only [map_smul,smul_eq_mul,mul_sub,mul_assoc] using hf.integral.const_mul_left a

lemma sum {ι : Type*} (u : Finset ι) {F : ι → ℕ → Density} {C : ι → ℝ}
    (h : ∀ j ∈ u, Piece T I (F j) (C j)) :
    Piece T I (fun i => ∑ j ∈ u, F j i) (∑ j ∈ u, C j) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨isBigO_of_le _ (fun _ => by simp [norm₁]),by simp⟩
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma higher (hg : Piece T I g c) {M : ℕ → ℝ} (hm : Tendsto M atTop (𝓝 0))
    (hf : ∀ i x, x < 0 → |(f i).val x| ≤ M i) :
    Piece T I (fun i => times (f i) (g i)) 0 := by
  have hu := ((isLittleO_one_iff ℝ).mpr hm).mul_isBigO hg.mass
  simp only [one_mul] at hu
  have hv : (fun i => norm₁ (times (f i) (g i))) =o[atTop] T := by
    apply IsBigO.trans_isLittleO _ hu
    exact IsBigO.of_norm_le fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg (norm_nn _)]; exact norm_uniform _ _ (hf i)
  refine ⟨hv.isBigO,?_⟩
  simp only [zero_mul,sub_zero]
  exact IsBigO.trans_isLittleO (IsBigO.of_norm_le fun i => avg_abs _) hv

end Piece
end Past

namespace Past
open Filters Density Jets Asymptotics

structure Approx (T : ℕ → ℝ) (J f : ℕ → Density) (a : ℝ) : Prop where
  size_error : (fun i => size (f i - a • J i)) =o[atTop] (fun i => √(T i))
  uniform : ∃ M : ℕ → ℝ, Tendsto M atTop (𝓝 0) ∧ ∀ i x, x < 0 → |(f i).val x| ≤ M i

namespace Approx
variable {T : ℕ → ℝ} {J f g : ℕ → Density} {a b : ℝ}

lemma size_bound (hf : Approx T J f a) (hj : (fun i => size (J i)) =O[atTop] (fun i => √(T i))) :
    (fun i => size (f i)) =O[atTop] (fun i => √(T i)) := by
  apply IsBigO.trans _ (hf.size_error.isBigO.add (hj.const_mul_left |a|))
  apply IsBigO.of_norm_le
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (size_nn _),← size_smul]
  simpa only [sub_add_cancel] using triangle (f i-a • J i) (a • J i)

lemma product (hf : Approx T J f a) (hg : Approx T J g b)
    (hp : ∀ i, 0 ≤ T i) (hj : (fun i => size (J i)) =O[atTop] (fun i => √(T i))) :
    Piece T (fun i => avg (times (J i) (J i))) (fun i => times (f i) (g i)) (a*b) := by
  have hh : (fun i => √(T i)*√(T i)) = T := funext fun i => Real.mul_self_sqrt (hp i)
  have h1 := hf.size_bound hj
  have h2 := hg.size_bound hj
  constructor
  · have hm := h1.mul h2
    rw [hh] at hm
    apply IsBigO.trans _ hm
    apply IsBigO.of_norm_le
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nn _)]
    exact norm_product _ _
  have he := (hf.size_error.mul_isBigO h2).add
    ((hj.const_mul_left |a|).mul_isLittleO hg.size_error)
  rw [hh] at he
  apply IsBigO.trans_isLittleO _ he
  apply IsBigO.of_norm_le
  intro i
  have hx : times (f i) (g i) - (a*b) • times (J i) (J i) =
      times (f i-a • J i) (g i) + times (a • J i) (g i-b • J i) := by
    ext x
    change (f i).val x * (g i).val x - a*b*((J i).val x*(J i).val x) =
      ((f i).val x - a*(J i).val x)*(g i).val x + a*(J i).val x*((g i).val x-b*(J i).val x)
    ring
  rw [Real.norm_eq_abs,← smul_eq_mul,← map_smul,← map_sub,hx,← size_smul]
  exact (avg_abs _).trans ((norm_add _ _).trans
    (add_le_add (norm_product _ _) (norm_product _ _)))

end Approx
end Past

namespace Past
open Filters Jets Asymptotics
open Filters.Density (size)

variable {T : ℕ → ℝ} {J : ℕ → Density} {F : ℕ → ℕ → Density} {a : ℕ → ℝ} {n : ℕ}

lemma power (hp : ∀ i, 0 ≤ T i) (hj : (fun i => size (J i)) =O[atTop] (fun i => √(T i)))
    (hf : ∀ m < n, Approx T J (fun i => F i m) (a m)) (j : ℕ) :
    Piece T (fun i => avg (times (J i) (J i)))
      (fun i => positivePower times (F i) (j+1) n)
      (if j = 0 then conv (· * ·) a a n else 0) := by
  induction j generalizing n with
  | zero =>
    simp only [positivePower,conv,ite_true]
    apply Piece.sum
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hf _ (by omega)).product (hf _ (by omega)) hp hj
  | succ j ih =>
    rw [ite_eq_right (by omega)]
    have hz : (0:ℝ) = ∑ _i ∈ Finset.range (n-1), (0:ℝ) := by simp
    rw [hz]
    apply Piece.sum (Finset.range (n-1)) (C := fun _ => 0) (F := fun l i => times (F i (l+1))
      (positivePower times (F i) (j+1) (n-(l+1))))
    intro l hl
    rw [Finset.mem_range] at hl
    obtain ⟨M,hM,hb⟩ := (hf (l+1) (by omega)).uniform
    exact (ih (n := n-(l+1)) (fun m hm => hf m (by omega))).higher hM hb

lemma quadratic (hp : ∀ i, 0 ≤ T i) (hj : (fun i => size (J i)) =O[atTop] (fun i => √(T i)))
    (hf : ∀ m < n, Approx T J (fun i => F i m) (a m)) :
    Piece T (fun i => avg (times (J i) (J i)))
      (fun i => tail times (F i) n) (conv (· * ·) a a n / 2) := by
  have he : conv (· * ·) a a n / 2 =
      ∑ j ∈ Finset.range (n-1), ((j+2).factorial:ℝ)⁻¹ *
        (if j = 0 then conv (· * ·) a a n else 0) := by
    rw [Finset.sum_eq_single 0]
    · norm_num; ring
    · intro j _ hj; simp [hj]
    intro hz
    have h0 : n-1 = 0 := by rw [Finset.mem_range] at hz; omega
    simp [conv,h0]
  rw [he]
  unfold tail
  exact Piece.sum _ (fun j _ => (power hp hj hf j).scale _)

end Past

namespace Jets.Regime
open Filters Density Asymptotics Formal Past

variable {R : ℝ → ℝ} {s e k : ℝ} {t T a : ℕ → ℝ}
variable (d : Regime R k e t T a) (r : Resolvent h R)

lemma split_integral {f : ℝ → ℝ} (hs : 0 ≤ s) (hi : Integrable f volume)
    (hf : ∀ x, s ≤ x → f x = 0) :
    (∫ x, f x) = (∫ x in Set.Iio 0, f x) + ∫ x in Set.Ioo 0 s, f x := by
  have hd : Disjoint (Set.Iio (0:ℝ)) (Set.Ico 0 s) :=
    Set.disjoint_left.mpr fun _ hx hy => not_lt_of_ge hy.1 hx
  rw [← integral_Ico_eq_integral_Ioo,← setIntegral_union hd measurableSet_Ico hi.restrict hi.restrict,
    Set.Iio_union_Ico_eq_Iio hs,← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  rcases lt_or_ge x s with h|h
  · exact (Set.indicator_of_mem (show x ∈ Set.Iio s from h) _).symm
  rw [Set.indicator_of_notMem (show x ∉ Set.Iio s from not_lt.mpr h),hf x h]

include d r

lemma jump_bound : (fun i => size (jump r (t i))) =O[atTop] (fun i => √(T i)) := by
  simp only [jump_size]
  exact d.space.sqrt (Eventually.of_forall fun i => (d.pos i).le.trans (d.le i))

lemma field_eq (i n : ℕ) :
    -(pureState r (t i) k e).field n - (-(w k n/e)) • jump r (t i) =
      -(sumMass r (t i) k e n • pin (echo r) 0 +
        pureSource r (t i) k e n * star (echo r)) := by
  rw [mul_comm (pureSource _ _ _ _ _)]
  ext x
  change -(pureState r (t i) k e).atPoint x n - (-(w k n/e)) * (jump r (t i)).val x =
    -(sumMass r (t i) k e n * R (0-x) + (star (echo r)*pureSource r (t i) k e n).val x)
  rw [pure_field,adjoint_formula,sumMass,pure_late r (d.pos i).le d.factor d.height]
  change -(_ + ∫ y, R (y-x)*(pureSource r (t i) k e n).val y) -
    -(w k n/e)*(R (t i-x) - R (0-x)) =
    -(_ + ∫ y, R (y-x)*(pureSource r (t i) k e n).val y)
  ring

lemma field_approx (n : ℕ) (hm : (fun i => Density.mass (pureSource r (t i) k e n)) =O[atTop] T) :
    Approx T (fun i => jump r (t i)) (fun i => -(pureState r (t i) k e).field n) (-(w k n/e)) := by
  let A i := sumMass r (t i) k e n
  let f i := pureSource r (t i) k e n
  let g := pin (echo r) 0
  let u := star (echo r)
  let c := -(w k n/e)
  have ha : (fun i => |A i|) =O[atTop] T :=
    (isBigO_of_le _ (fun i => by simp [A,Real.norm_eq_abs])).trans (d.sum_bound r n)
  have hs : Tendsto (fun i => √(T i)) atTop (𝓝 0) := by simpa using d.small.sqrt
  constructor
  · have hu := (ha.const_mul_left (size g)).add (hm.const_mul_left (size u))
    have ht : T =o[atTop] (fun i => √(T i)) := by
      have he := ((isLittleO_one_iff ℝ).mpr hs).mul_isBigO
        (isBigO_refl (fun i => √(T i)) atTop)
      simpa only [Real.mul_self_sqrt ((d.pos _).le.trans (d.le _)),one_mul] using he
    apply IsBigO.trans_isLittleO _ (hu.trans_isLittleO ht)
    apply IsBigO.of_norm_le
    intro i
    rw [Real.norm_eq_abs,abs_of_nonneg (size_nn _),d.field_eq r,size_neg]
    apply (triangle _ _).trans
    rw [size_smul,mul_comm (size g),mul_comm (size u)]
    exact add_le_add le_rfl (young _ _)
  obtain ⟨K,hK⟩ := d.uniform
  obtain ⟨M,hM⟩ := Density.bounded g
  obtain ⟨N,hN⟩ := Density.bounded u
  have hh := (((ha.trans_tendsto d.small).mul_const M).add
    ((hm.trans_tendsto d.small).mul_const N)).add ((hs.const_mul K).const_mul |c|)
  simp only [zero_mul,mul_zero,zero_add] at hh
  refine ⟨_,hh,fun i x hx => ?_⟩
  rw [← sub_add_cancel (-(pureState r (t i) k e).field n) (c • jump r (t i)),d.field_eq r]
  change |-(A i * g.val x + (f i*u).val x) + c * (jump r (t i)).val x| ≤ _
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,jump_val]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (hK i _ (neg_pos.mpr hx)) (abs_nonneg _))
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)) (conv_sup _ _ hN _)

end Jets.Regime

namespace Jets.Regime
open Filters Asymptotics Formal Past
variable {R : ℝ → ℝ} {e k : ℝ} {t T a : ℕ → ℝ}
variable (d : Regime R k e t T a) (r : Resolvent h R)

lemma square_factor (k e : ℝ) (n : ℕ) :
    conv (· * ·) (fun j => -(w k j/e)) (fun j => -(w k j/e)) n / 2 =
      Formal.weight k n 2 / e^2 := by
  have he : PowerSeries.coeff n (logStep k ^ 2) = conv (· * ·) (w k) (w k) n := by
    rw [sq,Formal.mul_conv (log_zero _) (log_zero _)]
    rfl
  rw [Formal.weight,he]
  norm_num
  simp only [conv,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma source_eq (s k e : ℝ) (n : ℕ) : pureSource r s k e n =
    -tail times (-(pureState r s k e).field) n := by
  ext x
  rw [pure_source]
  exact congrArg Neg.neg (tail_eval (-(pureState r s k e).field) x n).symm

include d r

lemma past_piece (n : ℕ)
    (hh : ∀ m < n, (fun i => Density.mass (pureSource r (t i) k e m)) =O[atTop] T) :
    Piece T (fun i => pastSq R (t i)) (fun i => pureSource r (t i) k e n)
      (-(Formal.weight k n 2 / e^2)) := by
  have hu := Past.quadratic (F := fun i => -(pureState r (t i) k e).field)
    (a := fun j => -(w k j/e)) (n := n) (fun i => (d.pos i).le.trans (d.le i))
    (d.jump_bound r) (fun m hm => d.field_approx r m (hh m hm))
  simp_rw [source_eq]
  simpa only [jump_avg,square_factor,neg_one_smul,neg_one_mul] using hu.scale (-1)

lemma source_bound (n : ℕ) : (fun i => Density.mass (pureSource r (t i) k e n)) =O[atTop] T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply ((d.past_piece r n ih).mass.add (d.gap_mass r n)).congr' _ (EventuallyEq.rfl)
    exact Eventually.of_forall fun i => (split_integral (f := fun x =>
      |(pureSource r (t i) k e n).val x|) (d.pos i).le (Density.int _).abs
      (fun x hx => by rw [source_off r (d.pos i).le _ _ _ x hx,abs_zero])).symm

lemma mean_error (n : ℕ) (hn : 2 ≤ n) :
    (fun i => pureMean r (t i) k e n + correction k (t i) (a i) (pastSq R (t i)/e^2) n)
      =o[atTop] T := by
  have hh := (d.past_piece r n (fun m _ => d.source_bound r m)).integral
  apply ((d.mass_gap r hn).add hh).congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  dsimp only [pureMean,correction]
  rw [split_integral (d.pos i).le (Density.int _) (source_off r (d.pos i).le k e n)]
  change _ + ((∫ x in Set.Iio (0:ℝ), (pureSource r (t i) k e n).val x) - _) = _
  ring

end Jets.Regime

namespace Jets
variable {R : ℝ → ℝ} {e k : ℝ} {t T a : ℕ → ℝ}

/-- Pure-pulse estimates in space, at the common scale T. -/
lemma Regime.pure (d : Regime R k e t T a) (r : Resolvent h R) :
    PureData r k e t T a := by
  exact ⟨d.sum_bound r,d.source_bound r,d.mean_error r⟩

end Jets

namespace Jets
open Asymptotics Filters

/-- A relation preserved by coefficient sums and products. -/
structure ClosedPair {A : Type*} [AddCommGroup A] [Module ℝ A] (m : A → A → A)
    (R : (ℕ → A) → (ℕ → A) → Prop) : Prop where
  zero : R (fun _ => 0) (fun _ => 0)
  add : ∀ {f g u v}, R f g → R u v → R (fun i => f i + u i) (fun i => g i + v i)
  scale : ∀ (c : ℝ) {f g}, R f g → R (fun i => c • f i) (fun i => c • g i)
  product : ∀ {f g u v}, R f g → R u v → R (fun i => m (f i) (u i)) (fun i => m (g i) (v i))

namespace ClosedPair
variable {A : Type*} [AddCommGroup A] [Module ℝ A] {m : A → A → A}
variable {R : (ℕ → A) → (ℕ → A) → Prop} (hc : ClosedPair m R)
variable {F G : ℕ → ℕ → A}
include hc

lemma sum {ι : Type*} (u : Finset ι) {f g : ι → ℕ → A}
    (hf : ∀ j ∈ u, R (f j) (g j)) :
    R (fun i => ∑ j ∈ u, f j i) (fun i => ∑ j ∈ u, g j i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using hc.zero
  | @insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    exact hc.add (hf j (Finset.mem_insert_self _ _)) (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

lemma power (hf : ∀ n, R (fun i => F i n) (fun i => G i n)) (j n : ℕ) :
    R (fun i => positivePower m (F i) j n) (fun i => positivePower m (G i) j n) := by
  induction j generalizing n with
  | zero => exact hf n
  | succ j ih =>
    simp only [positivePower,conv]
    exact hc.sum _ (fun l _ => hc.product (hf _) (ih _))

lemma exp_tail (hf : ∀ n, R (fun i => F i n) (fun i => G i n)) (n : ℕ) :
    R (fun i => tail m (F i) n) (fun i => tail m (G i) n) := by
  unfold tail
  exact hc.sum _ (fun j _ => hc.scale _ (hc.power hf _ _))

end ClosedPair

def Small (T : ℕ → ℝ) (f : ℕ → ℝ) := f =O[atTop] (fun i => √(T i))
def Bdd (f : ℕ → ℝ) := f =O[atTop] (fun _ => (1:ℝ))

structure Track (T : ℕ → ℝ) (f g : ℕ → ℝ) : Prop where
  left : Bdd f
  right : Bdd g
  diff : Small T (fun i => f i - g i)

variable {T f g u v : ℕ → ℝ}

lemma Bdd.const (c : ℝ) : Bdd (fun _ => c) :=
  isBigO_of_le' (c := |c|) _ (fun _ => by simp [Real.norm_eq_abs])

lemma Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd (fun i => f i*g i) := by
  simpa only [one_mul,Bdd] using IsBigO.mul hf hg

lemma Small.mul (hf : Small T f) (hg : Bdd g) : Small T (fun i => f i*g i) := by
  simpa only [mul_one,Small] using IsBigO.mul hf hg

lemma Bdd.small (hf : Bdd f) (hg : Small T g) : Small T (fun i => f i*g i) := by
  simpa only [one_mul,Small] using IsBigO.mul hf hg

lemma Track.refl (hf : Bdd f) : Track T f f :=
  ⟨hf,hf,isBigO_of_le _ (fun i => by simp)⟩

lemma track_closed (T : ℕ → ℝ) : ClosedPair (· * ·) (Track T) := by
  refine ⟨Track.refl (Bdd.const _),?_,?_,?_⟩
  · intro f g u v h h'
    refine ⟨IsBigO.add h.left h'.left,IsBigO.add h.right h'.right,?_⟩
    simp only [add_sub_add_comm]
    exact IsBigO.add h.diff h'.diff
  · intro c f g h
    refine ⟨IsBigO.const_mul_left h.left _,IsBigO.const_mul_left h.right _,?_⟩
    simp only [smul_eq_mul,← mul_sub]
    exact IsBigO.const_mul_left h.diff _
  intro f g u v h h'
  refine ⟨h.left.mul h'.left,h.right.mul h'.right,?_⟩
  apply (IsBigO.add (h.diff.mul h'.left) (h.right.small h'.diff)).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; ring

end Jets

namespace Jets
open Asymptotics

variable {T : ℕ → ℝ} {E u : ℝ} {A C U V : ℕ → ℕ → ℝ}

lemma mass_track (ha : ∀ n, Track T (fun i => -A i n) (fun i => C i n))
    (hb : ∀ n, Track T (fun i => U i n) (fun i => E*C i n + V i n))
    (u : ℝ) (n : ℕ) :
    Track T (fun i => -mass E (-u) (A i) (U i) n)
      (fun i => mass E u (C i) (V i) n) := by
  have L := track_closed T
  have h1 (j : ℕ) : Track T (fun i => E*A i j + U i j) (fun i => V i j) := by
    have h := L.add (L.scale (-E) (ha j)) (hb j)
    simpa only [smul_eq_mul,neg_mul,mul_neg,neg_neg,neg_add_cancel_left] using h
  have h2 := L.exp_tail (F := fun i j => E*A i j + U i j) (G := V) h1 n
  have h3 := L.exp_tail (F := U) (G := fun i j => E*C i j + V i j) hb n
  have h4 := L.add (Track.refl (Bdd.const (atom u n)))
    (L.scale E⁻¹ (L.add h2 (L.scale (-1) h3)))
  have he : atom (-u) n = -atom u n := by unfold atom; split <;> simp
  simp only [smul_eq_mul,neg_one_mul,← sub_eq_add_neg] at h4
  simp only [mass,he,neg_add,neg_neg,← mul_neg,neg_sub]
  exact h4

end Jets

namespace Jets
open Asymptotics Filters
open Filters.Density

variable {f g u v : ℕ → Density} {T : ℕ → ℝ} {x y : ℕ → ℝ}

lemma Bdd.weaken (hy : Bdd y) (h : ∀ i, |x i| ≤ y i) : Bdd x :=
  IsBigO.trans (IsBigO.of_norm_le h) hy

lemma Bdd.le (hy : Bdd y) (h0 : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) : Bdd x :=
  hy.weaken fun i => by rw [abs_of_nonneg (h0 i)]; exact h i

lemma Bdd.abs (hx : Bdd x) : Bdd (fun i => |x i|) :=
  IsBigO.trans (isBigO_of_le _ (fun _ => by simp [Real.norm_eq_abs])) hx

lemma Bdd.add (hx : Bdd x) (hy : Bdd y) : Bdd (fun i => x i+y i) := IsBigO.add hx hy

lemma Small.add (hx : Small T x) (hy : Small T y) : Small T (fun i => x i+y i) := IsBigO.add hx hy

lemma Small.abs (hx : Small T x) : Small T (fun i => |x i|) :=
  IsBigO.trans (isBigO_of_le _ (fun _ => by simp [Real.norm_eq_abs])) hx

lemma Small.weaken (hy : Small T y) (h : ∀ i, |x i| ≤ y i) : Small T x :=
  IsBigO.trans (IsBigO.of_norm_le h) hy

lemma Small.le (hy : Small T y) (h0 : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) : Small T x :=
  hy.weaken fun i => by rw [abs_of_nonneg (h0 i)]; exact h i

def Sized (f : ℕ → Density) := Bdd (fun i => size (f i))
def Light (T : ℕ → ℝ) (f : ℕ → Density) := Small T (fun i => size (f i))
def Uniform (f : ℕ → Density) := ∃ M : ℕ → ℝ, Bdd M ∧ ∀ i x, |(f i).val x| ≤ M i

lemma Sized.add (hf : Sized f) (hg : Sized g) : Sized (fun i => f i+g i) :=
  (Bdd.add hf hg).le (fun _ => size_nn _) fun _ => triangle _ _

lemma Light.add (hf : Light T f) (hg : Light T g) : Light T (fun i => f i+g i) :=
  (Small.add hf hg).le (fun _ => size_nn _) fun _ => triangle _ _

lemma Uniform.add (hf : Uniform f) (hg : Uniform g) : Uniform (fun i => f i+g i) := by
  obtain ⟨M,hm,h⟩ := hf
  obtain ⟨N,hn,h'⟩ := hg
  exact ⟨_,hm.add hn,fun i x => (abs_add_le _ _).trans (add_le_add (h i x) (h' i x))⟩

lemma Uniform.scale (hf : Uniform f) (hx : Bdd x) : Uniform (fun i => x i • f i) := by
  obtain ⟨M,hm,h⟩ := hf
  refine ⟨_,hx.abs.mul hm,fun i y => ?_⟩
  change |x i * (f i).val y| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i y) (abs_nonneg _)

lemma Uniform.times (hf : Uniform f) (hg : Uniform g) : Uniform (fun i => Jets.times (f i) (g i)) := by
  obtain ⟨M,hm,h⟩ := hf
  obtain ⟨N,hn,h'⟩ := hg
  refine ⟨_,hm.mul hn,fun i x => ?_⟩
  change |(f i).val x * (g i).val x| ≤ _
  rw [abs_mul]
  exact mul_le_mul (h i x) (h' i x) (abs_nonneg _) ((abs_nonneg _).trans (h i x))

lemma times_size (f g : Density) {M : ℝ} (hg : ∀ x, |g.val x| ≤ M) :
    size (times f g) ≤ size f * M := by
  have hn := (abs_nonneg _).trans (hg 0)
  apply le_of_sq_le_sq _ (mul_nonneg (size_nn _) hn)
  rw [mul_pow,size_sq,size_sq,square,square,← integral_mul_const]
  have hi := (memLp_two_iff_integrable_sq (Density.lp f).aestronglyMeasurable).mp (Density.lp f)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.mul_const _)
  exact ae_of_all _ fun x => by
    change (f.val x*g.val x)^2 ≤ _
    rw [mul_pow,← sq_abs (g.val x)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hg x) _) (sq_nonneg _)

lemma Sized.times (hf : Sized f) (hg : Uniform g) : Sized (fun i => Jets.times (f i) (g i)) := by
  obtain ⟨M,hm,h⟩ := hg
  exact (Bdd.mul hf hm).le (fun _ => size_nn _) fun i => times_size _ _ (h i)

lemma Light.times (hf : Light T f) (hg : Uniform g) : Light T (fun i => Jets.times (f i) (g i)) := by
  obtain ⟨M,hm,h⟩ := hg
  exact (Small.mul hf hm).le (fun _ => size_nn _) fun i => times_size _ _ (h i)

end Jets

namespace Jets
open Filters Asymptotics
open Filters.Density

def Massed (f : ℕ → Density) := Bdd (fun i => Density.mass (f i))
def Thin (T : ℕ → ℝ) (f : ℕ → Density) := Small T (fun i => Density.mass (f i))

lemma mass_add (f g : Density) : Density.mass (f+g) ≤ Density.mass f + Density.mass g := by
  unfold Density.mass
  rw [← integral_add (Density.int f).abs (Density.int g).abs]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((Density.int f).abs.add (Density.int g).abs) (ae_of_all _ fun _ => abs_add_le _ _)

lemma mass_scale (c : ℝ) (f : Density) : Density.mass (c • f) = |c| * Density.mass f := by
  change (∫ x, |c*f.val x|) = _
  simp only [abs_mul,integral_const_mul,Density.mass]

lemma times_mass (f g : Density) : Density.mass (times f g) ≤ size f * size g := by
  change (∫ x, |f.val x * g.val x|) ≤ _
  simp only [abs_mul]
  apply (le_abs_self _).trans
  have h := cauchy (Density.lp f).abs (Density.lp g).abs
  simpa only [size,square,Pi.abs_apply,sq_abs] using h

variable {T : ℕ → ℝ} {f g u v : ℕ → Density}

lemma Massed.add (hf : Massed f) (hg : Massed g) : Massed (fun i => f i+g i) :=
  (Bdd.add hf hg).le (fun _ => mass_nn _) fun _ => mass_add _ _

lemma Thin.add (hf : Thin T f) (hg : Thin T g) : Thin T (fun i => f i+g i) :=
  (Small.add hf hg).le (fun _ => mass_nn _) fun _ => mass_add _ _

lemma Sized.mass (hf : Sized f) (hg : Sized g) : Massed (fun i => Jets.times (f i) (g i)) :=
  (Bdd.mul hf hg).le (fun _ => mass_nn _) fun _ => times_mass _ _

lemma Light.thin (hf : Light T f) (hg : Sized g) : Thin T (fun i => Jets.times (f i) (g i)) :=
  (Small.mul hf hg).le (fun _ => mass_nn _) fun _ => times_mass _ _

structure FieldPair (T : ℕ → ℝ) (f g : ℕ → Density) : Prop where
  left : Sized f
  right : Sized g
  sup₁ : Uniform f
  sup₂ : Uniform g
  diff : Light T (fun i => f i-g i)

lemma times_diff (f g u v : Density) :
    times f u - times g v = times (f-g) u + times (u-v) g := by
  ext x
  change f.val x*u.val x - g.val x*v.val x =
    (f.val x-g.val x)*u.val x + (u.val x-v.val x)*g.val x
  ring

lemma sized_zero : Sized (fun _ => 0) := Bdd.const _
lemma light_zero : Light T (fun _ => 0) := isBigO_of_le _ fun _ => by simp [zero_size]
lemma thin_zero : Thin T (fun _ => 0) := isBigO_of_le _ fun _ => by simp [Density.mass]
lemma uniform_zero : Uniform (fun _ => 0) := ⟨_,Bdd.const 0,fun _ _ => abs_zero.le⟩

lemma field_closed (T : ℕ → ℝ) : ClosedPair times (FieldPair T) := by
  refine ⟨⟨sized_zero,sized_zero,uniform_zero,uniform_zero,by simpa using (light_zero (T := T))⟩,
    ?_,?_,?_⟩
  · intro f g u v h h'
    refine ⟨h.left.add h'.left,h.right.add h'.right,h.sup₁.add h'.sup₁,h.sup₂.add h'.sup₂,?_⟩
    simp only [add_sub_add_comm]
    exact h.diff.add h'.diff
  · intro c f g h
    refine ⟨?_,?_,h.sup₁.scale (Bdd.const c),h.sup₂.scale (Bdd.const c),?_⟩
    · simp only [Sized,size_smul]; exact (Bdd.const _).mul h.left
    · simp only [Sized,size_smul]; exact (Bdd.const _).mul h.right
    simp only [Light,← smul_sub,size_smul]; exact (Bdd.const _).small h.diff
  intro f g u v h h'
  refine ⟨h.left.times h'.sup₁,h.right.times h'.sup₂,h.sup₁.times h'.sup₁,h.sup₂.times h'.sup₂,?_⟩
  simp only [times_diff]
  exact (h.diff.times h'.sup₁).add (h'.diff.times h.sup₂)

end Jets

namespace Jets
open Filters Asymptotics

structure SourcePair (T : ℕ → ℝ) (f g : ℕ → Density) : Prop where
  left : Sized f
  right : Sized g
  diff : Thin T (fun i => f i - g i)

structure NonlinearPair (T : ℕ → ℝ) (f g : ℕ → Density) : Prop extends SourcePair T f g where
  mass₁ : Massed f
  mass₂ : Massed g

variable {T : ℕ → ℝ} {f g u v : ℕ → Density}

lemma SourcePair.add (h : SourcePair T f g) (h' : SourcePair T u v) :
    SourcePair T (fun i => f i + u i) (fun i => g i + v i) := by
  refine ⟨h.left.add h'.left,h.right.add h'.right,?_⟩
  simp only [add_sub_add_comm]
  exact h.diff.add h'.diff

lemma SourcePair.refl (hf : Sized f) : SourcePair T f f :=
  ⟨hf,hf,by simp only [sub_self]; exact thin_zero⟩

namespace NonlinearPair

lemma zero : NonlinearPair T (fun _ => 0) (fun _ => 0) :=
  ⟨.refl sized_zero,Bdd.const _,Bdd.const _⟩

lemma add (h : NonlinearPair T f g) (h' : NonlinearPair T u v) :
    NonlinearPair T (fun i => f i+u i) (fun i => g i+v i) :=
  ⟨h.toSourcePair.add h'.toSourcePair,h.mass₁.add h'.mass₁,h.mass₂.add h'.mass₂⟩

lemma scale (c : ℝ) (h : NonlinearPair T f g) :
    NonlinearPair T (fun i => c • f i) (fun i => c • g i) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simp only [Sized,size_smul]; exact (Bdd.const _).mul h.left
  · simp only [Sized,size_smul]; exact (Bdd.const _).mul h.right
  · simp only [Thin,← smul_sub,mass_scale]; exact (Bdd.const _).small h.diff
  · simp only [Massed,mass_scale]; exact (Bdd.const _).mul h.mass₁
  simp only [Massed,mass_scale]; exact (Bdd.const _).mul h.mass₂

lemma sum {ι : Type*} (s : Finset ι) {F G : ι → ℕ → Density}
    (h : ∀ j ∈ s, NonlinearPair T (F j) (G j)) :
    NonlinearPair T (fun i => ∑ j ∈ s, F j i) (fun i => ∑ j ∈ s, G j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

lemma fields (h : FieldPair T f g) (h' : FieldPair T u v) :
    NonlinearPair T (fun i => times (f i) (u i)) (fun i => times (g i) (v i)) := by
  refine ⟨⟨h.left.times h'.sup₁,h.right.times h'.sup₂,?_⟩,
    h.left.mass h'.left,h.right.mass h'.right⟩
  simp only [times_diff]
  exact (h.diff.thin h'.left).add (h'.diff.thin h.right)

lemma test (hf : Sized f) (h : FieldPair T u v) :
    NonlinearPair T (fun i => times (f i) (u i)) (fun i => times (f i) (v i)) := by
  refine ⟨⟨hf.times h.sup₁,hf.times h.sup₂,?_⟩,hf.mass h.left,hf.mass h.right⟩
  have he i : times (f i) (u i) - times (f i) (v i) = times (u i-v i) (f i) := by
    ext x
    change (f i).val x*(u i).val x - (f i).val x*(v i).val x =
      ((u i).val x-(v i).val x)*(f i).val x
    ring
  simp_rw [he]
  exact h.diff.thin hf

lemma exp_tail {F G : ℕ → ℕ → Density}
    (h : ∀ n, FieldPair T (fun i => F i n) (fun i => G i n)) (n : ℕ) :
    NonlinearPair T (fun i => tail times (F i) n) (fun i => tail times (G i) n) := by
  simp only [tail,positivePower,conv]
  exact sum _ fun j _ => scale _ (sum _ fun l _ =>
    fields (h _) ((field_closed T).power (F := F) (G := G) h j _))

end NonlinearPair
end Jets

namespace Jets
open Filters Asymptotics

variable {T : ℕ → ℝ} {f : ℕ → Density} {F G : ℕ → ℕ → Density}

lemma source_pair (hf : Sized f) (h : ∀ n, FieldPair T (fun i => F i n) (fun i => G i n))
    (n : ℕ) :
    SourcePair T (fun i => source (f i) (F i) n) (fun i => source (f i) (G i) n) ∧
    (n ≠ 1 → NonlinearPair T (fun i => source (f i) (F i) n)
      (fun i => source (f i) (G i) n)) := by
  have L := field_closed T
  have hn (n : ℕ) : FieldPair T (fun i => (-F i) n) (fun i => (-G i) n) := by
    simpa only [neg_one_smul,Pi.neg_apply] using L.scale (-1) (h n)
  cases n with
  | zero => exact ⟨.refl sized_zero,fun _ => .zero⟩
  | succ n =>
    have ht := L.exp_tail (F := fun i => -F i) (G := fun i => -G i) hn n
    have hm := NonlinearPair.test hf (L.add ht (hn n))
    have hr := (NonlinearPair.exp_tail (F := fun i => -F i) (G := fun i => -G i)
      hn (n+1)).scale (-1)
    simp only [neg_one_smul,Pi.neg_apply,← sub_eq_add_neg] at hm hr
    simp only [source,sub_eq_add_neg] at *
    constructor
    · apply SourcePair.add _ hr.toSourcePair
      apply SourcePair.add _ hm.toSourcePair
      by_cases hz : n = 0
      · simp only [hz,ite_true]; exact .refl hf
      simp only [hz,ite_false]; exact .refl sized_zero
    intro hne
    simp only [ite_eq_right (by omega : n ≠ 0),zero_add]
    exact hm.add hr

lemma mass_nil (E : ℝ) (b : ℕ → ℝ) : mass E 0 0 b = 0 := by
  funext n
  simp [mass,atom]

lemma Sized.conv_uniform {f : ℕ → Density} (h : Sized f) (u : Density) :
    Uniform (fun i => u*f i) := by
  refine ⟨_,(Bdd.const (Density.size u)).mul h,fun i x => ?_⟩
  exact Density.mul_bound _ _ _

lemma Sized.conv_size {f : ℕ → Density} (h : Sized f) (u : Density) :
    Sized (fun i => u*f i) :=
  ((Bdd.const (Density.mass u)).mul h).le (fun _ => Density.size_nn _) (fun _ => Density.young _ _)

lemma Thin.conv_size {f : ℕ → Density} (h : Thin T f) (u : Density) :
    Light T (fun i => u*f i) :=
  (Small.mul h (Bdd.const (Density.size u))).le (fun _ => Density.size_nn _)
    (fun i => by dsimp only; rw [mul_comm u]; exact Density.young _ _)

end Jets

namespace Jets
open Filters Asymptotics
open Filters.Density
variable {R : ℝ → ℝ} {e k : ℝ} {t T a A C : ℕ → ℝ} {f g : ℕ → Density}

lemma Bdd.pin_size (ha : Bdd A) (r : Resolvent h R) (x : ℕ → ℝ) :
    Sized (fun i => A i • pin (echo r) (x i)) := by
  simp only [Sized,size_smul,Filters.pin_size]
  exact ha.abs.mul (Bdd.const _)

lemma Bdd.pin_sup (ha : Bdd A) (r : Resolvent h R) (x : ℕ → ℝ) :
    Uniform (fun i => A i • pin (echo r) (x i)) := by
  obtain ⟨M,hM⟩ := Density.bounded (echo r)
  exact Uniform.scale ⟨_,Bdd.const M,fun _ _ => hM _⟩ ha

lemma Track.sum (ha : Track T (fun i => -A i) C) : Small T (fun i => A i + C i) := by
  simpa only [Small,neg_sub_left,neg_neg,sub_eq_add_neg,neg_add,add_comm] using IsBigO.neg_left ha.diff

lemma Track.points (ha : Track T (fun i => -A i) C) (r : Resolvent h R)
    (d : Regime R k e t T a) :
    Light T (fun i => Filters.points (echo r) (t i) (A i) (C i)) := by
  have he (i : ℕ) : Filters.points (echo r) (t i) (A i) (C i) =
      (A i+C i) • pin (echo r) 0 + C i • Past.jump r (t i) := by
    unfold Filters.points Past.jump
    rw [add_smul,smul_sub]
    abel
  simp_rw [he]
  apply Light.add
  · simp only [Light,size_smul]
    exact ha.sum.abs.mul (Bdd.const _)
  simp only [Light,size_smul]
  exact ha.right.abs.small (d.jump_bound r)

def nextField (r : Resolvent h R) (t A C : ℕ → ℝ) (f : ℕ → Density) (i : ℕ) :=
  points (echo r) (t i) (A i) (C i) + star (echo r) * f i

lemma next_pair (ha : Track T (fun i => -A i) C) (hf : SourcePair T f g)
    (r : Resolvent h R) (d : Regime R k e t T a) :
    FieldPair T (nextField r t A C f) (fun i => star (echo r) * g i) := by
  have hA : Bdd A := by simpa only [neg_neg,Bdd] using IsBigO.neg_left ha.left
  have hC := ha.right
  refine ⟨((hA.pin_size r (fun _ => 0)).add (hC.pin_size r t)).add
    (hf.left.conv_size _),hf.right.conv_size _,
    ((hA.pin_sup r (fun _ => 0)).add (hC.pin_sup r t)).add (hf.left.conv_uniform _),
    hf.right.conv_uniform _,?_⟩
  simp only [nextField,add_sub_assoc,← mul_sub]
  exact (ha.points r d).add (hf.diff.conv_size _)

lemma Uniform.value (hf : Uniform f) (x : ℕ → ℝ) : Bdd (fun i => (f i).val (x i)) := by
  obtain ⟨M,hM,h⟩ := hf
  exact hM.weaken fun _ => h _ _

end Jets

namespace Jets
open Asymptotics Filters
open Filters.Density
variable {R : ℝ → ℝ} {e k : ℝ} {t T a A C : ℕ → ℝ} {f g : ℕ → Density}

lemma Regime.sqrt_bound (d : Regime R k e t T a) : Small T T := by
  have hs : Tendsto (fun i => √(T i)) atTop (𝓝 0) := by simpa using d.small.sqrt
  have he := ((isLittleO_one_iff ℝ).mpr hs).mul_isBigO
    (isBigO_refl (fun i => √(T i)) atTop)
  simpa only [Small,Real.mul_self_sqrt ((d.pos _).le.trans (d.le _)),one_mul] using he.isBigO

lemma Regime.kernel (d : Regime R k e t T a) : Small T (fun i => R (t i) - k*e) := by
  apply IsBigO.trans _ d.sqrt_bound
  have hh := (d.time.const_mul_left ((k*e)^2)).sub (d.offset.const_mul_left (k*e^2))
  simpa only [sub_add_cancel] using d.slope.isBigO.add hh

lemma echo_step (r : Resolvent h R) (d : Regime R k e t T a) (hf : Sized f) :
    Small T (fun i => (star (echo r)*f i).val 0 - (star (echo r)*f i).val (t i)) := by
  apply (Bdd.small hf (d.jump_bound r)).weaken
  intro i
  rw [abs_sub_comm,mul_comm (star _),Past.jump_size]
  have hh := conv_change (f i) (star (echo r)) 0 (t i)
  rw [zero_add,← size_diff,diff_star,size_neg,shift_size,size_star] at hh
  exact hh

lemma next_track (ha : Track T (fun i => -A i) C) (hf : SourcePair T f g)
    (r : Resolvent h R) (d : Regime R k e t T a) :
    Track T (fun i => (nextField r t A C f i).val 0)
      (fun i => k*e*C i + (nextField r t A C f i).val (t i)) := by
  have hu := (next_pair ha hf r d).sup₁
  refine ⟨hu.value _,((Bdd.const _).mul ha.right).add (hu.value _),?_⟩
  apply (IsBigO.add (d.kernel.mul ha.right) (echo_step r d hf.left)).congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  change (R (t i)-k*e)*C i + (_ - _) =
    (A i*R (0-0) + C i*R (t i-0) + (star (echo r)*f i).val 0) -
    (k*e*C i + (A i*R (0-t i) + C i*R (t i-t i) + (star (echo r)*f i).val (t i)))
  rw [sub_self,sub_self,r.off 0 le_rfl,r.off _ (sub_nonpos.mpr (d.pos i).le),sub_zero]
  ring

end Jets

namespace Jets
open Filters Asymptotics

structure Paired (t T : ℕ → ℝ) (E : ℝ) (w w' : ℕ → State) : Prop where
  zero₁ : ∀ i, (w' i).early = 0
  zero₂ : ∀ i, (w' i).late = 0
  masses : ∀ n, Track T (fun i => -(w i).early n) (fun i => (w i).late n)
  fields : ∀ n, FieldPair T (fun i => (w i).field n) (fun i => (w' i).field n)
  relation : ∀ n, Track T (fun i => (w i).atPoint 0 n)
    (fun i => E*(w i).late n + (w i).atPoint (t i) n)

variable {R : ℝ → ℝ} {e k : ℝ} {t T a : ℕ → ℝ} {f : ℕ → Density}
variable (d : Regime R k e t T a) (r : Resolvent h R) (hf : Sized f) (v : ℝ)
include d hf

lemma pair_stage (j : ℕ) :
    Paired t T (k*e) (fun i => stage r (t i) (k*e) (-v) v (f i) j)
      (fun i => stage r (t i) (k*e) 0 0 (f i) j) := by
  induction j with
  | zero =>
    refine ⟨fun _ => rfl,fun _ => rfl,fun _ => ?_,fun _ => (field_closed T).zero,fun _ => ?_⟩
    · change Track T (fun _ => -(0:ℝ)) (fun _ => 0)
      rw [neg_zero]
      exact Track.refl (Bdd.const _)
    change Track T (fun _ => 0) (fun _ => k*e*0+0)
    rw [mul_zero,add_zero]
    exact Track.refl (Bdd.const _)
  | succ j ih =>
    let w i := stage r (t i) (k*e) (-v) v (f i) j
    let u i := stage r (t i) (k*e) 0 0 (f i) j
    let A i := mass (k*e) (-v) (w i).early ((w i).atPoint 0)
    let C i := mass (k*e) v (w i).late ((w i).atPoint (t i))
    have hm n : Track T (fun i => -A i n) (fun i => C i n) :=
      mass_track (E := k*e) (A := fun i => (w i).early) (C := fun i => (w i).late)
        (U := fun i => (w i).atPoint 0) (V := fun i => (w i).atPoint (t i))
        ih.masses ih.relation v n
    have hs n := (source_pair (F := fun i => (w i).field) (G := fun i => (u i).field)
      hf ih.fields n).1
    have h1 i : (step r (t i) (k*e) 0 0 (f i) (u i)).early = 0 := by
      simp only [step,u,ih.zero₁,mass_nil]
    have h2 i : (step r (t i) (k*e) 0 0 (f i) (u i)).late = 0 := by
      simp only [step,u,ih.zero₂,mass_nil]
    refine ⟨h1,h2,hm,fun n => ?_,fun n => next_track (hm n) (hs n) r d⟩
    have h3 i : (step r (t i) (k*e) 0 0 (f i) (u i)).field n =
        star (echo r) * source (f i) (u i).field n := by
      change points (echo r) (t i) ((step r (t i) (k*e) 0 0 (f i) (u i)).early n)
        ((step r (t i) (k*e) 0 0 (f i) (u i)).late n) + _ = _
      rw [h1,h2]; simp [points]
    simp only [stage]
    change FieldPair T _ (fun i => (step r (t i) (k*e) 0 0 (f i) (u i)).field n)
    simp_rw [h3]
    exact next_pair (hm n) (hs n) r d

lemma pair_solution :
    Paired t T (k*e) (fun i => solution r (t i) (k*e) (-v) v (f i))
      (fun i => solution r (t i) (k*e) 0 0 (f i)) := by
  have hh := pair_stage d r hf v
  refine ⟨fun i => funext fun n => congrFun ((hh (n+1)).zero₁ i) n,
    fun i => funext fun n => congrFun ((hh (n+1)).zero₂ i) n,
    fun n => (hh (n+1)).masses n,fun n => (hh (n+1)).fields n,
    fun n => (hh (n+1)).relation n⟩

end Jets

namespace Jets
open Filters Asymptotics
variable {R : ℝ → ℝ} {r : Resolvent h R} {e k s v b E : ℝ} {t T a : ℕ → ℝ}
variable {f : ℕ → Density}

def tilt (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s E v : ℝ) (f : Density) :=
  exponent (intensity r B) s f (solution r s E (-v) v f)

def late (r : Resolvent h R) (s E v : ℝ) (f : Density) :=
  (solution r s E (-v) v f).late

def reduced (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s E v : ℝ) (f : Density) (n : ℕ) :=
  tilt B r s E v f n - late r s E v f n • delta (intensity r B) s - tilt B r s E 0 f n

lemma no_atoms (r : Resolvent h R) (s E : ℝ) (f : Density) :
    (solution r s E 0 0 f).early = 0 ∧ (solution r s E 0 0 f).late = 0 := by
  have hh j : (stage r s E 0 0 f j).early = 0 ∧ (stage r s E 0 0 f j).late = 0 := by
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih => simp only [stage,step,ih.1,ih.2,mass_nil,and_self]
  exact ⟨funext fun n => congrFun (hh (n+1)).1 n,funext fun n => congrFun (hh (n+1)).2 n⟩

omit [MeasurableSpace Ω] in
lemma tilt_zero (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s E : ℝ) (f : Density) (n : ℕ) :
    tilt B r s E 0 f n =
      pairOp (intensity r B) (source f (solution r s E 0 0 f).field n) := by
  simp only [tilt,neg_zero,exponent,(no_atoms r s E f).1,(no_atoms r s E f).2,
    Pi.zero_apply,zero_smul,zero_add]

omit [MeasurableSpace Ω] in
lemma reduced_eq (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s E v : ℝ) (f : Density) (n : ℕ) :
    let w := solution r s E (-v) v f
    let w' := solution r s E 0 0 f
    reduced B r s E v f n =
      (w.early n + w.late n) • (fun ω => intensity r B ω 0) +
        pairOp (intensity r B) (source f w.field n - source f w'.field n) := by
  intro w w'
  rw [reduced,tilt_zero,map_sub]
  funext ω
  simp only [tilt,late,exponent,delta,w,w',Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [IsProbabilityMeasure P]

lemma reduced_bound (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hf : Sized f) (v : ℝ) (n : ℕ) :
    Small T (fun i => lpNorm (reduced B r (t i) (k*e) v (f i) n) 256 P) ∧
    Bdd (fun i => late r (t i) (k*e) v (f i) n) ∧
    (n ≠ 1 → Bdd (fun i => lpNorm (tilt B r (t i) (k*e) 0 (f i) n) 256 P)) := by
  let F i := (solution r (t i) (k*e) (-v) v (f i)).field
  let G i := (solution r (t i) (k*e) 0 0 (f i)).field
  have hp := pair_solution d r hf v
  have hs := source_pair (F := F) (G := G) hf hp.fields n
  refine ⟨?_,(hp.masses n).right,fun hn => ?_⟩
  · simp_rw [reduced_eq]
    exact pair_error m (hp.masses n).sum hs.1.diff
  simp_rw [tilt_zero]
  apply (((Bdd.const 2).mul (hs.2 hn).mass₂).mul (Bdd.const
    (lpNorm (fun ω => intensity r B ω 0) 256 P))).le (fun _ => lpNorm_nonneg)
  exact fun i => pair_norm m _

end Jets

namespace Jets
open Filters

def dilate {A : Type*} [SMul ℝ A] (c : ℝ) (f : ℕ → A) (n : ℕ) := c^n • f n

lemma dilate_tail {A : Type*} [AddCommGroup A] [Module ℝ A] {m : A → A → A}
    (h : Bilinear m) (c : ℝ) (f : ℕ → A) (n : ℕ) :
    tail m (dilate c f) n = c^n • tail m f n := by
  have hh j l : positivePower m (dilate c f) j l = c^l • positivePower m f j l := by
    induction j generalizing l with
    | zero => rfl
    | succ j ih =>
      simp only [positivePower,conv,Finset.smul_sum,ih]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [dilate,h.first,h.second,smul_smul,← pow_add,Nat.add_sub_of_le (by omega)]
  simp only [tail,Finset.smul_sum,hh]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

lemma dilate_source (c : ℝ) (f : Density) (b : ℕ → Density) :
    source (c • f) (dilate c b) = dilate c (source f b) := by
  have h : -(dilate c b) = dilate c (-b) := funext fun i => (smul_neg _ _).symm
  funext n
  cases n with
  | zero => simp [dilate,source]
  | succ n =>
    rw [dilate,source,source,h,dilate_tail times_linear,dilate_tail times_linear,
      dilate,← smul_sub,times_linear.first,times_linear.second,smul_smul,← pow_succ',
      smul_sub,smul_add]
    by_cases hn : n = 0 <;> simp [hn]

variable {R : ℝ → ℝ} (r : Resolvent h R)

lemma dilate_fields (s E : ℝ) (c : ℝ) (f : Density) :
    (solution r s E 0 0 (c • f)).field = dilate c (solution r s E 0 0 f).field := by
  have he (g : Density) (n : ℕ) :
      (solution r s E 0 0 g).field n =
        star (echo r) * source g (solution r s E 0 0 g).field n := by
    have h := recursion r s E 0 0 g n
    obtain ⟨ha,hb,hf⟩ := h
    simp only [step] at ha hb hf
    rw [ha,hb,(no_atoms r s E g).1,(no_atoms r s E g).2] at hf
    simpa [points] using hf.symm
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [he,source_congr _ ih,dilate_source,dilate,dilate,he,mul_smul_comm]

omit [MeasurableSpace Ω] in
lemma tilt_dilate (B : Ω → ℝ → ℝ) (s E : ℝ) (c : ℝ) (f : Density) (n : ℕ) :
    tilt B r s E 0 (c • f) n = c^n • tilt B r s E 0 f n := by
  rw [tilt_zero,tilt_zero,dilate_fields,dilate_source,dilate,map_smul]

omit [MeasurableSpace Ω] in
lemma tilt_one (B : Ω → ℝ → ℝ) (s E v : ℝ) (f : Density) :
    tilt B r s E v f 1 =
      v • delta (intensity r B) s + pairOp (intensity r B) f := by
  obtain ⟨ha,hb,_⟩ := recursion r s E (-v) v f 1
  simp only [step,mass,tail_one,atom,ite_true,sub_self,mul_zero,add_zero] at ha hb
  have hz (g : Density) : times g 0 = 0 := by ext x; exact mul_zero _
  rw [tilt,exponent,← ha,← hb,source,tail_zero,tail_one,Pulse.solution_zero,sub_zero,sub_zero,hz]
  funext ω
  simp only [ite_true,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,delta]
  ring

end Jets

namespace Jets
namespace Path
variable {A : Type*} [AddCommGroup A] [Module ℝ A]

lemma factor {f : ℝ → A} (hf : Path f) :
    ∃ g : ℝ → A, Path g ∧ ∀ x, f x = f 0 + x • g x := by
  induction hf with
  | const a => exact ⟨fun _ => 0,.const _,fun _ => by simp⟩
  | @add f g _ _ ih jh =>
    obtain ⟨h,hh,he⟩ := ih
    obtain ⟨k,hk,hf⟩ := jh
    exact ⟨_,hh.add hk,fun x => by dsimp only; rw [he x,hf x,smul_add]; abel⟩
  | @param f h ih => exact ⟨f,h,fun x => by simp⟩

lemma inside {f : ℝ → A} (hf : Path f) (U : Submodule ℝ A) (hu : ∀ x, f x ∈ U) :
    ∃ g : ℝ → U, Path g ∧ ∀ x, (g x).val = f x := by
  obtain ⟨L,hL⟩ := (LinearMap.id : U →ₗ[ℝ] U).exists_extend
  exact ⟨_,hf.map L,fun x => congrArg Subtype.val (LinearMap.congr_fun hL (⟨f x,hu x⟩ : U))⟩

end Path

variable {A : Type*} [AddCommGroup A] [Module ℝ A]

/-- Sequences with an estimate preserved under bounded multipliers. -/
structure Stable (A : Type*) [AddCommGroup A] [Module ℝ A] where
  space : Submodule ℝ (ℕ → A)
  scale : ∀ {c f}, Bdd c → f ∈ space → (fun i => c i • f i) ∈ space

namespace Stable
variable (V : Stable A)

lemma eval {f : ℝ → V.space} (hf : Path f) {c : ℕ → ℝ} (hc : Bdd c) :
    (fun i => (f (c i)).val i) ∈ V.space := by
  induction hf with
  | const a => exact a.property
  | add _ _ ih jh => exact V.space.add_mem ih jh
  | param _ ih => exact V.scale hc ih

lemma linear {f : ℝ → ℕ → A} (hf : Path f) (hu : ∀ x, f x ∈ V.space) :
    ∃ g : ℝ → ℕ → A, (∀ c, Bdd c → (fun i => g (c i) i) ∈ V.space) ∧
      ∀ x i, f x i = f 0 i + x • g x i := by
  obtain ⟨F,hF,h⟩ := hf.inside V.space hu
  obtain ⟨G,hG,he⟩ := hF.factor
  refine ⟨fun x => (G x).val,fun _ hc => V.eval hG hc,fun x i => ?_⟩
  rw [← h x,← h 0]
  exact congrArg (fun y : V.space => y.val i) (he x)

lemma quadratic {f : ℝ → ℕ → A} (hf : Path f) (hu : ∀ x, f x ∈ V.space) :
    ∃ a : ℕ → A, ∃ g : ℝ → ℕ → A, (∀ c, Bdd c → (fun i => g (c i) i) ∈ V.space) ∧
      ∀ x i, f x i = f 0 i + x • a i + x^2 • g x i := by
  obtain ⟨F,hF,h⟩ := hf.inside V.space hu
  obtain ⟨G,hG,he⟩ := hF.factor
  obtain ⟨H,hH,hg⟩ := hG.factor
  refine ⟨(G 0).val,fun x => (H x).val,fun _ hc => V.eval hH hc,fun x i => ?_⟩
  have ht : F x = F 0 + x • G 0 + x^2 • H x := by
    rw [he x,hg x,smul_add,smul_smul,sq,add_assoc]
  rw [← h x,← h 0]
  exact congrArg (fun y : V.space => y.val i) ht

end Stable
end Jets

namespace Jets
open Filters

section
variable {A : Type*} [AddCommGroup A] [Module ℝ A] {m : A → A → A}

lemma Path.seq_smul {f : ℝ → ℕ → A} {c : ℝ → ℕ → ℝ}
    (hc : Path c) (hf : Path f) : Path (fun x i => c x i • f x i) := by
  apply hc.bilinear hf (fun u v i => u i • v i)
  · exact fun _ _ _ => funext fun _ => add_smul _ _ _
  · exact fun _ _ _ => funext fun _ => smul_add _ _ _
  · exact fun _ _ _ => funext fun _ => mul_smul _ _ _
  exact fun _ _ _ => funext fun _ => smul_comm _ _ _

lemma Bilinear.seq {f g : ℝ → ℕ → A} (hm : Bilinear m) (hf : Path f) (hg : Path g) :
    Path (fun x i => m (f x i) (g x i)) :=
  hf.bilinear hg (fun u v i => m (u i) (v i))
    (fun _ _ _ => funext fun _ => hm.left _ _ _)
    (fun _ _ _ => funext fun _ => hm.right _ _ _)
    (fun _ _ _ => funext fun _ => hm.first _ _ _)
    (fun _ _ _ => funext fun _ => hm.second _ _ _)

lemma Path.seq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℕ → A}
    (hf : ∀ j ∈ s, Path (f j)) : Path (fun x i => ∑ j ∈ s, f j x i) :=
  (Path.sum s hf).congr fun _ => funext fun _ => Finset.sum_apply _ _ _

lemma Bilinear.seq_tail {f : ℝ → ℕ → ℕ → A} (hm : Bilinear m)
    (hf : ∀ j, Path (fun x i => f x i j)) (n : ℕ) :
    Path (fun x i => tail m (f x i) n) := by
  have h j l : Path (fun x i => positivePower m (f x i) j l) := by
    induction j generalizing l with
    | zero => exact hf _
    | succ j ih =>
      simp only [positivePower,conv]
      exact Path.seq_sum _ (fun _ _ => hm.seq (hf _) (ih _))
  unfold tail
  exact Path.seq_sum _ (fun j _ => (Path.const _).smul (h _ _))

end

lemma seq_mass {a b : ℝ → ℕ → ℕ → ℝ} (e u : ℝ)
    (ha : ∀ n, Path (fun x i => a x i n)) (hb : ∀ n, Path (fun x i => b x i n)) (n : ℕ) :
    Path (fun x i => mass e u (a x i) (b x i) n) := by
  have hh := real_mul.seq_tail (f := fun x i j => e*a x i j + b x i j)
    (fun j => ((Path.const e).smul (ha j)).add (hb j)) n
  exact (Path.const (fun _ => atom u n)).add
    ((Path.const e⁻¹).smul ((real_mul.seq_tail hb n).sub hh))

lemma seq_source {b : ℝ → ℕ → ℕ → Density} {f : ℝ → ℕ → Density} (hf : Path f)
    (hb : ∀ n, Path (fun x i => b x i n)) (n : ℕ) :
    Path (fun x i => source (f x i) (b x i) n) := by
  have hn := times_linear.seq_tail (f := fun x i => -b x i) (fun j => (hb j).neg)
  cases n with
  | zero => exact .const 0
  | succ n =>
    have he : Path (fun x i => if n = 0 then f x i else 0) := by
      by_cases hh : n = 0
      · simpa only [hh,ite_true] using hf
      simp only [ite_eq_right hh]; exact .const _
    exact (he.add (times_linear.seq hf ((hn n).sub (hb n)))).sub (hn _)

end Jets

namespace Jets
open Filters

structure PathSeq (w : ℝ → ℕ → State) : Prop where
  early : ∀ n, Path (fun x i => (w x i).early n)
  late : ∀ n, Path (fun x i => (w x i).late n)
  field : ∀ n, Path (fun x i => (w x i).field n)

variable {R : ℝ → ℝ} {f : ℝ → ℕ → Density} {w : ℝ → ℕ → State}

lemma PathSeq.value (hw : PathSeq w) (t : ℕ → ℝ) (n : ℕ) :
    Path (fun x i => (w x i).atPoint (t i) n) :=
  (hw.field n).linear (fun g i => (g i).val (t i)) (fun _ _ => rfl) (fun _ _ => rfl)

lemma seq_solution (r : Resolvent h R) (t : ℕ → ℝ) (e u v : ℝ) (hf : Path f) :
    PathSeq (fun x i => solution r (t i) e u v (f x i)) := by
  have hs j : PathSeq (fun x i => stage r (t i) e u v (f x i) j) := by
    induction j with
    | zero => exact ⟨fun _ => .const 0,fun _ => .const 0,fun _ => .const 0⟩
    | succ j ih =>
      let w x i := stage r (t i) e u v (f x i) j
      have ha := seq_mass (a := fun x i => (w x i).early)
        (b := fun x i => (w x i).atPoint 0) e u ih.early (ih.value (fun _ => 0))
      have hb := seq_mass (a := fun x i => (w x i).late)
        (b := fun x i => (w x i).atPoint (t i)) e v ih.late (ih.value t)
      refine ⟨ha,hb,fun n => ?_⟩
      have hρ := seq_source (b := fun x i => (w x i).field) hf ih.field n
      exact (((ha n).seq_smul (.const (fun _ => pin (echo r) 0))).add
        ((hb n).seq_smul (.const (fun i => pin (echo r) (t i))))).add
        (hρ.linear (fun g i => star (echo r)*g i)
          (fun _ _ => funext fun _ => mul_add _ _ _)
          (fun c g => funext fun i => mul_smul_comm c (star (echo r)) (g i)))
  exact ⟨fun n => (hs (n+1)).early n,fun n => (hs (n+1)).late n,fun n => (hs (n+1)).field n⟩

omit [MeasurableSpace Ω] in
lemma seq_tilt (B : Ω → ℝ → ℝ) (r : Resolvent h R) (t : ℕ → ℝ) (e v : ℝ)
    (hf : Path f) (n : ℕ) : Path (fun x i => tilt B r (t i) e v (f x i) n) := by
  have hw := seq_solution r t e (-v) v hf
  have hρ := seq_source (b := fun x i => (solution r (t i) e (-v) v (f x i)).field)
    hf hw.field n
  exact (((hw.early n).seq_smul (.const (fun _ ω => intensity r B ω 0))).add
    ((hw.late n).seq_smul (.const (fun i ω => intensity r B ω (t i))))).add
    (hρ.linear (fun g i => pairOp (intensity r B) (g i))
      (fun _ _ => funext fun _ => map_add _ _ _)
      (fun c g => funext fun i => map_smul (pairOp (intensity r B)) c (g i)))

omit [MeasurableSpace Ω] in
lemma seq_reduced (B : Ω → ℝ → ℝ) (r : Resolvent h R) (t : ℕ → ℝ) (e v : ℝ)
    (hf : Path f) (n : ℕ) : Path (fun x i => reduced B r (t i) e v (f x i) n) :=
  ((seq_tilt B r t e v hf n).sub (((seq_solution r t e (-v) v hf).late n).seq_smul
    (.const (fun i => delta (intensity r B) (t i))))).sub (seq_tilt B r t e 0 hf n)

end Jets

namespace Jets
open Asymptotics Filters

structure Order (P : Measure Ω) (p : ENNReal) (F : ℕ → Ω → ℝ) (T : ℕ → ℝ) : Prop where
  mem : ∀ i, MemLp (F i) p P
  bound : (fun i => lpNorm (F i) p P) =O[atTop] T

namespace Order
variable {p q r : ENNReal} {F G : ℕ → Ω → ℝ} {T U c : ℕ → ℝ}

lemma congr (h : Order P p F T) (he : ∀ i, F i = G i) : Order P p G T :=
  (funext he) ▸ h

lemma trans (h : Order P p F T) (ht : T =O[atTop] U) : Order P p F U :=
  ⟨h.mem,h.bound.trans ht⟩

lemma zero (P : Measure Ω) (p : ENNReal) (T : ℕ → ℝ) :
    Order P p (fun _ => 0) T :=
  ⟨fun _ => MemLp.zero,isBigO_of_le _ (fun _ => by simp)⟩

lemma add (h : Order P p F T) (h' : Order P p G T) (hp : 1 ≤ p) :
    Order P p (fun i => F i+G i) T := by
  refine ⟨fun i => (h.mem i).add (h'.mem i),IsBigO.trans ?_ (h.bound.add h'.bound)⟩
  exact IsBigO.of_norm_le fun i => by
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg]
    exact lpNorm_add_le (h.mem i) hp

lemma neg (h : Order P p F T) : Order P p (fun i => -F i) T :=
  ⟨fun i => (h.mem i).neg,by simp only [lpNorm_neg]; exact h.bound⟩

lemma sub (h : Order P p F T) (h' : Order P p G T) (hp : 1 ≤ p) :
    Order P p (fun i => F i-G i) T := by
  simpa only [sub_eq_add_neg] using h.add h'.neg hp

lemma scale (h : Order P p F T) (hc : c =O[atTop] U) :
    Order P p (fun i => c i • F i) (fun i => U i * T i) := by
  refine ⟨fun i => (h.mem i).const_mul (c i),?_⟩
  simp only [lpNorm_const_smul]
  have hc' : (fun i => (‖c i‖₊ : ℝ)) =O[atTop] U :=
    (isBigO_of_le _ fun i => by simp).trans hc
  exact hc'.mul h.bound

lemma bdd_scale (h : Order P p F T) (hc : Bdd c) :
    Order P p (fun i => c i • F i) T := by
  simpa only [one_mul] using h.scale hc

lemma mul [p.HolderTriple q r] (hf : Order P p F T) (hg : Order P q G U) :
    Order P r (fun i => F i*G i) (fun i => T i * U i) := by
  refine ⟨fun i => (hf.mem i).mul (hg.mem i),IsBigO.trans ?_ (hf.bound.mul hg.bound)⟩
  exact IsBigO.of_norm_le fun i => by
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg]
    exact holder_real (hf.mem i) (hg.mem i)

lemma lower [IsProbabilityMeasure P] (h : Order P p F T) (hq : q ≤ p) : Order P q F T := by
  refine ⟨fun i => (h.mem i).mono_exponent hq,IsBigO.trans ?_ h.bound⟩
  exact IsBigO.of_norm_le fun i => by
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg]
    exact ENNReal.toReal_mono (h.mem i).ne (eLpNorm_le_eLpNorm_of_exponent_le hq)

lemma integral [IsProbabilityMeasure P] (h : Order P p F T) (hp : 1 ≤ p) :
    (fun i => ∫ ω, F i ω ∂P) =O[atTop] T := by
  have hi := h.lower hp
  apply IsBigO.trans _ hi.bound
  apply IsBigO.of_norm_le
  intro i
  rw [lpNorm_one_eq_integral_norm (hi.mem i).aestronglyMeasurable]
  exact norm_integral_le_integral_norm _

def stable (P : Measure Ω) (p : ENNReal) (hp : 1 ≤ p) (T : ℕ → ℝ) : Stable (Ω → ℝ) where
  space := {
    carrier := {F | Order P p F T}
    zero_mem' := zero P p T
    add_mem' := fun {_ _} h h' => Order.add h h' hp
    smul_mem' := fun c _ h => Order.bdd_scale h (Bdd.const c) }
  scale hc h := Order.bdd_scale h hc

end Order
end Jets

namespace Jets
open Filters Asymptotics

def rate (T : ℕ → ℝ) (m : ℕ) (i : ℕ) := 1 / cutoff (T i) ^ m

variable {T : ℕ → ℝ} {m n : ℕ} {p : ENNReal} {F G : ℕ → Ω → ℝ}

lemma rate_add (T : ℕ → ℝ) (m n i : ℕ) :
    rate T m i * rate T n i = rate T (m+n) i := by simp [rate,pow_add,mul_comm]

lemma rate_zero (T : ℕ → ℝ) : rate T 0 = fun _ => 1 := by ext; simp [rate]

lemma rate_pow (T : ℕ → ℝ) (m n : ℕ) : (fun i => rate T m i ^ n) = rate T (m*n) := by
  ext; simp [rate,pow_mul]

lemma rate_le (ht : Tendsto T atTop (𝓝 0)) (hp : ∀ i, 0 < T i) (h : n ≤ m) :
    rate T m =O[atTop] rate T n := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [(cutoff_tendsto hp ht).eventually (eventually_ge_atTop 1)] with i hi
  have hh := cutoff_pos (hp i)
  rw [Real.norm_eq_abs,rate,rate,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hi h)

lemma root_eq (hp : ∀ i, 0 < T i) : (fun i => √(T i)) = rate T 80 :=
  funext fun i => cutoff_sqrt (hp i)

lemma total_rate (hp : ∀ i, 0 < T i) : T = rate T 160 := by
  ext i
  rw [rate,cutoff_eq (hp i),one_div,inv_inv]

lemma rate_pos (hp : ∀ i, 0 < T i) (n i : ℕ) : 0 < rate T n i := by
  have := cutoff_pos (hp i)
  unfold rate
  positivity

def Test (T : ℕ → ℝ) (f : ℕ → Density) :=
  (fun i => Density.size (f i)) =O[atTop] rate T 77

def large (T : ℕ → ℝ) (f : ℕ → Density) (i : ℕ) := (rate T 77 i)⁻¹ • f i

lemma Test.large_sized {f : ℕ → Density} (h : Test T f) (hp : ∀ i, 0 < T i) :
    Sized (large T f) := by
  obtain ⟨C,hc⟩ := isBigO_iff.mp h
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [hc] with i hi
  have hu := rate_pos hp 77 i
  rw [Real.norm_eq_abs,abs_of_nonneg (Density.size_nn _),Real.norm_eq_abs,abs_of_pos hu] at hi
  rw [Real.norm_eq_abs,abs_of_nonneg (Density.size_nn _),norm_one,mul_one,large,size_smul,
    abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu,mul_comm]
  exact hi

lemma large_eq (hp : ∀ i, 0 < T i) (f : ℕ → Density) (i : ℕ) :
    rate T 77 i • large T f i = f i := smul_inv_smul₀ (rate_pos hp _ _).ne' _

def scalarSpace (T : ℕ → ℝ) : Stable ℝ where
  space := {
    carrier := {f | f =O[atTop] T}
    zero_mem' := isBigO_of_le _ fun _ => by simp
    add_mem' := fun {_ _} h h' => IsBigO.add h h'
    smul_mem' := fun c _ h => IsBigO.const_mul_left h c }
  scale := by
    intro c f hc hf
    change (fun i => c i * f i) =O[atTop] T
    simpa only [one_mul] using IsBigO.mul hc (show f =O[atTop] T from hf)

lemma Order.scaled (h : Order P p F (rate T n)) (m : ℕ) :
    Order P p (fun i => rate T m i • F i) (rate T (m+n)) := by
  simpa only [rate_add] using h.scale (isBigO_refl (rate T m) atTop)

end Jets

namespace Jets
open Asymptotics Filters
variable {T : ℕ → ℝ}

lemma rate_bdd (ht : Tendsto T atTop (𝓝 0)) (hp : ∀ i, 0 < T i) (n : ℕ) :
    Bdd (rate T n) := by simpa only [Bdd,rate_zero] using rate_le ht hp (Nat.zero_le n)

lemma scalar_change {F : ℝ → ℕ → ℝ} {c : ℕ → ℝ} (h : Path F) (hf : ∀ x, Bdd (F x))
    (hc : Bdd c) : (fun i => F (c i) i - F 0 i) =O[atTop] c := by
  obtain ⟨g,hg,he⟩ := (scalarSpace (fun _ => 1)).linear h hf
  have hu : Bdd (fun i => g (c i) i) := hg c hc
  have hv := (isBigO_refl c atTop).mul hu
  simp only [mul_one] at hv
  apply hv.congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; rw [he (c i),add_sub_cancel_left]; rfl

lemma order_change {F : ℝ → ℕ → Ω → ℝ} {c : ℕ → ℝ} (h : Path F)
    (hf : ∀ x, Order P 256 (F x) T) (hc : Bdd c) :
    Order P 256 (fun i => F (c i) i - F 0 i) (fun i => c i * T i) := by
  obtain ⟨g,hg,he⟩ := (Order.stable P 256 (by norm_num) T).linear h hf
  have hu : Order P 256 (fun i => g (c i) i) T := hg c hc
  exact (hu.scale (isBigO_refl c atTop)).congr (fun i => by rw [he (c i),add_sub_cancel_left])

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k s v b E : ℝ} {t a : ℕ → ℝ}
variable {f : ℕ → Density} {n : ℕ}

lemma Sized.scale_const (hf : Sized f) (c : ℝ) : Sized (fun i => c • f i) := by
  simp only [Sized,size_smul]; exact (Bdd.const _).mul hf

lemma Regime.positive (d : Regime R k e t T a) (i : ℕ) : 0 < T i := (d.pos i).trans_le (d.le i)

variable [IsProbabilityMeasure P]

lemma reduced_order (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hs : ∀ i, RateTime P B (t i)) (hf : Sized f) (v : ℝ) (n : ℕ) :
    Order P 256 (fun i => reduced B r (t i) (k*e) v (f i) n) (rate T 80) := by
  refine ⟨fun i => ?_,?_⟩
  · exact ((exponent_lp m (hs i) _ _ n).sub ((m.increment_lp (hs i)).const_mul _)).sub
      (exponent_lp m (hs i) _ _ n)
  rw [← root_eq d.positive]
  exact (reduced_bound d m hf v n).1

lemma regular_order (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hs : ∀ i, RateTime P B (t i)) (hf : Test T f) (hn : n ≠ 1) :
    Order P 256 (fun i => tilt B r (t i) (k*e) 0 (f i) n) (rate T (77*n)) := by
  have hu := (reduced_bound d m (hf.large_sized d.positive) 0 n).2.2 hn
  have hv : Order P 256 (fun i => tilt B r (t i) (k*e) 0 (large T f i) n) (rate T 0) :=
    ⟨fun i => exponent_lp m (hs i) _ _ n,by rw [rate_zero]; exact hu⟩
  have hh := hv.scaled (77*n)
  rw [Nat.add_zero] at hh
  apply hh.congr
  intro i
  rw [← rate_pow,← tilt_dilate,large_eq d.positive]

lemma late_change (d : Regime R k e t T a) (r : Resolvent h R) (hf : Test T f) (v : ℝ) (n : ℕ) :
    (fun i => late r (t i) (k*e) v (f i) n - late r (t i) (k*e) v 0 n) =O[atTop] rate T 77 := by
  let F (x : ℝ) i := x • large T f i
  have hF : Path F := (Path.const (large T f)).param
  have h := (seq_solution r t (k*e) (-v) v hF).late n
  have hv x := (pair_solution d r ((hf.large_sized d.positive).scale_const x) v).masses n
  have hh := scalar_change h (fun x => (hv x).right) (rate_bdd d.small d.positive 77)
  simpa only [F,large_eq d.positive,zero_smul,late] using hh

lemma reduced_change (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hs : ∀ i, RateTime P B (t i)) (hf : Test T f) (v : ℝ) (n : ℕ) :
    Order P 256 (fun i => reduced B r (t i) (k*e) v (f i) n -
      reduced B r (t i) (k*e) v 0 n) (rate T 157) := by
  let F (x : ℝ) i := x • large T f i
  have hF : Path F := (Path.const (large T f)).param
  have hu := order_change (seq_reduced B r t (k*e) v hF n)
    (fun x => reduced_order d m hs ((hf.large_sized d.positive).scale_const x) v n)
    (rate_bdd d.small d.positive 77)
  simpa only [F,large_eq d.positive,zero_smul,rate_add] using hu

end Jets

namespace Jets
open Filters Asymptotics

def ideal (X : Ω → ℝ → ℝ) (s k e : ℝ) (f : Density) (n : ℕ) :=
  leader X s k e n + if n = 1 then pairOp X f else 0

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k s v b E : ℝ} {t T a : ℕ → ℝ}
variable {f : ℕ → Density} {n : ℕ}

omit [MeasurableSpace Ω] in
lemma ideal_one (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s k e : ℝ) (f : Density) :
    tilt B r s (k*e) e⁻¹ f 1 = ideal (intensity r B) s k e f 1 := by
  rw [tilt_one,ideal,leader,Formal.w_one,one_div,ite_eq_left rfl]

omit [MeasurableSpace Ω] in
lemma ideal_zero (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s k e : ℝ) (f : Density) :
    tilt B r s (k*e) e⁻¹ f 0 = ideal (intensity r B) s k e f 0 := by
  obtain ⟨ha,hb,_⟩ := recursion r s (k*e) (-e⁻¹) e⁻¹ f 0
  rw [tilt,exponent,← ha,← hb,ideal,leader,Formal.w_zero]
  simp [step,mass,atom,tail_zero,source]

omit [MeasurableSpace Ω] in
lemma tilt_null (B : Ω → ℝ → ℝ) (r : Resolvent h R) (s E : ℝ) {n : ℕ} (hn : 0 < n) :
    tilt B r s E 0 0 n = 0 := by
  simpa [zero_pow hn.ne'] using tilt_dilate r B s E 0 0 n

variable [IsProbabilityMeasure P]

lemma tilt_error (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hs : ∀ i, RateTime P B (t i)) (hf : Test T f)
    {p : ENNReal} (h1 : 1 ≤ p) (hp : p ≤ 256) {l : ℕ} (hl : l ≤ 77)
    (hd : Order P p (fun i => delta (intensity r B) (t i)) (rate T l)) (n : ℕ) :
    Order P p (fun i => tilt B r (t i) (k*e) e⁻¹ (f i) n -
      ideal (intensity r B) (t i) k e (f i) n) (rate T (77+l)) := by
  rcases lt_or_ge n 2 with hn|hn
  · interval_cases n <;> simp only [ideal_one,ideal_zero,sub_self] <;> exact .zero _ _ _
  have hz := d.positive
  let X := intensity r B
  have h0 : Order P 256 (fun i => tilt B r (t i) (k*e) e⁻¹ 0 n -
      leader X (t i) k e n) T := by
    have H := pure_near m hs d.limit d.pos d.factor d.height (d.pure r) n
    exact ⟨fun i => (H.left i).sub (H.right i),H.bound⟩
  have h2 := (reduced_change d m hs hf e⁻¹ n).lower hp
  have h3 := hd.scale (late_change d r hf e⁻¹ n)
  simp_rw [rate_add] at h3
  have h4 := (regular_order d m hs hf (show n ≠ 1 by omega)).lower hp
  have hr : T =O[atTop] rate T (77+l) := by
    conv_lhs => rw [total_rate hz]
    exact rate_le d.small hz (by omega)
  have hh := (((h0.lower hp).trans hr).add (h2.trans (rate_le d.small hz (by omega))) h1).add h3 h1
  apply (hh.add (h4.trans (rate_le d.small hz (by omega))) h1).congr
  intro i
  simp only [reduced,ideal,ite_eq_right (by omega : n ≠ 1),tilt_null B r _ _ (by omega : 0 < n),
    sub_smul,X]
  abel

end Jets

namespace Jets
open Filters Asymptotics

def ModAffine (U : ℕ → ℝ) (F : ℝ → ℕ → ℝ) :=
  ∃ a b : ℕ → ℝ, ∀ x, (fun i => F x i - (a i+x*b i)) =O[atTop] U

namespace ModAffine
variable {U : ℕ → ℝ} {F G : ℝ → ℕ → ℝ}

lemma congr (hf : ModAffine U F) (he : ∀ x i, F x i = G x i) : ModAffine U G :=
  (funext fun x => funext (he x)) ▸ hf

lemma sub (hf : ModAffine U F) (hg : ModAffine U G) :
    ModAffine U (fun x i => F x i - G x i) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,h'⟩ := hg
  refine ⟨a-c,b-d,fun x => ?_⟩
  apply ((h x).sub (h' x)).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by simp only [Pi.sub_apply]; ring

lemma add_error (hf : ModAffine U F) (hg : ∀ x, G x =O[atTop] U) :
    ModAffine U (fun x i => F x i + G x i) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a,b,fun x => ?_⟩
  apply ((h x).add (hg x)).congr' _ (EventuallyEq.rfl)
  exact Eventually.of_forall fun i => by dsimp only; ring

end ModAffine

lemma affine_scale {T : ℕ → ℝ} {F : ℝ → ℕ → ℝ} (h : Path F)
    (ht : Tendsto T atTop (𝓝 0)) (hp : ∀ i, 0 < T i)
    (hf : ∀ x, F x =O[atTop] rate T 80) :
    ModAffine (rate T 220) (fun y i => F (y * rate T 77 i) i) := by
  obtain ⟨a,g,hg,he⟩ := (scalarSpace (rate T 80)).quadratic h hf
  refine ⟨F 0,fun i => rate T 77 i * a i,fun y => ?_⟩
  have hc := (Bdd.const y).mul (rate_bdd ht hp 77)
  have hu : (fun i => g (y*rate T 77 i) i) =O[atTop] rate T 80 := hg _ hc
  have h1 := ((isBigO_refl (rate T 154) atTop).mul hu).const_mul_left (y^2)
  simp_rw [rate_add] at h1
  apply (h1.trans (rate_le ht hp (by decide : 220 ≤ 154+80))).congr' _ (EventuallyEq.rfl)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [he (y * rate T 77 i),show rate T 154 i = rate T 77 i * rate T 77 i by rw [rate_add]]
  simp only [smul_eq_mul]
  ring

lemma Path.expect {F : ℝ → ℕ → Ω → ℝ} (hf : Path F)
    (hi : ∀ x i, Integrable (F x i) P) : Path (fun x i => ∫ ω, F x i ω ∂P) := by
  obtain ⟨L,hL⟩ := exists_linear_integral P
  exact (hf.linear (fun g i => L (g i)) (fun _ _ => funext fun _ => map_add _ _ _)
    (fun c g => funext fun i => map_smul L c (g i))).congr
    fun x => funext fun i => hL _ (hi x i)

end Jets

namespace Jets
open Filters Asymptotics

def line (f g : ℕ → Density) (y : ℝ) (i : ℕ) := f i + y • g i

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k s b : ℝ} {t T a : ℕ → ℝ}
variable {f g : ℕ → Density} {n : ℕ}

lemma Test.line_test (hf : Test T f) (hg : Test T g) (y : ℝ) : Test T (line f g y) := by
  apply IsBigO.trans _ (IsBigO.add hf (IsBigO.const_mul_left hg |y|))
  apply IsBigO.of_norm_le
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (Density.size_nn _),← size_smul]
  exact Density.triangle _ _

variable [IsProbabilityMeasure P]

lemma mean_reduced (m : Model P B r (k*e) b) (hs : RateTime P B s)
    (f : Density) (n : ℕ) :
    (∫ ω, tilt B r s (k*e) e⁻¹ f n ω ∂P) =
      (∫ ω, reduced B r s (k*e) e⁻¹ f n ω ∂P) + ∫ ω, tilt B r s (k*e) 0 f n ω ∂P := by
  have hi (v : ℝ) : Integrable (tilt B r s (k*e) v f n) P :=
    (exponent_lp m hs _ _ n).integrable (by norm_num)
  have hj := (m.increment_lp hs).integrable (by norm_num)
  have hd : (∫ ω, delta (intensity r B) s ω ∂P) = 0 := by
    obtain ⟨h0,ha⟩ := m.mean.endpoint _ m.start
    obtain ⟨h1,hb⟩ := m.mean.endpoint _ hs
    unfold delta
    rw [integral_sub h1 h0,hb,ha,sub_self]
  let c := late r s (k*e) e⁻¹ f n
  rw [reduced,integral_sub' ((hi _).sub (hj.smul c)) (hi 0),
    integral_sub' (hi _) (hj.smul c)]
  simp only [Pi.smul_apply,integral_smul,hd,smul_zero]
  ring

lemma mean_mod (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hs : ∀ i, RateTime P B (t i)) (hf : Test T f) (hg : Test T g)
    (hn : 3 ≤ n) :
    ModAffine (rate T 220) (fun y i => ∫ ω, tilt B r (t i) (k*e) e⁻¹ (line f g y i) n ω ∂P) := by
  let G := large T g
  have hp := d.positive
  have hF : Path (line f G) := (Path.const f).add (Path.const G).param
  have hu (x : ℝ) : Sized (line f G x) :=
    Sized.add (IsBigO.trans hf (rate_bdd d.small hp 77)) ((hg.large_sized hp).scale_const x)
  have hh x := reduced_order d m hs (hu x) e⁻¹ n
  have hpath := (seq_reduced B r t (k*e) e⁻¹ hF n).expect
    (fun x i => ((hh x).mem i).integrable (by norm_num))
  have hc := affine_scale hpath d.small hp (fun x => (hh x).integral (by norm_num))
  have hreg y := ((regular_order d m hs (hf.line_test hg y) (show n ≠ 1 by omega)).integral
    (by norm_num)).trans (rate_le d.small hp (by omega : 220 ≤ 77*n))
  apply (hc.add_error hreg).congr
  intro y i
  rw [mean_reduced m (hs i)]
  simp only [line,G,mul_smul,large_eq hp]

end Jets

namespace Jets
open Asymptotics Filters

lemma interp256 [IsProbabilityMeasure P] {X : Ω → ℝ} (hx : MemLp X 256 P) :
    lpNorm X (256/122) P ≤
      lpNorm X 2 P ^ (19/20:ℝ) * lpNorm X 256 P ^ (1/20:ℝ) := by
  let Y (a : ℝ) (ω : Ω) := ‖X ω‖ ^ a
  have he (a : ℝ) (p : ENNReal) (ha : 0 < a) :
      eLpNorm (Y a) p P = eLpNorm X (p * ENNReal.ofReal a) P ^ a :=
    eLpNorm_norm_rpow _ hx.aestronglyMeasurable ha
  have h1 : eLpNorm (Y (19/20)) (40/19) P = eLpNorm X 2 P ^ (19/20:ℝ) := by
    rw [he _ _ (by norm_num)]
    congr 2
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]
  have h2 : eLpNorm (Y (1/20)) 5120 P = eLpNorm X 256 P ^ (1/20:ℝ) := by
    rw [he _ _ (by norm_num)]
    congr 2
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]
  have h3 : Y (19/20) * Y (1/20) = fun ω => ‖X ω‖ := by
    ext ω
    simp only [Pi.mul_apply,Y]
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  have hy : MemLp (Y (19/20)) (40/19) P := by
    rw [memLp_iff,h1]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hx.mono_exponent (by norm_num)).ne
  have hz : MemLp (Y (1/20)) 5120 P := by
    rw [memLp_iff,h2]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne
  have hh : ENNReal.HolderTriple (40/19) 5120 (5120/2433) := by
    constructor
    norm_num [ENNReal.inv_div]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  have h := holder_real hy hz (r := 5120/2433)
  rw [h3,lpNorm_norm hx.aestronglyMeasurable] at h
  apply le_trans _ (h.trans_eq ?_)
  · exact ENNReal.toReal_mono (hx.mono_exponent (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_div] : (5120:ENNReal)/2433 ≤ 256)).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp; norm_num [ENNReal.toReal_div]))
  unfold lpNorm
  rw [h1,h2,ENNReal.toReal_rpow,ENNReal.toReal_rpow]

end Jets

namespace Jets
open Filters Asymptotics

def grade (n : ℕ) := (256:ENNReal)/n

lemma grade_one : grade 1 = 256 := by simp [grade]

lemma grade_ok {n : ℕ} (hn : n ≤ 256) : 1 ≤ grade n := grade_ge hn

lemma grade_add (j k : ℕ) : (grade j).HolderTriple (grade k) (grade (j+k)) := by
  constructor
  simp only [grade,Nat.cast_add,ENNReal.inv_div (.inr (by norm_num : (256:ENNReal) ≠ ⊤))
    (.inr (by norm_num : (256:ENNReal) ≠ 0)),ENNReal.add_div]

variable {F G : ℕ → Ω → ℝ} {T U : ℕ → ℝ} {n m : ℕ}

lemma Order.times (hf : Order P (grade n) F T) (hg : Order P (grade m) G U) :
    Order P (grade (n+m)) (fun i => F i * G i) (fun i => T i*U i) :=
  letI := grade_add n m
  hf.mul hg

lemma Order.interp [IsProbabilityMeasure P] (ht : Tendsto T atTop (𝓝 0)) (hp : ∀ i, 0 < T i)
    (h1 : Order P 2 F (rate T n)) (h2 : Order P 256 F (fun _ => 1)) (hm : 20*m ≤ 19*n) :
    Order P (grade 122) F (rate T m) := by
  have h : grade 122 = 256/122 := by norm_num [grade]
  rw [h]
  have hl : (256:ENNReal)/122 ≤ 256 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  refine ⟨fun i => (h2.mem i).mono_exponent hl,?_⟩
  have ha := h1.bound.rpow (by norm_num : (0:ℝ) ≤ 19/20)
    (Eventually.of_forall fun i => (rate_pos hp _ i).le)
  have hb := h2.bound.rpow (by norm_num : (0:ℝ) ≤ 1/20)
    (Eventually.of_forall fun i => zero_le_one)
  have hc := ha.mul hb
  simp only [Real.one_rpow,mul_one] at hc
  apply IsBigO.trans _ (hc.trans ?_)
  · exact IsBigO.of_norm_le fun i => by
      rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg]; exact interp256 (h2.mem i)
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [(cutoff_tendsto hp ht).eventually (eventually_ge_atTop 1)] with i hi
  have hi' := cutoff_pos (hp i)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (rate_pos hp _ i).le _)]
  unfold rate
  rw [one_div,one_div,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  apply Real.rpow_le_rpow_of_exponent_le hi
  have he : (20:ℝ)*m ≤ 19*n := by exact_mod_cast hm
  linarith

end Jets

namespace Jets
open Asymptotics

variable {F G H K : ℕ → Ω → ℝ} {T M A D : ℕ → ℝ} {p j : ℕ}

lemma Order.sum {q : ENNReal} {ι : Type*} (u : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (hq : 1 ≤ q) (h : ∀ i ∈ u, Order P q (X i) T) :
    Order P q (fun n => ∑ i ∈ u, X i n) T := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero _ _ _
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hq

/-- Estimate one factor and the cost of replacing that factor. -/
structure Factor (P : Measure Ω) (p : ℕ) (M A D : ℕ → ℝ) (F G : ℕ → Ω → ℝ) : Prop where
  base : Order P (grade 1) F M
  other : Order P (grade 1) G M
  left : Order P (grade p) F A
  right : Order P (grade p) G A
  diff : Order P (grade p) (fun i => F i - G i) D

/-- A product of j+2 factors, charging two factors at the stronger rate. -/
structure Product (P : Measure Ω) (p : ℕ) (M A D : ℕ → ℝ) (j : ℕ)
    (F G : ℕ → Ω → ℝ) : Prop where
  base : Order P (grade (p+j+1)) G (fun i => A i*M i^(j+1))
  diff : Order P (grade (p+p+j)) (fun i => F i - G i) (fun i => D i*A i*M i^j)

namespace Factor

lemma two (h : Factor P p M A D F G) (h' : Factor P p M A D H K)
    (hp : p+p ≤ 256) :
    Product P p M A D 0 (fun i => F i*H i) (fun i => G i*K i) := by
  constructor
  · simpa only [Nat.add_zero,Nat.zero_add,pow_one] using h.right.times h'.other
  have ha := h.diff.times h'.right
  have hb := h.left.times h'.diff
  simp_rw [mul_comm (A _) (D _)] at hb
  simp only [Nat.add_zero,pow_zero,mul_one]
  apply (ha.add hb (grade_ok hp)).congr
  intro i
  ring

lemma more (h : Factor P p M A D F G) (h' : Product P p M A D j H K)
    (hp : p+p+j+1 ≤ 256) :
    Product P p M A D (j+1) (fun i => F i*H i) (fun i => G i*K i) := by
  constructor
  · have hu := h'.base.times h.other
    rw [show p+(j+1)+1=p+j+1+1 by omega]
    simp_rw [mul_assoc (A _),← pow_succ] at hu
    apply hu.congr
    exact fun _ => mul_comm _ _
  have ha := h.diff.times h'.base
  have hb := h'.diff.times h.base
  rw [show p+(p+j+1)=p+p+(j+1) by omega] at ha
  rw [show p+p+j+1=p+p+(j+1) by omega] at hb
  simp only [← mul_assoc] at ha
  simp_rw [mul_assoc (D _ * A _),← pow_succ] at hb
  apply (ha.add hb (grade_ok (by omega))).congr
  intro i
  ring

end Factor
end Jets

namespace Jets
open Asymptotics

variable {T M A D : ℕ → ℝ} {p j n : ℕ}

lemma Product.sum {ι : Type*} (u : Finset ι) {F G : ι → ℕ → Ω → ℝ}
    (hp : 1 ≤ p) (hj : p+p+j ≤ 256)
    (h : ∀ l ∈ u, Product P p M A D j (F l) (G l)) :
    Product P p M A D j (fun i => ∑ l ∈ u, F l i) (fun i => ∑ l ∈ u, G l i) := by
  refine ⟨Order.sum _ (grade_ok (by omega)) (fun l hl => (h l hl).base),?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact Order.sum _ (grade_ok hj) fun l hl => (h l hl).diff

variable {F G : ℕ → ℕ → Ω → ℝ}

lemma Factor.power (h : ∀ n, Factor P p M A D (fun i => F i n) (fun i => G i n))
    (hp : 1 ≤ p) (hj : p+p+j ≤ 256) (n : ℕ) :
    Product P p M A D j (fun i => positivePower (· * ·) (F i) (j+1) n)
      (fun i => positivePower (· * ·) (G i) (j+1) n) := by
  induction j generalizing n with
  | zero =>
    simp only [positivePower,conv]
    exact Product.sum _ hp hj fun l _ => (h _).two (h _) (by omega)
  | succ j ih =>
    apply Product.sum (Finset.range (n-1))
      (F := fun l i => F i (l+1) * positivePower (· * ·) (F i) (j+1) (n-(l+1)))
      (G := fun l i => G i (l+1) * positivePower (· * ·) (G i) (j+1) (n-(l+1))) hp hj
    exact fun l _ => (h _).more (ih (by omega) _) (by omega)

lemma Factor.tail [IsProbabilityMeasure P]
    (h : ∀ n, Factor P p M A D (fun i => F i n) (fun i => G i n))
    (hp : 1 ≤ p) (hj : p+p+(n-2) ≤ 256)
    (ht : ∀ j, j+2 ≤ n → (fun i => D i * A i * M i ^ j) =O[atTop] T) :
    Order P 1 (fun i => Jets.tail (· * ·) (F i) n - Jets.tail (· * ·) (G i) n) T := by
  simp only [Jets.tail,← Finset.sum_sub_distrib,← smul_sub]
  apply Order.sum _ le_rfl
  intro j hl
  rw [Finset.mem_range] at hl
  have he := (Factor.power (F := F) (G := G) h hp
    (show p+p+j ≤ 256 by omega) n).diff
  exact ((he.lower (grade_ok (by omega))).trans (ht j (by omega))).bdd_scale (Bdd.const _)

end Jets

namespace Jets
open Filters Asymptotics

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k b : ℝ} {t T a M : ℕ → ℝ}
variable {f g : ℕ → Density} {n : ℕ} {X : Ω → ℝ → ℝ}

structure Setup (P : Measure Ω) (B : Ω → ℝ → ℝ) {h R : ℝ → ℝ} (r : Resolvent h R)
    (k e b : ℝ) (t T a : ℕ → ℝ) : Prop where
  reg : Regime R k e t T a
  model : Model P B r (k*e) b
  ends : ∀ i, RateTime P B (t i)
  second : Order P 2 (fun i => delta (intensity r B) (t i)) (rate T 80)

lemma ideal_bound {p : ENNReal} (hp : 1 ≤ p)
    (hd : Order P p (fun i => delta X (t i)) M)
    (hf : Order P p (fun i => pairOp X (f i)) M) (k e : ℝ) (n : ℕ) :
    Order P p (fun i => ideal X (t i) k e (f i) n) M := by
  have hh := hd.bdd_scale (Bdd.const (Formal.w k n / e))
  unfold ideal leader
  by_cases hn : n = 1
  · simp only [ite_eq_left hn]; exact hh.add hf hp
  simp only [ite_eq_right hn,add_zero]; exact hh

variable [IsProbabilityMeasure P]

namespace Setup

variable (d : Setup P B r k e b t T a)
include d

lemma high_delta : Order P 256 (fun i => delta (intensity r B) (t i)) (fun _ => 1) := by
  refine ⟨fun i => d.model.increment_lp (d.ends i),?_⟩
  exact ((isLittleO_one_iff ℝ).mpr (delta_small d.model d.ends d.reg.limit)).isBigO

lemma error256 (hf : Test T f) (n : ℕ) :
    Order P 256 (fun i => tilt B r (t i) (k*e) e⁻¹ (f i) n -
      ideal (intensity r B) (t i) k e (f i) n) (rate T 77) := by
  have h := d.high_delta
  rw [← rate_zero T] at h
  exact tilt_error d.reg d.model d.ends hf (by norm_num) le_rfl (by decide : 0 ≤ 77) h n

lemma high_factor (hf : Test T f) (hm : ∀ i, 1 ≤ M i)
    (hu : Order P 256 (fun i => pairOp (intensity r B) (f i)) M) (n : ℕ) :
    Factor P 1 M M (rate T 77)
      (fun i => -(tilt B r (t i) (k*e) e⁻¹ (f i) n))
      (fun i => -(ideal (intensity r B) (t i) k e (f i) n)) := by
  have ho : (fun _ => (1:ℝ)) =O[atTop] M := IsBigO.of_norm_le (fun i => by simpa using hm i)
  have hg := ideal_bound (by norm_num) (d.high_delta.trans ho) hu k e n
  have he := d.error256 hf n
  have hh := (he.trans (IsBigO.trans (rate_bdd d.reg.small d.reg.positive 77) ho)).add
    hg (by norm_num)
  simp only [sub_add_cancel] at hh
  rw [← grade_one] at hh hg he
  refine ⟨hh.neg,hg.neg,hh.neg,hg.neg,?_⟩
  exact he.neg.congr (fun _ => by abel)

lemma low_factor (hf : Test T f)
    (hu : Order P 256 (fun i => pairOp (intensity r B) (f i)) (fun _ => 1))
    (hv : Order P 2 (fun i => pairOp (intensity r B) (f i)) (rate T 80)) (n : ℕ) :
    Factor P 122 (fun _ => 1) (rate T 76) (rate T 146)
      (fun i => -(tilt B r (t i) (k*e) e⁻¹ (f i) n))
      (fun i => -(ideal (intensity r B) (t i) k e (f i) n)) := by
  have hh := d.high_factor hf (fun _ => le_rfl) hu n
  have hg := ideal_bound (by norm_num) d.second hv k e n
  have hd := d.second.trans (rate_le d.reg.small d.reg.positive (by decide : 77 ≤ 80))
  have he := tilt_error d.reg d.model d.ends hf (by norm_num) (by norm_num : (2:ENNReal) ≤ 256)
    (by decide : 77 ≤ 77) hd n
  have hm := (he.trans (rate_le d.reg.small d.reg.positive (by decide : 80 ≤ 77+77))).add
    hg (by norm_num)
  simp only [sub_add_cancel] at hm
  have h1 := hh.base
  have h2 := hh.other
  rw [grade_one] at h1 h2
  have hd' := (d.error256 hf n).trans (rate_bdd d.reg.small d.reg.positive 77)
  refine ⟨hh.base,hh.other,Order.interp d.reg.small d.reg.positive hm.neg h1 (by decide),
    Order.interp d.reg.small d.reg.positive hg.neg h2 (by decide),?_⟩
  exact (Order.interp d.reg.small d.reg.positive he hd' (by decide : 20*146 ≤ 19*(77+77))).neg.congr
    (fun _ => by abel)

end Setup
end Jets

namespace Jets
open Filters Asymptotics

def avgOp (P : Measure Ω) := (exists_linear_integral P).choose

lemma avgOp_eq {F : Ω → ℝ} (h : Integrable F P) : avgOp P F = ∫ ω, F ω ∂P :=
  (exists_linear_integral P).choose_spec F h

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k b : ℝ} {t T a M U : ℕ → ℝ}
variable {f g : ℕ → Density} {n : ℕ} {X : Ω → ℝ → ℝ}

lemma ModAffine.trans {F : ℝ → ℕ → ℝ} (hf : ModAffine T F) (h : T =O[atTop] U) :
    ModAffine U F := by
  obtain ⟨a,b,hf⟩ := hf
  exact ⟨a,b,fun x => (hf x).trans h⟩

lemma order_line {p : ENNReal} (hp : 1 ≤ p)
    (hf : Order P p (fun i => pairOp X (f i)) M)
    (hg : Order P p (fun i => pairOp X (g i)) M) (y : ℝ) :
    Order P p (fun i => pairOp X (line f g y i)) M := by
  simp only [line,map_add,map_smul]
  exact hf.add (hg.bdd_scale (Bdd.const y)) hp

def response (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R) (k e s : ℝ)
    (f : Density) (n : ℕ) :=
  avgOp P (tail (· * ·) (-ideal (intensity r B) s k e f) n)

def highRate (T M : ℕ → ℝ) (i : ℕ) := rate T 77 i * M i ^ 255

namespace Setup
variable [IsProbabilityMeasure P] (d : Setup P B r k e b t T a)
include d

lemma tail_mod (hf : Test T f) (hg : Test T g) (hn : 3 ≤ n) (hn' : n ≤ 256)
    (hu : rate T 220 =O[atTop] U)
    (hd : ∀ y, Order P 1 (fun i =>
      tail (· * ·) (-tilt B r (t i) (k*e) e⁻¹ (line f g y i)) n -
      tail (· * ·) (-ideal (intensity r B) (t i) k e (line f g y i)) n) U) :
    ModAffine U (fun y i => response P B r k e (t i) (line f g y i) n -
      coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ (line f g y i) n) := by
  have hm := (mean_mod d.reg d.model d.ends hf hg hn).trans hu
  apply (hm.add_error (fun y => (hd y).neg.integral le_rfl)).congr
  intro y i
  let Z := tilt B r (t i) (k*e) e⁻¹ (line f g y i)
  have hz (j : ℕ) : MemLp (Z j) 256 P := exponent_lp d.model (d.ends i) _ _ j
  unfold coeff response
  change _ = _ - ∫ ω, transform Z n ω ∂P
  rw [← avgOp_eq ((hz n).integrable (by norm_num)),← avgOp_eq (((hd y).neg.mem i).integrable le_rfl),
    ← avgOp_eq (transform_integrable hz hn')]
  simp only [transform,map_neg,map_sub,Z,tilt]
  ring

lemma low_mod (hf : Test T f) (hg : Test T g) (hn : 3 ≤ n) (hn' : n ≤ 5)
    (h1 : Order P 256 (fun i => pairOp (intensity r B) (f i)) (fun _ => 1))
    (h2 : Order P 256 (fun i => pairOp (intensity r B) (g i)) (fun _ => 1))
    (h3 : Order P 2 (fun i => pairOp (intensity r B) (f i)) (rate T 80))
    (h4 : Order P 2 (fun i => pairOp (intensity r B) (g i)) (rate T 80)) :
    ModAffine (rate T 220) (fun y i => response P B r k e (t i) (line f g y i) n -
      coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ (line f g y i) n) := by
  apply d.tail_mod hf hg hn (by omega) (isBigO_refl _ _)
  intro y
  apply Factor.tail (F := fun i => -tilt B r (t i) (k*e) e⁻¹ (line f g y i))
    (G := fun i => -ideal (intensity r B) (t i) k e (line f g y i))
    (d.low_factor (hf.line_test hg y) (order_line (by norm_num) h1 h2 y)
      (order_line (by norm_num) h3 h4 y)) (by decide) (by omega)
  intro j _
  simp only [one_pow,mul_one,rate_add]
  exact rate_le d.reg.small d.reg.positive (by decide)

lemma high_mod (hf : Test T f) (hg : Test T g) (hm : ∀ i, 1 ≤ M i)
    (h1 : Order P 256 (fun i => pairOp (intensity r B) (f i)) M)
    (h2 : Order P 256 (fun i => pairOp (intensity r B) (g i)) M) :
    ModAffine (highRate T M) (fun y i => response P B r k e (t i) (line f g y i) 256 -
      coeff P B r (t i) (k*e) (-e⁻¹) e⁻¹ (line f g y i) 256) := by
  have hu : rate T 220 =O[atTop] highRate T M := by
    apply (rate_le d.reg.small d.reg.positive (by decide : 77 ≤ 220)).trans
    exact isBigO_of_le _ fun i => by
      rw [highRate,norm_mul,norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ((hm i).trans (le_abs_self _)))
  apply d.tail_mod hf hg (by decide) (by decide) hu
  intro y
  apply Factor.tail (F := fun i => -tilt B r (t i) (k*e) e⁻¹ (line f g y i))
    (G := fun i => -ideal (intensity r B) (t i) k e (line f g y i))
    (d.high_factor (hf.line_test hg y) hm (order_line (by norm_num) h1 h2 y)) (by decide) (by decide)
  intro j hj
  apply isBigO_of_le
  intro i
  simp only [highRate,norm_mul,norm_pow]
  rw [mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ((hm i).trans (le_abs_self _)) (by omega))
    (norm_nonneg _)

end Setup
end Jets

namespace Formal
open PowerSeries

def expAt (F : PowerSeries ℝ) (n : ℕ) :=
  ∑ m ∈ Finset.range (n+1), (m.factorial : ℝ)⁻¹ * coeff n (F^m)

lemma expAt_tail {F : PowerSeries ℝ} (hf : constantCoeff F = 0) {n : ℕ} (hn : 0 < n) :
    expAt F n = coeff n F + Jets.tail (· * ·) (fun j => coeff j F) n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [expAt,Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [Nat.zero_add,pow_zero,pow_one,coeff_one,ite_eq_right (Nat.succ_ne_zero n),
      mul_zero,add_zero,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
    rw [add_comm]
    simp only [Jets.tail,Nat.add_sub_cancel,smul_eq_mul,pow_coeff hf]

lemma triangle_sum (f : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (n+1), ∑ j ∈ Finset.range (m+1), f j (m-j)) =
    ∑ j ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n-j+1), f j l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (n := n+1) (f := fun j => f j (n+1-j)),
      ← add_assoc,← Finset.sum_add_distrib,Finset.sum_range_succ (n := n+1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [show n+1-j = n-j+1 by omega,Finset.sum_range_succ (n := n-j+1)]
    simp

lemma expAt_shift (F : PowerSeries ℝ) (x : ℝ) (n : ℕ) :
    expAt (C x * X + F) n =
    ∑ j ∈ Finset.range (n+1), x^j / j.factorial * expAt F (n-j) := by
  let f (j l : ℕ) := x^j / j.factorial * ((l.factorial : ℝ)⁻¹ * coeff (n-j) (F^l))
  trans ∑ m ∈ Finset.range (n+1), ∑ j ∈ Finset.range (m+1), f j (m-j)
  · unfold expAt
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [add_pow,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hm hj
    have h : (m.choose j:ℝ) * j.factorial * (m-j).factorial = m.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m)
    have he : coeff n (X^j * F^(m-j)) = coeff (n-j) (F^(m-j)) := by
      simpa only [Nat.sub_add_cancel (by omega : j ≤ n)] using coeff_X_pow_mul (F^(m-j)) j (n-j)
    rw [mul_pow,← map_pow,mul_assoc (C _),coeff_mul_natCast,coeff_C_mul,he]
    unfold f
    field_simp
    linear_combination x^j * coeff (n-j) (F^(m-j)) * h
  rw [triangle_sum]
  simp only [f,expAt,Finset.mul_sum]

end Formal

namespace Jets
open Asymptotics

lemma polynomial_estimate {U : ℕ → ℝ} {n : ℕ} {c : ℕ → ℕ → ℝ}
    (h : ∀ x : ℝ, (fun i => ∑ j ∈ Finset.range (n+1), x^j * c j i) =O[atTop] U)
    {j : ℕ} (hj : j ≤ n) : c j =O[atTop] U := by
  let V := (scalarSpace U).space
  obtain ⟨L,hL⟩ := (LinearMap.id : V →ₗ[ℝ] V).exists_extend
  let A : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := LinearMap.id - V.subtype.comp L
  have ha (f : ℕ → ℝ) (hf : f ∈ V) : A f = 0 := by
    exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun hL (⟨f,hf⟩ : V))).symm
  have hz : A (c j) = 0 := by
    ext i
    let p : Polynomial ℝ := ∑ k ∈ Finset.range (n+1), Polynomial.C (A (c k) i) * Polynomial.X ^ k
    have hp : p = 0 := by
      apply Polynomial.funext
      intro x
      have hh := congrFun (ha (∑ k ∈ Finset.range (n+1), x^k • c k)
        (by rw [show (∑ k ∈ Finset.range (n+1), x^k • c k) = (fun i => ∑ k ∈ Finset.range (n+1), x^k * c k i) by ext i; simp]; exact h x)) i
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
      simpa only [p,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,mul_comm] using hh
    have hh := congrArg (fun p : Polynomial ℝ => p.coeff j) hp
    simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,hj] using hh
  have he : c j = (L (c j)).val := sub_eq_zero.mp hz
  rw [he]
  exact (L (c j)).property

end Jets

namespace Jets
open Asymptotics

lemma ModAffine.extract {U : ℕ → ℝ} {n j : ℕ} {c : ℕ → ℕ → ℝ}
    {F : ℝ → ℕ → ℝ} {a : ℕ → ℝ} (h : ModAffine U F)
    (he : ∀ x i, F x i = (∑ k ∈ Finset.range (n+1), x^k * c k i) - a i)
    (hj : 2 ≤ j) (hn : j ≤ n) : c j =O[atTop] U := by
  obtain ⟨b,d,h⟩ := h
  let C k i := c k i - (if k = 0 then a i + b i else 0) - (if k = 1 then d i else 0)
  have hc : C j = c j := by ext; simp [C,show j ≠ 0 by omega,show j ≠ 1 by omega]
  rw [← hc]
  apply polynomial_estimate _ hn
  intro x
  apply (h x).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  simp only [he,C,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_range,ite_eq_left (by omega : 0 < n+1),
    ite_eq_left (by omega : 1 < n+1),pow_zero,pow_one]
  ring

end Jets

namespace Formal
open PowerSeries

def seed (k D G : ℝ) := C (-D) * logStep k + C (D-G) * X

lemma seed_zero (k D G : ℝ) : constantCoeff (seed k D G) = 0 := by
  simp [seed,log_zero]

lemma seed_coeff (k D G : ℝ) (n : ℕ) :
    coeff n (seed k D G) = -D * w k n + if n = 1 then D-G else 0 := by
  rw [seed,map_add,coeff_C_mul,coeff_C_mul,coeff_X,w]
  simp

def shape (k D G : ℝ) (n : ℕ) := expAt (seed k D G) n

lemma shape_zero (k D G : ℝ) : shape k D G 0 = 1 := by
  simp [shape,expAt]

lemma shape_one (k D G : ℝ) : shape k D G 1 = -G := by
  rw [shape,expAt_tail (seed_zero _ _ _) (by decide),Jets.tail_one,seed_coeff,w_one]
  simp; ring

lemma shape_two (k D G : ℝ) : shape k D G 2 = (G^2+k*D)/2 := by
  rw [shape,expAt_tail (seed_zero _ _ _) (by decide)]
  norm_num [Jets.tail,Jets.positivePower,Jets.conv,Finset.sum_range_succ,seed_coeff,w,log_coeff,
    Nat.factorial]
  ring

lemma shape_three (k D G : ℝ) : shape k D G 3 = -(G^3+3*k*G*D+2*k^2*D)/6 := by
  rw [shape,expAt_tail (seed_zero _ _ _) (by decide)]
  norm_num [Jets.tail,Jets.positivePower,Jets.conv,Finset.sum_range_succ,seed_coeff,w,log_coeff,
    Nat.factorial]
  ring

lemma shape_shift (k D G H y : ℝ) (n : ℕ) :
    shape k D (G+y*H) n =
    ∑ j ∈ Finset.range (n+1), y^j * ((-H)^j / j.factorial * shape k D G (n-j)) := by
  have he : seed k D (G+y*H) = C (y*(-H)) * X + seed k D G := by
    rw [seed,seed,show D-(G+y*H) = y*(-H)+(D-G) by ring,map_add,add_mul]
    abel
  rw [shape,he,expAt_shift]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_pow,shape]; ring

end Formal

namespace Jets
open Filters Asymptotics

variable {R : ℝ → ℝ} {r : Resolvent h R} {e k s b : ℝ} {t T a M U : ℕ → ℝ}
variable {f g : ℕ → Density} {n j : ℕ} {X : Ω → ℝ → ℝ}

def input (X : Ω → ℝ → ℝ) (s e : ℝ) (f : Density) (ω : Ω) :=
  D X e s ω + pairOp X f ω

omit [MeasurableSpace Ω] in
lemma ideal_series (X : Ω → ℝ → ℝ) (s k e : ℝ) (f : Density) (ω : Ω) (j : ℕ) :
    -ideal X s k e f j ω =
      PowerSeries.coeff j (Formal.seed k (D X e s ω) (input X s e f ω)) := by
  rw [Formal.seed_coeff,ideal,leader,input]
  by_cases h : j = 1
  · subst j
    simp only [Formal.w_one,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,D]
    ring
  simp only [ite_eq_right h,add_zero,Pi.smul_apply,smul_eq_mul,D]
  ring

omit [MeasurableSpace Ω] in
lemma ideal_series_tail (X : Ω → ℝ → ℝ) (s k e : ℝ) (f g : Density) (ω : Ω)
    (y : ℝ) (hn : 2 ≤ n) :
    tail (· * ·) (-ideal X s k e (f + y • g)) n ω =
      (∑ j ∈ Finset.range (n+1), y^j * ((-pairOp X g ω)^j / j.factorial *
        Formal.shape k (D X e s ω) (input X s e f ω) (n-j))) -
        (-D X e s ω * Formal.w k n) := by
  have h := tail_map (LinearMap.proj ω : (Ω → ℝ) →ₗ[ℝ] ℝ) (T := (· * ·))
    (fun _ _ => rfl) (-ideal X s k e (f + y • g)) n
  refine h.trans ?_
  change tail (· * ·) (fun j => -ideal X s k e (f+y • g) j ω) n = _
  have he : input X s e (f+y • g) ω = input X s e f ω + y * pairOp X g ω := by
    simp [input,add_assoc]
  simp_rw [ideal_series,he]
  rw [← Formal.shape_shift,Formal.shape,Formal.expAt_tail (Formal.seed_zero _ _ _) (by omega),
    Formal.seed_coeff,ite_eq_right (by omega : n ≠ 1)]
  ring

def mixed (P : Measure Ω) (X : Ω → ℝ → ℝ) (s k e : ℝ) (f g : Density) (m j : ℕ) :=
  avgOp P (fun ω => Formal.shape k (D X e s ω) (input X s e f ω) m * pairOp X g ω ^ j)

lemma mul_avgOp (c : ℝ) (u : Ω → ℝ) : c * avgOp P u = avgOp P (c • u) := (map_smul (avgOp P) c u).symm

lemma response_sum (y : ℝ) (i : ℕ) (hn : 2 ≤ n) :
    response P B r k e s (line f g y i) n =
      (∑ j ∈ Finset.range (n+1), y^j * ((-1:ℝ)^j / j.factorial *
        mixed P (intensity r B) s k e (f i) (g i) (n-j) j)) -
      avgOp P (fun ω => -D (intensity r B) e s ω * Formal.w k n) := by
  simp only [response,mixed,mul_avgOp]
  rw [← map_sum,← map_sub]
  apply congrArg
  ext ω
  rw [line,ideal_series_tail _ _ _ _ _ _ _ _ hn]
  simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [neg_pow]; ring

end Jets

namespace Jets
open Filters Asymptotics

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e p b : ℝ} {t T a M U : ℕ → ℝ} {f v : ℕ → Density} {m j : ℕ}

lemma compare_mixed (d : Match P B P' B' r q p e b t)
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hj : 2 ≤ j) (hn : m+j ≤ 256)
    (h : ModAffine U (fun y i => response P B r 1 e (t i) (line f v y i) (m+j) -
      coeff P B r (t i) (1*e) (-e⁻¹) e⁻¹ (line f v y i) (m+j)))
    (h' : ModAffine U (fun y i => response P' B' q p e (t i) (line f v y i) (m+j) -
      coeff P' B' q (t i) (p*e) (-e⁻¹) e⁻¹ (line f v y i) (m+j))) :
    (fun i => mixed P' (intensity q B') (t i) p e (f i) (v i) m j -
      mixed P (intensity r B) (t i) 1 e (f i) (v i) m j) =O[atTop] U := by
  let c (l : ℕ) (i : ℕ) := (-1:ℝ)^l / l.factorial *
    (mixed P' (intensity q B') (t i) p e (f i) (v i) (m+j-l) l -
      mixed P (intensity r B) (t i) 1 e (f i) (v i) (m+j-l) l)
  let A i := avgOp P' (fun ω => -D (intensity q B') e (t i) ω * Formal.w p (m+j)) -
    avgOp P (fun ω => -D (intensity r B) e (t i) ω * Formal.w 1 (m+j))
  have hh : c j =O[atTop] U := by
    apply (h'.sub h).extract (a := A) _ hj (show j ≤ m+j by omega)
    intro y i
    rw [one_mul,d.equal_coefficients i _ _ _ _ (by omega) hn,
      response_sum y i (by omega),response_sum y i (by omega)]
    simp only [c,A,mul_sub,Finset.sum_sub_distrib]
    ring
  apply (hh.const_mul_left (((-1:ℝ)^j / j.factorial)⁻¹)).congr' _ EventuallyEq.rfl
  exact Eventually.of_forall fun i => by
    simp only [c,Nat.add_sub_cancel,inv_mul_cancel_left₀ (by positivity : (-1:ℝ)^j / j.factorial ≠ 0)]

end Jets

namespace Jets
open Filters Asymptotics

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {k e p b : ℝ} {t T a : ℕ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma setup_of_energy (d : Regime R k e t T a) (m : Model P B r (k*e) b)
    (hs : ∀ i, RateTime P B (t i)) (ht : ∀ i, energy P (intensity r B) R b (t i) ≤ T i) :
    Setup P B r k e b t T a := by
  have h i := (m.increment_lp (hs i)).mono_exponent (by norm_num : (2:ENNReal) ≤ 256)
  refine ⟨d,m,hs,h,IsBigO.of_norm_le fun i => ?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,← root_eq d.positive]
  have ha : square P (delta (intensity r B) (t i)) ≤ T i :=
    le_trans (le_add_of_nonneg_right (mul_nonneg m.mean.pos.le
      (integral_nonneg fun _ => sq_nonneg _))) (ht i)
  apply Real.le_sqrt_of_sq_le
  have he := lp_power (by decide : 0 < 2) (h i).aestronglyMeasurable
  simp only [Nat.cast_ofNat,sq_abs] at he
  exact he.trans_le ha

lemma setups (d : Match P B P' B' r q p e b t) :
    let T i := total P B P' B' r q b (t i)
    let a i := (1-h (t i)/e)/e
    Setup P B r 1 e b t T a ∧ Setup P' B' q p e b t T a := by
  obtain ⟨h1,h2⟩ := d.regimes
  constructor
  · apply setup_of_energy h1 (by simpa using d.larger) (fun i => (d.ends i).1.1)
    intro i
    exact le_trans (le_add_of_nonneg_right (d.smaller.energy_nn _))
      (le_add_of_nonneg_left (d.delays _).le)
  · apply setup_of_energy h2 d.smaller (fun i => (d.ends i).2.1)
    intro i
    exact le_trans (le_add_of_nonneg_left (d.larger.energy_nn _))
      (le_add_of_nonneg_left (d.delays _).le)

end Jets

namespace Filters
open QuakeMoments.Filters.Cycle Density

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {s e b p M K L : ℝ} {m : ℕ} {F G : Operator}

structure Hull (r : Resolvent h R) (q : Resolvent g Q) (m : ℕ) (F : Operator) : Prop where
  fst : F.toProd.1 = 1
  bound : ∀ {N : Operator → ℝ} {M : ℝ}, Sublinear N →
    (∀ i ∈ Orbit.band (8*m), N (spin (rotation r q) i) ≤ M ∧
      N (spin (rotation r q) i * (phase r).val) ≤ M) → N F ≤ M

namespace Hull

lemma spin_first (r : Resolvent h R) (q : Resolvent g Q) (i : ℤ) :
    (spin (rotation r q) i).toProd.1 = 1 := by
  simpa [basic,spin] using (basic_control r q 0 i false).fst

lemma base (r : Resolvent h R) (q : Resolvent g Q) {i : ℤ} (hi : i ∈ Orbit.band (8*m)) :
    Hull r q m (spin (rotation r q) i) :=
  ⟨spin_first r q _,fun _ h => (h _ hi).1⟩

lemma other (r : Resolvent h R) (q : Resolvent g Q) {i : ℤ} (hi : i ∈ Orbit.band (8*m)) :
    Hull r q m (spin (rotation r q) i * (phase r).val) :=
  ⟨by simp [spin_first,phase_fst],fun _ h => (h _ hi).2⟩

lemma one (r : Resolvent h R) (q : Resolvent g Q) (m : ℕ) : Hull r q m 1 := by
  simpa [spin] using base r q (m := m) (i := 0) (by simp [Orbit.band])

lemma phase_right (r : Resolvent h R) (q : Resolvent g Q) (hm : 0 < m) :
    Hull r q m (phase q).val := by
  simpa [spin,rotation,← Units.val_mul] using
    other r q (m := m) (i := 1) (by simp only [Orbit.band,Finset.mem_Icc]; omega)

lemma reflect (hf : Hull r q m F) : Hull r q m (turn (phase r) F) := by
  refine ⟨by simp [turn,phase_fst,hf.fst],?_⟩
  intro N M hn hh
  have h : Sublinear (fun G => N (turn (phase r) G)) :=
    ⟨fun F G => by rw [turn_add]; exact hn.add _ _,fun c F => by rw [turn_scale,hn.scale]⟩
  apply hf.bound h
  intro i hi
  have hi' : -i ∈ Orbit.band (8*m) := by
    simp only [Orbit.band,Finset.mem_Icc] at hi ⊢
    omega
  have he : turn (phase r) (spin (rotation r q) i) = spin (rotation r q) (-i)*(phase r).val := by
    simpa [turn] using turn_mul_spin (rotation_reflect r q) (phase r) i 1
  have he' : turn (phase r) (spin (rotation r q) i * (phase r).val) = spin (rotation r q) (-i) := by
    have ha := turn_mul_spin (rotation_reflect r q) (phase r) (-i) 1
    have hb : spin (rotation r q) i * (phase r).val = turn (phase r) (spin (rotation r q) (-i)) := by
      simpa [turn] using ha.symm
    rw [hb,involution (phase_reflect r)]
  rw [he,he']
  exact (hh _ hi').symm

lemma centered (r : Resolvent h R) (q : Resolvent g Q) (hm : 0 < m) (a : ℝ)
    {i : ℤ} (hi : i ∈ Orbit.band (m+1)) :
    Hull r q m (spin (rotation r q) i * center (phase r) (rotation r q) m a) := by
  refine ⟨?_,fun hn hh => hn.center_le _ _ (rotation_reflect r q) hm a hh i hi⟩
  let V := (weightSum m a)⁻¹ • ∑ j ∈ Orbit.band m, Orbit.w a j • spin (rotation r q) (-j)
  have he : V.toProd.1 = 1 := by
    change Unitization.fstHom ℝ Density V = 1
    have hh (j : ℤ) : Unitization.fstHom ℝ Density (spin (rotation r q) j) = 1 := spin_first _ _ _
    simp only [V,map_smul,map_sum,hh,smul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (weightSum_pos m a).ne'
  change (spin (rotation r q) i * blend (phase r) V).toProd.1 = 1
  simp [blend,turn,phase_fst,spin_first,he]
  norm_num

end Hull

def spatialNorm (s : ℝ) (F : Operator) := size (diff F.toProd.2 s)

lemma spatial_sublinear (s : ℝ) : Sublinear (spatialNorm s) := by
  constructor
  · intro F G
    simp only [spatialNorm,Unitization.snd_add,diff_add]
    exact triangle _ _
  intro c F
  have he : diff (c • F).toProd.2 s = c • diff F.toProd.2 s := by
    ext x
    change c * F.toProd.2.val (x+s) - c * F.toProd.2.val x =
      c * (F.toProd.2.val (x+s)-F.toProd.2.val x)
    ring
  rw [spatialNorm,he,size_smul]
  rfl

end Filters

namespace Filters
open QuakeMoments.Filters.Cycle Density

variable {R Q u U : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q} {w : Resolvent u U}
variable {s e b p M K L : ℝ} {m : ℕ} {F G : Operator}

lemma Hull.spatial {t : ℕ → ℝ} (d : Match P B P' B' r q p e b t) (i : ℕ)
    (hL : 1 ≤ L) (hs : √(total P B P' B' r q b (t i)) = 1/L^80)
    (hf : Hull r q ⌈L^3⌉₊ F) : spatialNorm (t i) F ≤ 136 * √b⁻¹ / L^77 := by
  apply hf.bound (spatial_sublinear _)
  intro j hj
  rw [Orbit.band,Finset.mem_Icc] at hj
  have hb := d.basic_bound i hL hs (i := j) (by omega)
  constructor
  · simpa [basic,spin,spatialNorm] using (hb false).inc
  simpa [basic,spin,spatialNorm] using (hb true).inc

lemma incSize_sublinear [IsProbabilityMeasure P] (hB : IsStationaryBackground P B)
    (hm : RateMoment P B) (w : Resolvent u U) (h0 : Regular P B s 0)
    {l : ENNReal} (hl : 1 ≤ l) (hl' : l ≤ 256) :
    Sublinear (fun F => lpNorm (inc B w F s 0) l P) := by
  constructor
  · intro F G
    have he : inc B w (F+G) s 0 =ᵐ[P] inc B w F s 0 + inc B w G s 0 := by
      filter_upwards [inc_sub hB w (F+G) G s 0] with ω hω
      rw [add_sub_cancel_right] at hω
      exact (eq_sub_iff_add_eq.mp hω).symm
    have hi : MemLp (inc B w F s 0) 256 P := by
      simpa using inc_lp hB (by decide : 0 < 256) hm w (F := F) (t := s) (x := 0) (.inr h0)
    rw [norm_congr he]
    exact lpNorm_add_le (hi.mono_exponent hl') hl
  intro c F
  rw [funext (inc_scaled B w F s 0 c),norm_scale]

lemma lp_sq_eq {X : Ω → ℝ} (hx : AEStronglyMeasurable X P) :
    lpNorm X 2 P ^ 2 = square P X := by
  simpa only [Nat.cast_ofNat,sq_abs,square] using lp_power (by decide : 0 < 2) hx

variable [IsProbabilityMeasure P]

lemma Hull.second (hB : IsStationaryBackground P B) (hm : RateMoment P B)
    (w : Resolvent u U) (h0 : Regular P B s 0) (hf : Hull r q m F) :
    lpNorm (inc B w F s 0) 2 P ≤ lpNorm (delta (intensity w B) s) 2 P := by
  apply hf.bound (incSize_sublinear hB hm w h0 (by norm_num) (by norm_num))
  intro j _
  have h1 (G : Operator) (hg : IsPhase G) :
      lpNorm (inc B w G s 0) 2 P ≤ lpNorm (delta (intensity w B) s) 2 P := by
    have hs : RateTime P B s := by simpa using h0.2
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) lpNorm_nonneg
    rw [lp_sq_eq (measurable_inc hB _ _ _ _).aestronglyMeasurable,
      inc_isometry hB hm _ hg h0.1 hs h0.1 h0.2,← inc_one B w s,
      lp_sq_eq (measurable_inc hB _ _ _ _).aestronglyMeasurable]
  exact ⟨h1 _ (by simpa [basic,spin] using (basic_control r q s j false).phase),
    h1 _ (by simpa [basic,spin] using (basic_control r q s j true).phase)⟩

lemma shifted_norm (hB : IsStationaryBackground P B) (w : Resolvent u U)
    (hf : F.toProd.1 = 0) (s x : ℝ) {m : ℕ} (hm : 0 < m) :
    lpNorm (inc B w F s x) m P = lpNorm (inc B w F s 0) m P := by
  apply le_antisymm <;> apply le_of_pow_le_pow_left₀ hm.ne' lpNorm_nonneg <;>
    rw [lp_power hm (measurable_inc hB _ _ _ _).aestronglyMeasurable,
      lp_power hm (measurable_inc hB _ _ _ _).aestronglyMeasurable,
      inc_stationary hB w (.inl hf) (.inl hf) (fun y => |y|^m) (by fun_prop) (x := x)]

end Filters

namespace Jets
open Filters Asymptotics

def contrast (e : ℝ) (t x : ℕ → ℝ) (F G : ℕ → Operator) (i : ℕ) :=
  e⁻¹ • probe (F i - G i) (t i) (x i)

structure Valid (P : Measure Ω) (X : Ω → ℝ → ℝ) (T M : ℕ → ℝ) (f : ℕ → Density) : Prop where
  high : Order P 256 (fun i => pairOp X (f i)) M
  low : Order P 2 (fun i => pairOp X (f i)) (rate T 80)

variable {R Q u U : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q} {w : Resolvent u U}
variable {e k b p C : ℝ} {t T a M x : ℕ → ℝ} {F G : ℕ → Operator} {m : ℕ → ℕ}

lemma contrast_eq [IsProbabilityMeasure P] (hB : IsStationaryBackground P B) (w : Resolvent u U)
    (e : ℝ) (t x : ℕ → ℝ) (F G : ℕ → Operator)
    (hf : ∀ i, (F i).toProd.1 = (G i).toProd.1) (i : ℕ) :
    pairOp (intensity w B) (contrast e t x F G i) =ᵐ[P]
      e⁻¹ • inc B w (F i-G i) (t i) (x i) := by
  rw [contrast,map_smul]
  filter_upwards [pairOp_ae hB w (probe (F i-G i) (t i) (x i)),
    probe_inc hB w (F i-G i) (t i) (x i)] with ω h1 h2
  simp [h1,h2,hf]

variable [IsProbabilityMeasure P]

lemma Setup.valid (d : Setup P B w k e b t T a)
    (hh : ∀ i, BasicNorm P B w (phase r) (rotation r q) (t i) (C*M i) (8*m i))
    (hf : ∀ i, Hull r q (m i) (F i)) (hg : ∀ i, Hull r q (m i) (G i)) (x : ℕ → ℝ) :
    Valid P (intensity w B) T M (contrast e t x F G) := by
  have hb := d.model.bg.1
  have hm := d.model.moment
  have h0 (i) : Regular P B (t i) 0 := ⟨d.model.start,by rw [zero_add]; exact d.ends i⟩
  have hz i : (F i-G i).toProd.1 = 0 := by simp [(hf i).fst,(hg i).fst]
  have he i := contrast_eq hb w e t x F G (fun i => (hf i).fst.trans (hg i).fst.symm) i
  have hp i := pairOp_lp hb hm w (contrast e t x F G i)
  refine ⟨⟨hp,?_⟩,⟨fun i => (hp i).mono_exponent (by norm_num),?_⟩⟩
  · apply IsBigO.trans _ ((isBigO_refl M atTop).const_mul_left (|e⁻¹| * (C+C)))
    apply IsBigO.of_norm_le
    intro i
    have hn := incNorm_sublinear hb hm w (h0 i)
    have h := (hn.sub (F i) (G i)).trans
      (add_le_add ((hf i).bound hn (hh i)) ((hg i).bound hn (hh i)))
    have hs := shifted_norm hb w (hz i) (t i) (x i) (by decide : 0 < 256)
    simp only [Nat.cast_ofNat] at hs
    rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,norm_congr (he i),lpNorm_const_smul,
      hs,mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  apply IsBigO.trans _ ((d.second.bound.add d.second.bound).const_mul_left |e⁻¹|)
  apply IsBigO.of_norm_le
  intro i
  have hn := incSize_sublinear hb hm w (h0 i) (by norm_num : (1:ENNReal) ≤ 2) (by norm_num)
  have h := (hn.sub (F i) (G i)).trans
    (add_le_add ((hf i).second hb hm w (h0 i)) ((hg i).second hb hm w (h0 i)))
  have hs := shifted_norm hb w (hz i) (t i) (x i) (by decide : 0 < 2)
  simp only [Nat.cast_ofNat] at hs
  rw [Real.norm_eq_abs,abs_of_nonneg lpNorm_nonneg,norm_congr (he i),lpNorm_const_smul,hs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

end Jets

namespace Jets
open Filters Asymptotics

def width (T : ℕ → ℝ) (i : ℕ) := ⌈cutoff (T i)^3⌉₊

def Within {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (T : ℕ → ℝ)
    (F : ℕ → Operator) := ∀ i, Hull r q (width T i) (F i)

structure Joint (P : Measure Ω) (X : Ω → ℝ → ℝ) (P' : Measure Ω') (Y : Ω' → ℝ → ℝ)
    (T M : ℕ → ℝ) (f : ℕ → Density) : Prop where
  test : Test T f
  left : Valid P X T M f
  right : Valid P' Y T M f

structure Trials (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (p e b : ℝ)
    (t T M : ℕ → ℝ) : Prop where
  data : Match P B P' B' r q p e b t
  scale : T = fun i => total P B P' B' r q b (t i)
  control : ∃ C : ℝ, ∀ i, BothNorms P B P' B' r q (t i) (cutoff (T i)) (C*M i)

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t T M : ℕ → ℝ} {F G : ℕ → Operator} {f v : ℕ → Density}
variable {X : Ω → ℝ → ℝ} {Y : Ω' → ℝ → ℝ}

lemma Valid.line_valid (hf : Valid P X T M f) (hv : Valid P X T M v) (c : ℝ) :
    Valid P X T M (line f v c) :=
  ⟨order_line (by norm_num) hf.high hv.high c,order_line (by norm_num) hf.low hv.low c⟩

lemma Joint.line_joint (hf : Joint P X P' Y T M f) (hv : Joint P X P' Y T M v) (c : ℝ) :
    Joint P X P' Y T M (line f v c) :=
  ⟨hf.test.line_test hv.test c,hf.left.line_valid hv.left c,hf.right.line_valid hv.right c⟩

namespace Trials

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma joint (d : Trials P B P' B' r q p e b t T M)
    (hf : Within r q T F) (hg : Within r q T G) (x : ℕ → ℝ) :
    Joint P (intensity r B) P' (intensity q B') T M (contrast e t x F G) := by
  obtain ⟨d,rfl,C,hc⟩ := d
  obtain ⟨h1,h2⟩ := setups d
  refine ⟨?_,h1.valid (fun i => (hc i).1) hf hg x,h2.valid (fun i => (hc i).2) hf hg x⟩
  let T i := total P B P' B' r q b (t i)
  apply IsBigO.trans _ ((isBigO_refl (rate T 77) atTop).const_mul_left (|e⁻¹| *(136*√b⁻¹+136*√b⁻¹)))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [(cutoff_tendsto d.pos d.small).eventually (eventually_ge_atTop 1)] with i hi
  have hh := (spatial_sublinear (t i)).sub (F i) (G i)
  have hk := hh.trans (add_le_add ((hf i).spatial d i hi (cutoff_sqrt (d.pos i)))
    ((hg i).spatial d i hi (cutoff_sqrt (d.pos i))))
  rw [Real.norm_eq_abs,abs_of_nonneg (Density.size_nn _),contrast,size_smul,Filters.probe,pin_size,
    mul_assoc,rate,mul_one_div,add_div]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

lemma low (d : Trials P B P' B' r q p e b t T (fun _ => 1))
    (hf : Joint P (intensity r B) P' (intensity q B') T (fun _ => 1) f)
    (hv : Joint P (intensity r B) P' (intensity q B') T (fun _ => 1) v)
    {m j : ℕ} (hj : 2 ≤ j) (hn : 3 ≤ m+j) (hn' : m+j ≤ 5) :
    (fun i => mixed P' (intensity q B') (t i) p e (f i) (v i) m j -
      mixed P (intensity r B) (t i) 1 e (f i) (v i) m j) =O[atTop] rate T 220 := by
  obtain ⟨d,rfl,_⟩ := d
  obtain ⟨h1,h2⟩ := setups d
  exact compare_mixed d hj (by omega)
    (h1.low_mod hf.test hv.test hn hn' hf.left.high hv.left.high hf.left.low hv.left.low)
    (h2.low_mod hf.test hv.test hn hn' hf.right.high hv.right.high hf.right.low hv.right.low)

lemma high (d : Trials P B P' B' r q p e b t T M) (hm : ∀ i, 1 ≤ M i)
    (hf : Joint P (intensity r B) P' (intensity q B') T M f)
    (hv : Joint P (intensity r B) P' (intensity q B') T M v) :
    (fun i => mixed P' (intensity q B') (t i) p e (f i) (v i) 1 255 -
      mixed P (intensity r B) (t i) 1 e (f i) (v i) 1 255) =O[atTop] highRate T M := by
  obtain ⟨d,rfl,_⟩ := d
  obtain ⟨h1,h2⟩ := setups d
  exact compare_mixed d (by decide) (by decide)
    (h1.high_mod hf.test hv.test hm hf.left.high hv.left.high)
    (h2.high_mod hf.test hv.test hm hf.right.high hv.right.high)

end Trials
end Jets

namespace Jets
open Filters

def moment (P : Measure Ω) (A H : Ω → ℝ) (m j : ℕ) :=
  avgOp P (fun ω => A ω ^ m * H ω ^ j)

def cross (P : Measure Ω) (A G H : Ω → ℝ) (j : ℕ) :=
  avgOp P (fun ω => A ω * G ω * H ω ^ j)

variable {A H G : Ω → ℝ} {m j : ℕ}

lemma grade_pow [IsProbabilityMeasure P] (ha : MemLp A 256 P) (j : ℕ) :
    MemLp (fun ω => A ω^j) (grade j) P := by
  induction j with
  | zero => simp only [pow_zero]; exact memLp_const _
  | succ j ih =>
    have := grade_add j 1
    rw [← grade_one] at ha
    simp only [pow_succ]
    exact ih.mul ha

lemma moment_eq [IsProbabilityMeasure P] (ha : MemLp A 256 P) (hh : MemLp H 256 P)
    (hj : m+j ≤ 256) :
    moment P A H m j = ∫ ω, A ω ^ m * H ω ^ j ∂P := by
  have := grade_add m j
  exact avgOp_eq (((grade_pow ha m).mul (grade_pow hh j)).integrable (grade_ok hj))

lemma cross_eq [IsProbabilityMeasure P] (ha : MemLp A 256 P) (hg : MemLp G 256 P)
    (hh : MemLp H 256 P) (hj : 2+j ≤ 256) :
    cross P A G H j = ∫ ω, A ω * G ω * H ω ^ j ∂P := by
  have := grade_add 1 1
  have := grade_add 2 j
  rw [← grade_one] at ha hg
  have ht : MemLp (A*G) (grade 2) P := ha.mul hg
  exact avgOp_eq ((ht.mul (grade_pow hh j)).integrable (grade_ok hj))

lemma moment_mid (P : Measure Ω) (A G H : Ω → ℝ) (j : ℕ) :
    4 * moment P (fun ω => A ω + (1/2:ℝ)*(G ω-A ω)) H 2 j =
      moment P A H 2 j + moment P G H 2 j + 2 * cross P A G H j := by
  simp only [moment,cross,mul_avgOp,← map_add]
  apply congrArg
  ext
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

variable (P : Measure Ω) (X : Ω → ℝ → ℝ) (s k e : ℝ) (f v : Density) (j : ℕ)

lemma mixed_zero :
    mixed P X s k e f v 0 j = moment P (input X s e f) (pairOp X v) 0 j := by
  simp [mixed,moment,Formal.shape_zero]

lemma mixed_one :
    mixed P X s k e f v 1 j = -moment P (input X s e f) (pairOp X v) 1 j := by
  simp only [mixed,moment,Formal.shape_one,pow_one,← map_neg]
  apply congrArg
  ext; simp

lemma mixed_two :
    2 * mixed P X s k e f v 2 j = moment P (input X s e f) (pairOp X v) 2 j +
      k * moment P (D X e s) (pairOp X v) 1 j := by
  simp only [mixed,moment,mul_avgOp,← map_add]
  apply congrArg
  ext
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Formal.shape_two]
  ring

lemma mixed_three :
    -6 * mixed P X s k e f v 3 j = moment P (input X s e f) (pairOp X v) 3 j +
      (3*k) * cross P (D X e s) (input X s e f) (pairOp X v) j +
      (2*k^2) * moment P (D X e s) (pairOp X v) 1 j := by
  simp only [mixed,moment,cross,mul_avgOp,← map_add]
  apply congrArg
  ext
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Formal.shape_three]
  ring

end Jets

namespace Jets
open Filters Asymptotics

def momentsAt (P : Measure Ω) (X : Ω → ℝ → ℝ) (t : ℕ → ℝ) (e : ℝ)
    (f v : ℕ → Density) (m j i : ℕ) :=
  moment P (input X (t i) e (f i)) (pairOp X (v i)) m j

def crossesAt (P : Measure Ω) (X : Ω → ℝ → ℝ) (t : ℕ → ℝ) (e : ℝ)
    (f z v : ℕ → Density) (j i : ℕ) :=
  cross P (input X (t i) e (f i)) (input X (t i) e (z i)) (pairOp X (v i)) j

omit [MeasurableSpace Ω] in
lemma input_zero (X : Ω → ℝ → ℝ) (s e : ℝ) : input X s e 0 = D X e s := by
  ext; simp [input]

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t T M : ℕ → ℝ} {f z v : ℕ → Density}
variable {X : Ω → ℝ → ℝ} {Y : Ω' → ℝ → ℝ} {j : ℕ}

lemma Joint.zero (hf : Joint P X P' Y T M f) : Joint P X P' Y T M 0 := by
  have h := hf.line_joint hf (-1)
  rwa [show line f f (-1) = 0 by ext i; simp [line]] at h

def midpoint (f z : ℕ → Density) := line f (line z f (-1)) (1/2)

lemma Joint.mid (hf : Joint P X P' Y T M f) (hz : Joint P X P' Y T M z) :
    Joint P X P' Y T M (midpoint f z) := hf.line_joint (hz.line_joint hf (-1)) _

lemma mid_eq (P : Measure Ω) (X : Ω → ℝ → ℝ) (t : ℕ → ℝ) (e : ℝ)
    (f z v : ℕ → Density) (j i : ℕ) :
    4 * momentsAt P X t e (midpoint f z) v 2 j i =
      momentsAt P X t e f v 2 j i + momentsAt P X t e z v 2 j i +
      2 * crossesAt P X t e f z v j i := by
  unfold momentsAt crossesAt
  rw [← moment_mid]
  congr 2
  ext ω
  simp [input,midpoint,line]
  ring

namespace Trials
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable (d : Trials P B P' B' r q p e b t T (fun _ => 1))
variable (hf : Joint P (intensity r B) P' (intensity q B') T (fun _ => 1) f)
variable (hz : Joint P (intensity r B) P' (intensity q B') T (fun _ => 1) z)
variable (hv : Joint P (intensity r B) P' (intensity q B') T (fun _ => 1) v)
include d hf hv

lemma low_zero :
    (fun i => momentsAt P' (intensity q B') t e f v 0 4 i -
      momentsAt P (intensity r B) t e f v 0 4 i) =O[atTop] rate T 220 := by
  simpa only [mixed_zero,momentsAt] using d.low hf hv (m := 0) (j := 4)
    (by decide) (by decide) (by decide)

lemma low_one (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (fun i => momentsAt P' (intensity q B') t e f v 1 j i -
      momentsAt P (intensity r B) t e f v 1 j i) =O[atTop] rate T 220 := by
  have h := d.low hf hv (m := 1) hj (by omega) (by omega)
  simpa only [mixed_one,momentsAt,neg_sub_neg,neg_sub] using h.neg_left

lemma low_two (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (fun i => momentsAt P' (intensity q B') t e f v 2 j i -
      momentsAt P (intensity r B) t e f v 2 j i -
      (1-p) * momentsAt P (intensity r B) t e 0 v 1 j i) =O[atTop] rate T 220 := by
  have h := d.low hf hv (m := 2) hj (by omega) (by omega)
  have hh := d.low_one hf.zero hv hj hj'
  apply ((h.const_mul_left 2).sub (hh.const_mul_left p)).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  simp only [mul_sub,mixed_two,momentsAt,Pi.zero_apply,input_zero]
  ring

include hz in
lemma low_cross :
    (fun i => crossesAt P' (intensity q B') t e f z v 2 i -
      crossesAt P (intensity r B) t e f z v 2 i -
      (1-p) * momentsAt P (intensity r B) t e 0 v 1 2 i) =O[atTop] rate T 220 := by
  have h := d.low_two (hf.mid hz) hv le_rfl (by decide : 2 ≤ 3)
  have h1 := d.low_two hf hv le_rfl (by decide : 2 ≤ 3)
  have h2 := d.low_two hz hv le_rfl (by decide : 2 ≤ 3)
  apply ((((h.const_mul_left 4).sub h1).sub h2).const_mul_left (1/2:ℝ)).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  linear_combination (1/2:ℝ) * mid_eq P' (intensity q B') t e f z v 2 i -
    (1/2:ℝ) * mid_eq P (intensity r B) t e f z v 2 i

lemma low_three :
    (fun i => momentsAt P' (intensity q B') t e f v 3 2 i -
      momentsAt P (intensity r B) t e f v 3 2 i -
      3*(1-p) * crossesAt P (intensity r B) t e 0 f v 2 i -
      (1+(1-p)) * ((1-p) * momentsAt P (intensity r B) t e 0 v 1 2 i)) =O[atTop] rate T 220 := by
  have h := d.low hf hv (m := 3) (j := 2) (by decide) (by decide) (by decide)
  have h1 := d.low_one hf.zero hv le_rfl (by decide : 2 ≤ 3)
  have h2 := d.low_cross hf.zero hf hv
  apply (((h.const_mul_left (-6)).sub (h1.const_mul_left (2*p^2))).sub
    (h2.const_mul_left (3*p))).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  simp only [mul_sub,mixed_three,momentsAt,crossesAt,Pi.zero_apply,input_zero]
  ring

end Trials
end Jets

namespace Jets
open Filters QuakeMoments.Filters.Cycle Asymptotics

def sense (e : ℝ) (t x : ℕ → ℝ) (F : ℕ → Operator) (i : ℕ) :=
  e⁻¹ • Filters.probe (F i) (t i) (x i)

def Differs {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q) (T : ℕ → ℝ)
    (H : ℕ → Operator) := ∃ F G, Within r q T F ∧ Within r q T G ∧ H = F-G

variable {R Q u U : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q} {w : Resolvent u U}
variable {e b p : ℝ} {t T M x : ℕ → ℝ} {F G H : ℕ → Operator} {j m : ℕ}

lemma sense_one (e : ℝ) (t : ℕ → ℝ) : sense e t 0 1 = 0 := by
  have he (s : ℝ) : Filters.probe 1 s 0 = 0 := by
    ext y
    simp [Filters.probe,pin,Density.diff_val]
  ext i
  simp [sense,he]

lemma Within.one (r : Resolvent h R) (q : Resolvent g Q) (T : ℕ → ℝ) :
    Within r q T 1 := fun _ => Hull.one _ _ _

lemma Within.reflect (hf : Within r q T F) :
    Within r q T (fun i => turn (phase r) (F i)) := fun i => (hf i).reflect

lemma Within.diff (hf : Within r q T F) (hg : Within r q T G) :
    Differs r q T (F-G) := ⟨_,_,hf,hg,rfl⟩

lemma Differs.reflect (hh : Differs r q T H) :
    Differs r q T (fun i => turn (phase r) (H i)) := by
  obtain ⟨F,G,hf,hg,rfl⟩ := hh
  simp only [Pi.sub_apply,turn_sub]
  exact hf.reflect.diff hg.reflect

lemma Differs.fst (hh : Differs r q T H) (i : ℕ) : (H i).toProd.1 = 0 := by
  obtain ⟨F,G,hf,hg,rfl⟩ := hh
  simp [(hf i).fst,(hg i).fst]

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma Trials.sense_f (d : Trials P B P' B' r q p e b t T M) (hf : Within r q T F) :
    Joint P (intensity r B) P' (intensity q B') T M (sense e t 0 F) := by
  have he : contrast e t 0 F 1 = sense e t 0 F := by
    funext i
    simp [contrast,sense,Filters.probe]
  rw [← he]
  exact d.joint hf (Within.one _ _ _) _

lemma Trials.sense_h (d : Trials P B P' B' r q p e b t T M)
    (hh : Differs r q T H) (x : ℕ → ℝ) :
    Joint P (intensity r B) P' (intensity q B') T M (sense e t x H) := by
  obtain ⟨F,G,hf,hg,rfl⟩ := hh
  exact d.joint hf hg x

lemma sense_input (hB : IsStationaryBackground P B) (w : Resolvent u U)
    (e : ℝ) (t : ℕ → ℝ) (hf : Within r q T F) (i : ℕ) :
    input (intensity w B) (t i) e (sense e t 0 F i) =ᵐ[P]
      fun ω => inc B w (F i) (t i) 0 ω / e := by
  filter_upwards [pairOp_ae hB w (Filters.probe (F i) (t i) 0),
    probe_inc hB w (F i) (t i) 0] with ω h1 h2
  simp only [input,sense,Pi.zero_apply,map_smul,Pi.smul_apply,smul_eq_mul,h1,h2,
    (hf i).fst,zero_add,one_mul,D,delta]
  ring

lemma sense_pair (hB : IsStationaryBackground P B) (w : Resolvent u U)
    (e : ℝ) (t x : ℕ → ℝ) (hh : Differs r q T H) (i : ℕ) :
    pairOp (intensity w B) (sense e t x H i) =ᵐ[P]
      fun ω => inc B w (H i) (t i) (x i) ω / e := by
  filter_upwards [pairOp_ae hB w (Filters.probe (H i) (t i) (x i)),
    probe_inc hB w (H i) (t i) (x i)] with ω h1 h2
  simp only [sense,map_smul,Pi.smul_apply,smul_eq_mul,h1,h2,hh.fst,zero_mul,zero_add]
  ring

namespace Setup
variable {a : ℕ → ℝ} {k : ℝ} (d : Setup P B w k e b t T a)
include d

lemma input_mem (i : ℕ) (f : Density) :
    MemLp (input (intensity w B) (t i) e f) 256 P :=
  by
    have hx : MemLp (D (intensity w B) e (t i)) 256 P := by
      unfold D
      simpa only [div_eq_inv_mul] using (d.model.increment_lp (d.ends i)).const_mul e⁻¹
    exact hx.add (pairOp_lp d.model.bg.1 d.model.moment w f)

lemma sense_moment (hf : Within r q T F) (hh : Differs r q T H)
    (x : ℕ → ℝ) (i : ℕ) (hn : m+j ≤ 256) :
    momentsAt P (intensity w B) t e (sense e t 0 F) (sense e t x H) m j i =
    pairPower P B w (F i) (H i) (t i) (x i) e m j := by
  have hb := d.model.bg.1
  rw [momentsAt,moment_eq (d.input_mem i _) (pairOp_lp hb d.model.moment _ _) hn,pairPower]
  apply integral_congr_ae
  filter_upwards [sense_input hb w e t hf i,sense_pair hb w e t x hh i] with ω h1 h2
  simp only [h1,h2]

lemma sense_cross (hf : Within r q T F) (hg : Within r q T G) (hh : Differs r q T H)
    (x : ℕ → ℝ) (i : ℕ) :
    crossesAt P (intensity w B) t e (sense e t 0 F) (sense e t 0 G) (sense e t x H) 2 i =
    mixedAt P B w (G i) (F i) (H i) (t i) (x i) (1/e^4) := by
  have hb := d.model.bg.1
  rw [crossesAt,cross_eq (d.input_mem i _) (d.input_mem i _)
    (pairOp_lp hb d.model.moment _ _) (by decide),mixedAt,momentAt,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [sense_input hb w e t hf i,sense_input hb w e t hg i,
    sense_pair hb w e t x hh i] with ω h1 h2 h3
  simp only [h1,h2,h3]
  ring

end Setup
end Jets

namespace Jets
open Filters Asymptotics
variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t T M x : ℕ → ℝ} {F G H : ℕ → Operator} {j m : ℕ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma power_triple (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F H : Operator) (s x c e : ℝ) :
    c * pairPower P B r F H s x e 1 2 = triple P B r F H s x (c/e^3) := by
  rw [pairPower,triple,← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

lemma power_fourth (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F G : Operator) (s e : ℝ) :
    pairPower P B r F (1-G) s 0 e 0 4 = fourthMoment P B r G s / e^4 := by
  simp only [pairPower,fourthMoment,pow_zero,one_mul,div_pow,integral_div]

lemma power_square (P : Measure Ω) (B : Ω → ℝ → ℝ) (r : Resolvent h R)
    (F H : Operator) (s x e : ℝ) :
    pairPower P B r F H s x e 2 2 = mixedAt P B r F F H s x (1/e^4) := by
  rw [pairPower,mixedAt,momentAt,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

lemma power_edge (hB : IsStationaryBackground P B) (r : Resolvent h R)
    (F G : Operator) (s : ℝ) (he : 0 < e) :
    e^256 * pairPower P B r F (F-G) s 0 e 1 255 = edgeAt P B r s F G := by
  rw [pairPower,edgeAt,edge,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [inc_sub hB r F G s 0] with ω h
  rw [h,pow_one,div_pow,← mul_div_mul_comm,← pow_succ',mul_div_cancel₀ _ (by positivity)]

namespace Trials

variable (d : Trials P B P' B' r q p e b t T M)
include d

lemma left : Setup P B r 1 e b t T (fun i => (1-h (t i)/e)/e) := by
  rw [d.scale]
  exact (setups d.data).1

lemma right : Setup P' B' q p e b t T (fun i => (1-h (t i)/e)/e) := by
  rw [d.scale]
  exact (setups d.data).2

lemma edge_estimate (hm : ∀ i, 1 ≤ M i) (hf : Within r q T F) (hg : Within r q T G) :
    (fun i => edgeAt P B r (t i) (F i) (G i) - edgeAt P' B' q (t i) (F i) (G i))
      =O[atTop] highRate T M := by
  have hh := hf.diff hg
  have ha := d.high hm (d.sense_f hf) (d.sense_h hh 0)
  simp only [mixed_one,neg_sub_neg] at ha
  apply (ha.const_mul_left (e^256)).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [mul_sub,← power_edge d.data.larger.bg.1 r _ _ _ d.data.larger.height,
    ← power_edge d.data.smaller.bg.1 q _ _ _ d.data.larger.height]
  exact congrArg₂ (· - ·)
    (congrArg (e^256 * ·) (d.left.sense_moment hf hh 0 i (by decide : 1+255 ≤ 256)))
    (congrArg (e^256 * ·) (d.right.sense_moment hf hh 0 i (by decide : 1+255 ≤ 256)))

end Trials
end Jets

namespace Jets.Trials
open Filters Asymptotics
variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t T : ℕ → ℝ} {F G H : ℕ → Operator} {j : ℕ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable (d : Trials P B P' B' r q p e b t T (fun _ => 1))
    (hf : Within r q T F) (hh : Differs r q T H) (x : ℕ → ℝ)
include d hf hh

lemma triple_estimate :
    (fun i => 2*(triple P B r (F i) (H i) (t i) (x i) ((1-p)/e^3) -
      triple P' B' q (F i) (H i) (t i) (x i) ((1-p)/e^3))) =O[atTop] rate T 220 := by
  have h := d.low_one (d.sense_f hf) (d.sense_h hh x) le_rfl (by decide : 2 ≤ 3)
  apply (h.const_mul_left (-2*(1-p))).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [d.left.sense_moment hf hh x i (by decide),d.right.sense_moment hf hh x i (by decide),
    ← power_triple,← power_triple]
  ring

lemma square_estimate (hj : 2 ≤ j) (hj' : j ≤ 3) :
    (fun i => pairPower P' B' q (F i) (H i) (t i) (x i) e 2 j -
      pairPower P B r (F i) (H i) (t i) (x i) e 2 j -
      (1-p)*pairPower P B r 1 (H i) (t i) (x i) e 1 j) =O[atTop] rate T 220 := by
  apply (d.low_two (d.sense_f hf) (d.sense_h hh x) hj hj').congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [d.left.sense_moment hf hh x i (by omega),d.right.sense_moment hf hh x i (by omega),
    ← sense_one e t,d.left.sense_moment (Within.one r q T) hh x i (by omega)]
  rfl

lemma cube_estimate :
    (fun i => pairPower P' B' q (F i) (H i) (t i) (x i) e 3 2 -
      pairPower P B r (F i) (H i) (t i) (x i) e 3 2 -
      3*(1-p)*mixedAt P B r (F i) 1 (H i) (t i) (x i) (1/e^4) -
      (1+(1-p))*triple P B r 1 (H i) (t i) (x i) ((1-p)/e^3)) =O[atTop] rate T 220 := by
  apply (d.low_three (d.sense_f hf) (d.sense_h hh x)).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [d.left.sense_moment hf hh x i (by decide),d.right.sense_moment hf hh x i (by decide),
    ← sense_one e t,d.left.sense_moment (Within.one r q T) hh x i (by decide),
    d.left.sense_cross (Within.one r q T) hf hh x i,power_triple]
  rfl

lemma four_estimate (hg : Within r q T G) :
    (fun i => mixedAt P B r (G i-F i) (F i) (H i) (t i) (x i) (1/e^4) -
      mixedAt P' B' q (G i-F i) (F i) (H i) (t i) (x i) (1/e^4)) =O[atTop] rate T 220 := by
  have ha := d.low_cross (d.sense_f hf) (d.sense_f hg) (d.sense_h hh x)
  have hb := d.low_two (d.sense_f hf) (d.sense_h hh x) le_rfl (by decide : 2 ≤ 3)
  apply (hb.sub ha).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  have h0 : Regular P B (t i) 0 := ⟨d.left.model.start,by rw [zero_add]; exact d.left.ends i⟩
  have h0' : Regular P' B' (t i) 0 := ⟨d.right.model.start,by rw [zero_add]; exact d.right.ends i⟩
  rw [d.left.sense_moment hf hh x i (by decide),d.right.sense_moment hf hh x i (by decide),
    d.left.sense_cross hf hg hh x i,d.right.sense_cross hf hg hh x i,
    power_square,power_square,
    mixed_sub d.left.model.bg.1 d.left.model.moment r h0 _ _ _ _ (hh.fst i),
    mixed_sub d.right.model.bg.1 d.right.model.moment q h0' _ _ _ _ (hh.fst i)]
  ring

omit hf hh in
lemma fourth_estimate (hg : Within r q T G) :
    (fun i => fourthMoment P' B' q (G i) (t i)/e^4 -
      fourthMoment P B r (G i) (t i)/e^4) =O[atTop] rate T 220 := by
  have hh := (Within.one r q T).diff hg
  apply (d.low_zero (d.sense_f hg) (d.sense_h hh 0)).congr' _ EventuallyEq.rfl
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [d.left.sense_moment hg hh 0 i (by decide),d.right.sense_moment hg hh 0 i (by decide)]
  simp only [Pi.zero_apply,Pi.sub_apply,Pi.one_apply,power_fourth]

end Jets.Trials

namespace Jets
open Asymptotics Filters

/-- Uniformity by testing arbitrary sequences of potential counterexamples. -/
lemma uniform_checks {α : Type*} (A : ℝ) (R : ℕ → α → Prop) (W : ℕ → α → ℝ → Prop)
    (h : ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ y : ℕ → α, (∀ i, R (u i) (y i)) →
      ∀ᶠ i in atTop, W (u i) (y i) (max A (i:ℝ))) :
    ∃ K : ℝ, A ≤ K ∧ ∀ᶠ n in atTop, ∀ y, R n y → W n y K := by
  by_contra! hn
  have hex (i : ℕ) : ∃ n ≥ i, ∃ y, R n y ∧ ¬W n y (max A (i:ℝ)) := by
    exact frequently_atTop.mp (hn _ (le_max_left _ _)) i
  choose u hu y hy hw using hex
  obtain ⟨i,hi⟩ := (h u (tendsto_atTop_mono hu tendsto_id) y hy).exists
  exact hw i hi

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t T M f : ℕ → ℝ}

lemma eventual_rate (A : ℝ) (hp : ∀ i, 0 < T i) (h : f =O[atTop] rate T 220) :
    ∀ᶠ i in atTop, |f i| ≤ max A (i:ℝ) / cutoff (T i)^220 := by
  obtain ⟨c,hc⟩ := isBigO_iff.mp h
  filter_upwards [hc,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with i hi hci
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rate_pos hp _ i)] at hi
  rw [← mul_one_div]
  exact hi.trans (mul_le_mul_of_nonneg_right (hci.trans (le_max_right _ _)) (rate_pos hp _ i).le)

lemma eventual_high (hp : ∀ i, 0 < T i) (hm : ∀ i, 1 ≤ M i)
    (h : f =O[atTop] highRate T M) :
    ∀ᶠ i in atTop, |f i| ≤ max 0 (i:ℝ) / cutoff (T i)^77 * M i^255 := by
  obtain ⟨c,hc⟩ := isBigO_iff.mp h
  filter_upwards [hc,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with i hi hci
  have hh : 0 < highRate T M i := mul_pos (rate_pos hp _ i) (pow_pos (zero_lt_one.trans_le (hm i)) _)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hh] at hi
  rw [← mul_one_div,mul_assoc]
  exact hi.trans (mul_le_mul_of_nonneg_right (hci.trans (le_max_right _ _)) hh.le)

lemma positive_width (hp : ∀ i, 0 < T i) (i : ℕ) : 0 < width T i :=
  Nat.ceil_pos.mpr (pow_pos (cutoff_pos (hp i)) _)

lemma Trials.pos (d : Trials P B P' B' r q p e b t T M) (i : ℕ) : 0 < T i := by
  rw [d.scale]
  exact d.data.pos i

end Jets

namespace Filters.Match
open Jets QuakeMoments.Filters.Cycle
variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t T M : ℕ → ℝ}
variable (d : Match P B P' B' r q p e b t)
include d

lemma subsequence {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    Match P B P' B' r q p e b (fun i => t (u i)) :=
  ⟨d.larger,d.smaller,d.positive,d.less,d.factor,d.law,d.origin,
    fun i => d.ends (u i),fun i => d.delays (u i),d.limit.comp hu⟩

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma trials_high (ht : T = fun i => total P B P' B' r q b (t i))
    (hm : ∀ i, 1 ≤ M i) (hc : ∀ i, Covers P B P' B' r q (t i) (M i) (8*width T i)) :
    Trials P B P' B' r q p e b t T M := by
  obtain ⟨D,hD,h1⟩ := d.larger.high_bound
  obtain ⟨E,hE,h2⟩ := d.smaller.high_bound
  have hx := cost_nn (phase r).val
  refine ⟨d,ht,(1 + cost (phase r).val) * (1+(1+(D+E))),?_⟩
  intro i
  have hh : (1 + cost (phase r).val) * (M i+(1+(D+E))) ≤
      (1 + cost (phase r).val) * (1+(1+(D+E))) * M i := by
    rw [mul_assoc,add_mul 1 (1+(D+E)),one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) (hm i))) (by positivity)
  have hm' := zero_le_one.trans (hm i)
  have hr : Regular P B (t i) 0 := ⟨d.origin.1.1,by rw [zero_add]; exact (d.ends i).1.1⟩
  have hs : Regular P' B' (t i) 0 := ⟨d.origin.2.1,by rw [zero_add]; exact (d.ends i).2.1⟩
  constructor
  · exact (basic_norms d.larger.bg.1 d.larger.moment r hr _ (add_nonneg hD hE) hm'
      ((h1 _ (d.ends i).1.1).trans (le_add_of_nonneg_right hE))
      (fun j hj => (hc i j hj).1)).mono hh
  · exact (basic_norms d.smaller.bg.1 d.smaller.moment q hs _ (add_nonneg hD hE) hm'
      ((h2 _ (d.ends i).2.1).trans (le_add_of_nonneg_left hD))
      (fun j hj => (hc i j hj).2)).mono hh

lemma high_uniform :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, High P B P' B' r q (t n)
      (cutoff (total P B P' B' r q b (t n))) K := by
  let T i := total P B P' B' r q b (t i)
  let ok (n : ℕ) (y : ℝ × ℤ × ℤ) := 1 ≤ y.1 ∧
    Covers P B P' B' r q (t n) y.1 (8*width T n) ∧
    y.2.1 ∈ Orbit.band (8*width T n) ∧ y.2.2 ∈ Orbit.band (8*width T n)
  let u := rotation r q
  let l := phase r
  let check (n : ℕ) (y : ℝ × ℤ × ℤ) (K : ℝ) :=
    let i := y.2.1
    let j := y.2.2
    let ε := K / cutoff (T n)^77 * y.1^255
    |along P B r (t n) u i j - along P' B' q (t n) u i j| ≤ ε ∧
    |edgeAt P B r (t n) (turn l (spin u i)) (turn l (spin u j)) -
      edgeAt P' B' q (t n) (turn l (spin u i)) (turn l (spin u j))| ≤ ε
  suffices ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ y, ok n y → check n y K by
    obtain ⟨K,hK,hk⟩ := this
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with n hn
    exact fun M hm hc i hi j hj => hn (M,i,j) ⟨hm,hc,hi,hj⟩
  apply uniform_checks
  intro v hv y hy
  have hm i := (hy i).1
  have a := (d.subsequence hv).trials_high (T := fun i => T (v i)) rfl hm (fun i => (hy i).2.1)
  have hf : Within r q (fun i => T (v i)) (fun i => spin u (y i).2.1) :=
    fun i => Hull.base r q (hy i).2.2.1
  have hg : Within r q (fun i => T (v i)) (fun i => spin u (y i).2.2) :=
    fun i => Hull.base r q (hy i).2.2.2
  exact (eventual_high a.pos hm (a.edge_estimate hm hf hg)).and
    (eventual_high a.pos hm (a.edge_estimate hm hf.reflect hg.reflect))

end Filters.Match

namespace Filters
open Jets QuakeMoments.Filters.Cycle

def lowCheck (P : Measure Ω) (B : Ω → ℝ → ℝ) (P' : Measure Ω') (B' : Ω' → ℝ → ℝ)
    {h R g Q : ℝ → ℝ} (r : Resolvent h R) (q : Resolvent g Q)
    (p e s K L x : ℝ) (i j : ℤ) : Prop :=
  let l := phase r
  let u := rotation r q
  let G := center l u ⌈L^3⌉₊ (1/L^2)
  let V := difference l
  let A := spin u i * G
  let W := spin u i * V
  let F := spin u j - A
  let ε := K/L^220
  let c := (1-p)/e^3
  let D := triple P B r 1 W s x c
  let H := mixedAt P B r A 1 W s x (1/e^4)
  let J m := pairPower P' B' q A W s x e m 2 - pairPower P B r A W s x e m 2
  (|J 2 - D| ≤ ε) ∧
  (|J 3 - 3*(1-p)*H - (1+(1-p))*D| ≤ ε) ∧
  (∀ Z : Operator, Z = 1 ∨ Z = (phase q).val →
    |triple P B r Z W s x c - triple P' B' q Z W s x c| ≤ ε/2) ∧
  (crossFour P B P' B' r q s x (1/e^4) ε F A W ∧
    crossFour P B P' B' r q s (-x) (1/e^4) ε (turn l F) (turn l A) (turn l W)) ∧
  |pairPower P' B' q G V s 0 e 2 3 - pairPower P B r G V s 0 e 2 3 -
    (1-p)*pairPower P B r 1 V s 0 e 1 3| ≤ ε ∧
  |fourthMoment P' B' q l.val s/e^4 - fourthMoment P B r l.val s/e^4| ≤ ε

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p s K L : ℝ} {t T x : ℕ → ℝ}

lemma low_of_checks
    (h : ∀ x, ∀ i ∈ Orbit.band (⌈L^3⌉₊+1), ∀ j ∈ Orbit.band (2*⌈L^3⌉₊),
      lowCheck P B P' B' r q p e s K L x i j) :
    Low P B P' B' r q p e s K L := by
  have hz (m : ℕ) : (0:ℤ) ∈ Orbit.band m := by simp [Orbit.band]
  exact ⟨fun x i hi => (h x i hi 0 (hz _)).1,
    fun x i hi => (h x i (Orbit.larger hi) 0 (hz _)).2.1,
    fun x i hi => (h x i hi 0 (hz _)).2.2.1,
    fun x i hi j hj => (h x i (Orbit.larger hi) j hj).2.2.2.1,
    (h 0 0 (hz _) 0 (hz _)).2.2.2.2⟩

lemma half_bound {x y : ℝ} (h : |2*x| ≤ y) : |x| ≤ y/2 := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith

variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

set_option maxHeartbeats 1300000 in
lemma sequential_low (d : Trials P B P' B' r q p e b t T (fun _ => 1))
    (K : ℝ) (x : ℕ → ℝ) {i j : ℕ → ℤ}
    (hi : ∀ n, i n ∈ Orbit.band (width T n + 1))
    (hj : ∀ n, j n ∈ Orbit.band (2*width T n)) :
    ∀ᶠ n in atTop, lowCheck P B P' B' r q p e (t n) (max K (n:ℝ))
      (cutoff (T n)) (x n) (i n) (j n) := by
  let l := phase r
  let u := rotation r q
  let G n := center l u (width T n) (1/cutoff (T n)^2)
  let A n := spin u (i n) * G n
  let W n := spin u (i n) * difference l
  let V (_ : ℕ) := difference l
  let J n := spin u (j n)
  have hm := positive_width d.pos
  have ha : Within r q T A := fun n => Hull.centered r q (hm n) _ (hi n)
  have hg : Within r q T G := by
    intro n
    simpa only [spin,zpow_zero,Units.val_one,one_mul,G,l,u] using Hull.centered r q (hm n) (1/cutoff (T n)^2)
      (i := 0) (by simp only [Orbit.band,Finset.mem_Icc]; omega)
  have ho := Within.one r q T
  have hl : Within r q T (fun _ => l.val) := by
    intro n
    simpa only [spin,zpow_zero,Units.val_one,one_mul,l] using Hull.other r q (m := width T n) (i := 0) (by simp only [Orbit.band,Finset.mem_Icc]; omega)
  have hq : Within r q T (fun _ => (phase q).val) := fun n => Hull.phase_right r q (hm n)
  have hv : Differs r q T V := ho.diff hl
  have hw : Differs r q T W := by
    have hx n : i n ∈ Orbit.band (8*width T n) := by
      have h := hi n
      have := hm n
      simp only [Orbit.band,Finset.mem_Icc] at h ⊢
      omega
    refine ⟨fun n => spin u (i n),fun n => spin u (i n)*l.val,
      fun n => Hull.base r q (hx n),fun n => Hull.other r q (hx n),?_⟩
    funext n
    simp [W,difference,mul_sub]
  have hJ : Within r q T J := by
    intro n
    apply Hull.base
    have h := hj n
    simp only [Orbit.band,Finset.mem_Icc] at h ⊢
    omega
  have h2 := eventual_rate K d.pos (d.square_estimate ha hw x le_rfl (by decide : 2 ≤ 3))
  have h3 := eventual_rate K d.pos (d.cube_estimate ha hw x)
  have h4 := eventual_rate K d.pos (d.triple_estimate ho hw x)
  have h5 := eventual_rate K d.pos (d.triple_estimate hq hw x)
  have h6 := eventual_rate K d.pos (d.four_estimate ha hw x hJ)
  have h7 := eventual_rate K d.pos (d.four_estimate ha.reflect hw.reflect (-x) hJ.reflect)
  have h8 := eventual_rate K d.pos (d.square_estimate hg hv 0 (by decide : 2 ≤ 3) le_rfl)
  have h9 := eventual_rate K d.pos (d.fourth_estimate hl)
  filter_upwards [h2,h3,h4,h5,h6,h7,h8,h9] with n a b c f g k z y
  rw [power_triple] at a
  refine ⟨a,b,?_,⟨g,?_⟩,z,y⟩
  · intro Z hZ
    rcases hZ with rfl|rfl
    · exact half_bound c
    exact half_bound f
  · rw [turn_sub]
    exact k

end Filters

namespace Filters.Match
open Jets

variable {R Q : ℝ → ℝ} {r : Resolvent h R} {q : Resolvent g Q}
variable {e b p : ℝ} {t : ℕ → ℝ}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

lemma low_uniform (d : Match P B P' B' r q p e b t) (M : ℝ) :
    let L n := cutoff (total P B P' B' r q b (t n))
    ∃ K, highCost M e ≤ K ∧ ∀ᶠ n in atTop, BothNorms P B P' B' r q (t n) (L n) M →
      Low P B P' B' r q p e (t n) K (L n) := by
  intro L
  let ok (n : ℕ) (y : ℝ × ℤ × ℤ) := BothNorms P B P' B' r q (t n) (L n) M ∧
    y.2.1 ∈ Orbit.band (⌈(L n)^3⌉₊+1) ∧ y.2.2 ∈ Orbit.band (2*⌈(L n)^3⌉₊)
  let check (n : ℕ) (y : ℝ × ℤ × ℤ) (K : ℝ) :=
    lowCheck P B P' B' r q p e (t n) K (L n) y.1 y.2.1 y.2.2
  suffices ∃ K : ℝ, highCost M e ≤ K ∧ ∀ᶠ n in atTop, ∀ y, ok n y → check n y K by
    obtain ⟨K,hK,hk⟩ := this
    refine ⟨K,hK,?_⟩
    filter_upwards [hk] with n hn
    exact fun h => low_of_checks fun x i hi j hj => hn (x,i,j) ⟨h,hi,hj⟩
  apply uniform_checks
  intro v hv y hy
  let T i := total P B P' B' r q b (t (v i))
  have a : Trials P B P' B' r q p e b (fun i => t (v i)) T (fun _ => 1) := by
    refine ⟨d.subsequence hv,rfl,M,fun i => ?_⟩
    rw [mul_one]
    exact (hy i).1
  exact sequential_low a (highCost M e) (fun i => (y i).1) (i := fun i => (y i).2.1)
    (j := fun i => (y i).2.2) (fun i => (hy i).2.1) (fun i => (hy i).2.2)

end Filters.Match

namespace Filters.Match
open Certificate

variable {R Q : ℝ → ℝ} {e b p : ℝ} {t : ℕ → ℝ}
variable {r : Resolvent h R} {q : Resolvent g Q}
variable [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Mixed comparisons for the translated phase filters. -/
lemma mixed_comparison (d : Match P B P' B' r q p e b t) :
    MixedCoefficients P B P' B' r q p e b t := by
  exact ⟨d.high_uniform,fun M _ => d.low_uniform M⟩

/-- Pure signed-pulse comparisons, retaining both even and odd moments. -/
lemma pure_comparison (d : Match P B P' B' r q p e b t) :
    Pure P B P' B' r q p e b t := by
  obtain ⟨ha,hb⟩ := d.regimes
  exact d.pure_of_data (ha.pure r) (hb.pure q)

theorem exclude (d : Match P B P' B' r q p e b t) : False := by
  let V := profile P (intensity r B) R b e
  let U := profile P' (intensity q B') Q b e
  let S n := scale (t n) (V (t n)) (U (t n))
  have hb := d.larger.mean.pos
  refine moment_obstruction (l := atTop) (t := fun n => t n / S n)
    (v := fun n j => V (t n) j / S n) (u := fun n j => U (t n) j / S n)
    (d := fun n => ((1-h (t n)/e)/e) / S n) d.positive.le d.less ?_ ?_
  · exact Eventually.of_forall fun n => signs_normalized (d.delays n)
      (profile_nn _ _ _ hb _ _) (profile_nn _ _ _ hb _ _)
      (d.larger.profile_positive (d.ends n).1.1)
  intro i hi hj
  simp_rw [residual_div hi hj]
  rcases hi.eq_or_lt with h|h
  · subst i
    exact d.second
  exact d.higher_of_comparisons (d.mixed_of_coefficients d.mixed_comparison) d.pure_comparison i h hj

end Filters.Match

lemma exclude_scale [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g) (hlaw : SameTiming P B h P' B' g)
    (hm : RateMoment P B ∨ RateMoment P' B')
    (hn : ∃ t, 0 < t ∧ 0 < h t) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (heq : ∀ t, 0 < t → g t = p * h t) : False := by
  obtain ⟨e, he, ht⟩ := positive_height_of_scale hB.1 hB'.1 hh hg hlaw hn hp.le hp' heq
  have both : RateMoment P B ∧ RateMoment P' B' := by
    rcases hm with h1|h2
    · exact ⟨h1,Transfer.moment_transfer hB.1 hB'.1 hh hg hlaw (by decide) h1⟩
    · exact ⟨Transfer.moment_transfer hB'.1 hB.1 hg hh hlaw.swap (by decide) h2,h2⟩
  have hd n : 0 < Signed.width n := by unfold Signed.width; positivity
  obtain ⟨a,R,Q,r,q,b,d⟩ := Filters.make_match hB hB' hh hg hlaw both.1 both.2 hp hp' heq he ht
    hd tendsto_one_div_add_atTop_nhds_zero_nat
  exact d.exclude

/-- For reversible stationary backgrounds, a finite 256th rate moment in
    either model suffices to identify the triggering curve, its area and the
    background interval laws from the timing law. -/
theorem identify [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (hB : IsBackground P B) (hB' : IsBackground P' B')
    (hh : IsCurve h) (hg : IsCurve g)
    (hlaw : SameTiming P B h P' B' g)
    (hmoment :
      (∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B ω s) ^ (256 : ℕ)) P) ∨
      (∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun ω => (B' ω s) ^ (256 : ℕ)) P')) :
    (∀ t : ℝ, 0 < t → h t = g t) ∧ area h = area g ∧
      SameBackground P B P' B' := by
  apply identify_of_eq hB.1 hB'.1 hh hlaw
  have ha := triggering_iff hB hB' hh hg hlaw
  by_cases hn : ∃ t, 0 < t ∧ 0 < h t
  · obtain ⟨p,hp,heq⟩ := proportional_of_same_timing hB.1 hB'.1 hh hg hlaw hn (ha.mp hn)
    rcases lt_trichotomy p 1 with hl|he|hr
    · exact (exclude_scale hB hB' hh hg hlaw hmoment hn hp hl heq).elim
    · exact hh.ext_pos hg fun t ht => by rw [heq t ht, he, one_mul]
    · have hi : ∀ t, 0 < t → h t = p⁻¹ * g t := by
        intro t ht
        rw [heq t ht, inv_mul_cancel_left₀ hp.ne']
      exact (exclude_scale hB' hB hg hh hlaw.swap hmoment.symm (ha.mp hn)
        (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hr) hi).elim
  · rw [hh.zero_of_inactive hn, hg.zero_of_inactive (mt ha.mpr hn)]

end QuakeMoments
