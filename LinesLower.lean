module
public import Mathlib
public import FamilyLines
@[expose] public section
noncomputable section

namespace LinesLower

open FamilyLines

/-- All merger and movement rates are constant on the history's time domain. -/
def ConstantRates {d : ℕ} (H : History d) : Prop :=
  (∀ i (t : ℝ), 0 ≤ t → H.c i t = H.c i 0) ∧
  (∀ i j (t : ℝ), 0 ≤ t → H.m i j t = H.m i j 0)

/-- There is no movement from any community other than the sampled community. -/
def NoLeafMoves {d : ℕ} [NeZero d] (H : History d) : Prop :=
  ∀ i : Fin d, i ≠ 0 → ∀ (j : Fin d) (t : ℝ), 0 ≤ t → H.m i j t = 0

open scoped Classical
open Filter Topology Function Finset


open Matrix in
/-- The moment map has an invertible derivative at a positive vector with distinct entries.
A small extra entry can therefore be compensated for within the positive orthant. -/
lemma moments (N r : ℕ) :
    ∃ (x : Fin N → ℝ) (y : Fin (N+1) → ℝ),
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      ∀ K : ℕ, r+1 ≤ K → K ≤ r+N → ∑ i, x i ^ K = ∑ i, y i ^ K := by
  let x : Fin N → ℝ := fun i => i.val + (1 : ℝ)
  have hp (i) : 0 < x i := by unfold x; positivity
  have hi : Injective x := by
    intro i j h
    simpa [x,Fin.ext_iff] using h
  let p := fun j : Fin N => j.val + r + 1
  let P := fun z : Fin N → ℝ => fun j : Fin N => ∑ i, z i ^ p j
  let L : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  let D := ContinuousLinearMap.pi fun j : Fin N =>
    ∑ i, (p j • (x i ^ (p j - 1))) • L i
  have hd : HasStrictFDerivAt P D x := by
    apply hasStrictFDerivAt_pi.mpr
    intro j
    exact HasStrictFDerivAt.fun_sum fun i _ => ((L i).hasStrictFDerivAt (x := x)).pow (p j)
  let M := diagonal (fun j => (p j : ℝ)) * (vandermonde x)ᵀ *
    diagonal (fun i => x i ^ r)
  have hm : M.det ≠ 0 := by
    simp only [M,det_mul,det_diagonal,det_transpose]
    refine mul_ne_zero (mul_ne_zero (prod_ne_zero_iff.mpr ?_)
      (det_vandermonde_ne_zero_iff.mpr hi)) (prod_ne_zero_iff.mpr ?_)
    · intro i _
      unfold p
      positivity
    · exact fun i _ => (pow_pos (hp i) _).ne'
  have he (v : Fin N → ℝ) : D v = M.mulVec v := by
    funext j
    simp only [D,ContinuousLinearMap.pi_apply,_root_.sum_apply,
      _root_.smul_apply,L,ContinuousLinearMap.proj_apply,smul_eq_mul,
      nsmul_eq_mul,mulVec,dotProduct,M,mul_diagonal,diagonal_mul,transpose_apply,
      vandermonde_apply,p,Nat.add_sub_cancel,pow_add]
    apply sum_congr rfl
    intros
    ring
  have ho : Filter.map P (𝓝 x) = 𝓝 (P x) := by
    apply hd.map_nhds_eq_of_surj
    apply LinearMap.range_eq_top.mpr
    intro v
    obtain ⟨u,hu⟩ := (mulVec_surjective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm))) v
    exact ⟨u,(he u).trans hu⟩
  have hs : P '' {z | ∀ i, 0 < z i} ∈ 𝓝 (P x) := by
    rw [← ho]
    apply image_mem_map
    exact eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (hp i))
  let g := fun t : ℝ => fun j => P x j - t ^ p j
  have hg : Tendsto g (𝓝[>] 0) (𝓝 (P x)) := by
    have h : Continuous g := by unfold g; fun_prop
    have h0 : g 0 = P x := by ext j; simp [g,p]
    exact h0 ▸ (show Tendsto g (𝓝[>] 0) (𝓝 (g 0)) from h.continuousWithinAt)
  obtain ⟨t,ht,z,hz,heq⟩ := (eventually_mem_nhdsWithin.and (hg.eventually hs)).exists
  refine ⟨x,Fin.cons t z,hp,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ht
    | succ i => simpa using show 0 < z i from hz i
  intro K hK hN
  let j : Fin N := ⟨K-r-1,by omega⟩
  have hj : p j = K := by simp only [p,j]; omega
  have eq := congrFun heq j
  simp only [g,P,hj] at eq
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,eq]
  ring

/-- The two lists index leaves. Both root values are one, with the root movement
factor used only for normalization. -/
structure Star (d : ℕ) where
  s : Fin d → ℝ
  c : Fin d → ℝ
  sp : ∀ i, 0 < s i
  cp : ∀ i, 0 < c i

namespace Star
variable {d e n : ℕ} (A : Star d) (B : Star e)

def w : Fin (d+1) → ℝ := Fin.cons 1 A.s
def rateAt : Fin (d+1) → ℝ := Fin.cons 1 A.c

@[simp] lemma w0 : A.w 0 = 1 := rfl
@[simp] lemma c0 : A.rateAt 0 = 1 := rfl
@[simp] lemma ws (i : Fin d) : A.w i.succ = A.s i := by simp [w]
@[simp] lemma cs (i : Fin d) : A.rateAt i.succ = A.c i := by simp [rateAt]

lemma wp (i) : 0 < A.w i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa using A.sp i

lemma rp (i) : 0 < A.rateAt i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => simpa using A.cp i

def hist : History (d+1) where
  c i _ := A.rateAt i
  m i j _ := if i = 0 then (if j = 0 then 0 else A.w j) else 0
  c_pos i _ _ := A.rp i
  c_cont _ := continuousOn_const
  c_smooth _ := contDiffOn_const
  m_cont _ _ := continuousOn_const
  m_nonneg i j _ _ := by split_ifs <;> first | exact le_rfl | exact (A.wp j).le
  m_self i _ _ := by by_cases h : i = 0 <;> simp [h]

lemma constant : ConstantRates A.hist := ⟨by intros; rfl, by intros; rfl⟩
lemma direct : Direct A.hist := by
  intro i hi t _
  simpa [hist,hi] using A.wp i
lemma still : NoLeafMoves A.hist := by
  intro i hi j t _
  simp [hist,hi]

def pr (i j : Fin (d+1)) := if i = j then A.rateAt i else 0

def total := ∑ i, A.s i

abbrev Loc (n d : ℕ) := Config n (d+1)
def wt (x : Loc n d) := ∏ a, A.w (x a)
lemma wtPos (x : Loc n d) : 0 < A.wt x := prod_pos fun _ _ => A.wp _

/-- Single labels expose only root membership. Two distinct labels at the same
location also expose its merger rate. -/
def Same (x : Loc n d) (y : Loc n e) : Prop :=
  (∀ a, x a = 0 ↔ y a = 0) ∧
  ∀ a b, a ≠ b → A.pr (x a) (x b) = B.pr (y a) (y b)

lemma reset {x : Loc n d} {y : Loc n e} (h : A.Same B x y) (a : Fin n) :
    A.Same B (update x a 0) (update y a 0) := by
  constructor
  · intro i
    by_cases hi : i = a <;> simp [hi,h.1]
  intro i j hij
  by_cases hi : i = a
  · subst i
    simp [update_of_ne hij.symm,pr,eq_comm (a := (0 : Fin (d+1))),h.1,
      eq_comm (a := (0 : Fin (e+1)))]
  by_cases hj : j = a
  · subst j
    simp [hi,pr,h.1]
    by_cases hx : x i = 0
    · simp [hx,(h.1 i).mp hx]
    · simp [mt (h.1 i).mpr hx]
  simp [hi,hj,h.2 i j hij]

/-- Divide by the product over all slots, including labels frozen by earlier mergers. -/
def normW (l : List (Merger n)) (x : Loc n d) (t : ℝ) :=
  weights A.hist l t x / A.wt x

def loss (S : Finset (Fin n)) (x : Loc n d) :=
  (∑ a ∈ S, if x a = 0 then A.total else 0) + killing A.hist S 0 x

lemma lossEq {x : Loc n d} {y : Loc n e} (h : A.Same B x y)
    (ht : A.total = B.total) (S : Finset (Fin n)) :
    A.loss S x = B.loss S y := by
  unfold loss killing
  congr 1
  · simp only [h.1,ht]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · next hi => exact h.2 i j hi.ne
  · rfl

lemma wtReset (x : Loc n d) (a : Fin n) :
    A.wt x = A.w (x a) * A.wt (update x a 0) := by
  unfold wt
  rw [← mul_prod_erase _ _ (mem_univ a),
    ← mul_prod_erase univ (fun i => A.w (update x a 0 i)) (mem_univ a)]
  simp only [update_self,w0,one_mul]
  congr 1
  exact prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]

lemma flow (x : Loc n d) (p : Row n (d+1)) (a : Fin n) (t : ℝ) :
    (∑ i, (A.hist.m i (x a) t * p (update x a i) - A.hist.m (x a) i t * p x)) / A.wt x =
    (if x a = 0 then 0 else p (update x a 0) / A.wt (update x a 0)) -
    (if x a = 0 then A.total else 0) * (p x / A.wt x) := by
  rw [sum_sub_distrib, ← sum_mul, Fin.sum_univ_succ, Fin.sum_univ_succ]
  by_cases ha : x a = 0
  · simp [hist,ha,total,neg_div,mul_div_assoc]
  simp [hist,ha]
  rw [A.wtReset x a,mul_div_mul_left _ _ (A.wp _).ne']

lemma normD {l : List (Merger n)} (hl : Legal l) (x : Loc n d)
    {t : ℝ} (ht : latestTime l < t) :
    HasDerivAt (A.normW l x)
      ((∑ a ∈ activeLines l, if x a = 0 then 0 else A.normW l (update x a 0) t) -
        A.loss (activeLines l) x * A.normW l x t) t := by
  obtain ⟨_,hs⟩ := weightSol A.hist hl
  have h := (hasDerivAt_pi.mp (hs.2.2 t ht) x).div_const (A.wt x)
  unfold normW loss
  rw [rowRhs,sub_div,Finset.sum_div] at h
  simp only [A.flow] at h
  rw [sum_sub_distrib, ← sum_mul] at h
  rw [add_mul, ← sub_sub]
  simpa only [mul_div_assoc] using! h

lemma linearZero {f : ℝ → ℝ} {u t : ℝ} (c : ℝ) (hu : f u = 0)
    (hc : Continuous f) (hd : ∀ v, u < v → HasDerivAt f (-(c * f v)) v)
    (ht : u ≤ t) : f t = 0 := by
  rcases ht.eq_or_lt with he|he
  · exact he ▸ hu
  let g := fun v => Real.exp (c*v) * f v
  have hgc : Continuous g := by unfold g; fun_prop
  have hgd : ∀ v ∈ Set.Ioo u t, HasDerivAt g 0 v := by
    intro v hv
    convert (expD c v).mul (hd v hv.1) using 1
    ring
  obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) he hgc.continuousOn hgd
  have hz := (div_eq_zero_iff.mp hv.symm).resolve_right (sub_ne_zero.mpr he.ne')
  simpa [g,hu,Real.exp_ne_zero] using hz

def countAway (x : Loc n d) := (univ.filter fun i => x i ≠ 0).card

lemma drop {x : Loc n d} {a : Fin n} (ha : x a ≠ 0) :
    countAway (update x a 0) < countAway x := by
  apply card_lt_card
  constructor
  · intro i hi
    by_cases h : i = a <;> simp_all
  · intro h
    have := h (mem_filter.mpr ⟨mem_univ a,ha⟩)
    simp at this

lemma normCont {l : List (Merger n)} (hl : Legal l) (x : Loc n d) :
    Continuous (A.normW l x) := by
  obtain ⟨_,hs⟩ := weightSol A.hist hl
  exact ((continuous_apply x).comp hs.2.1).div_const _

/-- Once the initial values agree, inflow is determined by configurations with
fewer nonroot slots. The difference then solves a homogeneous scalar equation. -/
lemma propagate (htot : A.total = B.total) {l : List (Merger n)} (hl : Legal l)
    (h0 : ∀ x y, A.Same B x y →
      A.normW l x (latestTime l) = B.normW l y (latestTime l))
    (x : Loc n d) (y : Loc n e) (h : A.Same B x y)
    (t : ℝ) (ht : latestTime l ≤ t) : A.normW l x t = B.normW l y t := by
  induction x using WellFounded.induction (measure countAway).wf generalizing y t with
  | h x ih =>
    apply sub_eq_zero.mp
    refine linearZero (f := fun v => A.normW l x v - B.normW l y v)
      (A.loss (activeLines l) x) (sub_eq_zero.mpr (h0 x y h))
      ((A.normCont hl x).sub (B.normCont hl y)) ?_ ht
    intro v hv
    have eq : (∑ a ∈ activeLines l, if x a = 0 then 0 else A.normW l (update x a 0) v) =
        ∑ a ∈ activeLines l, if y a = 0 then 0 else B.normW l (update y a 0) v := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : x a = 0
      · simp [ha,(h.1 a).mp ha]
      simp only [ha,mt (h.1 a).mpr ha,↓reduceIte]
      exact ih _ (drop ha) _ (A.reset B h a) v hv.le
    have hd := (A.normD hl x hv).sub (B.normD hl y hv)
    rw [eq,← A.lossEq B h htot] at hd
    convert hd using 1
    ring

lemma normEq (htot : A.total = B.total) {l : List (Merger n)} (hl : Legal l) :
    ∀ x y, A.Same B x y → ∀ t, latestTime l ≤ t → A.normW l x t = B.normW l y t := by
  induction l with
  | nil =>
    apply A.propagate B htot hl
    intro x y h
    unfold normW
    rw [weights,weights,latestTime,(evolution_well_posed A.hist _ _ le_rfl _).1.1 _ le_rfl,
      (evolution_well_posed B.hist _ _ le_rfl _).1.1 _ le_rfl]
    by_cases hx : ∀ i, x i = 0
    · have hy := fun i => (h.1 i).mp (hx i)
      simp [funext hx,funext hy,wt]
    · have hy : ¬ ∀ i, y i = 0 := fun hy => hx fun i => (h.1 i).mpr (hy i)
      simp [funext_iff,hx,hy]
  | cons m l ih =>
    apply A.propagate B htot hl
    intro x y h
    have hu := (legalTime hl.1).trans hl.2.1.le
    unfold normW
    rw [weights,weights,latestTime,(evolution_well_posed A.hist _ _ hu _).1.1 _ le_rfl,
      (evolution_well_posed B.hist _ _ hu _).1.1 _ le_rfl, mul_div_assoc,mul_div_assoc]
    exact congrArg₂ (· * ·) (h.2 _ _ hl.2.2.2.2) (ih hl.1 x y h m.time hl.2.1.le)

def Moments (n : ℕ) : Prop :=
  A.total = B.total ∧ ∀ K : ℕ, 2 ≤ K → K ≤ n → ∀ g : ℝ → ℝ,
    ∑ i, A.s i ^ K * g (A.c i) = ∑ i, B.s i ^ K * g (B.c i)

abbrev Tag := Prop × ℝ

/-- A slot representing at least two labels reveals the merger rate by itself.
A slot with multiplicity zero contributes no information and is pinned to zero by q. -/
def tag (K : ℕ) (i : Fin (d+1)) : Tag :=
  (K = 0 ∨ i = 0, if 2 ≤ K then A.rateAt i else 0)

def q (K : ℕ) (i : Fin (d+1)) :=
  if K = 0 then (if i = 0 then (1 : ℝ) else 0) else A.w i ^ K

lemma single (hm : A.Moments B n) (K : ℕ) (hk : K ≤ n) (g : Tag → ℝ) :
    ∑ i, A.q K i * g (A.tag K i) = ∑ i, B.q K i * g (B.tag K i) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  rcases K with _|(_|K)
  · simp [tag,q]
  · simp [tag,q,← sum_mul,show (∑ i, A.s i) = ∑ i, B.s i from hm.1]
  · have h : 2 ≤ K+2 := by omega
    simpa [q,tag,h] using hm.2 (K+2) h hk (fun r => g (False,r))

abbrev Mult (n : ℕ) := Fin n → ℕ
def tags (k : Mult n) (x : Loc n d) := fun i => A.tag (k i) (x i)
def mass (k : Mult n) (x : Loc n d) := ∏ i, A.q (k i) (x i)
def avg (k : Mult n) (f : Loc n d → ℝ) := ∑ x, A.mass k x * f x

lemma fiber (k : Mult n) (z : Fin n → Tag) :
    (∑ x, if A.tags k x = z then A.mass k x else 0) =
      ∏ a, ∑ i, A.q (k a) i * (if A.tag (k a) i = z a then 1 else 0) := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : A.tags k x = z
  · have hh : ∀ i, A.tag (k i) (x i) = z i := congrFun h
    simp [h,hh,mass]
  · have hn : ∃ i, A.tag (k i) (x i) ≠ z i := not_forall.mp fun he => h (funext he)
    obtain ⟨i,hi⟩ := hn
    simp only [h,↓reduceIte]
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

lemma byTags (k : Mult n) (G : (Fin n → Tag) → ℝ) (T : Finset (Fin n → Tag))
    (h : ∀ x, A.tags k x ∈ T) :
    A.avg k (fun x => G (A.tags k x)) =
      ∑ z ∈ T, (∑ x, if A.tags k x = z then A.mass k x else 0) * G z := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := T)]
  unfold avg
  exact sum_congr rfl fun x _ => by simp [h x]

lemma unary (hm : A.Moments B n) (k : Mult n) (hk : ∑ i, k i ≤ n)
    (G : (Fin n → Tag) → ℝ) :
    A.avg k (fun x => G (A.tags k x)) = B.avg k (fun x => G (B.tags k x)) := by
  let T := univ.image (A.tags k) ∪ univ.image (B.tags k)
  rw [A.byTags k G T (fun x => mem_union_left _ (mem_image_of_mem _ (mem_univ x))),
    B.byTags k G T (fun x => mem_union_right _ (mem_image_of_mem _ (mem_univ x)))]
  refine sum_congr rfl fun z _ => ?_
  rw [A.fiber,B.fiber]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  exact A.single B hm _ ((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hk)
    (fun u => if u = z i then 1 else 0)

def Edge (k : Mult n) (a b : Fin n) := a ≠ b ∧ k a ≠ 0 ∧ k b ≠ 0

def Agree (k : Mult n) (x : Loc n d) (y : Loc n e) : Prop :=
  A.tags k x = B.tags k y ∧
  ∀ i j, Edge k i j → A.pr (x i) (x j) = B.pr (y i) (y j)

/-- Transfer the multiplicity of a to b. The combined slot records the rate of
the pair that disappears when the two slots are identified. -/
def glue (k : Mult n) (a b : Fin n) : Mult n :=
  update (update k b (k a + k b)) a 0

lemma glueSum {a b : Fin n} {k : Mult n} (h : Edge k a b) :
    ∑ i, glue k a b i = ∑ i, k i := by
  have hb := mem_erase.mpr ⟨h.1.symm,mem_univ b⟩
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ k (mem_univ a),
    ← add_sum_erase _ _ hb,← add_sum_erase _ k hb]
  simp only [glue,update_self,update_of_ne h.1.symm,zero_add,add_assoc]
  congr 2
  exact sum_congr rfl fun i hi => by
    rw [update_of_ne (mem_erase.mp (mem_erase.mp hi).2).1,update_of_ne (mem_erase.mp hi).1]

def supp (k : Mult n) := univ.filter fun i => k i ≠ 0

lemma glueLt {a b : Fin n} {k : Mult n} (h : Edge k a b) :
    (supp (glue k a b)).card < (supp k).card := by
  apply card_lt_card
  constructor
  · intro i hi
    have hh : glue k a b i ≠ 0 := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases ha : i = a
    · simp [ha,glue] at hh
    by_cases hb : i = b
    · simp [hb,h.2.2]
    simpa [glue,ha,hb] using hh
  · intro hs
    have := hs (show a ∈ supp k by simp [supp,h.2.1])
    have hn : glue k a b a ≠ 0 := (mem_filter.mp this).2
    simp [glue] at hn

lemma pullAgree {a b : Fin n} {k : Mult n} (h : Edge k a b)
    {x : Loc n d} {y : Loc n e} (he : A.Agree B (glue k a b) x y) :
    A.Agree B k (update x a (x b)) (update y a (y b)) := by
  have hb : 2 ≤ k a + k b := by have := h.2.1; have := h.2.2; omega
  have tb : A.tag (k a + k b) (x b) = B.tag (k a + k b) (y b) := by
    simpa [tags,glue,h.1.symm] using congrFun he.1 b
  simp [tag,hb,h.2.1] at tb
  have t (p : ℕ) : A.tag p (x b) = B.tag p (y b) := by simp [tag,tb.1,tb.2]
  constructor
  · funext i
    by_cases ha : i = a
    · subst i; simpa [tags] using t (k a)
    by_cases hi : i = b
    · subst i; simpa [tags,ha] using t (k b)
    simpa [tags,glue,ha,hi] using congrFun he.1 i
  intro i j hij
  have nz (v) (hv : k v ≠ 0) (ha : v ≠ a) : glue k a b v ≠ 0 := by
    rw [glue,update_of_ne ha]
    by_cases heq : v = b
    · rw [heq,update_self]; omega
    rwa [update_of_ne heq]
  have nb : glue k a b b ≠ 0 := nz b h.2.2 h.1.symm
  by_cases hi : i = a
  · subst i
    rw [update_self,update_self,update_of_ne hij.1.symm,update_of_ne hij.1.symm]
    by_cases hj : j = b
    · simp [hj,pr,tb.2]
    exact he.2 b j ⟨Ne.symm hj,nb,nz _ hij.2.2 hij.1.symm⟩
  by_cases hj : j = a
  · subst j
    rw [update_self,update_self,update_of_ne hi,update_of_ne hi]
    by_cases hv : i = b
    · simp [hv,pr,tb.2]
    exact he.2 i b ⟨hv,nz _ hij.2.1 hi,nb⟩
  simpa only [update_of_ne hi,update_of_ne hj] using
    he.2 i j ⟨hij.1,nz _ hij.2.1 hi,nz _ hij.2.2 hj⟩

lemma massGlue {a b : Fin n} {k : Mult n} (h : Edge k a b) (x : Loc n d)
    (hx : x a = 0) :
    A.mass k (update x a (x b)) = A.mass (glue k a b) x := by
  have hb := mem_erase.mpr ⟨h.1.symm,mem_univ b⟩
  unfold mass
  conv_lhs =>
    rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _ _ hb]
  conv_rhs =>
    rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase _ _ hb]
  rw [← mul_assoc]
  simp only [glue,update_self,update_of_ne h.1.symm,hx]
  have hm : A.q (k a) (x b) * A.q (k b) (x b) = A.q (k a + k b) (x b) := by
    simp [q,h.2.1,h.2.2,pow_add]
  rw [hm,show A.q 0 0 = 1 by simp [q],one_mul]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [(mem_erase.mp hi).1,(mem_erase.mp (mem_erase.mp hi).2).1]

/-- In swapSum, exchange coordinate a with a dummy variable pinned to zero.
After the exchange the equality constraint fixes the dummy variable to x b. -/
lemma collapse {a b : Fin n} {k : Mult n} (h : Edge k a b) (f : Loc n d → ℝ) :
    A.avg k (fun x => if x a = x b then f x else 0) =
      A.avg (glue k a b) (fun x => f (update x a (x b))) := by
  have hs := swapSum a (fun x i => if x a = x b then
    if i = 0 then A.mass k x * f x else 0 else 0)
  simp only [update_self,update_of_ne h.1.symm,Finset.sum_ite_eq',mem_univ,
    ↓reduceIte] at hs
  unfold avg
  rw [← show (∑ x, if x a = x b then A.mass k x * f x else 0) =
      ∑ x, A.mass k x * (if x a = x b then f x else 0) by simp [mul_ite]]
  refine Eq.trans ?_ (b := ∑ x, if x a = 0 then
    A.mass k (update x a (x b)) * f (update x a (x b)) else 0) ?_
  · simpa [sum_ite, sum_ite_eq, sum_ite_eq'] using hs.symm
  refine sum_congr rfl fun x _ => ?_
  by_cases ha : x a = 0
  · simp [ha,A.massGlue h x ha]
  have hz : A.mass (glue k a b) x = 0 := by
    exact prod_eq_zero (mem_univ a) (by simp [glue,q,ha])
  simp [ha,hz]

abbrev TestFn (n : ℕ) := (d : ℕ) → Star d → Loc n d → ℝ

def Respects (k : Mult n) (F : TestFn n) : Prop :=
  ∀ {d e : ℕ} (C : Star d) (D : Star e) (x y),
    C.total = D.total → C.Agree D k x y → F d C x = F e D y

def edges (k : Mult n) := univ.filter fun p : Fin n × Fin n => Edge k p.1 p.2
def hits (k : Mult n) (x : Loc n d) :=
  (edges k).filter fun p => x p.1 = x p.2

lemma hitsEq {k : Mult n} {x : Loc n d} {y : Loc n e} (h : A.Agree B k x y) :
    hits k x = hits k y := by
  apply filter_congr
  intro p hp
  have hp' := h.2 p.1 p.2 (mem_filter.mp hp).2
  unfold pr at hp'
  split_ifs at hp' with ha hb hb
  · exact iff_of_true ha hb
  · exact False.elim ((A.rp _).ne' hp')
  · exact False.elim ((B.rp _).ne' hp'.symm)
  · exact iff_of_false ha hb

lemma freeAgree {k : Mult n} {x : Loc n d} {y : Loc n e} (ht : A.tags k x = B.tags k y)
    (hx : hits k x = ∅) (hy : hits k y = ∅) : A.Agree B k x y := by
  refine ⟨ht, fun i j hij => ?_⟩
  have hp : (i,j) ∈ edges k := mem_filter.mpr ⟨mem_univ _,hij⟩
  have h₁ : x i ≠ x j := fun h => notMem_empty (i,j)
    (hx ▸ (show (i,j) ∈ hits k x from mem_filter.mpr ⟨hp,h⟩))
  have h₂ : y i ≠ y j := fun h => notMem_empty (i,j)
    (hy ▸ (show (i,j) ∈ hits k y from mem_filter.mpr ⟨hp,h⟩))
  simp [pr,h₁,h₂]

/-- When no positive slots coincide, all observed pair rates vanish. Choose a
function of the tags alone agreeing with F on these configurations. -/
lemma extendFree {k : Mult n} {F : TestFn n} (hf : Respects k F) (s : ℝ) :
    ∃ G : (Fin n → Tag) → ℝ, ∀ {d : ℕ} (C : Star d) (x : Loc n d),
      C.total = s → hits k x = ∅ → F d C x = G (C.tags k x) := by
  let R := fun (z : Fin n → Tag) (v : ℝ) =>
    ∃ (d : ℕ) (C : Star d) (x : Loc n d), C.total = s ∧ hits k x = ∅ ∧
      C.tags k x = z ∧ F d C x = v
  refine ⟨fun z => Classical.epsilon (R z),?_⟩
  intro d C x hs hx
  have h : ∃ v, R (C.tags k x) v := ⟨_,d,C,x,hs,hx,rfl,rfl⟩
  obtain ⟨e,D,y,ht,hy,hz,hv⟩ := Classical.epsilon_spec h
  exact (hf C D x y (hs.trans ht.symm) (C.freeAgree D hz.symm hx hy)).trans hv

def share (k : Mult n) (G : (Fin n → Tag) → ℝ) (F : TestFn n) : TestFn n :=
  fun d C x => (F d C x - G (C.tags k x)) / (hits k x).card

/-- Distribute the difference from the tag function equally among coincident
ordered pairs. Each resulting sum can be reduced by identifying one pair. -/
lemma decompose (k : Mult n) (G : (Fin n → Tag) → ℝ) (F : TestFn n)
    (h : ∀ x, hits k x = ∅ → F d A x = G (A.tags k x)) :
    A.avg k (F d A) = A.avg k (fun x => G (A.tags k x)) +
      ∑ p ∈ edges k, A.avg k (fun x => if x p.1 = x p.2 then share k G F d A x else 0) := by
  unfold avg
  rw [sum_comm (s := edges k),← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,← mul_add,← sum_filter]
  congr 1
  change F d A x = G (A.tags k x) + ∑ _p ∈ hits k x, share k G F d A x
  by_cases he : hits k x = ∅
  · simp [he,h x he]
  have hp : ((hits k x).card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (nonempty_iff_ne_empty.mpr he)).ne'
  rw [sum_const,nsmul_eq_mul,share,mul_div_cancel₀ _ hp]
  ring

/-- Compare arbitrary invariant tests by induction on the number of positive slots. -/
lemma joint (hm : A.Moments B n) (k : Mult n) (hk : ∑ i, k i ≤ n)
    (F : TestFn n) (hf : Respects k F) :
    A.avg k (F d A) = B.avg k (F e B) := by
  induction k using WellFounded.induction (measure fun l : Mult n => (supp l).card).wf
      generalizing F with
  | h k ih =>
    obtain ⟨G,hG⟩ := extendFree hf A.total
    rw [A.decompose k G F (fun x => hG A x rfl),
      B.decompose k G F (fun y => hG B y hm.1.symm), A.unary B hm k hk G]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have h : Edge k p.1 p.2 := (mem_filter.mp hp).2
    rw [A.collapse h,B.collapse h]
    refine ih (glue k p.1 p.2) (glueLt h) (by rwa [glueSum h])
      (fun r C x => share k G F r C (update x p.1 (x p.2))) ?_
    intro r s C D x y ht he
    have ha := C.pullAgree D h he
    simp only [share,hf C D _ _ ht ha,ha.1,C.hitsEq D ha]

/-- Initially each slot represents one label. Its mass cancels the normalization. -/
lemma sameLaw (hm : A.Moments B n) : SameTreeLaw n A.hist B.hist := by
  intro l hl t ht
  let F : TestFn n := fun _ C x => C.normW l x t
  have hf : Respects (fun _ => 1) F := by
    intro r s C D x y hs he
    apply C.normEq D hs hl x y _ t ht.le
    constructor
    · intro i
      simpa [tags,tag] using congrFun he.1 i
    exact fun i j hij => he.2 i j ⟨hij,one_ne_zero,one_ne_zero⟩
  have eq (r : ℕ) (C : Star r) :
      C.avg (fun _ => 1) (F r C) = treeDensity C.hist l t := by
    refine sum_congr rfl fun x _ => ?_
    have hw : C.mass (fun _ => 1) x = C.wt x := by simp [mass,wt,q]
    rw [hw]
    exact mul_div_cancel₀ _ (C.wtPos x).ne'
  rw [← eq d A,← eq e B]
  exact A.joint B hm _ (by simp) F hf

end Star

def unitStar {m : ℕ} (x : Fin m → ℝ) (hx : ∀ i, 0 < x i) : Star m :=
  ⟨x,fun _ => 1,hx,fun _ => one_pos⟩

lemma unitRate {m : ℕ} (x : Fin m → ℝ) (hx : ∀ i, 0 < x i)
    (i : Fin (m+1)) (t : ℝ) : (unitStar x hx).hist.c i t = 1 := by
  change (unitStar x hx).rateAt i = 1
  cases i using Fin.cases <;> simp [unitStar]

/-- Theorem lower (a). One pair of unit-size stars with different community
counts has identical tree laws simultaneously for every sample size up to D - 2. -/
theorem lower_a (D : ℕ) (hD : 3 ≤ D) :
    letI : NeZero (D - 1) := ⟨Nat.sub_ne_zero_of_lt (lt_of_lt_of_le (Nat.lt_of_sub_pos (Nat.succ_pos 1)) hD)⟩
    letI : NeZero D := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 2) hD)⟩
    ∃ (A : History (D - 1)) (B : History D),
      ConstantRates A ∧ ConstantRates B ∧
      Direct A ∧ Direct B ∧
      NoLeafMoves A ∧ NoLeafMoves B ∧
      (∀ i (t : ℝ), 0 ≤ t → A.c i t = 1) ∧
      (∀ i (t : ℝ), 0 ≤ t → B.c i t = 1) ∧
      (∀ n : ℕ, n ≤ D - 2 → SameTreeLaw n A B) ∧
      (∀ t : ℝ, 0 < t →
        (reached A t).card = D - 1 ∧
        (reached B t).card = D ∧
        sizeSum A t (reached A t) = ((D - 1 : ℕ) : ℝ) ∧
        sizeSum B t (reached B t) = (D : ℝ) ∧
        sizeSum A t Finset.univ = ((D - 1 : ℕ) : ℝ) ∧
        sizeSum B t Finset.univ = (D : ℝ)) := by
  obtain ⟨m,rfl⟩ : ∃ m, D = m + 2 := ⟨D-2,by omega⟩
  obtain ⟨x,y,hx,hy,hs⟩ := moments m 0
  let A := unitStar x hx
  let B := unitStar y hy
  refine ⟨A.hist,B.hist,A.constant,B.constant,A.direct,B.direct,A.still,B.still,
    fun i t _ => unitRate x hx i t,fun i t _ => unitRate y hy i t,?_,?_⟩
  · intro n hn
    apply A.sameLaw B
    constructor
    · change ∑ i, x i = ∑ i, y i
      simpa using hs 1 (by omega) (by omega)
    intro K hK hk g
    change ∑ i, x i ^ K * g 1 = ∑ i, y i ^ K * g 1
    rw [← sum_mul,← sum_mul,hs K (by omega) (by omega)]
  intro t ht
  rw [reachedAll A.hist A.direct ht,reachedAll B.hist B.direct ht]
  simp [A,B,sizeSum,unitRate]

lemma Star.fullSize {l : ℕ} (A : Star l) (t : ℝ) :
    sizeSum A.hist t univ = 1 + ∑ i, (A.c i)⁻¹ := by
  unfold sizeSum
  rw [Fin.sum_univ_succ]
  simp [Star.hist]

/-- Theorem lower (b). Two constant stars with the same community count and
movement rates have identical laws through floor(d/2) lines and unequal totals. -/
theorem lower_b (d : ℕ) (hd : 4 ≤ d) :
    letI : NeZero d := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.succ_pos 3) hd)⟩
    ∃ A B : History d,
      ConstantRates A ∧ ConstantRates B ∧
      Direct A ∧ Direct B ∧
      NoLeafMoves A ∧ NoLeafMoves B ∧
      (∀ i j (t : ℝ), 0 ≤ t → A.m i j t = B.m i j t) ∧
      (∀ n : ℕ, n ≤ d / 2 → SameTreeLaw n A B) ∧
      (∀ t : ℝ, 0 ≤ t →
        sizeSum A t Finset.univ ≠ sizeSum B t Finset.univ) := by
  obtain ⟨l,rfl⟩ : ∃ l, d = l + 1 := ⟨d-1,by omega⟩
  let m := (l+1)/2 - 1
  let e := l - (m + (m+1))
  have hm : (l+1)/2 = m+1 := by unfold m; omega
  have hl : l = m + (m+1+e) := by unfold e m; omega
  obtain ⟨x,y,hx,hy,hs⟩ := moments m 1
  let T := Fin m ⊕ Fin (m+1) ⊕ Fin e
  let f : Fin l ≃ T := Fintype.equivOfCardEq (by simpa only [T,Fintype.card_sum,Fintype.card_fin] using hl)
  let s : T → ℝ := Sum.elim x (Sum.elim y (fun _ => 1))
  let c : ℝ → ℝ → T → ℝ := fun u v =>
    Sum.elim (fun _ => u) (Sum.elim (fun _ => v) (fun _ => 1))
  have hp (i) : 0 < s i := by
    rcases i with i|i|i
    · exact hx i
    · exact hy i
    · exact one_pos
  have hc (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (i) : 0 < c u v i := by
    rcases i with i|i|i
    · exact hu
    · exact hv
    · exact one_pos
  let make := fun (u v : ℝ) (hu : 0 < u) (hv : 0 < v) =>
    (⟨s ∘ f,c u v ∘ f,fun i => hp (f i),fun i => hc u v hu hv (f i)⟩ : Star l)
  let A := make 1 2 one_pos (by norm_num)
  let B := make 2 1 (by norm_num) one_pos
  refine ⟨A.hist,B.hist,A.constant,B.constant,A.direct,B.direct,A.still,B.still,
    fun _ _ _ _ => rfl,?_,?_⟩
  · intro n hn
    apply A.sameLaw B
    refine ⟨rfl,?_⟩
    intro K hK hk g
    have eq (u v : ℝ) :
        (∑ i, s (f i) ^ K * g (c u v (f i))) =
        (∑ i, x i ^ K) * g u + ((∑ i, y i ^ K) * g v + e * g 1) := by
      rw [Equiv.sum_comp f (fun i => s i ^ K * g (c u v i))]
      simp [T,Fintype.sum_sum_type,s,c,← sum_mul]
    change (∑ i, s (f i) ^ K * g (c 1 2 (f i))) = ∑ i, s (f i) ^ K * g (c 2 1 (f i))
    rw [eq,eq,hs K hK (by omega)]
    ring
  intro t _
  have eq (u v : ℝ) : (∑ i, (c u v (f i))⁻¹) = m * u⁻¹ + (((m : ℝ)+1) * v⁻¹ + e) := by
    rw [Equiv.sum_comp f (fun i => (c u v i)⁻¹)]
    simp [T,c,Fintype.sum_sum_type]
  rw [A.fullSize,B.fullSize]
  change 1 + (∑ i, (c 1 2 (f i))⁻¹) ≠ 1 + (∑ i, (c 2 1 (f i))⁻¹)
  rw [eq,eq]
  norm_num
  linarith

end LinesLower
