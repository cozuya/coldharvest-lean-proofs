module
public import Mathlib
@[expose] public section

noncomputable section

open scoped BigOperators

namespace NetworkShare

/-- A finite network. `c x y` is the strength of the link between `x` and `y` (zero means no link),
`T` is the set of terminals, and every vertex is linked, perhaps through others, to a terminal. -/
structure IsNetwork {V : Type} [Fintype V]
    (c : V → V → ℝ) (T : Finset V) : Prop where
  symm : ∀ x y, c x y = c y x
  nonneg : ∀ x y, 0 ≤ c x y
  diag : ∀ x, c x x = 0
  reach : ∀ x, ∃ t ∈ T, Relation.ReflTransGen (fun u v => 0 < c u v) x t

/-- `h x` is the chance that a walk from `x`, stepping along links in proportion to their strength,
meets the terminal `b` before any other terminal. -/
def IsPotential {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (b : V) (h : V → ℝ) : Prop :=
  (∀ t ∈ T, h t = if t = b then 1 else 0) ∧
  ∀ x, x ∉ T → ∑ y, c x y * (h x - h y) = 0

def potential {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (b : V) : V → ℝ :=
  Classical.epsilon (fun h : V → ℝ => IsPotential c T b h)

/-- Equilibrium conversions from terminal `a` whose next terminal is `b`. -/
def traffic {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (a b : V) : ℝ :=
  ∑ y, c a y * potential c T b y

/-- All conversions from `a` to other terminals. -/
def total {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (a : V) : ℝ :=
  ∑ b ∈ T.erase a, traffic c T a b

/-- Geometric mean of the fraction of conversions from `a` that end at `b` and the reverse one. -/
def share {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (a b : V) : ℝ :=
  Real.sqrt ((traffic c T a b / total c T a) * (traffic c T b a / total c T b))

/-- The number `d ≥ 0` with `cosh d = 1 / p`. -/
def loss (p : ℝ) : ℝ :=
  Real.log ((1 + Real.sqrt (1 - p ^ 2)) / p)

def Within {V : Type} (K : ℝ) (c c' : V → V → ℝ) : Prop :=
  ∀ x y, c' x y ≤ K * c x y ∧ c x y ≤ K * c' x y

/-- A route from `a` to `b` without repeated vertices that passes no other terminal. -/
def IsRoute {V : Type}
    (c : V → V → ℝ) (T : Finset V) (a b : V) (l : List V) : Prop :=
  l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup ∧
  l.IsChain (fun u v => 0 < c u v) ∧
  ∀ x ∈ l, x ∈ T → x = a ∨ x = b

def RoutesAtMost {V : Type}
    (c : V → V → ℝ) (T : Finset V) (a b : V) (N : ℕ) : Prop :=
  ∀ l : List V, IsRoute c T a b l → l.length ≤ N + 1

open Finset Real Filter Topology
variable {V : Type} [Fintype V] [DecidableEq V] {c c' : V → V → ℝ} {T : Finset V}
  {a b : V} {K : ℝ}

def lap (c : V → V → ℝ) (f : V → ℝ) (x : V) := ∑ y, c x y * (f x - f y)

omit [DecidableEq V] in
lemma lap_sub (c : V → V → ℝ) (f g : V → ℝ) (x : V) :
    lap c (fun y => f y - g y) x = lap c f x - lap c g x := by
  unfold lap
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by ring

omit [DecidableEq V] in
lemma flat (hc : IsNetwork c T) {f : V → ℝ} {x : V} (he : lap c f x = 0)
    (hm : ∀ y, 0 < c x y → f x ≤ f y) (y : V) (hy : 0 < c x y) : f x = f y := by
  have h := (sum_eq_zero_iff_of_nonpos (s := univ) (f := fun z => c x z * (f x - f z))
    (fun z _ => by
      rcases (hc.nonneg x z).eq_or_lt with h|h
      · rw [← h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr (hm z h)))).mp he y (mem_univ y)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy.ne')

omit [DecidableEq V] in
/-- A negative minimum propagates to a terminal. Harmonicity is needed only at negative values. -/
lemma min_pr (hc : IsNetwork c T) (f : V → ℝ)
    (h : ∀ x, f x < 0 → x ∉ T ∧ lap c f x = 0) (v : V) : 0 ≤ f v := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ f ⟨v, mem_univ _⟩
  refine le_trans ?_ (hx v (mem_univ _))
  by_contra! hn
  obtain ⟨t, ht, path⟩ := hc.reach x
  have aux : ∀ z, Relation.ReflTransGen (fun u w => 0 < c u w) x z → f z = f x := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail y z _ hy ih =>
      exact (flat hc (h y (ih ▸ hn)).2 (fun w _ => ih.le.trans (hx w (mem_univ _))) z hy).symm.trans ih
  exact (h t (by rw [aux t path]; exact hn)).1 ht

omit [DecidableEq V] in
lemma zero_pr (hc : IsNetwork c T) (f : V → ℝ) (ht : ∀ x ∈ T, f x = 0)
    (hi : ∀ x, x ∉ T → lap c f x = 0) : f = 0 := by
  funext x
  have h1 := min_pr hc f (fun y hy => by
    have hn : y ∉ T := fun h => hy.ne (ht y h)
    exact ⟨hn, hi y hn⟩) x
  have h2 := min_pr hc (fun z => 0 - f z) (fun y hy => by
    have hn : y ∉ T := fun h => by rw [ht y h, sub_self] at hy; exact lt_irrefl _ hy
    refine ⟨hn, ?_⟩
    rw [lap_sub, hi y hn]
    simp [lap]) x
  change f x = 0
  linarith

/-- Use the identity on terminal rows and the Laplacian on all other rows. -/
def system (c : V → V → ℝ) (T : Finset V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := if x ∈ T then f x else lap c f x
  map_add' f g := by
    ext x
    by_cases h : x ∈ T
    · simp [h]
    simp only [Pi.add_apply, ite_eq_right h, lap, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  map_smul' r f := by
    ext x
    by_cases h : x ∈ T
    · simp [h]
    simp only [Pi.smul_apply, ite_eq_right h, lap, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun y _ => by ring

lemma sys_inj (hc : IsNetwork c T) : Function.Injective (system c T) := by
  intro f g e
  apply sub_eq_zero.mp
  apply zero_pr hc
  · intro x hx
    exact sub_eq_zero.mpr (by simpa [system, hx] using congrFun e x)
  · intro x hx
    change lap c (fun y => f y - g y) x = 0
    rw [lap_sub]
    exact sub_eq_zero.mpr (by simpa [system, hx] using congrFun e x)

theorem potential_exists_unique {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (hc : IsNetwork c T) (b : V) :
    ∃! h : V → ℝ, IsPotential c T b h := by
  let r := fun x => if x ∈ T then (if x = b then (1:ℝ) else 0) else 0
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.mp (sys_inj hc)) r
  refine ⟨f, ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · simpa [system, r, hx] using congrFun hf x
  · simpa [system, r, hx, lap] using congrFun hf x
  · intro g hg
    apply sys_inj hc
    rw [hf]
    funext x
    by_cases h : x ∈ T
    · simp [system, r, h, hg.1 x h]
    · simp [system, r, h, lap, hg.2 x h]

lemma pot (hc : IsNetwork c T) (b : V) : IsPotential c T b (potential c T b) :=
  Classical.epsilon_spec (potential_exists_unique c T hc b).exists

lemma pot_nn (hc : IsNetwork c T) (b x : V) : 0 ≤ potential c T b x := by
  apply min_pr hc
  intro y hy
  have h : y ∉ T := by
    intro h
    rw [(pot hc b).1 y h] at hy
    split at hy <;> norm_num at hy
  exact ⟨h, (pot hc b).2 y h⟩

lemma tr_nn (hc : IsNetwork c T) (a b : V) : 0 ≤ traffic c T a b :=
  sum_nonneg fun y _ => mul_nonneg (hc.nonneg a y) (pot_nn hc b y)

lemma tr_le (hc : IsNetwork c T) (hb : b ∈ T) (hab : a ≠ b) :
    traffic c T a b ≤ total c T a :=
  single_le_sum (f := traffic c T a) (fun y _ => tr_nn hc a y)
    (mem_erase.mpr ⟨hab.symm, hb⟩)

/-- Sum over ordered pairs, counting each undirected edge twice. -/
def en (c : V → V → ℝ) (f g : V → ℝ) :=
  ∑ x, ∑ y, c x y * (f x - f y) * (g x - g y)

omit [DecidableEq V] in
lemma green (hc : IsNetwork c T) (f g : V → ℝ) :
    en c f g = 2 * ∑ x, f x * lap c g x := by
  unfold en lap
  rw [two_mul]
  simp only [mul_sum]
  conv_rhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [hc.symm y x]
  ring

omit [DecidableEq V] in
lemma en_sym (c : V → V → ℝ) (f g : V → ℝ) : en c f g = en c g f := by
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

lemma response (hc : IsNetwork c T) (ha : a ∈ T) (b : V)
    {f : V → ℝ} (hf : ∀ x ∈ T, f x = if x = a then 1 else 0) :
    en c f (potential c T b) = 2 * lap c (potential c T b) a := by
  rw [green hc, sum_eq_single a, hf a ha, ite_eq_left rfl, one_mul]
  · intro x _ hx
    by_cases h : x ∈ T
    · rw [hf x h, ite_eq_right hx, zero_mul]
    · simp [lap, (pot hc b).2 x h]
  · simp

lemma lap_off (hc : IsNetwork c T) (ha : a ∈ T) (hab : a ≠ b) :
    lap c (potential c T b) a = -traffic c T a b := by
  simp [lap, traffic, (pot hc b).1 a ha, hab]

lemma tr_sym (hc : IsNetwork c T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    traffic c T a b = traffic c T b a := by
  have h := en_sym c (potential c T a) (potential c T b)
  rw [response hc ha b (pot hc a).1, response hc hb a (pot hc b).1,
    lap_off hc ha hab, lap_off hc hb hab.symm] at h
  linarith

lemma lap_on (hc : IsNetwork c T) (ha : a ∈ T) :
    lap c (potential c T a) a = total c T a := by
  have h := green hc (fun _ => 1) (potential c T a)
  simp only [en, sub_self, mul_zero, zero_mul, sum_const_zero, one_mul] at h
  have e : ∑ x ∈ T, lap c (potential c T a) x = 0 := by
    rw [sum_subset (f := lap c (potential c T a)) (subset_univ T) (fun x _ hx => (pot hc a).2 x hx)]
    linarith
  rw [← add_sum_erase _ _ ha] at e
  have e' : ∑ x ∈ T.erase a, lap c (potential c T a) x = -total c T a := by
    unfold total
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x hx => by
      obtain ⟨hn, ht⟩ := mem_erase.mp hx
      rw [lap_off hc ht hn, tr_sym hc ht ha hn]
  linarith

lemma ratio_bounds (hc : IsNetwork c T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) : traffic c T a b / total c T a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (tr_nn hc a b) hta.le, (div_le_one hta).mpr (tr_le hc hb hab)⟩

theorem share_basics {V : Type} [Fintype V] [DecidableEq V]
    (c : V → V → ℝ) (T : Finset V) (hc : IsNetwork c T)
    (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b) :
    traffic c T a b = traffic c T b a ∧ 0 ≤ traffic c T a b ∧
    0 ≤ share c T a b ∧ share c T a b ≤ 1 := by
  refine ⟨tr_sym hc ha hb hab, tr_nn hc a b, sqrt_nonneg _, ?_⟩
  have h := ratio_bounds hc hb hab hta
  have g := ratio_bounds hc ha hab.symm htb
  simpa [share] using sqrt_le_sqrt (mul_le_mul h.2 g.2 g.1 zero_le_one)

lemma loss_pos {p : ℝ} (h : 0 < p) (h' : p < 1) : 0 < loss p :=
  Real.log_pos ((one_lt_div h).mpr (by linarith [sqrt_nonneg (1-p^2)]))

lemma cosh_loss {p : ℝ} (h : 0 < p) (h' : p < 1) : cosh (loss p) = 1 / p := by
  have e := sq_sqrt (show 0 ≤ 1 - p^2 by nlinarith)
  unfold loss
  rw [cosh_eq, exp_neg, exp_log (by positivity)]
  field_simp
  nlinarith

def Same (c c' : V → V → ℝ) := ∀ x y, 0 < c x y ↔ 0 < c' x y

omit [DecidableEq V] in
lemma same_of (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Within K c c') :
    Same c c' := by
  intro x y
  constructor
  · intro hp
    exact (hc'.nonneg x y).lt_of_ne fun e => by
      have := (h x y).2
      rw [← e,mul_zero] at this
      exact hp.not_ge this
  · intro hp
    exact (hc.nonneg x y).lt_of_ne fun e => by
      have := (h x y).1
      rw [← e,mul_zero] at this
      exact hp.not_ge this

/-- Restrict the negative of the second potential to the zero set of the first.
At negative vertices this set contains every neighbor, so the minimum principle applies. -/
lemma pot_zero (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Same c c')
    (b x : V) (hx : potential c T b x = 0) : potential c' T b x = 0 := by
  let f := fun y => if potential c T b y = 0 then -potential c' T b y else 0
  have e : 0 ≤ f x := by
    apply min_pr hc'
    intro y hy
    have hz : potential c T b y = 0 := by
      by_contra hn
      simp [f,hn] at hy
    have ht : y ∉ T := by
      intro ht
      have hh := ((pot hc' b).1 y ht).trans (((pot hc b).1 y ht).symm.trans hz)
      simp [f,hh] at hy
    refine ⟨ht,?_⟩
    rw [← neg_zero, ← (pot hc' b).2 y ht, ← sum_neg_distrib]
    apply sum_congr rfl
    intro z _
    rcases (hc'.nonneg y z).eq_or_lt with hh|hh
    · simp [← hh]
    have hz' := (flat hc (f:=potential c T b) ((pot hc b).2 y ht)
      (fun w _ => hz.le.trans (pot_nn hc b w)) z ((h _ _).mpr hh)).symm.trans hz
    simp only [f,hz,hz',↓reduceIte]
    ring
  simp [f,hx] at e
  exact le_antisymm e (pot_nn hc' b x)

lemma sum_zero_transfer {α : Type} {s : Finset α} {f g : α → ℝ} (hn : ∀ y, 0 ≤ f y)
    (hh : ∀ y, f y = 0 → g y = 0) (h : ∑ y ∈ s, f y = 0) : ∑ y ∈ s, g y = 0 :=
  sum_eq_zero fun y hy => hh y ((sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp h y hy)

lemma tr_zero (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Same c c')
    (a b : V) : traffic c T a b = 0 → traffic c' T a b = 0 := by
  apply sum_zero_transfer (fun y => mul_nonneg (hc.nonneg a y) (pot_nn hc b y))
  intro y hy
  rcases mul_eq_zero.mp hy with e|e
  · have hh := le_antisymm (le_of_not_gt (mt (h a y).mpr e.not_gt)) (hc'.nonneg a y)
    rw [hh,zero_mul]
  · rw [pot_zero hc hc' h b y e,mul_zero]

lemma total_pos (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Same c c')
    (ha : 0 < total c T a) : 0 < total c' T a := by
  refine (sum_nonneg (fun y _ => tr_nn hc' a y) (s:=T.erase a)).lt_of_ne fun e => ha.ne' ?_
  exact sum_zero_transfer (tr_nn hc' a) (tr_zero hc' hc (fun x y => (h x y).symm) a) e.symm

lemma ratio_one (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Same c c')
    (hb : b ∈ T) (hab : a ≠ b) (hta : 0 < total c T a)
    (e : traffic c T a b / total c T a = 1) : traffic c' T a b / total c' T a = 1 := by
  have hm : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
  have hx := (div_eq_one_iff_eq hta.ne').mp e
  unfold total at hx
  rw [← add_sum_erase _ _ hm] at hx
  have hy := sum_zero_transfer (tr_nn hc a) (tr_zero hc hc' h a)
    (show ∑ y ∈ (T.erase a).erase b, traffic c T a y = 0 by linarith)
  apply (div_eq_one_iff_eq (total_pos hc hc' h hta).ne').mpr
  unfold total
  rw [← add_sum_erase _ _ hm, hy,add_zero]

lemma share_one (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Same c c')
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hta : 0 < total c T a)
    (htb : 0 < total c T b) (e : share c T a b = 1) : share c' T a b = 1 := by
  have u := ratio_bounds hc hb hab hta
  have v := ratio_bounds hc ha hab.symm htb
  unfold share at *
  have he := sq_sqrt (mul_nonneg u.1 v.1)
  rw [e,one_pow] at he
  rw [ratio_one hc hc' h hb hab hta (le_antisymm u.2 (he.le.trans (mul_le_of_le_one_right u.1 v.2))),
    ratio_one hc hc' h ha hab.symm htb (le_antisymm v.2 (he.le.trans (mul_le_of_le_one_left v.1 u.2))),
    mul_one,sqrt_one]

lemma share_form (hc : IsNetwork c T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) :
    share c T a b = traffic c T a b / (√(total c T a) * √(total c T b)) := by
  unfold share
  rw [← tr_sym hc ha hb hab,div_mul_div_comm,← sq,sqrt_div (sq_nonneg _),
    sqrt_sq (tr_nn hc a b),sqrt_mul hta.le]

lemma transfer (hc : IsNetwork c T) (hc' : IsNetwork c' T) (h : Same c c')
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hta : 0 < total c T a)
    (htb : 0 < total c T b) :
    0 < total c' T a ∧ 0 < total c' T b ∧
    (share c' T a b = 0 ↔ share c T a b = 0) ∧ (share c' T a b = 1 ↔ share c T a b = 1) := by
  have ta := total_pos hc hc' h hta
  have tb := total_pos hc hc' h htb
  have hs : Same c' c := fun x y => (h x y).symm
  refine ⟨ta,tb,?_,share_one hc' hc hs ha hb hab ta tb,share_one hc hc' h ha hb hab hta htb⟩
  rw [share_form hc ha hb hab hta,share_form hc' ha hb hab ta,
    div_eq_zero_iff,div_eq_zero_iff, or_iff_left (by positivity),or_iff_left (by positivity)]
  exact ⟨tr_zero hc' hc hs a b,tr_zero hc hc' h a b⟩

section Flow
variable {j : V → V → ℝ} {z : V → ℝ} {J : ℝ} {N : ℕ}
def Down (j : V → V → ℝ) (x y : V) := 0 < j x y

omit [Fintype V] [DecidableEq V] in
lemma downhill {l : List V} (hz : ∀ x y, Down j x y → z y < z x)
    (hl : l.IsChain (Down j)) : l.Nodup := by
  let R := fun x y => z y < z x
  have : Trans R R R := ⟨fun h k => lt_trans k h⟩
  have hp : l.IsChain R := hl.imp (fun {_ _} h => hz _ _ h)
  exact hp.pairwise.imp (fun {x y} h e => by subst y; exact lt_irrefl _ h)

omit [Fintype V] [DecidableEq V] in
lemma chain_end {x y : V} {l : List V} (hl : (x::y::l).IsChain (Down j)) :
    (∃ u v, (x::y::l).getLast? = some v ∧ Down j u v) ∧
    ∀ w ∈ y::l, ∃ u, Down j u w := by
  induction l generalizing x y with
  | nil =>
    exact ⟨⟨x,y,rfl,hl.rel⟩,by simpa using (show ∃ u, Down j u y from ⟨x,hl.rel⟩)⟩
  | cons v l ih =>
    obtain ⟨h1,h2⟩ := ih (List.isChain_cons_cons.mp hl).2
    refine ⟨by simpa using h1, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact ⟨x,hl.rel⟩
    · exact h2 w h

omit [DecidableEq V] in
/-- The rank of x is the maximum length of a downhill path starting there.
Every downhill edge lowers rank by at least one. A longest nonempty path from a ends at b. -/
lemma flow_rank (hz : ∀ x y, Down j x y → z y < z x)
    (he : ∀ x y, Down j x y → 0 < c x y ∧ (y ∈ T → y = a ∨ y = b))
    (hext : ∀ u v, Down j u v → v ≠ b → ∃ w, Down j v w)
    (hr : RoutesAtMost c T a b N) :
    ∃ r : V → ℝ, r a - r b ≤ N ∧ ∀ x y, Down j x y → 1 ≤ r x - r y := by
  classical
  let P := fun (x : V) (n : ℕ) => ∃ l : List V, (x::l).IsChain (Down j) ∧ l.length = n
  let r := fun x => Nat.findGreatest (P x) (Fintype.card V)
  have spec (x : V) : P x (r x) :=
    Nat.findGreatest_spec (Nat.zero_le _) (show P x 0 from ⟨[],by simp,rfl⟩)
  have mx (x : V) (l : List V) (hl : (x::l).IsChain (Down j)) : l.length ≤ r x := by
    have := (downhill hz hl).length_le_card
    simp only [List.length_cons] at this
    exact Nat.le_findGreatest (P:=P x) (by omega) ⟨l,hl,rfl⟩
  refine ⟨fun x => (r x:ℝ),?_,?_⟩
  · suffices h : r a ≤ N by
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by dsimp only; exact_mod_cast h)
    obtain ⟨l,hl,el⟩ := spec a
    cases l with
    | nil => simp at el; omega
    | cons y l =>
      obtain ⟨⟨u,v,ev,hv⟩,hmem⟩ := chain_end hl
      have vb : v = b := by
        by_contra hn
        obtain ⟨w,hw⟩ := hext u v hv hn
        have ext : ((a::y::l) ++ [w]).IsChain (Down j) :=
          List.isChain_append.mpr ⟨hl,by simp,by simpa [ev] using hw⟩
        have := mx a ((y::l) ++ [w]) ext
        simp only [List.length_append,List.length_cons,List.length_nil] at this el
        omega
      subst v
      have hh := hr _ ⟨rfl,ev,downhill hz hl,hl.imp (fun {_ _} h => (he _ _ h).1),by
        intro w hw ht
        rcases List.mem_cons.mp hw with rfl|h
        · exact .inl rfl
        obtain ⟨u,hu⟩ := hmem w h
        exact (he _ _ hu).2 ht⟩
      rw [List.length_cons,el] at hh
      omega
  · intro x y h
    obtain ⟨l,hl,el⟩ := spec y
    have hh := mx x (y::l) (.cons_cons h hl)
    rw [List.length_cons,el,add_comm] at hh
    exact le_sub_iff_add_le.mpr (by dsimp only; exact_mod_cast hh)

def slopeT (t : ℝ) := 1 / (cosh t)^2

lemma dtanh (t : ℝ) : HasDerivAt tanh (slopeT t) t := by
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
  simp only [← sq,cosh_sq_sub_sinh_sq] at h
  exact h

lemma slopeT_dec {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : slopeT y ≤ slopeT x := by
  exact one_div_le_one_div_of_le (by positivity : 0 < cosh x ^ 2)
    (pow_le_pow_left₀ (cosh_pos x).le
      (cosh_strictMonoOn.monotoneOn hx (hx.trans hy) hy) 2)

lemma tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    tanh x ≤ tanh t + slopeT t * (x-t) := by
  have h (a b : ℝ) (hab : a < b) := exists_hasDerivAt_eq_slope tanh slopeT hab
    ((show Differentiable ℝ tanh from fun z => (dtanh z).differentiableAt).continuous.continuousOn)
    (fun z _ => dtanh z)
  rcases lt_trichotomy x t with hl|rfl|hl
  · obtain ⟨u,hu,e⟩ := h x t hl
    have hh := slopeT_dec (hx.trans hu.1.le) hu.2.le
    rw [e] at hh
    linarith [(le_div_iff₀ (sub_pos.mpr hl)).mp hh]
  · simp
  · obtain ⟨u,hu,e⟩ := h t x hl
    have hh := slopeT_dec ht hu.1.le
    rw [e] at hh
    linarith [(div_le_iff₀ (sub_pos.mpr hl)).mp hh]

def Diverges (j : V → V → ℝ) (a b : V) (J : ℝ) :=
  ∀ x, ∑ y, j x y = (if x = a then J else 0) - (if x = b then J else 0)

lemma flow_sum (hs : ∀ x y, j x y = -j y x) (hd : Diverges j a b J) (f : V → ℝ) :
    ∑ x, ∑ y, j x y * (f x - f y) = 2 * J * (f a - f b) := by
  unfold Diverges at hd
  have h : ∑ x, ∑ y, j x y * f x = J * (f a - f b) := by
    simp only [← sum_mul,hd,sub_mul,ite_mul,zero_mul,sum_sub_distrib]
    simp [mul_sub]
  have h' : ∑ x, ∑ y, j x y * f y = -(J * (f a - f b)) := by
    rw [sum_comm,← h, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by rw [hs y x,neg_mul]
  simp only [mul_sub,sum_sub_distrib] at *
  rw [h,h']
  ring

/-- Use the tangent line at d/(2N). Its nonnegative intercept can be charged to the
rank drop on each edge. The resulting bound telescopes by the divergence identity. -/
lemma flow_bound (hs : ∀ x y, j x y = -j y x) (hd : Diverges j a b J)
    (hj : 0 < J) (hz : ∀ x y, Down j x y → z y < z x)
    (he : ∀ x y, Down j x y → 0 < c x y ∧ (y ∈ T → y = a ∨ y = b))
    (hr : RoutesAtMost c T a b N) (hn : 0 < (N:ℝ))
    {d : ℝ} (hdz : z a - z b = d) (hp : 0 < d) :
    ∑ x, ∑ y, j x y * tanh ((z x - z y)/2) ≤ 2 * J * N * tanh (d/(2*N)) := by
  have ext (u v : V) (h : Down j u v) (hv : v ≠ b) : ∃ w, Down j v w := by
    by_contra! he'
    have ha : ∀ w, j v w ≤ 0 := fun w => le_of_not_gt (he' w)
    have hneg := sum_neg' (s := univ) (fun w _ => ha w)
      ⟨u,mem_univ _,by rw [hs]; exact neg_neg_of_pos h⟩
    rw [hd v,ite_eq_right hv] at hneg
    split at hneg <;> linarith
  obtain ⟨r, hN, hrank⟩ := flow_rank hz he ext hr
  let t := d/(2*N)
  have ht : 0 ≤ t := by unfold t; positivity
  let B := tanh t - slopeT t*t
  have hB : 0 ≤ B := by
    have := tangent le_rfl ht
    rw [tanh_zero] at this
    unfold B; linarith
  let f := fun x => B*r x + slopeT t*(z x/2)
  have step (x y : V) (h : Down j x y) : tanh ((z x-z y)/2) ≤ f x - f y := by
    have := tangent (half_pos (sub_pos.mpr (hz x y h))).le ht
    have h1 := mul_le_mul_of_nonneg_left (hrank x y h) hB
    unfold f B at *
    linarith
  calc
    _ ≤ ∑ x, ∑ y, j x y * (f x - f y) := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rcases lt_trichotomy 0 (j x y) with h|h|h
      · exact mul_le_mul_of_nonneg_left (step x y h) h.le
      · simp [← h]
      · have h' := step y x (by unfold Down; rw [hs]; linarith)
        rw [← neg_sub (z x),neg_div,tanh_neg] at h'
        exact mul_le_mul_of_nonpos_left (by linarith) h.le
    _ ≤ _ := by
      rw [flow_sum hs hd]
      have ht' : t*N=d/2 := by unfold t; field_simp
      have hh := mul_le_mul_of_nonneg_left hN hB
      change 2 * J * (f a - f b) ≤ 2 * J * N * tanh t
      rw [mul_assoc (2 * J)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold f B at *
      rw [← hdz] at ht'
      linarith [congrArg (fun x => slopeT t*x) ht']
end Flow

def flux (c : V → V → ℝ) (u v : V → ℝ) (x y : V) :=
  c x y * (u x * v y - v x * u y) / 2

lemma tanh_half (s : ℝ) : sinh s * tanh (s/2) = cosh s - 1 := by
  rw [tanh_eq_sinh_div_cosh]
  conv_lhs => lhs; rw [show s = 2*(s/2) by ring,sinh_two_mul]
  conv_rhs => lhs; rw [show s = 2*(s/2) by ring,cosh_two_mul]
  have := cosh_pos (s/2)
  field_simp
  linarith [cosh_sq_sub_sinh_sq (s/2)]

section Polar
variable {u v z r : V → ℝ}

omit [Fintype V] [DecidableEq V] in
lemma polar_flow (hu : ∀ x, u x = r x * exp (z x)) (hv : ∀ x, v x = r x * exp (-z x))
    (c : V → V → ℝ) (x y : V) :
    flux c u v x y = c x y * r x * r y * sinh (z x - z y) := by
  rw [flux,hu,hu,hv,hv,sinh_eq,neg_sub,sub_eq_add_neg (z x),sub_eq_add_neg (z y),exp_add,exp_add]
  ring

omit [Fintype V] [DecidableEq V] in
lemma polar_energy (hu : ∀ x, u x = r x * exp (z x)) (hv : ∀ x, v x = r x * exp (-z x))
    (c : V → V → ℝ) (x y : V) :
    c x y * (u x-u y) * (v x-v y) + 2 * flux c u v x y * tanh ((z x-z y)/2)
      = c x y * (r x-r y)^2 := by
  rw [polar_flow hu hv, show 2 * (c x y * r x * r y * sinh (z x - z y)) *
      tanh ((z x-z y)/2) = 2 * (c x y * r x * r y) *
      (sinh (z x-z y)*tanh ((z x-z y)/2)) by ring, tanh_half]
  rw [hu,hu,hv,hv,cosh_eq,neg_sub,sub_eq_add_neg (z x),sub_eq_add_neg (z y),exp_add,exp_add]
  rw [exp_neg,exp_neg]
  field_simp
  ring

lemma edge_bound {l H E Q : ℝ} (hl : |l| ≤ H) (he : 0 ≤ E + 2*Q) (hq : 0 ≤ Q) :
    l * E ≤ H * (E + 4*Q) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hl
  linarith [mul_le_mul_of_nonneg_right h2 he,mul_le_mul_of_nonneg_right h1 hq]

lemma polar_bound {l : V → V → ℝ} {H J d : ℝ} {N : ℕ}
    (hc : IsNetwork c T) (hH : 0 ≤ H) (hl : ∀ x y, |l x y| ≤ H)
    (hu : ∀ x, u x = r x * exp (z x)) (hv : ∀ x, v x = r x * exp (-z x))
    (hr : ∀ x, 0 ≤ r x) (ht : ∀ x ∈ T, x ≠ a → x ≠ b → u x = 0 ∧ v x = 0)
    (he : en c u v = 0) (hj : Diverges (flux c u v) a b J) (hJ : 0 < J)
    (hz : z a - z b = d) (hd : 0 < d)
    (hn : 0 < (N:ℝ)) (routes : RoutesAtMost c T a b N) :
    en (fun x y => l x y * c x y) u v ≤ 8*H*J*N*tanh (d/(2*N)) := by
  let j := flux c u v
  have hs (x y : V) : j x y = -j y x := by
    unfold j flux
    rw [hc.symm]
    ring
  have down (x y : V) (h : Down j x y) : z y < z x := by
    unfold Down j at h
    rw [polar_flow hu hv] at h
    exact sub_pos.mp (sinh_pos_iff.mp (pos_of_mul_pos_right h
      (mul_nonneg (mul_nonneg (hc.nonneg x y) (hr x)) (hr y))))
  have edge (x y : V) (h : Down j x y) : 0 < c x y ∧ (y ∈ T → y = a ∨ y = b) := by
    unfold Down j flux at h
    constructor
    · exact (hc.nonneg x y).lt_of_ne (fun e => by simp [← e] at h)
    · intro hy
      by_contra! h'
      obtain ⟨h1,h2⟩ := ht y hy h'.1 h'.2
      simp [h1,h2] at h
  have hp (x y : V) (h : Down j x y) : 0 ≤ j x y * tanh ((z x-z y)/2) := by
    rw [tanh_eq_sinh_div_cosh]
    exact mul_nonneg (le_of_lt h) (div_nonneg
      (sinh_pos_iff.mpr (half_pos (sub_pos.mpr (down x y h)))).le (cosh_pos _).le)
  have nn (x y : V) : 0 ≤ j x y * tanh ((z x-z y)/2) := by
    rcases lt_trichotomy 0 (j x y) with h|h|h
    · exact hp x y h
    · simp [← h]
    · have hh := hp y x (by unfold Down; rw [hs]; linarith)
      rwa [hs y x,← neg_sub (z x),neg_div,tanh_neg,neg_mul_neg] at hh
  have hf := flow_bound hs hj hJ down edge routes hn hz hd
  calc
    _ ≤ H * (en c u v + 4 * ∑ x, ∑ y, j x y * tanh ((z x-z y)/2)) := by
      simp only [en,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      rw [mul_assoc (l x y),mul_assoc (l x y)]
      apply edge_bound (hl x y) _ (nn x y)
      rw [← mul_assoc,show j = flux c u v from rfl,polar_energy hu hv]
      exact mul_nonneg (hc.nonneg x y) (sq_nonneg _)
    _ ≤ _ := by rw [he]; linarith [mul_le_mul_of_nonneg_left hf hH]
end Polar

/-- Subtract the fixed boundary rows to make the operator linear in the conductances. -/
def sysL (T : Finset V) : (V → V → ℝ) →ₗ[ℝ] ((V → ℝ) →L[ℝ] (V → ℝ)) where
  toFun c := (system c T - system 0 T).toContinuousLinearMap
  map_add' c d := by
    ext f x
    by_cases h : x ∈ T <;> simp [system,h,lap,add_mul,sum_add_distrib]
  map_smul' r c := by
    ext f x
    by_cases h : x ∈ T <;> simp [system,h,lap,mul_assoc,mul_sum]

def op (T : Finset V) (c : V → V → ℝ) := (system c T).toContinuousLinearMap

lemma op_unit (hc : IsNetwork c T) : IsUnit (op T c) := by
  let e := LinearEquiv.ofBijective (system c T)
    ⟨sys_inj hc, LinearMap.injective_iff_surjective.mp (sys_inj hc)⟩
  exact ⟨e.toContinuousLinearEquiv.toUnit,rfl⟩

lemma op_diff (T : Finset V) : Differentiable ℝ (op T) := by
  have he : op T = fun c => (sysL T).toContinuousLinearMap c + op T 0 := by
    funext c
    change op T c = op T c - op T 0 + op T 0
    rw [sub_add_cancel]
  rw [he]
  exact (sysL T).toContinuousLinearMap.differentiable.add_const _

section Diff
variable {C : ℝ → V → V → ℝ} {t : ℝ}

lemma pot_diff (hc : ∀ s, IsNetwork (C s) T) (dc : DifferentiableAt ℝ C t) (b x : V) :
    DifferentiableAt ℝ (fun s => potential (C s) T b x) t := by
  let r := fun y => if y ∈ T then (if y = b then (1:ℝ) else 0) else 0
  have e : (fun s => potential (C s) T b) =
      fun s => (Ring.inverse (op T (C s))) r := by
    funext s
    have h : op T (C s) (potential (C s) T b) = r := by
      funext y
      by_cases hy : y ∈ T
      · simp [op,system,r,hy,(pot (hc s) b).1 y hy]
      · simp [op,system,r,hy,lap,(pot (hc s) b).2 y hy]
    rw [← h, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ (op_unit (hc s))]
    rfl
  have h : DifferentiableAt ℝ (fun s => potential (C s) T b) t := by
    rw [e]
    exact ((differentiableAt_inverse (𝕜:=ℝ) (op_unit (hc t))).comp t
      ((op_diff T _).comp t dc)).clm_apply (differentiableAt_const r)
  exact differentiableAt_pi.mp h x

lemma traffic_diff (hc : ∀ s, IsNetwork (C s) T) (dc : DifferentiableAt ℝ C t) (a b : V) :
    DifferentiableAt ℝ (fun s => traffic (C s) T a b) t := by
  unfold traffic
  exact DifferentiableAt.fun_sum fun y _ =>
    (differentiableAt_pi.mp (differentiableAt_pi.mp dc a) y).mul (pot_diff hc dc b y)

lemma total_diff (hc : ∀ s, IsNetwork (C s) T) (dc : DifferentiableAt ℝ C t) (a : V) :
    DifferentiableAt ℝ (fun s => total (C s) T a) t :=
  DifferentiableAt.fun_sum fun y _ => traffic_diff hc dc a y

def mix (T : Finset V) (a b : V) (A B : ℝ) (c : V → V → ℝ) (x : V) :=
  A * potential c T a x + B * potential c T b x

lemma mix_bd (hc : IsNetwork c T) (a b : V) (A B : ℝ) {x : V} (hx : x ∈ T) :
    mix T a b A B c x = (if x = a then A else 0) + (if x = b then B else 0) := by
  simp [mix,(pot hc a).1 x hx,(pot hc b).1 x hx,mul_ite]

lemma mix_lap (c : V → V → ℝ) (T : Finset V) (a b : V) (A B : ℝ) (x : V) :
    lap c (mix T a b A B c) x =
      A * lap c (potential c T a) x + B * lap c (potential c T b) x := by
  simp only [lap,mix,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma mix_in (hc : IsNetwork c T) (a b : V) (A B : ℝ) {x : V} (hx : x ∉ T) :
    lap c (mix T a b A B c) x = 0 := by
  rw [mix_lap]
  simp [lap,(pot hc a).2 x hx,(pot hc b).2 x hx]

lemma mix_en (hc : IsNetwork c T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (A B D E : ℝ) :
    en c (mix T a b A B c) (mix T a b D E c) =
    2 * (A*D*total c T a + B*E*total c T b - (A*E+B*D)*traffic c T a b) := by
  rw [green hc]
  have he (x : V) : mix T a b A B c x * lap c (mix T a b D E c) x =
      (if x = a then A * lap c (mix T a b D E c) a else 0) +
      (if x = b then B * lap c (mix T a b D E c) b else 0) := by
    by_cases hx : x ∈ T
    · rw [mix_bd hc _ _ _ _ hx]
      split_ifs <;> subst_vars <;> ring
    · have h1 : x ≠ a := by rintro rfl; contradiction
      have h2 : x ≠ b := by rintro rfl; contradiction
      simp [mix_in hc _ _ _ _ hx,h1,h2]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  simp only [mix_lap,lap_on hc ha,
    lap_on hc hb,lap_off hc ha hab,lap_off hc hb hab.symm,tr_sym hc hb ha hab.symm]
  ring

omit [DecidableEq V] in
lemma en_deriv {U W : ℝ → V → ℝ} {u w : V → ℝ} {k : V → V → ℝ}
    (dc : ∀ x y, HasDerivAt (fun s => C s x y) (k x y) t)
    (du : ∀ x, HasDerivAt (fun s => U s x) (u x) t)
    (dw : ∀ x, HasDerivAt (fun s => W s x) (w x) t) :
    HasDerivAt (fun s => en (C s) (U s) (W s))
      (en k (U t) (W t) + en (C t) u (W t) + en (C t) (U t) w) t := by
  simp only [en,← sum_add_distrib]
  refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
  have h := ((dc x y).mul ((du x).sub (du y))).mul ((dw x).sub (dw y))
  simp only [Pi.sub_apply,Pi.mul_apply,add_mul] at h
  exact h

lemma mix_deriv (hc : ∀ s, IsNetwork (C s) T) (dc : DifferentiableAt ℝ C t)
    (a b : V) (A B : ℝ) :
    ∃ u : V → ℝ, (∀ x, HasDerivAt (fun s => mix T a b A B (C s) x) (u x) t) ∧
      ∀ x ∈ T, u x = 0 := by
  have h (x : V) : DifferentiableAt ℝ (fun s => mix T a b A B (C s) x) t :=
    ((pot_diff hc dc a x).const_mul A).add ((pot_diff hc dc b x).const_mul B)
  refine ⟨_,fun x => (h x).hasDerivAt,?_⟩
  intro x hx
  simp only [mix_bd (hc _) _ _ _ _ hx,deriv_const']

lemma stationary (hc : IsNetwork c T) (a b : V) (A B : ℝ) {f : V → ℝ}
    (hf : ∀ x ∈ T, f x = 0) : en c f (mix T a b A B c) = 0 := by
  rw [green hc]
  suffices ∑ x, f x * lap c (mix T a b A B c) x = 0 by rw [this,mul_zero]
  apply sum_eq_zero
  intro x _
  by_cases hx : x ∈ T
  · rw [hf x hx,zero_mul]
  · rw [mix_in hc _ _ _ _ hx,mul_zero]

/-- Differentiate the mixed energy with fixed terminal values. Both derivatives of the
harmonic extensions vanish on the boundary, so their energy contributions are zero. -/
lemma frozen (hc : ∀ s, IsNetwork (C s) T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    {k : V → V → ℝ} (dc : ∀ x y, HasDerivAt (fun s => C s x y) (k x y) t)
    {ta tb g : ℝ} (da : HasDerivAt (fun s => total (C s) T a) ta t)
    (db : HasDerivAt (fun s => total (C s) T b) tb t)
    (dg : HasDerivAt (fun s => traffic (C s) T a b) g t) (A B D E : ℝ) :
    en k (mix T a b A B (C t)) (mix T a b D E (C t)) =
    2 * (A*D*ta + B*E*tb - (A*E+B*D)*g) := by
  have dh : DifferentiableAt ℝ C t :=
    differentiableAt_pi.mpr fun x => differentiableAt_pi.mpr fun y => (dc x y).differentiableAt
  obtain ⟨u,du,hu⟩ := mix_deriv hc dh a b A B
  obtain ⟨w,dw,hw⟩ := mix_deriv hc dh a b D E
  have h := en_deriv (C:=C) (U:=fun s => mix T a b A B (C s))
    (W:=fun s => mix T a b D E (C s)) dc du dw
  rw [stationary (hc t) _ _ _ _ hu,en_sym _ _ w,stationary (hc t) _ _ _ _ hw,
    add_zero,add_zero] at h
  simp only [mix_en (hc _) ha hb hab] at h
  exact h.unique ((((da.const_mul (A*D)).add (db.const_mul (B*E))).sub
    (dg.const_mul (A*E+B*D))).const_mul 2)
end Diff

lemma mix_flux (hc : IsNetwork c T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (A B D E : ℝ) :
    Diverges (flux c (mix T a b A B c) (mix T a b D E c)) a b
      ((A*E-B*D)*traffic c T a b/2) := by
  let u := mix T a b A B c
  let v := mix T a b D E c
  intro x
  have hf : ∑ y, flux c u v x y = (v x * lap c u x - u x * lap c v x)/2 := by
    simp only [lap,mul_sum,← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun y _ => by unfold flux; ring
  unfold u v at hf
  rw [hf]
  by_cases ht : x ∈ T
  · rw [mix_bd hc _ _ _ _ ht,mix_bd hc _ _ _ _ ht,mix_lap,mix_lap]
    by_cases hx : x = a
    · subst x
      simp only [hab,↓reduceIte,lap_off hc ha hab]
      ring
    by_cases hy : x = b
    · subst x
      simp only [hx,↓reduceIte,lap_off hc hb hx,tr_sym hc hb ha hx]
      ring
    simp [hx,hy]
  · have hx : x ≠ a := by rintro rfl; contradiction
    have hy : x ≠ b := by rintro rfl; contradiction
    simp [mix_in hc _ _ _ _ ht,hx,hy]

omit [Fintype V] [DecidableEq V] in
lemma polar_exists {u v : V → ℝ} (h : ∀ x, (0 < u x ∧ 0 < v x) ∨ (u x = 0 ∧ v x = 0)) :
    ∃ z r : V → ℝ, (∀ x, 0 ≤ r x) ∧ (∀ x, u x = r x * exp (z x)) ∧
      (∀ x, v x = r x * exp (-z x)) ∧
      ∀ x (B d : ℝ), 0 < B → u x = B * exp d → v x = B * exp (-d) → z x = d := by
  let z := fun x => log (u x / v x) / 2
  let r := fun x => u x / exp (z x)
  refine ⟨z,r,?_,fun x => (div_mul_cancel₀ _ (exp_pos _).ne').symm,?_,?_⟩
  · intro x
    apply div_nonneg _ (exp_pos _).le
    rcases h x with hh|hh
    · exact hh.1.le
    · exact hh.1.ge
  · intro x
    rcases h x with ⟨hu,hv⟩|⟨hu,hv⟩
    · have he : exp (z x) * exp (z x) = u x / v x := by
        rw [← exp_add,show z x + z x = log (u x / v x) by unfold z; ring,
          exp_log (by positivity)]
      unfold r
      rw [exp_neg]
      field_simp
      linarith [(eq_div_iff hv.ne').mp he]
    · simp only [r,hu,hv,zero_div,zero_mul]
  · intro x B d hB hu hv
    unfold z
    rw [hu,hv,mul_div_mul_left _ _ hB.ne',← exp_sub, log_exp]
    ring

/-- Take A and B to be the square roots of the totals. The two boundary columns
(B exp d, A) and (B exp (-d), A) have zero mixed energy and induce a height drop of d. -/
lemma mix_polar_bound {l : V → V → ℝ} {H d A B : ℝ} {N : ℕ}
    (hc : IsNetwork c T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hH : 0 ≤ H) (hl : ∀ x y, |l x y| ≤ H)
    (hd : 0 < d) (hA : 0 < A) (hB : 0 < B)
    (ea : A^2 = total c T a) (eb : B^2 = total c T b)
    (eg : cosh d * traffic c T a b = A * B)
    (hn : 0 < (N:ℝ)) (routes : RoutesAtMost c T a b N) :
    en (fun x y => l x y * c x y) (mix T a b (B*exp d) A c) (mix T a b (B*exp (-d)) A c)
    ≤ 8*H*(A*B*traffic c T a b*sinh d)*N*tanh (d/(2*N)) := by
  let u := mix T a b (B*exp d) A c
  let v := mix T a b (B*exp (-d)) A c
  have h (x : V) : (0 < u x ∧ 0 < v x) ∨ (u x = 0 ∧ v x = 0) := by
    have h1 := pot_nn hc a x
    have h2 := pot_nn hc b x
    unfold u v mix
    rcases h1.eq_or_lt with e|e
    · rcases h2.eq_or_lt with f|f
      · right; simp [← e,← f]
      · left; constructor <;> positivity
    · left; constructor <;> positivity
  obtain ⟨z,r,hr,hu,hv,he⟩ := polar_exists h
  have za := he a B d hB (by simp [u,mix_bd hc _ _ _ _ ha,hab])
    (by simp [v,mix_bd hc _ _ _ _ ha,hab])
  have zb := he b A 0 hA (by simp [u,mix_bd hc _ _ _ _ hb,hab.symm])
    (by simp [v,mix_bd hc _ _ _ _ hb,hab.symm])
  have hg := pos_of_mul_pos_right (eg.symm ▸ mul_pos hA hB : 0 < cosh d * traffic c T a b)
    (cosh_pos d).le
  have hj := mix_flux hc ha hb hab (B*exp d) A (B*exp (-d)) A
  rw [show (B*exp d*A-A*(B*exp (-d)))*traffic c T a b/2 =
    A*B*traffic c T a b*sinh d by rw [sinh_eq]; ring] at hj
  apply polar_bound hc hH hl hu hv hr _ _ hj (by have := sinh_pos_iff.mpr hd; positivity)
    (by rw [za,zb,sub_zero]) hd hn routes
  · intro x hx hn hn'
    simp [u,v,mix_bd hc _ _ _ _ hx,hn,hn']
  · unfold u v
    rw [mix_en hc ha hb hab,← ea,← eb]
    have e : exp d * exp (-d) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [cosh_eq] at eg
    linear_combination 2*A^2*B^2*e - 4*A*B*eg

lemma frozen_scalar {A B g d ta tb dg dd : ℝ}
    (h : 2 * (cosh d * g) * (sinh d * dd * g + cosh d * dg) = ta*B^2 + A^2*tb)
    (eg : cosh d * g = A*B) :
    2 * (B*exp d*(B*exp (-d))*ta + A*A*tb - (B*exp d*A+A*(B*exp (-d)))*dg)
      = 4*(A*B*g*sinh d)*dd := by
  have e : exp d * exp (-d) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [eg,cosh_eq] at h
  linear_combination 2*B^2*ta*e - 2*h

lemma loss_diff {p : ℝ → ℝ} {t : ℝ} (hp : DifferentiableAt ℝ p t) (h : 0 < p t)
    (h' : p t < 1) : DifferentiableAt ℝ (fun s => loss (p s)) t := by
  have h2 : 0 < 1 - p t ^ 2 := by nlinarith
  exact ((differentiableAt_const (1:ℝ) |>.add
    (((differentiableAt_const (1:ℝ)).sub (hp.pow 2)).sqrt h2.ne')).div hp h.ne').log
      (show (1 + √(1 - p t ^ 2)) / p t ≠ 0 by positivity)

lemma loss_id (hc : IsNetwork c T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (hp : 0 < share c T a b) (hp' : share c T a b < 1) :
    cosh (loss (share c T a b)) * traffic c T a b = √(total c T a) * √(total c T b) := by
  rw [cosh_loss hp hp',one_div]
  apply mul_left_cancel₀ hp.ne'
  rw [← mul_assoc, mul_inv_cancel₀ hp.ne',one_mul]
  rw [share_form hc ha hb hab hta] at hp ⊢
  exact (div_mul_cancel₀ _ (ne_of_apply_ne (fun x => traffic c T a b / x)
    (by simpa using hp.ne'))).symm

/-- Differentiate the squared response identity and apply the flow estimate to bound
the logarithmic derivative of sinh (d/(2N)). -/
lemma log_bound {C : ℝ → V → V → ℝ} {H t : ℝ} {l : V → V → ℝ} {N : ℕ}
    (hc : ∀ s, IsNetwork (C s) T) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hH : 0 ≤ H) (hl : ∀ x y, |l x y| ≤ H)
    (dc : ∀ x y, HasDerivAt (fun s => C s x y) (l x y * C t x y) t)
    (hta : ∀ s, 0 < total (C s) T a) (htb : ∀ s, 0 < total (C s) T b)
    (hp : ∀ s, 0 < share (C s) T a b) (hp' : ∀ s, share (C s) T a b < 1)
    (hn : 0 < (N:ℝ)) (routes : RoutesAtMost (C t) T a b N) :
    ∃ D ≤ H, HasDerivAt (fun s => log (sinh (loss (share (C s) T a b)/(2*N)))) D t := by
  have dh : DifferentiableAt ℝ C t :=
    differentiableAt_pi.mpr fun x => differentiableAt_pi.mpr fun y => (dc x y).differentiableAt
  let p := fun s => share (C s) T a b
  let d := fun s => loss (p s)
  have da := total_diff hc dh a
  have db := total_diff hc dh b
  have dg := traffic_diff hc dh a b
  have dp : DifferentiableAt ℝ p t := by
    have e : p = fun s => traffic (C s) T a b /
        (√(total (C s) T a) * √(total (C s) T b)) :=
      funext fun s => share_form (hc s) ha hb hab (hta s)
    rw [e]
    exact dg.div ((da.sqrt (hta t).ne').mul (db.sqrt (htb t).ne'))
      (mul_pos (sqrt_pos.mpr (hta t)) (sqrt_pos.mpr (htb t))).ne'
  have dd : DifferentiableAt ℝ d t := loss_diff dp (hp t) (hp' t)
  have hd : 0 < d t := loss_pos (hp t) (hp' t)
  let A := √(total (C t) T a)
  let B := √(total (C t) T b)
  let g := traffic (C t) T a b
  have hA : 0 < A := sqrt_pos.mpr (hta t)
  have hB : 0 < B := sqrt_pos.mpr (htb t)
  have ea : A^2 = total (C t) T a := sq_sqrt (hta t).le
  have eb : B^2 = total (C t) T b := sq_sqrt (htb t).le
  have eg : cosh (d t)*g = A*B := loss_id (hc t) ha hb hab (hta t) (hp t) (hp' t)
  have hg := pos_of_mul_pos_right (eg.symm ▸ mul_pos hA hB : 0 < cosh (d t)*g) (cosh_pos _).le
  have he : (fun s => (cosh (d s) * traffic (C s) T a b)^2) =
      fun s => total (C s) T a * total (C s) T b := by
    funext s
    unfold d p
    rw [loss_id (hc s) ha hb hab (hta s) (hp s) (hp' s), mul_pow,
      sq_sqrt (hta s).le,sq_sqrt (htb s).le]
  have he' := ((dd.hasDerivAt.cosh.fun_mul dg.hasDerivAt).fun_pow 2)
  simp only [he,Nat.cast_ofNat, Nat.reduceSub,pow_one] at he'
  have de := he'.unique (da.hasDerivAt.mul db.hasDerivAt)
  rw [← ea,← eb] at de
  have hbnd := mix_polar_bound (hc t) ha hb hab hH hl hd hA hB ea eb eg hn routes
  rw [frozen hc ha hb hab dc da.hasDerivAt db.hasDerivAt dg.hasDerivAt,
    frozen_scalar de eg] at hbnd
  let w := d t / (2*N)
  have hw : 0 < w := by unfold w; positivity
  have hs := sinh_pos_iff.mpr hw
  have hj : 0 < A*B*g*sinh (d t) := by have := sinh_pos_iff.mpr hd; positivity
  have bound : deriv d t ≤ 2*H*N*tanh w := by
    apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<4) hj)
    refine hbnd.trans_eq ?_
    unfold g w
    ring
  refine ⟨_,?_,((dd.hasDerivAt.div_const (2*N)).sinh.log hs.ne')⟩
  change cosh w * (deriv d t / (2*N)) / sinh w ≤ H
  rw [tanh_eq_sinh_div_cosh] at bound
  have := cosh_pos w
  field_simp at bound ⊢
  linarith

lemma integrate_log {f : ℝ → ℝ} (hf : ∀ s, 0 < f s) (hk : 0 < K)
    (h : ∀ t, ∃ D ≤ log K, HasDerivAt (fun s => log (f s)) D t) :
    f 1 ≤ K * f 0 := by
  choose D hD hd using h
  have hc : Continuous (fun s => log (f s)) := continuous_iff_continuousAt.mpr
    fun t => (hd t).continuousAt
  obtain ⟨u,_,e⟩ := exists_hasDerivAt_eq_slope _ D zero_lt_one hc.continuousOn (fun t _ => hd t)
  have hu := hD u
  rw [e, sub_zero, div_one] at hu
  apply (log_le_log_iff (hf 1) (mul_pos hk (hf 0))).mp
  rw [log_mul hk.ne' (hf 0).ne']
  linarith

/-- Interpolate each conductance exponentially and integrate the derivative bound. -/
lemma compare_aux (hK : 1 ≤ K) (hc : IsNetwork c T) (hc' : IsNetwork c' T)
    (hK' : Within K c c') (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b)
    {N : ℕ} (hN : 1 ≤ N) (hroutes : RoutesAtMost c T a b N)
    (hp₀ : 0 < share c T a b) (hp₁ : share c T a b < 1) :
    sinh (loss (share c' T a b) / (2 * N)) ≤ K * sinh (loss (share c T a b) / (2 * N)) := by
  have hk : 0 < K := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  let l := fun x y => log (c' x y / c x y)
  let C := fun t x y => c x y * exp (t * l x y)
  have hs := same_of hc hc' hK'
  have h0 : C 0 = c := by ext x y; simp [C]
  have h1 : C 1 = c' := by
    ext x y
    rcases (hc.nonneg x y).eq_or_lt with h|h
    · have he := le_antisymm (le_of_not_gt (mt (hs x y).mpr h.not_lt)) (hc'.nonneg x y)
      simp [C,← h,he]
    · have h' := (hs x y).mp h
      simp only [C,l,one_mul,exp_log (div_pos h' h),mul_div_cancel₀ _ h.ne']
  have hS (s : ℝ) : Same c (C s) := by
    intro x y
    exact ⟨fun h => mul_pos h (exp_pos _),fun h => pos_of_mul_pos_left h (exp_pos _).le⟩
  have hC (s : ℝ) : IsNetwork (C s) T := by
    refine ⟨?_,fun x y => mul_nonneg (hc.nonneg x y) (exp_pos _).le,?_,?_⟩
    · intro x y
      unfold C l
      rw [hc.symm x y,hc'.symm x y]
    · intro x
      simp [C,hc.diag]
    · intro x
      obtain ⟨y,hy,hy'⟩ := hc.reach x
      exact ⟨y,hy,Relation.ReflTransGen.mono (fun u v => (hS s u v).mp) _ _ hy'⟩
  have hl (x y : V) : |l x y| ≤ log K := by
    rcases (hc.nonneg x y).eq_or_lt with h|h
    · simpa [l,← h] using log_nonneg hK
    have h' := (hs x y).mp h
    obtain ⟨hu,hv⟩ := hK' x y
    apply abs_le.mpr
    unfold l
    rw [log_div h'.ne' h.ne']
    have e := log_le_log h' hu
    have e' := log_le_log h hv
    rw [log_mul hk.ne' h.ne'] at e
    rw [log_mul hk.ne' h'.ne'] at e'
    constructor <;> linarith
  have dc (t : ℝ) (x y : V) : HasDerivAt (fun s => C s x y) (l x y * C t x y) t := by
    have e := (((hasDerivAt_id' t).mul_const (l x y)).exp.const_mul (c x y))
    convert e using 1
    unfold C
    ring
  have tr (s : ℝ) := transfer hc (hC s) (hS s) ha hb hab hta htb
  have interior (s : ℝ) : 0 < share (C s) T a b ∧ share (C s) T a b < 1 := by
    obtain ⟨ta,tb,hz,ho⟩ := tr s
    obtain ⟨_,_,lo,hi⟩ := share_basics _ _ (hC s) a b ha hb hab ta tb
    exact ⟨lo.lt_of_ne (fun h => hp₀.ne' (hz.mp h.symm)), hi.lt_of_ne (fun h => hp₁.ne (ho.mp h))⟩
  have routes (s : ℝ) : RoutesAtMost (C s) T a b N := by
    intro p hp
    exact hroutes p ⟨hp.1,hp.2.1,hp.2.2.1,
      hp.2.2.2.1.imp (fun {x y} => (hS s x y).mpr),hp.2.2.2.2⟩
  have h := integrate_log (f := fun s => sinh (loss (share (C s) T a b)/(2*N)))
    (fun s => sinh_pos_iff.mpr (div_pos (loss_pos (interior s).1 (interior s).2) (by positivity))) hk
    (fun t => log_bound hC ha hb hab (log_nonneg hK) hl (dc t)
      (fun s => (tr s).1) (fun s => (tr s).2.1)
      (fun s => (interior s).1) (fun s => (interior s).2) hn (routes t))
  rwa [h1,h0] at h
def scale (m : ℕ) := 2*((m:ℝ)+1)

lemma scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

lemma scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
    (fun m => by unfold scale; linarith [(Nat.cast_nonneg (α:=ℝ) m)]) tendsto_natCast_atTop_atTop

/-- At the scale 2(m+1), any function fixing zero with derivative one preserves the limit. -/
lemma scale_lim {x : ℕ → ℝ} {d : ℝ} (hx : ∀ m, 0 < x m)
    (ht : Tendsto (fun m => scale m * x m) atTop (𝓝 d))
    {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (hz : f 0 = 0) :
    Tendsto (fun m => scale m * f (x m)) atTop (𝓝 d) := by
  have h0 : Tendsto x atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(ht.div_atTop scale_top).congr' ?_,
      Eventually.of_forall fun m => (hx m).ne'⟩
    exact Eventually.of_forall fun m => mul_div_cancel_left₀ _ (scale_pos m).ne'
  have h := ht.mul ((hasDerivAt_iff_tendsto_slope_zero.mp hf).comp h0)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards with m
  simp only [Function.comp_apply,zero_add,hz,sub_zero,smul_eq_mul]
  have := hx m
  field_simp

lemma chain_lim {x : ℕ → ℝ} {d : ℝ} (hx : ∀ m, 0 < x m)
    (ht : Tendsto (fun m => scale m * x m) atTop (𝓝 d)) :
    Tendsto (fun m => 1 / cosh (scale m * arsinh (x m))) atTop (𝓝 (1 / cosh d)) := by
  have h := scale_lim hx ht (f := arsinh) (by simpa using hasDerivAt_arsinh 0) arsinh_zero
  exact tendsto_const_nhds.div (Real.continuous_cosh.continuousAt.tendsto.comp h) (cosh_pos _).ne'

lemma scale_const (d : ℝ) :
    Tendsto (fun m => scale m * (d/scale m)) atTop (𝓝 d) :=
  tendsto_const_nhds.congr' (Eventually.of_forall fun m =>
    (mul_div_cancel₀ d (scale_pos m).ne').symm)

lemma sinh_lim {d : ℝ} (hd : 0 < d) :
    Tendsto (fun m => scale m * sinh (d / scale m)) atTop (𝓝 d) :=
  scale_lim (fun m => div_pos hd (scale_pos m)) (scale_const _) (f:=sinh)
    (by simpa using hasDerivAt_sinh 0) sinh_zero

theorem share_comparison {V : Type} [Fintype V] [DecidableEq V]
    (K : ℝ) (hK : 1 ≤ K) (c c' : V → V → ℝ) (T : Finset V)
    (hc : IsNetwork c T) (hc' : IsNetwork c' T) (hK' : Within K c c')
    (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b) :
    0 < total c' T a ∧ 0 < total c' T b ∧
    (share c' T a b = 0 ↔ share c T a b = 0) ∧
    (share c' T a b = 1 ↔ share c T a b = 1) ∧
    (0 < share c T a b → share c T a b < 1 →
      loss (share c' T a b) ≤ K * loss (share c T a b)) := by
  obtain ⟨ta,tb,hz,ho⟩ := transfer hc hc' (same_of hc hc' hK') ha hb hab hta htb
  refine ⟨ta,tb,hz,ho,?_⟩
  intro hp hp'
  obtain ⟨_,_,lo,hi⟩ := share_basics _ _ hc' a b ha hb hab ta tb
  have hd := loss_pos (lo.lt_of_ne (fun h => hp.ne' (hz.mp h.symm)))
    (hi.lt_of_ne (fun h => hp'.ne (ho.mp h)))
  apply le_of_tendsto_of_tendsto (sinh_lim hd) ((sinh_lim (loss_pos hp hp')).const_mul K)
  filter_upwards [eventually_ge_atTop (Fintype.card V)] with m hm
  have routes : RoutesAtMost c T a b (m+1) := fun l hl =>
    hl.2.2.1.length_le_card.trans (by omega)
  have h := compare_aux hK hc hc' hK' ha hb hab hta htb (by omega) routes hp hp'
  rw [Nat.cast_add,Nat.cast_one] at h
  exact (mul_le_mul_of_nonneg_left h (scale_pos m).le).trans_eq (mul_left_comm _ _ _)

theorem share_comparison_short_routes {V : Type} [Fintype V] [DecidableEq V]
    (K : ℝ) (hK : 1 ≤ K) (c c' : V → V → ℝ) (T : Finset V)
    (hc : IsNetwork c T) (hc' : IsNetwork c' T) (hK' : Within K c c')
    (a b : V) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
    (hta : 0 < total c T a) (htb : 0 < total c T b)
    (N : ℕ) (hN : 1 ≤ N) (hroutes : RoutesAtMost c T a b N)
    (hp₀ : 0 < share c T a b) (hp₁ : share c T a b < 1) :
    Real.sinh (loss (share c' T a b) / (2 * N)) ≤
      K * Real.sinh (loss (share c T a b) / (2 * N)) := by
  exact compare_aux hK hc hc' hK' ha hb hab hta htb hN hroutes hp₀ hp₁

namespace Chain
variable {m : ℕ}
abbrev X (m : ℕ) := Fin (m+3)
/-- Vertex 0 starts the chain, vertex 1 ends it, and vertex 2 is the competing exit.
Vertices 3 through m+2 occupy positions 1 through m. -/
def idx (x : X m) : ℕ := if x = 0 then 0 else if x = 1 then m+1 else x.val - 2
def node (m k : ℕ) : X m :=
  if k = 0 then 0 else if k = m+1 then 1 else ⟨min (k+2) (m+2), by omega⟩

lemma vals (m : ℕ) : (0 : X m).val = 0 ∧ (1 : X m).val = 1 ∧ (2 : X m).val = 2 := by
  simp [Nat.mod_eq_of_lt (show 2 < m+3 by omega)]

lemma idx_node (k : ℕ) (hk : k ≤ m+1) : idx (node m k) = k ∧ node m k ≠ 2 := by
  obtain ⟨h0,h1,h2⟩ := vals m
  unfold idx node
  split_ifs <;> simp only [ne_eq, Fin.ext_iff, h0, h1, h2] at * <;> first | omega | contradiction

lemma node_idx (x : X m) (hx : x ≠ 2) : node m (idx x) = x ∧ idx x ≤ m+1 := by
  obtain ⟨h0,h1,h2⟩ := vals m
  unfold node idx
  split_ifs <;> simp only [ne_eq, Fin.ext_iff, h0, h1, h2] at * <;> first | omega | contradiction

def leak (q : ℝ) (x : X m) := if x = 0 ∨ x = 1 then q else 2*q
def wire (q : ℝ) (x y : X m) : ℝ :=
  if x = y then 0 else if x = 2 then leak q y else if y = 2 then leak q x
  else if idx x + 1 = idx y ∨ idx y + 1 = idx x then 1/(2*q) else 0

lemma net {q : ℝ} (hq : 0 < q) : IsNetwork (wire (m := m) q) {0,1,2} := by
  refine ⟨?_, ?_, fun x => by simp [wire], ?_⟩
  · intro x y
    unfold wire
    split_ifs <;> first | rfl | grind
  · intro x y
    unfold wire leak
    split_ifs <;> positivity
  · intro x
    refine ⟨2, by simp, ?_⟩
    by_cases h : x = 2
    · subst x; exact .refl
    apply Relation.ReflTransGen.single
    simp only [wire, h, ↓reduceIte, leak]
    split <;> positivity

lemma bound {q r K : ℝ} (hq : 0 < q) (hr : 0 < r) (h : r ≤ K*q) (h' : q ≤ K*r)
    (x y : X m) : wire r x y ≤ K * wire q x y := by
  have hw : 1/(2*r) ≤ K * (1/(2*q)) := by
    field_simp
    linarith
  unfold wire leak
  split_ifs <;> linarith

lemma routes (q : ℝ) : RoutesAtMost (wire (m := m) q) {0,1,2} 0 1 (m+1) := by
  intro l hl
  obtain ⟨h0,h1,h2⟩ := vals m
  have h : (2 : X m) ∉ l.toFinset := by
    intro e
    have := hl.2.2.2.2 2 (List.mem_toFinset.mp e) (by simp)
    simp only [Fin.ext_iff, h0, h1, h2] at this; omega
  have e := card_lt_card (ssubset_univ_iff.mpr (show l.toFinset ≠ univ from fun e => h (e.symm ▸ mem_univ _)))
  rw [List.toFinset_card_of_nodup hl.2.2.1, card_univ, Fintype.card_fin] at e
  omega
lemma at_idx {k : ℕ} (hk : k ≤ m+1) (y : X m) :
    y = node m k ↔ y ≠ 2 ∧ idx y = k := by
  constructor
  · rintro rfl
    exact (idx_node k hk).symm
  · rintro ⟨hy, rfl⟩
    exact (node_idx y hy).1.symm

/-- Separate the current to the exit from the left and right currents along the chain. -/
lemma wire_sum (q : ℝ) (f : X m → ℝ) (x : X m) (hx : x ≠ 2) :
    lap (wire q) f x =
    leak q x * (f x - f 2) +
    (if idx x = 0 then 0 else (1/(2*q)) * (f x - f (node m (idx x - 1)))) +
    (if idx x = m+1 then 0 else (1/(2*q)) * (f x - f (node m (idx x + 1)))) := by
  have hk := (node_idx x hx).2
  let w := 1/(2*q)
  let L (y : X m) := if idx y + 1 = idx x ∧ y ≠ 2 then w * (f x - f y) else 0
  let R (y : X m) := if idx x + 1 = idx y ∧ y ≠ 2 then w * (f x - f y) else 0
  have base : lap (wire q) f x =
      ∑ y, ((if y = 2 then leak q x * (f x - f y) else 0) + L y + R y) := by
    apply sum_congr rfl
    intro y _
    by_cases he : x = y
    · subst y; simp [L,R]
    simp only [wire, L, R, he, hx, ↓reduceIte, w]
    split_ifs <;> first | ring1 | omega | grind
  rw [base, sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  congr 1
  · congr 1
    by_cases h : idx x = 0
    · simp [L,h]
    have he : ∀ y : X m, (idx y + 1 = idx x ∧ y ≠ 2) ↔ y = node m (idx x - 1) := by
      intro y
      rw [at_idx (by omega), and_comm]
      apply and_congr_right; intro _
      omega
    simp [L,he,h,w]
  · by_cases h : idx x = m+1
    · rw [ite_eq_left h]
      apply sum_eq_zero
      intro y _
      exact ite_eq_right (fun e => by have := (node_idx y e.2).2; omega)
    have he : ∀ y : X m, (idx x + 1 = idx y ∧ y ≠ 2) ↔ y = node m (idx x + 1) := by
      intro y
      rw [at_idx (by omega), and_comm]
      apply and_congr_right; intro _
      omega
    simp [R,he,h,w]

def profile (d A B t : ℝ) := (sinh (d-t)*A + sinh t*B)/sinh d

def sol (s A B : ℝ) (x : X m) :=
  if x = 2 then 0 else profile ((m+1:ℝ)*s) A B (idx x * s)

lemma sol_node (s A B : ℝ) {k : ℕ} (hk : k ≤ m+1) :
    sol s A B (node m k) = profile ((m+1:ℝ)*s) A B (k*s) := by
  rw [sol, ite_eq_right (idx_node k hk).2, (idx_node k hk).1]

lemma ends {s : ℝ} (hs : 0 < s) (A B : ℝ) :
    sol s A B (0 : X m) = A ∧ sol s A B (1 : X m) = B ∧ sol s A B (2 : X m) = 0 := by
  obtain ⟨h0,h1,h2⟩ := vals m
  have hn : sinh ((m+1:ℝ)*s) ≠ 0 := (sinh_pos_iff.mpr (by positivity)).ne'
  have ha : (0:X m) ≠ 2 := by simp only [ne_eq, Fin.ext_iff,h0,h2]; omega
  have hb : (1:X m) ≠ 2 := by simp only [ne_eq, Fin.ext_iff,h1,h2]; omega
  simp [sol,idx,ha,hb,profile,mul_comm (sinh _),mul_div_cancel_right₀ _ hn]

lemma balance {s q : ℝ} (hq : 0 < q) (he : cosh s = 1+2*q^2) (d A B t : ℝ) :
    2*q * (profile d A B t - 0) +
    1/(2*q)*(profile d A B t - profile d A B (t-s)) +
    1/(2*q)*(profile d A B t - profile d A B (t+s)) = 0 := by
  unfold profile
  rw [show d-(t-s)=d-t+s by ring,show d-(t+s)=d-t-s by ring,
    sinh_add, sinh_sub (d-t), sinh_sub t, sinh_add t, he]
  simp only [div_eq_mul_inv]
  field_simp
  ring

lemma inner {s q : ℝ} (hq : 0 < q) (he : cosh s = 1+2*q^2) (A B : ℝ)
    (x : X m) (hx : x ∉ ({0,1,2} : Finset (X m))) :
    lap (wire q) (sol s A B) x = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hx
  have hk := node_idx x hx.2.2
  have hp : idx x ≠ 0 := fun h => hx.1 (by rw [← hk.1, h]; simp [node])
  have hl : idx x ≠ m+1 := fun h => hx.2.1 (by rw [← hk.1,h]; simp [node])
  rw [wire_sum _ _ _ hx.2.2, ite_eq_right hp, ite_eq_right hl, leak,
    ite_eq_right (not_or.mpr ⟨hx.1,hx.2.1⟩), sol_node _ _ _ (by omega),
    sol_node _ _ _ (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one,
    sub_mul, add_mul (idx x : ℝ), one_mul]
  simp only [sol,hx.2.2,↓reduceIte]
  exact balance hq he _ _ _ _

lemma currents {s q : ℝ} (hs : 0 < s) (hq : 0 < q) (he : cosh s = 1+2*q^2)
    (A B : ℝ) :
    let d := (m+1:ℝ)*s
    let g := sinh s / (2*q*sinh d)
    lap (wire q) (sol s A B) (0:X m) = g * (cosh d*A-B) ∧
    lap (wire q) (sol s A B) (1:X m) = g * (cosh d*B-A) := by
  obtain ⟨h0,h1,h2⟩ := vals m
  have ha : (0:X m) ≠ 2 := by simp only [ne_eq, Fin.ext_iff,h0,h2]; omega
  have hb : (1:X m) ≠ 2 := by simp only [ne_eq, Fin.ext_iff,h1,h2]; omega
  obtain ⟨e0,e1,e2⟩ := ends (m := m) hs A B
  have hn := sinh_pos_iff.mpr (show 0 < (m+1:ℝ)*s by positivity)
  dsimp only
  rw [wire_sum _ _ _ ha, wire_sum _ _ _ hb, e0,e1,e2]
  simp [idx,leak]
  rw [sol_node _ _ _ (by omega),sol_node _ _ _ (by omega)]
  simp only [profile, Nat.cast_one, one_mul,
    show (m:ℝ)*s = ((m:ℝ)+1)*s-s by ring,
    show ((m:ℝ)+1)*s-(((m:ℝ)+1)*s-s) = s by ring, sinh_sub, he]
  constructor <;> field_simp <;> ring
/-- Identify the two explicit profiles by uniqueness and read off the terminal currents. -/
lemma result {s : ℝ} (hs : 0 < s) :
    let c := wire (m := m) (sinh (s/2))
    let T : Finset (X m) := {0,1,2}
    0 < total c T 0 ∧ 0 < total c T 1 ∧
    share c T 0 1 = 1 / cosh ((m+1:ℝ)*s) := by
  intro c T
  let q := sinh (s/2)
  have hq : 0 < q := sinh_pos_iff.mpr (by positivity)
  have he : cosh s = 1+2*q^2 := by
    unfold q
    conv_lhs => rw [show s = 2*(s/2) by ring, cosh_two_mul]
    linarith [cosh_sq_sub_sinh_sq (s/2)]
  have hc : IsNetwork c T := net hq
  have ha : (0:X m) ∈ T := by simp [T]
  have hb : (1:X m) ∈ T := by simp [T]
  obtain ⟨h0,h1,h2⟩ := vals m
  have huv (a : X m) (A B : ℝ) (e : A = if (0:X m) = a then 1 else 0)
      (e' : B = if (1:X m) = a then 1 else 0) (hn : (2:X m) ≠ a) :
      potential c T a = sol s A B := by
    apply (potential_exists_unique c T hc a).unique (pot hc a)
    refine ⟨?_,inner hq he A B⟩
    intro x hx
    obtain ⟨ea,eb,ec⟩ := ends (m := m) hs A B
    simp only [T,mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ea.trans e
    · exact eb.trans e'
    · rw [ec,ite_eq_right hn]
  have e0 := huv 0 1 0 (by simp) (by simp) (by simp only [ne_eq,Fin.ext_iff,h0,h2]; omega)
  have e1 := huv 1 0 1 (by simp) (by simp) (by simp only [ne_eq,Fin.ext_iff,h1,h2]; omega)
  have hab : (0:X m) ≠ 1 := by simp
  have t := lap_off hc ha hab
  rw [e1] at t
  have e := (currents (m:=m) hs hq he 0 1).1
  change lap (wire q) _ _ = _ at t
  rw [e] at t
  simp only [mul_zero,zero_sub,mul_neg,mul_one,neg_inj] at t
  have hn := sinh_pos_iff.mpr (show 0 < (m+1:ℝ)*s by positivity)
  unfold share
  rw [tr_sym hc hb ha hab.symm, ← t, ← lap_on hc ha, ← lap_on hc hb, e0,e1]
  change 0 < lap (wire q) _ _ ∧ 0 < lap (wire q) _ _ ∧ _
  dsimp only [c]
  rw [(currents (m:=m) hs hq he 1 0).1, (currents (m:=m) hs hq he 0 1).2]
  simp only [mul_one,sub_zero]
  refine ⟨by positivity,by positivity,?_⟩
  rw [← sq, sqrt_sq (by positivity)]
  field_simp

lemma realize {q : ℝ} (hq : 0 < q) :
    let c := wire (m := m) q
    let T : Finset (X m) := {0,1,2}
    0 < total c T 0 ∧ 0 < total c T 1 ∧
    share c T 0 1 = 1 / cosh (2*((m:ℝ)+1)*arsinh q) := by
  have h := result (m:=m) (show 0 < 2 * arsinh q from mul_pos (by norm_num) (arsinh_pos_iff.mpr hq))
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sinh_arsinh,
    show ((m:ℝ)+1)*(2*arsinh q)=2*((m:ℝ)+1)*arsinh q by ring] at h
  exact h
end Chain

theorem exact_realization {I : Type}
    (K : I → I → ℝ) (hK : ∀ i j, K i j = K j i)
    (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (N : ℕ) (hN : 1 ≤ N)
    (h : ∀ i j, Real.sinh (loss (p j) / (2 * N)) ≤
      K i j * Real.sinh (loss (p i) / (2 * N))) :
    ∃ (m : ℕ) (c : I → Fin (m + 3) → Fin (m + 3) → ℝ),
      (∀ i, IsNetwork (c i) {0, 1, 2}) ∧
      (∀ i j x y, c j x y ≤ K i j * c i x y) ∧
      (∀ i, RoutesAtMost (c i) {0, 1, 2} 0 1 N) ∧
      ∀ i, 0 < total (c i) {0, 1, 2} 0 ∧ 0 < total (c i) {0, 1, 2} 1 ∧
        share (c i) {0, 1, 2} 0 1 = p i := by
  obtain _|m := N
  · omega
  let s := fun i => loss (p i) / ((m:ℝ)+1)
  let q := fun i => sinh (s i/2)
  have hs (i : I) : 0 < s i := div_pos (loss_pos (hp i).1 (hp i).2) (by positivity)
  have hq (i : I) : 0 < q i := sinh_pos_iff.mpr (half_pos (hs i))
  have h' (i j : I) : q j ≤ K i j*q i := by
    simpa [q,s,div_div_eq_mul_div,div_div, mul_comm (2:ℝ)] using h i j
  refine ⟨m, fun i => Chain.wire (q i), fun i => Chain.net (hq i), fun i j =>
    Chain.bound (hq i) (hq j) (h' i j) (hK j i ▸ h' j i),
    fun i => Chain.routes _, fun i => ?_⟩
  obtain ⟨ha,hb,e⟩ := Chain.result (m:=m) (hs i)
  refine ⟨ha,hb,e.trans ?_⟩
  rw [show ((m:ℝ)+1)*s i = loss (p i) by unfold s; field_simp,
    cosh_loss (hp i).1 (hp i).2,one_div_one_div]

theorem approximate_realization {I : Type} [Finite I]
    (K : I → I → ℝ) (hK : ∀ i j, K i j = K j i)
    (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (h : ∀ i j, loss (p j) ≤ K i j * loss (p i))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (c : I → Fin (m + 3) → Fin (m + 3) → ℝ),
      (∀ i, IsNetwork (c i) {0, 1, 2}) ∧
      (∀ i j x y, c j x y ≤ K i j * c i x y) ∧
      ∀ i, 0 < total (c i) {0, 1, 2} 0 ∧ 0 < total (c i) {0, 1, 2} 1 ∧
        |share (c i) {0, 1, 2} 0 1 - p i| < ε := by
  let q := fun (m : ℕ) (i : I) => loss (p i)/scale m
  have hq (m : ℕ) (i : I) : 0 < q m i := div_pos (loss_pos (hp i).1 (hp i).2) (scale_pos m)
  have he : ∀ᶠ m in atTop, ∀ i, |1 / cosh (scale m * arsinh (q m i)) - p i| < ε := by
    apply eventually_all.mpr
    intro i
    have ht := chain_lim (fun m => hq m i) (scale_const (loss (p i)))
    rw [cosh_loss (hp i).1 (hp i).2,one_div_one_div] at ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht ε hε
  obtain ⟨m,hm⟩ := he.exists
  have h' (i j : I) : q m j ≤ K i j * q m i := by
    unfold q
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h i j) (scale_pos m).le
  refine ⟨m, fun i => Chain.wire (q m i), fun i => Chain.net (hq m i), fun i j =>
    Chain.bound (hq m i) (hq m j) (h' i j) (hK j i ▸ h' j i), fun i => ?_⟩
  obtain ⟨ha,hb,e⟩ := Chain.realize (m:=m) (hq m i)
  exact ⟨ha,hb,by rw [e]; exact hm i⟩

theorem lower_bound_is_sharp
    (K : ℝ) (hK : 1 ≤ K) (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (c c' : Fin (m + 3) → Fin (m + 3) → ℝ),
      IsNetwork c {0, 1, 2} ∧ IsNetwork c' {0, 1, 2} ∧ Within K c c' ∧
      0 < total c {0, 1, 2} 0 ∧ 0 < total c {0, 1, 2} 1 ∧
      share c {0, 1, 2} 0 1 = p ∧
      share c' {0, 1, 2} 0 1 < 1 / Real.cosh (K * loss p) + ε := by
  have hk : 0 < K := by linarith
  have hd := loss_pos hp₀ hp₁
  let q := fun m => sinh (loss p / scale m)
  have hq (m : ℕ) : 0 < q m := sinh_pos_iff.mpr (div_pos hd (scale_pos m))
  have hq' (m : ℕ) := mul_pos hk (hq m)
  have ht : Tendsto (fun m => scale m * q m) atTop (𝓝 (loss p)) :=
    scale_lim (fun m => div_pos hd (scale_pos m)) (scale_const _) (f:=sinh)
      (by simpa using hasDerivAt_sinh 0) sinh_zero
  have ht' := chain_lim hq' (d:=K * loss p)
    ((ht.const_mul K).congr' (Eventually.of_forall fun m => by ring))
  obtain ⟨m, hm⟩ := (ht'.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  have h : q m ≤ K * (K * q m) := by
    have := le_mul_of_one_le_left (hq m).le hK
    exact this.trans (le_mul_of_one_le_left (hq' m).le hK)
  obtain ⟨ha,hb,e⟩ := Chain.realize (m:=m) (hq m)
  refine ⟨m, Chain.wire (q m), Chain.wire (K*q m), Chain.net (hq m), Chain.net (hq' m),
    fun x y => ⟨Chain.bound (hq m) (hq' m) le_rfl h x y,
      Chain.bound (hq' m) (hq m) h le_rfl x y⟩, ha,hb,?_,?_⟩
  · rw [e, show q m = sinh (loss p / scale m) from rfl, arsinh_sinh,
      show 2*((m:ℝ)+1)*(loss p / scale m) = loss p from mul_div_cancel₀ _ (scale_pos m).ne',
      cosh_loss hp₀ hp₁, one_div_one_div]
  · rw [(Chain.realize (m:=m) (hq' m)).2.2]
    exact hm

theorem half_stays_above_one_seventh :
    (∀ {V : Type} [Fintype V] [DecidableEq V]
      (c c' : V → V → ℝ) (T : Finset V) (a b : V),
      IsNetwork c T → IsNetwork c' T → Within 2 c c' →
      a ∈ T → b ∈ T → a ≠ b →
      0 < total c T a → 0 < total c T b →
      share c T a b = 1 / 2 → 1 / 7 ≤ share c' T a b) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (c c' : Fin (m + 3) → Fin (m + 3) → ℝ),
        IsNetwork c {0, 1, 2} ∧ IsNetwork c' {0, 1, 2} ∧ Within 2 c c' ∧
        0 < total c {0, 1, 2} 0 ∧ 0 < total c {0, 1, 2} 1 ∧
        share c {0, 1, 2} 0 1 = 1 / 2 ∧
        share c' {0, 1, 2} 0 1 < 1 / 7 + ε) := by
  have hp : 0 < (1:ℝ)/2 := by norm_num
  have hp' : (1:ℝ)/2 < 1 := by norm_num
  have he : cosh (2 * loss (1/2)) = 7 := by
    rw [cosh_two_mul]
    have h := cosh_sq_sub_sinh_sq (loss (1/2))
    rw [cosh_loss hp hp'] at h ⊢
    linarith
  constructor
  · intro V _ _ c c' T a b hc hc' hw ha hb hab hta htb h
    obtain ⟨ta,tb,hz,ho,hcpr⟩ := share_comparison 2 (by norm_num) c c' T hc hc' hw
      a b ha hb hab hta htb
    rw [h] at hz ho hcpr
    obtain ⟨_,_,lo,hi⟩ := share_basics _ _ hc' a b ha hb hab ta tb
    have hq := lo.lt_of_ne (fun e => hp.ne' (hz.mp e.symm))
    have hq' := hi.lt_of_ne (fun e => hp'.ne (ho.mp e))
    have hd := hcpr hp hp'
    have hpos := (loss_pos hq hq').le
    have hh := cosh_strictMonoOn.monotoneOn hpos (hpos.trans hd) hd
    rw [he,cosh_loss hq hq'] at hh
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 7)).mpr
      (by linarith [(div_le_iff₀ hq).mp hh])
  · intro ε hε
    simpa only [he] using lower_bound_is_sharp 2 (by norm_num) _ hp hp' ε hε

end NetworkShare

end
