module
public import Mathlib
public import LostLineages
@[expose] public section

noncomputable section

namespace LostTotals

open LostLineages Set Filter Topology

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Loss odds carried from age s back to the founder's age T if nothing dies at the ages in
between: start with v at age s and let only the rates seen on the tree of survivors act. -/
def Carried (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (s : ℝ) (v : σ → ℝ) (z : ℝ → σ → ℝ) : Prop :=
  z s = v ∧ ∀ x ∈ Icc s T, ∀ i, HasDerivWithinAt (fun y => z y i)
    (switching (seenSwitch M E x) (z x) i - seenSplit M E x i * z x i * (1 + z x i)) (Icc s T) x

/-- The solution of `Carried`. By `carry_spec` it exists and is the only one. -/
def carry (T : ℝ) (M : Model σ) (E : ℝ → σ → ℝ) (s : ℝ) (v : σ → ℝ) : ℝ → σ → ℝ :=
  Classical.epsilon (Carried T M E s v)

/-- Some history with the same survivors as (M, E) has loss odds v at age x. -/
def Possible (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) (v : σ → ℝ) : Prop :=
  ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
    ∀ i, lossOdds E' x i = v i

/-- What the founder's loss odds would have to be for unbounded losses at age x. -/
def cutoff (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (x : ℝ) : ℝ :=
  ⨆ n : ℕ, carry T M E x (fun _ => (n : ℝ)) T o

/-- The same densities for all trees of survivors, given that something survives. The founder's
chance of leaving survivors may differ. -/
def SameGivenSurvival (T : ℝ) (o : σ) (M : Model σ) (E : ℝ → σ → ℝ) (M' : Model σ)
    (E' : ℝ → σ → ℝ) : Prop :=
  ∀ t : LostLineages.Tree σ, t.Dated → t.age < T → ∀ D D',
    IsLikelihood T M E t D → IsLikelihood T M' E' t D' →
      D T o / (1 - E T o) = D' T o / (1 - E' T o)

set_option linter.unusedSectionVars false

/-! ## Part 1: linear systems with forcing -/

/-- At a minimum over [s,t] that is not s, the derivative is at most 0. -/
lemma deriv_nonpos_of_min {f : ℝ → ℝ} {f' s t r : ℝ} (hr : r ∈ Ioc s t)
    (h : HasDerivWithinAt f f' (Icc s t) r) (hmin : ∀ x ∈ Icc s t, f r ≤ f x) : f' ≤ 0 := by
  have hm := Icc_mem_nhdsLT_of_mem hr
  have h1 : HasDerivWithinAt f f' (Iio r) r := h.mono_of_mem_nhdsWithin hm
  have h2 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h1
  refine le_of_tendsto h2 ?_
  filter_upwards [hm, self_mem_nhdsWithin] with x hx hxr
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hmin x hx)) (sub_nonpos.2 (le_of_lt hxr))

/-- A bound for finitely many continuous functions. -/
lemma bdd_on {s t : ℝ} (c : ℝ → σ → ℝ) (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc s t)) :
    ∃ K, 0 < K ∧ ∀ x ∈ Icc s t, ∀ i, |c x i| < K := by
  choose C hC using fun i => isCompact_Icc.exists_bound_of_continuousOn (hc i)
  refine ⟨∑ i, |C i| + 1, by positivity, fun x hx i => ?_⟩
  have h1 : |c x i| ≤ C i := hC i x hx
  have h2 : |C i| ≤ ∑ i, |C i| :=
    Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := le_abs_self (C i)
  linarith

/-- d solves a linear system with forcing φ on [s,t]. -/
def LinF (a : ℝ → σ → σ → ℝ) (c : ℝ → σ → ℝ) (s t : ℝ) (d φ : ℝ → σ → ℝ) : Prop :=
  ∀ x ∈ Icc s t, ∀ i, HasDerivWithinAt (fun y => d y i)
    (switching (a x) (d x) i - c x i * d x i + φ x i) (Icc s t) x

variable {a : ℝ → σ → σ → ℝ} {c d φ : ℝ → σ → ℝ} {s t : ℝ}

lemma linF_nonneg (ha : ∀ x ∈ Icc s t, ∀ i j, i ≠ j → 0 ≤ a x i j)
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc s t)) (h : LinF a c s t d φ)
    (hφ : ∀ x ∈ Icc s t, ∀ i, 0 ≤ φ x i) (h0 : ∀ i, 0 ≤ d s i) :
    ∀ x ∈ Icc s t, ∀ i, 0 ≤ d x i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, i₀, hneg⟩ := hcon
  obtain ⟨K, -, hK⟩ := bdd_on c hc
  have hexp : ∀ x, HasDerivAt (fun y => Real.exp (-K * y)) (Real.exp (-K * x) * (-K)) x :=
    fun x => by simpa using ((hasDerivAt_id x).const_mul (-K)).exp
  have hed : ∀ i, ∀ x ∈ Icc s t, HasDerivWithinAt (fun y => Real.exp (-K * y) * d y i)
      (Real.exp (-K * x) * (-K) * d x i + Real.exp (-K * x) *
        (switching (a x) (d x) i - c x i * d x i + φ x i)) (Icc s t) x := fun i x hx =>
    (hexp x).hasDerivWithinAt.mul (h x hx i)
  have : Nonempty σ := ⟨i₀⟩
  choose m hm hmin using fun i => isCompact_Icc.exists_isMinOn ⟨x₀, hx₀⟩
    (fun x hx => (hed i x hx).continuousWithinAt : ContinuousOn _ (Icc s t))
  obtain ⟨k, hk⟩ := Finite.exists_min (fun i => Real.exp (-K * m i) * d (m i) i)
  have hall : ∀ x ∈ Icc s t, ∀ i, Real.exp (-K * m k) * d (m k) k ≤ Real.exp (-K * x) * d x i :=
    fun x hx i => (hk i).trans (hmin i hx)
  have hrm := hm k
  have hdr := hed k (m k) hrm
  generalize m k = r at hall hrm hdr
  have hek : Real.exp (-K * r) * d r k < 0 :=
    (hall x₀ hx₀ i₀).trans_lt (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
  have hdk : d r k < 0 := by
    by_contra hh
    exact absurd hek (not_lt.2 (mul_nonneg (Real.exp_pos _).le (not_lt.1 hh)))
  have hsr : s < r := lt_of_le_of_ne hrm.1 (by
    intro hh; rw [← hh] at hdk; linarith [h0 k])
  have hj : ∀ j, d r k ≤ d r j := fun j =>
    le_of_mul_le_mul_left (hall r hrm j) (Real.exp_pos _)
  have h1 := deriv_nonpos_of_min ⟨hsr, hrm.2⟩ hdr (fun x hx => hall x hx k)
  have h2 : 0 ≤ switching (a r) (d r) k := Finset.sum_nonneg fun j hj' =>
    mul_nonneg (ha r hrm k j (Finset.ne_of_mem_erase hj').symm) (sub_nonneg.2 (hj j))
  have h3 := (abs_lt.1 (hK r hrm k)).1
  have h4 := hφ r hrm k
  have h5 : 0 < (K + c r k) * (- d r k) := mul_pos (by linarith) (by linarith)
  have h6 : 0 < Real.exp (-K * r) *
      ((K + c r k) * (- d r k) + switching (a r) (d r) k + φ r k) :=
    mul_pos (Real.exp_pos _) (by linarith)
  linarith

lemma switching_ge {r : σ → σ → ℝ} {f : σ → ℝ} (i : σ) (hr : ∀ j, i ≠ j → 0 ≤ r i j)
    (hf : ∀ j, 0 ≤ f j) : -(∑ j ∈ Finset.univ.erase i, r i j) * f i ≤ switching r f i := by
  rw [switching, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have := mul_nonneg (hr j (Finset.ne_of_mem_erase hj).symm) (hf j)
  linarith

/-- Positive components stay positive. -/
lemma linF_stay (ha : ∀ x ∈ Icc s t, ∀ i j, i ≠ j → 0 ≤ a x i j)
    (hac : ∀ i j, i ≠ j → ContinuousOn (fun x => a x i j) (Icc s t))
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc s t)) (h : LinF a c s t d φ)
    (hφ : ∀ x ∈ Icc s t, ∀ i, 0 ≤ φ x i) (hd : ∀ x ∈ Icc s t, ∀ i, 0 ≤ d x i)
    {r : ℝ} (hr : r ∈ Icc s t) (k : σ) (hk : 0 < d r k) : ∀ x ∈ Icc r t, 0 < d x k := by
  obtain ⟨K, -, hK⟩ := bdd_on (fun x i => c x i + ∑ j ∈ Finset.univ.erase i, a x i j)
    (fun i => (hc i).add (continuousOn_finsetSum _ fun j hj =>
      hac i j (Finset.ne_of_mem_erase hj).symm))
  have hexp : ∀ x, HasDerivAt (fun y => Real.exp (K * y)) (Real.exp (K * x) * K) x :=
    fun x => by simpa using ((hasDerivAt_id x).const_mul K).exp
  intro x hx
  have h1 := mono_of_hd hr.1 hx.1 hx.2
    (fun y hy => (hexp y).hasDerivWithinAt.mul (h y hy k)) (fun y hy => by
      have hy' : y ∈ Icc s t := ⟨hr.1.trans hy.1.le, hy.2.le.trans hx.2⟩
      have h2 := switching_ge k (ha y hy' k) (hd y hy')
      have h3 := (abs_lt.1 (hK y hy' k)).2
      have h4 := hφ y hy' k
      have h5 := mul_nonneg (sub_nonneg.2 h3.le) (hd y hy' k)
      have h6 : 0 ≤ Real.exp (K * y) *
        (K * d y k + (switching (a y) (d y) k - c y k * d y k + φ y k)) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      linarith)
  have h2 : 0 < Real.exp (K * r) * d r k := mul_pos (Real.exp_pos _) hk
  exact pos_of_mul_pos_right (h2.trans_le h1) (Real.exp_pos _).le

/-- Inside the interval a component is positive if anything feeds it. -/
lemma linF_inner (ha : ∀ x ∈ Icc s t, ∀ i j, i ≠ j → 0 ≤ a x i j) (h : LinF a c s t d φ)
    (hφ : ∀ x ∈ Icc s t, ∀ i, 0 ≤ φ x i) (hd : ∀ x ∈ Icc s t, ∀ i, 0 ≤ d x i)
    {r : ℝ} (hr : r ∈ Ioo s t) (k : σ)
    (hk : 0 < φ r k ∨ ∃ j, k ≠ j ∧ 0 < a r k j ∧ 0 < d r j) : 0 < d r k := by
  have hr' := Ioo_subset_Icc_self hr
  by_contra hcon
  have h0 : d r k = 0 := le_antisymm (not_lt.1 hcon) (hd r hr' k)
  have hn : Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
  have h1 : IsLocalMin (fun y => d y k) r := by
    filter_upwards [hn] with y hy
    simp only [h0]
    exact hd y hy k
  have h2 := h1.hasDerivAt_eq_zero ((h r hr' k).hasDerivAt hn)
  have h3 : ∀ j ∈ Finset.univ.erase k, 0 ≤ a r k j * (d r j - d r k) := fun j hj => by
    rw [h0, sub_zero]
    exact mul_nonneg (ha r hr' k j (Finset.ne_of_mem_erase hj).symm) (hd r hr' j)
  have h4 : 0 ≤ switching (a r) (d r) k := Finset.sum_nonneg h3
  rw [h0, mul_zero, sub_zero] at h2
  rcases hk with hk | ⟨j, hkj, haj, hdj⟩
  · linarith
  · have h5 : 0 < switching (a r) (d r) k :=
      Finset.sum_pos' h3 ⟨j, by simp [hkj.symm], by rw [h0, sub_zero]; exact mul_pos haj hdj⟩
    linarith [hφ r hr' k]

/-- Positivity spreads to all states. -/
lemma linF_spread (ha : ∀ x ∈ Icc s t, ∀ i j, i ≠ j → 0 ≤ a x i j)
    (hac : ∀ i j, i ≠ j → ContinuousOn (fun x => a x i j) (Icc s t))
    (hc : ∀ i, ContinuousOn (fun x => c x i) (Icc s t)) (h : LinF a c s t d φ)
    (hφ : ∀ x ∈ Icc s t, ∀ i, 0 ≤ φ x i) (hd : ∀ x ∈ Icc s t, ∀ i, 0 ≤ d x i)
    {r : ℝ} (hr : r ∈ Icc s t) (k : σ) (hk : 0 < d r k) (o : σ)
    (hconn : Relation.ReflTransGen (fun k l => k ≠ l ∧ ∀ x ∈ Icc s t, 0 < a x k l) o k) :
    ∀ x ∈ Ioc r t, 0 < d x o := by
  induction hconn using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun x hx => linF_stay ha hac hc h hφ hd hr k hk x ⟨hx.1.le, hx.2⟩
  | @head i j hij _ ih =>
    intro x hx
    obtain ⟨y, hy1, hy2⟩ := exists_between hx.1
    have hy : y ∈ Ioo s t := ⟨hr.1.trans_lt hy1, hy2.trans_le hx.2⟩
    have hy' := Ioo_subset_Icc_self hy
    exact linF_stay ha hac hc h hφ hd hy' i (linF_inner ha h hφ hd hy i
      (Or.inr ⟨j, hij.1, hij.2 y hy', ih y ⟨hy1, hy.2.le⟩⟩)) x ⟨hy2.le, hx.2⟩

/-! ## Part 2: the equation for the loss odds and comparison -/

/-- Right side of the equation without forcing. -/
def Fl (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (x : ℝ) (z : σ → ℝ) (i : σ) : ℝ :=
  switching (a x) z i - b x i * z i * (1 + z i)

/-- What is used of the seen rates. -/
structure Sys (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) : Prop where
  hT : 0 < T
  bc : ∀ i, ContinuousOn (fun x => b x i) (Icc 0 T)
  bp : ∀ x ∈ Icc 0 T, ∀ i, 0 < b x i
  ac : ∀ i j, i ≠ j → ContinuousOn (fun x => a x i j) (Icc 0 T)
  an : ∀ x ∈ Icc 0 T, ∀ i j, i ≠ j → 0 ≤ a x i j
  conn : ∀ i j, Relation.ReflTransGen (fun k l => k ≠ l ∧ ∀ x ∈ Icc 0 T, 0 < a x k l) i j

/-- z solves the equation with forcing u on [s,t]. -/
def Forced (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (s t : ℝ) (z u : ℝ → σ → ℝ) : Prop :=
  ∀ x ∈ Icc s t, ∀ i, HasDerivWithinAt (fun y => z y i) (Fl b a x (z x) i + u x i) (Icc s t) x

variable {T : ℝ} {b : ℝ → σ → ℝ} {z y f g : ℝ → σ → ℝ}

lemma Forced.cont (h : Forced b a s t z f) (i : σ) : ContinuousOn (fun x => z x i) (Icc s t) :=
  fun x hx => (h x hx i).continuousWithinAt

lemma Forced.mono (h : Forced b a s t z f) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) :
    Forced b a s' t' z f := fun x hx i =>
  (h x ⟨hs.trans hx.1, hx.2.trans ht⟩ i).mono (Icc_subset_Icc hs ht)

/-- The difference of two solutions. -/
lemma Forced.sub (hz : Forced b a s t z f) (hy : Forced b a s t y g) :
    LinF a (fun x i => b x i * (1 + z x i + y x i)) s t (fun x i => z x i - y x i)
      (fun x i => f x i - g x i) := by
  intro x hx i
  refine ((hz x hx i).sub (hy x hx i)).congr_deriv ?_
  rw [switching_sub, Fl, Fl]
  ring

section
variable (S : Sys T b a)
include S

lemma Sys.sub {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ T) : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht

lemma coeff_cont (hs : 0 ≤ s) (ht : t ≤ T) (hz : Forced b a s t z f) (hy : Forced b a s t y g)
    (i : σ) : ContinuousOn (fun x => b x i * (1 + z x i + y x i)) (Icc s t) :=
  ((S.bc i).mono (S.sub hs ht)).mul ((continuousOn_const.add (hz.cont i)).add (hy.cont i))

lemma cmp (hs : 0 ≤ s) (ht : t ≤ T) (hz : Forced b a s t z f) (hy : Forced b a s t y g)
    (hfg : ∀ x ∈ Icc s t, ∀ i, g x i ≤ f x i) (h0 : ∀ i, y s i ≤ z s i) :
    ∀ x ∈ Icc s t, ∀ i, y x i ≤ z x i := fun x hx i =>
  sub_nonneg.1 (linF_nonneg (fun x hx => S.an x (S.sub hs ht hx)) (coeff_cont S hs ht hz hy)
    (hz.sub hy) (fun x hx i => sub_nonneg.2 (hfg x hx i)) (fun i => sub_nonneg.2 (h0 i)) x hx i)

lemma cmp_lt (hs : 0 ≤ s) (ht : t ≤ T) (hz : Forced b a s t z f) (hy : Forced b a s t y g)
    (hfg : ∀ x ∈ Icc s t, ∀ i, g x i ≤ f x i) (h0 : ∀ i, y s i ≤ z s i)
    {r : ℝ} (hr : r ∈ Icc s t) (k : σ) (hk : y r k < z r k) :
    ∀ x ∈ Ioc r t, ∀ i, y x i < z x i := by
  intro x hx i
  have hsub := S.sub hs ht
  refine sub_pos.1 (linF_spread (fun x hx => S.an x (hsub hx))
    (fun i j hij => (S.ac i j hij).mono hsub) (coeff_cont S hs ht hz hy)
    (hz.sub hy) (fun x hx i => sub_nonneg.2 (hfg x hx i))
    (fun x hx i => sub_nonneg.2 (cmp S hs ht hz hy hfg h0 x hx i)) hr k (sub_pos.2 hk) i ?_ x hx)
  exact Relation.ReflTransGen.mono (fun k l h => ⟨h.1, fun x hx => h.2 x (hsub hx)⟩) i k
    (S.conn i k)

/-- More forcing somewhere gives a strictly larger solution afterwards. -/
lemma cmp_forced (hs : 0 ≤ s) (ht : t ≤ T) (hst : s < t) (hz : Forced b a s t z f)
    (hy : Forced b a s t y g) (hfg : ∀ x ∈ Icc s t, ∀ i, g x i ≤ f x i)
    (h0 : ∀ i, y s i ≤ z s i) (k : σ) (hfc : ContinuousOn (fun x => f x k - g x k) (Icc s t))
    {r : ℝ} (hr : r ∈ Icc s t) (hk : g r k < f r k) : ∀ i, y t i < z t i := by
  obtain ⟨q, hq, hqk⟩ : ∃ q ∈ Ioo s t, 0 < f q k - g q k := by
    by_contra hcon
    push Not at hcon
    have hcl : closure (Ioo s t) = Icc s t := closure_Ioo hst.ne
    have := le_on_closure (f := fun x => f x k - g x k) (g := fun _ => 0) hcon
      (by rw [hcl]; exact hfc) continuousOn_const (by rw [hcl]; exact hr)
    linarith
  have hq' := Ioo_subset_Icc_self hq
  have h1 : 0 < z q k - y q k := linF_inner (fun x hx => S.an x (S.sub hs ht hx)) (hz.sub hy)
    (fun x hx i => sub_nonneg.2 (hfg x hx i))
    (fun x hx i => sub_nonneg.2 (cmp S hs ht hz hy hfg h0 x hx i)) hq k (Or.inl hqk)
  exact cmp_lt S hs ht hz hy hfg h0 hq' k (sub_pos.1 h1) t ⟨hq.2, le_rfl⟩

lemma uniq (hs : 0 ≤ s) (ht : t ≤ T) (hz : Forced b a s t z f) (hy : Forced b a s t y f)
    (h0 : z s = y s) : ∀ x ∈ Icc s t, z x = y x := fun x hx => funext fun i =>
  le_antisymm (cmp S hs ht hy hz (fun _ _ _ => le_rfl) (fun i => by rw [h0]) x hx i)
    (cmp S hs ht hz hy (fun _ _ _ => le_rfl) (fun i => by rw [h0]) x hx i)

/-! ## Part 3: existence, forwards and backwards -/

lemma exists_fwd (hs : 0 ≤ s) (hsT : s ≤ T) (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ z, z s = v ∧ Forced b a s T z 0 := by
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ ∀ i, v i ≤ R := by
    refine ⟨∑ i, v i, Finset.sum_nonneg fun i _ => hv i, fun i => ?_⟩
    exact Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ i)
  have hmap : MapsTo (fun r : ℝ => r + s) (Icc 0 (T - s)) (Icc 0 T) := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hN := gen_cont (d := fun x i => - b x i) (fun i => (S.bc i).neg) S.ac
  obtain ⟨k, hk0, hk⟩ := ode_clamp (sub_nonneg.2 hsT) (fun _ _ => 0) (fun r i => - b (r + s) i)
    (fun r => gen (fun x i => - b x i) a (r + s)) (fun _ => continuousOn_const)
    (fun i => ((S.bc i).neg).comp (by fun_prop) hmap)
    (fun i j => (hN i j).comp (by fun_prop) hmap)
    (fun y => max 0 (min R y)) hR0
    (fun y => abs_le.2 ⟨by linarith [le_max_left 0 (min R y)], max_le hR0 (min_le_left _ _)⟩)
    (fun y z => clamp_lip 0 R y z) v
  have hk' : ∀ r ∈ Icc 0 (T - s), ∀ i, HasDerivWithinAt (fun y => k y i)
      (Fl b a (r + s) (fun j => max 0 (min R (k r j))) i) (Icc 0 (T - s)) r := fun r hr i =>
    (hk r hr i).congr_deriv (by
      rw [gen_sum (fun x i => - b x i) a (r + s) (fun j => max 0 (min R (k r j))) i, Fl]; ring)
  have hnn : ∀ r ∈ Icc 0 (T - s), ∀ i, 0 ≤ k r i := by
    intro r hr i
    refine nonneg_of_deriv (fun r hr => hk' r hr i) (by rw [hk0]; exact hv i) ?_ r hr
    intro q hq hneg
    have e : max 0 (min R (k q i)) = 0 := by
      rw [min_eq_right (hneg.le.trans hR0), max_eq_left hneg.le]
    simp only [Fl, e]
    have : 0 ≤ switching (a (q + s)) (fun j => max 0 (min R (k q j))) i := by
      refine Finset.sum_nonneg fun j hj => mul_nonneg
        (S.an _ (hmap hq) i j (Finset.ne_of_mem_erase hj).symm) ?_
      simp only [e, sub_zero]
      exact le_max_left _ _
    linarith
  have hle : ∀ r ∈ Icc 0 (T - s), ∀ i, k r i ≤ R := by
    intro r hr i
    refine sub_nonneg.1 (nonneg_of_deriv (f := fun r => R - k r i)
      (fun r hr => (hk' r hr i).const_sub R)
      (by simp only [hk0]; exact sub_nonneg.2 (hR i)) ?_ r hr)
    intro q hq hneg
    have e : max 0 (min R (k q i)) = R := by
      rw [min_eq_left (by linarith), max_eq_right hR0]
    simp only [Fl, e]
    have h1 : switching (a (q + s)) (fun j => max 0 (min R (k q j))) i ≤ 0 := by
      refine Finset.sum_nonpos fun j hj => mul_nonpos_of_nonneg_of_nonpos
        (S.an _ (hmap hq) i j (Finset.ne_of_mem_erase hj).symm) ?_
      simp only [e]
      exact sub_nonpos.2 (max_le hR0 (min_le_left _ _))
    have h2 : 0 ≤ b (q + s) i * R * (1 + R) :=
      mul_nonneg (mul_nonneg (S.bp _ (hmap hq) i).le hR0) (by linarith)
    linarith
  refine ⟨fun x => k (x - s), by simp [hk0], fun x hx i => ?_⟩
  have hx' : x - s ∈ Icc 0 (T - s) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm : MapsTo (fun y : ℝ => y - s) (Icc s T) (Icc 0 (T - s)) := fun q hq =>
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have h1 := (hk' (x - s) hx' i).comp x (((hasDerivAt_id x).sub_const s).hasDerivWithinAt) hm
  have e : (fun j => max 0 (min R (k (x - s) j))) = k (x - s) := funext fun j => by
    rw [min_eq_right (hle _ hx' j), max_eq_right (hnn _ hx' j)]
  rw [e, sub_add_cancel, mul_one] at h1
  simpa using! h1

/-- Backwards from a positive vector, on some short interval, staying above L. -/
lemma exists_bwd (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) (L : ℝ → σ → ℝ)
    (hL : ∀ i, ContinuousOn (fun x => L x i) (Icc s t)) (hL0 : ∀ x ∈ Icc s t, ∀ i, 0 ≤ L x i)
    (q : σ → ℝ) (hq : ∀ i, L t i < q i) :
    ∃ p ∈ Ico s t, ∃ U, U t = q ∧ Forced b a p t U 0 ∧ ∀ x ∈ Icc p t, ∀ i, L x i < U x i := by
  have htt : t ∈ Icc s t := ⟨hst.le, le_rfl⟩
  have hq0 : ∀ i, 0 < q i := fun i => (hL0 t htt i).trans_lt (hq i)
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ ∀ i, q i < R := by
    refine ⟨∑ i, q i + 1, add_nonneg (Finset.sum_nonneg fun i _ => (hq0 i).le) zero_le_one,
      fun i => ?_⟩
    have := Finset.single_le_sum (f := q) (fun i _ => (hq0 i).le) (Finset.mem_univ i)
    linarith
  have hmap : MapsTo (fun r : ℝ => t - r) (Icc 0 (t - s)) (Icc 0 T) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hN := gen_cont (d := fun x i => - b x i) (fun i => (S.bc i).neg) S.ac
  obtain ⟨k, hk0, hk⟩ := ode_clamp (sub_nonneg.2 hst.le) (fun _ _ => 0) (fun r i => b (t - r) i)
    (fun r i j => - gen (fun x i => - b x i) a (t - r) i j) (fun _ => continuousOn_const)
    (fun i => (S.bc i).comp (by fun_prop) hmap)
    (fun i j => ((hN i j).comp (by fun_prop) hmap).neg)
    (fun y => max 0 (min R y)) hR0
    (fun y => abs_le.2 ⟨by linarith [le_max_left 0 (min R y)], max_le hR0 (min_le_left _ _)⟩)
    (fun y z => clamp_lip 0 R y z) q
  have hU : ∀ x ∈ Icc s t, ∀ i, HasDerivWithinAt (fun y => k (t - y) i)
      (Fl b a x (fun j => max 0 (min R (k (t - x) j))) i) (Icc s t) x := by
    intro x hx i
    have hx' : t - x ∈ Icc 0 (t - s) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hm : MapsTo (fun y : ℝ => t - y) (Icc s t) (Icc 0 (t - s)) := fun q hq =>
      ⟨by linarith [hq.2], by linarith [hq.1]⟩
    have h1 := (hk (t - x) hx' i).comp x (((hasDerivAt_id x).const_sub t).hasDerivWithinAt) hm
    refine HasDerivWithinAt.congr_deriv h1 ?_
    have h2 := gen_sum (fun x i => - b x i) a x (fun j => max 0 (min R (k (t - x) j))) i
    simp only [neg_mul, Finset.sum_neg_distrib, sub_sub_cancel] at h2 ⊢
    rw [h2, Fl]; ring
  have hev : ∀ᶠ x in 𝓝[Icc s t] t, ∀ i, L x i < k (t - x) i ∧ k (t - x) i < R := by
    refine eventually_all.2 fun i => ?_
    have hc : ContinuousWithinAt (fun y => k (t - y) i) (Icc s t) t :=
      (hU t htt i).continuousWithinAt
    have h1 := (hL i t htt).eventually_lt hc (by simp only [sub_self, hk0]; exact hq i)
    have h2 := hc.eventually_lt (continuousWithinAt_const (b := R))
      (by simp only [sub_self, hk0]; exact hR i)
    exact h1.and h2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hp : max s (t - ε / 2) < t := max_lt hst (by linarith)
  have hin : ∀ x ∈ Icc (max s (t - ε / 2)) t, x ∈ Icc s t ∧
      ∀ i, L x i < k (t - x) i ∧ k (t - x) i < R := by
    intro x hx
    have h1 : s ≤ x := (le_max_left _ _).trans hx.1
    have h2 : t - ε / 2 ≤ x := (le_max_right _ _).trans hx.1
    refine ⟨⟨h1, hx.2⟩, hball ⟨?_, h1, hx.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.2]
  refine ⟨_, ⟨le_max_left _ _, hp⟩, fun x => k (t - x), by simp [hk0], fun x hx i => ?_,
    fun x hx i => ((hin x hx).2 i).1⟩
  obtain ⟨hx1, hx2⟩ := hin x hx
  have e : (fun j => max 0 (min R (k (t - x) j))) = k (t - x) := funext fun j => by
    rw [min_eq_right (hx2 j).2.le, max_eq_right ((hL0 x hx1 j).trans (hx2 j).1.le)]
  have h1 := (hU x hx1 i).mono (Icc_subset_Icc (le_max_left s (t - ε / 2)) le_rfl)
  rw [e] at h1
  simpa using h1

end

/-! ## Part 4: the flow -/

/-- The unforced solution from v at age s; `carry` is this for the seen rates. -/
def flow (T : ℝ) (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (s : ℝ) (v : σ → ℝ) : ℝ → σ → ℝ :=
  Classical.epsilon fun z : ℝ → σ → ℝ => z s = v ∧ ∀ x ∈ Icc s T, ∀ i,
    HasDerivWithinAt (fun y => z y i)
      (switching (a x) (z x) i - b x i * z x i * (1 + z x i)) (Icc s T) x

lemma forced_zero_iff : Forced b a s t z 0 ↔ ∀ x ∈ Icc s t, ∀ i, HasDerivWithinAt (fun y => z y i)
    (switching (a x) (z x) i - b x i * z x i * (1 + z x i)) (Icc s t) x := by
  simp only [Forced, Fl, Pi.zero_apply, add_zero]

lemma forced_const_zero : Forced b a s t 0 0 := by
  intro x hx i
  simpa [Fl, switching] using hasDerivWithinAt_const x (Icc s t) (0 : ℝ)

section
variable (S : Sys T b a)
include S

lemma flow_spec (hs : 0 ≤ s) (hsT : s ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    flow T b a s v s = v ∧ Forced b a s T (flow T b a s v) 0 := by
  obtain ⟨z, h0, hz⟩ := exists_fwd S hs hsT v hv
  rw [forced_zero_iff] at hz ⊢
  exact Classical.epsilon_spec (p := fun z : ℝ → σ → ℝ => z s = v ∧ ∀ x ∈ Icc s T, ∀ i,
    HasDerivWithinAt (fun y => z y i)
      (switching (a x) (z x) i - b x i * z x i * (1 + z x i)) (Icc s T) x) ⟨z, h0, hz⟩

lemma flow_uniq (hs : 0 ≤ s) (hsT : s ≤ T) (ht : t ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hz : Forced b a s t z 0) (h0 : z s = v) : ∀ x ∈ Icc s t, z x = flow T b a s v x := by
  obtain ⟨h1, h2⟩ := flow_spec S hs hsT hv
  exact uniq S hs ht hz (h2.mono le_rfl ht) (h0.trans h1.symm)

lemma flow_nonneg (hs : 0 ≤ s) (hsT : s ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ x ∈ Icc s T, ∀ i, 0 ≤ flow T b a s v x i := by
  obtain ⟨h1, h2⟩ := flow_spec S hs hsT hv
  exact cmp S hs le_rfl h2 forced_const_zero (fun _ _ _ => le_rfl) (fun i => by rw [h1]; exact hv i)

lemma flow_semi (hs : 0 ≤ s) {r : ℝ} (hsr : s ≤ r) (hr : r ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    ∀ x ∈ Icc r T, flow T b a s v x = flow T b a r (flow T b a s v r) x :=
  flow_uniq S (hs.trans hsr) hr le_rfl (flow_nonneg S hs (hsr.trans hr) hv r ⟨hsr, hr⟩)
    ((flow_spec S hs (hsr.trans hr) hv).2.mono hsr le_rfl) rfl

lemma flow_add (hs : 0 ≤ s) (hsT : s ≤ T) {v v' : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (hv' : ∀ i, 0 ≤ v' i)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, v i ≤ v' i + δ) :
    ∀ x ∈ Icc s T, ∀ i, flow T b a s v x i ≤ flow T b a s v' x i + δ := by
  obtain ⟨h1, h2⟩ := flow_spec S hs hsT hv
  obtain ⟨h1', h2'⟩ := flow_spec S hs hsT hv'
  have hn := flow_nonneg S hs hsT hv'
  have h3 : Forced b a s T (fun x i => flow T b a s v' x i + δ)
      (fun x i => b x i * δ * (1 + 2 * flow T b a s v' x i + δ)) := fun x hx i => by
    refine ((h2' x hx i).add_const δ).congr_deriv ?_
    have : switching (a x) (fun i => flow T b a s v' x i + δ) i
        = switching (a x) (flow T b a s v' x) i := by simp [switching]
    rw [Fl, Fl, this, Pi.zero_apply, Pi.zero_apply]
    ring
  refine cmp S hs le_rfl h3 h2 (fun x hx i => ?_) (fun i => by rw [h1, h1']; exact h i)
  have := hn x hx i
  exact mul_nonneg (mul_nonneg (S.bp x (S.sub hs le_rfl hx) i).le hδ) (by linarith)

lemma flow_mono (hs : 0 ≤ s) (hsT : s ≤ T) {v v' : σ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, v i ≤ v' i) : ∀ x ∈ Icc s T, ∀ i, flow T b a s v x i ≤ flow T b a s v' x i := by
  simpa using flow_add S hs hsT hv (fun i => (hv i).trans (h i)) le_rfl (by simpa using h)

lemma flow_lt (hs : 0 ≤ s) (hsT : s ≤ T) {v v' : σ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, v i ≤ v' i) (k : σ) (hk : v k < v' k) :
    ∀ x ∈ Ioc s T, ∀ i, flow T b a s v x i < flow T b a s v' x i := by
  obtain ⟨h1, h2⟩ := flow_spec S hs hsT hv
  obtain ⟨h1', h2'⟩ := flow_spec S hs hsT (fun i => (hv i).trans (h i))
  exact cmp_lt S hs le_rfl h2' h2 (fun _ _ _ => le_rfl) (fun i => by rw [h1, h1']; exact h i)
    ⟨le_rfl, hsT⟩ k (by rw [h1, h1']; exact hk)

lemma flow_zero (hs : 0 ≤ s) (hsT : s ≤ T) : ∀ x ∈ Icc s T, flow T b a s 0 x = 0 := fun x hx =>
  (flow_uniq S hs hsT le_rfl (fun _ => le_rfl) forced_const_zero rfl x hx).symm

lemma flow_pos (hs : 0 ≤ s) (hsT : s ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (k : σ) (hk : 0 < v k) :
    ∀ x ∈ Ioc s T, ∀ i, 0 < flow T b a s v x i := by
  intro x hx i
  have := flow_lt S hs hsT (v := 0) (fun _ => le_rfl) hv k hk x hx i
  rwa [flow_zero S hs hsT x ⟨hx.1.le, hx.2⟩] at this

lemma flow_max (hs : 0 ≤ s) (hsT : s ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, v i ≤ R) : ∀ x ∈ Icc s T, ∀ i, flow T b a s v x i ≤ R := by
  intro x hx i
  have := flow_add S hs hsT (v' := 0) hv (fun _ => le_rfl) hR (by simpa using h) x hx i
  rwa [flow_zero S hs hsT x hx, Pi.zero_apply, zero_add] at this

end

/-! ## Part 5: admissible pieces, gluing, bridge, necessity -/

/-- w ≥ 0 solves the equation on [s,t] with a continuous forcing u ≥ 0. -/
structure Adm (b : ℝ → σ → ℝ) (a : ℝ → σ → σ → ℝ) (s t : ℝ) (w u : ℝ → σ → ℝ) : Prop where
  uc : ∀ i, ContinuousOn (fun x => u x i) (Icc s t)
  un : ∀ x ∈ Icc s t, ∀ i, 0 ≤ u x i
  wn : ∀ x ∈ Icc s t, ∀ i, 0 ≤ w x i
  eq : Forced b a s t w u

/-- Pieces that meet with zero forcing on both sides can be glued. -/
lemma Adm.glue {m : ℝ} {w₁ u₁ w₂ u₂ : ℝ → σ → ℝ} (h₁ : Adm b a s m w₁ u₁) (h₂ : Adm b a m t w₂ u₂)
    (hsm : s ≤ m) (hmt : m ≤ t) (hw : w₁ m = w₂ m) (hu : u₁ m = u₂ m) :
    Adm b a s t (fun x => if x ≤ m then w₁ x else w₂ x) (fun x => if x ≤ m then u₁ x else u₂ x) := by
  have ew1 : ∀ x ∈ Icc s m, (if x ≤ m then w₁ x else w₂ x) = w₁ x := fun x hx => ite_eq_left hx.2
  have eu1 : ∀ x ∈ Icc s m, (if x ≤ m then u₁ x else u₂ x) = u₁ x := fun x hx => ite_eq_left hx.2
  have ew2 : ∀ x ∈ Icc m t, (if x ≤ m then w₁ x else w₂ x) = w₂ x := fun x hx => by
    split_ifs with h
    · rw [le_antisymm h hx.1, hw]
    · rfl
  have eu2 : ∀ x ∈ Icc m t, (if x ≤ m then u₁ x else u₂ x) = u₂ x := fun x hx => by
    split_ifs with h
    · rw [le_antisymm h hx.1, hu]
    · rfl
  have hU : Icc s m ∪ Icc m t = Icc s t := Icc_union_Icc_eq_Icc hsm hmt
  have hor : ∀ x ∈ Icc s t, x ∈ Icc s m ∨ x ∈ Icc m t := fun x hx => by
    rw [← hU] at hx; exact hx
  refine ⟨fun i => ?_, fun x hx i => ?_, fun x hx i => ?_, fun x hx i => ?_⟩
  · rw [← hU]
    exact ((h₁.uc i).congr fun x hx => by simp only [eu1 x hx]).union_of_isClosed
      ((h₂.uc i).congr fun x hx => by simp only [eu2 x hx]) isClosed_Icc isClosed_Icc
  · rcases hor x hx with h | h
    · simp only [eu1 x h]; exact h₁.un x h i
    · simp only [eu2 x h]; exact h₂.un x h i
  · rcases hor x hx with h | h
    · simp only [ew1 x h]; exact h₁.wn x h i
    · simp only [ew2 x h]; exact h₂.wn x h i
  · have d1 : ∀ x ∈ Icc s m, HasDerivWithinAt (fun y => (if y ≤ m then w₁ y else w₂ y) i)
        (Fl b a x (if x ≤ m then w₁ x else w₂ x) i + (if x ≤ m then u₁ x else u₂ x) i)
        (Icc s m) x := fun x hx => by
      rw [ew1 x hx, eu1 x hx]
      exact (h₁.eq x hx i).congr (fun y hy => by simp only [ew1 y hy]) (by simp only [ew1 x hx])
    have d2 : ∀ x ∈ Icc m t, HasDerivWithinAt (fun y => (if y ≤ m then w₁ y else w₂ y) i)
        (Fl b a x (if x ≤ m then w₁ x else w₂ x) i + (if x ≤ m then u₁ x else u₂ x) i)
        (Icc m t) x := fun x hx => by
      rw [ew2 x hx, eu2 x hx]
      exact (h₂.eq x hx i).congr (fun y hy => by simp only [ew2 y hy]) (by simp only [ew2 x hx])
    rcases lt_trichotomy x m with h | h | h
    · exact (d1 x ⟨hx.1, h.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Iio m, isOpen_Iio, h, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩)
    · have h3 := (d1 x ⟨hx.1, h.le⟩).union (d2 x ⟨h.ge, hx.2⟩)
      rwa [hU] at h3
    · exact (d2 x ⟨h.le, hx.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨Ioi m, isOpen_Ioi, h, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩)

lemma switching_comb (r : σ → σ → ℝ) (f g : σ → ℝ) (θ : ℝ) (i : σ) :
    switching r (fun j => f j + θ * (g j - f j)) i
      = switching r f i + θ * (switching r g i - switching r f i) := by
  simp only [switching]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

section
variable (S : Sys T b a)
include S

lemma flow_adm (hs : 0 ≤ s) (hsT : s ≤ T) (ht : t ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Adm b a s t (flow T b a s v) 0 :=
  ⟨fun _ => continuousOn_const, fun _ _ _ => le_rfl,
    fun x hx => flow_nonneg S hs hsT hv x ⟨hx.1, hx.2.trans ht⟩,
    (flow_spec S hs hsT hv).2.mono le_rfl ht⟩

/-- The last step up from the unforced solution L to a larger q. -/
lemma step_up (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {L : ℝ → σ → ℝ} (hL : Forced b a s t L 0)
    (hL0 : ∀ x ∈ Icc s t, ∀ i, 0 ≤ L x i) (q : σ → ℝ) (hq : ∀ i, L t i < q i) :
    ∃ p ∈ Ico s t, ∃ w u, Adm b a p t w u ∧ w p = L p ∧ w t = q ∧ u p = 0 ∧ u t = 0 := by
  obtain ⟨t₀, ht₀, U, hUt, hU, hLU⟩ := exists_bwd S hs hst ht L hL.cont hL0 q hq
  have hbc₀ : ∀ i, ContinuousOn (fun x => b x i) (Icc t₀ t) := fun i =>
    (S.bc i).mono (S.sub (hs.trans ht₀.1) ht)
  obtain ⟨K, hK0, hK⟩ := bdd_on (fun x i => b x i * (U x i - L x i)) (fun i =>
    (hbc₀ i).mul ((hU.cont i).sub ((hL.mono ht₀.1 le_rfl).cont i)))
  obtain ⟨δ, hδ0, hδt, hδK⟩ : ∃ δ, 0 < δ ∧ δ ≤ t - t₀ ∧ K ≤ 1 / δ := by
    refine ⟨min (t - t₀) (1 / K), lt_min (sub_pos.2 ht₀.2) (by positivity), min_le_left _ _, ?_⟩
    rw [le_one_div hK0 (lt_min (sub_pos.2 ht₀.2) (by positivity))]
    exact min_le_right _ _
  obtain ⟨p, hp⟩ : ∃ p, p = t - δ := ⟨_, rfl⟩
  have hpt₀ : t₀ ≤ p := by linarith
  have hpt : p < t := by linarith
  have hsp : s ≤ p := ht₀.1.trans hpt₀
  have hLp := hL.mono hsp le_rfl
  have hUp := hU.mono hpt₀ le_rfl
  have hbc : ∀ i, ContinuousOn (fun x => b x i) (Icc p t) := fun i =>
    (hbc₀ i).mono (Icc_subset_Icc hpt₀ le_rfl)
  set ρ : ℝ → ℝ := fun x => (x - p) / δ with hρ
  have hρd : ∀ x, HasDerivAt ρ (1 / δ) x := fun x => ((hasDerivAt_id x).sub_const p).div_const δ
  have hρc : Continuous ρ := by rw [hρ]; fun_prop
  have hρ01 : ∀ x ∈ Icc p t, 0 ≤ ρ x ∧ ρ x ≤ 1 := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) hδ0.le, (div_le_one hδ0).2 (by linarith [hx.2])⟩
  have hρp : ρ p = 0 := by simp [hρ]
  have hρt : ρ t = 1 := by
    simp only [hρ]; rw [show t - p = δ by linarith]; exact div_self hδ0.ne'
  set θ : ℝ → ℝ := fun x => ρ x * ρ x * (3 - 2 * ρ x) with hθ
  set θ' : ℝ → ℝ := fun x => 6 * (ρ x * (1 - ρ x)) * (1 / δ) with hθ'
  have hθd : ∀ x, HasDerivAt θ (θ' x) x := fun x =>
    (((hρd x).mul (hρd x)).mul (((hρd x).const_mul 2).const_sub 3)).congr_deriv (by
      simp only [hθ', Pi.mul_apply]; ring)
  have hθc : Continuous θ := by rw [hθ]; fun_prop
  have hθ'c : Continuous θ' := by rw [hθ']; fun_prop
  refine ⟨p, ⟨hsp, hpt⟩, fun x i => L x i + θ x * (U x i - L x i),
    fun x i => (U x i - L x i) * (θ' x - b x i * (U x i - L x i) * (θ x * (1 - θ x))),
    ⟨fun i => ?_, fun x hx i => ?_, fun x hx i => ?_, fun x hx i => ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hD := (hUp.cont i).sub (hLp.cont i)
    exact hD.mul (hθ'c.continuousOn.sub (((hbc i).mul hD).mul
      (hθc.continuousOn.mul (continuousOn_const.sub hθc.continuousOn))))
  · have hx₀ : x ∈ Icc t₀ t := ⟨hpt₀.trans hx.1, hx.2⟩
    have hD : 0 < U x i - L x i := sub_pos.2 (hLU x hx₀ i)
    refine mul_nonneg hD.le (sub_nonneg.2 ?_)
    obtain ⟨h0, h1⟩ := hρ01 x hx
    have hm0 : 0 ≤ ρ x * (1 - ρ x) := mul_nonneg h0 (by linarith)
    have hm1 : ρ x * (1 - ρ x) ≤ 1 / 4 := by nlinarith [sq_nonneg (ρ x - 1 / 2)]
    have e : θ x * (1 - θ x) = (ρ x * (1 - ρ x)) *
        ((ρ x * (1 - ρ x)) * (3 + 4 * (ρ x * (1 - ρ x)))) := by
      simp only [hθ]; ring
    have h2 : θ x * (1 - θ x) ≤ ρ x * (1 - ρ x) := by
      rw [e]
      refine mul_le_of_le_one_right hm0 ?_
      nlinarith
    have h3 : 0 ≤ θ x * (1 - θ x) := by rw [e]; positivity
    have h4 := (abs_lt.1 (hK x hx₀ i)).2
    calc b x i * (U x i - L x i) * (θ x * (1 - θ x)) ≤ K * (θ x * (1 - θ x)) :=
          mul_le_mul_of_nonneg_right h4.le h3
      _ ≤ K * (ρ x * (1 - ρ x)) := mul_le_mul_of_nonneg_left h2 hK0.le
      _ ≤ 1 / δ * (ρ x * (1 - ρ x)) := mul_le_mul_of_nonneg_right hδK hm0
      _ ≤ θ' x := by
          have : 0 ≤ 1 / δ * (ρ x * (1 - ρ x)) := mul_nonneg (by positivity) hm0
          simp only [hθ']; linarith
  · have hx₀ : x ∈ Icc t₀ t := ⟨hpt₀.trans hx.1, hx.2⟩
    obtain ⟨h0, h1⟩ := hρ01 x hx
    exact add_nonneg (hL0 x ⟨hsp.trans hx.1, hx.2⟩ i) (mul_nonneg
      (mul_nonneg (mul_nonneg h0 h0) (by linarith)) (sub_pos.2 (hLU x hx₀ i)).le)
  · refine ((hLp x hx i).add ((hθd x).hasDerivWithinAt.mul
      ((hUp x hx i).sub (hLp x hx i)))).congr_deriv ?_
    rw [Fl, Fl, Fl, switching_comb, Pi.zero_apply, Pi.zero_apply]
    simp only [Pi.sub_apply]
    ring
  · funext i; simp only [hθ, hρp]; ring
  · funext i; simp only [hθ, hρt, hUt]; ring
  · funext i; simp only [hθ, hθ', hρp, Pi.zero_apply]; ring
  · funext i; simp only [hθ, hθ', hρt, Pi.zero_apply]; ring

lemma bridge (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) {q : σ → ℝ}
    (hq : q = flow T b a s v t ∨ ∀ i, flow T b a s v t i < q i) :
    ∃ w u, Adm b a s t w u ∧ w s = v ∧ w t = q ∧ u s = 0 ∧ u t = 0 := by
  have hsT : s ≤ T := hst.le.trans ht
  have h0 := (flow_spec S hs hsT hv).1
  rcases hq with hq | hq
  · exact ⟨_, _, flow_adm S hs hsT ht hv, h0, hq.symm, rfl, rfl⟩
  · have hA := flow_adm S hs hsT ht hv
    obtain ⟨p, hp, w, u, hw, hwp, hwt, hup, hut⟩ := step_up S hs hst ht hA.eq hA.wn q hq
    refine ⟨_, _, (flow_adm S hs hsT (hp.2.le.trans ht) hv).glue hw hp.1 hp.2.le hwp.symm hup.symm,
      ?_, ?_, ?_, ?_⟩
    · simp only [ite_eq_left hp.1, h0]
    · simp only [ite_eq_right (not_le.2 hp.2), hwt]
    · simp only [ite_eq_left hp.1, Pi.zero_apply]
    · simp only [ite_eq_right (not_le.2 hp.2), hut]

lemma necessity (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T) {w u : ℝ → σ → ℝ}
    (h : Adm b a s t w u) :
    w t = flow T b a s (w s) t ∨ ∀ i, flow T b a s (w s) t i < w t i := by
  have hsT : s ≤ T := hst.le.trans ht
  have hv := h.wn s ⟨le_rfl, hst.le⟩
  obtain ⟨h1, h2⟩ := flow_spec S hs hsT hv
  by_cases hu : ∃ r ∈ Icc s t, ∃ k, 0 < u r k
  · obtain ⟨r, hr, k, hk⟩ := hu
    exact Or.inr (cmp_forced S hs ht hst h.eq (h2.mono le_rfl ht) h.un (fun i => by rw [h1]) k
      ((h.uc k).sub continuousOn_const) hr hk)
  · push Not at hu
    refine Or.inl (flow_uniq S hs hsT ht hv (fun x hx i => ?_) rfl t ⟨hst.le, le_rfl⟩)
    exact (h.eq x hx i).congr_deriv (by
      rw [le_antisymm (hu x hx i) (h.un x hx i), Pi.zero_apply, Pi.zero_apply])

/-! ## Part 6: several ages -/

lemma several_exists (x : ℕ → ℝ) (hx0 : x 0 = 0) (v : ℕ → σ → ℝ) (hv0 : v 0 = 0) (k : ℕ)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k ≤ T)
    (hv : ∀ j < k, v (j + 1) = flow T b a (x j) (v j) (x (j + 1)) ∨
      ∀ i, flow T b a (x j) (v j) (x (j + 1)) i < v (j + 1) i) :
    0 ≤ x k ∧ (∀ i, 0 ≤ v k i) ∧ ∃ w u, Adm b a 0 (x k) w u ∧ u (x k) = 0 ∧
      ∀ j ≤ k, x j ≤ x k ∧ w (x j) = v j := by
  induction k with
  | zero =>
    refine ⟨hx0.ge, fun i => by rw [hv0]; exact le_rfl, 0, 0, ⟨fun _ => continuousOn_const,
      fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, forced_const_zero⟩, rfl, fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨le_rfl, hv0.symm⟩
  | succ k ih =>
    have hlt := hx k (Nat.lt_succ_self k)
    obtain ⟨hk0, hvk, w, u, hA, huk, hw⟩ := ih (fun j hj => hx j (by omega)) (hlt.le.trans hxT)
      (fun j hj => hv j (by omega))
    have hq := hv k (Nat.lt_succ_self k)
    obtain ⟨w', u', hA', hw1, hw2, hu1, hu2⟩ := bridge S hk0 hlt hxT hvk hq
    have hfn := flow_nonneg S hk0 (hlt.le.trans hxT) hvk (x (k + 1)) ⟨hlt.le, hxT⟩
    refine ⟨hk0.trans hlt.le, fun i => ?_, _, _, hA.glue hA' hk0 hlt.le
      ((hw k le_rfl).2.trans hw1.symm) (huk.trans hu1.symm), ?_, fun j hj => ?_⟩
    · rcases hq with hq | hq
      · rw [hq]; exact hfn i
      · exact (hfn i).trans (hq i).le
    · simp only [ite_eq_right (not_le.2 hlt), hu2]
    · rcases Nat.lt_or_ge k j with h | h
      · obtain rfl : j = k + 1 := by omega
        exact ⟨le_rfl, by simp only [ite_eq_right (not_le.2 hlt), hw2]⟩
      · exact ⟨(hw j h).1.trans hlt.le, by simp only [ite_eq_left (hw j h).1, (hw j h).2]⟩

lemma several_abs (o : σ) (c₀ : ℝ) (k : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T) (v : ℕ → σ → ℝ) (hv0 : v 0 = 0) :
    (∃ w u, Adm b a 0 T w u ∧ w 0 = 0 ∧ w T o = c₀ ∧ ∀ j ≤ k, w (x j) = v j) ↔
    (∀ j < k, v (j + 1) = flow T b a (x j) (v j) (x (j + 1)) ∨
      ∀ i, flow T b a (x j) (v j) (x (j + 1)) i < v (j + 1) i) ∧
      flow T b a (x k) (v k) T o ≤ c₀ := by
  constructor
  · rintro ⟨w, u, hA, hw0, hwT, hw⟩
    have h0 : ∀ j ≤ k, 0 ≤ x j := by
      intro j
      induction j with
      | zero => exact fun _ => hx0.ge
      | succ j ih => exact fun hj => (ih (by omega)).trans (hx j (by omega)).le
    have h1 : ∀ n, ∀ j ≤ k, k = j + n → x j ≤ x k := by
      intro n
      induction n with
      | zero => intro j _ h; rw [h]; exact le_rfl
      | succ n ih => exact fun j _ h => (hx j (by omega)).le.trans (ih (j + 1) (by omega) (by omega))
    have hmono : ∀ {p q : ℝ}, 0 ≤ p → q ≤ T → Adm b a p q w u := fun {p q} hp hq =>
      ⟨fun i => (hA.uc i).mono (Icc_subset_Icc hp hq), fun y hy => hA.un y (S.sub hp hq hy),
        fun y hy => hA.wn y (S.sub hp hq hy), hA.eq.mono hp hq⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · have := necessity S (h0 j hj.le) (hx j hj) ((h1 (k - (j + 1)) (j + 1) hj (by omega)).trans
        hxT.le) (hmono (h0 j hj.le) ((h1 (k - (j + 1)) (j + 1) hj (by omega)).trans hxT.le))
      rwa [hw j hj.le, hw (j + 1) hj] at this
    · have := necessity S (h0 k le_rfl) hxT le_rfl (hmono (h0 k le_rfl) le_rfl)
      rw [hw k le_rfl] at this
      rw [← hwT]
      rcases this with h | h
      · rw [h]
      · exact (h o).le
  · rintro ⟨hv, hc⟩
    obtain ⟨hk0, hvk, w, u, hA, huk, hw⟩ := several_exists S x hx0 v hv0 k hx hxT.le hv
    obtain ⟨q, hq, hqo⟩ : ∃ q, (q = flow T b a (x k) (v k) T ∨
        ∀ i, flow T b a (x k) (v k) T i < q i) ∧ q o = c₀ := by
      rcases hc.eq_or_lt with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨fun i => flow T b a (x k) (v k) T i + (c₀ - flow T b a (x k) (v k) T o),
          Or.inr fun i => by linarith, by ring⟩
    obtain ⟨w', u', hA', hw1, hw2, hu1, hu2⟩ := bridge S hk0 hxT le_rfl hvk hq
    refine ⟨_, _, hA.glue hA' hk0 hxT.le ((hw k le_rfl).2.trans hw1.symm) (huk.trans hu1.symm),
      ?_, ?_, fun j hj => ?_⟩
    · have h1 := (hw 0 (Nat.zero_le k)).2
      rw [hx0, hv0] at h1
      simp only [ite_eq_left hk0, h1]
    · simp only [ite_eq_right (not_le.2 hxT), hw2, hqo]
    · simp only [ite_eq_left (hw j hj).1, (hw j hj).2]

end

/-! ## Part 7: back to the model -/

lemma sys_seen (hT : 0 < T) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) : Sys T (seenSplit M E) (seenSwitch M E) :=
  ⟨hT, seenSplit_cont hM hE, seenSplit_pos hT.le hM hE, seenSwitch_cont hT.le hM hE,
    seenSwitch_nonneg hT.le hM hE, seen_connected hT.le hM hE⟩

lemma carry_eq (M : Model σ) (E : ℝ → σ → ℝ) (s : ℝ) (v : σ → ℝ) :
    carry T M E s v = flow T (seenSplit M E) (seenSwitch M E) s v := rfl

lemma fl_cont (S : Sys T b a) {w : ℝ → σ → ℝ} (hw : ∀ i, ContinuousOn (fun x => w x i) (Icc 0 T))
    (i : σ) : ContinuousOn (fun x => Fl b a x (w x) i) (Icc 0 T) :=
  (switching_cont S.ac hw i).sub (((S.bc i).mul (hw i)).mul (continuousOn_const.add (hw i)))

lemma adm_C1 (S : Sys T b a) {w u : ℝ → σ → ℝ} (h : Adm b a 0 T w u) :
    (∀ i, ContDiffOn ℝ 1 (fun x => w x i) (Icc 0 T)) ∧ ∀ x ∈ Icc 0 T, ∀ i, 0 ≤ w x i ∧
      switching (a x) (w x) i - b x i * w x i * (1 + w x i)
        ≤ derivWithin (fun y => w y i) (Icc 0 T) x := by
  have hu := uniqueDiffOn_Icc S.hT
  refine ⟨fun i => ?_, fun x hx i => ⟨h.wn x hx i, ?_⟩⟩
  · rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨fun x hx => (h.eq x hx i).differentiableWithinAt,
      ((fl_cont S h.eq.cont i).add (h.uc i)).congr fun x hx => (h.eq x hx i).derivWithin (hu x hx)⟩
  · rw [(h.eq x hx i).derivWithin (hu x hx), Fl]
    linarith [h.un x hx i]

lemma hist_iff (hT : 0 < T) (o : σ) {M : Model σ} (hM : Valid T M) {E : ℝ → σ → ℝ}
    (hE : IsExtinction T M E) (w : ℝ → σ → ℝ) :
    (∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      ∀ x ∈ Icc 0 T, ∀ i, lossOdds E' x i = w x i) ↔
    ∃ u, Adm (seenSplit M E) (seenSwitch M E) 0 T w u ∧ w 0 = 0 ∧ w T o = lossOdds E T o := by
  have S := sys_seen hT hM hE
  have hu := uniqueDiffOn_Icc hT
  rw [all_histories hT o M hM E hE w]
  constructor
  · rintro ⟨h1, h0, hTo, h⟩
    refine ⟨fun x i => derivWithin (fun y => w y i) (Icc 0 T) x
      - Fl (seenSplit M E) (seenSwitch M E) x (w x) i, ⟨fun i => ?_, fun x hx i => ?_,
      fun x hx i => (h x hx i).1, fun x hx i => ?_⟩, funext h0, hTo⟩
    · exact ((h1 i).continuousOn_derivWithin hu le_rfl).sub
        (fl_cont S (fun i => (h1 i).continuousOn) i)
    · exact sub_nonneg.2 (h x hx i).2
    · exact (((h1 i).differentiableOn one_ne_zero x hx).hasDerivWithinAt).congr_deriv (by ring)
  · rintro ⟨u, h, h0, hTo⟩
    obtain ⟨h1, h2⟩ := adm_C1 S h
    exact ⟨h1, fun i => congrFun h0 i, hTo, h2⟩

/-! ## Part 8: bounds that do not depend on the start -/

lemma ages (x : ℕ → ℝ) (k : ℕ) (hx0 : x 0 = 0) (hx : ∀ j < k, x j < x (j + 1)) :
    ∀ j ≤ k, 0 ≤ x j ∧ x j ≤ x k := by
  have hj0 : ∀ j ≤ k, 0 ≤ x j := by
    intro j
    induction j with
    | zero => exact fun _ => hx0.ge
    | succ j ih => exact fun hj => (ih (by omega)).trans (hx j (by omega)).le
  have hjk : ∀ n, ∀ j ≤ k, k = j + n → x j ≤ x k := by
    intro n
    induction n with
    | zero => intro j _ h; rw [h]; exact le_rfl
    | succ n ih => exact fun j _ h => (hx j (by omega)).le.trans (ih (j + 1) (by omega) (by omega))
  exact fun j hj => ⟨hj0 j hj, hjk (k - j) j hj (by omega)⟩

/-- Solutions that are the same in all states. -/
lemma const_sol {B β : ℝ → ℝ} {K : ℝ} (hB : ∀ x ∈ Icc s t, HasDerivWithinAt B (β x) (Icc s t) x)
    (hK : ∀ x ∈ Icc s t, 1 < K * Real.exp (B x)) :
    Forced b a s t (fun x _ => 1 / (K * Real.exp (B x) - 1)) (fun x i => (b x i - β x) *
      (1 / (K * Real.exp (B x) - 1)) * (1 + 1 / (K * Real.exp (B x) - 1))) := by
  intro x hx i
  have h0 : K * Real.exp (B x) - 1 ≠ 0 := (sub_pos.2 (hK x hx)).ne'
  refine ((hasDerivWithinAt_const x (Icc s t) (1 : ℝ)).div
    ((((hB x hx).exp).const_mul K).sub_const 1) h0).congr_deriv ?_
  have h1 : switching (a x) (fun _ => 1 / (K * Real.exp (B x) - 1)) i = 0 := by simp [switching]
  rw [Fl, h1]
  field_simp
  ring

section
variable (S : Sys T b a)
include S

lemma exists_beta (o : σ) : ∃ β, 0 < β ∧ ∀ x ∈ Icc 0 T, ∀ i, β ≤ b x i := by
  have : Nonempty σ := ⟨o⟩
  choose m hm hmin using fun i => isCompact_Icc.exists_isMinOn ⟨0, le_rfl, S.hT.le⟩ (S.bc i)
  obtain ⟨k, hk⟩ := Finite.exists_min (fun i => b (m i) i)
  exact ⟨b (m k) k, S.bp _ (hm k) k, fun x hx i => (hk i).trans (hmin i hx)⟩

lemma exists_K : ∃ K, 0 < K ∧ ∀ x ∈ Icc 0 T, ∀ i,
    b x i + ∑ j ∈ Finset.univ.erase i, a x i j ≤ K := by
  obtain ⟨K, h0, h⟩ := bdd_on (fun x i => b x i + ∑ j ∈ Finset.univ.erase i, a x i j)
    (fun i => (S.bc i).add (continuousOn_finsetSum _ fun j hj =>
      S.ac i j (Finset.ne_of_mem_erase hj).symm))
  exact ⟨K, h0, fun x hx i => (abs_lt.1 (h x hx i)).2.le⟩

lemma flow_bound {β : ℝ} (hβ : 0 < β) (hb : ∀ x ∈ Icc 0 T, ∀ i, β ≤ b x i) (hs : 0 ≤ s)
    (hsT : s ≤ T) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) {x : ℝ} (hx : x ∈ Ioc s T) (i : σ) :
    flow T b a s v x i ≤ 1 / (Real.exp (β * (x - s)) - 1) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 < R ∧ ∀ i, v i ≤ R := by
    refine ⟨∑ i, v i + 1, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hv i) one_pos,
      fun i => ?_⟩
    have := Finset.single_le_sum (f := v) (fun i _ => hv i) (Finset.mem_univ i)
    linarith
  have hR' : 0 < 1 / R := by positivity
  have hd : ∀ y ∈ Icc s T, HasDerivWithinAt (fun y => β * (y - s)) β (Icc s T) y := fun y _ => by
    simpa using (((hasDerivAt_id y).sub_const s).const_mul β).hasDerivWithinAt
  have he : ∀ y ∈ Icc s T, 1 ≤ Real.exp (β * (y - s)) := fun y hy =>
    Real.one_le_exp (mul_nonneg hβ.le (by linarith [hy.1]))
  have hK : ∀ y ∈ Icc s T, 1 < (1 + 1 / R) * Real.exp (β * (y - s)) := fun y hy => by
    nlinarith [he y hy]
  obtain ⟨h1, h2⟩ := flow_spec S hs hsT hv
  have h3 := cmp S hs le_rfl (const_sol (b := b) (a := a) (β := fun _ => β) hd hK) h2
    (fun y hy i => by
      have hy0 : 0 < 1 / ((1 + 1 / R) * Real.exp (β * (y - s)) - 1) :=
        one_div_pos.2 (sub_pos.2 (hK y hy))
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hb y (S.sub hs le_rfl hy) i)) hy0.le)
        (by linarith))
    (fun i => by
      rw [h1]
      refine (hR i).trans (le_of_eq ?_)
      simp) x ⟨hx.1.le, hx.2⟩ i
  refine h3.trans ?_
  have h4 : 1 < Real.exp (β * (x - s)) := Real.one_lt_exp_iff.2 (mul_pos hβ (sub_pos.2 hx.1))
  refine one_div_le_one_div_of_le (sub_pos.2 h4) ?_
  nlinarith

lemma flow_stay (hs : 0 ≤ s) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) {r : ℝ} (hsr : s ≤ r) (hr : r ≤ T)
    (k : σ) (hk : 0 < flow T b a s v r k) : ∀ x ∈ Icc r T, 0 < flow T b a s v x k := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · rwa [← h]
  · rw [flow_semi S hs hsr hr hv x hx]
    exact flow_pos S (hs.trans hsr) hr (flow_nonneg S hs (hsr.trans hr) hv r ⟨hsr, hr⟩) k hk x
      ⟨h, hx.2⟩ k

lemma fl_ge {K : ℝ} (hK : ∀ x ∈ Icc 0 T, ∀ i, b x i + ∑ j ∈ Finset.univ.erase i, a x i j ≤ K)
    {x : ℝ} (hx : x ∈ Icc 0 T) {z : σ → ℝ} (hz : ∀ i, 0 ≤ z i) (i : σ) :
    -(K * z i * (1 + z i)) ≤ Fl b a x z i ∧
      ∀ k, i ≠ k → a x i k * z k - K * z i * (1 + z i) ≤ Fl b a x z i := by
  have hA : 0 ≤ ∑ j ∈ Finset.univ.erase i, a x i j := Finset.sum_nonneg fun j hj =>
    S.an x hx i j (Finset.ne_of_mem_erase hj).symm
  have e : switching (a x) z i = ∑ j ∈ Finset.univ.erase i, a x i j * z j
      - (∑ j ∈ Finset.univ.erase i, a x i j) * z i := by
    rw [switching, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hn : ∀ j ∈ Finset.univ.erase i, 0 ≤ a x i j * z j := fun j hj =>
    mul_nonneg (S.an x hx i j (Finset.ne_of_mem_erase hj).symm) (hz j)
  have h1 := mul_nonneg (sub_nonneg.2 (hK x hx i)) (mul_nonneg (hz i) (by linarith [hz i] :
    0 ≤ 1 + z i))
  have h2 := mul_nonneg hA (mul_nonneg (hz i) (hz i))
  have h3 := Finset.sum_nonneg hn
  rw [Fl, e]
  refine ⟨by nlinarith, fun k hk => ?_⟩
  have h4 := Finset.single_le_sum hn (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ k⟩)
  nlinarith

/-- One coordinate cannot fall fast: from a high value it stays above M for a while. -/
lemma slow_fall (M : ℝ) (hM : 0 < M) : ∃ A, 0 < A ∧ ∃ η, 0 < η ∧ ∀ (s : ℝ) (v : σ → ℝ), 0 ≤ s →
    (∀ i, 0 ≤ v i) → ∀ r r' : ℝ, s ≤ r → r ≤ r' → r' ≤ T → r' ≤ r + η → ∀ i,
      A ≤ flow T b a s v r i → M ≤ flow T b a s v r' i := by
  obtain ⟨K, hK0, hK⟩ := exists_K S
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (2 * (1 + M)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ * (2 * (1 + M)) = 1 := by rw [hκ]; field_simp
  refine ⟨1 / κ, by positivity, κ / K, by positivity, ?_⟩
  intro s v hs hv r r' hsr hrr hrT hη i hA
  have hsT : s ≤ T := hsr.trans (hrr.trans hrT)
  have hn := flow_nonneg S hs hsT hv
  have h2 := (flow_spec S hs hsT hv).2
  generalize flow T b a s v = z at hA hn h2 ⊢
  have hexp : ∀ x, HasDerivAt (fun y => Real.exp (K * y)) (Real.exp (K * x) * K) x :=
    fun x => by simpa using ((hasDerivAt_id x).const_mul K).exp
  have hp : ∀ x ∈ Icc s T, 0 < 1 + z x i := fun x hx => by linarith [hn x hx i]
  have h3 := mono_of_hd hsr hrr hrT (fun x hx => (hexp x).hasDerivWithinAt.mul
    ((h2 x hx i).div ((h2 x hx i).const_add 1) (hp x hx).ne')) (fun x hx => by
      have hx' : x ∈ Icc s T := ⟨hsr.trans hx.1.le, hx.2.le.trans hrT⟩
      have h4 := (fl_ge S hK (S.sub hs le_rfl hx') (hn x hx') i).1
      have h5 := hp x hx'
      have e : Real.exp (K * x) * K * (z x i / (1 + z x i)) + Real.exp (K * x) *
          (((Fl b a x (z x) i + (0 : ℝ → σ → ℝ) x i) * (1 + z x i)
            - z x i * (Fl b a x (z x) i + (0 : ℝ → σ → ℝ) x i)) / (1 + z x i) ^ 2)
          = Real.exp (K * x) * (K * z x i * (1 + z x i) + Fl b a x (z x) i) / (1 + z x i) ^ 2 := by
        rw [Pi.zero_apply, Pi.zero_apply]
        field_simp
        ring
      refine le_of_le_of_eq ?_ e.symm
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by positivity))
  have hr0 := hp r ⟨hsr, hrr.trans hrT⟩
  have hr1 := hp r' ⟨hsr.trans hrr, hrT⟩
  have h3' : Real.exp (K * r) * (z r i / (1 + z r i))
      ≤ Real.exp (K * r') * (z r' i / (1 + z r' i)) := h3
  have h6 : 1 - κ ≤ z r i / (1 + z r i) := by
    rw [le_div_iff₀ hr0]
    have : 1 ≤ κ * z r i := by
      have := mul_le_mul_of_nonneg_left hA hκ0.le
      rwa [mul_one_div_cancel hκ0.ne'] at this
    nlinarith
  have h7 : 1 - κ ≤ Real.exp (K * r - K * r') := by
    have h8 := Real.add_one_le_exp (K * r - K * r')
    have h9 : K * (r' - r) ≤ κ := by
      have := mul_le_mul_of_nonneg_left (by linarith : r' - r ≤ κ / K) hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  have hκ2 : κ ≤ 1 / 2 := by nlinarith
  have h10 : (1 - κ) * (1 - κ) ≤ z r' i / (1 + z r' i) := by
    have h11 : Real.exp (K * r - K * r') * (z r i / (1 + z r i)) ≤ z r' i / (1 + z r' i) := by
      rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
      linarith
    exact (mul_le_mul h7 h6 (by linarith) (Real.exp_pos _).le).trans h11
  rw [le_div_iff₀ hr1] at h10
  have h12 : (1 - 2 * κ) * (1 + z r' i) ≤ z r' i := by nlinarith [mul_pos hκ0 hκ0]
  have h13 : 1 ≤ κ * 2 * (1 + z r' i) := by linarith
  have h14 : κ * (2 * (1 + M)) ≤ κ * (2 * (1 + z r' i)) := by rw [hκ1]; linarith
  have h15 := le_of_mul_le_mul_left h14 hκ0
  linarith

/-- With one overloaded state j every state gets a high value soon. -/
lemma overload {x : ℝ} (hx : 0 ≤ x) (j i : σ) : ∀ A, 0 < A → ∀ η, 0 < η → x + η ≤ T →
    ∃ L₀, ∀ L, L₀ ≤ L → 0 ≤ L → ∃ r ∈ Icc x (x + η), A ≤ flow T b a x (Pi.single j L) r i := by
  induction S.conn i j using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro A hA η hη hT
    refine ⟨A, fun L hL hL0 => ⟨x, ⟨le_rfl, by linarith⟩, ?_⟩⟩
    rw [(flow_spec S hx (by linarith) (fun i => by
      rw [Pi.single_apply]; split_ifs <;> simp [hL0])).1]
    simpa using hL
  | @head i k hik _ ih =>
    intro A hA η hη hT
    obtain ⟨β, hβ, hb⟩ := exists_beta S j
    obtain ⟨K, hK0, hK⟩ := exists_K S
    obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, S.hT.le⟩ (S.ac i k hik.1)
    have hα : 0 < a m i k := hik.2 m hm
    have hαle : ∀ y ∈ Icc 0 T, a m i k ≤ a y i k := fun y hy => hmin hy
    generalize a m i k = α at hα hαle
    have he0 : 0 < Real.exp (β * η) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (mul_pos hβ hη))
    set C := α + K * A * (1 + A) with hC
    have hC0 : 0 < C := by positivity
    set l := (A + C * η) * K / α - Real.log (Real.exp (β * η) - 1) with hl
    obtain ⟨L₀, hL₀⟩ := ih (Real.exp l) (Real.exp_pos _) η hη hT
    refine ⟨L₀, fun L hL hL0 => ?_⟩
    obtain ⟨r, hr, hrk⟩ := hL₀ L hL hL0
    by_contra hcon
    push Not at hcon
    have hv : ∀ i, 0 ≤ (Pi.single j L : σ → ℝ) i := fun i => by
      rw [Pi.single_apply]; split_ifs <;> simp [hL0]
    have hxT : x ≤ T := by linarith
    have hn := flow_nonneg S hx hxT hv
    have h2 := (flow_spec S hx hxT hv).2
    have hpos := flow_stay S hx hv hr.1 (hr.2.trans hT) k ((Real.exp_pos _).trans_le hrk)
    have hend := flow_bound S hβ hb hx hxT hv (x := x + η) ⟨by linarith, hT⟩ k
    rw [add_sub_cancel_left] at hend
    generalize flow T b a x (Pi.single j L) = z at hrk hcon hn h2 hpos hend
    have h2' := h2.mono hr.1 hT
    have hsub : ∀ y ∈ Icc r (x + η), y ∈ Icc r T := fun y hy => ⟨hy.1, hy.2.trans hT⟩
    have key := mono_of_hd (f := fun y => z y i + α / K * Real.log (z y k) + C * y) le_rfl hr.2
      le_rfl (fun y hy => ((h2' y hy i).add (((h2' y hy k).log (hpos y (hsub y hy)).ne').const_mul
        (α / K))).add (((hasDerivAt_id y).const_mul C).hasDerivWithinAt)) (fun y hy => by
      have hy1 : y ∈ Icc r (x + η) := Ioo_subset_Icc_self hy
      have hyx : y ∈ Icc x T := ⟨hr.1.trans hy.1.le, hy.2.le.trans hT⟩
      have hy0 : y ∈ Icc 0 T := S.sub hx le_rfl hyx
      have hzk := hpos y (hsub y hy1)
      have hzi := hcon y ⟨hyx.1, hy.2.le⟩
      have hzi0 := hn y hyx i
      have k1 := (fl_ge S hK hy0 (hn y hyx) i).2 k hik.1
      have k2 := (fl_ge S hK hy0 (hn y hyx) k).1
      have k3 := mul_le_mul_of_nonneg_right (hαle y hy0) hzk.le
      have k4 : K * z y i * (1 + z y i) ≤ K * A * (1 + A) := by
        have : z y i * (1 + z y i) ≤ A * (1 + A) :=
          mul_le_mul hzi.le (by linarith) (by linarith) hA.le
        nlinarith
      have k5 : -(K * (1 + z y k)) ≤ Fl b a y (z y) k / z y k := by
        rw [le_div_iff₀ hzk]; linarith
      have k6 := mul_le_mul_of_nonneg_left k5 (div_pos hα hK0).le
      have k7 : α / K * -(K * (1 + z y k)) = -(α * (1 + z y k)) := by field_simp
      rw [k7] at k6
      rw [Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero, mul_one, hC]
      linarith)
    have hAend := hcon (x + η) ⟨by linarith, le_rfl⟩
    have hz0 := hn r ⟨hr.1, hr.2.trans hT⟩ i
    have l1 : l ≤ Real.log (z r k) := by
      have := Real.log_le_log (Real.exp_pos _) hrk
      rwa [Real.log_exp] at this
    have l2 : Real.log (z (x + η) k) ≤ - Real.log (Real.exp (β * η) - 1) := by
      have := Real.log_le_log (hpos (x + η) ⟨hr.2, hT⟩) hend
      rwa [one_div, Real.log_inv] at this
    have l3 : (A + C * η) * K / α ≤ Real.log (z r k) - Real.log (z (x + η) k) := by
      rw [hl] at l1; linarith
    have l4 := mul_le_mul_of_nonneg_left l3 (div_pos hα hK0).le
    have l5 : α / K * ((A + C * η) * K / α) = A + C * η := by field_simp
    have l6 : C * (x + η) - C * r ≤ C * η := by
      have := mul_nonneg hC0.le (sub_nonneg.2 hr.1)
      linarith
    rw [l5] at l4
    linarith

/-! ## Part 9: the cutoff -/

lemma const_le_single {x : ℝ} (hx : x ∈ Ioo 0 T) (o j : σ) (M : ℝ) (hM : 0 < M) :
    ∃ L₀, 0 ≤ L₀ ∧ ∀ L, L₀ ≤ L →
      flow T b a x (fun _ => M) T o ≤ flow T b a x (Pi.single j L) T o := by
  obtain ⟨A, hA, η₁, hη₁, hfall⟩ := slow_fall S M hM
  obtain ⟨η, hη, hη1, hηT⟩ : ∃ η, 0 < η ∧ η ≤ η₁ ∧ x + η ≤ T :=
    ⟨min η₁ (T - x), lt_min hη₁ (sub_pos.2 hx.2), min_le_left _ _,
      by linarith [min_le_right η₁ (T - x)]⟩
  choose L₀ hL₀ using fun i => overload S hx.1.le j i A hA η hη hηT
  refine ⟨∑ i, |L₀ i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := (Finset.sum_nonneg fun i _ => abs_nonneg _).trans hL
  have hv : ∀ i, 0 ≤ (Pi.single j L : σ → ℝ) i := fun i => by
    rw [Pi.single_apply]; split_ifs <;> simp [hL0]
  have hr : x + η ∈ Icc x T := ⟨by linarith, hηT⟩
  have hTr : T ∈ Icc (x + η) T := ⟨hηT, le_rfl⟩
  have h1 : ∀ i, M ≤ flow T b a x (Pi.single j L) (x + η) i := fun i => by
    have hi : L₀ i ≤ L := (le_abs_self _).trans ((Finset.single_le_sum
      (f := fun i => |L₀ i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans hL)
    obtain ⟨r, hr, hrA⟩ := hL₀ i L hi hL0
    exact hfall x _ hx.1.le hv r (x + η) hr.1 hr.2 hηT (by linarith [hr.1]) i hrA
  have h2 := flow_max S hx.1.le hx.2.le (v := fun _ => M) (fun _ => hM.le) hM.le
    (fun _ => le_rfl) (x + η) hr
  rw [flow_semi S hx.1.le hr.1 hηT (v := fun _ => M) (fun _ => hM.le) T hTr,
    flow_semi S hx.1.le hr.1 hηT hv T hTr]
  exact flow_mono S (hx.1.le.trans hr.1) hηT
    (flow_nonneg S hx.1.le hx.2.le (v := fun _ => M) (fun _ => hM.le) _ hr)
    (fun i => (h2 i).trans (h1 i)) T hTr o

lemma cut_bdd {x : ℝ} (hx : x ∈ Ioo 0 T) (o : σ) :
    BddAbove (range fun n : ℕ => flow T b a x (fun _ => (n : ℝ)) T o) := by
  obtain ⟨β, hβ, hb⟩ := exists_beta S o
  refine ⟨1 / (Real.exp (β * (T - x)) - 1), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact flow_bound S hβ hb hx.1.le hx.2.le (fun _ => Nat.cast_nonneg n) ⟨hx.2, le_rfl⟩ o

lemma le_cut {x : ℝ} (hx : x ∈ Ioo 0 T) (o : σ) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) :
    flow T b a x v T o ≤ ⨆ n : ℕ, flow T b a x (fun _ => (n : ℝ)) T o := by
  obtain ⟨n, hn⟩ := exists_nat_ge (∑ i, v i)
  refine le_trans ?_ (le_ciSup (cut_bdd S hx o) n)
  exact flow_mono S hx.1.le hx.2.le hv (fun i => (Finset.single_le_sum (fun i _ => hv i)
    (Finset.mem_univ i)).trans hn) T ⟨hx.2.le, le_rfl⟩ o

lemma cut_tendsto {x : ℝ} (hx : x ∈ Ioo 0 T) (o : σ) :
    Tendsto (fun L : ℝ => flow T b a x (fun _ => L) T o) atTop
      (𝓝 (⨆ n : ℕ, flow T b a x (fun _ => (n : ℝ)) T o)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hc
    filter_upwards [eventually_ge_atTop (n : ℝ)] with L hL
    exact hn.trans_le (flow_mono S hx.1.le hx.2.le (fun _ => Nat.cast_nonneg n) (fun _ => hL) T
      ⟨hx.2.le, le_rfl⟩ o)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact (le_cut S hx o (fun _ => hL)).trans_lt hc

lemma cut_single {x : ℝ} (hx : x ∈ Ioo 0 T) (o j : σ) :
    Tendsto (fun L : ℝ => flow T b a x (Pi.single j L) T o) atTop
      (𝓝 (⨆ n : ℕ, flow T b a x (fun _ => (n : ℝ)) T o)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hc
    obtain ⟨L₀, -, hL₀⟩ := const_le_single S hx o j (n + 1) (by positivity)
    filter_upwards [eventually_ge_atTop L₀] with L hL
    exact (hn.trans_le (flow_mono S hx.1.le hx.2.le (fun _ => Nat.cast_nonneg n)
      (fun _ => by linarith) T ⟨hx.2.le, le_rfl⟩ o)).trans_le (hL₀ L hL)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact (le_cut S hx o (fun i => by
      rw [Pi.single_apply]; split_ifs <;> simp [hL])).trans_lt hc

lemma cut_pos {x : ℝ} (hx : x ∈ Ioo 0 T) (o : σ) :
    0 < ⨆ n : ℕ, flow T b a x (fun _ => (n : ℝ)) T o :=
  (flow_pos S hx.1.le hx.2.le (v := fun _ => 1) (fun _ => zero_le_one) o one_pos T
    ⟨hx.2, le_rfl⟩ o).trans_le (le_cut S hx o fun _ => zero_le_one)

/-! ## Part 10: one state at a time, and mixtures -/

lemma single_nonneg' {r : ℝ} (hr : 0 ≤ r) (i j : σ) : 0 ≤ (Pi.single i r : σ → ℝ) j := by
  rw [Pi.single_apply]; split_ifs <;> simp [hr]

lemma single_strict {x : ℝ} (hx : x ∈ Ioo 0 T) (o i : σ) {r r' : ℝ} (hr : 0 ≤ r) (h : r < r') :
    flow T b a x (Pi.single i r) T o < flow T b a x (Pi.single i r') T o := by
  refine flow_lt S hx.1.le hx.2.le (single_nonneg' S hr i) (fun j => ?_) i (by simpa using h) T
    ⟨hx.2, le_rfl⟩ o
  rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp [h.le]

lemma exists_cap {x : ℝ} (hx : x ∈ Ioo 0 T) (o i : σ) {c₀ : ℝ} (h0 : 0 < c₀)
    (hc : c₀ < ⨆ n : ℕ, flow T b a x (fun _ => (n : ℝ)) T o) :
    ∃ R, 0 < R ∧ ∀ r, 0 ≤ r → (flow T b a x (Pi.single i r) T o = c₀ ↔ r = R) := by
  have hTT : T ∈ Icc x T := ⟨hx.2.le, le_rfl⟩
  obtain ⟨L, hL, hL0⟩ := (((cut_single S hx o i).eventually_const_lt hc).and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hadd : ∀ r r' : ℝ, 0 ≤ r → 0 ≤ r' → flow T b a x (Pi.single i r) T o
      ≤ flow T b a x (Pi.single i r') T o + |r - r'| := fun r r' hr hr' =>
    flow_add S hx.1.le hx.2.le (single_nonneg' S hr i) (single_nonneg' S hr' i) (abs_nonneg _)
      (fun j => by
        rw [Pi.single_apply, Pi.single_apply]
        split_ifs
        · linarith [le_abs_self (r - r')]
        · simp) T hTT o
  have hcont : ContinuousOn (fun r => flow T b a x (Pi.single i r) T o) (Icc 0 L) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun r hr r' hr' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    have h1 := hadd r r' hr.1 hr'.1
    have h2 := hadd r' r hr'.1 hr.1
    rw [abs_sub_comm] at h2
    constructor <;> linarith
  have hz : flow T b a x (Pi.single i 0) T o = 0 := by
    rw [Pi.single_zero, flow_zero S hx.1.le hx.2.le T hTT]; rfl
  obtain ⟨R, hR, hRc⟩ := intermediate_value_Icc hL0 hcont
    (⟨by simp only [hz]; exact h0.le, hL.le⟩ : c₀ ∈ Icc _ _)
  simp only at hRc
  refine ⟨R, lt_of_le_of_ne hR.1 ?_, fun r hr => ⟨fun h => ?_, fun h => by rw [h, hRc]⟩⟩
  · rintro rfl
    rw [hz] at hRc; linarith
  · rcases lt_trichotomy r R with h' | h' | h'
    · linarith [single_strict S hx o i hr h']
    · exact h'
    · linarith [single_strict S hx o i hR.1 h']

/-- Mixtures of the one-state solutions stay below the solution from the mixed start. -/
lemma mixture {x : ℝ} (hx : x ∈ Ioo 0 T) (o : σ) {c₀ : ℝ} {R : σ → ℝ} (hR : ∀ i, 0 < R i)
    (hc : ∀ i, flow T b a x (Pi.single i (R i)) T o = c₀) {ρ : σ → ℝ} (hρ : ∀ i, 0 < ρ i)
    (hρ1 : ∑ i, ρ i = 1) : c₀ ≤ flow T b a x (fun l => ρ l * R l) T o ∧
      (Nontrivial σ → c₀ < flow T b a x (fun l => ρ l * R l) T o) := by
  have hv : ∀ l, 0 ≤ ρ l * R l := fun l => (mul_pos (hρ l) (hR l)).le
  have hz := fun i => flow_spec S hx.1.le hx.2.le (single_nonneg' S (hR i).le i)
  obtain ⟨h1, h2⟩ := flow_spec S hx.1.le hx.2.le hv
  set z : σ → ℝ → σ → ℝ := fun i => flow T b a x (Pi.single i (R i)) with hzdef
  have hz1 : ∀ i, z i x = Pi.single i (R i) := fun i => (hz i).1
  have hz2 : ∀ i, Forced b a x T (z i) 0 := fun i => (hz i).2
  have hvar : ∀ (r : ℝ) (l : σ), ∑ i, ρ i * (z i r l - ∑ i, ρ i * z i r l) ^ 2
      = ∑ i, ρ i * z i r l ^ 2 - (∑ i, ρ i * z i r l) ^ 2 := by
    intro r l
    generalize hy : ∑ i, ρ i * z i r l = y
    have : ∀ i, ρ i * (z i r l - y) ^ 2
        = ρ i * z i r l ^ 2 - 2 * y * (ρ i * z i r l) + y ^ 2 * ρ i := fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hy, hρ1]
    ring
  have hy : Forced b a x T (fun r l => ∑ i, ρ i * z i r l)
      (fun r l => -(b r l * ∑ i, ρ i * (z i r l - ∑ i, ρ i * z i r l) ^ 2)) := by
    intro r hr l
    refine (HasDerivWithinAt.fun_sum fun i _ => (hz2 i r hr l).const_mul (ρ i)).congr_deriv ?_
    have e1 : switching (a r) (fun l => ∑ i, ρ i * z i r l) l
        = ∑ i, ρ i * switching (a r) (z i r) l := by
      simp only [switching, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ i, ρ i * (Fl b a r (z i r) l + (0 : ℝ → σ → ℝ) r l)
        = ρ i * switching (a r) (z i r) l - b r l * (ρ i * z i r l)
          - b r l * (ρ i * z i r l ^ 2) := fun i => by
      rw [Fl, Pi.zero_apply, Pi.zero_apply]; ring
    simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hvar, Fl, e1]
    ring
  have hle : ∀ r ∈ Icc x T, ∀ l,
      -(b r l * ∑ i, ρ i * (z i r l - ∑ i, ρ i * z i r l) ^ 2) ≤ (0 : ℝ → σ → ℝ) r l :=
    fun r hr l => neg_nonpos.2 (mul_nonneg (S.bp r (S.sub hx.1.le le_rfl hr) l).le
      (Finset.sum_nonneg fun i _ => mul_nonneg (hρ i).le (sq_nonneg _)))
  have hstart : ∀ l, ∑ i, ρ i * z i x l = ρ l * R l := fun l => by
    simp only [hz1, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have hend : ∑ i, ρ i * z i T o = c₀ := by
    have : ∀ i, z i T o = c₀ := hc
    simp only [this, ← Finset.sum_mul, hρ1, one_mul]
  refine ⟨?_, fun hnt => ?_⟩
  · rw [← hend]
    exact cmp S hx.1.le le_rfl h2 hy hle (fun l => by rw [h1]; exact (hstart l).le) T
      ⟨hx.2.le, le_rfl⟩ o
  · obtain ⟨m, hm⟩ := exists_ne o
    rw [← hend]
    refine cmp_forced S hx.1.le le_rfl hx.2 h2 hy hle (fun l => by rw [h1]; exact (hstart l).le) o
      ?_ ⟨le_rfl, hx.2.le⟩ ?_ o
    · have hc1 : ContinuousOn (fun r => ∑ i, ρ i * z i r o) (Icc x T) := hy.cont o
      exact continuousOn_const.sub (((S.bc o).mono (S.sub hx.1.le le_rfl)).mul
        (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
          ((((hz2 i).cont o).sub hc1).pow 2))).neg
    · refine neg_lt_zero.2 (mul_pos (S.bp x ⟨hx.1.le, hx.2.le⟩ o) ?_)
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hρ i).le (sq_nonneg _))
        ⟨m, Finset.mem_univ m, mul_pos (hρ m) ?_⟩
      rw [hstart, hz1, Pi.single_eq_of_ne hm.symm, zero_sub, neg_sq]
      exact pow_pos (mul_pos (hρ o) (hR o)) 2

lemma face {x : ℝ} (hx : x ∈ Ioo 0 T) (o : σ) {c₀ : ℝ} {R : σ → ℝ} (hR : ∀ i, 0 < R i)
    (hc : ∀ i, flow T b a x (Pi.single i (R i)) T o = c₀) {v : σ → ℝ} (hv : ∀ i, 0 < v i)
    (hle : flow T b a x v T o ≤ c₀) :
    ∑ i, v i / R i ≤ 1 ∧ (Nontrivial σ → ∑ i, v i / R i < 1) := by
  have hq : ∀ i, 0 < v i / R i := fun i => div_pos (hv i) (hR i)
  have h1 : ∑ i, v i / R i ≤ 1 := by
    by_contra hcon
    push Not at hcon
    generalize hQ : ∑ i, v i / R i = Q at hcon
    have hQ0 : 0 < Q := by linarith
    have h2 := (mixture S hx o hR hc (ρ := fun i => v i / R i / Q) (fun i => div_pos (hq i) hQ0)
      (by rw [← Finset.sum_div, hQ, div_self hQ0.ne'])).1
    have e : ∀ l, v l / R l / Q * R l = v l / Q := fun l => by
      have := (hR l).ne'
      field_simp
    simp only [e] at h2
    have h3 : ∀ l, v l / Q < v l := fun l => div_lt_self (hv l) hcon
    have h4 := flow_lt S hx.1.le hx.2.le (v := fun l => v l / Q) (fun l => (div_pos (hv l) hQ0).le)
      (fun l => (h3 l).le) o (h3 o) T ⟨hx.2, le_rfl⟩ o
    linarith
  refine ⟨h1, fun hnt => lt_of_le_of_ne h1 fun h => ?_⟩
  have h2 := (mixture S hx o hR hc hq h).2 hnt
  have e : ∀ l, v l / R l * R l = v l := fun l => div_mul_cancel₀ _ (hR l).ne'
  simp only [e] at h2
  linarith

end

/-! ## The theorems -/

theorem carry_spec {T : ℝ} (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {s : ℝ} (hs : s ∈ Ico 0 T) (v : σ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    Carried T M E s v (carry T M E s v) ∧ (∀ x ∈ Icc s T, ∀ i, 0 ≤ carry T M E s v x i) ∧
      ∀ z, Carried T M E s v z → ∀ x ∈ Icc s T, z x = carry T M E s v x := by
  have S := sys_seen (hs.1.trans_lt hs.2) hM hE
  obtain ⟨h1, h2⟩ := flow_spec S hs.1 hs.2.le hv
  exact ⟨⟨h1, forced_zero_iff.1 h2⟩, flow_nonneg S hs.1 hs.2.le hv, fun z hz =>
    flow_uniq S hs.1 hs.2.le le_rfl hv (forced_zero_iff.2 hz.2) hz.1⟩

/-- Several past ages at once. The loss odds v 1, …, v k are possible together exactly if each is
either just carried over from the one before or larger than that in every state, and the last one
carries over to no more than the founder's odds. -/
theorem several_ages {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (k : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T) (v : ℕ → σ → ℝ) (hv0 : v 0 = 0) :
    (∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameLaw T o M E M' E' ∧
      ∀ j ≤ k, ∀ i, lossOdds E' (x j) i = v j i) ↔
    (∀ j < k, v (j + 1) = carry T M E (x j) (v j) (x (j + 1)) ∨
      ∀ i, carry T M E (x j) (v j) (x (j + 1)) i < v (j + 1) i) ∧
      carry T M E (x k) (v k) T o ≤ lossOdds E T o := by
  have hj0 : ∀ j ≤ k, 0 ≤ x j := by
    intro j
    induction j with
    | zero => exact fun _ => hx0.ge
    | succ j ih => exact fun hj => (ih (by omega)).trans (hx j (by omega)).le
  have hjk : ∀ n, ∀ j ≤ k, k = j + n → x j ≤ x k := by
    intro n
    induction n with
    | zero => intro j _ h; rw [h]; exact le_rfl
    | succ n ih => exact fun j _ h => (hx j (by omega)).le.trans (ih (j + 1) (by omega) (by omega))
  have hT : 0 < T := (hj0 k le_rfl).trans_lt hxT
  have S := sys_seen hT hM hE
  refine Iff.trans ?_ (several_abs S o (lossOdds E T o) k x hx0 hx hxT v hv0)
  constructor
  · rintro ⟨M', E', hM', hE', hS, h⟩
    obtain ⟨u, hA, h0, hTo⟩ := (hist_iff hT o hM hE (lossOdds E')).1
      ⟨M', E', hM', hE', hS, fun _ _ _ => rfl⟩
    exact ⟨_, u, hA, h0, hTo, fun j hj => funext (h j hj)⟩
  · rintro ⟨w, u, hA, h0, hTo, h⟩
    obtain ⟨M', E', hM', hE', hS, hw⟩ := (hist_iff hT o hM hE w).2 ⟨u, hA, h0, hTo⟩
    exact ⟨M', E', hM', hE', hS, fun j hj i => by
      rw [hw (x j) ⟨hj0 j hj, (hjk (k - j) j hj (by omega)).trans hxT.le⟩ i, h j hj]⟩

/-- One past age. -/
theorem one_age {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (v : σ → ℝ) :
    Possible T o M E x v ↔
      (v = 0 ∨ ∀ i, 0 < v i) ∧ carry T M E x v T o ≤ lossOdds E T o := by
  have hT : 0 < T := hx.1.trans hx.2
  have S := sys_seen hT hM hE
  have h := several_ages o M hM E hE 1 (fun n => if n = 0 then 0 else x) rfl
    (fun j hj => by obtain rfl : j = 0 := by omega
                    simpa using hx.1) (by simpa using hx.2)
    (fun n => if n = 0 then 0 else v) rfl
  have h0 : carry T M E 0 0 x = 0 := flow_zero S le_rfl hT.le x ⟨hx.1.le, hx.2.le⟩
  simp only [Nat.lt_one_iff, forall_eq, one_ne_zero, ite_true, ite_false, zero_add, h0,
    Pi.zero_apply] at h
  rw [← h]
  constructor
  · rintro ⟨M', E', hM', hE', hS, hv⟩
    refine ⟨M', E', hM', hE', hS, fun j hj i => ?_⟩
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h, lossOdds, hE'.today]
    · simp only [ite_eq_right h.ne', hv i]
  · rintro ⟨M', E', hM', hE', hS, hv⟩
    exact ⟨M', E', hM', hE', hS, fun i => by simpa using hv 1 le_rfl i⟩

/-- Any proportions q at finitely many ages together, with totals as small as we like. -/
theorem any_proportions {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) (h0 : 0 < E T o) (k : ℕ) (x : ℕ → ℝ) (hx0 : x 0 = 0)
    (hx : ∀ j < k, x j < x (j + 1)) (hxT : x k < T) (q : ℕ → σ → ℝ) (hq : ∀ j i, 0 < q j i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℕ → ℝ, (∀ j, 0 < ε j ∧ ε j < δ) ∧ ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧
      SameLaw T o M E M' E' ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ i, lossOdds E' (x j) i = ε j * q j i := by
  have hag := ages x k hx0 hx
  have hT : 0 < T := (hag k le_rfl).1.trans_lt hxT
  have S := sys_seen hT hM hE
  have hc : 0 < lossOdds E T o :=
    div_pos h0 (by linarith [(ext_bounds hT.le hM hE T ⟨hT.le, le_rfl⟩ o).2])
  have : Nonempty σ := ⟨o⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 < m ∧ ∀ j ≤ k, ∀ i, m ≤ q j i := by
    obtain ⟨p, hp⟩ := Finite.exists_min (fun p : Fin (k + 1) × σ => q p.1 p.2)
    exact ⟨_, hq p.1 p.2, fun j hj i => hp (⟨j, by omega⟩, i)⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 < B ∧ ∀ j ≤ k, ∀ i, q j i ≤ B := by
    obtain ⟨p, hp⟩ := Finite.exists_max (fun p : Fin (k + 1) × σ => q p.1 p.2)
    exact ⟨_, hq p.1 p.2, fun j hj i => hp (⟨j, by omega⟩, i)⟩
  have hmB : m ≤ B := (hm 0 (Nat.zero_le k) o).trans (hB 0 (Nat.zero_le k) o)
  obtain ⟨ρ, hρ0, hρ1, hρB⟩ : ∃ ρ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ * B < m := by
    refine ⟨m / (2 * B), by positivity, (div_le_one (by positivity)).2 (by linarith), ?_⟩
    have : m / (2 * B) * B = m / 2 := by field_simp
    linarith
  obtain ⟨η, hη0, hηδ, hηc⟩ : ∃ η, 0 < η ∧ η < δ ∧ η * B ≤ lossOdds E T o := by
    refine ⟨min (δ / 2) (lossOdds E T o / B), lt_min (by linarith) (by positivity),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc _ ≤ lossOdds E T o / B * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB0.le
      _ = _ := div_mul_cancel₀ _ hB0.ne'
  have hε0 : ∀ j, 0 < η * ρ ^ (k - j) := fun j => by positivity
  refine ⟨fun j => η * ρ ^ (k - j), fun j => ⟨hε0 j, ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_right hη0.le (pow_le_one₀ hρ0.le hρ1)).trans_lt hηδ
  set v : ℕ → σ → ℝ := fun j => if j = 0 then 0 else fun i => η * ρ ^ (k - j) * q j i with hv
  have hvn : ∀ j i, 0 ≤ v j i := fun j i => by
    simp only [hv]; split_ifs
    · exact le_rfl
    · exact (mul_pos (hε0 j) (hq j i)).le
  have hvB : ∀ j ≤ k, ∀ i, v j i ≤ η * ρ ^ (k - j) * B := fun j hj i => by
    simp only [hv]; split_ifs
    · exact (mul_pos (hε0 j) hB0).le
    · exact mul_le_mul_of_nonneg_left (hB j hj i) (hε0 j).le
  refine Exists.elim ((several_ages o M hM E hE k x hx0 hx hxT v (by simp [hv])).2
    ⟨fun j hj => Or.inr fun i => ?_, ?_⟩) ?_
  · have hj1 := hag (j + 1) hj
    have h1 := flow_max S (hag j hj.le).1 ((hag j hj.le).2.trans hxT.le) (hvn j)
      (mul_pos (hε0 j) hB0).le (hvB j hj.le) (x (j + 1)) ⟨(hx j hj).le, hj1.2.trans hxT.le⟩ i
    refine lt_of_le_of_lt h1 ?_
    have e : k - j = (k - (j + 1)) + 1 := by omega
    simp only [hv, ite_eq_right (Nat.succ_ne_zero j)]
    calc η * ρ ^ (k - j) * B = η * ρ ^ (k - (j + 1)) * (ρ * B) := by rw [e, pow_succ]; ring
      _ < η * ρ ^ (k - (j + 1)) * m := mul_lt_mul_of_pos_left hρB (hε0 (j + 1))
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm (j + 1) hj i) (hε0 (j + 1)).le
  · have h1 := flow_max S (hag k le_rfl).1 hxT.le (hvn k)
      (mul_pos (hε0 k) hB0).le (hvB k le_rfl) T ⟨hxT.le, le_rfl⟩ o
    refine le_trans h1 ?_
    simpa using hηc
  · rintro M' ⟨E', hM', hE', hS, h⟩
    refine ⟨M', E', hM', hE', hS, fun j hj1 hjk i => ?_⟩
    rw [h j hjk i]
    simp only [hv, ite_eq_right (show ¬ j = 0 by omega)]

/-- The cutoff is positive and finite, and it is the same if only one state is overloaded. -/
theorem cutoff_spec {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    0 < cutoff T o M E x ∧
    Tendsto (fun L : ℝ => carry T M E x (fun _ => L) T o) atTop (𝓝 (cutoff T o M E x)) ∧
    ∀ i, Tendsto (fun L : ℝ => carry T M E x (Pi.single i L) T o) atTop
      (𝓝 (cutoff T o M E x)) := by
  have S := sys_seen (hx.1.trans hx.2) hM hE
  exact ⟨cut_pos S hx o, cut_tendsto S hx o, cut_single S hx o⟩

/-- Every positive vector of loss odds is possible exactly if the founder's odds reach the
cutoff. -/
theorem any_number {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) :
    (∀ v : σ → ℝ, (∀ i, 0 < v i) → Possible T o M E x v) ↔
      cutoff T o M E x ≤ lossOdds E T o := by
  have S := sys_seen (hx.1.trans hx.2) hM hE
  constructor
  · intro h
    refine ciSup_le fun n => ?_
    have h1 := ((one_age o M hM E hE hx _).1 (h (fun _ => (n : ℝ) + 1) fun _ => by positivity)).2
    exact (flow_mono S hx.1.le hx.2.le (fun _ => Nat.cast_nonneg n) (fun _ => by linarith) T
      ⟨hx.2.le, le_rfl⟩ o).trans h1
  · intro h v hv
    exact (one_age o M hM E hE hx v).2 ⟨Or.inr hv, (le_cut S hx o fun i => (hv i).le).trans h⟩

/-- Below the cutoff there is a sharp cap. R i is the limit if only state i has losses. The m i are
any positive weights, for example the expected numbers of surviving lineages at age x; then
∑ m i * v i is the expected number of lost lineages. The cap is reached only with one state. -/
theorem sharp_cap {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (h0 : 0 < E T o)
    (hc : lossOdds E T o < cutoff T o M E x) :
    ∃ R : σ → ℝ, (∀ i, 0 < R i ∧ ∀ r, 0 ≤ r →
        (carry T M E x (Pi.single i r) T o = lossOdds E T o ↔ r = R i)) ∧
      ∀ (m : σ → ℝ) (C : ℝ), (∀ i, 0 < m i) → IsGreatest (range fun i => m i * R i) C →
        IsLUB {n | ∃ v, Possible T o M E x v ∧ n = ∑ i, m i * v i} C ∧
        ((∃ v, Possible T o M E x v ∧ C = ∑ i, m i * v i) ↔ Subsingleton σ) := by
  have hT : 0 < T := hx.1.trans hx.2
  have S := sys_seen hT hM hE
  have hc0 : 0 < lossOdds E T o :=
    div_pos h0 (by linarith [(ext_bounds hT.le hM hE T ⟨hT.le, le_rfl⟩ o).2])
  choose R hR0 hR using fun i => exists_cap S hx o i hc0 hc
  refine ⟨R, fun i => ⟨hR0 i, hR i⟩, ?_⟩
  rintro m C hm ⟨⟨i₀, hi₀⟩, hmax⟩
  simp only at hi₀
  have hle : ∀ i, m i * R i ≤ C := fun i => hmax ⟨i, rfl⟩
  have hC0 : 0 < C := hi₀ ▸ mul_pos (hm i₀) (hR0 i₀)
  have hRc : ∀ i, flow T (seenSplit M E) (seenSwitch M E) x (Pi.single i (R i)) T o
      = lossOdds E T o := fun i => (hR i (R i) (hR0 i).le).2 rfl
  have hup : ∀ v, Possible T o M E x v →
      ∑ i, m i * v i ≤ C ∧ (Nontrivial σ → ∑ i, m i * v i < C) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := (one_age o M hM E hE hx v).1 hv
    rcases hv1 with rfl | hv1
    · simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      exact ⟨hC0.le, fun _ => hC0⟩
    · obtain ⟨f1, f2⟩ := face S hx o hR0 hRc hv1 hv2
      have h1 : ∑ i, m i * v i ≤ C * ∑ i, v i / R i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h2 := mul_le_mul_of_nonneg_right (hle i) (div_pos (hv1 i) (hR0 i)).le
        have h3 : m i * R i * (v i / R i) = m i * v i := by
          have := (hR0 i).ne'
          field_simp
        linarith
      exact ⟨h1.trans (mul_le_of_le_one_right hC0.le f1), fun hn =>
        h1.trans_lt (mul_lt_of_lt_one_right hC0 (f2 hn))⟩
  have hcar0 : flow T (seenSplit M E) (seenSwitch M E) x 0 T o = 0 := by
    rw [flow_zero S hx.1.le hx.2.le T ⟨hx.2.le, le_rfl⟩]; rfl
  refine ⟨⟨?_, fun B hB => ?_⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hup v hv).1
  · have hB0 : 0 ≤ B := hB ⟨0, (one_age o M hM E hE hx 0).2 ⟨Or.inl rfl, hcar0.trans_le hc0.le⟩,
      by simp⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = (C + B) / (2 * C) := ⟨_, rfl⟩
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
    have hθC : θ * C = (C + B) / 2 := by rw [hθ]; field_simp
    have hr0 : 0 < θ * R i₀ := mul_pos hθ0 (hR0 i₀)
    have h1 := single_strict S hx o i₀ hr0.le (mul_lt_of_lt_one_left (hR0 i₀) hθ1)
    rw [hRc i₀] at h1
    obtain ⟨ε, hε⟩ : ∃ ε, ε = lossOdds E T o
      - flow T (seenSplit M E) (seenSwitch M E) x (Pi.single i₀ (θ * R i₀)) T o := ⟨_, rfl⟩
    have hε0 : 0 < ε := by linarith
    have hs := single_nonneg' S hr0.le i₀
    have hv0 : ∀ j, 0 < (Pi.single i₀ (θ * R i₀) : σ → ℝ) j + ε := fun j => by linarith [hs j]
    have h2 := flow_add S hx.1.le hx.2.le (fun j => (hv0 j).le) hs hε0.le (fun j => le_rfl) T
      ⟨hx.2.le, le_rfl⟩ o
    have h3 : Possible T o M E x (fun j => (Pi.single i₀ (θ * R i₀) : σ → ℝ) j + ε) :=
      (one_age o M hM E hE hx _).2 ⟨Or.inr hv0, le_trans h2 (by linarith)⟩
    have h4 := hB ⟨_, h3, rfl⟩
    have h5 := Finset.single_le_sum (f := fun j => m j * ((Pi.single i₀ (θ * R i₀) : σ → ℝ) j + ε))
      (fun j _ => (mul_pos (hm j) (hv0 j)).le) (Finset.mem_univ i₀)
    simp only [Pi.single_eq_same] at h5
    have h6 := mul_pos (hm i₀) hε0
    have h7 : m i₀ * (θ * R i₀ + ε) = θ * C + m i₀ * ε := by rw [← hi₀]; ring
    linarith
  · rintro ⟨v, hv, hvC⟩
    by_contra hcon
    rw [not_subsingleton_iff_nontrivial] at hcon
    exact absurd hvC ((hup v hv).2 hcon).ne'
  · intro hsub
    have e : (fun _ => R i₀ : σ → ℝ) = Pi.single i₀ (R i₀) := funext fun j => by
      rw [Subsingleton.elim j i₀, Pi.single_eq_same]
    refine ⟨fun _ => R i₀, (one_age o M hM E hE hx _).2 ⟨Or.inr fun _ => hR0 i₀, ?_⟩, ?_⟩
    · rw [e]; exact (hRc i₀).le
    · rw [Fintype.sum_subsingleton _ i₀, hi₀]

/-- If the founder's chance of leaving survivors isn't known, nothing bounds the losses. -/
theorem unknown_survival {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (v : σ → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ M' E', Valid T M' ∧ IsExtinction T M' E' ∧ SameGivenSurvival T o M E M' E' ∧
      ∀ i, lossOdds E' x i = v i := by
  have hT : 0 < T := hx.1.trans hx.2
  have S := sys_seen hT hM hE
  obtain ⟨w, u, hA, hw0, hwx, -, hux⟩ := bridge S le_rfl hx.1 hx.2.le (v := 0) (fun _ => le_rfl)
    (q := v) (Or.inr fun i => by
      rw [flow_zero S le_rfl hT.le x ⟨hx.1.le, hx.2.le⟩]; exact hv i)
  have hG := hA.glue (flow_adm S hx.1.le hx.2.le le_rfl fun i => (hv i).le) hx.1.le hx.2.le
    (hwx.trans (flow_spec S hx.1.le hx.2.le fun i => (hv i).le).1.symm) hux
  obtain ⟨h1, h2⟩ := adm_C1 S hG
  obtain ⟨hV, hX, hseen⟩ := hist hT (b := seenSplit M E) (a := seenSwitch M E)
    (fun i => (hM.lam_smooth i).mul (contDiffOn_const.sub (ext_C1 hT hM hE i)))
    S.bp S.ac S.an S.conn h1 (fun i => by simp only [ite_eq_left hx.1.le, hw0, Pi.zero_apply])
    (fun y hy i => (h2 y hy i).1) (fun y hy i => (h2 y hy i).2)
  refine ⟨_, _, hV, hX, fun t ht hage D D' hD hD' => ?_, fun i => ?_⟩
  · exact congrFun (seen_unique (fun y hy i => (hseen y hy i).2.1.symm)
      (fun y hy i j => gen_congr (fun i => by simp only [(hseen y hy i).2.1])
        (fun i j _ => ((hseen y hy i).2.2 j).symm) i j) (seenMat_cont hT.le hM hE) t ht hage _ _
      (like_seen hT.le hM hE t ht hage D hD) (like_seen hT.le hV hX t ht hage D' hD')
      T ⟨hage.le, le_rfl⟩) o
  · rw [(hseen x ⟨hx.1.le, hx.2.le⟩ i).1]
    simp only [ite_eq_left le_rfl, hwx]

/-- If all states have the same seen splitting rate b, every positive vector is possible exactly if
the founder leaves no survivors with probability at least exp(-∫ b). -/
theorem equal_splitting_rule {T : ℝ} (o : σ) (M : Model σ) (hM : Valid T M) (E : ℝ → σ → ℝ)
    (hE : IsExtinction T M E) {x : ℝ} (hx : x ∈ Ioo 0 T) (b : ℝ → ℝ)
    (hb : ∀ y ∈ Icc x T, ∀ i, seenSplit M E y i = b y) :
    (∀ v : σ → ℝ, (∀ i, 0 < v i) → Possible T o M E x v) ↔
      Real.exp (-∫ y in x..T, b y) ≤ E T o := by
  have hT : 0 < T := hx.1.trans hx.2
  have S := sys_seen hT hM hE
  have hTT : T ∈ Icc x T := ⟨hx.2.le, le_rfl⟩
  have hsub : Icc x T ⊆ Icc 0 T := Icc_subset_Icc hx.1.le le_rfl
  obtain ⟨G, -, hGd, hGi⟩ := int_deriv hT.le (S.bc o)
  have hint : ∫ y in x..T, b y = G T - G x := by
    rw [hGi T ⟨hT.le, le_rfl⟩, hGi x ⟨hx.1.le, hx.2.le⟩,
      intervalIntegral.integral_interval_sub_left]
    · refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.2.le] at hy
      exact (hb y hy o).symm
    · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT.le]; exact S.bc o)
    · exact ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hx.1.le]; exact (S.bc o).mono (Icc_subset_Icc le_rfl hx.2.le))
  have hBd : ∀ y ∈ Icc x T, HasDerivWithinAt (fun y => G y - G x) (seenSplit M E y o)
      (Icc x T) y := fun y hy => ((hGd y (hsub hy)).mono hsub).sub_const _
  have hBpos : ∀ y ∈ Icc x T, 0 ≤ G y - G x := fun y hy => sub_nonneg.2
    (mono_of_hd hx.1.le hy.1 hy.2 hGd fun r hr =>
      (S.bp r ⟨hx.1.le.trans hr.1.le, hr.2.le.trans hy.2⟩ o).le)
  have hBT : 0 < G T - G x := sub_pos.2 (strict_of_hd hx.1.le hx.2 le_rfl hGd fun r hr =>
      S.bp r ⟨hx.1.le.trans hr.1.le, hr.2.le⟩ o)
  have hval : ∀ L : ℝ, 0 < L → carry T M E x (fun _ => L) T o
      = 1 / ((1 + 1 / L) * Real.exp (G T - G x) - 1) := by
    intro L hL
    have hL' : 0 < 1 / L := by positivity
    have hK : ∀ y ∈ Icc x T, 1 < (1 + 1 / L) * Real.exp (G y - G x) := fun y hy => by
      nlinarith [Real.one_le_exp (hBpos y hy)]
    have h1 := const_sol (b := seenSplit M E) (a := seenSwitch M E) hBd hK
    have h2 : Forced (seenSplit M E) (seenSwitch M E) x T
        (fun y _ => 1 / ((1 + 1 / L) * Real.exp (G y - G x) - 1)) 0 := fun y hy i =>
      (h1 y hy i).congr_deriv (by
        have e : seenSplit M E y i - seenSplit M E y o = 0 := by
          rw [hb y hy i, hb y hy o, sub_self]
        beta_reduce
        rw [e, zero_mul, zero_mul]; rfl)
    have h3 := flow_uniq S hx.1.le hx.2.le le_rfl (v := fun _ => L) (fun _ => hL.le) h2
      (by funext i; simp) T hTT
    exact (congrFun h3 o).symm
  have he : 1 < Real.exp (G T - G x) := Real.one_lt_exp_iff.2 hBT
  have hcut : cutoff T o M E x = 1 / (Real.exp (G T - G x) - 1) := by
    refine tendsto_nhds_unique (cut_tendsto S hx o) ?_
    have h1 : Tendsto (fun L : ℝ => 1 / ((1 + 1 / L) * Real.exp (G T - G x) - 1)) atTop
        (𝓝 (1 / ((1 + 0) * Real.exp (G T - G x) - 1))) := by
      refine tendsto_const_nhds.div (((tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_id)).mul_const _).sub_const 1) ?_
      rw [add_zero, one_mul]; exact (sub_pos.2 he).ne'
    rw [add_zero, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact (hval L hL).symm
  rw [any_number o M hM E hE hx, hcut, hint, lossOdds, Real.exp_neg,
    div_le_div_iff₀ (sub_pos.2 he)
      (by linarith [(ext_bounds hT.le hM hE T ⟨hT.le, le_rfl⟩ o).2]),
    inv_le_iff_one_le_mul₀ (by linarith)]
  constructor <;> intro h <;> linarith

end LostTotals
