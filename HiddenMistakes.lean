module
public import Mathlib
@[expose] public section

noncomputable section

namespace HiddenMistakes

open scoped Classical

variable {S A R Y : Type} [Fintype S] [Fintype A] [Fintype R] [Fintype Y]

def Positive (x : S → ℝ) : Prop := ∀ i, 0 < x i

def Simplex (x : S → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

structure Prior (S : Type) [Fintype S] where
  mass : S → ℝ
  pos : Positive mass
  total : ∑ i, mass i = 1

/-- A row for each state. Clues, later tests and records all use conditional laws. -/
structure Kernel (S R : Type) [Fintype R] where
  prob : S → R → ℝ
  nonneg : ∀ i r, 0 ≤ prob i r
  total : ∀ i, ∑ r, prob i r = 1

def score (x v : S → ℝ) : ℝ := ∑ i, x i * v i

/-- Use b for infinitesimal perturbation and higher serial numbers for duplicates. -/
def Separates (u : A → S → ℝ) (b : S → ℝ) : Prop :=
  Positive b ∧ ∀ a d, u a ≠ u d → score b (u a) ≠ score b (u d)

def key (u : A → S → ℝ) (r : A ↪ ℕ) (b x : S → ℝ) (a : A) :
    ℝ ×ₗ (ℝ ×ₗ ℕ) :=
  toLex (score x (u a), toLex (score b (u a), r a))

def pick [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b x : S → ℝ) : A :=
  (Finset.univ.exists_max_image (key u r b x) Finset.univ_nonempty).choose

def representative (u : A → S → ℝ) (r : A ↪ ℕ) (a : A) : Prop :=
  ∀ d, u d = u a → r d ≤ r a

def retained (u : A → S → ℝ) (r : A ↪ ℕ) (a : A) : Prop :=
  representative u r a ∧ ∃ x, Positive x ∧
    ∀ d, u d ≠ u a → score x (u d) < score x (u a)

def top (u : A → S → ℝ) (r : A ↪ ℕ) (x : S → ℝ) (a : A) : Prop :=
  retained u r a ∧ ∀ d, retained u r d → score x (u d) ≤ score x (u a)

/-- Exactly these two retained plans tie at a positive point.
The remaining strict inequalities give a relatively open patch. -/
def neighbors (u : A → S → ℝ) (r : A ↪ ℕ) (a d : A) : Prop :=
  a ≠ d ∧ ∃ x, Positive x ∧ top u r x a ∧ top u r x d ∧
    ∀ j, top u r x j → j = a ∨ j = d

def linked (u : A → S → ℝ) (r : A ↪ ℕ) (K : A → Kernel S R) (i j : S) : Prop :=
  i ≠ j ∧ ∃ a d, neighbors u r a d ∧ K a ≠ K d ∧
    u a i ≠ u d i ∧ u a j ≠ u d j

def constantOnGroups (u : A → S → ℝ) (r : A ↪ ℕ) (K : A → Kernel S R)
    (p q : Prior S) : Prop :=
  ∀ i j, Relation.ReflTransGen (linked u r K) i j →
    q.mass i / p.mass i = q.mass j / p.mass j

/-- Bayes weights. Division by message mass is unnecessary for score comparisons. -/
def weights {m : ℕ} (p : Prior S) (E : Kernel S (Fin m)) (t : Fin m) (i : S) : ℝ :=
  p.mass i * E.prob i t

/-- The observer does not see t. The physical distribution always uses p. -/
def law [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (K : A → Kernel S R) (p q : Prior S) {m : ℕ} (E : Kernel S (Fin m)) (z : R) : ℝ :=
  ∑ t, ∑ i, weights p E t i * (K (pick u r b (weights q E t))).prob i z

def threeMessages (p : Prior S) (x y : S → ℝ) (i : S) : Fin 3 → ℝ :=
  ![x i / p.mass i, y i / p.mass i, (p.mass i - x i - y i) / p.mass i]

/-! ### Score algebra and generic points -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Filter Topology

lemma score_add_left (x y v : S → ℝ) : score (x + y) v = score x v + score y v := by
  simp [score, add_mul, Finset.sum_add_distrib]

lemma score_sub_left (x y v : S → ℝ) : score (x - y) v = score x v - score y v := by
  simp [score, sub_mul, Finset.sum_sub_distrib]

lemma score_smul_left (c : ℝ) (x v : S → ℝ) : score (c • x) v = c * score x v := by
  simp [score, Finset.mul_sum, mul_assoc]

lemma score_comm (x v : S → ℝ) : score x v = score v x := by
  simp [score, mul_comm]

lemma score_add_right (x v w : S → ℝ) : score x (v + w) = score x v + score x w := by
  rw [score_comm, score_add_left, score_comm v, score_comm w]

lemma score_sub_right (x v w : S → ℝ) : score x (v - w) = score x v - score x w := by
  rw [score_comm, score_sub_left, score_comm v, score_comm w]

lemma score_smul_right (c : ℝ) (x v : S → ℝ) : score x (c • v) = c * score x v := by
  rw [score_comm, score_smul_left, score_comm v]

lemma score_zero_right (x : S → ℝ) : score x 0 = 0 := by simp [score]

lemma score_self_pos {h : S → ℝ} (hh : h ≠ 0) : 0 < score h h := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

lemma continuous_score (v : S → ℝ) : Continuous (fun x : S → ℝ => score x v) := by
  unfold score; fun_prop

lemma isOpen_positive : IsOpen {x : S → ℝ | Positive x} := by
  have : {x : S → ℝ | Positive x} = ⋂ i, {x | 0 < x i} := by ext; simp [Positive]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

lemma positive_seg {x y : S → ℝ} (hx : Positive x) (hy : Positive y) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Positive ((1 - s) • x + s • y) := by
  intro i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hs.1 with h | h
  · subst h; simpa using h1
  · have : 0 ≤ (1 - s) * x i := mul_nonneg (by linarith [hs.2]) h1.le
    have : 0 < s * y i := mul_pos h h2
    linarith

lemma dense_ne {h : S → ℝ} (hh : h ≠ 0) : Dense {x : S → ℝ | score x h ≠ 0} := by
  intro x
  by_cases hx : score x h = 0
  · have ht : Tendsto (fun t : ℝ => x + t • h) (𝓝[≠] 0) (𝓝 x) := by
      have : Continuous (fun t : ℝ => x + t • h) := by fun_prop
      exact (this.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [score_add_left, score_smul_left, hx, zero_add]
    exact mul_ne_zero ht (score_self_pos hh).ne'
  · exact subset_closure hx

lemma avoid {ι : Type*} [Finite ι] (n : ι → S → ℝ) {U : Set (S → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, ∀ i, n i ≠ 0 → score x (n i) ≠ 0 := by
  have hd : Dense (⋂ i, {x : S → ℝ | n i ≠ 0 → score x (n i) ≠ 0}) := by
    apply dense_iInter_of_isOpen
    · intro i
      by_cases h : n i = 0
      · simp [h]
      · simp only [ne_eq, h, not_false_eq_true, forall_const]
        exact isOpen_ne_fun (continuous_score _) continuous_const
    · intro i
      by_cases h : n i = 0
      · simp [h]
      · simpa [h] using dense_ne h
  obtain ⟨x, hx, hx'⟩ := hd.inter_open_nonempty U hU hne
  exact ⟨x, hx, fun i => Set.mem_iInter.mp hx' i⟩

lemma avoid_plane {ι : Type*} [Finite ι] {h : S → ℝ} (hh : h ≠ 0) (n : ι → S → ℝ)
    {U : Set (S → ℝ)} (hU : IsOpen U) {z : S → ℝ} (hz : z ∈ U) (hzh : score z h = 0) :
    ∃ x ∈ U, score x h = 0 ∧ ∀ i, (¬ ∃ c : ℝ, n i = c • h) → score x (n i) ≠ 0 := by
  have hs := score_self_pos hh
  let π : (S → ℝ) → (S → ℝ) := fun x => x - (score x h / score h h) • h
  have hπ : Continuous π := by
    have := continuous_score h
    fun_prop
  have hπz : π z = z := by simp [π, hzh]
  obtain ⟨x, hx, hx'⟩ := avoid (fun i => n i - (score h (n i) / score h h) • h)
    (hU.preimage hπ) ⟨z, by simpa [hπz] using hz⟩
  refine ⟨π x, hx, ?_, fun i hi => ?_⟩
  · simp only [π, score_sub_left, score_smul_left]; field_simp; ring
  · have := hx' i (fun h0 => hi ⟨_, sub_eq_zero.mp h0⟩)
    simp only [π, score_sub_left, score_smul_left, score_sub_right, score_smul_right] at this ⊢
    intro h0; apply this; rw [← h0]; field_simp

def Indep2 (p q : S → ℝ) : Prop := ∀ c e : ℝ, c • p + e • q = 0 → c = 0 ∧ e = 0

lemma regseg {ι : Type*} [Finite ι] (p q : ι → S → ℝ) {U V : Set (S → ℝ)} (hU : IsOpen U)
    (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) :
    ∃ x ∈ U, ∃ y ∈ V, ∀ i, Indep2 (p i) (q i) → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ¬ (score ((1 - s) • x + s • y) (p i) = 0 ∧ score ((1 - s) • x + s • y) (q i) = 0) := by
  obtain ⟨x, hx, hxp⟩ := avoid p hU hUn
  obtain ⟨y, hy, hyn⟩ := avoid (fun i => score x (p i) • q i - score x (q i) • p i) hV hVn
  refine ⟨x, hx, y, hy, fun i hi s hs ⟨h1, h2⟩ => ?_⟩
  have hp : p i ≠ 0 := by
    intro h0
    have := (hi 1 0 (by simp [h0])).1
    norm_num at this
  have hX := hxp i hp
  have hn := hyn i (by
    intro h0
    refine hX (hi (-score x (q i)) (score x (p i)) ?_).2
    rw [← h0]; module)
  simp only [score_add_left, score_smul_left, score_sub_right, score_smul_right] at h1 h2 hn
  have hs0 : s ≠ 0 := by
    rintro rfl
    apply hX; linarith
  apply hn
  apply mul_left_cancel₀ hs0
  linear_combination score x (p i) * h2 - score x (q i) * h1

/-! ### pick, retained, top -/

lemma key_cases [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b x : S → ℝ) (d : A) :
    score x (u d) < score x (u (pick u r b x)) ∨
    (score x (u d) = score x (u (pick u r b x)) ∧
      (score b (u d) < score b (u (pick u r b x)) ∨
        (score b (u d) = score b (u (pick u r b x)) ∧ r d ≤ r (pick u r b x)))) := by
  have h : key u r b x d ≤ key u r b x (pick u r b x) :=
    (Finset.univ.exists_max_image (key u r b x) Finset.univ_nonempty).choose_spec.2 d
      (Finset.mem_univ d)
  simpa [key, Prod.Lex.toLex_le_toLex] using h

lemma pick_le [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b x : S → ℝ) (d : A) :
    score x (u d) ≤ score x (u (pick u r b x)) := by
  rcases key_cases u r b x d with h | h
  · exact h.le
  · exact h.1.le

lemma pick_eventually [Nonempty A] {u : A → S → ℝ} (r : A ↪ ℕ) {b : S → ℝ}
    (hb : Separates u b) (x : S → ℝ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, u d ≠ u (pick u r b x) →
      score (x + η • b) (u d) < score (x + η • b) (u (pick u r b x)) := by
  rw [eventually_all]
  intro d
  by_cases hd : u d = u (pick u r b x)
  · simp [hd]
  rcases key_cases u r b x d with h | ⟨h, h'⟩
  · have hc : ∀ v : S → ℝ, Tendsto (fun η : ℝ => score (x + η • b) v) (𝓝[>] 0) (𝓝 (score x v)) := by
      intro v
      have : Continuous (fun η : ℝ => score (x + η • b) v) :=
        (continuous_score v).comp (by fun_prop)
      exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [(hc (u d)).eventually_lt (hc _) h] with η hη _ using hη
  · have hlt : score b (u d) < score b (u (pick u r b x)) := by
      rcases h' with h' | h'
      · exact h'
      · exact absurd h'.1 (hb.2 _ _ hd)
    filter_upwards [self_mem_nhdsWithin] with η hη _
    simp only [score_add_left, score_smul_left, h]
    have := mul_lt_mul_of_pos_left hlt (Set.mem_Ioi.mp hη)
    linarith

lemma pick_retained [Nonempty A] {u : A → S → ℝ} (r : A ↪ ℕ) {b : S → ℝ}
    (hb : Separates u b) {x : S → ℝ} (hx : ∀ i, 0 ≤ x i) : retained u r (pick u r b x) := by
  constructor
  · intro d hd
    rcases key_cases u r b x d with h | ⟨h, h | h⟩
    · rw [hd] at h; exact absurd h (lt_irrefl _)
    · rw [hd] at h; exact absurd h (lt_irrefl _)
    · exact h.2
  · obtain ⟨η, h1, h2⟩ := ((pick_eventually r hb x).and self_mem_nhdsWithin).exists
    refine ⟨x + η • b, fun i => ?_, h1⟩
    have := mul_pos (Set.mem_Ioi.mp h2) (hb.1 i)
    have := hx i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith

lemma pick_top [Nonempty A] {u : A → S → ℝ} (r : A ↪ ℕ) {b : S → ℝ}
    (hb : Separates u b) {x : S → ℝ} (hx : ∀ i, 0 ≤ x i) : top u r x (pick u r b x) :=
  ⟨pick_retained r hb hx, fun d _ => pick_le u r b x d⟩

lemma retained_inj {u : A → S → ℝ} {r : A ↪ ℕ} {a d : A} (ha : retained u r a)
    (hd : retained u r d) (h : u a = u d) : a = d :=
  r.injective (le_antisymm (hd.1 a h) (ha.1 d h.symm))

/-- a strict winner is the pick -/
lemma pick_eq [Nonempty A] {u : A → S → ℝ} (r : A ↪ ℕ) {b : S → ℝ}
    (hb : Separates u b) {x : S → ℝ} (hx : ∀ i, 0 ≤ x i) {a : A} (ha : retained u r a)
    (h : ∀ d, u d ≠ u a → score x (u d) < score x (u a)) : pick u r b x = a := by
  apply retained_inj (pick_retained r hb hx) ha
  by_contra hne
  exact absurd (h _ hne) (not_lt.mpr (pick_le u r b x a))

lemma pick_smul [Nonempty A] {u : A → S → ℝ} (r : A ↪ ℕ) {b : S → ℝ}
    (x : S → ℝ) {c : ℝ} (hc : 0 < c) : pick u r b (c • x) = pick u r b x := by
  apply r.injective
  have h1 := key_cases u r b x (pick u r b (c • x))
  have h2 := key_cases u r b (c • x) (pick u r b x)
  simp only [score_smul_left, mul_lt_mul_iff_right₀ hc, mul_right_inj' hc.ne'] at h2
  rcases h1 with h1 | ⟨h1, h1 | h1⟩ <;> rcases h2 with h2 | ⟨h2, h2 | h2⟩ <;>
    first | (exfalso; linarith) | exact le_antisymm h1.2 h2.2

lemma neighbors_symm {u : A → S → ℝ} {r : A ↪ ℕ} {a d : A} (h : neighbors u r a d) :
    neighbors u r d a := by
  obtain ⟨h1, x, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, x, h2, h4, h3, fun j hj => (h5 j hj).symm⟩

lemma retained_indep {u : A → S → ℝ} {r : A ↪ ℕ} {a d e : A} (ha : retained u r a)
    (hd : retained u r d) (he : retained u r e) (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
    Indep2 (u a - u d) (u a - u e) := by
  intro c f h
  obtain ⟨x, -, hx⟩ := ha.2
  obtain ⟨y, -, hy⟩ := hd.2
  obtain ⟨z, -, hz⟩ := he.2
  have hx1 := hx d fun h => had (retained_inj ha hd h.symm)
  have hx2 := hx e fun h => hae (retained_inj ha he h.symm)
  have hy1 := hy a fun h => had (retained_inj ha hd h)
  have hy2 := hy e fun h => hde (retained_inj hd he h.symm)
  have hz1 := hz a fun h => hae (retained_inj ha he h)
  have hz2 := hz d fun h => hde (retained_inj hd he h)
  have key : ∀ w : S → ℝ, c * (score w (u a) - score w (u d)) +
      f * (score w (u a) - score w (u e)) = 0 := by
    intro w
    have := congrArg (score w) h
    simpa [score_add_right, score_smul_right, score_sub_right, score_zero_right] using this
  have kx := key x
  have ky := key y
  have kz := key z
  have hc0 : c = 0 → f = 0 := by
    intro h0; rw [h0] at kx
    have : f * (score x (u a) - score x (u e)) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (by linarith)
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exfalso
    have hf : 0 < f := by
      by_contra hf; push Not at hf
      nlinarith [mul_neg_of_neg_of_pos hc (sub_pos.mpr hx1),
        mul_nonneg (neg_nonneg.mpr hf) (sub_pos.mpr hx2).le]
    rcases le_total (c + f) 0 with hcf | hcf
    · nlinarith [mul_pos hf (sub_pos.mpr hy2), mul_nonneg (neg_nonneg.mpr hcf) (sub_pos.mpr hy1).le]
    · nlinarith [mul_pos (neg_pos.mpr hc) (sub_pos.mpr hz2), mul_nonneg hcf (sub_pos.mpr hz1).le]
  · exact ⟨hc, hc0 hc⟩
  · exfalso
    have hf : f < 0 := by
      by_contra hf; push Not at hf
      nlinarith [mul_pos hc (sub_pos.mpr hx1), mul_nonneg hf (sub_pos.mpr hx2).le]
    rcases le_total (c + f) 0 with hcf | hcf
    · nlinarith [mul_pos hc (sub_pos.mpr hz2), mul_nonneg (neg_nonneg.mpr hcf) (sub_pos.mpr hz1).le]
    · nlinarith [mul_pos (neg_pos.mpr hf) (sub_pos.mpr hy2), mul_nonneg hcf (sub_pos.mpr hy1).le]

lemma isClosed_top (u : A → S → ℝ) (r : A ↪ ℕ) (a : A) {γ : ℝ → S → ℝ} (hγ : Continuous γ) :
    IsClosed {s | top u r (γ s) a} := by
  by_cases ha : retained u r a
  · have : {s | top u r (γ s) a} =
        ⋂ d, {s | retained u r d → score (γ s) (u d) ≤ score (γ s) (u a)} := by
      ext s; simp [top, ha]
    rw [this]
    refine isClosed_iInter fun d => ?_
    by_cases hd : retained u r d
    · simp only [hd, forall_const]
      exact isClosed_le ((continuous_score _).comp hγ) ((continuous_score _).comp hγ)
    · simp [hd]
  · simp [top, ha]

lemma crossing [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ} (hb : Separates u b)
    {x y : S → ℝ} (hx : Positive x) (hy : Positive y)
    (hreg : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a d e, top u r ((1 - s) • x + s • y) a →
      top u r ((1 - s) • x + s • y) d → top u r ((1 - s) • x + s • y) e →
      a = d ∨ a = e ∨ d = e)
    (Q : A → Prop) {a d : A} (ha : top u r x a) (hQa : Q a) (hd : top u r y d) (hQd : ¬ Q d) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ a d, neighbors u r a d ∧ Q a ∧ ¬ Q d ∧
      top u r ((1 - s) • x + s • y) a ∧ top u r ((1 - s) • x + s • y) d := by
  have hγ : Continuous (fun s : ℝ => (1 - s) • x + s • y) := by fun_prop
  have hcl : ∀ P : A → Prop,
      IsClosed {s : ℝ | ∃ a, P a ∧ top u r ((1 - s) • x + s • y) a} := by
    intro P
    have : {s : ℝ | ∃ a, P a ∧ top u r ((1 - s) • x + s • y) a} =
        ⋃ a ∈ {a | P a}, {s : ℝ | top u r ((1 - s) • x + s • y) a} := by ext; simp
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun a _ => isClosed_top u r a hγ
  obtain ⟨s, hs, ⟨a', hQ, ht⟩, d', hQ', ht'⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _
      (hcl Q) (hcl fun a => ¬ Q a)
      (by
        intro s hs
        have := pick_top r hb (fun i => (positive_seg hx hy hs i).le)
        by_cases hq : Q (pick u r b ((1 - s) • x + s • y))
        · exact Or.inl ⟨_, hq, this⟩
        · exact Or.inr ⟨_, hq, this⟩)
      ⟨0, by simp, a, hQa, by simpa using ha⟩ ⟨1, by simp, d, hQd, by simpa using hd⟩
  have hne : a' ≠ d' := by rintro rfl; exact hQ' hQ
  refine ⟨s, hs, a', d', ⟨hne, _, positive_seg hx hy hs, ht, ht', fun j hj => ?_⟩, hQ, hQ', ht, ht'⟩
  rcases hreg s hs a' d' j ht ht' hj with h | h | h
  · exact absurd h hne
  · exact Or.inl h.symm
  · exact Or.inr h.symm

/-- generic endpoints in open sets, giving a segment without triple ties -/
lemma regular_pair (u : A → S → ℝ) (r : A ↪ ℕ) {U V : Set (S → ℝ)} (hU : IsOpen U)
    (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) :
    ∃ x ∈ U, ∃ y ∈ V, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a d e, top u r ((1 - s) • x + s • y) a →
      top u r ((1 - s) • x + s • y) d → top u r ((1 - s) • x + s • y) e →
      a = d ∨ a = e ∨ d = e := by
  obtain ⟨x, hx, y, hy, h⟩ := regseg (fun t : A × A × A => u t.1 - u t.2.1)
    (fun t : A × A × A => u t.1 - u t.2.2) hU hV hUn hVn
  refine ⟨x, hx, y, hy, fun s hs a d e ha hd he => ?_⟩
  by_contra hcon
  push Not at hcon
  refine h (a, d, e) (retained_indep ha.1 hd.1 he.1 hcon.1 hcon.2.1 hcon.2.2) s hs ⟨?_, ?_⟩
  · simp only [score_sub_right]; linarith [ha.2 d hd.1, hd.2 a ha.1]
  · simp only [score_sub_right]; linarith [ha.2 e he.1, he.2 a ha.1]

lemma isOpen_strict (u : A → S → ℝ) (a : A) :
    IsOpen {x : S → ℝ | ∀ d, u d ≠ u a → score x (u d) < score x (u a)} := by
  have : {x : S → ℝ | ∀ d, u d ≠ u a → score x (u d) < score x (u a)} =
      ⋂ d, {x | u d ≠ u a → score x (u d) < score x (u a)} := by ext; simp
  rw [this]
  refine isOpen_iInter_of_finite fun d => ?_
  by_cases hd : u d = u a
  · simp [hd]
  · simp only [ne_eq, hd, not_false_eq_true, forall_const]
    exact isOpen_lt (continuous_score _) (continuous_score _)

lemma label_eq [Nonempty A] {Λ : Type*} {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ}
    (hb : Separates u b) (lab : A → Λ) {x y : S → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ a d, neighbors u r a d → lab a ≠ lab d →
      0 < score x (u a - u d) * score y (u a - u d) ∨
      (score x (u a - u d) = 0 ∧ score y (u a - u d) = 0)) :
    lab (pick u r b x) = lab (pick u r b y) := by
  by_contra hne
  -- perturb by b
  have hpos : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ∀ η : ℝ, 0 < η → Positive (x + η • b) := by
    intro x hx η hη i
    have := mul_pos hη (hb.1 i)
    have := hx i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hsign : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t : A × A, neighbors u r t.1 t.2 → lab t.1 ≠ lab t.2 →
      0 < score (x + η • b) (u t.1 - u t.2) * score (y + η • b) (u t.1 - u t.2) := by
    rw [eventually_all]
    rintro ⟨a, d⟩
    by_cases hn : neighbors u r a d ∧ lab a ≠ lab d
    swap
    · filter_upwards with η h1 h2 using absurd ⟨h1, h2⟩ hn
    rcases h a d hn.1 hn.2 with h1 | ⟨h1, h2⟩
    · have hc : Continuous (fun η : ℝ => score (x + η • b) (u a - u d) *
          score (y + η • b) (u a - u d)) :=
        ((continuous_score _).comp (by fun_prop)).mul ((continuous_score _).comp (by fun_prop))
      have := (hc.tendsto' 0 _ rfl).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      filter_upwards [this.eventually (lt_mem_nhds (by simpa using h1))] with η hη _ _ using hη
    · filter_upwards [self_mem_nhdsWithin] with η hη _ _
      have hbn : score b (u a - u d) ≠ 0 := by
        rw [score_sub_right]
        exact sub_ne_zero.mpr (hb.2 _ _ fun h => hn.2 (by
          obtain ⟨-, w, -, h3, h4, -⟩ := hn.1
          rw [retained_inj h3.1 h4.1 h]))
      simp only [score_add_left, score_smul_left, h1, h2, zero_add]
      have := mul_self_pos.mpr (mul_ne_zero (Set.mem_Ioi.mp hη).ne' hbn)
      exact this
  obtain ⟨η, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((pick_eventually r hb x).and (pick_eventually r hb y)).and
    hsign |>.and self_mem_nhdsWithin).exists
  have hη : 0 < η := h4
  set x' := x + η • b with hx'
  set y' := y + η • b with hy'
  have hopen : ∀ (z : S → ℝ), IsOpen {w : S → ℝ | ∀ t : A × A, neighbors u r t.1 t.2 →
      lab t.1 ≠ lab t.2 → 0 < score w (u t.1 - u t.2) * score z (u t.1 - u t.2)} := by
    intro z
    have : {w : S → ℝ | ∀ t : A × A, neighbors u r t.1 t.2 →
        lab t.1 ≠ lab t.2 → 0 < score w (u t.1 - u t.2) * score z (u t.1 - u t.2)} =
        ⋂ t : A × A, ⋂ (_ : neighbors u r t.1 t.2), ⋂ (_ : lab t.1 ≠ lab t.2),
          {w | 0 < score w (u t.1 - u t.2) * score z (u t.1 - u t.2)} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const ((continuous_score _).mul continuous_const)
  obtain ⟨x₁, ⟨⟨hx1, hx2⟩, hx3⟩, y₁, ⟨⟨hy1, hy2⟩, hy3⟩, hreg⟩ := regular_pair u r
    ((isOpen_positive.inter (isOpen_strict u (pick u r b x))).inter (hopen y'))
    ((isOpen_positive.inter (isOpen_strict u (pick u r b y))).inter (hopen y'))
    ⟨x', ⟨hpos x hx η hη, h1⟩, h3⟩
    ⟨y', ⟨hpos y hy η hη, h2⟩, fun t ht1 ht2 => by
      have := h3 t ht1 ht2
      exact mul_self_pos.mpr (right_ne_zero_of_mul this.ne')⟩
  have tx := pick_top r hb (fun i => (hx1 i).le)
  rw [pick_eq r hb (fun i => (hx1 i).le) (pick_retained r hb hx) hx2] at tx
  have ty := pick_top r hb (fun i => (hy1 i).le)
  rw [pick_eq r hb (fun i => (hy1 i).le) (pick_retained r hb hy) hy2] at ty
  obtain ⟨s, hs, a, d, hn, hQa, hQd, ta, td⟩ := crossing hb hx1 hy1 hreg
    (fun a => lab a = lab (pick u r b x)) tx rfl ty (fun h => hne h.symm)
  have hlab : lab a ≠ lab d := fun h => hQd (h ▸ hQa)
  have e1 := hx3 (a, d) hn hlab
  have e2 := hy3 (a, d) hn hlab
  have e3 : score ((1 - s) • x₁ + s • y₁) (u a - u d) = 0 := by
    rw [score_sub_right]; linarith [ta.2 d td.1, td.2 a ta.1]
  simp only [score_add_left, score_smul_left] at e3 e1 e2
  have : 0 < (1 - s) * (score x₁ (u a - u d) * score y' (u a - u d)) +
      s * (score y₁ (u a - u d) * score y' (u a - u d)) := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; simpa using e1
    · have := mul_pos h e2
      have := mul_nonneg (sub_nonneg.mpr hs.2) e1.le
      linarith
  have h0 : (1 - s) * (score x₁ (u a - u d) * score y' (u a - u d)) +
      s * (score y₁ (u a - u d) * score y' (u a - u d)) = 0 := by
    linear_combination score y' (u a - u d) * e3
  linarith

/-! ### Diagonal maps -/

lemma score_mul_left (d x h : S → ℝ) : score (d * x) h = score x (d * h) := by
  unfold score
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring

lemma mul_ne_zero_of_pos {d h : S → ℝ} (hd : Positive d) (hh : h ≠ 0) : d * h ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  exact Function.ne_iff.mpr ⟨i, mul_ne_zero (hd i).ne' hi⟩

lemma diag_const {ι : Type*} [Finite ι] (n : ι → S → ℝ) {d : S → ℝ} (hd : Positive d)
    (H : ∀ a, ∃ c, ∃ l : ℝ, l ≠ 0 ∧ d * n c = l • n a) (a : ι) (i j : S)
    (hi : n a i ≠ 0) (hj : n a j ≠ 0) : d i = d j := by
  have main : ∀ i j : S, (∃ a, n a i ≠ 0 ∧ n a j ≠ 0) → d j ≤ d i := by
    intro i j hne
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ⟨hai, haj⟩, hmax⟩ := Set.exists_max_image {a | n a i ≠ 0 ∧ n a j ≠ 0}
      (fun a => |n a i / n a j|) (Set.toFinite _) hne
    obtain ⟨c, l, hl, hc⟩ := H a
    have ei : d i * n c i = l * n a i := congrFun hc i
    have ej : d j * n c j = l * n a j := congrFun hc j
    have hdi := hd i
    have hdj := hd j
    have ei' : n c i = l * n a i / d i := by field_simp; linarith
    have ej' : n c j = l * n a j / d j := by field_simp; linarith
    have hci : n c i ≠ 0 := by rw [ei']; positivity
    have hcj : n c j ≠ 0 := by rw [ej']; positivity
    have h1 := hmax c ⟨hci, hcj⟩
    have h2 : n c i / n c j = (n a i / n a j) * (d j / d i) := by
      rw [ei', ej']; field_simp
    simp only [h2, abs_mul] at h1
    have h3 : 0 < |n a i / n a j| := abs_pos.mpr (div_ne_zero hai haj)
    have h4 : 1 < |d j / d i| := by
      rw [abs_of_pos (div_pos hdj hdi)]
      exact (one_lt_div hdi).mpr hlt
    nlinarith
  exact le_antisymm (main j i ⟨a, hj, hi⟩) (main i j ⟨a, hi, hj⟩)

lemma lab_const [Nonempty A] {Λ : Type*} {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ}
    (hb : Separates u b) (lab : A → Λ) {d : S → ℝ} (hd : Positive d)
    (H : ∀ a a', neighbors u r a a' → lab a ≠ lab a' → ∀ i j, u a i ≠ u a' i → u a j ≠ u a' j →
      d i = d j) {x : S → ℝ} (hx : ∀ i, 0 ≤ x i) :
    lab (pick u r b x) = lab (pick u r b (d * x)) := by
  refine label_eq hb lab hx (fun i => mul_nonneg (hd i).le (hx i)) fun a a' hn hl => ?_
  have hne : u a ≠ u a' := by
    obtain ⟨h0, w, -, h3, h4, -⟩ := hn
    exact fun h => h0 (retained_inj h3.1 h4.1 h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hD : d * (u a - u a') = d i • (u a - u a') := by
    funext j
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : u a j = u a' j
    · simp [hj]
    · rw [H a a' hn hl i j hi hj]
  rw [score_mul_left, hD, score_smul_right]
  by_cases h0 : score x (u a - u a') = 0
  · right; simp [h0]
  · left
    have := mul_pos (hd i) (mul_self_pos.mpr h0)
    linarith

/-! ### Strict points -/

def Strict [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b x : S → ℝ) : Prop :=
  ∀ d, u d ≠ u (pick u r b x) → score x (u d) < score x (u (pick u r b x))

lemma strict_of_generic [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b x : S → ℝ}
    (h : ∀ a d, u a - u d ≠ 0 → score x (u a - u d) ≠ 0) : Strict u r b x := by
  intro d hd
  refine lt_of_le_of_ne (pick_le u r b x d) fun he => h _ _ (sub_ne_zero.mpr hd) ?_
  rw [score_sub_right, he, sub_self]

lemma strict_nhds [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b x₀ : S → ℝ}
    (hb : Separates u b) (hx : Positive x₀) (hs : Strict u r b x₀) :
    ∀ᶠ x in 𝓝 x₀, Positive x ∧ Strict u r b x ∧ pick u r b x = pick u r b x₀ := by
  filter_upwards [(isOpen_positive.inter (isOpen_strict u (pick u r b x₀))).mem_nhds ⟨hx, hs⟩]
    with x hx'
  have h := pick_eq r hb (fun i => (hx'.1 i).le) (pick_retained r hb fun i => (hx i).le) hx'.2
  refine ⟨hx'.1, ?_, h⟩
  unfold Strict
  rw [h]
  exact hx'.2

lemma positive_mul {d x : S → ℝ} (hd : Positive d) (hx : Positive x) : Positive (d * x) :=
  fun i => mul_pos (hd i) (hx i)

lemma strict_nhds_mul [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b x₀ d : S → ℝ}
    (hb : Separates u b) (hd : Positive d) (hx : Positive x₀) (hs : Strict u r b (d * x₀)) :
    ∀ᶠ x in 𝓝 x₀, Strict u r b (d * x) ∧ pick u r b (d * x) = pick u r b (d * x₀) := by
  have hc : Continuous (fun x : S → ℝ => d * x) := continuous_const.mul continuous_id
  filter_upwards [hc.continuousAt.eventually (strict_nhds hb (positive_mul hd hx) hs)] with x h
  exact h.2

/-- open sets contain points whose images under finitely many diagonal maps are strict -/
lemma exists_strict [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ) {ι : Type*} [Finite ι]
    (D : ι → S → ℝ) (hD : ∀ j, Positive (D j)) {U : Set (S → ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ x ∈ U, ∀ j, Strict u r b (D j * x) := by
  obtain ⟨x, hx, h⟩ := avoid (fun t : ι × A × A => D t.1 * (u t.2.1 - u t.2.2)) hU hne
  refine ⟨x, hx, fun j => strict_of_generic fun a d had => ?_⟩
  rw [score_mul_left]
  exact h (j, a, d) (mul_ne_zero_of_pos (hD j) had)

lemma positive_one : Positive (1 : S → ℝ) := fun _ => one_pos

lemma neighbors_ne {u : A → S → ℝ} {r : A ↪ ℕ} {a d : A} (h : neighbors u r a d) :
    u a - u d ≠ 0 := by
  obtain ⟨h0, w, -, h3, h4, -⟩ := h
  exact sub_ne_zero.mpr fun h => h0 (retained_inj h3.1 h4.1 h)

/-- the relatively open patch, thickened -/
def patch (u : A → S → ℝ) (r : A ↪ ℕ) (a d : A) : Set (S → ℝ) :=
  {x | Positive x ∧ ∀ j, retained u r j → j ≠ a → j ≠ d →
    score x (u j) < score x (u a) ∧ score x (u j) < score x (u d)}

lemma isOpen_patch (u : A → S → ℝ) (r : A ↪ ℕ) (a d : A) : IsOpen (patch u r a d) := by
  have : patch u r a d = {x | Positive x} ∩ ⋂ j, ⋂ (_ : retained u r j), ⋂ (_ : j ≠ a),
      ⋂ (_ : j ≠ d), ({x | score x (u j) < score x (u a)} ∩ {x | score x (u j) < score x (u d)}) := by
    ext x; simp [patch]
  rw [this]
  exact isOpen_positive.inter <| isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      (isOpen_lt (continuous_score _) (continuous_score _)).inter
        (isOpen_lt (continuous_score _) (continuous_score _))

lemma patch_nonempty {u : A → S → ℝ} {r : A ↪ ℕ} {a d : A} (h : neighbors u r a d) :
    ∃ z ∈ patch u r a d, score z (u a - u d) = 0 := by
  obtain ⟨-, z, hz, ha, hd, hj⟩ := h
  have e : score z (u a) = score z (u d) := le_antisymm (hd.2 a ha.1) (ha.2 d hd.1)
  refine ⟨z, ⟨hz, fun j hr h1 h2 => ?_⟩, by rw [score_sub_right, e, sub_self]⟩
  have : score z (u j) < score z (u a) := by
    refine lt_of_le_of_ne (ha.2 j hr) fun he => ?_
    rcases hj j ⟨hr, fun k hk => he ▸ ha.2 k hk⟩ with h | h
    · exact h1 h
    · exact h2 h
  exact ⟨this, e ▸ this⟩

/-- in the thickened patch the sign of the tie equation decides -/
lemma patch_pick [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ} (hb : Separates u b)
    {a d : A} (h : neighbors u r a d) {x : S → ℝ} (hx : x ∈ patch u r a d)
    (hs : 0 < score x (u a - u d)) : pick u r b x = a := by
  have hp := pick_top r hb fun i => (hx.1 i).le
  have ha : retained u r a := by obtain ⟨-, w, -, h3, h4, -⟩ := h; exact h3.1
  rw [score_sub_right] at hs
  by_contra hne
  have h1 := hp.2 a ha
  by_cases hd : pick u r b x = d
  · rw [hd] at h1; linarith
  · have := (hx.2 _ hp.1 hne hd).1; linarith

lemma patch_symm {u : A → S → ℝ} {r : A ↪ ℕ} {a d : A} {x : S → ℝ} (h : x ∈ patch u r a d) :
    x ∈ patch u r d a :=
  ⟨h.1, fun j h1 h2 h3 => (h.2 j h1 h3 h2).symm⟩

lemma const_of_lab [Nonempty A] {Λ : Type*} {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ}
    (hb : Separates u b) (lab : A → Λ) {d : S → ℝ} (hd : Positive d)
    (H : ∀ x, Positive x → Strict u r b x → Strict u r b (d * x) →
      lab (pick u r b x) = lab (pick u r b (d * x))) :
    ∀ a a', neighbors u r a a' → lab a ≠ lab a' → ∀ i j, u a i ≠ u a' i → u a j ≠ u a' j →
      d i = d j := by
  let ι := {t : A × A // neighbors u r t.1 t.2 ∧ lab t.1 ≠ lab t.2}
  let n : ι → S → ℝ := fun t => u t.1.1 - u t.1.2
  suffices hs : ∀ t : ι, ∃ c, ∃ l : ℝ, l ≠ 0 ∧ d * n c = l • n t by
    intro a a' hn hl i j hi hj
    exact diag_const n hd hs ⟨(a, a'), hn, hl⟩ i j (sub_ne_zero.mpr hi) (sub_ne_zero.mpr hj)
  rintro ⟨⟨a, a'⟩, hn, hl⟩
  simp only at hn hl
  by_contra hcon
  have hcon' : ∀ c : ι, ¬ ∃ l : ℝ, d * n c = l • (u a - u a') := by
    rintro c ⟨l, h⟩
    refine hcon ⟨c, l, ?_, h⟩
    rintro rfl
    exact mul_ne_zero_of_pos hd (neighbors_ne c.2.1) (by rw [h, zero_smul])
  have hh := neighbors_ne hn
  obtain ⟨z, hz, hz0⟩ := patch_nonempty hn
  obtain ⟨x, hx, hx0, hxn⟩ := avoid_plane hh (fun c => d * n c) (isOpen_patch u r a a') hz hz0
  have hxn' : ∀ c, score (d * x) (n c) ≠ 0 := fun c => by
    rw [score_mul_left]; exact hxn c (hcon' c)
  -- the common neighbourhood
  let V : Set (S → ℝ) := patch u r a a' ∩
    ⋂ c : ι, {y | 0 < score (d * y) (n c) * score (d * x) (n c)}
  have hV : IsOpen V := by
    refine (isOpen_patch u r a a').inter (isOpen_iInter_of_finite fun c => ?_)
    have : Continuous (fun y : S → ℝ => score (d * y) (n c)) :=
      (continuous_score _).comp (continuous_const.mul continuous_id)
    exact isOpen_lt continuous_const (this.mul continuous_const)
  have hxV : x ∈ V := ⟨hx, Set.mem_iInter.mpr fun c => mul_self_pos.mpr (hxn' c)⟩
  have hline : Tendsto (fun t : ℝ => x + t • (u a - u a')) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • (u a - u a')) := by fun_prop
    exact this.tendsto' 0 x (by simp)
  have hev := hline.eventually (hV.mem_nhds hxV)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  obtain ⟨t', ht', ht0'⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
    self_mem_nhdsWithin).exists
  have hpos := score_self_pos hh
  have get : ∀ (σ : ℝ) (y₀ : S → ℝ), y₀ ∈ V → 0 < σ * score y₀ (u a - u a') →
      ∃ y ∈ V, 0 < σ * score y (u a - u a') ∧ Strict u r b y ∧ Strict u r b (d * y) := by
    intro σ y₀ h1 h2
    obtain ⟨y, hy, hys⟩ := exists_strict u r b (fun j : Bool => cond j d 1)
      (by rintro (_ | _); exacts [positive_one, hd])
      (hV.inter (isOpen_lt continuous_const (continuous_const.mul (continuous_score (u a - u a')))))
      ⟨y₀, h1, h2⟩
    exact ⟨y, hy.1, hy.2, by simpa using hys false, by simpa using hys true⟩
  obtain ⟨y, hyV, hy0, hy1, hy2⟩ := get 1 _ ht (by
    rw [score_add_left, score_smul_left, hx0]
    have := mul_pos (Set.mem_Ioi.mp ht0) hpos
    linarith)
  obtain ⟨y', hyV', hy0', hy1', hy2'⟩ := get (-1) _ ht' (by
    rw [score_add_left, score_smul_left, hx0]
    have := mul_neg_of_neg_of_pos (Set.mem_Iio.mp ht0') hpos
    linarith)
  have p1 : pick u r b y = a := patch_pick hb hn hyV.1 (by linarith)
  have p2 : pick u r b y' = a' := patch_pick hb (neighbors_symm hn) (patch_symm hyV'.1) (by
    rw [score_sub_right] at hy0' ⊢; linarith)
  have e1 := H y hyV.1.1 hy1 hy2
  have e2 := H y' hyV'.1.1 hy1' hy2'
  have e3 : lab (pick u r b (d * y)) = lab (pick u r b (d * y')) := by
    refine label_eq hb lab (fun i => (positive_mul hd hyV.1.1 i).le)
      (fun i => (positive_mul hd hyV'.1.1 i).le) fun c c' hc hc' => Or.inl ?_
    have q1 : 0 < score (d * y) (n ⟨(c, c'), hc, hc'⟩) * score (d * x) (n ⟨(c, c'), hc, hc'⟩) :=
      Set.mem_iInter.mp hyV.2 ⟨(c, c'), hc, hc'⟩
    have q2 : 0 < score (d * y') (n ⟨(c, c'), hc, hc'⟩) * score (d * x) (n ⟨(c, c'), hc, hc'⟩) :=
      Set.mem_iInter.mp hyV'.2 ⟨(c, c'), hc, hc'⟩
    change 0 < score (d * y) (n ⟨(c, c'), hc, hc'⟩) * score (d * y') (n ⟨(c, c'), hc, hc'⟩)
    have q3 := mul_pos q1 q2
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonneg (neg_nonneg.mpr hneg) (mul_self_nonneg (score (d * x) (n ⟨(c, c'), hc, hc'⟩)))]
  rw [p1] at e1
  rw [p2] at e2
  exact hl (e1.trans (e3.trans e2.symm))

/-! ### Law differences and three messages -/

lemma prob_le_one (K : Kernel S R) (i : S) (z : R) : K.prob i z ≤ 1 := by
  rw [← K.total i]
  exact Finset.single_le_sum (f := K.prob i) (fun r _ => K.nonneg i r) (Finset.mem_univ z)

lemma kernel_ext {K L : Kernel S R} (h : K.prob = L.prob) : K = L := by
  cases K; cases L; simp only at h; subst h; rfl

def ratio (p q : Prior S) : S → ℝ := fun i => q.mass i / p.mass i

lemma ratio_pos (p q : Prior S) : Positive (ratio p q) := fun i => div_pos (q.pos i) (p.pos i)

lemma weights_ratio (p q : Prior S) {m : ℕ} (E : Kernel S (Fin m)) (t : Fin m) :
    weights q E t = ratio p q * weights p E t := by
  funext i
  have := (p.pos i).ne'
  simp only [weights, ratio, Pi.mul_apply]
  field_simp

lemma weights_nonneg (p : Prior S) {m : ℕ} (E : Kernel S (Fin m)) (t : Fin m) (i : S) :
    0 ≤ weights p E t i := mul_nonneg (p.pos i).le (E.nonneg i t)

def diffMat [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ) (K : A → Kernel S R)
    (d x : S → ℝ) (i : S) (z : R) : ℝ :=
  (K (pick u r b x)).prob i z - (K (pick u r b (d * x))).prob i z

lemma law_sub [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ) (K : A → Kernel S R)
    (p q : Prior S) {m : ℕ} (E : Kernel S (Fin m)) (z : R) :
    law u r b K p p E z - law u r b K p q E z =
      ∑ t, ∑ i, weights p E t i * diffMat u r b K (ratio p q) (weights p E t) i z := by
  simp only [law, diffMat, ← weights_ratio, mul_sub, Finset.sum_sub_distrib]

lemma two_points [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ} (K : A → Kernel S R)
    {d x₀ : S → ℝ} (hd : Positive d) (hx : Positive x₀)
    (h1 : Strict u r b x₀) (h2 : Strict u r b (d * x₀))
    (hne : K (pick u r b x₀) ≠ K (pick u r b (d * x₀))) :
    ∃ x y, (Positive x ∧ Strict u r b x ∧ Strict u r b (d * x)) ∧
      (Positive y ∧ Strict u r b y ∧ Strict u r b (d * y)) ∧
      diffMat u r b K d x ≠ diffMat u r b K d y := by
  by_contra hcon
  have hall : ∀ y, Positive y → Strict u r b y → Strict u r b (d * y) →
      diffMat u r b K d y = diffMat u r b K d x₀ := by
    intro y a1 a2 a3
    by_contra h
    exact hcon ⟨y, x₀, ⟨a1, a2, a3⟩, ⟨hx, h1, h2⟩, h⟩
  obtain ⟨i, z, hB⟩ : ∃ i z, diffMat u r b K d x₀ i z ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (kernel_ext (by funext i z; exact sub_eq_zero.mp (h i z)))
  set B := diffMat u r b K d x₀ i z
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |B|)
  have hB' : 0 < |B| := abs_pos.mpr hB
  rw [div_lt_iff₀ hB'] at hN
  have hpow : ∀ j : ℕ, Positive (d ^ j) := fun j i => pow_pos (hd i) j
  obtain ⟨x, hxp, hxs⟩ := exists_strict u r b (fun j : Fin (N + 1) => d ^ (j : ℕ))
    (fun j => hpow j) isOpen_positive ⟨x₀, hx⟩
  let F : ℕ → ℝ := fun j => (K (pick u r b (d ^ j * x))).prob i z
  have hstep : ∀ j < N, F j - F (j + 1) = B := by
    intro j hj
    have e : d * (d ^ j * x) = d ^ (j + 1) * x := by ring
    have := hall (d ^ j * x) (positive_mul (hpow j) hxp) (hxs ⟨j, by omega⟩)
      (by rw [e]; exact hxs ⟨j + 1, by omega⟩)
    have := congrFun (congrFun this i) z
    simp only [diffMat, e] at this
    exact this
  have hsum : ∀ j ≤ N, F 0 - F j = j * B := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := hstep j (by omega)
      push_cast; linarith
  have h3 := hsum N le_rfl
  have h4 : |F 0 - F N| ≤ 1 := by
    have a1 := (K (pick u r b (d ^ 0 * x))).nonneg i z
    have a2 := prob_le_one (K (pick u r b (d ^ 0 * x))) i z
    have a3 := (K (pick u r b (d ^ N * x))).nonneg i z
    have a4 := prob_le_one (K (pick u r b (d ^ N * x))) i z
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [h3, abs_mul, Nat.abs_cast] at h4
  linarith

lemma strict_smul [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b x : S → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Strict u r b x) : Strict u r b (c • x) := by
  intro d hd
  rw [pick_smul r x hc] at hd ⊢
  rw [score_smul_left, score_smul_left]
  exact mul_lt_mul_of_pos_left (h d hd) hc

def kernel3 (p : Prior S) (x y : S → ℝ) (hx : Positive x) (hy : Positive y)
    (h : ∀ i, x i + y i < p.mass i) : Kernel S (Fin 3) where
  prob := threeMessages p x y
  nonneg i t := by
    have h1 := hx i
    have h2 := hy i
    have h3 := h i
    have h4 := p.pos i
    fin_cases t
    · exact div_nonneg h1.le h4.le
    · exact div_nonneg h2.le h4.le
    · exact div_nonneg (by linarith) h4.le
  total i := by
    have h4 := (p.pos i).ne'
    simp only [threeMessages, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    field_simp; ring

lemma diffMat_nhds [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ}
    (hb : Separates u b) (K : A → Kernel S R) {d x₀ : S → ℝ} (hd : Positive d)
    (h : Positive x₀ ∧ Strict u r b x₀ ∧ Strict u r b (d * x₀)) :
    ∀ᶠ x in 𝓝 x₀, (Positive x ∧ Strict u r b x ∧ Strict u r b (d * x)) ∧
      diffMat u r b K d x = diffMat u r b K d x₀ := by
  filter_upwards [strict_nhds hb h.1 h.2.1, strict_nhds_mul hb hd h.1 h.2.2] with x h1 h2
  refine ⟨⟨h1.1, h1.2.1, h2.1⟩, ?_⟩
  funext i z
  simp only [diffMat, h1.2.2, h2.2]

lemma three_core [Nonempty A] {u : A → S → ℝ} {r : A ↪ ℕ} {b : S → ℝ}
    (hb : Separates u b) (K : A → Kernel S R) (p q : Prior S) {x₀ y₀ : S → ℝ}
    (hx : Positive x₀ ∧ Strict u r b x₀ ∧ Strict u r b (ratio p q * x₀))
    (hy : Positive y₀ ∧ Strict u r b y₀ ∧ Strict u r b (ratio p q * y₀))
    (hne : diffMat u r b K (ratio p q) x₀ ≠ diffMat u r b K (ratio p q) y₀) :
    ∃ (x y : S → ℝ) (E : Kernel S (Fin 3)), Positive x ∧ Positive y ∧
      (∀ i, x i + y i < p.mass i) ∧ E.prob = threeMessages p x y ∧
      law u r b K p p E ≠ law u r b K p q E := by
  set d := ratio p q with hdef
  have hd : Positive d := ratio_pos p q
  -- scaling
  obtain ⟨c, hc1, hc0⟩ : ∃ c : ℝ, Positive (p.mass - c • x₀ - c • y₀) ∧ c ∈ Set.Ioi (0 : ℝ) := by
    have hc : Continuous (fun c : ℝ => p.mass - c • x₀ - c • y₀) := by fun_prop
    have := (hc.tendsto' 0 p.mass (by simp)).eventually (isOpen_positive.mem_nhds p.pos)
    exact ((this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have hc0' : 0 < c := hc0
  have scale : ∀ x, (Positive x ∧ Strict u r b x ∧ Strict u r b (d * x)) →
      (Positive (c • x) ∧ Strict u r b (c • x) ∧ Strict u r b (d * (c • x))) ∧
      diffMat u r b K d (c • x) = diffMat u r b K d x := by
    intro x h
    have e : d * (c • x) = c • (d * x) := mul_smul_comm _ _ _
    refine ⟨⟨fun i => mul_pos hc0' (h.1 i), strict_smul hc0' h.2.1, ?_⟩, ?_⟩
    · rw [e]; exact strict_smul hc0' h.2.2
    · funext i z; simp only [diffMat, e, pick_smul r _ hc0']
  obtain ⟨hx1, ex⟩ := scale x₀ hx
  obtain ⟨hy1, ey⟩ := scale y₀ hy
  rw [← ex, ← ey] at hne
  generalize c • x₀ = x₁ at *
  generalize c • y₀ = y₁ at *
  -- make the third vector strict
  obtain ⟨x₂, ⟨hx2, ex2⟩, hz2⟩ : ∃ x₂, ((Positive x₂ ∧ Strict u r b x₂ ∧ Strict u r b (d * x₂)) ∧
      diffMat u r b K d x₂ = diffMat u r b K d x₁) ∧ (Positive (p.mass - x₂ - y₁) ∧
        Strict u r b (p.mass - x₂ - y₁) ∧ Strict u r b (d * (p.mass - x₂ - y₁))) := by
    have hm : Continuous (fun z : S → ℝ => p.mass - z - y₁) := by fun_prop
    have h1 := (hm.tendsto' (p.mass - x₁ - y₁) x₁ (by abel)).eventually (diffMat_nhds hb K hd hx1)
    obtain ⟨U, hU, hUo, hUm⟩ := eventually_nhds_iff.mp h1
    obtain ⟨z, hz, hzs⟩ := exists_strict u r b (fun j : Bool => cond j d 1)
      (by rintro (_ | _); exacts [positive_one, hd])
      (hUo.inter isOpen_positive) ⟨_, hUm, hc1⟩
    refine ⟨p.mass - z - y₁, hU z hz.1, ?_⟩
    have e : p.mass - (p.mass - z - y₁) - y₁ = z := by abel
    rw [e]
    exact ⟨hz.2, by simpa using hzs false, by simpa using hzs true⟩
  rw [← ex2] at hne
  by_contra hcon
  set X := diffMat u r b K d x₂
  set Y := diffMat u r b K d y₁
  set Z := diffMat u r b K d (p.mass - x₂ - y₁)
  let Φ : (S → ℝ) × (S → ℝ) → R → ℝ := fun w k =>
    ∑ i, (w.1 i * X i k + w.2 i * Y i k + (p.mass i - w.1 i - w.2 i) * Z i k)
  have hΦ : ∀ᶠ w in 𝓝 (x₂, y₁), ∀ k, Φ w k = 0 := by
    have c3 : Continuous (fun w : (S → ℝ) × (S → ℝ) => p.mass - w.1 - w.2) := by fun_prop
    filter_upwards [(continuous_fst.tendsto (x₂, y₁)).eventually (diffMat_nhds hb K hd hx2),
      (continuous_snd.tendsto (x₂, y₁)).eventually (diffMat_nhds hb K hd hy1),
      (c3.tendsto (x₂, y₁)).eventually (diffMat_nhds hb K hd hz2)] with w h1 h2 h3 k
    have hlt : ∀ i, w.1 i + w.2 i < p.mass i := fun i => by
      have := h3.1.1 i
      simp only [Pi.sub_apply] at this; linarith
    let E := kernel3 p w.1 w.2 h1.1.1 h2.1.1 hlt
    have hlaw : law u r b K p p E = law u r b K p q E := by
      by_contra h
      exact hcon ⟨w.1, w.2, E, h1.1.1, h2.1.1, hlt, rfl, h⟩
    have h0 := law_sub u r b K p q E k
    rw [hlaw, sub_self, Fin.sum_univ_three] at h0
    have w0 : weights p E 0 = w.1 := by
      funext i
      have := (p.pos i).ne'
      change p.mass i * (w.1 i / p.mass i) = _
      field_simp
    have w1 : weights p E 1 = w.2 := by
      funext i
      have := (p.pos i).ne'
      change p.mass i * (w.2 i / p.mass i) = _
      field_simp
    have w2 : weights p E 2 = p.mass - w.1 - w.2 := by
      funext i
      have := (p.pos i).ne'
      change p.mass i * ((p.mass i - w.1 i - w.2 i) / p.mass i) = p.mass i - w.1 i - w.2 i
      field_simp
    rw [w0, w1, w2, ← hdef, h1.2, h2.2, h3.2, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib] at h0
    exact h0.symm
  have h0 : ∀ k, Φ (x₂, y₁) k = 0 := hΦ.self_of_nhds
  have hXZ : ∀ i k, X i k = Z i k := by
    intro i k
    have hc : Continuous (fun t : ℝ => (x₂ + t • Pi.single i (1 : ℝ), y₁)) := by fun_prop
    have := (hc.tendsto' 0 (x₂, y₁) (by simp)).eventually hΦ
    obtain ⟨t, ht, ht0⟩ := ((this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
    have e : Φ (x₂ + t • Pi.single i (1 : ℝ), y₁) k - Φ (x₂, y₁) k =
        ∑ j, if j = i then t * (X j k - Z j k) else 0 := by
      simp only [Φ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst h; simp; ring
      · simp [h]
    rw [ht k, h0 k] at e
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero] at e
    have := (mul_eq_zero.mp e.symm).resolve_left (Set.mem_Ioi.mp ht0).ne'
    linarith
  have hYZ : ∀ i k, Y i k = Z i k := by
    intro i k
    have hc : Continuous (fun t : ℝ => (x₂, y₁ + t • Pi.single i (1 : ℝ))) := by fun_prop
    have := (hc.tendsto' 0 (x₂, y₁) (by simp)).eventually hΦ
    obtain ⟨t, ht, ht0⟩ := ((this.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
      self_mem_nhdsWithin).exists
    have e : Φ (x₂, y₁ + t • Pi.single i (1 : ℝ)) k - Φ (x₂, y₁) k =
        ∑ j, if j = i then t * (Y j k - Z j k) else 0 := by
      simp only [Φ]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j = i
      · subst h; simp; ring
      · simp [h]
    rw [ht k, h0 k] at e
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero] at e
    have := (mul_eq_zero.mp e.symm).resolve_left (Set.mem_Ioi.mp ht0).ne'
    linarith
  exact hne (by funext i k; rw [hXZ, hYZ])

lemma three_aux [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (K : A → Kernel S R) (p q : Prior S)
    (h : ¬ constantOnGroups u r K p q) :
    ∃ (x y : S → ℝ) (E : Kernel S (Fin 3)), Positive x ∧ Positive y ∧
      (∀ i, x i + y i < p.mass i) ∧ E.prob = threeMessages p x y ∧
      law u r b K p p E ≠ law u r b K p q E := by
  by_cases H : ∀ x, Positive x → Strict u r b x → Strict u r b (ratio p q * x) →
      K (pick u r b x) = K (pick u r b (ratio p q * x))
  · exfalso
    apply h
    have hc := const_of_lab hb K (ratio_pos p q) H
    intro i j hij
    induction hij with
    | refl => rfl
    | tail _ hl ih =>
      obtain ⟨-, a, a', hn, hk, h1, h2⟩ := hl
      exact ih.trans (hc a a' hn hk _ _ h1 h2)
  · push Not at H
    obtain ⟨x₀, h1, h2, h3, h4⟩ := H
    obtain ⟨x, y, hx, hy, hne⟩ := two_points K (ratio_pos p q) h1 h2 h3 h4
    exact three_core hb K p q hx hy hne

theorem hidden_iff [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (K : A → Kernel S R) (p q : Prior S) :
    (∀ (m : ℕ) (E : Kernel S (Fin m)), law u r b K p p E = law u r b K p q E) ↔
      constantOnGroups u r K p q := by
  constructor
  · intro h
    by_contra hcon
    obtain ⟨x, y, E, -, -, -, -, hE⟩ := three_aux u r b hb K p q hcon
    exact hE (h 3 E)
  · intro h m E
    funext z
    rw [← sub_eq_zero, law_sub]
    refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun i _ => ?_
    have := lab_const hb K (ratio_pos p q) (fun a a' hn hl i j hi hj => by
      by_cases hij : i = j
      · rw [hij]
      · exact h i j (Relation.ReflTransGen.single ⟨hij, a, a', hn, hl, hi, hj⟩))
      (weights_nonneg p E t)
    simp only [diffMat]
    rw [← this, sub_self, mul_zero]

theorem three_suffice [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (K : A → Kernel S R) (p q : Prior S)
    (h : ¬ constantOnGroups u r K p q) :
    ∃ (x y : S → ℝ) (E : Kernel S (Fin 3)), Positive x ∧ Positive y ∧
      (∀ i, x i + y i < p.mass i) ∧ E.prob = threeMessages p x y ∧
      law u r b K p p E ≠ law u r b K p q E :=
  three_aux u r b hb K p q h

/-- Left means stop, right means buy and use a rule on the reports. -/
abbrev Plan (A Y : Type) := Sum A (Y → A)

def gross (u : A → S → ℝ) (T : Kernel S Y) (f : Y → A) (i : S) : ℝ :=
  ∑ y, T.prob i y * u (f y) i

def net (u : A → S → ℝ) (T : Kernel S Y) (c : ℝ) : Plan A Y → S → ℝ
  | .inl a => u a
  | .inr f => fun i => gross u T f i - c

def value [Nonempty A] (u : A → S → ℝ) (T : Kernel S Y) : ℝ :=
  sSup {v : ℝ | ∃ x, Simplex x ∧ v =
    Finset.univ.sup' Finset.univ_nonempty (fun f => score x (gross u T f)) -
    Finset.univ.sup' Finset.univ_nonempty (fun a => score x (u a))}

def exceptions (u : A → S → ℝ) (T : Kernel S Y) : Finset ℝ :=
  (Finset.univ : Finset ((Y → A) × A × S)).image
    (fun z => gross u T z.1 z.2.2 - u z.2.1 z.2.2)

def plane (h : S → ℝ) : Set (S → ℝ) := {x | score x h = 0}

/-- Count distinct hyperplanes as sets, including neither orientation nor multiplicity. -/
def switches (u : A → S → ℝ) (T : Kernel S Y) (c : ℝ) (r : Plan A Y ↪ ℕ) :
    Finset (Set (S → ℝ)) :=
  let v := net u T c
  ((Finset.univ : Finset ((Y → A) × A)).filter
    (fun z => neighbors v r (.inr z.1) (.inl z.2))).image
      (fun z => plane (v (.inr z.1) - v (.inl z.2)))

def purchase : Plan A Y → ℝ
  | .inl _ => 0
  | .inr _ => 1

def rate [Nonempty A] (u : A → S → ℝ) (T : Kernel S Y) (c : ℝ)
    (r : Plan A Y ↪ ℕ) (b : S → ℝ) (p q : Prior S) {m : ℕ}
    (E : Kernel S (Fin m)) : ℝ :=
  ∑ t, (∑ i, weights p E t i) * purchase (pick (net u T c) r b (weights q E t))

def tv (p q : Prior S) : ℝ := (∑ i, |p.mass i - q.mass i|) / 2

/-! ### Points in general position on a hyperplane -/

lemma parallel_of_ker {h k : S → ℝ} (hh : h ≠ 0)
    (H : ∀ z, score z h = 0 → score z k = 0) : ∃ c : ℝ, k = c • h := by
  have hs := score_self_pos hh
  refine ⟨score k h / score h h, ?_⟩
  set c := score k h / score h h with hc
  have h1 : score (k - c • h) h = 0 := by
    rw [score_sub_left, score_smul_left, hc]; field_simp; ring
  have h2 := H _ h1
  by_contra hne
  have h3 := score_self_pos (sub_ne_zero.mpr hne)
  rw [score_sub_right, score_smul_right, h1, h2] at h3
  simp at h3

def scoreL (h : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun x := score x h
  map_add' x y := score_add_left x y h
  map_smul' c x := score_smul_left c x h

lemma exists_normal (W : Submodule ℝ (S → ℝ)) (hW : W ≠ ⊤) :
    ∃ g : S → ℝ, g ≠ 0 ∧ ∀ w ∈ W, score w g = 0 := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hW)
  have e : ∀ w, f w = score w (fun i => f (fun j => if i = j then 1 else 0)) := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w]
    simp [score]
  refine ⟨_, ?_, fun w hw => (e w).symm.trans (hle hw)⟩
  intro h0
  apply hf
  refine LinearMap.ext fun w => ?_
  rw [e w, h0, score_zero_right]; rfl

lemma exists_normal_off {h : S → ℝ} (hh : h ≠ 0) (x : ℕ → S → ℝ) (J : Finset ℕ)
    (hJ : J.card + 1 < Fintype.card S) :
    ∃ g : S → ℝ, (¬ ∃ c : ℝ, g = c • h) ∧ ∀ w ∈ Submodule.span ℝ (x '' (J : Set ℕ)), score w g = 0 := by
  have h1 : Module.finrank ℝ (Submodule.span ℝ (((insert h (J.image x)) : Finset (S → ℝ)) : Set (S → ℝ)))
      < Fintype.card S := by
    refine lt_of_le_of_lt (finrank_span_finset_le_card _) (lt_of_le_of_lt (Finset.card_insert_le _ _) ?_)
    have := Finset.card_image_le (s := J) (f := x)
    omega
  obtain ⟨g, hg, hgW⟩ := exists_normal (Submodule.span ℝ
      (((insert h (J.image x)) : Finset (S → ℝ)) : Set (S → ℝ))) (by
    intro h0
    rw [h0, finrank_top, Module.finrank_pi] at h1
    exact lt_irrefl _ h1)
  refine ⟨g, ?_, fun w hw => hgW w (Submodule.span_mono (by simp) hw)⟩
  rintro ⟨c, rfl⟩
  have h2 := hgW h (Submodule.subset_span (by simp))
  rw [score_smul_right] at h2
  have : c = 0 := (mul_eq_zero.mp h2).resolve_right (score_self_pos hh).ne'
  exact hg (by rw [this, zero_smul])

lemma general_position {h : S → ℝ} (hh : h ≠ 0) {U : Set (S → ℝ)} (hU : IsOpen U)
    {z : S → ℝ} (hz : z ∈ U) (hz0 : score z h = 0) (M : ℕ) :
    ∃ x : ℕ → S → ℝ, (∀ j < M, x j ∈ U ∧ score (x j) h = 0) ∧
      ∀ I : Finset ℕ, (∀ j ∈ I, j < M) → I.card < Fintype.card S →
        LinearIndepOn ℝ x (I : Set ℕ) := by
  induction M with
  | zero =>
    refine ⟨fun _ => z, by simp, fun I hI _ => ?_⟩
    have : I = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => absurd (hI j hj) (by omega)
    subst this
    simp
  | succ M ih =>
    obtain ⟨x, hx, hind⟩ := ih
    let g : {J // J ∈ (Finset.range M).powerset} → S → ℝ := fun J =>
      if hJ : J.1.card + 1 < Fintype.card S then (exists_normal_off hh x J.1 hJ).choose else 0
    obtain ⟨y, hy, hy0, hyg⟩ := avoid_plane hh g hU hz hz0
    refine ⟨Function.update x M y, ?_, ?_⟩
    · intro j hj
      by_cases h1 : j = M
      · subst h1; simp [hy, hy0]
      · rw [Function.update_of_ne h1]; exact hx j (by omega)
    · intro I hI hcard
      have hcongr : ∀ J : Finset ℕ, M ∉ J → Set.EqOn x (Function.update x M y) (J : Set ℕ) := by
        intro J hJ j hj
        rw [Function.update_of_ne]
        rintro rfl; exact hJ hj
      by_cases hM : M ∈ I
      · have hJ : ∀ j ∈ I.erase M, j < M := fun j hj => by
          have h1 := Finset.ne_of_mem_erase hj
          have h2 := hI j (Finset.mem_of_mem_erase hj)
          omega
        have hcJ : (I.erase M).card + 1 = I.card := Finset.card_erase_add_one hM
        rw [← Finset.insert_erase hM, Finset.coe_insert]
        have hnot : M ∉ I.erase M := Finset.notMem_erase M I
        refine (linearIndepOn_insert (by simp)).mpr ⟨?_, ?_⟩
        · exact (hind _ hJ (by omega)).congr (hcongr _ hnot)
        · rw [Function.update_self, ← (hcongr _ hnot).image_eq]
          intro hmem
          have hJ' : (I.erase M).card + 1 < Fintype.card S := by omega
          have hsp := (exists_normal_off hh x _ hJ').choose_spec
          have := hyg ⟨I.erase M, by
            rw [Finset.mem_powerset]; intro j hj; exact Finset.mem_range.mpr (hJ j hj)⟩
          simp only [g, hJ', dite_eq_left] at this
          exact this hsp.1 (hsp.2 y hmem)
      · exact (hind I (fun j hj => by
          have h1 := hI j hj
          have h2 : j ≠ M := by rintro rfl; exact hM hj
          omega) hcard).congr (hcongr I hM)

lemma parallel_of_indep [Nonempty S] {h k : S → ℝ} (hh : h ≠ 0) (x : ℕ → S → ℝ) (I : Finset ℕ)
    (hI : I.card = Fintype.card S - 1) (hind : LinearIndepOn ℝ x (I : Set ℕ))
    (h1 : ∀ j ∈ I, score (x j) h = 0) (h2 : ∀ j ∈ I, score (x j) k = 0) :
    ∃ c : ℝ, k = c • h := by
  have hpos : 0 < Fintype.card S := Fintype.card_pos
  let W := Submodule.span ℝ (Set.range fun i : (I : Set ℕ) => x i)
  have hW : Module.finrank ℝ W = Fintype.card S - 1 := by
    have := finrank_span_eq_card (R := ℝ) (b := fun i : (I : Set ℕ) => x i) hind
    rw [this, ← hI]; simp
  have hle : ∀ g : S → ℝ, (∀ j ∈ I, score (x j) g = 0) → W ≤ LinearMap.ker (scoreL g) := by
    intro g hg
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    exact hg j hj
  have hker : LinearMap.ker (scoreL h) ≠ ⊤ := by
    intro h0
    have : h ∈ LinearMap.ker (scoreL h) := by rw [h0]; trivial
    exact (score_self_pos hh).ne' this
  have hlt := Submodule.finrank_lt hker
  rw [Module.finrank_pi] at hlt
  have heq : W = LinearMap.ker (scoreL h) :=
    Submodule.eq_of_le_of_finrank_le (hle h h1) (by rw [hW]; omega)
  refine parallel_of_ker hh fun z hz => ?_
  have : z ∈ W := by rw [heq]; exact hz
  exact hle k h2 this

/-! ### The limit argument -/

lemma detect [Nonempty S] (p : Prior S) {ι : Type} [Fintype ι] [Nonempty ι] (h : ι → S → ℝ)
    (hne : ∀ k i, h k i ≠ 0) (g : (S → ℝ) → ℝ)
    (crit : ∀ x y, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ k, 0 < score x (h k) * score y (h k)) → g x = g y)
    (M : ℕ) (hM : Fintype.card ι * (Fintype.card S - 2) < M) (x : ι → ℕ → S → ℝ)
    (hx0 : ∀ k, ∀ j < M, score (x k j) (h k) = 0)
    (hind : ∀ k, ∀ I : Finset ℕ, (∀ j ∈ I, j < M) → I.card < Fintype.card S →
        LinearIndepOn ℝ (x k) (I : Set ℕ))
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ∀ j : Fin M,
      Positive (x k j + t • h k) ∧ Positive (x k j - t • h k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : Prior S, ε ≤ tv p q → ∃ k, ∃ j : Fin M,
      g (ratio p q * (x k j + t • h k)) ≠ 1 ∨ g (ratio p q * (x k j - t • h k)) ≠ 0 := by
  by_contra hcon
  let bad : Set ℝ := {t | ∃ q : Prior S, ε ≤ tv p q ∧ ∀ k, ∀ j : Fin M,
      g (ratio p q * (x k j + t • h k)) = 1 ∧ g (ratio p q * (x k j - t • h k)) = 0}
  have hfr : ∃ᶠ t in 𝓝[>] (0 : ℝ), t ∈ bad := by
    refine (not_eventually.mp hcon).mono fun t ht => ?_
    push Not at ht
    exact ht
  have hnb : (𝓝[>] (0 : ℝ) ⊓ 𝓟 bad).NeBot := frequently_mem_iff_neBot.mp hfr
  let G : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ) ⊓ 𝓟 bad)
  have hG : (G : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) ⊓ 𝓟 bad := Ultrafilter.of_le _
  have hG1 : (G : Filter ℝ) ≤ 𝓝[>] (0 : ℝ) := hG.trans inf_le_left
  have hG2 : ∀ᶠ t in (G : Filter ℝ), t ∈ bad :=
    (hG.trans inf_le_right) (mem_principal_self bad)
  have : Nonempty (Prior S) := ⟨p⟩
  obtain ⟨Q, hQ⟩ := hG2.choice
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_stdSimplex ℝ S).ultrafilter_le_nhds
    (G.map fun t => (Q t).mass) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
      exact Filter.univ_mem' fun t => ⟨fun i => ((Q t).pos i).le, (Q t).total⟩)
  have hQl : Tendsto (fun t => (Q t).mass) G (𝓝 qs) := hlim
  have ht0 : Tendsto (fun t : ℝ => t) G (𝓝 0) := hG1.trans nhdsWithin_le_nhds
  let D : S → ℝ := fun i => qs i / p.mass i
  have hD0 : ∀ i, 0 ≤ D i := fun i => div_nonneg (hqs.1 i) (p.pos i).le
  have hDl : Tendsto (fun t => ratio p (Q t)) G (𝓝 D) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    exact ((tendsto_pi_nhds.mp hQl) i).div_const _
  -- every image of a centre lies on some plane
  have hon : ∀ k, ∀ j : Fin M, ∃ k', score (D * x k j) (h k') = 0 := by
    intro k j
    by_contra hno
    push Not at hno
    have hl : ∀ σ : ℝ, Tendsto (fun t : ℝ => ratio p (Q t) * (x k j + (σ * t) • h k)) G
        (𝓝 (D * x k j)) := by
      intro σ
      have h1 : Continuous (fun t : ℝ => x k j + (σ * t) • h k) := by fun_prop
      exact hDl.mul ((h1.tendsto' 0 (x k j) (by simp)).comp ht0)
    have hs : ∀ σ : ℝ, ∀ᶠ t in (G : Filter ℝ), ∀ k',
        0 < score (ratio p (Q t) * (x k j + (σ * t) • h k)) (h k') * score (D * x k j) (h k') := by
      intro σ
      rw [eventually_all]
      intro k'
      have h1 := (((continuous_score (h k')).tendsto _).comp (hl σ)).mul_const
        (score (D * x k j) (h k'))
      exact h1.eventually (lt_mem_nhds (mul_self_pos.mpr (hno k')))
    obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((hs 1).and (hs (-1))).and (hG1 hpos)).and hQ |>.exists
    have e1 : x k j + (1 * t) • h k = x k j + t • h k := by rw [one_mul]
    have e2 : x k j + (-1 * t) • h k = x k j - t • h k := by module
    rw [e1] at h1
    rw [e2] at h2
    have hsame := crit _ _ (fun i => (positive_mul (ratio_pos p (Q t)) (h3 k j).1 i).le)
      (fun i => (positive_mul (ratio_pos p (Q t)) (h3 k j).2 i).le) (fun k' => by
        have a1 := h1 k'
        have a2 := h2 k'
        have a3 := mul_pos a1 a2
        by_contra hneg
        push Not at hneg
        nlinarith [mul_nonneg (neg_nonneg.mpr hneg) (mul_self_nonneg (score (D * x k j) (h k')))])
    rw [(h4.2 k j).1, (h4.2 k j).2] at hsame
    exact one_ne_zero hsame
  have hh : ∀ k, h k ≠ 0 := fun k h0 => hne k (Classical.arbitrary S) (by rw [h0]; rfl)
  obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < qs i := by
    by_contra hno
    push Not at hno
    have h1 := hqs.2
    have h2 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hno i
    linarith
  have hcard : 0 < Fintype.card S := Fintype.card_pos
  have hmap : ∀ k, ∃ k', ∃ l : ℝ, l ≠ 0 ∧ D * h k' = l • h k := by
    intro k
    choose φ hφ using hon k
    obtain ⟨k', hk'⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card φ
      (n := Fintype.card S - 2) (by simpa using hM)
    obtain ⟨I, hIs, hIc⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ.filter fun j => φ j = k').map Fin.valEmbedding)
      (n := Fintype.card S - 1) (by rw [Finset.card_map]; omega)
    have hI : ∀ j ∈ I, ∃ hj : j < M, φ ⟨j, hj⟩ = k' := by
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hIs hj)
      exact ⟨a.2, (Finset.mem_filter.mp ha).2⟩
    obtain ⟨l, hl⟩ := parallel_of_indep (h := h k) (k := D * h k') (hh k) (x k) I hIc
      (hind k I (fun j hj => (hI j hj).1) (by omega)) (fun j hj => hx0 k j (hI j hj).1)
      (fun j hj => by
        obtain ⟨hj', e⟩ := hI j hj
        have := hφ ⟨j, hj'⟩
        rw [e, score_mul_left] at this
        exact this)
    refine ⟨k', l, ?_, hl⟩
    rintro rfl
    have := congrFun hl i₁
    simp only [Pi.mul_apply, zero_smul, Pi.zero_apply] at this
    exact mul_ne_zero (div_pos hi₁ (p.pos i₁)).ne' (hne k' i₁) this
  have hDpos : Positive D := by
    intro i
    obtain ⟨k', l, hl, e⟩ := hmap (Classical.arbitrary ι)
    refine lt_of_le_of_ne (hD0 i) fun h0 => ?_
    have := congrFun e i
    simp only [Pi.mul_apply, ← h0, zero_mul, Pi.smul_apply, smul_eq_mul] at this
    exact mul_ne_zero hl (hne _ i) this.symm
  have hconst : ∀ i j, D i = D j := fun i j =>
    diag_const h hDpos hmap (Classical.arbitrary ι) i j (hne _ i) (hne _ j)
  have hqp : ∀ i, qs i = D i₁ * p.mass i := by
    intro i
    rw [← hconst i i₁]
    have := (p.pos i).ne'
    simp only [D]; field_simp
  have hone : D i₁ = 1 := by
    have h1 := hqs.2
    simp only [hqp, ← Finset.mul_sum, p.total, mul_one] at h1
    exact h1
  have htv : Tendsto (fun t => tv p (Q t)) G (𝓝 0) := by
    have hc : Continuous (fun q : S → ℝ => (∑ i, |p.mass i - q i|) / 2) := by fun_prop
    have := (hc.tendsto qs).comp hQl
    have e : (∑ i, |p.mass i - qs i|) / 2 = 0 := by simp [hqp, hone]
    rw [e] at this
    exact this
  have := ge_of_tendsto htv (hQ.mono fun t ht => ht.1)
  linarith

/-! ### The design -/

lemma design [Nonempty S] (p : Prior S) {Λ : Type} [Fintype Λ] (g : (S → ℝ) → ℝ)
    (hg : ∀ x, g x = 0 ∨ g x = 1) (hgs : ∀ (c : ℝ) x, 0 < c → g (c • x) = g x)
    (Yp Ym : Λ → S → ℝ) (hYp : ∀ l, Positive (Yp l)) (hYm : ∀ l, Positive (Ym l))
    (hp : ∀ l, g (Yp l) = 1) (hm : ∀ l, g (Ym l) = 0) {s : ℝ} (hs : 0 < s)
    (hs1 : ∀ i, s * (2 * ((Fintype.card Λ : ℝ) + 1) ^ 2) ≤ p.mass i) :
    ∃ E : Kernel S (Fin (Fintype.card (Option (Λ ⊕ Λ)))), ∀ q : Prior S,
      (∃ l, g (ratio p q * Yp l) ≠ 1 ∨ g (ratio p q * Ym l) ≠ 0) →
      s ≤ |∑ t, (∑ i, weights p E t i) * g (weights p E t) -
        ∑ t, (∑ i, weights p E t i) * g (weights q E t)| := by
  set L : ℝ := (Fintype.card Λ : ℝ) with hL
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hsum : ∀ y : S → ℝ, Positive y → 0 < ∑ i, y i := fun y hy =>
    Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty
  let cp : Λ → ℝ := fun l => s * (∑ i, Yp l i)⁻¹
  let cm : Λ → ℝ := fun l => (L + 1) * s * (∑ i, Ym l i)⁻¹
  have hcp : ∀ l, 0 < cp l := fun l => mul_pos hs (inv_pos.mpr (hsum _ (hYp l)))
  have hcm : ∀ l, 0 < cm l := fun l => mul_pos (by positivity) (inv_pos.mpr (hsum _ (hYm l)))
  let P : Λ → S → ℝ := fun l => cp l • Yp l
  let N : Λ → S → ℝ := fun l => cm l • Ym l
  have hP : ∀ l, Positive (P l) := fun l i => mul_pos (hcp l) (hYp l i)
  have hN : ∀ l, Positive (N l) := fun l i => mul_pos (hcm l) (hYm l i)
  have hPm : ∀ l, ∑ i, P l i = s := by
    intro l
    have := (hsum _ (hYp l)).ne'
    simp only [P, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, cp]
    field_simp
  have hNm : ∀ l, ∑ i, N l i = (L + 1) * s := by
    intro l
    have := (hsum _ (hYm l)).ne'
    simp only [N, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, cm]
    field_simp
  have hPle : ∀ l i, P l i ≤ s := fun l i => by
    rw [← hPm l]
    exact Finset.single_le_sum (f := P l) (fun i _ => (hP l i).le) (Finset.mem_univ i)
  have hNle : ∀ l i, N l i ≤ (L + 1) * s := fun l i => by
    rw [← hNm l]
    exact Finset.single_le_sum (f := N l) (fun i _ => (hN l i).le) (Finset.mem_univ i)
  let Z : S → ℝ := fun i => p.mass i - ∑ l, P l i - ∑ l, N l i
  have hZ : ∀ i, 0 ≤ Z i := by
    intro i
    have h1 : ∑ l, P l i ≤ L * s := by
      have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hPle l i
      simpa [hL] using this
    have h2 : ∑ l, N l i ≤ L * ((L + 1) * s) := by
      have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hNle l i
      simpa [hL] using this
    have h3 := hs1 i
    have h4 : 0 ≤ s * (L ^ 2 + 2 * L + 2) := by positivity
    simp only [Z]
    nlinarith
  have hZm : ∑ i, Z i = 1 - L * s - L * ((L + 1) * s) := by
    simp only [Z, Finset.sum_sub_distrib, p.total]
    rw [Finset.sum_comm (f := fun i l => P l i), Finset.sum_comm (f := fun i l => N l i)]
    simp only [hPm, hNm]
    simp [hL]
  let X : Option (Λ ⊕ Λ) → S → ℝ := fun o => o.elim Z (Sum.elim P N)
  have hX0 : ∀ o i, 0 ≤ X o i := by
    rintro (_ | l | l) i
    · exact hZ i
    · exact (hP l i).le
    · exact (hN l i).le
  have hXs : ∀ i, ∑ o, X o i = p.mass i := by
    intro i
    simp only [Fintype.sum_option, Fintype.sum_sum_type, X, Option.elim, Sum.elim_inl, Sum.elim_inr, Z]
    ring
  let e := (Fintype.equivFin (Option (Λ ⊕ Λ))).symm
  let E : Kernel S (Fin (Fintype.card (Option (Λ ⊕ Λ)))) :=
    { prob := fun i t => X (e t) i / p.mass i
      nonneg := fun i t => div_nonneg (hX0 _ i) (p.pos i).le
      total := fun i => by
        rw [← Finset.sum_div, e.sum_comp (fun o => X o i), hXs, div_self (p.pos i).ne'] }
  have hw : ∀ t, weights p E t = X (e t) := by
    intro t
    funext i
    have := (p.pos i).ne'
    change p.mass i * (X (e t) i / p.mass i) = _
    field_simp
  refine ⟨E, fun q hq => ?_⟩
  set d := ratio p q
  have hform : ∑ t, (∑ i, weights p E t i) * g (weights p E t) -
      ∑ t, (∑ i, weights p E t i) * g (weights q E t) =
      (1 - L * s - L * ((L + 1) * s)) * (g Z - g (d * Z)) +
        (s * ∑ l, (1 - g (d * Yp l)) - (L + 1) * s * ∑ l, g (d * Ym l)) := by
    have e1 : ∀ l, g (P l) = 1 := fun l => by rw [← hp l]; exact hgs _ _ (hcp l)
    have e2 : ∀ l, g (N l) = 0 := fun l => by rw [← hm l]; exact hgs _ _ (hcm l)
    have e3 : ∀ l, g (d * P l) = g (d * Yp l) := fun l => by
      rw [show d * P l = cp l • (d * Yp l) from mul_smul_comm _ _ _]; exact hgs _ _ (hcp l)
    have e4 : ∀ l, g (d * N l) = g (d * Ym l) := fun l => by
      rw [show d * N l = cm l • (d * Ym l) from mul_smul_comm _ _ _]; exact hgs _ _ (hcm l)
    rw [← Finset.sum_sub_distrib]
    simp only [weights_ratio p q, hw, ← mul_sub]
    rw [e.sum_comp (fun o => (∑ i, X o i) * (g (X o) - g (d * X o)))]
    simp only [Fintype.sum_option, Fintype.sum_sum_type, X, Option.elim, Sum.elim_inl,
      Sum.elim_inr, hPm, hNm, hZm, e1, e2, e3, e4, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
    ring
  rw [hform]
  set a := ∑ l, (1 - g (d * Yp l)) with ha
  set c := ∑ l, g (d * Ym l) with hc
  have a01 : ∀ l, 0 ≤ 1 - g (d * Yp l) ∧ 1 - g (d * Yp l) ≤ 1 := fun l => by
    rcases hg (d * Yp l) with h | h <;> rw [h] <;> norm_num
  have c01 : ∀ l, 0 ≤ g (d * Ym l) ∧ g (d * Ym l) ≤ 1 := fun l => by
    rcases hg (d * Ym l) with h | h <;> rw [h] <;> norm_num
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun l _ => (a01 l).1
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun l _ => (c01 l).1
  have haL : a ≤ L := by
    calc a ≤ ∑ _l : Λ, (1 : ℝ) := Finset.sum_le_sum fun l _ => (a01 l).2
      _ = L := by simp [hL]
  have hcL : c ≤ L := by
    calc c ≤ ∑ _l : Λ, (1 : ℝ) := Finset.sum_le_sum fun l _ => (c01 l).2
      _ = L := by simp [hL]
  have hac : 1 ≤ c ∨ (c = 0 ∧ 1 ≤ a) ∨ (1 ≤ a ∧ 1 ≤ c) := by
    by_cases hex : ∃ l, g (d * Ym l) ≠ 0
    · left
      obtain ⟨l, hl⟩ := hex
      have := Finset.single_le_sum (f := fun l => g (d * Ym l)) (fun l _ => (c01 l).1)
        (Finset.mem_univ l)
      simp only [(hg _).resolve_left hl] at this
      exact this
    · right; left
      push Not at hex
      refine ⟨Finset.sum_eq_zero fun l _ => hex l, ?_⟩
      obtain ⟨l, hl | hl⟩ := hq
      · have := Finset.single_le_sum (f := fun l => 1 - g (d * Yp l)) (fun l _ => (a01 l).1)
          (Finset.mem_univ l)
        simp only [(hg _).resolve_right hl, sub_zero] at this
        exact this
      · exact absurd (hex l) hl
  have hm1 : s * (2 * (L + 1) ^ 2) ≤ 1 := by
    have i := Classical.arbitrary S
    refine (hs1 i).trans ?_
    rw [← p.total]
    exact Finset.single_le_sum (f := p.mass) (fun i _ => (p.pos i).le) (Finset.mem_univ i)
  have b1 : s * a ≤ s * L := mul_le_mul_of_nonneg_left haL hs.le
  have b2 : (L + 1) * s * c ≤ (L + 1) * s * L := mul_le_mul_of_nonneg_left hcL (by positivity)
  have b3 : 0 ≤ s * a := by positivity
  have b4 : 0 ≤ (L + 1) * s * c := by positivity
  have b5 : 0 ≤ s * L := by positivity
  have b6 : 0 ≤ s * L * L := by positivity
  have same : s ≤ |s * a - (L + 1) * s * c| := by
    rcases hac with h | ⟨h, h'⟩ | ⟨-, h⟩
    · rw [le_abs]; right
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ (L + 1) * s by positivity)
      nlinarith
    · rw [le_abs]; left
      rw [h]
      have := mul_le_mul_of_nonneg_left h' hs.le
      linarith
    · rw [le_abs]; right
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ (L + 1) * s by positivity)
      nlinarith
  rcases hg Z with h1 | h1 <;> rcases hg (d * Z) with h2 | h2 <;> rw [h1, h2]
  · simpa using same
  · rw [le_abs]; right; nlinarith
  · rw [le_abs]; left; nlinarith
  · simpa using same

/-! ### Purchases -/

lemma purchase_cases (z : Plan A Y) : purchase z = 0 ∨ purchase z = 1 := by
  cases z <;> simp [purchase]

lemma score_net_inr (u : A → S → ℝ) (T : Kernel S Y) (c : ℝ) (f : Y → A) (x : S → ℝ) :
    score x (net u T c (.inr f)) = score x (gross u T f) - c * ∑ i, x i := by
  simp only [score, net, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma buy_point [Nonempty A] (u : A → S → ℝ) (T : Kernel S Y) (c : ℝ) (hv : c < value u T)
    (r : Plan A Y ↪ ℕ) (b : S → ℝ) (p : Prior S) :
    ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧ purchase (pick (net u T c) r b x) = 1 := by
  unfold value at hv
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (by exact ⟨_, p.mass, ⟨fun i => (p.pos i).le, p.total⟩, rfl⟩) hv
  refine ⟨x, hx.1, ?_⟩
  obtain ⟨f, -, hf⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun f : Y → A => score x (gross u T f))
  have h1 := pick_le (net u T c) r b x (.inr f)
  rw [score_net_inr, hx.2] at h1
  cases hp : pick (net u T c) r b x with
  | inr f => rfl
  | inl a =>
    exfalso
    rw [hp] at h1
    have h2 := Finset.le_sup' (fun a => score x (u a)) (Finset.mem_univ a)
    simp only [net] at h1
    rw [hf] at hlt
    linarith

lemma stop_point [Nonempty A] [Nonempty S] (u : A → S → ℝ) (T : Kernel S Y) (c : ℝ) (hc : 0 < c)
    (r : Plan A Y ↪ ℕ) (b : S → ℝ) :
    ∃ x : S → ℝ, (∀ i, 0 ≤ x i) ∧ purchase (pick (net u T c) r b x) = 0 := by
  let i := Classical.arbitrary S
  have hsc : ∀ v : S → ℝ, score (Pi.single i 1) v = v i := by
    intro v; simp [score, Pi.single_apply]
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => u a i
  have h1 := pick_le (net u T c) r b (Pi.single i 1) (.inl a)
  cases hp : pick (net u T c) r b (Pi.single i 1) with
  | inl a => rfl
  | inr f =>
    exfalso
    rw [hp, hsc, hsc] at h1
    simp only [net] at h1
    have h2 : gross u T f i ≤ u a i := by
      calc gross u T f i ≤ ∑ y, T.prob i y * u a i :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ha _) (T.nonneg i y)
        _ = u a i := by rw [← Finset.sum_mul, T.total, one_mul]
    linarith

theorem uniform_detection [Nonempty A] (u : A → S → ℝ) (T : Kernel S Y)
    (c : ℝ) (hc : 0 < c) (hv : c < value u T) (he : c ∉ exceptions u T)
    (r : Plan A Y ↪ ℕ) (b : S → ℝ) (hb : Separates (net u T c) b) (p : Prior S) :
    let H := (switches u T c r).card
    let n := Fintype.card S
    ∃ gap : ℝ, 0 < gap ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (E : Kernel S (Fin m)), m ≤ 2 * H * (H * (n - 2) + 1) + 1 ∧
        ∀ q : Prior S, ε ≤ tv p q →
          gap ≤ |rate u T c r b p p E - rate u T c r b p q E| := by
  intro H n
  have : Nonempty S := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have := p.total
    simp at this
  set v := net u T c with hvdef
  let ι := {P // P ∈ switches u T c r}
  have hι : Fintype.card ι = H := Fintype.card_coe _
  have hmem : ∀ k : ι, ∃ z : (Y → A) × A, neighbors v r (.inr z.1) (.inl z.2) ∧
      plane (v (.inr z.1) - v (.inl z.2)) = k.1 := by
    intro k
    have := k.2
    simp only [switches, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  choose z hzn hzp using hmem
  let h : ι → S → ℝ := fun k => v (.inr (z k).1) - v (.inl (z k).2)
  have hh : ∀ k, h k ≠ 0 := fun k => neighbors_ne (hzn k)
  have hne : ∀ k i, h k i ≠ 0 := by
    intro k i h0
    apply he
    simp only [exceptions, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨((z k).1, (z k).2, i), ?_⟩
    simp only [h, hvdef, net, Pi.sub_apply] at h0
    simp only
    linarith
  have hcov : ∀ f a, neighbors v r (.inr f) (.inl a) →
      ∃ k, ∃ l : ℝ, l ≠ 0 ∧ v (.inr f) - v (.inl a) = l • h k := by
    intro f a hn
    have hP : plane (v (.inr f) - v (.inl a)) ∈ switches u T c r := by
      simp only [switches, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(f, a), hn, rfl⟩
    refine ⟨⟨_, hP⟩, ?_⟩
    obtain ⟨l, hl⟩ := parallel_of_ker (hh ⟨_, hP⟩) (k := v (.inr f) - v (.inl a)) fun y hy => by
      have : y ∈ plane (h ⟨_, hP⟩) := hy
      rw [show plane (h ⟨_, hP⟩) = _ from hzp ⟨_, hP⟩] at this
      exact this
    refine ⟨l, ?_, hl⟩
    rintro rfl
    exact neighbors_ne hn (by rw [hl, zero_smul])
  let g : (S → ℝ) → ℝ := fun x => purchase (pick v r b x)
  have crit : ∀ x y, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      (∀ k, 0 < score x (h k) * score y (h k)) → g x = g y := by
    intro x y hx hy hs
    refine label_eq hb purchase hx hy fun a d hn hl => Or.inl ?_
    have go : ∀ f a, neighbors v r (.inr f) (.inl a) →
        0 < score x (v (.inr f) - v (.inl a)) * score y (v (.inr f) - v (.inl a)) := by
      intro f a hn
      obtain ⟨k, l, hl, e⟩ := hcov f a hn
      rw [e, score_smul_right, score_smul_right]
      have := mul_pos (mul_self_pos.mpr hl) (hs k)
      linarith
    rcases a with a | f <;> rcases d with a' | f'
    · exact absurd rfl hl
    · have := go f' a (neighbors_symm hn)
      simp only [score_sub_right] at this ⊢
      linarith
    · exact go f a' hn
    · exact absurd rfl hl
  have : Nonempty ι := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    obtain ⟨x, hx, hx1⟩ := buy_point u T c hv r b p
    obtain ⟨y, hy, hy1⟩ := stop_point u T c hc r b
    have := crit x y hx hy fun k => h0.elim k
    simp only [g, hvdef, hx1, hy1] at this
    exact one_ne_zero this
  let M := H * (n - 2) + 1
  have hcent : ∀ k : ι, ∃ x : ℕ → S → ℝ,
      (∀ j < M, x j ∈ patch v r (.inr (z k).1) (.inl (z k).2) ∧ score (x j) (h k) = 0) ∧
      ∀ I : Finset ℕ, (∀ j ∈ I, j < M) → I.card < Fintype.card S →
        LinearIndepOn ℝ x (I : Set ℕ) := by
    intro k
    obtain ⟨y, hy, hy0⟩ := patch_nonempty (hzn k)
    exact general_position (hh k) (isOpen_patch v r _ _) hy hy0 M
  choose x hx hind using hcent
  have hpatch : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, ∀ j : Fin M,
      x k j + t • h k ∈ patch v r (.inr (z k).1) (.inl (z k).2) ∧
      x k j - t • h k ∈ patch v r (.inr (z k).1) (.inl (z k).2) := by
    rw [eventually_all]; intro k
    rw [eventually_all]; intro j
    have ho := (isOpen_patch v r (.inr (z k).1) (.inl (z k).2)).mem_nhds (hx k j j.2).1
    have c1 : Continuous (fun t : ℝ => x k j + t • h k) := by fun_prop
    have c2 : Continuous (fun t : ℝ => x k j - t • h k) := by fun_prop
    exact (((c1.tendsto' 0 _ (by simp)).eventually ho).and
      ((c2.tendsto' 0 _ (by simp)).eventually ho)).filter_mono nhdsWithin_le_nhds
  let Λ := ι × Fin M
  have hΛ : Fintype.card Λ = H * M := by rw [Fintype.card_prod, hι, Fintype.card_fin]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min p.mass
  let s : ℝ := p.mass i₀ / (2 * ((Fintype.card Λ : ℝ) + 1) ^ 2)
  have hs : 0 < s := div_pos (p.pos i₀) (by positivity)
  refine ⟨s, hs, fun ε hε => ?_⟩
  have hdet := detect p h hne g crit M (by rw [hι]; exact Nat.lt_succ_self _) x
    (fun k j hj => (hx k j hj).2) hind
    (hpatch.mono fun t ht k j => ⟨(ht k j).1.1, (ht k j).2.1⟩) hε
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((hpatch.and hdet).and self_mem_nhdsWithin).exists
  have ht0' : 0 < t := ht0
  obtain ⟨E, hE⟩ := design p (Λ := Λ) g (fun x => purchase_cases _)
    (fun c x hc => by simp only [g, pick_smul r x hc])
    (fun l => x l.1 l.2 + t • h l.1) (fun l => x l.1 l.2 - t • h l.1)
    (fun l => (ht1 l.1 l.2).1.1) (fun l => (ht1 l.1 l.2).2.1)
    (fun l => by
      have := patch_pick hb (hzn l.1) (ht1 l.1 l.2).1 (by
        change 0 < score _ (h l.1)
        rw [score_add_left, score_smul_left, (hx l.1 l.2 l.2.2).2, zero_add]
        exact mul_pos ht0' (score_self_pos (hh l.1)))
      simp only [g, this, purchase])
    (fun l => by
      have := patch_pick hb (neighbors_symm (hzn l.1)) (patch_symm (ht1 l.1 l.2).2) (by
        have e : v (.inl (z l.1).2) - v (.inr (z l.1).1) = (-1 : ℝ) • h l.1 := by
          simp only [h]; module
        rw [e, score_smul_right, score_sub_left, score_smul_left, (hx l.1 l.2 l.2.2).2]
        have := mul_pos ht0' (score_self_pos (hh l.1))
        linarith)
      simp only [g, this, purchase])
    hs (fun i => by
      have : (0 : ℝ) < 2 * ((Fintype.card Λ : ℝ) + 1) ^ 2 := by positivity
      simp only [s]
      rw [div_mul_cancel₀ _ this.ne']
      exact hi₀ i)
  refine ⟨_, E, ?_, fun q hq => ?_⟩
  · have : Fintype.card (Option (Λ ⊕ Λ)) = 2 * H * M + 1 := by
      rw [Fintype.card_option, Fintype.card_sum, hΛ]; ring
    rw [this]
  · obtain ⟨k, j, hkj⟩ := ht2 q hq
    exact hE q ⟨(k, j), hkj⟩

/-- Hold the action priority fixed, including the order it induces on exact ties. -/
theorem rescale_payoffs [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (p q : Prior S) :
    ∃ (v : A → S → ℝ) (d : S → ℝ), Separates v d ∧
      (∀ a i, v a i = q.mass i / p.mass i * u a i) ∧
      (∀ a, score d (v a) = score b (u a)) ∧
      ∀ (m : ℕ) (E : Kernel S (Fin m)) (t : Fin m),
        pick v r d (weights p E t) = pick u r b (weights q E t) := by
  let ρ : S → ℝ := fun i => q.mass i / p.mass i
  have hρ : Positive ρ := fun i => div_pos (q.pos i) (p.pos i)
  let v : A → S → ℝ := fun a i => ρ i * u a i
  let d : S → ℝ := fun i => b i / ρ i
  have hs : ∀ a, score d (v a) = score b (u a) := fun a =>
    Finset.sum_congr rfl fun i _ => by
      have := (hρ i).ne'
      simp only [d, v]; field_simp
  refine ⟨v, d, ⟨fun i => div_pos (hb.1 i) (hρ i), fun a a' h => ?_⟩, fun _ _ => rfl, hs,
    fun m E t => ?_⟩
  · rw [hs, hs]
    exact hb.2 _ _ fun h' => h (by simp only [v, h'])
  · have hk : key v r d (weights p E t) = key u r b (weights q E t) := by
      funext a
      have : score (weights p E t) (v a) = score (weights q E t) (u a) :=
        Finset.sum_congr rfl fun i _ => by
          have := (p.pos i).ne'
          simp only [weights, v, ρ]; field_simp
      simp only [key, hs a, this]
    have : ∀ k k' : A → ℝ ×ₗ (ℝ ×ₗ ℕ), k = k' →
        (Finset.univ.exists_max_image k Finset.univ_nonempty).choose =
        (Finset.univ.exists_max_image k' Finset.univ_nonempty).choose := by
      rintro _ _ rfl; rfl
    exact this _ _ hk

def distorted (w : S → ℝ) (β : ℝ) (x : S → ℝ) (i : S) : ℝ :=
  w i * (x i) ^ β

/-- On the open regions of unique choice after merging duplicates, require
the same action to win strictly in the single fitted table. -/
def explains (u : A → S → ℝ) (r : A ↪ ℕ) (w : S → ℝ) (β : ℝ)
    (v : A → S → ℝ) : Prop :=
  ∀ x, Positive x → ∀ a, top u r (distorted w β x) a →
    (∀ d, top u r (distorted w β x) d → d = a) →
    ∀ d, d ≠ a → score x (v d) < score x (v a)

def differences (u : A → S → ℝ) (a d : A) : Finset S :=
  Finset.univ.filter (fun i => u a i ≠ u d i)

def winningRows (u : A → S → ℝ) (r : A ↪ ℕ) (x : S → ℝ) : Set (S → ℝ) :=
  u '' {a | top u r x a}

/-- Rank of the tie equations in unnormalized weights. -/
def tieRank (W : Set (S → ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {h | ∃ a ∈ W, ∃ d ∈ W, h = a - d})

/-- In rank two, a triangle gives a triple junction and a parallelogram
gives two straight cuts crossing. No condition in other ranks. -/
def ordinaryJunctions (u : A → S → ℝ) (r : A ↪ ℕ) : Prop :=
  ∀ x, Positive x →
    let W := winningRows u r x
    tieRank W = 2 →
      W.ncard = 3 ∨ ∃ a h k : S → ℝ, W = {a, a + h, a + k, a + h + k}

/-! ### Powers -/

/-- inverse of the distortion -/
def undistort (w : S → ℝ) (β : ℝ) (y : S → ℝ) (i : S) : ℝ := (y i / w i) ^ (1 / β)

lemma undistort_pos {w y : S → ℝ} (hw : Positive w) (β : ℝ) (hy : Positive y) :
    Positive (undistort w β y) := fun i => Real.rpow_pos_of_pos (div_pos (hy i) (hw i)) _

lemma distorted_pos {w x : S → ℝ} (hw : Positive w) (β : ℝ) (hx : Positive x) :
    Positive (distorted w β x) := fun i => mul_pos (hw i) (Real.rpow_pos_of_pos (hx i) _)

lemma distorted_undistort {w y : S → ℝ} (hw : Positive w) {β : ℝ} (hβ : 0 < β)
    (hy : Positive y) : distorted w β (undistort w β y) = y := by
  funext i
  have h1 := hw i
  simp only [distorted, undistort]
  rw [← Real.rpow_mul (div_pos (hy i) h1).le, one_div_mul_cancel hβ.ne', Real.rpow_one]
  field_simp

theorem power_obstruction [Nonempty S] [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ)
    (w : S → ℝ) (hw : Positive w) (β : ℝ) (hβ : 0 < β) (hne : β ≠ 1)
    (h : ∃ a d, neighbors u r a d ∧ 3 ≤ (differences u a d).card) :
    ¬ ∃ v, explains u r w β v := by
  rintro ⟨v, hv⟩
  obtain ⟨a, d, hn, hcard⟩ := h
  have win : ∀ a d, neighbors u r a d → ∀ y ∈ patch u r a d, 0 < score y (u a - u d) →
      0 < score (undistort w β y) (v a - v d) := by
    intro a d hn y hy hs
    have hra : retained u r a := by obtain ⟨-, _, -, h3, h4, -⟩ := hn; exact h3.1
    rw [score_sub_right] at hs ⊢
    have := hv (undistort w β y) (undistort_pos hw β hy.1) a
    rw [distorted_undistort hw hβ hy.1] at this
    have := this ⟨hra, fun j hj => ?_⟩ (fun j hj => ?_) d (Ne.symm hn.1)
    · linarith
    · by_cases h1 : j = a
      · rw [h1]
      · by_cases h2 : j = d
        · rw [h2]; linarith
        · exact (hy.2 j hj h1 h2).1.le
    · by_contra h1
      have h3 := hj.2 a hra
      by_cases h2 : j = d
      · rw [h2] at h3; linarith
      · linarith [(hy.2 j hj.1 h1 h2).1]
  set H := u a - u d with hH
  set g := v a - v d with hg
  have hh : H ≠ 0 := neighbors_ne hn
  have hpos := score_self_pos hh
  let α : ℝ := 1 / β
  have hα : α - 1 ≠ 0 := by
    intro h0
    apply hne
    have : (1 : ℝ) / β = 1 := by simp only [α] at h0; linarith
    field_simp at this
    exact this.symm
  let G : (S → ℝ) → ℝ := fun y => score (undistort w β y) g
  have hGc : ∀ y, Positive y → ContinuousAt G y := by
    intro y hy
    refine tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_
    exact (((continuous_apply i).tendsto y).div_const (w i)).rpow_const
      (Or.inl (div_pos (hy i) (hw i)).ne')
  have hline : ∀ y z : S → ℝ, Tendsto (fun t : ℝ => y + t • z) (𝓝 0) (𝓝 y) := by
    intro y z
    have : Continuous (fun t : ℝ => y + t • z) := by fun_prop
    exact this.tendsto' 0 y (by simp)
  have hpo := isOpen_patch u r a d
  have hzero : ∀ y ∈ patch u r a d, score y H = 0 → G y = 0 := by
    intro y hy hy0
    have hev := (hline y H).eventually (hpo.mem_nhds hy)
    have hlim : Tendsto (fun t : ℝ => G (y + t • H)) (𝓝 0) (𝓝 (G y)) :=
      Filter.Tendsto.comp (g := G) (hGc y hy.1).tendsto (hline y H)
    apply le_antisymm
    · refine le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))) ?_
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      have := win d a (neighbors_symm hn) _ (patch_symm ht) (by
        rw [← neg_sub, ← hH, ← neg_one_smul ℝ H, score_smul_right, score_add_left,
          score_smul_left, hy0]
        have := mul_neg_of_neg_of_pos (Set.mem_Iio.mp ht0) hpos
        linarith)
      rw [← neg_sub, ← hg, ← neg_one_smul ℝ g, score_smul_right] at this
      simp only [G]; linarith
    · refine ge_of_tendsto (hlim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      refine (win a d hn _ ht ?_).le
      rw [← hH, score_add_left, score_smul_left, hy0]
      have := mul_pos (Set.mem_Ioi.mp ht0) hpos
      linarith
  obtain ⟨y₀, hy₀, hy00⟩ := patch_nonempty hn
  have hg0 : g ≠ 0 := by
    intro h0
    obtain ⟨t, ht, ht0⟩ := ((((hline y₀ H).eventually (hpo.mem_nhds hy₀)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    have := win a d hn _ ht (by
      rw [← hH, score_add_left, score_smul_left, hy00]
      have := mul_pos (Set.mem_Ioi.mp ht0) hpos
      linarith)
    rw [← hg, h0, score_zero_right] at this
    exact lt_irrefl _ this
  -- derivative
  let k : (S → ℝ) → S → ℝ := fun y i => α * (y i / w i) ^ (α - 1) / w i * g i
  have hpar : ∀ y ∈ patch u r a d, score y H = 0 → ∃ c : ℝ, k y = c • H := by
    intro y hy hy0
    refine parallel_of_ker hh fun z hz => ?_
    have hder : HasDerivAt (fun t : ℝ => G (y + t • z)) (score z (k y)) 0 := by
      have : ∀ i ∈ (Finset.univ : Finset S), HasDerivAt
          (fun t : ℝ => ((y i + t * z i) / w i) ^ α * g i) (z i * k y i) 0 := by
        intro i _
        have h1 : HasDerivAt (fun t : ℝ => (y i + t * z i) / w i) (z i / w i) 0 := by
          have := (((hasDerivAt_id (0 : ℝ)).mul_const (z i)).const_add (y i)).div_const (w i)
          simpa using this
        have h2 := (h1.rpow_const (p := α) (Or.inl (by
          simpa using (div_pos (hy.1 i) (hw i)).ne'))).mul_const (g i)
        convert h2 using 1
        simp only [k, zero_mul, add_zero]; ring
      exact HasDerivAt.fun_sum this
    have hconst : (fun t : ℝ => G (y + t • z)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [(hline y z).eventually (hpo.mem_nhds hy)] with t ht
      exact hzero _ ht (by rw [score_add_left, score_smul_left, hy0, hz]; ring)
    exact hder.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
  have hkpos : ∀ y, Positive y → ∀ i, 0 < α * (y i / w i) ^ (α - 1) / w i := by
    intro y hy i
    have h1 := hw i
    have h2 := Real.rpow_pos_of_pos (div_pos (hy i) h1) (α - 1)
    have h3 : 0 < α := one_div_pos.mpr hβ
    positivity
  obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp hcard
  have hsup : ∀ i ∈ differences u a d, H i ≠ 0 := fun i hi =>
    sub_ne_zero.mpr (Finset.mem_filter.mp hi).2
  have hHi := hsup i hi
  have hHj := hsup j hj
  have hHl := hsup l hl
  -- move i against l
  let z : S → ℝ := H l • Pi.single i (1 : ℝ) - H i • Pi.single l (1 : ℝ)
  have hz : score z H = 0 := by
    have : ∀ m : S, score (Pi.single m (1 : ℝ)) H = H m := by
      intro m; simp [score, Pi.single_apply]
    simp only [z, score_sub_left, score_smul_left, this]; ring
  obtain ⟨t, ht, ht0⟩ := ((((hline y₀ z).eventually (hpo.mem_nhds hy₀)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have ht0' : t ≠ 0 := (Set.mem_Ioi.mp ht0).ne'
  obtain ⟨c, hc⟩ := hpar y₀ hy₀ hy00
  obtain ⟨c', hc'⟩ := hpar _ ht (by rw [score_add_left, score_smul_left, hy00, hz]; ring)
  have ej : (y₀ + t • z) j = y₀ j := by simp [z, hij.symm, hjl]
  have ei : (y₀ + t • z) i = y₀ i + t * H l := by simp [z, hil]
  have kj : k (y₀ + t • z) j = k y₀ j := by simp only [k, ej]
  have cc : c' = c := by
    have e1 := congrFun hc j
    have e2 := congrFun hc' j
    rw [kj, e1] at e2
    exact (mul_right_cancel₀ hHj e2).symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := Function.ne_iff.mp hg0
    have := congrFun hc m
    simp only [zero_smul, Pi.zero_apply] at this
    exact (mul_ne_zero (hkpos y₀ hy₀.1 m).ne' hm) this
  have ki : k (y₀ + t • z) i = k y₀ i := by rw [hc, hc', cc]
  have hgi : g i ≠ 0 := by
    intro h0
    have := congrFun hc i
    simp only [k, h0, mul_zero, Pi.smul_apply, smul_eq_mul] at this
    exact mul_ne_zero hc0 hHi this.symm
  have hwi := (hw i).ne'
  have hα0 : α ≠ 0 := (one_div_pos.mpr hβ).ne'
  have e3 : ((y₀ + t • z) i / w i) ^ (α - 1) = (y₀ i / w i) ^ (α - 1) := by
    simp only [k] at ki
    have := mul_right_cancel₀ hgi ki
    rw [div_left_inj' hwi] at this
    exact mul_left_cancel₀ hα0 this
  rw [Real.rpow_left_inj (div_pos (ht.1 i) (hw i)).le (div_pos (hy₀.1 i) (hw i)).le hα,
    div_left_inj' hwi, ei] at e3
  have : t * H l = 0 := by linarith
  exact mul_ne_zero ht0' hHl this

/-! ### The transformed difference -/

def T (w : S → ℝ) (β : ℝ) (h : S → ℝ) (i : S) : ℝ :=
  if 0 < h i then (w i * h i) ^ (1 / β) else if h i < 0 then -(w i * (-h i)) ^ (1 / β) else 0

lemma T_neg (w : S → ℝ) (β : ℝ) (h : S → ℝ) : T w β (-h) = -T w β h := by
  funext i
  rcases lt_trichotomy (h i) 0 with h1 | h1 | h1
  · simp [T, h1, not_lt.mpr h1.le]
  · simp [T, h1]
  · simp [T, h1, not_lt.mpr h1.le]

lemma T_zero {w : S → ℝ} {β : ℝ} {h : S → ℝ} {i : S} (hi : h i = 0) : T w β h i = 0 := by
  simp [T, hi]

def TwoSupp (h : S → ℝ) : Prop :=
  ∃ i j, i ≠ j ∧ h i ≠ 0 ∧ h j ≠ 0 ∧ ∀ n, h n ≠ 0 → n = i ∨ n = j

lemma twoSupp_of_card {u : A → S → ℝ} {a d : A} (h : (differences u a d).card = 2) :
    TwoSupp (u a - u d) := by
  obtain ⟨i, j, hij, e⟩ := Finset.card_eq_two.mp h
  have hm : ∀ n, (u a - u d) n ≠ 0 ↔ n = i ∨ n = j := by
    intro n
    have : n ∈ differences u a d ↔ n ∈ ({i, j} : Finset S) := by rw [e]
    simpa [differences, sub_ne_zero] using this
  exact ⟨i, j, hij, (hm i).mpr (Or.inl rfl), (hm j).mpr (Or.inr rfl), fun n => (hm n).mp⟩

lemma twoSupp_neg {h : S → ℝ} (H : TwoSupp h) : TwoSupp (-h) := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := H
  exact ⟨i, j, h1, by simpa using h2, by simpa using h3, fun n hn => h4 n (by simpa using hn)⟩

lemma score_two {h : S → ℝ} {i j : S} (hij : i ≠ j) (hs : ∀ n, h n ≠ 0 → n = i ∨ n = j)
    (x : S → ℝ) : score x h = x i * h i + x j * h j := by
  refine Fintype.sum_eq_add i j hij fun n hn => ?_
  have : h n = 0 := by
    by_contra h0
    rcases hs n h0 with h | h
    · exact hn.1 h
    · exact hn.2 h
  rw [this, mul_zero]

lemma T_pos_term {w x : S → ℝ} (hw : Positive w) {β : ℝ} (hβ : 0 < β) (hx : Positive x)
    {h : S → ℝ} {i : S} (hi : 0 < h i) :
    0 < x i * T w β h i ∧ distorted w β x i * h i = (x i * T w β h i) ^ β := by
  have h1 : 0 < w i * h i := mul_pos (hw i) hi
  have h2 := Real.rpow_pos_of_pos h1 (1 / β)
  simp only [T, hi, ite_eq_left, distorted]
  refine ⟨mul_pos (hx i) h2, ?_⟩
  rw [Real.mul_rpow (hx i).le h2.le, ← Real.rpow_mul h1.le, one_div_mul_cancel hβ.ne',
    Real.rpow_one]
  ring

lemma T_improve {w x : S → ℝ} (hw : Positive w) {β : ℝ} (hβ : 0 < β) (hx : Positive x)
    {h : S → ℝ} (H : TwoSupp h) (hy : 0 < score (distorted w β x) h) : 0 < score x (T w β h) := by
  obtain ⟨i, j, hij, hi, hj, hs⟩ := H
  have hsT : ∀ n, T w β h n ≠ 0 → n = i ∨ n = j := fun n hn => hs n fun h0 => hn (T_zero h0)
  rw [score_two hij hs] at hy
  rw [score_two hij hsT]
  have neg : ∀ i, h i < 0 → 0 < -(x i * T w β h i) ∧
      distorted w β x i * h i = -(-(x i * T w β h i)) ^ β := by
    intro i hi
    have := T_pos_term hw hβ hx (h := -h) (i := i) (by simpa using hi)
    rw [T_neg] at this
    simp only [Pi.neg_apply, mul_neg] at this
    exact ⟨this.1, by linarith [this.2]⟩
  rcases lt_or_gt_of_ne hi with hi | hi <;> rcases lt_or_gt_of_ne hj with hj | hj
  · obtain ⟨a1, a2⟩ := neg i hi
    obtain ⟨b1, b2⟩ := neg j hj
    have := Real.rpow_pos_of_pos a1 β
    have := Real.rpow_pos_of_pos b1 β
    linarith
  · obtain ⟨a1, a2⟩ := neg i hi
    obtain ⟨b1, b2⟩ := T_pos_term hw hβ hx hj
    rw [a2, b2] at hy
    have := (Real.rpow_lt_rpow_iff a1.le b1.le hβ).mp (by linarith)
    linarith
  · obtain ⟨a1, a2⟩ := T_pos_term hw hβ hx hi
    obtain ⟨b1, b2⟩ := neg j hj
    rw [a2, b2] at hy
    have := (Real.rpow_lt_rpow_iff b1.le a1.le hβ).mp (by linarith)
    linarith
  · have := (T_pos_term hw hβ hx hi).1
    have := (T_pos_term hw hβ hx hj).1
    linarith

lemma triangle_cancel {w : S → ℝ} {β : ℝ} {p q s x : S → ℝ} (hx : Positive x)
    (hp : TwoSupp p) (hq : TwoSupp q) (hs : TwoSupp s) (h0 : p + q + s = 0)
    (xp : score x p = 0) (xq : score x q = 0) (hpq : Indep2 p q) :
    T w β p + T w β q + T w β s = 0 := by
  have hc : ∀ m, p m + q m + s m = 0 := fun m => congrFun h0 m
  have opp : ∀ (a b : S → ℝ) m, a m + b m = 0 → T w β a m + T w β b m = 0 := by
    intro a b m h
    have : T w β a m = T w β (-b) m := by
      have e : a m = (-b) m := by simp only [Pi.neg_apply]; linarith
      simp only [T, e]
    rw [this, T_neg]; simp
  funext m
  simp only [Pi.add_apply, Pi.zero_apply]
  have hm := hc m
  by_cases p0 : p m = 0
  · rw [T_zero p0, zero_add]; exact opp q s m (by linarith)
  by_cases q0 : q m = 0
  · rw [T_zero q0, add_zero]; exact opp p s m (by linarith)
  by_cases s0 : s m = 0
  · rw [T_zero s0, add_zero]; exact opp p q m (by linarith)
  exfalso
  have other : ∀ a : S → ℝ, TwoSupp a → a m ≠ 0 →
      ∃ i, i ≠ m ∧ a i ≠ 0 ∧ ∀ n, a n ≠ 0 → n = m ∨ n = i := by
    rintro a ⟨i, j, hij, hi, hj, h⟩ ham
    rcases h m ham with rfl | rfl
    · exact ⟨j, hij.symm, hj, h⟩
    · exact ⟨i, hij, hi, fun n hn => (h n hn).symm⟩
  obtain ⟨i, him, hi, hip⟩ := other p hp p0
  obtain ⟨j, hjm, hj, hjq⟩ := other q hq q0
  obtain ⟨l, hlm, hl, hls⟩ := other s hs s0
  have hij : i = j := by
    by_contra hij
    have q1 : q i = 0 := by
      by_contra h; rcases hjq i h with h | h
      · exact him h
      · exact hij h
    have p1 : p j = 0 := by
      by_contra h; rcases hip j h with h | h
      · exact hjm h
      · exact hij h.symm
    have s1 : s i ≠ 0 := fun h => hi (by have := hc i; linarith)
    have s2 : s j ≠ 0 := fun h => hj (by have := hc j; linarith)
    have e1 := (hls i s1).resolve_left him
    have e2 := (hls j s2).resolve_left hjm
    exact hij (e1.trans e2.symm)
  subst hij
  rw [score_two him.symm hip] at xp
  rw [score_two him.symm hjq] at xq
  have hxi := hx i
  refine p0 (neg_eq_zero.mp (hpq (q m) (-(p m)) ?_).2)
  funext n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases h1 : n = m
  · subst h1; ring
  by_cases h2 : n = i
  · subst h2
    apply mul_left_cancel₀ hxi.ne'
    linear_combination q m * xp - p m * xq
  · have p1 : p n = 0 := by
      by_contra h; rcases hip n h with h | h
      · exact h1 h
      · exact h2 h
    have q1 : q n = 0 := by
      by_contra h; rcases hjq n h with h | h
      · exact h1 h
      · exact h2 h
    rw [p1, q1]; ring

/-! ### Local geometry -/

lemma exists_dir {p q : S → ℝ} (h : Indep2 p q) : ∃ m : S → ℝ, score m p = 0 ∧ 0 < score m q := by
  have hp : p ≠ 0 := by
    rintro rfl
    have := (h 1 0 (by simp)).1
    norm_num at this
  obtain ⟨m, h1, h2⟩ : ∃ m, score m p = 0 ∧ score m q ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨c, hc⟩ := parallel_of_ker hp hno
    have := (h (-c) 1 (by rw [hc]; module)).2
    norm_num at this
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · exact ⟨(-1 : ℝ) • m, by rw [score_smul_left, h1, mul_zero], by rw [score_smul_left]; linarith⟩
  · exact ⟨m, h1, h3⟩

lemma top_eq {u : A → S → ℝ} {r : A ↪ ℕ} {x : S → ℝ} {a d : A} (ha : top u r x a)
    (hd : top u r x d) : score x (u a) = score x (u d) :=
  le_antisymm (hd.2 a ha.1) (ha.2 d hd.1)

lemma top_of_eq {u : A → S → ℝ} {r : A ↪ ℕ} {x : S → ℝ} {a d : A} (ha : top u r x a)
    (hd : retained u r d) (h : score x (u d) = score x (u a)) : top u r x d :=
  ⟨hd, fun j hj => h ▸ ha.2 j hj⟩

lemma neighbors_of_dir {u : A → S → ℝ} {r : A ↪ ℕ} {x : S → ℝ} (hx : Positive x) {a d : A}
    (ha : top u r x a) (hd : top u r x d) (had : a ≠ d) (m : S → ℝ)
    (h0 : score m (u a) = score m (u d))
    (hlt : ∀ f, top u r x f → f ≠ a → f ≠ d → score m (u f) < score m (u a)) :
    neighbors u r a d := by
  have hc : Continuous (fun t : ℝ => x + t • m) := by fun_prop
  have hl : Tendsto (fun t : ℝ => x + t • m) (𝓝[>] 0) (𝓝 x) :=
    (hc.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ f, retained u r f → f ≠ a → f ≠ d →
      score (x + t • m) (u f) < score (x + t • m) (u a) := by
    rw [eventually_all]; intro f
    by_cases hf : retained u r f ∧ f ≠ a ∧ f ≠ d
    swap
    · filter_upwards with t h1 h2 h3 using absurd ⟨h1, h2, h3⟩ hf
    by_cases htop : top u r x f
    · filter_upwards [self_mem_nhdsWithin] with t ht _ _ _
      have := mul_lt_mul_of_pos_left (hlt f htop hf.2.1 hf.2.2) (Set.mem_Ioi.mp ht)
      simp only [score_add_left, score_smul_left, top_eq htop ha]
      linarith
    · have : score x (u f) < score x (u a) :=
        lt_of_le_of_ne (ha.2 f hf.1) fun h => htop (top_of_eq ha hf.1 h)
      filter_upwards [(((continuous_score (u f)).tendsto x).comp hl).eventually_lt
        (((continuous_score (u a)).tendsto x).comp hl) this] with t ht _ _ _ using ht
  obtain ⟨t, h3, h4⟩ := ((hl.eventually (isOpen_positive.mem_nhds hx)).and h2).exists
  have e : score (x + t • m) (u a) = score (x + t • m) (u d) := by
    simp only [score_add_left, score_smul_left, h0, top_eq ha hd]
  have ta : top u r (x + t • m) a := by
    refine ⟨ha.1, fun f hf => ?_⟩
    by_cases h1 : f = a
    · rw [h1]
    by_cases h2 : f = d
    · rw [h2, e]
    exact (h4 f hf h1 h2).le
  refine ⟨had, x + t • m, h3, ta, top_of_eq ta hd.1 e.symm, fun j hj => ?_⟩
  by_contra hno
  push Not at hno
  have := h4 j hj.1 hno.1 hno.2
  linarith [hj.2 a ha.1]

lemma tri_neighbors {u : A → S → ℝ} {r : A ↪ ℕ} {x : S → ℝ} (hx : Positive x) {a d e : A}
    (ha : top u r x a) (hd : top u r x d) (he : top u r x e) (had : a ≠ d) (hae : a ≠ e)
    (hde : d ≠ e) (hall : ∀ f, top u r x f → f = a ∨ f = d ∨ f = e) : neighbors u r a d := by
  obtain ⟨m, h1, h2⟩ := exists_dir (retained_indep ha.1 hd.1 he.1 had hae hde)
  rw [score_sub_right] at h1 h2
  refine neighbors_of_dir hx ha hd had m (by linarith) fun f hf h3 h4 => ?_
  rcases hall f hf with h | h | h
  · exact absurd h h3
  · exact absurd h h4
  · rw [h]; linarith

lemma indep_from {u : A → S → ℝ} {r : A ↪ ℕ} {a d e : A} (ha : retained u r a)
    (hd : retained u r d) (he : retained u r e) (had : d ≠ a) (hae : e ≠ a) (hde : d ≠ e) :
    Indep2 (u d - u a) (u e - u a) := by
  intro c f h
  have := retained_indep ha hd he had.symm hae.symm hde (-c) (-f) (by rw [← h]; module)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

lemma tieRank_two {u : A → S → ℝ} {r : A ↪ ℕ} {x : S → ℝ} {c d e : A} (hc : top u r x c)
    (hd : top u r x d) (he : top u r x e) (hdc : d ≠ c) (hec : e ≠ c) (hde : d ≠ e)
    (hspan : ∀ f, top u r x f → ∃ s t : ℝ, u f - u c = s • (u d - u c) + t • (u e - u c)) :
    tieRank (winningRows u r x) = 2 := by
  have hli : LinearIndependent ℝ ![u d - u c, u e - u c] :=
    LinearIndependent.pair_iff.mpr (indep_from hc.1 hd.1 he.1 hdc hec hde)
  have hs : Submodule.span ℝ {h | ∃ a ∈ winningRows u r x, ∃ d ∈ winningRows u r x, h = a - d} =
      Submodule.span ℝ (Set.range ![u d - u c, u e - u c]) := by
    have m1 : u d - u c ∈ Submodule.span ℝ (Set.range ![u d - u c, u e - u c]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have m2 : u e - u c ∈ Submodule.span ℝ (Set.range ![u d - u c, u e - u c]) :=
      Submodule.subset_span ⟨1, rfl⟩
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
      have hm : ∀ f, top u r x f → u f - u c ∈
          Submodule.span ℝ (Set.range ![u d - u c, u e - u c]) := by
        intro f hf
        obtain ⟨s, t, h⟩ := hspan f hf
        rw [h]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ m1) (Submodule.smul_mem _ _ m2)
      have := Submodule.sub_mem _ (hm f hf) (hm g hg)
      rwa [sub_sub_sub_cancel_right] at this
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      apply Submodule.subset_span
      fin_cases i
      · exact ⟨u d, ⟨d, hd, rfl⟩, u c, ⟨c, hc, rfl⟩, rfl⟩
      · exact ⟨u e, ⟨e, he, rfl⟩, u c, ⟨c, hc, rfl⟩, rfl⟩
  unfold tieRank
  rw [hs, finrank_span_eq_card hli, Fintype.card_fin]

lemma para_rebase {a h k c : S → ℝ} {W : Set (S → ℝ)} (hW : W = {a, a + h, a + k, a + h + k})
    (hc : c ∈ W) : ∃ h' k' : S → ℝ, W = {c, c + h', c + k', c + h' + k'} := by
  subst hW
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨h, k, rfl⟩
  · refine ⟨-h, k, ?_⟩
    have e1 : a + h + -h = a := by abel
    have e2 : a + h + -h + k = a + k := by abel
    rw [e2, e1]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine ⟨h, -k, ?_⟩
    have e1 : a + k + h = a + h + k := by abel
    have e2 : a + k + -k = a := by abel
    have e3 : a + h + k + -k = a + h := by abel
    rw [e1, e2, e3]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · refine ⟨-h, -k, ?_⟩
    have e1 : a + h + k + -h = a + k := by abel
    have e2 : a + h + k + -k = a + h := by abel
    have e3 : a + k + -k = a := by abel
    rw [e1, e2, e3]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

lemma junction {u : A → S → ℝ} {r : A ↪ ℕ} {w : S → ℝ} {β : ℝ}
    (hcard : ∀ a d, neighbors u r a d → (differences u a d).card = 2)
    (hj : ordinaryJunctions u r) {x : S → ℝ} (hx : Positive x) {c d e : A} (hc : top u r x c)
    (hd : top u r x d) (he : top u r x e) (hdc : d ≠ c) (hec : e ≠ c) (hde : d ≠ e)
    (hrk : tieRank (winningRows u r x) = 2) :
    (∃ f, top u r x f ∧ neighbors u r c f) ∧
    ∀ v : A → S → ℝ, (∀ a a', top u r x a → top u r x a' → a ≠ c → a' ≠ c → neighbors u r a a' →
        v a' - v a = T w β (u a' - u a)) →
      ∀ a a', top u r x a → top u r x a' → neighbors u r c a → neighbors u r c a' →
        v a - T w β (u a - u c) = v a' - T w β (u a' - u c) := by
  have inj : ∀ {f g}, top u r x f → top u r x g → u f = u g → f = g :=
    fun hf hg h => retained_inj hf.1 hg.1 h
  rcases hj x hx hrk with h3 | ⟨a, h, k, hW⟩
  · -- triangle
    have hsub : ({u c, u d, u e} : Set (S → ℝ)) ⊆ winningRows u r x := by
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨c, hc, rfl⟩
      · exact ⟨d, hd, rfl⟩
      · exact ⟨e, he, rfl⟩
    have h3' : ({u c, u d, u e} : Set (S → ℝ)).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨_, _, _, fun h => hdc (inj hd hc h.symm),
        fun h => hec (inj he hc h.symm), fun h => hde (inj hd he h), rfl⟩
    have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [h3, h3'])
      ((Set.toFinite {a | top u r x a}).image u)
    have hall : ∀ f, top u r x f → f = c ∨ f = d ∨ f = e := by
      intro f hf
      have : u f ∈ ({u c, u d, u e} : Set (S → ℝ)) := by rw [heq]; exact ⟨f, hf, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h | h
      · exact Or.inl (inj hf hc h)
      · exact Or.inr (Or.inl (inj hf hd h))
      · exact Or.inr (Or.inr (inj hf he h))
    refine ⟨⟨d, hd, tri_neighbors hx hc hd he hdc.symm hec.symm hde hall⟩, ?_⟩
    intro v hv a a' ha ha' na na'
    by_cases haa : a = a'
    · rw [haa]
    have hall' : ∀ f, top u r x f → f = a ∨ f = a' ∨ f = c := by
      intro f hf
      have h1 := hall f hf
      have h2 := (hall a ha).resolve_left na.1.symm
      have h3 := (hall a' ha').resolve_left na'.1.symm
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        subst_vars <;> simp_all
    have nn := tri_neighbors hx ha ha' hc haa na.1.symm na'.1.symm hall'
    have e1 := hv a a' ha ha' na.1.symm na'.1.symm nn
    have hcan := triangle_cancel (w := w) (β := β) (p := u a - u c) (q := u a' - u a)
      (s := u c - u a') hx (twoSupp_of_card (hcard _ _ (neighbors_symm na)))
      (twoSupp_of_card (hcard _ _ (neighbors_symm nn))) (twoSupp_of_card (hcard _ _ na'))
      (by abel) (by rw [score_sub_right, top_eq ha hc, sub_self])
      (by rw [score_sub_right, top_eq ha' ha, sub_self])
      (by
        intro s t hst
        have := indep_from hc.1 ha.1 ha'.1 na.1.symm na'.1.symm haa (s - t) t
          (by rw [← hst]; module)
        exact ⟨by linarith [this.1, this.2], this.2⟩)
    rw [← neg_sub (u a') (u c), T_neg, ← e1] at hcan
    have e2 : v a - T w β (u a - u c) - (v a' - T w β (u a' - u c)) =
        -(T w β (u a - u c) + (v a' - v a) + -T w β (u a' - u c)) := by abel
    rw [← sub_eq_zero, e2, hcan, neg_zero]
  · -- parallelogram
    obtain ⟨h, k, hW⟩ := para_rebase hW ⟨c, hc, rfl⟩
    have get : ∀ y, y ∈ winningRows u r x → ∃ f, top u r x f ∧ u f = y := fun y hy => hy
    obtain ⟨f₁, t1, e1⟩ := get (u c + h) (by rw [hW]; simp)
    obtain ⟨f₂, t2, e2⟩ := get (u c + k) (by rw [hW]; simp)
    obtain ⟨f₃, t3, e3⟩ := get (u c + h + k) (by rw [hW]; simp)
    have hall : ∀ f, top u r x f → f = c ∨ f = f₁ ∨ f = f₂ ∨ f = f₃ := by
      intro f hf
      have : u f ∈ winningRows u r x := ⟨f, hf, rfl⟩
      rw [hW] at this
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h | h | h
      · exact Or.inl (inj hf hc h)
      · exact Or.inr (Or.inl (inj hf t1 (h.trans e1.symm)))
      · exact Or.inr (Or.inr (Or.inl (inj hf t2 (h.trans e2.symm))))
      · exact Or.inr (Or.inr (Or.inr (inj hf t3 (h.trans e3.symm))))
    have hhk : Indep2 h k := by
      have H := indep_from hc.1 hd.1 he.1 hdc hec hde
      have d1 : ∀ f, top u r x f → f ≠ c → u f - u c = h ∨ u f - u c = k ∨ u f - u c = h + k := by
        intro f hf hfc
        rcases (hall f hf).resolve_left hfc with h | h | h
        · left; rw [h, e1]; abel
        · right; left; rw [h, e2]; abel
        · right; right; rw [h, e3]; abel
      have hne : u d - u c ≠ u e - u c := fun h => hde (inj hd he (sub_left_injective h))
      intro s t hst
      rcases d1 d hd hdc with a1 | a1 | a1 <;> rcases d1 e he hec with a2 | a2 | a2 <;>
        rw [a1, a2] at H hne
      · exact absurd rfl hne
      · exact H s t hst
      · have := H (s - t) t (by rw [← hst]; module)
        exact ⟨by linarith [this.1, this.2], this.2⟩
      · have := H t s (by rw [← hst]; module)
        exact ⟨this.2, this.1⟩
      · exact absurd rfl hne
      · have := H (t - s) s (by rw [← hst]; module)
        exact ⟨this.2, by linarith [this.1, this.2]⟩
      · have := H t (s - t) (by rw [← hst]; module)
        exact ⟨by linarith [this.1, this.2], this.1⟩
      · have := H s (t - s) (by rw [← hst]; module)
        exact ⟨this.1, by linarith [this.1, this.2]⟩
      · exact absurd rfl hne
    have hkh : Indep2 k h := fun s t hst => (hhk t s (by rw [← hst]; module)).symm
    have h0 : h ≠ 0 := by
      rintro rfl
      have := (hhk 1 0 (by simp)).1
      norm_num at this
    have k0 : k ≠ 0 := by
      rintro rfl
      have := (hhk 0 1 (by simp)).2
      norm_num at this
    have hk0 : h + k ≠ 0 := by
      intro h1
      have := (hhk 1 1 (by simpa using h1)).1
      norm_num at this
    have hhk' : h ≠ k := by
      rintro rfl
      have := (hhk 1 (-1) (by simp)).1
      norm_num at this
    have c1 : c ≠ f₁ := by rintro rfl; exact h0 (by simpa using e1)
    have c2 : c ≠ f₂ := by rintro rfl; exact k0 (by simpa using e2)
    have c3 : c ≠ f₃ := by rintro rfl; exact hk0 (by rw [add_assoc] at e3; simpa using e3)
    have f13 : f₁ ≠ f₃ := by
      rintro rfl; rw [e1] at e3; exact k0 (by simpa using e3)
    have f23 : f₂ ≠ f₃ := by
      rintro rfl; rw [e2] at e3
      exact h0 (by have : u c + h + k = (u c + k) + h := by abel
                   rw [this] at e3; simpa using e3)
    obtain ⟨m, m1, m2⟩ := exists_dir hhk
    obtain ⟨m', m1', m2'⟩ := exists_dir hkh
    have s1 : ∀ y, score y (u f₁) = score y (u c) + score y h := fun y => by
      rw [e1, score_add_right]
    have s2 : ∀ y, score y (u f₂) = score y (u c) + score y k := fun y => by
      rw [e2, score_add_right]
    have s3 : ∀ y, score y (u f₃) = score y (u c) + score y h + score y k := fun y => by
      rw [e3, score_add_right, score_add_right]
    have n1 : neighbors u r c f₁ := by
      refine neighbors_of_dir hx hc t1 c1 ((-1 : ℝ) • m) ?_ fun f hf g1 g2 => ?_
      · rw [s1, score_smul_left _ _ h, m1]; ring
      · rcases ((hall f hf).resolve_left g1).resolve_left g2 with g | g
        · rw [g, s2, score_smul_left _ _ k]; linarith
        · rw [g, s3, score_smul_left _ _ k, score_smul_left _ _ h, m1]; linarith
    have n13 : neighbors u r f₁ f₃ := by
      refine neighbors_of_dir hx t1 t3 f13 m' ?_ fun f hf g1 g2 => ?_
      · rw [s1, s3, m1']; ring
      · rcases hall f hf with g | g | g | g
        · rw [g, s1]; linarith
        · exact absurd g g1
        · rw [g, s1, s2, m1']; linarith
        · exact absurd g g2
    have n23 : neighbors u r f₂ f₃ := by
      refine neighbors_of_dir hx t2 t3 f23 m ?_ fun f hf g1 g2 => ?_
      · rw [s2, s3, m1]; ring
      · rcases hall f hf with g | g | g | g
        · rw [g, s2]; linarith
        · rw [g, s1, s2, m1]; linarith
        · exact absurd g g1
        · exact absurd g g2
    have n3 : ¬ neighbors u r c f₃ := by
      rintro ⟨-, y, hy, tc, t3', hy3⟩
      have q1 := top_eq tc t3'
      have q2 := tc.2 f₁ t1.1
      have q3 := tc.2 f₂ t2.1
      rw [s3] at q1
      rw [s1] at q2
      rw [s2] at q3
      have : top u r y f₁ := top_of_eq tc t1.1 (by rw [s1]; linarith)
      rcases hy3 f₁ this with h | h
      · exact c1 h.symm
      · exact f13 h
    refine ⟨⟨f₁, t1, n1⟩, ?_⟩
    intro v hv
    have r1 := hv f₁ f₃ t1 t3 c1.symm c3.symm n13
    have r2 := hv f₂ f₃ t2 t3 c2.symm c3.symm n23
    have d1 : u f₁ - u c = h := by rw [e1]; abel
    have d2 : u f₂ - u c = k := by rw [e2]; abel
    have d3 : u f₃ - u f₁ = k := by rw [e1, e3]; abel
    have d4 : u f₃ - u f₂ = h := by rw [e2, e3]; abel
    rw [d3] at r1
    rw [d4] at r2
    have key : v f₁ - T w β (u f₁ - u c) = v f₂ - T w β (u f₂ - u c) := by
      rw [d1, d2, ← r1, ← r2]; abel
    have which : ∀ f, top u r x f → neighbors u r c f → f = f₁ ∨ f = f₂ := by
      intro f hf hn
      rcases (hall f hf).resolve_left hn.1.symm with g | g | g
      · exact Or.inl g
      · exact Or.inr g
      · exact absurd (g ▸ hn) n3
    intro a a' ha ha' na na'
    rcases which a ha na with g | g <;> rcases which a' ha' na' with g' | g' <;> rw [g, g']
    · exact key
    · exact key.symm

/-! ### Exit points -/

def kk (u : A → S → ℝ) (z : S → ℝ) (c d : A) : S → ℝ := (score z (u d - u c))⁻¹ • (u d - u c)

def Reg (u : A → S → ℝ) (r : A ↪ ℕ) (c : A) : Set (S → ℝ) :=
  {y | Positive y ∧ ∀ d, retained u r d → d ≠ c → score y (u d - u c) < 0}

lemma isOpen_Reg (u : A → S → ℝ) (r : A ↪ ℕ) (c : A) : IsOpen (Reg u r c) := by
  have : Reg u r c = {y | Positive y} ∩ ⋂ d, ⋂ (_ : retained u r d), ⋂ (_ : d ≠ c),
      {y | score y (u d - u c) < 0} := by ext; simp [Reg]
  rw [this]
  exact isOpen_positive.inter <| isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_score _) continuous_const

lemma Reg_nonempty {u : A → S → ℝ} {r : A ↪ ℕ} {c : A} (hc : retained u r c) :
    (Reg u r c).Nonempty := by
  obtain ⟨x, hx, h⟩ := hc.2
  refine ⟨x, hx, fun d hd hdc => ?_⟩
  have := h d fun e => hdc (retained_inj hd hc e)
  rw [score_sub_right]; linarith

lemma Reg_seg {u : A → S → ℝ} {r : A ↪ ℕ} {c : A} {x y : S → ℝ} (hx : x ∈ Reg u r c)
    (hy : y ∈ Reg u r c) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) • x + s • y ∈ Reg u r c := by
  refine ⟨positive_seg hx.1 hy.1 hs, fun d hd hdc => ?_⟩
  have h1 := hx.2 d hd hdc
  have h2 := hy.2 d hd hdc
  rw [score_add_left, score_smul_left, score_smul_left]
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]; simpa using h1
  · have := mul_neg_of_pos_of_neg h h2
    have := mul_nonneg (sub_nonneg.mpr hs.2) (neg_nonneg.mpr h1.le)
    linarith

lemma kk_inj {u : A → S → ℝ} {r : A ↪ ℕ} {z : S → ℝ} {c d e : A} (hc : retained u r c)
    (hd : retained u r d) (he : retained u r e) (zd : 0 < score z (u d - u c))
    (ze : 0 < score z (u e - u c)) (h : kk u z c d = kk u z c e) : d = e := by
  by_contra hde
  have hdc : d ≠ c := by rintro rfl; rw [sub_self, score_zero_right] at zd; exact lt_irrefl _ zd
  have hec : e ≠ c := by rintro rfl; rw [sub_self, score_zero_right] at ze; exact lt_irrefl _ ze
  have := (indep_from hc hd he hdc hec hde (score z (u d - u c))⁻¹ (-(score z (u e - u c))⁻¹) (by
    unfold kk at h; rw [h]; module)).1
  exact (inv_pos.mpr zd).ne' this

lemma exit_point {u : A → S → ℝ} {r : A ↪ ℕ} {c : A} (hc : retained u r c) {z y : S → ℝ}
    (hz : Positive z) (hy : y ∈ Reg u r c) {e : A} (he : retained u r e)
    (hze : 0 < score z (u e - u c))
    (hmax : ∀ d, retained u r d → 0 < score z (u d - u c) →
      score y (kk u z c d) ≤ score y (kk u z c e)) :
    ∃ x, Positive x ∧ top u r x c ∧ ∀ d, top u r x d ↔ d = c ∨
      (retained u r d ∧ 0 < score z (u d - u c) ∧ score y (kk u z c d) = score y (kk u z c e)) := by
  have hec : e ≠ c := by rintro rfl; rw [sub_self, score_zero_right] at hze; exact lt_irrefl _ hze
  have hslope : ∀ d, 0 < score z (u d - u c) →
      score y (u d - u c) = score z (u d - u c) * score y (kk u z c d) := by
    intro d hd
    rw [kk, score_smul_right]; field_simp
  set σ := score y (kk u z c e)
  have hσ : σ < 0 := by
    have h1 := hy.2 e he hec
    rw [hslope e hze] at h1
    by_contra h0
    push Not at h0
    linarith [mul_nonneg hze.le h0]
  let x := y + (-σ) • z
  have hsx : ∀ v, score x v = score y v - σ * score z v := fun v => by
    simp only [x, score_add_left, score_smul_left]; ring
  have key : ∀ d, retained u r d → score x (u d - u c) ≤ 0 ∧ (score x (u d - u c) = 0 ↔
      d = c ∨ (retained u r d ∧ 0 < score z (u d - u c) ∧ score y (kk u z c d) = σ)) := by
    intro d hd
    by_cases hdc : d = c
    · subst hdc; simp [score_zero_right]
    have h1 := hy.2 d hd hdc
    by_cases h2 : 0 < score z (u d - u c)
    · have h3 : score x (u d - u c) = score z (u d - u c) * (score y (kk u z c d) - σ) := by
        rw [hsx, hslope d h2]; ring
      have h4 := hmax d hd h2
      refine ⟨?_, ?_⟩
      · rw [h3]; exact mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
      · rw [h3, mul_eq_zero, sub_eq_zero]
        simp [hdc, hd, h2, h2.ne']
    · push Not at h2
      have h3 : score x (u d - u c) < 0 := by
        rw [hsx]
        have := mul_nonneg_of_nonpos_of_nonpos hσ.le h2
        linarith
      refine ⟨h3.le, ?_⟩
      simp [hdc, h3.ne, not_lt.mpr h2]
  have hxc : top u r x c := ⟨hc, fun d hd => by
    have := (key d hd).1
    rw [score_sub_right] at this; linarith⟩
  refine ⟨x, fun i => ?_, hxc, fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · have := hy.1 i
    have := mul_pos (neg_pos.mpr hσ) (hz i)
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  · refine (key d hd.1).2.mp ?_
    rw [score_sub_right, top_eq hd hxc, sub_self]
  · have hr : retained u r d := by
      rcases hd with rfl | h
      · exact hc
      · exact h.1
    have := (key d hr).2.mpr hd
    rw [score_sub_right] at this
    exact top_of_eq hxc hr (by linarith)

lemma exists_improving {u : A → S → ℝ} {r : A ↪ ℕ} {c : A} (hc : retained u r c) {y : S → ℝ}
    (hy : Positive y) (h : ∃ d, retained u r d ∧ 0 < score y (u d - u c)) :
    ∃ d, neighbors u r c d ∧ 0 < score y (u d - u c) := by
  obtain ⟨x, hx, hxn⟩ := avoid (fun t : A × A => kk u y c t.1 - kk u y c t.2) (isOpen_Reg u r c)
    (Reg_nonempty hc)
  obtain ⟨e, ⟨he, hye⟩, hmax⟩ := Set.exists_max_image
    {d | retained u r d ∧ 0 < score y (u d - u c)} (fun d => score x (kk u y c d))
    (Set.toFinite _) h
  obtain ⟨w, hw, tc, tops⟩ := exit_point hc hy hx he hye fun d h1 h2 => hmax d ⟨h1, h2⟩
  have hec : e ≠ c := by rintro rfl; rw [sub_self, score_zero_right] at hye; exact lt_irrefl _ hye
  refine ⟨e, ⟨hec.symm, w, hw, tc, (tops e).mpr (Or.inr ⟨he, hye, rfl⟩), fun j hj => ?_⟩, hye⟩
  rcases (tops j).mp hj with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  · right
    by_contra hje
    refine hxn (j, e) (fun h0 => hje (kk_inj hc h1 he h2 hye (sub_eq_zero.mp h0))) ?_
    rw [score_sub_right, h3, sub_self]

/-- points of the region from which one exits first through a prescribed neighbour -/
lemma near_nonempty {u : A → S → ℝ} {r : A ↪ ℕ} {z : S → ℝ} {c e : A} (hn : neighbors u r c e)
    (hze : 0 < score z (u e - u c)) :
    (Reg u r c ∩ {y | ∀ d, retained u r d → 0 < score z (u d - u c) → d ≠ e →
      score y (kk u z c d) < score y (kk u z c e)}).Nonempty := by
  obtain ⟨w, hw, hw0⟩ := patch_nonempty hn
  have hwe : score w (u e - u c) = 0 := by rw [score_sub_right] at hw0 ⊢; linarith
  have hneg : ∀ d, retained u r d → d ≠ c → d ≠ e → score w (u d - u c) < 0 := by
    intro d h1 h2 h3
    have := (hw.2 d h1 h2 h3).1
    rw [score_sub_right]; linarith
  have hc : Continuous (fun t : ℝ => w + (-t) • z) := by fun_prop
  have hl : Tendsto (fun t : ℝ => w + (-t) • z) (𝓝[>] 0) (𝓝 w) :=
    (hc.tendsto' 0 w (by simp)).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ y in 𝓝 w, ∀ d, retained u r d → d ≠ c → d ≠ e → score y (u d - u c) < 0 ∧
      (0 < score z (u d - u c) → score y (kk u z c d) < score y (kk u z c e)) := by
    rw [eventually_all]; intro d
    by_cases hd : retained u r d ∧ d ≠ c ∧ d ≠ e
    swap
    · filter_upwards with y h1 h2 h3 using absurd ⟨h1, h2, h3⟩ hd
    have hd' := hneg d hd.1 hd.2.1 hd.2.2
    have g1 := ((continuous_score (u d - u c)).tendsto w).eventually (gt_mem_nhds hd')
    by_cases hzd : 0 < score z (u d - u c)
    · have g2 : score w (kk u z c d) < score w (kk u z c e) := by
        simp only [kk, score_smul_right, hwe, mul_zero]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr hzd) hd'
      filter_upwards [g1, ((continuous_score _).tendsto w).eventually_lt
        ((continuous_score _).tendsto w) g2] with y a1 a2 _ _ _ using ⟨a1, fun _ => a2⟩
    · filter_upwards [g1] with y a1 _ _ _ using ⟨a1, fun h => absurd h hzd⟩
  obtain ⟨t, ⟨a1, a2⟩, a3⟩ := (((hl.eventually (isOpen_positive.mem_nhds hw.1)).and
    (hl.eventually h1)).and self_mem_nhdsWithin).exists
  have a3' : 0 < t := a3
  refine ⟨w + (-t) • z, ⟨a1, fun d hd hdc => ?_⟩, fun d hd hzd hde => ?_⟩
  · by_cases hde : d = e
    · rw [hde, score_add_left, score_smul_left, hwe]
      have := mul_pos a3' hze
      linarith
    · exact (a2 d hd hdc hde).1
  · have hdc : d ≠ c := by
      rintro rfl; rw [sub_self, score_zero_right] at hzd; exact lt_irrefl _ hzd
    exact (a2 d hd hdc hde).2 hzd

lemma consistent {u : A → S → ℝ} {r : A ↪ ℕ} {w : S → ℝ} {β : ℝ}
    (hcard : ∀ a d, neighbors u r a d → (differences u a d).card = 2)
    (hj : ordinaryJunctions u r) {c : A} (hc : retained u r c) {z : S → ℝ} (hz : Positive z)
    (v : A → S → ℝ) (hv : ∀ a d, 0 < score z (u a - u c) → 0 < score z (u d - u c) →
      neighbors u r a d → v d - v a = T w β (u d - u a))
    {d₁ d₂ : A} (n1 : neighbors u r c d₁) (z1 : 0 < score z (u d₁ - u c))
    (n2 : neighbors u r c d₂) (z2 : 0 < score z (u d₂ - u c)) :
    v d₁ - T w β (u d₁ - u c) = v d₂ - T w β (u d₂ - u c) := by
  have hret : ∀ {a d}, neighbors u r a d → retained u r d := by
    rintro a d ⟨-, _, -, -, h, -⟩; exact h.1
  let Un : A → Set (S → ℝ) := fun e => Reg u r c ∩ {y | ∀ d, retained u r d →
    0 < score z (u d - u c) → d ≠ e → score y (kk u z c d) < score y (kk u z c e)}
  have hUn : ∀ e, IsOpen (Un e) := by
    intro e
    refine (isOpen_Reg u r c).inter ?_
    have : {y | ∀ d, retained u r d → 0 < score z (u d - u c) → d ≠ e →
        score y (kk u z c d) < score y (kk u z c e)} = ⋂ d, ⋂ (_ : retained u r d),
        ⋂ (_ : 0 < score z (u d - u c)), ⋂ (_ : d ≠ e),
          {y | score y (kk u z c d) < score y (kk u z c e)} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_score _) (continuous_score _)
  obtain ⟨y₁, hy1, y₂, hy2, hreg⟩ := regseg
    (fun t : A × A × A => kk u z c t.1 - kk u z c t.2.1)
    (fun t : A × A × A => kk u z c t.1 - kk u z c t.2.2) (hUn d₁) (hUn d₂)
    (near_nonempty n1 z1) (near_nonempty n2 z2)
  let γ : ℝ → S → ℝ := fun s => (1 - s) • y₁ + s • y₂
  have hγ : Continuous γ := by fun_prop
  let Mx : ℝ → A → Prop := fun s d => ∀ f, retained u r f → 0 < score z (u f - u c) →
    score (γ s) (kk u z c f) ≤ score (γ s) (kk u z c d)
  -- rank two whenever two improving rows tie
  have hrank : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, top u r x c → ∀ e, retained u r e →
      0 < score z (u e - u c) → (∀ d, top u r x d ↔ d = c ∨ (retained u r d ∧
        0 < score z (u d - u c) ∧ score (γ s) (kk u z c d) = score (γ s) (kk u z c e))) →
      ∀ d, top u r x d → d ≠ c → d ≠ e → tieRank (winningRows u r x) = 2 := by
    intro s hs x tc e he hze tops d hd hdc hde
    have hec : e ≠ c := by
      rintro rfl; rw [sub_self, score_zero_right] at hze; exact lt_irrefl _ hze
    have te : top u r x e := (tops e).mpr (Or.inr ⟨he, hze, rfl⟩)
    obtain ⟨-, hzd, sd⟩ := ((tops d).mp hd).resolve_left hdc
    refine tieRank_two tc hd te hdc hec hde fun f hf => ?_
    rcases (tops f).mp hf with rfl | ⟨hrf, hzf, sf⟩
    · exact ⟨0, 0, by simp⟩
    have hno : ¬ Indep2 (kk u z c d - kk u z c e) (kk u z c d - kk u z c f) := fun hi =>
      hreg (d, e, f) hi s hs ⟨by
        change score (γ s) _ = 0
        rw [score_sub_right, sd, sub_self], by
        change score (γ s) _ = 0
        rw [score_sub_right, sd, sf, sub_self]⟩
    unfold Indep2 at hno
    push Not at hno
    obtain ⟨a, b, hab, hne⟩ := hno
    have hb0 : b ≠ 0 := by
      rintro rfl
      have ha0 : a ≠ 0 := fun h => hne h rfl
      rw [zero_smul, add_zero] at hab
      have := (smul_eq_zero.mp hab).resolve_left ha0
      exact hde (kk_inj hc hd.1 he hzd hze (sub_eq_zero.mp this))
    have ef : kk u z c f = ((a + b) / b) • kk u z c d - (a / b) • kk u z c e := by
      have h1 : b • kk u z c f = (a + b) • kk u z c d - a • kk u z c e := by
        rw [← sub_eq_zero, ← neg_eq_zero, ← hab]; module
      have h2 : kk u z c f = b⁻¹ • (b • kk u z c f) := by rw [smul_smul, inv_mul_cancel₀ hb0, one_smul]
      rw [h2, h1, smul_sub, smul_smul, smul_smul]
      congr 2 <;> ring
    have hf' : u f - u c = score z (u f - u c) • kk u z c f := by
      rw [kk, smul_smul, mul_inv_cancel₀ hzf.ne', one_smul]
    refine ⟨score z (u f - u c) * ((a + b) / b) * (score z (u d - u c))⁻¹,
      -(score z (u f - u c) * (a / b) * (score z (u e - u c))⁻¹), ?_⟩
    calc u f - u c = score z (u f - u c) • kk u z c f := hf'
      _ = _ := by rw [ef, kk, kk]; module
  have hcl : ∀ P : A → Prop, IsClosed {s : ℝ | ∃ d, P d ∧ Mx s d} := by
    intro P
    have : {s : ℝ | ∃ d, P d ∧ Mx s d} = ⋃ d ∈ {d | P d}, ⋂ f, ⋂ (_ : retained u r f),
        ⋂ (_ : 0 < score z (u f - u c)),
          {s | score (γ s) (kk u z c f) ≤ score (γ s) (kk u z c d)} := by ext; simp [Mx]
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun d _ => isClosed_iInter fun f =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le ((continuous_score _).comp hγ) ((continuous_score _).comp hγ)
  let φ : A → S → ℝ := fun d => v d - T w β (u d - u c)
  let P₁ : A → Prop := fun d => neighbors u r c d ∧ 0 < score z (u d - u c) ∧ φ d = φ d₁
  let P₂ : A → Prop := fun d => neighbors u r c d ∧ 0 < score z (u d - u c) ∧ φ d ≠ φ d₁
  have hR : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ Reg u r c := fun s hs => Reg_seg hy1.1 hy2.1 hs
  have hMx : ∀ y e, y ∈ Un e → ∀ f, retained u r f → 0 < score z (u f - u c) →
      score y (kk u z c f) ≤ score y (kk u z c e) := by
    intro y e hy f hf hzf
    by_cases h : f = e
    · rw [h]
    · exact (hy.2 f hf hzf h).le
  change φ d₁ = φ d₂
  by_contra hne
  obtain ⟨s, hs, ⟨d, ⟨nd, zd, pd⟩, md⟩, e, ⟨ne, ze, pe⟩, me⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _
      (hcl P₁) (hcl P₂) (by
        intro s hs
        obtain ⟨e, ⟨he, hze⟩, hmax⟩ := Set.exists_max_image
          {d | retained u r d ∧ 0 < score z (u d - u c)} (fun d => score (γ s) (kk u z c d))
          (Set.toFinite _) ⟨d₁, hret n1, z1⟩
        obtain ⟨x, hx, tc, tops⟩ := exit_point hc hz (hR s hs) he hze fun d h1 h2 => hmax d ⟨h1, h2⟩
        have hec : e ≠ c := by
          rintro rfl; rw [sub_self, score_zero_right] at hze; exact lt_irrefl _ hze
        have te : top u r x e := (tops e).mpr (Or.inr ⟨he, hze, rfl⟩)
        obtain ⟨f, tf, nf⟩ : ∃ f, top u r x f ∧ neighbors u r c f := by
          by_cases hs1 : ∀ d, top u r x d → d = c ∨ d = e
          · exact ⟨e, te, hec.symm, x, hx, tc, te, hs1⟩
          · push Not at hs1
            obtain ⟨d, td, hdc, hde⟩ := hs1
            exact (junction (w := w) (β := β) hcard hj hx tc td te hdc hec hde
              (hrank s hs x tc e he hze tops d td hdc hde)).1
        obtain ⟨-, zf, sf⟩ := ((tops f).mp tf).resolve_left nf.1.symm
        have mf : Mx s f := fun g h1 h2 => by rw [sf]; exact hmax g ⟨h1, h2⟩
        by_cases hφ : φ f = φ d₁
        · exact Or.inl ⟨f, ⟨nf, zf, hφ⟩, mf⟩
        · exact Or.inr ⟨f, ⟨nf, zf, hφ⟩, mf⟩)
      ⟨0, by simp, d₁, ⟨n1, z1, rfl⟩, by
        intro f h1 h2; simp only [γ, sub_zero, one_smul, zero_smul, add_zero]
        exact hMx y₁ d₁ hy1 f h1 h2⟩
      ⟨1, by simp, d₂, ⟨n2, z2, fun h => hne h.symm⟩, by
        intro f h1 h2; simp only [γ, sub_self, one_smul, zero_smul, zero_add]
        exact hMx y₂ d₂ hy2 f h1 h2⟩
  have hde : d ≠ e := by rintro rfl; exact pe pd
  obtain ⟨x, hx, tc, tops⟩ := exit_point hc hz (hR s hs) (hret ne) ze me
  have te : top u r x e := (tops e).mpr (Or.inr ⟨hret ne, ze, rfl⟩)
  have td : top u r x d := (tops d).mpr (Or.inr ⟨hret nd, zd,
    le_antisymm (me d (hret nd) zd) (md e (hret ne) ze)⟩)
  have hJ := (junction (w := w) (β := β) hcard hj hx tc td te nd.1.symm ne.1.symm hde
    (hrank s hs x tc e (hret ne) ze tops d td nd.1.symm hde)).2 v
    (fun a a' ta ta' hac hac' hn => hv a a' (((tops a).mp ta).resolve_left hac).2.1
      (((tops a').mp ta').resolve_left hac').2.1 hn) d e td te nd ne
  exact pe (hJ.symm.trans pd)

/-! ### The global table -/

lemma exists_potential {u : A → S → ℝ} {r : A ↪ ℕ} {w : S → ℝ} {β : ℝ}
    (hcard : ∀ a d, neighbors u r a d → (differences u a d).card = 2)
    (hj : ordinaryJunctions u r) {z : S → ℝ} (hz : Positive z)
    (hsep : ∀ a d, u a ≠ u d → score z (u a) ≠ score z (u d)) (N : ℕ) :
    ∀ U : Finset A, U.card = N → (∀ a ∈ U, retained u r a) →
      (∀ a ∈ U, ∀ d, retained u r d → score z (u a) < score z (u d) → d ∈ U) →
      ∃ v : A → S → ℝ, ∀ a ∈ U, ∀ d ∈ U, neighbors u r a d → v d - v a = T w β (u d - u a) := by
  induction N with
  | zero =>
    intro U hU _ _
    rw [Finset.card_eq_zero] at hU
    subst hU
    exact ⟨0, by simp⟩
  | succ N ih =>
    intro U hU hret hup
    obtain ⟨c, hcU, hmin⟩ := U.exists_min_image (fun a => score z (u a))
      (Finset.card_pos.mp (by omega))
    have hc := hret c hcU
    have habove : ∀ a ∈ U, a ≠ c → 0 < score z (u a - u c) := by
      intro a ha hac
      have h1 := hmin a ha
      have h2 := hsep a c fun h => hac (retained_inj (hret a ha) hc h)
      rw [score_sub_right]
      have := lt_of_le_of_ne h1 (Ne.symm h2)
      linarith
    obtain ⟨v, hv⟩ := ih (U.erase c) (by rw [Finset.card_erase_of_mem hcU, hU]; rfl)
      (fun a ha => hret a (Finset.mem_of_mem_erase ha)) (fun a ha d hd hlt => by
        have haU := Finset.mem_of_mem_erase ha
        refine Finset.mem_erase.mpr ⟨?_, hup a haU d hd hlt⟩
        rintro rfl
        exact absurd (hmin a haU) (not_le.mpr hlt))
    have hv' : ∀ a d, 0 < score z (u a - u c) → 0 < score z (u d - u c) → neighbors u r a d →
        v d - v a = T w β (u d - u a) := by
      intro a d ha hd hn
      have hmem : ∀ a, retained u r a → 0 < score z (u a - u c) → a ∈ U.erase c := by
        intro a hra ha
        refine Finset.mem_erase.mpr ⟨?_, hup c hcU a hra (by rw [score_sub_right] at ha; linarith)⟩
        rintro rfl
        rw [sub_self, score_zero_right] at ha; exact lt_irrefl _ ha
      obtain ⟨-, _, -, t1, t2, -⟩ := id hn
      exact hv a (hmem a t1.1 ha) d (hmem d t2.1 hd) hn
    by_cases hex : ∃ d₁ ∈ U, neighbors u r c d₁
    · obtain ⟨d₁, h1U, n1⟩ := hex
      have z1 := habove d₁ h1U n1.1.symm
      have hupd : ∀ a, a ≠ c →
          Function.update v c (v d₁ - T w β (u d₁ - u c)) a = v a := fun a ha =>
        Function.update_of_ne ha _ _
      have main : ∀ d ∈ U, neighbors u r c d →
          v d - (v d₁ - T w β (u d₁ - u c)) = T w β (u d - u c) := by
        intro d hd hn
        rw [consistent (w := w) (β := β) hcard hj hc hz v hv' n1 z1 hn (habove d hd hn.1.symm)]
        abel
      refine ⟨Function.update v c (v d₁ - T w β (u d₁ - u c)), fun a ha d hd hn => ?_⟩
      by_cases hac : a = c
      · subst hac
        rw [hupd d hn.1.symm, Function.update_self]
        exact main d hd hn
      · by_cases hdc : d = c
        · subst hdc
          rw [hupd a hn.1, Function.update_self, ← neg_sub, main a ha (neighbors_symm hn), ← T_neg,
            neg_sub]
        · rw [hupd a hac, hupd d hdc]
          exact hv' a d (habove a ha hac) (habove d hd hdc) hn
    · push Not at hex
      refine ⟨v, fun a ha d hd hn => ?_⟩
      have hac : a ≠ c := by rintro rfl; exact hex d hd hn
      have hdc : d ≠ c := by rintro rfl; exact hex a ha (neighbors_symm hn)
      exact hv' a d (habove a ha hac) (habove d hd hdc) hn

theorem power_representation [Nonempty S] [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ)
    (w : S → ℝ) (hw : Positive w) (β : ℝ) (hβ : 0 < β) (hne : β ≠ 1)
    (h : ∀ a d, neighbors u r a d → (differences u a d).card = 2)
    (hj : ordinaryJunctions u r) :
    ∃ v, explains u r w β v := by
  obtain ⟨z, hz, hzn⟩ := avoid (fun t : A × A => u t.1 - u t.2) isOpen_positive
    ⟨1, positive_one⟩
  have hsep : ∀ a d, u a ≠ u d → score z (u a) ≠ score z (u d) := by
    intro a d had he
    refine hzn (a, d) (sub_ne_zero.mpr had) ?_
    rw [score_sub_right, he, sub_self]
  have hb : Separates u z := ⟨hz, hsep⟩
  obtain ⟨v, hv⟩ := exists_potential (w := w) (β := β) h hj hz hsep _
    (Finset.univ.filter fun a => retained u r a) rfl (by simp)
    (by intro a _ d hd _; simpa using hd)
  have hv' : ∀ a d, neighbors u r a d → v d - v a = T w β (u d - u a) := by
    intro a d hn
    obtain ⟨-, _, -, t1, t2, -⟩ := id hn
    exact hv a (by simpa using t1.1) d (by simpa using t2.1) hn
  let a₀ := pick u r z z
  have ha₀ : retained u r a₀ := pick_retained r hb fun i => (hz i).le
  refine ⟨fun a => if retained u r a then v a else v a₀ - 1, fun x hx a ta huniq => ?_⟩
  have himp : ∀ d, retained u r d → d ≠ a → ∃ e, retained u r e ∧ score x (v d) < score x (v e) := by
    intro d hd hda
    have h1 : 0 < score (distorted w β x) (u a - u d) := by
      rw [score_sub_right]
      have h2 := lt_of_le_of_ne (ta.2 d hd) fun he => hda (huniq d (top_of_eq ta hd he))
      linarith
    obtain ⟨e, n, he⟩ := exists_improving hd (distorted_pos hw β hx) ⟨a, ta.1, h1⟩
    have h3 := T_improve hw hβ hx (twoSupp_of_card (h _ _ (neighbors_symm n))) he
    rw [← hv' d e n, score_sub_right] at h3
    obtain ⟨-, _, -, -, t2, -⟩ := id n
    exact ⟨e, t2.1, by linarith⟩
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {d | retained u r d} (fun d => score x (v d))
    (Set.toFinite _) ⟨a, ta.1⟩
  have hma : m = a := by
    by_contra hne
    obtain ⟨e, he, hlt⟩ := himp m hm hne
    exact absurd (hmax e he) (not_le.mpr hlt)
  subst hma
  intro d hdm
  simp only [ta.1, ite_true]
  by_cases hd : retained u r d
  · simp only [hd, ite_true]
    obtain ⟨e, he, hlt⟩ := himp d hd hdm
    exact lt_of_lt_of_le hlt (hmax e he)
  · simp only [hd, ite_false]
    rw [score_sub_right]
    have h1 := hmax a₀ ha₀
    have h2 : 0 < score x 1 := by
      have : score x 1 = ∑ i, x i := by simp [score]
      rw [this]
      exact Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
    linarith

end HiddenMistakes
