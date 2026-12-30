module
public import Mathlib
@[expose] public section

noncomputable section

namespace SpeciesRescue

open Filter Topology

variable {N S : ℕ}

abbrev Population (N S : ℕ) := Fin N → Fin S

def count (x : Population N S) (i : Fin S) : ℕ :=
  (Finset.univ.filter fun v => x v = i).card

def live (x : Population N S) : Prop := ∀ i, 0 < count x i

/-- Newest event first. Each entry records the old population, victim, draft and final label. -/
abbrev History (N S : ℕ) :=
  List (Population N S × Fin N × Fin N × Fin S)

/-- Conditional probabilities of each final label, with both current sites supplied. -/
abbrev Rule (N S : ℕ) :=
  History N S → Population N S → Fin N → Fin N → Fin S → ℝ

def valid (r : Rule N S) : Prop :=
  ∀ h x v p, (∀ i, 0 ≤ r h x v p i) ∧ (∑ i, r h x v p i) = 1 ∧
    ∀ i, count x i = 0 → r h x v p i = 0

/-- Both sites are independent uniform draws from x, including the diagonal v = p. -/
def step (r : Rule N S) (f : History N S → Population N S → ℝ)
    (h : History N S) (x : Population N S) : ℝ :=
  (∑ v, ∑ p, ∑ i, r h x v p i *
    f ((x, v, p, i) :: h) (Function.update x v i)) / (N : ℝ)^2

def expect (r : Rule N S) (x : Population N S) :
    ℕ → (History N S → Population N S → ℝ) → ℝ
  | 0, f => f [] x
  | t + 1, f => expect r x t (step r f)

/-- Average over the draft inside TV and over the victim outside TV. -/
def price (r : Rule N S) (h : History N S) (x : Population N S) : ℝ :=
  (∑ v : Fin N, (∑ i : Fin S,
    |(∑ p : Fin N, r h x v p i) / (N : ℝ) - (count x i : ℝ) / N|) / 2) / N

def average (r : Rule N S) (x : Population N S) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, expect r x t (price r)) / T

def permanent (r : Rule N S) (x : Population N S) : Prop :=
  ∀ t, expect r x t (fun _ y => if ∀ i, 0 < count y i then 1 else 0) = 1

def cost (r : Rule N S) (x : Population N S) : ℝ :=
  limsup (average r x) atTop

def optimum (x : Population N S) : ℝ :=
  sInf {c : ℝ | ∃ r : Rule N S, valid r ∧ permanent r x ∧ cost r x = c}

/-- Terms with j ≥ K vanish, also when K is an integer. -/
def denominator (N : ℕ) (K : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 N, max 0 (1 - (j : ℝ) / K) * (N : ℝ)^2 /
    ((j : ℝ) * ((N : ℝ) - j))

def lowerBound (N S : ℕ) (K : ℝ) : ℝ :=
  ((S : ℝ) - (N : ℝ) / K) / denominator N K

/-! ### Library: finite expectations -/

lemma step_add (r : Rule N S) (f g : History N S → Population N S → ℝ) (h : History N S)
    (x : Population N S) :
    step r (fun h y => f h y + g h y) h x = step r f h x + step r g h x := by
  simp only [step, mul_add, Finset.sum_add_distrib, add_div]

lemma step_mul (r : Rule N S) (c : ℝ) (f : History N S → Population N S → ℝ) (h : History N S)
    (x : Population N S) :
    step r (fun h y => c * f h y) h x = c * step r f h x := by
  unfold step
  rw [← mul_div_assoc]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

lemma step_const (r : Rule N S) (hr : valid r) (hN : 0 < N) (c : ℝ) (h : History N S)
    (x : Population N S) : step r (fun _ _ => c) h x = c := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold step
  simp only [← Finset.sum_mul, (hr _ _ _ _).2.1, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma step_mono (r : Rule N S) (hr : valid r) {f g : History N S → Population N S → ℝ}
    (H : ∀ h y, f h y ≤ g h y) (h : History N S) (x : Population N S) :
    step r f h x ≤ step r g h x := by
  unfold step
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (H _ _) ((hr h x v p).1 i)

lemma expect_add (r : Rule N S) (x : Population N S) (t : ℕ) :
    ∀ f g : History N S → Population N S → ℝ,
    expect r x t (fun h y => f h y + g h y) = expect r x t f + expect r x t g := by
  induction t with
  | zero => intro f g; rfl
  | succ t ih =>
    intro f g
    simp only [expect]
    rw [← ih]
    congr 1
    funext h y
    exact step_add r f g h y

lemma expect_mul (r : Rule N S) (x : Population N S) (t : ℕ) :
    ∀ (c : ℝ) (f : History N S → Population N S → ℝ),
    expect r x t (fun h y => c * f h y) = c * expect r x t f := by
  induction t with
  | zero => intro c f; rfl
  | succ t ih =>
    intro c f
    simp only [expect]
    rw [← ih]
    congr 1
    funext h y
    exact step_mul r c f h y

lemma expect_const (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) (t : ℕ)
    (c : ℝ) : expect r x t (fun _ _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [expect]
    have : step r (fun _ _ => c) = fun _ _ => c := by
      funext h y; exact step_const r hr hN c h y
    rw [this, ih]

lemma expect_mono (r : Rule N S) (hr : valid r) (x : Population N S) (t : ℕ) :
    ∀ {f g : History N S → Population N S → ℝ}, (∀ h y, f h y ≤ g h y) →
    expect r x t f ≤ expect r x t g := by
  induction t with
  | zero => intro f g H; exact H _ _
  | succ t ih => intro f g H; exact ih (step_mono r hr H)

/-- Bounded observables. -/
def Bd (f : History N S → Population N S → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ h y, |f h y| ≤ M

lemma Bd.of_pop (F : Population N S → ℝ) : Bd (fun (_ : History N S) y => F y) := by
  refine ⟨∑ y, |F y|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun _ y => ?_⟩
  exact Finset.single_le_sum (f := fun y => |F y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)

lemma Bd.add {f g : History N S → Population N S → ℝ} (hf : Bd f) (hg : Bd g) :
    Bd (fun h y => f h y + g h y) := by
  obtain ⟨A, hA, hA'⟩ := hf
  obtain ⟨B, hB, hB'⟩ := hg
  exact ⟨A + B, by positivity, fun h y => (abs_add_le _ _).trans (add_le_add (hA' h y) (hB' h y))⟩

lemma Bd.mul {f : History N S → Population N S → ℝ} (hf : Bd f) (c : ℝ) :
    Bd (fun h y => c * f h y) := by
  obtain ⟨A, hA, hA'⟩ := hf
  refine ⟨|c| * A, by positivity, fun h y => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hA' h y) (abs_nonneg _)

lemma Bd.step {f : History N S → Population N S → ℝ} (hf : Bd f) {r : Rule N S} (hr : valid r)
    (hN : 0 < N) : Bd (step r f) := by
  obtain ⟨A, hA, hA'⟩ := hf
  refine ⟨A, hA, fun h y => abs_le.2 ⟨?_, ?_⟩⟩
  · rw [← step_const r hr hN (-A) h y]
    exact step_mono r hr (fun h y => (abs_le.1 (hA' h y)).1) h y
  · conv_rhs => rw [← step_const r hr hN A h y]
    exact step_mono r hr (fun h y => (abs_le.1 (hA' h y)).2) h y

lemma expect_mono_live (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (hs : permanent r x) (t : ℕ) {f g : History N S → Population N S → ℝ} (hf : Bd f) (hg : Bd g)
    (H : ∀ h y, live y → f h y ≤ g h y) : expect r x t f ≤ expect r x t g := by
  obtain ⟨A, hA, hA'⟩ := hf
  obtain ⟨B, hB, hB'⟩ := hg
  have h1 : expect r x t f ≤ expect r x t (fun h y => g h y + (A + B) * (1 + (-1) *
      (if ∀ i, 0 < count y i then (1 : ℝ) else 0))) := by
    refine expect_mono r hr x t fun h y => ?_
    by_cases hy : ∀ i, 0 < count y i
    · have := H h y hy
      rw [if_pos hy]; linarith
    · rw [if_neg hy]
      have h1 := (abs_le.1 (hA' h y)).2
      have h2 := (abs_le.1 (hB' h y)).1
      linarith
  rw [expect_add, expect_mul, expect_add, expect_mul, hs t, expect_const r hr hN] at h1
  linarith

/-- Time average of an observable. -/
def avgE (r : Rule N S) (x : Population N S) (T : ℕ) (f : History N S → Population N S → ℝ) : ℝ :=
  (∑ t ∈ Finset.range T, expect r x t f) / T

lemma average_eq (r : Rule N S) (x : Population N S) (T : ℕ) :
    average r x T = avgE r x T (price r) := rfl

lemma avgE_add (r : Rule N S) (x : Population N S) (T : ℕ)
    (f g : History N S → Population N S → ℝ) :
    avgE r x T (fun h y => f h y + g h y) = avgE r x T f + avgE r x T g := by
  simp only [avgE, expect_add, Finset.sum_add_distrib, add_div]

lemma avgE_mul (r : Rule N S) (x : Population N S) (T : ℕ) (c : ℝ)
    (f : History N S → Population N S → ℝ) :
    avgE r x T (fun h y => c * f h y) = c * avgE r x T f := by
  simp only [avgE, expect_mul, ← Finset.mul_sum, mul_div_assoc]

lemma avgE_const (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) {T : ℕ}
    (hT : 0 < T) (c : ℝ) : avgE r x T (fun _ _ => c) = c := by
  have : (T : ℝ) ≠ 0 := by positivity
  simp only [avgE, expect_const r hr hN, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

lemma avgE_mono_live (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (hs : permanent r x) (T : ℕ) {f g : History N S → Population N S → ℝ} (hf : Bd f) (hg : Bd g)
    (H : ∀ h y, live y → f h y ≤ g h y) : avgE r x T f ≤ avgE r x T g := by
  unfold avgE
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun t _ => expect_mono_live r hr hN x hs t hf hg H

lemma avgE_drift (r : Rule N S) (x : Population N S) (T : ℕ)
    (f : History N S → Population N S → ℝ) :
    avgE r x T (fun h y => step r f h y + (-1) * f h y) = (expect r x T f - f [] x) / T := by
  unfold avgE
  congr 1
  simp only [expect_add, expect_mul]
  have := Finset.sum_range_sub (fun t => expect r x t f) T
  simp only [expect] at this
  rw [← this]
  exact Finset.sum_congr rfl fun t _ => by ring

/-- The basic comparison: a pointwise drift inequality bounds a time average. -/
lemma avgE_le (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (hs : permanent r x) {T : ℕ} (hT : 0 < T) {f : History N S → Population N S → ℝ} (hf : Bd f)
    (F : Population N S → ℝ) (A c : ℝ)
    (H : ∀ h y, live y → f h y ≤ A + c * (step r (fun _ z => F z) h y - F y)) :
    avgE r x T f ≤ A + c * ((expect r x T (fun _ z => F z) - F x) / T) := by
  have hF : Bd (fun (_ : History N S) z => F z) := Bd.of_pop F
  have h1 := avgE_mono_live r hr hN x hs T (g := fun h y => A + c *
    (step r (fun _ z => F z) h y + (-1) * F y)) hf
    ((Bd.of_pop fun _ => A).add (((hF.step hr hN).add (hF.mul (-1))).mul c))
    (fun h y hy => (H h y hy).trans (le_of_eq (by ring)))
  rw [avgE_add, avgE_mul, avgE_const r hr hN x hT, avgE_drift r x T (fun _ z => F z)] at h1
  exact h1

lemma expect_div_tendsto (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (F : Population N S → ℝ) (c : ℝ) :
    Tendsto (fun T : ℕ => c * ((expect r x T (fun _ z => F z) - F x) / T)) atTop (𝓝 0) := by
  obtain ⟨M, hM, hM'⟩ := Bd.of_pop (N := N) (S := S) F
  have h1 : Tendsto (fun T : ℕ => (2 * M) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun T : ℕ => (expect r x T (fun _ z => F z) - F x) / (T : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T => ?_) h1
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have a1 := expect_mono r hr x T (f := fun _ z => F z) (g := fun _ _ => M)
      (fun h y => (abs_le.1 (hM' h y)).2)
    have a2 := expect_mono r hr x T (f := fun _ _ => -M) (g := fun _ z => F z)
      (fun h y => (abs_le.1 (hM' h y)).1)
    rw [expect_const r hr hN] at a1 a2
    have a3 := abs_le.1 (hM' [] x)
    rw [abs_le]
    constructor <;> linarith [a3.1, a3.2]
  simpa using h2.const_mul c

/-! ### Library: prices and costs -/

lemma sum_fiber (x : Population N S) (G : Fin S → ℝ) :
    ∑ p, G (x p) = ∑ i, (count x i : ℝ) * G i := by
  have : ∀ p, G (x p) = ∑ i, if x p = i then G i else 0 := by
    intro p; simp
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, count]

lemma sum_count (x : Population N S) : ∑ i, (count x i : ℝ) = N := by
  have := sum_fiber x (fun _ => 1)
  simp at this
  exact this.symm

lemma sum_count_nat (x : Population N S) : ∑ i, count x i = N := by
  have := sum_count x
  exact_mod_cast this

lemma count_le (x : Population N S) (i : Fin S) : count x i ≤ N := by
  conv_rhs => rw [← sum_count_nat x]
  exact Finset.single_le_sum (f := fun i => count x i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

lemma price_nonneg (r : Rule N S) (h : History N S) (x : Population N S) : 0 ≤ price r h x := by
  unfold price; positivity

lemma price_le_one (r : Rule N S) (hr : valid r) (h : History N S) (x : Population N S) :
    price r h x ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp [price]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold price
  rw [div_le_one hN']
  calc _ ≤ ∑ v : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        have h1 : ∑ i : Fin S, |(∑ p : Fin N, r h x v p i) / (N : ℝ) - (count x i : ℝ) / N|
            ≤ ∑ i : Fin S, ((∑ p : Fin N, r h x v p i) / (N : ℝ) + (count x i : ℝ) / N) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have a1 : 0 ≤ (∑ p : Fin N, r h x v p i) / (N : ℝ) :=
            div_nonneg (Finset.sum_nonneg fun p _ => (hr h x v p).1 i) hN'.le
          have a2 : 0 ≤ (count x i : ℝ) / N := by positivity
          rw [abs_le]; constructor <;> linarith
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_count,
          Finset.sum_comm] at h1
        simp only [(hr h x v _).2.1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, div_self hN'.ne'] at h1
        linarith
    _ = N := by simp

lemma Bd.price {r : Rule N S} (hr : valid r) : Bd (price r) :=
  ⟨1, zero_le_one, fun h y => by
    rw [abs_of_nonneg (price_nonneg r h y)]; exact price_le_one r hr h y⟩

lemma average_nonneg (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) (T : ℕ) :
    0 ≤ average r x T := by
  unfold average
  refine div_nonneg (Finset.sum_nonneg fun t _ => ?_) (by positivity)
  have := expect_mono r hr x t (f := fun _ _ => 0) (g := price r) (fun h y => price_nonneg r h y)
  rwa [expect_const r hr hN] at this

lemma average_le_one (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) (T : ℕ) :
    average r x T ≤ 1 := by
  unfold average
  refine div_le_one_of_le₀ ?_ (by positivity)
  calc _ ≤ ∑ t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
        have := expect_mono r hr x t (f := price r) (g := fun _ _ => 1)
          (fun h y => price_le_one r hr h y)
        rwa [expect_const r hr hN] at this
    _ = T := by simp

lemma average_bdd_le (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) :
    IsBoundedUnder (· ≤ ·) atTop (average r x) :=
  isBoundedUnder_of ⟨1, fun T => average_le_one r hr hN x T⟩

lemma average_bdd_ge (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) :
    IsBoundedUnder (· ≥ ·) atTop (average r x) :=
  isBoundedUnder_of ⟨0, fun T => average_nonneg r hr hN x T⟩

lemma liminf_le_cost (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) :
    liminf (average r x) atTop ≤ cost r x :=
  liminf_le_limsup (average_bdd_le r hr hN x) (average_bdd_ge r hr hN x)

lemma le_liminf_of (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    {u : ℕ → ℝ} {U : ℝ} (hu : Tendsto u atTop (𝓝 U)) (H : ∀ T, 0 < T → u T ≤ average r x T) :
    U ≤ liminf (average r x) atTop := by
  rw [← hu.liminf_eq]
  refine liminf_le_liminf ?_ hu.isBoundedUnder_ge
    (average_bdd_le r hr hN x).isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop 0] with T hT using H T hT

lemma cost_le_of (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    {u : ℕ → ℝ} {U : ℝ} (hu : Tendsto u atTop (𝓝 U)) (H : ∀ T, 0 < T → average r x T ≤ u T) :
    cost r x ≤ U := by
  rw [← hu.limsup_eq]
  refine limsup_le_limsup ?_ (average_bdd_ge r hr hN x).isCoboundedUnder_le
    hu.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with T hT using H T hT

lemma cost_nonneg (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S) :
    0 ≤ cost r x :=
  (le_liminf_of r hr hN x tendsto_const_nhds fun T _ => average_nonneg r hr hN x T).trans
    (liminf_le_cost r hr hN x)

lemma cost_le_of_drift (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (hs : permanent r x) (F : Population N S → ℝ) (A c : ℝ)
    (H : ∀ h y, live y → price r h y ≤ A + c * (step r (fun _ z => F z) h y - F y)) :
    cost r x ≤ A := by
  refine cost_le_of r hr hN x (u := fun T => A + c * ((expect r x T (fun _ z => F z) - F x) / T))
    ?_ (fun T hT => avgE_le r hr hN x hs hT (Bd.price hr) F A c H)
  simpa using (expect_div_tendsto r hr hN x F c).const_add A

lemma le_cost_of_drift (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (hs : permanent r x) (F : Population N S → ℝ) (A c : ℝ)
    (H : ∀ h y, live y → A ≤ price r h y + c * (step r (fun _ z => F z) h y - F y)) :
    A ≤ cost r x := by
  refine le_trans (le_liminf_of r hr hN x
    (u := fun T => A - c * ((expect r x T (fun _ z => F z) - F x) / T)) ?_ (fun T hT => ?_))
    (liminf_le_cost r hr hN x)
  · simpa using (expect_div_tendsto r hr hN x F c).const_sub A
  · have := avgE_le r hr hN x hs hT ((Bd.price hr).mul (-1)) F (-A) c
      (fun h y hy => by have := H h y hy; linarith)
    rw [avgE_mul, ← average_eq] at this
    linarith

lemma permanent.live {r : Rule N S} {x : Population N S} (hs : permanent r x) : live x := by
  have := hs 0
  simp only [expect] at this
  by_contra hx
  have hx' : ¬ ∀ i, 0 < count x i := hx
  rw [if_neg hx'] at this
  exact zero_ne_one this

/-! ### Library: counts and scores -/

/-- Count of `i` with site `v` removed. -/
def rest (x : Population N S) (v : Fin N) (i : Fin S) : ℕ :=
  ∑ w ∈ Finset.univ.erase v, if x w = i then 1 else 0

lemma count_update (x : Population N S) (v : Fin N) (j i : Fin S) :
    count (Function.update x v j) i = rest x v i + if j = i then 1 else 0 := by
  unfold count rest
  rw [Finset.card_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ v), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

lemma count_eq_rest (x : Population N S) (v : Fin N) (i : Fin S) :
    count x i = rest x v i + if x v = i then 1 else 0 := by
  have := count_update x v (x v) i
  rwa [Function.update_eq_self] at this

lemma rest_self (x : Population N S) (v : Fin N) : rest x v (x v) = count x (x v) - 1 := by
  rw [count_eq_rest x v (x v)]; simp

lemma rest_of_ne (x : Population N S) (v : Fin N) {i : Fin S} (h : x v ≠ i) :
    rest x v i = count x i := by
  rw [count_eq_rest x v i]; simp [h]

lemma count_self_pos (x : Population N S) (v : Fin N) : 0 < count x (x v) := by
  rw [count_eq_rest x v (x v)]; simp

lemma score_update (f β : ℕ → ℝ) (hf : ∀ n, f (n + 1) = f n + β n) (x : Population N S)
    (v : Fin N) (j : Fin S) :
    ∑ i, f (count (Function.update x v j) i) = ∑ i, f (rest x v i) + β (rest x v j) := by
  have : ∀ i, f (count (Function.update x v j) i) =
      f (rest x v i) + if j = i then β (rest x v i) else 0 := by
    intro i
    rw [count_update]
    split_ifs
    · exact hf _
    · simp
  simp_rw [this, Finset.sum_add_distrib]
  simp

lemma score_self (f β : ℕ → ℝ) (hf : ∀ n, f (n + 1) = f n + β n) (x : Population N S)
    (v : Fin N) :
    ∑ i, f (count x i) = ∑ i, f (rest x v i) + β (count x (x v) - 1) := by
  have := score_update f β hf x v (x v)
  rwa [Function.update_eq_self, rest_self] at this

lemma sum_rest (β : ℕ → ℝ) (x : Population N S) (i : Fin S) :
    ∑ v, β (rest x v i) = (count x i : ℝ) * β (count x i - 1) +
      ((N : ℝ) - count x i) * β (count x i) := by
  have : ∀ v, β (rest x v i) = (fun j => if j = i then β (count x i - 1) - β (count x i) else 0)
      (x v) + β (count x i) := by
    intro v
    by_cases h : x v = i
    · subst h; rw [rest_self]; simp
    · rw [rest_of_ne x v h]; simp [h]
  simp_rw [this, Finset.sum_add_distrib]
  rw [sum_fiber x (fun j => if j = i then β (count x i - 1) - β (count x i) else 0)]
  simp
  ring

/-- Drift of an additive score under an arbitrary rule. -/
lemma drift_general (r : Rule N S) (hr : valid r) (hN : 0 < N) (f β : ℕ → ℝ)
    (hf : ∀ n, f (n + 1) = f n + β n) (h : History N S) (x : Population N S) :
    step r (fun _ y => ∑ i, f (count y i)) h x - ∑ i, f (count x i) =
      (∑ v, ∑ i, ((∑ p, r h x v p i) - count x i) * β (rest x v i)) / (N : ℝ)^2 +
      (∑ i, (count x i : ℝ) * ((N : ℝ) - count x i) *
        (β (count x i) - β (count x i - 1))) / (N : ℝ)^2 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e1 : ∀ v, ∑ p, ∑ i, r h x v p i * ∑ j, f (count (Function.update x v i) j) =
      ∑ i, (∑ p, r h x v p i) * β (rest x v i) + N * ∑ i, f (count x i)
        - N * β (count x (x v) - 1) := by
    intro v
    simp_rw [score_update f β hf, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      (hr h x v _).2.1]
    rw [score_self f β hf x v, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    simp
    ring
  have e2 : ∑ v, β (count x (x v) - 1) = ∑ i, (count x i : ℝ) * β (count x i - 1) :=
    sum_fiber x (fun i => β (count x i - 1))
  have e3 : ∑ v, ∑ i, (count x i : ℝ) * β (rest x v i) = ∑ i, (count x i : ℝ) *
      ((count x i : ℝ) * β (count x i - 1) + ((N : ℝ) - count x i) * β (count x i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, sum_rest]
  have e5 : ∑ v, ∑ p, ∑ i, r h x v p i * ∑ j, f (count (Function.update x v i) j) =
      ∑ v, ∑ i, (∑ p, r h x v p i) * β (rest x v i) + N * (N * ∑ i, f (count x i))
        - N * ∑ i, (count x i : ℝ) * β (count x i - 1) := by
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← e2,
      Finset.mul_sum (f := fun v => β (count x (x v) - 1))]
  have e6 : ∑ v, ∑ i, ((∑ p, r h x v p i) - count x i) * β (rest x v i) =
      ∑ v, ∑ i, (∑ p, r h x v p i) * β (rest x v i) -
      ∑ v, ∑ i, (count x i : ℝ) * β (rest x v i) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  unfold step
  rw [e5, e6, e3]
  have e4 : ∑ i, (count x i : ℝ) * ((N : ℝ) - count x i) * (β (count x i) - β (count x i - 1)) =
      ∑ i, (count x i : ℝ) *
      ((count x i : ℝ) * β (count x i - 1) + ((N : ℝ) - count x i) * β (count x i)) -
      N * ∑ i, (count x i : ℝ) * β (count x i - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e4]
  field_simp
  ring

/-! ### The lower bounds -/

lemma sum_rule_fiber (r : Rule N S) (hr : valid r) (h : History N S) (x : Population N S)
    (v : Fin N) : ∑ i, ∑ p, r h x v p i = N := by
  rw [Finset.sum_comm]; simp [(hr h x v _).2.1]

lemma tv_bound (r : Rule N S) (hr : valid r) (hN : 0 < N) (h : History N S)
    (x : Population N S) (β : ℕ → ℝ) (D : ℝ) (h0 : ∀ n, 0 ≤ β n) (hD : ∀ n, β n ≤ D) :
    (∑ v, ∑ i, ((∑ p, r h x v p i) - count x i) * β (rest x v i)) / (N : ℝ)^2 ≤
      D * price r h x := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ∀ v, ∑ i, ((∑ p, r h x v p i) - count x i) * β (rest x v i) ≤
      D * (∑ i, |(∑ p, r h x v p i) - count x i|) / 2 := by
    intro v
    have a1 : ∑ i, ((∑ p, r h x v p i) - count x i) * β (rest x v i) ≤
        ∑ i, D * (|(∑ p, r h x v p i) - count x i| + ((∑ p, r h x v p i) - count x i)) / 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      set d := (∑ p, r h x v p i) - (count x i : ℝ)
      have b1 := h0 (rest x v i)
      have b2 := hD (rest x v i)
      rcases le_total 0 d with hd | hd
      · rw [abs_of_nonneg hd]; nlinarith
      · rw [abs_of_nonpos hd]; nlinarith
    have a2 : ∑ i, ((∑ p, r h x v p i) - (count x i : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_rule_fiber r hr, sum_count, sub_self]
    refine a1.trans (le_of_eq ?_)
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, a2, add_zero]
  have e2 : price r h x = (∑ v, (∑ i, |(∑ p, r h x v p i) - count x i|) / 2) / (N : ℝ)^2 := by
    unfold price
    simp_rw [← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_div]
    field_simp
  rw [e2, ← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => ?_) (by positivity)
  rw [← mul_div_assoc]; exact e1 v

def coef (N : ℕ) (K : ℝ) (j : ℕ) : ℝ :=
  max 0 (1 - (j : ℝ) / K) * (N : ℝ)^2 / ((j : ℝ) * ((N : ℝ) - j))

def tail (N : ℕ) (K : ℝ) (a : ℕ) : ℝ := ∑ j ∈ Finset.Ico a N, coef N K j

lemma coef_nonneg (N : ℕ) (K : ℝ) {j : ℕ} (hj : j < N) : 0 ≤ coef N K j := by
  have : (j : ℝ) < N := by exact_mod_cast hj
  unfold coef
  refine div_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))

lemma tail_nonneg (N : ℕ) (K : ℝ) (a : ℕ) : 0 ≤ tail N K a :=
  Finset.sum_nonneg fun _ hj => coef_nonneg N K (Finset.mem_Ico.1 hj).2

lemma tail_le (N : ℕ) (K : ℝ) (a : ℕ) : tail N K (a + 1) ≤ denominator N K := by
  change _ ≤ ∑ j ∈ Finset.Ico 1 N, coef N K j
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (by omega)) fun j hj _ => coef_nonneg N K (Finset.mem_Ico.1 hj).2

lemma denominator_pos (hN : 2 ≤ N) (K : ℝ) (hk : 1 < K) : 0 < denominator N K := by
  change 0 < ∑ j ∈ Finset.Ico 1 N, coef N K j
  have h1 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : 0 < coef N K 1 := by
    unfold coef
    have a1 : 1 / K < 1 := (div_lt_one (by linarith)).2 hk
    have : 0 < max 0 (1 - ((1 : ℕ) : ℝ) / K) := lt_max_of_lt_right (by push_cast; linarith)
    refine div_pos (by positivity) ?_
    push_cast; linarith
  exact Finset.sum_pos' (fun j hj => coef_nonneg N K (Finset.mem_Ico.1 hj).2)
    ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, this⟩

lemma drop_bound (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ N) :
    (n : ℝ) * ((N : ℝ) - n) * (tail N K (n + 1) - tail N K (n - 1 + 1)) ≤
      -(1 - (n : ℝ) / K) * (N : ℝ)^2 := by
  rw [Nat.sub_add_cancel h1]
  have hN0 : (0 : ℝ) < N := by linarith
  rcases hn.lt_or_eq with h | h
  · have e : tail N K n = coef N K n + tail N K (n + 1) :=
      Finset.sum_eq_sum_Ico_succ_bot h _
    have b1 : (0 : ℝ) < n := by exact_mod_cast h1
    have b2 : (0 : ℝ) < (N : ℝ) - n := by
      have : (n : ℝ) < N := by exact_mod_cast h
      linarith
    have b3 : (n : ℝ) * ((N : ℝ) - n) * coef N K n = max 0 (1 - (n : ℝ) / K) * (N : ℝ)^2 := by
      unfold coef; field_simp
    have b4 : (1 - (n : ℝ) / K) * (N : ℝ)^2 ≤ max 0 (1 - (n : ℝ) / K) * (N : ℝ)^2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rw [e]
    linarith
  · subst h
    have : 1 ≤ (n : ℝ) / K := (one_le_div (by linarith)).2 hkn
    have : 0 ≤ ((n : ℝ) / K - 1) * (n : ℝ)^2 := mul_nonneg (by linarith) (by positivity)
    simp only [sub_self, mul_zero, zero_mul]
    linarith

lemma sum_live_const (x : Population N S) (a b : ℝ) :
    ∑ i, (a + b * (count x i : ℝ)) = S * a + b * N := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_count]; simp

theorem finite_lower (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S)
    (r : Rule N S) (hr : valid r) (hs : permanent r x)
    (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) (T : ℕ) (ht : 0 < T) :
    lowerBound N S K - (N : ℝ) / T ≤ average r x T := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hT' : (0 : ℝ) < T := by exact_mod_cast ht
  have hD := denominator_pos (N := N) (by omega) K hk
  set D := denominator N K with hDdef
  let f : ℕ → ℝ := fun n => ∑ a ∈ Finset.range n, tail N K (a + 1)
  have hf : ∀ n, f (n + 1) = f n + tail N K (n + 1) := fun n => Finset.sum_range_succ _ _
  let F : Population N S → ℝ := fun y => ∑ i, f (count y i)
  have hF0 : ∀ y, 0 ≤ F y := fun y => Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun a _ => tail_nonneg _ _ _
  have hF1 : F x ≤ N * D := by
    calc F x ≤ ∑ i, (count x i : ℝ) * D := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.sum_le_sum fun a _ => tail_le N K a).trans ?_
          simp [hDdef]
      _ = N * D := by rw [← Finset.sum_mul, sum_count]
  have key := avgE_le r hr hN0 x hs ht ((Bd.price hr).mul (-D)) F (-(S - N / K)) (-1) (by
    intro h y hy
    have d1 := drift_general r hr hN0 f (fun n => tail N K (n + 1)) hf h y
    have d2 := tv_bound r hr hN0 h y (fun n => tail N K (n + 1)) D (fun n => tail_nonneg _ _ _)
      (fun n => tail_le N K n)
    have d3 : (∑ i, (count y i : ℝ) * ((N : ℝ) - count y i) *
        (tail N K (count y i + 1) - tail N K (count y i - 1 + 1))) / (N : ℝ)^2 ≤
        -(S - N / K) := by
      rw [div_le_iff₀ (by positivity)]
      refine (Finset.sum_le_sum fun i _ => drop_bound K hk hkn (hy i) (count_le y i)).trans ?_
      rw [← Finset.sum_mul]
      refine le_of_eq (congrArg (· * (N : ℝ)^2) ?_)
      have := sum_live_const y (-1) (1 / K)
      rw [show -((S : ℝ) - N / K) = S * (-1) + 1 / K * N by ring, ← this]
      exact Finset.sum_congr rfl fun i _ => by ring
    change _ ≤ -(S - N / K) + -1 * (step r (fun _ y => ∑ i, f (count y i)) h y
      - ∑ i, f (count y i))
    linarith)
  rw [avgE_mul, ← average_eq] at key
  have hE : 0 ≤ expect r x T (fun _ z => F z) := by
    have := expect_mono r hr x T (f := fun _ _ => 0) (g := fun _ z => F z) (fun h y => hF0 y)
    rwa [expect_const r hr hN0] at this
  have h2 : -(N * D) / T ≤ (expect r x T (fun _ z => F z) - F x) / T :=
    div_le_div_of_nonneg_right (by linarith) hT'.le
  unfold lowerBound
  rw [← hDdef, sub_le_iff_le_add, div_le_iff₀ hD]
  have h3 : -(N * D) / T = -((N : ℝ) / T * D) := by ring
  rw [h3] at h2
  linarith

lemma lowerBound_le_liminf (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S)
    (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) (r : Rule N S) (hr : valid r) (hs : permanent r x) :
    lowerBound N S K ≤ liminf (average r x) atTop := by
  refine le_liminf_of r hr (by omega) x (u := fun T : ℕ => lowerBound N S K - (N : ℝ) / T) ?_
    fun T hT => finite_lower hS hN x r hr hs K hk hkn T hT
  simpa using (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ)).const_sub (lowerBound N S K)

/-! ### Rules that accept a mismatch with a probability depending on the victim's count -/

def passRule (w : ℕ → ℝ) : Rule N S := fun _ x v p i =>
  if x p = x v then (if i = x v then 1 else 0)
  else if i = x p then w (count x (x v)) else if i = x v then 1 - w (count x (x v)) else 0

lemma passRule_sum (w : ℕ → ℝ) (h : History N S) (x : Population N S) (v p : Fin N)
    (G : Fin S → ℝ) : ∑ i, passRule w h x v p i * G i =
      G (x v) + w (count x (x v)) * (G (x p) - G (x v)) := by
  unfold passRule
  by_cases hp : x p = x v
  · simp [hp]
  · have : ∀ i, (if x p = x v then (if i = x v then (1 : ℝ) else 0)
        else if i = x p then w (count x (x v)) else if i = x v then 1 - w (count x (x v)) else 0)
        * G i = (if i = x p then w (count x (x v)) * G i else 0) +
          (if i = x v then (1 - w (count x (x v))) * G i else 0) := by
      intro i
      by_cases h1 : i = x p
      · subst h1; simp [hp]
      · by_cases h2 : i = x v
        · subst h2; simp [hp, h1]
        · simp [hp, h1, h2]
    simp_rw [this, Finset.sum_add_distrib]
    simp
    ring

lemma passRule_valid (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n ∧ w n ≤ 1) :
    valid (passRule w : Rule N S) := by
  intro h x v p
  have hv := hw _ (count_self_pos x v) (count_le x (x v))
  refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
  · unfold passRule
    split_ifs <;> linarith [hv.1, hv.2]
  · simpa using passRule_sum w h x v p (fun _ => 1)
  · have h1 : i ≠ x v := by rintro rfl; exact absurd hi (count_self_pos x v).ne'
    have h2 : i ≠ x p := by rintro rfl; exact absurd hi (count_self_pos x p).ne'
    simp [passRule, h1, h2]

/-- One step of `passRule` on functions of the population. -/
lemma passRule_step (hN : 0 < N) (w : ℕ → ℝ) (f : Population N S → ℝ) (h : History N S)
    (x : Population N S) :
    step (passRule w) (fun _ y => f y) h x = f x + (∑ v, ∑ j, (count x j : ℝ) *
      (w (count x (x v)) * (f (Function.update x v j) - f x))) / (N : ℝ)^2 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  unfold step
  simp_rw [passRule_sum w h x _ _ (fun i => f (Function.update x _ i)), Function.update_eq_self,
    Finset.sum_add_distrib]
  have : ∀ v, ∑ p, w (count x (x v)) * (f (Function.update x v (x p)) - f x) =
      ∑ j, (count x j : ℝ) * (w (count x (x v)) * (f (Function.update x v j) - f x)) :=
    fun v => sum_fiber x (fun j => w (count x (x v)) * (f (Function.update x v j) - f x))
  simp_rw [this]
  simp
  field_simp

lemma passRule_price (hN : 0 < N) (w : ℕ → ℝ) (hw : ∀ n, 1 ≤ n → n ≤ N → w n ≤ 1)
    (h : History N S) (x : Population N S) :
    price (passRule w) h x = (∑ a, (count x a : ℝ) * ((N : ℝ) - count x a) *
      (1 - w (count x a))) / (N : ℝ)^2 := by
  have hN' : (0 : ℝ) < N := by positivity
  have e0 : ∀ v i, ∑ p, passRule w h x v p i = (if i = x v then (N : ℝ) else 0) +
      w (count x (x v)) * (count x i - if i = x v then (N : ℝ) else 0) := by
    intro v i
    have a1 : ∀ p, passRule w h x v p i = (if i = x v then (1 : ℝ) else 0) +
        w (count x (x v)) * ((if i = x p then (1 : ℝ) else 0) - if i = x v then 1 else 0) := by
      intro p
      have := passRule_sum w h x v p (fun j => if i = j then 1 else 0)
      simpa using this
    have a2 := sum_fiber x (fun j => if i = j then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at a2
    simp_rw [a1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, a2]
    split_ifs <;> simp
  have e1 : ∀ v, (∑ i, |(∑ p, passRule w h x v p i) / (N : ℝ) - (count x i : ℝ) / N|) / 2 =
      ((N : ℝ) - count x (x v)) * (1 - w (count x (x v))) / N := by
    intro v
    have hv := hw _ (count_self_pos x v) (count_le x (x v))
    have hc : (count x (x v) : ℝ) ≤ N := by exact_mod_cast count_le x (x v)
    have a1 : ∀ i, |(∑ p, passRule w h x v p i) / (N : ℝ) - (count x i : ℝ) / N| =
        (1 - w (count x (x v))) / N * ((count x i : ℝ) +
          if i = x v then ((N : ℝ) - 2 * count x (x v)) else 0) := by
      intro i
      rw [e0, ← sub_div, abs_div, Nat.abs_cast]
      by_cases hi : i = x v
      · subst hi
        simp only [ite_true]
        rw [abs_of_nonneg (by nlinarith)]
        ring
      · simp only [hi, ite_false]
        rw [abs_of_nonpos (by nlinarith [(Nat.cast_nonneg (count x i) : (0 : ℝ) ≤ _)])]
        ring
    simp_rw [a1, ← Finset.mul_sum, Finset.sum_add_distrib, sum_count]
    simp
    ring
  unfold price
  simp_rw [e1]
  rw [sum_fiber x (fun a => ((N : ℝ) - count x a) * (1 - w (count x a)) / N), Finset.sum_div,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- Drift of an additive score under `passRule`. -/
lemma passRule_drift (hN : 0 < N) (w : ℕ → ℝ) (f β : ℕ → ℝ)
    (hf : ∀ n, f (n + 1) = f n + β n) (h : History N S) (x : Population N S) :
    step (passRule w) (fun _ y => ∑ i, f (count y i)) h x - ∑ i, f (count x i) =
      (∑ a, ∑ j, if j = a then 0 else (count x a : ℝ) * count x j * w (count x a) *
        (β (count x j) - β (count x a - 1))) / (N : ℝ)^2 := by
  rw [passRule_step hN w (fun y => ∑ i, f (count y i)), add_sub_cancel_left]
  congr 1
  have : ∀ v, ∑ j, (count x j : ℝ) * (w (count x (x v)) *
      (∑ i, f (count (Function.update x v j) i) - ∑ i, f (count x i))) =
      (fun a => ∑ j, if j = a then 0 else (count x j : ℝ) * w (count x a) *
        (β (count x j) - β (count x a - 1))) (x v) := by
    intro v
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [score_update f β hf, score_self f β hf x v]
    by_cases hj : j = x v
    · subst hj; rw [rest_self]; simp
    · rw [rest_of_ne x v (Ne.symm hj)]; simp only [hj, ite_false]; ring
  simp_rw [this]
  rw [sum_fiber x (fun a => ∑ j, if j = a then 0 else (count x j : ℝ) * w (count x a) *
        (β (count x j) - β (count x a - 1)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- Closed sets of states. -/
lemma expect_congr_on (r : Rule N S) (E : Population N S → Prop)
    (hE : ∀ h y, E y → ∀ v p i, r h y v p i ≠ 0 → E (Function.update y v i))
    (x : Population N S) (hx : E x) (t : ℕ) :
    ∀ {f g : History N S → Population N S → ℝ}, (∀ h y, E y → f h y = g h y) →
      expect r x t f = expect r x t g := by
  induction t with
  | zero => intro f g H; exact H _ _ hx
  | succ t ih =>
    intro f g H
    refine ih fun h y hy => ?_
    unfold step
    congr 1
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : r h y v p i = 0
    · rw [h0, zero_mul, zero_mul]
    · rw [H _ _ (hE h y hy v p i h0)]

lemma passRule_closed (w : ℕ → ℝ) (h1 : w 1 = 0) (h : History N S) (y : Population N S)
    (hy : live y) (v p : Fin N) (i : Fin S) (hr : passRule w h y v p i ≠ 0) :
    live (Function.update y v i) := by
  intro l
  rw [count_update]
  by_cases hl : y v = l
  · by_cases hi : i = l
    · simp [hi]
    · subst hl
      have hw : w (count y (y v)) ≠ 0 := by
        intro h0
        apply hr
        unfold passRule
        by_cases hp : y p = y v
        · simp [hp, hi]
        · by_cases hq : i = y p
          · simp [hp, hq, h0]
          · simp [hp, hq, hi]
      have : count y (y v) ≠ 1 := by rintro h2; rw [h2] at hw; exact hw h1
      have := count_self_pos y v
      rw [rest_self]; omega
  · rw [rest_of_ne y v hl]; have := hy l; omega

lemma passRule_permanent (hN : 0 < N) (w : ℕ → ℝ)
    (hw : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n ∧ w n ≤ 1) (h1 : w 1 = 0)
    (x : Population N S) (hx : live x) : permanent (passRule w) x := by
  intro t
  rw [expect_congr_on (passRule w) live (fun h y hy v p i => passRule_closed w h1 h y hy v p i)
    x hx t (g := fun _ _ => 1), expect_const _ (passRule_valid w hw) hN]
  intro h y hy
  have hy' : ∀ i, 0 < count y i := hy
  simp [hy']

/-- The singleton guard as a `passRule`. -/
def guardW (n : ℕ) : ℝ := if n = 1 then 0 else 1

lemma guardW_mem (n : ℕ) : 0 ≤ guardW n ∧ guardW n ≤ 1 := by
  unfold guardW; split_ifs <;> norm_num

lemma le_optimum (hN : 0 < N) (x : Population N S) (hx : live x) (B : ℝ)
    (H : ∀ r : Rule N S, valid r → permanent r x → B ≤ cost r x) : B ≤ optimum x :=
  le_csInf ⟨_, passRule guardW, passRule_valid _ fun n _ _ => guardW_mem n,
      passRule_permanent hN _ (fun n _ _ => guardW_mem n) (by simp [guardW]) x hx, rfl⟩
    (by rintro c ⟨r, hr, hs, rfl⟩; exact H r hr hs)

theorem long_lower (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) :
    (∀ r : Rule N S, valid r → permanent r x →
      lowerBound N S K ≤ liminf (average r x) atTop) ∧
    lowerBound N S K ≤ optimum x := by
  have hN0 : 0 < N := by omega
  exact ⟨fun r hr hs => lowerBound_le_liminf hS hN x K hk hkn r hr hs,
    le_optimum hN0 x hx _ fun r hr hs =>
      (lowerBound_le_liminf hS hN x K hk hkn r hr hs).trans (liminf_le_cost r hr hN0 x)⟩

def singletonGuard : Rule N S := fun _ x v p i =>
  if i = (if count x (x v) = 1 then x v else x p) then 1 else 0

lemma guard_eq : (singletonGuard : Rule N S) = passRule guardW := by
  funext h x v p i
  unfold singletonGuard passRule guardW
  by_cases h1 : count x (x v) = 1 <;> by_cases h2 : x p = x v <;> by_cases h3 : i = x v <;>
    by_cases h4 : i = x p <;> simp_all

lemma guard_valid : valid (singletonGuard : Rule N S) := by
  rw [guard_eq]; exact passRule_valid _ fun n _ _ => guardW_mem n

lemma guard_permanent (hN : 0 < N) (x : Population N S) (hx : live x) :
    permanent singletonGuard x := by
  rw [guard_eq]
  exact passRule_permanent hN _ (fun n _ _ => guardW_mem n) (by simp [guardW]) x hx

lemma optimum_le_guard (hN : 0 < N) (x : Population N S) (hx : live x) :
    optimum x ≤ cost singletonGuard x :=
  csInf_le ⟨0, by rintro c ⟨r, hr, _, rfl⟩; exact cost_nonneg r hr hN x⟩
    ⟨_, guard_valid, guard_permanent hN x hx, rfl⟩

def guardFormula (N S : ℕ) : ℝ :=
  ((N : ℝ) - 1) / N * ((Nat.stirlingFirst (N - 1) (S - 1) : ℝ) /
    (Nat.stirlingFirst N S : ℝ))

/-! ### Convergence of the guard's average cost -/

lemma tendsto_of_drift (r : Rule N S) (hr : valid r) (hN : 0 < N) (x : Population N S)
    (hs : permanent r x) (F : Population N S → ℝ) (A c : ℝ)
    (H : ∀ h y, live y → price r h y = A + c * (step r (fun _ z => F z) h y - F y)) :
    Tendsto (average r x) atTop (𝓝 A) := by
  have h1 : Tendsto (fun T : ℕ => A + c * ((expect r x T (fun _ z => F z) - F x) / T)) atTop
      (𝓝 A) := by simpa using (expect_div_tendsto r hr hN x F c).const_add A
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have a1 := avgE_le r hr hN x hs hT (Bd.price hr) F A c (fun h y hy => (H h y hy).le)
  have a2 := avgE_le r hr hN x hs hT ((Bd.price hr).mul (-1)) F (-A) (-c)
    (fun h y hy => by rw [H h y hy]; linarith)
  rw [avgE_mul] at a2
  rw [average_eq]
  linarith

/-- Factorial weights: `(n-1)!` for positive `n`, zero at `0`. -/
def om : ℕ → ℝ
  | 0 => 0
  | n + 1 => (n.factorial : ℝ)

lemma om_rel (m : ℕ) : om (m + 1) * guardW (m + 1) = m * om m := by
  cases m with
  | zero => simp [guardW]
  | succ m => simp [om, guardW, Nat.factorial_succ]

lemma om_pos {n : ℕ} (h : 0 < n) : 0 < om n := by
  cases n with
  | zero => omega
  | succ n => simp only [om]; positivity

def wt (x : Population N S) : ℝ := ∏ i, om (count x i)

lemma wt_pos {x : Population N S} (hx : live x) : 0 < wt x :=
  Finset.prod_pos fun i _ => om_pos (hx i)

lemma wt_zero {x : Population N S} (hx : ¬ live x) : wt x = 0 := by
  unfold live at hx
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have : count x i = 0 := by omega
  rw [this]; rfl

lemma wt_nonneg (x : Population N S) : 0 ≤ wt x := by
  by_cases hx : live x
  · exact (wt_pos hx).le
  · rw [wt_zero hx]

lemma wt_update (x : Population N S) (v : Fin N) (a : Fin S) :
    wt (Function.update x v a) * guardW (rest x v a + 1) =
      (rest x v a : ℝ) * ∏ l, om (rest x v l) := by
  unfold wt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (a := a) _ (fun l => om (rest x v l)) (Finset.mem_univ a)]
  have : ∏ l ∈ Finset.univ.erase a, om (count (Function.update x v a) l) =
      ∏ l ∈ Finset.univ.erase a, om (rest x v l) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [count_update]
    simp [(Finset.ne_of_mem_erase hl).symm]
  rw [this, count_update]
  simp only [ite_true]
  rw [mul_right_comm, om_rel, mul_assoc]

lemma rest_update (x : Population N S) (v : Fin N) (j : Fin S) (l : Fin S) :
    rest (Function.update x v j) v l = rest x v l := by
  unfold rest
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]

lemma flow_symm (x : Population N S) (v : Fin N) (j : Fin S) :
    wt (Function.update x v j) * ((count (Function.update x v j) (x v) : ℝ) *
      guardW (count (Function.update x v j) j)) =
    wt x * ((count x j : ℝ) * guardW (count x (x v))) := by
  by_cases hj : j = x v
  · subst hj; rw [Function.update_eq_self]
  · have e1 := wt_update x v j
    have e2 := wt_update x v (x v)
    rw [Function.update_eq_self] at e2
    have c1 : count (Function.update x v j) j = rest x v j + 1 := by rw [count_update]; simp
    have c2 : count (Function.update x v j) (x v) = rest x v (x v) := by
      rw [count_update]; simp [hj]
    have c3 : count x (x v) = rest x v (x v) + 1 := by rw [count_eq_rest x v]; simp
    have c4 : count x j = rest x v j := by rw [rest_of_ne x v (Ne.symm hj)]
    rw [c1, c2, c3, c4]
    calc _ = (wt (Function.update x v j) * guardW (rest x v j + 1)) * (rest x v (x v) : ℝ) := by
          ring
      _ = (wt x * guardW (rest x v (x v) + 1)) * (rest x v j : ℝ) := by rw [e1, e2]; ring
      _ = _ := by ring

lemma stationary_site (f : Population N S → ℝ) (v : Fin N) :
    ∑ x : Population N S, ∑ j, wt x * ((count x j : ℝ) *
      (guardW (count x (x v)) * (f (Function.update x v j) - f x))) = 0 := by
  let e : Population N S × Fin S → Population N S × Fin S :=
    fun q => (Function.update q.1 v q.2, q.1 v)
  have he : Function.Involutive e := by
    rintro ⟨x, j⟩
    simp [e]
  let K : Population N S × Fin S → ℝ := fun q =>
    wt q.1 * ((count q.1 q.2 : ℝ) * guardW (count q.1 (q.1 v)))
  have hK : ∀ q, K (e q) = K q := by
    rintro ⟨x, j⟩
    have := flow_symm x v j
    simpa [K, e] using this
  have h1 : ∑ q, K q * f (e q).1 = ∑ q, K q * f q.1 := by
    rw [← Equiv.sum_comp he.toPerm (fun q => K q * f q.1)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Function.Involutive.coe_toPerm, hK]
  rw [← Fintype.sum_prod_type'
    (f := fun (x : Population N S) (j : Fin S) => wt x * ((count x j : ℝ) *
      (guardW (count x (x v)) * (f (Function.update x v j) - f x))))]
  calc _ = ∑ q, (K q * f (e q).1 - K q * f q.1) :=
        Finset.sum_congr rfl fun q _ => by simp only [K, e]; ring
    _ = 0 := by rw [Finset.sum_sub_distrib, h1, sub_self]

/-- One-step operator of the guard. -/
def op (F : Population N S → ℝ) (x : Population N S) : ℝ :=
  step (passRule guardW) (fun _ y => F y) [] x

lemma op_eq (hN : 0 < N) (F : Population N S → ℝ) (x : Population N S) :
    op F x = F x + (∑ v, ∑ j, (count x j : ℝ) *
      (guardW (count x (x v)) * (F (Function.update x v j) - F x))) / (N : ℝ)^2 :=
  passRule_step hN guardW F [] x

lemma stationary (hN : 0 < N) (F : Population N S → ℝ) :
    ∑ x, wt x * op F x = ∑ x, wt x * F x := by
  simp_rw [op_eq hN, mul_add, Finset.sum_add_distrib]
  rw [add_eq_left]
  simp_rw [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_zero fun v _ => stationary_site F v, zero_div]

/-- Functions of the counts only. -/
def Sym (N S : ℕ) : Submodule ℝ (Population N S → ℝ) where
  carrier := {F | ∀ x y, count x = count y → F x = F y}
  add_mem' := by
    intro F G hF hG x y h
    simp only [Pi.add_apply]; rw [hF x y h, hG x y h]
  zero_mem' := by intro x y _; rfl
  smul_mem' := by
    intro c F hF x y h
    simp only [Pi.smul_apply]; rw [hF x y h]

lemma op_sym (hN : 0 < N) {F : Population N S → ℝ} (hF : F ∈ Sym N S) : op F ∈ Sym N S := by
  classical
  let φ : (Fin S → ℕ) → ℝ := fun m => if h : ∃ x : Population N S, count x = m then F h.choose
    else 0
  have hφ : ∀ x, F x = φ (count x) := by
    intro x
    have h : ∃ y : Population N S, count y = count x := ⟨x, rfl⟩
    simp only [φ, dif_pos h]
    exact hF _ _ h.choose_spec.symm
  let tr : (Fin S → ℕ) → Fin S → Fin S → (Fin S → ℕ) := fun m a j l =>
    m l - (if a = l then 1 else 0) + if j = l then 1 else 0
  have htr : ∀ (x : Population N S) v j,
      count (Function.update x v j) = tr (count x) (x v) j := by
    intro x v j
    funext l
    rw [count_update]
    simp only [tr]
    rw [count_eq_rest x v l]
    simp
  have key : ∀ x : Population N S, op F x = φ (count x) + (∑ a, (count x a : ℝ) *
      ∑ j, (count x j : ℝ) * (guardW (count x a) * (φ (tr (count x) a j) - φ (count x))))
      / (N : ℝ)^2 := by
    intro x
    rw [op_eq hN, hφ x]
    congr 2
    rw [← sum_fiber x (fun a => ∑ j, (count x j : ℝ) *
      (guardW (count x a) * (φ (tr (count x) a j) - φ (count x))))]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hφ (Function.update x v j), htr]
  intro x y h
  rw [key, key, h]

/-- The map whose bijectivity solves the Poisson equation. -/
def poi (N S : ℕ) : (Population N S → ℝ) →ₗ[ℝ] (Population N S → ℝ) := by
  classical
  exact
  { toFun := fun F x => if live x then F x - op F x + ∑ z, wt z * F z else F x
    map_add' := by
      intro F G
      funext x
      have : op (F + G) x = op F x + op G x := step_add _ _ _ _ _
      simp only [Pi.add_apply]
      rw [this]
      simp only [mul_add, Finset.sum_add_distrib]
      split_ifs <;> ring
    map_smul' := by
      intro c F
      funext x
      have : op (c • F) x = c * op F x := step_mul _ c (fun _ y => F y) _ _
      have h2 : ∑ z, wt z * (c * F z) = c * ∑ z, wt z * F z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [this, h2]
      split_ifs <;> ring }

lemma poi_live (F : Population N S → ℝ) {x : Population N S} (hx : live x) :
    poi N S F x = F x - op F x + ∑ z, wt z * F z := by simp [poi, hx]

lemma poi_dead (F : Population N S → ℝ) {x : Population N S} (hx : ¬ live x) :
    poi N S F x = F x := by simp [poi, hx]

lemma live_congr {x y : Population N S} (h : count x = count y) : live x ↔ live y := by
  unfold live; rw [h]

lemma poi_sym (hN : 0 < N) {F : Population N S → ℝ} (hF : F ∈ Sym N S) :
    poi N S F ∈ Sym N S := by
  intro x y h
  by_cases hx : live x
  · have hy := (live_congr h).1 hx
    rw [poi_live F hx, poi_live F hy, hF x y h, op_sym hN hF x y h]
  · have hy := fun h' => hx ((live_congr h).2 h')
    rw [poi_dead F hx, poi_dead F hy, hF x y h]

lemma update_live {x : Population N S} (hx : live x) (v : Fin N) (j : Fin S)
    (hv : count x (x v) ≠ 1) : live (Function.update x v j) := by
  intro l
  rw [count_update]
  by_cases hl : x v = l
  · subst hl
    have := count_self_pos x v
    rw [rest_self]; omega
  · rw [rest_of_ne x v hl]; have := hx l; omega

/-- Maximum principle: harmonic functions of the counts are constant on live states. -/
lemma harmonic_max (hN : 0 < N) {F : Population N S → ℝ} (hF : F ∈ Sym N S)
    (hh : ∀ x, live x → op F x = F x) (M : ℝ) (hM : ∀ x, live x → F x ≤ M)
    (y : Population N S) (hy : live y) :
    ∀ (n : ℕ) (x : Population N S), live x → F x = M →
      ∑ i, (count x i - count y i) = n → F y = M := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hxM hn
    have hsum : ∑ i, count x i = ∑ i, count y i := by rw [sum_count_nat, sum_count_nat]
    by_cases hle : ∀ i, count x i ≤ count y i
    · have : count x = count y := by
        funext i
        by_contra hne
        have : ∑ i, count x i < ∑ i, count y i :=
          Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ i, by have := hle i; omega⟩
        omega
      rw [← hF x y this, hxM]
    · push Not at hle
      obtain ⟨i, hi⟩ := hle
      have hj : ∃ j, count x j < count y j := by
        by_contra hcon
        push Not at hcon
        have : ∑ i, count y i < ∑ i, count x i :=
          Finset.sum_lt_sum (fun i _ => hcon i) ⟨i, Finset.mem_univ i, hi⟩
        omega
      obtain ⟨j, hj⟩ := hj
      have hv : ∃ v, x v = i := by
        have : 0 < count x i := hx i
        obtain ⟨v, hv⟩ := Finset.card_pos.1 this
        exact ⟨v, (Finset.mem_filter.1 hv).2⟩
      obtain ⟨v, rfl⟩ := hv
      have hyi := hy (x v)
      have hne1 : count x (x v) ≠ 1 := by omega
      have hji : x v ≠ j := by rintro rfl; omega
      have hterm : ∀ v' j', (count x j' : ℝ) *
          (guardW (count x (x v')) * (F (Function.update x v' j') - F x)) ≤ 0 := by
        intro v' j'
        by_cases h1 : count x (x v') = 1
        · simp [h1, guardW]
        · have := hM _ (update_live hx v' j' h1)
          have h2 := (guardW_mem (count x (x v'))).1
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (mul_nonpos_of_nonneg_of_nonpos h2 (by linarith))
      have hzero : ∑ v', ∑ j', (count x j' : ℝ) *
          (guardW (count x (x v')) * (F (Function.update x v' j') - F x)) = 0 := by
        have := hh x hx
        rw [op_eq hN, add_eq_left, div_eq_zero_iff] at this
        rcases this with h | h
        · exact h
        · exact absurd h (by positivity)
      have hz1 := (Finset.sum_eq_zero_iff_of_nonpos fun v' _ =>
        Finset.sum_nonpos fun j' _ => hterm v' j').1 hzero v (Finset.mem_univ v)
      have hz2 := (Finset.sum_eq_zero_iff_of_nonpos fun j' _ => hterm v j').1 hz1 j
        (Finset.mem_univ j)
      have hcj : (count x j : ℝ) ≠ 0 := by have := hx j; positivity
      have hF' : F (Function.update x v j) = M := by
        simp only [guardW, hne1, ite_false, one_mul, mul_eq_zero, hcj, false_or] at hz2
        linarith
      refine ih _ ?_ _ (update_live hx v j hne1) hF' rfl
      rw [← hn]
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨x v, Finset.mem_univ _, ?_⟩
      · rw [count_update]
        by_cases h1 : x v = l
        · subst h1; rw [rest_self]; simp [hji.symm]; omega
        · rw [rest_of_ne x v h1]
          by_cases h2 : j = l
          · subst h2; simp; omega
          · simp [h2]
      · rw [count_update, rest_self]; simp [hji.symm]; omega

lemma poi_inj (hN : 0 < N) (x₀ : Population N S) (hx₀ : live x₀) {F : Population N S → ℝ}
    (hF : F ∈ Sym N S) (h0 : poi N S F = 0) : F = 0 := by
  classical
  have hZ : 0 < ∑ z : Population N S, wt z :=
    Finset.sum_pos' (fun z _ => wt_nonneg z) ⟨x₀, Finset.mem_univ _, wt_pos hx₀⟩
  have h1 : ∀ x, wt x * (F x - op F x + ∑ z, wt z * F z) = 0 := by
    intro x
    by_cases hx : live x
    · rw [← poi_live F hx, h0]; simp
    · rw [wt_zero hx, zero_mul]
  have h2 : ∑ x, wt x * (F x - op F x + ∑ z, wt z * F z) = 0 :=
    Finset.sum_eq_zero fun x _ => h1 x
  have h3 : ∑ z, wt z * F z = 0 := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      stationary hN, sub_self, zero_add, ← Finset.sum_mul] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hZ.ne'
    · exact h
  have hh : ∀ x, live x → op F x = F x := by
    intro x hx
    have := poi_live F hx
    rw [h0, h3] at this
    simp only [Pi.zero_apply] at this
    linarith
  obtain ⟨xm, hxm, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun x : Population N S => live x) F ⟨x₀, by simp [hx₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxm hmax
  have hconst : ∀ y, live y → F y = F xm := fun y hy =>
    harmonic_max hN hF hh (F xm) hmax y hy _ xm hxm rfl rfl
  have h4 : ∑ z, wt z * F z = (∑ z : Population N S, wt z) * F xm := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : live z
    · rw [hconst z hz]
    · rw [wt_zero hz, zero_mul, zero_mul]
  rw [h3] at h4
  have h5 : F xm = 0 := by
    rcases mul_eq_zero.1 h4.symm with h | h
    · exact absurd h hZ.ne'
    · exact h
  funext x
  by_cases hx : live x
  · rw [hconst x hx, h5]; rfl
  · rw [← poi_dead F hx, h0]

lemma poisson (hN : 0 < N) (x₀ : Population N S) (hx₀ : live x₀) {g : Population N S → ℝ}
    (hg : g ∈ Sym N S) : ∃ F : Population N S → ℝ, ∀ x, live x →
      g x = (∑ z, wt z * g z) / (∑ z : Population N S, wt z) + (-1) * (op F x - F x) := by
  have hZ : 0 < ∑ z : Population N S, wt z :=
    Finset.sum_pos' (fun z _ => wt_nonneg z) ⟨x₀, Finset.mem_univ _, wt_pos hx₀⟩
  let L : Sym N S →ₗ[ℝ] Sym N S := (poi N S).restrict (fun F hF => poi_sym hN hF)
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨F, hF⟩ h
    have : poi N S F = 0 := congrArg Subtype.val h
    exact Subtype.ext (poi_inj hN x₀ hx₀ hF this)
  obtain ⟨⟨F, hF⟩, hFg⟩ := LinearMap.injective_iff_surjective.1 hL ⟨g, hg⟩
  have hFg' : poi N S F = g := congrArg Subtype.val hFg
  have h1 : ∀ x, wt x * g x = wt x * (F x - op F x + ∑ z, wt z * F z) := by
    intro x
    by_cases hx : live x
    · rw [← poi_live F hx, hFg']
    · rw [wt_zero hx, zero_mul, zero_mul]
  have h2 : ∑ x, wt x * g x = (∑ z : Population N S, wt z) * ∑ z, wt z * F z := by
    simp_rw [h1]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      stationary hN, sub_self, zero_add, ← Finset.sum_mul]
  refine ⟨F, fun x hx => ?_⟩
  rw [h2, mul_div_cancel_left₀ _ hZ.ne', ← hFg', poi_live F hx]
  ring

/-- Price of the guard as a function of the population. -/
def gprice (x : Population N S) : ℝ :=
  (∑ a, (count x a : ℝ) * ((N : ℝ) - count x a) * (1 - guardW (count x a))) / (N : ℝ)^2

lemma guard_tendsto (hN : 0 < N) (x : Population N S) (hx : live x) :
    Tendsto (average singletonGuard x) atTop
      (𝓝 ((∑ z : Population N S, wt z * gprice z) / (∑ z : Population N S, wt z))) := by
  obtain ⟨F, hF⟩ := poisson hN x hx (g := gprice) (by
    intro x y h; unfold gprice; rw [h])
  refine tendsto_of_drift _ guard_valid hN x (guard_permanent hN x hx) F _ (-1) ?_
  intro h y hy
  have := hF y hy
  rw [guard_eq, passRule_price hN guardW (fun n _ _ => (guardW_mem n).2) h y,
    passRule_step hN guardW F h y, ← op_eq hN F y]
  exact this

/-! ### Normalisation by Stirling numbers -/

lemma om_succ (n : ℕ) : om (n + 1) = n * om n + if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [om]
  | succ n => simp [om, Nat.factorial_succ]

/-- Weight for label set `A`: labels in `A` get `om`, others must be absent. -/
def th (A : Finset (Fin S)) (i : Fin S) (n : ℕ) : ℝ :=
  if i ∈ A then om n else if n = 0 then 1 else 0

def ZA (N : ℕ) (A : Finset (Fin S)) : ℝ := ∑ x : Population N S, ∏ i, th A i (count x i)

lemma sum_insert (v : Fin (N + 1)) (G : Population (N + 1) S → ℝ) :
    ∑ x, G x = ∑ a, ∑ y : Population N S, G (Fin.insertNth (α := fun _ => Fin S) v a y) := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Fin S) v) G, Fintype.sum_prod_type]
  rfl

lemma count_insert (v : Fin (N + 1)) (a : Fin S) (y : Population N S) (i : Fin S) :
    count (Fin.insertNth (α := fun _ => Fin S) v a y : Population (N + 1) S) i =
      count y i + if a = i then 1 else 0 := by
  unfold count
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ v]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [add_comm]

lemma prod_insert (A : Finset (Fin S)) (v : Fin (N + 1)) (a : Fin S) (y : Population N S) :
    ∏ i, th A i (count (Fin.insertNth (α := fun _ => Fin S) v a y : Population (N + 1) S) i) =
      (count y a : ℝ) * ∏ i, th A i (count y i) +
        if a ∈ A then ∏ i, th (A.erase a) i (count y i) else 0 := by
  have e0 : ∏ i ∈ Finset.univ.erase a, th A i
      (count (Fin.insertNth (α := fun _ => Fin S) v a y : Population (N + 1) S) i) =
      ∏ i ∈ Finset.univ.erase a, th A i (count y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [count_insert]; simp [(Finset.ne_of_mem_erase hi).symm]
  have e1 : ∏ i ∈ Finset.univ.erase a, th (A.erase a) i (count y i) =
      ∏ i ∈ Finset.univ.erase a, th A i (count y i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [th, Finset.ne_of_mem_erase hi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), e0,
    ← Finset.mul_prod_erase _ (fun i => th A i (count y i)) (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun i => th (A.erase a) i (count y i)) (Finset.mem_univ a), e1,
    count_insert]
  by_cases ha : a ∈ A
  · simp only [th, ha, ite_true, Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ite_false]
    rw [om_succ]; ring
  · simp only [th, ha, ite_true, ite_false]
    by_cases h0 : count y a = 0 <;> simp [h0]

lemma ZA_succ (N : ℕ) (A : Finset (Fin S)) :
    ZA (N + 1) A = N * ZA N A + ∑ a ∈ A, ZA N (A.erase a) := by
  unfold ZA
  rw [sum_insert 0]
  simp_rw [prod_insert, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul, sum_count]
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => a ∈ A)]
    have : ∑ a ∈ Finset.univ.filter (fun a => ¬ a ∈ A), ∑ y : Population N S,
        (if a ∈ A then ∏ i, th (A.erase a) i (count y i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp [(Finset.mem_filter.1 ha).2]
    rw [this, add_zero]
    refine Finset.sum_congr (by ext; simp) fun a ha => ?_
    simp [ha]

lemma ZA_eq (N : ℕ) : ∀ A : Finset (Fin S),
    ZA N A = (A.card.factorial : ℝ) * (Nat.stirlingFirst N A.card : ℝ) := by
  induction N with
  | zero =>
    intro A
    have hc : ∀ (x : Population 0 S) i, count x i = 0 := by
      intro x i; have := count_le x i; omega
    unfold ZA
    simp only [hc]
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp [th]
    · have h1 : ∏ i, th A i 0 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) (by simp [th, ha, om])
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨a, ha⟩).ne'
      simp [h1, hs]
  | succ N ih =>
    intro A
    rw [ZA_succ, ih]
    have h1 : ∀ a ∈ A, ZA N (A.erase a) =
        ((A.card - 1).factorial : ℝ) * (Nat.stirlingFirst N (A.card - 1) : ℝ) := by
      intro a ha; rw [ih, Finset.card_erase_of_mem ha]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos A.card with h0 | h0
    · rw [h0]
      cases N <;> simp
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hs]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ,
        Nat.factorial_succ]
      push_cast
      ring

lemma wt_total (N : ℕ) : ∑ x : Population N S, ∏ i, om (count x i) =
    (S.factorial : ℝ) * (Nat.stirlingFirst N S : ℝ) := by
  have := ZA_eq (S := S) N Finset.univ
  simpa [ZA, th] using this

lemma wt_price (N : ℕ) (hS : 0 < S) : ∑ x : Population (N + 1) S, (∏ i, om (count x i)) *
    (∑ a, (count x a : ℝ) * (((N + 1 : ℕ) : ℝ) - count x a) * (1 - guardW (count x a))) =
    ((N : ℝ) + 1) * N * ((S.factorial : ℝ) * (Nat.stirlingFirst N (S - 1) : ℝ)) := by
  let H : ℕ → ℝ := fun n => (((N + 1 : ℕ) : ℝ) - n) * (1 - guardW n)
  have e1 : ∀ x : Population (N + 1) S,
      ∑ a, (count x a : ℝ) * (((N + 1 : ℕ) : ℝ) - count x a) * (1 - guardW (count x a)) =
      ∑ v, H (count x (x v)) := by
    intro x
    rw [sum_fiber x (fun a => H (count x a))]
    exact Finset.sum_congr rfl fun a _ => by simp only [H]; ring
  simp_rw [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e2 : ∀ v : Fin (N + 1), ∑ x : Population (N + 1) S,
      (∏ i, om (count x i)) * H (count x (x v)) =
      N * ((S.factorial : ℝ) * (Nat.stirlingFirst N (S - 1) : ℝ)) := by
    intro v
    rw [sum_insert v]
    have e3 : ∀ a, ∑ y : Population N S,
        (∏ i, om (count (Fin.insertNth (α := fun _ => Fin S) v a y : Population (N + 1) S) i)) *
        H (count (Fin.insertNth (α := fun _ => Fin S) v a y : Population (N + 1) S)
          ((Fin.insertNth (α := fun _ => Fin S) v a y : Population (N + 1) S) v)) =
        N * (((S - 1).factorial : ℝ) * (Nat.stirlingFirst N (S - 1) : ℝ)) := by
      intro a
      have hc : (Finset.univ.erase a).card = S - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a)]; simp
      have := ZA_eq N (Finset.univ.erase a)
      rw [hc] at this
      rw [← this, ZA, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have p1 := prod_insert Finset.univ v a y
      simp only [th, Finset.mem_univ, ite_true] at p1
      rw [p1, Fin.insertNth_apply_same, count_insert]
      simp only [th, ite_true]
      by_cases h0 : count y a = 0
      · simp [h0, H, guardW, mul_comm]
      · have z1 : ∏ i, (if i ∈ Finset.univ.erase a then om (count y i)
            else if count y i = 0 then 1 else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a) (by simp [h0])
        rw [z1]
        simp [H, guardW, h0]
    simp_rw [e3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast; ring
  rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

lemma stirling_pos : ∀ {n k : ℕ}, 1 ≤ k → k ≤ n → 0 < Nat.stirlingFirst n k
  | 0, _, h1, h2 => by omega
  | n + 1, 0, h1, _ => by omega
  | n + 1, k + 1, _, h2 => by
    rw [Nat.stirlingFirst_succ_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have := stirling_pos (n := n) (k := 1) le_rfl hn
        have : 0 < n * Nat.stirlingFirst n 1 := Nat.mul_pos hn this
        simp only [zero_add]; omega
    · have := stirling_pos (n := n) (k := k) hk (by omega)
      omega

lemma guard_value (hS : 2 ≤ S) (hN : S ≤ N) :
    (∑ z : Population N S, wt z * gprice z) / (∑ z : Population N S, wt z) =
      guardFormula N S := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  simp only [Nat.succ_eq_add_one] at hN ⊢
  have h1 := wt_total (S := S) (n + 1)
  have h2 := wt_price (S := S) n (by omega)
  have h3 : ∑ z : Population (n + 1) S, wt z * gprice z =
      (((n : ℝ) + 1) * n * ((S.factorial : ℝ) * (Nat.stirlingFirst n (S - 1) : ℝ))) /
        ((n + 1 : ℕ) : ℝ)^2 := by
    rw [← h2, Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by unfold wt gprice; rw [mul_div_assoc]
  have h4 : ∑ z : Population (n + 1) S, wt z =
      (S.factorial : ℝ) * (Nat.stirlingFirst (n + 1) S : ℝ) := h1
  have h5 : (0 : ℝ) < Nat.stirlingFirst (n + 1) S := by
    exact_mod_cast stirling_pos (by omega) hN
  have h6 : (0 : ℝ) < S.factorial := by positivity
  have h7 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [h3, h4]
  unfold guardFormula
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

theorem guard_exact (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x) :
    valid (singletonGuard : Rule N S) ∧ permanent singletonGuard x ∧
    Tendsto (average singletonGuard x) atTop (𝓝 (guardFormula N S)) := by
  have hN0 : 0 < N := by omega
  refine ⟨guard_valid, guard_permanent hN0 x hx, ?_⟩
  have h := guard_tendsto hN0 x hx
  rwa [guard_value hS hN] at h

/-! ### The Stirling ratio at density 145 -/

def pc (A : Finset ℕ) : Polynomial ℝ := ∏ j ∈ A, (Polynomial.X + Polynomial.C (j : ℝ))

lemma coeff_lin_zero (p : Polynomial ℝ) (c : ℝ) :
    ((Polynomial.X + Polynomial.C c) * p).coeff 0 = c * p.coeff 0 := by
  simp [add_mul]

lemma coeff_lin_succ (p : Polynomial ℝ) (c : ℝ) (n : ℕ) :
    ((Polynomial.X + Polynomial.C c) * p).coeff (n + 1) = p.coeff n + c * p.coeff (n + 1) := by
  simp [add_mul, Polynomial.coeff_X_mul]

lemma stirling_coeff (M : ℕ) : ∀ a, (pc (Finset.range M)).coeff a =
    (Nat.stirlingFirst M a : ℝ) := by
  induction M with
  | zero =>
    intro a
    cases a <;> simp [pc, Polynomial.coeff_one]
  | succ M ih =>
    intro a
    have : pc (Finset.range (M + 1)) =
        (Polynomial.X + Polynomial.C (M : ℝ)) * pc (Finset.range M) := by
      unfold pc; rw [Finset.prod_range_succ, mul_comm]
    rw [this]
    cases a with
    | zero =>
      rw [coeff_lin_zero, ih]
      cases M <;> simp
    | succ a =>
      rw [coeff_lin_succ, ih, ih, Nat.stirlingFirst_succ_succ]
      push_cast; ring

/-- Nonnegative coefficients with decreasing ratios, in a form needing no support condition. -/
def LC (p : Polynomial ℝ) : Prop := (∀ a, 0 ≤ p.coeff a) ∧
  ∀ a b, a ≤ b → p.coeff a * p.coeff (b + 1) ≤ p.coeff (a + 1) * p.coeff b

lemma LC_lin {p : Polynomial ℝ} (hp : LC p) {c : ℝ} (hc : 0 ≤ c) :
    LC ((Polynomial.X + Polynomial.C c) * p) := by
  obtain ⟨h0, h1⟩ := hp
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · cases a with
    | zero => rw [coeff_lin_zero]; exact mul_nonneg hc (h0 _)
    | succ a => rw [coeff_lin_succ]; exact add_nonneg (h0 _) (mul_nonneg hc (h0 _))
  · cases a with
    | zero =>
      cases b with
      | zero => rw [mul_comm]
      | succ b =>
        rw [coeff_lin_zero, coeff_lin_succ, coeff_lin_succ, coeff_lin_succ]
        have a1 := h1 0 (b + 1) (by omega)
        have a2 := mul_nonneg (h0 0) (h0 b)
        have a3 : p.coeff 0 * p.coeff (b + 1) ≤ p.coeff 1 * p.coeff b := h1 0 b (by omega)
        have b1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg hc hc)
        have b3 := mul_nonneg hc (mul_nonneg (h0 1) (h0 b))
        nlinarith
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [coeff_lin_succ, coeff_lin_succ, coeff_lin_succ, coeff_lin_succ]
        have a1 := h1 (a + 1) (b + 1) hab
        have a2 := h1 a b (by omega)
        have a3 : p.coeff a * p.coeff (b + 1 + 1) ≤ p.coeff (a + 1 + 1) * p.coeff b := by
          rcases (show a ≤ b by omega).eq_or_lt with h | h
          · subst h; rw [mul_comm]
          · exact (h1 a (b + 1) (by omega)).trans (h1 (a + 1) b (by omega))
        have b1 := mul_le_mul_of_nonneg_left a1 (mul_nonneg hc hc)
        have b3 := mul_le_mul_of_nonneg_left a3 hc
        nlinarith

lemma LC_pc (A : Finset ℕ) : LC (pc A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · simp only [pc, Finset.prod_empty, Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp [pc, Polynomial.coeff_one]
  | insert j A hj ih =>
    have : pc (insert j A) = (Polynomial.X + Polynomial.C (j : ℝ)) * pc A := by
      unfold pc; rw [Finset.prod_insert hj]
    rw [this]; exact LC_lin ih (by positivity)

lemma coeff_sum_delete (A : Finset ℕ) (s : ℕ) :
    ((s : ℝ) + 1) * (pc A).coeff (s + 1) = ∑ j ∈ A, (pc (A.erase j)).coeff s := by
  classical
  have h := congrArg (fun q => Polynomial.coeff q s)
    (Polynomial.derivative_prod_finset (s := A)
      (f := fun j : ℕ => Polynomial.X + Polynomial.C (j : ℝ)))
  simp only [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, add_zero, mul_one] at h
  unfold pc
  rw [← h]; ring

lemma ratio_le (A : Finset ℕ) (s : ℕ) (t : ℝ) (ht : 0 < t)
    (hpos : 0 < (pc A).coeff (s + 2))
    (hμ : (s : ℝ) + 2 < ∑ j ∈ A, t / (t + j)) :
    (pc A).coeff (s + 1) ≤ t * (pc A).coeff (s + 2) := by
  classical
  by_contra hcon
  push Not at hcon
  have key : ∀ j ∈ A, t / (t + j) * (pc A).coeff (s + 2) ≤ (pc (A.erase j)).coeff (s + 1) := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hfac : pc A = (Polynomial.X + Polynomial.C (j : ℝ)) * pc (A.erase j) := by
      unfold pc
      exact (Finset.mul_prod_erase A
        (fun j : ℕ => Polynomial.X + Polynomial.C (j : ℝ)) hj).symm
    obtain ⟨h0, h1⟩ := LC_pc (A.erase j)
    set e := pc (A.erase j)
    have c2 : (pc A).coeff (s + 2) = e.coeff (s + 1) + j * e.coeff (s + 2) := by
      rw [hfac]; exact coeff_lin_succ _ _ _
    have c1 : (pc A).coeff (s + 1) = e.coeff s + j * e.coeff (s + 1) := by
      rw [hfac]; exact coeff_lin_succ _ _ _
    have h2 : t * e.coeff (s + 2) ≤ e.coeff (s + 1) := by
      by_contra h3
      push Not at h3
      have p1 : 0 < e.coeff (s + 2) := by
        have := (h0 (s + 1)).trans_lt h3
        exact (mul_pos_iff_of_pos_left ht).1 this
      have p2 : e.coeff s * e.coeff (s + 2) ≤ e.coeff (s + 1) * e.coeff (s + 1) :=
        h1 s (s + 1) (by omega)
      have p3 : e.coeff (s + 1) * e.coeff (s + 1) ≤ e.coeff (s + 1) * (t * e.coeff (s + 2)) :=
        mul_le_mul_of_nonneg_left h3.le (h0 _)
      have p4 : e.coeff s ≤ t * e.coeff (s + 1) := by
        have : e.coeff s * e.coeff (s + 2) ≤ (t * e.coeff (s + 1)) * e.coeff (s + 2) := by
          linarith
        exact le_of_mul_le_mul_right this p1
      have p5 : j * e.coeff (s + 1) ≤ j * (t * e.coeff (s + 2)) :=
        mul_le_mul_of_nonneg_left h3.le hj0
      rw [c1, c2] at hcon
      nlinarith
    rw [c2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h2 hj0
    nlinarith
  have h1 := Finset.sum_le_sum key
  rw [← Finset.sum_mul, ← coeff_sum_delete] at h1
  push_cast at h1
  have h2 := mul_lt_mul_of_pos_right hμ hpos
  linarith

lemma sum_ge_log (t : ℝ) (ht : 0 < t) (M : ℕ) :
    t * (Real.log (t + M) - Real.log t) ≤ ∑ j ∈ Finset.range M, t / (t + j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < t + M := by positivity
    have h2 : Real.log (t + (M + 1 : ℕ)) - Real.log (t + M) ≤ 1 / (t + M) := by
      rw [← Real.log_div (by positivity) h1.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : t * (1 / (t + M)) = t / (t + M) := by ring
    linarith

lemma log_997 : (1000 : ℝ) / 145 < Real.log 997 := by
  have h1 : Real.log 1024 = 10 * Real.log 2 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
  have h2 : Real.log (1024 / 997) ≤ 1024 / 997 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), h1] at h2
  have h3 := Real.log_two_gt_d9
  norm_num at h2 h3 ⊢
  linarith

lemma mean_large (hS : 2 ≤ S) (hN : 145 * S ≤ N) :
    (S : ℝ) < ∑ j ∈ Finset.range (N - 1), ((N : ℝ) / 1000) / ((N : ℝ) / 1000 + j) := by
  have hN' : (145 : ℝ) * S ≤ N := by exact_mod_cast hN
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hN0 : (0 : ℝ) < N := by linarith
  refine lt_of_lt_of_le ?_ (sum_ge_log ((N : ℝ) / 1000) (by positivity) (N - 1))
  have hc : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc, ← Real.log_div (by nlinarith) (by positivity)]
  have h1 : Real.log 997 ≤ Real.log (((N : ℝ) / 1000 + (N - 1)) / (N / 1000)) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 := log_997
  have h3 : (N : ℝ) / 1000 * (1000 / 145) < N / 1000 * Real.log 997 :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  have h4 : (N : ℝ) / 1000 * Real.log 997 ≤ N / 1000 *
      Real.log (((N : ℝ) / 1000 + (N - 1)) / (N / 1000)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : (N : ℝ) / 1000 * (1000 / 145) = N / 145 := by ring
  have h6 : (S : ℝ) ≤ N / 145 := by rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

theorem one_in_thousand (hS : 2 ≤ S) (hN : 145 * S ≤ N)
    (x : Population N S) (hx : live x) :
    cost singletonGuard x < 1 / 1000 := by
  have hcost : cost singletonGuard x = guardFormula N S :=
    (guard_exact hS (by omega) x hx).2.2.limsup_eq
  rw [hcost]
  have hmean := mean_large hS hN
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hS
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
  have hc2 : 0 < Nat.stirlingFirst M (s + 2) := stirling_pos (by omega) (by omega)
  have hc1 : 0 < Nat.stirlingFirst M (s + 1) := stirling_pos (by omega) (by omega)
  have hr := ratio_le (Finset.range M) s (((M + 1 : ℕ) : ℝ) / 1000) (by positivity)
    (by rw [stirling_coeff]; exact_mod_cast hc2)
    (by simpa using hmean)
  rw [stirling_coeff, stirling_coeff] at hr
  unfold guardFormula
  rw [show s + 2 - 1 = s + 1 from rfl, Nat.add_sub_cancel, Nat.stirlingFirst_succ_succ]
  have hc2' : (0 : ℝ) < Nat.stirlingFirst M (s + 2) := by exact_mod_cast hc2
  have hc1' : (0 : ℝ) < Nat.stirlingFirst M (s + 1) := by exact_mod_cast hc1
  have hM : (0 : ℝ) ≤ M := by positivity
  push_cast at hr ⊢
  rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by norm_num)]
  clear hmean hcost
  generalize (Nat.stirlingFirst M (s + 2) : ℝ) = c2 at *
  generalize (Nat.stirlingFirst M (s + 1) : ℝ) = c1 at *
  have h1 := mul_le_mul_of_nonneg_left hr hM
  have h2 : 0 < ((M : ℝ) + 1) * c1 := by positivity
  have h3 : 1 * (((M : ℝ) + 1) * (M * c2 + c1)) - ((M : ℝ) + 1 - 1) * c1 * 1000 =
      1000 * (M * (((M : ℝ) + 1) / 1000 * c2) - M * c1) + ((M : ℝ) + 1) * c1 := by ring
  linarith

def leadingCost (N S : ℕ) : ℝ :=
  ((S : ℝ) - 1) / ((N : ℝ) * Real.log ((N : ℝ) / S))

def ratioBound (u : ℝ) : ℝ :=
  (Real.log u + Real.log (Real.log u) + 1) / (Real.log u - 1)

/-! ### Explicit comparison -/

def hm (n : ℕ) : ℝ := ((harmonic n : ℚ) : ℝ)

lemma hm_succ (n : ℕ) : hm (n + 1) = hm n + 1 / ((n : ℝ) + 1) := by
  unfold hm; rw [harmonic_succ]; push_cast; simp

lemma log_le_hm {n : ℕ} (h : 1 ≤ n) : Real.log n ≤ hm n := by
  have h1 := log_add_one_le_harmonic n
  have h0 : (0 : ℝ) < n := by exact_mod_cast h
  exact (Real.log_le_log h0 (by push_cast; linarith)).trans h1

lemma mul_hm_ge {M : ℝ} (hM : 0 < M) {n : ℕ} (h : 1 ≤ n) :
    (n : ℝ) * Real.log M + n - M ≤ n * hm n := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast h
  have h1 := Real.log_le_sub_one_of_pos (div_pos hM h0)
  rw [Real.log_div hM.ne' h0.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 h0.le
  have h3 := mul_le_mul_of_nonneg_left (log_le_hm h) h0.le
  have h4 : (n : ℝ) * (M / n - 1) = M - n := by field_simp
  linarith

lemma sum_off (g : Fin S → ℝ) (a : Fin S) :
    ∑ j, (if j = a then 0 else g j) = ∑ j, g j - g a := by
  have : ∀ j, (if j = a then 0 else g j) = g j - if j = a then g j else 0 := by
    intro j; split_ifs <;> simp
  simp_rw [this, Finset.sum_sub_distrib]; simp

/-- Exact guard drift for harmonic scores. -/
lemma guard_drift (y : Population N S) (hy : live y) :
    ∑ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * guardW (count y a) *
      (-hm (count y j) - -hm (count y a - 1))) =
    -((N : ℝ) * (S - 1)) + ∑ a, (1 - guardW (count y a)) *
      ∑ j, if j = a then 0 else (count y j : ℝ) * hm (count y j) := by
  have e1 : ∀ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * guardW (count y a) *
      (-hm (count y j) - -hm (count y a - 1))) =
      (count y a : ℝ) * ((N : ℝ) - count y a) * hm (count y a - 1) -
      (count y a : ℝ) * (∑ j, (count y j : ℝ) * hm (count y j) - count y a * hm (count y a)) +
      (1 - guardW (count y a)) *
      ∑ j, if j = a then 0 else (count y j : ℝ) * hm (count y j) := by
    intro a
    rw [sum_off (fun j => (count y a : ℝ) * count y j * guardW (count y a) *
      (-hm (count y j) - -hm (count y a - 1))) a, sum_off]
    have e2 : ∑ j, (count y a : ℝ) * count y j * guardW (count y a) *
        (-hm (count y j) - -hm (count y a - 1)) =
        (count y a : ℝ) * guardW (count y a) * (hm (count y a - 1) * N -
          ∑ j, (count y j : ℝ) * hm (count y j)) := by
      rw [← sum_count y, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]
    by_cases h1 : count y a = 1
    · simp [h1, guardW, hm]
    · simp only [guardW, h1, ite_false]; ring
  simp_rw [e1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  have e3 : ∀ a, (count y a : ℝ) * ((N : ℝ) - count y a) * hm (count y a - 1) =
      (count y a : ℝ) * ((N : ℝ) - count y a) * hm (count y a) - ((N : ℝ) - count y a) := by
    intro a
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hy a).ne'
    rw [hn, Nat.succ_eq_add_one, Nat.add_sub_cancel, hm_succ]
    push_cast
    field_simp
    ring
  have e4 : ∑ a, (count y a : ℝ) *
      (∑ j, (count y j : ℝ) * hm (count y j) - count y a * hm (count y a)) =
      ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * hm (count y a) := by
    have : ∀ a, (count y a : ℝ) *
      (∑ j, (count y j : ℝ) * hm (count y j) - count y a * hm (count y a)) =
      (count y a : ℝ) * (∑ j, (count y j : ℝ) * hm (count y j)) -
        (count y a : ℝ) * (count y a * hm (count y a)) := fun a => by ring
    simp_rw [this, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_count, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [e3, Finset.sum_sub_distrib]
  rw [e4, sum_count]
  simp
  ring

lemma guard_cost_log (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hM : 1 < ((N : ℝ) - 1) / (S - 1)) :
    cost singletonGuard x ≤ (S - 1) / N / Real.log (((N : ℝ) - 1) / (S - 1)) := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  set M := ((N : ℝ) - 1) / (S - 1) with hMdef
  have hl : 0 < Real.log M := Real.log_pos hM
  let f : ℕ → ℝ := fun n => ∑ a ∈ Finset.range n, -hm a
  have hf : ∀ n, f (n + 1) = f n + -hm n := fun n => Finset.sum_range_succ _ _
  refine cost_le_of_drift _ guard_valid hN0 x (guard_permanent hN0 x hx)
    (fun y => ∑ i, f (count y i)) _ (1 / Real.log M) ?_
  intro h y hy
  rw [guard_eq, passRule_drift hN0 guardW f (fun n => -hm n) hf h y, guard_drift y hy,
    passRule_price hN0 guardW (fun n _ _ => (guardW_mem n).2) h y]
  have key : ∀ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - guardW (count y a)) *
      Real.log M ≤ (1 - guardW (count y a)) *
        ∑ j, if j = a then 0 else (count y j : ℝ) * hm (count y j) := by
    intro a
    by_cases h1 : count y a = 1
    · have b1 : ∑ j, (if j = a then 0 else ((count y j : ℝ) * Real.log M + count y j - M)) ≤
          ∑ j, if j = a then 0 else (count y j : ℝ) * hm (count y j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact mul_hm_ge (by linarith) (hy j)
      rw [sum_off (fun j => (count y j : ℝ) * Real.log M + count y j - M), Finset.sum_sub_distrib,
        Finset.sum_add_distrib, ← Finset.sum_mul, sum_count, h1] at b1
      have b2 : ((S : ℝ) - 1) * M = N - 1 := by
        rw [hMdef]; field_simp [show (S : ℝ) - 1 ≠ 0 by linarith]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_one] at b1
      rw [h1]
      simp only [guardW, ite_true, Nat.cast_one]
      linarith
    · simp [guardW, h1]
  have key2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => key a
  rw [← Finset.sum_mul] at key2
  set X := ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - guardW (count y a))
  set Y := ∑ a, (1 - guardW (count y a)) *
        ∑ j, if j = a then 0 else (count y j : ℝ) * hm (count y j)
  have e : (S - 1) / N / Real.log M + 1 / Real.log M * ((-((N : ℝ) * (S - 1)) + Y) / (N : ℝ)^2) =
      Y / Real.log M / (N : ℝ)^2 := by
    field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ hl]; exact key2

lemma guard_cost_le_leading (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hu : 1 < Real.log ((N : ℝ) / S)) : cost singletonGuard x ≤ leadingCost N S := by
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hNS : (S : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  have hu0 : (0 : ℝ) < N / S := by positivity
  have hu1 : 1 < (N : ℝ) / S := by
    by_contra h
    have := Real.log_nonpos hu0.le (not_lt.1 h)
    linarith
  have hM : (N : ℝ) / S ≤ (N - 1) / (S - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  refine (guard_cost_log hS hN x hx (hu1.trans_le hM)).trans ?_
  unfold leadingCost
  rw [← div_div]
  exact div_le_div_of_nonneg_left (div_nonneg (by linarith) hN'.le) (by linarith)
    (Real.log_le_log hu0 hM)

lemma denominator_le (K : ℝ) (hk : 1 < K) (hkn : K ≤ N) :
    denominator N K ≤ N * (1 + Real.log K) := by
  have hN' : (0 : ℝ) < N := by linarith
  have h1 : denominator N K ≤ ∑ j ∈ Finset.Icc 1 ⌊K⌋₊, (N : ℝ) * (j : ℝ)⁻¹ := by
    have h2 : ∀ j ∈ Finset.Ico 1 N, coef N K j ≤ if (j : ℝ) < K then (N : ℝ) * (j : ℝ)⁻¹ else 0 := by
      intro j hj
      obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
      have j1' : (0 : ℝ) < j := by exact_mod_cast j1
      have j2' : (j : ℝ) < N := by exact_mod_cast j2
      unfold coef
      split_ifs with h
      · have a1 : max 0 (1 - (j : ℝ) / K) ≤ ((N : ℝ) - j) / N := by
          refine max_le (div_nonneg (by linarith) hN'.le) ?_
          rw [sub_div, div_self hN'.ne']
          have : (j : ℝ) / N ≤ j / K := div_le_div_of_nonneg_left j1'.le (by linarith) hkn
          linarith
        rw [div_le_iff₀ (mul_pos j1' (by linarith))]
        calc _ ≤ ((N : ℝ) - j) / N * (N : ℝ)^2 := mul_le_mul_of_nonneg_right a1 (by positivity)
          _ = _ := by field_simp
      · have : max 0 (1 - (j : ℝ) / K) = 0 := by
          refine max_eq_left ?_
          have : 1 ≤ (j : ℝ) / K := (one_le_div (by linarith)).2 (not_lt.1 h)
          linarith
        rw [this]; simp
    calc denominator N K ≤ ∑ j ∈ Finset.Ico 1 N, if (j : ℝ) < K then (N : ℝ) * (j : ℝ)⁻¹ else 0 :=
          Finset.sum_le_sum h2
      _ = ∑ j ∈ (Finset.Ico 1 N).filter (fun j : ℕ => (j : ℝ) < K), (N : ℝ) * (j : ℝ)⁻¹ :=
          (Finset.sum_filter _ _).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity
          intro j hj
          obtain ⟨j1, j2⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_Icc.2 ⟨(Finset.mem_Ico.1 j1).1, Nat.le_floor j2.le⟩
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hN'.le
  have := harmonic_floor_le_one_add_log K hk.le
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  exact this

lemma ratioBound_facts {u : ℝ} (hu : 1 < Real.log u) : 1 < ratioBound u := by
  have h1 : 0 < Real.log (Real.log u) := Real.log_pos hu
  unfold ratioBound
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma leading_pos (hS : 2 ≤ S) (hN : S ≤ N) (hu : 1 < Real.log ((N : ℝ) / S)) :
    0 < leadingCost N S := by
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hNS : (S : ℝ) ≤ N := by exact_mod_cast hN
  unfold leadingCost
  exact div_pos (by linarith) (mul_pos (by linarith) (by linarith))

lemma leading_le_optimum (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hu : 1 < Real.log ((N : ℝ) / S)) :
    leadingCost N S / ratioBound ((N : ℝ) / S) ≤ optimum x := by
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hNS : (S : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  have hu0 : (0 : ℝ) < N / S := by positivity
  have hu1 : 1 < (N : ℝ) / S := by
    by_contra h
    have := Real.log_nonpos hu0.le (not_lt.1 h)
    linarith
  set u := (N : ℝ) / S with hudef
  set L := Real.log u with hL
  have hL0 : 0 < L := by linarith
  have hlL : 0 < Real.log L := Real.log_pos hu
  set K := min (N : ℝ) (u * L) with hK
  have hK1 : 1 < K := lt_min (by linarith) (by nlinarith)
  have hKN : K ≤ N := min_le_left _ _
  refine le_trans ?_ (long_lower hS hN x hx K hK1 hKN).2
  have hD := denominator_pos (N := N) (by omega) K hK1
  have hD2 : denominator N K ≤ N * (L + Real.log L + 1) := by
    refine (denominator_le K hK1 hKN).trans (mul_le_mul_of_nonneg_left ?_ hN'.le)
    have : Real.log K ≤ Real.log (u * L) := Real.log_le_log (by linarith) (min_le_right _ _)
    rw [Real.log_mul hu0.ne' hL0.ne'] at this
    linarith
  have hiL : 1 / L < 1 := (div_lt_one hL0).2 hu
  have hiL0 : 0 < 1 / L := by positivity
  have hnum : ((S : ℝ) - 1) * (1 - 1 / L) ≤ S - N / K := by
    rcases min_choice (N : ℝ) (u * L) with h | h
    · rw [hK, h, div_self hN'.ne']; nlinarith
    · rw [hK, h]
      have : (N : ℝ) / (u * L) = S * (1 / L) := by rw [hudef]; field_simp
      rw [this]; nlinarith
  have hnum0 : 0 ≤ ((S : ℝ) - 1) * (1 - 1 / L) := mul_nonneg (by linarith) (by linarith)
  have e : leadingCost N S / ratioBound u =
      ((S : ℝ) - 1) * (1 - 1 / L) / (N * (L + Real.log L + 1)) := by
    unfold leadingCost ratioBound
    rw [← hudef, ← hL]
    have h1 : L - 1 ≠ 0 := by linarith
    have h2 : L + Real.log L + 1 ≠ 0 := by linarith
    field_simp
  rw [e]
  unfold lowerBound
  exact div_le_div₀ (hnum0.trans hnum) hnum hD hD2

theorem comparison (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hu : 1 < Real.log ((N : ℝ) / S)) :
    0 < optimum x ∧ leadingCost N S / ratioBound ((N : ℝ) / S) ≤ optimum x ∧
    optimum x ≤ cost singletonGuard x ∧ cost singletonGuard x ≤ leadingCost N S ∧
    1 ≤ cost singletonGuard x / optimum x ∧
    cost singletonGuard x / optimum x ≤ ratioBound ((N : ℝ) / S) := by
  have hR := ratioBound_facts hu
  have hA := leading_pos hS hN hu
  have h2 := leading_le_optimum hS hN x hx hu
  have h1 : 0 < optimum x := (div_pos hA (by linarith)).trans_le h2
  have h3 := optimum_le_guard (by omega) x hx
  have h4 := guard_cost_le_leading hS hN x hx hu
  refine ⟨h1, h2, h3, h4, (one_le_div h1).2 h3, ?_⟩
  rw [div_le_iff₀ h1]
  rw [div_le_iff₀ (by linarith)] at h2
  linarith

theorem uniform_limit :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ {N S : ℕ}, 2 ≤ S → S ≤ N →
      ∀ x : Population N S, live x → R ≤ (N : ℝ) / S →
        |cost singletonGuard x / optimum x - 1| < ε ∧
        |optimum x / leadingCost N S - 1| < ε ∧
        |cost singletonGuard x / leadingCost N S - 1| < ε := by
  intro ε hε
  refine ⟨Real.exp (2 + (4 / ε)^2), fun {N S} hS hN x hx hR => ?_⟩
  have hL : 2 + (4 / ε)^2 ≤ Real.log ((N : ℝ) / S) := by
    rw [← Real.log_exp (2 + (4 / ε)^2)]
    exact Real.log_le_log (Real.exp_pos _) hR
  have hsq : 0 ≤ (4 / ε)^2 := by positivity
  have hu : 1 < Real.log ((N : ℝ) / S) := by linarith
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := comparison hS hN x hx hu
  have hA := leading_pos hS hN hu
  have hR1 := ratioBound_facts hu
  have hD : ratioBound ((N : ℝ) / S) - 1 < ε := by
    set L := Real.log ((N : ℝ) / S)
    have hL0 : 0 < L := by linarith
    have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 hL0
    have hs2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
    have hs3 : 4 / ε < Real.sqrt L := by
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    have hlog : Real.log L ≤ 2 * Real.sqrt L - 2 := by
      have := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt hL0.le] at this
      linarith
    have e : ratioBound ((N : ℝ) / S) - 1 = (Real.log L + 2) / (L - 1) := by
      unfold ratioBound
      rw [div_sub_one (by linarith : L - 1 ≠ 0)]
      congr 1; ring
    rw [e, div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hs3
    nlinarith
  set D := ratioBound ((N : ℝ) / S)
  have hlow : 1 / D ≤ optimum x / leadingCost N S := by
    rw [le_div_iff₀ hA]
    calc 1 / D * leadingCost N S = leadingCost N S / D := by ring
      _ ≤ _ := h2
  have hlow2 : optimum x / leadingCost N S ≤ cost singletonGuard x / leadingCost N S :=
    div_le_div_of_nonneg_right h3 hA.le
  have hup : cost singletonGuard x / leadingCost N S ≤ 1 := (div_le_one hA).2 h4
  have hinv : 2 - D ≤ 1 / D := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (D - 1)]
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/- Fixed samples. A response gives the acceptance probability for each possible
   number of matches with the victim among k distinct survivors. -/
abbrev Response (k : ℕ) := Fin (k + 1) → ℝ

variable {k : ℕ}

def acceptance (N a : ℕ) (q : Response k) : ℝ :=
  (∑ l : Fin (k + 1), q l * ((a - 1).choose l.val : ℝ) *
    ((N - a).choose (k - l.val) : ℝ)) / ((N - 1).choose k : ℝ)

/-- On a mismatch either keep the parent or restore the victim.
    The independent sample may include a surviving parent. -/
def veto (q : Response k) : Rule N S := fun _ x v p i =>
  let w := acceptance N (count x (x v)) q
  if x p = x v then (if i = x v then 1 else 0)
  else if i = x p then w else if i = x v then 1 - w else 0

def sampleOpt (k : ℕ) (allowed : Response k → Prop) (x : Population N S) : ℝ :=
  sInf {c : ℝ | ∃ q : Response k, (∀ l, 0 ≤ q l ∧ q l ≤ 1) ∧ allowed q ∧
    permanent (veto q) x ∧ cost (veto q) x = c}

def passPositive (k : ℕ) : Response k := fun l => if l.val = 0 then 0 else 1

def passOne (k : ℕ) : Response k := fun l => if l.val = 1 then 1 else 0

/-! ### Acceptance probabilities of fixed samples -/

lemma vander (A B k : ℕ) : ∑ l ∈ Finset.range (k + 1), ((A.choose l : ℝ) * (B.choose (k - l) : ℝ)) =
    ((A + B).choose k : ℝ) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => A.choose i * B.choose j)]
  push_cast; rfl

/-- Extension of a response by zero. -/
def ext (q : Response k) (l : ℕ) : ℝ := if h : l < k + 1 then q ⟨l, h⟩ else 0

lemma ext_val (q : Response k) (l : Fin (k + 1)) : ext q l.val = q l := by
  unfold ext; rw [dif_pos l.isLt]

/-- Numerator of `acceptance`, indexed by the number `A` of surviving copies. -/
def num (M k : ℕ) (q : ℕ → ℝ) (A : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (k + 1), q l * ((A.choose l : ℝ) * ((M - A).choose (k - l) : ℝ))

lemma acceptance_eq (q : Response k) {a : ℕ} (h1 : 1 ≤ a) :
    acceptance N a q = num (N - 1) k (ext q) (a - 1) / ((N - 1).choose k : ℝ) := by
  unfold acceptance num
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun l => ext q l * (((a - 1).choose l : ℝ) *
    ((N - 1 - (a - 1)).choose (k - l) : ℝ)))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : N - 1 - (a - 1) = N - a := by omega
  rw [e, ext_val, mul_assoc]

/-- Probability of no match. -/
def zr (N k a : ℕ) : ℝ := ((N - a).choose k : ℝ) / ((N - 1).choose k : ℝ)

lemma zr_nonneg (N k a : ℕ) : 0 ≤ zr N k a := by unfold zr; positivity

lemma vander_one (hk : k < N) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    (∑ l : Fin (k + 1), ((a - 1).choose l.val : ℝ) *
      ((N - a).choose (k - l.val) : ℝ)) / ((N - 1).choose k : ℝ) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun l => ((a - 1).choose l : ℝ) *
      ((N - a).choose (k - l) : ℝ)), vander, show a - 1 + (N - a) = N - 1 by omega]
  have : 0 < (N - 1).choose k := Nat.choose_pos (by omega)
  exact div_self (by positivity)

lemma acceptance_nonneg (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (N a : ℕ) :
    0 ≤ acceptance N a q := by
  unfold acceptance
  refine div_nonneg (Finset.sum_nonneg fun l _ => ?_) (by positivity)
  have := (hq l).1
  positivity

lemma acceptance_le_one (hk : k < N) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) {a : ℕ}
    (h1 : 1 ≤ a) (h2 : a ≤ N) : acceptance N a q ≤ 1 := by
  rw [← vander_one hk h1 h2]
  unfold acceptance
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => ?_) (by positivity)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hq l).2

lemma acceptance_add_zr (hk : k < N) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1)
    (h0 : q 0 = 0) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) : acceptance N a q + zr N k a ≤ 1 := by
  rw [← vander_one hk h1 h2]
  unfold acceptance zr
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [h0, zero_mul, zero_add, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.sub_zero]
  rw [add_comm]
  refine add_le_add le_rfl (Finset.sum_le_sum fun l _ => ?_)
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hq _).2

lemma passPositive_add_zr (hk : k < N) {a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ N) :
    acceptance N a (passPositive k) + zr N k a = 1 := by
  rw [← vander_one hk h1 h2]
  unfold acceptance zr
  rw [← add_div]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [passPositive]
  rw [add_comm]

lemma acceptance_one (q : Response k) (h0 : q 0 = 0) (N : ℕ) : acceptance N 1 q = 0 := by
  unfold acceptance
  rw [Finset.sum_eq_zero, zero_div]
  intro l _
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨j, rfl⟩
  · rw [h0]; ring
  · simp

lemma acceptance_ge_zero (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (N a : ℕ) :
    q 0 * zr N k a ≤ acceptance N a q := by
  unfold acceptance zr
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := Finset.single_le_sum (f := fun l : Fin (k + 1) => q l * ((a - 1).choose l.val : ℝ) *
    ((N - a).choose (k - l.val) : ℝ)) (fun l _ => by have := (hq l).1; positivity)
    (Finset.mem_univ 0)
  simpa using this

lemma veto_eq (q : Response k) :
    (veto q : Rule N S) = passRule (fun a => acceptance N a q) := rfl

theorem sample_protection (hS : 2 ≤ S) (hN : S ≤ N) (x : Population N S) (hx : live x)
    (hk : k < N) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (hzero : q 0 = 0) :
    valid (veto q : Rule N S) ∧ permanent (veto q) x := by
  rw [veto_eq]
  have hw : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ acceptance N n q ∧ acceptance N n q ≤ 1 :=
    fun n h1 h2 => ⟨acceptance_nonneg q hq N n, acceptance_le_one hk q hq h1 h2⟩
  exact ⟨passRule_valid _ hw, passRule_permanent (by omega) _ hw (acceptance_one q hzero N) x hx⟩

/-! ### A permanent response never accepts an empty match -/

def opw (w : ℕ → ℝ) (F : Population N S → ℝ) (x : Population N S) : ℝ :=
  step (passRule w) (fun _ y => F y) [] x

lemma expect_pass (w : ℕ → ℝ) (x : Population N S) (t : ℕ) :
    ∀ F : Population N S → ℝ,
      expect (passRule w) x t (fun _ y => F y) = ((opw w)^[t] F) x := by
  induction t with
  | zero => intro F; rfl
  | succ t ih =>
    intro F
    rw [Function.iterate_succ_apply, ← ih]
    rfl

lemma not_permanent (hS : 2 ≤ S) (hN : 0 < N) (w : ℕ → ℝ)
    (hw : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n ∧ w n ≤ 1) (x : Population N S) (i₀ : Fin S)
    (hpos : ∀ a, 1 ≤ a → a ≤ count x i₀ → 0 < w a) : ¬ permanent (passRule w) x := by
  classical
  intro hs
  have hv := passRule_valid (S := S) w hw
  let ind : Population N S → ℝ := fun y => if ∀ i, 0 < count y i then 1 else 0
  let u : ℕ → Population N S → ℝ := fun t => (opw w)^[t] ind
  have hu : ∀ t y, u t y = expect (passRule w) y t (fun _ z => ind z) := fun t y =>
    (expect_pass w y t ind).symm
  have hu1 : ∀ t y, u t y ≤ 1 := by
    intro t y
    rw [hu, ← expect_const (passRule w) hv hN y t 1]
    refine expect_mono _ hv y t fun h z => ?_
    simp only [ind]; split_ifs <;> norm_num
  have hxU : ∀ t, u t x = 1 := fun t => by rw [hu]; exact hs t
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun y : Population N S => ∀ t, u t y = 1) (fun y => count y i₀)
    ⟨x, by simp [hxU]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy hmin
  have hyl : live y := by
    have := hy 0
    by_contra hcon
    have hcon' : ¬ ∀ i, 0 < count y i := hcon
    simp [u, ind, hcon'] at this
  obtain ⟨v, hv0⟩ := Finset.card_pos.1 (hyl i₀)
  have hvi : y v = i₀ := (Finset.mem_filter.1 hv0).2
  have hj : ∃ j : Fin S, j ≠ i₀ := by
    have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
    exact exists_ne i₀
  obtain ⟨j, hj⟩ := hj
  have hwp : 0 < w (count y (y v)) := by
    rw [hvi]; exact hpos _ (hyl i₀) (hmin x hxU)
  have hstep : ∀ t, u t (Function.update y v j) = 1 := by
    intro t
    have h1 : u (t + 1) y = opw w (u t) y := by
      simp only [u]; rw [Function.iterate_succ_apply']
    rw [hy (t + 1)] at h1
    unfold opw at h1
    rw [passRule_step hN, hy t] at h1
    have hterm : ∀ v' j', (count y j' : ℝ) *
        (w (count y (y v')) * (u t (Function.update y v' j') - 1)) ≤ 0 := by
      intro v' j'
      have a1 := (hw _ (count_self_pos y v') (count_le y (y v'))).1
      have a2 := hu1 t (Function.update y v' j')
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos a1 (by linarith))
    have hzero : ∑ v', ∑ j', (count y j' : ℝ) *
        (w (count y (y v')) * (u t (Function.update y v' j') - 1)) = 0 := by
      have h2 := left_eq_add.1 h1
      rw [div_eq_zero_iff] at h2
      rcases h2 with h | h
      · exact h
      · exact absurd h (by positivity)
    have hz1 := (Finset.sum_eq_zero_iff_of_nonpos fun v' _ =>
      Finset.sum_nonpos fun j' _ => hterm v' j').1 hzero v (Finset.mem_univ v)
    have hz2 := (Finset.sum_eq_zero_iff_of_nonpos fun j' _ => hterm v j').1 hz1 j
      (Finset.mem_univ j)
    have hcj : (count y j : ℝ) ≠ 0 := by have := hyl j; positivity
    simp only [mul_eq_zero, hcj, hwp.ne', false_or] at hz2
    linarith
  have h3 := hmin _ hstep
  rw [count_update, ← hvi, rest_self, hvi] at h3
  have := hyl i₀
  simp only [hj, ite_false, add_zero] at h3
  omega

/-- On balanced populations every permanent response rejects samples with no match. -/
lemma permanent_zero (hS : 2 ≤ S) {m : ℕ} (hm : k < m) (x : Population (S * m) S)
    (hx : ∀ i, count x i = m) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1)
    (hs : permanent (veto q) x) : q 0 = 0 := by
  by_contra h0
  have hq0 : 0 < q 0 := lt_of_le_of_ne (hq 0).1 (Ne.symm h0)
  have h2m : 2 * m ≤ S * m := Nat.mul_le_mul_right m hS
  have hkN : k < S * m := by omega
  refine not_permanent hS (by omega) (fun a => acceptance (S * m) a q)
    (fun n h1 h2 => ⟨acceptance_nonneg q hq _ n, acceptance_le_one hkN q hq h1 h2⟩) x
    ⟨0, by omega⟩ (fun a h1 h2 => ?_) hs
  rw [hx] at h2
  refine lt_of_lt_of_le ?_ (acceptance_ge_zero q hq (S * m) a)
  refine mul_pos hq0 (div_pos ?_ ?_)
  · exact_mod_cast Nat.choose_pos (by omega)
  · exact_mod_cast Nat.choose_pos (by omega)

/-! ### Elementary bounds for ratios of binomial coefficients -/

lemma ratio_desc (B M k : ℕ) : (B.choose k : ℝ) / (M.choose k : ℝ) =
    (B.descFactorial k : ℝ) / (M.descFactorial k : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

lemma ratio_lower {B M k : ℕ} (hk : k ≤ M) (hB : k ≤ B + 1) {c : ℝ} (hc : 0 ≤ c)
    (h : c * M ≤ (B : ℝ) + 1 - k) : c ^ k ≤ (B.choose k : ℝ) / (M.choose k : ℝ) := by
  rw [ratio_desc]
  have h1 : 0 < M.descFactorial k := Nat.descFactorial_pos.2 hk
  rw [le_div_iff₀ (by exact_mod_cast h1)]
  have h2 : (M.descFactorial k : ℝ) ≤ (M : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow M k
  have h3 : ((B + 1 - k : ℕ) : ℝ) ^ k ≤ (B.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial B k
  rw [Nat.cast_sub hB] at h3
  push_cast at h3
  calc c ^ k * (M.descFactorial k : ℝ) ≤ c ^ k * (M : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (c * M) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((B : ℝ) + 1 - k) ^ k := pow_le_pow_left₀ (by positivity) h k
    _ ≤ _ := h3

lemma ratio_upper {B M k : ℕ} (hk : k ≤ M) :
    (B.choose k : ℝ) / (M.choose k : ℝ) ≤ ((B : ℝ) / ((M : ℝ) + 1 - k)) ^ k := by
  rw [ratio_desc, div_pow]
  have h3 : ((M + 1 - k : ℕ) : ℝ) ^ k ≤ (M.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial M k
  rw [Nat.cast_sub (by omega)] at h3
  push_cast at h3
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
  exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.descFactorial_le_pow B k)
    (pow_pos (by linarith) k) h3

/-! ### Monotone responses: increments of the acceptance probability -/

lemma num_step (k : ℕ) (q : ℕ → ℝ) (A B : ℕ) :
    num (A + 1 + B) (k + 1) q (A + 1) - num (A + 1 + B) (k + 1) q A =
      ∑ l ∈ Finset.range (k + 1), (q (l + 1) - q l) *
        ((A.choose l : ℝ) * (B.choose (k - l) : ℝ)) := by
  have e1 : num (A + 1 + B) (k + 1) q (A + 1) =
      ∑ l ∈ Finset.range (k + 1 + 1), q l * ((A.choose l : ℝ) * (B.choose (k + 1 - l) : ℝ)) +
      ∑ l ∈ Finset.range (k + 1), q (l + 1) * ((A.choose l : ℝ) * (B.choose (k - l) : ℝ)) := by
    unfold num
    rw [Finset.sum_range_succ', Finset.sum_range_succ'
      (fun l => q l * ((A.choose l : ℝ) * (B.choose (k + 1 - l) : ℝ))),
      add_right_comm (Finset.sum _ _),
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [show A + 1 + B - (A + 1) = B by omega, Nat.add_sub_add_right, Nat.choose_succ_succ]
      push_cast; ring
    · rw [show A + 1 + B - (A + 1) = B by omega]; simp
  have e2 : num (A + 1 + B) (k + 1) q A =
      ∑ l ∈ Finset.range (k + 1 + 1), q l * ((A.choose l : ℝ) * (B.choose (k + 1 - l) : ℝ)) +
      ∑ l ∈ Finset.range (k + 1), q l * ((A.choose l : ℝ) * (B.choose (k - l) : ℝ)) := by
    unfold num
    rw [Finset.sum_range_succ, Finset.sum_range_succ
      (fun l => q l * ((A.choose l : ℝ) * (B.choose (k + 1 - l) : ℝ))),
      add_right_comm (Finset.sum _ _),
      ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < k + 1 := Finset.mem_range.1 hl
      rw [show A + 1 + B - A = B + 1 by omega, show k + 1 - l = (k - l) + 1 by omega,
        Nat.choose_succ_succ]
      push_cast; ring
    · simp
  rw [e1, e2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma sum_choose_range (l : ℕ) : ∀ n, ∑ i ∈ Finset.range n, (i.choose l : ℝ) =
    (n.choose (l + 1) : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring

lemma conv_choose (l r : ℕ) : ∀ n, ∑ i ∈ Finset.range n,
    ((i.choose l : ℝ) * ((n - 1 - i).choose r : ℝ)) = (n.choose (l + r + 1) : ℝ) := by
  induction r with
  | zero => intro n; simpa using sum_choose_range l n
  | succ r ih =>
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ]
      have h1 : ∀ i ∈ Finset.range n, ((i.choose l : ℝ) * ((n + 1 - 1 - i).choose (r + 1) : ℝ)) =
          (i.choose l : ℝ) * ((n - 1 - i).choose r : ℝ) +
          (i.choose l : ℝ) * ((n - 1 - i).choose (r + 1) : ℝ) := by
        intro i hi
        have : i < n := Finset.mem_range.1 hi
        rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, Nat.choose_succ_succ]
        push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih, ihn]
      rw [show l + (r + 1) + 1 = (l + r + 1) + 1 by ring, Nat.choose_succ_succ]
      simp

lemma num_zero (M k : ℕ) (q : ℕ → ℝ) (h0 : q 0 = 0) : num M k q 0 = 0 := by
  unfold num
  refine Finset.sum_eq_zero fun l _ => ?_
  cases l with
  | zero => simp [h0]
  | succ l => simp

lemma num_gap (k : ℕ) (q : ℕ → ℝ) (h0 : q 0 = 0) (hm : ∀ l ≤ k, q l ≤ q (l + 1)) {M a d : ℕ}
    (h : a + d ≤ M) :
    q (k + 1) * (d.choose (k + 1) : ℝ) ≤ num M (k + 1) q (a + d) - num M (k + 1) q a := by
  have e1 := Finset.sum_range_sub (fun i => num M (k + 1) q (a + i)) d
  simp only [add_zero] at e1
  rw [← e1]
  have e2 : ∑ l ∈ Finset.range (k + 1), (q (l + 1) - q l) = q (k + 1) := by
    rw [Finset.sum_range_sub, h0, sub_zero]
  have e3 : q (k + 1) * (d.choose (k + 1) : ℝ) = ∑ i ∈ Finset.range d,
      ∑ l ∈ Finset.range (k + 1), (q (l + 1) - q l) *
        ((i.choose l : ℝ) * ((d - 1 - i).choose (k - l) : ℝ)) := by
    rw [Finset.sum_comm, ← e2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    have : l < k + 1 := Finset.mem_range.1 hl
    rw [← Finset.mul_sum, conv_choose, show l + (k - l) + 1 = k + 1 by omega]
  rw [e3]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i < d := Finset.mem_range.1 hi
  obtain ⟨B, hB⟩ : ∃ B, M = a + i + 1 + B := ⟨M - (a + i + 1), by omega⟩
  rw [← add_assoc, hB, num_step]
  refine Finset.sum_le_sum fun l hl => ?_
  have hl' : l < k + 1 := Finset.mem_range.1 hl
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hm l (by omega)))
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast Nat.choose_le_choose l (by omega)
  · exact_mod_cast Nat.choose_le_choose (k - l) (by omega)

lemma num_top (k : ℕ) (q : ℕ → ℝ) (h0 : q 0 = 0) (hm : ∀ l ≤ k, q l ≤ q (l + 1)) {M d : ℕ}
    (h : d ≤ M) :
    num M (k + 1) q d ≤ d * (q (k + 1) * ((M - 1).choose k : ℝ)) := by
  have e1 := Finset.sum_range_sub (fun i => num M (k + 1) q i) d
  rw [num_zero M (k + 1) q h0, sub_zero] at e1
  rw [← e1]
  have e2 : ∑ l ∈ Finset.range (k + 1), (q (l + 1) - q l) = q (k + 1) := by
    rw [Finset.sum_range_sub, h0, sub_zero]
  calc _ ≤ ∑ i ∈ Finset.range d, q (k + 1) * ((M - 1).choose k : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < d := Finset.mem_range.1 hi
        obtain ⟨B, hB⟩ : ∃ B, M = i + 1 + B := ⟨M - (i + 1), by omega⟩
        rw [hB, num_step, ← e2, Finset.sum_mul]
        refine Finset.sum_le_sum fun l hl => ?_
        have hl' : l < k + 1 := Finset.mem_range.1 hl
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hm l (by omega)))
        rw [show i + 1 + B - 1 = i + B by omega, ← vander i B k]
        exact Finset.single_le_sum (f := fun l => (i.choose l : ℝ) * (B.choose (k - l) : ℝ))
          (fun _ _ => by positivity) hl
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

section mono
variable (q : Response (k + 1)) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (h0 : q 0 = 0) (hm : Monotone q)
include h0 hm

lemma ext_facts : ext q 0 = 0 ∧ (∀ l ≤ k, ext q l ≤ ext q (l + 1)) ∧
    ext q (k + 1) = q (Fin.last (k + 1)) := by
  refine ⟨?_, fun l hl => ?_, ext_val q (Fin.last (k + 1))⟩
  · have := ext_val q 0
    rw [← h0]; exact this
  · have h1 := ext_val q ⟨l, by omega⟩
    have h2 := ext_val q ⟨l + 1, by omega⟩
    simp only at h1 h2
    rw [h1, h2]
    exact hm (Fin.mk_le_mk.2 (by omega))

lemma acc_gap (hk : k + 1 < N) {a b : ℕ} (h1 : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    q (Fin.last (k + 1)) * (((b - a).choose (k + 1) : ℝ) / ((N - 1).choose (k + 1) : ℝ)) ≤
      acceptance N b q - acceptance N a q := by
  obtain ⟨e0, em, et⟩ := ext_facts q h0 hm
  rw [acceptance_eq q h1, acceptance_eq q (h1.trans hab), ← sub_div, ← mul_div_assoc, ← et]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have := num_gap k (ext q) e0 em (M := N - 1) (a := a - 1) (d := b - a) (by omega)
  rwa [show a - 1 + (b - a) = b - 1 by omega] at this

lemma acc_top (hk : k + 1 < N) {a : ℕ} (h1 : 1 ≤ a) (hb : a ≤ N) :
    acceptance N a q ≤ ((a : ℝ) - 1) *
      (q (Fin.last (k + 1)) * (((k : ℝ) + 1) / ((N : ℝ) - 1))) := by
  obtain ⟨e0, em, et⟩ := ext_facts q h0 hm
  rw [acceptance_eq q h1, ← et]
  have h2 := num_top k (ext q) e0 em (M := N - 1) (d := a - 1) (by omega)
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 + 1 := ⟨N - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 ⊢
  have hC : (0 : ℝ) < ((M + 1).choose (k + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have h3 : ((M : ℝ) + 1) * (M.choose k : ℝ) = ((M + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M k
  rw [Nat.cast_sub h1] at h2
  push_cast at h2 ⊢
  rw [div_le_iff₀ hC]
  refine h2.trans (le_of_eq ?_)
  have hM : (M : ℝ) + 1 + 1 - 1 ≠ 0 := by rw [add_sub_cancel_right]; positivity
  have h4 : (M.choose k : ℝ) = ((k : ℝ) + 1) / ((M : ℝ) + 1 + 1 - 1) *
      ((M + 1).choose (k + 1) : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hM]; linarith
  rw [h4]; ring

end mono

/-- Distance of two counts as a natural number. -/
def gp (a b : ℕ) : ℕ := (a - b) + (b - a)

lemma gp_cast (a b : ℕ) : (gp a b : ℝ) = |(a : ℝ) - b| := by
  unfold gp
  rcases le_total a b with h | h
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

/-- Measure of imbalance controlled by the drift. -/
def Gam (k : ℕ) (y : Population N S) : ℝ :=
  (∑ a, ∑ j, |(count y a : ℝ) - count y j| / N *
    (((gp (count y a) (count y j)).choose k : ℝ) / ((N - 1).choose k : ℝ))) / 2

def fN (N n : ℕ) : ℝ := ∑ a ∈ Finset.range n, -((N : ℝ) / a)

lemma mono_drift (hk : k + 1 < N) (q : Response (k + 1)) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1)
    (h0 : q 0 = 0) (hm : Monotone q) (h : History N S) (y : Population N S) (hy : live y) :
    step (veto q) (fun _ y => ∑ i, fN N (count y i)) h y - ∑ i, fN N (count y i) ≤
      q (Fin.last (k + 1)) * (S * (((k : ℝ) + 1) / ((N : ℝ) - 1))) -
        q (Fin.last (k + 1)) * Gam (k + 1) y := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    linarith
  set top := q (Fin.last (k + 1)) with htop
  have ht0 : 0 ≤ top := (hq _).1
  set w : ℕ → ℝ := fun a => acceptance N a q with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => acceptance_nonneg q hq N n
  set c := top * (((k : ℝ) + 1) / ((N : ℝ) - 1)) with hc
  have hc0 : 0 ≤ c := mul_nonneg ht0 (div_nonneg (by positivity) hN1.le)
  rw [veto_eq, passRule_drift hN0 w (fN N) (fun n => -((N : ℝ) / n))
    (fun n => Finset.sum_range_succ _ _) h y, Finset.sum_div]
  have term : ∀ a j, (if j = a then 0 else (count y a : ℝ) * count y j * w (count y a) *
      (-((N : ℝ) / (count y j : ℕ)) - -((N : ℝ) / ((count y a - 1 : ℕ) : ℝ)))) / (N : ℝ)^2 ≤
      w (count y a) * ((count y j : ℝ) - count y a) / N + c * ((count y j : ℝ) / N) := by
    intro a j
    have hr : 0 ≤ c * ((count y j : ℝ) / N) := mul_nonneg hc0 (by positivity)
    by_cases hj : j = a
    · subst hj; simpa using hr
    · simp only [hj, ite_false]
      have hj0 : (0 : ℝ) < count y j := by exact_mod_cast hy j
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (hy a).ne'
      rcases Nat.eq_zero_or_pos n with h1 | h1
      · have : w (count y a) = 0 := by
          rw [hn, h1]; exact acceptance_one q h0 N
        rw [this]; simpa using hr
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
        have ht := acc_top q h0 hm hk (hy a) (count_le y a)
        change w (count y a) ≤ ((count y a : ℝ) - 1) * c at ht
        rw [hn] at ht ⊢
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at ht ⊢
        push_cast at ht ⊢
        rw [add_sub_cancel_right] at ht
        have e : ((n : ℝ) + 1) * count y j * w (n + 1) * (-((N : ℝ) / count y j) - -((N : ℝ) / n))
            / (N : ℝ)^2 = w (n + 1) * ((count y j : ℝ) - (n + 1)) / N +
              (w (n + 1) / n) * ((count y j : ℝ) / N) := by
          field_simp; ring
        rw [e]
        have : w (n + 1) / n ≤ c := by rw [div_le_iff₀ hn0]; linarith
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ (count y j : ℝ) / N by positivity)
        linarith
  have hsum : ∑ a, (∑ j, if j = a then 0 else (count y a : ℝ) * count y j * w (count y a) *
      (-((N : ℝ) / (count y j : ℕ)) - -((N : ℝ) / ((count y a - 1 : ℕ) : ℝ)))) / (N : ℝ)^2 ≤
      ∑ a, ∑ j, (w (count y a) * ((count y j : ℝ) - count y a) / N +
        c * ((count y j : ℝ) / N)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => term a j
  refine hsum.trans ?_
  simp_rw [Finset.sum_add_distrib]
  have e2 : ∑ _a : Fin S, ∑ j, c * ((count y j : ℝ) / N) = top * (S * (((k : ℝ) + 1) /
      ((N : ℝ) - 1))) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_count, div_self hN'.ne']
    simp [hc]; ring
  rw [e2]
  set X := ∑ a, ∑ j, w (count y a) * ((count y j : ℝ) - count y a) / N with hX
  have e3 : X = ∑ a, ∑ j, w (count y j) * ((count y a : ℝ) - count y j) / N := by
    rw [hX, Finset.sum_comm]
  have e4 : X + X ≤ -(top * (∑ a, ∑ j, |(count y a : ℝ) - count y j| / N *
      (((gp (count y a) (count y j)).choose (k + 1) : ℝ) / ((N - 1).choose (k + 1) : ℝ)))) := by
    nth_rewrite 2 [e3]
    rw [hX, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have pair : ∀ m n : ℕ, 1 ≤ m → m ≤ n → n ≤ N →
        w m * ((n : ℝ) - m) + w n * ((m : ℝ) - n) ≤ -(top * (((n : ℝ) - m) *
          (((n - m).choose (k + 1) : ℝ) / ((N - 1).choose (k + 1) : ℝ)))) := by
      intro m n h1 h2 h3
      have g := acc_gap q h0 hm hk h1 h2 h3
      have h2' : (m : ℝ) ≤ n := by exact_mod_cast h2
      have := mul_le_mul_of_nonneg_right g (sub_nonneg.2 h2')
      simp only [hw]
      linarith
    have goal : ∀ (u v : ℝ), u ≤ -(top * v) → u / N ≤ -(top * (v / N)) := by
      intro u v huv
      have := div_le_div_of_nonneg_right huv hN'.le
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [← add_div]
    have e5 : ∀ r : ℝ, |(count y a : ℝ) - count y j| / N * r =
      (|(count y a : ℝ) - count y j| * r) / N := fun r => by ring
    rw [e5]
    refine goal _ _ ?_
    rcases le_total (count y a) (count y j) with hle | hle
    · have p := pair _ _ (hy a) hle (count_le y j)
      have hle' : (count y a : ℝ) ≤ count y j := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith), gp, Nat.sub_eq_zero_of_le hle, zero_add]
      rw [neg_sub]; exact p
    · have p := pair _ _ (hy j) hle (count_le y a)
      have hle' : (count y j : ℝ) ≤ count y a := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith), gp, Nat.sub_eq_zero_of_le hle, add_zero]
      linarith
  unfold Gam
  linarith

/-! ### Static estimates -/

lemma lip_pow {a b : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 2) (hb : 0 ≤ b) (hb2 : b ≤ 2) (k : ℕ) :
    |a ^ k - b ^ k| ≤ |a - b| * (k * 2 ^ k) := by
  have h1 := abs_pow_sub_pow_le a b k
  rw [abs_of_nonneg ha, abs_of_nonneg hb] at h1
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (abs_nonneg _)
  calc max a b ^ (k - 1) ≤ 2 ^ (k - 1) := pow_le_pow_left₀ (le_max_of_le_left ha) (max_le ha2 hb2) _
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)

lemma zr_approx (hk : 2 * k ≤ N) (hN : 0 < N) {a : ℕ} (ha : a ≤ N) :
    |zr N k a - (1 - (a : ℝ) / N) ^ k| ≤ (k : ℝ) / ((N : ℝ) - k) * (k * 2 ^ k) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk' : (2 : ℝ) * k ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hNk : (0 : ℝ) < (N : ℝ) - k := by
    rcases hk0.eq_or_lt with h | h <;> linarith
  have hkM : k ≤ N - 1 := by omega
  have hB : ((N - a : ℕ) : ℝ) = N - a := Nat.cast_sub ha
  have ha' : (a : ℝ) ≤ N := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ a := by positivity
  set b := 1 - (a : ℝ) / N with hb
  have hbN : b * N = N - a := by rw [hb]; field_simp
  have hb0 : 0 ≤ b := by
    rw [hb, sub_nonneg, div_le_one hN']; exact ha'
  have hb1 : b ≤ 1 := by rw [hb]; have : 0 ≤ (a : ℝ) / N := by positivity
                         linarith
  have hη : (k : ℝ) / (N - k) ≤ 1 := by rw [div_le_one hNk]; linarith
  have hη0 : 0 ≤ (k : ℝ) / (N - k) := div_nonneg hk0 hNk.le
  have hP : 0 ≤ (k : ℝ) * 2 ^ k := by positivity
  rw [abs_le]
  constructor
  · -- lower estimate
    by_cases hcase : k ≤ N - a
    · have hcase' : (k : ℝ) ≤ N - a := by rw [← hB]; exact_mod_cast hcase
      have hc0 : 0 ≤ b - k / N := by
        rw [sub_nonneg, div_le_iff₀ hN', hbN]; exact hcase'
      have hkN0 : 0 ≤ (k : ℝ) / N := by positivity
      have hcM : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h1 : (b - k / N) ^ k ≤ zr N k a := by
        refine ratio_lower hkM (by omega) hc0 ?_
        rw [hcM, hB]
        have : (b - k / N) * N = N - a - k := by rw [sub_mul, hbN]; field_simp
        nlinarith
      have h2 := lip_pow hb0 (by linarith) hc0 (by linarith) k
      rw [show b - (b - (k : ℝ) / N) = k / N by ring, abs_of_nonneg hkN0] at h2
      have h3 := (abs_le.1 h2).2
      have h4 : (k : ℝ) / N ≤ k / (N - k) := div_le_div_of_nonneg_left hk0 hNk (by linarith)
      have h5 := mul_le_mul_of_nonneg_right h4 hP
      linarith
    · have hcase' : ((N - a : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : N - a ≤ k)
      have hkpos : k ≠ 0 := by omega
      have h2 := lip_pow hb0 (by linarith) (le_refl 0) (by norm_num) k
      rw [zero_pow hkpos, sub_zero, sub_zero, abs_of_nonneg hb0] at h2
      have h3 := (abs_le.1 h2).2
      have h4 : b ≤ k / (N - k) := by
        have : b ≤ (k : ℝ) / N := by rw [le_div_iff₀ hN', hbN, ← hB]; exact hcase'
        exact this.trans (div_le_div_of_nonneg_left hk0 hNk (by linarith))
      have h5 := mul_le_mul_of_nonneg_right h4 hP
      have h6 := zr_nonneg N k a
      linarith
  · -- upper estimate
    have h1 : zr N k a ≤ (((N - a : ℕ) : ℝ) / (((N - 1 : ℕ) : ℝ) + 1 - k)) ^ k := ratio_upper hkM
    have hcM : ((N - 1 : ℕ) : ℝ) + 1 = N := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcM, hB, ← hbN] at h1
    have e : b * N / ((N : ℝ) - k) = b + b * (k / (N - k)) := by field_simp; ring
    rw [e] at h1
    have h0 : 0 ≤ b * ((k : ℝ) / (N - k)) := mul_nonneg hb0 hη0
    have h01 : b * ((k : ℝ) / (N - k)) ≤ k / (N - k) := mul_le_of_le_one_left hη0 hb1
    have h2 := lip_pow (add_nonneg hb0 h0) (by linarith) hb0 (by linarith) k
    rw [add_sub_cancel_left, abs_of_nonneg h0] at h2
    have h3 := (abs_le.1 h2).2
    have h5 := mul_le_mul_of_nonneg_right h01 hP
    linarith

/-- Price of the rule that accepts exactly when there is a match. -/
def g0 (k : ℕ) (y : Population N S) : ℝ :=
  (∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * zr N k (count y a)) / (N : ℝ)^2

def G1 (y : Population N S) : ℝ := ∑ a, ∑ j, |(count y a : ℝ) - count y j| / N

lemma g0_static (hS : 0 < S) (hk : 2 * k ≤ N) (hN : 0 < N) (y : Population N S) :
    |g0 k y - (1 - 1 / (S : ℝ)) ^ (k + 1)| ≤ (k : ℝ) / ((N : ℝ) - k) * (k * 2 ^ k) +
      G1 y * (((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  set p := 1 - 1 / (S : ℝ) with hp
  have hiS : 1 / (S : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hS'
  have hiS0 : 0 ≤ 1 / (S : ℝ) := by positivity
  set B := (k : ℝ) / ((N : ℝ) - k) * (k * 2 ^ k) + G1 y * (((k + 1 : ℕ) : ℝ) * 2 ^ (k + 1))
  have hz : ∑ a, (count y a : ℝ) / N = 1 := by
    rw [← Finset.sum_div, sum_count, div_self hN'.ne']
  have e : g0 k y - p ^ (k + 1) = ∑ a, (count y a : ℝ) / N *
      ((1 - (count y a : ℝ) / N) * zr N k (count y a) - p ^ (k + 1)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, one_mul]
    congr 1
    unfold g0
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by field_simp
  have hterm : ∀ a, |(1 - (count y a : ℝ) / N) * zr N k (count y a) - p ^ (k + 1)| ≤ B := by
    intro a
    have hle : (count y a : ℝ) ≤ N := by exact_mod_cast count_le y a
    set z := (count y a : ℝ) / N with hzdef
    have hz0 : 0 ≤ z := by positivity
    have hz1 : z ≤ 1 := by rw [hzdef, div_le_one hN']; exact hle
    have h1 := zr_approx hk hN (count_le y a)
    rw [← hzdef] at h1
    have h2 := lip_pow (a := 1 - z) (b := p) (by linarith) (by linarith) (by linarith)
      (by linarith) (k + 1)
    have h3 : |1 - z - p| ≤ G1 y := by
      have a1 : 1 - z - p = -(1 / S * ∑ j, ((count y a : ℝ) - count y j) / N) := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_count]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hp, hzdef]
        field_simp
        ring
      rw [a1, abs_neg, abs_mul, abs_of_nonneg hiS0]
      have a2 : |∑ j, ((count y a : ℝ) - count y j) / N| ≤
          ∑ j, |(count y a : ℝ) - count y j| / N := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => by rw [abs_div, Nat.abs_cast]
      have a3 : ∑ j, |(count y a : ℝ) - count y j| / N ≤ G1 y :=
        Finset.single_le_sum (f := fun a => ∑ j, |(count y a : ℝ) - count y j| / N)
          (fun a _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ a)
      calc _ ≤ 1 * |∑ j, ((count y a : ℝ) - count y j) / N| :=
            mul_le_mul_of_nonneg_right hiS (abs_nonneg _)
        _ ≤ _ := by linarith
    have h4 : (1 - z) * zr N k (count y a) - p ^ (k + 1) =
        (1 - z) * (zr N k (count y a) - (1 - z) ^ k) + ((1 - z) ^ (k + 1) - p ^ (k + 1)) := by
      ring
    rw [h4]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - z)]
      calc _ ≤ 1 * |zr N k (count y a) - (1 - z) ^ k| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    · exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ a, (count y a : ℝ) / N * B := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (count y a : ℝ) / N)]
        exact mul_le_mul_of_nonneg_left (hterm a) (by positivity)
    _ = B := by rw [← Finset.sum_mul, hz, one_mul]

lemma G1_le {η : ℝ} (hη : 0 < η) (hkN : k < N) (hk : 2 * (k : ℝ) ≤ η * N) (y : Population N S) :
    G1 y ≤ (S : ℝ)^2 * η + 2 * (2 / η) ^ k * Gam k y := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm : ∀ a j, |(count y a : ℝ) - count y j| / N ≤ η + (2 / η) ^ k *
      (|(count y a : ℝ) - count y j| / N *
        (((gp (count y a) (count y j)).choose k : ℝ) / ((N - 1).choose k : ℝ))) := by
    intro a j
    rw [← gp_cast]
    set g := gp (count y a) (count y j)
    set d := (g : ℝ) / N with hd
    have hd0 : 0 ≤ d := by positivity
    have hr0 : 0 ≤ (g.choose k : ℝ) / ((N - 1).choose k : ℝ) := by positivity
    by_cases h : d ≤ η
    · have : 0 ≤ (2 / η) ^ k * (d * ((g.choose k : ℝ) / ((N - 1).choose k : ℝ))) := by positivity
      linarith
    · push Not at h
      have hg : η * N < g := by rwa [hd, lt_div_iff₀ hN'] at h
      have hcM : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hkg : k ≤ g + 1 := by
        have : (k : ℝ) ≤ g := by linarith
        have : k ≤ g := by exact_mod_cast this
        omega
      have h1 : (η / 2) ^ k ≤ (g.choose k : ℝ) / ((N - 1).choose k : ℝ) := by
        refine ratio_lower (by omega) hkg (by positivity) ?_
        rw [hcM]; nlinarith
      have h2 : (2 / η) ^ k * (η / 2) ^ k = 1 := by
        rw [← mul_pow]
        have : 2 / η * (η / 2) = 1 := by field_simp
        rw [this, one_pow]
      have h3 : d ≤ (2 / η) ^ k * (d * ((g.choose k : ℝ) / ((N - 1).choose k : ℝ))) := by
        calc d = (2 / η) ^ k * (d * (η / 2) ^ k) := by
              rw [mul_left_comm, h2, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hd0) (by positivity)
      linarith
  unfold G1 Gam
  calc _ ≤ ∑ a : Fin S, ∑ j : Fin S, (η + (2 / η) ^ k *
      (|(count y a : ℝ) - count y j| / N *
        (((gp (count y a) (count y j)).choose k : ℝ) / ((N - 1).choose k : ℝ)))) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun j _ => hterm a j
    _ = _ := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring

/-! ### The two limits for monotone responses -/

/-- Error term at sample size `K`, population size `N` and tolerance `η`. -/
def errT (S K : ℕ) (η : ℝ) (N : ℝ) : ℝ :=
  (K : ℝ) / (N - K) * (K * 2 ^ K) + (S : ℝ)^2 * η * (((K + 1 : ℕ) : ℝ) * 2 ^ (K + 1)) +
    2 * (2 / η) ^ K * (S * ((K : ℝ) / (N - 1))) * (((K + 1 : ℕ) : ℝ) * 2 ^ (K + 1))

lemma static_drift (hS : 0 < S) (hk : k + 1 < N) (hk2 : 2 * (k + 1) ≤ N) {η : ℝ} (hη : 0 < η)
    (hkη : 2 * ((k + 1 : ℕ) : ℝ) ≤ η * N) (q : Response (k + 1))
    (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (h0 : q 0 = 0) (hm : Monotone q)
    (ht : 0 < q (Fin.last (k + 1))) :
    ∃ c : ℝ, ∀ (h : History N S) (y : Population N S), live y →
      |g0 (k + 1) y - (1 - 1 / (S : ℝ)) ^ (k + 1 + 1)| ≤ errT S (k + 1) η N -
        c * (step (veto q) (fun _ y => ∑ i, fN N (count y i)) h y - ∑ i, fN N (count y i)) := by
  set A := ((k + 1 + 1 : ℕ) : ℝ) * 2 ^ (k + 1 + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set top := q (Fin.last (k + 1)) with htop
  refine ⟨2 * (2 / η) ^ (k + 1) * A / top, fun h y hy => ?_⟩
  have h1 := g0_static hS hk2 (by omega) y
  have h2 := G1_le hη hk hkη y
  have h3 := mono_drift hk q hq h0 hm h y hy
  rw [← htop] at h3
  set dr := step (veto q) (fun _ y => ∑ i, fN N (count y i)) h y - ∑ i, fN N (count y i)
  have h4 : Gam (k + 1) y ≤ S * (((k : ℝ) + 1) / ((N : ℝ) - 1)) - dr / top := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ ht]
    linarith
  have hP : 0 ≤ 2 * (2 / η) ^ (k + 1) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hP
  have h6 := mul_le_mul_of_nonneg_right (h2.trans (add_le_add le_rfl h5)) hA0
  refine h1.trans ((add_le_add le_rfl h6).trans (le_of_eq ?_))
  unfold errT
  push_cast
  rw [hA]
  push_cast
  ring

lemma veto_price (hN : 0 < N) (hk : k < N) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1)
    (h : History N S) (y : Population N S) :
    price (veto q) h y = (∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) *
      (1 - acceptance N (count y a) q)) / (N : ℝ)^2 := by
  rw [veto_eq]
  exact passRule_price hN _ (fun n h1 h2 => acceptance_le_one hk q hq h1 h2) h y

lemma g0_le_price (hN : 0 < N) (hk : k < N) (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1)
    (h0 : q 0 = 0) (h : History N S) (y : Population N S) (hy : live y) :
    g0 k y ≤ price (veto q) h y := by
  rw [veto_price hN hk q hq]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => ?_) (by positivity)
  have h1 := acceptance_add_zr hk q hq h0 (hy a) (count_le y a)
  have h2 : (count y a : ℝ) ≤ N := by exact_mod_cast count_le y a
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (by linarith))

lemma passPositive_mem (l : Fin (k + 1)) : 0 ≤ passPositive k l ∧ passPositive k l ≤ 1 := by
  unfold passPositive; split_ifs <;> norm_num

lemma passPositive_mono : Monotone (passPositive k) := by
  intro a b hab
  have : a.val ≤ b.val := hab
  unfold passPositive
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

lemma g0_eq_price (hN : 0 < N) (hk : k < N) (h : History N S) (y : Population N S)
    (hy : live y) : price (veto (passPositive k)) h y = g0 k y := by
  rw [veto_price hN hk _ passPositive_mem]
  unfold g0
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := passPositive_add_zr hk (hy a) (count_le y a)
  rw [← h1]; ring

/-- A rule that never changes the population pays the price of the starting state. -/
lemma frozen_cost (hN : 0 < N) (x : Population N S) :
    (∑ a, (count x a : ℝ) * ((N : ℝ) - count x a)) / (N : ℝ)^2 ≤
      cost (passRule (fun _ => 0) : Rule N S) x := by
  have hv : valid (passRule (fun _ => 0) : Rule N S) :=
    passRule_valid _ fun n _ _ => ⟨le_rfl, zero_le_one⟩
  refine le_trans (le_liminf_of _ hv hN x (u := fun _ => _) tendsto_const_nhds fun T hT => ?_)
    (liminf_le_cost _ hv hN x)
  have hT' : (T : ℝ) ≠ 0 := by positivity
  have h1 : ∀ t, expect (passRule (fun _ => 0) : Rule N S) x t (price (passRule (fun _ => 0))) =
      (∑ a, (count x a : ℝ) * ((N : ℝ) - count x a)) / (N : ℝ)^2 := by
    intro t
    rw [expect_congr_on _ (fun y => y = x) ?_ x rfl t
      (g := fun _ _ => (∑ a, (count x a : ℝ) * ((N : ℝ) - count x a)) / (N : ℝ)^2),
      expect_const _ hv hN]
    · rintro h y rfl
      rw [passRule_price hN _ (fun _ _ _ => zero_le_one)]
      simp
    · rintro h y rfl v p i hne
      have : i = y v := by
        by_contra hi
        apply hne
        unfold passRule
        split_ifs <;> simp_all
      rw [this, Function.update_eq_self]
  unfold average
  simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hT']

lemma errT_tendsto (hS : 0 < S) (K : ℕ) (η : ℝ) :
    Tendsto (fun m : ℕ => errT S K η ((S * m : ℕ) : ℝ)) atTop
      (𝓝 ((S : ℝ)^2 * η * (((K + 1 : ℕ) : ℝ) * 2 ^ (K + 1)))) := by
  have h1 : Tendsto (fun m : ℕ => ((S * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' hS)
  have h2 : ∀ c : ℝ, Tendsto (fun m : ℕ => (K : ℝ) / (((S * m : ℕ) : ℝ) - c)) atTop (𝓝 0) :=
    fun c => (tendsto_atTop_add_const_right atTop (-c) h1).const_div_atTop _
  have h3 := ((h2 K).mul_const ((K : ℝ) * 2 ^ K)).add_const
    ((S : ℝ)^2 * η * (((K + 1 : ℕ) : ℝ) * 2 ^ (K + 1)))
  have h4 := (((h2 1).const_mul (S : ℝ)).const_mul (2 * (2 / η) ^ K)).mul_const
    (((K + 1 : ℕ) : ℝ) * 2 ^ (K + 1))
  have h5 := h3.add h4
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h5
  exact h5

lemma sampleOpt_le (hN : 0 < N) (hk : k < N) (allowed : Response k → Prop) (x : Population N S)
    (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (ha : allowed q) (hs : permanent (veto q) x) :
    sampleOpt k allowed x ≤ cost (veto q) x := by
  refine csInf_le ⟨0, ?_⟩ ⟨q, hq, ha, hs, rfl⟩
  rintro c ⟨q', hq', _, _, rfl⟩
  refine cost_nonneg _ ?_ hN x
  rw [veto_eq]
  exact passRule_valid _ fun n h1 h2 =>
    ⟨acceptance_nonneg q' hq' N n, acceptance_le_one hk q' hq' h1 h2⟩

lemma fixed_bounds (hS : 2 ≤ S) {m : ℕ} (hm : k + 1 < m) {η : ℝ} (hη : 0 < η)
    (hkη : 2 * ((k + 1 : ℕ) : ℝ) ≤ η * ((S * m : ℕ) : ℝ))
    (x : Population (S * m) S) (hx : ∀ i, count x i = m) (herr : 0 ≤ errT S (k + 1) η ((S * m : ℕ) : ℝ)) :
    (1 - 1 / (S : ℝ)) ^ (k + 1 + 1) - errT S (k + 1) η ((S * m : ℕ) : ℝ) ≤
      sampleOpt (k + 1) Monotone x ∧
    sampleOpt (k + 1) Monotone x ≤ cost (veto (passPositive (k + 1))) x ∧
    cost (veto (passPositive (k + 1))) x ≤
      (1 - 1 / (S : ℝ)) ^ (k + 1 + 1) + errT S (k + 1) η ((S * m : ℕ) : ℝ) := by
  have h2m : 2 * m ≤ S * m := Nat.mul_le_mul_right m hS
  have hk : k + 1 < S * m := by omega
  have hN0 : 0 < S * m := by omega
  have hSN : S ≤ S * m := Nat.le_mul_of_pos_right S (by omega)
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hxl : live x := fun i => by rw [hx]; omega
  have hpp : passPositive (k + 1) 0 = 0 := by simp [passPositive]
  obtain ⟨hv, hs⟩ := sample_protection hS hSN x hxl hk _ passPositive_mem hpp
  refine ⟨?_, sampleOpt_le hN0 hk _ x _ passPositive_mem passPositive_mono hs, ?_⟩
  · refine le_csInf ⟨_, _, passPositive_mem, passPositive_mono, hs, rfl⟩ ?_
    rintro c ⟨q, hq, hmono, hsq, rfl⟩
    have h0 := permanent_zero hS hm x hx q hq hsq
    rcases (hq (Fin.last (k + 1))).1.eq_or_lt with ht | ht
    · have hz : ∀ l, q l = 0 := fun l =>
        le_antisymm ((hmono (Fin.le_last l)).trans ht.symm.le) (hq l).1
      have e1 : (veto q : Rule (S * m) S) = passRule (fun _ => 0) := by
        rw [veto_eq]; congr 1; funext a; simp [acceptance, hz]
      rw [e1]
      refine le_trans ?_ (frozen_cost hN0 x)
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have e2 : (∑ a, (count x a : ℝ) * (((S * m : ℕ) : ℝ) - count x a)) /
          ((S * m : ℕ) : ℝ)^2 = 1 - 1 / S := by
        simp only [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp
      rw [e2]
      have hp0 : 0 ≤ 1 - 1 / (S : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hp1 : 1 - 1 / (S : ℝ) ≤ 1 := by
        have : 0 ≤ 1 / (S : ℝ) := by positivity
        linarith
      have := pow_le_of_le_one hp0 hp1 (show k + 1 + 1 ≠ 0 by omega)
      linarith
    · obtain ⟨c, hc⟩ := static_drift (S := S) (by omega) hk (by omega) hη hkη q hq h0 hmono ht
      have hv' := (sample_protection hS hSN x hxl hk q hq h0).1
      refine le_cost_of_drift _ hv' hN0 x hsq (fun y => ∑ i, fN (S * m) (count y i)) _ (-c) ?_
      intro h y hy
      have h1 := (abs_le.1 (hc h y hy)).1
      have h2 := g0_le_price hN0 hk q hq h0 h y hy
      linarith
  · obtain ⟨c, hc⟩ := static_drift (S := S) (by omega) hk (by omega) hη hkη _ passPositive_mem
      hpp passPositive_mono (by simp [passPositive])
    refine cost_le_of_drift _ hv hN0 x hs (fun y => ∑ i, fN (S * m) (count y i)) _ (-c) ?_
    intro h y hy
    have h1 := (abs_le.1 (hc h y hy)).2
    rw [g0_eq_price hN0 hk h y hy]
    linarith

/-- Index by copies per species. Only the tail S*m > k matters for these limits. -/
theorem fixed_sample (hS : 2 ≤ S) (hk : 1 ≤ k)
    (x : ∀ m : ℕ, Population (S * m) S) (hx : ∀ m i, count (x m) i = m) :
    Tendsto (fun m => sampleOpt k Monotone (x m)) atTop
      (𝓝 ((1 - 1 / (S : ℝ))^(k + 1))) ∧
    Tendsto (fun m => cost (veto (passPositive k)) (x m)) atTop
      (𝓝 ((1 - 1 / (S : ℝ))^(k + 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have main : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      (1 - 1 / (S : ℝ)) ^ (k + 1 + 1) - ε < sampleOpt (k + 1) Monotone (x m) ∧
      sampleOpt (k + 1) Monotone (x m) ≤ cost (veto (passPositive (k + 1))) (x m) ∧
      cost (veto (passPositive (k + 1))) (x m) < (1 - 1 / (S : ℝ)) ^ (k + 1 + 1) + ε := by
    intro ε hε
    set A := (S : ℝ)^2 * (((k + 1 + 1 : ℕ) : ℝ) * 2 ^ (k + 1 + 1)) with hA
    have hA0 : 0 < A := by positivity
    set η := ε / (2 * A) with hηdef
    have hη : 0 < η := by positivity
    have hlim : (S : ℝ)^2 * η * (((k + 1 + 1 : ℕ) : ℝ) * 2 ^ (k + 1 + 1)) = ε / 2 := by
      calc _ = A * η := by rw [hA]; ring
        _ = ε / 2 := by rw [hηdef]; field_simp
    have h1 := errT_tendsto (S := S) (by omega) (k + 1) η
    rw [hlim] at h1
    have h2 : Tendsto (fun m : ℕ => ((S * m : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by omega : 0 < S))
    filter_upwards [h1.eventually (gt_mem_nhds (show ε / 2 < ε by linarith)),
      h1.eventually (lt_mem_nhds (show 0 < ε / 2 by linarith)), eventually_gt_atTop (k + 1),
      (h2.const_mul_atTop hη).eventually_ge_atTop (2 * ((k + 1 : ℕ) : ℝ))] with m a1 a2 a3 a4
    obtain ⟨b1, b2, b3⟩ := fixed_bounds hS a3 hη a4 (x m) (hx m) a2.le
    exact ⟨by linarith, b2, by linarith⟩
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [main ε hε] with m ⟨a1, a2, a3⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [main ε hε] with m ⟨a1, a2, a3⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-! ### Arbitrary responses: the lower bound -/

lemma zr_lower (hk : k < N) {a : ℕ} (ha : a ≤ N) {c : ℝ} (hc : 0 ≤ c)
    (h : c * N ≤ (N : ℝ) - a - k) : c ^ k ≤ zr N k a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB : ((N - a : ℕ) : ℝ) = N - a := Nat.cast_sub ha
  have hcM : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have h1 : (k : ℝ) ≤ ((N - a : ℕ) : ℝ) := by
    rw [hB]; have := mul_nonneg hc hN'.le; linarith
  have h1' : k ≤ N - a := by exact_mod_cast h1
  refine ratio_lower (by omega) (by omega) hc ?_
  rw [hcM, hB]; nlinarith

lemma count_pair (y : Population N S) {a b : Fin S} (hab : a ≠ b) :
    count y a + count y b ≤ N := by
  have h := sum_count_nat y
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at h
  have := Finset.single_le_sum (f := fun i => count y i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩)
  omega

lemma sum_offdiag (y : Population N S) (a : Fin S) (c : ℝ) :
    ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * c) =
      (count y a : ℝ) * ((N : ℝ) - count y a) * c := by
  have : ∀ j, (if j = a then 0 else (count y a : ℝ) * count y j * c) =
      (count y a : ℝ) * c * count y j - if j = a then (count y a : ℝ) * c * count y j else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_count]
  simp
  ring

/-- Quadratic drift identity. -/
lemma quad_identity (w : ℕ → ℝ) (y : Population N S) (hy : live y) :
    ∑ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j *
      ((1 - w (count y a)) * ((N : ℝ) + count y j - count y a))) =
    ((N : ℝ) - 1) * ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - w (count y a)) -
    ∑ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * w (count y a) *
      (((count y j : ℝ) + 1 / 2) - (((count y a - 1 : ℕ) : ℝ) + 1 / 2))) +
    ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) := by
  have anti : ∑ a, ∑ j, (count y a : ℝ) * count y j * ((count y j : ℝ) - count y a) = 0 := by
    have h1 : ∑ a, ∑ j, (count y a : ℝ) * count y j * ((count y j : ℝ) - count y a) =
        ∑ a, ∑ j, (count y j : ℝ) * count y a * ((count y a : ℝ) - count y j) :=
      Finset.sum_comm
    have h2 : ∑ a, ∑ j, (count y j : ℝ) * count y a * ((count y a : ℝ) - count y j) =
        -∑ a, ∑ j, (count y a : ℝ) * count y j * ((count y j : ℝ) - count y a) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have e1 : ∀ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - w (count y a)) =
      ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * (1 - w (count y a))) :=
    fun a => (sum_offdiag y a _).symm
  have e2 : ∀ a, (count y a : ℝ) * ((N : ℝ) - count y a) =
      ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * 1) := fun a => by
    rw [sum_offdiag y a 1, mul_one]
  refine Eq.trans ?_ (add_zero _)
  refine Eq.trans ?_ (congrArg (HAdd.hAdd _) anti)
  simp_rw [e1, e2]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ((count y a - 1 : ℕ) : ℝ) = count y a - 1 := by
    rw [Nat.cast_sub (hy a)]; simp
  rw [hc]
  split_ifs with h
  · subst h; ring
  · ring

def Leta (S k : ℕ) (η : ℝ) : ℝ :=
  ((S : ℝ) - 1) * ((1 - η) * (1 - 2 * η) ^ k * (2 - 2 * η)) - 2 * η

def c0 (S k : ℕ) (η : ℝ) : ℝ := 1 / (S : ℝ) * η * (η / 2) ^ k

/-- State inequality behind the unrestricted lower bound. -/
lemma quad_state (hS : 2 ≤ S) (hk : k < N) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 4)
    (hkη : 2 * (k : ℝ) ≤ η * N) (w : ℕ → ℝ)
    (hz : ∀ n, 1 ≤ n → n ≤ N → w n + zr N k n ≤ 1) (y : Population N S) (hy : live y) :
    Leta S k η * (N : ℝ)^2 ≤ ((N : ℝ) - 1 + 2 * S / c0 S k η) *
      (∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - w (count y a))) -
      ∑ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j * w (count y a) *
      (((count y j : ℝ) + 1 / 2) - (((count y a - 1 : ℕ) : ℝ) + 1 / 2))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have id := quad_identity w y hy
  set U := ∑ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j *
      ((1 - w (count y a)) * ((N : ℝ) + count y j - count y a)))
  set P := ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - w (count y a)) with hP
  set D := ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) with hD
  have hle : ∀ a, (count y a : ℝ) ≤ N := fun a => by exact_mod_cast count_le y a
  have hge : ∀ a, (1 : ℝ) ≤ count y a := fun a => by exact_mod_cast hy a
  have hv : ∀ a, zr N k (count y a) ≤ 1 - w (count y a) := fun a => by
    have := hz _ (hy a) (count_le y a); linarith
  have hv0 : ∀ a, 0 ≤ 1 - w (count y a) := fun a => (zr_nonneg _ _ _).trans (hv a)
  have hUterm : ∀ a j, 0 ≤ (if j = a then 0 else (count y a : ℝ) * count y j *
      ((1 - w (count y a)) * ((N : ℝ) + count y j - count y a))) := by
    intro a j
    split_ifs
    · exact le_rfl
    · refine mul_nonneg (by positivity) (mul_nonneg (hv0 a) ?_)
      have := hle a; have := hge j; linarith
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun j _ => hUterm a j
  have hPterm : ∀ a, 0 ≤ (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - w (count y a)) :=
    fun a => mul_nonneg (mul_nonneg (by positivity) (by have := hle a; linarith)) (hv0 a)
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun a _ => hPterm a
  have hDsq : D = (N : ℝ)^2 - ∑ a, (count y a : ℝ)^2 := by
    rw [hD]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_count]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun a _ => by ring
  have hc0 : 0 < c0 S k η := by unfold c0; positivity
  have hKpos : 0 < 2 * S / c0 S k η := by positivity
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin S)) (fun a => count y a)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsq : (count y b : ℝ)^2 ≤ ∑ a, (count y a : ℝ)^2 :=
    Finset.single_le_sum (f := fun a => (count y a : ℝ)^2) (fun _ _ => by positivity)
      (Finset.mem_univ b)
  have hpow1 : (1 - 2 * η) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow0 : 0 ≤ (1 - 2 * η) ^ k := pow_nonneg (by linarith) k
  have goal2 : Leta S k η * (N : ℝ)^2 ≤ U - D + 2 * S / c0 S k η * P := by
    by_cases hcase : (count y b : ℝ) ≤ (1 - η) * N
    · -- no dominant label
      have h1 : (N : ℝ) ≤ S * count y b := by
        rw [← sum_count y]
        calc _ ≤ ∑ _a : Fin S, (count y b : ℝ) :=
              Finset.sum_le_sum fun a _ => by exact_mod_cast hb a (Finset.mem_univ a)
          _ = _ := by simp
      have h2 : (η / 2) ^ k ≤ zr N k (count y b) := by
        refine zr_lower hk (count_le y b) (by positivity) ?_
        nlinarith
      have h3 : c0 S k η * (N : ℝ)^2 ≤ P := by
        have a1 : (N : ℝ) / S ≤ count y b := by rw [div_le_iff₀ (by linarith)]; linarith
        have a2 : η * N ≤ (N : ℝ) - count y b := by linarith
        have a3 := h2.trans (hv b)
        calc c0 S k η * (N : ℝ)^2 = (N : ℝ) / S * (η * N) * (η / 2) ^ k := by unfold c0; ring
          _ ≤ (count y b : ℝ) * ((N : ℝ) - count y b) * (1 - w (count y b)) := by
              refine mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3
                (by positivity) (mul_nonneg (by positivity) (by linarith [hle b]))
          _ ≤ P := Finset.single_le_sum (f := fun a => (count y a : ℝ) * ((N : ℝ) - count y a) *
              (1 - w (count y a))) (fun a _ => hPterm a) (Finset.mem_univ b)
      have h4 : 2 * S * (N : ℝ)^2 ≤ 2 * S / c0 S k η * P := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
        have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 * S by positivity)
        linarith
      have h5 : D ≤ (N : ℝ)^2 := by
        rw [hDsq]
        have : 0 ≤ ∑ a, (count y a : ℝ)^2 := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have h6 : Leta S k η ≤ 2 * S - 1 := by
        unfold Leta
        have b1 : (1 - η) * (1 - 2 * η) ^ k * (2 - 2 * η) ≤ 1 * 1 * 2 := by
          refine mul_le_mul (mul_le_mul (by linarith) hpow1 hpow0 zero_le_one) (by linarith)
            (by linarith) (by norm_num)
        have b2 := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ S - 1 by linarith)
        linarith
      have h7 := mul_le_mul_of_nonneg_right h6 (show (0 : ℝ) ≤ (N : ℝ)^2 by positivity)
      linarith
    · -- one dominant label
      push Not at hcase
      have h1 : D ≤ 2 * η * (N : ℝ)^2 := by
        have a1 : ((1 - η) * N)^2 ≤ (count y b : ℝ)^2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) hN'.le) hcase.le 2
        have a2 : 0 ≤ η^2 * (N : ℝ)^2 := by positivity
        rw [hDsq]; nlinarith
      set c := (1 - η) * (1 - 2 * η) ^ k * (2 - 2 * η) * (N : ℝ)^2 with hc
      have h2 : ∀ a, a ≠ b → c ≤ (count y a : ℝ) * count y b *
          ((1 - w (count y a)) * ((N : ℝ) + count y b - count y a)) := by
        intro a hab
        have a0 : (count y a : ℝ) + count y b ≤ N := by exact_mod_cast count_pair y hab
        have a1 : (1 - 2 * η) ^ k ≤ zr N k (count y a) := by
          refine zr_lower hk (count_le y a) (by linarith) ?_
          nlinarith
        have a2 := a1.trans (hv a)
        have a3 : (2 - 2 * η) * N ≤ (N : ℝ) + count y b - count y a := by linarith
        have a4 : 1 * ((1 - η) * N) ≤ (count y a : ℝ) * count y b :=
          mul_le_mul (hge a) hcase.le (mul_nonneg (by linarith) hN'.le) (by positivity)
        calc c = 1 * ((1 - η) * N) * ((1 - 2 * η) ^ k * ((2 - 2 * η) * N)) := by rw [hc]; ring
          _ ≤ _ := by
              refine mul_le_mul a4 (mul_le_mul a2 a3 (mul_nonneg (by linarith) hN'.le) (hv0 a))
                (mul_nonneg hpow0 (mul_nonneg (by linarith) hN'.le)) (by positivity)
      have h3 : ((S : ℝ) - 1) * c ≤ U := by
        calc ((S : ℝ) - 1) * c = ∑ a : Fin S, (if a = b then 0 else c) := by
              rw [sum_off (fun _ => c) b]; simp; ring
          _ ≤ ∑ a, (if b = a then 0 else (count y a : ℝ) * count y b *
              ((1 - w (count y a)) * ((N : ℝ) + count y b - count y a))) := by
              refine Finset.sum_le_sum fun a _ => ?_
              by_cases hab : a = b
              · simp [hab]
              · simp only [hab, Ne.symm hab, ite_false]; exact h2 a hab
          _ ≤ U := Finset.sum_le_sum fun a _ =>
              Finset.single_le_sum (f := fun j => if j = a then 0 else (count y a : ℝ) *
                count y j * ((1 - w (count y a)) * ((N : ℝ) + count y j - count y a)))
                (fun j _ => hUterm a j) (Finset.mem_univ b)
      have h4 : 0 ≤ 2 * S / c0 S k η * P := mul_nonneg hKpos.le hP0
      have h5 : Leta S k η * (N : ℝ)^2 = ((S : ℝ) - 1) * c - 2 * η * (N : ℝ)^2 := by
        unfold Leta; rw [hc]; ring
      linarith
  linarith

def fQ (n : ℕ) : ℝ := (n : ℝ)^2 / 2

lemma unrestricted_lower (hS : 2 ≤ S) (hN : S ≤ N) (hk : k < N) {η : ℝ} (hη : 0 < η)
    (hη2 : η < 1 / 4) (hkη : 2 * (k : ℝ) ≤ η * N) (x : Population N S) (hx : live x)
    (q : Response k) (hq : ∀ l, 0 ≤ q l ∧ q l ≤ 1) (h0 : q 0 = 0) :
    Leta S k η / ((N : ℝ) - 1 + 2 * S / c0 S k η) ≤ cost (veto q) x := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  obtain ⟨hv, hs⟩ := sample_protection hS hN x hx hk q hq h0
  have hc0 : 0 < c0 S k η := by unfold c0; positivity
  have hKpos : 0 < 2 * S / c0 S k η := by positivity
  set B := (N : ℝ) - 1 + 2 * S / c0 S k η with hB
  have hB0 : 0 < B := by linarith
  refine le_cost_of_drift _ hv hN0 x hs (fun y => ∑ i, fQ (count y i)) _ (-(1 / B)) ?_
  intro h y hy
  have key := quad_state hS hk hη hη2 hkη (fun a => acceptance N a q)
    (fun n h1 h2 => acceptance_add_zr hk q hq h0 h1 h2) y hy
  rw [veto_eq, passRule_price hN0 _ (fun n h1 h2 => acceptance_le_one hk q hq h1 h2) h y,
    passRule_drift hN0 _ fQ (fun n => (n : ℝ) + 1 / 2)
      (fun n => by unfold fQ; push_cast; ring) h y]
  rw [← hB] at key
  set P := ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) * (1 - acceptance N (count y a) q)
  set R := ∑ a, ∑ j, (if j = a then 0 else (count y a : ℝ) * count y j *
    acceptance N (count y a) q *
      (((count y j : ℝ) + 1 / 2) - (((count y a - 1 : ℕ) : ℝ) + 1 / 2)))
  have e : P / (N : ℝ)^2 + -(1 / B) * (R / (N : ℝ)^2) = (B * P - R) / (N : ℝ)^2 / B := by
    field_simp; ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hB0.le
  rw [le_div_iff₀ (by positivity)]
  exact key

/-! ### Accepting exactly one match -/

lemma passOne_mem (l : Fin (k + 1)) : 0 ≤ passOne k l ∧ passOne k l ≤ 1 := by
  unfold passOne; split_ifs <;> norm_num

lemma passOne_acc (N a : ℕ) : acceptance N a (passOne (S + 1)) =
    ((a - 1 : ℕ) : ℝ) * ((N - a).choose S : ℝ) / ((N - 1).choose (S + 1) : ℝ) := by
  unfold acceptance
  congr 1
  rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (S + 1 + 1))]
  · simp [passOne]
  · intro l _ hl
    have : l.val ≠ 1 := fun h => hl (Fin.ext h)
    simp [passOne, this]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma passOne_state (hS : 2 ≤ S) (hN : S + 1 < N) : ∃ c lam : ℝ, ∀ (h : History N S)
    (y : Population N S), live y → price (veto (passOne (S + 1))) h y ≤
      ((S : ℝ) - 1) * (2 * N - S) / (N : ℝ)^2 + c * (step (veto (passOne (S + 1)))
        (fun _ y => ∑ i, lam ^ (count y i)) h y - ∑ i, lam ^ (count y i)) := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hSN : (S : ℝ) ≤ N := by exact_mod_cast (show S ≤ N by omega)
  set C := ((N - 1).choose (S + 1) : ℝ) with hC
  have hC1 : 1 ≤ C := by
    rw [hC]; exact_mod_cast Nat.choose_pos (show S + 1 ≤ N - 1 by omega)
  set lam := 1 + ((N : ℝ)^2 + 1) * C with hlam
  have hl2 : 2 ≤ lam := by
    have : 1 * 1 ≤ ((N : ℝ)^2 + 1) * C :=
      mul_le_mul (by have : 0 ≤ (N : ℝ)^2 := by positivity
                     linarith) hC1 zero_le_one (by positivity)
    linarith
  have hl1 : 1 ≤ lam := by linarith
  have hl0 : 0 ≤ lam := by linarith
  refine ⟨(N : ℝ)^2, lam, fun h y hy => ?_⟩
  set w : ℕ → ℝ := fun a => acceptance N a (passOne (S + 1)) with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => acceptance_nonneg _ passOne_mem N n
  have hw1 : ∀ n, 1 ≤ n → n ≤ N → w n ≤ 1 := fun n h1 h2 =>
    acceptance_le_one hN _ passOne_mem h1 h2
  have hp1 : price (veto (passOne (S + 1))) h y ≤ 1 := by
    refine price_le_one _ ?_ h y
    rw [veto_eq]; exact passRule_valid _ fun n h1 h2 => ⟨hw0 n, hw1 n h1 h2⟩
  have hdr : step (veto (passOne (S + 1))) (fun _ y => ∑ i, lam ^ (count y i)) h y -
      ∑ i, lam ^ (count y i) = (∑ a, ∑ j, if j = a then 0 else (count y a : ℝ) * count y j *
        w (count y a) * (lam ^ (count y j) * (lam - 1) - lam ^ (count y a - 1) * (lam - 1))) /
        (N : ℝ)^2 := by
    rw [veto_eq]
    exact passRule_drift hN0 w (fun n => lam ^ n) (fun n => lam ^ n * (lam - 1))
      (fun n => by ring) h y
  rw [hdr, mul_div_cancel₀ _ (by positivity : (N : ℝ)^2 ≠ 0)]
  set T : Fin S → Fin S → ℝ := fun a j => if j = a then 0 else (count y a : ℝ) * count y j *
        w (count y a) * (lam ^ (count y j) * (lam - 1) - lam ^ (count y a - 1) * (lam - 1)) with hT
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin S)) (fun a => count y a)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hb' : ∀ a, count y a ≤ count y b := fun a => hb a (Finset.mem_univ a)
  by_cases hext : ∀ a, a ≠ b → count y a = 1
  · -- absorbing states
    have hsum : (count y b : ℝ) = N - (S - 1) := by
      have h1 := sum_count y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
        Finset.sum_congr rfl (fun a ha => by
          rw [hext a (Finset.ne_of_mem_erase ha), Nat.cast_one] :
          ∀ a ∈ Finset.univ.erase b, (count y a : ℝ) = 1), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega)] at h1
      push_cast at h1; linarith
    have hbN : count y b = N - S + 1 := by
      have : (count y b : ℝ) = ((N - S + 1 : ℕ) : ℝ) := by
        rw [hsum]; push_cast [Nat.cast_sub (show S ≤ N by omega)]; ring
      exact_mod_cast this
    have hw1' : w 1 = 0 := by simp [hw, passOne_acc]
    have hwb : w (count y b) = 0 := by
      rw [hbN]
      simp only [hw, passOne_acc]
      rw [Nat.choose_eq_zero_of_lt (show N - (N - S + 1) < S by omega)]
      simp
    have hT0 : ∑ a, ∑ j, T a j = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun j _ => ?_
      have : w (count y a) = 0 := by
        by_cases ha : a = b
        · rw [ha, hwb]
        · rw [hext a ha, hw1']
      simp [hT, this]
    rw [hT0, add_zero, veto_eq, passRule_price hN0 w hw1 h y]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc _ ≤ ∑ a, (count y a : ℝ) * ((N : ℝ) - count y a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : (count y a : ℝ) ≤ N := by exact_mod_cast count_le y a
          exact mul_le_of_le_one_right (mul_nonneg (by positivity) (by linarith))
            (by linarith [hw0 (count y a)])
      _ = (S - 1) * (2 * N - S) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
            Finset.sum_congr rfl (fun a ha => by
              rw [hext a (Finset.ne_of_mem_erase ha), Nat.cast_one] :
              ∀ a ∈ Finset.univ.erase b, (count y a : ℝ) * ((N : ℝ) - count y a) =
                1 * ((N : ℝ) - 1)), Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_sub (by omega), hsum]
          push_cast; ring
  · -- strictly positive drift elsewhere
    push Not at hext
    obtain ⟨i, hib, hi1⟩ := hext
    have hi2 : 2 ≤ count y i := by have := hy i; omega
    have hiN : count y i ≤ N - S := by
      have h1 : ∑ j : Fin S, (1 + ((if j = i then count y i - 1 else 0) +
          if j = b then 1 else 0)) ≤ ∑ j, count y j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp only [ite_true, hib, ite_false]; omega
        · by_cases hjb : j = b
          · subst hjb; simp only [ite_true, hji, ite_false]; have := hb' i; omega
          · simp only [hji, hjb, ite_false]; exact hy j
      rw [sum_count_nat, Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      simp at h1
      omega
    set R := lam ^ (count y b - 1) * (lam - 1) with hR
    have hR1 : 1 ≤ R := by
      have : 1 * 1 ≤ lam ^ (count y b - 1) * (lam - 1) :=
        mul_le_mul (one_le_pow₀ hl1) (by linarith) zero_le_one (by positivity)
      linarith
    have hpowR : ∀ a, lam ^ (count y a - 1) * (lam - 1) ≤ R := fun a =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl1 (by have := hb' a; omega)) (by linarith)
    have hgen : ∀ a j, 0 ≤ T a j + (count y a : ℝ) * count y j * R := by
      intro a j
      simp only [hT]
      split_ifs
      · positivity
      · have a1 := hw0 (count y a)
        have a2 := hw1 _ (hy a) (count_le y a)
        have a3 := hpowR a
        have a4 : 0 ≤ lam ^ (count y j) * (lam - 1) := mul_nonneg (by positivity) (by linarith)
        have a5 : 0 ≤ lam ^ (count y a - 1) * (lam - 1) := mul_nonneg (by positivity) (by linarith)
        have a6 : -R ≤ w (count y a) * (lam ^ (count y j) * (lam - 1) -
            lam ^ (count y a - 1) * (lam - 1)) := by
          have b1 : w (count y a) * (lam ^ (count y a - 1) * (lam - 1)) ≤ 1 * R :=
            mul_le_mul a2 a3 a5 zero_le_one
          have b2 := mul_nonneg a1 a4
          rw [mul_sub]; linarith
        have a7 := mul_le_mul_of_nonneg_left a6
          (show (0 : ℝ) ≤ (count y a : ℝ) * count y j by positivity)
        rw [mul_assoc]
        linarith
    have hwi : 1 / C ≤ w (count y i) := by
      simp only [hw, passOne_acc]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have a1 : 1 ≤ (count y i - 1) * (N - count y i).choose S :=
        Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
      exact_mod_cast a1
    have hspec : ((N : ℝ)^2 + 1) * R ≤ T i b + (count y i : ℝ) * count y b * R := by
      have hbi : b ≠ i := Ne.symm hib
      simp only [hT, hbi, ite_false]
      have a1 : lam * R ≤ lam ^ (count y b) * (lam - 1) := by
        have : lam ^ (count y b) = lam * lam ^ (count y b - 1) := by
          rw [← pow_succ']; congr 1; have := hy b; omega
        rw [this, hR]; linarith
      have a2 := hpowR i
      have a3 : (lam - 1) * R ≤ lam ^ (count y b) * (lam - 1) -
          lam ^ (count y i - 1) * (lam - 1) := by linarith
      have a4 : 0 ≤ (lam - 1) * R := mul_nonneg (by linarith) (by linarith)
      have a5 : (1 : ℝ) ≤ (count y i : ℝ) * count y b := by
        exact_mod_cast Nat.mul_pos (hy i) (hy b)
      have a6 : 1 / C * ((lam - 1) * R) ≤ w (count y i) * (lam ^ (count y b) * (lam - 1) -
          lam ^ (count y i - 1) * (lam - 1)) :=
        mul_le_mul hwi a3 a4 (hw0 _)
      have a7 : 1 / C * ((lam - 1) * R) = ((N : ℝ)^2 + 1) * R := by
        rw [hlam]; field_simp; ring
      rw [a7] at a6
      have a8 : 0 ≤ ((N : ℝ)^2 + 1) * R := mul_nonneg (by positivity) (by linarith)
      have a9 := mul_le_mul a5 a6 a8 (by positivity)
      have a10 : 0 ≤ (count y i : ℝ) * count y b * R := by positivity
      rw [mul_assoc ((count y i : ℝ) * count y b)]
      linarith
    have hall : ((N : ℝ)^2 + 1) * R ≤ ∑ a, ∑ j, (T a j + (count y a : ℝ) * count y j * R) :=
      hspec.trans ((Finset.single_le_sum
        (f := fun j => T i j + (count y i : ℝ) * count y j * R) (fun j _ => hgen i j)
        (Finset.mem_univ b)).trans (Finset.single_le_sum
        (f := fun a => ∑ j, (T a j + (count y a : ℝ) * count y j * R))
        (fun a _ => Finset.sum_nonneg fun j _ => hgen a j) (Finset.mem_univ i)))
    have hsplit : ∑ a, ∑ j, (T a j + (count y a : ℝ) * count y j * R) =
        ∑ a, ∑ j, T a j + (N : ℝ)^2 * R := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_count,
        ← Finset.sum_mul, sum_count]
      ring
    rw [hsplit] at hall
    have hA : 0 ≤ ((S : ℝ) - 1) * (2 * N - S) / (N : ℝ)^2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith

lemma passOne_cost (hS : 2 ≤ S) (hN : S + 1 < N) (x : Population N S) (hx : live x) :
    cost (veto (passOne (S + 1))) x ≤ ((S : ℝ) - 1) * (2 * N - S) / (N : ℝ)^2 := by
  obtain ⟨hv, hs⟩ := sample_protection hS (by omega) x hx hN (passOne (S + 1)) passOne_mem
    (by simp [passOne])
  obtain ⟨c, lam, H⟩ := passOne_state hS hN
  exact cost_le_of_drift _ hv (by omega) x hs (fun y => ∑ i, lam ^ (count y i)) _ c H

lemma Leta_tendsto (S k : ℕ) : Tendsto (Leta S k) (𝓝 0) (𝓝 (2 * ((S : ℝ) - 1))) := by
  have : Continuous (Leta S k) := by unfold Leta; fun_prop
  refine this.tendsto' 0 _ ?_
  unfold Leta; simp; ring

theorem unrestricted_sample (hS : 2 ≤ S)
    (x : ∀ m : ℕ, Population (S * m) S) (hx : ∀ m i, count (x m) i = m) :
    Tendsto (fun m => ((S * m : ℕ) : ℝ) *
      sampleOpt (S + 1) (fun _ => True) (x m)) atTop (𝓝 (2 * ((S : ℝ) - 1))) ∧
    Tendsto (fun m => ((S * m : ℕ) : ℝ) *
      cost (veto (passOne (S + 1))) (x m)) atTop (𝓝 (2 * ((S : ℝ) - 1))) := by
  have hS' : (2 : ℝ) ≤ S := by exact_mod_cast hS
  have hNlim : Tendsto (fun m : ℕ => ((S * m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by omega : 0 < S))
  have main : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      2 * ((S : ℝ) - 1) - ε < ((S * m : ℕ) : ℝ) * sampleOpt (S + 1) (fun _ => True) (x m) ∧
      ((S * m : ℕ) : ℝ) * sampleOpt (S + 1) (fun _ => True) (x m) ≤
        ((S * m : ℕ) : ℝ) * cost (veto (passOne (S + 1))) (x m) ∧
      ((S * m : ℕ) : ℝ) * cost (veto (passOne (S + 1))) (x m) ≤ 2 * ((S : ℝ) - 1) := by
    intro ε hε
    obtain ⟨η, ⟨hη1, hη2⟩, hη0⟩ : ∃ η : ℝ, (2 * ((S : ℝ) - 1) - ε < Leta S (S + 1) η ∧
        η < 1 / 4) ∧ 0 < η := by
      have h1 := (Leta_tendsto S (S + 1)).eventually
        (lt_mem_nhds (show 2 * ((S : ℝ) - 1) - ε < 2 * ((S : ℝ) - 1) by linarith))
      have h2 : ∀ᶠ η : ℝ in 𝓝 0, η < 1 / 4 := gt_mem_nhds (by norm_num)
      have h3 := ((h1.and h2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)
      exact h3.exists
    set L := Leta S (S + 1) η
    set K := 2 * (S : ℝ) / c0 S (S + 1) η with hK
    have hlim : Tendsto (fun m : ℕ => ((S * m : ℕ) : ℝ) *
        (L / (((S * m : ℕ) : ℝ) - 1 + K))) atTop (𝓝 L) := by
      have h1 : Tendsto (fun m : ℕ => (((S * m : ℕ) : ℝ) - 1 + K)) atTop atTop := by
        have := tendsto_atTop_add_const_right atTop (-1 + K) hNlim
        refine this.congr fun m => by ring
      have h2 : Tendsto (fun m : ℕ => L - L * (K - 1) / (((S * m : ℕ) : ℝ) - 1 + K)) atTop
          (𝓝 (L - 0)) := (h1.const_div_atTop _).const_sub L
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [h1.eventually_gt_atTop 0] with m hm
      field_simp
      ring
    filter_upwards [hlim.eventually (lt_mem_nhds hη1), eventually_gt_atTop (S + 1),
      (hNlim.const_mul_atTop hη0).eventually_ge_atTop (2 * ((S + 1 : ℕ) : ℝ))] with m a1 a2 a3
    have h2m : 2 * m ≤ S * m := Nat.mul_le_mul_right m hS
    have hSN : S ≤ S * m := Nat.le_mul_of_pos_right S (by omega)
    have hkN : S + 1 < S * m := by omega
    have hN0 : 0 < S * m := by omega
    have hN' : (0 : ℝ) < ((S * m : ℕ) : ℝ) := by exact_mod_cast hN0
    have hxl : live (x m) := fun i => by rw [hx]; omega
    have hs := (sample_protection hS hSN (x m) hxl hkN (passOne (S + 1)) passOne_mem
      (by simp [passOne])).2
    refine ⟨a1.trans_le (mul_le_mul_of_nonneg_left ?_ hN'.le),
      mul_le_mul_of_nonneg_left ?_ hN'.le, ?_⟩
    · refine le_csInf ⟨_, _, passOne_mem, trivial, hs, rfl⟩ ?_
      rintro c ⟨q, hq, _, hsq, rfl⟩
      exact unrestricted_lower hS hSN hkN hη0 hη2 a3 (x m) hxl q hq
        (permanent_zero hS a2 (x m) (hx m) q hq hsq)
    · exact sampleOpt_le hN0 hkN _ (x m) _ passOne_mem trivial hs
    · have h1 := mul_le_mul_of_nonneg_left (passOne_cost hS hkN (x m) hxl) hN'.le
      refine h1.trans ?_
      set n := ((S * m : ℕ) : ℝ)
      have e : n * (((S : ℝ) - 1) * (2 * n - S) / n^2) = 2 * ((S : ℝ) - 1) -
          ((S : ℝ) - 1) * S / n := by field_simp
      rw [e]
      have : 0 ≤ ((S : ℝ) - 1) * S / n :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hN'.le
      linarith
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [main ε hε] with m ⟨a1, a2, a3⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [main ε hε] with m ⟨a1, a2, a3⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end SpeciesRescue
