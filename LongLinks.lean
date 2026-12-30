module
public import Mathlib
@[expose] public section
noncomputable section

namespace LongLinks

open MeasureTheory Filter Topology
open scoped ENNReal

/-- The integer lattice in dimension `d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- An undirected edge with two distinct endpoints. -/
abbrev Bond (d : ℕ) := {e : Finset (Site d) // e.card = 2}

/-- A configuration records the closed or open state of every bond. -/
abbrev Config (d : ℕ) := Bond d → Fin 2

/-- A nonnegative symmetric summable interaction, zero on the diagonal. -/
def Interaction {d : ℕ} (J : Site d → ℝ) : Prop :=
  J 0 = 0 ∧ (∀ x, 0 ≤ J x) ∧ (∀ x, J (-x) = J x) ∧ Summable J

/-- The interaction of the two endpoints, averaging over the two orientations. -/
def bondWeight {d : ℕ} (J : Site d → ℝ) (e : Bond d) : ℝ :=
  (∑ x ∈ e.val, ∑ y ∈ e.val, J (x - y)) / 2

/-- The independent bond laws, specified by all their finite joint opening probabilities. -/
def Percolation {d : ℕ} (J : Site d → ℝ) (P : ℝ → Measure (Config d)) : Prop :=
  ∀ a : ℝ, 0 ≤ a → IsProbabilityMeasure (P a) ∧
    ∀ F : Finset (Bond d),
      (P a).real {ω | ∀ e ∈ F, ω e = 1} =
        ∏ e ∈ F, (1 - Real.exp (-(a * bondWeight J e)))

/-- The open neighbours of a vertex. -/
def neighbours {d : ℕ} (ω : Config d) (x : Site d) : Set (Site d) :=
  {y | y ≠ x ∧ ∃ e : Bond d, x ∈ e.val ∧ y ∈ e.val ∧ ω e = 1}

/-- The closed ball for open-edge distance, including its centre. -/
def ball {d : ℕ} (ω : Config d) (x : Site d) : ℕ → Set (Site d)
  | 0 => {x}
  | n + 1 => ball ω x n ∪ {y | ∃ z ∈ ball ω x n, y ∈ neighbours ω z}

/-- The open cluster of a vertex. -/
def cluster {d : ℕ} (ω : Config d) (x : Site d) : Set (Site d) :=
  ⋃ n : ℕ, ball ω x n

/-- All vertices have finite open degree. -/
def FiniteDegrees {d : ℕ} (ω : Config d) : Prop :=
  ∀ x, (neighbours ω x).Finite

/-- A positive real percolation threshold, defined as a greatest lower bound. -/
def Critical {d : ℕ} (P : ℝ → Measure (Config d)) (b : ℝ) : Prop :=
  0 < b ∧ IsGLB {a : ℝ | 0 ≤ a ∧ 0 < P a {ω | (cluster ω 0).Infinite}} b

/-- Weight a law by the number of vertices in the origin cluster. -/
def sizeWeighted {d : ℕ} (p : Measure (Config d)) : Measure (Config d) :=
  Measure.sum fun x : Site d => p.restrict {ω | x ∈ cluster ω 0}

/-- Expected cluster size, allowing infinity. -/
def susceptibility {d : ℕ} (p : Measure (Config d)) : ℝ≥0∞ :=
  sizeWeighted p Set.univ

/-- The normalized size-biased law, used at positive finite susceptibility. -/
def biased {d : ℕ} (p : Measure (Config d)) : Measure (Config d) :=
  (susceptibility p)⁻¹ • sizeWeighted p

/-- A sequence of nonnegative parameters tending to the threshold from below. -/
def FromBelow (u : ℕ → ℝ) (b : ℝ) : Prop :=
  (∀ n, 0 ≤ u n ∧ u n < b) ∧ Tendsto u atTop (𝓝 b)

/-- Convergence on finite patterns, equivalent here to weak convergence of probability laws. -/
def BiasConverges {d : ℕ} (P : ℝ → Measure (Config d)) (u : ℕ → ℝ)
    (μ : Measure (Config d)) : Prop :=
  ∀ (F : Finset (Bond d)) (η : Config d),
    Tendsto (fun n => biased (P (u n)) {ω | ∀ e ∈ F, ω e = η e})
      atTop (𝓝 (μ {ω | ∀ e ∈ F, ω e = η e}))

/-- A subsequential susceptibility limit, with no support condition imposed. -/
def BiasLimit {d : ℕ} (P : ℝ → Measure (Config d)) (b : ℝ)
    (μ : Measure (Config d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ u : ℕ → ℝ, FromBelow u b ∧ BiasConverges P u μ

/-- An event observable by inspecting all bonds incident to the ball of radius `r`. -/
def Observable {d : ℕ} (r : ℕ) (E : Set (Config d)) : Prop :=
  MeasurableSet E ∧ ∀ ω η : Config d, FiniteDegrees ω → FiniteDegrees η →
    (∀ x ∈ ball ω 0 r, neighbours ω x = neighbours η x) → (ω ∈ E ↔ η ∈ E)

/-- The mean-field upper bound on the cluster-size tail, counting infinite clusters too. -/
def SquareRootTail {d : ℕ} (p : Measure (Config d)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    p.real {ω | (n : ENat) ≤ (cluster ω 0).encard} ≤ C / Real.sqrt n

/-- Degree-volume of the ball on a locally finite configuration, counting oriented edges. -/
def degreeVolume {d : ℕ} (ω : Config d) (r : ℕ) : ℕ :=
  Set.ncard {z : Site d × Site d | z.1 ∈ ball ω 0 r ∧ z.2 ∈ neighbours ω z.1}

/-- Unit-conductance Dirichlet energy, used for finitely supported functions on locally finite graphs. -/
def energy {d : ℕ} (ω : Config d) (f : Site d → ℝ) : ℝ :=
  (∑' x : Site d, ∑' y : Site d,
    (neighbours ω x).indicator (fun z => (f x - f z) ^ 2) y) / 2

/-- One step of simple random walk acting on functions, with holding at isolated vertices. -/
def walkStep {d : ℕ} (ω : Config d) (f : Site d → ℝ) (x : Site d) : ℝ :=
  if (neighbours ω x).ncard = 0 then f x
  else (∑' y : Site d, (neighbours ω x).indicator f y) / (neighbours ω x).ncard

/-- Probability of being at the origin after `n` jumps when starting at `x`. -/
def jumpReturn {d : ℕ} (ω : Config d) : ℕ → Site d → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | n + 1 => walkStep ω (jumpReturn ω n)

/-- Return probability for the rate-one walk, by the Poisson mixture of its jump chain. -/
def returnProb {d : ℕ} (ω : Config d) (t : ℝ) : ℝ :=
  Real.exp (-t) * ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * jumpReturn ω n 0

/-- The exact power-law interaction for the Euclidean norm on the lattice. -/
def exactKernel (d : ℕ) (α : ℝ) (x : Site d) : ℝ :=
  if x = 0 then 0
  else (Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2)) ^ (-(d : ℝ) - α)

/-! ### Part A: deterministic graph lemmas -/

section Development

open scoped NNReal
variable {d : ℕ}

/-- The bond with two given distinct endpoints. -/
def bd (x y : Site d) (h : x ≠ y) : Bond d := ⟨{x, y}, Finset.card_pair h⟩

lemma bd_comm (x y : Site d) (h : x ≠ y) : bd x y h = bd y x h.symm :=
  Subtype.ext (Finset.pair_comm x y)

lemma eq_bd {e : Bond d} {x y : Site d} (h : x ≠ y) (hx : x ∈ e.val) (hy : y ∈ e.val) :
    e = bd x y h := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [bd, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  · rw [e.2]; exact (Finset.card_pair h).ge

lemma exists_bd (e : Bond d) : ∃ x y, ∃ h : x ≠ y, e = bd x y h := by
  obtain ⟨x, y, h, he⟩ := Finset.card_eq_two.1 e.2
  exact ⟨x, y, h, Subtype.ext he⟩

@[simp] lemma left_mem_bd (x y : Site d) (h : x ≠ y) : x ∈ (bd x y h).val := by simp [bd]
@[simp] lemma right_mem_bd (x y : Site d) (h : x ≠ y) : y ∈ (bd x y h).val := by simp [bd]
lemma mem_bd {x y z : Site d} {h : x ≠ y} : z ∈ (bd x y h).val ↔ z = x ∨ z = y := by simp [bd]

lemma mem_nbr {ω : Config d} {x y : Site d} :
    y ∈ neighbours ω x ↔ ∃ h : x ≠ y, ω (bd x y h) = 1 := by
  constructor
  · rintro ⟨h, e, hx, hy, he⟩
    exact ⟨h.symm, by rw [← eq_bd h.symm hx hy]; exact he⟩
  · rintro ⟨h, he⟩
    exact ⟨h.symm, _, left_mem_bd _ _ h, right_mem_bd _ _ h, he⟩

lemma nbr_symm {ω : Config d} {x y : Site d} (h : y ∈ neighbours ω x) : x ∈ neighbours ω y := by
  obtain ⟨h1, e, hx, hy, he⟩ := h
  exact ⟨h1.symm, e, hy, hx, he⟩

lemma fin2_le {a b : Fin 2} (h : a = 1 → b = 1) : a ≤ b := by
  revert h; revert a b; decide

lemma one_of_le {a b : Fin 2} (h : a ≤ b) (ha : a = 1) : b = 1 := by
  revert h ha; revert a b; decide

lemma fin2_ne_one {a : Fin 2} : a ≠ 1 ↔ a = 0 := by revert a; decide
lemma fin2_ne_zero {a : Fin 2} : a ≠ 0 ↔ a = 1 := by revert a; decide

lemma nbr_mono {ω η : Config d} (h : ω ≤ η) (x : Site d) : neighbours ω x ⊆ neighbours η x := by
  rintro y ⟨h1, e, hx, hy, he⟩
  exact ⟨h1, e, hx, hy, one_of_le (h e) he⟩

lemma ball_mono {ω η : Config d} (h : ω ≤ η) (x : Site d) (n : ℕ) : ball ω x n ⊆ ball η x n := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rintro y (hy | ⟨z, hz, hy⟩)
    · exact Or.inl (ih hy)
    · exact Or.inr ⟨z, ih hz, nbr_mono h z hy⟩

lemma ball_subset_succ (ω : Config d) (x : Site d) (n : ℕ) : ball ω x n ⊆ ball ω x (n + 1) :=
  fun _ h => Or.inl h

lemma ball_le (ω : Config d) (x : Site d) {m n : ℕ} (h : m ≤ n) : ball ω x m ⊆ ball ω x n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (ball_subset_succ _ _ _)

@[simp] lemma self_mem_ball (ω : Config d) (x : Site d) (n : ℕ) : x ∈ ball ω x n :=
  ball_le ω x (Nat.zero_le n) rfl

lemma ball_step {ω : Config d} {x y z : Site d} {n : ℕ} (h : z ∈ ball ω x n)
    (hy : y ∈ neighbours ω z) : y ∈ ball ω x (n + 1) := Or.inr ⟨z, h, hy⟩

lemma ball_trans {ω : Config d} {x y z : Site d} {m n : ℕ} (h : y ∈ ball ω x m)
    (hz : z ∈ ball ω y n) : z ∈ ball ω x (m + n) := by
  induction n generalizing z with
  | zero => rw [show z = y from hz]; exact h
  | succ n ih =>
    rcases hz with hz | ⟨w, hw, hz⟩
    · exact ball_subset_succ _ _ _ (ih hz)
    · exact ball_step (ih hw) hz

lemma ball_symm {ω : Config d} {x y : Site d} {n : ℕ} (h : y ∈ ball ω x n) : x ∈ ball ω y n := by
  induction n generalizing y with
  | zero => rw [show y = x from h]; rfl
  | succ n ih =>
    rcases h with h | ⟨z, hz, h⟩
    · exact ball_subset_succ _ _ _ (ih h)
    · have : z ∈ ball ω y 1 := Or.inr ⟨y, rfl, nbr_symm h⟩
      have := ball_trans this (ih hz)
      rwa [add_comm] at this

lemma mem_cluster {ω : Config d} {x y : Site d} : y ∈ cluster ω x ↔ ∃ n, y ∈ ball ω x n := by
  simp [cluster]

lemma ball_subset_cluster (ω : Config d) (x : Site d) (n : ℕ) : ball ω x n ⊆ cluster ω x :=
  fun _ h => mem_cluster.2 ⟨n, h⟩

@[simp] lemma self_mem_cluster (ω : Config d) (x : Site d) : x ∈ cluster ω x :=
  mem_cluster.2 ⟨0, rfl⟩

lemma cluster_symm {ω : Config d} {x y : Site d} (h : y ∈ cluster ω x) : x ∈ cluster ω y := by
  obtain ⟨n, h⟩ := mem_cluster.1 h
  exact mem_cluster.2 ⟨n, ball_symm h⟩

lemma cluster_trans {ω : Config d} {x y z : Site d} (h : y ∈ cluster ω x) (hz : z ∈ cluster ω y) :
    z ∈ cluster ω x := by
  obtain ⟨n, h⟩ := mem_cluster.1 h
  obtain ⟨m, hz⟩ := mem_cluster.1 hz
  exact mem_cluster.2 ⟨n + m, ball_trans h hz⟩

lemma cluster_eq {ω : Config d} {x y : Site d} (h : y ∈ cluster ω x) :
    cluster ω y = cluster ω x := by
  ext z
  exact ⟨fun hz => cluster_trans h hz, fun hz => cluster_trans (cluster_symm h) hz⟩

lemma cluster_mono {ω η : Config d} (h : ω ≤ η) (x : Site d) : cluster ω x ⊆ cluster η x :=
  Set.iUnion_mono fun n => ball_mono h x n

lemma nbr_mem_cluster {ω : Config d} {x y z : Site d} (h : z ∈ cluster ω x)
    (hy : y ∈ neighbours ω z) : y ∈ cluster ω x := by
  obtain ⟨n, h⟩ := mem_cluster.1 h
  exact mem_cluster.2 ⟨n + 1, ball_step h hy⟩

open Classical in
/-- Keep only the bonds in `T`. -/
def mask (T : Set (Bond d)) (ω : Config d) : Config d := fun e => if e ∈ T then ω e else 0

lemma mask_apply_of_mem {T : Set (Bond d)} {e : Bond d} (h : e ∈ T) (ω : Config d) :
    mask T ω e = ω e := by simp [mask, h]
lemma mask_apply_of_notMem {T : Set (Bond d)} {e : Bond d} (h : e ∉ T) (ω : Config d) :
    mask T ω e = 0 := by simp [mask, h]
lemma mask_eq_one {T : Set (Bond d)} {e : Bond d} {ω : Config d} :
    mask T ω e = 1 ↔ e ∈ T ∧ ω e = 1 := by
  by_cases h : e ∈ T <;> simp [mask, h]

lemma mask_le (T : Set (Bond d)) (ω : Config d) : mask T ω ≤ ω :=
  fun _ => fin2_le fun h => (mask_eq_one.1 h).2

lemma mask_mono (T : Set (Bond d)) {ω η : Config d} (h : ω ≤ η) : mask T ω ≤ mask T η :=
  fun e => fin2_le fun h' => mask_eq_one.2 ⟨(mask_eq_one.1 h').1, one_of_le (h e) (mask_eq_one.1 h').2⟩

lemma mask_subset {S T : Set (Bond d)} (h : S ⊆ T) (ω : Config d) : mask S ω ≤ mask T ω :=
  fun _ => fin2_le fun h' => mask_eq_one.2 ⟨h (mask_eq_one.1 h').1, (mask_eq_one.1 h').2⟩

lemma mask_mask (S T : Set (Bond d)) (ω : Config d) : mask S (mask T ω) = mask (S ∩ T) ω := by
  funext e
  by_cases h : e ∈ S <;> by_cases h' : e ∈ T <;> simp [mask, h, h']

lemma mask_congr {T : Set (Bond d)} {ω η : Config d} (h : ∀ e ∈ T, ω e = η e) :
    mask T ω = mask T η := by
  funext e
  by_cases h' : e ∈ T
  · simp [mask, h', h e h']
  · simp [mask, h']

/-- Bonds having an endpoint in `A`. -/
def touch (A : Set (Site d)) : Set (Bond d) := {e | ∃ x ∈ A, x ∈ e.val}

lemma bd_mem_touch {A : Set (Site d)} {x y : Site d} {h : x ≠ y} :
    bd x y h ∈ touch A ↔ x ∈ A ∨ y ∈ A := by
  constructor
  · rintro ⟨z, hz, h1⟩
    rcases mem_bd.1 h1 with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (h1 | h1)
    · exact ⟨x, h1, by simp⟩
    · exact ⟨y, h1, by simp⟩

lemma mem_nbr_mask {T : Set (Bond d)} {ω : Config d} {x y : Site d} :
    y ∈ neighbours (mask T ω) x ↔ ∃ h : x ≠ y, bd x y h ∈ T ∧ ω (bd x y h) = 1 := by
  simp [mem_nbr, mask_eq_one]

lemma nbr_mask_touch {A : Set (Site d)} {x : Site d} (hx : x ∈ A) (ω : Config d) :
    neighbours (mask (touch A) ω) x = neighbours ω x := by
  ext y
  rw [mem_nbr_mask, mem_nbr]
  exact ⟨fun ⟨h, h1⟩ => ⟨h, h1.2⟩, fun ⟨h, h1⟩ => ⟨h, bd_mem_touch.2 (Or.inl hx), h1⟩⟩

/-- Last exit from `A`. -/
lemma last_exit {ω : Config d} {A : Set (Site d)} {x y : Site d} {n : ℕ} (hx : x ∈ A)
    (hy : y ∈ ball ω x n) (hyA : y ∉ A) :
    ∃ a ∈ A, ∃ z, z ∉ A ∧ z ∈ neighbours ω a ∧ ∃ i m, i + m + 1 ≤ n ∧ a ∈ ball ω x i ∧
      y ∈ ball (mask (touch A)ᶜ ω) z m := by
  induction n generalizing y with
  | zero => exact absurd (show y = x from hy) (fun h => hyA (h ▸ hx))
  | succ n ih =>
    rcases hy with hy | ⟨z, hz, hy⟩
    · obtain ⟨a, ha, z, hz, h1, i, m, hm, h2⟩ := ih hy hyA
      exact ⟨a, ha, z, hz, h1, i, m, by omega, h2⟩
    · by_cases hzA : z ∈ A
      · exact ⟨z, hzA, y, hyA, hy, n, 0, by omega, hz, rfl⟩
      · obtain ⟨a, ha, w, hw, h1, i, m, hm, h2, h3⟩ := ih hz hzA
        refine ⟨a, ha, w, hw, h1, i, m + 1, by omega, h2, ball_step h3 ?_⟩
        obtain ⟨h4, h5⟩ := mem_nbr.1 hy
        refine mem_nbr_mask.2 ⟨h4, ?_, h5⟩
        rw [Set.mem_compl_iff, bd_mem_touch]
        tauto

lemma last_exit_cluster {ω : Config d} {A : Set (Site d)} {x y : Site d} (hx : x ∈ A)
    (hy : y ∈ cluster ω x) (hyA : y ∉ A) :
    ∃ a ∈ A, ∃ z, z ∉ A ∧ z ∈ neighbours ω a ∧ y ∈ cluster (mask (touch A)ᶜ ω) z := by
  obtain ⟨n, h⟩ := mem_cluster.1 hy
  obtain ⟨a, ha, z, hz, h1, i, m, -, -, h2⟩ := last_exit hx h hyA
  exact ⟨a, ha, z, hz, h1, mem_cluster.2 ⟨m, h2⟩⟩

/-- Balls of a graph with extra forced bonds. -/
lemma ball_forced {ω η : Config d} {U : Set (Site d)}
    (h : ∀ e, η e = 1 → ω e = 1 ∨ ∀ z ∈ e.val, z ∈ U) {x y : Site d} (hx : x ∈ U) {n : ℕ}
    (hy : y ∈ ball η x n) : ∃ v ∈ U, y ∈ ball ω v n := by
  induction n generalizing y with
  | zero => exact ⟨x, hx, hy⟩
  | succ n ih =>
    rcases hy with hy | ⟨z, hz, hy⟩
    · obtain ⟨v, hv, h1⟩ := ih hy
      exact ⟨v, hv, ball_subset_succ _ _ _ h1⟩
    · obtain ⟨h4, h5⟩ := mem_nbr.1 hy
      rcases h _ h5 with h6 | h6
      · obtain ⟨v, hv, h1⟩ := ih hz
        exact ⟨v, hv, ball_step h1 (mem_nbr.2 ⟨h4, h6⟩)⟩
      · exact ⟨y, h6 y (by simp), by simp⟩

lemma cluster_forced {ω η : Config d} {U : Set (Site d)}
    (h : ∀ e, η e = 1 → ω e = 1 ∨ ∀ z ∈ e.val, z ∈ U) {x y : Site d} (hx : x ∈ U)
    (hy : y ∈ cluster η x) : ∃ v ∈ U, y ∈ cluster ω v := by
  obtain ⟨n, hy⟩ := mem_cluster.1 hy
  obtain ⟨v, hv, h1⟩ := ball_forced h hx hy
  exact ⟨v, hv, mem_cluster.2 ⟨n, h1⟩⟩

open Classical in
/-- The configuration in which exactly the bonds of `Γ` are open. -/
def ind (Γ : Finset (Bond d)) : Config d := fun e => if e ∈ Γ then 1 else 0

lemma ind_eq_one {Γ : Finset (Bond d)} {e : Bond d} : ind Γ e = 1 ↔ e ∈ Γ := by
  by_cases h : e ∈ Γ <;> simp [ind, h]

lemma ind_le {Γ : Finset (Bond d)} {ω : Config d} : ind Γ ≤ ω ↔ ∀ e ∈ Γ, ω e = 1 :=
  ⟨fun h e he => one_of_le (h e) (ind_eq_one.2 he),
    fun h e => fin2_le fun h1 => h e (ind_eq_one.1 h1)⟩

/-- Finite witnesses for ball membership, with at most `r+1` vertices. -/
def Wit (x z : Site d) (r : ℕ) (Γ : Finset (Bond d)) : Prop :=
  z ∈ ball (ind Γ) x r ∧ ∃ U : Finset (Site d), x ∈ U ∧ z ∈ U ∧ U.card ≤ r + 1 ∧
    ∀ e ∈ Γ, ∀ v ∈ e.val, v ∈ U

lemma mem_ball_iff_wit {ω : Config d} {x z : Site d} {r : ℕ} :
    z ∈ ball ω x r ↔ ∃ Γ, Wit x z r Γ ∧ ∀ e ∈ Γ, ω e = 1 := by
  classical
  constructor
  · intro h
    induction r generalizing z with
    | zero =>
      have h' : z = x := h
      exact ⟨∅, ⟨h, {x}, by simp, by simp [h'], by simp, by simp⟩, by simp⟩
    | succ r ih =>
      rcases h with h | ⟨y, hy, h⟩
      · obtain ⟨Γ, ⟨h1, U, h2, h3, h4, h5⟩, h6⟩ := ih h
        exact ⟨Γ, ⟨Or.inl h1, U, h2, h3, by omega, h5⟩, h6⟩
      · obtain ⟨Γ, ⟨h1, U, h2, h3, h4, h5⟩, h6⟩ := ih hy
        obtain ⟨h7, h8⟩ := mem_nbr.1 h
        refine ⟨insert (bd y z h7) Γ, ⟨?_, insert z U, by simp [h2], by simp,
          (Finset.card_insert_le _ _).trans (by omega), ?_⟩, ?_⟩
        · refine Or.inr ⟨y, ball_mono ?_ _ _ h1, mem_nbr.2 ⟨h7, ind_eq_one.2 (by simp)⟩⟩
          exact ind_le.2 fun e he => ind_eq_one.2 (by simp [he])
        · intro e he v hv
          rcases Finset.mem_insert.1 he with rfl | he
          · rcases mem_bd.1 hv with rfl | rfl <;> simp [h3]
          · simp [h5 e he v hv]
        · intro e he
          rcases Finset.mem_insert.1 he with rfl | he
          · exact h8
          · exact h6 e he
  · rintro ⟨Γ, ⟨h1, -⟩, h2⟩
    exact ball_mono (ind_le.2 h2) _ _ h1

/-- If the neighbours of all vertices in `B_n` agree, the balls up to `n+1` agree. -/
lemma ball_congr {ω η : Config d} {x : Site d} {n : ℕ}
    (h : ∀ y ∈ ball ω x n, neighbours ω y = neighbours η y) :
    ∀ m ≤ n + 1, ball η x m = ball ω x m := by
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    have ih := ih (by omega)
    ext y
    simp only [ball, ih, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr Iff.rfl (exists_congr fun z => and_congr_right fun hz => ?_)
    rw [h z (ball_le ω x (by omega) hz)]

lemma ball_mask_touch {ω : Config d} {x : Site d} {n : ℕ} {A : Set (Site d)}
    (h : ball ω x n ⊆ A) {m : ℕ} (hm : m ≤ n + 1) : ball (mask (touch A) ω) x m = ball ω x m :=
  ball_congr (n := n) (fun _ hy => (nbr_mask_touch (h hy) ω).symm) m hm

lemma ball_mask_touch' {ω : Config d} {x : Site d} {n : ℕ} {A : Set (Site d)}
    (h : ball (mask (touch A) ω) x n ⊆ A) {m : ℕ} (hm : m ≤ n + 1) :
    ball (mask (touch A) ω) x m = ball ω x m :=
  (ball_congr (n := n) (fun _ hy => nbr_mask_touch (h hy) ω) m hm).symm

/-- `B_n = A` depends only on the bonds touching `A`. -/
lemma ball_eq_iff_mask {ω : Config d} {x : Site d} {n : ℕ} {A : Set (Site d)} :
    ball (mask (touch A) ω) x n = A ↔ ball ω x n = A := by
  constructor
  · intro h; rw [← ball_mask_touch' h.le (Nat.le_succ n), h]
  · intro h; rw [ball_mask_touch h.le (Nat.le_succ n), h]

lemma cluster_mask_touch {ω : Config d} {x : Site d} {A : Set (Site d)}
    (h : cluster ω x ⊆ A) : cluster (mask (touch A) ω) x = cluster ω x := by
  ext y; simp only [mem_cluster]
  refine exists_congr fun n => ?_
  rw [ball_mask_touch ((ball_subset_cluster ω x n).trans h) (Nat.le_succ n)]

lemma cluster_mask_touch' {ω : Config d} {x : Site d} {A : Set (Site d)}
    (h : cluster (mask (touch A) ω) x ⊆ A) : cluster (mask (touch A) ω) x = cluster ω x := by
  ext y; simp only [mem_cluster]
  refine exists_congr fun n => ?_
  rw [ball_mask_touch' ((ball_subset_cluster _ x n).trans h) (Nat.le_succ n)]

lemma cluster_eq_iff_mask {ω : Config d} {x : Site d} {A : Set (Site d)} :
    cluster (mask (touch A) ω) x = A ↔ cluster ω x = A := by
  constructor
  · intro h; rw [← cluster_mask_touch' h.le, h]
  · intro h; rw [cluster_mask_touch h.le, h]

/-- A cluster disjoint from `cluster ω x` is not affected by deleting bonds touching the latter. -/
lemma cluster_off {ω : Config d} {x y : Site d} (hy : y ∉ cluster ω x) :
    cluster (mask (touch (cluster ω x))ᶜ ω) y = cluster ω y := by
  apply Set.Subset.antisymm (cluster_mono (mask_le _ _) _)
  intro z hz
  obtain ⟨n, hn⟩ := mem_cluster.1 hz
  clear hz
  induction n generalizing z with
  | zero => rw [show z = y from hn]; simp
  | succ n ih =>
    rcases hn with hz | ⟨v, hv, hz⟩
    · exact ih hz
    · refine nbr_mem_cluster (ih hv) ?_
      obtain ⟨h1, h2⟩ := mem_nbr.1 hz
      refine mem_nbr_mask.2 ⟨h1, ?_, h2⟩
      have h3 : v ∉ cluster ω x := fun h => hy <|
        cluster_trans h (cluster_symm (mem_cluster.2 ⟨n, hv⟩))
      rw [Set.mem_compl_iff, bd_mem_touch]
      rintro (h | h)
      · exact h3 h
      · exact h3 (nbr_mem_cluster h (nbr_symm hz))

lemma ball_finite {ω : Config d} (h : FiniteDegrees ω) (x : Site d) (n : ℕ) :
    (ball ω x n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton x
  | succ n ih =>
    have : ball ω x (n + 1) = ball ω x n ∪ ⋃ z ∈ ball ω x n, neighbours ω z := by
      ext y; simp [ball]
    rw [this]
    exact ih.union (ih.biUnion fun z _ => h z)

/-! ### Part B: independent bonds -/

/-- One bond with intensity `t`: closed with probability `exp (-t)`. -/
def ber (t : ℝ≥0) : Measure (Fin 2) :=
  ENNReal.ofReal (Real.exp (-t)) • Measure.dirac 0 +
    ENNReal.ofReal (1 - Real.exp (-t)) • Measure.dirac 1

lemma ber_zero (t : ℝ≥0) : ber t {0} = ENNReal.ofReal (Real.exp (-t)) := by
  simp [ber]

lemma ber_one (t : ℝ≥0) : ber t {1} = ENNReal.ofReal (1 - Real.exp (-t)) := by
  simp [ber]

instance (t : ℝ≥0) : IsProbabilityMeasure (ber t) := by
  constructor
  have h : Real.exp (-t) ≤ 1 := by simp
  simp only [ber, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
  simp

/-- Independent bonds with intensities `w`. -/
def law (w : Bond d → ℝ≥0) : Measure (Config d) := Measure.infinitePi fun e => ber (w e)

instance (w : Bond d → ℝ≥0) : IsProbabilityMeasure (law w) := by
  unfold law; infer_instance

/-- The cylinder of configurations equal to `c` on `F`. -/
def cyl (c : Fin 2) (F : Finset (Bond d)) : Set (Config d) := {ω | ∀ e ∈ F, ω e = c}

lemma cyl_eq_pi (c : Fin 2) (F : Finset (Bond d)) :
    cyl c F = Set.pi (F : Set (Bond d)) (fun _ => {c}) := by
  ext ω; simp [cyl, Set.mem_pi]

lemma measurableSet_cyl (c : Fin 2) (F : Finset (Bond d)) : MeasurableSet (cyl c F) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi F.countable_toSet fun _ _ => measurableSet_singleton _

lemma law_cyl_zero (w : Bond d → ℝ≥0) (F : Finset (Bond d)) :
    law w (cyl 0 F) = ∏ e ∈ F, ENNReal.ofReal (Real.exp (-(w e))) := by
  rw [cyl_eq_pi, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [ber_zero]

lemma law_cyl_one (w : Bond d → ℝ≥0) (F : Finset (Bond d)) :
    law w (cyl 1 F) = ∏ e ∈ F, ENNReal.ofReal (1 - Real.exp (-(w e))) := by
  rw [cyl_eq_pi, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [ber_one]

lemma generate_cyl (c : Fin 2) :
    (inferInstance : MeasurableSpace (Config d)) =
      MeasurableSpace.generateFrom (Set.range (cyl (d := d) c)) := by
  classical
  apply le_antisymm
  · refine iSup_le fun e => ?_
    rintro _ ⟨s, -, rfl⟩
    have h1 : MeasurableSet[MeasurableSpace.generateFrom (Set.range (cyl (d := d) c))]
        {ω : Config d | ω e = c} := by
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨{e}, by ext ω; simp [cyl]⟩
    have h2 : (fun ω : Config d => ω e) ⁻¹' s =
        (if c ∈ s then {ω : Config d | ω e = c} else ∅) ∪
        (if 1 - c ∈ s then {ω : Config d | ω e = c}ᶜ else ∅) := by
      ext ω
      have h3 : ∀ c a : Fin 2, a ≠ c ↔ a = 1 - c := by decide
      by_cases h : ω e = c
      · by_cases h4 : c ∈ s <;> by_cases h5 : 1 - c ∈ s <;> simp [h, h4, h5]
      · have h6 := (h3 _ _).1 h
        by_cases h4 : c ∈ s <;> by_cases h5 : 1 - c ∈ s <;> simp [h, h4, h5] <;> simp [h6, h5]
    change MeasurableSet[MeasurableSpace.generateFrom (Set.range (cyl (d := d) c))]
      ((fun ω : Config d => ω e) ⁻¹' s)
    rw [h2]
    apply MeasurableSet.union
    · split_ifs
      · exact h1
      · exact @MeasurableSet.empty _ (_)
    · split_ifs
      · exact h1.compl
      · exact @MeasurableSet.empty _ (_)
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨F, rfl⟩
    exact measurableSet_cyl c F

lemma isPiSystem_cyl (c : Fin 2) : IsPiSystem (Set.range (cyl (d := d) c)) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ -
  refine ⟨F ∪ G, ?_⟩
  ext ω
  simp only [cyl, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

lemma ext_cyl (c : Fin 2) {μ ν : Measure (Config d)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ F, μ (cyl c F) = ν (cyl c F)) : μ = ν :=
  ext_of_generate_finite _ (generate_cyl c) (isPiSystem_cyl c) (by rintro _ ⟨F, rfl⟩; exact h F)
    (by simp)

lemma measurable_mask (T : Set (Bond d)) : Measurable (mask T) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases h : e ∈ T
  · simpa [mask, h] using measurable_pi_apply e
  · simp [mask, h]

/-- Combine two configurations, using the first on `T`. -/
def glue (T : Set (Bond d)) (ω η : Config d) : Config d := mask T ω ⊔ mask Tᶜ η

lemma glue_of_mem {T : Set (Bond d)} {e : Bond d} (h : e ∈ T) (ω η : Config d) :
    glue T ω η e = ω e := by simp [glue, mask, h]
lemma glue_of_notMem {T : Set (Bond d)} {e : Bond d} (h : e ∉ T) (ω η : Config d) :
    glue T ω η e = η e := by simp [glue, mask, h]

lemma measurable_sup_config : Measurable fun q : Config d × Config d => q.1 ⊔ q.2 := by
  refine measurable_pi_iff.2 fun e => ?_
  have h : Measurable (fun q : Fin 2 × Fin 2 => q.1 ⊔ q.2) := measurable_of_countable _
  have h2 : Measurable (fun q : Config d × Config d => (q.1 e, q.2 e)) := by fun_prop
  exact h.comp h2

lemma measurable_glue (T : Set (Bond d)) :
    Measurable fun q : Config d × Config d => glue T q.1 q.2 :=
  measurable_sup_config.comp (((measurable_mask T).comp measurable_fst).prodMk
    ((measurable_mask Tᶜ).comp measurable_snd))

lemma mask_glue (T : Set (Bond d)) (ω η : Config d) : mask T (glue T ω η) = mask T ω :=
  mask_congr fun _ he => glue_of_mem he _ _
lemma mask_compl_glue (T : Set (Bond d)) (ω η : Config d) : mask Tᶜ (glue T ω η) = mask Tᶜ η :=
  mask_congr fun _ he => glue_of_notMem he _ _

lemma fin2_sup {a b : Fin 2} : a ⊔ b = 0 ↔ a = 0 ∧ b = 0 := by revert a b; decide
lemma fin2_sup_one {a b : Fin 2} : a ⊔ b = 1 ↔ a = 1 ∨ b = 1 := by revert a b; decide

/-- Superposition of independent graphs. -/
lemma law_add (w v : Bond d → ℝ≥0) :
    ((law w).prod (law v)).map (fun q => q.1 ⊔ q.2) = law (w + v) := by
  refine ext_cyl 0 fun F => ?_
  rw [Measure.map_apply measurable_sup_config (measurableSet_cyl _ _)]
  have : (fun q : Config d × Config d => q.1 ⊔ q.2) ⁻¹' cyl 0 F = cyl 0 F ×ˢ cyl 0 F := by
    ext q; simp [cyl, forall_and]
  rw [this, Measure.prod_prod, law_cyl_zero, law_cyl_zero, law_cyl_zero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; simp; ring

open Classical in
/-- Deletion of all bonds outside `T`. -/
lemma law_mask (T : Set (Bond d)) (w : Bond d → ℝ≥0) :
    (law w).map (mask T) = law (fun e => if e ∈ T then w e else 0) := by
  refine ext_cyl 0 fun F => ?_
  rw [Measure.map_apply (measurable_mask T) (measurableSet_cyl _ _)]
  have : mask T ⁻¹' cyl 0 F = cyl 0 (F.filter (· ∈ T)) := by
    ext ω; simp only [cyl, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_filter]
    refine forall_congr' fun e => ?_
    by_cases h : e ∈ T <;> simp [mask, h]
  rw [this, law_cyl_zero, law_cyl_zero, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- Resampling the bonds outside `T`. -/
lemma law_glue (T : Set (Bond d)) (w : Bond d → ℝ≥0) :
    ((law w).prod (law w)).map (fun q => glue T q.1 q.2) = law w := by
  classical
  have h : (fun q : Config d × Config d => glue T q.1 q.2) =
    (fun q => q.1 ⊔ q.2) ∘ (Prod.map (mask T) (mask Tᶜ)) := rfl
  rw [h, ← Measure.map_map measurable_sup_config
    ((measurable_mask T).prodMap (measurable_mask Tᶜ)),
    ← Measure.map_prod_map _ _ (measurable_mask T) (measurable_mask Tᶜ), law_mask, law_mask, law_add]
  congr 1
  funext e
  by_cases h : e ∈ T <;> simp [h]

lemma lintegral_glue (T : Set (Bond d)) (w : Bond d → ℝ≥0) {f : Config d → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law w = ∫⁻ ω, ∫⁻ η, f (glue T ω η) ∂law w ∂law w := by
  conv_lhs => rw [← law_glue T w]
  rw [lintegral_map hf (measurable_glue T),
    lintegral_prod (fun q : Config d × Config d => f (glue T q.1 q.2))
      (hf.comp (measurable_glue T)).aemeasurable]

lemma lintegral_add (w v : Bond d → ℝ≥0) {f : Config d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law (w + v) = ∫⁻ ω, ∫⁻ η, f (ω ⊔ η) ∂law v ∂law w := by
  rw [← law_add, lintegral_map hf measurable_sup_config,
    lintegral_prod (fun q : Config d × Config d => f (q.1 ⊔ q.2))
      (hf.comp measurable_sup_config).aemeasurable]

/-- Monotonicity in the intensities. -/
lemma law_mono {w v : Bond d → ℝ≥0} (h : w ≤ v) {f : Config d → ℝ≥0∞} (hf : Measurable f)
    (hm : Monotone f) : ∫⁻ ω, f ω ∂law w ≤ ∫⁻ ω, f ω ∂law v := by
  have : v = w + (v - w) := (add_tsub_cancel_of_le h).symm
  rw [this, lintegral_add _ _ hf]
  refine lintegral_mono fun ω => ?_
  calc f ω = ∫⁻ _, f ω ∂law (v - w) := by simp
    _ ≤ _ := lintegral_mono fun η => hm le_sup_left

/-- Independence of disjoint sets of bonds. -/
lemma lintegral_mul_indep (T : Set (Bond d)) (w : Bond d → ℝ≥0) {f g : Config d → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfT : ∀ ω, f (mask T ω) = f ω)
    (hgT : ∀ ω, g (mask Tᶜ ω) = g ω) :
    ∫⁻ ω, f ω * g ω ∂law w = (∫⁻ ω, f ω ∂law w) * ∫⁻ ω, g ω ∂law w := by
  rw [lintegral_glue T w (f := fun ω => f ω * g ω) (hf.mul hg)]
  have : ∀ ω η, f (glue T ω η) * g (glue T ω η) = f ω * g η := fun ω η => by
    rw [← hfT, mask_glue, hfT, ← hgT (glue T ω η), mask_compl_glue, hgT]
  simp_rw [this, lintegral_const_mul _ hg]
  rw [lintegral_mul_const _ hf]

lemma law_open (w : Bond d → ℝ≥0) (e : Bond d) :
    law w {ω | ω e = 1} = ENNReal.ofReal (1 - Real.exp (-(w e))) := by
  have := law_cyl_one w {e}
  simpa [cyl] using this

lemma law_open_le (w : Bond d → ℝ≥0) (e : Bond d) : law w {ω | ω e = 1} ≤ w e := by
  rw [law_open, ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have := Real.add_one_le_exp (-(w e : ℝ))
  linarith

/-- Setting one bond. -/
def setb (e : Bond d) (c : Fin 2) (ω : Config d) : Config d := Function.update ω e c

lemma measurable_setb (e : Bond d) (c : Fin 2) : Measurable (setb e c) := by
  classical
  refine measurable_pi_iff.2 fun e' => ?_
  by_cases h : e' = e
  · subst h; simp [setb]
  · simpa [setb, Function.update_of_ne h] using measurable_pi_apply e'

lemma glue_singleton (e : Bond d) (ω η : Config d) : glue {e}ᶜ ω η = setb e (η e) ω := by
  funext e'
  by_cases h : e' = e
  · subst h; rw [glue_of_notMem (by simp)]; simp [setb]
  · rw [glue_of_mem (by simpa using h)]; simp [setb, Function.update_of_ne h]

/-- Integrating out a single bond. -/
lemma lintegral_bond (e : Bond d) (w : Bond d → ℝ≥0) {f : Config d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law w = ber (w e) {0} * ∫⁻ ω, f (setb e 0 ω) ∂law w +
      ber (w e) {1} * ∫⁻ ω, f (setb e 1 ω) ∂law w := by
  rw [lintegral_glue {e}ᶜ w hf]
  have h : ∀ ω : Config d, ∫⁻ η, f (glue {e}ᶜ ω η) ∂law w =
      ber (w e) {0} * f (setb e 0 ω) + ber (w e) {1} * f (setb e 1 ω) := by
    intro ω
    simp_rw [glue_singleton]
    have h2 : (law w).map (fun η => η e) = ber (w e) := Measure.infinitePi_map_eval _ e
    rw [← lintegral_map (μ := law w) (f := fun c => f (setb e c ω)) (g := fun η => η e)
      (measurable_of_countable _) (measurable_pi_apply e), h2, lintegral_fintype]
    simp [mul_comm]
  simp_rw [h]
  have m0 : Measurable fun ω => f (setb e 0 ω) := hf.comp (measurable_setb e 0)
  have m1 : Measurable fun ω => f (setb e 1 ω) := hf.comp (measurable_setb e 1)
  rw [lintegral_add_left (m0.const_mul _), lintegral_const_mul _ m0, lintegral_const_mul _ m1]

lemma ber_add (t : ℝ≥0) : ber t {0} + ber t {1} = 1 := by
  have h : Real.exp (-t) ≤ 1 := by simp
  rw [ber_zero, ber_one, ← ENNReal.ofReal_add (Real.exp_pos _).le (by linarith)]
  simp

lemma fin2_ext {a b : Fin 2} (h : a = 1 ↔ b = 1) : a = b := by revert h; revert a b; decide

lemma setb_self (e : Bond d) (c : Fin 2) (ω : Config d) : setb e c ω e = c := by simp [setb]
lemma setb_ne {e e' : Bond d} (h : e' ≠ e) (c : Fin 2) (ω : Config d) :
    setb e c ω e' = ω e' := by simp [setb, Function.update_of_ne h]

lemma setb_mono (e : Bond d) (c : Fin 2) : Monotone (setb e c) := by
  intro ω η h e'
  by_cases h' : e' = e
  · subst h'; simp [setb]
  · simpa [setb, Function.update_of_ne h'] using h e'

lemma setb_le_setb (e : Bond d) {c c' : Fin 2} (h : c ≤ c') (ω : Config d) :
    setb e c ω ≤ setb e c' ω := by
  intro e'
  by_cases h' : e' = e
  · subst h'; simpa [setb] using h
  · simp [setb, Function.update_of_ne h']

lemma mask_setb {T : Set (Bond d)} {e : Bond d} (c : Fin 2) (ω : Config d) (h : e ∉ T) :
    mask T (setb e c ω) = mask T ω :=
  mask_congr fun e' he' => by
    have : e' ≠ e := fun h' => h (h' ▸ he')
    simp [setb, Function.update_of_ne this]

lemma mask_insert_setb {T S : Set (Bond d)} {e : Bond d} (h : ∀ e', e' ∈ S ↔ e' = e ∨ e' ∈ T)
    (c : Fin 2) (ω : Config d) :
    mask S (setb e c (mask T ω)) = mask S (setb e c ω) := by
  funext e'
  apply fin2_ext
  rw [mask_eq_one, mask_eq_one, h]
  by_cases h' : e' = e
  · subst h'; simp [setb_self]
  · rw [setb_ne h', setb_ne h', mask_eq_one]; tauto

lemma scalar_harris {p q x0 x1 y0 y1 : ℝ≥0∞} (h : q + p = 1) (hx : x1 ≤ x0)
    (hy : y0 ≤ y1) : q * (x0 * y0) + p * (x1 * y1) ≤ (q * x0 + p * x1) * (q * y0 + p * y1) := by
  obtain ⟨s, rfl⟩ := exists_add_of_le hx
  obtain ⟨t, rfl⟩ := exists_add_of_le hy
  calc q * ((x1 + s) * y0) + p * (x1 * (y0 + t))
      = (q + p) * (q * ((x1 + s) * y0) + p * (x1 * (y0 + t))) := by rw [h, one_mul]
    _ ≤ (q + p) * (q * ((x1 + s) * y0) + p * (x1 * (y0 + t))) + q * p * (s * t) := le_self_add
    _ = _ := by ring

lemma scalar_harris' {p q x0 x1 y0 y1 : ℝ≥0∞} (h : q + p = 1) (hx : x0 ≤ x1)
    (hy : y0 ≤ y1) : (q * x0 + p * x1) * (q * y0 + p * y1) ≤ q * (x0 * y0) + p * (x1 * y1) := by
  obtain ⟨s, rfl⟩ := exists_add_of_le hx
  obtain ⟨t, rfl⟩ := exists_add_of_le hy
  calc (q * x0 + p * (x0 + s)) * (q * y0 + p * (y0 + t))
      ≤ (q * x0 + p * (x0 + s)) * (q * y0 + p * (y0 + t)) + q * p * (s * t) := le_self_add
    _ = (q + p) * (q * (x0 * y0) + p * ((x0 + s) * (y0 + t))) := by ring
    _ = _ := by rw [h, one_mul]

/-- Harris: a decreasing function of finitely many bonds against an increasing function. -/
lemma harris_anti (w : Bond d → ℝ≥0) (F : Finset (Bond d)) :
    ∀ {f g : Config d → ℝ≥0∞}, Measurable f → Measurable g → Antitone f → Monotone g →
    (∀ ω, f (mask F ω) = f ω) →
    ∫⁻ ω, f ω * g ω ∂law w ≤ (∫⁻ ω, f ω ∂law w) * ∫⁻ ω, g ω ∂law w := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f g hf hg _ _ h
    have h1 : ∀ ω, f ω = f (mask ∅ 0) := fun ω => by
      rw [← h ω]; congr 1; funext e; simp [mask]
    simp_rw [h1]
    rw [lintegral_const_mul _ hg]; simp
  | insert e F _ ih =>
    intro f g hf hg hfm hgm h
    rw [lintegral_bond e w (f := fun ω => f ω * g ω) (hf.mul hg), lintegral_bond e w hf,
      lintegral_bond e w hg]
    have key : ∀ c, ∫⁻ ω, f (setb e c ω) * g (setb e c ω) ∂law w ≤
        (∫⁻ ω, f (setb e c ω) ∂law w) * ∫⁻ ω, g (setb e c ω) ∂law w := fun c =>
      ih (hf.comp (measurable_setb e c)) (hg.comp (measurable_setb e c))
        (fun _ _ h => hfm (setb_mono e c h)) (fun _ _ h => hgm (setb_mono e c h)) fun ω => by
          rw [← h, ← h (setb e c ω), mask_insert_setb (by simp)]
    refine (add_le_add (mul_le_mul_right (key 0) _) (mul_le_mul_right (key 1) _)).trans ?_
    exact scalar_harris (ber_add _)
      (lintegral_mono fun ω => hfm (setb_le_setb e (by decide) ω))
      (lintegral_mono fun ω => hgm (setb_le_setb e (by decide) ω))

/-- Harris: two increasing functions, one of them depending on finitely many bonds. -/
lemma harris_mono_fin (w : Bond d → ℝ≥0) (F : Finset (Bond d)) :
    ∀ {f g : Config d → ℝ≥0∞}, Measurable f → Measurable g → Monotone f → Monotone g →
    (∀ ω, f (mask F ω) = f ω) →
    (∫⁻ ω, f ω ∂law w) * ∫⁻ ω, g ω ∂law w ≤ ∫⁻ ω, f ω * g ω ∂law w := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro f g hf hg _ _ h
    have h1 : ∀ ω, f ω = f (mask ∅ 0) := fun ω => by
      rw [← h ω]; congr 1; funext e; simp [mask]
    simp_rw [h1]
    rw [lintegral_const_mul _ hg]; simp
  | insert e F _ ih =>
    intro f g hf hg hfm hgm h
    rw [lintegral_bond e w (f := fun ω => f ω * g ω) (hf.mul hg), lintegral_bond e w hf,
      lintegral_bond e w hg]
    have key : ∀ c, (∫⁻ ω, f (setb e c ω) ∂law w) * ∫⁻ ω, g (setb e c ω) ∂law w ≤
        ∫⁻ ω, f (setb e c ω) * g (setb e c ω) ∂law w := fun c =>
      ih (hf.comp (measurable_setb e c)) (hg.comp (measurable_setb e c))
        (fun _ _ h => hfm (setb_mono e c h)) (fun _ _ h => hgm (setb_mono e c h)) fun ω => by
          rw [← h, ← h (setb e c ω), mask_insert_setb (by simp)]
    refine le_trans ?_ (add_le_add (mul_le_mul_right (key 0) _) (mul_le_mul_right (key 1) _))
    exact scalar_harris' (ber_add _)
      (lintegral_mono fun ω => hfm (setb_le_setb e (by decide) ω))
      (lintegral_mono fun ω => hgm (setb_le_setb e (by decide) ω))

/-! ### Part C: measurability, selection of a first open witness, translation -/

open Classical in
/-- Indicator of a proposition. -/
def I (p : Prop) : ℝ≥0∞ := if p then 1 else 0

lemma I_true {p : Prop} (h : p) : I p = 1 := by simp [I, h]
lemma I_false {p : Prop} (h : ¬p) : I p = 0 := by simp [I, h]
lemma I_mono {p q : Prop} (h : p → q) : I p ≤ I q := by
  by_cases hp : p
  · rw [I_true hp, I_true (h hp)]
  · rw [I_false hp]; exact zero_le
lemma I_le_one (p : Prop) : I p ≤ 1 := (I_mono fun _ => trivial).trans (I_true trivial).le
lemma I_and (p q : Prop) : I (p ∧ q) = I p * I q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [I, hp, hq]
lemma I_congr {p q : Prop} (h : p ↔ q) : I p = I q := by rw [propext h]
lemma I_mul_self (p : Prop) : I p * I p = I p := by rw [← I_and, and_self_iff]

lemma measurable_I {α : Type*} [MeasurableSpace α] {p : α → Prop} (h : MeasurableSet {a | p a}) :
    Measurable fun a => I (p a) := by
  classical
  exact Measurable.ite h measurable_const measurable_const

lemma lintegral_I {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : α → Prop}
    (h : MeasurableSet {a | p a}) : ∫⁻ a, I (p a) ∂μ = μ {a | p a} := by
  classical
  have : (fun a => I (p a)) = Set.indicator {a | p a} 1 := by
    funext a; by_cases hp : p a <;> simp [I, hp]
  rw [this, lintegral_indicator_one h]

lemma I_exists_le {ι : Type*} (p : ι → Prop) : I (∃ i, p i) ≤ ∑' i, I (p i) := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    calc I (∃ i, p i) ≤ 1 := I_le_one _
      _ = I (p i) := (I_true hi).symm
      _ ≤ _ := ENNReal.le_tsum (f := fun i => I (p i)) i
  · rw [I_false h]; exact zero_le

/-- The number of vertices of a set. -/
def vol (A : Set (Site d)) : ℝ≥0∞ := ((A.encard : ℕ∞) : ℝ≥0∞)

lemma vol_eq_tsum (A : Set (Site d)) : vol A = ∑' y, I (y ∈ A) := by
  classical
  rw [vol, ← ENNReal.tsum_set_one, tsum_subtype A (fun _ => (1 : ℝ≥0∞))]
  refine tsum_congr fun y => ?_
  by_cases h : y ∈ A <;> simp [I, h]

lemma vol_mono {A B : Set (Site d)} (h : A ⊆ B) : vol A ≤ vol B := by
  rw [vol_eq_tsum, vol_eq_tsum]
  exact ENNReal.tsum_le_tsum fun y => I_mono fun hy => h hy

lemma vol_finset (A : Finset (Site d)) : vol (A : Set (Site d)) = A.card := by
  simp [vol, Set.encard_coe_eq_coe_finsetCard]

lemma vol_union_le (A B : Set (Site d)) : vol (A ∪ B) ≤ vol A + vol B := by
  rw [vol_eq_tsum, vol_eq_tsum, vol_eq_tsum, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases h : y ∈ A
  · exact (I_le_one _).trans (by rw [I_true h]; exact le_self_add)
  · refine (I_mono (q := y ∈ B) fun h' => h'.resolve_left h).trans le_add_self

lemma vol_eq_top_iff {A : Set (Site d)} : vol A = ⊤ ↔ A.Infinite := by
  simp [vol, Set.encard_eq_top_iff]

lemma finite_of_vol {A : Set (Site d)} (h : vol A ≠ ⊤) : A.Finite :=
  Set.not_infinite.1 fun h' => h (vol_eq_top_iff.2 h')

lemma measurable_vol {A : Config d → Set (Site d)} (h : ∀ y, MeasurableSet {ω | y ∈ A ω}) :
    Measurable fun ω => vol (A ω) := by
  simp_rw [vol_eq_tsum]
  exact Measurable.tsum fun y => measurable_I (h y)

lemma lintegral_vol (μ : Measure (Config d)) {A : Config d → Set (Site d)}
    (h : ∀ y, MeasurableSet {ω | y ∈ A ω}) : ∫⁻ ω, vol (A ω) ∂μ = ∑' y, μ {ω | y ∈ A ω} := by
  simp_rw [vol_eq_tsum]
  rw [lintegral_tsum fun y => (measurable_I (h y)).aemeasurable]
  exact tsum_congr fun y => lintegral_I μ (h y)

lemma ms_open (e : Bond d) : MeasurableSet {ω : Config d | ω e = 1} :=
  measurable_pi_apply e (measurableSet_singleton 1)

lemma ms_nbr (x y : Site d) : MeasurableSet {ω : Config d | y ∈ neighbours ω x} := by
  by_cases h : x = y
  · have : {ω : Config d | y ∈ neighbours ω x} = ∅ := by ext ω; simp [mem_nbr, h]
    rw [this]; exact MeasurableSet.empty
  · have : {ω : Config d | y ∈ neighbours ω x} = {ω | ω (bd x y h) = 1} := by
      ext ω; simp [mem_nbr, h]
    rw [this]; exact ms_open _

lemma ms_ball (x y : Site d) (n : ℕ) : MeasurableSet {ω : Config d | y ∈ ball ω x n} := by
  induction n generalizing y with
  | zero => exact MeasurableSet.const (y ∈ ({x} : Set (Site d)))
  | succ n ih =>
    have : {ω : Config d | y ∈ ball ω x (n + 1)} = {ω | y ∈ ball ω x n} ∪
        ⋃ z, ({ω | z ∈ ball ω x n} ∩ {ω | y ∈ neighbours ω z}) := by
      ext ω; simp [ball]
    rw [this]
    exact (ih y).union (MeasurableSet.iUnion fun z => (ih z).inter (ms_nbr z y))

lemma ms_cluster (x y : Site d) : MeasurableSet {ω : Config d | y ∈ cluster ω x} := by
  have : {ω : Config d | y ∈ cluster ω x} = ⋃ n, {ω | y ∈ ball ω x n} := by
    ext ω; simp [mem_cluster]
  rw [this]
  exact MeasurableSet.iUnion fun n => ms_ball x y n

lemma ms_set_eq {f : Config d → Set (Site d)} (h : ∀ y, MeasurableSet {ω | y ∈ f ω})
    (A : Set (Site d)) : MeasurableSet {ω | f ω = A} := by
  have : {ω | f ω = A} = ⋂ y, {ω | y ∈ f ω ↔ y ∈ A} := by
    ext ω; simp [Set.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun y => ?_
  by_cases hy : y ∈ A
  · simpa [hy] using h y
  · have : {ω | y ∈ f ω ↔ y ∈ A} = {ω | y ∈ f ω}ᶜ := by ext ω; simp [hy]
    rw [this]; exact (h y).compl

lemma measurable_vol_ball (x : Site d) (n : ℕ) : Measurable fun ω => vol (ball ω x n) :=
  measurable_vol fun y => ms_ball x y n
lemma measurable_vol_cluster (x : Site d) : Measurable fun ω => vol (cluster ω x) :=
  measurable_vol fun y => ms_cluster x y

lemma ms_finiteDegrees : MeasurableSet {ω : Config d | FiniteDegrees ω} := by
  have : {ω : Config d | FiniteDegrees ω} = ⋂ x, {ω | vol (neighbours ω x) ≠ ⊤} := by
    ext ω; simp [FiniteDegrees, vol_eq_top_iff, Set.not_infinite]
  rw [this]
  exact MeasurableSet.iInter fun x =>
    (measurable_vol fun y => ms_nbr x y) (measurableSet_singleton ⊤).compl

lemma sup_ind {ω : Config d} {Γ : Finset (Bond d)} (h : ∀ e ∈ Γ, ω e = 1) : ω ⊔ ind Γ = ω :=
  sup_eq_left.2 (ind_le.2 h)

lemma measurable_sup_ind (Γ : Finset (Bond d)) : Measurable fun ω : Config d => ω ⊔ ind Γ :=
  measurable_sup_config.comp (measurable_id.prodMk measurable_const)

lemma ms_allOpen (Γ : Finset (Bond d)) : MeasurableSet {ω : Config d | ∀ e ∈ Γ, ω e = 1} :=
  measurableSet_cyl 1 Γ

/-- Conditioning on the first open member of a countable family of finite bond sets. -/
lemma selection (w : Bond d → ℝ≥0) (G : Set (Finset (Bond d))) {g : Config d → ℝ≥0∞}
    (hg : Measurable g) (hm : Monotone g) (M : ℝ≥0∞)
    (hM : ∀ Γ ∈ G, ∫⁻ ω, g (ω ⊔ ind Γ) ∂law w ≤ M) :
    ∫⁻ ω, I (∃ Γ ∈ G, ∀ e ∈ Γ, ω e = 1) * g ω ∂law w ≤
      M * law w {ω | ∃ Γ ∈ G, ∀ e ∈ Γ, ω e = 1} := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat (Finset (Bond d))
  set opn : Finset (Bond d) → Config d → Prop := fun Γ ω => ∀ e ∈ Γ, ω e = 1 with hopn
  set D : Finset (Bond d) → Config d → Prop := fun Γ ω => ∀ Γ' ∈ G, f Γ' < f Γ → ¬ opn Γ' ω with hD
  have hsplit : ∀ ω : Config d, I (∃ Γ ∈ G, ∀ e ∈ Γ, ω e = 1) =
      ∑' Γ, I (Γ ∈ G ∧ opn Γ ω ∧ D Γ ω) := by
    intro ω
    change I (∃ Γ ∈ G, opn Γ ω) = _
    by_cases h : ∃ Γ ∈ G, opn Γ ω
    · have h' : ∃ n, ∃ Γ ∈ G, opn Γ ω ∧ f Γ = n := by
        obtain ⟨Γ, h1, h2⟩ := h; exact ⟨_, Γ, h1, h2, rfl⟩
      obtain ⟨Γ, h1, h2, h3⟩ := Nat.find_spec h'
      have h4 : D Γ ω := fun Γ' h5 h6 h7 => by
        rw [h3] at h6
        exact Nat.find_min h' h6 ⟨Γ', h5, h7, rfl⟩
      rw [I_true h, tsum_eq_single Γ, I_true ⟨h1, h2, h4⟩]
      rintro Γ' hne
      refine I_false ?_
      rintro ⟨h5, h6, h7⟩
      rcases lt_trichotomy (f Γ) (f Γ') with h8 | h8 | h8
      · exact h7 Γ h1 h8 h2
      · exact hne (hf h8).symm
      · exact h4 Γ' h5 h8 h6
    · rw [I_false h]
      symm
      rw [ENNReal.tsum_eq_zero]
      exact fun Γ => I_false fun h' => h ⟨Γ, h'.1, h'.2.1⟩
  have msD : ∀ Γ, MeasurableSet {ω | D Γ ω} := by
    intro Γ
    have : {ω | D Γ ω} = ⋂ Γ' ∈ {Γ' | Γ' ∈ G ∧ f Γ' < f Γ}, {ω | opn Γ' ω}ᶜ := by
      ext ω; simp [hD]
    rw [this]
    exact MeasurableSet.biInter (Set.to_countable _) fun Γ' _ => (ms_allOpen Γ').compl
  have ms1 : ∀ Γ, MeasurableSet {ω | Γ ∈ G ∧ opn Γ ω ∧ D Γ ω} := fun Γ =>
    (MeasurableSet.const _).inter ((ms_allOpen Γ).inter (msD Γ))
  have ms2 : MeasurableSet {ω : Config d | ∃ Γ ∈ G, ∀ e ∈ Γ, ω e = 1} := by
    change MeasurableSet {ω : Config d | ∃ Γ ∈ G, opn Γ ω}
    have : {ω : Config d | ∃ Γ ∈ G, opn Γ ω} = ⋃ Γ ∈ G, {ω | opn Γ ω} := by ext ω; simp
    rw [this]
    exact MeasurableSet.biUnion (Set.to_countable _) fun Γ _ => ms_allOpen Γ
  have mm : ∀ Γ, Measurable fun ω => I (Γ ∈ G ∧ opn Γ ω ∧ D Γ ω) * g ω :=
    fun Γ => (measurable_I (ms1 Γ)).mul hg
  rw [← lintegral_I _ ms2]
  simp_rw [hsplit, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun Γ => (mm Γ).aemeasurable,
    lintegral_tsum fun Γ => (measurable_I (ms1 Γ)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun Γ => ?_
  by_cases hΓ : Γ ∈ G
  swap
  · have : ∀ ω, I (Γ ∈ G ∧ opn Γ ω ∧ D Γ ω) = 0 := fun ω => I_false fun h => hΓ h.1
    simp [this]
  have e1 : ∀ ω, I (Γ ∈ G ∧ opn Γ ω ∧ D Γ ω) = I (opn Γ ω) * I (D Γ (ω ⊔ ind Γ)) := by
    intro ω
    rw [← I_and]
    refine I_congr ⟨fun h => ⟨h.2.1, by rw [sup_ind h.2.1]; exact h.2.2⟩, fun h => ⟨hΓ, h.1, ?_⟩⟩
    have := h.2; rwa [sup_ind h.1] at this
  have e2 : ∀ ω, I (Γ ∈ G ∧ opn Γ ω ∧ D Γ ω) * g ω =
      I (opn Γ ω) * (I (D Γ (ω ⊔ ind Γ)) * g (ω ⊔ ind Γ)) := by
    intro ω
    rw [e1]
    by_cases h : opn Γ ω
    · rw [sup_ind h, mul_assoc]
    · rw [I_false h]; simp
  have mD : Measurable fun ω => I (D Γ (ω ⊔ ind Γ)) :=
    (measurable_I (msD Γ)).comp (measurable_sup_ind Γ)
  have mg : Measurable fun ω => g (ω ⊔ ind Γ) := hg.comp (measurable_sup_ind Γ)
  have mo : Measurable fun ω => I (opn Γ ω) := measurable_I (ms_allOpen Γ)
  have ho : ∀ ω : Config d, I (opn Γ (mask Γ ω)) = I (opn Γ ω) := fun ω =>
    I_congr (forall₂_congr fun e he => by rw [mask_apply_of_mem (by simpa using he)])
  have hs : ∀ ω : Config d, mask (Γ : Set (Bond d))ᶜ ω ⊔ ind Γ = ω ⊔ ind Γ := by
    intro ω; funext e
    apply fin2_ext
    simp only [Pi.sup_apply, fin2_sup_one, mask_eq_one, ind_eq_one, Set.mem_compl_iff,
      Finset.mem_coe]
    tauto
  simp_rw [e2, e1]
  have mDg : Measurable fun ω => I (D Γ (ω ⊔ ind Γ)) * g (ω ⊔ ind Γ) := mD.mul mg
  rw [lintegral_mul_indep Γ w mo mDg ho (fun ω => by simp only [hs]),
    lintegral_mul_indep Γ w mo mD ho (fun ω => by simp only [hs])]
  have hfin : {Γ' | f Γ' < f Γ}.Finite :=
    Set.Finite.preimage hf.injOn (Set.finite_lt_nat (f Γ))
  have key := harris_anti w (hfin.toFinset.biUnion id) (f := fun ω => I (D Γ (ω ⊔ ind Γ)))
    (g := fun ω => g (ω ⊔ ind Γ)) mD mg
    (fun ω η h => I_mono fun h1 Γ' h2 h3 h4 => h1 Γ' h2 h3 fun e he =>
      one_of_le (sup_le_sup_right h (ind Γ) e) (h4 e he))
    (fun ω η h => hm (sup_le_sup_right h _))
    (fun ω => I_congr (forall₃_congr fun Γ' h2 h3 => not_congr (forall₂_congr fun e he => by
      have : e ∈ ((hfin.toFinset.biUnion id : Finset (Bond d)) : Set (Bond d)) := by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]
        exact ⟨Γ', by simpa using h3, he⟩
      simp only [Pi.sup_apply, mask_apply_of_mem this])))
  calc _ ≤ (∫⁻ ω, I (opn Γ ω) ∂law w) * ((∫⁻ ω, I (D Γ (ω ⊔ ind Γ)) ∂law w) * M) := by
        gcongr
        exact key.trans (mul_le_mul_right (hM Γ hΓ) _)
    _ = _ := by ring

/-- Translate of a bond. -/
def tr (v : Site d) (e : Bond d) : Bond d :=
  ⟨e.val.map (addRightEmbedding v), by rw [Finset.card_map]; exact e.2⟩

lemma tr_bd (v x y : Site d) (h : x ≠ y) :
    tr v (bd x y h) = bd (x + v) (y + v) (fun h' => h (add_right_cancel h')) :=
  Subtype.ext (by simp [tr, bd, Finset.map_insert])

lemma tr_injective (v : Site d) : Function.Injective (tr (d := d) v) := fun _ _ h =>
  Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))

/-- Translate of a configuration. -/
def shift (v : Site d) (ω : Config d) : Config d := fun e => ω (tr v e)

lemma measurable_shift (v : Site d) : Measurable (shift (d := d) v) :=
  measurable_pi_iff.2 fun e => measurable_pi_apply (tr v e)

lemma law_shift (v : Site d) (w : Bond d → ℝ≥0) (h : ∀ e, w (tr v e) = w e) :
    (law w).map (shift v) = law w := by
  classical
  refine ext_cyl 0 fun F => ?_
  rw [Measure.map_apply (measurable_shift v) (measurableSet_cyl _ _)]
  have : shift v ⁻¹' cyl 0 F = cyl 0 (F.image (tr v)) := by
    ext ω; simp only [cyl, shift, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_image]
    exact ⟨fun h e ⟨e', he, h'⟩ => h' ▸ h e' he, fun h e he => h _ ⟨e, he, rfl⟩⟩
  rw [this, law_cyl_zero, law_cyl_zero, Finset.prod_image fun _ _ _ _ h => tr_injective v h]
  exact Finset.prod_congr rfl fun e _ => by rw [h]

lemma nbr_shift (v x y : Site d) (ω : Config d) :
    y ∈ neighbours (shift v ω) x ↔ y + v ∈ neighbours ω (x + v) := by
  simp only [mem_nbr, shift, tr_bd]
  exact ⟨fun ⟨h, h1⟩ => ⟨fun h' => h (add_right_cancel h'), h1⟩,
    fun ⟨h, h1⟩ => ⟨fun h' => h (h' ▸ rfl), h1⟩⟩

lemma ball_shift (v x y : Site d) (n : ℕ) (ω : Config d) :
    y ∈ ball (shift v ω) x n ↔ y + v ∈ ball ω (x + v) n := by
  induction n generalizing y with
  | zero => simp [ball]
  | succ n ih =>
    simp only [ball, Set.mem_union, Set.mem_ofPred_eq, ih, nbr_shift]
    refine or_congr Iff.rfl ⟨fun ⟨z, h1, h2⟩ => ⟨z + v, h1, h2⟩, fun ⟨z, h1, h2⟩ => ⟨z - v, ?_, ?_⟩⟩
    · simpa using h1
    · simpa using h2

lemma cluster_shift (v x y : Site d) (ω : Config d) :
    y ∈ cluster (shift v ω) x ↔ y + v ∈ cluster ω (x + v) := by
  simp [mem_cluster, ball_shift]

lemma vol_shift {A B : Set (Site d)} (v : Site d) (h : ∀ y, y ∈ A ↔ y + v ∈ B) : vol A = vol B := by
  rw [vol_eq_tsum, vol_eq_tsum, ← (Equiv.addRight v).tsum_eq fun y => I (y ∈ B)]
  exact tsum_congr fun y => I_congr (h y)

/-- Bond intensities coming from a function on the lattice. -/
def bw (J : Site d → ℝ≥0) (e : Bond d) : ℝ≥0 := (∑ x ∈ e.val, ∑ y ∈ e.val, J (x - y)) / 2

lemma bw_tr (J : Site d → ℝ≥0) (v : Site d) (e : Bond d) : bw J (tr v e) = bw J e := by
  simp [bw, tr, Finset.sum_map]

/-- Symmetric functions vanishing at the origin. -/
structure Sym (J : Site d → ℝ≥0) : Prop where
  zero : J 0 = 0
  neg : ∀ x, J (-x) = J x

lemma bw_bd {J : Site d → ℝ≥0} (hJ : Sym J) (x y : Site d) (h : x ≠ y) :
    bw J (bd x y h) = J (y - x) := by
  have h1 : J (x - y) = J (y - x) := by rw [← hJ.neg, neg_sub]
  simp [bw, bd, Finset.sum_pair h, hJ.zero, h1]

lemma bw_add (J H : Site d → ℝ≥0) : bw (J + H) = bw J + bw H := by
  funext e; simp [bw, Finset.sum_add_distrib, add_div]

lemma bw_mono {J H : Site d → ℝ≥0} (h : J ≤ H) : bw J ≤ bw H := fun e => by
  unfold bw; gcongr; exact h _

/-- The law with translation-invariant intensity `J`. -/
abbrev tlaw (J : Site d → ℝ≥0) : Measure (Config d) := law (bw J)

lemma lintegral_shift (J : Site d → ℝ≥0) (v : Site d) {f : Config d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (shift v ω) ∂tlaw J = ∫⁻ ω, f ω ∂tlaw J := by
  have h := lintegral_map (μ := tlaw J) hf (measurable_shift v)
  rw [show (tlaw J).map (shift v) = tlaw J from law_shift v (bw J) (bw_tr J v)] at h
  exact h.symm

lemma lintegral_ball (J : Site d → ℝ≥0) (x : Site d) (n : ℕ) :
    ∫⁻ ω, vol (ball ω x n) ∂tlaw J = ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J := by
  rw [← lintegral_shift J x (measurable_vol_ball 0 n)]
  refine lintegral_congr fun ω => (vol_shift x fun y => ?_).symm
  rw [ball_shift, zero_add]

/-- Expected cluster size. -/
def chi (J : Site d → ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, vol (cluster ω 0) ∂tlaw J

lemma lintegral_cluster (J : Site d → ℝ≥0) (x : Site d) (f : ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ ω, f (vol (cluster ω x)) ∂tlaw J = ∫⁻ ω, f (vol (cluster ω 0)) ∂tlaw J := by
  rw [← lintegral_shift J x (f := fun ω => f (vol (cluster ω 0)))
    (hf.comp (measurable_vol_cluster 0))]
  refine lintegral_congr fun ω => congrArg f (vol_shift x fun y => ?_).symm
  rw [cluster_shift, zero_add]

/-- Total intensity. -/
def tot (J : Site d → ℝ≥0) : ℝ≥0∞ := ∑' x, (J x : ℝ≥0∞)

lemma tsum_sub (J : Site d → ℝ≥0) (x : Site d) : ∑' y, (J (y - x) : ℝ≥0∞) = tot J :=
  (Equiv.subRight x).tsum_eq fun y => (J y : ℝ≥0∞)

lemma law_nbr_le {J : Site d → ℝ≥0} (hJ : Sym J) (x y : Site d) :
    tlaw J {ω | y ∈ neighbours ω x} ≤ J (y - x) := by
  by_cases h : x = y
  · have : {ω : Config d | y ∈ neighbours ω x} = ∅ := by ext ω; simp [mem_nbr, h]
    rw [this]; simp
  · have : {ω : Config d | y ∈ neighbours ω x} = {ω | ω (bd x y h) = 1} := by
      ext ω; simp [mem_nbr, h]
    rw [this, ← bw_bd hJ x y h]; exact law_open_le _ _

lemma lintegral_deg_le {J : Site d → ℝ≥0} (hJ : Sym J) (x : Site d) :
    ∫⁻ ω, vol (neighbours ω x) ∂tlaw J ≤ tot J := by
  rw [lintegral_vol _ fun y => ms_nbr x y, ← tsum_sub J x]
  exact ENNReal.tsum_le_tsum fun y => law_nbr_le hJ x y

lemma ae_finiteDegrees {J : Site d → ℝ≥0} (hJ : Sym J) (h : tot J ≠ ⊤) :
    ∀ᵐ ω ∂tlaw J, FiniteDegrees ω := by
  refine ae_all_iff.2 fun x => ?_
  filter_upwards [ae_lt_top (measurable_vol fun y => ms_nbr x y)
    (ne_top_of_le_ne_top h (lintegral_deg_le hJ x))] with ω hω
  exact finite_of_vol hω.ne

/-- The nonnegative version of an interaction at parameter `a`. -/
def scal (a : ℝ) (J : Site d → ℝ) : Site d → ℝ≥0 := fun x => (a * J x).toNNReal

lemma scal_sym {J : Site d → ℝ} (hJ : Interaction J) (a : ℝ) : Sym (scal a J) :=
  ⟨by simp [scal, hJ.1], fun x => by simp [scal, hJ.2.2.1 x]⟩

lemma scal_coe {J : Site d → ℝ} (hJ : Interaction J) {a : ℝ} (ha : 0 ≤ a) (x : Site d) :
    (scal a J x : ℝ) = a * J x := Real.coe_toNNReal _ (mul_nonneg ha (hJ.2.1 x))

lemma bw_scal {J : Site d → ℝ} (hJ : Interaction J) {a : ℝ} (ha : 0 ≤ a) (e : Bond d) :
    (bw (scal a J) e : ℝ) = a * bondWeight J e := by
  simp only [bw, bondWeight, NNReal.coe_div, NNReal.coe_sum, scal_coe hJ ha]
  simp only [← Finset.mul_sum]
  simp [mul_div_assoc]

lemma perc_eq {J : Site d → ℝ} (hJ : Interaction J) {P : ℝ → Measure (Config d)}
    (hP : Percolation J P) {a : ℝ} (ha : 0 ≤ a) : P a = tlaw (scal a J) := by
  have := (hP a ha).1
  refine ext_cyl 1 fun F => ?_
  have h := (hP a ha).2 F
  rw [law_cyl_one, ← ENNReal.ofReal_prod_of_nonneg (fun e _ => by simp), ← ENNReal.ofReal_toReal
    (measure_ne_top (P a) _)]
  congr 1
  change (P a).real {ω | ∀ e ∈ F, ω e = 1} = _
  rw [h]
  exact Finset.prod_congr rfl fun e _ => by rw [bw_scal hJ ha]

lemma tot_scal {J : Site d → ℝ} (hJ : Interaction J) (a : ℝ) : tot (scal a J) ≠ ⊤ := by
  have h : Summable fun x => (a * J x) := hJ.2.2.2.mul_left a
  have h2 : Summable (scal a J) := by
    have := h.abs.toNNReal
    refine NNReal.summable_of_le (fun x => ?_) this
    exact Real.toNNReal_le_toNNReal (le_abs_self _)
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 h2

/-! ### Part D: exploration, sprinkling, sharpness -/

lemma vol_cluster_le {ω : Config d} {x : Site d} {L : ℝ≥0∞} (h : ∀ n, vol (ball ω x n) ≤ L) :
    vol (cluster ω x) ≤ L := by
  classical
  rw [vol_eq_tsum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨n, hn⟩ : ∃ n, ∀ y ∈ s, y ∈ cluster ω x → y ∈ ball ω x n := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert z s _ ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases hz : z ∈ cluster ω x
      · obtain ⟨m, hm⟩ := mem_cluster.1 hz
        refine ⟨max n m, fun y hy hy' => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact ball_le _ _ (le_max_right _ _) hm
        · exact ball_le _ _ (le_max_left _ _) (hn y hy hy')
      · refine ⟨n, fun y hy hy' => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact absurd hy' hz
        · exact hn y hy hy'
  calc ∑ y ∈ s, I (y ∈ cluster ω x) ≤ ∑ y ∈ s, I (y ∈ ball ω x n) :=
        Finset.sum_le_sum fun y hy => I_mono (hn y hy)
    _ ≤ ∑' y, I (y ∈ ball ω x n) := ENNReal.sum_le_tsum s
    _ ≤ L := by rw [← vol_eq_tsum]; exact h n

lemma vol_cluster_eq (ω : Config d) (x : Site d) :
    vol (cluster ω x) = ⨆ n, vol (ball ω x n) :=
  le_antisymm (vol_cluster_le fun n => le_iSup (fun n => vol (ball ω x n)) n)
    (iSup_le fun n => vol_mono (ball_subset_cluster ω x n))

lemma lintegral_cluster_le (μ : Measure (Config d)) {x : Site d} {L : ℝ≥0∞}
    (h : ∀ n, ∫⁻ ω, vol (ball ω x n) ∂μ ≤ L) : ∫⁻ ω, vol (cluster ω x) ∂μ ≤ L := by
  simp_rw [vol_cluster_eq]
  rw [lintegral_iSup (fun n => measurable_vol_ball x n)
    (fun m n h ω => vol_mono (ball_le ω x h))]
  exact iSup_le h

lemma lintegral_add' (w v : Bond d → ℝ≥0) {f : Config d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law (w + v) = ∫⁻ q, f (q.1 ⊔ q.2) ∂(law w).prod (law v) := by
  rw [← law_add, lintegral_map hf measurable_sup_config]

lemma mask_sup (T : Set (Bond d)) (ω η : Config d) : mask T (ω ⊔ η) = mask T ω ⊔ mask T η := by
  funext e
  by_cases h : e ∈ T <;> simp [mask, h]

/-- Independence of the bonds in `T` and outside `T` for two superposed graphs. -/
lemma decouple2 (T : Set (Bond d)) (w v : Bond d → ℝ≥0) {f h g : Config d → ℝ≥0∞}
    (hf : Measurable f) (hh : Measurable h) (hg : Measurable g)
    (hfT : ∀ ω, f (mask T ω) = f ω) (hhT : ∀ ω, h (mask T ω) = h ω) :
    ∫⁻ q, f q.1 * h q.2 * g (mask Tᶜ (q.1 ⊔ q.2)) ∂(law w).prod (law v) =
      (∫⁻ ω, f ω ∂law w) * (∫⁻ ω, h ω ∂law v) * ∫⁻ ω, g (mask Tᶜ ω) ∂law (w + v) := by
  have mG : Measurable fun q : Config d × Config d => g (mask Tᶜ (q.1 ⊔ q.2)) :=
    (hg.comp (measurable_mask _)).comp measurable_sup_config
  have mI : Measurable fun ω : Config d => ∫⁻ η, g (mask Tᶜ (ω ⊔ η)) ∂law v :=
    mG.lintegral_prod_right'
  have m1 : Measurable fun q : Config d × Config d => f q.1 * h q.2 * g (mask Tᶜ (q.1 ⊔ q.2)) :=
    ((hf.comp measurable_fst).mul (hh.comp measurable_snd)).mul mG
  have hTT : ∀ ω : Config d, mask Tᶜ (mask Tᶜ ω) = mask Tᶜ ω := fun ω => by
    rw [mask_mask, Set.inter_self]
  rw [lintegral_prod _ m1.aemeasurable]
  have inner : ∀ ω, ∫⁻ η, f ω * h η * g (mask Tᶜ (ω ⊔ η)) ∂law v =
      f ω * ((∫⁻ η, h η ∂law v) * ∫⁻ η, g (mask Tᶜ (ω ⊔ η)) ∂law v) := by
    intro ω
    have m2 : Measurable fun η : Config d => g (mask Tᶜ (ω ⊔ η)) :=
      mG.comp measurable_prodMk_left
    have m3 : Measurable fun η : Config d => h η * g (mask Tᶜ (ω ⊔ η)) := hh.mul m2
    simp_rw [mul_assoc]
    rw [lintegral_const_mul _ m3, lintegral_mul_indep T v hh m2 hhT]
    intro η
    simp only [mask_sup, hTT]
  simp_rw [inner]
  have m4 : Measurable fun ω => (∫⁻ η, h η ∂law v) * ∫⁻ η, g (mask Tᶜ (ω ⊔ η)) ∂law v :=
    mI.const_mul _
  rw [lintegral_mul_indep T w hf m4 hfT, lintegral_const_mul _ mI, lintegral_add w v
    (f := fun ω => g (mask Tᶜ ω)) (hg.comp (measurable_mask _)), mul_assoc]
  intro ω
  simp only [mask_sup, hTT]

lemma I_nbr_mask {A : Set (Site d)} {a : Site d} (ha : a ∈ A) (z : Site d) (ω : Config d) :
    I (z ∈ neighbours (mask (touch A) ω) a) = I (z ∈ neighbours ω a) := by
  rw [nbr_mask_touch ha]

/-- Expansion over the value of a finite random set. -/
lemma I_finset_sum {A : Set (Site d)} (hA : A.Finite) (F : Set (Site d) → ℝ≥0∞) :
    F A = ∑' B : Finset (Site d), I (A = (B : Set (Site d))) * F B := by
  rw [tsum_eq_single hA.toFinset]
  · simp [I_true]
  · intro B hB
    rw [I_false, zero_mul]
    rintro h
    exact hB (by ext; simp [h])

lemma I_finset_sum_le (A : Set (Site d)) (F : Set (Site d) → ℝ≥0∞) :
    ∑' B : Finset (Site d), I (A = (B : Set (Site d))) * F B ≤ F A := by
  by_cases hA : A.Finite
  · exact (I_finset_sum hA F).ge
  · have : ∀ B : Finset (Site d), I (A = (B : Set (Site d))) * F B = 0 := fun B => by
      rw [I_false, zero_mul]
      rintro rfl
      exact hA B.finite_toSet
    simp [this]

/-- Exploration of the origin cluster of a first graph, followed by an exit through a second,
independent graph into the unexplored part of the union. -/
lemma sprinkle_gen {J H : Site d → ℝ≥0} (hH : Sym H) {ψ : Set (Site d) → ℝ≥0∞}
    {g : Site d → Config d → ℝ≥0∞} (hg : ∀ z, Measurable (g z)) {M : ℝ≥0∞}
    (hM : ∀ z T, ∫⁻ ω, g z (mask T ω) ∂tlaw (J + H) ≤ M) (hJ : chi J ≠ ⊤) :
    ∫⁻ q : Config d × Config d, ψ (cluster q.1 0) * ∑' a, ∑' z,
        I (a ∈ cluster q.1 0 ∧ z ∉ cluster q.1 0) * (I (z ∈ neighbours q.2 a) *
          g z (mask (touch (cluster q.1 0))ᶜ (q.1 ⊔ q.2))) ∂(tlaw J).prod (tlaw H) ≤
      (∫⁻ ω, ψ (cluster ω 0) * vol (cluster ω 0) ∂tlaw J) * tot H * M := by
  have hfin : ∀ᵐ q ∂(tlaw J).prod (tlaw H), (cluster q.1 0).Finite := by
    have h1 : ∀ᵐ ω ∂tlaw J, (cluster ω 0).Finite := by
      filter_upwards [ae_lt_top (measurable_vol_cluster 0) hJ] with ω hω
      exact finite_of_vol hω.ne
    exact Measure.quasiMeasurePreserving_fst.ae h1
  let t : Finset (Site d) → Site d → Site d → Config d × Config d → ℝ≥0∞ := fun B a z q =>
    ψ B * I (a ∈ B ∧ z ∉ B) * (I (cluster q.1 0 = (B : Set (Site d))) * I (z ∈ neighbours q.2 a) *
      g z (mask (touch (B : Set (Site d)))ᶜ (q.1 ⊔ q.2)))
  have mt : ∀ B a z, Measurable (t B a z) := fun B a z => by
    refine Measurable.const_mul ?_ _
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact (measurable_I (ms_set_eq (fun y => ms_cluster 0 y) _)).comp measurable_fst
    · exact (measurable_I (ms_nbr a z)).comp measurable_snd
    · exact ((hg z).comp (measurable_mask _)).comp measurable_sup_config
  have h1 : ∀ᵐ q ∂(tlaw J).prod (tlaw H), ψ (cluster q.1 0) * ∑' a, ∑' z,
        I (a ∈ cluster q.1 0 ∧ z ∉ cluster q.1 0) * (I (z ∈ neighbours q.2 a) *
          g z (mask (touch (cluster q.1 0))ᶜ (q.1 ⊔ q.2))) = ∑' B, ∑' a, ∑' z, t B a z q := by
    filter_upwards [hfin] with q hq
    rw [I_finset_sum hq (fun A => ψ A * ∑' a, ∑' z, I (a ∈ A ∧ z ∉ A) * (I (z ∈ neighbours q.2 a) *
          g z (mask (touch A)ᶜ (q.1 ⊔ q.2))))]
    refine tsum_congr fun B => ?_
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => tsum_congr fun z => ?_
    simp only [t, Finset.mem_coe]; ring
  rw [lintegral_congr_ae h1, lintegral_tsum fun B => (Measurable.tsum fun a =>
    Measurable.tsum fun z => mt B a z).aemeasurable]
  have h2 : ∀ B a z, ∫⁻ q, t B a z q ∂(tlaw J).prod (tlaw H) ≤
      ψ B * I (a ∈ B ∧ z ∉ B) * (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * H (z - a) * M) := by
    intro B a z
    have m0 : Measurable fun ω : Config d => I (cluster ω 0 = (B : Set (Site d))) :=
      measurable_I (ms_set_eq (fun y => ms_cluster 0 y) _)
    have m1 : Measurable fun η : Config d => I (z ∈ neighbours η a) := measurable_I (ms_nbr a z)
    have m2 : Measurable fun q : Config d × Config d =>
        I (cluster q.1 0 = (B : Set (Site d))) * I (z ∈ neighbours q.2 a) *
      g z (mask (touch (B : Set (Site d)))ᶜ (q.1 ⊔ q.2)) :=
      ((m0.comp measurable_fst).mul (m1.comp measurable_snd)).mul
        (((hg z).comp (measurable_mask _)).comp measurable_sup_config)
    simp only [t]
    rw [lintegral_const_mul _ m2]
    by_cases ha : a ∈ B ∧ z ∉ B
    · refine mul_le_mul_right ?_ _
      rw [decouple2 (touch (B : Set (Site d))) (bw J) (bw H) (g := g z) m0 m1 (hg z)
        (fun ω => I_congr cluster_eq_iff_mask) (fun ω => I_nbr_mask (by simpa using ha.1) z ω),
        lintegral_I _ (ms_set_eq (fun y => ms_cluster 0 y) _), lintegral_I _ (ms_nbr a z)]
      refine mul_le_mul' (mul_le_mul' le_rfl (law_nbr_le hH a z)) ?_
      rw [← bw_add]; exact hM z _
    · rw [I_false ha]; simp
  calc _ ≤ ∑' B : Finset (Site d), ∑' a, ∑' z, ψ B * I (a ∈ B ∧ z ∉ B) *
        (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * H (z - a) * M) := by
        refine ENNReal.tsum_le_tsum fun B => ?_
        rw [lintegral_tsum fun a => (Measurable.tsum fun z => mt B a z).aemeasurable]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [lintegral_tsum fun z => (mt B a z).aemeasurable]
        exact ENNReal.tsum_le_tsum fun z => h2 B a z
    _ ≤ ∑' B : Finset (Site d), ψ B * tlaw J {ω | cluster ω 0 = (B : Set (Site d))} *
        (vol (B : Set (Site d)) * tot H * M) := by
        refine ENNReal.tsum_le_tsum fun B => ?_
        rw [vol_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right,
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [← tsum_sub H a, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right,
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun z => ?_
        calc _ ≤ ψ B * I (a ∈ B) *
              (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * H (z - a) * M) := by
              gcongr; exact I_mono fun h => h.1
          _ = _ := by simp only [Finset.mem_coe]; ring
    _ = ∑' B : Finset (Site d), (∫⁻ ω, I (cluster ω 0 = (B : Set (Site d))) *
          (ψ B * vol (B : Set (Site d))) ∂tlaw J) * (tot H * M) := by
        refine tsum_congr fun B => ?_
        have m0 : Measurable fun ω : Config d => I (cluster ω 0 = (B : Set (Site d))) :=
          measurable_I (ms_set_eq (fun y => ms_cluster 0 y) _)
        rw [lintegral_mul_const _ m0, lintegral_I _ (ms_set_eq (fun y => ms_cluster 0 y) _)]
        ring
    _ = (∫⁻ ω, ∑' B : Finset (Site d), I (cluster ω 0 = (B : Set (Site d))) *
          (ψ B * vol (B : Set (Site d))) ∂tlaw J) * (tot H * M) := by
        rw [ENNReal.tsum_mul_right, lintegral_tsum]
        intro B
        exact ((measurable_I (ms_set_eq (fun y => ms_cluster 0 y) _)).mul_const _).aemeasurable
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr with ω
        exact I_finset_sum_le _ (fun A => ψ A * vol A)

lemma sup_nbr {ω η : Config d} {a z : Site d} (h : z ∈ neighbours (ω ⊔ η) a) :
    z ∈ neighbours ω a ∨ z ∈ neighbours η a := by
  obtain ⟨h1, h2⟩ := mem_nbr.1 h
  rcases fin2_sup_one.1 h2 with h3 | h3
  · exact Or.inl (mem_nbr.2 ⟨h1, h3⟩)
  · exact Or.inr (mem_nbr.2 ⟨h1, h3⟩)

/-- Last exit from the old cluster in a union of two graphs. -/
lemma union_exit {ω η : Config d} {y : Site d} {n : ℕ} (hy : y ∈ ball (ω ⊔ η) 0 (n + 1))
    (hyK : y ∉ cluster ω 0) : ∃ a z, (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) ∧
      z ∈ neighbours η a ∧ y ∈ ball (mask (touch (cluster ω 0))ᶜ (ω ⊔ η)) z n := by
  obtain ⟨a, ha, z, hz, h1, i, m, hm, -, h2⟩ := last_exit (self_mem_cluster ω 0) hy hyK
  refine ⟨a, z, ⟨ha, hz⟩, ?_, ball_le _ _ (by omega) h2⟩
  rcases sup_nbr h1 with h3 | h3
  · exact absurd (nbr_mem_cluster ha h3) hz
  · exact h3

lemma union_exit_cluster {ω η : Config d} {y : Site d} (hy : y ∈ cluster (ω ⊔ η) 0)
    (hyK : y ∉ cluster ω 0) : ∃ a z, (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) ∧
      z ∈ neighbours η a ∧ y ∈ cluster (mask (touch (cluster ω 0))ᶜ (ω ⊔ η)) z := by
  obtain ⟨n, hn⟩ := mem_cluster.1 hy
  obtain ⟨a, z, h1, h2, h3⟩ := union_exit (ball_subset_succ _ _ _ hn) hyK
  exact ⟨a, z, h1, h2, ball_subset_cluster _ _ _ h3⟩

/-- The volume of a set covered by last exits. -/
lemma vol_exit_le {B K : Set (Site d)} {p : Site d → Site d → Prop} {C : Site d → Set (Site d)}
    (h : ∀ y ∈ B, y ∉ K → ∃ a z, p a z ∧ y ∈ C z) :
    vol B ≤ vol K + ∑' a, ∑' z, I (p a z) * vol (C z) := by
  have h1 : ∑' a, ∑' z, I (p a z) * vol (C z) = ∑' y, ∑' a, ∑' z, I (p a z) * I (y ∈ C z) := by
    simp_rw [vol_eq_tsum, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm (α := Site d) (β := Site d)]
    conv_rhs => rw [ENNReal.tsum_comm]
    rw [ENNReal.tsum_comm (α := Site d) (β := Site d)]
    exact tsum_congr fun a => ENNReal.tsum_comm
  rw [h1, vol_eq_tsum B, vol_eq_tsum K, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hB : y ∈ B
  swap
  · rw [I_false hB]; exact zero_le
  by_cases hK : y ∈ K
  · exact (I_mono fun _ => hK).trans le_self_add
  · obtain ⟨a, z, h2, h3⟩ := h y hB hK
    refine le_trans ?_ le_add_self
    calc I (y ∈ B) ≤ I (p a z) * I (y ∈ C z) := by rw [I_true h2, I_true h3, one_mul]; exact I_le_one _
      _ ≤ ∑' z, I (p a z) * I (y ∈ C z) := ENNReal.le_tsum (f := fun z => I (p a z) * I (y ∈ C z)) z
      _ ≤ _ := ENNReal.le_tsum (f := fun a => ∑' z, I (p a z) * I (y ∈ C z)) a

lemma geom_bound {b : ℕ → ℝ≥0∞} {A r : ℝ≥0∞} (h0 : b 0 ≤ A) (h : ∀ n, b (n + 1) ≤ A + r * b n)
    (n : ℕ) : b n ≤ A * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric]
  have hs : ∑' n, r ^ n = 1 + r * ∑' n, r ^ n := by
    conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
    rw [pow_zero, ← ENNReal.tsum_mul_left]
    simp_rw [pow_succ']
  induction n with
  | zero =>
    refine h0.trans ?_
    rw [hs, mul_add, mul_one]; exact le_self_add
  | succ n ih =>
    calc b (n + 1) ≤ A + r * (A * ∑' n, r ^ n) := (h n).trans (by gcongr)
      _ = A * (1 + r * ∑' n, r ^ n) := by ring
      _ = _ := by rw [← hs]

lemma one_le_vol_cluster (ω : Config d) (x : Site d) : 1 ≤ vol (cluster ω x) := by
  rw [vol_eq_tsum]
  calc (1 : ℝ≥0∞) = I (x ∈ cluster ω x) := (I_true (by simp)).symm
    _ ≤ _ := ENNReal.le_tsum (f := fun y => I (y ∈ cluster ω x)) x

lemma one_le_chi (J : Site d → ℝ≥0) : 1 ≤ chi J := by
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂tlaw J := by simp
    _ ≤ _ := lintegral_mono fun ω => one_le_vol_cluster ω 0

lemma mono_vol_cluster (x : Site d) : Monotone fun ω : Config d => vol (cluster ω x) :=
  fun _ _ h => vol_mono (cluster_mono h x)
lemma mono_vol_ball (x : Site d) (n : ℕ) : Monotone fun ω : Config d => vol (ball ω x n) :=
  fun _ _ h => vol_mono (ball_mono h x n)

lemma chi_mono {J H : Site d → ℝ≥0} (h : J ≤ H) : chi J ≤ chi H :=
  law_mono (bw_mono h) (measurable_vol_cluster 0) (mono_vol_cluster 0)

/-- Sprinkling: adding intensity `H` to a graph of finite susceptibility. -/
lemma sprinkle {J H : Site d → ℝ≥0} (hH : Sym H) (hJ : chi J ≠ ⊤) :
    chi (J + H) ≤ chi J * (1 - chi J * tot H)⁻¹ := by
  refine lintegral_cluster_le _ fun n => ?_
  refine geom_bound (b := fun n => ∫⁻ ω, vol (ball ω 0 n) ∂tlaw (J + H)) ?_ (fun n => ?_) n
  · refine le_trans ?_ (one_le_chi J)
    have : ∀ ω : Config d, vol (ball ω 0 0) = 1 := fun ω => by simp [ball, vol]
    simp [this]
  · have h1 := sprinkle_gen (J := J) (ψ := fun _ => 1) (g := fun z ω => vol (ball ω z n)) hH
      (fun z => measurable_vol_ball z n) (M := ∫⁻ ω, vol (ball ω 0 n) ∂tlaw (J + H))
      (fun z T => by
        rw [← lintegral_ball (J + H) z n]
        exact lintegral_mono fun ω => mono_vol_ball z n (mask_le T ω)) hJ
    simp only [one_mul] at h1
    have mf : Measurable fun q : Config d × Config d => vol (cluster q.1 0) :=
      (measurable_vol_cluster 0).comp measurable_fst
    have h2 : ∫⁻ ω, vol (cluster ω 0) ∂tlaw J =
        ∫⁻ q : Config d × Config d, vol (cluster q.1 0) ∂(tlaw J).prod (tlaw H) := by
      rw [lintegral_prod _ mf.aemeasurable]
      simp
    refine le_trans ?_ (add_le_add le_rfl h1)
    rw [chi, h2, ← lintegral_add_left mf]
    rw [show tlaw (J + H) = law (bw J + bw H) by rw [← bw_add],
      lintegral_add' _ _ (measurable_vol_ball 0 (n + 1))]
    refine lintegral_mono fun q => ?_
    refine (vol_exit_le (K := cluster q.1 0)
      (p := fun a z => (a ∈ cluster q.1 0 ∧ z ∉ cluster q.1 0) ∧ z ∈ neighbours q.2 a)
      (C := fun z => ball (mask (touch (cluster q.1 0))ᶜ (q.1 ⊔ q.2)) z n)
      fun y hy hyK => ?_).trans ?_
    · obtain ⟨a, z, h1, h2, h3⟩ := union_exit hy hyK
      exact ⟨a, z, ⟨h1, h2⟩, h3⟩
    · simp only [I_and, mul_assoc]; exact le_rfl

/-! ### Part D2: the finite-set criterion -/

/-- Bonds with both endpoints in `S`. -/
def inside (S : Set (Site d)) : Set (Bond d) := (touch Sᶜ)ᶜ

lemma bd_mem_inside {S : Set (Site d)} {x y : Site d} {h : x ≠ y} :
    bd x y h ∈ inside S ↔ x ∈ S ∧ y ∈ S := by
  rw [inside, Set.mem_compl_iff, bd_mem_touch]
  simp only [Set.mem_compl_iff]; tauto

lemma cluster_inside_subset {S : Set (Site d)} {x : Site d} (hx : x ∈ S) (ω : Config d) :
    cluster (mask (inside S) ω) x ⊆ S := by
  intro y hy
  obtain ⟨n, hn⟩ := mem_cluster.1 hy
  clear hy
  induction n generalizing y with
  | zero => rw [show y = x from hn]; exact hx
  | succ n ih =>
    rcases hn with h | ⟨z, hz, h⟩
    · exact ih h
    · obtain ⟨h1, h2, -⟩ := mem_nbr_mask.1 h
      exact (bd_mem_inside.1 h2).2

lemma cluster_inside {S : Set (Site d)} {x : Site d} {ω : Config d} (h : cluster ω x ⊆ S) :
    cluster (mask (inside S) ω) x = cluster ω x := by
  apply Set.Subset.antisymm (cluster_mono (mask_le _ _) _)
  intro z hz
  obtain ⟨n, hn⟩ := mem_cluster.1 hz
  clear hz
  induction n generalizing z with
  | zero => rw [show z = x from hn]; simp
  | succ n ih =>
    rcases hn with hz | ⟨v, hv, hz⟩
    · exact ih hz
    · refine nbr_mem_cluster (ih hv) ?_
      obtain ⟨h1, h2⟩ := mem_nbr.1 hz
      have hv' := mem_cluster.2 ⟨n, hv⟩
      exact mem_nbr_mask.2 ⟨h1, bd_mem_inside.2 ⟨h hv', h (nbr_mem_cluster hv' hz)⟩, h2⟩

lemma ms_inside (S : Set (Site d)) (a : Site d) :
    MeasurableSet {ω : Config d | a ∈ cluster (mask (inside S) ω) 0} :=
  measurable_mask (inside S) (ms_cluster 0 a)

/-- Expected intensity leaving `S` from the cluster of the origin inside `S`. -/
def phi (J : Site d → ℝ≥0) (S : Finset (Site d)) : ℝ≥0∞ :=
  ∑' a, ∑' z, I (a ∈ S ∧ z ∉ S) *
    (tlaw J {ω | a ∈ cluster (mask (inside (S : Set (Site d))) ω) 0} * J (z - a))

/-- The finite-set criterion. -/
lemma finite_criterion {J : Site d → ℝ≥0} (hJ : Sym J) (S : Finset (Site d)) (h0 : 0 ∈ S)
    (h : phi J S < 1) : chi J ≠ ⊤ := by
  have key : ∀ n, ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J ≤ (S.card : ℝ≥0∞) * (1 - phi J S)⁻¹ := by
    refine geom_bound (b := fun n => ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J) ?_ ?_
    · have h1 : ∀ ω : Config d, vol (ball ω 0 0) = 1 := fun ω => by simp [ball, vol]
      have h2 : (1 : ℝ≥0∞) ≤ (S.card : ℝ≥0∞) := by
        exact_mod_cast Finset.card_pos.2 ⟨0, h0⟩
      simpa [h1] using h2
    intro n
    set C : Config d → Set (Site d) := fun ω => cluster (mask (inside (S : Set (Site d))) ω) 0
      with hC
    have hCS : ∀ ω, C ω ⊆ S := fun ω => cluster_inside_subset (by simpa using h0) ω
    have msC : ∀ B : Set (Site d), MeasurableSet {ω | C ω = B} := fun B =>
      ms_set_eq (fun y => ms_inside _ y) B
    let t : Finset (Site d) → Site d → Site d → Config d → ℝ≥0∞ := fun B a z ω =>
      I (a ∈ S ∧ z ∉ S) * (I (a ∈ B) * ((I (C ω = (B : Set (Site d))) * I (z ∈ neighbours ω a)) *
        vol (ball (mask (touch (B : Set (Site d)))ᶜ ω) z n)))
    have m0 : ∀ B : Finset (Site d), Measurable fun ω : Config d => I (C ω = (B : Set (Site d))) :=
      fun B => measurable_I (msC _)
    have m1 : ∀ a z, Measurable fun η : Config d => I (z ∈ neighbours η a) :=
      fun a z => measurable_I (ms_nbr a z)
    have m2 : ∀ (B : Finset (Site d)) z, Measurable fun ω : Config d =>
        vol (ball (mask (touch (B : Set (Site d)))ᶜ ω) z n) :=
      fun B z => (measurable_vol_ball z n).comp (measurable_mask _)
    have m3 : ∀ (B : Finset (Site d)) a z, Measurable fun ω : Config d =>
        (I (C ω = (B : Set (Site d))) * I (z ∈ neighbours ω a)) *
        vol (ball (mask (touch (B : Set (Site d)))ᶜ ω) z n) :=
      fun B a z => ((m0 B).mul (m1 a z)).mul (m2 B z)
    have mt : ∀ B a z, Measurable (t B a z) := fun B a z => ((m3 B a z).const_mul _).const_mul _
    have pt : ∀ ω, vol (ball ω 0 (n + 1)) ≤ S.card + ∑' B, ∑' a, ∑' z, t B a z ω := by
      intro ω
      have e1 := vol_exit_le (B := ball ω 0 (n + 1)) (K := (S : Set (Site d)))
        (p := fun a z => (a ∈ S ∧ z ∉ S) ∧ a ∈ C ω ∧ z ∈ neighbours ω a)
        (C := fun z => ball (mask (touch (C ω))ᶜ ω) z n) (by
          intro y hy hyS
          obtain ⟨a, ha, z, hz, h1, i, m, hm, -, h2⟩ :=
            last_exit (show (0 : Site d) ∈ C ω by simp [hC]) hy (fun h => hyS (hCS ω h))
          refine ⟨a, z, ⟨⟨by simpa using hCS ω ha, fun hzS => hz ?_⟩, ha, h1⟩,
            ball_le _ _ (by omega) h2⟩
          obtain ⟨h3, h4⟩ := mem_nbr.1 h1
          exact nbr_mem_cluster ha (mem_nbr_mask.2 ⟨h3, bd_mem_inside.2
            ⟨hCS ω ha, by simpa using hzS⟩, h4⟩))
      rw [vol_finset] at e1
      refine e1.trans (add_le_add le_rfl (le_of_eq ?_))
      rw [I_finset_sum (S.finite_toSet.subset (hCS ω)) (fun A => ∑' a, ∑' z,
        I ((a ∈ S ∧ z ∉ S) ∧ a ∈ A ∧ z ∈ neighbours ω a) * vol (ball (mask (touch A)ᶜ ω) z n))]
      refine tsum_congr fun B => ?_
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => tsum_congr fun z => ?_
      simp only [t, I_and, Finset.mem_coe]; ring
    have ht : ∀ B a z, ∫⁻ ω, t B a z ω ∂tlaw J ≤ I (a ∈ S ∧ z ∉ S) * (I (a ∈ B) *
        (tlaw J {ω | C ω = (B : Set (Site d))} * J (z - a) * ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J)) := by
      intro B a z
      simp only [t]
      rw [lintegral_const_mul _ ((m3 B a z).const_mul _), lintegral_const_mul _ (m3 B a z)]
      by_cases h1 : a ∈ S ∧ z ∉ S
      swap
      · rw [I_false h1]; simp
      by_cases h2 : a ∈ B
      swap
      · rw [I_false h2]; simp
      refine mul_le_mul_right (mul_le_mul_right ?_ _) _
      have haz : a ≠ z := fun h => h1.2 (h ▸ h1.1)
      have h2' : a ∈ (B : Set (Site d)) := by simpa using h2
      have m4 : Measurable fun ω : Config d =>
        I (C ω = (B : Set (Site d))) * I (z ∈ neighbours ω a) := (m0 B).mul (m1 a z)
      rw [lintegral_mul_indep (touch (B : Set (Site d))) _ m4 (m2 B z) (fun ω => ?_) (fun ω => ?_)]
      · refine mul_le_mul' ?_ ?_
        · rw [lintegral_mul_indep (inside (S : Set (Site d))) _ (m0 B) (m1 a z) (fun ω => ?_)
            (fun ω => ?_), lintegral_I _ (msC _), lintegral_I _ (ms_nbr a z)]
          · exact mul_le_mul' le_rfl (law_nbr_le hJ a z)
          · simp only [hC, mask_mask, Set.inter_self]
          · refine I_congr ?_
            rw [mem_nbr_mask, mem_nbr]
            refine exists_congr fun h3 => and_iff_right ?_
            rw [Set.mem_compl_iff, bd_mem_inside]
            exact fun h4 => h1.2 (by simpa using h4.2)
        · rw [← lintegral_ball J z n]
          exact lintegral_mono fun ω => mono_vol_ball z n (mask_le _ ω)
      · simp only [hC]
        rw [I_nbr_mask h2', mask_mask, Set.inter_comm, ← mask_mask]
        rw [I_congr cluster_eq_iff_mask]
      · simp only [mask_mask, Set.inter_self]
    calc ∫⁻ ω, vol (ball ω 0 (n + 1)) ∂tlaw J
        ≤ ∫⁻ ω, (S.card + ∑' B, ∑' a, ∑' z, t B a z ω) ∂tlaw J := lintegral_mono pt
      _ = S.card + ∑' B, ∑' a, ∑' z, ∫⁻ ω, t B a z ω ∂tlaw J := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun B => (Measurable.tsum fun a =>
              Measurable.tsum fun z => mt B a z).aemeasurable]
          congr 1
          refine tsum_congr fun B => ?_
          rw [lintegral_tsum fun a => (Measurable.tsum fun z => mt B a z).aemeasurable]
          refine tsum_congr fun a => ?_
          rw [lintegral_tsum fun z => (mt B a z).aemeasurable]
      _ ≤ S.card + phi J S * ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J := by
          refine add_le_add le_rfl ?_
          refine (ENNReal.tsum_le_tsum fun B => ENNReal.tsum_le_tsum fun a =>
            ENNReal.tsum_le_tsum fun z => ht B a z).trans ?_
          rw [phi, ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun a => ?_
          rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
          refine ENNReal.tsum_le_tsum fun z => ?_
          have e2 : ∑' B : Finset (Site d), I (a ∈ B) * tlaw J {ω | C ω = (B : Set (Site d))} ≤
              tlaw J {ω | a ∈ C ω} := by
            rw [← lintegral_I _ (ms_inside _ a)]
            have : ∀ B : Finset (Site d), I (a ∈ B) * tlaw J {ω | C ω = (B : Set (Site d))} =
                ∫⁻ ω, I (C ω = (B : Set (Site d))) * I (a ∈ (B : Set (Site d))) ∂tlaw J := by
              intro B
              rw [lintegral_mul_const _ (m0 B), lintegral_I _ (msC _), mul_comm]; simp
            simp_rw [this]
            rw [← lintegral_tsum fun B => ((m0 B).mul_const _).aemeasurable]
            exact lintegral_mono fun ω => I_finset_sum_le (C ω) (fun A => I (a ∈ A))
          calc _ = I (a ∈ S ∧ z ∉ S) *
                ((∑' B : Finset (Site d), I (a ∈ B) * tlaw J {ω | C ω = (B : Set (Site d))}) *
                  J (z - a)) * ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J := by
                rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
                refine tsum_congr fun B => ?_
                ring
            _ ≤ _ := by gcongr
  refine ne_top_of_le_ne_top ?_ (lintegral_cluster_le _ key)
  refine ENNReal.mul_ne_top (by simp) (ENNReal.inv_ne_top.2 ?_)
  exact (tsub_pos_of_lt h).ne'

lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) + x ≤ 1 + x ^ 2 / 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg hx
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-x)
  by_contra h
  push Not at h
  have h4 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h5 : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) < Real.exp (-x) * Real.exp x := by
    exact mul_lt_mul (by linarith) h1 (by positivity) h3.le
  nlinarith [sq_nonneg (x ^ 2)]

/-- Second-order bound for the probability that no bond of a family is open. -/
lemma no_edge (w : Bond d → ℝ≥0) {ι : Type*} (e : ι → Bond d) (he : Function.Injective e) :
    law w {ω | ∀ i, ω (e i) ≠ 1} + ∑' i, (w (e i) : ℝ≥0∞) ≤
      1 + (∑' i, (w (e i) : ℝ≥0∞)) ^ 2 / 2 := by
  classical
  conv_lhs => rw [ENNReal.tsum_eq_iSup_sum, ENNReal.add_iSup]
  refine iSup_le fun s => ?_
  set x : ℝ := ∑ i ∈ s, (w (e i) : ℝ) with hx
  have hx0 : 0 ≤ x := Finset.sum_nonneg fun i _ => (w (e i)).2
  have h1 : ∑ i ∈ s, (w (e i) : ℝ≥0∞) = ENNReal.ofReal x := by
    have := ENNReal.ofReal_sum_of_nonneg (s := s) (f := fun i => (w (e i) : ℝ))
      (fun i _ => (w (e i)).2)
    rw [hx, this]
    simp
  have h2 : law w {ω | ∀ i, ω (e i) ≠ 1} ≤ ENNReal.ofReal (Real.exp (-x)) := by
    calc _ ≤ law w (cyl 0 (s.image e)) := measure_mono fun ω h => by
          intro e' he'
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he'
          exact fin2_ne_one.1 (h i)
      _ = _ := by
          rw [law_cyl_zero, Finset.prod_image fun _ _ _ _ h => he h,
            ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum, hx,
            Finset.sum_neg_distrib]
  calc _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal x := add_le_add h2 h1.le
    _ = ENNReal.ofReal (Real.exp (-x) + x) := (ENNReal.ofReal_add (Real.exp_pos _).le hx0).symm
    _ ≤ ENNReal.ofReal (1 + x ^ 2 / 2) := ENNReal.ofReal_le_ofReal (exp_neg_le hx0)
    _ = 1 + ENNReal.ofReal x ^ 2 / 2 := by
        rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow hx0]
        simp
    _ ≤ _ := by
        rw [← h1]
        gcongr
        exact ENNReal.sum_le_tsum s

/-- Total intensity between two sets. -/
def btw (H : Site d → ℝ≥0) (C D : Set (Site d)) : ℝ≥0∞ :=
  ∑' a, ∑' z, I (a ∈ C ∧ z ∈ D) * H (z - a)

lemma no_edge_btw {H : Site d → ℝ≥0} (hH : Sym H) {C D : Set (Site d)} (hCD : Disjoint C D) :
    tlaw H {η | ∀ a ∈ C, ∀ z ∈ D, z ∉ neighbours η a} + btw H C D ≤ 1 + btw H C D ^ 2 / 2 := by
  classical
  have hne : ∀ p : {p : Site d × Site d // p.1 ∈ C ∧ p.2 ∈ D}, p.1.1 ≠ p.1.2 := fun p h =>
    Set.disjoint_left.1 hCD p.2.1 (h ▸ p.2.2)
  have h := no_edge (bw H) (fun p : {p : Site d × Site d // p.1 ∈ C ∧ p.2 ∈ D} =>
    bd p.1.1 p.1.2 (hne p)) (by
      rintro ⟨⟨a, z⟩, ha, hz⟩ ⟨⟨a', z'⟩, ha', hz'⟩ h
      have h' : bd a z (hne ⟨(a, z), ha, hz⟩) = bd a' z' (hne ⟨(a', z'), ha', hz'⟩) := h
      have h1 : a ∈ (bd a' z' (hne ⟨(a', z'), ha', hz'⟩)).val := by rw [← h']; simp
      have h2 : z ∈ (bd a' z' (hne ⟨(a', z'), ha', hz'⟩)).val := by rw [← h']; simp
      have h3 : a = a' := (mem_bd.1 h1).resolve_right fun h =>
        Set.disjoint_left.1 hCD ha (h ▸ hz')
      have h4 : z = z' := (mem_bd.1 h2).resolve_left fun h =>
        Set.disjoint_left.1 hCD (h ▸ ha') hz
      simp [h3, h4])
  have e1 : ∑' p : {p : Site d × Site d // p.1 ∈ C ∧ p.2 ∈ D}, (bw H (bd p.1.1 p.1.2 (hne p)) : ℝ≥0∞)
      = btw H C D := by
    simp_rw [bw_bd hH]
    rw [btw, ← ENNReal.tsum_prod]
    refine (tsum_subtype {p : Site d × Site d | p.1 ∈ C ∧ p.2 ∈ D}
      (fun p => (H (p.2 - p.1) : ℝ≥0∞))).trans ?_
    refine tsum_congr fun p => ?_
    by_cases hp : p.1 ∈ C ∧ p.2 ∈ D <;> simp [Set.indicator, I, hp]
  rw [e1] at h
  refine le_trans (add_le_add (measure_mono fun η h => ?_) le_rfl) h
  rintro ⟨⟨a, z⟩, ha, hz⟩ h1
  exact h a ha z hz (mem_nbr.2 ⟨hne ⟨(a, z), ha, hz⟩, h1⟩)

lemma btw_le (H : Site d → ℝ≥0) (C D : Set (Site d)) : btw H C D ≤ vol C * tot H := by
  rw [btw, vol_eq_tsum, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  rw [← tsum_sub H a, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun z => by gcongr; exact I_mono fun h => h.1

/-- Vertices not connected to the complement of `F`. -/
def sealed (F : Set (Site d)) (ω : Config d) : Set (Site d) := {x | ∀ y, y ∉ F → x ∉ cluster ω y}

lemma mem_sealed {F : Set (Site d)} {ω : Config d} {x : Site d} :
    x ∈ sealed F ω ↔ cluster ω x ⊆ F :=
  ⟨fun h y hy => by_contra fun h' => h y h' (cluster_symm hy),
    fun h _ hy hx => hy (h (cluster_symm hx))⟩

lemma sealed_subset (F : Set (Site d)) (ω : Config d) : sealed F ω ⊆ F :=
  fun x hx => mem_sealed.1 hx (self_mem_cluster ω x)

lemma sealed_eq_iff_mask {F S : Set (Site d)} {ω : Config d} :
    sealed F (mask (touch Sᶜ) ω) = S ↔ sealed F ω = S := by
  have key : ∀ η : Config d, sealed F η = S → ∀ y ∉ F, cluster η y ⊆ Sᶜ := by
    rintro η rfl y hy x hx h
    exact h y hy hx
  constructor
  · intro h
    refine Eq.trans ?_ h
    ext x
    refine forall₂_congr fun y hy => not_congr ?_
    rw [cluster_mask_touch' (key _ h y hy)]
  · intro h
    refine Eq.trans ?_ h
    ext x
    refine forall₂_congr fun y hy => not_congr ?_
    rw [cluster_mask_touch (key _ h y hy)]

lemma ms_not_cluster (x y : Site d) : MeasurableSet {ω : Config d | y ∉ cluster ω x} :=
  (ms_cluster x y).compl

lemma ms_sealed (F : Set (Site d)) (S : Set (Site d)) : MeasurableSet {ω | sealed F ω = S} := by
  refine ms_set_eq (fun x => ?_) S
  have : {ω : Config d | x ∈ sealed F ω} = ⋂ y, {ω | y ∉ F → x ∉ cluster ω y} := by
    ext ω; simp [sealed]
  rw [this]
  refine MeasurableSet.iInter fun y => ?_
  by_cases hy : y ∈ F
  · simp [hy]
  · simpa [hy] using ms_not_cluster y x

lemma ms_cluster_subset (F : Set (Site d)) : MeasurableSet {ω : Config d | cluster ω 0 ⊆ F} := by
  have : {ω : Config d | cluster ω 0 ⊆ F} = ⋂ y, {ω | y ∈ cluster ω 0 → y ∈ F} := by
    ext ω; simp [Set.subset_def]
  rw [this]
  refine MeasurableSet.iInter fun y => ?_
  by_cases hy : y ∈ F
  · simp [hy]
  · simpa [hy] using ms_not_cluster 0 y

/-- One finite difference step of the sharpness argument. -/
lemma sharp_step {J H : Site d → ℝ≥0} (hJ : Sym J) (hH : Sym H) (c : ℝ≥0) (hc : ∀ x, H x = c * J x)
    (hchi : chi J = ⊤) (F : Finset (Site d)) :
    tlaw (J + H) {ω | cluster ω 0 ⊆ F} + c * tlaw J {ω | cluster ω 0 ⊆ F} ≤
      tlaw J {ω | cluster ω 0 ⊆ F} * (1 + (F.card * tot H) ^ 2 / 2) := by
  have msF : MeasurableSet {ω : Config d | cluster ω 0 ⊆ F} := ms_cluster_subset _
  -- the new cluster stays in `F` only if no added bond leaves the sealed set
  have h1 : tlaw (J + H) {ω | cluster ω 0 ⊆ F} ≤ ∫⁻ ω, I (cluster ω 0 ⊆ F) *
      tlaw H {η | ∀ a ∈ cluster ω 0, ∀ z ∈ (sealed (F : Set (Site d)) ω)ᶜ, z ∉ neighbours η a}
        ∂tlaw J := by
    rw [← lintegral_I _ msF, show tlaw (J + H) = law (bw J + bw H) by rw [← bw_add],
      lintegral_add _ _ (measurable_I msF)]
    refine lintegral_mono fun ω => ?_
    by_cases h : cluster ω 0 ⊆ F
    swap
    · have : ∀ η, I (cluster (ω ⊔ η) 0 ⊆ F) = 0 := fun η =>
        I_false fun h' => h ((cluster_mono le_sup_left 0).trans h')
      simp [this]
    · rw [I_true h, one_mul]
      have m : MeasurableSet {η : Config d | cluster (ω ⊔ η) 0 ⊆ F} :=
        measurable_sup_config.comp (measurable_prodMk_left (x := ω)) msF
      rw [lintegral_I _ m]
      refine measure_mono fun η hη a ha z hz hn => hz ?_
      rw [mem_sealed]
      refine (cluster_mono (le_sup_left (b := η)) z).trans ?_
      rw [cluster_eq (nbr_mem_cluster (cluster_mono (le_sup_left (b := η)) 0 ha)
        (nbr_mono le_sup_right a hn))]
      exact hη
  -- expected leaving intensity
  have h2 : (c : ℝ≥0∞) * tlaw J {ω | cluster ω 0 ⊆ F} ≤ ∫⁻ ω, I (cluster ω 0 ⊆ F) *
      btw H (cluster ω 0) (sealed (F : Set (Site d)) ω)ᶜ ∂tlaw J := by
    let t : Finset (Site d) → Site d → Site d → Config d → ℝ≥0∞ := fun S a z ω =>
      I (0 ∈ S) * (I (a ∈ S ∧ z ∉ S) * (H (z - a) * (I (sealed (F : Set (Site d)) ω = (S : Set (Site d))) *
        I (a ∈ cluster (mask (inside (S : Set (Site d))) ω) 0))))
    have m0 : ∀ S : Finset (Site d), Measurable fun ω : Config d =>
        I (sealed (F : Set (Site d)) ω = (S : Set (Site d))) := fun S => measurable_I (ms_sealed _ _)
    have m1 : ∀ (S : Finset (Site d)) a, Measurable fun ω : Config d =>
        I (a ∈ cluster (mask (inside (S : Set (Site d))) ω) 0) := fun S a => measurable_I (ms_inside _ a)
    have m2 : ∀ (S : Finset (Site d)) a, Measurable fun ω : Config d =>
        I (sealed (F : Set (Site d)) ω = (S : Set (Site d))) *
        I (a ∈ cluster (mask (inside (S : Set (Site d))) ω) 0) := fun S a => (m0 S).mul (m1 S a)
    have mt : ∀ S a z, Measurable (t S a z) := fun S a z =>
      (((m2 S a).const_mul _).const_mul _).const_mul _
    have e1 : ∀ ω, I (cluster ω 0 ⊆ F) * btw H (cluster ω 0) (sealed (F : Set (Site d)) ω)ᶜ =
        ∑' S, ∑' a, ∑' z, t S a z ω := by
      intro ω
      have hf : (sealed (F : Set (Site d)) ω).Finite := F.finite_toSet.subset (sealed_subset _ ω)
      let Q : Set (Site d) → ℝ≥0∞ := fun A => I ((0 : Site d) ∈ A) * ∑' a, ∑' z,
        I (a ∈ A ∧ z ∉ A) * (H (z - a) * I (a ∈ cluster (mask (inside A) ω) 0))
      have e2 : I (cluster ω 0 ⊆ F) * btw H (cluster ω 0) (sealed (F : Set (Site d)) ω)ᶜ =
          Q (sealed (F : Set (Site d)) ω) := by
        simp only [Q, mem_sealed (x := (0 : Site d)), btw]
        by_cases h : cluster ω 0 ⊆ F
        swap
        · rw [I_false h]; simp
        have h3 : cluster ω 0 ⊆ sealed (F : Set (Site d)) ω := fun x hx => by
          rw [mem_sealed, cluster_eq hx]; exact h
        rw [cluster_inside h3]
        congr 1
        refine tsum_congr fun a => tsum_congr fun z => ?_
        by_cases ha : a ∈ cluster ω 0
        · have := h3 ha
          simp only [I_and, I_true ha, I_true this, Set.mem_compl_iff]; ring
        · simp only [I_and, I_false ha]; ring
      rw [e2, I_finset_sum hf Q]
      refine tsum_congr fun S => ?_
      simp only [Q]
      simp_rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => tsum_congr fun z => ?_
      simp only [t, Finset.mem_coe]; ring
    have e3 : ∀ S a z, ∫⁻ ω, t S a z ω ∂tlaw J = I (0 ∈ S) * tlaw J {ω | sealed (F : Set (Site d)) ω = (S : Set (Site d))} *
        c * (I (a ∈ S ∧ z ∉ S) *
          (tlaw J {ω | a ∈ cluster (mask (inside (S : Set (Site d))) ω) 0} * J (z - a))) := by
      intro S a z
      simp only [t]
      rw [lintegral_const_mul _ (((m2 S a).const_mul _).const_mul _),
        lintegral_const_mul _ ((m2 S a).const_mul _), lintegral_const_mul _ (m2 S a),
        lintegral_mul_indep (touch (S : Set (Site d))ᶜ) _ (m0 S) (m1 S a)
          (fun ω => I_congr sealed_eq_iff_mask) (fun ω => by
            simp only [inside, mask_mask, Set.inter_self]),
        lintegral_I _ (ms_sealed _ _), lintegral_I _ (ms_inside _ a), hc, ENNReal.coe_mul]
      ring
    simp_rw [e1]
    rw [lintegral_tsum fun B => (Measurable.tsum fun a =>
              Measurable.tsum fun z => mt B a z).aemeasurable]
    have e4 : ∀ S, ∫⁻ ω, ∑' a, ∑' z, t S a z ω ∂tlaw J =
        I (0 ∈ S) * tlaw J {ω | sealed (F : Set (Site d)) ω = (S : Set (Site d))} * c * phi J S := by
      intro S
      rw [lintegral_tsum fun a => (Measurable.tsum fun z => mt S a z).aemeasurable, phi,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [lintegral_tsum fun z => (mt S a z).aemeasurable, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun z => e3 S a z
    simp_rw [e4]
    have e5 : ∀ S : Finset (Site d), 0 ∈ S → 1 ≤ phi J S := fun S hS => by
      by_contra h
      exact finite_criterion hJ S hS (not_le.1 h) hchi
    have e6 : tlaw J {ω | cluster ω 0 ⊆ F} = ∑' S : Finset (Site d),
        I (0 ∈ S) * tlaw J {ω | sealed (F : Set (Site d)) ω = (S : Set (Site d))} := by
      rw [← lintegral_I _ msF]
      have : ∀ ω, I (cluster ω 0 ⊆ F) = ∑' S : Finset (Site d),
          I (sealed (F : Set (Site d)) ω = (S : Set (Site d))) * I ((0 : Site d) ∈ (S : Set (Site d))) := by
        intro ω
        rw [← I_finset_sum (F.finite_toSet.subset (sealed_subset _ ω)) (fun A => I ((0 : Site d) ∈ A)),
          mem_sealed]
      simp_rw [this]
      rw [lintegral_tsum fun S => ((m0 S).mul_const _).aemeasurable]
      refine tsum_congr fun S => ?_
      rw [lintegral_mul_const _ (m0 S), lintegral_I _ (ms_sealed _ _), mul_comm]; simp
    rw [e6, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun S => ?_
    by_cases hS : 0 ∈ S
    · calc _ = I (0 ∈ S) * tlaw J {ω | sealed (F : Set (Site d)) ω = (S : Set (Site d))} * c * 1 := by ring
        _ ≤ _ := by gcongr; exact e5 S hS
    · rw [I_false hS]; simp
  have mb : Measurable fun ω : Config d => I (cluster ω 0 ⊆ F) := measurable_I msF
  calc _ ≤ ∫⁻ ω, I (cluster ω 0 ⊆ F) *
      tlaw H {η | ∀ a ∈ cluster ω 0, ∀ z ∈ (sealed (F : Set (Site d)) ω)ᶜ, z ∉ neighbours η a}
        ∂tlaw J + ∫⁻ ω, I (cluster ω 0 ⊆ F) *
      btw H (cluster ω 0) (sealed (F : Set (Site d)) ω)ᶜ ∂tlaw J := add_le_add h1 h2
    _ ≤ ∫⁻ ω, (I (cluster ω 0 ⊆ F) *
      tlaw H {η | ∀ a ∈ cluster ω 0, ∀ z ∈ (sealed (F : Set (Site d)) ω)ᶜ, z ∉ neighbours η a} +
        I (cluster ω 0 ⊆ F) * btw H (cluster ω 0) (sealed (F : Set (Site d)) ω)ᶜ) ∂tlaw J :=
        le_lintegral_add _ _
    _ ≤ ∫⁻ ω, I (cluster ω 0 ⊆ F) * (1 + (F.card * tot H) ^ 2 / 2) ∂tlaw J := by
        refine lintegral_mono fun ω => ?_
        by_cases h : cluster ω 0 ⊆ F
        swap
        · simp [I_false h]
        rw [← mul_add]
        refine mul_le_mul_right ?_ _
        have h3 : cluster ω 0 ⊆ sealed (F : Set (Site d)) ω := fun x hx => by
          rw [mem_sealed, cluster_eq hx]; exact h
        refine (no_edge_btw hH (Set.disjoint_compl_right_iff_subset.2 h3)).trans ?_
        gcongr
        refine (btw_le H _ _).trans ?_
        gcongr
        rw [← vol_finset]; exact vol_mono h
    _ = _ := by rw [lintegral_mul_const _ mb, lintegral_I _ msF]

/-! ### Part D3: consequences for the threshold -/

lemma scal_add {J : Site d → ℝ} (hJ : Interaction J) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scal (a + b) J = scal a J + scal b J := by
  funext x
  simp only [scal, Pi.add_apply]
  rw [add_mul, Real.toNNReal_add (mul_nonneg ha (hJ.2.1 x)) (mul_nonneg hb (hJ.2.1 x))]

lemma scal_mono {J : Site d → ℝ} (hJ : Interaction J) {a b : ℝ} (h : a ≤ b) :
    scal a J ≤ scal b J := fun x =>
  Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right h (hJ.2.1 x))

lemma scal_mul (J : Site d → ℝ) {c a : ℝ} (hc : 0 ≤ c) (x : Site d) :
    scal (c * a) J x = c.toNNReal * scal a J x := by
  simp only [scal]
  rw [mul_assoc, Real.toNNReal_mul hc]

lemma tot_scal_eq (J : Site d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    tot (scal c J) = ENNReal.ofReal c * tot (scal 1 J) := by
  rw [tot, tot, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← mul_one c, scal_mul J hc, mul_one, ENNReal.coe_mul]; rfl

/-- Telescoping of the finite difference inequality. -/
lemma telescope {q : ℝ → ℝ} {a v K : ℝ} (ha : 0 < a) (hav : a < v) (hK : 0 ≤ K)
    (q0 : ∀ u, 0 ≤ q u) (q1 : ∀ u, q u ≤ 1)
    (h : ∀ u ε, a ≤ u → 0 ≤ ε → q (u + ε) + ε / u * q u ≤ q u * (1 + K * ε ^ 2)) :
    v * q v ≤ a := by
  have key : ∀ n : ℕ, 0 < n → v * q v ≤ a + v * K * (v - a) ^ 2 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    set ε := (v - a) / n with hε
    have hε0 : 0 ≤ ε := div_nonneg (by linarith) hn'.le
    have step : ∀ k : ℕ, k ≤ n → (a + k * ε) * q (a + k * ε) ≤ a + k * (v * K * ε ^ 2) := by
      intro k
      induction k with
      | zero => intro _; simpa using mul_le_of_le_one_right ha.le (q1 a)
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        set u := a + k * ε with hu
        have hu0 : a ≤ u := by rw [hu]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hε0]
        have hupos : 0 < u := lt_of_lt_of_le ha hu0
        have huv : u + ε ≤ v := by
          have h1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
          have h2 : ((k + 1 : ℕ) : ℝ) * ε ≤ n * ε := mul_le_mul_of_nonneg_right h1 hε0
          have h3 : (n : ℝ) * ε = v - a := by rw [hε]; field_simp
          push_cast at h2
          rw [hu]; linarith
        have h1 := h u ε hu0 hε0
        have e : a + ((k + 1 : ℕ) : ℝ) * ε = u + ε := by rw [hu]; push_cast; ring
        rw [e]
        have h2 : (u + ε) * q (u + ε) ≤ (u + ε) * (q u * (1 + K * ε ^ 2) - ε / u * q u) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h3 : (u + ε) * (q u * (1 + K * ε ^ 2) - ε / u * q u) =
            u * q u - ε ^ 2 / u * q u + (u + ε) * K * ε ^ 2 * q u := by
          field_simp; ring
        have h4 : 0 ≤ ε ^ 2 / u * q u := mul_nonneg (by positivity) (q0 u)
        have h5 : (u + ε) * K * ε ^ 2 * q u ≤ v * K * ε ^ 2 := by
          calc (u + ε) * K * ε ^ 2 * q u ≤ (u + ε) * K * ε ^ 2 * 1 := by
                apply mul_le_mul_of_nonneg_left (q1 u); positivity
            _ ≤ v * K * ε ^ 2 := by rw [mul_one]; gcongr
        push_cast
        linarith
    have h1 := step n le_rfl
    have h3 : (n : ℝ) * ε = v - a := by rw [hε]; field_simp
    rw [h3] at h1
    have h4 : (n : ℝ) * (v * K * ε ^ 2) = v * K * (v - a) ^ 2 / n := by
      rw [hε]; field_simp
    rw [h4] at h1
    simpa using h1
  have lim : Tendsto (fun n : ℕ => a + v * K * (v - a) ^ 2 / n) atTop (𝓝 (a + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at lim
  exact ge_of_tendsto lim (eventually_atTop.2 ⟨1, fun n hn => key n hn⟩)

lemma ms_infinite : MeasurableSet {ω : Config d | (cluster ω 0).Infinite} := by
  have : {ω : Config d | (cluster ω 0).Infinite} = {ω | vol (cluster ω 0) = ⊤} := by
    ext ω; simp [vol_eq_top_iff]
  rw [this]
  exact measurable_vol_cluster 0 (measurableSet_singleton ⊤)

/-- The sharpness step in real numbers. -/
lemma sharp_real {J : Site d → ℝ} (hJ : Interaction J) {a : ℝ} (ha : 0 < a)
    (h : chi (scal a J) = ⊤) (F : Finset (Site d)) {W : ℝ} (hW0 : 0 ≤ W)
    (hWt : tot (scal 1 J) = ENNReal.ofReal W) {u ε : ℝ} (hu : a ≤ u) (hε : 0 ≤ ε) :
    (tlaw (scal (u + ε) J)).real {ω | cluster ω 0 ⊆ F} +
      ε / u * (tlaw (scal u J)).real {ω | cluster ω 0 ⊆ F} ≤
      (tlaw (scal u J)).real {ω | cluster ω 0 ⊆ F} * (1 + (F.card * W) ^ 2 / 2 * ε ^ 2) := by
  have hu0 : 0 < u := lt_of_lt_of_le ha hu
  have hεu : 0 ≤ ε / u := div_nonneg hε hu0.le
  have h1 := sharp_step (scal_sym hJ u) (scal_sym hJ ε) (ε / u).toNNReal
    (fun x => by rw [← scal_mul J hεu, div_mul_cancel₀ _ hu0.ne'])
    (top_le_iff.1 (h ▸ chi_mono (scal_mono hJ hu))) F
  rw [← scal_add hJ hu0.le hε, tot_scal_eq J hε, hWt] at h1
  generalize hq1 : tlaw (scal (u + ε) J) {ω | cluster ω 0 ⊆ F} = q1 at h1
  generalize hq2 : tlaw (scal u J) {ω | cluster ω 0 ⊆ F} = q2 at h1
  have t1 : q1 ≠ ⊤ := hq1 ▸ measure_ne_top _ _
  have t2 : q2 ≠ ⊤ := hq2 ▸ measure_ne_top _ _
  simp only [Measure.real, hq1, hq2]
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_add t1 (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (by simp) (by finiteness), ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε, ENNReal.toReal_ofReal hW0] at h2
  simp only [ENNReal.coe_toReal, Real.coe_toNNReal _ hεu, ENNReal.toReal_natCast,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] at h2
  calc _ ≤ _ := h2
    _ = _ := by ring

/-- Sharpness: infinite susceptibility at `a` implies percolation above `a`. -/
lemma sharpness {J : Site d → ℝ} (hJ : Interaction J) {a v : ℝ} (ha : 0 < a) (hav : a < v)
    (h : chi (scal a J) = ⊤) : 0 < tlaw (scal v J) {ω | (cluster ω 0).Infinite} := by
  have hF : ∀ F : Finset (Site d), tlaw (scal v J) {ω | cluster ω 0 ⊆ F} ≤ ENNReal.ofReal (a / v) := by
    intro F
    have key := telescope (q := fun u => (tlaw (scal u J)).real {ω | cluster ω 0 ⊆ F})
      (K := (F.card * (tot (scal 1 J)).toReal) ^ 2 / 2) ha hav
      (div_nonneg (sq_nonneg _) two_pos.le) (fun _ => measureReal_nonneg)
      (fun u => measureReal_le_one) (fun u ε hu hε => sharp_real hJ ha h F ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal (tot_scal hJ 1)).symm hu hε)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (tlaw (scal v J)) {ω | cluster ω 0 ⊆ F})]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (ha.trans hav), mul_comm]; exact key
  have h1 : tlaw (scal v J) {ω | (cluster ω 0).Finite} ≤ ENNReal.ofReal (a / v) := by
    have : {ω : Config d | (cluster ω 0).Finite} =
        ⋃ F : Finset (Site d), {ω | cluster ω 0 ⊆ F} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h => ⟨h.toFinset, by simp⟩, fun ⟨F, h⟩ => F.finite_toSet.subset h⟩
    rw [this, Directed.measure_iUnion]
    · exact iSup_le hF
    · intro F G
      classical
      exact ⟨F ∪ G, fun ω h => h.trans (Finset.coe_subset.2 Finset.subset_union_left),
        fun ω h => h.trans (Finset.coe_subset.2 Finset.subset_union_right)⟩
  rw [pos_iff_ne_zero]
  intro h2
  have h3 : tlaw (scal v J) Set.univ ≤ ENNReal.ofReal (a / v) := by
    have : (Set.univ : Set (Config d)) = {ω | (cluster ω 0).Finite} ∪ {ω | (cluster ω 0).Infinite} :=
      (Set.eq_univ_of_forall fun ω => Set.finite_or_infinite _).symm
    rw [this]
    refine (measure_union_le _ _).trans ?_
    rw [h2, add_zero]; exact h1
  rw [measure_univ, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff
    (div_nonneg ha.le (ha.trans hav).le), le_div_iff₀ (ha.trans hav)] at h3
  linarith

lemma chi_top_of_perc {J : Site d → ℝ≥0} (h : 0 < tlaw J {ω | (cluster ω 0).Infinite}) :
    chi J = ⊤ := by
  by_contra h1
  have := ae_lt_top (measurable_vol_cluster 0) h1
  have h2 : tlaw J {ω | (cluster ω 0).Infinite} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) this
    simpa [vol_eq_top_iff] using hω
  exact h.ne' h2

section Crit
variable {J : Site d → ℝ} {P : ℝ → Measure (Config d)} {b : ℝ}

lemma crit_finite (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) {a : ℝ}
    (hab : a < b) : chi (scal a J) ≠ ⊤ := by
  intro h
  set a' := max a (b / 2) with ha'
  have h0 : 0 < a' := lt_max_of_lt_right (by linarith [hb.1])
  have h1 : a' < b := max_lt hab (by linarith [hb.1])
  have h2 : chi (scal a' J) = ⊤ := top_le_iff.1 (h ▸ chi_mono (scal_mono hJ (le_max_left _ _)))
  have h3 := sharpness hJ h0 (show a' < (a' + b) / 2 by linarith) h2
  rw [← perc_eq hJ hP (by linarith)] at h3
  have := hb.2.1 ⟨by linarith, h3⟩
  linarith

lemma crit_infinite (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) {a : ℝ}
    (hab : b < a) : chi (scal a J) = ⊤ := by
  obtain ⟨c, ⟨hc0, hc⟩, -, hca⟩ := hb.2.exists_between hab
  rw [perc_eq hJ hP hc0] at hc
  exact top_le_iff.1 (chi_top_of_perc hc ▸ chi_mono (scal_mono hJ hca.le))

/-- The susceptibility diverges at least like the inverse distance to the threshold. -/
lemma crit_lower (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) {a : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : 1 ≤ chi (scal a J) * (ENNReal.ofReal (b - a) * tot (scal 1 J)) := by
  by_contra h
  push Not at h
  have hf := crit_finite hJ hP hb hab
  obtain ⟨C, hC0, hC'⟩ : ∃ C : ℝ, 0 ≤ C ∧ chi (scal a J) * tot (scal 1 J) = ENNReal.ofReal C :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ENNReal.mul_ne_top hf (tot_scal hJ 1))).symm⟩
  have h1 : (b - a) * C < 1 := by
    rw [show chi (scal a J) * (ENNReal.ofReal (b - a) * tot (scal 1 J)) =
      ENNReal.ofReal (b - a) * (chi (scal a J) * tot (scal 1 J)) by ring, hC',
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).1 h
  set ε := (b - a) + (1 - (b - a) * C) / (2 * (C + 1)) with hε
  have h2 : 0 < (1 - (b - a) * C) / (2 * (C + 1)) := by
    apply div_pos <;> linarith
  have h3 : ε * C < 1 := by
    have : (1 - (b - a) * C) / (2 * (C + 1)) * C ≤ (1 - (b - a) * C) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
      nlinarith
    rw [hε, add_mul]; linarith
  have h4 := sprinkle (J := scal a J) (scal_sym hJ ε) hf
  rw [← scal_add hJ ha (by linarith), crit_infinite hJ hP hb (by linarith), top_le_iff] at h4
  refine ENNReal.mul_ne_top hf (ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne') h4
  rw [tot_scal_eq J (by linarith), show chi (scal a J) * (ENNReal.ofReal ε * tot (scal 1 J)) =
      ENNReal.ofReal ε * (chi (scal a J) * tot (scal 1 J)) by ring, hC',
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h3

/-- Divergence of the susceptibility along sequences from below. -/
lemma chi_tendsto (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) {u : ℕ → ℝ}
    (hu : FromBelow u b) : Tendsto (fun n => (chi (scal (u n) J))⁻¹) atTop (𝓝 0) := by
  have h1 : ∀ n, (chi (scal (u n) J))⁻¹ ≤ ENNReal.ofReal (b - u n) * tot (scal 1 J) := by
    intro n
    have h := crit_lower hJ hP hb (hu.1 n).1 (hu.1 n).2
    rw [ENNReal.inv_le_iff_le_mul]
    · exact h
    · intro _; exact (lt_of_lt_of_le one_pos (one_le_chi _)).ne'
    · intro h2; exact absurd h2 (crit_finite hJ hP hb (hu.1 n).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h1
  have h2 : Tendsto (fun n => ENNReal.ofReal (b - u n)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto (b - b)).comp (tendsto_const_nhds.sub hu.2)
    simpa [Function.comp_def] using this
  simpa using ENNReal.Tendsto.mul_const h2 (Or.inr (tot_scal hJ 1))

end Crit

/-! ### Part E: size-biased laws and their limits -/

lemma sizeWeighted_apply (p : Measure (Config d)) {E : Set (Config d)} (hE : MeasurableSet E) :
    sizeWeighted p E = ∫⁻ ω, I (ω ∈ E) * vol (cluster ω 0) ∂p := by
  have hE' : MeasurableSet {ω | ω ∈ E} := hE
  rw [sizeWeighted, Measure.sum_apply _ hE]
  have mm : ∀ x, Measurable fun ω : Config d => I (ω ∈ E ∧ x ∈ cluster ω 0) := fun x =>
    measurable_I (hE'.inter (ms_cluster 0 x))
  simp_rw [vol_eq_tsum, ← ENNReal.tsum_mul_left, ← I_and]
  rw [lintegral_tsum fun x => (mm x).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [Measure.restrict_apply hE]
  exact (lintegral_I p (hE'.inter (ms_cluster 0 x))).symm

lemma susceptibility_eq (J : Site d → ℝ≥0) : susceptibility (tlaw J) = chi J := by
  rw [susceptibility, sizeWeighted_apply _ MeasurableSet.univ, chi]
  simp [I_true]

lemma biased_apply (J : Site d → ℝ≥0) {E : Set (Config d)} (hE : MeasurableSet E) :
    biased (tlaw J) E = (chi J)⁻¹ * ∫⁻ ω, I (ω ∈ E) * vol (cluster ω 0) ∂tlaw J := by
  rw [biased, susceptibility_eq, Measure.smul_apply, sizeWeighted_apply _ hE, smul_eq_mul]

lemma chi_pos (J : Site d → ℝ≥0) : 0 < chi J := lt_of_lt_of_le one_pos (one_le_chi J)

lemma biased_prob {J : Site d → ℝ≥0} (h : chi J ≠ ⊤) : IsProbabilityMeasure (biased (tlaw J)) := by
  constructor
  rw [biased, Measure.smul_apply, smul_eq_mul]
  change (susceptibility (tlaw J))⁻¹ * susceptibility (tlaw J) = 1
  rw [susceptibility_eq]
  exact ENNReal.inv_mul_cancel (chi_pos J).ne' h

lemma lintegral_mask_cluster_le (J : Site d → ℝ≥0) (T : Set (Bond d)) (z : Site d) :
    ∫⁻ ω, vol (cluster (mask T ω) z) ∂tlaw J ≤ chi J := by
  have h := lintegral_cluster J z id measurable_id
  simp only [id] at h
  rw [chi, ← h]
  exact lintegral_mono fun ω => mono_vol_cluster z (mask_le _ ω)

lemma lintegral_mask_ball_le (J : Site d → ℝ≥0) (T : Set (Bond d)) (z : Site d) (n : ℕ) :
    ∫⁻ ω, vol (ball (mask T ω) z n) ∂tlaw J ≤ ∫⁻ ω, vol (ball ω 0 n) ∂tlaw J := by
  rw [← lintegral_ball J z n]
  exact lintegral_mono fun ω => mono_vol_ball z n (mask_le _ ω)

lemma and_congr_ctx {p q r s : Prop} (h : p ↔ r) (h' : r → (q ↔ s)) : (p ∧ q) ↔ (r ∧ s) := by
  constructor
  · exact fun ⟨a, b⟩ => ⟨h.1 a, (h' (h.1 a)).1 b⟩
  · exact fun ⟨a, b⟩ => ⟨h.2 a, (h' a).2 b⟩

/-- A bond is open under the size-biased law with probability at most three times its intensity. -/
lemma biased_open_le {J : Site d → ℝ≥0} (h : chi J ≠ ⊤) (e : Bond d) :
    biased (tlaw J) {ω | ω e = 1} ≤ 3 * bw J e := by
  obtain ⟨x, y, hxy, rfl⟩ := exists_bd e
  set e := bd x y hxy
  rw [biased_apply J (ms_open e)]
  have mI : Measurable fun ω : Config d => I (ω e = 1) := measurable_I (ms_open e)
  have mv : ∀ v, Measurable fun ω : Config d => vol (cluster (mask {e}ᶜ ω) v) := fun v =>
    (measurable_vol_cluster v).comp (measurable_mask _)
  have pt : ∀ ω : Config d, I (ω ∈ {ω : Config d | ω e = 1}) * vol (cluster ω 0) ≤
      I (ω e = 1) * vol (cluster (mask {e}ᶜ ω) 0) + I (ω e = 1) * vol (cluster (mask {e}ᶜ ω) x) +
        I (ω e = 1) * vol (cluster (mask {e}ᶜ ω) y) := by
    intro ω
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_right ?_ _
    refine le_trans (vol_mono (B := cluster (mask {e}ᶜ ω) 0 ∪ cluster (mask {e}ᶜ ω) x ∪
      cluster (mask {e}ᶜ ω) y) fun z hz => ?_)
      ((vol_union_le _ _).trans (add_le_add (vol_union_le _ _) le_rfl))
    obtain ⟨v, hv, h1⟩ := cluster_forced (ω := mask {e}ᶜ ω) (η := ω) (U := {0, x, y})
      (fun e' he' => by
        by_cases h2 : e' = e
        · right; subst h2; intro z hz; rcases mem_bd.1 hz with rfl | rfl <;> simp
        · left; exact mask_eq_one.2 ⟨h2, he'⟩) (x := 0) (by simp) hz
    rcases hv with rfl | rfl | rfl
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
  have one : ∀ v, ∫⁻ ω, I (ω e = 1) * vol (cluster (mask {e}ᶜ ω) v) ∂tlaw J ≤ bw J e * chi J := by
    intro v
    rw [lintegral_mul_indep {e} _ mI (mv v) (fun ω => by rw [mask_apply_of_mem (Set.mem_singleton e)])
      (fun ω => by rw [mask_mask, Set.inter_self]), lintegral_I _ (ms_open e)]
    exact mul_le_mul' (law_open_le _ _) (lintegral_mask_cluster_le J _ v)
  have mm : ∀ v, Measurable fun ω : Config d => I (ω e = 1) * vol (cluster (mask {e}ᶜ ω) v) :=
    fun v => mI.mul (mv v)
  calc _ ≤ (chi J)⁻¹ * (bw J e * chi J + bw J e * chi J + bw J e * chi J) := by
        refine mul_le_mul_right ((lintegral_mono pt).trans ?_) _
        rw [lintegral_add_right _ (mm y), lintegral_add_right _ (mm x)]
        exact add_le_add (add_le_add (one 0) (one x)) (one y)
    _ = 3 * bw J e * ((chi J)⁻¹ * chi J) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (chi_pos J).ne' h, mul_one]

/-- Pattern cylinders. -/
lemma ms_pattern (F : Finset (Bond d)) (η : Config d) :
    MeasurableSet {ω : Config d | ∀ e ∈ F, ω e = η e} := by
  have : {ω : Config d | ∀ e ∈ F, ω e = η e} = Set.pi (F : Set (Bond d)) (fun e => {η e}) := by
    ext ω; simp [Set.mem_pi]
  rw [this]
  exact MeasurableSet.pi F.countable_toSet fun _ _ => measurableSet_singleton _

lemma law_pattern (w : Bond d → ℝ≥0) (F : Finset (Bond d)) (η : Config d) :
    law w {ω : Config d | ∀ e ∈ F, ω e = η e} = ∏ e ∈ F, ber (w e) {η e} := by
  have : {ω : Config d | ∀ e ∈ F, ω e = η e} = Set.pi (F : Set (Bond d)) (fun e => {η e}) := by
    ext ω; simp [Set.mem_pi]
  rw [this, law, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]

/-- Convergence on patterns together with a summable domination of open bonds gives convergence
on every event determined by a set of bonds of finite total weight. -/
lemma conv_det {ν : ℕ → Measure (Config d)} {μ : Measure (Config d)}
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure μ] {c : Bond d → ℝ≥0∞}
    {T : Set (Bond d)} (hc : ∑' e, I (e ∈ T) * c e ≠ ⊤) (h1 : ∀ n e, ν n {ω | ω e = 1} ≤ c e)
    (h2 : ∀ e, μ {ω | ω e = 1} ≤ c e)
    (hconv : ∀ (F : Finset (Bond d)) (η : Config d), Tendsto (fun n => ν n {ω | ∀ e ∈ F, ω e = η e})
      atTop (𝓝 (μ {ω | ∀ e ∈ F, ω e = η e})))
    {D : Set (Config d)} (hDT : ∀ ω, mask T ω ∈ D ↔ ω ∈ D) :
    Tendsto (fun n => ν n D) atTop (𝓝 (μ D)) := by
  classical
  let DF : Finset (Bond d) → Set (Config d) := fun F => {ω | mask F ω ∈ D}
  let ext : (F : Finset (Bond d)) → (F → Fin 2) → Config d := fun F σ e =>
    if h : e ∈ F then σ ⟨e, h⟩ else 0
  have hDF : ∀ (F : Finset (Bond d)) (l : Measure (Config d)),
      l (DF F) = ∑ σ ∈ Finset.univ.filter (fun σ => ext F σ ∈ D), l {ω | ∀ e ∈ F, ω e = ext F σ e} := by
    intro F l
    rw [← measure_biUnion_finset]
    · congr 1
      ext ω
      simp only [DF, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      constructor
      · intro h
        refine ⟨fun e => ω e, ?_, fun e he => by simp [ext, he]⟩
        convert h using 1
        funext e
        by_cases he : e ∈ F <;> simp [ext, mask, he]
      · rintro ⟨σ, h3, h4⟩
        convert h3 using 1
        funext e
        by_cases he : e ∈ F
        · rw [mask_apply_of_mem (by simpa using he), h4 e he]
        · rw [mask_apply_of_notMem (by simpa using he)]; simp [ext, he]
    · intro σ _ τ _ hne
      refine Set.disjoint_left.2 fun ω h3 h4 => hne ?_
      funext e
      have := (h3 e.1 e.2).symm.trans (h4 e.1 e.2)
      simpa [ext] using this
    · exact fun σ _ => ms_pattern F _
  have conv : ∀ F, Tendsto (fun n => ν n (DF F)) atTop (𝓝 (μ (DF F))) := by
    intro F
    simp_rw [hDF]
    exact tendsto_finsetSum _ fun σ _ => hconv F _
  let τ : Finset (Bond d) → ℝ≥0∞ := fun F => ∑' b : {x // x ∉ F}, I (b.1 ∈ T) * c b.1
  have hτ : Tendsto τ atTop (𝓝 0) := ENNReal.tendsto_tsum_compl_atTop_zero hc
  have hsub : ∀ (F : Finset (Bond d)) (l : Measure (Config d)), (∀ e, l {ω | ω e = 1} ≤ c e) →
      ∀ X Y : Set (Config d), (∀ ω, (∀ e ∈ T, e ∉ F → ω e ≠ 1) → ω ∈ X → ω ∈ Y) →
        l X ≤ l Y + τ F := by
    intro F l hl X Y hXY
    have h3 : X ⊆ Y ∪ ⋃ b : {x // x ∉ F}, {ω | b.1 ∈ T ∧ ω b.1 = 1} := by
      intro ω hω
      by_cases h : ∀ e ∈ T, e ∉ F → ω e ≠ 1
      · exact Or.inl (hXY ω h hω)
      · push Not at h
        obtain ⟨e, h4, h5, h6⟩ := h
        exact Or.inr (Set.mem_iUnion.2 ⟨⟨e, h5⟩, h4, h6⟩)
    refine (measure_mono h3).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b => ?_)
    by_cases h : b.1 ∈ T
    · simpa [h, I_true] using hl b.1
    · simp [h]
  have hmaskeq : ∀ (F : Finset (Bond d)) (ω : Config d), (∀ e ∈ T, e ∉ F → ω e ≠ 1) →
      (mask F ω ∈ D ↔ ω ∈ D) := by
    intro F ω h
    rw [← hDT, ← hDT ω, mask_mask]
    have : mask (T ∩ F) ω = mask T ω := by
      funext e
      apply fin2_ext
      rw [mask_eq_one, mask_eq_one]
      refine ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, ?_⟩, h'.2⟩⟩
      by_contra h3
      exact h e h'.1 (by simpa using h3) h'.2
    rw [this]
  have b1 : ∀ (F : Finset (Bond d)) (l : Measure (Config d)), (∀ e, l {ω | ω e = 1} ≤ c e) →
      l D ≤ l (DF F) + τ F := fun F l hl =>
    hsub F l hl _ _ fun ω h hω => (hmaskeq F ω h).2 hω
  have b2 : ∀ (F : Finset (Bond d)) (l : Measure (Config d)), (∀ e, l {ω | ω e = 1} ≤ c e) →
      l (DF F) ≤ l D + τ F := fun F l hl =>
    hsub F l hl _ _ fun ω h hω => (hmaskeq F ω h).1 hω
  rw [ENNReal.tendsto_nhds (measure_ne_top _ _)]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨F, hF⟩ := ((ENNReal.tendsto_nhds_zero.1 hτ) (ε / 3) hε3).exists
  have h3 : ε / 3 + ε / 3 + ε / 3 = ε := ENNReal.add_thirds ε
  filter_upwards [(ENNReal.tendsto_nhds (measure_ne_top _ _)).1 (conv F) (ε / 3) hε3] with n hn
  constructor
  · rw [tsub_le_iff_right]
    calc μ D ≤ μ (DF F) + ε / 3 := (b1 F μ h2).trans (by gcongr)
      _ ≤ (ν n (DF F) + ε / 3) + ε / 3 := by gcongr; exact tsub_le_iff_right.1 hn.1
      _ ≤ ((ν n D + ε / 3) + ε / 3) + ε / 3 := by
          gcongr; exact (b2 F _ (h1 n)).trans (by gcongr)
      _ = _ := by rw [add_assoc, add_assoc, ← add_assoc (ε / 3), h3]
  · calc ν n D ≤ ν n (DF F) + ε / 3 := (b1 F _ (h1 n)).trans (by gcongr)
      _ ≤ (μ (DF F) + ε / 3) + ε / 3 := by gcongr; exact hn.2
      _ ≤ ((μ D + ε / 3) + ε / 3) + ε / 3 := by
          gcongr; exact (b2 F _ h2).trans (by gcongr)
      _ = _ := by rw [add_assoc, add_assoc, ← add_assoc (ε / 3), h3]

lemma vol_exit_le1 {B K : Set (Site d)} {p : Site d → Prop} {C : Site d → Set (Site d)}
    (h : ∀ y ∈ B, y ∉ K → ∃ z, p z ∧ y ∈ C z) :
    vol B ≤ vol K + ∑' z, I (p z) * vol (C z) := by
  have h1 := vol_exit_le (B := B) (K := K) (p := fun a z => a = 0 ∧ p z) (C := C)
    (fun y hy hyK => by obtain ⟨z, h2, h3⟩ := h y hy hyK; exact ⟨0, z, ⟨rfl, h2⟩, h3⟩)
  rw [tsum_eq_single (0 : Site d)] at h1
  · simpa using h1
  · intro a ha
    simp [I_false, ha]

lemma sum_touch {J : Site d → ℝ≥0} (hJ : Sym J) (A : Finset (Site d)) :
    ∑' e, I (e ∈ touch (A : Set (Site d))) * (bw J e : ℝ≥0∞) ≤ A.card * tot J := by
  classical
  have h : ∀ e : {e : Bond d // e ∈ touch (A : Set (Site d))},
      ∃ p : Site d × Site d, p.1 ∈ A ∧ ∃ h : p.1 ≠ p.2, e.1 = bd p.1 p.2 h := by
    rintro ⟨e, a, ha, hae⟩
    obtain ⟨x, y, hxy, rfl⟩ := exists_bd e
    rcases mem_bd.1 hae with rfl | rfl
    · exact ⟨(a, y), by simpa using ha, hxy, rfl⟩
    · exact ⟨(a, x), by simpa using ha, hxy.symm, bd_comm _ _ hxy⟩
  choose f hf1 hf2 hf3 using h
  have hinj : Function.Injective f := fun e e' he => by
    apply Subtype.ext
    rw [hf3 e, hf3 e']
    simp only [he]
  calc _ = ∑' e : {e : Bond d // e ∈ touch (A : Set (Site d))}, (bw J e.1 : ℝ≥0∞) := by
        refine Eq.trans ?_ (tsum_subtype (touch (A : Set (Site d))) (fun e => (bw J e : ℝ≥0∞))).symm
        refine tsum_congr fun e => ?_
        by_cases he : e ∈ touch (A : Set (Site d)) <;> simp [I, he]
    _ = ∑' e, (fun p : Site d × Site d => I (p.1 ∈ A) * (J (p.2 - p.1) : ℝ≥0∞)) (f e) := by
        refine tsum_congr fun e => ?_
        simp only [I_true (hf1 e), one_mul]
        rw [hf3 e, bw_bd hJ]
    _ ≤ ∑' p : Site d × Site d, I (p.1 ∈ A) * (J (p.2 - p.1) : ℝ≥0∞) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj
          (fun p : Site d × Site d => I (p.1 ∈ A) * (J (p.2 - p.1) : ℝ≥0∞))
    _ = ∑' a, ∑' z, I (a ∈ A) * (J (z - a) : ℝ≥0∞) :=
        ENNReal.tsum_prod (f := fun a z => I (a ∈ A) * (J (z - a) : ℝ≥0∞))
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_left, tsum_sub]
        rw [ENNReal.tsum_mul_right, ← vol_finset, vol_eq_tsum]; simp

/-- The event that `z` lies on the sphere of radius `r+1`. -/
def sph (r : ℕ) (z : Site d) : Set (Config d) := {ω | z ∈ ball ω 0 (r + 1) ∧ z ∉ ball ω 0 r}

lemma ms_sph (r : ℕ) (z : Site d) : MeasurableSet (sph (d := d) r z) :=
  (ms_ball 0 z (r + 1)).inter (ms_ball 0 z r).compl

/-- The record inequality for the size-weighted law below the threshold. -/
lemma rec_sub {J : Site d → ℝ≥0} (A : Finset (Site d)) (r : ℕ) {D : Set (Config d)}
    (hD : MeasurableSet D) (hA : ∀ ω ∈ D, ball ω 0 r = A)
    (hT : ∀ ω, mask (touch (A : Set (Site d))) ω ∈ D ↔ ω ∈ D) :
    ∫⁻ ω, I (ω ∈ D) * vol (cluster ω 0) ∂tlaw J ≤
      A.card + (∑' z, tlaw J (D ∩ sph r z)) * chi J := by
  have ms : ∀ z, MeasurableSet {ω | ω ∈ D ∩ sph r z} := fun z => hD.inter (ms_sph r z)
  have mc : ∀ z, Measurable fun ω : Config d => vol (cluster (mask (touch (A : Set (Site d)))ᶜ ω) z) :=
    fun z => (measurable_vol_cluster z).comp (measurable_mask _)
  have pt : ∀ ω, I (ω ∈ D) * vol (cluster ω 0) ≤ A.card +
      ∑' z, I (ω ∈ D ∩ sph r z) * vol (cluster (mask (touch (A : Set (Site d)))ᶜ ω) z) := by
    intro ω
    by_cases h : ω ∈ D
    swap
    · rw [I_false h]; simp
    rw [I_true h, one_mul, ← vol_finset]
    refine vol_exit_le1 (p := fun z => ω ∈ D ∩ sph r z) fun y hy hyA => ?_
    have h0 := hA ω h
    obtain ⟨a, ha, z, hz, h1, h2⟩ := last_exit_cluster (A := (A : Set (Site d)))
      (by rw [← h0]; simp) hy hyA
    rw [← h0] at ha hz
    exact ⟨z, ⟨h, ball_step ha h1, hz⟩, h2⟩
  have one : ∀ z, ∫⁻ ω, I (ω ∈ D ∩ sph r z) *
      vol (cluster (mask (touch (A : Set (Site d)))ᶜ ω) z) ∂tlaw J ≤ tlaw J (D ∩ sph r z) * chi J := by
    intro z
    rw [lintegral_mul_indep (touch (A : Set (Site d))) _ (measurable_I (ms z)) (mc z)
      (fun ω => I_congr ?_) (fun ω => by rw [mask_mask, Set.inter_self]), lintegral_I _ (ms z)]
    · exact mul_le_mul' le_rfl (lintegral_mask_cluster_le J _ z)
    · refine and_congr_ctx (hT ω) fun h => ?_
      have h0 : ball ω 0 r ⊆ A := (hA ω h).le
      simp only [sph, Set.mem_ofPred_eq, ball_mask_touch h0 le_rfl,
        ball_mask_touch h0 (Nat.le_succ r)]
  have mm : ∀ z, Measurable fun ω => I (ω ∈ D ∩ sph r z) *
      vol (cluster (mask (touch (A : Set (Site d)))ᶜ ω) z) :=
    fun z => (measurable_I (ms z)).mul (mc z)
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun z => (mm z).aemeasurable, ← ENNReal.tsum_mul_right]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum one)

section Limits
variable {J : Site d → ℝ} {P : ℝ → Measure (Config d)} {b : ℝ}

lemma continuous_ber (c : Fin 2) : Continuous fun t : ℝ≥0 => ber t {c} := by
  have h : c = 0 ∨ c = 1 := by revert c; decide
  rcases h with rfl | rfl
  · simp_rw [ber_zero]; exact ENNReal.continuous_ofReal.comp (by fun_prop)
  · simp_rw [ber_one]; exact ENNReal.continuous_ofReal.comp (by fun_prop)

lemma law_pattern_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 b)) (F : Finset (Bond d))
    (η : Config d) : Tendsto (fun n => tlaw (scal (u n) J) {ω | ∀ e ∈ F, ω e = η e}) atTop
      (𝓝 (tlaw (scal b J) {ω | ∀ e ∈ F, ω e = η e})) := by
  simp_rw [law_pattern]
  refine ENNReal.tendsto_finsetProd_of_ne_top _ (fun e _ => ?_) (fun e _ => measure_ne_top _ _)
  refine ((continuous_ber (η e)).tendsto _).comp ?_
  have : Continuous fun a : ℝ => bw (scal a J) e := by unfold bw scal; fun_prop
  exact (this.tendsto b).comp hu

/-- Every limit gives a bond probability at most three times its critical intensity. -/
lemma limit_open_le (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) (e : Bond d) :
    μ {ω | ω e = 1} ≤ 3 * bw (scal b J) e := by
  obtain ⟨-, u, hu, hc⟩ := hμ
  have h := hc {e} 1
  simp only [Finset.mem_singleton, forall_eq, Pi.one_apply] at h
  refine le_of_tendsto' h fun n => ?_
  rw [perc_eq hJ hP (hu.1 n).1]
  refine (biased_open_le (crit_finite hJ hP hb (hu.1 n).2) e).trans ?_
  gcongr
  exact bw_mono (scal_mono hJ (hu.1 n).2.le) e

lemma limit_finiteDegrees (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) : ∀ᵐ ω ∂μ, FiniteDegrees ω := by
  refine ae_all_iff.2 fun x => ?_
  have h : ∫⁻ ω, vol (neighbours ω x) ∂μ ≤ 3 * tot (scal b J) := by
    rw [lintegral_vol _ fun y => ms_nbr x y, ← tsum_sub _ x, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hxy : x = y
    · have : {ω : Config d | y ∈ neighbours ω x} = ∅ := by ext ω; simp [mem_nbr, hxy]
      rw [this]; simp
    · have : {ω : Config d | y ∈ neighbours ω x} = {ω | ω (bd x y hxy) = 1} := by
        ext ω; simp [mem_nbr, hxy]
      rw [this, ← bw_bd (scal_sym hJ b) x y hxy]
      exact limit_open_le hJ hP hb hμ _
  filter_upwards [ae_lt_top (measurable_vol fun y => ms_nbr x y)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (tot_scal hJ b)) h)] with ω hω
  exact finite_of_vol hω.ne

/-- The record inequality for the limit law. -/
lemma limit_rec (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) (A : Finset (Site d)) (r : ℕ)
    {D : Set (Config d)} (hD : MeasurableSet D) (hA : ∀ ω ∈ D, ball ω 0 r = A)
    (hT : ∀ ω, mask (touch (A : Set (Site d))) ω ∈ D ↔ ω ∈ D) :
    μ D ≤ ∑' z, tlaw (scal b J) (D ∩ sph r z) := by
  have h3 := limit_open_le hJ hP hb hμ
  obtain ⟨hμ1, u, hu, hc⟩ := hμ
  have hf : ∀ n, chi (scal (u n) J) ≠ ⊤ := fun n => crit_finite hJ hP hb (hu.1 n).2
  have hmono : ∀ n, scal (u n) J ≤ scal b J := fun n => scal_mono hJ (hu.1 n).2.le
  have hprob : ∀ n, IsProbabilityMeasure (biased (tlaw (scal (u n) J))) := fun n =>
    biased_prob (hf n)
  have hsum : ∑' e, I (e ∈ touch (A : Set (Site d))) * (bw (scal b J) e : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (tot_scal hJ b))
      (sum_touch (scal_sym hJ b) A)
  have lim1 : Tendsto (fun n => biased (tlaw (scal (u n) J)) D) atTop (𝓝 (μ D)) := by
    refine conv_det (c := fun e => 3 * bw (scal b J) e) (T := touch (A : Set (Site d))) ?_
      (fun n e => ?_) h3 (fun F η => ?_) hT
    · have : ∀ e, I (e ∈ touch (A : Set (Site d))) * (3 * (bw (scal b J) e : ℝ≥0∞)) =
          3 * (I (e ∈ touch (A : Set (Site d))) * (bw (scal b J) e : ℝ≥0∞)) := fun e => by ring
      simp_rw [this]
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (by simp) hsum
    · refine (biased_open_le (hf n) e).trans ?_
      gcongr
      exact bw_mono (hmono n) e
    · have := hc F η
      simp_rw [fun n => perc_eq hJ hP (hu.1 n).1] at this
      exact this
  have hTz : ∀ z ω, mask (touch (A : Set (Site d))) ω ∈ D ∩ sph r z ↔ ω ∈ D ∩ sph r z := by
    intro z ω
    refine and_congr_ctx (hT ω) fun h => ?_
    have h0 : ball ω 0 r ⊆ A := (hA ω h).le
    simp only [sph, Set.mem_ofPred_eq, ball_mask_touch h0 le_rfl,
      ball_mask_touch h0 (Nat.le_succ r)]
  have lim2 : ∀ z, Tendsto (fun n => tlaw (scal (u n) J) (D ∩ sph r z)) atTop
      (𝓝 (tlaw (scal b J) (D ∩ sph r z))) := by
    intro z
    refine conv_det (c := fun e => bw (scal b J) e) (T := touch (A : Set (Site d))) hsum
      (fun n e => (law_open_le _ e).trans ?_) (fun e => law_open_le _ e)
      (fun F η => law_pattern_tendsto hu.2 F η) (hTz z)
    exact_mod_cast bw_mono (hmono n) e
  have lim3 : Tendsto (fun n => ∑' z, tlaw (scal (u n) J) (D ∩ sph r z)) atTop
      (𝓝 (∑' z, tlaw (scal b J) (D ∩ sph r z))) := by
    simp_rw [← lintegral_count]
    refine tendsto_lintegral_of_dominated_convergence
      (fun z => ∑ a ∈ A, (scal b J (z - a) : ℝ≥0∞)) (fun n => measurable_of_countable _)
      (fun n => Eventually.of_forall fun z => ?_) ?_ (Eventually.of_forall lim2)
    · calc tlaw (scal (u n) J) (D ∩ sph r z)
          ≤ tlaw (scal (u n) J) (⋃ a ∈ A, {ω | z ∈ neighbours ω a}) := by
            refine measure_mono fun ω ⟨h, h1, h2⟩ => ?_
            rcases h1 with h1 | ⟨a, ha, h1⟩
            · exact absurd h1 h2
            · rw [hA ω h] at ha
              exact Set.mem_biUnion (by simpa using ha) h1
        _ ≤ ∑ a ∈ A, tlaw (scal (u n) J) {ω | z ∈ neighbours ω a} := measure_biUnion_finset_le _ _
        _ ≤ _ := Finset.sum_le_sum fun a _ => (law_nbr_le (scal_sym hJ _) a z).trans
            (by exact_mod_cast hmono n (z - a))
    · rw [lintegral_count, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp_rw [tsum_sub]
      simpa using ENNReal.mul_ne_top (by simp) (tot_scal hJ b)
  have lim4 : Tendsto (fun n => (chi (scal (u n) J))⁻¹ * A.card +
      ∑' z, tlaw (scal (u n) J) (D ∩ sph r z)) atTop
      (𝓝 (0 * A.card + ∑' z, tlaw (scal b J) (D ∩ sph r z))) :=
    (ENNReal.Tendsto.mul_const (chi_tendsto hJ hP hb hu) (Or.inr (by simp))).add lim3
  rw [zero_mul, zero_add] at lim4
  refine le_of_tendsto_of_tendsto' lim1 lim4 fun n => ?_
  rw [biased_apply _ hD]
  calc _ ≤ (chi (scal (u n) J))⁻¹ * (A.card + (∑' z, tlaw (scal (u n) J) (D ∩ sph r z)) *
        chi (scal (u n) J)) := mul_le_mul_right (rec_sub A r hD hA hT) _
    _ = (chi (scal (u n) J))⁻¹ * A.card + (∑' z, tlaw (scal (u n) J) (D ∩ sph r z)) *
        ((chi (scal (u n) J))⁻¹ * chi (scal (u n) J)) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel (chi_pos _).ne' (hf n), mul_one]

lemma finiteDegrees_mask {ω : Config d} (h : FiniteDegrees ω) (T : Set (Bond d)) :
    FiniteDegrees (mask T ω) := fun x => (h x).subset (nbr_mono (mask_le T ω) x)

/-- The comparison for observable events. -/
lemma compare (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {r : ℕ} {E : Set (Config d)}
    (hE : Observable r E) : μ E ≤ ∑' z, tlaw (scal b J) (E ∩ sph r z) := by
  have hμfd := limit_finiteDegrees hJ hP hb hμ
  let D : Finset (Site d) → Set (Config d) := fun A =>
    {ω | ball ω 0 r = (A : Set (Site d))} ∩ mask (touch (A : Set (Site d))) ⁻¹' E
  have msB : ∀ A : Finset (Site d), MeasurableSet {ω : Config d | ball ω 0 r = (A : Set (Site d))} :=
    fun A => ms_set_eq (fun y => ms_ball 0 y r) _
  have msD : ∀ A, MeasurableSet (D A) := fun A =>
    (msB A).inter (measurable_mask _ hE.1)
  have key : ∀ A ω, FiniteDegrees ω → ball ω 0 r = (A : Finset (Site d)) →
      (mask (touch (A : Set (Site d))) ω ∈ E ↔ ω ∈ E) := by
    intro A ω hω hA
    refine (hE.2 ω _ hω (finiteDegrees_mask hω _) fun x hx => ?_).symm
    rw [nbr_mask_touch (by rw [← hA]; exact hx)]
  have h1 : ∀ A, μ (D A) ≤ ∑' z, tlaw (scal b J) (D A ∩ sph r z) := fun A =>
    limit_rec hJ hP hb hμ A r (msD A) (fun ω h => h.1) (fun ω => by
      refine and_congr ball_eq_iff_mask ?_
      simp only [Set.mem_preimage, mask_mask, Set.inter_self])
  calc μ E ≤ μ (⋃ A, D A) := by
        refine measure_mono_ae ?_
        filter_upwards [hμfd] with ω hω h
        have hf := ball_finite hω 0 r
        exact Set.mem_iUnion.2 ⟨hf.toFinset, by simp, (key _ ω hω (by simp)).2 h⟩
    _ ≤ ∑' A, μ (D A) := measure_iUnion_le _
    _ ≤ ∑' A, ∑' z, tlaw (scal b J) (D A ∩ sph r z) := ENNReal.tsum_le_tsum h1
    _ = ∑' z, ∑' A, tlaw (scal b J) (D A ∩ sph r z) := ENNReal.tsum_comm
    _ ≤ _ := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [← measure_iUnion]
        · refine measure_mono_ae ?_
          filter_upwards [ae_finiteDegrees (scal_sym hJ b) (tot_scal hJ b)] with ω hω h
          obtain ⟨A, h2, h3⟩ := Set.mem_iUnion.1 h
          exact ⟨(key A ω hω h2.1).1 h2.2, h3⟩
        · intro A B hAB
          refine Set.disjoint_left.2 fun ω h2 h3 => hAB ?_
          exact Finset.coe_injective (h2.1.1.symm.trans h3.1.1)
        · exact fun A => (msD A).inter (ms_sph r z)

lemma Observable.mono {r s : ℕ} (h : r ≤ s) {E : Set (Config d)} (hE : Observable r E) :
    Observable s E :=
  ⟨hE.1, fun ω η hω hη h1 => hE.2 ω η hω hη fun x hx => h1 x (ball_le ω 0 h hx)⟩

lemma limit_infinite (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) : ∀ᵐ ω ∂μ, (cluster ω 0).Infinite := by
  have h1 : ∀ r : ℕ, ∀ᵐ ω ∂μ, ∃ z, ω ∈ sph r z := by
    intro r
    let E : Set (Config d) := ⋂ z, (sph r z)ᶜ
    have hE : Observable r E := by
      refine ⟨MeasurableSet.iInter fun z => (ms_sph r z).compl, fun ω η _ _ h => ?_⟩
      have h2 := ball_congr h
      simp only [E, Set.mem_iInter, Set.mem_compl_iff, sph, Set.mem_ofPred_eq, h2 _ le_rfl,
        h2 _ (Nat.le_succ r)]
    have h2 := compare hJ hP hb hμ hE
    have h3 : ∀ z, E ∩ sph r z = ∅ := fun z => by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => Set.mem_iInter.1 h z
    simp only [h3, measure_empty, tsum_zero, nonpos_iff_eq_zero] at h2
    refine measure_mono_null (fun ω hω => ?_) h2
    simpa [E] using hω
  filter_upwards [ae_all_iff.2 h1] with ω hω
  choose f hf using hω
  refine Set.infinite_of_injective_forall_mem (f := f) (fun m n hmn => ?_)
    fun n => ball_subset_cluster _ _ _ (hf n).1
  rcases lt_trichotomy m n with h | h | h
  · exact absurd (ball_le ω 0 h (hmn ▸ (hf m).1)) (hf n).2
  · exact h
  · exact absurd (ball_le ω 0 h (hmn ▸ (hf n).1)) (hf m).2

end Limits

/-! ### Part F: intrinsic estimates under the tail hypothesis -/

/-- Mean ball size. -/
def mb (K : Site d → ℝ≥0) (r : ℕ) : ℝ≥0∞ := ∫⁻ ω, vol (ball ω 0 r) ∂tlaw K

lemma mb_ne_top {K : Site d → ℝ≥0} (hK : Sym K) (hM : tot K ≠ ⊤) (r : ℕ) : mb K r ≠ ⊤ := by
  induction r with
  | zero =>
    have : ∀ ω : Config d, vol (ball ω 0 0) = 1 := fun ω => by simp [ball, vol]
    simp [mb, this]
  | succ n ih =>
    let S : Set (Site d) := {0}
    have pt : ∀ ω : Config d, vol (ball ω 0 (n + 1)) ≤ 1 +
        ∑' z, I (z ∈ neighbours ω 0) * vol (ball (mask (touch S)ᶜ ω) z n) := by
      intro ω
      have h1 : (1 : ℝ≥0∞) = vol S := by simp [S, vol]
      rw [h1]
      refine vol_exit_le1 (p := fun z => z ∈ neighbours ω 0) fun y hy hyS => ?_
      obtain ⟨a, ha, z, hz, h2, i, m, hm, -, h3⟩ := last_exit (A := S) (by simp [S]) hy hyS
      rw [show a = 0 from ha] at h2
      exact ⟨z, h2, ball_le _ _ (by omega) h3⟩
    have m1 : ∀ z, Measurable fun ω : Config d => I (z ∈ neighbours ω 0) :=
      fun z => measurable_I (ms_nbr 0 z)
    have m2 : ∀ z, Measurable fun ω : Config d => vol (ball (mask (touch S)ᶜ ω) z n) :=
      fun z => (measurable_vol_ball z n).comp (measurable_mask _)
    have m3 : ∀ z, Measurable fun ω : Config d => I (z ∈ neighbours ω 0) *
        vol (ball (mask (touch S)ᶜ ω) z n) := fun z => (m1 z).mul (m2 z)
    have h : mb K (n + 1) ≤ 1 + tot K * mb K n := by
      refine (lintegral_mono pt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum fun z => (m3 z).aemeasurable, ← tsum_sub K 0, ← ENNReal.tsum_mul_right]
      refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun z => ?_)
      rw [lintegral_mul_indep (touch S) _ (m1 z) (m2 z) (fun ω => I_nbr_mask (by simp [S]) z ω)
        (fun ω => by rw [mask_mask, Set.inter_self]), lintegral_I _ (ms_nbr 0 z)]
      exact mul_le_mul' (law_nbr_le hK 0 z) (lintegral_mask_ball_le K _ z n)
    exact ne_top_of_le_ne_top (by finiteness) h

lemma vol_biUnion_le (U : Finset (Site d)) (A : Site d → Set (Site d)) :
    vol (⋃ v ∈ U, A v) ≤ ∑ v ∈ U, vol (A v) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [vol]
  | insert a U ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (vol_union_le _ _).trans (add_le_add le_rfl ih)

/-- Conditioning on a selected open path of length at most `r`. -/
lemma sel_ball (K : Site d → ℝ≥0) {g : Config d → ℝ≥0∞} (hg : Measurable g) (hm : Monotone g)
    (M : ℝ≥0∞) (z : Site d) (r : ℕ) (hM : ∀ Γ, Wit 0 z r Γ → ∫⁻ ω, g (ω ⊔ ind Γ) ∂tlaw K ≤ M) :
    ∫⁻ ω, I (z ∈ ball ω 0 r) * g ω ∂tlaw K ≤ M * tlaw K {ω | z ∈ ball ω 0 r} := by
  have h := selection (bw K) {Γ | Wit 0 z r Γ} hg hm M hM
  simp only [Set.mem_ofPred_eq, ← mem_ball_iff_wit] at h
  exact h

lemma sup_ind_eq_one {ω : Config d} {Γ : Finset (Bond d)} {e : Bond d}
    (h : (ω ⊔ ind Γ) e = 1) : ω e = 1 ∨ e ∈ Γ := by
  rcases fin2_sup_one.1 h with h | h
  · exact Or.inl h
  · exact Or.inr (ind_eq_one.1 h)

/-- Truncated cluster size after forcing a path. -/
lemma forced_trunc (K : Site d → ℝ≥0) (N : ℝ≥0∞) (z : Site d) (r : ℕ) {Γ : Finset (Bond d)}
    (hΓ : Wit 0 z r Γ) : ∫⁻ ω, min (vol (cluster (ω ⊔ ind Γ) 0)) N ∂tlaw K ≤
      (r + 1 : ℕ) * ∫⁻ ω, min (vol (cluster ω 0)) N ∂tlaw K := by
  obtain ⟨-, U, h0, -, hU, hΓU⟩ := hΓ
  have mm : ∀ v, Measurable fun ω : Config d => min (vol (cluster ω v)) N := fun v =>
    (measurable_vol_cluster v).min measurable_const
  have pt : ∀ ω : Config d, min (vol (cluster (ω ⊔ ind Γ) 0)) N ≤
      ∑ v ∈ U, min (vol (cluster ω v)) N := by
    intro ω
    have h1 : cluster (ω ⊔ ind Γ) 0 ⊆ ⋃ v ∈ U, cluster ω v := fun y hy => by
      obtain ⟨v, hv, h⟩ := cluster_forced (ω := ω) (U := (U : Set (Site d)))
        (fun e he => (sup_ind_eq_one he).imp id fun h => hΓU e h) h0 hy
      exact Set.mem_biUnion hv h
    have h2 := (vol_mono h1).trans (vol_biUnion_le U _)
    refine (min_le_min_right N h2).trans ?_
    refine Finset.le_sum_of_subadditive (fun x : ℝ≥0∞ => min x N) (by simp) (fun a b => ?_) U _
    rcases le_total a N with ha | ha
    · rcases le_total b N with hb | hb
      · simp only [min_eq_left ha, min_eq_left hb]; exact min_le_left _ _
      · simp only [min_eq_right hb]; exact (min_le_right _ _).trans le_add_self
    · simp only [min_eq_right ha]; exact (min_le_right _ _).trans le_self_add
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_finsetSum _ fun v _ => mm v]
  have : ∀ v ∈ U, ∫⁻ ω, min (vol (cluster ω v)) N ∂tlaw K =
      ∫⁻ ω, min (vol (cluster ω 0)) N ∂tlaw K := fun v _ =>
    lintegral_cluster K v (fun x => min x N) (measurable_id.min measurable_const)
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  gcongr

/-- Ball size after forcing bonds with endpoints in a set of `n` vertices. -/
lemma forced_ball (K : Site d → ℝ≥0) (s n : ℕ) {Γ : Finset (Bond d)} {U : Finset (Site d)}
    (h0 : 0 ∈ U) (hU : U.card ≤ n) (hΓU : ∀ e ∈ Γ, ∀ v ∈ e.val, v ∈ U) :
    ∫⁻ ω, vol (ball (ω ⊔ ind Γ) 0 s) ∂tlaw K ≤ n * mb K s := by
  have pt : ∀ ω : Config d, vol (ball (ω ⊔ ind Γ) 0 s) ≤ ∑ v ∈ U, vol (ball ω v s) := by
    intro ω
    have h1 : ball (ω ⊔ ind Γ) 0 s ⊆ ⋃ v ∈ U, ball ω v s := fun y hy => by
      obtain ⟨v, hv, h⟩ := ball_forced (ω := ω) (U := (U : Set (Site d)))
        (fun e he => (sup_ind_eq_one he).imp id fun h => hΓU e h) h0 hy
      exact Set.mem_biUnion hv h
    exact (vol_mono h1).trans (vol_biUnion_le U _)
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_finsetSum _ fun v _ => measurable_vol_ball v s]
  simp_rw [lintegral_ball]
  rw [Finset.sum_const, nsmul_eq_mul]
  unfold mb
  gcongr

lemma sum_mul_ball (K : Site d → ℝ≥0) {g : Config d → ℝ≥0∞} (hg : Measurable g) (r : ℕ) :
    ∑' z, ∫⁻ ω, I (z ∈ ball ω 0 r) * g ω ∂tlaw K = ∫⁻ ω, vol (ball ω 0 r) * g ω ∂tlaw K := by
  have m : ∀ z, Measurable fun ω : Config d => I (z ∈ ball ω 0 r) * g ω := fun z =>
    (measurable_I (ms_ball 0 z r)).mul hg
  simp_rw [vol_eq_tsum, ← ENNReal.tsum_mul_right]
  rw [lintegral_tsum fun z => (m z).aemeasurable]

/-- Second moment of balls. -/
lemma second_moment (K : Site d → ℝ≥0) (r s : ℕ) :
    ∫⁻ ω, vol (ball ω 0 r) * vol (ball ω 0 s) ∂tlaw K ≤ (r + 1 : ℕ) * mb K s * mb K r := by
  rw [← sum_mul_ball K (measurable_vol_ball 0 s) r]
  conv_rhs => rw [mb.eq_1 K r, lintegral_vol _ fun y => ms_ball 0 y r, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  refine sel_ball K (measurable_vol_ball 0 s) (mono_vol_ball 0 s) _ z r fun Γ hΓ => ?_
  obtain ⟨-, U, h0, -, hU, hΓU⟩ := hΓ
  exact forced_ball K s (r + 1) h0 hU hΓU

/-- The size tail in the form used below. -/
def Tail (K : Site d → ℝ≥0) (T : ℕ) : Prop :=
  1 ≤ T ∧ ∀ n : ℕ, 1 ≤ n → tlaw K {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)} ≤ ENNReal.ofReal (T / √n)

lemma natCast_le_vol {n : ℕ} {A : Set (Site d)} : (n : ℝ≥0∞) ≤ vol A ↔ (n : ℕ∞) ≤ A.encard := by
  have h : (n : ℝ≥0∞) = ((n : ℕ∞) : ℝ≥0∞) := by simp
  rw [vol, h]; exact ENat.toENNReal_le

lemma natCast_lt_vol {n : ℕ} {A : Set (Site d)} : (n : ℝ≥0∞) < vol A ↔ (n : ℕ∞) < A.encard := by
  have h : (n : ℝ≥0∞) = ((n : ℕ∞) : ℝ≥0∞) := by simp
  rw [vol, h]; exact ENat.toENNReal_lt

lemma tail_of_sqrt {K : Site d → ℝ≥0} (h : SquareRootTail (tlaw K)) : ∃ T, Tail K T := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨T, hT⟩ := exists_nat_ge (max C 1)
  refine ⟨T, by exact_mod_cast (le_max_right _ _).trans hT, fun n hn => ?_⟩
  simp_rw [natCast_le_vol]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (tlaw K) _)]
  refine ENNReal.ofReal_le_ofReal ((h n hn).trans ?_)
  gcongr
  exact (le_max_left _ _).trans hT

lemma sum_inv_sqrt (N : ℕ) : ∑ j ∈ Finset.range N, 1 / √((j : ℝ) + 1) ≤ 2 * √N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
    have h4 := Real.sqrt_nonneg (n : ℝ)
    have h5 : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √n := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √n)]
    push_cast
    linarith

lemma min_natCast_le (e : ℝ≥0∞) (N : ℕ) :
    min e N ≤ ∑ j ∈ Finset.range N, I ((j : ℝ≥0∞) < e) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (n : ℝ≥0∞) < e
    · rw [I_true h]
      have h1 : min e (n : ℝ≥0∞) = n := min_eq_right h.le
      rw [h1] at ih
      refine (min_le_right _ _).trans ?_
      rw [Nat.cast_succ]
      exact add_le_add ih le_rfl
    · push Not at h
      rw [min_eq_left h] at ih
      exact (min_le_left _ _).trans (ih.trans le_self_add)

lemma trunc_le {K : Site d → ℝ≥0} {T : ℕ} (hT : Tail K T) (N : ℕ) :
    ∫⁻ ω, min (vol (cluster ω 0)) N ∂tlaw K ≤ ENNReal.ofReal (2 * T * √N) := by
  have ms : ∀ j : ℕ, MeasurableSet {ω : Config d | ((j + 1 : ℕ) : ℝ≥0∞) ≤ vol (cluster ω 0)} :=
    fun j => measurable_vol_cluster 0 measurableSet_Ici
  have pt : ∀ ω : Config d, min (vol (cluster ω 0)) N ≤
      ∑ j ∈ Finset.range N, I (((j + 1 : ℕ) : ℝ≥0∞) ≤ vol (cluster ω 0)) := by
    intro ω
    refine (min_natCast_le _ N).trans (Finset.sum_le_sum fun j _ => I_mono fun h => ?_)
    rw [natCast_le_vol]
    rw [natCast_lt_vol] at h
    exact_mod_cast Order.add_one_le_of_lt h
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_finsetSum _ fun j _ => measurable_I (ms j)]
  calc _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (T * (1 / √((j : ℝ) + 1))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [lintegral_I _ (ms j)]
        refine (hT.2 (j + 1) (by omega)).trans (le_of_eq ?_)
        push_cast; rw [mul_one_div]
    _ = ENNReal.ofReal (T * ∑ j ∈ Finset.range N, 1 / √((j : ℝ) + 1)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ (T : ℝ) * (2 * √N) := by gcongr; exact sum_inv_sqrt N
          _ = _ := by ring

/-- Linear growth of the mean ball size. -/
lemma mb_le {K : Site d → ℝ≥0} (hK : Sym K) (hM : tot K ≠ ⊤) {T : ℕ} (hT : Tail K T) (r : ℕ) :
    mb K r ≤ (16 * T ^ 2 * (r + 1) : ℕ) := by
  set q := 4 * T * (r + 1) with hq
  have hT1 := hT.1
  have hq0 : 0 < q := by positivity
  set m := ∫⁻ ω, min (vol (cluster ω 0)) ((q ^ 2 : ℕ) : ℝ≥0∞) ∂tlaw K with hm
  have hmq : m ≤ (2 * T * q : ℕ) := by
    refine (trunc_le hT (q ^ 2)).trans ?_
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    rw [show (2 * (T : ℝ) * q) = ((2 * T * q : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
    push_cast; exact le_rfl
  have mt : Measurable fun ω : Config d => min (vol (cluster ω 0)) ((q ^ 2 : ℕ) : ℝ≥0∞) :=
    (measurable_vol_cluster 0).min measurable_const
  have h1 : ∫⁻ ω, vol (ball ω 0 r) * min (vol (cluster ω 0)) ((q ^ 2 : ℕ) : ℝ≥0∞) ∂tlaw K ≤
      (r + 1 : ℕ) * m * mb K r := by
    rw [← sum_mul_ball K mt r, mb, lintegral_vol _ fun y => ms_ball 0 y r, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    exact sel_ball K mt (fun ω η h => min_le_min_right _ (mono_vol_cluster 0 h)) _ z r
      fun Γ hΓ => forced_trunc K _ z r hΓ
  have h2 : ((q ^ 2 : ℕ) : ℝ≥0∞) * mb K r ≤ (q ^ 2 : ℕ) * m + (r + 1 : ℕ) * m * mb K r := by
    refine le_trans ?_ (add_le_add le_rfl h1)
    rw [mb, hm, ← lintegral_const_mul _ (measurable_vol_ball 0 r), ← lintegral_const_mul _ mt,
      ← lintegral_add_left (mt.const_mul _)]
    refine lintegral_mono fun ω => ?_
    rcases le_total (vol (cluster ω 0)) ((q ^ 2 : ℕ) : ℝ≥0∞) with h | h
    · rw [min_eq_left h]
      refine le_trans ?_ le_self_add
      gcongr; exact vol_mono (ball_subset_cluster ω 0 r)
    · rw [min_eq_right h, mul_comm]; exact le_add_self
  have hb := mb_ne_top hK hM r
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, mb K r = B := ⟨_, (ENNReal.coe_toNNReal hb).symm⟩
  have hm' : m ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hmq
  obtain ⟨m', hm'⟩ : ∃ m' : ℝ≥0, m = m' := ⟨_, (ENNReal.coe_toNNReal hm').symm⟩
  rw [hB, hm'] at h2
  rw [hm'] at hmq
  rw [hB]
  have h3 : ((q ^ 2 : ℕ) : ℝ) * B ≤ (q ^ 2 : ℕ) * m' + (r + 1 : ℕ) * m' * B := by exact_mod_cast h2
  have h4 : (m' : ℝ) ≤ (2 * T * q : ℕ) := by exact_mod_cast hmq
  suffices h : (B : ℝ) ≤ (16 * T ^ 2 * (r + 1) : ℕ) by exact_mod_cast h
  have hqR : (q : ℝ) = 4 * T * (r + 1) := by rw [hq]; push_cast; ring
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hB0 : (0 : ℝ) ≤ B := B.2
  push_cast at h3 h4 ⊢
  have h5 : ((r : ℝ) + 1) * m' * B ≤ (r + 1) * (2 * T * q) * B := by gcongr
  have h6 : (q : ℝ) ^ 2 * m' ≤ q ^ 2 * (2 * T * q) := by gcongr
  have h7 : ((r : ℝ) + 1) * (2 * T * q) * B = q ^ 2 / 2 * B := by rw [pow_two]; nth_rw 2 [hqR]; ring
  have h8 : (q : ℝ) ^ 2 * B ≤ q ^ 2 * (4 * T * q) := by nlinarith
  have h9 : (B : ℝ) ≤ 4 * T * q := le_of_mul_le_mul_left h8 (by positivity)
  rw [hqR] at h9
  nlinarith

/-! #### One-arm estimate -/

/-- The cluster of `x` reaches distance larger than `r`. -/
def far (ω : Config d) (x : Site d) (r : ℕ) : Prop := ∃ y, y ∈ cluster ω x ∧ y ∉ ball ω x r

lemma far_anti {ω : Config d} {x : Site d} {r s : ℕ} (h : r ≤ s) (hf : far ω x s) : far ω x r := by
  obtain ⟨y, h1, h2⟩ := hf
  exact ⟨y, h1, fun h3 => h2 (ball_le ω x h h3)⟩

lemma far_iff {ω : Config d} {x : Site d} {r : ℕ} :
    far ω x r ↔ ∃ y, y ∈ ball ω x (r + 1) ∧ y ∉ ball ω x r := by
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have h1 : ∀ n, ball ω x (r + n) ⊆ ball ω x r := by
      intro n
      induction n with
      | zero => exact subset_rfl
      | succ n ih =>
        rintro y (hy | ⟨z, hz, hy⟩)
        · exact ih hy
        · exact h' y (ball_step (ih hz) hy)
    obtain ⟨y, h2, h3⟩ := h
    obtain ⟨n, hn⟩ := mem_cluster.1 h2
    exact h3 (h1 n (ball_le ω x (by omega) hn))
  · rintro ⟨y, h1, h2⟩
    exact ⟨y, ball_subset_cluster _ _ _ h1, h2⟩

lemma ms_far (x : Site d) (r : ℕ) : MeasurableSet {ω : Config d | far ω x r} := by
  have : {ω : Config d | far ω x r} = ⋃ y, ({ω | y ∈ cluster ω x} ∩ {ω | y ∈ ball ω x r}ᶜ) := by
    ext ω; simp [far]
  rw [this]
  exact MeasurableSet.iUnion fun y => (ms_cluster x y).inter (ms_ball x y r).compl

/-- The sphere of radius `r+1`. -/
def sphere (ω : Config d) (x : Site d) (r : ℕ) : Set (Site d) := ball ω x (r + 1) \ ball ω x r

lemma ms_sphere (x y : Site d) (r : ℕ) : MeasurableSet {ω : Config d | y ∈ sphere ω x r} :=
  (ms_ball x y (r + 1)).inter (ms_ball x y r).compl

lemma vol_sphere (ω : Config d) (x : Site d) (r : ℕ) :
    vol (ball ω x (r + 1)) = vol (ball ω x r) + vol (sphere ω x r) := by
  rw [vol_eq_tsum, vol_eq_tsum, vol_eq_tsum, ← ENNReal.tsum_add]
  refine tsum_congr fun y => ?_
  by_cases h : y ∈ ball ω x r
  · have h1 := ball_subset_succ ω x r h
    rw [I_true h, I_true h1, I_false fun h2 : y ∈ sphere ω x r => h2.2 h, add_zero]
  · by_cases h1 : y ∈ ball ω x (r + 1)
    · rw [I_false h, I_true h1, I_true (show y ∈ sphere ω x r from ⟨h1, h⟩), zero_add]
    · rw [I_false h, I_false h1, I_false fun h2 : y ∈ sphere ω x r => h1 h2.1, zero_add]

lemma sum_vol_sphere (ω : Config d) (x : Site d) (r m : ℕ) :
    ∑ j ∈ Finset.range m, vol (sphere ω x (r + j)) ≤ vol (ball ω x (r + m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, vol_sphere]
    gcongr

/-- `sphere` and `ball` below level `r+1` only depend on bonds touching `B_r`. -/
lemma sphere_mask {ω : Config d} {x : Site d} {r : ℕ} {A : Set (Site d)} (h : ball ω x r = A)
    {j : ℕ} (hj : j ≤ r) : sphere (mask (touch A) ω) x j = sphere ω x j := by
  rw [sphere, sphere, ball_mask_touch h.le (by omega), ball_mask_touch h.le (by omega)]

/-- Exploration up to a stopping stage: if `E ω j` is determined by the bonds touching `B_j`, and
at stage `j` the sphere has at most `L` vertices, the chance of a further arm is small. -/
lemma stop_arm (w : Bond d → ℝ≥0) (x : Site d) (m : ℕ) (n : ℕ) (L g : ℝ≥0∞)
    (E : ℕ → Config d → Prop) (hE : ∀ j, MeasurableSet {ω | E j ω})
    (hEdet : ∀ j ω, E j (mask (touch (ball ω x j)) ω) ↔ E j ω)
    (hEdet' : ∀ j ω, E j ω → vol (sphere ω x j) ≤ L)
    (hdisj : ∀ i j ω, E i ω → E j ω → i = j)
    (hg : ∀ (T : Set (Bond d)) z, law w {ω | far (mask T ω) z n} ≤ g)
    (hfin : ∀ᵐ ω ∂law w, FiniteDegrees ω) :
    law w {ω | ∃ j ∈ Finset.range m, E j ω ∧ ∃ z ∈ sphere ω x j, far (mask (touch (ball ω x j))ᶜ ω) z n}
      ≤ L * g * law w {ω | ∃ j ∈ Finset.range m, E j ω} := by
  classical
  have msB : ∀ j (A : Finset (Site d)), MeasurableSet {ω : Config d | ball ω x j = (A : Set (Site d))} :=
    fun j A => ms_set_eq (fun y => ms_ball x y j) _
  let X : ℕ → Finset (Site d) → Site d → Config d → Prop := fun j A z ω =>
    (E j ω ∧ ball ω x j = (A : Set (Site d))) ∧ z ∈ sphere ω x j
  have msX : ∀ j A z, MeasurableSet {ω | X j A z ω} := fun j A z =>
    ((hE j).inter (msB j A)).inter (ms_sphere x z j)
  have detX : ∀ j A z ω, X j A z (mask (touch (A : Set (Site d))) ω) ↔ X j A z ω := by
    intro j A z ω
    have h1 : (E j (mask (touch (A : Set (Site d))) ω) ∧
        ball (mask (touch (A : Set (Site d))) ω) x j = (A : Set (Site d))) ↔
        (E j ω ∧ ball ω x j = (A : Set (Site d))) := by
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := ball_eq_iff_mask.1 h2
        exact ⟨(hEdet j ω).1 (by rw [h3]; exact h1), h3⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ball_eq_iff_mask.2 h2⟩
        have := (hEdet j ω).2 h1
        rwa [h2] at this
    exact and_congr_ctx h1 fun h => by rw [sphere_mask h.2 le_rfl]
  have msf : ∀ (A : Finset (Site d)) z, MeasurableSet
      {ω : Config d | far (mask (touch (A : Set (Site d)))ᶜ ω) z n} := fun A z =>
    measurable_mask _ (ms_far z n)
  have ms1 : ∀ j, MeasurableSet {ω : Config d | j ∈ Finset.range m ∧ E j ω} := fun j =>
    (MeasurableSet.const _).inter (hE j)
  have h1 : law w {ω | ∃ j ∈ Finset.range m, E j ω ∧ ∃ z ∈ sphere ω x j,
      far (mask (touch (ball ω x j))ᶜ ω) z n} ≤
      ∑ j ∈ Finset.range m, ∑' A : Finset (Site d), ∑' z,
        law w {ω | X j A z ω ∧ far (mask (touch (A : Set (Site d)))ᶜ ω) z n} := by
    calc _ ≤ law w (⋃ j ∈ Finset.range m, ⋃ A : Finset (Site d), ⋃ z,
          {ω | X j A z ω ∧ far (mask (touch (A : Set (Site d)))ᶜ ω) z n}) := by
          refine measure_mono_ae ?_
          filter_upwards [hfin] with ω hω
          rintro ⟨j, hj, h2, z, h3, h4⟩
          have hf := ball_finite hω x j
          refine Set.mem_biUnion hj (Set.mem_iUnion.2 ⟨hf.toFinset, Set.mem_iUnion.2 ⟨z, ?_⟩⟩)
          exact ⟨⟨⟨h2, by simp⟩, h3⟩, by simpa using h4⟩
      _ ≤ _ := (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ =>
          (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun A => measure_iUnion_le _))
  have h2 : ∀ j A z, law w {ω | X j A z ω ∧ far (mask (touch (A : Set (Site d)))ᶜ ω) z n} ≤
      law w {ω | X j A z ω} * g := by
    intro j A z
    have msXf : MeasurableSet {ω | X j A z ω ∧ far (mask (touch (A : Set (Site d)))ᶜ ω) z n} :=
      (msX j A z).inter (msf A z)
    rw [← lintegral_I _ msXf]
    simp_rw [I_and (X _ _ _ _)]
    rw [lintegral_mul_indep (touch (A : Set (Site d))) _ (measurable_I (msX j A z))
      (measurable_I (msf A z)) (fun ω => I_congr (detX j A z ω))
      (fun ω => by rw [mask_mask, Set.inter_self]), lintegral_I _ (msX j A z),
      lintegral_I _ (msf A z)]
    gcongr; exact hg _ z
  have h3 : ∀ j ∈ Finset.range m, ∑' A : Finset (Site d), ∑' z, law w {ω | X j A z ω} ≤
      L * law w {ω | j ∈ Finset.range m ∧ E j ω} := by
    intro j hj
    have mXI : ∀ A z, Measurable fun ω => I (X j A z ω) := fun A z => measurable_I (msX j A z)
    simp_rw [← lintegral_I _ (msX j _ _)]
    rw [← lintegral_I _ (ms1 j), ← lintegral_const_mul _ (measurable_I (ms1 j))]
    have : ∀ A : Finset (Site d), ∑' z, ∫⁻ ω, I (X j A z ω) ∂law w =
        ∫⁻ ω, ∑' z, I (X j A z ω) ∂law w := fun A =>
      (lintegral_tsum fun z => (mXI A z).aemeasurable).symm
    simp_rw [this]
    rw [← lintegral_tsum fun A => (Measurable.tsum fun z => mXI A z).aemeasurable]
    refine lintegral_mono fun ω => ?_
    simp only [X, I_and (_ ∧ _), I_and (E j ω)]
    simp_rw [ENNReal.tsum_mul_left, ← vol_eq_tsum, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    have h4 : ∑' A : Finset (Site d), I (ball ω x j = (A : Set (Site d))) ≤ 1 := by
      simpa using I_finset_sum_le (ball ω x j) fun _ => 1
    by_cases h5 : E j ω
    · rw [I_true h5, I_true ⟨hj, h5⟩, one_mul, mul_one]
      calc _ ≤ 1 * L := mul_le_mul' h4 (hEdet' j ω h5)
        _ = L := one_mul _
    · rw [I_false h5]; simp
  calc _ ≤ ∑ j ∈ Finset.range m, (∑' A : Finset (Site d), ∑' z, law w {ω | X j A z ω}) * g := by
        refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
        simp_rw [← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum fun A => ENNReal.tsum_le_tsum fun z => h2 j A z
    _ ≤ ∑ j ∈ Finset.range m, L * law w {ω | j ∈ Finset.range m ∧ E j ω} * g :=
        Finset.sum_le_sum fun j hj => by gcongr; exact h3 j hj
    _ = L * g * ∑ j ∈ Finset.range m, law w {ω | j ∈ Finset.range m ∧ E j ω} := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
        rw [← measure_biUnion_finset]
        · congr 2
          ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
          exact exists_congr fun j => ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
        · exact fun i _ j _ hij => Set.disjoint_left.2 fun ω h h' => hij (hdisj i j ω h.2 h'.2)
        · exact fun j _ => ms1 j

/-- The volume of the cluster of any vertex has the same tail. -/
lemma tail_real {K : Site d → ℝ≥0} {T : ℕ} (hT : Tail K T) (x : Site d) {m D : ℕ} (hm : 1 ≤ m)
    (hD : 1 ≤ D) : tlaw K {ω | ((m ^ 2 : ℕ) : ℝ≥0∞) ≤ D * vol (cluster ω x)} ≤
      ENNReal.ofReal (T / √((m : ℝ) ^ 2 / D)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set n := ⌈(m : ℝ) ^ 2 / D⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have msf : Measurable fun v : ℝ≥0∞ => I ((n : ℝ≥0∞) ≤ v) := measurable_I measurableSet_Ici
  have h1 : tlaw K {ω | (n : ℝ≥0∞) ≤ vol (cluster ω x)} =
      tlaw K {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)} := by
    have h := lintegral_cluster K x (fun v => I ((n : ℝ≥0∞) ≤ v)) msf
    have ma : ∀ y : Site d, MeasurableSet {ω : Config d | (n : ℝ≥0∞) ≤ vol (cluster ω y)} :=
      fun y => measurable_vol_cluster y measurableSet_Ici
    rwa [lintegral_I _ (ma x), lintegral_I _ (ma 0)] at h
  calc _ ≤ tlaw K {ω | (n : ℝ≥0∞) ≤ vol (cluster ω x)} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        by_cases hv : vol (cluster ω x) = ⊤
        · rw [hv]; exact le_top
        · have hf := finite_of_vol hv
          have e : vol (cluster ω x) = (hf.toFinset.card : ℝ≥0∞) := by
            rw [← vol_finset]; simp
          rw [e] at hω ⊢
          have h2 : m ^ 2 ≤ D * hf.toFinset.card := by exact_mod_cast hω
          have h3 : n ≤ hf.toFinset.card := by
            rw [hn, Nat.ceil_le, div_le_iff₀ hD0]
            have : ((m ^ 2 : ℕ) : ℝ) ≤ ((D * hf.toFinset.card : ℕ) : ℝ) := by exact_mod_cast h2
            push_cast at this
            linarith
          exact_mod_cast h3
    _ ≤ ENNReal.ofReal (T / √n) := by rw [h1]; exact hT.2 n hn1
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        gcongr
        exact Nat.le_ceil _

open Classical in
/-- Intensities restricted to the bonds in `T`. -/
def res (T : Set (Bond d)) (K : Site d → ℝ≥0) : Bond d → ℝ≥0 := fun e => if e ∈ T then bw K e else 0

lemma law_res (T : Set (Bond d)) (K : Site d → ℝ≥0) {p : Config d → Prop}
    (hp : MeasurableSet {ω | p ω}) : law (res T K) {ω | p ω} = tlaw K {ω | p (mask T ω)} := by
  have h : law (res T K) = (tlaw K).map (mask T) := (law_mask T (bw K)).symm
  rw [h, Measure.map_apply (measurable_mask T) hp]; rfl

/-- The one-arm recursion. -/
lemma arm_step {K : Site d → ℝ≥0} (hK : Sym K) (hM : tot K ≠ ⊤) {T : ℕ} (hT : Tail K T) {m : ℕ}
    (hm : 1 ≤ m) {g : ℝ≥0∞} (hg : ∀ (T : Set (Bond d)) z, tlaw K {ω | far (mask T ω) z m} ≤ g)
    {D : ℕ} (hD : 1 ≤ D) (Y : Set (Bond d)) (x : Site d) :
    tlaw K {ω | far (mask Y ω) x (3 * m)} ≤
      ENNReal.ofReal (T / √((m : ℝ) ^ 2 / D)) + (m : ℝ≥0∞) / D * g * g := by
  let small : ℕ → Config d → Prop := fun j ω => D * vol (sphere ω x j) < m
  let E : ℕ → Config d → Prop := fun j ω =>
    m ≤ j ∧ far ω x j ∧ small j ω ∧ ∀ i, m ≤ i → i < j → ¬ small i ω
  have ms_small : ∀ j, MeasurableSet {ω | small j ω} := fun j =>
    ((measurable_vol fun y => ms_sphere x y j).const_mul _) measurableSet_Iio
  have msE : ∀ j, MeasurableSet {ω | E j ω} := by
    intro j
    refine (MeasurableSet.const _).inter ((ms_far x j).inter ((ms_small j).inter ?_))
    have : {ω : Config d | ∀ i, m ≤ i → i < j → ¬ small i ω} =
        ⋂ i, ⋂ (_ : m ≤ i), ⋂ (_ : i < j), {ω | small i ω}ᶜ := by ext ω; simp
    change MeasurableSet {ω : Config d | ∀ i, m ≤ i → i < j → ¬ small i ω}
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (ms_small i).compl
  have farE : ∀ j ω, E j ω → far ω x m := fun j ω h => far_anti h.1 h.2.1
  have hres : ∀ᵐ ω ∂law (res Y K), FiniteDegrees ω := by
    have h := ae_finiteDegrees hK hM
    rw [ae_iff] at h ⊢
    have msn : MeasurableSet {ω : Config d | ¬ FiniteDegrees ω} := ms_finiteDegrees.compl
    rw [law_res Y K msn]
    refine measure_mono_null (fun ω h1 h2 => h1 (finiteDegrees_mask h2 Y)) h
  have hstop := stop_arm (res Y K) x (2 * m) m ((m : ℝ≥0∞) / D) g E msE
    (fun j ω => by
      have h1 : ∀ i ≤ j, sphere (mask (touch (ball ω x j)) ω) x i = sphere ω x i := fun i hi =>
        sphere_mask rfl hi
      have h2 : far (mask (touch (ball ω x j)) ω) x j ↔ far ω x j := by
        rw [far_iff, far_iff]
        exact exists_congr fun y => by
          have := h1 j le_rfl
          exact Set.ext_iff.1 this y
      simp only [E, small, h2, h1 j le_rfl]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
        forall₃_congr fun i _ hi => by rw [h1 i hi.le])
    (fun j ω h => by
      have h1 : D * vol (sphere ω x j) < m := h.2.2.1
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using Nat.one_le_iff_ne_zero.1 hD))
        (Or.inl (by simp)), mul_comm]
      exact h1.le)
    (fun i j ω hi hj => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hi.2.2.1 (hj.2.2.2 i hi.1 h)
      · exact h
      · exact absurd hj.2.2.1 (hi.2.2.2 j hj.1 h))
    (fun T z => by
      have msz : MeasurableSet {ω : Config d | far (mask T ω) z m} :=
        measurable_mask T (ms_far z m)
      rw [law_res Y K msz]
      simp_rw [mask_mask]
      exact hg _ z) hres
  have hincl : ∀ ω, far ω x (3 * m) → ((m ^ 2 : ℕ) : ℝ≥0∞) ≤ D * vol (cluster ω x) ∨
      ∃ j ∈ Finset.range (2 * m), E j ω ∧ ∃ z ∈ sphere ω x j,
        far (mask (touch (ball ω x j))ᶜ ω) z m := by
    intro ω hω
    by_cases h : ∃ j, m ≤ j ∧ j < 2 * m ∧ small j ω
    · right
      classical
      have hj := Nat.find_spec h
      set j := Nat.find h
      refine ⟨j, Finset.mem_range.2 hj.2.1, ⟨hj.1, far_anti (by omega) hω, hj.2.2,
        fun i hi hij hs => Nat.find_min h hij ⟨hi, by omega, hs⟩⟩, ?_⟩
      obtain ⟨y, hy, hy'⟩ := hω
      have hyA : y ∉ ball ω x j := fun h' => hy' (ball_le ω x (by omega) h')
      obtain ⟨a, ha, z, hz, h1, h2⟩ := last_exit_cluster (self_mem_ball ω x j) hy hyA
      have hzs : z ∈ ball ω x (j + 1) := ball_step ha h1
      refine ⟨z, ⟨hzs, hz⟩, y, h2, fun h3 => hy' ?_⟩
      exact ball_le ω x (by omega) (ball_trans hzs (ball_mono (mask_le _ _) _ _ h3))
    · left
      push Not at h
      calc ((m ^ 2 : ℕ) : ℝ≥0∞) = ∑ i ∈ Finset.range m, (m : ℝ≥0∞) := by
            simp [pow_two]
        _ ≤ ∑ i ∈ Finset.range m, D * vol (sphere ω x (m + i)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have := h (m + i) (by omega) (by have := Finset.mem_range.1 hi; omega)
            exact not_lt.1 this
        _ = D * ∑ i ∈ Finset.range m, vol (sphere ω x (m + i)) := by rw [Finset.mul_sum]
        _ ≤ D * vol (cluster ω x) := by
            gcongr
            exact (sum_vol_sphere ω x m m).trans (vol_mono (ball_subset_cluster _ _ _))
  have msv : MeasurableSet {ω : Config d | ((m ^ 2 : ℕ) : ℝ≥0∞) ≤ D * vol (cluster ω x)} :=
    ((measurable_vol_cluster x).const_mul _) measurableSet_Ici
  rw [← law_res Y K (ms_far x (3 * m))]
  calc _ ≤ law (res Y K) ({ω | ((m ^ 2 : ℕ) : ℝ≥0∞) ≤ D * vol (cluster ω x)} ∪
        {ω | ∃ j ∈ Finset.range (2 * m), E j ω ∧ ∃ z ∈ sphere ω x j,
          far (mask (touch (ball ω x j))ᶜ ω) z m}) := measure_mono fun ω hω => hincl ω hω
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by
        refine add_le_add ?_ (hstop.trans (mul_le_mul_right ?_ _))
        · rw [law_res Y K msv]
          refine le_trans (measure_mono fun ω hω => ?_) (tail_real hT x hm hD)
          have hω' : ((m ^ 2 : ℕ) : ℝ≥0∞) ≤ D * vol (cluster (mask Y ω) x) := hω
          exact hω'.trans (mul_le_mul_right (mono_vol_cluster x (mask_le Y ω)) _)
        · calc _ ≤ law (res Y K) {ω | far ω x m} := by
                refine measure_mono fun ω hω => ?_
                obtain ⟨j, _, h⟩ := hω
                exact farE j ω h
            _ ≤ g := by rw [law_res Y K (ms_far x m)]; exact hg Y x

/-- Uniform one-arm bound under arbitrary deletions. -/
lemma one_arm {K : Site d → ℝ≥0} (hK : Sym K) (hM : tot K ≠ ⊤) {T : ℕ} (hT : Tail K T)
    (Y : Set (Bond d)) (x : Site d) (r : ℕ) :
    tlaw K {ω | far (mask Y ω) x r} ≤ ENNReal.ofReal (1296 * T ^ 2 / (r + 1)) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT.1
  have hT0 : (0 : ℝ) < T := by linarith
  have key : ∀ k : ℕ, ∀ (Y : Set (Bond d)) x, tlaw K {ω | far (mask Y ω) x (3 ^ k)} ≤
      ENNReal.ofReal (216 * T ^ 2 / 3 ^ k) := by
    intro k
    induction k with
    | zero =>
      intro Y x
      refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [pow_zero, div_one]
      nlinarith
    | succ k ih =>
      intro Y x
      have hm : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
      have h := arm_step hK hM hT hm ih (D := (36 * T) ^ 2) (Nat.one_le_pow _ _ (by have := hT.1; omega)) Y x
      rw [pow_succ, mul_comm (3 ^ k) 3]
      refine h.trans (le_of_eq ?_)
      set m : ℝ := 3 ^ k with hm'
      have hm0 : 0 < m := by positivity
      have e1 : ((3 ^ k : ℕ) : ℝ≥0∞) = ENNReal.ofReal m := by
        rw [hm', ← ENNReal.ofReal_natCast]; push_cast; rfl
      have e2 : (((36 * T) ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((36 * T) ^ 2) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      have e3 : √((((3 ^ k : ℕ) : ℝ)) ^ 2 / (((36 * T) ^ 2 : ℕ) : ℝ)) = m / (36 * T) := by
        push_cast
        rw [← div_pow, Real.sqrt_sq (by positivity)]
      rw [e1, e2, e3, ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      field_simp
      ring
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Nat.cast_zero, zero_add, div_one]
    nlinarith
  · have h1 : 3 ^ Nat.log 3 r ≤ r := Nat.pow_log_le_self 3 hr.ne'
    have h2 : r < 3 ^ (Nat.log 3 r + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
    calc _ ≤ tlaw K {ω | far (mask Y ω) x (3 ^ Nat.log 3 r)} := measure_mono fun ω h => far_anti h1 h
      _ ≤ _ := key _ Y x
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : (r : ℝ) + 1 ≤ 3 ^ Nat.log 3 r * 3 := by
            rw [← pow_succ]; exact_mod_cast h2
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h4 : (0 : ℝ) < 3 ^ Nat.log 3 r := by positivity
          nlinarith [mul_pos (pow_pos hT0 2) h4]

/-! ### Part G: volume and resistance -/

/-- Number of oriented open bonds starting in the ball of radius `r`. -/
def vv (ω : Config d) (r : ℕ) : ℝ≥0∞ :=
  ∑' u, ∑' v, I (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u)

lemma ms_vv (u v : Site d) (r : ℕ) :
    MeasurableSet {ω : Config d | u ∈ ball ω 0 r ∧ v ∈ neighbours ω u} :=
  (ms_ball 0 u r).inter (ms_nbr u v)

lemma measurable_vv (r : ℕ) : Measurable fun ω : Config d => vv ω r :=
  Measurable.tsum fun u => Measurable.tsum fun v => measurable_I (ms_vv u v r)

lemma lintegral_vv (μ : Measure (Config d)) (r : ℕ) :
    ∫⁻ ω, vv ω r ∂μ = ∑' u, ∑' v, μ {ω | u ∈ ball ω 0 r ∧ v ∈ neighbours ω u} := by
  unfold vv
  rw [lintegral_tsum fun u => (Measurable.tsum fun v => measurable_I (ms_vv u v r)).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_tsum fun v => (measurable_I (ms_vv u v r)).aemeasurable]
  exact tsum_congr fun v => lintegral_I _ (ms_vv u v r)

lemma ball_remove_bond {ω : Config d} {u v : Site d} (h : u ≠ v) {y : Site d} {n : ℕ}
    (hy : y ∈ ball ω 0 n) : y ∈ ball (mask {bd u v h}ᶜ ω) 0 n ∨
      u ∈ ball (mask {bd u v h}ᶜ ω) 0 n ∨ v ∈ ball (mask {bd u v h}ᶜ ω) 0 n := by
  induction n generalizing y with
  | zero => exact Or.inl hy
  | succ n ih =>
    rcases hy with hy | ⟨z, hz, hy⟩
    · exact (ih hy).imp (fun h => Or.inl h) (Or.imp (fun h => Or.inl h) fun h => Or.inl h)
    · rcases ih hz with h1 | h1 | h1
      · obtain ⟨h2, h3⟩ := mem_nbr.1 hy
        by_cases h4 : bd z y h2 = bd u v h
        · have h5 : z ∈ (bd u v h).val := by rw [← h4]; simp
          rcases mem_bd.1 h5 with rfl | rfl
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inl (ball_step h1 (mem_nbr_mask.2 ⟨h2, h4, h3⟩))
      · exact Or.inr (Or.inl (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inl h1))

lemma mean_vv {K : Site d → ℝ≥0} (hK : Sym K) (r : ℕ) :
    ∫⁻ ω, vv ω r ∂tlaw K ≤ 2 * tot K * mb K r := by
  rw [lintegral_vv]
  have one : ∀ u v, tlaw K {ω | u ∈ ball ω 0 r ∧ v ∈ neighbours ω u} ≤
      K (v - u) * tlaw K {ω | u ∈ ball ω 0 r} + K (u - v) * tlaw K {ω | v ∈ ball ω 0 r} := by
    intro u v
    by_cases huv : u = v
    · have : {ω : Config d | u ∈ ball ω 0 r ∧ v ∈ neighbours ω u} = ∅ := by
        ext ω; simp [mem_nbr, huv]
      rw [this]; simp
    have hsym : K (u - v) = K (v - u) := by rw [← hK.neg, neg_sub]
    have ind1 : ∀ w, tlaw K {ω | v ∈ neighbours ω u ∧ w ∈ ball (mask {bd u v huv}ᶜ ω) 0 r} ≤
        K (v - u) * tlaw K {ω | w ∈ ball ω 0 r} := by
      intro w
      have m1 : MeasurableSet {ω : Config d | w ∈ ball (mask {bd u v huv}ᶜ ω) 0 r} :=
        measurable_mask _ (ms_ball 0 w r)
      have m2 : MeasurableSet {ω : Config d | v ∈ neighbours ω u ∧
        w ∈ ball (mask {bd u v huv}ᶜ ω) 0 r} := (ms_nbr u v).inter m1
      rw [← lintegral_I _ m2]
      simp_rw [I_and]
      rw [lintegral_mul_indep {bd u v huv} _ (measurable_I (ms_nbr u v)) (measurable_I m1)
        (fun ω => I_congr ?_) (fun ω => by rw [mask_mask, Set.inter_self]),
        lintegral_I _ (ms_nbr u v), lintegral_I _ m1]
      · exact mul_le_mul' (law_nbr_le hK u v)
          (measure_mono fun ω hω => ball_mono (mask_le _ ω) 0 r hω)
      · rw [mem_nbr_mask, mem_nbr]
        exact exists_congr fun h => and_iff_right rfl
    rw [hsym]
    refine le_trans ?_ (add_le_add (ind1 u) (ind1 v))
    refine le_trans (measure_mono fun ω hω => ?_) (measure_union_le _ _)
    rcases ball_remove_bond huv hω.1 with h | h | h
    · exact Or.inl ⟨hω.2, h⟩
    · exact Or.inl ⟨hω.2, h⟩
    · exact Or.inr ⟨hω.2, h⟩
  have hmb : ∑' u, tlaw K {ω | u ∈ ball ω 0 r} = mb K r := (lintegral_vol _ fun y => ms_ball 0 y r).symm
  calc _ ≤ ∑' u, ∑' v, ((K (v - u) : ℝ≥0∞) * tlaw K {ω | u ∈ ball ω 0 r} +
        K (u - v) * tlaw K {ω | v ∈ ball ω 0 r}) :=
        ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v => one u v
    _ = ∑' u, ∑' v, (K (v - u) : ℝ≥0∞) * tlaw K {ω | u ∈ ball ω 0 r} +
        ∑' v, ∑' u, (K (u - v) : ℝ≥0∞) * tlaw K {ω | v ∈ ball ω 0 r} := by
        simp_rw [ENNReal.tsum_add]
        congr 1
        exact ENNReal.tsum_comm
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_right, tsum_sub, ENNReal.tsum_mul_left, hmb]; ring

/-- Ball volume weighted by degree volume. -/
lemma ball_vv (K : Site d → ℝ≥0) (r s : ℕ) :
    ∫⁻ ω, vv ω r * vol (ball ω 0 s) ∂tlaw K ≤ (r + 2 : ℕ) * mb K s * ∫⁻ ω, vv ω r ∂tlaw K := by
  classical
  have m : ∀ u v, Measurable fun ω : Config d =>
      I (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u) * vol (ball ω 0 s) := fun u v =>
    (measurable_I (ms_vv u v r)).mul (measurable_vol_ball 0 s)
  have e : ∫⁻ ω, vv ω r * vol (ball ω 0 s) ∂tlaw K = ∑' u, ∑' v,
      ∫⁻ ω, I (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u) * vol (ball ω 0 s) ∂tlaw K := by
    unfold vv
    simp_rw [← ENNReal.tsum_mul_right]
    rw [lintegral_tsum fun u => (Measurable.tsum fun v => m u v).aemeasurable]
    exact tsum_congr fun u => lintegral_tsum fun v => (m u v).aemeasurable
  rw [e, lintegral_vv, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases huv : u = v
  · have : ∀ ω : Config d, ¬ (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u) := by
      intro ω; simp [mem_nbr, huv]
    simp [I_false (this _)]
  have h := selection (bw K) {Γ' | ∃ Γ, Wit 0 u r Γ ∧ Γ' = insert (bd u v huv) Γ}
    (measurable_vol_ball 0 s) (mono_vol_ball 0 s) ((r + 2 : ℕ) * mb K s) (by
      rintro _ ⟨Γ, ⟨-, U, h0, hu, hU, hΓU⟩, rfl⟩
      refine forced_ball K s (r + 2) (U := insert v U) (by simp [h0])
        ((Finset.card_insert_le _ _).trans (by omega)) fun e he w hw => ?_
      rcases Finset.mem_insert.1 he with rfl | he
      · rcases mem_bd.1 hw with rfl | rfl <;> simp [hu]
      · simp [hΓU e he w hw])
  have e2 : ∀ ω : Config d, (∃ Γ' ∈ {Γ' | ∃ Γ, Wit 0 u r Γ ∧ Γ' = insert (bd u v huv) Γ},
      ∀ e ∈ Γ', ω e = 1) ↔ (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u) := by
    intro ω
    rw [mem_ball_iff_wit, mem_nbr]
    constructor
    · rintro ⟨_, ⟨Γ, h1, rfl⟩, h2⟩
      exact ⟨⟨Γ, h1, fun e he => h2 e (by simp [he])⟩, huv, h2 _ (by simp)⟩
    · rintro ⟨⟨Γ, h1, h2⟩, h3, h4⟩
      refine ⟨_, ⟨Γ, h1, rfl⟩, fun e he => ?_⟩
      rcases Finset.mem_insert.1 he with rfl | he
      · exact h4
      · exact h2 e he
  simp only [e2] at h
  exact h

section LimitVolume
variable {J : Site d → ℝ} {P : ℝ → Measure (Config d)} {b : ℝ}

lemma compare' (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {r : ℕ} {E : Set (Config d)}
    (hE : Observable r E) : μ E ≤ ∫⁻ ω, I (ω ∈ E) * vol (sphere ω 0 r) ∂tlaw (scal b J) := by
  refine (compare hJ hP hb hμ hE).trans (le_of_eq ?_)
  have m : ∀ z, MeasurableSet {ω : Config d | ω ∈ E ∧ z ∈ sphere ω 0 r} := fun z =>
    MeasurableSet.inter hE.1 (ms_sphere 0 z r)
  simp_rw [vol_eq_tsum, ← ENNReal.tsum_mul_left, ← I_and]
  rw [lintegral_tsum fun z => (measurable_I (m z)).aemeasurable]
  exact tsum_congr fun z => (lintegral_I _ (m z)).symm

/-- Averaged comparison over `m` consecutive stages. -/
lemma compare_avg (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {r : ℕ} {E : Set (Config d)}
    (hE : Observable r E) (m : ℕ) :
    (m : ℝ≥0∞) * μ E ≤ ∫⁻ ω, I (ω ∈ E) * vol (ball ω 0 (r + m)) ∂tlaw (scal b J) := by
  have mE : Measurable fun ω : Config d => I (ω ∈ E) := measurable_I hE.1
  induction m with
  | zero => simp
  | succ m ih =>
    have m1 : Measurable fun ω : Config d => I (ω ∈ E) * vol (ball ω 0 (r + m)) :=
      mE.mul (measurable_vol_ball 0 _)
    have h := compare' hJ hP hb hμ (hE.mono (Nat.le_add_right r m))
    have e : ∀ ω : Config d, I (ω ∈ E) * vol (ball ω 0 (r + (m + 1))) =
        I (ω ∈ E) * vol (ball ω 0 (r + m)) + I (ω ∈ E) * vol (sphere ω 0 (r + m)) := by
      intro ω; rw [← add_assoc, vol_sphere, mul_add]
    simp_rw [e]
    rw [lintegral_add_left m1]
    push_cast
    rw [add_mul, one_mul]
    exact add_le_add ih h

lemma observable_vv (u v : Site d) (r : ℕ) :
    Observable r {ω : Config d | u ∈ ball ω 0 r ∧ v ∈ neighbours ω u} := by
  refine ⟨ms_vv u v r, fun ω η _ _ h => ?_⟩
  have h1 := ball_congr h r (Nat.le_succ r)
  simp only [Set.mem_ofPred_eq, h1]
  exact and_congr_right fun hu => by rw [h u hu]

/-- Mean degree volume under a limit law. -/
lemma limit_vv (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {T : ℕ} (hT : Tail (scal b J) T) {r : ℕ}
    (hr : 1 ≤ r) : ∫⁻ ω, vv ω r ∂μ ≤
      (24 * (16 * T ^ 2) ^ 2 * r ^ 2 : ℕ) * tot (scal b J) := by
  set K := scal b J
  have hK : Sym K := scal_sym hJ b
  have hM : tot K ≠ ⊤ := tot_scal hJ b
  have h1 : ((r + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, vv ω r ∂μ ≤
      ∫⁻ ω, vv ω r * vol (ball ω 0 (r + (r + 1))) ∂tlaw K := by
    have m : ∀ u v, Measurable fun ω : Config d =>
        I (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u) * vol (ball ω 0 (r + (r + 1))) := fun u v =>
      (measurable_I (ms_vv u v r)).mul (measurable_vol_ball 0 _)
    rw [lintegral_vv]
    unfold vv
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [lintegral_tsum fun u => (Measurable.tsum fun v => m u v).aemeasurable]
    refine ENNReal.tsum_le_tsum fun u => ?_
    rw [lintegral_tsum fun v => (m u v).aemeasurable]
    exact ENNReal.tsum_le_tsum fun v => compare_avg hJ hP hb hμ (observable_vv u v r) (r + 1)
  have h2 := h1.trans ((ball_vv K r _).trans (mul_le_mul_right (mean_vv hK r) _))
  have h3 : ((r + 1 : ℕ) : ℝ≥0∞) * ∫⁻ ω, vv ω r ∂μ ≤
      ((r + 1 : ℕ) : ℝ≥0∞) * ((24 * (16 * T ^ 2) ^ 2 * r ^ 2 : ℕ) * tot K) := by
    refine h2.trans ?_
    calc _ ≤ ((r + 2 : ℕ) : ℝ≥0∞) * (16 * T ^ 2 * (r + (r + 1) + 1) : ℕ) *
          (2 * tot K * (16 * T ^ 2 * (r + 1) : ℕ)) := by
          gcongr
          · exact_mod_cast mb_le hK hM hT (r + (r + 1))
          · exact mb_le hK hM hT r
      _ = ((r + 1 : ℕ) : ℝ≥0∞) * (((r + 2) * (4 * (16 * T ^ 2) ^ 2 * (r + 1)) : ℕ) * tot K) := by
          push_cast; ring
      _ ≤ _ := by
          refine mul_le_mul' le_rfl (mul_le_mul' (Nat.cast_le.2 ?_) le_rfl)
          have h4 : r + 2 ≤ 3 * r := by omega
          have h5 : r + 1 ≤ 2 * r := by omega
          calc (r + 2) * (4 * (16 * T ^ 2) ^ 2 * (r + 1)) ≤
                (3 * r) * (4 * (16 * T ^ 2) ^ 2 * (2 * r)) := by gcongr
            _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h3

/-- The expected number of oriented bonds, as a natural number. -/
lemma degreeVolume_eq {ω : Config d} (h : FiniteDegrees ω) (r : ℕ) :
    (degreeVolume ω r : ℝ≥0∞) = vv ω r := by
  set S := {z : Site d × Site d | z.1 ∈ ball ω 0 r ∧ z.2 ∈ neighbours ω z.1} with hS
  have hf : S.Finite := by
    refine ((ball_finite h 0 r).biUnion fun u _ => (h u).image fun v => (u, v)).subset ?_
    rintro ⟨u, v⟩ ⟨h1, h2⟩
    exact Set.mem_biUnion h1 ⟨v, h2, rfl⟩
  have h1 : (degreeVolume ω r : ℝ≥0∞) = ((S.encard : ℕ∞) : ℝ≥0∞) := by
    rw [← hf.cast_ncard_eq]; simp [degreeVolume, hS]
  rw [h1, ← ENNReal.tsum_set_one, tsum_subtype S fun _ => (1 : ℝ≥0∞), vv, ← ENNReal.tsum_prod]
  refine tsum_congr fun p => ?_
  by_cases hp : p.1 ∈ ball ω 0 r ∧ p.2 ∈ neighbours ω p.1
  · rw [I_true hp, Set.indicator_of_mem (show p ∈ S from hp)]
  · rw [I_false hp, Set.indicator_of_notMem (show p ∉ S from hp)]

lemma ball_le_vv {ω : Config d} (h : (cluster ω 0).Infinite) (r : ℕ) : vol (ball ω 0 r) ≤ vv ω r := by
  rw [vol_eq_tsum, vv]
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases hu : u ∈ ball ω 0 r
  swap
  · rw [I_false hu]; exact zero_le
  obtain ⟨v, hv⟩ : ∃ v, v ∈ neighbours ω u := by
    by_contra h'
    push Not at h'
    have h1 : cluster ω u ⊆ {u} := by
      intro y hy
      obtain ⟨n, hn⟩ := mem_cluster.1 hy
      clear hy
      induction n generalizing y with
      | zero => exact hn
      | succ n ih =>
        rcases hn with hn | ⟨z, hz, hy⟩
        · exact ih hn
        · rw [show z = u from ih hz] at hy
          exact absurd hy (h' y)
    rw [cluster_eq (ball_subset_cluster _ _ _ hu)] at h1
    exact h ((Set.finite_singleton u).subset h1)
  calc _ = I (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u) := by rw [I_true hu, I_true ⟨hu, hv⟩]
    _ ≤ _ := ENNReal.le_tsum (f := fun v => I (u ∈ ball ω 0 r ∧ v ∈ neighbours ω u)) v

lemma far_of_infinite {ω : Config d} (h : (cluster ω 0).Infinite) (hf : FiniteDegrees ω) (r : ℕ) :
    far ω 0 r := by
  by_contra h'
  refine h ((ball_finite hf 0 r).subset fun y hy => ?_)
  by_contra h1
  exact h' ⟨y, hy, h1⟩

/-- Small balls are unlikely under a limit law. -/
lemma limit_lower (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {T : ℕ} (hT : Tail (scal b J) T) {r : ℕ}
    (hr : 1 ≤ r) {L : ℝ} (hL : 1 ≤ L) :
    μ {ω | vol (ball ω 0 r) < ENNReal.ofReal ((r : ℝ) ^ 2 / L)} ≤
      ENNReal.ofReal (4 * (1296 * T ^ 2) / L) := by
  set K := scal b J
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : (0 : ℝ) < L := by linarith
  set l : ℝ≥0∞ := ENNReal.ofReal (2 * r / L) with hl
  let small : ℕ → Config d → Prop := fun j ω => vol (sphere ω 0 j) < l
  let E : ℕ → Set (Config d) := fun j => {ω |
    r / 2 ≤ j ∧ far ω 0 j ∧ small j ω ∧ ∀ i, r / 2 ≤ i → i < j → ¬ small i ω}
  have ms_small : ∀ j, MeasurableSet {ω | small j ω} := fun j =>
    (measurable_vol fun y => ms_sphere 0 y j) measurableSet_Iio
  have msE : ∀ j, MeasurableSet (E j) := by
    intro j
    refine (MeasurableSet.const _).inter ((ms_far 0 j).inter ((ms_small j).inter ?_))
    have : {ω : Config d | ∀ i, r / 2 ≤ i → i < j → ¬ small i ω} =
        ⋂ i, ⋂ (_ : r / 2 ≤ i), ⋂ (_ : i < j), {ω | small i ω}ᶜ := by ext ω; simp
    change MeasurableSet {ω : Config d | ∀ i, r / 2 ≤ i → i < j → ¬ small i ω}
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      (ms_small i).compl
  have obs : ∀ j, Observable j (E j) := by
    intro j
    refine ⟨msE j, fun ω η _ _ h => ?_⟩
    have h1 := ball_congr h
    have h2 : ∀ i ≤ j, sphere η 0 i = sphere ω 0 i := fun i hi => by
      rw [sphere, sphere, h1 _ (by omega), h1 _ (by omega)]
    have h3 : far η 0 j ↔ far ω 0 j := by
      rw [far_iff, far_iff]
      exact exists_congr fun y => Set.ext_iff.1 (h2 j le_rfl) y
    simp only [E, small, Set.mem_ofPred_eq, h3, h2 j le_rfl]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₃_congr fun i _ hi => by rw [h2 i hi.le]
  have hdisj : ∀ i j, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.2.2.2 i hi.1 h hi.2.2.1
    · exact hi.2.2.2 j hj.1 h hj.2.2.1
  have h1 : μ {ω | vol (ball ω 0 r) < ENNReal.ofReal ((r : ℝ) ^ 2 / L)} ≤
      ∑ j ∈ Finset.range r, μ (E j) := by
    refine le_trans (measure_mono_ae ?_) (measure_biUnion_finset_le _ _)
    filter_upwards [limit_finiteDegrees hJ hP hb hμ, limit_infinite hJ hP hb hμ] with ω hfd hinf hω
    have hω' : vol (ball ω 0 r) < ENNReal.ofReal ((r : ℝ) ^ 2 / L) := hω
    by_cases h : ∃ j, r / 2 ≤ j ∧ j < r ∧ small j ω
    · classical
      have hj := Nat.find_spec h
      refine Set.mem_biUnion (x := Nat.find h) (by simpa using hj.2.1)
        ⟨hj.1, far_of_infinite hinf hfd _, hj.2.2, fun i hi hij hs =>
          Nat.find_min h hij ⟨hi, by omega, hs⟩⟩
    · exfalso
      push Not at h
      refine absurd hω' (not_lt.2 ?_)
      calc ENNReal.ofReal ((r : ℝ) ^ 2 / L) ≤ ((r - r / 2 : ℕ) : ℝ≥0∞) * l := by
            rw [hl, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 : (r : ℝ) ≤ 2 * ((r - r / 2 : ℕ) : ℝ) := by
              have : r ≤ 2 * (r - r / 2) := by omega
              exact_mod_cast this
            rw [← mul_div_assoc]
            gcongr
            nlinarith
        _ = ∑ i ∈ Finset.range (r - r / 2), l := by simp
        _ ≤ ∑ i ∈ Finset.range (r - r / 2), vol (sphere ω 0 (r / 2 + i)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have := Finset.mem_range.1 hi
            exact not_lt.1 (h (r / 2 + i) (by omega) (by omega))
        _ ≤ vol (ball ω 0 r) := by
            refine (sum_vol_sphere ω 0 (r / 2) (r - r / 2)).trans (le_of_eq ?_)
            congr 2; omega
  have h2 : ∀ j, μ (E j) ≤ l * tlaw K (E j) := by
    intro j
    refine (compare' hJ hP hb hμ (obs j)).trans ?_
    rw [← lintegral_I _ (msE j), ← lintegral_const_mul _ (measurable_I (msE j))]
    refine lintegral_mono fun ω => ?_
    change I (ω ∈ E j) * vol (sphere ω 0 j) ≤ l * I (ω ∈ E j)
    by_cases h : ω ∈ E j
    · rw [I_true h, one_mul, mul_one]; exact (h.2.2.1).le
    · rw [I_false h]; simp
  have h3 : ∑ j ∈ Finset.range r, tlaw K (E j) ≤ tlaw K {ω | far ω 0 (r / 2)} := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => hdisj i j hij) fun j _ => msE j]
    refine measure_mono fun ω hω => ?_
    obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 hω
    exact far_anti hj.1 hj.2.1
  have h4 : tlaw K {ω | far ω 0 (r / 2)} ≤ ENNReal.ofReal (1296 * T ^ 2 / ((r / 2 : ℕ) + 1)) := by
    have := one_arm (scal_sym hJ b) (tot_scal hJ b) hT Set.univ 0 (r / 2)
    have e : ∀ ω : Config d, mask Set.univ ω = ω := fun ω => by funext e; simp [mask]
    simpa only [e] using this
  calc _ ≤ ∑ j ∈ Finset.range r, l * tlaw K (E j) := h1.trans (Finset.sum_le_sum fun j _ => h2 j)
    _ = l * ∑ j ∈ Finset.range r, tlaw K (E j) := by rw [Finset.mul_sum]
    _ ≤ l * ENNReal.ofReal (1296 * T ^ 2 / ((r / 2 : ℕ) + 1)) := by gcongr; exact h3.trans h4
    _ ≤ _ := by
        rw [hl, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) + 1) := by
          have : r ≤ 2 * (r / 2 + 1) := by omega
          exact_mod_cast this
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hL0]
        have h6 : (0 : ℝ) ≤ 1296 * T ^ 2 * L := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h5 h6]

end LimitVolume

/-! ### Part G2: low-energy voltages -/

/-- Open bonds leaving the ball of radius `i` whose upper endpoint has a long arm outside. -/
def vq (R : ℕ) (ω : Config d) (i : ℕ) (u v : Site d) : Prop :=
  (u ∈ ball ω 0 i ∧ v ∉ ball ω 0 i ∧ v ∈ neighbours ω u) ∧
    far (mask (touch (ball ω 0 i))ᶜ ω) v (R - i - 2)

/-- The separating set at level `i`. -/
def cut (R : ℕ) (ω : Config d) (i : ℕ) : Set (Bond d) :=
  {e | ∃ u v, ∃ h : u ≠ v, e = bd u v h ∧ vq R ω i u v}

/-- The component of the origin after deleting one separating set. -/
def comp0 (R : ℕ) (ω : Config d) (i : ℕ) : Set (Site d) := cluster (mask (cut R ω i)ᶜ ω) 0

lemma comp0_subset {R i : ℕ} (h : i + 2 ≤ R) (ω : Config d) : comp0 R ω i ⊆ ball ω 0 (R - 1) := by
  intro y hy
  by_contra hyR
  have hyA : y ∉ ball ω 0 i := fun h' => hyR (ball_le ω 0 (by omega) h')
  obtain ⟨a, ha, z, hz, h1, h2⟩ := last_exit_cluster (self_mem_ball ω 0 i) hy hyA
  obtain ⟨haz, hn, ho⟩ := mem_nbr_mask.1 h1
  refine hn ⟨a, z, haz, rfl, ⟨ha, hz, mem_nbr.2 ⟨haz, ho⟩⟩, y,
    cluster_mono (mask_mono _ (mask_le _ _)) _ h2, fun h3 => hyR ?_⟩
  have h4 : z ∈ ball ω 0 (i + 1) := ball_step ha (mem_nbr.2 ⟨haz, ho⟩)
  exact ball_le ω 0 (by omega) (ball_trans h4 (ball_mono (mask_le _ _) _ _ h3))

lemma comp0_edge {R i : ℕ} {ω : Config d} {x y : Site d} (hxy : y ∈ neighbours ω x)
    (hx : x ∈ comp0 R ω i) (hy : y ∉ comp0 R ω i) : vq R ω i x y ∨ vq R ω i y x := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := mem_nbr.1 hxy
  refine hy (nbr_mem_cluster hx (mem_nbr_mask.2 ⟨h1, ?_, h2⟩))
  rintro ⟨u, v, huv, he, hq⟩
  have hu : u = x ∨ u = y := by
    have : u ∈ (bd x y h1).val := by rw [he]; simp
    exact mem_bd.1 this
  have hv : v = x ∨ v = y := by
    have : v ∈ (bd x y h1).val := by rw [he]; simp
    exact mem_bd.1 this
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact huv rfl
  · exact h.1 hq
  · exact h.2 hq
  · exact huv rfl

lemma vq_mem {R i : ℕ} {ω : Config d} {x y : Site d} (h : vq R ω i x y ∨ vq R ω i y x) :
    x ∈ ball ω 0 (i + 1) ∧ y ∈ ball ω 0 (i + 1) ∧ (x ∉ ball ω 0 i ∨ y ∉ ball ω 0 i) := by
  rcases h with ⟨⟨h1, h2, h3⟩, -⟩ | ⟨⟨h1, h2, h3⟩, -⟩
  · exact ⟨Or.inl h1, ball_step h1 h3, Or.inr h2⟩
  · exact ⟨ball_step h1 h3, Or.inl h1, Or.inl h2⟩

lemma vq_unique {R i j : ℕ} {ω : Config d} {x y : Site d} (h : vq R ω i x y ∨ vq R ω i y x)
    (h' : vq R ω j x y ∨ vq R ω j y x) : i = j := by
  have key : ∀ {i j : ℕ}, (vq R ω i x y ∨ vq R ω i y x) → (vq R ω j x y ∨ vq R ω j y x) → ¬ i < j := by
    intro i j h h' hij
    obtain ⟨h1, h2, -⟩ := vq_mem h
    obtain ⟨-, -, h3⟩ := vq_mem h'
    rcases h3 with h3 | h3
    · exact h3 (ball_le ω 0 hij h1)
    · exact h3 (ball_le ω 0 hij h2)
  have h1 := key h h'
  have h2 := key h' h
  omega

/-- The averaged voltage. -/
def volt (m : ℕ) (ω : Config d) (x : Site d) : ℝ :=
  (∑ i ∈ Finset.range m, (comp0 (2 * m) ω i).indicator (fun _ => (1 : ℝ)) x) / m

lemma volt_zero {m : ℕ} (hm : 1 ≤ m) (ω : Config d) : volt m ω 0 = 1 := by
  have h : ∀ i ∈ Finset.range m, (comp0 (2 * m) ω i).indicator (fun _ => (1 : ℝ)) 0 = 1 :=
    fun i _ => Set.indicator_of_mem (self_mem_cluster _ _) _
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [volt, Finset.sum_congr rfl h]
  simp [hm0]

lemma volt_off {m : ℕ} {ω : Config d} {x : Site d} (hx : x ∉ ball ω 0 (2 * m - 1)) :
    volt m ω x = 0 := by
  have h : ∀ i ∈ Finset.range m, (comp0 (2 * m) ω i).indicator (fun _ => (1 : ℝ)) x = 0 :=
    fun i hi => Set.indicator_of_notMem (fun h' => hx (comp0_subset (by
      have := Finset.mem_range.1 hi; omega) ω h')) _
  rw [volt, Finset.sum_congr rfl h]; simp

/-- Number of separating bonds, over all levels. -/
def sep (m : ℕ) (ω : Config d) (u v : Site d) : ℝ≥0∞ := ∑ i ∈ Finset.range m, I (vq (2 * m) ω i u v)

lemma volt_diff {m : ℕ} (hm : 1 ≤ m) {ω : Config d} {x y : Site d} (hxy : y ∈ neighbours ω x) :
    ENNReal.ofReal ((volt m ω x - volt m ω y) ^ 2) ≤
      ENNReal.ofReal (1 / (m : ℝ) ^ 2) * (sep m ω x y + sep m ω y x) := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  let D : ℕ → ℝ := fun i => (comp0 (2 * m) ω i).indicator (fun _ => (1 : ℝ)) x -
    (comp0 (2 * m) ω i).indicator (fun _ => (1 : ℝ)) y
  have e : volt m ω x - volt m ω y = (∑ i ∈ Finset.range m, D i) / m := by
    simp only [volt, D, Finset.sum_sub_distrib]; ring
  have hD0 : ∀ i, ¬ (vq (2 * m) ω i x y ∨ vq (2 * m) ω i y x) → D i = 0 := by
    intro i hi
    by_cases h1 : x ∈ comp0 (2 * m) ω i <;> by_cases h2 : y ∈ comp0 (2 * m) ω i
    · simp [D, h1, h2]
    · exact absurd (comp0_edge hxy h1 h2) hi
    · exact absurd (comp0_edge (nbr_symm hxy) h2 h1).symm hi
    · simp [D, h1, h2]
  have hD1 : ∀ i, D i ^ 2 ≤ 1 := by
    intro i
    by_cases h1 : x ∈ comp0 (2 * m) ω i <;> by_cases h2 : y ∈ comp0 (2 * m) ω i <;>
      simp [D, h1, h2]
  by_cases h : ∃ i ∈ Finset.range m, vq (2 * m) ω i x y ∨ vq (2 * m) ω i y x
  · obtain ⟨i, hi, h⟩ := h
    have h1 : ∑ j ∈ Finset.range m, D j = D i :=
      Finset.sum_eq_single_of_mem i hi fun j _ hji => hD0 j fun h' => hji (vq_unique h' h)
    have h2 : (1 : ℝ≥0∞) ≤ sep m ω x y + sep m ω y x := by
      rw [sep, sep, ← Finset.sum_add_distrib]
      calc (1 : ℝ≥0∞) ≤ I (vq (2 * m) ω i x y) + I (vq (2 * m) ω i y x) := by
            rcases h with h | h
            · rw [I_true h]; exact le_self_add
            · rw [I_true h]; exact le_add_self
        _ ≤ _ := Finset.single_le_sum (f := fun i => I (vq (2 * m) ω i x y) + I (vq (2 * m) ω i y x))
            (fun _ _ => zero_le) hi
    calc _ ≤ ENNReal.ofReal (1 / (m : ℝ) ^ 2) * 1 := by
          rw [mul_one, e, h1, div_pow]
          exact ENNReal.ofReal_le_ofReal (by gcongr; exact hD1 i)
      _ ≤ _ := by gcongr
  · push Not at h
    have h1 : ∑ j ∈ Finset.range m, D j = 0 :=
      Finset.sum_eq_zero fun j hj => hD0 j (not_or.2 (h j hj))
    rw [e, h1]; simp

lemma ofReal_tsum_le {ι : Type*} (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) :
    ENNReal.ofReal (∑' i, g i) ≤ ∑' i, ENNReal.ofReal (g i) := by
  by_cases h : Summable g
  · exact (ENNReal.ofReal_tsum_of_nonneg hg h).le
  · rw [tsum_eq_zero_of_not_summable h]; simp

/-- Total number of separating bonds. -/
def seps (m : ℕ) (ω : Config d) : ℝ≥0∞ := ∑' u, ∑' v, sep m ω u v

lemma volt_energy {m : ℕ} (hm : 1 ≤ m) (ω : Config d) :
    ENNReal.ofReal (energy ω (volt m ω)) ≤ ENNReal.ofReal (1 / (m : ℝ) ^ 2) * seps m ω := by
  have h0 : ∀ x y, 0 ≤ (neighbours ω x).indicator (fun z => (volt m ω x - volt m ω z) ^ 2) y :=
    fun x y => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have h1 : ENNReal.ofReal (∑' x : Site d, ∑' y : Site d,
      (neighbours ω x).indicator (fun z => (volt m ω x - volt m ω z) ^ 2) y) ≤
      ENNReal.ofReal (1 / (m : ℝ) ^ 2) * (2 * seps m ω) := by
    refine (ofReal_tsum_le _ fun x => tsum_nonneg (h0 x)).trans ?_
    calc _ ≤ ∑' x, ∑' y, ENNReal.ofReal (1 / (m : ℝ) ^ 2) * (sep m ω x y + sep m ω y x) := by
          refine ENNReal.tsum_le_tsum fun x => (ofReal_tsum_le _ (h0 x)).trans ?_
          refine ENNReal.tsum_le_tsum fun y => ?_
          by_cases h : y ∈ neighbours ω x
          · rw [Set.indicator_of_mem h]; exact volt_diff hm h
          · rw [Set.indicator_of_notMem h]; simp
      _ = _ := by
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
          rw [ENNReal.tsum_comm (f := fun x y => sep m ω y x), two_mul]; rfl
  have h2 : ENNReal.ofReal 2 * ENNReal.ofReal (energy ω (volt m ω)) ≤
      ENNReal.ofReal 2 * (ENNReal.ofReal (1 / (m : ℝ) ^ 2) * seps m ω) := by
    rw [← ENNReal.ofReal_mul (by norm_num), energy, mul_div_cancel₀ _ (by norm_num)]
    refine h1.trans (le_of_eq ?_)
    rw [show ENNReal.ofReal 2 = 2 by simp]; ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by simp)).1 h2

lemma measurable_mask_ball (i : ℕ) :
    Measurable fun ω : Config d => mask (touch (ball ω 0 i))ᶜ ω := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  have h : MeasurableSet {ω : Config d | e ∈ (touch (ball ω 0 i))ᶜ} := by
    have : {ω : Config d | e ∈ (touch (ball ω 0 i))ᶜ} = (⋃ x ∈ e.val, {ω | x ∈ ball ω 0 i})ᶜ := by
      ext ω; simp only [touch, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
      exact not_congr (exists_congr fun x => and_comm)
    rw [this]
    exact (Finset.measurableSet_biUnion _ fun x _ => ms_ball 0 x i).compl
  have h2 : (fun ω : Config d => mask (touch (ball ω 0 i))ᶜ ω e) = fun ω =>
      if ω ∈ {ω : Config d | e ∈ (touch (ball ω 0 i))ᶜ} then ω e else 0 := by
    funext ω; simp [mask]
  rw [h2]
  exact Measurable.ite h (measurable_pi_apply e) measurable_const

lemma ms_vq (R i : ℕ) (u v : Site d) : MeasurableSet {ω : Config d | vq R ω i u v} :=
  ((ms_ball 0 u i).inter ((ms_ball 0 v i).compl.inter (ms_nbr u v))).inter
    (measurable_mask_ball i (ms_far v _))

lemma measurable_sep (m : ℕ) (u v : Site d) : Measurable fun ω : Config d => sep m ω u v :=
  Finset.measurable_fun_sum _ fun i _ => measurable_I (ms_vq (2 * m) i u v)

lemma measurable_seps (m : ℕ) : Measurable fun ω : Config d => seps m ω :=
  Measurable.tsum fun u => Measurable.tsum fun v => measurable_sep m u v

/-- Decoupling of the arm from the ball. -/
lemma vq_le {K : Site d → ℝ≥0} (hK : Sym K) (hM : tot K ≠ ⊤) {R i : ℕ} (u v : Site d) {g : ℝ≥0∞}
    (hg : ∀ T : Set (Bond d), tlaw K {ω | far (mask T ω) v (R - i - 2)} ≤ g) :
    tlaw K {ω | vq R ω i u v} ≤
      tlaw K {ω | u ∈ ball ω 0 i ∧ v ∉ ball ω 0 i ∧ v ∈ neighbours ω u} * g := by
  classical
  let f : Finset (Site d) → Config d → Prop := fun A ω =>
    ball ω 0 i = (A : Set (Site d)) ∧ u ∈ A ∧ v ∉ A ∧ v ∈ neighbours ω u
  let h : Finset (Site d) → Config d → Prop := fun A ω =>
    far (mask (touch (A : Set (Site d)))ᶜ ω) v (R - i - 2)
  have msf : ∀ A, MeasurableSet {ω | f A ω} := fun A =>
    (ms_set_eq (fun y => ms_ball 0 y i) _).inter
      ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter (ms_nbr u v)))
  have msh : ∀ A, MeasurableSet {ω | h A ω} := fun A => measurable_mask _ (ms_far v _)
  calc _ ≤ ∑' A, tlaw K {ω | f A ω ∧ h A ω} := by
        refine le_trans (measure_mono_ae ?_) (measure_iUnion_le _)
        filter_upwards [ae_finiteDegrees hK hM] with ω hω h1
        have hf := ball_finite hω 0 i
        obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h1
        refine Set.mem_iUnion.2 ⟨hf.toFinset, ⟨by simp, by simpa using h1, by simpa using h2, h3⟩, ?_⟩
        simpa [h] using h4
    _ ≤ ∑' A, tlaw K {ω | f A ω} * g := by
        refine ENNReal.tsum_le_tsum fun A => ?_
        have msfh : MeasurableSet {ω | f A ω ∧ h A ω} := (msf A).inter (msh A)
        rw [← lintegral_I _ msfh]
        simp_rw [I_and (f _ _)]
        rw [lintegral_mul_indep (touch (A : Set (Site d))) _ (measurable_I (msf A))
          (measurable_I (msh A)) (fun ω => I_congr ?_)
          (fun ω => by simp only [h]; rw [mask_mask, Set.inter_self]), lintegral_I _ (msf A),
          lintegral_I _ (msh A)]
        · exact mul_le_mul' le_rfl (hg _)
        · refine and_congr ball_eq_iff_mask (and_congr_right fun hu => ?_)
          rw [nbr_mask_touch (by simpa using hu)]
    _ = (∑' A, tlaw K {ω | f A ω}) * g := ENNReal.tsum_mul_right
    _ ≤ _ := by
        refine mul_le_mul' ?_ le_rfl
        rw [← measure_iUnion]
        · refine measure_mono fun ω hω => ?_
          obtain ⟨A, h1, h2, h3, h4⟩ := Set.mem_iUnion.1 hω
          refine ⟨?_, ?_, h4⟩
          · rw [h1]; simpa using h2
          · rw [h1]; simpa using h3
        · intro A B hAB
          refine Set.disjoint_left.2 fun ω h2 h3 => hAB ?_
          exact Finset.coe_injective (h2.1.symm.trans h3.1)
        · exact msf

lemma mean_seps {K : Site d → ℝ≥0} (hK : Sym K) (hM : tot K ≠ ⊤) {m : ℕ} {g : ℝ≥0∞}
    (hg : ∀ i < m, ∀ (T : Set (Bond d)) v, tlaw K {ω | far (mask T ω) v (2 * m - i - 2)} ≤ g) :
    ∫⁻ ω, seps m ω ∂tlaw K ≤ (∫⁻ ω, vv ω m ∂tlaw K) * g := by
  classical
  have msb : ∀ i u v, MeasurableSet
      {ω : Config d | u ∈ ball ω 0 i ∧ v ∉ ball ω 0 i ∧ v ∈ neighbours ω u} := fun i u v =>
    (ms_ball 0 u i).inter ((ms_ball 0 v i).compl.inter (ms_nbr u v))
  unfold seps
  rw [lintegral_vv, lintegral_tsum fun u =>
    (Measurable.tsum fun v => measurable_sep m u v).aemeasurable, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun u => ?_
  rw [lintegral_tsum fun v => (measurable_sep m u v).aemeasurable, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun v => ?_
  unfold sep
  rw [lintegral_finsetSum _ fun i _ => measurable_I (ms_vq (2 * m) i u v)]
  calc _ ≤ ∑ i ∈ Finset.range m,
        tlaw K {ω | u ∈ ball ω 0 i ∧ v ∉ ball ω 0 i ∧ v ∈ neighbours ω u} * g := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [lintegral_I _ (ms_vq (2 * m) i u v)]
        exact vq_le hK hM u v fun T => hg i (Finset.mem_range.1 hi) T v
    _ = (∑ i ∈ Finset.range m,
        tlaw K {ω | u ∈ ball ω 0 i ∧ v ∉ ball ω 0 i ∧ v ∈ neighbours ω u}) * g := by
        rw [Finset.sum_mul]
    _ ≤ _ := by
        refine mul_le_mul' ?_ le_rfl
        rw [← measure_biUnion_finset _ fun i _ => msb i u v]
        · refine measure_mono fun ω hω => ?_
          obtain ⟨i, hi, h1, h2, h3⟩ := Set.mem_iUnion₂.1 hω
          exact ⟨ball_le ω 0 (Finset.mem_range.1 hi).le h1, h3⟩
        · intro i _ j _ hij
          refine Set.disjoint_left.2 fun ω h1 h2 => ?_
          rcases lt_or_gt_of_ne hij with h | h
          · exact h2.2.1 (ball_le ω 0 h (ball_step h1.1 h1.2.2))
          · exact h1.2.1 (ball_le ω 0 h (ball_step h2.1 h2.2.2))

lemma nbr_mask_compl {A : Set (Site d)} {ω : Config d} {y z : Site d} :
    z ∈ neighbours (mask (touch A)ᶜ ω) y ↔ z ∈ neighbours ω y ∧ y ∉ A ∧ z ∉ A := by
  rw [mem_nbr_mask, mem_nbr]
  simp only [Set.mem_compl_iff, bd_mem_touch, not_or]
  exact ⟨fun ⟨h, h1, h2⟩ => ⟨⟨h, h2⟩, h1⟩, fun ⟨⟨h, h2⟩, h1⟩ => ⟨h, h1, h2⟩⟩

lemma vq_congr {R r i : ℕ} (hi : i + 2 ≤ R) (hr : R ≤ r + 1) {ω η : Config d}
    (h : ∀ x ∈ ball ω 0 r, neighbours ω x = neighbours η x) (u v : Site d) :
    vq R ω i u v ↔ vq R η i u v := by
  have h1 := ball_congr h
  have e : ball η 0 i = ball ω 0 i := h1 i (by omega)
  have hb : (u ∈ ball ω 0 i ∧ v ∉ ball ω 0 i ∧ v ∈ neighbours ω u) ↔
      (u ∈ ball η 0 i ∧ v ∉ ball η 0 i ∧ v ∈ neighbours η u) := by
    rw [e]
    refine and_congr_right fun hu => ?_
    rw [h u (ball_le ω 0 (by omega) hu)]
  rw [vq, vq, ← hb, e]
  refine and_congr_right fun ⟨hu, hv, huv⟩ => ?_
  have hv1 : v ∈ ball ω 0 (i + 1) := ball_step hu huv
  have h2 := ball_congr (ω := mask (touch (ball ω 0 i))ᶜ ω) (η := mask (touch (ball ω 0 i))ᶜ η)
    (x := v) (n := R - i - 2) (fun y hy => by
      have hy' : y ∈ ball ω 0 r :=
        ball_le ω 0 (by omega) (ball_trans hv1 (ball_mono (mask_le _ _) _ _ hy))
      ext z
      rw [nbr_mask_compl, nbr_mask_compl, h y hy'])
  rw [far_iff, far_iff, h2 _ le_rfl, h2 _ (Nat.le_succ _)]

lemma observable_seps {m r : ℕ} (hr : 2 * m ≤ r + 1) (l : ℝ≥0∞) :
    Observable r {ω : Config d | l < seps m ω} := by
  refine ⟨measurable_seps m measurableSet_Ioi, fun ω η _ _ h => ?_⟩
  have : seps m ω = seps m η := by
    unfold seps sep
    refine tsum_congr fun u => tsum_congr fun v => Finset.sum_congr rfl fun i hi => I_congr ?_
    exact vq_congr (by have := Finset.mem_range.1 hi; omega) hr h u v
  simp only [Set.mem_ofPred_eq, this]

lemma cauchy_schwarz {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a * f a ∂μ) * ∫⁻ a, g a * g a ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) hf.aemeasurable
    hg.aemeasurable
  have e : ∀ f : α → ℝ≥0∞, ∫⁻ a, f a ^ (2 : ℝ) ∂μ = ∫⁻ a, f a * f a ∂μ := fun f =>
    lintegral_congr fun a => by rw [ENNReal.rpow_two, pow_two]
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / (2 : ℝ))) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ((∫⁻ a, f a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ a, g a ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = _ := by rw [mul_pow, h2, h2, e, e]

section LimitVoltage
variable {J : Site d → ℝ} {P : ℝ → Measure (Config d)} {b : ℝ}

/-- Probabilities under the limit law are controlled by square roots of critical ones. -/
lemma limit_sq (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {T : ℕ} (hT : Tail (scal b J) T) {r : ℕ}
    {E : Set (Config d)} (hE : Observable r E) :
    μ E ^ 2 ≤ (8 * (16 * T ^ 2) ^ 2 * (r + 1) : ℕ) * tlaw (scal b J) E := by
  set K := scal b J
  have hK : Sym K := scal_sym hJ b
  have hM : tot K ≠ ⊤ := tot_scal hJ b
  have h1 := compare_avg hJ hP hb hμ hE (r + 1)
  have mE : MeasurableSet {ω | ω ∈ E} := hE.1
  have h2 := cauchy_schwarz (tlaw K) (f := fun ω => I (ω ∈ E)) (measurable_I mE)
    (measurable_vol_ball (d := d) 0 (r + (r + 1)))
  simp_rw [I_mul_self] at h2
  rw [lintegral_I _ mE] at h2
  have h3 : ∫⁻ ω, vol (ball ω 0 (r + (r + 1))) * vol (ball ω 0 (r + (r + 1))) ∂tlaw K ≤
      (8 * (16 * T ^ 2) ^ 2 * (r + 1) ^ 3 : ℕ) := by
    refine (second_moment K _ _).trans ?_
    have h4 := mb_le hK hM hT (r + (r + 1))
    calc _ ≤ ((r + (r + 1) + 1 : ℕ) : ℝ≥0∞) * (16 * T ^ 2 * (r + (r + 1) + 1) : ℕ) *
          (16 * T ^ 2 * (r + (r + 1) + 1) : ℕ) := by
          gcongr
      _ = _ := by push_cast; ring
  have h4 : ((r + 1 : ℕ) : ℝ≥0∞) ^ 2 * μ E ^ 2 ≤ ((r + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      ((8 * (16 * T ^ 2) ^ 2 * (r + 1) : ℕ) * tlaw K E) := by
    calc _ = (((r + 1 : ℕ) : ℝ≥0∞) * μ E) ^ 2 := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ zero_le h1 2
      _ ≤ _ := h2
      _ ≤ tlaw K E * (8 * (16 * T ^ 2) ^ 2 * (r + 1) ^ 3 : ℕ) := mul_le_mul' le_rfl h3
      _ = _ := by push_cast; ring
  exact (ENNReal.mul_le_mul_iff_right (by simp) (by finiteness)).1 h4

lemma limit_seps (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {T : ℕ} (hT : Tail (scal b J) T) {r m : ℕ}
    (hr : 1 ≤ r) (hm1 : r ≤ 2 * m) (hm2 : 2 * m ≤ r + 1) {L : ℝ} (hL : 1 ≤ L) :
    (μ.real {ω | ENNReal.ofReal (L * m ^ 2 / r) < seps m ω}) ^ 2 ≤
      192 * (1296 * T ^ 2) * (16 * T ^ 2) ^ 3 * (tot (scal b J)).toReal / L := by
  have := hμ.1
  set K := scal b J
  have hK : Sym K := scal_sym hJ b
  have hM : tot K ≠ ⊤ := tot_scal hJ b
  have hm : 1 ≤ m := by omega
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL0 : (0 : ℝ) < L := by linarith
  set l := ENNReal.ofReal (L * m ^ 2 / r) with hl
  set E : Set (Config d) := {ω | l < seps m ω}
  set M := (tot K).toReal with hMd
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have eM : tot K = ENNReal.ofReal M := (ENNReal.ofReal_toReal hM).symm
  have h1 := limit_sq hJ hP hb hμ hT (observable_seps hm2 l)
  have h2 : l * tlaw K E ≤ ∫⁻ ω, seps m ω ∂tlaw K :=
    (mul_le_mul' le_rfl (measure_mono fun ω hω => (show l < seps m ω from hω).le)).trans
      (mul_meas_ge_le_lintegral (measurable_seps m) l)
  have h3 : ∫⁻ ω, seps m ω ∂tlaw K ≤ 2 * tot K * (16 * T ^ 2 * (m + 1) : ℕ) *
      ENNReal.ofReal (1296 * T ^ 2 / m) := by
    refine (mean_seps hK hM (g := ENNReal.ofReal (1296 * T ^ 2 / m)) fun i hi T' v => ?_).trans ?_
    · refine (one_arm hK hM hT T' v _).trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      have : m ≤ 2 * m - i - 2 + 1 := by omega
      exact_mod_cast this
    · gcongr
      exact (mean_vv hK m).trans (mul_le_mul' le_rfl (mb_le hK hM hT m))
  have h4 : l * μ E ^ 2 ≤ ENNReal.ofReal ((8 * (16 * T ^ 2) ^ 2 * (r + 1)) *
      (2 * M * (16 * T ^ 2 * (m + 1)) * (1296 * T ^ 2 / m))) := by
    calc _ ≤ l * ((8 * (16 * T ^ 2) ^ 2 * (r + 1) : ℕ) * tlaw K E) := by gcongr
      _ = (8 * (16 * T ^ 2) ^ 2 * (r + 1) : ℕ) * (l * tlaw K E) := by ring
      _ ≤ (8 * (16 * T ^ 2) ^ 2 * (r + 1) : ℕ) * (2 * tot K * (16 * T ^ 2 * (m + 1) : ℕ) *
          ENNReal.ofReal (1296 * T ^ 2 / m)) := mul_le_mul' le_rfl (h2.trans h3)
      _ = _ := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, eM,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          push_cast
          rfl
  have h5 : (L * m ^ 2 / r) * μ.real E ^ 2 ≤ (8 * (16 * T ^ 2) ^ 2 * (r + 1)) *
      (2 * M * (16 * T ^ 2 * (m + 1)) * (1296 * T ^ 2 / m)) := by
    have e : l * μ E ^ 2 = ENNReal.ofReal ((L * m ^ 2 / r) * μ.real E ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ← hl, ENNReal.ofReal_pow measureReal_nonneg,
        ofReal_measureReal]
    rw [e] at h4
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  have a1 : (r : ℝ) ≤ 2 * m := by exact_mod_cast hm1
  have a2 : (r : ℝ) + 1 ≤ 3 * m := by
    have : r + 1 ≤ 3 * m := by omega
    exact_mod_cast this
  have a3 : (m : ℝ) + 1 ≤ 2 * m := by
    have : m + 1 ≤ 2 * m := by omega
    exact_mod_cast this
  rw [le_div_iff₀ hL0]
  set x := μ.real E ^ 2
  have h6 : L * m ^ 2 / r * x ≤ (8 * (16 * T ^ 2) ^ 2 * (3 * m)) *
      (2 * M * (16 * T ^ 2 * (2 * m)) * (1296 * T ^ 2 / m)) := h5.trans (by gcongr)
  have h7 : (8 * (16 * (T : ℝ) ^ 2) ^ 2 * (3 * m)) *
      (2 * M * (16 * T ^ 2 * (2 * m)) * (1296 * T ^ 2 / m)) =
      96 * (1296 * T ^ 2) * (16 * T ^ 2) ^ 3 * M * m := by field_simp; ring
  rw [h7, div_mul_eq_mul_div, div_le_iff₀ hr0] at h6
  have h8 : 96 * (1296 * (T : ℝ) ^ 2) * (16 * T ^ 2) ^ 3 * M * m * r ≤
      96 * (1296 * T ^ 2) * (16 * T ^ 2) ^ 3 * M * m * (2 * m) := by gcongr
  have h9 : (m : ℝ) ^ 2 * (x * L) ≤
      (m : ℝ) ^ 2 * (192 * (1296 * T ^ 2) * (16 * T ^ 2) ^ 3 * M) := by nlinarith
  exact le_of_mul_le_mul_left h9 (by positivity)

lemma limit_volume_fail (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {T : ℕ} (hT : Tail (scal b J) T) {r : ℕ}
    (hr : 1 ≤ r) {L : ℝ} (hL : 1 ≤ L) :
    μ {ω | FiniteDegrees ω ∧ ((degreeVolume ω r : ℝ) < (r : ℝ) ^ 2 / L ∨
      L * (r : ℝ) ^ 2 < (degreeVolume ω r : ℝ))} ≤ ENNReal.ofReal
        ((4 * (1296 * T ^ 2) + 24 * (16 * T ^ 2) ^ 2 * (tot (scal b J)).toReal) / L) := by
  have := hμ.1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : (0 : ℝ) < L := by linarith
  set M := (tot (scal b J)).toReal with hMd
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have eM : tot (scal b J) = ENNReal.ofReal M := (ENNReal.ofReal_toReal (tot_scal hJ b)).symm
  set l := ENNReal.ofReal (L * (r : ℝ) ^ 2) with hl
  have h1 : μ {ω | l ≤ vv ω r} ≤ ENNReal.ofReal (24 * (16 * T ^ 2) ^ 2 * M / L) := by
    have h2 := (mul_meas_ge_le_lintegral (μ := μ) (measurable_vv r) l).trans
      (limit_vv hJ hP hb hμ hT hr)
    have hl0 : l ≠ 0 := by rw [hl]; simp; positivity
    refine (ENNReal.mul_le_mul_iff_right hl0 ENNReal.ofReal_ne_top).1 (h2.trans (le_of_eq ?_))
    rw [hl, eM, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  calc _ ≤ μ ({ω | vol (ball ω 0 r) < ENNReal.ofReal ((r : ℝ) ^ 2 / L)} ∪ {ω | l ≤ vv ω r}) := by
        refine measure_mono_ae ?_
        filter_upwards [limit_infinite hJ hP hb hμ] with ω hinf hω
        obtain ⟨hfd, h | h⟩ := hω
        · left
          have h2 := (ball_le_vv hinf r).trans (degreeVolume_eq hfd r).ge
          refine lt_of_le_of_lt h2 ?_
          rw [← ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h
        · right
          change l ≤ vv ω r
          rw [← degreeVolume_eq hfd r, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal h.le
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (limit_lower hJ hP hb hμ hT hr hL) h1
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]

lemma limit_volt_fail (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) {T : ℕ} (hT : Tail (scal b J) T) {r : ℕ}
    (hr : 1 ≤ r) {L : ℝ} (hL : 1 ≤ L) :
    μ.real {ω | FiniteDegrees ω ∧ ¬ ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 r → f x = 0) ∧
      energy ω f ≤ L / (r : ℝ)} ≤
      √(192 * (1296 * T ^ 2) * (16 * T ^ 2) ^ 3 * (tot (scal b J)).toReal) / √L := by
  have := hμ.1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = (r + 1) / 2 := ⟨_, rfl⟩
  have hm1 : r ≤ 2 * m := by omega
  have hm2 : 2 * m ≤ r + 1 := by omega
  have hm3 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm3
  have h1 := limit_seps hJ hP hb hμ hT hr hm1 hm2 hL
  rw [← Real.sqrt_div' _ hL0.le]
  refine le_trans (measureReal_mono ?_) ((le_abs_self _).trans (Real.abs_le_sqrt h1))
  rintro ω ⟨-, hω⟩
  by_contra h2
  have h3 : seps m ω ≤ ENNReal.ofReal (L * m ^ 2 / r) := not_lt.1 h2
  refine hω ⟨volt m ω, volt_zero hm3 ω, fun x hx => volt_off fun h => hx (ball_le ω 0 (by omega) h), ?_⟩
  have h4 := (volt_energy hm3 ω).trans (mul_le_mul' le_rfl h3)
  rw [← ENNReal.ofReal_mul (by positivity)] at h4
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h4
  refine h5.trans (le_of_eq ?_)
  field_simp

lemma volume_and_resistance' (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    (ht : SquareRootTail (P b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Config d), BiasLimit P b μ →
      ∀ r : ℕ, 1 ≤ r → ∀ L : ℝ, 1 ≤ L →
        μ.real {ω | FiniteDegrees ω ∧
          ((degreeVolume ω r : ℝ) < (r : ℝ) ^ 2 / L ∨
           L * (r : ℝ) ^ 2 < (degreeVolume ω r : ℝ))} ≤ C / L ∧
        μ.real {ω | FiniteDegrees ω ∧
          ¬ ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 r → f x = 0) ∧
            energy ω f ≤ L / (r : ℝ)} ≤ C / Real.sqrt L := by
  rw [perc_eq hJ hP hb.1.le] at ht
  obtain ⟨T, hT⟩ := tail_of_sqrt ht
  set M := (tot (scal b J)).toReal with hMd
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  obtain ⟨A, hA⟩ : ∃ A, A = 4 * (1296 * (T : ℝ) ^ 2) + 24 * (16 * T ^ 2) ^ 2 * M := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = √(192 * (1296 * T ^ 2) * (16 * T ^ 2) ^ 3 * M) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; exact Real.sqrt_nonneg _
  refine ⟨1 + A + B, by positivity, fun μ hμ r hr L hL => ⟨?_, ?_⟩⟩
  · have hL0 : (0 : ℝ) < L := by linarith
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (limit_volume_fail hJ hP hb hμ hT hr hL)).trans ?_
    rw [← hMd, ← hA]
    exact div_le_div_of_nonneg_right (by linarith) hL0.le
  · refine (limit_volt_fail hJ hP hb hμ hT hr hL).trans ?_
    rw [← hMd, ← hB]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end LimitVoltage

/-! ### Part H: the walk -/

open Classical in
/-- Unit conductances of the open bonds. -/
def cc (ω : Config d) (x y : Site d) : ℝ := if y ∈ neighbours ω x then 1 else 0

/-- Degree as a real number. -/
def dg (ω : Config d) (x : Site d) : ℝ := (neighbours ω x).ncard

lemma cc_symm (ω : Config d) (x y : Site d) : cc ω x y = cc ω y x := by
  by_cases h : y ∈ neighbours ω x
  · simp [cc, h, nbr_symm h]
  · have h2 : x ∉ neighbours ω y := fun h' => h (nbr_symm h')
    simp [cc, h, h2]

lemma cc_nonneg (ω : Config d) (x y : Site d) : 0 ≤ cc ω x y := by
  unfold cc; split_ifs <;> simp

lemma cc_sq (ω : Config d) (x y : Site d) : cc ω x y * cc ω x y = cc ω x y := by
  unfold cc; split_ifs <;> simp

lemma dg_nonneg (ω : Config d) (x : Site d) : 0 ≤ dg ω x := Nat.cast_nonneg _

lemma sum_cc_le {ω : Config d} (h : FiniteDegrees ω) (U : Finset (Site d)) (x : Site d) :
    ∑ y ∈ U, cc ω x y ≤ dg ω x := by
  classical
  have h1 : ∑ y ∈ U, cc ω x y = ((U.filter (· ∈ neighbours ω x)).card : ℝ) := by
    simp only [cc]; rw [Finset.sum_boole]
  rw [h1, dg, ← Set.ncard_coe_finset]
  have h2 : ((U.filter (· ∈ neighbours ω x) : Finset (Site d)) : Set (Site d)) ⊆ neighbours ω x :=
    fun y hy => (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).2
  exact_mod_cast Set.ncard_le_ncard h2 (h x)

lemma sum_cc {ω : Config d} (U : Finset (Site d)) (x : Site d)
    (hU : ∀ y ∈ neighbours ω x, y ∈ U) : ∑ y ∈ U, cc ω x y = dg ω x := by
  classical
  have h1 : ∑ y ∈ U, cc ω x y = ((U.filter (· ∈ neighbours ω x)).card : ℝ) := by
    simp only [cc]; rw [Finset.sum_boole]
  rw [h1, dg, ← Set.ncard_coe_finset]
  congr 2
  ext y
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨hU y h, h⟩⟩

lemma tsum_nbr {ω : Config d} (U : Finset (Site d)) (x : Site d) {g : Site d → ℝ}
    (hg : ∀ y, y ∉ U → g y = 0) :
    ∑' y, (neighbours ω x).indicator g y = ∑ y ∈ U, cc ω x y * g y := by
  classical
  rw [tsum_eq_sum (s := U) fun y hy => by simp [Set.indicator_apply, hg y hy]]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ neighbours ω x <;> simp [cc, h]

lemma dg_step {ω : Config d} (h : FiniteDegrees ω) (U : Finset (Site d)) (x : Site d)
    {g : Site d → ℝ} (hg : ∀ y, y ∉ U → g y = 0) :
    dg ω x * walkStep ω g x = ∑ y ∈ U, cc ω x y * g y := by
  unfold walkStep
  by_cases h0 : (neighbours ω x).ncard = 0
  · have h1 : neighbours ω x = ∅ := (Set.ncard_eq_zero (h x)).1 h0
    simp [dg, cc, h1]
  · rw [ite_eq_right h0, tsum_nbr U x hg, dg]
    have : ((neighbours ω x).ncard : ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp

lemma jump_supp (ω : Config d) (n : ℕ) {x : Site d} (hx : x ∉ ball ω 0 n) :
    jumpReturn ω n x = 0 := by
  induction n generalizing x with
  | zero =>
    have : x ≠ 0 := fun h => hx h
    simp [jumpReturn, this]
  | succ n ih =>
    have h1 : ∀ y, (neighbours ω x).indicator (jumpReturn ω n) y = 0 := by
      intro y
      by_cases h : y ∈ neighbours ω x
      · rw [Set.indicator_of_mem h]
        exact ih fun h' => hx (ball_step h' (nbr_symm h))
      · exact Set.indicator_of_notMem h _
    simp only [jumpReturn, walkStep, h1, tsum_zero, zero_div]
    rw [ih fun h' => hx (Or.inl h')]
    simp

lemma walkStep_mem {ω : Config d} (h : FiniteDegrees ω) {g : Site d → ℝ}
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (x : Site d) : 0 ≤ walkStep ω g x ∧ walkStep ω g x ≤ 1 := by
  classical
  unfold walkStep
  by_cases h0 : (neighbours ω x).ncard = 0
  · rw [ite_eq_left h0]; exact hg x
  · rw [ite_eq_right h0]
    have h1 : (0 : ℝ) < (neighbours ω x).ncard := by exact_mod_cast Nat.pos_of_ne_zero h0
    have h2 : ∑' y, (neighbours ω x).indicator g y = ∑ y ∈ (h x).toFinset, g y := by
      rw [tsum_eq_sum (s := (h x).toFinset) fun y hy => Set.indicator_of_notMem (by simpa using hy) _]
      exact Finset.sum_congr rfl fun y hy => Set.indicator_of_mem (by simpa using hy) _
    rw [h2]
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun y _ => (hg y).1) h1.le
    · rw [div_le_one h1, Set.ncard_eq_toFinset_card _ (h x)]
      calc _ ≤ ∑ _y ∈ (h x).toFinset, (1 : ℝ) := Finset.sum_le_sum fun y _ => (hg y).2
        _ = _ := by simp

lemma jump_mem {ω : Config d} (h : FiniteDegrees ω) (n : ℕ) (x : Site d) :
    0 ≤ jumpReturn ω n x ∧ jumpReturn ω n x ≤ 1 := by
  induction n generalizing x with
  | zero => simp only [jumpReturn]; split_ifs <;> simp
  | succ n ih => exact walkStep_mem h ih x

/-- Symmetric heat kernel. -/
def pk (ω : Config d) (n : ℕ) (x : Site d) : ℝ := jumpReturn ω n x / dg ω 0

lemma pk_nonneg {ω : Config d} (h : FiniteDegrees ω) (n : ℕ) (x : Site d) : 0 ≤ pk ω n x :=
  div_nonneg (jump_mem h n x).1 (dg_nonneg _ _)

lemma pk_supp (ω : Config d) {n : ℕ} {x : Site d} (hx : x ∉ ball ω 0 n) : pk ω n x = 0 := by
  rw [pk, jump_supp ω n hx, zero_div]

lemma pk_step {ω : Config d} (h : FiniteDegrees ω) (U : Finset (Site d)) (n : ℕ)
    (hU : ∀ y ∈ ball ω 0 n, y ∈ U) (x : Site d) :
    dg ω x * pk ω (n + 1) x = ∑ y ∈ U, cc ω x y * pk ω n y := by
  have h1 := dg_step h U x (g := jumpReturn ω n) fun y hy => jump_supp ω n fun h' => hy (hU y h')
  simp only [pk]
  rw [← mul_div_assoc, show jumpReturn ω (n + 1) x = walkStep ω (jumpReturn ω n) x from rfl, h1,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by rw [mul_div_assoc]

/-- Inner product weighted by degrees. -/
def ip (ω : Config d) (U : Finset (Site d)) (f g : Site d → ℝ) : ℝ := ∑ x ∈ U, dg ω x * f x * g x

/-- Polarized energy. -/
def En (ω : Config d) (U : Finset (Site d)) (f g : Site d → ℝ) : ℝ :=
  (∑ x ∈ U, ∑ y ∈ U, cc ω x y * ((f x - f y) * (g x - g y))) / 2

lemma pk_shift {ω : Config d} (h : FiniteDegrees ω) (U : Finset (Site d)) {i j : ℕ}
    (hi : ∀ y ∈ ball ω 0 i, y ∈ U) (hj : ∀ y ∈ ball ω 0 j, y ∈ U) :
    ip ω U (pk ω (i + 1)) (pk ω j) = ip ω U (pk ω i) (pk ω (j + 1)) := by
  have h1 : ip ω U (pk ω (i + 1)) (pk ω j) =
      ∑ x ∈ U, ∑ y ∈ U, cc ω x y * pk ω i y * pk ω j x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pk_step h U i hi x, Finset.sum_mul]
  have h2 : ip ω U (pk ω i) (pk ω (j + 1)) =
      ∑ x ∈ U, ∑ y ∈ U, cc ω x y * pk ω j y * pk ω i x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_right_comm, pk_step h U j hj x, Finset.sum_mul]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [cc_symm]; ring

lemma ip_zero {ω : Config d} (h0 : 0 < dg ω 0) {U : Finset (Site d)} (hU : 0 ∈ U) (g : Site d → ℝ) :
    ip ω U (pk ω 0) g = g 0 := by
  rw [ip, Finset.sum_eq_single_of_mem 0 hU fun x _ hx => by simp [pk, jumpReturn, hx]]
  simp only [pk, jumpReturn, ite_true]
  field_simp

lemma ip_comm (ω : Config d) (U : Finset (Site d)) (f g : Site d → ℝ) : ip ω U f g = ip ω U g f :=
  Finset.sum_congr rfl fun x _ => by ring

lemma ip_pk {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (U : Finset (Site d)) (i j : ℕ)
    (hU : ∀ y ∈ ball ω 0 (i + j), y ∈ U) : ip ω U (pk ω i) (pk ω j) = pk ω (i + j) 0 := by
  induction i generalizing j with
  | zero => rw [zero_add]; exact ip_zero h0 (hU 0 (self_mem_ball _ _ _)) _
  | succ i ih =>
    rw [pk_shift h U (fun y hy => hU y (ball_le ω 0 (by omega) hy))
      (fun y hy => hU y (ball_le ω 0 (by omega) hy)), ih (j + 1) (by
        intro y hy; exact hU y (ball_le ω 0 (by omega) hy))]
    congr 1; omega

lemma exists_box {ω : Config d} (h : FiniteDegrees ω) (n : ℕ) :
    ∃ U : Finset (Site d), ∀ y, y ∈ U ↔ y ∈ ball ω 0 n :=
  ⟨(ball_finite h 0 n).toFinset, fun y => by simp⟩

lemma pk_even {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (n : ℕ) :
    pk ω (2 * (n + 1)) 0 ≤ pk ω (2 * n) 0 := by
  obtain ⟨U, hU⟩ := exists_box h (2 * (n + 1))
  have hsub : ∀ m ≤ 2 * (n + 1), ∀ y ∈ ball ω 0 m, y ∈ U := fun m hm y hy =>
    (hU y).2 (ball_le ω 0 hm hy)
  have e1 : ip ω U (pk ω (n + 1)) (pk ω (n + 1)) = pk ω (2 * (n + 1)) 0 := by
    rw [ip_pk h h0 U _ _ (hsub _ (by omega))]; congr 1; omega
  have e2 : ip ω U (pk ω n) (pk ω n) = pk ω (2 * n) 0 := by
    rw [ip_pk h h0 U _ _ (hsub _ (by omega))]; congr 1; omega
  rw [← e1, ← e2]
  have h1 : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (pk ω (n + 1) x - pk ω n y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (cc_nonneg _ _ _) (sq_nonneg _)
  have h2 : ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (pk ω (n + 1) x - pk ω n y) ^ 2 =
      ∑ x ∈ U, (∑ y ∈ U, cc ω x y) * pk ω (n + 1) x ^ 2 +
      ∑ y ∈ U, (∑ x ∈ U, cc ω y x) * pk ω n y ^ 2 - 2 * ip ω U (pk ω (n + 1)) (pk ω (n + 1)) := by
    have e3 : ip ω U (pk ω (n + 1)) (pk ω (n + 1)) =
        ∑ x ∈ U, ∑ y ∈ U, cc ω x y * pk ω n y * pk ω (n + 1) x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [pk_step h U n (hsub _ (by omega)) x, Finset.sum_mul]
    have e4 : ∑ y ∈ U, (∑ x ∈ U, cc ω y x) * pk ω n y ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, cc ω x y * pk ω n y ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [cc_symm]
    rw [e3, e4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h3 : ∀ g : Site d → ℝ, ∑ x ∈ U, (∑ y ∈ U, cc ω x y) * g x ^ 2 ≤ ip ω U g g := by
    intro g
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right (sum_cc_le h U x) (sq_nonneg _)
  have h4 := h3 (pk ω (n + 1))
  have h5 := h3 (pk ω n)
  linarith

lemma pk_odd {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (n : ℕ) :
    pk ω (2 * n + 1) 0 ≤ pk ω (2 * n) 0 := by
  obtain ⟨U, hU⟩ := exists_box h (2 * (n + 1))
  have hsub : ∀ m ≤ 2 * (n + 1), ∀ y ∈ ball ω 0 m, y ∈ U := fun m hm y hy =>
    (hU y).2 (ball_le ω 0 hm hy)
  have e1 : ip ω U (pk ω (n + 1)) (pk ω (n + 1)) = pk ω (2 * (n + 1)) 0 := by
    rw [ip_pk h h0 U _ _ (hsub _ (by omega))]; congr 1; omega
  have e2 : ip ω U (pk ω n) (pk ω n) = pk ω (2 * n) 0 := by
    rw [ip_pk h h0 U _ _ (hsub _ (by omega))]; congr 1; omega
  have e3 : ip ω U (pk ω n) (pk ω (n + 1)) = pk ω (2 * n + 1) 0 := by
    rw [ip_pk h h0 U _ _ (hsub _ (by omega))]; congr 1; omega
  have h1 : 0 ≤ ∑ x ∈ U, dg ω x * (pk ω n x - pk ω (n + 1) x) ^ 2 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (dg_nonneg _ _) (sq_nonneg _)
  have h2 : ∑ x ∈ U, dg ω x * (pk ω n x - pk ω (n + 1) x) ^ 2 = ip ω U (pk ω n) (pk ω n) +
      ip ω U (pk ω (n + 1)) (pk ω (n + 1)) - 2 * ip ω U (pk ω n) (pk ω (n + 1)) := by
    simp only [ip]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h3 := pk_even h h0 n
  linarith

/-- Green function up to time `n`. -/
def gr (ω : Config d) (n : ℕ) (x : Site d) : ℝ := ∑ j ∈ Finset.range n, pk ω j x

lemma gr_nonneg {ω : Config d} (h : FiniteDegrees ω) (n : ℕ) (x : Site d) : 0 ≤ gr ω n x :=
  Finset.sum_nonneg fun j _ => pk_nonneg h j x

lemma En_eq {ω : Config d} {U : Finset (Site d)} {f : Site d → ℝ} (g : Site d → ℝ)
    (hf : ∀ x, f x ≠ 0 → ∀ y ∈ neighbours ω x, y ∈ U) :
    En ω U f g = ip ω U f g - ∑ x ∈ U, f x * ∑ y ∈ U, cc ω x y * g y := by
  have e1 : ip ω U f g = ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f x * g x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : f x = 0
    · simp [h]
    · rw [← Finset.sum_mul, sum_cc U x (hf x h)]; ring
  have e2 : ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f y * g y) = ip ω U f g := by
    rw [e1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [cc_symm]
  have e3 : ∑ x ∈ U, f x * ∑ y ∈ U, cc ω x y * g y = ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f x * g y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
  have e4 : ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f y * g x) =
      ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f x * g y) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [cc_symm]
  have e5 : ∑ x ∈ U, ∑ y ∈ U, cc ω x y * ((f x - f y) * (g x - g y)) =
      ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f x * g x) + ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f y * g y) -
      ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f x * g y) - ∑ x ∈ U, ∑ y ∈ U, cc ω x y * (f y * g x) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [En, e5, e2, e4, ← e1, e3]; ring

lemma En_gr {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {U : Finset (Site d)}
    {f : Site d → ℝ} (n : ℕ) (hf : ∀ x, f x ≠ 0 → ∀ y ∈ neighbours ω x, y ∈ U)
    (hU : ∀ y ∈ ball ω 0 n, y ∈ U) : En ω U f (gr ω n) = f 0 - ip ω U f (pk ω n) := by
  rw [En_eq _ hf]
  have e1 : ip ω U f (gr ω n) = ∑ j ∈ Finset.range n, ip ω U f (pk ω j) := by
    simp only [ip, gr]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  have e2 : ∑ x ∈ U, f x * ∑ y ∈ U, cc ω x y * gr ω n y =
      ∑ j ∈ Finset.range n, ip ω U f (pk ω (j + 1)) := by
    simp only [ip, gr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∑ y ∈ U, cc ω x y * ∑ j ∈ Finset.range n, pk ω j y =
        ∑ j ∈ Finset.range n, dg ω x * pk ω (j + 1) x := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact (pk_step h U j (fun y hy => hU y (ball_le ω 0 (Finset.mem_range.1 hj).le hy)) x).symm
    rw [this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun j => ip ω U f (pk ω j)) n, ip_comm ω U f (pk ω 0),
    ip_zero h0 (hU 0 (self_mem_ball _ _ _))]

lemma mass {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (n : ℕ) {U : Finset (Site d)}
    (hU : ∀ y ∈ ball ω 0 n, y ∈ U) : ∑ x ∈ U, dg ω x * pk ω n x = 1 := by
  induction n with
  | zero =>
    have := ip_zero h0 (hU 0 (self_mem_ball _ _ _)) (fun _ => 1)
    simpa [ip] using this
  | succ n ih =>
    have hU' : ∀ y ∈ ball ω 0 n, y ∈ U := fun y hy => hU y (ball_le ω 0 (Nat.le_succ n) hy)
    rw [← ih hU']
    simp_rw [pk_step h U n hU']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ ball ω 0 n
    · rw [← sum_cc U y fun z hz => hU z (ball_step hy hz), Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by rw [cc_symm]
    · simp [pk_supp ω hy]

lemma En_nonneg (ω : Config d) (U : Finset (Site d)) (f : Site d → ℝ) : 0 ≤ En ω U f f :=
  div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    mul_nonneg (cc_nonneg _ _ _) (mul_self_nonneg _)) (by norm_num)

lemma En_cs (ω : Config d) (U : Finset (Site d)) (f g : Site d → ℝ) :
    En ω U f g ^ 2 ≤ En ω U f f * En ω U g g := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (U ×ˢ U)
    (r := fun p => cc ω p.1 p.2 * ((f p.1 - f p.2) * (g p.1 - g p.2)))
    (f := fun p => cc ω p.1 p.2 * ((f p.1 - f p.2) * (f p.1 - f p.2)))
    (g := fun p => cc ω p.1 p.2 * ((g p.1 - g p.2) * (g p.1 - g p.2)))
    (fun p _ => mul_nonneg (cc_nonneg _ _ _) (mul_self_nonneg _))
    (fun p _ => mul_nonneg (cc_nonneg _ _ _) (mul_self_nonneg _)) (fun p _ => le_of_eq (by ring))
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
  simp only [En]
  linarith

lemma ip_cs (ω : Config d) (U : Finset (Site d)) (f g : Site d → ℝ) :
    ip ω U f g ^ 2 ≤ ip ω U f f * ip ω U g g :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul U
    (fun x _ => by rw [mul_assoc]; exact mul_nonneg (dg_nonneg _ _) (mul_self_nonneg _))
    (fun x _ => by rw [mul_assoc]; exact mul_nonneg (dg_nonneg _ _) (mul_self_nonneg _))
    (fun p _ => le_of_eq (by ring))

/-- Differences along shortest paths. -/
lemma path_bound {ω : Config d} {U : Finset (Site d)} (g : Site d → ℝ) (k : ℕ)
    (hU : ∀ y ∈ ball ω 0 k, y ∈ U) {x : Site d} (hx : x ∈ ball ω 0 k) :
    (g x - g 0) ^ 2 ≤ k * En ω U g g := by
  classical
  let G : ℕ → Site d × Site d → ℝ := fun k p => if p.1 ∈ ball ω 0 k ∧ p.2 ∈ ball ω 0 k then
    cc ω p.1 p.2 * ((g p.1 - g p.2) * (g p.1 - g p.2)) else 0
  have hG : ∀ p : Site d × Site d, 0 ≤ cc ω p.1 p.2 * ((g p.1 - g p.2) * (g p.1 - g p.2)) := fun p =>
    mul_nonneg (cc_nonneg _ _ _) (mul_self_nonneg _)
  have hG0 : ∀ k p, 0 ≤ G k p := fun k p => by
    simp only [G]; split_ifs
    · exact hG p
    · exact le_rfl
  have key : ∀ n, (∀ y ∈ ball ω 0 n, y ∈ U) → ∀ x ∈ ball ω 0 n,
      (g x - g 0) ^ 2 ≤ n * ((∑ p ∈ U ×ˢ U, G n p) / 2) := by
    intro n
    induction n with
    | zero => intro _ x hx; rw [show x = 0 from hx]; simp
    | succ n ih =>
      intro hU x hx
      have hU' : ∀ y ∈ ball ω 0 n, y ∈ U := fun y hy => hU y (Or.inl hy)
      have mono : ∀ p, G n p ≤ G (n + 1) p := by
        intro p
        simp only [G]
        by_cases h : p.1 ∈ ball ω 0 n ∧ p.2 ∈ ball ω 0 n
        · rw [ite_eq_left h, ite_eq_left ⟨Or.inl h.1, Or.inl h.2⟩]
        · rw [ite_eq_right h]; exact hG0 (n + 1) p
      have hS : 0 ≤ ∑ p ∈ U ×ˢ U, G n p := Finset.sum_nonneg fun p _ => hG0 n p
      by_cases hxn : x ∈ ball ω 0 n
      · refine (ih hU' x hxn).trans ?_
        have h1 : ∑ p ∈ U ×ˢ U, G n p ≤ ∑ p ∈ U ×ˢ U, G (n + 1) p :=
          Finset.sum_le_sum fun p _ => mono p
        push_cast
        gcongr
        linarith
      · obtain ⟨z, hz, hzx⟩ := hx.resolve_left hxn
        have hx' : x ∈ ball ω 0 (n + 1) := ball_step hz hzx
        have hne : z ≠ x := fun h => hxn (h ▸ hz)
        have e1 : cc ω z x = 1 := by simp [cc, hzx]
        have e2 : cc ω x z = 1 := by rw [cc_symm, e1]
        have a1 : G (n + 1) (z, x) - G n (z, x) = (g x - g z) ^ 2 := by
          simp only [G]
          rw [ite_eq_left ⟨Or.inl hz, hx'⟩, ite_eq_right fun h => hxn h.2, e1]; ring
        have a2 : G (n + 1) (x, z) - G n (x, z) = (g x - g z) ^ 2 := by
          simp only [G]
          rw [ite_eq_left ⟨hx', Or.inl hz⟩, ite_eq_right fun h => hxn h.1, e2]; ring
        have h1 : ∑ p ∈ ({(z, x), (x, z)} : Finset (Site d × Site d)), (G (n + 1) p - G n p) ≤
            ∑ p ∈ U ×ˢ U, (G (n + 1) p - G n p) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => sub_nonneg.2 (mono p)
          intro p hp
          rcases Finset.mem_insert.1 hp with rfl | hp
          · exact Finset.mem_product.2 ⟨hU _ (Or.inl hz), hU _ hx'⟩
          · rw [Finset.mem_singleton.1 hp]
            exact Finset.mem_product.2 ⟨hU _ hx', hU _ (Or.inl hz)⟩
        rw [Finset.sum_pair (by simp [hne]), a1, a2, Finset.sum_sub_distrib] at h1
        have h2 := ih hU' z hz
        set A := ∑ p ∈ U ×ˢ U, G n p
        set B := ∑ p ∈ U ×ˢ U, G (n + 1) p
        set a := g z - g 0
        set b := g x - g z
        have e3 : g x - g 0 = a + b := by simp only [a, b]; ring
        rw [e3]
        push_cast
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h3 : (a + b) ^ 2 ≤ (n + 1) * (A / 2 + b ^ 2) := by
          rcases hn.eq_or_lt with h4 | h4
          · rw [← h4] at h2 ⊢
            have : a = 0 := by nlinarith
            rw [this]; nlinarith
          · have h5 : (n : ℝ) * (a + b) ^ 2 ≤ n * ((n + 1) * (A / 2 + b ^ 2)) := by
              nlinarith [sq_nonneg (a - n * b)]
            exact le_of_mul_le_mul_left h5 h4
        refine h3.trans ?_
        gcongr
        linarith
  refine (key k hU x hx).trans ?_
  gcongr
  rw [En, ← Finset.sum_product' U U fun x y => cc ω x y * ((g x - g y) * (g x - g y))]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
  simp only [G]; split_ifs
  · exact le_rfl
  · exact hG p

lemma gr_energy {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (n : ℕ) {U : Finset (Site d)}
    (hU : ∀ y ∈ ball ω 0 (n + 1), y ∈ U) : En ω U (gr ω n) (gr ω n) ≤ gr ω n 0 := by
  rw [En_gr h h0 n (fun x hx y hy => ?_) fun y hy => hU y (Or.inl hy)]
  · have : 0 ≤ ip ω U (gr ω n) (pk ω n) := Finset.sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (dg_nonneg _ _) (gr_nonneg h _ _)) (pk_nonneg h _ _)
    linarith
  · refine hU y (ball_step ?_ hy)
    by_contra hx'
    refine hx (Finset.sum_eq_zero fun j hj => pk_supp ω fun h' => hx' ?_)
    exact ball_le ω 0 (Finset.mem_range.1 hj).le h'

lemma degreeVolume_sum {ω : Config d} (h : FiniteDegrees ω) (r : ℕ) {B : Finset (Site d)}
    (hB : ∀ y, y ∈ B ↔ y ∈ ball ω 0 r) : (degreeVolume ω r : ℝ) = ∑ x ∈ B, dg ω x := by
  classical
  have e : {z : Site d × Site d | z.1 ∈ ball ω 0 r ∧ z.2 ∈ neighbours ω z.1} =
      ((B.sigma fun x => (h x).toFinset).image fun p => (p.1, p.2) : Finset (Site d × Site d)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      hB, Set.Finite.mem_toFinset]
    constructor
    · intro h; exact ⟨⟨x, y⟩, h, rfl⟩
    · rintro ⟨⟨x', y'⟩, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      exact h1
  rw [degreeVolume, e, Set.ncard_coe_finset, Finset.card_image_of_injective, Finset.card_sigma]
  · push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [dg, Set.ncard_eq_toFinset_card _ (h x)]
  · rintro ⟨x, y⟩ ⟨x', y'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

/-- Upper bound for the Green function from volume. -/
lemma gr_upper {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (n r : ℕ) :
    gr ω n 0 ≤ 4 * r ∨ degreeVolume ω r * gr ω n 0 ≤ 2 * n := by
  rcases le_total (gr ω n 0) (4 * r) with h1 | h1
  · exact Or.inl h1
  right
  obtain ⟨U, hU⟩ := exists_box h (max (n + 1) r)
  obtain ⟨B, hB⟩ := exists_box h r
  have hBU : B ⊆ U := fun y hy => (hU y).2 (ball_le ω 0 (le_max_right _ _) ((hB y).1 hy))
  have hE := gr_energy h h0 n fun y hy => (hU y).2 (ball_le ω 0 (le_max_left _ _) hy)
  set S := gr ω n 0 with hS
  have hS0 : 0 ≤ S := gr_nonneg h n 0
  have low : ∀ x ∈ B, S / 2 ≤ gr ω n x := by
    intro x hx
    have h2 := path_bound (U := U) (gr ω n) r
      (fun y hy => (hU y).2 (ball_le ω 0 (le_max_right _ _) hy)) ((hB x).1 hx)
    rw [← hS] at h2
    have h3 : (gr ω n x - S) ^ 2 ≤ (S / 2) ^ 2 := by
      refine h2.trans ?_
      have : (r : ℝ) * En ω U (gr ω n) (gr ω n) ≤ r * S := by gcongr
      nlinarith
    have h4 := abs_le_of_sq_le_sq' h3 (by linarith)
    linarith [h4.1]
  have m : ∑ x ∈ U, dg ω x * gr ω n x = n := by
    simp only [gr, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j hj => mass h h0 j fun y hy =>
      (hU y).2 (ball_le ω 0 ((Finset.mem_range.1 hj).le.trans
        ((Nat.le_succ n).trans (le_max_left _ _))) hy)]
    simp
  rw [degreeVolume_sum h r hB]
  have h5 : ∑ x ∈ B, dg ω x * (S / 2) ≤ ∑ x ∈ U, dg ω x * gr ω n x :=
    (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (low x hx) (dg_nonneg _ _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hBU fun x _ _ =>
        mul_nonneg (dg_nonneg _ _) (gr_nonneg h _ _))
  rw [m, ← Finset.sum_mul] at h5
  linarith

lemma two_step {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n) {Q : ℝ} (n : ℕ)
    (h : ∀ i, 2 * i < n → Q ≤ q (2 * i)) : n * Q ≤ 2 * ∑ j ∈ Finset.range n, q j := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have := h 0 (by norm_num)
    have h0 := hq 0
    simp at this ⊢; linarith
  | more n ih _ =>
    have h1 := ih fun i hi => h i (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h2 : Q ≤ q n + q (n + 1) := by
      rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
      · have := h i (by omega); have := hq (2 * i + 1); linarith
      · have := h (i + 1) (by omega)
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring] at this
        have := hq (2 * i + 1); linarith
    push_cast
    linarith

lemma pk_anti {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {m n : ℕ} (hmn : m ≤ n) :
    pk ω (2 * n) 0 ≤ pk ω (2 * m) 0 :=
  antitone_nat_of_succ_le (f := fun n => pk ω (2 * n) 0) (fun n => pk_even h h0 n) hmn

lemma pk_le_gr {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (n : ℕ) :
    n * pk ω (2 * n) 0 ≤ 2 * gr ω n 0 :=
  two_step (fun n => pk_nonneg h n 0) n fun i hi => pk_anti h h0 (by omega)

/-- Clipping to the unit interval. -/
def clip (a : ℝ) : ℝ := max 0 (min 1 a)

lemma clip_diff (a b : ℝ) : (clip a - clip b) * (clip a - clip b) ≤ (a - b) * (a - b) := by
  unfold clip
  rcases le_total 1 a with h1 | h1 <;> rcases le_total 1 b with h2 | h2 <;>
  rcases le_total 0 a with h3 | h3 <;> rcases le_total 0 b with h4 | h4 <;>
  simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3, h4, zero_le_one] <;>
  nlinarith

lemma energy_eq {ω : Config d} {U : Finset (Site d)} {r : ℕ} {f : Site d → ℝ}
    (hf : ∀ x, x ∉ ball ω 0 r → f x = 0) (hU : ∀ y ∈ ball ω 0 (r + 1), y ∈ U) :
    energy ω f = En ω U f f := by
  classical
  have h1 : ∀ x y, (neighbours ω x).indicator (fun z => (f x - f z) ^ 2) y =
      cc ω x y * ((f x - f y) * (f x - f y)) := by
    intro x y
    by_cases h : y ∈ neighbours ω x <;> simp [cc, h, pow_two]
  have h2 : ∀ x y, (x ∉ U ∨ y ∉ U) → cc ω x y * ((f x - f y) * (f x - f y)) = 0 := by
    intro x y hxy
    by_cases h : y ∈ neighbours ω x
    · have hx : f x = 0 := hf x fun hx => by
        rcases hxy with h' | h'
        · exact h' (hU x (Or.inl hx))
        · exact h' (hU y (ball_step hx h))
      have hy : f y = 0 := hf y fun hy => by
        rcases hxy with h' | h'
        · exact h' (hU x (ball_step hy (nbr_symm h)))
        · exact h' (hU y (Or.inl hy))
      simp [hx, hy]
    · simp [cc, h]
  rw [energy, En]
  simp_rw [h1]
  congr 1
  rw [tsum_eq_sum (s := U) fun x hx => by simp [h2 x _ (Or.inl hx)]]
  exact Finset.sum_congr rfl fun x _ => tsum_eq_sum fun y hy => h2 x y (Or.inr hy)

/-- Lower bound for the Green function from a low-energy voltage. -/
lemma gr_lower {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {f : Site d → ℝ} (hf0 : f 0 = 1) (hf : ∀ x, x ∉ ball ω 0 r → f x = 0) :
    1 ≤ 2 * (energy ω f + 2 * degreeVolume ω r / n) * gr ω n 0 := by
  obtain ⟨U, hU⟩ := exists_box h (2 * n + r + 1)
  obtain ⟨B, hB⟩ := exists_box h r
  have hsub : ∀ m ≤ 2 * n + r + 1, ∀ y ∈ ball ω 0 m, y ∈ U := fun m hm y hy =>
    (hU y).2 (ball_le ω 0 hm hy)
  let g : Site d → ℝ := fun x => clip (f x)
  have hg0 : g 0 = 1 := by simp [g, hf0, clip]
  have hg : ∀ x, x ∉ ball ω 0 r → g x = 0 := fun x hx => by simp [g, hf x hx, clip]
  have hg1 : ∀ x, g x * g x ≤ 1 := fun x => by
    have h1 : 0 ≤ g x := le_max_left _ _
    have h2 : g x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    nlinarith
  have hgE : En ω U g g ≤ energy ω f := by
    rw [energy_eq hf (hsub _ (by omega))]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (clip_diff _ _) (cc_nonneg _ _ _)) (by norm_num)
  have hgV : ip ω U g g ≤ degreeVolume ω r := by
    rw [degreeVolume_sum h r hB]
    have : ip ω U g g = ∑ x ∈ B, dg ω x * g x * g x := by
      symm
      refine Finset.sum_subset (fun y hy => hsub r (by omega) y ((hB y).1 hy)) fun x _ hx => ?_
      rw [hg x fun h' => hx ((hB x).2 h')]; simp
    rw [this]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (dg_nonneg _ _) (hg1 x)
  have h1 := En_gr h h0 (U := U) (f := g) n (fun x hx y hy => by
    refine hsub (r + 1) (by omega) y (ball_step ?_ hy)
    by_contra h'; exact hx (hg x h')) (hsub _ (by omega))
  rw [hg0] at h1
  have h2 := En_cs ω U g (gr ω n)
  have h3 := gr_energy h h0 n (U := U) (hsub _ (by omega))
  have h4 := ip_cs ω U g (pk ω n)
  rw [ip_pk h h0 U n n (hsub _ (by omega))] at h4
  have h5 := pk_le_gr h h0 n
  rw [← two_mul] at h4
  set S := gr ω n 0
  set a := En ω U g (gr ω n)
  set b := ip ω U g (pk ω n)
  have hS0 : 0 ≤ S := gr_nonneg h n 0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : a ^ 2 ≤ energy ω f * S := h2.trans (mul_le_mul hgE h3 (En_nonneg _ _ _)
    ((En_nonneg _ _ _).trans hgE))
  have h7 : b ^ 2 ≤ degreeVolume ω r * (2 * S / n) := by
    refine h4.trans (mul_le_mul hgV ?_ (pk_nonneg h _ _) (Nat.cast_nonneg _))
    rw [le_div_iff₀ hn0]; linarith
  have h8 : (1 : ℝ) = (a + b) ^ 2 := by rw [h1]; ring
  have h9 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have e : 2 * (energy ω f + 2 * degreeVolume ω r / n) * S =
      2 * (energy ω f * S) + 2 * (degreeVolume ω r * (2 * S / n)) := by ring
  rw [e]
  linarith

lemma dg_pos {ω : Config d} (h : FiniteDegrees ω) (hinf : (cluster ω 0).Infinite) : 0 < dg ω 0 := by
  have h1 : 1 ≤ vv ω 0 := by
    refine le_trans ?_ (ball_le_vv hinf 0)
    simp [ball, vol]
  rw [← degreeVolume_eq h 0] at h1
  have h2 : (1 : ℝ) ≤ degreeVolume ω 0 := by exact_mod_cast h1
  rw [degreeVolume_sum h 0 (B := {0}) (fun y => by simp [ball])] at h2
  simp at h2; linarith

/-! ### Part H2: scale estimates -/

lemma pk_late {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {N j : ℕ} (hj : 2 * N ≤ j) :
    pk ω j 0 ≤ pk ω (2 * N) 0 := by
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · exact pk_anti h h0 (by omega)
  · exact (pk_odd h h0 i).trans (pk_anti h h0 (by omega))

lemma gr_mono {ω : Config d} (h : FiniteDegrees ω) {m n : ℕ} (hmn : m ≤ n) :
    gr ω m 0 ≤ gr ω n 0 :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun j _ _ => pk_nonneg h j 0

lemma gr_split {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) (N n : ℕ) :
    gr ω n 0 ≤ gr ω (2 * N) 0 + n * pk ω (2 * N) 0 := by
  induction n with
  | zero => simpa [gr] using gr_nonneg h (2 * N) 0
  | succ n ih =>
    have hq := pk_nonneg h (2 * N) 0
    by_cases hn : n < 2 * N
    · have := gr_mono h (show n + 1 ≤ 2 * N from hn)
      have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) * pk ω (2 * N) 0 := by positivity
      linarith
    · have h1 := pk_late h h0 (not_lt.1 hn)
      have h2 : gr ω (n + 1) 0 = gr ω n 0 + pk ω n 0 := Finset.sum_range_succ _ _
      push_cast
      linarith

/-- The good event at scale `k`. -/
def Good (ω : Config d) (k : ℕ) : Prop :=
  ((2 : ℝ) ^ k) ^ 2 / k ^ 3 ≤ degreeVolume ω (2 ^ k) ∧
  (degreeVolume ω (2 ^ k) : ℝ) ≤ k ^ 3 * (2 ^ k) ^ 2 ∧
  ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 (2 ^ k) → f x = 0) ∧
    energy ω f ≤ (k : ℝ) ^ 3 / 2 ^ k

lemma eight_pow (k : ℕ) : (8 : ℝ) ^ k = (2 ^ k) ^ 3 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma four_pow' (k : ℕ) : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

lemma scale_upper {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {k : ℕ} (hk : 1 ≤ k)
    (hg : Good ω k) : gr ω (8 ^ k) 0 ≤ 4 * k ^ 3 * 2 ^ k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  have hS := gr_nonneg h (8 ^ k) 0
  rcases gr_upper h h0 (8 ^ k) (2 ^ k) with h1 | h1
  · push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right hk3 ha.le]
  · push_cast at h1
    rw [eight_pow] at h1
    set a : ℝ := 2 ^ k
    set S := gr ω (8 ^ k) 0
    have h2 : a ^ 2 / k ^ 3 * S ≤ 2 * a ^ 3 := (mul_le_mul_of_nonneg_right hg.1 hS).trans h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    have h3 : a ^ 2 * S ≤ a ^ 2 * (2 * k ^ 3 * a) := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    have : 0 ≤ (k : ℝ) ^ 3 * a := by positivity
    linarith

lemma scale_lower {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {k : ℕ} (hk : 1 ≤ k)
    (hg : Good ω k) : 2 ^ k / (6 * k ^ 3) ≤ gr ω (8 ^ k) 0 := by
  have hk1 : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  have hS := gr_nonneg h (8 ^ k) 0
  obtain ⟨-, hV, f, hf0, hf, hE⟩ := hg
  have h1 := gr_lower h h0 (n := 8 ^ k) (Nat.one_le_pow _ _ (by norm_num)) (2 ^ k) hf0 hf
  push_cast at h1
  rw [eight_pow] at h1
  set a : ℝ := 2 ^ k
  set S := gr ω (8 ^ k) 0
  have h2 : 2 * (energy ω f + 2 * degreeVolume ω (2 ^ k) / a ^ 3) ≤ 6 * k ^ 3 / a := by
    calc _ ≤ 2 * ((k : ℝ) ^ 3 / a + 2 * (k ^ 3 * a ^ 2) / a ^ 3) := by gcongr
      _ = _ := by field_simp; ring
  have h3 : 1 ≤ 6 * k ^ 3 / a * S := h1.trans (mul_le_mul_of_nonneg_right h2 hS)
  rw [div_mul_eq_mul_div, le_div_iff₀ ha, one_mul] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma even_upper {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {k : ℕ} (hk : 1 ≤ k)
    (hg : Good ω k) : pk ω (2 * 8 ^ k) 0 ≤ 8 * k ^ 3 / 4 ^ k := by
  have h1 := pk_le_gr h h0 (8 ^ k)
  have h2 := scale_upper h h0 hk hg
  push_cast at h1
  rw [four_pow']
  rw [eight_pow] at h1
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  set a : ℝ := 2 ^ k
  rw [le_div_iff₀ (by positivity)]
  have h3 : a * (pk ω (2 * 8 ^ k) 0 * a ^ 2) ≤ a * (8 * k ^ 3) := by nlinarith
  exact le_of_mul_le_mul_left h3 ha

lemma even_lower {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {K : ℕ}
    (hK : ∀ k ≥ K, Good ω k) {k : ℕ} (hk : 6144 ≤ k) (hkK : K ≤ k) (hk7 : k ^ 7 ≤ 2 ^ k) :
    1 / (384 * k ^ 17 * 4 ^ k) ≤ pk ω (2 * 8 ^ k) 0 := by
  have hk1 : (6144 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.clog 2 (k ^ 7) := ⟨_, rfl⟩
  have hl1 : k ^ 7 ≤ 2 ^ l := by rw [hl]; exact Nat.le_pow_clog (by norm_num) _
  have hl2 : l ≤ k := by rw [hl]; exact Nat.clog_le_of_le_pow hk7
  have h1k : 1 < k ^ 7 := Nat.one_lt_pow (by norm_num) (by omega)
  have hl0 : 0 < l := by rw [hl]; exact Nat.clog_pos (by norm_num) h1k
  have hl3 : 2 ^ l ≤ 2 * k ^ 7 := by
    have h2 : 2 ^ (l - 1) < k ^ 7 := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1k
      rwa [← hl] at this
    calc 2 ^ l = 2 * 2 ^ (l - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ _ := by omega
  have hl1' : (k : ℝ) ^ 7 ≤ 2 ^ l := by exact_mod_cast hl1
  have hl3' : (2 : ℝ) ^ l ≤ 2 * k ^ 7 := by exact_mod_cast hl3
  set m := k + l with hm
  have hm1 : (m : ℝ) ≤ 2 * k := by
    have : m ≤ 2 * k := by omega
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have h1 := scale_lower h h0 (by omega) (hK m (by omega))
  have h2 := scale_upper h h0 (by omega) (hK (k + 1) (by omega))
  have h3 := gr_split h h0 (8 ^ k) (8 ^ m)
  have h4 : gr ω (2 * 8 ^ k) 0 ≤ gr ω (8 ^ (k + 1)) 0 := gr_mono h (by rw [pow_succ]; omega)
  set Q := pk ω (2 * 8 ^ k) 0
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  have hL : (0 : ℝ) < 2 ^ l := by positivity
  have e2 : (2 : ℝ) ^ m = 2 ^ k * 2 ^ l := by rw [hm, pow_add]
  have h5 : gr ω (8 ^ (k + 1)) 0 ≤ 2 ^ m / (6 * m ^ 3) / 2 := by
    refine h2.trans ?_
    have h6 : (((k + 1 : ℕ) : ℝ)) ≤ 2 * k := by push_cast; linarith
    calc 4 * (((k + 1 : ℕ) : ℝ)) ^ 3 * 2 ^ (k + 1) ≤ 4 * (2 * k) ^ 3 * (2 * 2 ^ k) := by
          rw [pow_succ (2 : ℝ), mul_comm ((2 : ℝ) ^ k)]; gcongr
      _ = 64 * (k : ℝ) ^ 3 * 2 ^ k := by ring
      _ ≤ 2 ^ k * (k : ℝ) ^ 7 / (6 * (2 * k) ^ 3) / 2 := by
          rw [div_div, le_div_iff₀ (by positivity)]
          have : 0 ≤ (2 : ℝ) ^ k * k ^ 6 := by positivity
          calc 64 * (k : ℝ) ^ 3 * 2 ^ k * (6 * (2 * k) ^ 3 * 2) = 2 ^ k * k ^ 6 * 6144 := by ring
            _ ≤ 2 ^ k * (k : ℝ) ^ 6 * k := by gcongr
            _ = _ := by ring
      _ ≤ _ := by rw [e2]; gcongr
  have h6 : 2 ^ m / (6 * (m : ℝ) ^ 3) / 2 ≤ 8 ^ m * Q := by
    have h7 : ((8 ^ m : ℕ) : ℝ) = 8 ^ m := by push_cast; rfl
    rw [h7] at h3
    have := h1.trans h3
    linarith
  rw [eight_pow] at h6
  have hb : (0 : ℝ) < 2 ^ m := by positivity
  have h7 : 1 ≤ 12 * (m : ℝ) ^ 3 * (2 ^ m) ^ 2 * Q := by
    rw [div_div, div_le_iff₀ (by positivity)] at h6
    have : (2 : ℝ) ^ m * 1 ≤ 2 ^ m * (12 * (m : ℝ) ^ 3 * (2 ^ m) ^ 2 * Q) := by nlinarith
    exact le_of_mul_le_mul_left this hb
  have hQ : 0 ≤ Q := pk_nonneg h _ _
  rw [div_le_iff₀ (by positivity)]
  refine h7.trans ?_
  calc 12 * (m : ℝ) ^ 3 * (2 ^ m) ^ 2 * Q ≤
        12 * (2 * k : ℝ) ^ 3 * (2 ^ k * (2 * k ^ 7)) ^ 2 * Q := by rw [e2]; gcongr
    _ = _ := by rw [four_pow']; ring

/-! ### Part H3: Poisson mixture -/

lemma poisson_sums (t : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-t) * (t ^ n / n.factorial)) 1 ∧
    HasSum (fun n : ℕ => Real.exp (-t) * (t ^ n / n.factorial) * ((n : ℝ) - t) ^ 2) t ∧
    HasSum (fun n : ℕ => Real.exp (-t) * (t ^ n / n.factorial) * (-1) ^ n) (Real.exp (-(2 * t))) := by
  have h0 : ∀ s : ℝ, HasSum (fun n : ℕ => s ^ n / (n.factorial : ℝ)) (Real.exp s) := fun s => by
    have := NormedSpace.expSeries_div_hasSum_exp s
    rwa [← Real.exp_eq_exp_ℝ] at this
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * (t ^ n / n.factorial)) (t * Real.exp t) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine ((h0 t).mul_left t).congr_fun ?_
    intro n
    rw [Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * (n - 1) * (t ^ n / n.factorial)) (t * (t * Real.exp t)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (h1.mul_left t).congr_fun ?_
    intro n
    rw [Nat.factorial_succ]
    push_cast
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · have := (h0 t).mul_left (Real.exp (-t))
    rwa [e] at this
  · have := (((h2.add h1).add ((h1.mul_left (-(2 * t))).add ((h0 t).mul_left (t ^ 2))))).mul_left
      (Real.exp (-t))
    convert this using 1
    · funext n; ring
    · linear_combination (-t) * e
  · have := (h0 (-t)).mul_left (Real.exp (-t))
    convert this using 1
    · funext n; rw [neg_pow]; ring
    · rw [← Real.exp_add]; ring_nf

section Poisson
variable {ω : Config d}

lemma returnProb_hasSum (h : FiniteDegrees ω) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => Real.exp (-t) * (t ^ n / n.factorial) * jumpReturn ω n 0)
      (returnProb ω t) := by
  have hs : Summable fun n : ℕ => Real.exp (-t) * (t ^ n / n.factorial) * jumpReturn ω n 0 := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (poisson_sums t).1.summable
    · exact mul_nonneg (by positivity) (jump_mem h n 0).1
    · exact mul_le_of_le_one_right (by positivity) (jump_mem h n 0).2
  have e : returnProb ω t = ∑' n : ℕ, Real.exp (-t) * (t ^ n / n.factorial) * jumpReturn ω n 0 := by
    rw [returnProb, ← tsum_mul_left]
    exact tsum_congr fun n => by ring
  rw [e]
  exact hs.hasSum

lemma returnProb_mem (h : FiniteDegrees ω) {t : ℝ} (ht : 0 ≤ t) :
    0 < returnProb ω t ∧ returnProb ω t ≤ 1 := by
  have h1 := returnProb_hasSum h ht
  constructor
  · have h2 := h1.summable.le_tsum 0 fun n _ =>
      mul_nonneg (show 0 ≤ Real.exp (-t) * (t ^ n / n.factorial) by positivity) (jump_mem h n 0).1
    rw [h1.tsum_eq] at h2
    refine lt_of_lt_of_le ?_ h2
    simp [jumpReturn, Real.exp_pos]
  · exact hasSum_le (fun n => mul_le_of_le_one_right (by positivity) (jump_mem h n 0).2) h1
      (poisson_sums t).1

lemma returnProb_upper (h : FiniteDegrees ω) {t A : ℝ} (ht : 0 < t) (hA : 0 ≤ A)
    (hn : ∀ n : ℕ, t / 2 ≤ n → jumpReturn ω n 0 ≤ A) : returnProb ω t ≤ A + 4 / t := by
  obtain ⟨p1, p2, -⟩ := poisson_sums t
  have h2 := (p1.mul_left A).add (p2.mul_left (4 / t ^ 2))
  refine (hasSum_le (fun n => ?_) (returnProb_hasSum h ht.le) h2).trans (le_of_eq ?_)
  · have hw : 0 ≤ Real.exp (-t) * (t ^ n / n.factorial) := by positivity
    have h3 : jumpReturn ω n 0 ≤ A + 4 / t ^ 2 * ((n : ℝ) - t) ^ 2 := by
      by_cases h4 : t / 2 ≤ n
      · have : 0 ≤ 4 / t ^ 2 * ((n : ℝ) - t) ^ 2 := by positivity
        linarith [hn n h4]
      · push Not at h4
        refine (jump_mem h n 0).2.trans ?_
        have h5 : (t / 2) ^ 2 ≤ ((n : ℝ) - t) ^ 2 := by
          have : 0 ≤ t / 2 := by positivity
          nlinarith
        have h6 : 1 ≤ 4 / t ^ 2 * ((n : ℝ) - t) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
        linarith
    calc _ ≤ Real.exp (-t) * (t ^ n / n.factorial) * (A + 4 / t ^ 2 * ((n : ℝ) - t) ^ 2) := by gcongr
      _ = _ := by ring
  · field_simp

lemma returnProb_lower (h : FiniteDegrees ω) {t B : ℝ} (ht : 4 ≤ t) (hB : 0 ≤ B)
    (hn : ∀ i : ℕ, 2 * (i : ℝ) ≤ 2 * t → B ≤ jumpReturn ω (2 * i) 0) : B / 4 ≤ returnProb ω t := by
  have ht0 : 0 < t := by linarith
  obtain ⟨p1, p2, p3⟩ := poisson_sums t
  have h2 := ((p1.mul_left (B / 2)).add (p3.mul_left (B / 2))).sub (p2.mul_left (B / t ^ 2))
  refine le_trans ?_ (hasSum_le (fun n => ?_) h2 (returnProb_hasSum h ht0.le))
  · have h3 : B / t ^ 2 * t = B / t := by field_simp
    have h4 : B / t ≤ B / 4 := by gcongr
    have h5 : 0 ≤ B / 2 * Real.exp (-(2 * t)) := by positivity
    rw [h3]; linarith
  · have hw : 0 ≤ Real.exp (-t) * (t ^ n / n.factorial) := by positivity
    have h3 : B / 2 + B / 2 * (-1) ^ n - B / t ^ 2 * ((n : ℝ) - t) ^ 2 ≤ jumpReturn ω n 0 := by
      have h7 : 0 ≤ B / t ^ 2 * ((n : ℝ) - t) ^ 2 := by positivity
      have h8 := (jump_mem h n 0).1
      rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
      · rw [pow_mul]
        by_cases h4 : 2 * (i : ℝ) ≤ 2 * t
        · have := hn i h4
          norm_num at h7 ⊢; linarith
        · push Not at h4
          have h5 : t ^ 2 ≤ (((2 * i : ℕ) : ℝ) - t) ^ 2 := by push_cast; nlinarith
          have h6 : B ≤ B / t ^ 2 * (((2 * i : ℕ) : ℝ) - t) ^ 2 := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left h5 hB
          have e : ((-1 : ℝ) ^ 2) ^ i = 1 := by norm_num
          rw [e]; linarith
      · have e : (-1 : ℝ) ^ (2 * i + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [e]; linarith
    calc _ = Real.exp (-t) * (t ^ n / n.factorial) *
          (B / 2 + B / 2 * (-1) ^ n - B / t ^ 2 * ((n : ℝ) - t) ^ 2) := by ring
      _ ≤ _ := by gcongr

end Poisson

/-! ### Part H4: the return exponent -/

lemma good_ae {J : Site d → ℝ} {P : ℝ → Measure (Config d)} {b : ℝ}
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) (ht : SquareRootTail (P b))
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) :
    ∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ k ≥ K, Good ω k := by
  have := hμ.1
  obtain ⟨C, hC, h⟩ := volume_and_resistance' hJ hP hb ht
  let A : ℕ → Set (Config d) := fun k => {ω | FiniteDegrees ω ∧
    ((degreeVolume ω (2 ^ k) : ℝ) < ((2 ^ k : ℕ) : ℝ) ^ 2 / (k : ℝ) ^ 3 ∨
      (k : ℝ) ^ 3 * ((2 ^ k : ℕ) : ℝ) ^ 2 < (degreeVolume ω (2 ^ k) : ℝ))}
  let B : ℕ → Set (Config d) := fun k => {ω | FiniteDegrees ω ∧
    ¬ ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 (2 ^ k) → f x = 0) ∧
      energy ω f ≤ (k : ℝ) ^ 3 / ((2 ^ k : ℕ) : ℝ)}
  have hs : ∀ n : ℕ, μ (A (n + 1) ∪ B (n + 1)) ≤
      ENNReal.ofReal (2 * C * (1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) := by
    intro n
    have hk : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    set k : ℝ := ((n + 1 : ℕ) : ℝ) with hkd
    have hL : (1 : ℝ) ≤ k ^ 3 := one_le_pow₀ hk
    obtain ⟨h1, h2⟩ := h μ hμ (2 ^ (n + 1)) (Nat.one_le_pow _ _ (by norm_num)) (k ^ 3) hL
    have e : √(k ^ 3) = k ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h3 : √(k ^ 3) ≤ k ^ 3 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have h4 : 0 < √(k ^ 3) := Real.sqrt_pos.2 (by linarith)
    have h5 : C / k ^ 3 ≤ C / √(k ^ 3) := by gcongr
    calc _ ≤ μ (A (n + 1)) + μ (B (n + 1)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (C / √(k ^ 3)) + ENNReal.ofReal (C / √(k ^ 3)) := by
          refine add_le_add ?_ ?_
          · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (h1.trans h5)
          · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal h2
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← e]; congr 1; ring
  have hsum : ∑' n, μ (A (n + 1) ∪ B (n + 1)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (Summable.tsum_ofReal_ne_top ?_) (ENNReal.tsum_le_tsum hs)
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2
      (show (1 : ℝ) < 3 / 2 by norm_num))
    exact this.mul_left (2 * C)
  filter_upwards [ae_eventually_notMem hsum, limit_finiteDegrees hJ hP hb hμ] with ω hω hfd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  refine ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h1 := hN n (by omega)
  simp only [Set.mem_union, not_or] at h1
  have h2 : ¬ ((degreeVolume ω (2 ^ (n + 1)) : ℝ) < ((2 ^ (n + 1) : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 3 ∨
      ((n + 1 : ℕ) : ℝ) ^ 3 * ((2 ^ (n + 1) : ℕ) : ℝ) ^ 2 < (degreeVolume ω (2 ^ (n + 1)) : ℝ)) :=
    fun h' => h1.1 ⟨hfd, h'⟩
  have h3 : ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 (2 ^ (n + 1)) → f x = 0) ∧
      energy ω f ≤ ((n + 1 : ℕ) : ℝ) ^ 3 / ((2 ^ (n + 1) : ℕ) : ℝ) := by
    by_contra h'; exact h1.2 ⟨hfd, h'⟩
  have e : ((2 ^ (n + 1) : ℕ) : ℝ) = 2 ^ (n + 1) := by push_cast; rfl
  rw [e] at h2 h3
  push Not at h2
  exact ⟨h2.1, h2.2, h3⟩

lemma scale_rpow (k : ℕ) : ((8 : ℝ) ^ k) ^ (-(2 : ℝ) / 3) = 1 / 4 ^ k := by
  have ha : (0 : ℝ) < 2 ^ k := by positivity
  rw [eight_pow, four_pow', ← Real.rpow_natCast (2 ^ k) 3, ← Real.rpow_mul ha.le,
    show ((3 : ℕ) : ℝ) * (-(2 : ℝ) / 3) = -2 by norm_num, Real.rpow_neg ha.le, Real.rpow_two, one_div]

lemma return_bounds {ω : Config d} (h : FiniteDegrees ω) (h0 : 0 < dg ω 0) {K : ℕ}
    (hK : ∀ k ≥ K, Good ω k) :
    ∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 1 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
      t ^ (-(2 : ℝ) / 3) / (C * (Real.log t) ^ 17) ≤ returnProb ω t ∧
      returnProb ω t ≤ C * t ^ (-(2 : ℝ) / 3) * (Real.log t) ^ 3 := by
  obtain ⟨K7, hK7⟩ : ∃ K7 : ℕ, ∀ k ≥ K7, k ^ 7 ≤ 2 ^ k := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 7 (show (1 : ℝ) < 2 by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    refine ⟨N, fun k hk => ?_⟩
    have h2 := hN k hk
    rw [div_lt_one (by positivity)] at h2
    exact_mod_cast h2.le
  set D := dg ω 0 with hD
  have ej : ∀ n, jumpReturn ω n 0 = D * pk ω n 0 := fun n => by
    rw [pk, mul_div_cancel₀ _ h0.ne']
  obtain ⟨K1, hK1, hK2, hK3⟩ : ∃ K1, K ≤ K1 ∧ 6144 ≤ K1 ∧ K7 ≤ K1 :=
    ⟨max K (max 6144 K7), by simp, by simp, by simp⟩
  refine ⟨4 * (32 * D + 4) + 6144 * 2 ^ 17 / D, by positivity, 8 ^ (K1 + 1),
    one_lt_pow₀ (by norm_num) (by omega), fun t ht => ?_⟩
  have ht1 : (1 : ℝ) ≤ t := (one_le_pow₀ (by norm_num)).trans ht
  have ht0 : 0 < t := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht1 (show (1 : ℝ) < 8 by norm_num)
  have hkK : K1 + 1 ≤ k := by
    have := lt_of_le_of_lt ht hk2
    rw [pow_lt_pow_iff_right₀ (by norm_num)] at this
    omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  set k' : ℝ := ((j + 1 : ℕ) : ℝ) with hk'
  have hk'e : k' = j + 1 := by rw [hk']; push_cast; rfl
  have hk'1 : 1 ≤ k' := by linarith
  have hlog8 : 1 ≤ Real.log 8 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog : k' ≤ Real.log t := by
    have h1 : Real.log (8 ^ (j + 1)) ≤ Real.log t := Real.log_le_log (by positivity) hk1
    rw [Real.log_pow] at h1
    nlinarith
  set l := Real.log t
  have hl0 : 0 < l := by linarith
  set τ := t ^ (-(2 : ℝ) / 3) with hτ
  have hτ1 : τ ≤ 1 / 4 ^ (j + 1) := by
    rw [← scale_rpow]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hk1 (by norm_num)
  have hτ2 : 1 / 4 ^ (j + 1 + 1) ≤ τ := by
    rw [← scale_rpow]
    exact Real.rpow_le_rpow_of_nonpos ht0 hk2.le (by norm_num)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos ht0 _
  have h4pos : (0 : ℝ) < 4 ^ (j + 1) := by positivity
  constructor
  · have hkj : 6144 ≤ j + 1 + 1 := by omega
    have low := even_lower h h0 hK hkj (by omega) (hK7 _ (by omega))
    have h1 := returnProb_lower h (t := t) (B := D * (1 / (384 * ((j + 1 + 1 : ℕ) : ℝ) ^ 17 *
      4 ^ (j + 1 + 1)))) (by
        refine le_trans ?_ ht
        rw [pow_succ]
        have : (1 : ℝ) ≤ 8 ^ K1 := one_le_pow₀ (by norm_num)
        linarith) (by positivity) fun i hi => by
        rw [ej]
        have hi' : i ≤ 8 ^ (j + 1 + 1) := by
          have : (i : ℝ) < 8 ^ (j + 1 + 1) := by linarith
          exact_mod_cast this.le
        exact mul_le_mul_of_nonneg_left (low.trans (pk_anti h h0 hi')) h0.le
    refine le_trans ?_ h1
    have h2 : ((j + 1 + 1 : ℕ) : ℝ) ≤ 2 * l := by
      push_cast; rw [hk'e] at hlog hk'1; linarith
    calc τ / ((4 * (32 * D + 4) + 6144 * 2 ^ 17 / D) * l ^ 17) ≤
          (1 / 4 ^ (j + 1)) / ((6144 * 2 ^ 17 / D) * l ^ 17) := by
          gcongr
          have : 0 ≤ 4 * (32 * D + 4) := by positivity
          linarith
      _ = D * (1 / (384 * (2 * l) ^ 17 * 4 ^ (j + 1 + 1))) / 4 := by
          rw [pow_succ (4 : ℝ) (j + 1), mul_pow]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have hj1 : 1 ≤ j := by omega
    have up := even_upper h h0 hj1 (hK j (by omega))
    have h1 := returnProb_upper h (t := t) (A := D * (8 * j ^ 3 / 4 ^ j)) ht0 (by positivity)
      fun n hn => by
        rw [ej]
        have hn' : 2 * 8 ^ j ≤ n := by
          have h3 : (2 * 8 ^ j : ℝ) ≤ n := by
            rw [pow_succ] at hk1
            have : (0 : ℝ) < 8 ^ j := by positivity
            linarith
          exact_mod_cast h3
        exact mul_le_mul_of_nonneg_left ((pk_late h h0 hn').trans up) h0.le
    refine h1.trans ?_
    have h2 : 4 / t ≤ 4 / 4 ^ (j + 1) := by
      have : (4 : ℝ) ^ (j + 1) ≤ 8 ^ (j + 1) := by gcongr; norm_num
      gcongr; linarith
    have hjk : (j : ℝ) ≤ l := by linarith
    have hl3 : 1 ≤ l ^ 3 := one_le_pow₀ (by linarith)
    calc _ ≤ D * (8 * l ^ 3 / 4 ^ j) + 4 / 4 ^ (j + 1) := by gcongr
      _ = (32 * D * l ^ 3 + 4) * (1 / 4 ^ (j + 1)) := by field_simp; ring
      _ ≤ (32 * D * l ^ 3 + 4 * l ^ 3) * (1 / 4 ^ (j + 1)) := by gcongr; linarith
      _ = 4 * (32 * D + 4) * (1 / 4 ^ (j + 1 + 1)) * l ^ 3 := by
          rw [pow_succ (4 : ℝ) (j + 1)]; field_simp
      _ ≤ (4 * (32 * D + 4) + 6144 * 2 ^ 17 / D) * τ * l ^ 3 := by
          gcongr
          have : 0 ≤ 6144 * 2 ^ 17 / D := by positivity
          linarith

lemma exponent_limit {p : ℝ → ℝ} {C t₀ : ℝ} (hC : 0 < C)
    (h : ∀ t : ℝ, t₀ ≤ t → t ^ (-(2 : ℝ) / 3) / (C * (Real.log t) ^ 17) ≤ p t ∧
      p t ≤ C * t ^ (-(2 : ℝ) / 3) * (Real.log t) ^ 3) :
    Tendsto (fun t : ℝ => Real.log (p t) / Real.log t) atTop (𝓝 (-(2 : ℝ) / 3)) := by
  have L := Real.tendsto_log_atTop
  have g1 : Tendsto (fun t => Real.log (Real.log t) / Real.log t) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp L
  have g2 : Tendsto (fun t => Real.log C / Real.log t) atTop (𝓝 0) := L.const_div_atTop _
  have lo : Tendsto (fun t => -(2 : ℝ) / 3 - (Real.log C / Real.log t +
      17 * (Real.log (Real.log t) / Real.log t))) atTop (𝓝 (-(2 : ℝ) / 3)) := by
    simpa using (g2.add (g1.const_mul 17)).const_sub (-(2 : ℝ) / 3)
  have up : Tendsto (fun t => -(2 : ℝ) / 3 + (Real.log C / Real.log t +
      3 * (Real.log (Real.log t) / Real.log t))) atTop (𝓝 (-(2 : ℝ) / 3)) := by
    simpa using (g2.add (g1.const_mul 3)).const_add (-(2 : ℝ) / 3)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop 1] with t ht ht1
    have hl : 0 < Real.log t := Real.log_pos ht1
    have h0 : 0 < t := by linarith
    have hr := Real.rpow_pos_of_pos h0 (-(2 : ℝ) / 3)
    have h1 := Real.log_le_log (by positivity) (h t ht).1
    rw [Real.log_div hr.ne' (by positivity), Real.log_mul hC.ne' (by positivity), Real.log_pow,
      Real.log_rpow h0] at h1
    rw [le_div_iff₀ hl]
    refine le_trans (le_of_eq ?_) h1
    push_cast
    field_simp
  · filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop 1] with t ht ht1
    have hl : 0 < Real.log t := Real.log_pos ht1
    have h0 : 0 < t := by linarith
    have hr := Real.rpow_pos_of_pos h0 (-(2 : ℝ) / 3)
    have hp : 0 < p t := lt_of_lt_of_le (by positivity) (h t ht).1
    have h1 := Real.log_le_log hp (h t ht).2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' hr.ne', Real.log_pow,
      Real.log_rpow h0] at h1
    rw [div_le_iff₀ hl]
    refine h1.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring

lemma alexander_orbach' {J : Site d → ℝ} {P : ℝ → Measure (Config d)} {b : ℝ}
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) (ht : SquareRootTail (P b))
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) :
    ∀ᵐ ω ∂μ,
      (∀ t : ℝ, 0 ≤ t → 0 < returnProb ω t ∧ returnProb ω t ≤ 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 1 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        t ^ (-(2 : ℝ) / 3) / (C * (Real.log t) ^ 17) ≤ returnProb ω t ∧
        returnProb ω t ≤ C * t ^ (-(2 : ℝ) / 3) * (Real.log t) ^ 3) ∧
      Tendsto (fun t : ℝ => Real.log (returnProb ω t) / Real.log t)
        atTop (𝓝 (-(2 : ℝ) / 3)) := by
  filter_upwards [good_ae hJ hP hb ht hμ, limit_finiteDegrees hJ hP hb hμ,
    limit_infinite hJ hP hb hμ] with ω ⟨K, hK⟩ hfd hinf
  have hb := return_bounds hfd (dg_pos hfd hinf) hK
  refine ⟨fun t ht => returnProb_mem hfd ht, hb, ?_⟩
  obtain ⟨C, hC, t₀, -, h⟩ := hb
  exact exponent_limit hC h

/-! ### Part I: disjoint occurrence -/

/-- Disjoint occurrence with separate copies of the bonds in `G` for the two events. -/
def hyb (A B : Finset (Bond d) → Prop) (F G : Finset (Bond d)) (ω η : Config d) : Prop :=
  ∃ S T, (S ⊆ F ∧ T ⊆ F ∧ A S ∧ B T ∧ ∀ e ∈ S, e ∈ T → e ∈ G) ∧ (∀ e ∈ S, ω e = 1) ∧
    ∀ e ∈ T, (e ∈ G → η e = 1) ∧ (e ∉ G → ω e = 1)

lemma ms_hyb (A B : Finset (Bond d) → Prop) (F G : Finset (Bond d)) :
    MeasurableSet {q : Config d × Config d | hyb A B F G q.1 q.2} := by
  classical
  have : {q : Config d × Config d | hyb A B F G q.1 q.2} = ⋃ S, ⋃ T,
      {q | (S ⊆ F ∧ T ⊆ F ∧ A S ∧ B T ∧ ∀ e ∈ S, e ∈ T → e ∈ G) ∧ (∀ e ∈ S, q.1 e = 1) ∧
        ∀ e ∈ T, (e ∈ G → q.2 e = 1) ∧ (e ∉ G → q.1 e = 1)} := by
    ext q; simp only [hyb, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [this]
  refine MeasurableSet.iUnion fun S => MeasurableSet.iUnion fun T =>
    (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · have : {q : Config d × Config d | ∀ e ∈ S, q.1 e = 1} = ⋂ e ∈ S, {q | q.1 e = 1} := by
      ext q; simp
    change MeasurableSet {q : Config d × Config d | ∀ e ∈ S, q.1 e = 1}
    rw [this]
    exact Finset.measurableSet_biInter S fun e _ => measurable_fst (ms_open e)
  · have : {q : Config d × Config d | ∀ e ∈ T, (e ∈ G → q.2 e = 1) ∧ (e ∉ G → q.1 e = 1)} =
        ⋂ e ∈ T, {q | (e ∈ G → q.2 e = 1) ∧ (e ∉ G → q.1 e = 1)} := by
      ext q; simp
    change MeasurableSet
      {q : Config d × Config d | ∀ e ∈ T, (e ∈ G → q.2 e = 1) ∧ (e ∉ G → q.1 e = 1)}
    rw [this]
    refine Finset.measurableSet_biInter T fun e _ => ?_
    by_cases h : e ∈ G
    · simp only [h, true_imp_iff, not_true_eq_false, false_imp_iff, and_true]
      exact measurable_snd (ms_open e)
    · simp only [h, true_imp_iff, not_false_eq_true, false_imp_iff, true_and]
      exact measurable_fst (ms_open e)

lemma hyb_zero [DecidableEq (Bond d)] {A B : Finset (Bond d) → Prop} {F G : Finset (Bond d)}
    {g : Bond d} (hg : g ∉ G) {ω η : Config d} (h : hyb A B F G (setb g 0 ω) η) (c c' : Fin 2) :
    hyb A B F (insert g G) (setb g c ω) (setb g c' η) := by
  obtain ⟨S, T, ⟨h1, h2, h3, h4, h5⟩, hS, hT⟩ := h
  have gS : ∀ e ∈ S, e ≠ g := by
    rintro e he rfl
    have := hS e he
    rw [setb_self] at this; exact absurd this (by decide)
  have gT : ∀ e ∈ T, e ≠ g := by
    rintro e he rfl
    have := (hT e he).2 hg
    rw [setb_self] at this; exact absurd this (by decide)
  refine ⟨S, T, ⟨h1, h2, h3, h4, fun e a b => Finset.mem_insert_of_mem (h5 e a b)⟩,
    fun e he => ?_, fun e he => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hS e he
    rw [setb_ne (gS e he)] at this ⊢; exact this
  · rw [setb_ne (gT e he)]
    exact (hT e he).1 ((Finset.mem_insert.1 h).resolve_left (gT e he))
  · have := (hT e he).2 fun h' => h (Finset.mem_insert_of_mem h')
    rw [setb_ne (gT e he)] at this ⊢; exact this

lemma hyb_one [DecidableEq (Bond d)] {A B : Finset (Bond d) → Prop} {F G : Finset (Bond d)}
    {g : Bond d} (hg : g ∉ G) {ω η : Config d} (h : hyb A B F G (setb g 1 ω) η) :
    (∀ c', hyb A B F (insert g G) (setb g 1 ω) (setb g c' η)) ∨
      ∀ c, hyb A B F (insert g G) (setb g c ω) (setb g 1 η) := by
  obtain ⟨S, T, ⟨h1, h2, h3, h4, h5⟩, hS, hT⟩ := h
  have hi : ∀ e ∈ S, e ∈ T → e ∈ insert g G := fun e a b => Finset.mem_insert_of_mem (h5 e a b)
  have hout : ∀ e ∈ T, ∀ c, e ∉ insert g G → setb g c ω e = 1 := by
    intro e he c h
    have h6 : e ≠ g := fun h' => h (by simp [h'])
    have := (hT e he).2 fun h' => h (Finset.mem_insert_of_mem h')
    rw [setb_ne h6] at this ⊢; exact this
  by_cases gT : g ∈ T
  · right
    intro c
    have gS : ∀ e ∈ S, e ≠ g := by
      rintro e he rfl; exact hg (h5 _ he gT)
    refine ⟨S, T, ⟨h1, h2, h3, h4, hi⟩, fun e he => ?_, fun e he => ⟨fun h => ?_, hout e he c⟩⟩
    · have := hS e he
      rw [setb_ne (gS e he)] at this ⊢; exact this
    · by_cases h6 : e = g
      · rw [h6, setb_self]
      · rw [setb_ne h6]; exact (hT e he).1 ((Finset.mem_insert.1 h).resolve_left h6)
  · left
    intro c'
    refine ⟨S, T, ⟨h1, h2, h3, h4, hi⟩, hS, fun e he => ⟨fun h => ?_, hout e he 1⟩⟩
    have h6 : e ≠ g := fun h' => gT (h' ▸ he)
    rw [setb_ne h6]; exact (hT e he).1 ((Finset.mem_insert.1 h).resolve_left h6)

lemma split_scalar {q p X0 X1 K00 K01 K10 K11 : ℝ≥0∞} (h : q + p = 1) (h00 : X0 ≤ K00)
    (h01 : X0 ≤ K01) (h10 : X0 ≤ K10) (h11 : X1 ≤ K11) (hor : X1 ≤ K10 ∨ X1 ≤ K01) :
    q * X0 + p * X1 ≤ q * (q * K00 + p * K01) + p * (q * K10 + p * K11) := by
  have e : q * X0 + p * X1 = (q + p) * (q * X0 + p * X1) := by rw [h, one_mul]
  rw [e]
  rcases hor with h1 | h1
  · calc _ = q * (q * X0 + p * X0) + p * (q * X1 + p * X1) := by ring
      _ ≤ _ := by gcongr
  · calc _ = q * (q * X0 + p * X1) + p * (q * X0 + p * X1) := by ring
      _ ≤ _ := by gcongr

lemma lintegral_lin2 {α : Type*} [MeasurableSpace α] (μ : Measure α) {a b : α → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (q p : ℝ≥0∞) :
    ∫⁻ x, (q * a x + p * b x) ∂μ = q * ∫⁻ x, a x ∂μ + p * ∫⁻ x, b x ∂μ := by
  have ha' : Measurable fun x => q * a x := ha.const_mul q
  rw [lintegral_add_left ha', lintegral_const_mul _ ha, lintegral_const_mul _ hb]

lemma hyb_int [DecidableEq (Bond d)] (w : Bond d → ℝ≥0) (A B : Finset (Bond d) → Prop)
    (F G : Finset (Bond d)) {g : Bond d} (hg : g ∉ G) :
    ∫⁻ ω, ∫⁻ η, I (hyb A B F G ω η) ∂law w ∂law w ≤
      ∫⁻ ω, ∫⁻ η, I (hyb A B F (insert g G) ω η) ∂law w ∂law w := by
  have m : ∀ G, Measurable fun q : Config d × Config d => I (hyb A B F G q.1 q.2) := fun G =>
    measurable_I (ms_hyb A B F G)
  have m1 : ∀ G ω, Measurable fun η : Config d => I (hyb A B F G ω η) := fun G ω =>
    (m G).comp measurable_prodMk_left
  have m2 : ∀ G, Measurable fun ω : Config d => ∫⁻ η, I (hyb A B F G ω η) ∂law w := fun G =>
    (m G).lintegral_prod_right'
  have m3 : ∀ G c, Measurable fun ω : Config d => ∫⁻ η, I (hyb A B F G (setb g c ω) η) ∂law w :=
    fun G c => (m2 G).comp (measurable_setb g c)
  have m4 : ∀ G ω c, Measurable fun η : Config d => I (hyb A B F G ω (setb g c η)) := fun G ω c =>
    (m1 G ω).comp (measurable_setb g c)
  rw [lintegral_bond g w (m2 G), lintegral_bond g w (m2 (insert g G)),
    ← lintegral_lin2 _ (m3 G 0) (m3 G 1), ← lintegral_lin2 _ (m3 _ 0) (m3 _ 1)]
  refine lintegral_mono fun ω => ?_
  have e : ∀ c, ∫⁻ η, I (hyb A B F (insert g G) (setb g c ω) η) ∂law w =
      ∫⁻ η, (ber (w g) {0} * I (hyb A B F (insert g G) (setb g c ω) (setb g 0 η)) +
        ber (w g) {1} * I (hyb A B F (insert g G) (setb g c ω) (setb g 1 η))) ∂law w := by
    intro c
    rw [lintegral_bond g w (m1 _ _), lintegral_lin2 _ (m4 _ _ 0) (m4 _ _ 1)]
  have m5 : ∀ c, Measurable fun η : Config d =>
      ber (w g) {0} * I (hyb A B F (insert g G) (setb g c ω) (setb g 0 η)) +
        ber (w g) {1} * I (hyb A B F (insert g G) (setb g c ω) (setb g 1 η)) := fun c =>
    ((m4 _ _ 0).const_mul _).add ((m4 _ _ 1).const_mul _)
  simp only [e]
  rw [← lintegral_lin2 _ (m1 _ _) (m1 _ _), ← lintegral_lin2 _ (m5 0) (m5 1)]
  refine lintegral_mono fun η => ?_
  refine split_scalar (ber_add _) (I_mono fun h => hyb_zero hg h 0 0)
    (I_mono fun h => hyb_zero hg h 0 1) (I_mono fun h => hyb_zero hg h 1 0)
    (I_mono fun h => (hyb_one hg h).elim (fun h => h 1) fun h => h 1) ?_
  by_cases h : hyb A B F G (setb g 1 ω) η
  · exact (hyb_one hg h).imp (fun h => I_mono fun _ => h 0) fun h => I_mono fun _ => h 0
  · left; rw [I_false h]; exact zero_le

/-- Occurrence of an increasing event given by finite certificates. -/
def occ (A : Finset (Bond d) → Prop) (ω : Config d) : Prop := ∃ S, A S ∧ ∀ e ∈ S, ω e = 1

lemma ms_occ (A : Finset (Bond d) → Prop) : MeasurableSet {ω | occ A ω} := by
  have : {ω | occ A ω} = ⋃ S, ({ω | A S} ∩ {ω | ∀ e ∈ S, ω e = 1}) := by
    ext ω; simp [occ]
  rw [this]
  exact MeasurableSet.iUnion fun S => (MeasurableSet.const _).inter (ms_allOpen S)

/-- Disjoint occurrence. -/
def dis (A B : Finset (Bond d) → Prop) (ω : Config d) : Prop :=
  ∃ S T, Disjoint S T ∧ A S ∧ B T ∧ (∀ e ∈ S, ω e = 1) ∧ ∀ e ∈ T, ω e = 1

/-- The van den Berg–Kesten inequality for finitely certified events. -/
lemma bk (w : Bond d → ℝ≥0) (A B : Finset (Bond d) → Prop) :
    law w {ω | dis A B ω} ≤ law w {ω | occ A ω} * law w {ω | occ B ω} := by
  classical
  have ms : ∀ F G, MeasurableSet {q : Config d × Config d | hyb A B F G q.1 q.2} := ms_hyb A B
  have fin : ∀ F : Finset (Bond d), law w {ω | hyb A B F ∅ ω ω} ≤
      law w {ω | occ A ω} * law w {ω | occ B ω} := by
    intro F
    have h1 : ∀ G, ∫⁻ ω, ∫⁻ η, I (hyb A B F ∅ ω η) ∂law w ∂law w ≤
        ∫⁻ ω, ∫⁻ η, I (hyb A B F G ω η) ∂law w ∂law w := by
      intro G
      induction G using Finset.induction_on with
      | empty => exact le_rfl
      | insert g G hg ih => exact ih.trans (hyb_int w A B F G hg)
    have m0 : MeasurableSet {ω : Config d | hyb A B F ∅ ω ω} :=
      (measurable_id.prodMk measurable_id) (ms F ∅)
    calc _ = ∫⁻ ω, ∫⁻ η, I (hyb A B F ∅ ω η) ∂law w ∂law w := by
          rw [← lintegral_I _ m0]
          refine lintegral_congr fun ω => ?_
          have : ∀ η, I (hyb A B F ∅ ω η) = I (hyb A B F ∅ ω ω) := fun η => by
            simp only [hyb, Finset.notMem_empty, false_imp_iff, true_and]
          simp [this]
      _ ≤ _ := h1 F
      _ ≤ ∫⁻ ω, ∫⁻ η, I (occ A ω) * I (occ B η) ∂law w ∂law w := by
          refine lintegral_mono fun ω => lintegral_mono fun η => ?_
          rw [← I_and]
          refine I_mono ?_
          rintro ⟨S, T, ⟨h1, h2, h3, h4, -⟩, h6, h7⟩
          exact ⟨⟨S, h3, h6⟩, T, h4, fun e he => (h7 e he).1 (h2 he)⟩
      _ = _ := by
          have mB : Measurable fun η : Config d => I (occ B η) := measurable_I (ms_occ B)
          have mA : Measurable fun η : Config d => I (occ A η) := measurable_I (ms_occ A)
          simp_rw [lintegral_const_mul _ mB]
          rw [lintegral_mul_const _ mA, lintegral_I _ (ms_occ A), lintegral_I _ (ms_occ B)]
  have : {ω | dis A B ω} ⊆ ⋃ F : Finset (Bond d), {ω | hyb A B F ∅ ω ω} := by
    rintro ω ⟨S, T, h1, h2, h3, h4, h5⟩
    refine Set.mem_iUnion.2 ⟨S ∪ T, S, T, ⟨Finset.subset_union_left, Finset.subset_union_right,
      h2, h3, fun e a b => absurd b (Finset.disjoint_left.1 h1 a)⟩, h4, fun e he => by simp [h5 e he]⟩
  refine (measure_mono this).trans ?_
  rw [Directed.measure_iUnion]
  · exact iSup_le fin
  · intro F G
    refine ⟨F ∪ G, ?_, ?_⟩
    · rintro ω ⟨S, T, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨S, T, ⟨h1.trans Finset.subset_union_left, h2.trans Finset.subset_union_left, h3⟩, h4⟩
    · rintro ω ⟨S, T, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨S, T, ⟨h1.trans Finset.subset_union_right, h2.trans Finset.subset_union_right, h3⟩, h4⟩

/-- Three disjoint certificates. -/
def dis3 (A B C : Finset (Bond d) → Prop) (ω : Config d) : Prop :=
  ∃ S T U, Disjoint S T ∧ Disjoint S U ∧ Disjoint T U ∧ A S ∧ B T ∧ C U ∧
    (∀ e ∈ S, ω e = 1) ∧ (∀ e ∈ T, ω e = 1) ∧ ∀ e ∈ U, ω e = 1

lemma bk3 (w : Bond d → ℝ≥0) (A B C : Finset (Bond d) → Prop) :
    law w {ω | dis3 A B C ω} ≤
      law w {ω | occ A ω} * law w {ω | occ B ω} * law w {ω | occ C ω} := by
  classical
  let D : Finset (Bond d) → Prop := fun V => ∃ T U, T ⊆ V ∧ U ⊆ V ∧ Disjoint T U ∧ B T ∧ C U
  calc _ ≤ law w {ω | dis A D ω} := by
        refine measure_mono ?_
        rintro ω ⟨S, T, U, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        refine ⟨S, T ∪ U, Finset.disjoint_union_right.2 ⟨h1, h2⟩, h4,
          ⟨T, U, Finset.subset_union_left, Finset.subset_union_right, h3, h5, h6⟩, h7, fun e he => ?_⟩
        rcases Finset.mem_union.1 he with he | he
        · exact h8 e he
        · exact h9 e he
    _ ≤ _ := bk w A D
    _ ≤ law w {ω | occ A ω} * (law w {ω | occ B ω} * law w {ω | occ C ω}) := by
        refine mul_le_mul' le_rfl (le_trans (measure_mono ?_) (bk w B C))
        rintro ω ⟨V, ⟨T, U, h1, h2, h3, h4, h5⟩, h6⟩
        exact ⟨T, U, h3, h4, h5, fun e he => h6 e (h1 he), fun e he => h6 e (h2 he)⟩
    _ = _ := by rw [mul_assoc]

/-! ### Part I2: tree-graph moment bounds -/

/-- Among the marks in a cluster two split off last, along disjoint open bond sets. -/
lemma tree_split {ω : Config d} {ι : Type*} [Finite ι] (x : ι → Site d)
    (hx : ∀ i, x i ∈ cluster ω 0) {i₀ l₀ : ι} (h₀ : i₀ ≠ l₀) :
    ∃ i l, i ≠ l ∧ ∃ v, dis3 (fun S => x i ∈ cluster (ind S) v) (fun S => x l ∈ cluster (ind S) v)
      (fun S => v ∈ cluster (ind S) 0 ∧ ∀ k, k ≠ i → k ≠ l → x k ∈ cluster (ind S) 0) ω := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Site d → ℕ, ∀ y ∈ cluster ω 0, y ≠ 0 →
      ∃ z ∈ cluster ω 0, y ∈ neighbours ω z ∧ ρ z < ρ y := by
    refine ⟨fun y => sInf {n | y ∈ ball ω 0 n}, fun y hy hy0 => ?_⟩
    have hne : {n | y ∈ ball ω 0 n}.Nonempty := mem_cluster.1 hy
    have h1 : y ∈ ball ω 0 (sInf {n | y ∈ ball ω 0 n}) := Nat.sInf_mem hne
    set n := sInf {n | y ∈ ball ω 0 n} with hn
    cases h : n with
    | zero => rw [h] at h1; exact absurd h1 hy0
    | succ m =>
      rw [h] at h1
      rcases h1 with h1 | ⟨z, hz, hyz⟩
      · have : n ≤ m := Nat.sInf_le h1
        omega
      · refine ⟨z, ball_subset_cluster _ _ _ hz, hyz, ?_⟩
        have : sInf {n | z ∈ ball ω 0 n} ≤ m := Nat.sInf_le hz
        change sInf {n | z ∈ ball ω 0 n} < sInf {n | y ∈ ball ω 0 n}
        omega
  have hpar : ∀ y, ∃ z, (y ∈ cluster ω 0 → y ≠ 0 → z ∈ cluster ω 0 ∧ y ∈ neighbours ω z ∧ ρ z < ρ y) ∧
      (y = 0 → z = 0) := by
    intro y
    by_cases h : y ∈ cluster ω 0 ∧ y ≠ 0
    · obtain ⟨z, hz⟩ := hρ y h.1 h.2
      exact ⟨z, fun _ _ => hz, fun h' => absurd h' h.2⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h, fun _ => rfl⟩
  choose par hp hp0 using hpar
  have hpK : ∀ y ∈ cluster ω 0, par y ∈ cluster ω 0 := by
    intro y hy
    by_cases h : y = 0
    · rw [hp0 y h]; simp
    · exact (hp y hy h).1
  have hpρ : ∀ y ∈ cluster ω 0, ρ (par y) ≤ ρ y := by
    intro y hy
    by_cases h : y = 0
    · rw [hp0 y h, h]
    · exact (hp y hy h).2.2.le
  have itK : ∀ k, ∀ y ∈ cluster ω 0, par^[k] y ∈ cluster ω 0 := by
    intro k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih => intro y hy; rw [Function.iterate_succ_apply]; exact ih _ (hpK y hy)
  have itρ : ∀ k, ∀ y ∈ cluster ω 0, ρ (par^[k] y) ≤ ρ y := by
    intro k
    induction k with
    | zero => intro y _; exact le_rfl
    | succ k ih =>
      intro y hy; rw [Function.iterate_succ_apply]
      exact (ih _ (hpK y hy)).trans (hpρ y hy)
  let anc : Site d → Set (Site d) := fun y => {z | ∃ k, par^[k] y = z}
  have hroot : ∀ n, ∀ y ∈ cluster ω 0, ρ y ≤ n → (anc y).Finite ∧ (0 : Site d) ∈ anc y := by
    have h00 : ∀ y, y = 0 → (anc y).Finite ∧ (0 : Site d) ∈ anc y := by
      rintro y rfl
      have : ∀ k, par^[k] 0 = 0 := fun k => Function.iterate_fixed (hp0 0 rfl) k
      refine ⟨(Set.finite_singleton 0).subset ?_, 0, rfl⟩
      rintro z ⟨k, rfl⟩; exact this k
    intro n
    induction n with
    | zero =>
      intro y hy h
      refine h00 y (by_contra fun h' => ?_)
      have := (hp y hy h').2.2; omega
    | succ n ih =>
      intro y hy h
      by_cases h' : y = 0
      · exact h00 y h'
      have h1 := (hp y hy h').2.2
      obtain ⟨h2, k, h3⟩ := ih (par y) (hpK y hy) (by omega)
      refine ⟨(h2.insert y).subset ?_, k + 1, by rw [Function.iterate_succ_apply]; exact h3⟩
      rintro z ⟨k, rfl⟩
      cases k with
      | zero => exact Set.mem_insert _ _
      | succ k => exact Set.mem_insert_of_mem _ ⟨k, (Function.iterate_succ_apply _ _ _).symm⟩
  have hanc : ∀ y ∈ cluster ω 0, (anc y).Finite := fun y hy => (hroot _ y hy le_rfl).1
  have hanc0 : ∀ y ∈ cluster ω 0, (0 : Site d) ∈ anc y := fun y hy => (hroot _ y hy le_rfl).2
  -- the deepest common ancestor
  let s : Set (ι × ι × Site d) := {q | q.1 ≠ q.2.1 ∧ q.2.2 ∈ anc (x q.1) ∧ q.2.2 ∈ anc (x q.2.1)}
  have hs : s.Finite := by
    refine ((Set.finite_univ (α := ι)).prod ((Set.finite_univ (α := ι)).prod
      (Set.finite_iUnion fun i => hanc (x i) (hx i)))).subset ?_
    rintro ⟨i, l, v⟩ ⟨-, h2, -⟩
    exact ⟨trivial, trivial, Set.mem_iUnion.2 ⟨i, h2⟩⟩
  obtain ⟨⟨i, l, v⟩, ⟨hil, hvi, hvl⟩, hmax⟩ := Set.exists_max_image s (fun q => ρ q.2.2) hs
    ⟨(i₀, l₀, 0), h₀, hanc0 _ (hx _), hanc0 _ (hx _)⟩
  replace hil : i ≠ l := hil
  replace hvi : v ∈ anc (x i) := hvi
  replace hvl : v ∈ anc (x l) := hvl
  replace hmax : ∀ q ∈ s, ρ q.2.2 ≤ ρ v := hmax
  have hvK : v ∈ cluster ω 0 := by obtain ⟨k, hk⟩ := hvi; rw [← hk]; exact itK k _ (hx i)
  -- edges to parents
  let Es : Site d → Finset (Bond d) := fun y => if h : par y ≠ y then {bd (par y) y h} else ∅
  have hEs : ∀ e y, e ∈ Es y ↔ ∃ h : par y ≠ y, e = bd (par y) y h := by
    intro e y
    by_cases h : par y ≠ y
    · simp [Es, h]
    · have h' := not_not.1 h
      simp [Es, h']
  let St : Finset (Site d) → Finset (Bond d) := fun P => P.biUnion Es
  have hSt : ∀ P e, e ∈ St P ↔ ∃ y ∈ P, ∃ h : par y ≠ y, e = bd (par y) y h := fun P e => by
    simp only [St, Finset.mem_biUnion, hEs]
  have ne0 : ∀ y, par y ≠ y → y ≠ 0 := fun y h h' => h (by rw [hp0 y h', h'])
  have open_ : ∀ P : Finset (Site d), (∀ y ∈ P, y ∈ cluster ω 0) → ∀ e ∈ St P, ω e = 1 := by
    intro P hP e he
    obtain ⟨y, hy, h, rfl⟩ := (hSt P e).1 he
    obtain ⟨h1, h2⟩ := mem_nbr.1 (hp y (hP y hy) (ne0 y h)).2.1
    exact h2
  have disj : ∀ P Q : Finset (Site d), (∀ y ∈ P, y ∈ cluster ω 0) → (∀ y ∈ Q, y ∈ cluster ω 0) →
      Disjoint P Q → Disjoint (St P) (St Q) := by
    intro P Q hP hQ hPQ
    refine Finset.disjoint_left.2 fun e he he' => ?_
    obtain ⟨y, hy, h, rfl⟩ := (hSt P e).1 he
    obtain ⟨z, hz, h', e1⟩ := (hSt Q _).1 he'
    have h1 : y = par z ∨ y = z := mem_bd.1 (by rw [← e1]; simp)
    have h2 : z = par y ∨ z = y := mem_bd.1 (by rw [e1]; simp)
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · have h3 := (hp y (hP y hy) (ne0 y h)).2.2
        have h4 := (hp z (hQ z hz) (ne0 z h')).2.2
        rw [← h2] at h3; rw [← h1] at h4; omega
      · exact Finset.disjoint_left.1 hPQ hy (h2 ▸ hz)
    · exact Finset.disjoint_left.1 hPQ hy (h1 ▸ hz)
  have conn : ∀ (P : Finset (Site d)) u, u ∈ cluster ω 0 → ∀ k,
      (∀ j < k, par^[j] u ∈ P ∨ par (par^[j] u) = par^[j] u) → u ∈ cluster (ind (St P)) (par^[k] u) := by
    intro P u hu k
    induction k with
    | zero => intro _; exact self_mem_cluster _ _
    | succ k ih =>
      intro h
      have h1 := ih fun j hj => h j (by omega)
      rw [Function.iterate_succ_apply']
      set y := par^[k] u
      by_cases h2 : par y = y
      · rw [h2]; exact h1
      · have h3 : y ∈ P := (h k (by omega)).resolve_right h2
        refine cluster_trans (nbr_mem_cluster (self_mem_cluster _ _) (mem_nbr.2 ⟨h2, ?_⟩)) h1
        exact ind_eq_one.2 ((hSt P _).2 ⟨y, h3, h2, rfl⟩)
  -- the three vertex sets
  have fP : ∀ y ∈ cluster ω 0, {z | z ∈ anc y ∧ ρ v < ρ z}.Finite := fun y hy =>
    (hanc y hy).subset fun z hz => hz.1
  have fQ : (anc v ∪ ⋃ k, {z | (k ≠ i ∧ k ≠ l) ∧ z ∈ anc (x k)}).Finite :=
    (hanc v hvK).union (Set.finite_iUnion fun k => (hanc _ (hx k)).subset fun z hz => hz.2)
  have ancK : ∀ y ∈ cluster ω 0, ∀ z ∈ anc y, z ∈ cluster ω 0 := by
    rintro y hy z ⟨k, rfl⟩; exact itK k y hy
  have K1 : ∀ u ∈ cluster ω 0, ∀ h : {z | z ∈ anc u ∧ ρ v < ρ z}.Finite,
      ∀ y ∈ h.toFinset, y ∈ cluster ω 0 := by
    intro u hu h y hy
    exact ancK u hu y ((Set.Finite.mem_toFinset h).1 hy).1
  have K3 : ∀ y ∈ fQ.toFinset, y ∈ cluster ω 0 := by
    intro y hy
    rcases (Set.Finite.mem_toFinset _).1 hy with h | h
    · exact ancK v hvK y h
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
      exact ancK _ (hx k) y hk.2
  have disj13 : ∀ i l : ι, (∀ q ∈ s, ρ q.2.2 ≤ ρ v) → ∀ k, k ≠ i →
      ∀ y, y ∈ anc (x i) → ρ v < ρ y → y ∉ anc (x k) := by
    intro i l hm k hk y h1 h2 h3
    have := hm (i, k, y) ⟨hk.symm, h1, h3⟩
    simp only at this; omega
  have hm' : ∀ q ∈ s, ρ q.2.2 ≤ ρ v := fun q hq => hmax q hq
  have ancv : ∀ y ∈ anc v, ρ y ≤ ρ v := by rintro y ⟨k, rfl⟩; exact itρ k v hvK
  have C1 : ∀ u (hu : u ∈ cluster ω 0), v ∈ anc u →
      u ∈ cluster (ind (St (fP u hu).toFinset)) v := by
    intro u hu hv
    obtain ⟨k, rfl⟩ := hv
    refine conn _ u hu k fun j hj => ?_
    by_cases h : par (par^[j] u) = par^[j] u
    · exact Or.inr h
    · left
      rw [Set.Finite.mem_toFinset]
      refine ⟨⟨j, rfl⟩, ?_⟩
      have h1 := (hp _ (itK j u hu) (ne0 _ h)).2.2
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 + j := ⟨k - 1 - j, by omega⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply]
      exact lt_of_le_of_lt (itρ m _ (hpK _ (itK j u hu))) h1
  have C3 : ∀ u ∈ cluster ω 0, (∀ y ∈ anc u, y ∈ fQ.toFinset) →
      u ∈ cluster (ind (St fQ.toFinset)) 0 := by
    intro u hu h
    obtain ⟨k, hk⟩ := hanc0 u hu
    rw [← hk]
    exact conn _ u hu k fun j _ => Or.inl (h _ ⟨j, rfl⟩)
  refine ⟨i, l, hil, v, St (fP _ (hx i)).toFinset, St (fP _ (hx l)).toFinset, St fQ.toFinset,
    disj _ _ (K1 _ (hx i) _) (K1 _ (hx l) _) ?_, disj _ _ (K1 _ (hx i) _) K3 ?_,
    disj _ _ (K1 _ (hx l) _) K3 ?_, C1 _ (hx i) hvi, C1 _ (hx l) hvl, ⟨C3 v hvK ?_, ?_⟩,
    open_ _ (K1 _ (hx i) _), open_ _ (K1 _ (hx l) _), open_ _ K3⟩
  · refine Finset.disjoint_left.2 fun y h1 h2 => ?_
    rw [Set.Finite.mem_toFinset] at h1 h2
    exact disj13 i l hm' l hil.symm y h1.1 h1.2 h2.1
  · refine Finset.disjoint_left.2 fun y h1 h2 => ?_
    rw [Set.Finite.mem_toFinset] at h1 h2
    rcases h2 with h2 | h2
    · have := ancv y h2; have := h1.2; omega
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h2
      exact disj13 i l hm' k hk.1.1 y h1.1 h1.2 hk.2
  · refine Finset.disjoint_left.2 fun y h1 h2 => ?_
    rw [Set.Finite.mem_toFinset] at h1 h2
    rcases h2 with h2 | h2
    · have := ancv y h2; have := h1.2; omega
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h2
      exact disj13 l i hm' k hk.1.2 y h1.1 h1.2 hk.2
  · intro y hy; rw [Set.Finite.mem_toFinset]; exact Or.inl hy
  · intro k h1 h2
    refine C3 _ (hx k) fun y hy => ?_
    rw [Set.Finite.mem_toFinset]
    exact Or.inr (Set.mem_iUnion.2 ⟨k, ⟨h1, h2⟩, hy⟩)

/-- Moments of the cluster size. -/
def mom (J : Site d → ℝ≥0) (n : ℕ) : ℝ≥0∞ := ∫⁻ ω, vol (cluster ω 0) ^ n ∂tlaw J

lemma vol_pow (A : Set (Site d)) (n : ℕ) :
    vol A ^ n = ∑' x : Fin n → Site d, I (∀ i, x i ∈ A) := by
  induction n with
  | zero =>
    rw [pow_zero, tsum_eq_single (fun i => i.elim0) fun x hx => absurd (Subsingleton.elim _ _) hx]
    rw [I_true fun i => i.elim0]
  | succ n ih =>
    rw [pow_succ', ih, vol_eq_tsum, ← (Fin.consEquiv fun _ => Site d).tsum_eq,
      ENNReal.tsum_prod (f := fun a y => I (∀ i, (Fin.consEquiv fun _ => Site d) (a, y) i ∈ A)),
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun y => ?_
    rw [← I_and]
    refine I_congr ?_
    rw [Fin.forall_fin_succ]
    simp [Fin.consEquiv]

lemma ms_marks {n : ℕ} (x : Fin n → Site d) :
    MeasurableSet {ω : Config d | ∀ i, x i ∈ cluster ω 0} := by
  have : {ω : Config d | ∀ i, x i ∈ cluster ω 0} = ⋂ i, {ω | x i ∈ cluster ω 0} := by ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun i => ms_cluster 0 (x i)

lemma mom_eq (J : Site d → ℝ≥0) (n : ℕ) :
    mom J n = ∑' x : Fin n → Site d, tlaw J {ω | ∀ i, x i ∈ cluster ω 0} := by
  simp only [mom, vol_pow]
  rw [lintegral_tsum fun x => (measurable_I (ms_marks x)).aemeasurable]
  exact tsum_congr fun x => lintegral_I _ (ms_marks x)

lemma sum_tau (J : Site d → ℝ≥0) (v : Site d) : ∑' x, tlaw J {ω | x ∈ cluster ω v} = chi J := by
  rw [← lintegral_vol _ fun y => ms_cluster v y]
  exact lintegral_cluster J v (fun x => x) measurable_id

lemma exists_perm {n : ℕ} {i l : Fin (n + 2)} (h : i ≠ l) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ 0 = i ∧ σ 1 = l := by
  refine ⟨Equiv.swap 0 i * Equiv.swap 1 (Equiv.swap 0 i l), ?_, ?_⟩
  · have h1 : Equiv.swap 0 i l ≠ 0 := fun h' => by
      have := congrArg (Equiv.swap 0 i) h'
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact h this.symm
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) h1.symm, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

/-- One step of the tree-graph inequalities. -/
lemma mom_step (J : Site d → ℝ≥0) (n : ℕ) :
    mom J (n + 2) ≤ ((n + 2) ^ 2 : ℕ) * (chi J ^ 2 * mom J (n + 1)) := by
  classical
  let R : (Fin (n + 2) → Site d) → Fin (n + 2) → Fin (n + 2) → Site d → ℝ≥0∞ := fun x i l v =>
    tlaw J {ω | x i ∈ cluster ω v} * tlaw J {ω | x l ∈ cluster ω v} *
      tlaw J {ω | v ∈ cluster ω 0 ∧ ∀ k, k ≠ i → k ≠ l → x k ∈ cluster ω 0}
  have h1 : ∀ x : Fin (n + 2) → Site d, tlaw J {ω | ∀ i, x i ∈ cluster ω 0} ≤
      ∑ i, ∑ l, ∑' v, I (i ≠ l) * R x i l v := by
    intro x
    calc _ ≤ tlaw J (⋃ i, ⋃ l, ⋃ v, {ω | i ≠ l ∧
          dis3 (fun S => x i ∈ cluster (ind S) v) (fun S => x l ∈ cluster (ind S) v)
          (fun S => v ∈ cluster (ind S) 0 ∧ ∀ k, k ≠ i → k ≠ l → x k ∈ cluster (ind S) 0) ω}) := by
          refine measure_mono fun ω hω => ?_
          obtain ⟨i, l, h2, v, h3⟩ := tree_split x hω (show (0 : Fin (n + 2)) ≠ 1 by simp)
          exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨l, Set.mem_iUnion.2 ⟨v, h2, h3⟩⟩⟩
      _ ≤ _ := by
          refine (measure_iUnion_le _).trans ?_
          rw [tsum_fintype]
          refine Finset.sum_le_sum fun i _ => (measure_iUnion_le _).trans ?_
          rw [tsum_fintype]
          refine Finset.sum_le_sum fun l _ => (measure_iUnion_le _).trans ?_
          refine ENNReal.tsum_le_tsum fun v => ?_
          by_cases hil : i ≠ l
          · rw [I_true hil, one_mul]
            refine (measure_mono fun ω hω => hω.2).trans ((bk3 (bw J) _ _ _).trans ?_)
            refine mul_le_mul' (mul_le_mul' (measure_mono ?_) (measure_mono ?_)) (measure_mono ?_)
            · rintro ω ⟨S, h, hS⟩; exact cluster_mono (ind_le.2 hS) _ h
            · rintro ω ⟨S, h, hS⟩; exact cluster_mono (ind_le.2 hS) _ h
            · rintro ω ⟨S, h, hS⟩
              exact ⟨cluster_mono (ind_le.2 hS) _ h.1, fun k a b => cluster_mono (ind_le.2 hS) _ (h.2 k a b)⟩
          · have : {ω : Config d | i ≠ l ∧
              dis3 (fun S => x i ∈ cluster (ind S) v) (fun S => x l ∈ cluster (ind S) v)
              (fun S => v ∈ cluster (ind S) 0 ∧ ∀ k, k ≠ i → k ≠ l → x k ∈ cluster (ind S) 0) ω} = ∅ := by
              ext ω; simp [not_not.1 hil]
            rw [this]; simp
  have h2 : ∀ i l : Fin (n + 2), i ≠ l →
      ∑' x : Fin (n + 2) → Site d, ∑' v, R x i l v = chi J ^ 2 * mom J (n + 1) := by
    intro i l hil
    obtain ⟨σ, rfl, rfl⟩ := exists_perm hil
    rw [← (Equiv.arrowCongr σ (Equiv.refl (Site d))).tsum_eq,
      ← (Fin.consEquiv fun _ => Site d).tsum_eq,
      ENNReal.tsum_prod (f := fun a y => ∑' v, R (Equiv.arrowCongr σ (Equiv.refl (Site d))
        ((Fin.consEquiv fun _ => Site d) (a, y))) (σ 0) (σ 1) v)]
    have e : ∀ (a b : Site d) (z : Fin n → Site d) v, R (Equiv.arrowCongr σ (Equiv.refl (Site d))
        ((Fin.consEquiv fun _ => Site d) (a, (Fin.consEquiv fun _ => Site d) (b, z)))) (σ 0) (σ 1) v =
        tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} := by
      intro a b z v
      simp only [R]
      have e1 : ∀ j, (Equiv.arrowCongr σ (Equiv.refl (Site d))
        ((Fin.consEquiv fun _ => Site d) (a, (Fin.consEquiv fun _ => Site d) (b, z)))) (σ j) =
          (Fin.cons a (Fin.cons b z : Fin (n + 1) → Site d) : Fin (n + 2) → Site d) j := by
        intro j; simp [Fin.consEquiv]
      rw [e1, e1]
      refine congrArg₂ (· * ·) rfl (congrArg _ ?_)
      ext ω
      simp only [Set.mem_ofPred_eq]
      have e4 : (∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0) ↔
          (v ∈ cluster ω 0 ∧ ∀ j, z j ∈ cluster ω 0) := by
        rw [Fin.forall_fin_succ]; simp [Fin.consEquiv]
      rw [e4]
      refine and_congr Iff.rfl ?_
      rw [← σ.forall_congr_right, Fin.forall_fin_succ, Fin.forall_fin_succ]
      simp only [e1, σ.injective.ne_iff]
      constructor
      · intro h j
        exact h.2.2 j (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      · intro h
        exact ⟨fun h' => absurd rfl h', fun _ h' => absurd rfl h', fun j _ _ => h j⟩
    have e2 : ∀ a : Site d, ∑' y : Fin (n + 1) → Site d, ∑' v,
        R (Equiv.arrowCongr σ (Equiv.refl (Site d)) ((Fin.consEquiv fun _ => Site d) (a, y)))
          (σ 0) (σ 1) v = ∑' b, ∑' (z : Fin n → Site d), ∑' v, tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} := by
      intro a
      rw [← (Fin.consEquiv fun _ => Site d).tsum_eq,
        ENNReal.tsum_prod (f := fun b z => ∑' v, R (Equiv.arrowCongr σ (Equiv.refl (Site d))
          ((Fin.consEquiv fun _ => Site d) (a, (Fin.consEquiv fun _ => Site d) (b, z)))) (σ 0) (σ 1) v)]
      simp only [e]
    simp only [e2]
    have e3 : ∑' a, ∑' b, ∑' (z : Fin n → Site d), ∑' v,
        tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} =
        ∑' v, ∑' (z : Fin n → Site d), ∑' a, ∑' b,
        tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} := by
      have s1 : ∀ a b, ∑' (z : Fin n → Site d), ∑' v,
          tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} =
          ∑' v, ∑' (z : Fin n → Site d),
          tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} := fun a b =>
        ENNReal.tsum_comm
      simp only [s1]
      have s2 : ∀ a, ∑' b, ∑' v, ∑' (z : Fin n → Site d),
          tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} =
          ∑' v, ∑' (z : Fin n → Site d), ∑' b,
          tlaw J {ω | a ∈ cluster ω v} * tlaw J {ω | b ∈ cluster ω v} *
          tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈ cluster ω 0} := fun a => by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun v => ENNReal.tsum_comm
      simp only [s2]
      rw [ENNReal.tsum_comm]; exact tsum_congr fun v => ENNReal.tsum_comm
    rw [e3]
    simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sum_tau,
      ENNReal.tsum_mul_left]
    rw [mom_eq, ← (Fin.consEquiv fun _ => Site d).tsum_eq,
      ENNReal.tsum_prod (f := fun v z => tlaw J {ω | ∀ i, (Fin.consEquiv fun _ => Site d) (v, z) i ∈
        cluster ω 0}), pow_two]
  rw [mom_eq]
  calc _ ≤ ∑' x : Fin (n + 2) → Site d, ∑ i, ∑ l, ∑' v, I (i ≠ l) * R x i l v :=
        ENNReal.tsum_le_tsum h1
    _ = ∑ i, ∑ l, ∑' x : Fin (n + 2) → Site d, ∑' v, I (i ≠ l) * R x i l v := by
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i _ => Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ _i : Fin (n + 2), ∑ _l : Fin (n + 2), chi J ^ 2 * mom J (n + 1) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
        by_cases hil : i ≠ l
        · simp_rw [I_true hil, one_mul]; exact (h2 i l hil).le
        · simp [I_false hil]
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ### Part J: finite differences -/

lemma cluster_fin {ω : Config d} {x a : Site d} (h : a ∈ cluster ω x) :
    ∃ F : Finset (Bond d), a ∈ cluster (mask F ω) x := by
  obtain ⟨n, hn⟩ := mem_cluster.1 h
  obtain ⟨Γ, h1, h2⟩ := mem_ball_iff_wit.1 hn
  refine ⟨Γ, cluster_mono (ind_le.2 fun e he => ?_) x (ball_subset_cluster _ _ _ h1.1)⟩
  rw [mask_apply_of_mem (by simpa using he)]; exact h2 e he

/-- Positive association of a finitely certified increasing event and an increasing function. -/
lemma harris_event (w : Bond d → ℝ≥0) {p : Config d → Prop} (hp : MeasurableSet {ω | p ω})
    (hmono : ∀ ω η, ω ≤ η → p ω → p η) (hfin : ∀ ω, p ω → ∃ F : Finset (Bond d), p (mask F ω))
    {g : Config d → ℝ≥0∞} (hg : Measurable g) (hm : Monotone g) :
    law w {ω | p ω} * ∫⁻ ω, g ω ∂law w ≤ ∫⁻ ω, I (p ω) * g ω ∂law w := by
  classical
  have msF : ∀ F : Finset (Bond d), MeasurableSet {ω | p (mask F ω)} := fun F =>
    measurable_mask _ hp
  have h1 : {ω | p ω} = ⋃ F : Finset (Bond d), {ω | p (mask F ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨hfin ω, fun ⟨F, h⟩ => hmono _ _ (mask_le _ _) h⟩
  rw [h1, Directed.measure_iUnion, ENNReal.iSup_mul]
  · refine iSup_le fun F => ?_
    rw [← lintegral_I _ (msF F)]
    refine (harris_mono_fin w F (measurable_I (msF F)) hg
      (fun ω η h => I_mono (hmono _ _ (mask_mono _ h))) hm
      (fun ω => by rw [mask_mask, Set.inter_self])).trans ?_
    exact lintegral_mono fun ω => mul_le_mul' (I_mono (hmono _ _ (mask_le _ _))) le_rfl
  · intro F G
    refine ⟨F ∪ G, fun ω h => hmono _ _ (mask_subset ?_ ω) h, fun ω h => hmono _ _ (mask_subset ?_ ω) h⟩
    · simp
    · simp

lemma harris_one (J : Site d → ℝ≥0) (a z : Site d) (p : ℕ) :
    tlaw J {ω | a ∈ cluster ω 0} * mom J p ≤
      ∫⁻ ω, I (a ∈ cluster ω 0) * vol (cluster ω z) ^ p ∂tlaw J := by
  rw [mom, ← lintegral_cluster J z (fun v => v ^ p) (measurable_id.pow_const p)]
  exact harris_event _ (ms_cluster 0 a) (fun ω η h h1 => cluster_mono h 0 h1)
    (fun ω h => cluster_fin h) ((measurable_vol_cluster z).pow_const p)
    fun ω η h => pow_le_pow_left₀ zero_le (mono_vol_cluster z h) p

lemma harris_two (J : Site d → ℝ≥0) (a z : Site d) (p : ℕ) :
    (∑' b, tlaw J {ω | a ∈ cluster ω 0 ∧ b ∈ cluster ω 0}) * mom J p ≤
      ∫⁻ ω, I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ p) ∂tlaw J := by
  classical
  have ms : ∀ b, MeasurableSet {ω : Config d | a ∈ cluster ω 0 ∧ b ∈ cluster ω 0} := fun b =>
    (ms_cluster 0 a).inter (ms_cluster 0 b)
  have mv : Measurable fun ω : Config d => vol (cluster ω z) ^ p :=
    (measurable_vol_cluster z).pow_const p
  have m : ∀ b, Measurable fun ω : Config d =>
      I (a ∈ cluster ω 0 ∧ b ∈ cluster ω 0) * vol (cluster ω z) ^ p := fun b =>
    (measurable_I (ms b)).mul mv
  have e : ∀ ω : Config d, I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ p) =
      ∑' b, I (a ∈ cluster ω 0 ∧ b ∈ cluster ω 0) * vol (cluster ω z) ^ p := by
    intro ω
    simp_rw [I_and]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← vol_eq_tsum, mul_assoc]
  simp_rw [e]
  rw [lintegral_tsum fun b => (m b).aemeasurable, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun b => ?_
  rw [mom, ← lintegral_cluster J z (fun v => v ^ p) (measurable_id.pow_const p)]
  refine harris_event _ (ms b) (fun ω η h h1 => ⟨cluster_mono h 0 h1.1, cluster_mono h 0 h1.2⟩)
    (fun ω h => ?_) mv fun ω η h => pow_le_pow_left₀ zero_le (mono_vol_cluster z h) p
  obtain ⟨F, hF⟩ := cluster_fin h.1
  obtain ⟨G, hG⟩ := cluster_fin h.2
  exact ⟨F ∪ G, cluster_mono (mask_subset (by simp) ω) 0 hF,
    cluster_mono (mask_subset (by simp) ω) 0 hG⟩

/-- Exploration of the origin cluster inside one graph. -/
lemma off_decouple {J : Site d → ℝ≥0} (H : Site d → ℝ≥0) (hJ : chi J ≠ ⊤)
    {ψ Φ : ℝ≥0∞ → ℝ≥0∞} (hψ : Measurable ψ) (hΦ : Measurable Φ) (hΦm : Monotone Φ) :
    ∫⁻ ω, ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (ψ (vol (cluster ω 0)) * Φ (vol (cluster ω z)))) ∂tlaw J ≤
      (∫⁻ ω, ψ (vol (cluster ω 0)) * vol (cluster ω 0) ∂tlaw J) * tot H *
        ∫⁻ ω, Φ (vol (cluster ω 0)) ∂tlaw J := by
  have hfin : ∀ᵐ ω ∂tlaw J, (cluster ω 0).Finite := by
    filter_upwards [ae_lt_top (measurable_vol_cluster 0) hJ] with ω hω
    exact finite_of_vol hω.ne
  set M := ∫⁻ ω, Φ (vol (cluster ω 0)) ∂tlaw J
  let t : Finset (Site d) → Site d → Site d → Config d → ℝ≥0∞ := fun B a z ω =>
    ψ (vol (B : Set (Site d))) * I (a ∈ B ∧ z ∉ B) * H (z - a) *
      (I (cluster ω 0 = (B : Set (Site d))) *
        Φ (vol (cluster (mask (touch (B : Set (Site d)))ᶜ ω) z)))
  have m0 : ∀ B : Finset (Site d), Measurable fun ω : Config d =>
      I (cluster ω 0 = (B : Set (Site d))) := fun B =>
    measurable_I (ms_set_eq (fun y => ms_cluster 0 y) _)
  have m1 : ∀ (B : Finset (Site d)) z, Measurable fun ω : Config d =>
      Φ (vol (cluster (mask (touch (B : Set (Site d)))ᶜ ω) z)) := fun B z =>
    hΦ.comp ((measurable_vol_cluster z).comp (measurable_mask _))
  have m2 : ∀ (B : Finset (Site d)) z, Measurable fun ω : Config d =>
      I (cluster ω 0 = (B : Set (Site d))) *
        Φ (vol (cluster (mask (touch (B : Set (Site d)))ᶜ ω) z)) := fun B z => (m0 B).mul (m1 B z)
  have mt : ∀ B a z, Measurable (t B a z) := fun B a z => (m2 B z).const_mul _
  have h1 : ∀ᵐ ω ∂tlaw J, ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (ψ (vol (cluster ω 0)) * Φ (vol (cluster ω z)))) = ∑' B, ∑' a, ∑' z, t B a z ω := by
    filter_upwards [hfin] with ω hω
    have e : ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (ψ (vol (cluster ω 0)) * Φ (vol (cluster ω z)))) =
        ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (ψ (vol (cluster ω 0)) * Φ (vol (cluster (mask (touch (cluster ω 0))ᶜ ω) z)))) := by
      refine tsum_congr fun a => tsum_congr fun z => ?_
      by_cases h : a ∈ cluster ω 0 ∧ z ∉ cluster ω 0
      · rw [cluster_off h.2]
      · simp [I_false h]
    rw [e, I_finset_sum hω (fun A => ∑' a, ∑' z, I (a ∈ A ∧ z ∉ A) * (H (z - a) *
      (ψ (vol A) * Φ (vol (cluster (mask (touch A)ᶜ ω) z)))))]
    refine tsum_congr fun B => ?_
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun a => tsum_congr fun z => ?_
    simp only [t, Finset.mem_coe]; ring
  rw [lintegral_congr_ae h1, lintegral_tsum fun B => (Measurable.tsum fun a =>
    Measurable.tsum fun z => mt B a z).aemeasurable]
  have h2 : ∀ B a z, ∫⁻ ω, t B a z ω ∂tlaw J ≤ ψ (vol (B : Set (Site d))) * I (a ∈ B ∧ z ∉ B) *
      H (z - a) * (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * M) := by
    intro B a z
    simp only [t]
    rw [lintegral_const_mul _ (m2 B z), lintegral_mul_indep (touch (B : Set (Site d))) _ (m0 B)
      (m1 B z) (fun ω => I_congr cluster_eq_iff_mask) (fun ω => by rw [mask_mask, Set.inter_self]),
      lintegral_I _ (ms_set_eq (fun y => ms_cluster 0 y) _)]
    refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
    rw [show M = ∫⁻ ω, Φ (vol (cluster ω z)) ∂tlaw J from (lintegral_cluster J z Φ hΦ).symm]
    exact lintegral_mono fun ω => hΦm (mono_vol_cluster z (mask_le _ ω))
  calc _ ≤ ∑' B : Finset (Site d), ∑' a, ∑' z, ψ (vol (B : Set (Site d))) * I (a ∈ B ∧ z ∉ B) *
      H (z - a) * (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * M) := by
        refine ENNReal.tsum_le_tsum fun B => ?_
        rw [lintegral_tsum fun a => (Measurable.tsum fun z => mt B a z).aemeasurable]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [lintegral_tsum fun z => (mt B a z).aemeasurable]
        exact ENNReal.tsum_le_tsum fun z => h2 B a z
    _ ≤ ∑' B : Finset (Site d), tlaw J {ω | cluster ω 0 = (B : Set (Site d))} *
        (ψ (vol (B : Set (Site d))) * vol (B : Set (Site d))) * (tot H * M) := by
        refine ENNReal.tsum_le_tsum fun B => ?_
        have e : tlaw J {ω | cluster ω 0 = (B : Set (Site d))} *
            (ψ (vol (B : Set (Site d))) * vol (B : Set (Site d))) * (tot H * M) =
            ψ (vol (B : Set (Site d))) * (vol (B : Set (Site d)) *
              (tot H * (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * M))) := by ring
        rw [e, vol_eq_tsum (B : Set (Site d)), ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun a => ?_
        rw [← tsum_sub H a, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left,
          ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun z => ?_
        calc _ ≤ ψ (∑' y, I (y ∈ (B : Set (Site d)))) * I (a ∈ B) * H (z - a) *
              (tlaw J {ω | cluster ω 0 = (B : Set (Site d))} * M) := by
              gcongr; exact I_mono fun h => h.1
          _ = _ := by simp only [Finset.mem_coe]; ring
    _ = (∫⁻ ω, ∑' B : Finset (Site d), I (cluster ω 0 = (B : Set (Site d))) *
          (ψ (vol (B : Set (Site d))) * vol (B : Set (Site d))) ∂tlaw J) * (tot H * M) := by
        rw [ENNReal.tsum_mul_right, lintegral_tsum fun B => ((m0 B).mul_const _).aemeasurable]
        congr 1
        refine tsum_congr fun B => ?_
        rw [lintegral_mul_const _ (m0 B), lintegral_I _ (ms_set_eq (fun y => ms_cluster 0 y) _)]
    _ ≤ _ := by
        rw [← mul_assoc]
        gcongr with ω
        exact I_finset_sum_le _ (fun A => ψ (vol A) * vol A)

/-- The cluster of `y` is joined directly to the origin cluster by a bond of the second graph. -/
def att (ω : Config d) (y : Site d) (η : Config d) : Prop :=
  ∃ a ∈ cluster ω 0, ∃ z ∈ cluster ω y, z ∈ neighbours η a

lemma ms_att (ω : Config d) (y : Site d) : MeasurableSet {η | att ω y η} := by
  have : {η | att ω y η} = ⋃ a ∈ cluster ω 0, ⋃ z ∈ cluster ω y, {η | z ∈ neighbours η a} := by
    ext η; simp [att]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ =>
    MeasurableSet.biUnion (Set.to_countable _) fun z _ => ms_nbr a z

lemma btw_le_att {H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h) {ω : Config d}
    {y : Site d} (hy : y ∉ cluster ω 0) : btw H (cluster ω 0) (cluster ω y) ≤
      tlaw H {η | att ω y η} + h * vol (cluster ω 0) * vol (cluster ω y) *
        btw H (cluster ω 0) (cluster ω y) := by
  have hdis : Disjoint (cluster ω 0) (cluster ω y) := Set.disjoint_left.2 fun x h1 h2 =>
    hy (cluster_trans h1 (cluster_symm h2))
  set b := btw H (cluster ω 0) (cluster ω y) with hb
  have h1 := no_edge_btw hH hdis
  rw [← hb] at h1
  set N := {η : Config d | ∀ a ∈ cluster ω 0, ∀ z ∈ cluster ω y, z ∉ neighbours η a}
  have h2 : 1 ≤ tlaw H N + tlaw H {η | att ω y η} := by
    rw [← measure_univ (μ := tlaw H)]
    refine le_trans (measure_mono fun η _ => ?_) (measure_union_le _ _)
    by_cases h3 : att ω y η
    · exact Or.inr h3
    · left; intro a ha z hz hn; exact h3 ⟨a, ha, z, hz, hn⟩
  have h3 : b ≤ h * vol (cluster ω 0) * vol (cluster ω y) := by
    rw [hb, btw, mul_assoc, vol_eq_tsum (cluster ω 0), vol_eq_tsum (cluster ω y),
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [I_and, mul_comm]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (hh _)) le_rfl
  have h4 : tlaw H N + b ≤ tlaw H N + (tlaw H {η | att ω y η} + b ^ 2 / 2) := by
    refine h1.trans ?_
    rw [← add_assoc]; gcongr
  have h5 := (ENNReal.add_le_add_iff_left (measure_ne_top _ _)).1 h4
  refine h5.trans (add_le_add le_rfl ?_)
  calc b ^ 2 / 2 ≤ b ^ 2 := ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (by norm_num))
    _ = b * b := pow_two b
    _ ≤ _ := by gcongr

lemma att_mem {ω η : Config d} {y : Site d} (h : att ω y η) : y ∈ cluster (ω ⊔ η) 0 := by
  obtain ⟨a, ha, z, hz, hn⟩ := h
  exact cluster_trans (nbr_mem_cluster (cluster_mono le_sup_left 0 ha) (nbr_mono le_sup_right a hn))
    (cluster_mono le_sup_left z (cluster_symm hz))

lemma grow (ω η : Config d) : vol (cluster ω 0) + ∑' y, I (y ∉ cluster ω 0 ∧ att ω y η) ≤
    vol (cluster (ω ⊔ η) 0) := by
  rw [vol_eq_tsum, vol_eq_tsum, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases h : y ∈ cluster ω 0
  · rw [I_true h, I_false fun h' => h'.1 h, I_true (cluster_mono le_sup_left 0 h), add_zero]
  · rw [I_false h, zero_add]
    exact I_mono fun h' => att_mem h'.2

lemma grow_sq (ω η : Config d) : vol (cluster ω 0) ^ 2 +
    ∑' y, I (y ∉ cluster ω 0 ∧ att ω y η) * (2 * vol (cluster ω 0) + vol (cluster ω y)) ≤
    vol (cluster (ω ⊔ η) 0) ^ 2 := by
  set k := vol (cluster ω 0)
  set t := ∑' y, I (y ∉ cluster ω 0 ∧ att ω y η) with ht
  have h1 : ∑' y, I (y ∉ cluster ω 0 ∧ att ω y η) * vol (cluster ω y) ≤ t * t := by
    rw [ht, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases h : y ∉ cluster ω 0 ∧ att ω y η
    · refine mul_le_mul' le_rfl ?_
      rw [vol_eq_tsum]
      refine ENNReal.tsum_le_tsum fun x => I_mono fun hx => ⟨fun h' => h.1 ?_, ?_⟩
      · exact cluster_trans h' (cluster_symm hx)
      · have := h.2
        rw [att, cluster_eq hx]; exact this
    · rw [I_false h]; simp
  calc _ = k ^ 2 + (2 * k * t + ∑' y, I (y ∉ cluster ω 0 ∧ att ω y η) * vol (cluster ω y)) := by
        simp_rw [mul_add]
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ← ht]; ring
    _ ≤ k ^ 2 + (2 * k * t + t * t) := by gcongr
    _ = (k + t) ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ zero_le (grow ω η) 2

lemma reorg (H : Site d → ℝ≥0) (ω : Config d) (W : ℝ≥0∞ → ℝ≥0∞) :
    ∑' y, I (y ∉ cluster ω 0) * (W (vol (cluster ω y)) * btw H (cluster ω 0) (cluster ω y)) =
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
        (H (z - a) * (vol (cluster ω z) * W (vol (cluster ω z)))) := by
  have h1 : ∀ y a z, I (y ∉ cluster ω 0) * (W (vol (cluster ω y)) *
      (I (a ∈ cluster ω 0 ∧ z ∈ cluster ω y) * H (z - a))) =
      I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) * (I (y ∈ cluster ω z) *
        W (vol (cluster ω z)))) := by
    intro y a z
    by_cases h : z ∈ cluster ω y
    · have h2 : y ∈ cluster ω z := cluster_symm h
      have h3 : (y ∉ cluster ω 0) ↔ z ∉ cluster ω 0 :=
        not_congr ⟨fun h' => cluster_trans h' h, fun h' => cluster_trans h' h2⟩
      rw [I_congr h3, I_and, I_and, I_true h, I_true h2, cluster_eq h]; ring
    · have h2 : y ∉ cluster ω z := fun h' => h (cluster_symm h')
      have h3 : ¬ (a ∈ cluster ω 0 ∧ z ∈ cluster ω y) := fun h' => h h'.2
      rw [I_false h2, I_false h3]; simp
  calc _ = ∑' y, ∑' a, ∑' z, I (y ∉ cluster ω 0) * (W (vol (cluster ω y)) *
      (I (a ∈ cluster ω 0 ∧ z ∈ cluster ω y) * H (z - a))) := by
        simp only [btw, ENNReal.tsum_mul_left]
    _ = ∑' a, ∑' z, ∑' y, I (y ∉ cluster ω 0) * (W (vol (cluster ω y)) *
      (I (a ∈ cluster ω 0 ∧ z ∈ cluster ω y) * H (z - a))) := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun a => ENNReal.tsum_comm
    _ = _ := by
        refine tsum_congr fun a => tsum_congr fun z => ?_
        simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← vol_eq_tsum]

/-- Pointwise second-order lower bound for the attached volume. -/
lemma attach_point {H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h) (ω : Config d)
    (W : ℝ≥0∞ → ℝ≥0∞) :
    ∑' a, ∑' z, I (a ∈ cluster ω 0) * (H (z - a) * (vol (cluster ω z) * W (vol (cluster ω z)))) ≤
      ∑' y, I (y ∉ cluster ω 0) * (W (vol (cluster ω y)) * tlaw H {η | att ω y η}) +
      h * (vol (cluster ω 0) ^ 3 * W (vol (cluster ω 0))) +
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) * (vol (cluster ω z) *
        (h * vol (cluster ω 0) * (vol (cluster ω z) * W (vol (cluster ω z)))))) := by
  set k := vol (cluster ω 0)
  have h1 : ∑' a, ∑' z, I (a ∈ cluster ω 0) * (H (z - a) *
      (vol (cluster ω z) * W (vol (cluster ω z)))) =
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
        (vol (cluster ω z) * W (vol (cluster ω z)))) +
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∈ cluster ω 0) * (H (z - a) *
        (vol (cluster ω z) * W (vol (cluster ω z)))) := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun z => ?_
    rw [← add_mul]
    congr 1
    by_cases hz : z ∈ cluster ω 0 <;> by_cases ha : a ∈ cluster ω 0 <;> simp [I, ha, hz]
  have h2 : ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∈ cluster ω 0) * (H (z - a) *
        (vol (cluster ω z) * W (vol (cluster ω z)))) ≤ h * (k ^ 3 * W k) := by
    calc _ ≤ ∑' a, ∑' z, I (a ∈ cluster ω 0) * (I (z ∈ cluster ω 0) * (h * (k * W k))) := by
          refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun z => ?_
          rw [I_and, mul_assoc]
          by_cases hz : z ∈ cluster ω 0
          · rw [cluster_eq hz]; gcongr; exact hh _
          · simp [I_false hz]
      _ = _ := by
          simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← vol_eq_tsum]; ring
  have h3 : ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
        (vol (cluster ω z) * W (vol (cluster ω z)))) ≤
      ∑' y, I (y ∉ cluster ω 0) * (W (vol (cluster ω y)) * tlaw H {η | att ω y η}) +
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) * (vol (cluster ω z) *
        (h * k * (vol (cluster ω z) * W (vol (cluster ω z)))))) := by
    rw [← reorg, ← reorg H ω (fun v => h * k * (v * W v)), ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun y => ?_
    by_cases hy : y ∈ cluster ω 0
    · rw [I_false fun h' => h' hy]; simp
    · rw [← mul_add]
      refine mul_le_mul' le_rfl ?_
      calc _ ≤ _ := mul_le_mul' le_rfl (btw_le_att hH hh hy)
        _ = _ := by ring
  rw [h1]
  calc _ ≤ _ := add_le_add h3 h2
    _ = _ := by ring

lemma lintegral_grow {J H : Site d → ℝ≥0} {f : ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (vol (cluster ω 0)) ∂tlaw (J + H) =
      ∫⁻ ω, ∫⁻ η, f (vol (cluster (ω ⊔ η) 0)) ∂tlaw H ∂tlaw J := by
  rw [show tlaw (J + H) = law (bw J + bw H) by rw [← bw_add]]
  exact lintegral_add _ _ (hf.comp (measurable_vol_cluster 0))

/-- First moment lower bound. -/
lemma diff_one {J H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h) (hJ : chi J ≠ ⊤) :
    chi J + tot H * chi J ^ 2 ≤
      chi (J + H) + h * mom J 3 + h * tot H * mom J 2 ^ 2 := by
  have mv : ∀ z, Measurable fun ω : Config d => vol (cluster ω z) := measurable_vol_cluster
  have mI : ∀ a : Site d, Measurable fun ω : Config d => I (a ∈ cluster ω 0) := fun a =>
    measurable_I (ms_cluster 0 a)
  have mI2 : ∀ a z : Site d, Measurable fun ω : Config d =>
      I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) := fun a z =>
    measurable_I ((ms_cluster 0 a).inter (ms_cluster 0 z).compl)
  have mom1 : mom J 1 = chi J := by simp [mom, chi]
  -- linear term
  have mL : ∀ a z, Measurable fun ω : Config d =>
      I (a ∈ cluster ω 0) * (H (z - a) * (vol (cluster ω z) * 1)) := fun a z =>
    (mI a).mul (((mv z).mul_const _).const_mul _)
  have mLL : Measurable fun ω : Config d => ∑' a, ∑' z,
      I (a ∈ cluster ω 0) * (H (z - a) * (vol (cluster ω z) * 1)) :=
    Measurable.tsum fun a => Measurable.tsum fun z => mL a z
  have L : tot H * chi J ^ 2 ≤ ∫⁻ ω, ∑' a, ∑' z,
      I (a ∈ cluster ω 0) * (H (z - a) * (vol (cluster ω z) * 1)) ∂tlaw J := by
    rw [lintegral_tsum fun a => (Measurable.tsum fun z => mL a z).aemeasurable, pow_two]
    nth_rw 1 [← sum_tau J 0]
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [lintegral_tsum fun z => (mL a z).aemeasurable, ← tsum_sub H a, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have h1 := harris_one J a z 1
    have m1 : Measurable fun ω : Config d => I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 1 :=
      (mI a).mul ((mv z).pow_const 1)
    calc _ ≤ H (z - a) * ∫⁻ ω, I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 1 ∂tlaw J := by
          rw [mom1] at h1; exact mul_le_mul' le_rfl h1
      _ = _ := by
          rw [← lintegral_const_mul _ m1]
          exact lintegral_congr fun ω => by ring
  -- quadratic term
  have mQ : ∀ a z, Measurable fun ω : Config d => I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
      (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 2)) := fun a z =>
    (mI2 a z).mul ((((mv 0).const_mul _).mul ((mv z).pow_const 2)).const_mul _)
  have Q : ∫⁻ ω, ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (h * vol (cluster ω 0) * vol (cluster ω z) ^ 2)) ∂tlaw J ≤ h * tot H * mom J 2 ^ 2 := by
    refine (off_decouple H hJ (ψ := fun v => h * v) (Φ := fun v => v ^ 2)
      (measurable_id.const_mul _) (measurable_id.pow_const 2)
      (fun a b hab => pow_le_pow_left₀ zero_le hab 2)).trans (le_of_eq ?_)
    have : ∫⁻ ω, h * vol (cluster ω 0) * vol (cluster ω 0) ∂tlaw J = h * mom J 2 := by
      rw [mom, ← lintegral_const_mul _ ((mv 0).pow_const 2)]
      exact lintegral_congr fun ω => by ring
    rw [this, ← mom]; ring
  have mQQ : Measurable fun ω : Config d => ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
      (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 2)) :=
    Measurable.tsum fun a => Measurable.tsum fun z => mQ a z
  have m3 : Measurable fun ω : Config d => (h : ℝ≥0∞) * vol (cluster ω 0) ^ 3 :=
    ((mv 0).pow_const 3).const_mul _
  have pt : ∀ ω : Config d, vol (cluster ω 0) + ∑' a, ∑' z,
      I (a ∈ cluster ω 0) * (H (z - a) * (vol (cluster ω z) * 1)) ≤
      ∫⁻ η, vol (cluster (ω ⊔ η) 0) ∂tlaw H + (h * vol (cluster ω 0) ^ 3 +
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
        (h * vol (cluster ω 0) * vol (cluster ω z) ^ 2))) := by
    intro ω
    have h1 := attach_point hH hh ω (fun _ => 1)
    have ma : ∀ y, MeasurableSet {η : Config d | y ∉ cluster ω 0 ∧ att ω y η} := fun y =>
      (MeasurableSet.const _).inter (ms_att ω y)
    have mt : Measurable fun η : Config d => ∑' y, I (y ∉ cluster ω 0 ∧ att ω y η) :=
      Measurable.tsum fun y => measurable_I (ma y)
    have h2 : vol (cluster ω 0) + ∑' y, I (y ∉ cluster ω 0) * (1 * tlaw H {η | att ω y η}) ≤
        ∫⁻ η, vol (cluster (ω ⊔ η) 0) ∂tlaw H := by
      refine le_trans (le_of_eq ?_) (lintegral_mono fun η => grow ω η)
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum fun y => (measurable_I (ma y)).aemeasurable]
      congr 1
      refine tsum_congr fun y => ?_
      simp_rw [I_and]
      rw [lintegral_const_mul _ (measurable_I (ms_att ω y)), lintegral_I _ (ms_att ω y), one_mul]
    calc _ ≤ vol (cluster ω 0) + _ := add_le_add le_rfl h1
      _ = (vol (cluster ω 0) + ∑' y, I (y ∉ cluster ω 0) * (1 * tlaw H {η | att ω y η})) +
          (h * (vol (cluster ω 0) ^ 3 * 1) + ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
            (H (z - a) * (vol (cluster ω z) * (h * vol (cluster ω 0) *
              (vol (cluster ω z) * 1))))) := by ring
      _ ≤ _ := by
          refine add_le_add h2 (add_le_add (by rw [mul_one]) (le_of_eq ?_))
          exact tsum_congr fun a => tsum_congr fun z => by ring
  calc _ ≤ chi J + _ := add_le_add le_rfl L
    _ = ∫⁻ ω, (vol (cluster ω 0) + ∑' a, ∑' z,
      I (a ∈ cluster ω 0) * (H (z - a) * (vol (cluster ω z) * 1))) ∂tlaw J := by
        rw [lintegral_add_left (mv 0)]; rfl
    _ ≤ _ := lintegral_mono pt
    _ = chi (J + H) + (h * mom J 3 + ∫⁻ ω, ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
          (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 2)) ∂tlaw J) := by
        have m5 : Measurable fun ω : Config d => (h : ℝ≥0∞) * vol (cluster ω 0) ^ 3 +
          ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
            (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 2)) := m3.add mQQ
        rw [lintegral_add_right _ m5, lintegral_add_left m3,
          lintegral_const_mul _ ((mv 0).pow_const 3), ← mom]
        congr 1
        exact (lintegral_grow (f := fun v => v) measurable_id).symm
    _ ≤ _ := by rw [add_assoc]; gcongr

/-- Second moment lower bound. -/
lemma diff_two {J H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h) (hJ : chi J ≠ ⊤) :
    mom J 2 + 3 * tot H * chi J * mom J 2 ≤
      mom (J + H) 2 + 3 * h * mom J 4 + 3 * h * tot H * mom J 2 * mom J 3 := by
  have mv : ∀ z, Measurable fun ω : Config d => vol (cluster ω z) := measurable_vol_cluster
  have mI : ∀ a : Site d, Measurable fun ω : Config d => I (a ∈ cluster ω 0) := fun a =>
    measurable_I (ms_cluster 0 a)
  have mI2 : ∀ a z : Site d, Measurable fun ω : Config d =>
      I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) := fun a z =>
    measurable_I ((ms_cluster 0 a).inter (ms_cluster 0 z).compl)
  have mom1 : mom J 1 = chi J := by simp [mom, chi]
  -- linear terms
  have mL1 : ∀ a z, Measurable fun ω : Config d => H (z - a) *
      (I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ 1)) := fun a z =>
    ((mI a).mul ((mv 0).mul ((mv z).pow_const 1))).const_mul _
  have mL2 : ∀ a z, Measurable fun ω : Config d => H (z - a) *
      (I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 2) := fun a z =>
    ((mI a).mul ((mv z).pow_const 2)).const_mul _
  have L1 : tot H * (mom J 2 * chi J) ≤ ∫⁻ ω, ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ 1)) ∂tlaw J := by
    have e : mom J 2 = ∑' a, ∑' b, tlaw J {ω | a ∈ cluster ω 0 ∧ b ∈ cluster ω 0} := by
      have m2 : ∀ a b, MeasurableSet {ω : Config d | a ∈ cluster ω 0 ∧ b ∈ cluster ω 0} :=
        fun a b => (ms_cluster 0 a).inter (ms_cluster 0 b)
      have : ∀ ω : Config d, vol (cluster ω 0) ^ 2 =
          ∑' a, ∑' b, I (a ∈ cluster ω 0 ∧ b ∈ cluster ω 0) := fun ω => by
        simp_rw [I_and, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← vol_eq_tsum, pow_two]
      simp only [mom, this]
      rw [lintegral_tsum fun a => (Measurable.tsum fun b => measurable_I (m2 a b)).aemeasurable]
      refine tsum_congr fun a => ?_
      rw [lintegral_tsum fun b => (measurable_I (m2 a b)).aemeasurable]
      exact tsum_congr fun b => lintegral_I _ (m2 a b)
    rw [lintegral_tsum fun a => (Measurable.tsum fun z => mL1 a z).aemeasurable, e,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [lintegral_tsum fun z => (mL1 a z).aemeasurable, ← tsum_sub H a, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have h1 := harris_two J a z 1
    rw [mom1] at h1
    have m1 : Measurable fun ω : Config d =>
        I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ 1) :=
      (mI a).mul ((mv 0).mul ((mv z).pow_const 1))
    rw [lintegral_const_mul _ m1]
    exact mul_le_mul' le_rfl h1
  have L2 : tot H * (chi J * mom J 2) ≤ ∫⁻ ω, ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 2) ∂tlaw J := by
    rw [lintegral_tsum fun a => (Measurable.tsum fun z => mL2 a z).aemeasurable, ← sum_tau J 0,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [lintegral_tsum fun z => (mL2 a z).aemeasurable, ← tsum_sub H a, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun z => ?_
    have m1 : Measurable fun ω : Config d => I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 2 :=
      (mI a).mul ((mv z).pow_const 2)
    rw [lintegral_const_mul _ m1]
    exact mul_le_mul' le_rfl (harris_one J a z 2)
  have mLL1 : Measurable fun ω : Config d => ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ 1)) :=
    Measurable.tsum fun a => Measurable.tsum fun z => mL1 a z
  have mLL2 : Measurable fun ω : Config d => ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 2) :=
    Measurable.tsum fun a => Measurable.tsum fun z => mL2 a z
  -- quadratic terms
  have mQ1 : Measurable fun ω : Config d => ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
      (H (z - a) * (2 * h * vol (cluster ω 0) ^ 2 * vol (cluster ω z) ^ 2)) :=
    Measurable.tsum fun a => Measurable.tsum fun z =>
      (mI2 a z).mul (((((mv 0).pow_const 2).const_mul _).mul ((mv z).pow_const 2)).const_mul _)
  have mQ2 : Measurable fun ω : Config d => ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
      (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 3)) :=
    Measurable.tsum fun a => Measurable.tsum fun z =>
      (mI2 a z).mul ((((mv 0).const_mul _).mul ((mv z).pow_const 3)).const_mul _)
  have Q1 : ∫⁻ ω, ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (2 * h * vol (cluster ω 0) ^ 2 * vol (cluster ω z) ^ 2)) ∂tlaw J ≤
      2 * h * mom J 3 * tot H * mom J 2 := by
    refine (off_decouple H hJ (ψ := fun v => 2 * h * v ^ 2) (Φ := fun v => v ^ 2)
      ((measurable_id.pow_const 2).const_mul _) (measurable_id.pow_const 2)
      (fun a b hab => pow_le_pow_left₀ zero_le hab 2)).trans (le_of_eq ?_)
    have : ∫⁻ ω, 2 * h * vol (cluster ω 0) ^ 2 * vol (cluster ω 0) ∂tlaw J = 2 * h * mom J 3 := by
      rw [mom, ← lintegral_const_mul _ ((mv 0).pow_const 3)]
      exact lintegral_congr fun ω => by ring
    rw [this, ← mom]
  have Q2 : ∫⁻ ω, ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) *
      (h * vol (cluster ω 0) * vol (cluster ω z) ^ 3)) ∂tlaw J ≤ h * mom J 2 * tot H * mom J 3 := by
    refine (off_decouple H hJ (ψ := fun v => h * v) (Φ := fun v => v ^ 3)
      (measurable_id.const_mul _) (measurable_id.pow_const 3)
      (fun a b hab => pow_le_pow_left₀ zero_le hab 3)).trans (le_of_eq ?_)
    have : ∫⁻ ω, h * vol (cluster ω 0) * vol (cluster ω 0) ∂tlaw J = h * mom J 2 := by
      rw [mom, ← lintegral_const_mul _ ((mv 0).pow_const 2)]
      exact lintegral_congr fun ω => by ring
    rw [this, ← mom]
  have m4 : Measurable fun ω : Config d => 3 * (h : ℝ≥0∞) * vol (cluster ω 0) ^ 4 :=
    ((mv 0).pow_const 4).const_mul _
  have pt : ∀ ω : Config d, vol (cluster ω 0) ^ 2 + (2 * ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ 1)) + ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 2)) ≤
      ∫⁻ η, vol (cluster (ω ⊔ η) 0) ^ 2 ∂tlaw H + (3 * h * vol (cluster ω 0) ^ 4 +
      (∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
        (H (z - a) * (2 * h * vol (cluster ω 0) ^ 2 * vol (cluster ω z) ^ 2)) +
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
        (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 3)))) := by
    intro ω
    set k := vol (cluster ω 0)
    have h1 := attach_point hH hh ω (fun v => 2 * k + v)
    have ma : ∀ y, MeasurableSet {η : Config d | y ∉ cluster ω 0 ∧ att ω y η} := fun y =>
      (MeasurableSet.const _).inter (ms_att ω y)
    have h2 : k ^ 2 + ∑' y, I (y ∉ cluster ω 0) * ((2 * k + vol (cluster ω y)) *
        tlaw H {η | att ω y η}) ≤ ∫⁻ η, vol (cluster (ω ⊔ η) 0) ^ 2 ∂tlaw H := by
      refine le_trans (le_of_eq ?_) (lintegral_mono fun η => grow_sq ω η)
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum fun y => ((measurable_I (ma y)).mul_const _).aemeasurable]
      congr 1
      refine tsum_congr fun y => ?_
      rw [lintegral_mul_const _ (measurable_I (ma y))]
      simp_rw [I_and]
      rw [lintegral_const_mul _ (measurable_I (ms_att ω y)), lintegral_I _ (ms_att ω y)]
      ring
    have e1 : 2 * ∑' a, ∑' z, H (z - a) * (I (a ∈ cluster ω 0) * (k * vol (cluster ω z) ^ 1)) +
        ∑' a, ∑' z, H (z - a) * (I (a ∈ cluster ω 0) * vol (cluster ω z) ^ 2) =
        ∑' a, ∑' z, I (a ∈ cluster ω 0) * (H (z - a) *
          (vol (cluster ω z) * (2 * k + vol (cluster ω z)))) := by
      simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      exact tsum_congr fun a => tsum_congr fun z => by ring
    have e2 : ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) * (H (z - a) * (vol (cluster ω z) *
        (h * k * (vol (cluster ω z) * (2 * k + vol (cluster ω z)))))) =
        ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
          (H (z - a) * (2 * h * k ^ 2 * vol (cluster ω z) ^ 2)) +
        ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
          (H (z - a) * (h * k * vol (cluster ω z) ^ 3)) := by
      simp_rw [← ENNReal.tsum_add]
      exact tsum_congr fun a => tsum_congr fun z => by ring
    rw [e1]
    refine (add_le_add le_rfl h1).trans ?_
    rw [e2]
    calc _ = (k ^ 2 + ∑' y, I (y ∉ cluster ω 0) * ((2 * k + vol (cluster ω y)) *
          tlaw H {η | att ω y η})) + (3 * h * k ^ 4 +
          (∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
            (H (z - a) * (2 * h * k ^ 2 * vol (cluster ω z) ^ 2)) +
          ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
            (H (z - a) * (h * k * vol (cluster ω z) ^ 3)))) := by ring
      _ ≤ _ := add_le_add h2 le_rfl
  have mL : Measurable fun ω : Config d => 2 * ∑' a, ∑' z, H (z - a) *
      (I (a ∈ cluster ω 0) * (vol (cluster ω 0) * vol (cluster ω z) ^ 1)) := mLL1.const_mul _
  have mQQ : Measurable fun ω : Config d => 3 * (h : ℝ≥0∞) * vol (cluster ω 0) ^ 4 +
      (∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
        (H (z - a) * (2 * h * vol (cluster ω 0) ^ 2 * vol (cluster ω z) ^ 2)) +
      ∑' a, ∑' z, I (a ∈ cluster ω 0 ∧ z ∉ cluster ω 0) *
        (H (z - a) * (h * vol (cluster ω 0) * vol (cluster ω z) ^ 3))) := m4.add (mQ1.add mQ2)
  have m0 : Measurable fun ω : Config d => vol (cluster ω 0) ^ 2 := (mv 0).pow_const 2
  have hpt := lintegral_mono (μ := tlaw J) pt
  rw [lintegral_add_left m0, lintegral_add_left mL, lintegral_const_mul _ mLL1,
    lintegral_add_right _ mQQ, lintegral_add_left m4, lintegral_add_left mQ1,
    lintegral_const_mul _ ((mv 0).pow_const 4),
    ← lintegral_grow (f := fun v => v ^ 2) (measurable_id.pow_const 2)] at hpt
  calc _ = mom J 2 + (2 * (tot H * (mom J 2 * chi J)) + tot H * (chi J * mom J 2)) := by ring
    _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl L1) L2)
    _ ≤ _ := hpt
    _ ≤ mom (J + H) 2 + (3 * h * mom J 4 + (2 * h * mom J 3 * tot H * mom J 2 +
          h * mom J 2 * tot H * mom J 3)) :=
        add_le_add le_rfl (add_le_add le_rfl (add_le_add Q1 Q2))
    _ = _ := by ring

/-! ### Part J2: telescoping -/

lemma mom_one (J : Site d → ℝ≥0) : mom J 1 = chi J := by simp [mom, chi]

lemma mom_two_le (J : Site d → ℝ≥0) : mom J 2 ≤ 4 * chi J ^ 3 := by
  have := mom_step J 0
  rw [zero_add, zero_add, mom_one] at this
  refine this.trans (le_of_eq ?_)
  push_cast; ring

lemma mom_three_le (J : Site d → ℝ≥0) : mom J 3 ≤ 36 * chi J ^ 5 := by
  have h : mom J 3 ≤ 9 * (chi J ^ 2 * mom J 2) := by
    refine (mom_step J 1).trans (le_of_eq ?_); norm_num
  calc _ ≤ _ := h
    _ ≤ 9 * (chi J ^ 2 * (4 * chi J ^ 3)) := by gcongr; exact mom_two_le J
    _ = _ := by ring

lemma mom_four_le (J : Site d → ℝ≥0) : mom J 4 ≤ 144 * (chi J ^ 4 * mom J 2) := by
  have h : mom J 3 ≤ 9 * (chi J ^ 2 * mom J 2) := by
    refine (mom_step J 1).trans (le_of_eq ?_); norm_num
  have h2 : mom J 4 ≤ 16 * (chi J ^ 2 * mom J 3) := by
    refine (mom_step J 2).trans (le_of_eq ?_); norm_num
  calc _ ≤ _ := h2
    _ ≤ 16 * (chi J ^ 2 * (9 * (chi J ^ 2 * mom J 2))) := by gcongr
    _ = _ := by ring

lemma mom_two_ne_top {J : Site d → ℝ≥0} (h : chi J ≠ ⊤) : mom J 2 ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top h)) (mom_two_le J)

lemma exists_coe {x : ℝ≥0∞} (h : x ≠ ⊤) : ∃ a : ℝ≥0, x = a := ⟨x.toNNReal, (ENNReal.coe_toNNReal h).symm⟩

/-- The two finite differences and the sprinkling bound, for real numbers. -/
lemma step_real {J H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h)
    {a a' D m m' : ℝ≥0} (ha : chi J = a) (ha' : chi (J + H) = a') (hD : tot H = D)
    (hm : mom J 2 = m) (hm' : mom (J + H) 2 = m') :
    (1 : ℝ) ≤ a ∧ (a : ℝ) ≤ a' ∧ (a' : ℝ) * (1 - a * D) ≤ a ∧
      (a : ℝ) + D * a ^ 2 ≤ a' + h * (36 * a ^ 5) + h * D * (4 * a ^ 3) ^ 2 ∧
      (m : ℝ) + 3 * D * a * m ≤ m' + 3 * h * (144 * (a ^ 4 * m)) + 3 * h * D * m * (36 * a ^ 5) := by
  have hJ : chi J ≠ ⊤ := by rw [ha]; exact ENNReal.coe_ne_top
  have h1 := one_le_chi J
  have h2 : chi J ≤ chi (J + H) := chi_mono (fun x => by simp)
  have h3 := sprinkle (J := J) hH hJ
  have h4 := (diff_one hH hh hJ).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul' le_rfl (mom_three_le J))) (mul_le_mul' le_rfl
      (pow_le_pow_left₀ zero_le (mom_two_le J) 2)))
  have h5 := (diff_two hH hh hJ).trans (add_le_add (add_le_add le_rfl
    (mul_le_mul' le_rfl (mom_four_le J))) (mul_le_mul' le_rfl (mom_three_le J)))
  rw [ha] at h1 h2 h3 h4 h5
  rw [ha'] at h2 h3 h4
  rw [hD] at h3 h4 h5
  rw [hm] at h5
  rw [hm'] at h5
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_, by exact_mod_cast h4,
    by exact_mod_cast h5⟩
  by_cases hs : (a : ℝ) * D < 1
  · have h6 : (a' : ℝ≥0∞) * (1 - a * D) ≤ a := by
      calc _ ≤ (a : ℝ≥0∞) * ((1 : ℝ≥0∞) - a * D)⁻¹ * (1 - a * D) := mul_le_mul' h3 le_rfl
        _ = a * (((1 : ℝ≥0∞) - a * D)⁻¹ * (1 - a * D)) := by ring
        _ ≤ _ := mul_le_of_le_one_right zero_le (ENNReal.inv_mul_le_one _)
    have h7 : a' * (1 - a * D) ≤ a := by exact_mod_cast h6
    have h8 : ((1 - a * D : ℝ≥0) : ℝ) = 1 - a * D := by
      rw [NNReal.coe_sub (by exact_mod_cast hs.le)]; simp
    rw [← h8]; exact_mod_cast h7
  · push Not at hs
    exact (mul_nonpos_of_nonneg_of_nonpos a'.2 (by linarith)).trans a.2

lemma limit_bound {c E x : ℝ} {N : ℕ} (h : ∀ n : ℕ, N ≤ n → c - E / n ≤ x) : c ≤ x := by
  have h1 : Tendsto (fun n : ℕ => c - E / n) atTop (𝓝 (c - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat E)
  rw [sub_zero] at h1
  exact le_of_tendsto h1 (eventually_atTop.2 ⟨N, h⟩)

/-- One small step along the segment, first moment. -/
lemma small_one {a a' D h U t : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ h) (hD : 0 ≤ D) (h1 : 1 ≤ a)
    (h2 : a ≤ a') (hU : a' ≤ U) (h3 : a' * (1 - a * (t * D)) ≤ a)
    (h4 : a + t * D * a ^ 2 ≤ a' + t * h * (36 * a ^ 5) + t * h * (t * D) * (4 * a ^ 3) ^ 2) :
    t * (D - 36 * h * U ^ 3) - t ^ 2 * (D ^ 2 * U + 16 * h * D * U ^ 4) ≤ 1 / a - 1 / a' := by
  have ha : 0 < a := by linarith
  have ha' : 0 < a' := by linarith
  have haU : a ≤ U := h2.trans hU
  have hU0 : 0 < U := by linarith
  have e : 1 / a - 1 / a' = (a' - a) / (a * a') := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have k3 : a ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ ha.le haU 3
  have k4 : a ^ 4 ≤ U ^ 4 := pow_le_pow_left₀ ha.le haU 4
  have b1 : t * D * (a * (a' * (1 - a * (t * D)))) ≤ t * D * (a * a) := by gcongr
  have b2 : t ^ 2 * D ^ 2 * a * (a * a') ≤ t ^ 2 * D ^ 2 * U * (a * a') := by gcongr
  have b3 : t * h * (36 * a ^ 5) ≤ t * h * 36 * U ^ 3 * (a * a') := by
    calc t * h * (36 * a ^ 5) = t * h * 36 * a ^ 3 * (a * a) := by ring
      _ ≤ _ := by gcongr
  have b4 : t * h * (t * D) * (4 * a ^ 3) ^ 2 ≤ t ^ 2 * h * D * 16 * U ^ 4 * (a * a') := by
    calc t * h * (t * D) * (4 * a ^ 3) ^ 2 = t ^ 2 * h * D * 16 * a ^ 4 * (a * a) := by ring
      _ ≤ _ := by gcongr
  nlinarith [b1, b2, b3, b4, h4]

/-- One small step along the segment, second moment. -/
lemma small_two {a a' D h U t m m' : ℝ} (ht : 0 ≤ t) (h0 : 0 ≤ h) (hD : 0 ≤ D) (h1 : 1 ≤ a)
    (h2 : a ≤ a') (hU : a' ≤ U) (hs : U * (t * D) ≤ 1) (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (h3 : a' * (1 - a * (t * D)) ≤ a)
    (h4 : m + 3 * (t * D) * a * m ≤ m' + 3 * (t * h) * (144 * (a ^ 4 * m)) +
      3 * (t * h) * (t * D) * m * (36 * a ^ 5)) :
    m / a ^ 3 * (1 - (t * (432 * h * U ^ 4) + t ^ 2 * (108 * h * D * U ^ 5 + 9 * D ^ 2 * U ^ 2))) ≤
      m' / a' ^ 3 := by
  have ha : 0 < a := by linarith
  have ha' : 0 < a' := by linarith
  have haU : a ≤ U := h2.trans hU
  have hU0 : 0 < U := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = a * (t * D) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have uU : u ≤ U * (t * D) := by rw [hu]; gcongr
  have u1 : u ≤ 1 := uU.trans hs
  obtain ⟨v, hv⟩ : ∃ v, v = t * (432 * h * U ^ 4) + t ^ 2 * (108 * h * D * U ^ 5) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have c1 : m * (1 + 3 * u - v) ≤ m' := by
    have b1 : 3 * (t * h) * (144 * (a ^ 4 * m)) ≤ 3 * (t * h) * (144 * (U ^ 4 * m)) := by gcongr
    have b2 : 3 * (t * h) * (t * D) * m * (36 * a ^ 5) ≤
        3 * (t * h) * (t * D) * m * (36 * U ^ 5) := by gcongr
    rw [hu, hv]; nlinarith [b1, b2, h4]
  have c2 : (1 - u) ^ 3 / a ^ 3 ≤ 1 / a' ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow, mul_comm]
    rw [← hu] at h3
    exact pow_le_pow_left₀ (mul_nonneg ha'.le (by linarith)) h3 3
  have c3 : u ^ 2 ≤ t ^ 2 * (D ^ 2 * U ^ 2) := by
    calc u ^ 2 ≤ (U * (t * D)) ^ 2 := pow_le_pow_left₀ u0 uU 2
      _ = _ := by ring
  have c4 : 1 - (t * (432 * h * U ^ 4) + t ^ 2 * (108 * h * D * U ^ 5 + 9 * D ^ 2 * U ^ 2)) ≤
      (1 + 3 * u - v) * (1 - u) ^ 3 := by
    have d1 : 1 - 3 * u ≤ (1 - u) ^ 3 := by nlinarith [mul_nonneg (sq_nonneg u) (by linarith : 0 ≤ 3 - u)]
    have d2 : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have d3 : (1 + 3 * u) * (1 - 3 * u) ≤ (1 + 3 * u) * (1 - u) ^ 3 := by gcongr
    have d4 : v * (1 - u) ^ 3 ≤ v * 1 := by gcongr
    nlinarith [d3, d4, c3, hv]
  calc _ ≤ m / a ^ 3 * ((1 + 3 * u - v) * (1 - u) ^ 3) := by gcongr
    _ = m * (1 + 3 * u - v) * ((1 - u) ^ 3 / a ^ 3) := by ring
    _ ≤ _ := ?_
  by_cases hneg : 0 ≤ 1 + 3 * u - v
  · calc _ ≤ m * (1 + 3 * u - v) * (1 / a' ^ 3) := by gcongr
      _ ≤ m' * (1 / a' ^ 3) := by gcongr
      _ = _ := by ring
  · push Not at hneg
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hm hneg.le) ?_) (by positivity)
    have : 0 ≤ 1 - u := by linarith
    positivity

/-- Segments of intensities. -/
def seg (J H : Site d → ℝ≥0) (s : ℝ≥0) : Site d → ℝ≥0 := fun x => J x + s * H x

lemma seg_add (J H : Site d → ℝ≥0) (s t : ℝ≥0) : seg J H (s + t) = seg J H s + fun x => t * H x := by
  funext x; simp only [seg, Pi.add_apply]; ring

lemma seg_zero (J H : Site d → ℝ≥0) : seg J H 0 = J := by funext x; simp [seg]
lemma seg_one (J H : Site d → ℝ≥0) : seg J H 1 = J + H := by funext x; simp [seg]

lemma seg_step {J H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h)
    (hD : tot H ≠ ⊤) (hf : chi (J + H) ≠ ⊤) {s t : ℝ≥0} (hst : s + t ≤ 1)
    (hs : (chi (J + H)).toReal * (t * (tot H).toReal) ≤ 1) :
    t * ((tot H).toReal - 36 * h * (chi (J + H)).toReal ^ 3) - t ^ 2 * ((tot H).toReal ^ 2 *
      (chi (J + H)).toReal + 16 * h * (tot H).toReal * (chi (J + H)).toReal ^ 4) ≤
      1 / (chi (seg J H s)).toReal - 1 / (chi (seg J H (s + t))).toReal ∧
    (mom (seg J H s) 2).toReal / (chi (seg J H s)).toReal ^ 3 *
      (1 - (t * (432 * h * (chi (J + H)).toReal ^ 4) + t ^ 2 * (108 * h * (tot H).toReal *
        (chi (J + H)).toReal ^ 5 + 9 * (tot H).toReal ^ 2 * (chi (J + H)).toReal ^ 2))) ≤
      (mom (seg J H (s + t)) 2).toReal / (chi (seg J H (s + t))).toReal ^ 3 := by
  have hle : ∀ r : ℝ≥0, r ≤ 1 → chi (seg J H r) ≤ chi (J + H) := fun r hr =>
    chi_mono fun x => by
      simp only [seg, Pi.add_apply]; gcongr; exact mul_le_of_le_one_left zero_le hr
  have hs1 : s ≤ 1 := le_trans (by simp) hst
  have f1 := ne_top_of_le_ne_top hf (hle s hs1)
  have f2 := ne_top_of_le_ne_top hf (hle _ hst)
  have hU : (chi (seg J H (s + t))).toReal ≤ (chi (J + H)).toReal := ENNReal.toReal_mono hf (hle _ hst)
  obtain ⟨a, ha⟩ := exists_coe f1
  obtain ⟨a', ha'⟩ := exists_coe f2
  obtain ⟨m, hm⟩ := exists_coe (mom_two_ne_top f1)
  obtain ⟨m', hm'⟩ := exists_coe (mom_two_ne_top f2)
  obtain ⟨D, hDD⟩ := exists_coe hD
  have hH' : Sym fun x => t * H x := ⟨by simp [hH.zero], fun x => by simp [hH.neg]⟩
  have hD' : tot (fun x => t * H x) = (t * D : ℝ≥0) := by
    rw [ENNReal.coe_mul, ← hDD, tot, tot, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by rw [ENNReal.coe_mul]
  have key := step_real (J := seg J H s) hH' (h := t * h) (fun x => mul_le_mul' le_rfl (hh x)) ha
    (by rw [← seg_add]; exact ha') hD' hm (by rw [← seg_add]; exact hm')
  rw [ha'] at hU
  rw [ha, ha', hm, hm', hDD]
  rw [hDD] at hs
  simp only [ENNReal.coe_toReal, NNReal.coe_mul] at key hs hU ⊢
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  exact ⟨small_one t.2 h.2 D.2 k1 k2 hU k3 k4, small_two t.2 h.2 D.2 k1 k2 hU hs m.2 m'.2 k3 k5⟩

/-- The integrated finite-difference bounds along a whole segment. -/
lemma seg_bounds {J H : Site d → ℝ≥0} (hH : Sym H) {h : ℝ≥0} (hh : ∀ x, H x ≤ h)
    (hD : tot H ≠ ⊤) (hf : chi (J + H) ≠ ⊤) :
    (tot H).toReal - 36 * h * (chi (J + H)).toReal ^ 3 ≤
      1 / (chi J).toReal - 1 / (chi (J + H)).toReal ∧
    (mom J 2).toReal / (chi J).toReal ^ 3 * (1 - 432 * h * (chi (J + H)).toReal ^ 4) ≤
      (mom (J + H) 2).toReal / (chi (J + H)).toReal ^ 3 := by
  set U := (chi (J + H)).toReal with hU
  set D := (tot H).toReal with hDD
  obtain ⟨E, hE⟩ : ∃ E, E = D ^ 2 * U + 16 * h * D * U ^ 4 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = 108 * h * D * U ^ 5 + 9 * D ^ 2 * U ^ 2 := ⟨_, rfl⟩
  have U0 : 0 ≤ U := ENNReal.toReal_nonneg
  have D0 : 0 ≤ D := ENNReal.toReal_nonneg
  have F0 : 0 ≤ F := by rw [hF]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (U * D + 432 * h * U ^ 4 + F + 1)
  have base : ∀ n : ℕ, N ≤ n → (0 : ℝ) < n ∧ U * D ≤ n ∧ 432 * h * U ^ 4 + F ≤ n ∧ (1 : ℝ) ≤ n := by
    intro n hn
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 0 ≤ U * D := by positivity
    have h3 : 0 ≤ 432 * h * U ^ 4 := by positivity
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have st : ∀ n : ℕ, N ≤ n → ∀ i : ℕ, i + 1 ≤ n →
      1 / (n : ℝ) * (D - 36 * h * U ^ 3) - (1 / (n : ℝ)) ^ 2 * E ≤
        1 / (chi (seg J H (i / n))).toReal - 1 / (chi (seg J H ((i + 1 : ℕ) / n))).toReal ∧
      (mom (seg J H (i / n)) 2).toReal / (chi (seg J H (i / n))).toReal ^ 3 *
        (1 - (1 / (n : ℝ) * (432 * h * U ^ 4) + (1 / (n : ℝ)) ^ 2 * F)) ≤
        (mom (seg J H ((i + 1 : ℕ) / n)) 2).toReal / (chi (seg J H ((i + 1 : ℕ) / n))).toReal ^ 3 := by
    intro n hn i hi
    obtain ⟨n0, n1, -, -⟩ := base n hn
    have hn' : (0 : ℝ≥0) < n := by exact_mod_cast n0
    have e : ((i + 1 : ℕ) / n : ℝ≥0) = i / n + 1 / n := by push_cast; rw [add_div]
    have := seg_step (J := J) hH hh hD hf (s := i / n) (t := 1 / n)
      (by rw [← e, div_le_one hn']; exact_mod_cast hi)
      (by
        rw [← hU, ← hDD]
        have : U * (((1 / n : ℝ≥0) : ℝ) * D) = U * D / n := by push_cast; ring
        rw [this, div_le_one n0]; exact n1)
    rw [e, hE, hF]
    simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using this
  constructor
  · refine limit_bound (E := E) (N := N) fun n hn => ?_
    obtain ⟨n0, -, -, -⟩ := base n hn
    have ind : ∀ i : ℕ, i ≤ n → i * (1 / (n : ℝ) * (D - 36 * h * U ^ 3) - (1 / (n : ℝ)) ^ 2 * E) ≤
        1 / (chi J).toReal - 1 / (chi (seg J H (i / n))).toReal := by
      intro i
      induction i with
      | zero => intro _; simp [seg_zero]
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := (st n hn i hi).1
        push_cast at h2 ⊢
        linarith
    have h1 := ind n le_rfl
    rw [div_self (by exact_mod_cast n0.ne'), seg_one, ← hU] at h1
    refine le_trans (le_of_eq ?_) h1
    field_simp
  · obtain ⟨y, hy⟩ : ∃ y, y = (mom J 2).toReal / (chi J).toReal ^ 3 := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; positivity
    rw [← hy]
    refine limit_bound (E := y * F) (N := N) fun n hn => ?_
    obtain ⟨n0, -, n2, n3⟩ := base n hn
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (n : ℝ) * (432 * h * U ^ 4) + (1 / (n : ℝ)) ^ 2 * F := ⟨_, rfl⟩
    have κ0 : 0 ≤ κ := by rw [hκ]; positivity
    have κ1 : κ ≤ 1 := by
      have h5 : (1 / (n : ℝ)) ^ 2 * F ≤ 1 / (n : ℝ) * F := by
        rw [pow_two]
        gcongr
        exact mul_le_of_le_one_left (by positivity) (by rw [div_le_one n0]; exact n3)
      calc κ ≤ 1 / (n : ℝ) * (432 * h * U ^ 4 + F) := by rw [hκ]; linarith
        _ ≤ 1 / (n : ℝ) * n := by gcongr
        _ = 1 := by field_simp
    have ind : ∀ i : ℕ, i ≤ n → y * (1 - i * κ) ≤
        (mom (seg J H (i / n)) 2).toReal / (chi (seg J H (i / n))).toReal ^ 3 := by
      intro i
      induction i with
      | zero => intro _; simp [seg_zero, hy]
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := (st n hn i hi).2
        rw [← hκ] at h2
        refine le_trans ?_ h2
        calc y * (1 - ((i + 1 : ℕ) : ℝ) * κ) ≤ y * (1 - i * κ) * (1 - κ) := by
              push_cast
              have : 0 ≤ y * (i * κ ^ 2) := by positivity
              nlinarith [this]
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h1 := ind n le_rfl
    rw [div_self (by exact_mod_cast n0.ne'), seg_one, ← hU] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [hκ]; field_simp; ring

/-! ### Part K: the exact kernel -/

/-- Dyadic truncation data: `mis n` is the part of `J` missing at scale `n`. -/
structure Scales (J : Site d → ℝ) (mis : ℕ → Site d → ℝ) (p q c C : ℝ) (n₀ : ℕ) : Prop where
  cut : ∀ n, Interaction fun x => J x - mis n x
  mis_int : ∀ n, Interaction (mis n)
  step : ∀ n, Interaction fun x => mis n x - mis (n + 1) x
  step_le : ∀ n x, mis n x - mis (n + 1) x ≤ (p * q) ^ n
  up : ∀ n, ∑' x, mis n x ≤ C * q ^ n
  low : ∀ n, n₀ ≤ n → c * q ^ n ≤ ∑' x, (mis n x - mis (n + 1) x)
  p_pos : 0 < p
  q_pos : 0 < q
  q_lt : q < 1
  p_lt : p < q ^ 3
  c_pos : 0 < c

/-- Euclidean norm. -/
def nrm (x : Site d) : ℝ := Real.sqrt (∑ i : Fin d, (x i : ℝ) ^ 2)

lemma exactKernel_of_ne {α : ℝ} {x : Site d} (h : x ≠ 0) :
    exactKernel d α x = nrm x ^ (-(d : ℝ) - α) := by simp [exactKernel, h, nrm]

lemma abs_le_nrm (x : Site d) (i : Fin d) : |(x i : ℝ)| ≤ nrm x := by
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

lemma one_le_nrm {x : Site d} (h : x ≠ 0) : 1 ≤ nrm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (abs_le_nrm x i)
  have : 1 ≤ |x i| := Int.one_le_abs hi
  exact_mod_cast this

/-- Kernel value at distance `2 ^ n`. -/
def tau (d : ℕ) (α : ℝ) (n : ℕ) : ℝ := ((2 : ℝ) ^ n) ^ (-(d : ℝ) - α)

lemma tau_eq (d : ℕ) (α : ℝ) (n : ℕ) :
    tau d α n = (((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (-α)) ^ n := by
  have h : ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-(d : ℝ) - α) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg two_pos.le (d : ℝ),
      Real.rpow_natCast]
  rw [h, tau, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm, Real.rpow_mul two_pos.le,
    Real.rpow_natCast]

lemma tau_pos (d : ℕ) (α : ℝ) (n : ℕ) : 0 < tau d α n := by unfold tau; positivity

lemma kernel_le_tau {α : ℝ} (ha : 0 < α) {x : Site d} (h : x ≠ 0) {n : ℕ} (hn : 2 ^ n ≤ nrm x) :
    exactKernel d α x ≤ tau d α n := by
  rw [exactKernel_of_ne h]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) hn (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)

lemma tau_le_kernel {α : ℝ} (ha : 0 < α) {x : Site d} (h : x ≠ 0) {n : ℕ} (hn : nrm x ≤ 2 ^ n) :
    tau d α n ≤ exactKernel d α x := by
  rw [exactKernel_of_ne h]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [one_le_nrm h]) hn (by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith)

lemma kernel_nonneg (d : ℕ) (α : ℝ) (x : Site d) : 0 ≤ exactKernel d α x := by
  unfold exactKernel; split_ifs <;> positivity

lemma kernel_zero (d : ℕ) (α : ℝ) : exactKernel d α 0 = 0 := by simp [exactKernel]

lemma kernel_neg (d : ℕ) (α : ℝ) (x : Site d) : exactKernel d α (-x) = exactKernel d α x := by
  simp [exactKernel]

/-- Cubes. -/
def box (d m : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

lemma box_card (d m : ℕ) : (box d m).card = (2 * m + 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1; omega

lemma mem_box_of {x : Site d} {k : ℕ} (h : nrm x ≤ 2 ^ k) : x ∈ box d (2 ^ k) := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 := (abs_le_nrm x i).trans h
  have h2 : |x i| ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h1
  exact abs_le.1 h2

/-- The missing part of the exact kernel. -/
def misE (d : ℕ) (α : ℝ) (n : ℕ) (x : Site d) : ℝ := min (exactKernel d α x) (tau d α n)

lemma misE_nonneg (α : ℝ) (n : ℕ) (x : Site d) : 0 ≤ misE d α n x :=
  le_min (kernel_nonneg _ _ _) (tau_pos _ _ _).le

lemma misE_point {α : ℝ} (ha : 0 < α) (n : ℕ) (x : Site d) :
    ENNReal.ofReal (misE d α n x) ≤
      ∑' k, if x ∈ box d (2 ^ (n + k + 1)) then ENNReal.ofReal (tau d α (n + k)) else 0 := by
  classical
  by_cases h : x = 0
  · subst h; simp [misE, kernel_zero, (tau_pos d α n).le]
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (one_le_nrm h) (one_lt_two (α := ℝ))
  by_cases hj : n ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine le_trans ?_ (ENNReal.le_tsum k)
    rw [ite_eq_left (mem_box_of hj2.le)]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (kernel_le_tau ha h hj1))
  · refine le_trans ?_ (ENNReal.le_tsum 0)
    have : nrm x ≤ 2 ^ (n + 0 + 1) :=
      hj2.le.trans (pow_le_pow_right₀ one_le_two (by omega))
    rw [ite_eq_left (mem_box_of this)]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

lemma misE_sum {α : ℝ} (ha : 0 < α) (n : ℕ) :
    ∑' x : Site d, ENNReal.ofReal (misE d α n x) ≤
      ENNReal.ofReal (6 ^ d / (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ n) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = (2 : ℝ) ^ (-α) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q < 1 := by rw [hq]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  rw [← hq]
  have h1 : ∀ k, ∑' x : Site d, (if x ∈ box d (2 ^ (n + k + 1)) then
      ENNReal.ofReal (tau d α (n + k)) else 0) ≤ ENNReal.ofReal (6 ^ d * q ^ n * q ^ k) := by
    intro k
    rw [tsum_eq_sum (s := box d (2 ^ (n + k + 1))) (fun x hx => by simp [hx]),
      Finset.sum_congr rfl (g := fun _ => ENNReal.ofReal (tau d α (n + k)))
        (fun x hx => by simp [hx]), Finset.sum_const, nsmul_eq_mul, box_card,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [tau_eq, ← hq]
    have h2 : (((2 * 2 ^ (n + k + 1) + 1) ^ d : ℕ) : ℝ) ≤ 6 ^ d * (2 ^ d) ^ (n + k) := by
      have h3 : 2 * 2 ^ (n + k + 1) + 1 ≤ 6 * 2 ^ (n + k) := by
        have := Nat.one_le_two_pow (n := n + k)
        rw [pow_succ]; omega
      calc (((2 * 2 ^ (n + k + 1) + 1) ^ d : ℕ) : ℝ) ≤ ((6 * 2 ^ (n + k)) ^ d : ℕ) := by
            exact_mod_cast Nat.pow_le_pow_left h3 d
        _ = _ := by push_cast; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d]
    calc _ ≤ 6 ^ d * (2 ^ d) ^ (n + k) * (((2 : ℝ) ^ d)⁻¹ * q) ^ (n + k) := by gcongr
      _ = 6 ^ d * ((2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹) ^ (n + k) * q ^ (n + k) := by
          rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ (by positivity), one_pow, pow_add]; ring
  calc _ ≤ ∑' x : Site d, ∑' k, _ := ENNReal.tsum_le_tsum fun x => misE_point ha n x
    _ = ∑' k, ∑' x : Site d, _ := ENNReal.tsum_comm
    _ ≤ ∑' k, ENNReal.ofReal (6 ^ d * q ^ n * q ^ k) := ENNReal.tsum_le_tsum h1
    _ = ENNReal.ofReal (∑' k, 6 ^ d * q ^ n * q ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          ((summable_geometric_of_lt_one q0.le q1).mul_left _)).symm
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one q0.le q1]; congr 1; ring

lemma misE_finsum {α : ℝ} (ha : 0 < α) (n : ℕ) (F : Finset (Site d)) :
    ∑ x ∈ F, misE d α n x ≤ 6 ^ d / (1 - (2 : ℝ) ^ (-α)) * ((2 : ℝ) ^ (-α)) ^ n := by
  have q1 : (2 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have : 0 < 1 - (2 : ℝ) ^ (-α) := by linarith
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun x _ => misE_nonneg α n x]
  exact (ENNReal.sum_le_tsum F).trans (misE_sum ha n)

lemma misE_summable {α : ℝ} (ha : 0 < α) (n : ℕ) : Summable (misE d α n) :=
  summable_of_sum_le (fun x => misE_nonneg α n x) (misE_finsum ha n)

lemma tau_anti {α : ℝ} (ha : 0 < α) (n : ℕ) : tau d α (n + 1) ≤ tau d α n := by
  refine Real.rpow_le_rpow_of_nonpos (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) ?_
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

lemma kernel_eq_misE {α : ℝ} (ha : 0 < α) : exactKernel d α = misE d α 0 := by
  funext x
  refine (min_eq_left ?_).symm
  by_cases h : x = 0
  · rw [h, kernel_zero]; exact (tau_pos _ _ _).le
  · exact kernel_le_tau ha h (by simpa using one_le_nrm h)

lemma exact_interaction {α : ℝ} (ha : 0 < α) : Interaction (exactKernel d α) :=
  ⟨kernel_zero d α, kernel_nonneg d α, kernel_neg d α, by
    rw [kernel_eq_misE ha]; exact misE_summable ha 0⟩

lemma misE_low (hd : 1 ≤ d) {α : ℝ} (ha : 0 < α) (n : ℕ) (hn : d ≤ n) :
    (((2 : ℝ) ^ d)⁻¹ ^ d / 2) * ((2 : ℝ) ^ (-α)) ^ n ≤
      ∑' x : Site d, (misE d α n x - misE d α (n + 1) x) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨q, hq⟩ : ∃ q, q = (2 : ℝ) ^ (-α) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have q1 : q < 1 := by rw [hq]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let S : Finset (Site d) := Fintype.piFinset fun _ => Finset.Icc (1 : ℤ) (2 ^ k : ℕ)
  have hcard : S.card = (2 ^ k) ^ d := by
    simp only [S, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, add_sub_cancel_right, Int.toNat_natCast]
  have hS : ∀ x ∈ S, tau d α (d + k) / 2 ≤ misE d α (d + k) x - misE d α (d + k + 1) x := by
    intro x hx
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := (hx ⟨0, hd⟩).1
      simp at this
    have hxn : nrm x ≤ 2 ^ (d + k) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc ∑ i : Fin d, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin d, ((2 : ℝ) ^ k) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : (1 : ℝ) ≤ x i := by exact_mod_cast (hx i).1
            have h2 : (x i : ℝ) ≤ 2 ^ k := by exact_mod_cast (hx i).2
            exact pow_le_pow_left₀ (by linarith) h2 2
        _ = d * ((2 : ℝ) ^ k) ^ 2 := by simp
        _ ≤ (2 ^ d) ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by
            gcongr
            have h1 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
            have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
            nlinarith
        _ = _ := by rw [pow_add]; ring
    have h1 := tau_le_kernel ha hx0 hxn
    have h2 := (tau_anti (d := d) ha (d + k)).trans h1
    rw [misE, misE, min_eq_right h1, min_eq_right h2]
    have h3 : tau d α (d + k + 1) ≤ tau d α (d + k) * (1 / 2) := by
      rw [tau_eq, tau_eq, pow_succ]
      gcongr
      have h4 : ((2 : ℝ) ^ d)⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos (by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hd)
      rw [← hq]
      calc _ ≤ (1 / 2 : ℝ) * 1 := by gcongr
        _ = _ := mul_one _
    linarith
  have hsum : Summable fun x : Site d => misE d α (d + k) x - misE d α (d + k + 1) x :=
    (misE_summable ha _).sub (misE_summable ha _)
  have hnn : ∀ x : Site d, 0 ≤ misE d α (d + k) x - misE d α (d + k + 1) x := fun x =>
    sub_nonneg.2 (min_le_min_left _ (tau_anti ha _))
  refine le_trans ?_ (hsum.sum_le_tsum S fun x _ => hnn x)
  refine le_trans ?_ (Finset.sum_le_sum hS)
  rw [Finset.sum_const, hcard, nsmul_eq_mul, tau_eq, ← hq]
  push_cast
  refine le_of_eq ?_
  have h5 : ((2 : ℝ) ^ k) ^ d * (((2 : ℝ) ^ d)⁻¹) ^ k = 1 := by
    rw [← pow_mul, mul_comm k d, pow_mul, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  calc _ = (((2 : ℝ) ^ d)⁻¹ ^ d / 2) * q ^ (d + k) *
        (((2 : ℝ) ^ k) ^ d * (((2 : ℝ) ^ d)⁻¹) ^ k) := by rw [h5, mul_one]
    _ = _ := by rw [mul_pow, pow_add (((2 : ℝ) ^ d)⁻¹)]; ring

lemma exact_scales (hd : 1 ≤ d) {α : ℝ} (ha : 0 < α) (hda : 3 * α < d) :
    Scales (exactKernel d α) (misE d α) ((2 : ℝ) ^ d)⁻¹ ((2 : ℝ) ^ (-α))
      (((2 : ℝ) ^ d)⁻¹ ^ d / 2) (6 ^ d / (1 - (2 : ℝ) ^ (-α))) d := by
  have hz : ∀ n, misE d α n 0 = 0 := fun n => by
    rw [misE, kernel_zero]; exact min_eq_left (tau_pos _ _ _).le
  have hneg : ∀ n x, misE d α n (-x) = misE d α n x := fun n x => by rw [misE, kernel_neg]; rfl
  have hJ := exact_interaction (d := d) ha
  refine ⟨fun n => ⟨by simp [hz, kernel_zero], fun x => sub_nonneg.2 (min_le_left _ _),
      fun x => by simp only [hneg, kernel_neg], hJ.2.2.2.sub (misE_summable ha n)⟩,
    fun n => ⟨hz n, misE_nonneg α n, hneg n, misE_summable ha n⟩,
    fun n => ⟨by simp [hz], fun x => sub_nonneg.2 (min_le_min_left _ (tau_anti ha _)),
      fun x => by simp only [hneg], (misE_summable ha n).sub (misE_summable ha _)⟩,
    fun n x => ?_, fun n => (misE_summable ha n).tsum_le_of_sum_le (misE_finsum ha n),
    fun n hn => misE_low hd ha n hn, by positivity, by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith), ?_, by positivity⟩
  · rw [← tau_eq]
    have h1 := misE_nonneg α (n + 1) x
    have h2 : misE d α n x ≤ tau d α n := min_le_right _ _
    linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
      ← Real.rpow_neg two_pos.le]
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    push_cast; linarith

/-- Existence of the percolation laws. -/
lemma exists_perc {J : Site d → ℝ} (hJ : Interaction J) :
    Percolation J fun a => tlaw (scal a J) := by
  intro a ha
  refine ⟨inferInstance, fun F => ?_⟩
  have h := law_cyl_one (bw (scal a J)) F
  have e : {ω : Config d | ∀ e ∈ F, ω e = 1} = cyl 1 F := by ext ω; simp [cyl]
  rw [e, measureReal_def, h, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [ENNReal.toReal_ofReal (by simp), bw_scal hJ ha]

/-! ### Part L: the bootstrap -/

lemma chi_zero_ne_top : chi (0 : Site d → ℝ≥0) ≠ ⊤ := by
  have h1 : ∀ᵐ ω ∂tlaw (0 : Site d → ℝ≥0), ∀ e, ω e ≠ 1 := by
    refine ae_all_iff.2 fun e => ?_
    rw [ae_iff]
    simp only [ne_eq, not_not]
    refine le_antisymm ((law_open_le _ e).trans ?_) zero_le
    simp [bw]
  have h2 : ∀ᵐ ω ∂tlaw (0 : Site d → ℝ≥0), vol (cluster ω 0) = 1 := by
    filter_upwards [h1] with ω hω
    have hb : ∀ n, ball ω 0 n = {0} := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [ball, ih]
        ext y
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, neighbours]
        constructor
        · rintro (h | ⟨z, -, -, e, -, -, he⟩)
          · exact h
          · exact absurd he (hω e)
        · exact Or.inl
    have : cluster ω 0 = {0} := by simp [cluster, hb]
    rw [this]; simp [vol]
  rw [chi, lintegral_congr_ae h2]; simp

lemma sprinkle_real {J H : Site d → ℝ≥0} (hH : Sym H) (hJ : chi J ≠ ⊤) (hD : tot H ≠ ⊤)
    (h : (chi J).toReal * (tot H).toReal < 1) : chi (J + H) ≠ ⊤ ∧
      1 / (chi J).toReal - (tot H).toReal ≤ 1 / (chi (J + H)).toReal := by
  obtain ⟨a, ha⟩ := exists_coe hJ
  obtain ⟨D, hDD⟩ := exists_coe hD
  have hf : chi (J + H) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (sprinkle hH hJ)
    refine ENNReal.mul_ne_top hJ (ENNReal.inv_ne_top.2 ?_)
    refine (tsub_pos_of_lt ?_).ne'
    rw [ha, hDD] at h ⊢
    simp only [ENNReal.coe_toReal] at h
    exact_mod_cast h
  refine ⟨hf, ?_⟩
  obtain ⟨a', ha'⟩ := exists_coe hf
  obtain ⟨m, hm⟩ := exists_coe (mom_two_ne_top hJ)
  obtain ⟨m', hm'⟩ := exists_coe (mom_two_ne_top hf)
  obtain ⟨k1, k2, k3, -, -⟩ := step_real (J := J) hH (h := D) (fun x => by
    have : (H x : ℝ≥0∞) ≤ tot H := ENNReal.le_tsum (f := fun x => (H x : ℝ≥0∞)) x
    rw [hDD] at this; exact_mod_cast this) ha ha' hDD hm hm'
  rw [ha, ha', hDD]
  simp only [ENNReal.coe_toReal]
  have a0 : (0 : ℝ) < a := by linarith
  have a0' : (0 : ℝ) < a' := by linarith
  have e : 1 / (a : ℝ) - D = (1 - a * D) / a := by field_simp
  rw [e, div_le_div_iff₀ a0 a0']
  linarith

lemma tot_scal_real {J : Site d → ℝ} (hJ : Interaction J) {β : ℝ} (hβ : 0 ≤ β) :
    (tot (scal β J)).toReal = β * ∑' x, J x := by
  have : tot (scal β J) = ENNReal.ofReal (β * ∑' x, J x) := by
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hβ (hJ.2.1 x))
      (hJ.2.2.2.mul_left β)]
    rfl
  rw [this, ENNReal.toReal_ofReal (mul_nonneg hβ (tsum_nonneg hJ.2.1))]

lemma scal_split {J₁ J₂ J : Site d → ℝ} (h1 : Interaction J₁) (h2 : Interaction J₂)
    (h : ∀ x, J x = J₁ x + J₂ x) {β : ℝ} (hβ : 0 ≤ β) : scal β J = scal β J₁ + scal β J₂ := by
  funext x
  simp only [scal, Pi.add_apply, h]
  rw [mul_add, Real.toNNReal_add (mul_nonneg hβ (h1.2.1 x)) (mul_nonneg hβ (h2.2.1 x))]

lemma descend {f g : ℕ → ℝ} {n₁ : ℕ} (hf : ∀ n, n₁ ≤ n → f (n + 1) ≤ f n) (hg : ∀ n, n₁ ≤ n → -g n ≤ f n)
    (h0 : Tendsto g atTop (𝓝 0)) (n : ℕ) (hn : n₁ ≤ n) : 0 ≤ f n := by
  have h1 : ∀ k, f (n + k) ≤ f n := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hf (n + k) (by omega)).trans ih
  have h2 : Tendsto (fun k => -g (n + k)) atTop (𝓝 (-0)) := by
    have := (tendsto_add_atTop_iff_nat (f := g) n).2 h0
    refine (this.congr fun k => ?_).neg
    rw [add_comm]
  rw [neg_zero] at h2
  exact le_of_tendsto h2 (Eventually.of_forall fun k => (hg _ (by omega)).trans (h1 k))

section Boot

variable {J : Site d → ℝ} {mis : ℕ → Site d → ℝ} {p q c C : ℝ} {n₀ : ℕ}

/-- Law intensity of the truncated graph. -/
def ct (J : Site d → ℝ) (mis : ℕ → Site d → ℝ) (β : ℝ) (n : ℕ) : Site d → ℝ≥0 :=
  scal β fun x => J x - mis n x

/-- Missing mass. -/
def dn (mis : ℕ → Site d → ℝ) (n : ℕ) : ℝ := ∑' x, mis n x

/-- Truncated susceptibility. -/
def aa (J : Site d → ℝ) (mis : ℕ → Site d → ℝ) (β : ℝ) (n : ℕ) : ℝ := (chi (ct J mis β n)).toReal

lemma ct_succ (S : Scales J mis p q c C n₀) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    ct J mis β (n + 1) = ct J mis β n + scal β fun x => mis n x - mis (n + 1) x :=
  scal_split (S.cut n) (S.step n) (fun x => by ring) hβ

lemma ct_full (S : Scales J mis p q c C n₀) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    scal β J = ct J mis β n + scal β (mis n) :=
  scal_split (S.cut n) (S.mis_int n) (fun x => by ring) hβ

lemma ct_le (S : Scales J mis p q c C n₀) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    chi (ct J mis β n) ≤ chi (scal β J) := by
  rw [ct_full S hβ n]; exact chi_mono fun x => by simp

lemma one_le_aa {β : ℝ} {n : ℕ} (h : chi (ct J mis β n) ≠ ⊤) : 1 ≤ aa J mis β n := by
  have := ENNReal.toReal_mono h (one_le_chi _)
  simpa [aa] using this

lemma dn_step (S : Scales J mis p q c C n₀) (n : ℕ) :
    ∑' x, (mis n x - mis (n + 1) x) = dn mis n - dn mis (n + 1) :=
  (S.mis_int n).2.2.2.tsum_sub (S.mis_int (n + 1)).2.2.2

lemma dn_nonneg (S : Scales J mis p q c C n₀) (n : ℕ) : 0 ≤ dn mis n := tsum_nonneg (S.mis_int n).2.1

lemma dn_low (S : Scales J mis p q c C n₀) {n : ℕ} (hn : n₀ ≤ n) : c * q ^ n ≤ dn mis n := by
  have h1 := S.low n hn
  rw [dn_step S] at h1
  linarith [dn_nonneg S (n + 1)]

lemma dn_tendsto (S : Scales J mis p q c C n₀) : Tendsto (dn mis) atTop (𝓝 0) := by
  have h : Tendsto (fun n => C * q ^ n) atTop (𝓝 (C * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one S.q_pos.le S.q_lt).const_mul C
  rw [mul_zero] at h
  exact squeeze_zero (dn_nonneg S) S.up h

/-- One-scale inequalities. -/
lemma scale_step (S : Scales J mis p q c C n₀) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ}
    (hf : chi (ct J mis β (n + 1)) ≠ ⊤) :
    β * (dn mis n - dn mis (n + 1)) - 36 * (β * (p * q) ^ n) * aa J mis β (n + 1) ^ 3 ≤
      1 / aa J mis β n - 1 / aa J mis β (n + 1) ∧
    (mom (ct J mis β n) 2).toReal / aa J mis β n ^ 3 *
      (1 - 432 * (β * (p * q) ^ n) * aa J mis β (n + 1) ^ 4) ≤
      (mom (ct J mis β (n + 1)) 2).toReal / aa J mis β (n + 1) ^ 3 := by
  have pq : 0 ≤ β * (p * q) ^ n := mul_nonneg hβ (pow_nonneg (mul_pos S.p_pos S.q_pos).le n)
  have key := seg_bounds (J := ct J mis β n) (scal_sym (S.step n) β)
    (h := (β * (p * q) ^ n).toNNReal)
    (fun x => Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left (S.step_le n x) hβ))
    (tot_scal (S.step n) β) (by rw [← ct_succ S hβ]; exact hf)
  rw [← ct_succ S hβ, tot_scal_real (S.step n) hβ, dn_step S, Real.coe_toNNReal _ pq] at key
  exact key

/-- Smallness of the interaction error at large scales. -/
lemma small_scale (S : Scales J mis p q c C n₀) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁, n₀ ≤ n₁ ∧ ∀ n, n₁ ≤ n → K * (p / q ^ 3) ^ n ≤ ε := by
  have q3 : 0 < q ^ 3 := pow_pos S.q_pos 3
  have h : Tendsto (fun n => K * (p / q ^ 3) ^ n) atTop (𝓝 (K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg S.p_pos.le q3.le)
      ((div_lt_one q3).2 S.p_lt)).const_mul K
  rw [mul_zero] at h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_le_const hε)
  exact ⟨max N n₀, le_max_right _ _, fun n hn => hN n ((le_max_left _ _).trans hn)⟩

lemma ratio_pow (S : Scales J mis p q c C n₀) (n : ℕ) :
    (p / q ^ 3) ^ n * q ^ (3 * n) = p ^ n := by
  have := (pow_pos S.q_pos 3).ne'
  rw [pow_mul, ← mul_pow, div_mul_cancel₀ _ this]

lemma cube_bound (S : Scales J mis p q c C n₀) {β₀ β A : ℝ} (h0 : 0 < β₀) (hβ : β₀ ≤ β) (hA : 0 ≤ A)
    {n : ℕ} (hAn : A ≤ 4 / (3 * (β * (c * q ^ (n + 1))))) :
    (p * q) ^ n * A ^ 3 ≤ (4 / (3 * β₀ * c * q)) ^ 3 * (p / q ^ 3) ^ n * q ^ n ∧
    (p * q) ^ n * A ^ 4 ≤ (4 / (3 * β₀ * c * q)) ^ 4 * (p / q ^ 3) ^ n := by
  have q0 := S.q_pos
  have p0 := S.p_pos
  have c0 := S.c_pos
  have hb : A ≤ 4 / (3 * β₀ * c * q) / q ^ n := by
    refine hAn.trans ?_
    rw [div_div]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    calc 3 * β₀ * c * q * q ^ n = 3 * (β₀ * (c * q ^ (n + 1))) := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr
  have hr := ratio_pow S n
  have hqn : q ^ n ≠ 0 := (pow_pos q0 n).ne'
  have e3 : q ^ (3 * n) = (q ^ n) ^ 3 := by rw [← pow_mul, mul_comm]
  rw [e3] at hr
  constructor
  · calc _ ≤ (p * q) ^ n * (4 / (3 * β₀ * c * q) / q ^ n) ^ 3 := by gcongr
      _ = _ := by
        rw [mul_pow, ← hr, div_pow (4 / (3 * β₀ * c * q))]
        field_simp
  · calc _ ≤ (p * q) ^ n * (4 / (3 * β₀ * c * q) / q ^ n) ^ 4 := by gcongr
      _ = _ := by
        rw [mul_pow, ← hr, div_pow (4 / (3 * β₀ * c * q))]
        field_simp

lemma aa_bound (S : Scales J mis p q c C n₀) {β : ℝ} (h0 : 0 < β) {n : ℕ} (hn : n₀ ≤ n)
    (hA : 1 ≤ aa J mis β (n + 1)) (h : 3 / 4 * (β * dn mis (n + 1)) ≤ 1 / aa J mis β (n + 1)) :
    aa J mis β (n + 1) ≤ 4 / (3 * (β * (c * q ^ (n + 1)))) := by
  have q0 := S.q_pos
  have c0 := S.c_pos
  have h1 := dn_low S (n := n + 1) (by omega)
  have h2 : 3 / 4 * (β * (c * q ^ (n + 1))) ≤ 1 / aa J mis β (n + 1) := le_trans (by gcongr) h
  rw [le_div_iff₀ (by linarith)] at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The bootstrap by descending induction on the scale. -/
lemma bootstrap (S : Scales J mis p q c C n₀) {β₀ : ℝ} (h0 : 0 < β₀) :
    ∃ n₁, n₀ ≤ n₁ ∧ ∀ β, β₀ ≤ β → chi (scal β J) ≠ ⊤ → ∀ n, n₁ ≤ n →
      3 / 4 * (β * dn mis n) ≤ 1 / aa J mis β n := by
  obtain ⟨n₁, hn₁, hsm⟩ := small_scale S (4 * 36 * (4 / (3 * β₀ * c * q)) ^ 3) S.c_pos
  refine ⟨n₁, hn₁, fun β hβ hχ => ?_⟩
  have b0 : 0 < β := h0.trans_le hβ
  have hf : ∀ n, chi (ct J mis β n) ≠ ⊤ := fun n => ne_top_of_le_ne_top hχ (ct_le S b0.le n)
  have hA : ∀ n, 1 ≤ aa J mis β n := fun n => one_le_aa (hf n)
  obtain ⟨X, hX⟩ : ∃ X, X = (chi (scal β J)).toReal := ⟨_, rfl⟩
  have hAX : ∀ n, aa J mis β n ≤ X := fun n => by
    rw [hX]; exact ENNReal.toReal_mono hχ (ct_le S b0.le n)
  have X0 : 0 < X := by linarith [hA 0, hAX 0]
  have hlim : Tendsto (fun n => 3 / 4 * (β * dn mis n)) atTop (𝓝 (3 / 4 * (β * 0))) :=
    ((dn_tendsto S).const_mul β).const_mul _
  rw [mul_zero, mul_zero] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_const (one_div_pos.2 X0))
  have big : ∀ n, N ≤ n → 3 / 4 * (β * dn mis n) ≤ 1 / aa J mis β n := fun n hn =>
    (hN n hn).trans (one_div_le_one_div_of_le (by linarith [hA n]) (hAX n))
  have step : ∀ n, n₁ ≤ n → 3 / 4 * (β * dn mis (n + 1)) ≤ 1 / aa J mis β (n + 1) →
      3 / 4 * (β * dn mis n) ≤ 1 / aa J mis β n := by
    intro n hn ih
    have h1 := (scale_step S b0.le (hf (n + 1))).1
    have h2 := (cube_bound S h0 hβ (by linarith [hA (n + 1)])
      (aa_bound S b0 (hn₁.trans hn) (hA _) ih)).1
    have h3 := S.low n (hn₁.trans hn)
    rw [dn_step S] at h3
    have h4 := mul_le_mul_of_nonneg_right (hsm n hn) (pow_pos S.q_pos n).le
    have h5 : 36 * ((p * q) ^ n * aa J mis β (n + 1) ^ 3) ≤ (dn mis n - dn mis (n + 1)) / 4 := by
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 b0.le
    linarith
  intro n hn
  have ind : ∀ k n, n₁ ≤ n → N ≤ n + k → 3 / 4 * (β * dn mis n) ≤ 1 / aa J mis β n := by
    intro k
    induction k with
    | zero => intro n _ h; exact big n h
    | succ k ih => intro n hn h; exact step n hn (ih (n + 1) (by omega) (by omega))
  exact ind N n hn (by omega)

lemma exists_chi_top (S : Scales J mis p q c C n₀) : ∃ β, 0 < β ∧ chi (scal β J) = ⊤ := by
  by_contra h
  push Not at h
  obtain ⟨n₁, hn₁, hb⟩ := bootstrap S one_pos
  have d0 : 0 < dn mis n₁ := lt_of_lt_of_le (mul_pos S.c_pos (pow_pos S.q_pos _)) (dn_low S hn₁)
  obtain ⟨β, hβ⟩ : ∃ β, β = 1 + 2 / dn mis n₁ := ⟨_, rfl⟩
  have b1 : 1 ≤ β := by rw [hβ]; linarith [div_pos two_pos d0]
  have h1 := hb β b1 (h β (by linarith)) n₁ le_rfl
  have h2 : 1 ≤ aa J mis β n₁ :=
    one_le_aa (ne_top_of_le_ne_top (h β (by linarith)) (ct_le S (by linarith) _))
  have h3 : 1 / aa J mis β n₁ ≤ 1 := by rw [div_le_one (by linarith)]; exact h2
  have h4 : β * dn mis n₁ = dn mis n₁ + 2 := by rw [hβ]; field_simp
  rw [h4] at h1
  linarith

lemma exists_critical (hJ : Interaction J) (S : Scales J mis p q c C n₀)
    {P : ℝ → Measure (Config d)} (hP : Percolation J P) : ∃ b, Critical P b := by
  obtain ⟨β, b0, hβ⟩ := exists_chi_top S
  have ne : (β + 1) ∈ {a : ℝ | 0 ≤ a ∧ 0 < P a {ω | (cluster ω 0).Infinite}} := by
    refine ⟨by linarith, ?_⟩
    rw [perc_eq hJ hP (by linarith)]
    exact sharpness hJ b0 (by linarith) hβ
  obtain ⟨W, hW⟩ : ∃ W, W = ∑' x, J x := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact tsum_nonneg hJ.2.1
  have low : 1 / (2 * ((chi (0 : Site d → ℝ≥0)).toReal + 1) * (W + 1)) ∈
      lowerBounds {a : ℝ | 0 ≤ a ∧ 0 < P a {ω | (cluster ω 0).Infinite}} := by
    rintro a ⟨ha, hinf⟩
    rw [perc_eq hJ hP ha] at hinf
    by_contra hlt
    push Not at hlt
    have := (sprinkle_real (J := 0) (scal_sym hJ a) chi_zero_ne_top (tot_scal hJ a) (by
      rw [tot_scal_real hJ ha, ← hW]
      obtain ⟨X, hX⟩ : ∃ X, X = (chi (0 : Site d → ℝ≥0)).toReal := ⟨_, rfl⟩
      have X0 : 0 ≤ X := by rw [hX]; exact ENNReal.toReal_nonneg
      rw [← hX] at hlt ⊢
      rw [lt_div_iff₀ (by positivity)] at hlt
      nlinarith [mul_nonneg ha X0, mul_nonneg ha W0, mul_nonneg (mul_nonneg ha X0) W0])).1
    rw [zero_add] at this
    exact this (chi_top_of_perc hinf)
  refine ⟨sInf _, lt_of_lt_of_le ?_ (le_csInf ⟨_, ne⟩ low), isGLB_csInf ⟨_, ne⟩ ⟨_, low⟩⟩
  have : 0 ≤ (chi (0 : Site d → ℝ≥0)).toReal := ENNReal.toReal_nonneg
  positivity

/-- Everything needed about the truncated graphs at the critical point. -/
lemma critical_scales (hJ : Interaction J) (S : Scales J mis p q c C n₀)
    {P : ℝ → Measure (Config d)} (hP : Percolation J P) {b : ℝ} (hb : Critical P b) :
    (∀ n, chi (ct J mis b n) ≠ ⊤) ∧ (∀ n, 1 ≤ aa J mis b n * (b * dn mis n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → aa J mis b n * (b * dn mis n) ≤ 1 + ε) ∧
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N, ∀ n, N ≤ n → c₂ * aa J mis b n ^ 3 ≤ (mom (ct J mis b n) 2).toReal := by
  have b0 : 0 < b := hb.1
  have q0 := S.q_pos
  have p0 := S.p_pos
  have c0 := S.c_pos
  have q1 := S.q_lt
  obtain ⟨n₁, hn₁, hboot⟩ := bootstrap S (half_pos b0)
  obtain ⟨W, hW⟩ : ∃ W, W = ∑' x, J x := ⟨_, rfl⟩
  have W0 : 0 ≤ W := by rw [hW]; exact tsum_nonneg hJ.2.1
  -- passing to the critical point
  have trans : ∀ n, n₁ ≤ n → ∀ β, b / 2 ≤ β → β < b → (b - β) * W < 3 / 4 * (β * dn mis n) →
      chi (ct J mis b n) ≠ ⊤ ∧ 3 / 4 * (β * dn mis n) - (b - β) * W ≤ 1 / aa J mis b n := by
    intro n hn β h1 h2 h3
    have hβ0 : 0 < β := by linarith
    have hχ := crit_finite hJ hP hb h2
    have h4 := hboot β h1 hχ n hn
    have hfin : chi (ct J mis β n) ≠ ⊤ := ne_top_of_le_ne_top hχ (ct_le S hβ0.le n)
    have hA := one_le_aa hfin
    have e : ct J mis b n = ct J mis β n + scal (b - β) fun x => J x - mis n x := by
      have := scal_add (S.cut n) (a := β) (b := b - β) hβ0.le (by linarith)
      rwa [add_sub_cancel] at this
    have hT : (tot (scal (b - β) fun x => J x - mis n x)).toReal ≤ (b - β) * W := by
      rw [tot_scal_real (S.cut n) (by linarith), hW]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact (S.cut n).2.2.2.tsum_le_tsum (fun x => by linarith [(S.mis_int n).2.1 x]) hJ.2.2.2
    have h5 := sprinkle_real (scal_sym (S.cut n) (b - β)) hfin (tot_scal (S.cut n) _) (by
      have h6 := hT.trans_lt (h3.trans_le h4)
      rw [lt_div_iff₀ (by linarith)] at h6
      rw [mul_comm]; exact h6)
    rw [← e] at h5
    refine ⟨h5.1, le_trans ?_ h5.2⟩
    exact sub_le_sub h4 hT
  have dpos : ∀ n, n₁ ≤ n → 0 < dn mis n := fun n hn =>
    lt_of_lt_of_le (mul_pos c0 (pow_pos q0 _)) (dn_low S (hn₁.trans hn))
  have lim : ∀ n, n₁ ≤ n → chi (ct J mis b n) ≠ ⊤ ∧ 3 / 4 * (b * dn mis n) ≤ 1 / aa J mis b n := by
    intro n hn
    have hd0 := dpos n hn
    have t1 : Tendsto (fun β : ℝ => 3 / 4 * (β * dn mis n) - (b - β) * W) (𝓝[<] b)
        (𝓝 (3 / 4 * (b * dn mis n) - (b - b) * W)) :=
      (Continuous.tendsto (by fun_prop) b).mono_left nhdsWithin_le_nhds
    have t2 : 0 < 3 / 4 * (b * dn mis n) - (b - b) * W := by
      rw [sub_self, zero_mul, sub_zero]; positivity
    have t3 : ∀ᶠ β in 𝓝[<] b, b / 2 ≤ β ∧ β < b ∧ (b - β) * W < 3 / 4 * (β * dn mis n) := by
      filter_upwards [t1.eventually (lt_mem_nhds t2), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (lt_mem_nhds (show b / 2 < b by linarith))] with β h1 h2 h3
      exact ⟨h3.le, h2, by linarith⟩
    obtain ⟨β, h1, h2, h3⟩ := t3.exists
    refine ⟨(trans n hn β h1 h2 h3).1, ?_⟩
    have := le_of_tendsto t1 (t3.mono fun β h => (trans n hn β h.1 h.2.1 h.2.2).2)
    simpa using this
  have fin : ∀ n, chi (ct J mis b n) ≠ ⊤ := by
    have mono : ∀ n k, chi (ct J mis b n) ≤ chi (ct J mis b (n + k)) := by
      intro n k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine ih.trans ?_
        rw [← add_assoc, ct_succ S b0.le (n + k)]
        exact chi_mono fun x => by simp
    exact fun n => ne_top_of_le_ne_top (lim (n + n₁) (by omega)).1 (mono n n₁)
  have hA : ∀ n, 1 ≤ aa J mis b n := fun n => one_le_aa (fin n)
  -- divergence at the critical point
  have top : chi (scal b J) = ⊤ := by
    by_contra hχ
    obtain ⟨X, hX⟩ : ∃ X, X = (chi (scal b J)).toReal := ⟨_, rfl⟩
    have X0 : 0 ≤ X := by rw [hX]; exact ENNReal.toReal_nonneg
    obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 * (X + 1) * (W + 1)) := ⟨_, rfl⟩
    have ε0 : 0 < ε := by rw [hε]; positivity
    have hs := (sprinkle_real (scal_sym hJ ε) hχ (tot_scal hJ ε) (by
      rw [tot_scal_real hJ ε0.le, ← hW, ← hX, hε]
      have : X * (1 / (2 * (X + 1) * (W + 1)) * W) = (X * W) / (2 * (X + 1) * (W + 1)) := by ring
      rw [this, div_lt_one (by positivity)]
      nlinarith [mul_nonneg X0 W0])).1
    rw [← scal_add hJ b0.le ε0.le] at hs
    exact hs (crit_infinite hJ hP hb (by linarith))
  have lower : ∀ n, 1 ≤ aa J mis b n * (b * dn mis n) := by
    intro n
    by_contra hlt
    push Not at hlt
    have := (sprinkle_real (scal_sym (S.mis_int n) b) (fin n) (tot_scal (S.mis_int n) b) (by
      rw [tot_scal_real (S.mis_int n) b0.le]; exact hlt)).1
    rw [← ct_full S b0.le n] at this
    exact this top
  have q3 : 0 < q ^ 3 := pow_pos q0 3
  obtain ⟨r, hr⟩ : ∃ r, r = p / q ^ 3 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r < 1 := by rw [hr]; exact (div_lt_one q3).2 S.p_lt
  -- the sharp first-moment lower bound
  obtain ⟨K, hK⟩ : ∃ K, K = 36 * (4 / (3 * b * c * q)) ^ 3 := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have q1' : 0 < 1 - q := by linarith
  have cb : ∀ n, n₁ ≤ n → (p * q) ^ n * aa J mis b (n + 1) ^ 3 ≤
        (4 / (3 * b * c * q)) ^ 3 * r ^ n * q ^ n ∧
      (p * q) ^ n * aa J mis b (n + 1) ^ 4 ≤ (4 / (3 * b * c * q)) ^ 4 * r ^ n := by
    intro n hn
    rw [hr]
    exact cube_bound S b0 le_rfl (by linarith [hA (n + 1)])
      (aa_bound S b0 (hn₁.trans hn) (hA _) (lim (n + 1) (by omega)).2)
  have sharp : ∀ n, n₁ ≤ n → b * dn mis n - b * (K / (1 - q)) * (r * q) ^ n ≤ 1 / aa J mis b n := by
    intro n hn
    have := descend (f := fun n => 1 / aa J mis b n - b * dn mis n + b * (K / (1 - q)) * (r * q) ^ n)
      (g := fun n => b * dn mis n) (n₁ := n₁) (fun n hn => ?_) (fun n hn => ?_)
      (by simpa using (dn_tendsto S).const_mul b) n hn
    · linarith
    · have h1 := (scale_step S b0.le (fin (n + 1))).1
      have h2 := mul_le_mul_of_nonneg_left (cb n hn).1 (show 0 ≤ 36 * b by positivity)
      have h3 : b * K * (r * q) ^ n ≤ b * (K / (1 - q)) * (r * q) ^ n -
          b * (K / (1 - q)) * (r * q) ^ (n + 1) := by
        have e : b * (K / (1 - q)) * (r * q) ^ n - b * (K / (1 - q)) * (r * q) ^ (n + 1) =
            b * (r * q) ^ n * (K / (1 - q) * (1 - r * q)) := by rw [pow_succ]; ring
        rw [e]
        have h4 : K ≤ K / (1 - q) * (1 - r * q) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ q1']
          have : r * q ≤ 1 * q := by gcongr
          exact mul_le_mul_of_nonneg_left (by linarith) K0.le
        calc _ = b * (r * q) ^ n * K := by ring
          _ ≤ _ := by gcongr
      have h5 : 36 * b * ((4 / (3 * b * c * q)) ^ 3 * r ^ n * q ^ n) = b * K * (r * q) ^ n := by
        rw [hK, mul_pow r q]; ring
      rw [h5] at h2
      linarith
    · have h1 : 0 < 1 / aa J mis b n := one_div_pos.2 (by linarith [hA n])
      have h2 : 0 ≤ b * (K / (1 - q)) * (r * q) ^ n := by positivity
      linarith
  refine ⟨fin, lower, fun ε hε => ?_, ?_⟩
  · -- the upper bound for the product
    obtain ⟨N, hN0, hN⟩ := small_scale S (K / (1 - q) / c) (ε := ε / (1 + ε)) (by positivity)
    refine ⟨max N n₁, fun n hn => ?_⟩
    have hn1 : n₁ ≤ n := (le_max_right _ _).trans hn
    have h1 := sharp n hn1
    have h2 := hN n ((le_max_left _ _).trans hn)
    rw [← hr] at h2
    have h3 := dn_low S (hn₁.trans hn1)
    have h4 : b * (K / (1 - q)) * (r * q) ^ n ≤ b * dn mis n * (ε / (1 + ε)) := by
      calc _ = b * (K / (1 - q) / c * r ^ n) * (c * q ^ n) := by
            rw [mul_pow]; field_simp
        _ ≤ b * (ε / (1 + ε)) * dn mis n := by
            have : 0 ≤ ε / (1 + ε) := by positivity
            gcongr
        _ = _ := by ring
    have h5 : b * dn mis n * (1 / (1 + ε)) ≤ 1 / aa J mis b n := by
      have : 1 / (1 + ε) = 1 - ε / (1 + ε) := by field_simp; ring
      rw [this]; linarith
    have hA0 : 0 < aa J mis b n := by linarith [hA n]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hA0] at h5
    linarith
  · -- the second moment
    obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 432 * b * (4 / (3 * b * c * q)) ^ 4 := ⟨_, rfl⟩
    have K₂0 : 0 < K₂ := by rw [hK₂]; positivity
    have r1' : 0 < 1 - r := by linarith
    obtain ⟨N, hN0, hN⟩ := small_scale S (K₂ / (1 - r)) (ε := 1 / 2) (by norm_num)
    obtain ⟨M, hM⟩ : ∃ M, M = max N n₁ := ⟨_, rfl⟩
    have hMN : N ≤ M := by rw [hM]; exact le_max_left _ _
    have hMn : n₁ ≤ M := by rw [hM]; exact le_max_right _ _
    have hNM := hN M hMN
    rw [← hr] at hNM
    obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun n => (mom (ct J mis b n) 2).toReal / aa J mis b n ^ 3 :=
      ⟨_, rfl⟩
    have ypos : 0 < y M := by
      rw [hy]
      have h1 : (1 : ℝ≥0∞) ≤ mom (ct J mis b M) 2 := by
        calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂tlaw (ct J mis b M) := by simp
          _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_vol_cluster ω 0)
      have h2 := ENNReal.toReal_mono (mom_two_ne_top (fin M)) h1
      have h3 := hA M
      have h4 : 0 < (mom (ct J mis b M) 2).toReal := by
        rw [ENNReal.toReal_one] at h2; linarith
      have h5 : 0 < aa J mis b M := by linarith
      positivity
    have ystep : ∀ n, M ≤ n → y n * (1 - K₂ * r ^ n) ≤ y (n + 1) := by
      intro n hn
      have h1 := (scale_step S b0.le (fin (n + 1))).2
      have h2 := mul_le_mul_of_nonneg_left (cb n (hMn.trans hn)).2 (show 0 ≤ 432 * b by positivity)
      rw [hy]
      refine le_trans ?_ h1
      refine mul_le_mul_of_nonneg_left ?_ (by unfold aa; positivity)
      rw [hK₂]; linarith
    have ind : ∀ k, y M * (1 - K₂ / (1 - r) * (r ^ M - r ^ (M + k))) ≤ y (M + k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hrM : r ^ (M + k) ≤ r ^ M := pow_le_pow_of_le_one r0.le r1.le (by omega)
        have hk1 : K₂ * r ^ (M + k) ≤ 1 := by
          have : K₂ ≤ K₂ / (1 - r) := by
            rw [le_div_iff₀ r1']; nlinarith [mul_pos K₂0 r0]
          calc _ ≤ K₂ / (1 - r) * r ^ M := by gcongr
            _ ≤ 1 := hNM.trans (by norm_num)
        have e : K₂ / (1 - r) * (r ^ M - r ^ (M + (k + 1))) =
            K₂ / (1 - r) * (r ^ M - r ^ (M + k)) + K₂ * r ^ (M + k) := by
          rw [← add_assoc, pow_succ]; field_simp; ring
        obtain ⟨s, hs⟩ : ∃ s, s = K₂ / (1 - r) * (r ^ M - r ^ (M + k)) := ⟨_, rfl⟩
        have s0 : 0 ≤ s := by
          rw [hs]; exact mul_nonneg (by positivity) (by linarith)
        obtain ⟨u, hu⟩ : ∃ u, u = K₂ * r ^ (M + k) := ⟨_, rfl⟩
        have u0 : 0 ≤ u := by rw [hu]; positivity
        have h1 := ystep (M + k) (by omega)
        rw [e, ← hs, ← hu]
        rw [← hs] at ih
        rw [← hu] at h1 hk1
        refine le_trans ?_ h1
        calc y M * (1 - (s + u)) ≤ y M * (1 - s) * (1 - u) := by
              have : 0 ≤ y M * (s * u) := by positivity
              nlinarith [this]
          _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)
    refine ⟨y M / 2, by positivity, M, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h1 : y M / 2 ≤ y (M + k) := by
      refine le_trans ?_ (ind k)
      have h2 : K₂ / (1 - r) * (r ^ M - r ^ (M + k)) ≤ 1 / 2 := by
        refine le_trans ?_ hNM
        have : 0 ≤ r ^ (M + k) := by positivity
        have h3 : 0 ≤ K₂ / (1 - r) := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) h3
      calc y M / 2 = y M * (1 - 1 / 2) := by ring
        _ ≤ _ := by gcongr
    have hA0 : 0 < aa J mis b (M + k) := by linarith [hA (M + k)]
    have h2 : y (M + k) = (mom (ct J mis b (M + k)) 2).toReal / aa J mis b (M + k) ^ 3 := by rw [hy]
    rw [h2, le_div_iff₀ (by positivity)] at h1
    exact h1

end Boot

/-! ### Part M: the critical tail -/

/-- The bounded concave function `s / (n + s)`, equal to one at infinity. -/
def Fs (n : ℝ≥0) (s : ℝ≥0∞) : ℝ≥0∞ := (1 + n * s⁻¹)⁻¹

lemma Fs_coe {n : ℝ≥0} (hn : 0 < n) (a : ℝ≥0) : Fs n a = ((a / (n + a) : ℝ≥0) : ℝ≥0∞) := by
  by_cases h : a = 0
  · subst h
    have : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    simp [Fs, ENNReal.mul_top this]
  · have h1 : (1 + n * a⁻¹) ≠ 0 := by positivity
    have e : (a / (n + a) : ℝ≥0) = (1 + n * a⁻¹)⁻¹ := by
      have : n + a ≠ 0 := by positivity
      field_simp
      ring
    rw [e, ENNReal.coe_inv h1, Fs]
    push_cast
    rw [ENNReal.coe_inv h]

lemma Fs_top (n : ℝ≥0) : Fs n ⊤ = 1 := by simp [Fs]
lemma Fs_zero {n : ℝ≥0} (hn : 0 < n) : Fs n 0 = 0 := by
  have := Fs_coe hn 0
  simpa using this

lemma Fs_mono (n : ℝ≥0) : Monotone (Fs n) := fun a b h => by
  unfold Fs
  exact ENNReal.inv_le_inv.2 (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 h)))

lemma Fs_le_one (n : ℝ≥0) (s : ℝ≥0∞) : Fs n s ≤ 1 := by
  rw [← Fs_top n]; exact Fs_mono n le_top

lemma Fs_cont (n : ℝ≥0) : Continuous (Fs n) := by
  unfold Fs
  exact (continuous_const.add ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
    continuous_inv)).inv

lemma Fs_compl {n : ℝ≥0} (hn : 0 < n) (a : ℝ≥0) :
    1 - Fs n a = ((n / (n + a) : ℝ≥0) : ℝ≥0∞) := by
  rw [Fs_coe hn, ← ENNReal.coe_one, ← ENNReal.coe_sub]
  congr 1
  refine tsub_eq_of_eq_add ?_
  have : n + a ≠ 0 := by positivity
  rw [← add_div, div_self this]

lemma Fs_step {n : ℝ≥0} (hn : 0 < n) (a b : ℝ≥0∞) :
    Fs n (a + b) ≤ Fs n a + (1 - Fs n a) * Fs n b := by
  by_cases ha : a = ⊤
  · rw [ha, Fs_top]; exact (Fs_le_one _ _).trans (by simp)
  by_cases hb : b = ⊤
  · rw [hb, Fs_top, mul_one]
    exact (Fs_le_one _ _).trans (by rw [add_tsub_cancel_of_le (Fs_le_one _ _)])
  obtain ⟨a, rfl⟩ := exists_coe ha
  obtain ⟨b, rfl⟩ := exists_coe hb
  rw [Fs_compl hn, ← ENNReal.coe_add, Fs_coe hn, Fs_coe hn, Fs_coe hn, ← ENNReal.coe_mul,
    ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  have n0 : (0 : ℝ) < n := hn
  have a0 : (0 : ℝ) ≤ a := a.2
  have b0 : (0 : ℝ) ≤ b := b.2
  have e : (a : ℝ) / (n + a) + n / (n + a) * (b / (n + b)) =
      (a * (n + b) + n * b) / ((n + a) * (n + b)) := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg a0 b0, mul_nonneg n0.le (mul_nonneg a0 b0), mul_nonneg a0 (mul_nonneg a0 b0),
    mul_nonneg b0 (mul_nonneg a0 b0)]

lemma Fs_tsum {ι : Type*} {n : ℝ≥0} (hn : 0 < n) (t : ι → ℝ≥0∞) :
    Fs n (∑' i, t i) ≤ ∑' i, Fs n (t i) := by
  classical
  have h : Tendsto (fun s : Finset ι => Fs n (∑ i ∈ s, t i)) atTop (𝓝 (Fs n (∑' i, t i))) :=
    ((Fs_cont n).tendsto _).comp ENNReal.summable.hasSum
  refine le_of_tendsto' h fun s => le_trans ?_ (ENNReal.sum_le_tsum s)
  induction s using Finset.induction_on with
  | empty => simp [Fs_zero hn]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Fs_step hn _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ 1 * Fs n (∑ i ∈ s, t i) := mul_le_mul' tsub_le_self le_rfl
      _ ≤ _ := by rw [one_mul]; exact ih

lemma Fs_le {n : ℝ≥0} (hn : 0 < n) (s : ℝ≥0∞) : Fs n s ≤ s * (n : ℝ≥0∞)⁻¹ := by
  by_cases hs : s = ⊤
  · rw [hs, ENNReal.top_mul (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)]; exact le_top
  obtain ⟨a, rfl⟩ := exists_coe hs
  rw [Fs_coe hn, ← ENNReal.coe_inv hn.ne', ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← div_eq_mul_inv]
  gcongr
  simp

lemma half_le_Fs {n : ℝ≥0} (hn : 0 < n) {s : ℝ≥0∞} (h : (n : ℝ≥0∞) ≤ s) : 1 ≤ 2 * Fs n s := by
  calc (1 : ℝ≥0∞) = 2 * Fs n n := by
        rw [Fs_coe hn]
        have : (n / (n + n) : ℝ≥0) = 2⁻¹ := by field_simp; norm_num
        rw [this, ENNReal.coe_inv two_ne_zero]
        exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
    _ ≤ _ := mul_le_mul' le_rfl (Fs_mono n h)

lemma measurable_Fs (n : ℝ≥0) : Measurable (Fs n) := (Fs_cont n).measurable

lemma tail_rec {J H : Site d → ℝ≥0} (hH : Sym H) (hJ : chi J ≠ ⊤) {n : ℝ≥0} (hn : 0 < n) :
    ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw (J + H) ≤ ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw J +
      (∫⁻ ω, (1 - Fs n (vol (cluster ω 0))) * vol (cluster ω 0) ∂tlaw J) * tot H *
        ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw (J + H) := by
  have mg : ∀ z, Measurable fun ω : Config d => Fs n (vol (cluster ω z)) := fun z =>
    (measurable_Fs n).comp (measurable_vol_cluster z)
  have h1 := sprinkle_gen (J := J) (ψ := fun A => 1 - Fs n (vol A))
    (g := fun z ω => Fs n (vol (cluster ω z))) hH mg
    (M := ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw (J + H)) (fun z T => by
      rw [← lintegral_cluster (J + H) z (Fs n) (measurable_Fs n)]
      exact lintegral_mono fun ω => Fs_mono n (mono_vol_cluster z (mask_le T ω))) hJ
  have mf : Measurable fun q : Config d × Config d => Fs n (vol (cluster q.1 0)) :=
    (mg 0).comp measurable_fst
  have h2 : ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw J =
      ∫⁻ q : Config d × Config d, Fs n (vol (cluster q.1 0)) ∂(tlaw J).prod (tlaw H) := by
    rw [lintegral_prod _ mf.aemeasurable]
    simp
  refine le_trans ?_ (add_le_add le_rfl h1)
  rw [h2, ← lintegral_add_left mf]
  have h3 : ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw (J + H) =
      ∫⁻ q : Config d × Config d, Fs n (vol (cluster (q.1 ⊔ q.2) 0)) ∂(tlaw J).prod (tlaw H) := by
    rw [show tlaw (J + H) = law (bw J + bw H) by rw [← bw_add]]
    exact lintegral_add' _ _ (mg 0)
  rw [h3]
  refine lintegral_mono fun q => ?_
  have h4 := vol_exit_le (B := cluster (q.1 ⊔ q.2) 0) (K := cluster q.1 0)
    (p := fun a z => (a ∈ cluster q.1 0 ∧ z ∉ cluster q.1 0) ∧ z ∈ neighbours q.2 a)
    (C := fun z => cluster (mask (touch (cluster q.1 0))ᶜ (q.1 ⊔ q.2)) z)
    fun y hy hyK => by
      obtain ⟨a, z, h1, h2, h3⟩ := union_exit_cluster hy hyK
      exact ⟨a, z, ⟨h1, h2⟩, h3⟩
  refine (Fs_mono n h4).trans ((Fs_step hn _ _).trans ?_)
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  refine (Fs_tsum hn _).trans (ENNReal.tsum_le_tsum fun a => ?_)
  refine (Fs_tsum hn _).trans (ENNReal.tsum_le_tsum fun z => ?_)
  by_cases hp : (a ∈ cluster q.1 0 ∧ z ∉ cluster q.1 0) ∧ z ∈ neighbours q.2 a
  · rw [I_true hp, I_true hp.1, I_true hp.2, one_mul, one_mul, one_mul]
  · rw [I_false hp, zero_mul, Fs_zero hn]; exact zero_le

lemma tail_B {J : Site d → ℝ≥0} (hJ : chi J ≠ ⊤) {n : ℝ≥0} (hn : 0 < n) (l : ℝ≥0) :
    ∫⁻ ω, (1 - Fs n (vol (cluster ω 0))) * vol (cluster ω 0) ∂tlaw J + 2 * l * mom J 2 ≤
      chi J + l ^ 2 * (n * mom J 2 + mom J 3) := by
  have mv : Measurable fun ω : Config d => vol (cluster ω 0) := measurable_vol_cluster 0
  have m2 : Measurable fun ω : Config d => vol (cluster ω 0) ^ 2 := mv.pow_const 2
  have m3 : Measurable fun ω : Config d => vol (cluster ω 0) ^ 3 := mv.pow_const 3
  have m2' : Measurable fun ω : Config d => 2 * (l : ℝ≥0∞) * vol (cluster ω 0) ^ 2 := m2.const_mul _
  have m2'' : Measurable fun ω : Config d => (n : ℝ≥0∞) * vol (cluster ω 0) ^ 2 := m2.const_mul _
  have m4 : Measurable fun ω : Config d =>
      (n : ℝ≥0∞) * vol (cluster ω 0) ^ 2 + vol (cluster ω 0) ^ 3 := m2''.add m3
  rw [mom, mom, chi, ← lintegral_const_mul _ m2, ← lintegral_add_right _ m2',
    ← lintegral_const_mul _ m2, ← lintegral_add_left m2'', ← lintegral_const_mul _ m4,
    ← lintegral_add_left mv]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_lt_top mv hJ] with ω hω
  obtain ⟨k, hk⟩ := exists_coe hω.ne
  rw [hk, Fs_compl hn]
  have key : n / (n + k) * k + 2 * l * k ^ 2 ≤ k + l ^ 2 * (n * k ^ 2 + k ^ 3) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have n0 : (0 : ℝ) < n := hn
    have k0 : (0 : ℝ) ≤ k := k.2
    have nk : (0 : ℝ) < n + k := by linarith
    have e : (k : ℝ) + l ^ 2 * (n * k ^ 2 + k ^ 3) - (n / (n + k) * k + 2 * l * k ^ 2) =
        (k * (1 - l * (n + k))) ^ 2 / (n + k) := by field_simp; ring
    have : 0 ≤ ((k : ℝ) * (1 - l * (n + k))) ^ 2 / (n + k) := by positivity
    linarith
  exact_mod_cast key

lemma tail_main {J H : Site d → ℝ≥0} (hH : Sym H) (hJ : chi J ≠ ⊤) (hD : tot H ≠ ⊤) {n : ℕ}
    (hn : 1 ≤ n) {c₂ κ : ℝ} (hc : 0 < c₂) (hκ : 0 ≤ κ)
    (h1 : c₂ * (chi J).toReal ^ 3 ≤ (mom J 2).toReal) (h2 : (n : ℝ) ≤ κ * (chi J).toReal ^ 2)
    (h3 : (chi J).toReal * (tot H).toReal ≤ 1 + c₂ / (κ + 9) / 2) :
    (tlaw (J + H) {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)}).toReal ≤
      4 / (c₂ / (κ + 9)) * ((chi J).toReal / n) := by
  have hn0 : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨η, hη⟩ : ∃ η, η = c₂ / (κ + 9) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  rw [← hη] at h3 ⊢
  have mg : Measurable fun ω : Config d => Fs n (vol (cluster ω 0)) :=
    (measurable_Fs n).comp (measurable_vol_cluster 0)
  have ms : MeasurableSet {ω : Config d | (n : ℝ≥0∞) ≤ vol (cluster ω 0)} :=
    measurable_vol_cluster 0 measurableSet_Ici
  -- Markov
  have hM : tlaw (J + H) {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)} ≤
      2 * ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw (J + H) := by
    rw [← lintegral_I _ ms, ← lintegral_const_mul _ mg]
    refine lintegral_mono fun ω => ?_
    by_cases h : (n : ℝ≥0∞) ≤ vol (cluster ω 0)
    · rw [I_true h]; exact half_le_Fs hn0 (by simpa using h)
    · rw [I_false h]; exact zero_le
  have hrec := tail_rec hH hJ hn0
  have hA : ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw J ≤ chi J * ((n : ℝ≥0) : ℝ≥0∞)⁻¹ := by
    rw [chi, ← lintegral_mul_const _ (measurable_vol_cluster 0)]
    exact lintegral_mono fun ω => Fs_le hn0 _
  obtain ⟨A, hAe⟩ := exists_coe hJ
  obtain ⟨m, hm⟩ := exists_coe (mom_two_ne_top hJ)
  obtain ⟨D, hDe⟩ := exists_coe hD
  have A1 : (1 : ℝ) ≤ A := by
    have := one_le_chi J; rw [hAe] at this; exact_mod_cast this
  have A0 : (0 : ℝ) < A := by linarith
  have hBf : ∫⁻ ω, (1 - Fs n (vol (cluster ω 0))) * vol (cluster ω 0) ∂tlaw J ≠ ⊤ := by
    refine ne_top_of_le_ne_top hJ (lintegral_mono fun ω => ?_)
    exact mul_le_of_le_one_left zero_le tsub_le_self
  have hgf : ∫⁻ ω, Fs n (vol (cluster ω 0)) ∂tlaw (J + H) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono fun ω => Fs_le_one n _).trans (by simp))
  obtain ⟨B, hB⟩ := exists_coe hBf
  obtain ⟨g, hg⟩ := exists_coe hgf
  obtain ⟨l, hl⟩ : ∃ l : ℝ≥0, l = (n + 9 * A ^ 2)⁻¹ := ⟨_, rfl⟩
  have hb := (tail_B hJ hn0 l).trans (add_le_add le_rfl (mul_le_mul' le_rfl
    (add_le_add le_rfl (mom_step J 1))))
  norm_num at hb
  rw [hB, hm, hAe] at hb
  have hb' : (B : ℝ) + 2 * l * m ≤ A + l ^ 2 * (n * m + 9 * (A ^ 2 * m)) := by exact_mod_cast hb
  have hl' : (l : ℝ) * (n + 9 * A ^ 2) = 1 := by
    rw [hl]; push_cast; exact inv_mul_cancel₀ (by positivity)
  have hb2 : (B : ℝ) + l * m ≤ A := by
    have : (l : ℝ) ^ 2 * (n * m + 9 * (A ^ 2 * m)) = l * m * (l * (n + 9 * A ^ 2)) := by ring
    rw [this, hl', mul_one] at hb'
    linarith
  rw [hAe] at h1 h2 h3 ⊢
  rw [hm] at h1
  rw [hDe] at h3
  simp only [ENNReal.coe_toReal] at h1 h2 h3 ⊢
  have hlm : η * A ≤ l * m := by
    have h5 : (l : ℝ) = 1 / (n + 9 * A ^ 2) := by rw [hl]; push_cast; rw [one_div]
    rw [h5, one_div_mul_eq_div, le_div_iff₀ (by positivity), hη]
    calc c₂ / (κ + 9) * A * (n + 9 * A ^ 2) ≤ c₂ / (κ + 9) * A * (κ * A ^ 2 + 9 * A ^ 2) := by
          gcongr
      _ = c₂ * A ^ 3 := by field_simp
      _ ≤ m := h1
  have hBD : (B : ℝ) * D ≤ 1 - η / 2 := by
    have h5 : (B : ℝ) ≤ A * (1 - η) := by linarith
    have h6 : 0 ≤ 1 - η := by
      by_contra h
      push Not at h
      have : (0 : ℝ) ≤ B := B.2
      nlinarith
    calc (B : ℝ) * D ≤ A * (1 - η) * D := mul_le_mul_of_nonneg_right h5 D.2
      _ = (A * D) * (1 - η) := by ring
      _ ≤ (1 + η / 2) * (1 - η) := by gcongr
      _ ≤ _ := by nlinarith
  have hrec' : (g : ℝ) ≤ A * (n : ℝ)⁻¹ + B * D * g := by
    have h5 := hrec.trans (add_le_add hA le_rfl)
    rw [hg, hB, hDe, hAe, ← ENNReal.coe_inv hn0.ne'] at h5
    exact_mod_cast h5
  have hg2 : (g : ℝ) * (η / 2) ≤ A / n := by
    have h5 : (B : ℝ) * D * g ≤ (1 - η / 2) * g := mul_le_mul_of_nonneg_right hBD g.2
    rw [div_eq_mul_inv (A : ℝ)]; linarith
  have hfin : (tlaw (J + H) {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)}).toReal ≤ 2 * g := by
    rw [hg] at hM
    have := ENNReal.toReal_mono (by finiteness) hM
    simpa using this
  refine hfin.trans ?_
  calc 2 * (g : ℝ) = 4 / η * (g * (η / 2)) := by field_simp; ring
    _ ≤ _ := by gcongr

lemma critical_tail {J : Site d → ℝ} {mis : ℕ → Site d → ℝ} {p q c C : ℝ} {n₀ : ℕ}
    (hJ : Interaction J) (S : Scales J mis p q c C n₀) {P : ℝ → Measure (Config d)}
    (hP : Percolation J P) {b : ℝ} (hb : Critical P b) : SquareRootTail (P b) := by
  have b0 : 0 < b := hb.1
  have q0 := S.q_pos
  have q1 := S.q_lt
  have c0 := S.c_pos
  obtain ⟨fin, low, up, c₂, hc₂, N₂, hN₂⟩ := critical_scales hJ S hP hb
  have hA : ∀ n, 1 ≤ aa J mis b n := fun n => one_le_aa (fin n)
  have C0 : 0 < C := by
    have h1 := (dn_low S le_rfl).trans (S.up n₀)
    have h2 := pow_pos q0 n₀
    nlinarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (b * C) ^ 2 / q ^ 2 := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = c₂ / (κ + 9) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  obtain ⟨N₁, hN₁⟩ := up (min (η / 2) 1) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, N = max (max N₁ N₂) n₀ := ⟨_, rfl⟩
  have Q1 : 1 < (q ^ 2)⁻¹ := (one_lt_inv₀ (by positivity)).2 (pow_lt_one₀ q0.le q1 two_ne_zero)
  have main : ∀ n : ℕ, 1 ≤ n → ((q ^ 2)⁻¹) ^ N ≤ n →
      (tlaw (scal b J) {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)}).toReal ≤
        8 / (η * b * c) / √n := by
    intro n hn hnN
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hnr Q1
    have hNm : N ≤ m := by
      have := hnN.trans_lt hm2
      have := (pow_lt_pow_iff_right₀ Q1).1 this
      omega
    have m1 : N₁ ≤ m := le_trans (by rw [hN]; simp) hNm
    have m2 : N₂ ≤ m := le_trans (by rw [hN]; simp) hNm
    have m0 : n₀ ≤ m := le_trans (by rw [hN]; simp) hNm
    have hqm : 0 < q ^ m := pow_pos q0 m
    have hA0 : 0 < aa J mis b m := by linarith [hA m]
    have hup := hN₁ m m1
    have a1 : 1 ≤ aa J mis b m * (b * (C * q ^ m)) := (low m).trans (by gcongr; exact S.up m)
    have a2 : aa J mis b m * (b * (c * q ^ m)) ≤ 2 := by
      calc _ ≤ aa J mis b m * (b * dn mis m) := by gcongr; exact dn_low S m0
        _ ≤ 1 + min (η / 2) 1 := hup
        _ ≤ 2 := by linarith [min_le_right (η / 2) 1]
    have hn2 : (n : ℝ) ≤ κ * aa J mis b m ^ 2 := by
      have h5 : (n : ℝ) * (q ^ (m + 1)) ^ 2 ≤ 1 := by
        have h6 : ((q ^ 2)⁻¹) ^ (m + 1) * (q ^ (m + 1)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm (m + 1) 2, pow_mul, ← mul_pow, inv_mul_cancel₀ (by positivity),
            one_pow]
        rw [← h6]; gcongr
      have h7 : 1 ≤ (aa J mis b m * (b * (C * q ^ m))) ^ 2 := one_le_pow₀ a1
      have h8 : (n : ℝ) * (q ^ (m + 1)) ^ 2 ≤ κ * aa J mis b m ^ 2 * (q ^ (m + 1)) ^ 2 := by
        refine (h5.trans h7).trans (le_of_eq ?_)
        rw [hκ]; field_simp; ring
      exact le_of_mul_le_mul_right h8 (by positivity)
    have key := tail_main (J := ct J mis b m) (H := scal b (mis m)) (scal_sym (S.mis_int m) b)
      (fin m) (tot_scal (S.mis_int m) b) hn hc₂ κ0 (hN₂ m m2) hn2 (by
        rw [tot_scal_real (S.mis_int m) b0.le, ← hη]
        exact hup.trans (by linarith [min_le_left (η / 2) 1]))
    rw [← ct_full S b0.le m, ← hη] at key
    refine key.trans ?_
    have hs : (q ^ m)⁻¹ ≤ √n := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [inv_pow, ← pow_mul, mul_comm m 2, pow_mul, ← inv_pow]; exact hm1
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have h9 : aa J mis b m ≤ 2 / (b * c) * √n := by
      calc aa J mis b m ≤ 2 / (b * c) * (q ^ m)⁻¹ := by
            rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]; linarith
        _ ≤ _ := by gcongr
    calc _ ≤ 4 / η * (2 / (b * c) * √n / n) := by
          gcongr; exact h9
      _ = 8 / (η * b * c) * (√n / n) := by field_simp; norm_num
      _ = _ := by rw [Real.sqrt_div_self']; ring
  refine ⟨8 / (η * b * c) + √(((q ^ 2)⁻¹) ^ N), by positivity, fun n hn => ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  rw [perc_eq hJ hP b0.le, measureReal_def]
  simp_rw [← natCast_le_vol]
  by_cases h : ((q ^ 2)⁻¹) ^ N ≤ n
  · refine (main n hn h).trans ?_
    gcongr
    linarith [Real.sqrt_nonneg (((q ^ 2)⁻¹) ^ N)]
  · push Not at h
    have h1 : (tlaw (scal b J) {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)}).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := tlaw (scal b J)) (s := {ω | (n : ℝ≥0∞) ≤ vol (cluster ω 0)}))
      simpa using this
    refine h1.trans ?_
    rw [le_div_iff₀ hs0, one_mul]
    have h2 := Real.sqrt_le_sqrt h.le
    have h3 : 0 < 8 / (η * b * c) := by positivity
    linarith

/-! ### Part N: open patterns in the limit -/

lemma biased_ge {J : Site d → ℝ≥0} (h : chi J ≠ ⊤) (F : Finset (Bond d)) :
    tlaw J {ω | ∀ e ∈ F, ω e = 1} ≤ biased (tlaw J) {ω | ∀ e ∈ F, ω e = 1} := by
  have ms : MeasurableSet {ω : Config d | ∀ e ∈ F, ω e = 1} := by
    have : {ω : Config d | ∀ e ∈ F, ω e = 1} = ⋂ e ∈ F, {ω | ω e = 1} := by ext ω; simp
    rw [this]; exact Finset.measurableSet_biInter F fun e _ => ms_open e
  have h1 := harris_mono_fin (bw J) F (measurable_I ms) (measurable_vol_cluster 0)
    (fun ω η h => I_mono fun h' e he => one_of_le (h e) (h' e he)) (mono_vol_cluster 0)
    (fun ω => I_congr ⟨fun h' e he => (mask_eq_one.1 (h' e he)).2,
      fun h' e he => mask_eq_one.2 ⟨he, h' e he⟩⟩)
  rw [lintegral_I _ ms] at h1
  rw [biased_apply J ms]
  calc _ = (chi J)⁻¹ * (tlaw J {ω | ∀ e ∈ F, ω e = 1} * chi J) := by
        rw [mul_comm (tlaw J _), ← mul_assoc, ENNReal.inv_mul_cancel (chi_pos J).ne' h, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl h1

lemma limit_open_pos {J : Site d → ℝ} (hJ : Interaction J) (hJ0 : ∀ x, x ≠ 0 → 0 < J x)
    {P : ℝ → Measure (Config d)} {b : ℝ} (hP : Percolation J P) (hb : Critical P b)
    {μ : Measure (Config d)} (hμ : BiasLimit P b μ) (F : Finset (Bond d)) :
    0 < μ {ω | ∀ e ∈ F, ω e = 1} := by
  obtain ⟨-, u, hu, hc⟩ := hμ
  have hw : ∀ e : Bond d, 0 < bondWeight J e := by
    intro e
    obtain ⟨x, y, hxy, rfl⟩ := exists_bd e
    have h1 := bw_scal hJ (zero_le_one' ℝ) (bd x y hxy)
    rw [bw_bd (scal_sym hJ 1), scal_coe hJ zero_le_one, one_mul, one_mul] at h1
    rw [← h1]
    exact hJ0 _ (sub_ne_zero.2 hxy.symm)
  have h1 : Tendsto (fun n => ENNReal.ofReal (∏ e ∈ F, (1 - Real.exp (-(u n * bondWeight J e)))))
      atTop (𝓝 (ENNReal.ofReal (∏ e ∈ F, (1 - Real.exp (-(b * bondWeight J e)))))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hcont : Continuous fun a : ℝ => ∏ e ∈ F, (1 - Real.exp (-(a * bondWeight J e))) := by
      fun_prop
    exact (hcont.tendsto b).comp hu.2
  have h2 := hc F 1
  simp only [Pi.one_apply] at h2
  refine lt_of_lt_of_le ?_ (le_of_tendsto_of_tendsto' h1 h2 fun n => ?_)
  · refine ENNReal.ofReal_pos.2 (Finset.prod_pos fun e _ => ?_)
    have : Real.exp (-(b * bondWeight J e)) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (neg_lt_zero.2 (mul_pos hb.1 (hw e)))
    linarith
  · have h3 := (hP (u n) (hu.1 n).1)
    have := h3.1
    rw [← h3.2 F, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      perc_eq hJ hP (hu.1 n).1]
    exact biased_ge (crit_finite hJ hP hb (hu.1 n).2) F

lemma kernel_pos (d : ℕ) (α : ℝ) {x : Site d} (h : x ≠ 0) : 0 < exactKernel d α x := by
  rw [exactKernel_of_ne h]
  exact Real.rpow_pos_of_pos (by linarith [one_le_nrm h]) _

end Development

/-! ### End of the auxiliary development -/

/-- Subcritical normalization, existence of limits, their almost-sure support and the sharp
exploration-record comparison with the ordinary critical law. -/
theorem susceptibility_limits {d : ℕ} (hd : 1 ≤ d) (J : Site d → ℝ)
    (P : ℝ → Measure (Config d)) (b : ℝ)
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b) :
    (∀ a : ℝ, 0 ≤ a → a < b →
      0 < susceptibility (P a) ∧ susceptibility (P a) < ⊤ ∧
        IsProbabilityMeasure (biased (P a))) ∧
    (∀ u : ℕ → ℝ, FromBelow u b →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (Config d),
        IsProbabilityMeasure μ ∧ BiasConverges P (u ∘ φ) μ) ∧
    (∃ μ : Measure (Config d), BiasLimit P b μ) ∧
    ∀ μ : Measure (Config d), BiasLimit P b μ →
      (∀ᵐ ω ∂μ, FiniteDegrees ω ∧ (cluster ω 0).Infinite) ∧
      ∀ (r : ℕ) (E : Set (Config d)), Observable r E →
        μ E ≤ ∑' x : Site d, P b (E ∩ {ω | x ∈ ball ω 0 (r + 1) ∧ x ∉ ball ω 0 r}) := by
  have sub : ∀ u : ℕ → ℝ, FromBelow u b →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (Config d),
        IsProbabilityMeasure μ ∧ BiasConverges P (u ∘ φ) μ := by
    intro u hu
    have hp : ∀ n, IsProbabilityMeasure (biased (P (u n))) := fun n => by
      rw [perc_eq hJ hP (hu.1 n).1]
      exact biased_prob (crit_finite hJ hP hb (hu.1 n).2)
    let ν : ℕ → ProbabilityMeasure (Config d) := fun n => ⟨biased (P (u n)), hp n⟩
    obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq ν
    refine ⟨φ, hφ, μ, μ.2, fun F η => ?_⟩
    have hclopen : IsClopen {ω : Config d | ∀ e ∈ F, ω e = η e} := by
      have : {ω : Config d | ∀ e ∈ F, ω e = η e} = ⋂ e ∈ F, (fun ω : Config d => ω e) ⁻¹' {η e} := by
        ext ω; simp
      rw [this]
      exact isClopen_biInter_finset fun e _ => (isClopen_discrete _).preimage (continuous_apply e)
    exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
      (by rw [hclopen.frontier_eq]; simp)
  refine ⟨fun a ha hab => ?_, sub, ?_, fun μ hμ => ⟨?_, fun r E hE => ?_⟩⟩
  · rw [perc_eq hJ hP ha, susceptibility_eq]
    have h := crit_finite hJ hP hb hab
    exact ⟨chi_pos _, h.lt_top, biased_prob h⟩
  · have hu : FromBelow (fun n : ℕ => b * (1 - 1 / ((n : ℝ) + 1))) b := by
      constructor
      · intro n
        have h1 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have h3 := hb.1
        constructor
        · exact mul_nonneg h3.le (by linarith)
        · nlinarith
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
        simpa using this.const_mul b
    obtain ⟨φ, hφ, μ, h1, h2⟩ := sub _ hu
    exact ⟨μ, h1, _, ⟨fun n => hu.1 (φ n), hu.2.comp hφ.tendsto_atTop⟩, h2⟩
  · filter_upwards [limit_finiteDegrees hJ hP hb hμ, limit_infinite hJ hP hb hμ] with ω h1 h2
    exact ⟨h1, h2⟩
  · rw [perc_eq hJ hP hb.1.le]
    exact compare hJ hP hb hμ hE

/-- From the critical size tail alone, every limit has quadratic degree-volume and linear
resistance to the complement, with uniform polynomial error probabilities. The resistance
bound is expressed by the existence of a low-energy voltage supported in the ball. -/
theorem volume_and_resistance {d : ℕ} (hd : 1 ≤ d) (J : Site d → ℝ)
    (P : ℝ → Measure (Config d)) (b : ℝ)
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    (ht : SquareRootTail (P b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Config d), BiasLimit P b μ →
      ∀ r : ℕ, 1 ≤ r → ∀ L : ℝ, 1 ≤ L →
        μ.real {ω | FiniteDegrees ω ∧
          ((degreeVolume ω r : ℝ) < (r : ℝ) ^ 2 / L ∨
           L * (r : ℝ) ^ 2 < (degreeVolume ω r : ℝ))} ≤ C / L ∧
        μ.real {ω | FiniteDegrees ω ∧
          ¬ ∃ f : Site d → ℝ, f 0 = 1 ∧ (∀ x, x ∉ ball ω 0 r → f x = 0) ∧
            energy ω f ≤ L / (r : ℝ)} ≤ C / Real.sqrt L :=
  volume_and_resistance' hJ hP hb ht

/-- Every susceptibility limit under the critical size-tail hypothesis has quenched
rate-one return exponent -2/3, with explicit powers of logarithms in both bounds. -/
theorem alexander_orbach {d : ℕ} (hd : 1 ≤ d) (J : Site d → ℝ)
    (P : ℝ → Measure (Config d)) (b : ℝ)
    (hJ : Interaction J) (hP : Percolation J P) (hb : Critical P b)
    (ht : SquareRootTail (P b)) (μ : Measure (Config d)) (hμ : BiasLimit P b μ) :
    ∀ᵐ ω ∂μ,
      (∀ t : ℝ, 0 ≤ t → 0 < returnProb ω t ∧ returnProb ω t ≤ 1) ∧
      (∃ C : ℝ, 0 < C ∧ ∃ t₀ : ℝ, 1 < t₀ ∧ ∀ t : ℝ, t₀ ≤ t →
        t ^ (-(2 : ℝ) / 3) / (C * (Real.log t) ^ 17) ≤ returnProb ω t ∧
        returnProb ω t ≤ C * t ^ (-(2 : ℝ) / 3) * (Real.log t) ^ 3) ∧
      Tendsto (fun t : ℝ => Real.log (returnProb ω t) / Real.log t)
        atTop (𝓝 (-(2 : ℝ) / 3)) :=
  alexander_orbach' hJ hP hb ht hμ

/-- The exact kernel realizes the hypotheses throughout d > 3α. Its susceptibility limits
exist and all have spectral dimension 4/3. Every finite collection of bonds can be open
with positive limiting probability, so the all-open configuration lies in closed support. -/
theorem exact_long_range {d : ℕ} (hd : 1 ≤ d) (α : ℝ)
    (ha : 0 < α) (hda : 3 * α < (d : ℝ)) :
    Interaction (exactKernel d α) ∧
    (∃ P : ℝ → Measure (Config d), Percolation (exactKernel d α) P) ∧
    ∀ P : ℝ → Measure (Config d), Percolation (exactKernel d α) P →
      ∃ b : ℝ, Critical P b ∧ SquareRootTail (P b) ∧
        (∃ μ : Measure (Config d), BiasLimit P b μ) ∧
        ∀ μ : Measure (Config d), BiasLimit P b μ →
          (∀ᵐ ω ∂μ, FiniteDegrees ω ∧ (cluster ω 0).Infinite ∧
            Tendsto (fun t : ℝ => Real.log (returnProb ω t) / Real.log t)
              atTop (𝓝 (-(2 : ℝ) / 3))) ∧
          ∀ F : Finset (Bond d), 0 < μ {ω | ∀ e ∈ F, ω e = 1} := by
  have hJ := exact_interaction (d := d) ha
  have S := exact_scales hd ha hda
  refine ⟨hJ, ⟨_, exists_perc hJ⟩, fun P hP => ?_⟩
  obtain ⟨b, hb⟩ := exists_critical hJ S hP
  have ht := critical_tail hJ S hP hb
  have h1 := susceptibility_limits hd _ P b hJ hP hb
  refine ⟨b, hb, ht, h1.2.2.1, fun μ hμ => ⟨?_, fun F =>
    limit_open_pos hJ (fun x hx => kernel_pos d α hx) hP hb hμ F⟩⟩
  filter_upwards [(h1.2.2.2 μ hμ).1, alexander_orbach hd _ P b hJ hP hb ht μ hμ] with ω h2 h3
  exact ⟨h2.1, h2.2, h3.2.2⟩

end LongLinks
