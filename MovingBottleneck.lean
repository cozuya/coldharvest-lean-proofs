module
public import Mathlib
@[expose] public section
noncomputable section

namespace MovingBottleneck

open MeasureTheory Filter Topology
open scoped Classical

/-- The particle counts and the current bottleneck vertex. -/
abbrev State (n : ℕ) := (Fin n → ℕ) × Fin n

/-- All states with exactly `⌊ρ n⌋` particles. -/
def states (ρ : ℝ) (n : ℕ) : Finset (State n) :=
  let m := ⌊ρ * (n : ℝ)⌋₊
  let rows : Finset (Fin n → ℕ) :=
    (Finset.univ : Finset (Fin n → Fin (m + 1))).image (fun u i => (u i).val)
  (rows.filter (fun η => (∑ i, η i) = m)) ×ˢ (Finset.univ : Finset (Fin n))

/-- A transfer attempt from `i` to `j`. An empty source or a self-pair does nothing. -/
def transfer {n : ℕ} (η : Fin n → ℕ) (i j : Fin n) : Fin n → ℕ :=
  if η i = 0 ∨ i = j then η else
    fun k => if k = i then η k - 1 else if k = j then η k + 1 else η k

/-- The continuous-time generator, including uniform bottleneck replacement. -/
def generator {n : ℕ} (r μ : ℝ) (f : State n → ℝ) (s : State n) : ℝ :=
  (∑ i : Fin n, ((if i = s.2 then r else 1) / ((n : ℝ) - 1)) *
    (∑ j : Fin n, (f (transfer s.1 i j, s.2) - f s))) +
  μ / (n : ℝ) * (∑ j : Fin n, (f (s.1, j) - f s))

/-- A probability row supported on the required particle number and annihilating the generator. -/
def FiniteStationary {n : ℕ} (ρ r μ : ℝ) (w : State n → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧
  (∀ s, s ∉ states ρ n → w s = 0) ∧
  (∑ s ∈ states ρ n, w s) = 1 ∧
  ∀ f : State n → ℝ, (∑ s ∈ states ρ n, w s * generator r μ f s) = 0

/-- Scaled descending order statistics, indexed from zero, with zero padding. -/
def ranked {n : ℕ} (η : Fin n → ℕ) (k : ℕ) : ℝ :=
  sSup (insert (0 : ℝ) {t : ℝ |
    k < (Finset.univ.filter (fun i : Fin n => t ≤ (η i : ℝ) / n)).card})

/-- A separate active mass and a sequence of abandoned masses. -/
abbrev Marked := ℝ × (ℕ → ℝ)

/-- The finite observation with the active vertex removed from the ordinary ranking. -/
def observe {n : ℕ} (s : State n) : Marked :=
  ((s.1 s.2 : ℝ) / n, ranked (fun i => if i = s.2 then 0 else s.1 i))

/-- Nonnegative marked profiles with decreasing ordinary masses and total mass at most `ρ`. -/
def markedSpace (ρ : ℝ) : Set Marked :=
  {z | 0 ≤ z.1 ∧ Antitone z.2 ∧ (∀ i, 0 ≤ z.2 i) ∧
    ∀ k : ℕ, z.1 + (∑ i ∈ Finset.range k, z.2 i) ≤ ρ}

/-- Insert the active mass into the descending ordinary list. -/
def ranks (z : Marked) : ℕ → ℝ
  | 0 => max z.1 (z.2 0)
  | k + 1 => max (z.2 (k + 1)) (min z.1 (z.2 k))

/-- Mass left in the old queues after a common amount `u` of drainage. -/
def oldMass (z : Marked) (u : ℝ) : ℝ :=
  ∑' k : ℕ, max (ranks z k - u) 0

/-- Mass built at a fresh bottleneck, as a function of the common drainage amount. -/
def activeAt (ρ r : ℝ) (z : Marked) (u : ℝ) : ℝ :=
  let b := 1 - r
  b * Real.exp (-(b * u)) *
    (∫ v in (0 : ℝ)..u, Real.exp (b * v) * max (ρ - r / b - oldMass z v) 0)

/-- Elapsed macroscopic time in the drainage parametrization. -/
def elapsed (ρ r : ℝ) (z : Marked) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, (1 + ρ - oldMass z v - activeAt ρ r z v)

/-- Drainage amount at elapsed time `t`, by inversion on the nonnegative half-line. -/
def drain (ρ r : ℝ) (z : Marked) (t : ℝ) : ℝ :=
  sInf {u : ℝ | 0 ≤ u ∧ t ≤ elapsed ρ r z u}

/-- Abandon the current active queue, start a fresh one at zero, and run for time `t`. -/
def epoch (ρ r : ℝ) (z : Marked) (t : ℝ) : Marked :=
  let u := drain ρ r z t
  (activeAt ρ r z u, fun k => max (ranks z k - u) 0)

/-- Invariance under one reset followed by an independent exponential waiting time of rate `L`. -/
def Equilibrium (ρ r L : ℝ) (ν : Measure Marked) : Prop :=
  IsProbabilityMeasure ν ∧ ν (markedSpace ρ) = 1 ∧
  ∀ f : Marked → ℝ, Continuous f →
    (∫ z, f z ∂ν) =
      ∫ z, (∫ t in Set.Ici (0 : ℝ),
        L * Real.exp (-(L * t)) * f (epoch ρ r z t) ∂volume) ∂ν

/-! ### Part A: finite chains given by moves -/

section Chain
variable {σ ι : Type} [Fintype σ] [Fintype ι]

/-- generator of a finite family of moves -/
def mgen (c : σ → ι → ℝ) (τ : σ → ι → σ) (f : σ → ℝ) (s : σ) : ℝ :=
  ∑ m, c s m * (f (τ s m) - f s)

def mrate (c : σ → ι → ℝ) (τ : σ → ι → σ) (s t : σ) : ℝ :=
  ∑ m, if τ s m = t then c s m else 0

def mout (c : σ → ι → ℝ) (s : σ) : ℝ := ∑ m, c s m

omit [Fintype σ] in
lemma mrate_nonneg {c : σ → ι → ℝ} {τ : σ → ι → σ} (hc : ∀ s m, 0 ≤ c s m) (s t : σ) :
    0 ≤ mrate c τ s t :=
  Finset.sum_nonneg fun m _ => by split_ifs <;> simp [hc]

lemma mrate_sum (c : σ → ι → ℝ) (τ : σ → ι → σ) (s : σ) (f : σ → ℝ) :
    ∑ t, mrate c τ s t * f t = ∑ m, c s m * f (τ s m) := by
  simp only [mrate, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [ite_mul]

lemma mrate_sum_one (c : σ → ι → ℝ) (τ : σ → ι → σ) (s : σ) :
    ∑ t, mrate c τ s t = mout c s := by
  simpa [mout] using mrate_sum c τ s (fun _ => 1)

lemma mgen_eq (c : σ → ι → ℝ) (τ : σ → ι → σ) (f : σ → ℝ) (s : σ) :
    mgen c τ f s = (∑ t, mrate c τ s t * f t) - mout c s * f s := by
  rw [mrate_sum, mout, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- stationarity in test form is the balance equation -/
lemma stat_iff (c : σ → ι → ℝ) (τ : σ → ι → σ) (w : σ → ℝ) :
    (∀ f : σ → ℝ, ∑ s, w s * mgen c τ f s = 0) ↔
      ∀ t, ∑ s, w s * mrate c τ s t = w t * mout c t := by
  have key : ∀ f : σ → ℝ, ∑ s, w s * mgen c τ f s
      = ∑ t, (∑ s, w s * mrate c τ s t - w t * mout c t) * f t := by
    intro f
    simp only [mgen_eq, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro h t
    have := h (fun s => if s = t then 1 else 0)
    rw [key] at this
    simp at this
    linarith
  · intro h f
    rw [key]
    exact Finset.sum_eq_zero fun t _ => by rw [h t]; ring

lemma stat_abs {c : σ → ι → ℝ} {τ : σ → ι → σ} (hc : ∀ s m, 0 ≤ c s m) {w : σ → ℝ}
    (h : ∀ t, ∑ s, w s * mrate c τ s t = w t * mout c t) :
    ∀ t, ∑ s, |w s| * mrate c τ s t = |w t| * mout c t := by
  have ho : ∀ t, 0 ≤ mout c t := fun t => Finset.sum_nonneg fun m _ => hc t m
  have hle : ∀ t ∈ Finset.univ, |w t| * mout c t ≤ ∑ s, |w s| * mrate c τ s t := by
    intro t _
    calc |w t| * mout c t = |w t * mout c t| := by rw [abs_mul, abs_of_nonneg (ho t)]
      _ = |∑ s, w s * mrate c τ s t| := by rw [h t]
      _ ≤ ∑ s, |w s * mrate c τ s t| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun s _ => by
        rw [abs_mul, abs_of_nonneg (mrate_nonneg hc s t)]
  have hsum : ∑ t, |w t| * mout c t = ∑ t, ∑ s, |w s| * mrate c τ s t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum, mrate_sum_one]
  intro t
  exact ((Finset.sum_eq_sum_iff_of_le hle).1 hsum t (Finset.mem_univ t)).symm

lemma stat_exists [Nonempty σ] {c : σ → ι → ℝ} {τ : σ → ι → σ} (hc : ∀ s m, 0 ≤ c s m) :
    ∃ w : σ → ℝ, (∀ s, 0 ≤ w s) ∧ ∑ s, w s = 1 ∧
      ∀ t, ∑ s, w s * mrate c τ s t = w t * mout c t := by
  let G : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun f s => mgen c τ f s
      map_add' := by
        intro f g; ext s
        simp only [mgen, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := by
        intro a f; ext s
        simp only [mgen, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hG1 : G (fun _ => 1) = 0 := by ext s; simp [G, mgen]
  have hninj : ¬ Function.Injective G := by
    intro hi
    have : (fun _ : σ => (1 : ℝ)) = 0 := hi (by rw [hG1, map_zero])
    have := congrFun this (Classical.arbitrary σ)
    simp at this
  have hns : LinearMap.range G < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro ht
    exact hninj (LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 ht))
  obtain ⟨φ, hφ, hφG⟩ := Submodule.exists_le_ker_of_lt_top _ hns
  let v : σ → ℝ := fun s => φ (Pi.single s 1)
  have hv : ∀ f : σ → ℝ, φ f = ∑ s, v s * f s := by
    intro f
    conv_lhs => rw [← Finset.univ_sum_single f]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (Pi.single s (f s) : σ → ℝ) = f s • Pi.single s (1 : ℝ) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hst : ∀ t, ∑ s, v s * mrate c τ s t = v t * mout c t := by
    rw [← stat_iff]
    intro f
    rw [← hv]
    exact hφG (LinearMap.mem_range_self G f)
  have habs := stat_abs hc hst
  have hpos : 0 < ∑ s, |v s| := by
    rcases (Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => abs_nonneg (v s)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => abs_nonneg (v s)).1 h.symm
      apply hφ
      ext s
      simpa [v] using h0 s (Finset.mem_univ s)
  refine ⟨fun s => |v s| / ∑ s, |v s|, fun s => by positivity, ?_, fun t => ?_⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · have := habs t
    calc _ = (∑ s, |v s| * mrate c τ s t) / ∑ s, |v s| := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this]; ring

lemma stat_reach {c : σ → ι → ℝ} {τ : σ → ι → σ} (hc : ∀ s m, 0 ≤ c s m) {w : σ → ℝ}
    (h0 : ∀ s, 0 ≤ w s) (h : ∀ t, ∑ s, w s * mrate c τ s t = w t * mout c t) {s t : σ}
    (hst : Relation.ReflTransGen (fun a b => ∃ m, 0 < c a m ∧ τ a m = b) s t) (hs : 0 < w s) :
    0 < w t := by
  induction hst with
  | refl => exact hs
  | @tail a b _ hab ih =>
    obtain ⟨m, hm, rfl⟩ := hab
    have hr : 0 < mrate c τ a (τ a m) :=
      Finset.sum_pos' (fun m' _ => by split_ifs <;> simp [hc]) ⟨m, Finset.mem_univ _, by simpa⟩
    have h1 : 0 < ∑ s, w s * mrate c τ s (τ a m) :=
      Finset.sum_pos' (fun s _ => mul_nonneg (h0 s) (mrate_nonneg hc _ _))
        ⟨a, Finset.mem_univ _, mul_pos ih hr⟩
    rw [h] at h1
    rcases (h0 (τ a m)).lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2] at h1; simp at h1

lemma stat_unique {c : σ → ι → ℝ} {τ : σ → ι → σ} (hc : ∀ s m, 0 ≤ c s m) (o : σ)
    (ho : ∀ s, Relation.ReflTransGen (fun a b => ∃ m, 0 < c a m ∧ τ a m = b) s o)
    {v w : σ → ℝ} (hv1 : ∑ s, v s = 1) (hw1 : ∑ s, w s = 1)
    (hv : ∀ t, ∑ s, v s * mrate c τ s t = v t * mout c t)
    (hw : ∀ t, ∑ s, w s * mrate c τ s t = w t * mout c t) : v = w := by
  set d : σ → ℝ := fun s => v s - w s with hd
  have hds : ∑ s, d s = 0 := by simp [hd, Finset.sum_sub_distrib, hv1, hw1]
  have hdst : ∀ t, ∑ s, d s * mrate c τ s t = d t * mout c t := by
    intro t
    simp only [hd, sub_mul, Finset.sum_sub_distrib, hv t, hw t]
  have hda := stat_abs hc hdst
  have hp : ∀ t, ∑ s, (|d s| + d s) * mrate c τ s t = (|d t| + d t) * mout c t := by
    intro t; simp only [add_mul, Finset.sum_add_distrib, hda t, hdst t]
  have hm : ∀ t, ∑ s, (|d s| - d s) * mrate c τ s t = (|d t| - d t) * mout c t := by
    intro t; simp only [sub_mul, Finset.sum_sub_distrib, hda t, hdst t]
  have h1 : ∀ s, 0 ≤ |d s| + d s := fun s => by linarith [neg_abs_le (d s)]
  have h2 : ∀ s, 0 ≤ |d s| - d s := fun s => by linarith [le_abs_self (d s)]
  by_contra hne
  have hex : ∃ s, d s ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun s => by have := hall s; simp only [hd] at this; linarith)
  have hpe : ∃ s, 0 < d s := by
    by_contra hall
    push Not at hall
    obtain ⟨s, hs⟩ := hex
    exact hs ((Finset.sum_eq_zero_iff_of_nonpos fun s _ => hall s).1 hds s (Finset.mem_univ s))
  have hme : ∃ s, d s < 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨s, hs⟩ := hex
    exact hs ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => hall s).1 hds s (Finset.mem_univ s))
  obtain ⟨s1, hs1⟩ := hpe
  obtain ⟨s2, hs2⟩ := hme
  have a1 := stat_reach hc h1 hp (ho s1) (by rw [abs_of_pos hs1]; linarith)
  have a2 := stat_reach hc h2 hm (ho s2) (by rw [abs_of_neg hs2]; linarith)
  rcases le_total 0 (d o) with h | h
  · rw [abs_of_nonneg h] at a2; linarith
  · rw [abs_of_nonpos h] at a1; linarith

end Chain

lemma mem_states {ρ : ℝ} {n : ℕ} {s : State n} :
    s ∈ states ρ n ↔ ∑ i, s.1 i = ⌊ρ * (n : ℝ)⌋₊ := by
  simp only [states, Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and, and_true, and_iff_right_iff_imp]
  intro h
  refine ⟨fun i => ⟨s.1 i, Nat.lt_succ_of_le ?_⟩, rfl⟩
  rw [← h]
  exact Finset.single_le_sum (f := s.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma transfer_cast {n : ℕ} {η : Fin n → ℕ} {i : Fin n} (hi : η i ≠ 0) (j k : Fin n) :
    (transfer η i j k : ℝ) = η k - (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  unfold transfer
  by_cases hij : i = j
  · subst hij; simp
  · have hji : ¬ j = i := fun h => hij h.symm
    rw [ite_eq_right (by tauto)]
    by_cases hk : k = i
    · subst hk
      have : 1 ≤ η k := Nat.one_le_iff_ne_zero.2 hi
      simp [hij, Nat.cast_sub this]
    · by_cases hk' : k = j <;> simp [hk, hk', hji]

lemma transfer_zero {n : ℕ} {η : Fin n → ℕ} {i : Fin n} (hi : η i = 0) (j : Fin n) :
    transfer η i j = η := by simp [transfer, hi]

lemma transfer_sum {n : ℕ} (η : Fin n → ℕ) (i j : Fin n) :
    ∑ k, transfer η i j k = ∑ k, η k := by
  by_cases hi : η i = 0
  · rw [transfer_zero hi]
  · have : ((∑ k, transfer η i j k : ℕ) : ℝ) = ((∑ k, η k : ℕ) : ℝ) := by
      push_cast
      simp only [transfer_cast hi, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp
    exact_mod_cast this

/-- rates and moves of the particle system -/
def qrate {n : ℕ} (r μ : ℝ) (s : State n) : (Fin n × Fin n) ⊕ Fin n → ℝ
  | .inl p => (if p.1 = s.2 then r else 1) / ((n : ℝ) - 1)
  | .inr _ => μ / n

def qmove {n : ℕ} (s : State n) : (Fin n × Fin n) ⊕ Fin n → State n
  | .inl p => (transfer s.1 p.1 p.2, s.2)
  | .inr j => (s.1, j)

lemma generator_eq {n : ℕ} (r μ : ℝ) (f : State n → ℝ) (s : State n) :
    generator r μ f s = ∑ m, qrate r μ s m * (f (qmove s m) - f s) := by
  simp only [generator, Fintype.sum_sum_type, Fintype.sum_prod_type, qrate, qmove, Finset.mul_sum]

lemma qmove_mem {ρ : ℝ} {n : ℕ} {s : State n} (hs : s ∈ states ρ n) (m) :
    qmove s m ∈ states ρ n := by
  rw [mem_states] at *
  rcases m with p | j
  · simpa [qmove, transfer_sum] using hs
  · simpa [qmove] using hs

lemma qreach {n : ℕ} (hn : 2 ≤ n) {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) (z0 : Fin n) (N M : ℕ)
    (s : State n) (hM : ∑ i, s.1 i = M) (hN : M - s.1 z0 = N) :
    Relation.ReflTransGen (fun a b : State n => ∃ m, 0 < qrate r μ a m ∧ qmove a m = b) s
      (fun k => if k = z0 then M else 0, z0) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction N generalizing s with
  | zero =>
    have hle : s.1 z0 ≤ M := by
      rw [← hM]; exact Finset.single_le_sum (f := s.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
    have h0 : s.1 z0 = M := by omega
    have hz : ∀ k, k ≠ z0 → s.1 k = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ s.1 (Finset.mem_univ z0)
      have h2 : ∑ x ∈ Finset.univ.erase z0, s.1 x = 0 := by omega
      intro k hk
      exact (Finset.sum_eq_zero_iff.1 h2) k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    refine Relation.ReflTransGen.single ⟨.inr z0, ?_, ?_⟩
    · simp only [qrate]; positivity
    · simp only [qmove]
      congr 1
      funext k
      by_cases hk : k = z0
      · simp [hk, h0]
      · simp [hk, hz k hk]
  | succ N ih =>
    have hex : ∃ i, i ≠ z0 ∧ s.1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i, s.1 i = s.1 z0 :=
        Finset.sum_eq_single z0 (fun b _ hb => hall b hb) (by simp)
      omega
    obtain ⟨i, hi, hi0⟩ := hex
    have hstep : (transfer s.1 i z0) z0 = s.1 z0 + 1 := by
      simp [transfer, hi0, hi, Ne.symm hi]
    refine Relation.ReflTransGen.head (b := (transfer s.1 i z0, s.2))
      ⟨.inl (i, z0), ?_, rfl⟩ (ih _ ?_ ?_)
    · simp only [qrate]
      apply div_pos
      · split_ifs <;> linarith
      · linarith
    · simpa [transfer_sum] using hM
    · simp only [hstep]; omega

/-- The finite generator has exactly one stationary probability row. -/
theorem finite_stationary_exists_unique (n : ℕ) (hn : 2 ≤ n)
    (ρ r μ : ℝ) (hρ : 0 ≤ ρ) (hr : 0 < r) (hr' : r < 1) (hμ : 0 < μ) :
    ∃! w : State n → ℝ, FiniteStationary ρ r μ w := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let σ := {s : State n // s ∈ states ρ n}
  let c : σ → (Fin n × Fin n) ⊕ Fin n → ℝ := fun s => qrate r μ s.1
  let τ : σ → (Fin n × Fin n) ⊕ Fin n → σ := fun s m => ⟨qmove s.1 m, qmove_mem s.2 m⟩
  have hc : ∀ s m, 0 ≤ c s m := by
    rintro s (p | j)
    · simp only [c, qrate]
      apply div_nonneg
      · split_ifs <;> linarith
      · linarith
    · simp only [c, qrate]; positivity
  let z0 : Fin n := ⟨0, by omega⟩
  let o : σ := ⟨(fun k => if k = z0 then ⌊ρ * (n : ℝ)⌋₊ else 0, z0), by
    rw [mem_states]; simp⟩
  have ho : ∀ s, Relation.ReflTransGen (fun a b => ∃ m, 0 < c a m ∧ τ a m = b) s o := by
    have aux : ∀ a b : State n,
        Relation.ReflTransGen (fun a b : State n => ∃ m, 0 < qrate r μ a m ∧ qmove a m = b) a b →
        ∀ ha : a ∈ states ρ n, ∃ hb : b ∈ states ρ n,
          Relation.ReflTransGen (fun a b => ∃ m, 0 < c a m ∧ τ a m = b) (⟨a, ha⟩ : σ) ⟨b, hb⟩ := by
      intro a b hab ha
      induction hab with
      | refl => exact ⟨ha, .refl⟩
      | tail _ hbc ih =>
        obtain ⟨hb, h1⟩ := ih
        obtain ⟨m, hm, rfl⟩ := hbc
        exact ⟨qmove_mem hb m, h1.tail ⟨m, hm, rfl⟩⟩
    intro s
    obtain ⟨_, h⟩ := aux _ _ (qreach hn hr hμ z0 _ _ s.1 (mem_states.1 s.2) rfl) s.2
    exact h
  have hgen : ∀ (f : State n → ℝ) (s : σ),
      generator r μ f s.1 = mgen c τ (fun t => f t.1) s := by
    intro f s; rw [generator_eq]; rfl
  have hiff : ∀ w : State n → ℝ, (∀ f : State n → ℝ,
      (∑ s ∈ states ρ n, w s * generator r μ f s) = 0) ↔
      ∀ t, ∑ s : σ, w s.1 * mrate c τ s t = w t.1 * mout c t := by
    intro w
    rw [← stat_iff c τ (fun s => w s.1)]
    constructor
    · intro h f
      have := h (fun s => if hs : s ∈ states ρ n then f ⟨s, hs⟩ else 0)
      rw [← Finset.sum_coe_sort] at this
      simp only [hgen] at this
      convert this using 6 with s _ <;> simp
    · intro h f
      rw [← Finset.sum_coe_sort]
      simp only [hgen]
      exact h (fun t => f t.1)
  have : Nonempty σ := ⟨o⟩
  obtain ⟨w, hw0, hw1, hw⟩ := stat_exists (c := c) (τ := τ) hc
  refine ⟨fun s => if hs : s ∈ states ρ n then w ⟨s, hs⟩ else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s; dsimp only; split_ifs <;> simp [hw0]
  · intro s hs; simp [hs]
  · rw [← Finset.sum_coe_sort]
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hw1
    simp
  · rw [hiff]; simpa using hw
  · rintro v ⟨_, hv0, hv1, hv⟩
    have := stat_unique hc o ho (v := fun s => v s.1) (w := w)
      (by rw [← hv1, ← Finset.sum_coe_sort (states ρ n)]) hw1 ((hiff v).1 hv) hw
    funext s
    by_cases hs : s ∈ states ρ n
    · simp only [hs, dite_true]; exact congrFun this ⟨s, hs⟩
    · simp [hs, hv0 s hs]

/-! ### Part B: the fluid equations for a generic mass function -/

section Fluid

structure Fl (ρ : ℝ) (F : ℝ → ℝ) : Prop where
  cont : Continuous F
  anti : Antitone F
  nonneg : ∀ u, 0 ≤ F u
  le : ∀ u, F u ≤ ρ
  zero : ∀ u, ρ ≤ u → F u = 0

def gF (ρ r : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ := max (ρ - r / (1 - r) - F u) 0

def AF (ρ r : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 - r) * Real.exp (-((1 - r) * u)) *
    (∫ v in (0 : ℝ)..u, Real.exp ((1 - r) * v) * max (ρ - r / (1 - r) - F v) 0)

def SF (ρ r : ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, (1 + ρ - F v - AF ρ r F v)

variable {ρ r : ℝ} {F : ℝ → ℝ}

lemma gF_cont (hF : Fl ρ F) : Continuous (gF ρ r F) := by
  unfold gF; have := hF.cont; fun_prop

lemma gF_nonneg (u : ℝ) : 0 ≤ gF ρ r F u := le_max_right _ _

lemma gF_mono (hF : Fl ρ F) : Monotone (gF ρ r F) := fun u v h =>
  max_le_max (by linarith [hF.anti h]) le_rfl

lemma AF_eq (u : ℝ) : AF ρ r F u = (1 - r) * Real.exp (-((1 - r) * u)) *
    (∫ v in (0 : ℝ)..u, Real.exp ((1 - r) * v) * gF ρ r F v) := rfl

lemma AF_zero : AF ρ r F 0 = 0 := by simp [AF]
lemma SF_zero : SF ρ r F 0 = 0 := by simp [SF]

lemma AF_deriv (hF : Fl ρ F) (u : ℝ) :
    HasDerivAt (AF ρ r F) ((1 - r) * (gF ρ r F u - AF ρ r F u)) u := by
  have hc : Continuous fun v => Real.exp ((1 - r) * v) * gF ρ r F v := by
    have := gF_cont (r := r) hF; fun_prop
  have h1 : HasDerivAt (fun u => ∫ v in (0 : ℝ)..u, Real.exp ((1 - r) * v) * gF ρ r F v)
      (Real.exp ((1 - r) * u) * gF ρ r F u) u := hc.integral_hasStrictDerivAt 0 u |>.hasDerivAt
  have h2 : HasDerivAt (fun u => (1 - r) * Real.exp (-((1 - r) * u)))
      ((1 - r) * (Real.exp (-((1 - r) * u)) * (-((1 - r) * 1)))) u :=
    ((((hasDerivAt_id u).const_mul (1 - r)).neg).exp).const_mul _
  have h3 : HasDerivAt (AF ρ r F) _ u := h2.mul h1
  have he : Real.exp (-((1 - r) * u)) * Real.exp ((1 - r) * u) = 1 := by
    rw [← Real.exp_add]; simp
  refine h3.congr_deriv ?_
  unfold AF
  linear_combination ((1 - r) * gF ρ r F u) * he

lemma AF_cont (hF : Fl ρ F) : Continuous (AF ρ r F) :=
  continuous_iff_continuousAt.2 fun u => (AF_deriv hF u).continuousAt

lemma int_exp {b : ℝ} (hb : b ≠ 0) (u v : ℝ) :
    ∫ s in u..v, Real.exp (b * s) = (Real.exp (b * v) - Real.exp (b * u)) / b := by
  have : ∀ s ∈ Set.uIcc u v, HasDerivAt (fun s => Real.exp (b * s) / b) (Real.exp (b * s)) s := by
    intro s _
    have := (((hasDerivAt_id' s).const_mul b).exp).div_const b
    refine this.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (by
    apply Continuous.intervalIntegrable; fun_prop)]
  ring

lemma AF_nonneg (hr' : r < 1) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ AF ρ r F u := by
  rw [AF_eq]
  have h : 0 ≤ ∫ v in (0 : ℝ)..u, Real.exp ((1 - r) * v) * gF ρ r F v :=
    intervalIntegral.integral_nonneg hu fun v _ => mul_nonneg (Real.exp_pos _).le (gF_nonneg v)
  have : 0 < 1 - r := by linarith
  positivity

lemma AF_le (hr' : r < 1) (hF : Fl ρ F) {u : ℝ} (hu : 0 ≤ u) :
    AF ρ r F u ≤ gF ρ r F u * (1 - Real.exp (-((1 - r) * u))) := by
  have hb : 0 < 1 - r := by linarith
  have hc := gF_cont (r := r) hF
  have h1 : ∫ v in (0 : ℝ)..u, Real.exp ((1 - r) * v) * gF ρ r F v ≤
      ∫ v in (0 : ℝ)..u, Real.exp ((1 - r) * v) * gF ρ r F u := by
    apply intervalIntegral.integral_mono_on hu
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro v hv
      exact mul_le_mul_of_nonneg_left (gF_mono hF hv.2) (Real.exp_pos _).le
  rw [intervalIntegral.integral_mul_const, int_exp hb.ne'] at h1
  have he : Real.exp (-((1 - r) * u)) * Real.exp ((1 - r) * u) = 1 := by
    rw [← Real.exp_add]; simp
  rw [AF_eq]
  calc _ ≤ (1 - r) * Real.exp (-((1 - r) * u)) *
      ((Real.exp ((1 - r) * u) - Real.exp ((1 - r) * 0)) / (1 - r) * gF ρ r F u) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by
      field_simp
      simp only [mul_zero, Real.exp_zero]
      linear_combination (gF ρ r F u) * he

lemma AF_le_g (hr' : r < 1) (hF : Fl ρ F) {u : ℝ} (hu : 0 ≤ u) : AF ρ r F u ≤ gF ρ r F u := by
  refine (AF_le hr' hF hu).trans ?_
  have := Real.exp_pos (-((1 - r) * u))
  nlinarith [gF_nonneg (ρ := ρ) (r := r) (F := F) u]

lemma AF_eq_zero (hr' : r < 1) (hF : Fl ρ F) {u : ℝ} (hu : 0 ≤ u) (h : ρ - r / (1 - r) ≤ F u) :
    AF ρ r F u = 0 := by
  have : gF ρ r F u = 0 := max_eq_right (by linarith)
  exact le_antisymm (this ▸ AF_le_g hr' hF hu) (AF_nonneg hr' hu)

lemma AF_add_le_q (hr' : r < 1) (hF : Fl ρ F) {u : ℝ} (hu : 0 ≤ u) (h : F u ≤ ρ - r / (1 - r)) :
    AF ρ r F u + F u ≤ ρ - r / (1 - r) := by
  have : gF ρ r F u = ρ - r / (1 - r) - F u := max_eq_left (by linarith)
  linarith [AF_le_g hr' hF hu]

lemma AF_add_le (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) {u : ℝ} (hu : 0 ≤ u) :
    AF ρ r F u + F u ≤ ρ := by
  have hc : 0 < r / (1 - r) := div_pos hr (by linarith)
  rcases le_total (F u) (ρ - r / (1 - r)) with h | h
  · linarith [AF_add_le_q hr' hF hu h]
  · rw [AF_eq_zero hr' hF hu h]; linarith [hF.le u]

lemma SF_deriv (hF : Fl ρ F) (u : ℝ) :
    HasDerivAt (SF ρ r F) (1 + ρ - F u - AF ρ r F u) u := by
  have hc : Continuous fun v => 1 + ρ - F v - AF ρ r F v := by
    have := hF.cont; have := AF_cont (r := r) hF; fun_prop
  exact (hc.integral_hasStrictDerivAt 0 u).hasDerivAt

lemma SF_cont (hF : Fl ρ F) : Continuous (SF ρ r F) :=
  continuous_iff_continuousAt.2 fun u => (SF_deriv hF u).continuousAt

lemma SF_sub (hF : Fl ρ F) (u v : ℝ) :
    SF ρ r F v - SF ρ r F u = ∫ s in u..v, (1 + ρ - F s - AF ρ r F s) := by
  have hc : Continuous fun v => 1 + ρ - F v - AF ρ r F v := by
    have := hF.cont; have := AF_cont (r := r) hF; fun_prop
  exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

lemma SF_lower (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v - u ≤ SF ρ r F v - SF ρ r F u := by
  have hc : Continuous fun v => 1 + ρ - F v - AF ρ r F v := by
    have := hF.cont; have := AF_cont (r := r) hF; fun_prop
  rw [SF_sub hF]
  calc v - u = ∫ s in u..v, (1 : ℝ) := by simp
    _ ≤ _ := intervalIntegral.integral_mono_on huv (by simp) (hc.intervalIntegrable _ _)
      fun s hs => by linarith [AF_add_le hr hr' hF (hu.trans hs.1)]

lemma SF_upper (hr' : r < 1) (hF : Fl ρ F) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    SF ρ r F v - SF ρ r F u ≤ (1 + ρ) * (v - u) := by
  have hc : Continuous fun v => 1 + ρ - F v - AF ρ r F v := by
    have := hF.cont; have := AF_cont (r := r) hF; fun_prop
  rw [SF_sub hF]
  calc _ ≤ ∫ s in u..v, (1 + ρ : ℝ) :=
        intervalIntegral.integral_mono_on huv (hc.intervalIntegrable _ _) (by simp)
          fun s hs => by linarith [AF_nonneg (ρ := ρ) (F := F) hr' (hu.trans hs.1), hF.nonneg s]
    _ = _ := by simp; ring

lemma SF_inj (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : SF ρ r F u = SF ρ r F v) : u = v := by
  rcases le_total u v with h1 | h1
  · linarith [SF_lower hr hr' hF hu h1]
  · linarith [SF_lower hr hr' hF hv h1]

lemma SF_surj (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d, 0 ≤ d ∧ d ≤ t ∧ SF ρ r F d = t := by
  have h := intermediate_value_Icc ht (SF_cont (r := r) hF).continuousOn
  have h1 := SF_lower hr hr' hF le_rfl ht
  rw [SF_zero] at h
  obtain ⟨d, hd, h2⟩ := h ⟨ht, by rw [SF_zero] at h1; linarith⟩
  exact ⟨d, hd.1, hd.2, h2⟩

/-- after the old mass is gone the active mass relaxes exponentially -/
lemma AF_tail (hr' : r < 1) (hF : Fl ρ F) (hq : 0 ≤ ρ - r / (1 - r)) {u0 : ℝ}
    (h0 : ∀ s, u0 ≤ s → F s = 0) {v : ℝ} (hv : 0 ≤ v) :
    AF ρ r F (u0 + v) = ρ - r / (1 - r) -
      (ρ - r / (1 - r) - AF ρ r F u0) * Real.exp (-((1 - r) * v)) := by
  have hb : 0 < 1 - r := by linarith
  have hc : Continuous fun v => Real.exp ((1 - r) * v) * gF ρ r F v := by
    have := gF_cont (r := r) hF; fun_prop
  have h1 : ∫ s in (0 : ℝ)..(u0 + v), Real.exp ((1 - r) * s) * gF ρ r F s =
      (∫ s in (0 : ℝ)..u0, Real.exp ((1 - r) * s) * gF ρ r F s) +
        (Real.exp ((1 - r) * (u0 + v)) - Real.exp ((1 - r) * u0)) / (1 - r) *
          (ρ - r / (1 - r)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u0)
      (hc.intervalIntegrable u0 (u0 + v)), ← int_exp hb.ne', ← intervalIntegral.integral_mul_const]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    simp only [gF, h0 s hs.1, sub_zero, max_eq_left hq]
  rw [AF_eq, AF_eq, h1]
  have e1 : Real.exp (-((1 - r) * (u0 + v))) =
      Real.exp (-((1 - r) * u0)) * Real.exp (-((1 - r) * v)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((1 - r) * (u0 + v)) = Real.exp ((1 - r) * u0) * Real.exp ((1 - r) * v) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((1 - r) * u0)) * Real.exp ((1 - r) * u0) = 1 := by
    rw [← Real.exp_add]; simp
  have e4 : Real.exp (-((1 - r) * v)) * Real.exp ((1 - r) * v) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e1, e2]
  generalize ρ - r / (1 - r) = q
  generalize (∫ s in (0 : ℝ)..u0, Real.exp ((1 - r) * s) * gF ρ r F s) = I
  field_simp
  linear_combination (q * Real.exp (-((1 - r) * v)) * Real.exp ((1 - r) * v) -
    q * Real.exp (-((1 - r) * v))) * e3 + q * e4

lemma Fl_zero (hρ : 0 ≤ ρ) : Fl ρ (fun _ => 0) :=
  ⟨continuous_const, fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => hρ, fun _ _ => rfl⟩

/-- every profile meets the reference trajectory (started from nothing) -/
lemma fluid_meet (hr : 0 < r) (hr' : r < 1) (hq : 0 < ρ - r / (1 - r)) (hF : Fl ρ F) :
    ∃ u, ρ ≤ u ∧ u ≤ 2 * ρ ∧ ∀ v, 0 ≤ v →
      AF ρ r F (u + v) = AF ρ r (fun _ => 0) (ρ + v) ∧
      SF ρ r F (u + v) = SF ρ r F u + (SF ρ r (fun _ => 0) (ρ + v) - SF ρ r (fun _ => 0) ρ) := by
  have hb : 0 < 1 - r := by linarith
  have hc : 0 < r / (1 - r) := div_pos hr hb
  have hρ : 0 < ρ := by linarith
  have hF0 := Fl_zero hρ.le
  have href : ∀ v, 0 ≤ v → AF ρ r (fun _ => 0) v =
      ρ - r / (1 - r) - (ρ - r / (1 - r)) * Real.exp (-((1 - r) * v)) := by
    intro v hv
    have := AF_tail hr' hF0 hq.le (u0 := 0) (fun _ _ => rfl) hv
    rw [AF_zero] at this
    simpa using this
  have hexp := Real.exp_pos (-((1 - r) * ρ))
  have h1 : AF ρ r F ρ ≤ AF ρ r (fun _ => 0) ρ := by
    have := AF_le hr' hF hρ.le
    have hg : gF ρ r F ρ = ρ - r / (1 - r) := by
      simp [gF, hF.zero ρ le_rfl]; linarith
    rw [hg] at this
    rw [href ρ hρ.le]; linarith
  have h2 : AF ρ r (fun _ => 0) ρ ≤ AF ρ r F (2 * ρ) := by
    rw [two_mul, AF_tail hr' hF hq.le hF.zero hρ.le, href ρ hρ.le]
    have := AF_nonneg (ρ := ρ) (F := F) hr' hρ.le
    nlinarith
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (by linarith : ρ ≤ 2 * ρ)
    (AF_cont (r := r) hF).continuousOn ⟨h1, h2⟩
  have hA : ∀ v, 0 ≤ v → AF ρ r F (u + v) = AF ρ r (fun _ => 0) (ρ + v) := by
    intro v hv
    rw [AF_tail hr' hF hq.le (fun s hs => hF.zero s (hu.1.trans hs)) hv,
      AF_tail hr' hF0 hq.le (fun s _ => rfl) hv, hu']
  refine ⟨u, hu.1, hu.2, fun v hv => ⟨hA v hv, ?_⟩⟩
  have : SF ρ r F (u + v) - SF ρ r F u =
      SF ρ r (fun _ => 0) (ρ + v) - SF ρ r (fun _ => 0) ρ := by
    rw [SF_sub hF, SF_sub hF0]
    have e1 := intervalIntegral.integral_comp_add_left (a := 0) (b := v)
      (fun s => 1 + ρ - F s - AF ρ r F s) u
    have e2 := intervalIntegral.integral_comp_add_left (a := 0) (b := v)
      (fun s => 1 + ρ - (fun _ => (0 : ℝ)) s - AF ρ r (fun _ => 0) s) ρ
    rw [add_zero] at e1 e2
    rw [← e1, ← e2]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hv] at hs
    simp only [hA s hs.1, hF.zero (u + s) (by linarith [hu.1, hs.1])]
  linarith

/-- dependence on the mass function -/
lemma AF_diff (hr : 0 < r) (hr' : r < 1) {G : ℝ → ℝ} (hF : Fl ρ F) (hG : Fl ρ G) {u R : ℝ}
    (hu : 0 ≤ u) (huR : u ≤ R) :
    |AF ρ r F u - AF ρ r G u| ≤ ∫ v in (0 : ℝ)..R, |F v - G v| := by
  have hb : 0 < 1 - r := by linarith
  have c1 := gF_cont (r := r) hF
  have c2 := gF_cont (r := r) hG
  have c3 := hF.cont
  have c4 := hG.cont
  have h1 : AF ρ r F u - AF ρ r G u = ∫ v in (0 : ℝ)..u,
      (1 - r) * Real.exp (-((1 - r) * u)) *
        (Real.exp ((1 - r) * v) * (gF ρ r F v - gF ρ r G v)) := by
    rw [AF_eq, AF_eq, ← mul_sub, ← intervalIntegral.integral_sub,
      ← intervalIntegral.integral_const_mul]
    · apply intervalIntegral.integral_congr; intro v _; ring
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [h1]
  calc _ ≤ ∫ v in (0 : ℝ)..u, |F v - G v| := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hu
        · refine Eventually.of_forall fun v hv => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hb, abs_mul, Real.abs_exp,
            Real.abs_exp]
          have e1 : Real.exp (-((1 - r) * u)) * Real.exp ((1 - r) * v) ≤ 1 := by
            rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [hv.2]
          have e2 : |gF ρ r F v - gF ρ r G v| ≤ |F v - G v| := by
            refine (abs_max_sub_max_le_abs _ _ _).trans ?_
            rw [abs_sub_comm (F v)]; apply le_of_eq; congr 1; ring
          have e3 : 0 < Real.exp (-((1 - r) * u)) * Real.exp ((1 - r) * v) := by positivity
          calc _ = (1 - r) * (Real.exp (-((1 - r) * u)) * Real.exp ((1 - r) * v)) *
                |gF ρ r F v - gF ρ r G v| := by ring
            _ ≤ 1 * |F v - G v| := by
              apply mul_le_mul _ e2 (abs_nonneg _) zero_le_one
              nlinarith
            _ = _ := one_mul _
        · apply Continuous.intervalIntegrable; fun_prop
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval le_rfl hu huR
      · exact Eventually.of_forall fun v => abs_nonneg _
      · apply Continuous.intervalIntegrable; fun_prop

lemma SF_diff (hr : 0 < r) (hr' : r < 1) {G : ℝ → ℝ} (hF : Fl ρ F) (hG : Fl ρ G) {u R : ℝ}
    (hu : 0 ≤ u) (huR : u ≤ R) :
    |SF ρ r F u - SF ρ r G u| ≤ (1 + R) * ∫ v in (0 : ℝ)..R, |F v - G v| := by
  have c1 := AF_cont (r := r) hF
  have c2 := AF_cont (r := r) hG
  have c3 := hF.cont
  have c4 := hG.cont
  set D := ∫ v in (0 : ℝ)..R, |F v - G v| with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg (hu.trans huR) fun _ _ => abs_nonneg _
  have h1 : SF ρ r F u - SF ρ r G u = ∫ v in (0 : ℝ)..u,
      ((1 + ρ - F v - AF ρ r F v) - (1 + ρ - G v - AF ρ r G v)) := by
    unfold SF
    rw [← intervalIntegral.integral_sub]
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
  rw [h1]
  calc _ ≤ ∫ v in (0 : ℝ)..u, (|F v - G v| + D) := by
        rw [← Real.norm_eq_abs]
        apply intervalIntegral.norm_integral_le_of_norm_le hu
        · refine Eventually.of_forall fun v hv => ?_
          have := AF_diff hr hr' hF hG hv.1.le (hv.2.trans huR)
          rw [Real.norm_eq_abs]
          have e : (1 + ρ - F v - AF ρ r F v) - (1 + ρ - G v - AF ρ r G v) =
            -((F v - G v) + (AF ρ r F v - AF ρ r G v)) := by ring
          rw [e, abs_neg]
          exact (abs_add_le _ _).trans (by linarith)
        · apply Continuous.intervalIntegrable; fun_prop
    _ = (∫ v in (0 : ℝ)..u, |F v - G v|) + u * D := by
      rw [intervalIntegral.integral_add]
      · simp
      · apply Continuous.intervalIntegrable; fun_prop
      · simp
    _ ≤ D + R * D := by
      apply add_le_add _ (mul_le_mul_of_nonneg_right huR hD0)
      apply intervalIntegral.integral_mono_interval le_rfl hu huR
      · exact Eventually.of_forall fun v => abs_nonneg _
      · apply Continuous.intervalIntegrable; fun_prop
    _ = _ := by ring

lemma taylor_one {f f' : ℝ → ℝ} (hf : ∀ u, HasDerivAt f (f' u) u) {H δ K : ℝ} (hδ : 0 ≤ δ)
    (hK : ∀ s, H ≤ s → s ≤ H + δ → |f' s - f' H| ≤ K) :
    |f (H + δ) - f H - f' H * δ| ≤ K * δ := by
  have h := (convex_Icc H (H + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s - f' H * s) (f' := fun s => f' s - f' H) (C := K) (x := H) (y := H + δ)
    (fun s _ => by
      have := (hf s).sub ((hasDerivAt_id s).const_mul (f' H))
      simp only [mul_one] at this
      exact this.hasDerivWithinAt)
    (fun s hs => hK s hs.1 hs.2) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hδ] at h
  convert h using 2; ring

lemma gF_le (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) (hρ : 0 ≤ ρ) (u : ℝ) : gF ρ r F u ≤ ρ := by
  have hc : 0 < r / (1 - r) := div_pos hr (by linarith)
  exact max_le (by linarith [hF.nonneg u]) hρ

lemma AF_lip (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) (hρ : 0 ≤ ρ) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u ≤ v) : |AF ρ r F v - AF ρ r F u| ≤ ρ * (v - u) := by
  have h := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := AF ρ r F) (f' := fun s => (1 - r) * (gF ρ r F s - AF ρ r F s)) (C := ρ) (x := u) (y := v)
    (fun s _ => (AF_deriv hF s).hasDerivWithinAt)
    (fun s hs => by
      have h1 := AF_le_g hr' hF (hu.trans hs.1)
      have h2 := AF_nonneg (ρ := ρ) (F := F) hr' (hu.trans hs.1)
      have h3 := gF_le hr hr' hF hρ s
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
      nlinarith) ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 huv)] using h

lemma AF_taylor (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) (hρ : 0 ≤ ρ) {N H δ : ℝ} (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hN : ∀ s, H ≤ s → |F s - F H| ≤ N * (s - H)) (hN0 : 0 ≤ N) :
    |AF ρ r F (H + δ) - AF ρ r F H - (1 - r) * (gF ρ r F H - AF ρ r F H) * δ|
      ≤ (N + ρ) * δ * δ := by
  apply taylor_one (f' := fun s => (1 - r) * (gF ρ r F s - AF ρ r F s)) (AF_deriv hF) hδ
  intro s hs hs'
  have e1 : |gF ρ r F s - gF ρ r F H| ≤ N * (s - H) := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ((le_of_eq ?_).trans (hN s hs))
    rw [abs_sub_comm (F s)]; congr 1; ring
  have e2 := AF_lip hr hr' hF hρ hH hs
  have e3 : |(gF ρ r F s - gF ρ r F H) - (AF ρ r F s - AF ρ r F H)| ≤ (N + ρ) * (s - H) := by
    refine (abs_sub _ _).trans ?_
    linarith
  have e4 : (N + ρ) * (s - H) ≤ (N + ρ) * δ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc _ = (1 - r) * |(gF ρ r F s - gF ρ r F H) - (AF ρ r F s - AF ρ r F H)| := by
        rw [← abs_of_pos (by linarith : 0 < 1 - r), ← abs_mul, abs_of_pos (by linarith : 0 < 1 - r)]
        congr 1; ring
    _ ≤ 1 * |(gF ρ r F s - gF ρ r F H) - (AF ρ r F s - AF ρ r F H)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by linarith

lemma SF_taylor (hr : 0 < r) (hr' : r < 1) (hF : Fl ρ F) (hρ : 0 ≤ ρ) {N H δ : ℝ} (hH : 0 ≤ H)
    (hδ : 0 ≤ δ) (hN : ∀ s, H ≤ s → |F s - F H| ≤ N * (s - H)) (hN0 : 0 ≤ N) :
    |SF ρ r F (H + δ) - SF ρ r F H - (1 + ρ - F H - AF ρ r F H) * δ| ≤ (N + ρ) * δ * δ := by
  apply taylor_one (f' := fun s => 1 + ρ - F s - AF ρ r F s) (SF_deriv hF) hδ
  intro s hs hs'
  have e2 := AF_lip hr hr' hF hρ hH hs
  have e4 : (N + ρ) * (s - H) ≤ (N + ρ) * δ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e5 := hN s hs
  calc _ = |(F s - F H) + (AF ρ r F s - AF ρ r F H)| := by rw [← abs_neg]; congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := by linarith

end Fluid

/-! ### Profiles -/

section Profiles
variable {ρ r : ℝ} {z : Marked}

lemma rho_nonneg (hz : z ∈ markedSpace ρ) : 0 ≤ ρ := by
  have := hz.2.2.2 0; simp at this; linarith [hz.1]

lemma ranks_nonneg (hz : z ∈ markedSpace ρ) (k : ℕ) : 0 ≤ ranks z k := by
  cases k with
  | zero => exact le_max_of_le_left hz.1
  | succ k => exact le_max_of_le_left (hz.2.2.1 _)

lemma ranks_antitone (hz : z ∈ markedSpace ρ) : Antitone (ranks z) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := hz.2.1
  cases k with
  | zero =>
    simp only [ranks]
    exact max_le (le_max_of_le_right (h (Nat.zero_le _))) (le_max_of_le_left (min_le_left _ _))
  | succ k =>
    simp only [ranks]
    exact max_le (le_max_of_le_left (h (Nat.le_succ _)))
      ((min_le_right _ _).trans (le_max_left _ _))

lemma ranks_sum (hz : z ∈ markedSpace ρ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ranks z i + min z.1 (z.2 k) =
      z.1 + ∑ i ∈ Finset.range (k + 1), z.2 i := by
  induction k with
  | zero => simp [ranks, max_add_min]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => z.2 i)]
    have h : z.2 (k + 1) ≤ z.2 k := hz.2.1 (Nat.le_succ _)
    have : ranks z (k + 1) + min z.1 (z.2 (k + 1)) = z.2 (k + 1) + min z.1 (z.2 k) := by
      simp only [ranks]
      rcases le_total z.1 (z.2 (k + 1)) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (h1.trans h), max_eq_left h1]
      · rw [min_eq_right h1, max_eq_right (le_min h1 h)]; ring
    linarith

lemma ranks_sum_le (hz : z ∈ markedSpace ρ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ranks z i ≤ ρ := by
  cases k with
  | zero => simpa using rho_nonneg hz
  | succ k =>
    have := ranks_sum hz k
    have h2 := hz.2.2.2 (k + 1)
    have h3 : 0 ≤ min z.1 (z.2 k) := le_min hz.1 (hz.2.2.1 k)
    linarith

lemma ranks_summable (hz : z ∈ markedSpace ρ) : Summable (ranks z) :=
  summable_of_sum_range_le (ranks_nonneg hz) (ranks_sum_le hz)

lemma ranks_mul_le (hz : z ∈ markedSpace ρ) (k : ℕ) : ((k : ℝ) + 1) * ranks z k ≤ ρ := by
  refine le_trans ?_ (ranks_sum_le hz (k + 1))
  have : ∑ _i ∈ Finset.range (k + 1), ranks z k ≤ ∑ i ∈ Finset.range (k + 1), ranks z i :=
    Finset.sum_le_sum fun i hi => ranks_antitone hz (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  simpa using this

lemma ranks_le (hz : z ∈ markedSpace ρ) (k : ℕ) : ranks z k ≤ ρ := by
  have h1 := ranks_mul_le hz k
  have h2 := ranks_nonneg hz k
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma ranks_continuous (k : ℕ) : Continuous fun z : Marked => ranks z k := by
  cases k with
  | zero => simp only [ranks]; fun_prop
  | succ k => simp only [ranks]; fun_prop

/-- old mass, frozen on the negative half line -/
def Fz (z : Marked) (u : ℝ) : ℝ := oldMass z (max u 0)

lemma Fz_eq {u : ℝ} (hu : 0 ≤ u) : Fz z u = oldMass z u := by simp [Fz, hu]

lemma old_term_le (hz : z ∈ markedSpace ρ) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    max (ranks z k - u) 0 ≤ ranks z k := max_le (by linarith) (ranks_nonneg hz k)

lemma old_summable (hz : z ∈ markedSpace ρ) {u : ℝ} (hu : 0 ≤ u) :
    Summable fun k => max (ranks z k - u) 0 :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _) (old_term_le hz hu) (ranks_summable hz)

lemma Fz_fl (hz : z ∈ markedSpace ρ) : Fl ρ (Fz z) where
  cont := by
    unfold Fz oldMass
    refine continuous_tsum (fun k => by fun_prop) (ranks_summable hz) fun k u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact old_term_le hz (le_max_right _ _) k
  anti := fun u v h => by
    refine Summable.tsum_le_tsum (fun k => ?_) (old_summable hz (le_max_right _ _))
      (old_summable hz (le_max_right _ _))
    have := max_le_max h (le_refl (0 : ℝ))
    exact max_le_max (by linarith) le_rfl
  nonneg := fun u => tsum_nonneg fun k => le_max_right _ _
  le := fun u => by
    refine (Summable.tsum_le_tsum (old_term_le hz (le_max_right u 0))
      (old_summable hz (le_max_right _ _)) (ranks_summable hz)).trans ?_
    exact (ranks_summable hz).tsum_le_of_sum_range_le (ranks_sum_le hz)
  zero := fun u hu => by
    have h0 := rho_nonneg hz
    rw [Fz_eq (h0.trans hu)]
    unfold oldMass
    have : (fun k => max (ranks z k - u) 0) = fun _ => (0 : ℝ) := by
      funext k; exact max_eq_right (by linarith [ranks_le hz k])
    rw [this, tsum_zero]

lemma activeAt_eq {u : ℝ} (hu : 0 ≤ u) : activeAt ρ r z u = AF ρ r (Fz z) u := by
  simp only [activeAt, AF]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le hu] at hv
  simp only [Fz_eq hv.1]

lemma elapsed_eq {u : ℝ} (hu : 0 ≤ u) : elapsed ρ r z u = SF ρ r (Fz z) u := by
  simp only [elapsed, SF]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le hu] at hv
  simp only [Fz_eq hv.1, activeAt_eq hv.1]

lemma drain_eq (hr : 0 < r) (hr' : r < 1) (hz : z ∈ markedSpace ρ) {d : ℝ} (hd : 0 ≤ d) :
    drain ρ r z (SF ρ r (Fz z) d) = d := by
  have : {u : ℝ | 0 ≤ u ∧ SF ρ r (Fz z) d ≤ elapsed ρ r z u} = Set.Ici d := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      rw [elapsed_eq h1] at h2
      by_contra h
      push Not at h
      linarith [SF_lower hr hr' (Fz_fl hz) h1 h.le]
    · intro h
      refine ⟨hd.trans h, ?_⟩
      rw [elapsed_eq (hd.trans h)]
      linarith [SF_lower hr hr' (Fz_fl hz) hd h]
  rw [drain, this, csInf_Ici]

lemma drain_spec (hr : 0 < r) (hr' : r < 1) (hz : z ∈ markedSpace ρ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ drain ρ r z t ∧ drain ρ r z t ≤ t ∧ SF ρ r (Fz z) (drain ρ r z t) = t := by
  obtain ⟨d, h0, h1, h2⟩ := SF_surj hr hr' (Fz_fl hz) ht
  have := drain_eq hr hr' hz h0
  rw [h2] at this
  rw [this]; exact ⟨h0, h1, h2⟩

lemma epoch_fst (hr : 0 < r) (hr' : r < 1) (hz : z ∈ markedSpace ρ) {t : ℝ} (ht : 0 ≤ t) :
    (epoch ρ r z t).1 = AF ρ r (Fz z) (drain ρ r z t) :=
  activeAt_eq (drain_spec hr hr' hz ht).1

lemma epoch_snd (t : ℝ) (k : ℕ) :
    (epoch ρ r z t).2 k = max (ranks z k - drain ρ r z t) 0 := rfl

lemma epoch_mem_of (hr : 0 < r) (hr' : r < 1) (hz : z ∈ markedSpace ρ) {t ρ' : ℝ} (ht : 0 ≤ t)
    (h : AF ρ r (Fz z) (drain ρ r z t) + Fz z (drain ρ r z t) ≤ ρ') :
    epoch ρ r z t ∈ markedSpace ρ' := by
  obtain ⟨h0, _, _⟩ := drain_spec hr hr' hz ht
  refine ⟨?_, ?_, fun k => le_max_right _ _, fun k => ?_⟩
  · rw [epoch_fst hr hr' hz ht]; exact AF_nonneg hr' h0
  · intro i j hij
    exact max_le_max (by linarith [ranks_antitone hz hij]) le_rfl
  · rw [epoch_fst hr hr' hz ht]
    refine le_trans ?_ h
    rw [Fz_eq h0]
    have := (old_summable hz h0).sum_le_tsum (Finset.range k) fun i _ => le_max_right _ _
    simp only [epoch_snd]
    unfold oldMass
    linarith

lemma epoch_mem (hr : 0 < r) (hr' : r < 1) (hz : z ∈ markedSpace ρ) {t : ℝ} (ht : 0 ≤ t) :
    epoch ρ r z t ∈ markedSpace ρ :=
  epoch_mem_of hr hr' hz ht (AF_add_le hr hr' (Fz_fl hz) (drain_spec hr hr' hz ht).1)

lemma Fz_tendsto {z0 : Marked} {v : ℝ} (hv : 0 < v) :
    Tendsto (fun z => Fz z v) (𝓝[markedSpace ρ] z0) (𝓝 (Fz z0 v)) := by
  simp only [Fz_eq hv.le]
  unfold oldMass
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => if k ∈ Finset.range ⌈ρ / v⌉₊ then ρ else 0) ?_ ?_ ?_
  · exact summable_of_ne_finset_zero (s := Finset.range ⌈ρ / v⌉₊) fun k hk => by simp only [hk, ite_false]
  · intro k
    have : Continuous fun z : Marked => max (ranks z k - v) 0 := by
      have := ranks_continuous k; fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz k
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    split_ifs with hk
    · exact (old_term_le hz hv.le k).trans (ranks_le hz k)
    · rw [Finset.mem_range, not_lt, Nat.ceil_le, div_le_iff₀ hv] at hk
      have h1 := ranks_mul_le hz k
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine (max_eq_right ?_).le
      by_contra hcon
      push Not at hcon
      nlinarith

lemma Fz_int_tendsto {z0 : Marked} (hz0 : z0 ∈ markedSpace ρ) {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun z => ∫ v in (0 : ℝ)..R, |Fz z v - Fz z0 v|) (𝓝[markedSpace ρ] z0) (𝓝 0) := by
  have h : Tendsto (fun z => ∫ v in (0 : ℝ)..R, |Fz z v - Fz z0 v|) (𝓝[markedSpace ρ] z0)
      (𝓝 (∫ v in (0 : ℝ)..R, (0 : ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ρ)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have h1 := (Fz_fl hz).cont
      have h2 := (Fz_fl hz0).cont
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine Eventually.of_forall fun v _ => ?_
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      have h1 := Fz_fl hz
      have h2 := Fz_fl hz0
      constructor <;> linarith [h1.nonneg v, h1.le v, h2.nonneg v, h2.le v]
    · simp
    · refine Eventually.of_forall fun v hv => ?_
      rw [Set.uIoc_of_le hR] at hv
      have := ((Fz_tendsto (ρ := ρ) (z0 := z0) hv.1).sub_const (Fz z0 v)).abs
      simpa using this
  simpa using h

lemma epoch_continuousOn (hr : 0 < r) (hr' : r < 1) :
    ContinuousOn (fun p : Marked × ℝ => epoch ρ r p.1 p.2)
      (markedSpace ρ ×ˢ Set.Ici (0 : ℝ)) := by
  rintro ⟨z0, t0⟩ ⟨hz0, ht0⟩
  simp only [Set.mem_Ici] at hz0 ht0
  set l := 𝓝[markedSpace ρ ×ˢ Set.Ici (0 : ℝ)] (z0, t0) with hl
  have hF0 := Fz_fl hz0
  set R := t0 + 1 with hR
  have hR0 : 0 ≤ R := by linarith
  have l1 : Tendsto (fun p : Marked × ℝ => p.1) l (𝓝[markedSpace ρ] z0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with p hp using hp.1)
  have l2 : Tendsto (fun p : Marked × ℝ => p.2) l (𝓝 t0) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD := (Fz_int_tendsto hz0 hR0).comp l1
  have hev : ∀ᶠ p in l, p.1 ∈ markedSpace ρ ∧ 0 ≤ p.2 ∧ p.2 ≤ R := by
    filter_upwards [self_mem_nhdsWithin, l2.eventually_le_const (by linarith : t0 < R)] with p h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hd : Tendsto (fun p : Marked × ℝ => drain ρ r p.1 p.2) l (𝓝 (drain ρ r z0 t0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun p => (1 + R) * (∫ v in (0 : ℝ)..R, |Fz p.1 v - Fz z0 v|) + |p.2 - t0|) ?_ ?_
    · filter_upwards [hev] with p hp
      obtain ⟨a0, a1, a2⟩ := drain_spec hr hr' hp.1 hp.2.1
      obtain ⟨b0, _, b2⟩ := drain_spec hr hr' hz0 ht0
      have h1 := SF_diff hr hr' (Fz_fl hp.1) hF0 a0 (a1.trans hp.2.2)
      rw [a2] at h1
      have h2 : |drain ρ r p.1 p.2 - drain ρ r z0 t0| ≤
          |SF ρ r (Fz z0) (drain ρ r p.1 p.2) - t0| := by
        rcases le_total (drain ρ r p.1 p.2) (drain ρ r z0 t0) with h | h
        · have := SF_lower hr hr' hF0 a0 h
          rw [b2] at this
          rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm]
          exact this.trans (le_abs_self _)
        · have := SF_lower hr hr' hF0 b0 h
          rw [b2] at this
          rw [abs_of_nonneg (by linarith)]
          exact this.trans (le_abs_self _)
      rw [Real.dist_eq]
      calc _ ≤ _ := h2
        _ = |(p.2 - t0) - (p.2 - SF ρ r (Fz z0) (drain ρ r p.1 p.2))| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
        _ ≤ _ := by linarith
    · have := (hD.const_mul (1 + R)).add ((l2.sub_const t0).abs)
      simpa using this
  have hA : Tendsto (fun p : Marked × ℝ => (epoch ρ r p.1 p.2).1) l (𝓝 (epoch ρ r z0 t0).1) := by
    have h0 : Tendsto (fun p : Marked × ℝ => AF ρ r (Fz z0) (drain ρ r p.1 p.2)) l
        (𝓝 (epoch ρ r z0 t0).1) := by
      rw [epoch_fst hr hr' hz0 ht0]
      exact ((AF_cont hF0).tendsto _).comp hd
    have h1 : Tendsto (fun p : Marked × ℝ => (epoch ρ r p.1 p.2).1 -
        AF ρ r (Fz z0) (drain ρ r p.1 p.2)) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hD
      filter_upwards [hev] with p hp
      obtain ⟨a0, a1, _⟩ := drain_spec hr hr' hp.1 hp.2.1
      rw [epoch_fst hr hr' hp.1 hp.2.1]
      exact AF_diff hr hr' (Fz_fl hp.1) hF0 a0 (a1.trans hp.2.2)
    simpa using h1.add h0
  refine Tendsto.prodMk_nhds hA (tendsto_pi_nhds.2 fun k => ?_)
  have h1 : Tendsto (fun p : Marked × ℝ => ranks p.1 k) l (𝓝 (ranks z0 k)) :=
    ((ranks_continuous k).tendsto z0).comp (l1.mono_right nhdsWithin_le_nhds)
  exact (h1.sub hd).max tendsto_const_nhds

/-- The drainage clock has a genuine unique inverse, and the epoch is a continuous map into the profile space. -/
theorem epoch_regular (ρ r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) :
    (∀ z ∈ markedSpace ρ, ∀ t : ℝ, 0 ≤ t →
      0 ≤ drain ρ r z t ∧
      elapsed ρ r z (drain ρ r z t) = t ∧
      (∀ u : ℝ, 0 ≤ u → elapsed ρ r z u = t → u = drain ρ r z t) ∧
      epoch ρ r z t ∈ markedSpace ρ) ∧
    ContinuousOn (fun p : Marked × ℝ => epoch ρ r p.1 p.2)
      (markedSpace ρ ×ˢ Set.Ici (0 : ℝ)) := by
  refine ⟨fun z hz t ht => ?_, epoch_continuousOn hr hr'⟩
  obtain ⟨h0, _, h2⟩ := drain_spec hr hr' hz ht
  refine ⟨h0, by rw [elapsed_eq h0, h2], fun u hu h => ?_, epoch_mem hr hr' hz ht⟩
  rw [elapsed_eq hu] at h
  exact SF_inj hr hr' (Fz_fl hz) hu h0 (h.trans h2.symm)

end Profiles

/-! ### Ranking of finite vectors -/

section Ranking
variable {n : ℕ}

def cnt (v : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter (fun i : Fin n => t ≤ v i)).card

def rk (v : Fin n → ℝ) (k : ℕ) : ℝ := sSup (insert (0 : ℝ) {t : ℝ | k < cnt v t})

lemma ranked_eq (η : Fin n → ℕ) : ranked η = rk (fun i => (η i : ℝ) / n) := rfl

lemma rk_bdd (v : Fin n → ℝ) (k : ℕ) : BddAbove (insert (0 : ℝ) {t : ℝ | k < cnt v t}) := by
  refine ⟨∑ i, |v i|, ?_⟩
  rintro t (rfl | ht)
  · exact Finset.sum_nonneg fun i _ => abs_nonneg _
  · have : 0 < cnt v t := lt_of_le_of_lt (Nat.zero_le _) ht
    obtain ⟨i, hi⟩ := Finset.card_pos.1 this
    exact ((Finset.mem_filter.1 hi).2.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

lemma rk_nonneg (v : Fin n → ℝ) (k : ℕ) : 0 ≤ rk v k :=
  le_csSup (rk_bdd v k) (Set.mem_insert _ _)

lemma le_rk_iff (v : Fin n → ℝ) (k : ℕ) {t : ℝ} (ht : 0 < t) : t ≤ rk v k ↔ k < cnt v t := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    let T : Finset ℝ := insert 0 ((Finset.univ.filter (fun i => v i < t)).image v)
    have hT : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have h1 : T.max' hT < t := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ht
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
        exact (Finset.mem_filter.1 hi).2
    have h2 : rk v k ≤ T.max' hT := by
      apply csSup_le ⟨0, Set.mem_insert _ _⟩
      rintro s (rfl | hs)
      · exact T.le_max' _ (Finset.mem_insert_self _ _)
      · have hs' : cnt v t < cnt v s := lt_of_le_of_lt hc hs
        obtain ⟨i, hi, hi'⟩ : ∃ i, s ≤ v i ∧ ¬ t ≤ v i := by
          by_contra hall
          push Not at hall
          refine absurd (Finset.card_le_card ?_) (not_le.2 hs')
          intro i hi
          exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hall i (Finset.mem_filter.1 hi).2⟩
        refine hi.trans (T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v ?_)))
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, not_le.1 hi'⟩
    linarith
  · intro h
    exact le_csSup (rk_bdd v k) (Set.mem_insert_of_mem _ h)

lemma eq_of_thr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ t, 0 < t → (t ≤ a ↔ t ≤ b)) :
    a = b := by
  apply le_antisymm
  · rcases ha.eq_or_lt with h0 | h0
    · rw [← h0]; exact hb
    · exact (h a h0).1 le_rfl
  · rcases hb.eq_or_lt with h0 | h0
    · rw [← h0]; exact ha
    · exact (h b h0).2 le_rfl

lemma rk_antitone (v : Fin n → ℝ) : Antitone (rk v) := by
  intro i j hij
  rcases (rk_nonneg v j).eq_or_lt with h0 | h0
  · rw [← h0]; exact rk_nonneg v i
  · exact (le_rk_iff v i h0).2 (lt_of_le_of_lt hij ((le_rk_iff v j h0).1 le_rfl))

lemma rk_le_add {v w : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, v i ≤ w i + ε) (k : ℕ) :
    rk v k ≤ rk w k + ε := by
  by_contra hc
  push Not at hc
  have hw := rk_nonneg w k
  have h1 := (le_rk_iff v k (by linarith : 0 < rk v k)).1 le_rfl
  have h2 : cnt v (rk v k) ≤ cnt w (rk v k - ε) := by
    apply Finset.card_le_card
    intro i hi
    have := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ i, by linarith [h i]⟩
  have := (le_rk_iff w k (by linarith : 0 < rk v k - ε)).2 (lt_of_lt_of_le h1 h2)
  linarith

lemma rk_abs_sub {v w : Fin n → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ i, |v i - w i| ≤ ε) (k : ℕ) :
    |rk v k - rk w k| ≤ ε := by
  have h1 := rk_le_add hε (fun i => by linarith [(abs_le.1 (h i)).2] : ∀ i, v i ≤ w i + ε) k
  have h2 := rk_le_add hε (fun i => by linarith [(abs_le.1 (h i)).1] : ∀ i, w i ≤ v i + ε) k
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma rk_shift (v : Fin n → ℝ) {d : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    max (rk v k - d) 0 = rk (fun i => max (v i - d) 0) k := by
  apply eq_of_thr (le_max_right _ _) (rk_nonneg _ _)
  intro t ht
  rw [le_rk_iff _ _ ht]
  have h1 : cnt (fun i => max (v i - d) 0) t = cnt v (t + d) := by
    unfold cnt
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_max_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h; left; linarith
  rw [h1, ← le_rk_iff v k (by linarith), le_max_iff]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; left; linarith

lemma cnt_insert (v : Fin n → ℝ) (B : Fin n) {t : ℝ} (ht : 0 < t) :
    cnt v t = cnt (fun i => if i = B then 0 else v i) t + if t ≤ v B then 1 else 0 := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ B),
    ← Finset.add_sum_erase _ (fun i => if t ≤ (if i = B then 0 else v i) then 1 else 0)
      (Finset.mem_univ B)]
  have : ∑ x ∈ Finset.univ.erase B, (if t ≤ v x then 1 else 0) =
      ∑ x ∈ Finset.univ.erase B, (if t ≤ (if x = B then 0 else v x) then 1 else 0) :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  rw [this]
  simp [not_le.2 ht]
  ring

lemma rk_insert (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) (B : Fin n) (k : ℕ) :
    ranks (v B, rk (fun i => if i = B then 0 else v i)) k = rk v k := by
  set v' : Fin n → ℝ := fun i => if i = B then 0 else v i with hv'
  apply eq_of_thr _ (rk_nonneg _ _)
  · intro t ht
    have hci : cnt v t = cnt v' t + if t ≤ v B then 1 else 0 := cnt_insert v B ht
    rw [le_rk_iff v k ht, hci]
    cases k with
    | zero =>
      simp only [ranks, le_max_iff, le_rk_iff v' 0 ht]
      split_ifs with h <;> simp [h]
    | succ k =>
      simp only [ranks, le_max_iff, le_min_iff, le_rk_iff v' _ ht]
      split_ifs with h <;> simp [h]
      omega
  · cases k with
    | zero => exact le_max_of_le_left (hv B)
    | succ k => exact le_max_of_le_left (rk_nonneg _ _)

lemma rk_hasSum (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) : HasSum (rk v) (∑ i, v i) := by
  let σ := Tuple.sort (fun i => - v i)
  have hσ : ∀ i j, i ≤ j → v (σ j) ≤ v (σ i) := fun i j h => by
    have := Tuple.monotone_sort (fun i => - v i) h
    simpa using this
  have hcnt : ∀ t, cnt v t = (Finset.univ.filter (fun i => t ≤ v (σ i))).card := by
    intro t
    unfold cnt
    rw [Finset.card_filter, Finset.card_filter]
    exact (Equiv.sum_comp σ (fun i => if t ≤ v i then 1 else 0)).symm
  have h1 : ∀ k : Fin n, rk v k = v (σ k) := by
    intro k
    apply eq_of_thr (rk_nonneg _ _) (hv _)
    intro t ht
    rw [le_rk_iff v k ht, hcnt]
    constructor
    · intro h
      by_contra hc
      have : (Finset.univ.filter (fun i => t ≤ v (σ i))) ⊆ Finset.Iio k := by
        intro i hi
        rw [Finset.mem_Iio]
        by_contra hik
        exact hc ((Finset.mem_filter.1 hi).2.trans (hσ _ _ (not_lt.1 hik)))
      have := Finset.card_le_card this
      rw [Fin.card_Iio] at this
      omega
    · intro h
      have : Finset.Iic k ⊆ (Finset.univ.filter (fun i => t ≤ v (σ i))) := by
        intro i hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ i, h.trans (hσ _ _ (Finset.mem_Iic.1 hi))⟩
      have := Finset.card_le_card this
      rw [Fin.card_Iic] at this
      omega
  have h2 : ∀ k ∉ Finset.range n, rk v k = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    by_contra h0
    have hpos := lt_of_le_of_ne (rk_nonneg v k) (Ne.symm h0)
    have h3 := (le_rk_iff v k hpos).1 le_rfl
    have h4 : cnt v (rk v k) ≤ n := by
      unfold cnt; exact (Finset.card_filter_le _ _).trans (by simp)
    omega
  have h3 : HasSum (rk v) (∑ k ∈ Finset.range n, rk v k) := hasSum_sum_of_ne_finset_zero h2
  convert h3 using 1
  rw [Finset.sum_range, ← Equiv.sum_comp σ v]
  exact Finset.sum_congr rfl fun k _ => (h1 k).symm

lemma scaled_sum {ρ : ℝ} (hρ : 0 ≤ ρ) {s : State n} (hs : s ∈ states ρ n) :
    ∑ i, (s.1 i : ℝ) / n ≤ ρ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Fin.pos s.2)
  rw [← Finset.sum_div, div_le_iff₀ hn, ← Nat.cast_sum, mem_states.1 hs]
  exact Nat.floor_le (by positivity)

lemma observe_eq (s : State n) : observe s = ((s.1 s.2 : ℝ) / n,
    rk (fun i => if i = s.2 then 0 else (s.1 i : ℝ) / n)) := by
  unfold observe
  rw [ranked_eq]
  congr 2
  funext i
  split_ifs <;> simp

lemma ranks_observe (s : State n) : ranks (observe s) = ranked s.1 := by
  funext k
  rw [observe_eq, ranked_eq]
  exact rk_insert (fun i => (s.1 i : ℝ) / n) (fun i => by positivity) s.2 k

lemma observe_mem' {ρ : ℝ} {s : State n} (h2 : ∑ i, (s.1 i : ℝ) / n ≤ ρ) :
    observe s ∈ markedSpace ρ := by
  rw [observe_eq]
  refine ⟨by positivity, rk_antitone _, rk_nonneg _, fun k => ?_⟩
  have h0 : ∀ i, 0 ≤ (if i = s.2 then 0 else (s.1 i : ℝ) / n) := fun i => by
    split_ifs <;> positivity
  have h1 := sum_le_hasSum (Finset.range k) (fun i _ => rk_nonneg _ i) (rk_hasSum _ h0)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s.2)] at h1 h2
  have h3 : ∑ x ∈ Finset.univ.erase s.2, (if x = s.2 then 0 else (s.1 x : ℝ) / n) =
      ∑ x ∈ Finset.univ.erase s.2, (s.1 x : ℝ) / n :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  rw [h3] at h1
  simp only [ite_true, zero_add] at h1
  simp only
  linarith

lemma observe_mem {ρ : ℝ} (hρ : 0 ≤ ρ) {s : State n} (hs : s ∈ states ρ n) :
    observe s ∈ markedSpace ρ := observe_mem' (scaled_sum hρ hs)

lemma oldMass_observe (s : State n) {u : ℝ} (hu : 0 ≤ u) :
    oldMass (observe s) u = ∑ i, max ((s.1 i : ℝ) / n - u) 0 := by
  unfold oldMass
  rw [ranks_observe, ranked_eq]
  simp only [rk_shift _ hu]
  exact (rk_hasSum _ fun i => le_max_right _ _).tsum_eq

end Ranking

/-! ### Part D: the reset kernel -/

section Kernel

/-- exponential law of rate `L` -/
def eL (L : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ici (0 : ℝ))).withDensity
    (fun t => ENNReal.ofReal (L * Real.exp (-(L * t))))

variable {ρ r L : ℝ}

lemma eL_integral (hL : 0 < L) (g : ℝ → ℝ) :
    ∫ t, g t ∂(eL L) = ∫ t in Set.Ici (0 : ℝ), L * Real.exp (-(L * t)) * g t := by
  unfold eL
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma eL_weight_int (hL : 0 < L) :
    IntegrableOn (fun t => L * Real.exp (-(L * t))) (Set.Ici (0 : ℝ)) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have := (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hL) 0).const_mul L
  simp only [neg_mul] at this
  exact this

lemma eL_weight (hL : 0 < L) : ∫ t in Set.Ici (0 : ℝ), L * Real.exp (-(L * t)) = 1 := by
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul]
  have := integral_exp_mul_Ioi (neg_lt_zero.2 hL) 0
  simp only [neg_mul] at this
  rw [this]
  simp; field_simp

lemma eL_prob (hL : 0 < L) : IsProbabilityMeasure (eL L) := by
  constructor
  unfold eL
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (eL_weight_int hL)
      (Eventually.of_forall fun t => by positivity), eL_weight hL, ENNReal.ofReal_one]

lemma eL_ae_nonneg (L : ℝ) : ∀ᵐ t ∂(eL L), 0 ≤ t :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ici)

lemma eL_ae_pos (L : ℝ) : ∀ᵐ t ∂(eL L), 0 < t := by
  have h1 : ∀ᵐ t ∂(eL L), t ≠ 0 := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    exact ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [h1, eL_ae_nonneg L] with t h2 h3 using lt_of_le_of_ne h3 (Ne.symm h2)

/-- the exponential law has no memory -/
lemma eL_shift (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T) (g : ℝ → ℝ) :
    ∫ t in Set.Ici T, g t ∂(eL L) = Real.exp (-(L * T)) * ∫ t, g (t + T) ∂(eL L) := by
  rw [← integral_indicator measurableSet_Ici, eL_integral hL, eL_integral hL]
  have h1 : ∀ t, L * Real.exp (-(L * t)) * (Set.Ici T).indicator g t =
      (Set.Ici T).indicator (fun t => L * Real.exp (-(L * t)) * g t) t := by
    intro t
    by_cases h : t ∈ Set.Ici T <;> simp [Set.indicator, h]
  simp only [h1]
  rw [setIntegral_indicator measurableSet_Ici, Set.Ici_inter_Ici, sup_eq_right.2 hT,
    ← (measurePreserving_add_right volume T).setIntegral_preimage_emb
      (measurableEmbedding_addRight T), ← integral_const_mul]
  simp only [Set.preimage_add_const_Ici, sub_self]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  have : Real.exp (-(L * (t + T))) = Real.exp (-(L * T)) * Real.exp (-(L * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

lemma eL_real_Ici (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T) :
    (eL L).real (Set.Ici T) = Real.exp (-(L * T)) := by
  have := eL_prob hL
  have h := eL_shift hL hT (fun _ => 1)
  simpa using h

lemma eL_Ici_pos (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T) : 0 < eL L (Set.Ici T) := by
  have h := eL_real_Ici hL hT
  rw [pos_iff_ne_zero]
  intro h0
  rw [measureReal_def, h0] at h
  simp at h
  exact absurd h (Real.exp_pos _).ne

lemma eL_Iio_lt (hL : 0 < L) {T : ℝ} (hT : 0 ≤ T) : eL L (Set.Iio T) < 1 := by
  have := eL_prob hL
  have h : eL L (Set.Iio T) = 1 - eL L (Set.Ici T) := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
  rw [h]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (eL_Ici_pos hL hT).ne'

lemma eL_Ioo_pos (hL : 0 < L) {T : ℝ} (hT : 0 < T) : 0 < eL L (Set.Ioo 0 T) := by
  have := eL_prob hL
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : (eL L).real (Set.Ici T) = 1 := by
    have : ∀ᵐ t ∂(eL L), t ∈ Set.Ici T := by
      filter_upwards [eL_ae_pos L, measure_eq_zero_iff_ae_notMem.1 h0] with t h2 h3
      by_contra h4
      exact h3 ⟨h2, not_le.1 h4⟩
    rw [measureReal_def, (mem_ae_iff_prob_eq_one measurableSet_Ici).1 this]; simp
  rw [eL_real_Ici hL hT.le, Real.exp_eq_one_iff] at h1
  nlinarith

/-- averaging over one epoch -/
def Kop (ρ r L : ℝ) (f : Marked → ℝ) (z : Marked) : ℝ := ∫ t, f (epoch ρ r z t) ∂(eL L)

lemma Kop_eq (hL : 0 < L) (f : Marked → ℝ) (z : Marked) : Kop ρ r L f z =
    ∫ t in Set.Ici (0 : ℝ), L * Real.exp (-(L * t)) * f (epoch ρ r z t) := eL_integral hL _

lemma space_closed (ρ : ℝ) : IsClosed (markedSpace ρ) := by
  have : markedSpace ρ = {z : Marked | 0 ≤ z.1} ∩ ((⋂ i : ℕ, ⋂ j : ℕ, ⋂ _ : i ≤ j,
      {z : Marked | z.2 j ≤ z.2 i}) ∩ ((⋂ i : ℕ, {z : Marked | 0 ≤ z.2 i}) ∩
      ⋂ k : ℕ, {z : Marked | z.1 + (∑ i ∈ Finset.range k, z.2 i) ≤ ρ})) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact Iff.rfl
  rw [this]
  refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop)) (IsClosed.inter ?_
    (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)

lemma space_compact (ρ : ℝ) : IsCompact (markedSpace ρ) := by
  refine (isCompact_Icc (a := ((0, fun _ => 0) : Marked)) (b := (ρ, fun _ => ρ))).of_isClosed_subset
    (space_closed ρ) ?_
  intro z hz
  have h0 := hz.2.2.2 0
  simp at h0
  refine ⟨⟨hz.1, hz.2.2.1⟩, ⟨h0, fun i => ?_⟩⟩
  have h1 := hz.2.2.2 (i + 1)
  have h2 := Finset.single_le_sum (f := z.2) (fun j _ => hz.2.2.1 j)
    (Finset.mem_range.2 (Nat.lt_succ_self i))
  linarith [hz.1]

lemma space_meas (ρ : ℝ) : MeasurableSet (markedSpace ρ) := (space_closed ρ).measurableSet

section Meas
variable {ν : Measure Marked}

lemma ae_space [IsProbabilityMeasure ν] (h : ν (markedSpace ρ) = 1) :
    ∀ᵐ z ∂ν, z ∈ markedSpace ρ := (mem_ae_iff_prob_eq_one (space_meas ρ)).2 h

lemma aesm_space (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) : AEStronglyMeasurable f ν := by
  have := hf.aestronglyMeasurable (μ := ν) (space_meas ρ)
  rwa [Measure.restrict_eq_self_of_ae_mem h] at this

lemma int_space [IsProbabilityMeasure ν] (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (space_compact ρ).exists_bound_of_continuousOn hf
  refine Integrable.mono' (integrable_const C) (aesm_space h hf) ?_
  filter_upwards [h] with z hz using hC z hz

lemma int_between [IsProbabilityMeasure ν] (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) {m M : ℝ}
    (hb : ∀ z ∈ markedSpace ρ, m ≤ f z ∧ f z ≤ M) : m ≤ ∫ z, f z ∂ν ∧ ∫ z, f z ∂ν ≤ M := by
  have hi := int_space h hf
  constructor
  · have := integral_mono_ae (integrable_const m) hi
      (by filter_upwards [h] with z hz using (hb z hz).1)
    simpa using this
  · have := integral_mono_ae hi (integrable_const M)
      (by filter_upwards [h] with z hz using (hb z hz).2)
    simpa using this

/-- law after one epoch -/
def nuK (ρ r L : ℝ) (ν : Measure Marked) : Measure Marked :=
  (ν.prod (eL L)).map (fun p => epoch ρ r p.1 p.2)

lemma prod_ae (hL : 0 < L) [IsProbabilityMeasure ν] (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) :
    ∀ᵐ p ∂(ν.prod (eL L)), p.1 ∈ markedSpace ρ ∧ 0 < p.2 := by
  have := eL_prob hL
  have h1 : ∀ᵐ p ∂(ν.prod (eL L)), p.1 ∈ markedSpace ρ := Measure.quasiMeasurePreserving_fst.ae h
  have h2 : ∀ᵐ p ∂(ν.prod (eL L)), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (eL_ae_pos L)
  filter_upwards [h1, h2] with p a b using ⟨a, b⟩

lemma epoch_aem (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) [IsProbabilityMeasure ν]
    (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) :
    AEMeasurable (fun p : Marked × ℝ => epoch ρ r p.1 p.2) (ν.prod (eL L)) := by
  have h1 := (epoch_continuousOn (ρ := ρ) hr hr').aemeasurable (μ := ν.prod (eL L))
    ((space_meas ρ).prod measurableSet_Ici)
  rwa [Measure.restrict_eq_self_of_ae_mem] at h1
  filter_upwards [prod_ae hL h] with p hp using ⟨hp.1, hp.2.le⟩

lemma nuK_prob (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) [IsProbabilityMeasure ν]
    (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) : IsProbabilityMeasure (nuK ρ r L ν) := by
  have := eL_prob hL
  exact (Measure.isProbabilityMeasure_map_iff (epoch_aem hr hr' hL h)).2 inferInstance

lemma nuK_ae (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) [IsProbabilityMeasure ν]
    (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) : ∀ᵐ z ∂(nuK ρ r L ν), z ∈ markedSpace ρ := by
  unfold nuK
  refine (ae_map_iff (p := fun z => z ∈ markedSpace ρ) (epoch_aem hr hr' hL h)
    (space_meas ρ)).2 ?_
  filter_upwards [prod_ae hL h] with p hp using epoch_mem hr hr' hp.1 hp.2.le

lemma nuK_integral (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) [IsProbabilityMeasure ν]
    (h : ∀ᵐ z ∂ν, z ∈ markedSpace ρ) {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    ∫ z, f z ∂(nuK ρ r L ν) = ∫ z, Kop ρ r L f z ∂ν := by
  have := eL_prob hL
  have h1 := nuK_prob hr hr' hL h
  have h2 := nuK_ae hr hr' hL h
  have h3 := epoch_aem hr hr' hL h
  have h4 : Integrable f (nuK ρ r L ν) := int_space h2 hf
  have h5 : Integrable (fun p : Marked × ℝ => f (epoch ρ r p.1 p.2)) (ν.prod (eL L)) :=
    h4.comp_aemeasurable h3
  unfold nuK
  rw [integral_map h3 h4.aestronglyMeasurable, integral_prod _ h5]
  rfl

lemma equil_ae (h : Equilibrium ρ r L ν) : ∀ᵐ z ∂ν, z ∈ markedSpace ρ := by
  have := h.1; exact ae_space h.2.1

lemma equil_fix (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) (h : Equilibrium ρ r L ν) :
    nuK ρ r L ν = ν := by
  have h1 := h.1
  have h2 := equil_ae h
  have h3 := nuK_prob hr hr' hL h2
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [nuK_integral hr hr' hL h2 f.continuous.continuousOn, h.2.2 f f.continuous]
  simp only [Kop_eq hL]

lemma equil_int (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) (h : Equilibrium ρ r L ν)
    {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    ∫ z, f z ∂ν = ∫ z, Kop ρ r L f z ∂ν := by
  have h1 := h.1
  rw [← nuK_integral hr hr' hL (equil_ae h) hf, equil_fix hr hr' hL h]

end Meas

lemma epoch_curve (hr : 0 < r) (hr' : r < 1) {z : Marked} (hz : z ∈ markedSpace ρ)
    {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    ContinuousOn (fun t => f (epoch ρ r z t)) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun t : ℝ => epoch ρ r z t) (Set.Ici 0) :=
    (epoch_continuousOn (ρ := ρ) hr hr').comp (f := fun t : ℝ => (z, t))
      (by fun_prop) fun t ht => ⟨hz, ht⟩
  exact hf.comp h1 fun t ht => epoch_mem hr hr' hz ht

lemma epoch_curve_int (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) {z : Marked}
    (hz : z ∈ markedSpace ρ) {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    Integrable (fun t => f (epoch ρ r z t)) (eL L) := by
  have := eL_prob hL
  obtain ⟨C, hC⟩ := (space_compact ρ).exists_bound_of_continuousOn hf
  have h1 := (epoch_curve hr hr' hz hf).aestronglyMeasurable (μ := eL L) measurableSet_Ici
  rw [Measure.restrict_eq_self_of_ae_mem (s := Set.Ici 0) (eL_ae_nonneg L)] at h1
  refine Integrable.mono' (integrable_const C) h1 ?_
  filter_upwards [eL_ae_nonneg L] with t ht using hC _ (epoch_mem hr hr' hz ht)

lemma Kop_continuousOn (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) : ContinuousOn (Kop ρ r L f) (markedSpace ρ) := by
  have := eL_prob hL
  obtain ⟨C, hC⟩ := (space_compact ρ).exists_bound_of_continuousOn hf
  intro z0 hz0
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const C) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (epoch_curve_int hr hr' hL hz hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    filter_upwards [eL_ae_nonneg L] with t ht using hC _ (epoch_mem hr hr' hz ht)
  · filter_upwards [eL_ae_nonneg L] with t ht
    have h1 : ContinuousOn (fun z : Marked => epoch ρ r z t) (markedSpace ρ) :=
      (epoch_continuousOn (ρ := ρ) hr hr').comp (f := fun z : Marked => (z, t))
        (by fun_prop) fun z hz => ⟨hz, ht⟩
    exact (hf.comp h1 fun z hz => epoch_mem hr hr' hz ht) z0 hz0

lemma zero_mem (hρ : 0 ≤ ρ) : ((0, fun _ => 0) : Marked) ∈ markedSpace ρ :=
  ⟨le_rfl, fun _ _ _ => le_rfl, fun _ => le_rfl, fun k => by simpa using hρ⟩

lemma Fz_zero : Fz ((0, fun _ => 0) : Marked) = fun _ => 0 := by
  funext u
  unfold Fz oldMass
  have : (fun k => max (ranks ((0, fun _ => 0) : Marked) k - max u 0) 0) = fun _ => (0 : ℝ) := by
    funext k
    have : ranks ((0, fun _ => 0) : Marked) k = 0 := by cases k <;> simp [ranks]
    rw [this]
    exact max_eq_right (by linarith [le_max_right u 0])
  rw [this, tsum_zero]

/-- every epoch eventually runs along the epoch from the empty profile -/
lemma epoch_meet (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) :
    ∃ S0, 0 ≤ S0 ∧ ∀ z ∈ markedSpace ρ, ∃ T, 0 ≤ T ∧ T ≤ (1 + ρ) * (2 * ρ) ∧
      ∀ τ, 0 ≤ τ → epoch ρ r z (τ + T) = epoch ρ r (0, fun _ => 0) (τ + S0) := by
  have hc : 0 < r / (1 - r) := div_pos hr (by linarith)
  have hρ0 : 0 < ρ := by linarith
  have hz0 := zero_mem hρ0.le
  have hF0 := Fl_zero hρ0.le
  have hS0 : ρ ≤ SF ρ r (fun _ => 0) ρ := by
    have := SF_lower hr hr' hF0 le_rfl hρ0.le
    rw [SF_zero] at this; linarith
  refine ⟨SF ρ r (fun _ => 0) ρ, hρ0.le.trans hS0, fun z hz => ?_⟩
  have hF := Fz_fl hz
  obtain ⟨u, hu1, hu2, hu⟩ := fluid_meet hr hr' (by linarith) hF
  have hu0 : 0 ≤ u := hρ0.le.trans hu1
  have hT1 := SF_lower hr hr' hF le_rfl hu0
  have hT2 := SF_upper hr' hF le_rfl hu0
  rw [SF_zero] at hT1 hT2
  have hT0 : 0 ≤ SF ρ r (Fz z) u := by linarith
  refine ⟨SF ρ r (Fz z) u, hT0, by nlinarith, fun τ hτ => ?_⟩
  obtain ⟨d0, _, d2⟩ := drain_spec hr hr' hz0 (t := τ + SF ρ r (fun _ => 0) ρ) (by linarith)
  set d := drain ρ r (0, fun _ => 0) (τ + SF ρ r (fun _ => 0) ρ) with hd
  rw [Fz_zero] at d2
  have hdρ : ρ ≤ d := by
    by_contra h
    push Not at h
    have := SF_lower hr hr' hF0 d0 h.le
    linarith
  obtain ⟨e1, e2⟩ := hu (d - ρ) (by linarith)
  rw [add_sub_cancel, d2] at e2
  rw [add_sub_cancel] at e1
  have e3 : drain ρ r z (τ + SF ρ r (Fz z) u) = u + (d - ρ) := by
    have := drain_eq hr hr' hz (d := u + (d - ρ)) (by linarith)
    rw [← this, e2]; congr 1; ring
  apply Prod.ext
  · rw [epoch_fst hr hr' hz (by linarith), epoch_fst hr hr' hz0 (by linarith), e3, e1, Fz_zero]
  · funext k
    rw [epoch_snd, epoch_snd, e3, ← hd, max_eq_right (by linarith [ranks_le hz k]),
      max_eq_right (by linarith [ranks_le hz0 k])]

/-- one epoch contracts the oscillation -/
lemma Kop_osc (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ f : Marked → ℝ, ContinuousOn f (markedSpace ρ) → ∃ κ : ℝ, ∀ m M,
      (∀ z ∈ markedSpace ρ, m ≤ f z ∧ f z ≤ M) → ∀ z ∈ markedSpace ρ,
        m * (1 - β) + β * κ ≤ Kop ρ r L f z ∧ Kop ρ r L f z ≤ M * (1 - β) + β * κ := by
  have := eL_prob hL
  have hc : 0 < r / (1 - r) := div_pos hr (by linarith)
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨S0, hS0, hmeet⟩ := epoch_meet hr hr' hρ
  refine ⟨Real.exp (-(L * ((1 + ρ) * (2 * ρ)))), Real.exp_pos _, ?_, fun f hf => ?_⟩
  · rw [Real.exp_le_one_iff]
    have : 0 ≤ L * ((1 + ρ) * (2 * ρ)) := by positivity
    linarith
  set β := Real.exp (-(L * ((1 + ρ) * (2 * ρ)))) with hβ
  have hz0 := zero_mem hρ0.le
  refine ⟨∫ τ, f (epoch ρ r (0, fun _ => 0) (τ + S0)) ∂(eL L), fun m M hb z hz => ?_⟩
  set κ := ∫ τ, f (epoch ρ r (0, fun _ => 0) (τ + S0)) ∂(eL L) with hκ
  obtain ⟨T, hT0, hT1, hT⟩ := hmeet z hz
  have hi := epoch_curve_int hr hr' hL hz hf
  have h2 : ∫ t in Set.Ici T, f (epoch ρ r z t) ∂(eL L) = Real.exp (-(L * T)) * κ := by
    rw [eL_shift hL hT0]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [eL_ae_nonneg L] with τ hτ
    rw [hT τ hτ]
  have hsplit : Kop ρ r L f z = Real.exp (-(L * T)) * κ +
      ∫ t in (Set.Ici T)ᶜ, f (epoch ρ r z t) ∂(eL L) := by
    rw [← h2]; exact (integral_add_compl measurableSet_Ici hi).symm
  have hmass : (eL L).real (Set.Ici T)ᶜ = 1 - Real.exp (-(L * T)) := by
    rw [probReal_compl_eq_one_sub measurableSet_Ici, eL_real_Ici hL hT0]
  have hbt : ∀ᵐ t ∂(eL L), m ≤ f (epoch ρ r z t) ∧ f (epoch ρ r z t) ≤ M := by
    filter_upwards [eL_ae_nonneg L] with t ht using hb _ (epoch_mem hr hr' hz ht)
  have h3 : m * (1 - Real.exp (-(L * T))) ≤ ∫ t in (Set.Ici T)ᶜ, f (epoch ρ r z t) ∂(eL L) := by
    have := integral_mono_ae (μ := (eL L).restrict (Set.Ici T)ᶜ) (integrable_const m)
      hi.integrableOn (ae_restrict_of_ae (by filter_upwards [hbt] with t h using h.1))
    rw [integral_const, measureReal_restrict_apply_univ, hmass, smul_eq_mul] at this
    linarith
  have h4 : ∫ t in (Set.Ici T)ᶜ, f (epoch ρ r z t) ∂(eL L) ≤ M * (1 - Real.exp (-(L * T))) := by
    have := integral_mono_ae (μ := (eL L).restrict (Set.Ici T)ᶜ) hi.integrableOn
      (integrable_const M) (ae_restrict_of_ae (by filter_upwards [hbt] with t h using h.2))
    rw [integral_const, measureReal_restrict_apply_univ, hmass, smul_eq_mul] at this
    linarith
  have h5 : m ≤ κ ∧ κ ≤ M := by
    have hbt' : ∀ᵐ t ∂(eL L), m ≤ f (epoch ρ r z (t + T)) ∧ f (epoch ρ r z (t + T)) ≤ M := by
      filter_upwards [eL_ae_nonneg L] with t ht using hb _ (epoch_mem hr hr' hz (by linarith))
    have hκ' : κ = ∫ t, f (epoch ρ r z (t + T)) ∂(eL L) := by
      refine integral_congr_ae ?_
      filter_upwards [eL_ae_nonneg L] with τ hτ
      rw [hT τ hτ]
    have hi' : Integrable (fun t => f (epoch ρ r z (t + T))) (eL L) := by
      obtain ⟨C, hC⟩ := (space_compact ρ).exists_bound_of_continuousOn hf
      have h1 : ContinuousOn (fun t => f (epoch ρ r z (t + T))) (Set.Ici 0) :=
        (epoch_curve hr hr' hz hf).comp (f := fun t : ℝ => t + T) (by fun_prop)
          fun t ht => by simp only [Set.mem_Ici] at ht ⊢; linarith
      have h1 := h1.aestronglyMeasurable (μ := eL L) measurableSet_Ici
      rw [Measure.restrict_eq_self_of_ae_mem (s := Set.Ici 0) (eL_ae_nonneg L)] at h1
      refine Integrable.mono' (integrable_const C) h1 ?_
      filter_upwards [eL_ae_nonneg L] with t ht using hC _ (epoch_mem hr hr' hz (by linarith))
    rw [hκ']
    constructor
    · have := integral_mono_ae (integrable_const m) hi' (by filter_upwards [hbt'] with t h using h.1)
      simpa using this
    · have := integral_mono_ae hi' (integrable_const M) (by filter_upwards [hbt'] with t h using h.2)
      simpa using this
  have h6 : β ≤ Real.exp (-(L * T)) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hT1 hL.le
    linarith
  rw [hsplit]
  constructor <;> nlinarith [h5.1, h5.2]

lemma Kop_iter_cont (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) (j : ℕ) :
    ContinuousOn ((Kop ρ r L)^[j] f) (markedSpace ρ) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact Kop_continuousOn hr hr' hL ih

lemma Kop_iter_osc (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ f : Marked → ℝ, ContinuousOn f (markedSpace ρ) → ∀ m M,
      (∀ z ∈ markedSpace ρ, m ≤ f z ∧ f z ≤ M) → ∀ j : ℕ, ∃ m' M', M' - m' = θ ^ j * (M - m) ∧
        ∀ z ∈ markedSpace ρ, m' ≤ (Kop ρ r L)^[j] f z ∧ (Kop ρ r L)^[j] f z ≤ M' := by
  obtain ⟨β, h0, h1, h⟩ := Kop_osc hr hr' hρ hL
  refine ⟨1 - β, by linarith, by linarith, fun f hf m M hb j => ?_⟩
  induction j with
  | zero => exact ⟨m, M, by simp, hb⟩
  | succ j ih =>
    obtain ⟨m', M', hd, hb'⟩ := ih
    obtain ⟨κ, hκ⟩ := h _ (Kop_iter_cont hr hr' hL hf j)
    refine ⟨m' * (1 - β) + β * κ, M' * (1 - β) + β * κ, ?_, fun z hz => ?_⟩
    · rw [pow_succ]; linear_combination (1 - β) * hd
    · rw [Function.iterate_succ_apply']; exact hκ m' M' hb' z hz

lemma cont_bounds {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ markedSpace ρ, |f z| ≤ C := by
  obtain ⟨C, hC⟩ := (space_compact ρ).exists_bound_of_continuousOn hf
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩

/-- iterating the kernel makes any test function constant -/
lemma Kop_iter_small (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∃ m' M', M' - m' ≤ ε ∧
      ∀ z ∈ markedSpace ρ, m' ≤ (Kop ρ r L)^[j] f z ∧ (Kop ρ r L)^[j] f z ≤ M' := by
  obtain ⟨θ, h0, h1, h⟩ := Kop_iter_osc hr hr' hρ hL
  obtain ⟨C, hC0, hC⟩ := cont_bounds hf
  have ht : Tendsto (fun j : ℕ => θ ^ j * (C - -C)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (C - -C)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (ht.eventually_le_const hε)
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨m', M', hd, hb⟩ := h f hf (-C) C (fun z hz => abs_le.1 (hC z hz)) j
  exact ⟨m', M', hd ▸ hJ j hj, hb⟩

lemma equil_iter (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) {ν : Measure Marked}
    (h : Equilibrium ρ r L ν) {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) (j : ℕ) :
    ∫ z, f z ∂ν = ∫ z, (Kop ρ r L)^[j] f z ∂ν := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [ih, Function.iterate_succ_apply', equil_int hr hr' hL h (Kop_iter_cont hr hr' hL hf j)]

lemma equil_unique (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    {ν ν' : Measure Marked} (h : Equilibrium ρ r L ν) (h' : Equilibrium ρ r L ν') : ν = ν' := by
  have a1 := h.1
  have a2 := h'.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf : ContinuousOn f (markedSpace ρ) := f.continuous.continuousOn
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨J, hJ⟩ := Kop_iter_small hr hr' hρ hL hf hε
  obtain ⟨m, M, hd, hb⟩ := hJ J le_rfl
  have hc := Kop_iter_cont hr hr' hL hf J
  have b1 := int_between (equil_ae h) hc hb
  have b2 := int_between (equil_ae h') hc hb
  rw [equil_iter hr hr' hL h hf J, equil_iter hr hr' hL h' hf J, Real.dist_eq, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- laws after `j` epochs from the empty profile -/
def nuj (ρ r L : ℝ) (j : ℕ) : Measure Marked :=
  (nuK ρ r L)^[j] (Measure.dirac (0, fun _ => 0))

lemma nuj_spec (hr : 0 < r) (hr' : r < 1) (hρ : 0 ≤ ρ) (hL : 0 < L) (j : ℕ) :
    IsProbabilityMeasure (nuj ρ r L j) ∧ ∀ᵐ z ∂(nuj ρ r L j), z ∈ markedSpace ρ := by
  induction j with
  | zero =>
    refine ⟨by unfold nuj; simp only [Function.iterate_zero, id_eq]; infer_instance, ?_⟩
    unfold nuj
    simp only [Function.iterate_zero, id_eq]
    exact (ae_dirac_iff (space_meas ρ)).2 (zero_mem hρ)
  | succ j ih =>
    have := ih.1
    unfold nuj at *
    rw [Function.iterate_succ_apply']
    exact ⟨nuK_prob hr hr' hL ih.2, nuK_ae hr hr' hL ih.2⟩

lemma nuj_int (hr : 0 < r) (hr' : r < 1) (hρ : 0 ≤ ρ) (hL : 0 < L) (j : ℕ) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) :
    ∫ z, f z ∂(nuj ρ r L (j + 1)) = ∫ z, Kop ρ r L f z ∂(nuj ρ r L j) := by
  obtain ⟨h1, h2⟩ := nuj_spec hr hr' hρ hL j
  rw [← nuK_integral hr hr' hL h2 hf]
  unfold nuj
  rw [Function.iterate_succ_apply']

lemma nuj_iter (hr : 0 < r) (hr' : r < 1) (hρ : 0 ≤ ρ) (hL : 0 < L) (i j : ℕ) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) :
    ∫ z, f z ∂(nuj ρ r L (i + j)) = ∫ z, (Kop ρ r L)^[j] f z ∂(nuj ρ r L i) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, nuj_int hr hr' hρ hL _ hf, ih (Kop_continuousOn hr hr' hL hf),
      Function.iterate_succ_apply]

lemma equil_exists (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L) :
    ∃ ν, Equilibrium ρ r L ν := by
  have hc : 0 < r / (1 - r) := div_pos hr (by linarith)
  have hρ0 : 0 ≤ ρ := by linarith
  have hs := nuj_spec (L := L) hr hr' hρ0 hL
  let P : ℕ → ProbabilityMeasure Marked := fun j => ⟨nuj ρ r L j, (hs j).1⟩
  have hK := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (E := Marked) (u := fun _ => 0) (K := fun _ => markedSpace ρ) tendsto_const_nhds
    (fun _ => space_compact ρ) (Or.inl inferInstance)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hmem : ∀ j, P j ∈ {μ : ProbabilityMeasure Marked | ∀ _ : ℕ, μ (markedSpace ρ)ᶜ ≤ 0} := by
    intro j _
    have h1 : nuj ρ r L j (markedSpace ρ)ᶜ = 0 := (hs j).2
    have : (P j) (markedSpace ρ)ᶜ = 0 := by
      rw [ProbabilityMeasure.null_iff_toMeasure_null]; exact h1
    exact this.le
  obtain ⟨ν, hν, hlim⟩ := isCompact_iff_ultrafilter_le_nhds.1 hK (U.map P)
    (by rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        exact Eventually.of_forall hmem)
  have hlim' : Tendsto P U (𝓝 ν) := hlim
  have hνS : ∀ᵐ z ∂(ν : Measure Marked), z ∈ markedSpace ρ := by
    have h1 : ν (markedSpace ρ)ᶜ = 0 := le_antisymm (hν 0) zero_le
    exact (ProbabilityMeasure.null_iff_toMeasure_null ν _).1 h1
  have hνP : IsProbabilityMeasure (ν : Measure Marked) := ν.2
  have key : ∀ f : BoundedContinuousFunction Marked ℝ,
      ∫ z, f z ∂(ν : Measure Marked) = ∫ z, Kop ρ r L f z ∂(ν : Measure Marked) := by
    intro f
    have hf : ContinuousOn f (markedSpace ρ) := f.continuous.continuousOn
    have hKf := Kop_continuousOn hr hr' hL hf
    obtain ⟨C, hC0, hC⟩ := cont_bounds hKf
    obtain ⟨g, hg1, hg2⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
      (⟨(markedSpace ρ).restrict (Kop ρ r L f), hKf.restrict⟩ : C(markedSpace ρ, ℝ))
      (t := Set.Icc (-C) C) (fun x => abs_le.1 (hC x.1 x.2)) ⟨0, by constructor <;> linarith⟩
      (space_closed ρ)
    let G : BoundedContinuousFunction Marked ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g
      g.continuous C (fun x => abs_le.2 (hg1 x))
    have hG : ∀ z ∈ markedSpace ρ, G z = Kop ρ r L f z := by
      intro z hz
      exact congrFun (congrArg DFunLike.coe hg2) ⟨z, hz⟩
    have hGi : ∀ μ : Measure Marked, (∀ᵐ z ∂μ, z ∈ markedSpace ρ) →
        ∫ z, G z ∂μ = ∫ z, Kop ρ r L f z ∂μ := by
      intro μ hμ
      exact integral_congr_ae (by filter_upwards [hμ] with z hz using hG z hz)
    rw [← hGi _ hνS]
    have t1 : Tendsto (fun j => ∫ z, f z ∂(nuj ρ r L j)) U (𝓝 (∫ z, f z ∂(ν : Measure Marked))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim' f
    have t2 : Tendsto (fun j => ∫ z, G z ∂(nuj ρ r L j)) U (𝓝 (∫ z, G z ∂(ν : Measure Marked))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim' G
    have t3 : Tendsto (fun j => ∫ z, f z ∂(nuj ρ r L j) - ∫ z, G z ∂(nuj ρ r L j)) atTop
        (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := Kop_iter_small hr hr' hρ hL hf (half_pos hε)
      refine ⟨J, fun j hj => ?_⟩
      obtain ⟨m, M, hd, hb⟩ := hJ j hj
      have hc := Kop_iter_cont hr hr' hL hf j
      have e1 : ∫ z, f z ∂(nuj ρ r L j) = ∫ z, (Kop ρ r L)^[j] f z ∂(nuj ρ r L 0) := by
        have := nuj_iter hr hr' hρ0 hL 0 j hf
        rwa [zero_add] at this
      have e2 : ∫ z, G z ∂(nuj ρ r L j) = ∫ z, (Kop ρ r L)^[j] f z ∂(nuj ρ r L 1) := by
        rw [hGi _ (hs j).2, ← nuj_int hr hr' hρ0 hL j hf, add_comm,
          nuj_iter hr hr' hρ0 hL 1 j hf]
      have := (hs 0).1
      have := (hs 1).1
      have b1 := int_between (hs 0).2 hc hb
      have b2 := int_between (hs 1).2 hc hb
      rw [e1, e2, Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    have := tendsto_nhds_unique (t1.sub t2) (t3.mono_left hU)
    linarith
  have hfix : nuK ρ r L (ν : Measure Marked) = ν := by
    have h3 := nuK_prob hr hr' hL hνS
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [nuK_integral hr hr' hL hνS f.continuous.continuousOn, key f]
  refine ⟨ν, hνP, (mem_ae_iff_prob_eq_one (space_meas ρ)).1 hνS, fun f hf => ?_⟩
  have h1 := nuK_integral hr hr' hL hνS hf.continuousOn
  rw [hfix] at h1
  rw [h1]
  simp only [Kop_eq hL]

/-- The exponential reset-interval equation determines a unique probability law. -/
theorem equilibrium_exists_unique (ρ r L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) (hL : 0 < L) :
    ∃! ν : Measure Marked, Equilibrium ρ r L ν := by
  obtain ⟨ν, hν⟩ := equil_exists hr hr' hρ hL
  exact ⟨ν, hν, fun ν' h' => equil_unique hr hr' hρ hL h' hν⟩

end Kernel

/-! ### Part E: counting the positive masses -/

section Counts
variable {ρ r L : ℝ} {z : Marked} {ν : Measure Marked}

lemma drain_ge (hr' : r < 1) (hr : 0 < r) (hz : z ∈ markedSpace ρ) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ (1 + ρ) * drain ρ r z t := by
  obtain ⟨h0, _, h2⟩ := drain_spec hr hr' hz ht
  have := SF_upper hr' (Fz_fl hz) le_rfl h0
  rw [SF_zero, h2] at this
  linarith

lemma drain_big (hr : 0 < r) (hr' : r < 1) (hz : z ∈ markedSpace ρ) {t : ℝ}
    (ht : (1 + ρ) * ρ ≤ t) : ρ ≤ drain ρ r z t := by
  have h0 := rho_nonneg hz
  have := drain_ge hr' hr hz (ht.trans' (by positivity))
  by_contra hc
  push Not at hc
  nlinarith

lemma crit_step (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hz : z ∈ markedSpace ρ)
    {t : ℝ} (ht : 0 ≤ t) (h : z ∈ markedSpace (ρ - r / (1 - r)) ∨ (1 + ρ) * ρ ≤ t) :
    epoch ρ r z t ∈ markedSpace (ρ - r / (1 - r)) := by
  obtain ⟨h0, _, _⟩ := drain_spec hr hr' hz ht
  refine epoch_mem_of hr hr' hz ht (AF_add_le_q hr' (Fz_fl hz) h0 ?_)
  rcases h with h | h
  · exact (Fz_fl h).le _
  · rw [(Fz_fl hz).zero _ (drain_big hr hr' hz h)]; linarith

lemma active_pos (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hz : z ∈ markedSpace ρ)
    (hzq : z ∈ markedSpace (ρ - r / (1 - r))) {t : ℝ} (ht : 0 < t) : 0 < (epoch ρ r z t).1 := by
  have hρ0 := rho_nonneg hz
  have hb : 0 < 1 - r := by linarith
  have hd : 0 < drain ρ r z t := by
    have := drain_ge hr' hr hz ht.le
    by_contra hc
    push Not at hc
    nlinarith
  rw [epoch_fst hr hr' hz ht.le, AF_eq]
  have hF : ∀ v, 0 < v → Fz z v < ρ - r / (1 - r) := by
    intro v hv
    rw [Fz_eq hv.le]
    unfold oldMass
    rcases (ranks_nonneg hz 0).eq_or_lt with h0 | h0
    · have : (fun k => max (ranks z k - v) 0) = fun _ => (0 : ℝ) := by
        funext k
        have := ranks_antitone hz (Nat.zero_le k)
        exact max_eq_right (by linarith)
      rw [this, tsum_zero]; linarith
    · refine lt_of_lt_of_le (Summable.tsum_lt_tsum (i := 0) (old_term_le hz hv.le)
        (max_lt (by linarith) h0) (old_summable hz hv.le) (ranks_summable hz)) ?_
      exact (ranks_summable hz).tsum_le_of_sum_range_le (ranks_sum_le hzq)
  have hc := gF_cont (r := r) (Fz_fl hz)
  have : 0 < ∫ v in (0 : ℝ)..drain ρ r z t, Real.exp ((1 - r) * v) * gF ρ r (Fz z) v := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · apply Continuous.intervalIntegrable; fun_prop
    · intro v hv
      exact mul_pos (Real.exp_pos _) (lt_max_of_lt_left (by linarith [hF v hv.1]))
    · exact hd
  positivity

lemma equil_meas (hr : 0 < r) (hr' : r < 1) (hL : 0 < L) (h : Equilibrium ρ r L ν)
    {E : Set Marked} (hE : MeasurableSet E) :
    ν E = (ν.prod (eL L)) ((fun p : Marked × ℝ => epoch ρ r p.1 p.2) ⁻¹' E) := by
  have h1 := h.1
  conv_lhs => rw [← equil_fix hr hr' hL h]
  exact Measure.map_apply_of_aemeasurable (epoch_aem hr hr' hL (equil_ae h)) hE

lemma crit_ae (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (h : Equilibrium ρ r L ν) : ∀ᵐ z ∂ν, z ∈ markedSpace (ρ - r / (1 - r)) := by
  have h1 := h.1
  have := eL_prob hL
  have hρ0 : 0 < ρ := lt_trans (div_pos hr (by linarith)) hρ
  set C := markedSpace (ρ - r / (1 - r)) with hC
  have hle : ν Cᶜ ≤ ν Cᶜ * eL L (Set.Iio ((1 + ρ) * ρ)) := by
    conv_lhs => rw [equil_meas hr hr' hL h (space_meas _).compl]
    rw [← Measure.prod_prod]
    apply measure_mono_ae
    filter_upwards [prod_ae hL (equil_ae h)] with p hp hpC
    have hpC' : epoch ρ r p.1 p.2 ∉ C := hpC
    refine ⟨fun hc => hpC' (crit_step hr hr' hρ hp.1 hp.2.le (Or.inl hc)), ?_⟩
    by_contra hc
    exact hpC' (crit_step hr hr' hρ hp.1 hp.2.le (Or.inr (not_lt.1 hc)))
  have hlt := eL_Iio_lt hL (by positivity : 0 ≤ (1 + ρ) * ρ)
  have h0 : ν Cᶜ = 0 := by
    by_contra hne
    have := ENNReal.mul_lt_mul_right hne (measure_ne_top ν Cᶜ) hlt
    rw [mul_one] at this
    exact absurd hle (not_le.2 this)
  exact h0

lemma ranks_meas (k : ℕ) : Measurable fun z : Marked => ranks z k := (ranks_continuous k).measurable

lemma pos_of_prod (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (h : Equilibrium ρ r L ν) {E D : Set Marked} {T : Set ℝ} (hE : MeasurableSet E)
    (hD : 0 < ν D) (hT : 0 < eL L T)
    (hstep : ∀ z ∈ D, ∀ t ∈ T, z ∈ markedSpace ρ → z ∈ markedSpace (ρ - r / (1 - r)) → 0 < t →
      epoch ρ r z t ∈ E) : 0 < ν E := by
  have h1 := h.1
  have := eL_prob hL
  rw [equil_meas hr hr' hL h hE]
  refine lt_of_lt_of_le (ENNReal.mul_pos hD.ne' hT.ne') ?_
  rw [← Measure.prod_prod]
  apply measure_mono_ae
  filter_upwards [prod_ae hL (equil_ae h),
    Measure.quasiMeasurePreserving_fst.ae (crit_ae hr hr' hρ hL h)] with p hp hp2 hpD
  exact hstep p.1 hpD.1 p.2 hpD.2 hp.1 hp2 hp.2

lemma count_pos (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (h : Equilibrium ρ r L ν) (k : ℕ) : 0 < ν {z | 0 < ranks z k ∧ ranks z (k + 1) = 0} := by
  have h1 := h.1
  have hρ0 : 0 < ρ := lt_trans (div_pos hr (by linarith)) hρ
  have hmeas : ∀ k, MeasurableSet {z : Marked | 0 < ranks z k ∧ ranks z (k + 1) = 0} := fun k =>
    (measurableSet_lt measurable_const (ranks_meas k)).inter
      (measurableSet_eq_fun (ranks_meas (k + 1)) measurable_const)
  induction k with
  | zero =>
    refine pos_of_prod hr hr' hρ hL h (hmeas 0) (D := Set.univ) (T := Set.Ici ((1 + ρ) * ρ))
      (by simp) (eL_Ici_pos hL (by positivity)) ?_
    intro z _ t ht hz hzq ht0
    have ha := active_pos hr hr' hρ hz hzq ht0
    have hy : ∀ k, (epoch ρ r z t).2 k = 0 := fun k => by
      rw [epoch_snd]
      exact max_eq_right (by linarith [ranks_le hz k, drain_big hr hr' hz ht])
    constructor
    · exact lt_max_of_lt_left ha
    · simp [ranks, hy, ha.le]
  | succ k ih =>
    have hex : ∃ m : ℕ, 0 < ν ({z | 0 < ranks z k ∧ ranks z (k + 1) = 0} ∩
        {z | 1 / ((m : ℝ) + 1) < ranks z k}) := by
      by_contra hall
      push Not at hall
      have h0 : ν (⋃ m : ℕ, ({z : Marked | 0 < ranks z k ∧ ranks z (k + 1) = 0} ∩
          {z | 1 / ((m : ℝ) + 1) < ranks z k})) = 0 :=
        measure_iUnion_null fun m => le_antisymm (hall m) zero_le
      refine ih.ne' (measure_mono_null ?_ h0)
      intro z hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hz.1
      exact Set.mem_iUnion.2 ⟨m, hz, hm⟩
    obtain ⟨m, hm⟩ := hex
    refine pos_of_prod hr hr' hρ hL h (hmeas (k + 1)) (T := Set.Ioo 0 (1 / ((m : ℝ) + 1))) hm
      (eL_Ioo_pos hL (by positivity)) ?_
    rintro z ⟨⟨_, hz1⟩, hz2⟩ t ht hz hzq ht0
    have hz2' : 1 / ((m : ℝ) + 1) < ranks z k := hz2
    have ha := active_pos hr hr' hρ hz hzq ht0
    obtain ⟨d0, d1, _⟩ := drain_spec hr hr' hz ht0.le
    have y1 : 0 < (epoch ρ r z t).2 k := by
      rw [epoch_snd]; exact lt_max_of_lt_left (by linarith [ht.2])
    have y2 : (epoch ρ r z t).2 (k + 1) = 0 := by
      rw [epoch_snd]; exact max_eq_right (by linarith)
    have y3 : (epoch ρ r z t).2 (k + 2) = 0 := by
      rw [epoch_snd]
      have := ranks_antitone hz (Nat.le_succ (k + 1))
      exact max_eq_right (by simp only [Nat.succ_eq_add_one] at this; linarith)
    constructor
    · exact lt_max_of_lt_right (lt_min ha y1)
    · show max ((epoch ρ r z t).2 (k + 2)) (min (epoch ρ r z t).1 ((epoch ρ r z t).2 (k + 1))) = 0
      rw [y3, y2, min_eq_right ha.le, max_self]

end Counts

/-! ### Part G: one trial of the particle system with a fixed bottleneck -/

section OneStep
variable {n : ℕ} {r : ℝ} {B : Fin n} {η : Fin n → ℕ}

def uu (r : ℝ) (B i : Fin n) : ℝ := if i = B then r else 1
def act (r : ℝ) (B : Fin n) (η : Fin n → ℕ) (i : Fin n) : ℝ := if η i = 0 then 0 else uu r B i
def pp (r : ℝ) (B : Fin n) (η : Fin n → ℕ) : ℝ := (∑ i, act r B η i) / n

/-- average over one trial -/
def Av (r : ℝ) (B : Fin n) (φ : (Fin n → ℕ) → ℝ) (η : Fin n → ℕ) : ℝ :=
  φ η + (∑ i, ∑ j, uu r B i * (φ (transfer η i j) - φ η)) / (n : ℝ) ^ 2

/-- average of a jump functional over the accepted attempts -/
def J (r : ℝ) (B : Fin n) (η : Fin n → ℕ) (g : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, act r B η i * g i j) / (n : ℝ) ^ 2

lemma npos (B : Fin n) : (0 : ℝ) < n := by exact_mod_cast Fin.pos B
lemma none_le (B : Fin n) : (1 : ℝ) ≤ n := by exact_mod_cast Fin.pos B

lemma uu_mem (hr : 0 < r) (hr' : r < 1) (i : Fin n) : 0 ≤ uu r B i ∧ uu r B i ≤ 1 := by
  unfold uu; split_ifs <;> constructor <;> linarith

lemma act_mem (hr : 0 < r) (hr' : r < 1) (i : Fin n) : 0 ≤ act r B η i ∧ act r B η i ≤ 1 := by
  unfold act; split_ifs
  · constructor <;> linarith
  · exact uu_mem hr hr' i

lemma pp_mem (hr : 0 < r) (hr' : r < 1) : 0 ≤ pp r B η ∧ pp r B η ≤ 1 := by
  have hn := npos B
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (act_mem hr hr' i).1) hn.le
  · unfold pp
    rw [div_le_one hn]
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (act_mem hr hr' i).2
      _ = n := by simp

lemma Av_eq (φ : (Fin n → ℕ) → ℝ) :
    Av r B φ η = φ η + J r B η (fun i j => φ (transfer η i j) - φ η) := by
  unfold Av J
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : η i = 0
  · simp [transfer_zero hi]
  · simp [act, hi]

lemma J_congr {g g' : Fin n → Fin n → ℝ} (h : ∀ i j, η i ≠ 0 → g i j = g' i j) :
    J r B η g = J r B η g' := by
  unfold J
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : η i = 0
  · simp [act, hi]
  · rw [h i j hi]

lemma J_mono (hr : 0 < r) (hr' : r < 1) {g g' : Fin n → Fin n → ℝ}
    (h : ∀ i j, η i ≠ 0 → g i j ≤ g' i j) : J r B η g ≤ J r B η g' := by
  unfold J
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    (by positivity)
  by_cases hi : η i = 0
  · simp [act, hi]
  · exact mul_le_mul_of_nonneg_left (h i j hi) (act_mem hr hr' i).1

lemma J_lin (a b : ℝ) (g g' : Fin n → Fin n → ℝ) :
    J r B η (fun i j => a * g i j + b * g' i j) = a * J r B η g + b * J r B η g' := by
  unfold J
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma J_smul (a : ℝ) (g : Fin n → Fin n → ℝ) :
    J r B η (fun i j => a * g i j) = a * J r B η g := by
  have := J_lin (r := r) (B := B) (η := η) a 0 g g
  simpa using this

lemma J_add (g g' : Fin n → Fin n → ℝ) :
    J r B η (fun i j => g i j + g' i j) = J r B η g + J r B η g' := by
  have := J_lin (r := r) (B := B) (η := η) 1 1 g g'
  simpa using this

lemma J_src (f : Fin n → ℝ) : J r B η (fun i _ => f i) = (∑ i, act r B η i * f i) / n := by
  have hn := (npos B).ne'
  unfold J
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp

lemma J_tgt (f : Fin n → ℝ) : J r B η (fun _ j => f j) = pp r B η * (∑ j, f j) / n := by
  have hn := (npos B).ne'
  unfold J pp
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  field_simp

lemma J_const (c : ℝ) : J r B η (fun _ _ => c) = pp r B η * c := by
  have hn := (npos B).ne'
  rw [J_src, ← Finset.sum_mul]
  unfold pp; ring

lemma J_diag : J r B η (fun i j => if i = j then (1 : ℝ) else 0) = pp r B η / n := by
  have hn := (npos B).ne'
  unfold J pp
  simp
  field_simp

/-- increment of the count at `k` -/
def zt (k i j : Fin n) : ℝ := (if k = j then 1 else 0) - (if k = i then 1 else 0)

lemma transfer_zt {i : Fin n} (hi : η i ≠ 0) (j k : Fin n) :
    (transfer η i j k : ℝ) = η k + zt k i j := by
  rw [transfer_cast hi]; unfold zt; ring

lemma J_zt (k : Fin n) : J r B η (zt k) = (pp r B η - act r B η k) / n := by
  have h := J_lin (r := r) (B := B) (η := η) 1 (-1) (fun _ j => if k = j then (1 : ℝ) else 0)
    (fun i _ => if k = i then (1 : ℝ) else 0)
  rw [J_src, J_tgt] at h
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero] at h
  have h2 : zt k = fun i j => 1 * (if k = j then (1 : ℝ) else 0) +
      -1 * (if k = i then (1 : ℝ) else 0) := by
    funext i j; unfold zt; ring
  rw [h2]
  simp only [mul_ite, mul_one, mul_zero]
  rw [h]; ring

lemma J_zt_sq (hr : 0 < r) (hr' : r < 1) (k : Fin n) :
    0 ≤ J r B η (fun i j => zt k i j ^ 2) ∧ J r B η (fun i j => zt k i j ^ 2) ≤ 2 / n := by
  have hn := npos B
  constructor
  · have := J_mono (B := B) (η := η) hr hr' (g := fun _ _ => 0) (g' := fun i j => zt k i j ^ 2)
      (fun i j _ => sq_nonneg _)
    rwa [J_const, mul_zero] at this
  · have h1 := J_mono (B := B) (η := η) hr hr' (g := fun i j => zt k i j ^ 2)
      (g' := fun i j => (if k = j then (1 : ℝ) else 0) + (if k = i then (1 : ℝ) else 0))
      (fun i j _ => by unfold zt; split_ifs <;> norm_num)
    rw [J_add, J_src, J_tgt] at h1
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_ite, mul_one, mul_zero] at h1
    refine h1.trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by linarith [(pp_mem (B := B) (η := η) hr hr').2, (act_mem (B := B) (η := η) hr hr' k).2])
      hn.le

/-- half the scaled quadratic observable -/
def QQ (η : Fin n → ℕ) : ℝ := (∑ k, ((η k : ℝ) / n) ^ 2) / 2

lemma QQ_transfer {i : Fin n} (hi : η i ≠ 0) (j : Fin n) :
    QQ (transfer η i j) = QQ η + (((η j : ℝ) / n - (η i : ℝ) / n) / n +
      (1 - if i = j then (1 : ℝ) else 0) / (n : ℝ) ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := (npos i).ne'
  have h1 : ∀ k, ((transfer η i j k : ℝ) / n) ^ 2 = ((η k : ℝ) / n) ^ 2 +
      ((if k = i then (1 - 2 * (η k : ℝ)) / (n : ℝ) ^ 2 else 0) +
        (if k = j then (1 + 2 * (η k : ℝ)) / (n : ℝ) ^ 2 else 0) -
        (if k = i then (if k = j then 2 / (n : ℝ) ^ 2 else 0) else 0)) := by
    intro k
    rw [transfer_cast hi]
    split_ifs <;> field_simp <;> ring
  unfold QQ
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  split_ifs <;> field_simp <;> ring

/-- jumps of the combinations `a Y_B + a' Y_B²/2 + c Q` -/
def XX (B : Fin n) (η : Fin n → ℕ) (a a' c : ℝ) (i j : Fin n) : ℝ :=
  a * (zt B i j / n) + a' * ((η B : ℝ) / n * (zt B i j / n) + (zt B i j) ^ 2 / (2 * (n : ℝ) ^ 2)) +
    c * (((η j : ℝ) / n - (η i : ℝ) / n) / n + (1 - if i = j then (1 : ℝ) else 0) / (n : ℝ) ^ 2)

def comb (B : Fin n) (a a' c : ℝ) (η : Fin n → ℕ) : ℝ :=
  a * ((η B : ℝ) / n) + a' * (((η B : ℝ) / n) ^ 2 / 2) + c * QQ η

lemma comb_transfer (a a' c : ℝ) {i : Fin n} (hi : η i ≠ 0) (j : Fin n) :
    comb B a a' c (transfer η i j) = comb B a a' c η + XX B η a a' c i j := by
  have hn : (n : ℝ) ≠ 0 := (npos i).ne'
  unfold comb XX
  rw [QQ_transfer hi, transfer_zt hi]
  field_simp; ring

lemma act_sum_mul : ∑ i, act r B η i * ((η i : ℝ) / n) =
    (∑ i, (η i : ℝ) / n) - (1 - r) * ((η B : ℝ) / n) := by
  have : ∀ i, act r B η i * ((η i : ℝ) / n) =
      (η i : ℝ) / n - if i = B then (1 - r) * ((η i : ℝ) / n) else 0 := by
    intro i
    unfold act uu
    split_ifs with h1 h2 <;> first | (simp [h1]) | ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma J_XX (hr : 0 < r) (hr' : r < 1) {ρ : ℝ} (hm : ∑ i, (η i : ℝ) / n ≤ ρ)
    (hm' : ρ - 1 / n ≤ ∑ i, (η i : ℝ) / n) {a a' c : ℝ} (ha' : |a'| ≤ 1) (hc : |c| ≤ 1) :
    |J r B η (XX B η a a' c) - ((a + a' * ((η B : ℝ) / n)) * (pp r B η - act r B η B) +
      c * ((pp r B η - 1) * ρ + pp r B η + (1 - r) * ((η B : ℝ) / n))) / (n : ℝ) ^ 2|
      ≤ 2 / (n : ℝ) ^ 3 := by
  have hn := npos B
  have hn1 := none_le B
  obtain ⟨hp0, hp1⟩ := pp_mem (B := B) (η := η) hr hr'
  obtain ⟨hz0, hz1⟩ := J_zt_sq (B := B) (η := η) hr hr' B
  set p := pp r B η with hp
  set m := ∑ i, (η i : ℝ) / n with hmdef
  set z2 := J r B η (fun i j => zt B i j ^ 2) with hz2
  have e1 : XX B η a a' c = fun i j => ((a + a' * ((η B : ℝ) / n)) / n) * zt B i j +
      ((a' / (2 * (n : ℝ) ^ 2)) * zt B i j ^ 2 + ((c / n) * ((η j : ℝ) / n) +
      ((-(c / n)) * ((η i : ℝ) / n) + (c / (n : ℝ) ^ 2 +
        (-(c / (n : ℝ) ^ 2)) * (if i = j then (1 : ℝ) else 0))))) := by
    funext i j; unfold XX; field_simp; ring
  have e2 : J r B η (XX B η a a' c) = ((a + a' * ((η B : ℝ) / n)) / n) * ((p - act r B η B) / n) +
      ((a' / (2 * (n : ℝ) ^ 2)) * z2 + ((c / n) * (p * m / n) +
      ((-(c / n)) * ((m - (1 - r) * ((η B : ℝ) / n)) / n) + (p * (c / (n : ℝ) ^ 2) +
        (-(c / (n : ℝ) ^ 2)) * (p / n))))) := by
    rw [e1, J_add, J_add, J_add, J_add, J_add, J_smul, J_smul, J_smul, J_smul, J_smul, J_const,
      J_diag, J_tgt, J_src (fun i => (η i : ℝ) / n), act_sum_mul, J_zt]
  have e3 : J r B η (XX B η a a' c) - ((a + a' * ((η B : ℝ) / n)) * (p - act r B η B) +
      c * ((p - 1) * ρ + p + (1 - r) * ((η B : ℝ) / n))) / (n : ℝ) ^ 2 =
      a' * (z2 / 2) / (n : ℝ) ^ 2 + c * ((1 - p) * (ρ - m) - p / n) / (n : ℝ) ^ 2 := by
    rw [e2]; field_simp; ring
  rw [e3]
  have b1 : |a' * (z2 / 2)| ≤ 1 / n := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ z2 / 2)]
    have : z2 / 2 ≤ 1 / n := by
      calc z2 / 2 ≤ 2 / n / 2 := by linarith
        _ = 1 / n := by ring
    calc _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul ha' this (by positivity) zero_le_one
      _ = _ := one_mul _
  have hpn : 0 ≤ p / n ∧ p / n ≤ 1 / n :=
    ⟨by positivity, div_le_div_of_nonneg_right hp1 hn.le⟩
  have b2 : |c * ((1 - p) * (ρ - m) - p / n)| ≤ 1 / n := by
    rw [abs_mul]
    have h1 : 0 ≤ (1 - p) * (ρ - m) := mul_nonneg (by linarith) (by linarith)
    have h2 : (1 - p) * (ρ - m) ≤ 1 * (1 / n) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) zero_le_one
    have : |(1 - p) * (ρ - m) - p / n| ≤ 1 / n := abs_le.2 ⟨by linarith, by linarith⟩
    calc _ ≤ 1 * (1 / (n : ℝ)) := mul_le_mul hc this (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [← add_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  calc _ ≤ (1 / (n : ℝ) + 1 / n) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add b1 b2)) (by positivity)
    _ = _ := by field_simp; ring

def C0 (ρ : ℝ) : ℝ := 8 * (1 + ρ) ^ 2 + 8 * ρ ^ 2 + 12

lemma four_sq (x1 x2 x3 x4 : ℝ) :
    (x1 + x2 + x3 + x4) ^ 2 ≤ 4 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := by
  nlinarith [sq_nonneg (x1 - x2), sq_nonneg (x1 - x3), sq_nonneg (x1 - x4),
    sq_nonneg (x2 - x3), sq_nonneg (x2 - x4), sq_nonneg (x3 - x4)]

lemma xx_real {N ρ w z a' c e yj yi : ℝ} (hN : 1 ≤ N) (hw : w ^ 2 ≤ (1 + ρ) ^ 2)
    (hz : z ^ 2 ≤ 1) (ha : a' ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hj : 0 ≤ yj) (hj' : yj ≤ ρ) (hi : 0 ≤ yi) (hi' : yi ≤ ρ) :
    (w * z / N + a' * z ^ 2 / 2 / N ^ 2 + c * (yj - yi) / N + c * e / N ^ 2) ^ 2 ≤
      ((4 * (1 + ρ) ^ 2 + 4) / N ^ 2) * z ^ 2 +
        ((4 * ρ / N ^ 2) * yj + ((4 * ρ / N ^ 2) * yi + 4 / N ^ 4)) := by
  have hN0 : 0 < N := by linarith
  have hz' := sq_nonneg z
  refine (four_sq _ _ _ _).trans ?_
  have t1 : (w * z / N) ^ 2 ≤ (1 + ρ) ^ 2 * z ^ 2 / N ^ 2 := by
    rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hz') (by positivity)
  have t2 : (a' * z ^ 2 / 2 / N ^ 2) ^ 2 ≤ z ^ 2 / N ^ 2 := by
    rw [div_pow]
    have h3 : (a' * z ^ 2 / 2) ^ 2 ≤ z ^ 2 := by
      have h0 : (a' * z ^ 2 / 2) ^ 2 = a' ^ 2 * (z ^ 2 * z ^ 2) / 4 := by ring
      rw [h0]
      have h1 : z ^ 2 * z ^ 2 ≤ 1 * z ^ 2 := mul_le_mul_of_nonneg_right hz hz'
      have h2 : a' ^ 2 * (z ^ 2 * z ^ 2) ≤ 1 * (z ^ 2 * z ^ 2) :=
        mul_le_mul_of_nonneg_right ha (by positivity)
      linarith
    refine div_le_div₀ hz' h3 (by positivity) ?_
    have : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
    exact le_self_pow₀ this (by norm_num)
  have t3 : (c * (yj - yi) / N) ^ 2 ≤ (ρ * yj + ρ * yi) / N ^ 2 := by
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : (yj - yi) ^ 2 ≤ ρ * yj + ρ * yi := by nlinarith [mul_nonneg hj hi]
    calc (c * (yj - yi)) ^ 2 = c ^ 2 * (yj - yi) ^ 2 := by ring
      _ ≤ 1 * (yj - yi) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ ≤ _ := by linarith
  have t4 : (c * e / N ^ 2) ^ 2 ≤ 1 / N ^ 4 := by
    have h0 : (c * e / N ^ 2) ^ 2 = (c ^ 2 * e ^ 2) / N ^ 4 := by
      rw [div_pow, mul_pow]; congr 1; ring
    rw [h0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : e ^ 2 ≤ 1 := pow_le_one₀ he0 he1
    calc c ^ 2 * e ^ 2 ≤ 1 * 1 := mul_le_mul hc h1 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul _
  calc _ ≤ 4 * ((1 + ρ) ^ 2 * z ^ 2 / N ^ 2 + z ^ 2 / N ^ 2 +
        (ρ * yj + ρ * yi) / N ^ 2 + 1 / N ^ 4) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact add_le_add (add_le_add (add_le_add t1 t2) t3) t4
    _ = _ := by ring

lemma Y_le {ρ : ℝ} (hm : ∑ i, (η i : ℝ) / n ≤ ρ) (i : Fin n) : (η i : ℝ) / n ≤ ρ :=
  (Finset.single_le_sum (f := fun i => (η i : ℝ) / n) (fun j _ => by positivity)
    (Finset.mem_univ i)).trans hm

lemma J_XX_sq (hr : 0 < r) (hr' : r < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (hm : ∑ i, (η i : ℝ) / n ≤ ρ)
    {a a' c : ℝ} (ha : |a| ≤ 1) (ha' : |a'| ≤ 1) (hc : |c| ≤ 1) :
    J r B η (fun i j => XX B η a a' c i j ^ 2) ≤ C0 ρ / (n : ℝ) ^ 3 := by
  have hn := npos B
  have hn1 := none_le B
  obtain ⟨hp0, hp1⟩ := pp_mem (B := B) (η := η) hr hr'
  obtain ⟨hz0, hz1⟩ := J_zt_sq (B := B) (η := η) hr hr' B
  have hYB : 0 ≤ (η B : ℝ) / n := by positivity
  have hYB' := Y_le hm B
  have ha2 : a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  have ha2' : a' ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a']
  have hc2 : c ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg c]
  have hw : (a + a' * ((η B : ℝ) / n)) ^ 2 ≤ (1 + ρ) ^ 2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_add_le _ _).trans (add_le_add ha ?_)
    rw [abs_mul, abs_of_nonneg hYB]
    calc _ ≤ 1 * ρ := mul_le_mul ha' hYB' hYB zero_le_one
      _ = ρ := one_mul _
  have hpt : ∀ i j, η i ≠ 0 → XX B η a a' c i j ^ 2 ≤
      ((4 * (1 + ρ) ^ 2 + 4) / (n : ℝ) ^ 2) * zt B i j ^ 2 +
        ((4 * ρ / (n : ℝ) ^ 2) * ((η j : ℝ) / n) + ((4 * ρ / (n : ℝ) ^ 2) * ((η i : ℝ) / n) +
          4 / (n : ℝ) ^ 4)) := by
    intro i j _
    have hz : zt B i j ^ 2 ≤ 1 := by unfold zt; split_ifs <;> norm_num
    have hz' := sq_nonneg (zt B i j)
    have hd : (0 : ℝ) ≤ (1 - if i = j then (1 : ℝ) else 0) ∧
        (1 - if i = j then (1 : ℝ) else 0) ≤ (1 : ℝ) := by split_ifs <;> norm_num
    have hj : 0 ≤ (η j : ℝ) / n := by positivity
    have hi : 0 ≤ (η i : ℝ) / n := by positivity
    have hj' := Y_le hm j
    have hi' := Y_le hm i
    have hX : XX B η a a' c i j = (a + a' * ((η B : ℝ) / n)) * zt B i j / n +
        a' * zt B i j ^ 2 / 2 / (n : ℝ) ^ 2 + c * ((η j : ℝ) / n - (η i : ℝ) / n) / n +
        c * (1 - if i = j then (1 : ℝ) else 0) / (n : ℝ) ^ 2 := by
      unfold XX; field_simp; ring
    rw [hX]
    exact xx_real hn1 hw hz ha2' hc2 hd.1 hd.2 hj hj' hi hi'
  refine (J_mono hr hr' hpt).trans ?_
  rw [J_add, J_add, J_add, J_smul, J_smul, J_smul, J_const, J_tgt,
    J_src (fun i => (η i : ℝ) / n)]
  set z2 := J r B η (fun i j => zt B i j ^ 2)
  set p := pp r B η
  have hm0 : 0 ≤ ∑ i, (η i : ℝ) / n := Finset.sum_nonneg fun i _ => by positivity
  have s1 : p * (∑ j, (η j : ℝ) / n) / n ≤ ρ / n := by
    refine div_le_div_of_nonneg_right ?_ hn.le
    nlinarith
  have s2 : (∑ i, act r B η i * ((η i : ℝ) / n)) / n ≤ ρ / n := by
    refine div_le_div_of_nonneg_right (le_trans (Finset.sum_le_sum fun i _ => ?_) hm) hn.le
    have := (act_mem (B := B) (η := η) hr hr' i).2
    have h0 : 0 ≤ (η i : ℝ) / n := by positivity
    nlinarith
  have k1 : 0 ≤ (4 * (1 + ρ) ^ 2 + 4) / (n : ℝ) ^ 2 := by positivity
  have k2 : 0 ≤ 4 * ρ / (n : ℝ) ^ 2 := by positivity
  have s3 : p * (4 / (n : ℝ) ^ 4) ≤ 4 / (n : ℝ) ^ 3 := by
    calc p * (4 / (n : ℝ) ^ 4) ≤ 1 * (4 / (n : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = 4 / (n : ℝ) ^ 4 := one_mul _
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hn1 (by norm_num))
  calc _ ≤ (4 * (1 + ρ) ^ 2 + 4) / (n : ℝ) ^ 2 * (2 / n) + (4 * ρ / (n : ℝ) ^ 2 * (ρ / n) +
        (4 * ρ / (n : ℝ) ^ 2 * (ρ / n) + 4 / (n : ℝ) ^ 3)) :=
        add_le_add (mul_le_mul_of_nonneg_left hz1 k1)
          (add_le_add (mul_le_mul_of_nonneg_left s1 k2)
            (add_le_add (mul_le_mul_of_nonneg_left s2 k2) s3))
    _ = _ := by unfold C0; field_simp; ring

/-- second-order expansion of one step for the square of a jump observable -/
lemma sq_step (hr : 0 < r) (hr' : r < 1) (ψ : (Fin n → ℕ) → ℝ) {v c : ℝ}
    {X : Fin n → Fin n → ℝ} (h0 : ψ η = v + c) (h : ∀ i j, η i ≠ 0 →
      ψ (transfer η i j) = v + c + X i j) :
    Av r B (fun η' => ψ η' ^ 2) η ≤ v ^ 2 + 2 * v * (c + J r B η X) + 2 * c ^ 2 +
      2 * J r B η (fun i j => X i j ^ 2) := by
  obtain ⟨hp0, hp1⟩ := pp_mem (B := B) (η := η) hr hr'
  rw [Av_eq, h0]
  have h1 : J r B η (fun i j => ψ (transfer η i j) ^ 2 - (v + c) ^ 2) ≤
      J r B η (fun i j => (2 * v) * X i j + (c ^ 2 + 2 * X i j ^ 2)) := by
    apply J_mono hr hr'
    intro i j hi
    rw [h i j hi]
    nlinarith [sq_nonneg (c - X i j)]
  have h2 : J r B η (fun i j => (2 * v) * X i j + (c ^ 2 + 2 * X i j ^ 2)) =
      2 * v * J r B η X + (pp r B η * c ^ 2 + 2 * J r B η (fun i j => X i j ^ 2)) := by
    rw [J_add, J_smul, J_add, J_const, J_smul]
  rw [h2] at h1
  nlinarith [sq_nonneg c]

/-- one step for the fourth power at a single site -/
lemma site_step (hr : 0 < r) (hr' : r < 1) (k : Fin n) (y : ℝ) :
    Av r B (fun η' => ((η' k : ℝ) / n - y) ^ 4) η ≤ ((η k : ℝ) / n - y) ^ 4 +
      4 * ((η k : ℝ) / n - y) ^ 3 * ((pp r B η - act r B η k) / (n : ℝ) ^ 2) +
      (12 * ((η k : ℝ) / n - y) ^ 2 + 4 * |(η k : ℝ) / n - y|) / (n : ℝ) ^ 3 +
        2 / (n : ℝ) ^ 5 := by
  have hn := npos B
  have hn1 := none_le B
  obtain ⟨hp0, hp1⟩ := pp_mem (B := B) (η := η) hr hr'
  obtain ⟨ha0, ha1⟩ := act_mem (B := B) (η := η) hr hr' k
  obtain ⟨hz0, hz1⟩ := J_zt_sq (B := B) (η := η) hr hr' k
  rw [Av_eq]
  set a := (η k : ℝ) / n - y with ha
  have h1 : J r B η (fun i j => ((transfer η i j k : ℝ) / n - y) ^ 4 - a ^ 4) =
      J r B η (fun i j => (4 * a ^ 3 / n + 4 * a / (n : ℝ) ^ 3) * zt k i j +
        (6 * a ^ 2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 4) * zt k i j ^ 2) := by
    apply J_congr
    intro i j hi
    rw [transfer_zt hi]
    have e : (η k + zt k i j) / n - y = a + zt k i j / n := by rw [ha]; ring
    rw [e]
    have hz3 : zt k i j ^ 3 = zt k i j := by unfold zt; split_ifs <;> norm_num
    have hz4 : zt k i j ^ 4 = zt k i j ^ 2 := by
      calc _ = zt k i j ^ 3 * zt k i j := by ring
        _ = _ := by rw [hz3]; ring
    have : (a + zt k i j / n) ^ 4 - a ^ 4 = 4 * a ^ 3 / n * zt k i j +
        6 * a ^ 2 / (n : ℝ) ^ 2 * zt k i j ^ 2 + 4 * a / (n : ℝ) ^ 3 * zt k i j ^ 3 +
        1 / (n : ℝ) ^ 4 * zt k i j ^ 4 := by field_simp; ring
    rw [this, hz3, hz4]; ring
  rw [h1, J_lin, J_zt]
  set z2 := J r B η (fun i j => zt k i j ^ 2)
  set d := pp r B η - act r B η k with hd
  have hd1 : |d| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have b1 : (6 * a ^ 2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 4) * z2 ≤
      (6 * a ^ 2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 4) * (2 / n) :=
    mul_le_mul_of_nonneg_left hz1 (by positivity)
  have b2 : 4 * a / (n : ℝ) ^ 3 * (d / n) ≤ 4 * |a| / (n : ℝ) ^ 3 := by
    have h2 : a * d ≤ |a| := by
      calc a * d ≤ |a * d| := le_abs_self _
        _ = |a| * |d| := abs_mul _ _
        _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
        _ = |a| := mul_one _
    calc 4 * a / (n : ℝ) ^ 3 * (d / n) = 4 * (a * d) / (n : ℝ) ^ 4 := by field_simp
      _ ≤ 4 * |a| / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 4 * |a| / (n : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_right₀ hn1 (by norm_num)
  calc _ = a ^ 4 + 4 * a ^ 3 * (d / (n : ℝ) ^ 2) + 4 * a / (n : ℝ) ^ 3 * (d / n) +
        (6 * a ^ 2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 4) * z2 := by field_simp; ring
    _ ≤ a ^ 4 + 4 * a ^ 3 * (d / (n : ℝ) ^ 2) + 4 * |a| / (n : ℝ) ^ 3 +
        (6 * a ^ 2 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 4) * (2 / n) := by linarith
    _ = _ := by field_simp; ring

lemma Av_nonneg (hr : 0 < r) (hr' : r < 1) {φ : (Fin n → ℕ) → ℝ}
    (h : ∀ η', ∑ i, η' i = ∑ i, η i → 0 ≤ φ η') : 0 ≤ Av r B φ η := by
  have hn := npos B
  have h0 := h η rfl
  have h1 : J r B η (fun _ _ => -φ η) ≤ J r B η (fun i j => φ (transfer η i j) - φ η) := by
    apply J_mono hr hr'
    intro i j _
    linarith [h _ (transfer_sum η i j)]
  rw [J_const] at h1
  rw [Av_eq]
  nlinarith [(pp_mem (B := B) (η := η) hr hr').2]

lemma Av_lin (a b c : ℝ) (φ ψ : (Fin n → ℕ) → ℝ) :
    Av r B (fun η' => a * φ η' + b * ψ η' + c) η = a * Av r B φ η + b * Av r B ψ η + c := by
  rw [Av_eq, Av_eq, Av_eq]
  have : (fun i j => a * φ (transfer η i j) + b * ψ (transfer η i j) + c - (a * φ η + b * ψ η + c)) =
      fun i j => a * (φ (transfer η i j) - φ η) + b * (ψ (transfer η i j) - ψ η) := by
    funext i j; ring
  rw [this, J_lin]; ring

lemma Av_sum {κ : Type} (s : Finset κ) (φ : κ → (Fin n → ℕ) → ℝ) :
    Av r B (fun η' => ∑ k ∈ s, φ k η') η = ∑ k ∈ s, Av r B (φ k) η := by
  induction s using Finset.induction_on with
  | empty => simp [Av]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    have := Av_lin (r := r) (B := B) (η := η) 1 1 0 (φ a) (fun η' => ∑ k ∈ s, φ k η')
    simpa using this

end OneStep

/-! ### Lyapunov functions comparing the particles with the fluid -/

section Lyap
variable {n : ℕ} {r ρ : ℝ} {B : Fin n} {η : Fin n → ℕ} {x : Fin n → ℝ}

/-- old mass of a finite initial vector -/
def fx (x : Fin n → ℝ) (u : ℝ) : ℝ := ∑ i, max (x i - max u 0) 0
def qs (x : Fin n → ℝ) (H : ℝ) : ℝ := (∑ i, (max (x i - H) 0) ^ 2) / 2

/-- admissible initial vectors -/
def Ini (ρ : ℝ) (x : Fin n → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ ρ
/-- admissible particle configurations -/
def Cf (ρ : ℝ) (η : Fin n → ℕ) : Prop :=
  ∑ i, (η i : ℝ) / n ≤ ρ ∧ ρ - 1 / n ≤ ∑ i, (η i : ℝ) / n

lemma ini_le (hx : Ini ρ x) (i : Fin n) : x i ≤ ρ :=
  (Finset.single_le_sum (f := x) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

lemma ini_rho (hx : Ini ρ x) : 0 ≤ ρ := (Finset.sum_nonneg fun i _ => hx.1 i).trans hx.2

lemma cut_le (hx : Ini ρ x) {H : ℝ} (hH : 0 ≤ H) (i : Fin n) : max (x i - H) 0 ≤ x i :=
  max_le (by linarith) (hx.1 i)

lemma fx_eq {u : ℝ} (hu : 0 ≤ u) : fx x u = ∑ i, max (x i - u) 0 := by simp [fx, hu]

lemma fx_fl (hx : Ini ρ x) : Fl ρ (fx x) where
  cont := by unfold fx; fun_prop
  anti := fun u v h => Finset.sum_le_sum fun i _ => by
    have := max_le_max h (le_refl (0 : ℝ))
    exact max_le_max (by linarith) le_rfl
  nonneg := fun u => Finset.sum_nonneg fun i _ => le_max_right _ _
  le := fun u => (Finset.sum_le_sum fun i _ => cut_le hx (le_max_right u 0) i).trans hx.2
  zero := fun u hu => by
    rw [fx_eq ((ini_rho hx).trans hu)]
    exact Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [ini_le hx i])

lemma fx_lip {H : ℝ} (hH : 0 ≤ H) (s : ℝ) (hs : H ≤ s) :
    |fx x s - fx x H| ≤ n * (s - H) := by
  rw [fx_eq hH, fx_eq (hH.trans hs), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin n, (s - H) := Finset.sum_le_sum fun i _ => by
        refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
        rw [show x i - s - (x i - H) = -(s - H) by ring, abs_neg, abs_of_nonneg (by linarith)]
    _ = _ := by simp; ring

lemma cut_taylor {a H δ : ℝ} (hδ : 0 ≤ δ) :
    |(max (a - (H + δ)) 0) ^ 2 / 2 - (max (a - H) 0) ^ 2 / 2 + max (a - H) 0 * δ| ≤ δ ^ 2 / 2 := by
  rcases le_total a H with h | h
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    simp; positivity
  · rcases le_total a (H + δ) with h' | h'
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - H - δ)]
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg δ]

lemma qs_taylor {H δ : ℝ} (hH : 0 ≤ H) (hδ : 0 ≤ δ) :
    |qs x (H + δ) - qs x H + fx x H * δ| ≤ n * δ * δ := by
  have : qs x (H + δ) - qs x H + fx x H * δ = ∑ i, ((max (x i - (H + δ)) 0) ^ 2 / 2 -
      (max (x i - H) 0) ^ 2 / 2 + max (x i - H) 0 * δ) := by
    rw [fx_eq hH]
    unfold qs
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div,
      Finset.sum_div]
  rw [this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin n, (δ ^ 2 / 2) := Finset.sum_le_sum fun i _ => cut_taylor hδ
    _ = n * (δ ^ 2 / 2) := by simp
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg δ)]

lemma sum_sq_le {y : Fin n → ℝ} (h0 : ∀ i, 0 ≤ y i) (hs : ∑ i, y i ≤ ρ) :
    ∑ i, y i ^ 2 ≤ ρ ^ 2 := by
  have hρ : 0 ≤ ρ := (Finset.sum_nonneg fun i _ => h0 i).trans hs
  calc ∑ i, y i ^ 2 ≤ ∑ i, ρ * y i := Finset.sum_le_sum fun i _ => by
        have := (Finset.single_le_sum (f := y) (fun j _ => h0 j) (Finset.mem_univ i)).trans hs
        nlinarith [h0 i]
    _ = ρ * ∑ i, y i := by rw [Finset.mul_sum]
    _ ≤ _ := by nlinarith

lemma qs_mem (hx : Ini ρ x) {H : ℝ} (hH : 0 ≤ H) : 0 ≤ qs x H ∧ qs x H ≤ ρ ^ 2 / 2 := by
  constructor
  · unfold qs; positivity
  · have := sum_sq_le (ρ := ρ) (y := fun i => max (x i - H) 0) (fun i => le_max_right _ _)
      ((Finset.sum_le_sum fun i _ => cut_le hx hH i).trans hx.2)
    unfold qs; linarith

/-- step of the drainage variable -/
def dl (r : ℝ) (B : Fin n) (η : Fin n → ℕ) : ℝ := (1 - pp r B η) / (n : ℝ) ^ 2

lemma dl_mem (hr : 0 < r) (hr' : r < 1) : 0 ≤ dl r B η ∧ dl r B η ≤ 1 / (n : ℝ) ^ 2 := by
  obtain ⟨h0, h1⟩ := pp_mem (B := B) (η := η) hr hr'
  constructor
  · unfold dl; exact div_nonneg (by linarith) (by positivity)
  · unfold dl; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def EE (B : Fin n) (x : Fin n → ℝ) (η : Fin n → ℕ) (H : ℝ) : ℝ := comb B 0 (-1) 1 η - qs x H
def al (ρ r : ℝ) (B : Fin n) (x : Fin n → ℝ) (η : Fin n → ℕ) (H : ℝ) : ℝ :=
  (η B : ℝ) / n - AF ρ r (fx x) H
def vv (ρ r : ℝ) (B : Fin n) (x : Fin n → ℝ) (η : Fin n → ℕ) (H : ℝ) : ℝ :=
  comb B 1 (1 - r) (-(1 - r)) η - AF ρ r (fx x) H + (1 - r) * qs x H
def th (ρ r : ℝ) (B : Fin n) (x : Fin n → ℝ) (l : ℕ) (η : Fin n → ℕ) (H : ℝ) : ℝ :=
  comb B 0 (-1) 1 η + SF ρ r (fx x) H - qs x H - l / (n : ℝ) ^ 2
def WW (B : Fin n) (x : Fin n → ℝ) (η : Fin n → ℕ) (H : ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.erase B, ((η k : ℝ) / n - max (x k - H) 0) ^ 4

lemma vv_eq (H : ℝ) : vv ρ r B x η H = al ρ r B x η H - (1 - r) * EE B x η H := by
  unfold vv al EE comb; ring

lemma th_eq (l : ℕ) (H : ℝ) :
    th ρ r B x l η H = SF ρ r (fx x) H - l / (n : ℝ) ^ 2 + EE B x η H := by
  unfold th EE; ring

lemma comb_mem (hη : Cf ρ η) : 0 ≤ comb B 0 (-1) 1 η ∧ comb B 0 (-1) 1 η ≤ ρ ^ 2 / 2 := by
  have h1 := sum_sq_le (ρ := ρ) (y := fun i => (η i : ℝ) / n) (fun i => by positivity) hη.1
  have h2 := Finset.single_le_sum (f := fun i => ((η i : ℝ) / n) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ B)
  unfold comb QQ
  constructor
  · linarith
  · nlinarith [sq_nonneg ((η B : ℝ) / n)]

lemma EE_abs (hx : Ini ρ x) (hη : Cf ρ η) {H : ℝ} (hH : 0 ≤ H) :
    |EE B x η H| ≤ ρ ^ 2 / 2 := by
  have h1 := comb_mem (B := B) hη
  have h2 := qs_mem hx hH
  unfold EE
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

lemma act_self : ((η B : ℝ) / n = 0 ∧ act r B η B = 0) ∨ act r B η B = r := by
  unfold act uu
  by_cases h : η B = 0
  · left; simp [h]
  · right; simp [h]

lemma al_abs (hr : 0 < r) (hr' : r < 1) (hx : Ini ρ x) (hη : Cf ρ η) {H : ℝ} (hH : 0 ≤ H) :
    |al ρ r B x η H| ≤ ρ := by
  have hF := fx_fl hx
  have h1 := AF_nonneg (ρ := ρ) (F := fx x) hr' hH
  have h2 := AF_add_le hr hr' hF hH
  have h3 := hF.nonneg H
  have h4 := Y_le hη.1 B
  have h5 : 0 ≤ (η B : ℝ) / n := by positivity
  unfold al
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- the drift of `vv` pushes against `al` -/
lemma mainV {p Y A F e g : ℝ} (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ)
    (he : (Y = 0 ∧ e = 0) ∨ e = r) (hY : 0 ≤ Y) (hY' : Y ≤ ρ) (hA : 0 ≤ A) (hA' : A ≤ ρ)
    (hF : 0 ≤ F) (hF' : F ≤ ρ) (hg : g = max (ρ - r / (1 - r) - F) 0)
    (hAF : ρ - r / (1 - r) ≤ F → A = 0) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (Y - A) * ((-(1 - r) * (g - A) - (1 - r) * F) * (1 - p) + ((1 + (1 - r) * Y) * (p - e) -
      (1 - r) * ((p - 1) * ρ + p + (1 - r) * Y))) ≤ 0 ∧
    |(-(1 - r) * (g - A) - (1 - r) * F) * (1 - p) + ((1 + (1 - r) * Y) * (p - e) -
      (1 - r) * ((p - 1) * ρ + p + (1 - r) * Y))| ≤ 1 + 2 * ρ := by
  have hb : 0 < 1 - r := by linarith
  set c := r / (1 - r) with hcdef
  have hc : (1 - r) * c = r := by rw [hcdef]; field_simp
  have hc0 : 0 < c := div_pos hr hb
  have hYe : Y * (r - e) = 0 := by
    rcases he with ⟨h, _⟩ | h
    · rw [h, zero_mul]
    · rw [h, sub_self, mul_zero]
  have he0 : 0 ≤ r - e ∧ r - e ≤ 1 := by
    rcases he with ⟨_, h⟩ | h <;> rw [h] <;> constructor <;> linarith
  set w := g - (ρ - c - F) with hw
  have hM : (-(1 - r) * (g - A) - (1 - r) * F) * (1 - p) + ((1 + (1 - r) * Y) * (p - e) -
      (1 - r) * ((p - 1) * ρ + p + (1 - r) * Y)) =
      (r - e) - (1 - r) * (1 - p) * (Y - A) - (1 - r) * (1 - p) * w := by
    rw [hw]
    linear_combination (1 - p) * hc + (1 - r) * hYe
  rw [hM]
  have hbp : 0 ≤ (1 - r) * (1 - p) ∧ (1 - r) * (1 - p) ≤ 1 :=
    ⟨mul_nonneg hb.le (by linarith), by nlinarith⟩
  have hw0 : 0 ≤ w ∧ w ≤ ρ := by
    rw [hw, hg]
    constructor
    · linarith [le_max_left (ρ - c - F) 0]
    · have : max (ρ - c - F) 0 ≤ ρ - c - F + ρ := max_le (by linarith) (by linarith)
      linarith
  have hYw : 0 ≤ (Y - A) * w := by
    rcases le_total (ρ - c) F with h | h
    · rw [hAF h, sub_zero]; exact mul_nonneg hY hw0.1
    · have : w = 0 := by rw [hw, hg, max_eq_left (by linarith)]; ring
      rw [this, mul_zero]
  generalize (1 - r) * (1 - p) = k at hbp ⊢
  constructor
  · have h1 : (Y - A) * ((r - e) - k * (Y - A) - k * w) =
        Y * (r - e) - A * (r - e) - k * (Y - A) ^ 2 - k * ((Y - A) * w) := by ring
    rw [h1, hYe]
    have h2 := mul_nonneg hA he0.1
    have h3 := mul_nonneg hbp.1 (sq_nonneg (Y - A))
    have h4 := mul_nonneg hbp.1 hYw
    linarith
  · have h1 : |Y - A| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |k * (Y - A)| ≤ ρ := by
      rw [abs_mul, abs_of_nonneg hbp.1]
      calc _ ≤ 1 * ρ := mul_le_mul hbp.2 h1 (abs_nonneg _) zero_le_one
        _ = ρ := one_mul _
    have h3 : 0 ≤ k * w ∧ k * w ≤ ρ :=
      ⟨mul_nonneg hbp.1 hw0.1, by
        calc k * w ≤ 1 * ρ := mul_le_mul hbp.2 hw0.2 hw0.1 zero_le_one
          _ = ρ := one_mul _⟩
    obtain ⟨h4, h5⟩ := abs_le.1 h2
    exact abs_le.2 ⟨by linarith [he0.1, h3.2], by linarith [he0.2, h3.1]⟩

end Lyap

section Steps
variable {n : ℕ} {r ρ : ℝ} {B : Fin n} {η : Fin n → ℕ} {x : Fin n → ℝ}

lemma dd_small {N δ c : ℝ} (hN : 1 ≤ N) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / N ^ 2) (hc : 0 ≤ c) :
    (N + c) * δ * δ ≤ (1 + c) / N ^ 3 := by
  have hN0 : 0 < N := by linarith
  have h1 : δ * δ ≤ 1 / N ^ 2 * (1 / N ^ 2) := mul_le_mul hδ' hδ' hδ (by positivity)
  calc (N + c) * δ * δ = (N + c) * (δ * δ) := by ring
    _ ≤ (N + c * N) * (1 / N ^ 2 * (1 / N ^ 2)) :=
        mul_le_mul (by nlinarith) h1 (mul_nonneg hδ hδ) (by positivity)
    _ = _ := by field_simp

/-- bookkeeping for the square of an observable with drift `M / N²` -/
lemma sq_collect {N T v c Jx S2 M e1 c1 Kv D C : ℝ} (hN : 1 ≤ N)
    (hT : T ≤ v ^ 2 + 2 * v * (c + Jx) + 2 * c ^ 2 + 2 * S2)
    (herr : |c + Jx - M / N ^ 2| ≤ e1 / N ^ 3) (hc : |c| ≤ c1 / N ^ 2)
    (hS : S2 ≤ C / N ^ 3) (hv : |v| ≤ Kv) (hD : v * M ≤ D) :
    T ≤ v ^ 2 + 2 * D / N ^ 2 + (2 * Kv * e1 + 2 * c1 ^ 2 + 2 * C) / N ^ 3 := by
  have hN0 : 0 < N := by linarith
  have hKv : 0 ≤ Kv := (abs_nonneg v).trans hv
  have h1 : v * (c + Jx) ≤ D / N ^ 2 + Kv * (e1 / N ^ 3) := by
    have h2 : v * (c + Jx) = v * M / N ^ 2 + v * (c + Jx - M / N ^ 2) := by ring
    rw [h2]
    refine add_le_add (div_le_div_of_nonneg_right hD (by positivity)) ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hv herr (abs_nonneg _) hKv
  have h3 : c ^ 2 ≤ c1 ^ 2 / N ^ 3 := by
    have h4 : c ^ 2 ≤ (c1 / N ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    refine h4.trans ?_
    rw [div_pow]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hN (by norm_num)
  calc T ≤ _ := hT
    _ ≤ v ^ 2 + 2 * (D / N ^ 2 + Kv * (e1 / N ^ 3)) + 2 * (c1 ^ 2 / N ^ 3) + 2 * (C / N ^ 3) := by
      linarith
    _ = _ := by ring

lemma qs_diff (hx : Ini ρ x) (hr : 0 < r) (hr' : r < 1) {H : ℝ} (hH : 0 ≤ H) :
    |qs x (H + dl r B η) - qs x H| ≤ (ρ + 1) / (n : ℝ) ^ 2 := by
  have hn := none_le B
  have hρ := ini_rho hx
  obtain ⟨d0, d1⟩ := dl_mem (B := B) (η := η) hr hr'
  have h1 := qs_taylor (x := x) hH d0
  have h2 := dd_small hn d0 d1 le_rfl
  rw [add_zero, add_zero] at h2
  have h3 : (1 : ℝ) / (n : ℝ) ^ 3 ≤ 1 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hn (by norm_num))
  have h4 : fx x H * dl r B η ≤ ρ * (1 / (n : ℝ) ^ 2) :=
    mul_le_mul ((fx_fl hx).le H) d1 d0 hρ
  have h5 := mul_nonneg ((fx_fl hx).nonneg H) d0
  have h6 : (ρ + 1) / (n : ℝ) ^ 2 = ρ * (1 / (n : ℝ) ^ 2) + 1 / (n : ℝ) ^ 2 := by ring
  rw [h6]
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

def C1 (ρ : ℝ) : ℝ :=
  2 * (ρ + ρ ^ 2) * (4 + ρ) + 2 * (2 * ρ + 1) ^ 2 + 2 * C0 ρ

lemma step_V (hr : 0 < r) (hr' : r < 1) (hc : r / (1 - r) < ρ) (hx : Ini ρ x) (hη : Cf ρ η)
    {H : ℝ} (hH : 0 ≤ H) :
    Av r B (fun η' => vv ρ r B x η' (H + dl r B η) ^ 2) η ≤ vv ρ r B x η H ^ 2 +
      2 * ((1 + 2 * ρ) * |EE B x η H|) / (n : ℝ) ^ 2 + C1 ρ / (n : ℝ) ^ 3 := by
  have hn := none_le B
  have hn0 := npos B
  have hρ := ini_rho hx
  have hF := fx_fl hx
  have hb : 0 < 1 - r := by linarith
  have hb1 : |1 - r| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hb2 : |-(1 - r)| ≤ 1 := by rw [abs_neg]; exact hb1
  obtain ⟨p0, p1⟩ := pp_mem (B := B) (η := η) hr hr'
  obtain ⟨d0, d1⟩ := dl_mem (B := B) (η := η) hr hr'
  have hA0 := AF_nonneg (ρ := ρ) (F := fx x) hr' hH
  have hAF := AF_add_le hr hr' hF hH
  have hF0 := hF.nonneg H
  obtain ⟨m1, m2⟩ := mainV (ρ := ρ) (Y := (η B : ℝ) / n) (A := AF ρ r (fx x) H) (F := fx x H)
    (e := act r B η B) (g := gF ρ r (fx x) H) (p := pp r B η) hr hr' hc act_self
    (by positivity) (Y_le hη.1 B) hA0 (by linarith) hF0 (hF.le H) rfl
    (fun h => AF_eq_zero hr' hF hH h) p0 p1
  set M := (-(1 - r) * (gF ρ r (fx x) H - AF ρ r (fx x) H) - (1 - r) * fx x H) * (1 - pp r B η) +
    ((1 + (1 - r) * ((η B : ℝ) / n)) * (pp r B η - act r B η B) -
      (1 - r) * ((pp r B η - 1) * ρ + pp r B η + (1 - r) * ((η B : ℝ) / n))) with hM
  have hs := sq_step (B := B) (η := η) hr hr' (fun η' => vv ρ r B x η' (H + dl r B η))
    (v := vv ρ r B x η H)
    (c := -(AF ρ r (fx x) (H + dl r B η) - AF ρ r (fx x) H) +
      (1 - r) * (qs x (H + dl r B η) - qs x H))
    (X := XX B η 1 (1 - r) (-(1 - r))) (by unfold vv; ring)
    (fun i j hi => by simp only [vv, comb_transfer _ _ _ hi]; ring)
  have hJ := J_XX (B := B) hr hr' hη.1 hη.2 (a := 1) (a' := 1 - r) (c := -(1 - r)) hb1 hb2
  have hJ2 := J_XX_sq (B := B) hr hr' hρ hη.1 (a := 1) (a' := 1 - r) (c := -(1 - r))
    (by simp) hb1 hb2
  have hAt := AF_taylor hr hr' hF hρ hH d0 (fx_lip hH) hn0.le
  have hqt := qs_taylor (x := x) hH d0
  have k1 := dd_small hn d0 d1 hρ
  have k2 := dd_small hn d0 d1 le_rfl
  rw [add_zero, add_zero] at k2
  have hAl := AF_lip hr hr' hF hρ hH (by linarith : H ≤ H + dl r B η)
  have hqd := qs_diff (B := B) (η := η) hx hr hr' hH
  have hE := EE_abs (B := B) hx hη hH
  have hal := al_abs (B := B) hr hr' hx hη hH
  have hvE := vv_eq (ρ := ρ) (r := r) (B := B) (η := η) (x := x) H
  refine sq_collect (e1 := 4 + ρ) (c1 := 2 * ρ + 1) (Kv := ρ + ρ ^ 2) (M := M) hn hs ?_ ?_ hJ2 ?_ ?_
  · have hid : -(AF ρ r (fx x) (H + dl r B η) - AF ρ r (fx x) H) +
        (1 - r) * (qs x (H + dl r B η) - qs x H) + J r B η (XX B η 1 (1 - r) (-(1 - r))) -
        M / (n : ℝ) ^ 2 =
        -(AF ρ r (fx x) (H + dl r B η) - AF ρ r (fx x) H -
          (1 - r) * (gF ρ r (fx x) H - AF ρ r (fx x) H) * dl r B η) +
        ((1 - r) * (qs x (H + dl r B η) - qs x H + fx x H * dl r B η) +
        (J r B η (XX B η 1 (1 - r) (-(1 - r))) - ((1 + (1 - r) * ((η B : ℝ) / n)) *
          (pp r B η - act r B η B) + -(1 - r) * ((pp r B η - 1) * ρ + pp r B η +
          (1 - r) * ((η B : ℝ) / n))) / (n : ℝ) ^ 2)) := by
      have hdl : dl r B η = (1 - pp r B η) / (n : ℝ) ^ 2 := rfl
      have : M / (n : ℝ) ^ 2 = (-(1 - r) * (gF ρ r (fx x) H - AF ρ r (fx x) H) -
          (1 - r) * fx x H) * dl r B η +
        ((1 + (1 - r) * ((η B : ℝ) / n)) * (pp r B η - act r B η B) + -(1 - r) *
          ((pp r B η - 1) * ρ + pp r B η + (1 - r) * ((η B : ℝ) / n))) / (n : ℝ) ^ 2 := by
        rw [hM, hdl]; ring
      rw [this]; ring
    rw [hid]
    have e3 : |(1 - r) * (qs x (H + dl r B η) - qs x H + fx x H * dl r B η)| ≤ 1 / (n : ℝ) ^ 3 := by
      rw [abs_mul]
      calc _ ≤ 1 * (1 / (n : ℝ) ^ 3) :=
            mul_le_mul hb1 (hqt.trans k2) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    refine (add_le_add (hAt.trans k1) ((abs_add_le _ _).trans (add_le_add e3 hJ))).trans
      (le_of_eq ?_)
    ring
  · refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul]
    have e1 : |1 - r| * |qs x (H + dl r B η) - qs x H| ≤ 1 * ((ρ + 1) / (n : ℝ) ^ 2) :=
      mul_le_mul hb1 hqd (abs_nonneg _) zero_le_one
    have e2 : ρ * (H + dl r B η - H) ≤ ρ * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ
    refine (add_le_add (hAl.trans e2) e1).trans (le_of_eq ?_)
    ring
  · rw [hvE]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |1 - r| * |EE B x η H| ≤ 1 * (ρ ^ 2 / 2) :=
      mul_le_mul hb1 hE (abs_nonneg _) zero_le_one
    linarith [sq_nonneg ρ]
  · rw [hvE]
    have h1 : al ρ r B x η H * M ≤ 0 := m1
    have h2 : |(1 - r) * EE B x η H * M| ≤ (1 + 2 * ρ) * |EE B x η H| := by
      rw [abs_mul, abs_mul]
      calc |1 - r| * |EE B x η H| * |M| ≤ 1 * |EE B x η H| * (1 + 2 * ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)) m2 (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    have h3 := neg_abs_le ((1 - r) * EE B x η H * M)
    linarith

def C2 (ρ K : ℝ) : ℝ := 2 * K * (4 + ρ) + 2 * (2 * ρ + 3) ^ 2 + 2 * C0 ρ

lemma step_T (hr : 0 < r) (hr' : r < 1) (hx : Ini ρ x) (hη : Cf ρ η)
    {H K : ℝ} (hH : 0 ≤ H) (l : ℕ) (hK : |th ρ r B x l η H| ≤ K) :
    Av r B (fun η' => th ρ r B x (l + 1) η' (H + dl r B η) ^ 2) η ≤ th ρ r B x l η H ^ 2 +
      2 * (K * |al ρ r B x η H|) / (n : ℝ) ^ 2 + C2 ρ K / (n : ℝ) ^ 3 := by
  have hn := none_le B
  have hn0 := npos B
  have hρ := ini_rho hx
  have hF := fx_fl hx
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hK
  obtain ⟨p0, p1⟩ := pp_mem (B := B) (η := η) hr hr'
  obtain ⟨d0, d1⟩ := dl_mem (B := B) (η := η) hr hr'
  have hs := sq_step (B := B) (η := η) hr hr' (fun η' => th ρ r B x (l + 1) η' (H + dl r B η))
    (v := th ρ r B x l η H)
    (c := (SF ρ r (fx x) (H + dl r B η) - SF ρ r (fx x) H) -
      (qs x (H + dl r B η) - qs x H) - 1 / (n : ℝ) ^ 2)
    (X := XX B η 0 (-1) 1) (by unfold th; push_cast; ring)
    (fun i j hi => by simp only [th, comb_transfer _ _ _ hi]; push_cast; ring)
  have hJ := J_XX (B := B) hr hr' hη.1 hη.2 (a := 0) (a' := -1) (c := 1) (by simp) (by simp)
  have hJ2 := J_XX_sq (B := B) hr hr' hρ hη.1 (a := 0) (a' := -1) (c := 1)
    (by simp) (by simp) (by simp)
  have hSt := SF_taylor hr hr' hF hρ hH d0 (fx_lip hH) hn0.le
  have hqt := qs_taylor (x := x) hH d0
  have k1 := dd_small hn d0 d1 hρ
  have k2 := dd_small hn d0 d1 le_rfl
  rw [add_zero, add_zero] at k2
  have hS1 := SF_upper hr' hF hH (by linarith : H ≤ H + dl r B η)
  have hS2 := SF_lower hr hr' hF hH (by linarith : H ≤ H + dl r B η)
  have hqd := qs_diff (B := B) (η := η) hx hr hr' hH
  refine sq_collect (e1 := 4 + ρ) (c1 := 2 * ρ + 3) (Kv := K)
    (M := al ρ r B x η H * (1 - pp r B η)) hn hs ?_ ?_ hJ2 hK ?_
  · have hYe : (η B : ℝ) / n * act r B η B = (η B : ℝ) / n * r := by
      rcases act_self (r := r) (B := B) (η := η) with ⟨h, h'⟩ | h
      · rw [h, zero_mul, zero_mul]
      · rw [h]
    have hid : (SF ρ r (fx x) (H + dl r B η) - SF ρ r (fx x) H) -
        (qs x (H + dl r B η) - qs x H) - 1 / (n : ℝ) ^ 2 + J r B η (XX B η 0 (-1) 1) -
        al ρ r B x η H * (1 - pp r B η) / (n : ℝ) ^ 2 =
        (SF ρ r (fx x) (H + dl r B η) - SF ρ r (fx x) H -
          (1 + ρ - fx x H - AF ρ r (fx x) H) * dl r B η) +
        (-(qs x (H + dl r B η) - qs x H + fx x H * dl r B η) +
        (J r B η (XX B η 0 (-1) 1) - ((0 + -1 * ((η B : ℝ) / n)) *
          (pp r B η - act r B η B) + 1 * ((pp r B η - 1) * ρ + pp r B η +
          (1 - r) * ((η B : ℝ) / n))) / (n : ℝ) ^ 2)) := by
      have hdl : dl r B η = (1 - pp r B η) / (n : ℝ) ^ 2 := rfl
      have h1 : al ρ r B x η H * (1 - pp r B η) / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 =
          (1 + ρ - fx x H - AF ρ r (fx x) H) * dl r B η + fx x H * dl r B η +
          ((0 + -1 * ((η B : ℝ) / n)) * (pp r B η - act r B η B) + 1 * ((pp r B η - 1) * ρ +
            pp r B η + (1 - r) * ((η B : ℝ) / n))) / (n : ℝ) ^ 2 := by
        rw [hdl]
        unfold al
        linear_combination (-(1 / (n : ℝ) ^ 2)) * hYe
      linear_combination -h1
    rw [hid]
    have e3 : |-(qs x (H + dl r B η) - qs x H + fx x H * dl r B η)| ≤ 1 / (n : ℝ) ^ 3 := by
      rw [abs_neg]; exact hqt.trans k2
    refine (abs_add_le _ _).trans ((add_le_add (hSt.trans k1) ((abs_add_le _ _).trans
      (add_le_add e3 hJ))).trans (le_of_eq ?_))
    ring
  · obtain ⟨a1, a2⟩ := abs_le.1 hqd
    have e1 : (1 + ρ) * (H + dl r B η - H) ≤ (1 + ρ) * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by positivity
    have e3 : (2 * ρ + 3) / (n : ℝ) ^ 2 = (1 + ρ) * (1 / (n : ℝ) ^ 2) + (ρ + 1) / (n : ℝ) ^ 2 +
        1 / (n : ℝ) ^ 2 := by ring
    have e4 : 0 ≤ (1 + ρ) * (1 / (n : ℝ) ^ 2) := by positivity
    rw [e3]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - pp r B η)]
    refine mul_le_mul hK ?_ (by positivity) hK0
    have := abs_nonneg (al ρ r B x η H)
    nlinarith

lemma quart_real {a κ t : ℝ} (h : a ^ 3 * (κ + t) ≤ 0) : a ^ 4 + 4 * a ^ 3 * t ≤ (a - κ) ^ 4 := by
  have : (a - κ) ^ 4 = a ^ 4 - 4 * a ^ 3 * κ + κ ^ 2 * (2 * a ^ 2 + (2 * a - κ) ^ 2) := by ring
  rw [this]
  have : 0 ≤ κ ^ 2 * (2 * a ^ 2 + (2 * a - κ) ^ 2) := by positivity
  linarith

lemma site_sign (hr : 0 < r) (hr' : r < 1) {k : Fin n} (hk : k ≠ B) (H : ℝ) :
    ((η k : ℝ) / n - max (x k - (H + dl r B η)) 0) ^ 3 *
      ((max (x k - H) 0 - max (x k - (H + dl r B η)) 0) +
        (pp r B η - act r B η k) / (n : ℝ) ^ 2) ≤ 0 := by
  obtain ⟨p0, p1⟩ := pp_mem (B := B) (η := η) hr hr'
  obtain ⟨d0, d1⟩ := dl_mem (B := B) (η := η) hr hr'
  have hodd : Odd 3 := by decide
  have hmono : max (x k - (H + dl r B η)) 0 ≤ max (x k - H) 0 :=
    max_le_max (by linarith) le_rfl
  by_cases h0 : η k = 0
  · have ha : act r B η k = 0 := by simp [act, h0]
    rw [ha, h0]
    apply mul_nonpos_of_nonpos_of_nonneg
    · apply hodd.pow_nonpos
      have := le_max_right (x k - (H + dl r B η)) 0
      simp only [Nat.cast_zero, zero_div]; linarith
    · have : 0 ≤ (pp r B η - 0) / (n : ℝ) ^ 2 := by rw [sub_zero]; positivity
      linarith
  · have ha : act r B η k = 1 := by simp [act, h0, uu, hk]
    have ht : (pp r B η - act r B η k) / (n : ℝ) ^ 2 = -dl r B η := by
      rw [ha]; unfold dl; ring
    rw [ht]
    rcases le_total (x k - (H + dl r B η)) 0 with h | h
    · rw [max_eq_right h, sub_zero, sub_zero]
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      have : max (x k - H) 0 ≤ dl r B η := max_le (by linarith) d0
      linarith
    · rw [max_eq_left h, max_eq_left (by linarith)]
      have : x k - H - (x k - (H + dl r B η)) + -dl r B η = 0 := by ring
      rw [this, mul_zero]

def C3 (ρ : ℝ) : ℝ := 24 * ρ ^ 2 + 8 * ρ + 2

lemma step_W (hr : 0 < r) (hr' : r < 1) (hx : Ini ρ x) (hη : Cf ρ η) {H : ℝ} (hH : 0 ≤ H) :
    Av r B (fun η' => WW B x η' (H + dl r B η)) η ≤ WW B x η H + C3 ρ / (n : ℝ) ^ 3 := by
  have hn := none_le B
  have hn0 := npos B
  have hρ := ini_rho hx
  obtain ⟨d0, d1⟩ := dl_mem (B := B) (η := η) hr hr'
  unfold WW
  rw [Av_sum]
  have hsite : ∀ k ∈ Finset.univ.erase B,
      Av r B (fun η' => ((η' k : ℝ) / n - max (x k - (H + dl r B η)) 0) ^ 4) η ≤
        ((η k : ℝ) / n - max (x k - H) 0) ^ 4 +
        ((12 * ρ + 4) * ((η k : ℝ) / n + x k) / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 5) := by
    intro k hk
    have h1 := site_step (B := B) (η := η) hr hr' k (max (x k - (H + dl r B η)) 0)
    have h2 := quart_real (site_sign (η := η) (x := x) hr hr' (Finset.ne_of_mem_erase hk) H)
    have h3 : (η k : ℝ) / n - max (x k - (H + dl r B η)) 0 -
        (max (x k - H) 0 - max (x k - (H + dl r B η)) 0) = (η k : ℝ) / n - max (x k - H) 0 := by
      ring
    rw [h3] at h2
    have hy0 := le_max_right (x k - (H + dl r B η)) 0
    have hy1 := cut_le hx (by linarith : 0 ≤ H + dl r B η) k
    have hY0 : 0 ≤ (η k : ℝ) / n := by positivity
    have hY1 := Y_le hη.1 k
    have hx1 := ini_le hx k
    set a := (η k : ℝ) / n - max (x k - (H + dl r B η)) 0 with ha
    have h4 : |a| ≤ (η k : ℝ) / n + x k := abs_le.2 ⟨by linarith, by linarith⟩
    have h5 : |a| ≤ ρ := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : a ^ 2 ≤ ρ * ((η k : ℝ) / n + x k) := by
      rw [← sq_abs, sq]; exact mul_le_mul h5 h4 (abs_nonneg _) hρ
    have h7 : (12 * a ^ 2 + 4 * |a|) / (n : ℝ) ^ 3 ≤
        (12 * ρ + 4) * ((η k : ℝ) / n + x k) / (n : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine (Finset.sum_le_sum hsite).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  have h1 : ∑ k ∈ Finset.univ.erase B, ((12 * ρ + 4) * ((η k : ℝ) / n + x k) / (n : ℝ) ^ 3 +
      2 / (n : ℝ) ^ 5) ≤ ∑ k, ((12 * ρ + 4) * ((η k : ℝ) / n + x k) / (n : ℝ) ^ 3 +
      2 / (n : ℝ) ^ 5) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => ?_
    have := hx.1 k
    positivity
  refine h1.trans ?_
  have h2 : ∑ k, ((12 * ρ + 4) * ((η k : ℝ) / n + x k) / (n : ℝ) ^ 3 + 2 / (n : ℝ) ^ 5) =
      (12 * ρ + 4) * (∑ k, (η k : ℝ) / n + ∑ k, x k) / (n : ℝ) ^ 3 + n * (2 / (n : ℝ) ^ 5) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  rw [h2]
  have h3 : (n : ℝ) * (2 / (n : ℝ) ^ 5) ≤ 2 / (n : ℝ) ^ 3 := by
    have : (n : ℝ) * (2 / (n : ℝ) ^ 5) = 2 / (n : ℝ) ^ 4 := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hn (by norm_num))
  have h4 : (12 * ρ + 4) * (∑ k, (η k : ℝ) / n + ∑ k, x k) / (n : ℝ) ^ 3 ≤
      (12 * ρ + 4) * (ρ + ρ) / (n : ℝ) ^ 3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hη.1 hx.2) (by positivity))
      (by positivity)
  refine (add_le_add h4 h3).trans (le_of_eq ?_)
  unfold C3; ring

lemma abs_le_quart {ε : ℝ} (hε : 0 < ε) (X : ℝ) : |X| ≤ ε + X ^ 4 / ε ^ 3 := by
  have h0 := abs_nonneg X
  have h4 : X ^ 4 = |X| ^ 4 := ((by decide : Even 4).pow_abs X).symm
  rw [h4]
  rcases le_total (|X|) ε with h | h
  · have : 0 ≤ |X| ^ 4 / ε ^ 3 := by positivity
    linarith
  · have h1 : ε ^ 3 ≤ |X| ^ 3 := pow_le_pow_left₀ hε.le h 3
    have : |X| ≤ |X| ^ 4 / ε ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      calc |X| * ε ^ 3 ≤ |X| * |X| ^ 3 := mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by ring
    linarith

lemma WW_site {H : ℝ} {k : Fin n} (hk : k ≠ B) :
    ((η k : ℝ) / n - max (x k - H) 0) ^ 4 ≤ WW B x η H :=
  Finset.single_le_sum (f := fun k => ((η k : ℝ) / n - max (x k - H) 0) ^ 4)
    (fun j _ => by positivity) (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)

lemma WW_nonneg (H : ℝ) : 0 ≤ WW B x η H := Finset.sum_nonneg fun j _ => by positivity

lemma EE_le (hx : Ini ρ x) (hη : Cf ρ η) {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    |EE B x η H| ≤ x B ^ 2 / 2 + ρ * (ε + WW B x η H / ε ^ 3) := by
  have hρ := ini_rho hx
  have hW := WW_nonneg (B := B) (x := x) (η := η) H
  set D := ε + WW B x η H / ε ^ 3 with hD
  have hD0 : 0 ≤ D := by positivity
  have e1 : EE B x η H = (∑ k ∈ Finset.univ.erase B, (((η k : ℝ) / n) ^ 2 -
      (max (x k - H) 0) ^ 2)) / 2 - (max (x B - H) 0) ^ 2 / 2 := by
    unfold EE comb QQ qs
    rw [← Finset.add_sum_erase _ (fun k => ((η k : ℝ) / n) ^ 2) (Finset.mem_univ B),
      ← Finset.add_sum_erase _ (fun k => (max (x k - H) 0) ^ 2) (Finset.mem_univ B),
      Finset.sum_sub_distrib]
    ring
  have e2 : |∑ k ∈ Finset.univ.erase B, (((η k : ℝ) / n) ^ 2 - (max (x k - H) 0) ^ 2)| ≤
      D * (2 * ρ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ k ∈ Finset.univ.erase B, D * ((η k : ℝ) / n + x k) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 : ((η k : ℝ) / n) ^ 2 - (max (x k - H) 0) ^ 2 =
            ((η k : ℝ) / n - max (x k - H) 0) * ((η k : ℝ) / n + max (x k - H) 0) := by ring
          have hY0 : 0 ≤ (η k : ℝ) / n := by positivity
          have hy0 := le_max_right (x k - H) 0
          rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (η k : ℝ) / n + max (x k - H) 0)]
          refine mul_le_mul ?_ (by linarith [cut_le hx hH k]) (by linarith) hD0
          refine (abs_le_quart hε _).trans ?_
          have := div_le_div_of_nonneg_right
            (WW_site (x := x) (η := η) (H := H) (Finset.ne_of_mem_erase hk))
            (by positivity : 0 ≤ ε ^ 3)
          linarith
      _ ≤ ∑ k, D * ((η k : ℝ) / n + x k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => by
            have := hx.1 k
            positivity
      _ = D * (∑ k, (η k : ℝ) / n + ∑ k, x k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hη.1, hx.2]) hD0
  have e3 : (max (x B - H) 0) ^ 2 ≤ x B ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (cut_le hx hH B) 2
  rw [e1]
  have e4 : 0 ≤ (max (x B - H) 0) ^ 2 := by positivity
  obtain ⟨a1, a2⟩ := abs_le.1 e2
  exact abs_le.2 ⟨by linarith, by linarith [sq_nonneg (x B)]⟩

end Steps

/-! ### Iterating the trials -/

section Iterate
variable {n : ℕ} {r ρ : ℝ} {B : Fin n} {η : Fin n → ℕ} {x : Fin n → ℝ}

/-- one trial for observables of the configuration and the drainage -/
def St (r : ℝ) (B : Fin n) (φ : (Fin n → ℕ) → ℝ → ℝ) : (Fin n → ℕ) → ℝ → ℝ :=
  fun η H => Av r B (fun η' => φ η' (H + dl r B η)) η

/-- average after `l` trials started from `η` with drainage zero -/
def Ex (r : ℝ) (B : Fin n) (l : ℕ) (φ : (Fin n → ℕ) → ℝ → ℝ) (η : Fin n → ℕ) : ℝ :=
  (St r B)^[l] φ η 0

/-- reachable region after `l` trials -/
def Inv (ρ : ℝ) (l : ℕ) (η : Fin n → ℕ) (H : ℝ) : Prop :=
  Cf ρ η ∧ 0 ≤ H ∧ H ≤ l / (n : ℝ) ^ 2

lemma Cf_of_sum {η' : Fin n → ℕ} (h : ∑ i, η' i = ∑ i, η i) (hη : Cf ρ η) : Cf ρ η' := by
  unfold Cf at *
  rw [← Finset.sum_div, ← Nat.cast_sum] at *
  rw [h]; exact hη

lemma Av_mono (hr : 0 < r) (hr' : r < 1) {φ ψ : (Fin n → ℕ) → ℝ}
    (h : ∀ η', ∑ i, η' i = ∑ i, η i → φ η' ≤ ψ η') : Av r B φ η ≤ Av r B ψ η := by
  have h1 := Av_nonneg (B := B) (η := η) hr hr' (φ := fun η' => 1 * ψ η' + (-1) * φ η' + 0)
    (fun η' hη' => by linarith [h η' hη'])
  rw [Av_lin] at h1
  linarith

lemma St_iter_mono (hr : 0 < r) (hr' : r < 1) {φ ψ : (Fin n → ℕ) → ℝ → ℝ} (l : ℕ) :
    ∀ j, (∀ η H, Inv ρ (j + l) η H → φ η H ≤ ψ η H) →
      ∀ η H, Inv ρ j η H → (St r B)^[l] φ η H ≤ (St r B)^[l] ψ η H := by
  induction l with
  | zero => intro j h η H hI; exact h η H hI
  | succ l ih =>
    intro j h η H hI
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply Av_mono hr hr'
    intro η' hη'
    refine ih (j + 1) (fun η H hI => h η H ?_) η' _ ⟨Cf_of_sum hη' hI.1, ?_, ?_⟩
    · rwa [show j + (l + 1) = j + 1 + l by ring]
    · linarith [hI.2.1, (dl_mem (B := B) (η := η) hr hr').1]
    · push_cast
      rw [add_div]
      exact add_le_add hI.2.2 (dl_mem (B := B) (η := η) hr hr').2

lemma Ex_mono (hr : 0 < r) (hr' : r < 1) (hη : Cf ρ η) {φ ψ : (Fin n → ℕ) → ℝ → ℝ} (l : ℕ)
    (h : ∀ η H, Inv ρ l η H → φ η H ≤ ψ η H) : Ex r B l φ η ≤ Ex r B l ψ η :=
  St_iter_mono hr hr' l 0 (fun η H hI => h η H (by rwa [zero_add] at hI)) η 0
    ⟨hη, le_rfl, by positivity⟩

lemma Ex_lin (l : ℕ) (a b c : ℝ) (φ ψ : (Fin n → ℕ) → ℝ → ℝ) (η : Fin n → ℕ) :
    Ex r B l (fun η H => a * φ η H + b * ψ η H + c) η =
      a * Ex r B l φ η + b * Ex r B l ψ η + c := by
  have : ∀ η H, (St r B)^[l] (fun η H => a * φ η H + b * ψ η H + c) η H =
      a * (St r B)^[l] φ η H + b * (St r B)^[l] ψ η H + c := by
    induction l with
    | zero => intro η H; rfl
    | succ l ih =>
      intro η H
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      unfold St at *
      simp only [ih]
      exact Av_lin _ _ _ _ _
  exact this η 0

lemma Ex_succ (l : ℕ) (φ : (Fin n → ℕ) → ℝ → ℝ) (η : Fin n → ℕ) :
    Ex r B (l + 1) φ η = Ex r B l (St r B φ) η := rfl

/-- a one-step inequality iterates -/
lemma Ex_lyap (hr : 0 < r) (hr' : r < 1) (hη : Cf ρ η) (Φ : ℕ → (Fin n → ℕ) → ℝ → ℝ)
    (ψ : (Fin n → ℕ) → ℝ → ℝ) {a c g T : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hg : 0 ≤ g)
    (hstep : ∀ l : ℕ, (l : ℝ) ≤ T * (n : ℝ) ^ 2 → ∀ η H, Inv ρ l η H →
      St r B (Φ (l + 1)) η H ≤ Φ l η H + a / (n : ℝ) ^ 2 * ψ η H + c / (n : ℝ) ^ 3)
    (hψ : ∀ j : ℕ, (j : ℝ) ≤ T * (n : ℝ) ^ 2 → Ex r B j ψ η ≤ g)
    (l : ℕ) (hl : (l : ℝ) ≤ T * (n : ℝ) ^ 2) :
    Ex r B l (Φ l) η ≤ Φ 0 η 0 + T * (a * g) + T * c / n := by
  have hn := npos B
  have key : Ex r B l (Φ l) η ≤ Φ 0 η 0 + l * (a / (n : ℝ) ^ 2 * g + c / (n : ℝ) ^ 3) := by
    induction l with
    | zero => simp [Ex]
    | succ l ih =>
      have hl' : (l : ℝ) ≤ T * (n : ℝ) ^ 2 := by push_cast at hl; linarith
      rw [Ex_succ]
      have h1 := Ex_mono (B := B) hr hr' hη l (φ := St r B (Φ (l + 1)))
        (ψ := fun η H => 1 * Φ l η H + a / (n : ℝ) ^ 2 * ψ η H + c / (n : ℝ) ^ 3)
        (fun η H hI => by rw [one_mul]; exact hstep l hl' η H hI)
      rw [Ex_lin] at h1
      have h2 : a / (n : ℝ) ^ 2 * Ex r B l ψ η ≤ a / (n : ℝ) ^ 2 * g :=
        mul_le_mul_of_nonneg_left (hψ l hl') (by positivity)
      have h3 := ih hl'
      push_cast
      linarith
  refine key.trans ?_
  have h4 : (l : ℝ) * (a / (n : ℝ) ^ 2 * g + c / (n : ℝ) ^ 3) ≤
      T * (n : ℝ) ^ 2 * (a / (n : ℝ) ^ 2 * g + c / (n : ℝ) ^ 3) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  have h5 : T * (n : ℝ) ^ 2 * (a / (n : ℝ) ^ 2 * g + c / (n : ℝ) ^ 3) = T * (a * g) + T * c / n := by
    field_simp
  linarith

end Iterate

section Small
variable {ρ r T : ℝ}

/-- scaled initial vector -/
def ini {n : ℕ} (η : Fin n → ℕ) : Fin n → ℝ := fun i => (η i : ℝ) / n

lemma ini_ok {n : ℕ} {η : Fin n → ℕ} (h : Cf ρ η) : Ini ρ (ini η) :=
  ⟨fun i => by unfold ini; positivity, h.1⟩

/-- uniformly small as `n → ∞` and the mass at the bottleneck tends to zero -/
def Sml (ρ T : ℝ) (Φ : (n : ℕ) → Fin n → ℕ → (Fin n → ℕ) → ℝ) : Prop :=
  ∀ θ > 0, ∃ N0 : ℕ, ∃ ω > 0, ∀ n ≥ N0, ∀ (B : Fin n) (η : Fin n → ℕ), Cf ρ η →
    (η B : ℝ) / n ≤ ω → ∀ l : ℕ, (l : ℝ) ≤ T * (n : ℝ) ^ 2 → Φ n B l η ≤ θ

lemma Sml.rule {Φ Ψ : (n : ℕ) → Fin n → ℕ → (Fin n → ℕ) → ℝ} (hΨ : Sml ρ T Ψ)
    (h : ∀ ε > 0, ∃ C, 0 ≤ C ∧ ∀ n, ∀ (B : Fin n) (η : Fin n → ℕ), Cf ρ η → ∀ g, 0 ≤ g →
      (∀ j : ℕ, (j : ℝ) ≤ T * (n : ℝ) ^ 2 → Ψ n B j η ≤ g) →
      ∀ l : ℕ, (l : ℝ) ≤ T * (n : ℝ) ^ 2 →
        Φ n B l η ≤ ε + C * ((η B : ℝ) / n + 1 / n + g)) : Sml ρ T Φ := by
  intro θ hθ
  obtain ⟨C, hC, h⟩ := h (θ / 4) (by positivity)
  set e := θ / (4 * (C + 1)) with he
  have he0 : 0 < e := by positivity
  have hCe : C * e ≤ θ / 4 := by
    have : (C + 1) * e = θ / 4 := by rw [he]; field_simp
    nlinarith
  obtain ⟨N1, ω, hω, h1⟩ := hΨ e he0
  obtain ⟨N2, hN2⟩ := exists_nat_gt (1 / e)
  refine ⟨max N1 N2, min ω e, lt_min hω he0, fun n hn B η hη hB l hl => ?_⟩
  have hn0 := npos B
  have h2 := h n B η hη e he0.le (fun j hj => h1 n ((le_max_left _ _).trans hn) B η hη
    (hB.trans (min_le_left _ _)) j hj) l hl
  have h3 : 1 / (n : ℝ) ≤ e := by
    have : (N2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ he0] at hN2
    nlinarith
  have h4 := hB.trans (min_le_right _ _)
  have h5 : C * ((η B : ℝ) / n + 1 / n + e) ≤ C * (e + e + e) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  linarith

lemma Sml.zero : Sml ρ T (fun _ _ _ _ => 0) := fun _ hθ =>
  ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ => hθ.le⟩

lemma Sml.add {Φ Ψ : (n : ℕ) → Fin n → ℕ → (Fin n → ℕ) → ℝ} (h1 : Sml ρ T Φ) (h2 : Sml ρ T Ψ) :
    Sml ρ T (fun n B l η => Φ n B l η + Ψ n B l η) := by
  intro θ hθ
  obtain ⟨N1, w1, hw1, h1⟩ := h1 (θ / 2) (by positivity)
  obtain ⟨N2, w2, hw2, h2⟩ := h2 (θ / 2) (by positivity)
  refine ⟨max N1 N2, min w1 w2, lt_min hw1 hw2, fun n hn B η hη hB l hl => ?_⟩
  have a1 := h1 n ((le_max_left _ _).trans hn) B η hη (hB.trans (min_le_left _ _)) l hl
  have a2 := h2 n ((le_max_right _ _).trans hn) B η hη (hB.trans (min_le_right _ _)) l hl
  linarith

lemma sml_W (hr : 0 < r) (hr' : r < 1) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) :
    Sml ρ T (fun _ B l η => Ex r B l (WW B (ini η)) η) := by
  refine Sml.zero.rule fun ε hε => ⟨T * C3 ρ, by unfold C3; positivity,
    fun n B η hη g hg _ l hl => ?_⟩
  have hn := npos B
  have hC3 : 0 ≤ C3 ρ := by unfold C3; positivity
  have h := Ex_lyap (B := B) hr hr' hη (fun _ => WW B (ini η)) (fun _ _ => 0) (a := 0)
    (c := C3 ρ) (g := 0) (T := T) le_rfl hC3 le_rfl
    (fun l _ η' H hI => by
      have := step_W (B := B) hr hr' (ini_ok hη) hI.1 hI.2.1
      simpa [St] using this)
    (fun j _ => by
      have := Ex_lin (r := r) (B := B) j 0 0 0 (fun _ _ => 0) (fun _ _ => 0) η
      simp only [zero_mul, add_zero] at this
      exact this.le) l hl
  have h0 : WW B (ini η) η 0 = 0 := by
    unfold WW
    refine Finset.sum_eq_zero fun k _ => ?_
    have : 0 ≤ ini η k := by unfold ini; positivity
    rw [sub_zero, max_eq_left this]
    unfold ini; ring
  rw [h0] at h
  have h1 : T * C3 ρ * ((η B : ℝ) / n + 1 / n + g) =
      T * C3 ρ / n + T * C3 ρ * ((η B : ℝ) / n + g) := by ring
  have h2 : 0 ≤ T * C3 ρ * ((η B : ℝ) / n + g) := by positivity
  rw [h1]
  linarith

lemma sml_E (hr : 0 < r) (hr' : r < 1) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) :
    Sml ρ T (fun _ B l η => Ex r B l (fun η' H => |EE B (ini η) η' H|) η) := by
  refine (sml_W hr hr' hρ hT).rule fun ε hε => ?_
  set e := ε / (ρ + 1) with he
  have he0 : 0 < e := by positivity
  have hρe : ρ * e ≤ ε := by
    have : (ρ + 1) * e = ε := by rw [he]; field_simp
    nlinarith
  refine ⟨ρ + ρ / e ^ 3, by positivity, fun n B η hη g hg hΨ l hl => ?_⟩
  have hn := npos B
  have h1 := Ex_mono (B := B) hr hr' hη l (φ := fun η' H => |EE B (ini η) η' H|)
    (ψ := fun η' H => ρ / e ^ 3 * WW B (ini η) η' H + 0 * WW B (ini η) η' H +
      (ini η B ^ 2 / 2 + ρ * e)) (fun η' H hI => by
      have := EE_le (B := B) (ini_ok hη) hI.1 hI.2.1 he0
      refine this.trans (le_of_eq ?_)
      ring)
  rw [Ex_lin] at h1
  have h2 : ρ / e ^ 3 * Ex r B l (WW B (ini η)) η ≤ ρ / e ^ 3 * g :=
    mul_le_mul_of_nonneg_left (hΨ l hl) (by positivity)
  have hx0 : 0 ≤ (η B : ℝ) / n := by positivity
  have hx1 := Y_le hη.1 B
  have h3 : ini η B ^ 2 / 2 ≤ ρ * ((η B : ℝ) / n) := by
    unfold ini; nlinarith
  have h4 : (ρ + ρ / e ^ 3) * ((η B : ℝ) / n + 1 / n + g) = ρ * ((η B : ℝ) / n) + ρ / e ^ 3 * g +
      (ρ * (1 / n + g) + ρ / e ^ 3 * ((η B : ℝ) / n + 1 / n)) := by ring
  have h5 : 0 ≤ ρ * (1 / n + g) + ρ / e ^ 3 * ((η B : ℝ) / n + 1 / n) := by positivity
  rw [h4]
  linarith

lemma EE_init {n : ℕ} (B : Fin n) (η : Fin n → ℕ) :
    EE B (ini η) η 0 = -(((η B : ℝ) / n) ^ 2 / 2) := by
  unfold EE comb QQ qs
  have : ∀ i, max (ini η i - 0) 0 = (η i : ℝ) / n := fun i => by
    rw [sub_zero, max_eq_left]
    · rfl
    · unfold ini; positivity
  simp only [this]; ring

lemma sml_V (hr : 0 < r) (hr' : r < 1) (hc : r / (1 - r) < ρ) (hT : 0 ≤ T) :
    Sml ρ T (fun _ B l η => Ex r B l (fun η' H => vv ρ r B (ini η) η' H ^ 2) η) := by
  have hρ : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hc.le
  refine (sml_E hr hr' hρ hT).rule fun ε hε => ?_
  have hC1 : 0 ≤ C1 ρ := by unfold C1 C0; positivity
  refine ⟨ρ * (1 + ρ) ^ 2 + T * (2 * (1 + 2 * ρ)) + T * C1 ρ, by positivity,
    fun n B η hη g hg hΨ l hl => ?_⟩
  have hn := npos B
  have h := Ex_lyap (B := B) hr hr' hη (fun _ η' H => vv ρ r B (ini η) η' H ^ 2)
    (fun η' H => |EE B (ini η) η' H|) (a := 2 * (1 + 2 * ρ)) (c := C1 ρ) (g := g) (T := T)
    (by positivity) hC1 hg
    (fun l _ η' H hI => by
      refine (step_V (B := B) hr hr' hc (ini_ok hη) hI.1 hI.2.1).trans (le_of_eq ?_)
      ring) hΨ l hl
  have hx0 : 0 ≤ (η B : ℝ) / n := by positivity
  have hx1 := Y_le hη.1 B
  have h0 : vv ρ r B (ini η) η 0 ^ 2 ≤ ρ * (1 + ρ) ^ 2 * ((η B : ℝ) / n) := by
    rw [vv_eq, EE_init]
    unfold al
    rw [AF_zero]
    set y := (η B : ℝ) / n
    have e1 : 0 ≤ y - 0 - (1 - r) * -(y ^ 2 / 2) := by
      have : 0 ≤ (1 - r) * (y ^ 2 / 2) := mul_nonneg (by linarith) (by positivity)
      linarith
    have e2 : y - 0 - (1 - r) * -(y ^ 2 / 2) ≤ y * (1 + ρ) := by
      have : (1 - r) * (y ^ 2 / 2) ≤ 1 * (y ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
    calc _ ≤ (y * (1 + ρ)) ^ 2 := pow_le_pow_left₀ e1 e2 2
      _ = y * (y * (1 + ρ) ^ 2) := by ring
      _ ≤ ρ * (y * (1 + ρ) ^ 2) := mul_le_mul_of_nonneg_right hx1 (by positivity)
      _ = _ := by ring
  have k1 : 0 ≤ ρ * (1 + ρ) ^ 2 * (1 / n + g) := by positivity
  have k2 : 0 ≤ T * (2 * (1 + 2 * ρ)) * ((η B : ℝ) / n + 1 / n) := by positivity
  have k3 : 0 ≤ T * C1 ρ * ((η B : ℝ) / n + g) := by positivity
  have k4 : (ρ * (1 + ρ) ^ 2 + T * (2 * (1 + 2 * ρ)) + T * C1 ρ) * ((η B : ℝ) / n + 1 / n + g) =
      ρ * (1 + ρ) ^ 2 * ((η B : ℝ) / n) + T * (2 * (1 + 2 * ρ) * g) + T * C1 ρ / n +
      (ρ * (1 + ρ) ^ 2 * (1 / n + g) + T * (2 * (1 + 2 * ρ)) * ((η B : ℝ) / n + 1 / n) +
        T * C1 ρ * ((η B : ℝ) / n + g)) := by ring
  rw [k4]
  linarith

lemma sml_A (hr : 0 < r) (hr' : r < 1) (hc : r / (1 - r) < ρ) (hT : 0 ≤ T) :
    Sml ρ T (fun _ B l η => Ex r B l (fun η' H => |al ρ r B (ini η) η' H|) η) := by
  have hρ : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hc.le
  refine ((sml_V hr hr' hc hT).add (sml_E hr hr' hρ hT)).rule fun ε hε => ?_
  refine ⟨2 / ε + ρ ^ 2 / ε, by positivity, fun n B η hη g hg hΨ l hl => ?_⟩
  have hn := npos B
  have h1 := Ex_mono (B := B) hr hr' hη l (φ := fun η' H => |al ρ r B (ini η) η' H|)
    (ψ := fun η' H => 2 / ε * vv ρ r B (ini η) η' H ^ 2 + ρ ^ 2 / ε * |EE B (ini η) η' H| + ε)
    (fun η' H hI => by
      have e1 := EE_abs (B := B) (ini_ok hη) hI.1 hI.2.1
      have e2 := vv_eq (ρ := ρ) (r := r) (B := B) (η := η') (x := ini η) H
      set A := al ρ r B (ini η) η' H
      set E := EE B (ini η) η' H
      set V := vv ρ r B (ini η) η' H
      have e3 : A = V + (1 - r) * E := by linarith
      have e4 : A ^ 2 ≤ 2 * V ^ 2 + ρ ^ 2 * |E| := by
        have f1 : ((1 - r) * E) ^ 2 ≤ E ^ 2 := by
          rw [mul_pow]
          have : (1 - r) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          nlinarith [sq_nonneg E]
        have f2 : E ^ 2 ≤ ρ ^ 2 / 2 * |E| := by
          rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right e1 (abs_nonneg _)
        rw [e3]
        nlinarith [sq_nonneg (V - (1 - r) * E)]
      have e5 : |A| ≤ ε + A ^ 2 / ε := by
        rw [← sq_abs]
        have : |A| ≤ (ε ^ 2 + |A| ^ 2) / ε := by
          rw [le_div_iff₀ hε]; nlinarith [sq_nonneg (|A| - ε), abs_nonneg A]
        refine this.trans (le_of_eq ?_)
        field_simp
      have e6 : A ^ 2 / ε ≤ (2 * V ^ 2 + ρ ^ 2 * |E|) / ε := div_le_div_of_nonneg_right e4 hε.le
      have e7 : (2 * V ^ 2 + ρ ^ 2 * |E|) / ε = 2 / ε * V ^ 2 + ρ ^ 2 / ε * |E| := by ring
      linarith)
  rw [Ex_lin] at h1
  have hs := hΨ l hl
  have p1 : 0 ≤ Ex r B l (fun η' H => vv ρ r B (ini η) η' H ^ 2) η := by
    have := Ex_mono (B := B) hr hr' hη l (φ := fun η' H => 0 * |EE B (ini η) η' H| +
      0 * |EE B (ini η) η' H| + 0) (ψ := fun η' H => vv ρ r B (ini η) η' H ^ 2)
      (fun η' H _ => by simp; positivity)
    rw [Ex_lin] at this; simpa using this
  have p2 : 0 ≤ Ex r B l (fun η' H => |EE B (ini η) η' H|) η := by
    have := Ex_mono (B := B) hr hr' hη l (φ := fun η' H => 0 * |EE B (ini η) η' H| +
      0 * |EE B (ini η) η' H| + 0) (ψ := fun η' H => |EE B (ini η) η' H|)
      (fun η' H _ => by simp)
    rw [Ex_lin] at this; simpa using this
  have q1 : 2 / ε * Ex r B l (fun η' H => vv ρ r B (ini η) η' H ^ 2) η ≤ 2 / ε * g :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q2 : ρ ^ 2 / ε * Ex r B l (fun η' H => |EE B (ini η) η' H|) η ≤ ρ ^ 2 / ε * g :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have q3 : (2 / ε + ρ ^ 2 / ε) * ((η B : ℝ) / n + 1 / n + g) = 2 / ε * g + ρ ^ 2 / ε * g +
      (2 / ε + ρ ^ 2 / ε) * ((η B : ℝ) / n + 1 / n) := by ring
  have q4 : 0 ≤ (2 / ε + ρ ^ 2 / ε) * ((η B : ℝ) / n + 1 / n) := by positivity
  rw [q3]
  linarith

lemma sml_T (hr : 0 < r) (hr' : r < 1) (hc : r / (1 - r) < ρ) (hT : 0 ≤ T) :
    Sml ρ T (fun _ B l η => Ex r B l (fun η' H => th ρ r B (ini η) l η' H ^ 2) η) := by
  have hρ : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hc.le
  refine (sml_A hr hr' hc hT).rule fun ε hε => ?_
  set K := (1 + ρ) * T + T + ρ ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hC2 : 0 ≤ C2 ρ K := by unfold C2 C0; positivity
  refine ⟨ρ ^ 3 + T * (2 * K) + T * C2 ρ K, by positivity, fun n B η hη g hg hΨ l hl => ?_⟩
  have hn := npos B
  have h := Ex_lyap (B := B) hr hr' hη (fun l η' H => th ρ r B (ini η) l η' H ^ 2)
    (fun η' H => |al ρ r B (ini η) η' H|) (a := 2 * K) (c := C2 ρ K) (g := g) (T := T)
    (by positivity) hC2 hg
    (fun l hl η' H hI => by
      have hF := fx_fl (ini_ok hη)
      have hKb : |th ρ r B (ini η) l η' H| ≤ K := by
        rw [th_eq]
        have s1 := SF_upper hr' hF le_rfl hI.2.1
        have s2 := SF_lower hr hr' hF le_rfl hI.2.1
        rw [SF_zero] at s1 s2
        have s3 : (l : ℝ) / (n : ℝ) ^ 2 ≤ T := by rwa [div_le_iff₀ (by positivity)]
        have s4 : (0 : ℝ) ≤ (l : ℝ) / (n : ℝ) ^ 2 := by positivity
        have s5 : (1 + ρ) * (H - 0) ≤ (1 + ρ) * T :=
          mul_le_mul_of_nonneg_left (by linarith [hI.2.2]) (by linarith)
        obtain ⟨s6, s7⟩ := abs_le.1 (EE_abs (B := B) (ini_ok hη) hI.1 hI.2.1)
        have s8 : 0 ≤ (1 + ρ) * T := by positivity
        have s9 := sq_nonneg ρ
        have := hI.2.1
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine (step_T (B := B) hr hr' (ini_ok hη) hI.1 hI.2.1 l hKb).trans (le_of_eq ?_)
      ring) hΨ l hl
  have hx0 : 0 ≤ (η B : ℝ) / n := by positivity
  have hx1 := Y_le hη.1 B
  have h0 : th ρ r B (ini η) 0 η 0 ^ 2 ≤ ρ ^ 3 * ((η B : ℝ) / n) := by
    rw [th_eq, EE_init, SF_zero]
    set y := (η B : ℝ) / n
    have e1 : (0 - ((0 : ℕ) : ℝ) / (n : ℝ) ^ 2 + -(y ^ 2 / 2)) ^ 2 = y ^ 3 * y / 4 := by
      simp; ring
    rw [e1]
    have e2 : y ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ hx0 hx1 3
    have e3 : y ^ 3 * y ≤ ρ ^ 3 * y := mul_le_mul_of_nonneg_right e2 hx0
    have e4 : 0 ≤ y ^ 3 * y := by positivity
    linarith
  have k1 : 0 ≤ ρ ^ 3 * (1 / n + g) := by positivity
  have k2 : 0 ≤ T * (2 * K) * ((η B : ℝ) / n + 1 / n) := by positivity
  have k3 : 0 ≤ T * C2 ρ K * ((η B : ℝ) / n + g) := by positivity
  have k4 : (ρ ^ 3 + T * (2 * K) + T * C2 ρ K) * ((η B : ℝ) / n + 1 / n + g) =
      ρ ^ 3 * ((η B : ℝ) / n) + T * (2 * K * g) + T * C2 ρ K / n +
      (ρ ^ 3 * (1 / n + g) + T * (2 * K) * ((η B : ℝ) / n + 1 / n) +
        T * C2 ρ K * ((η B : ℝ) / n + g)) := by ring
  rw [k4]
  linarith

/-- closeness of the particle system to the fluid at time `l / n²` -/
def Good (ρ r : ℝ) {n : ℕ} (B : Fin n) (x : Fin n → ℝ) (ε : ℝ) (l : ℕ) (η : Fin n → ℕ) (H : ℝ) :
    Prop := |al ρ r B x η H| ≤ ε ∧ |SF ρ r (fx x) H - l / (n : ℝ) ^ 2| ≤ ε ∧
      ∀ k, k ≠ B → |(η k : ℝ) / n - max (x k - H) 0| ≤ ε

/-- the particle system follows the fluid with high probability, uniformly in the start -/
lemma sml_bad (hr : 0 < r) (hr' : r < 1) (hc : r / (1 - r) < ρ) (hT : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    Sml ρ T (fun _ B l η => Ex r B l (fun η' H =>
      if Good ρ r B (ini η) ε l η' H then 0 else 1) η) := by
  have hρ : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hc.le
  refine (((sml_A hr hr' hc hT).add (sml_T hr hr' hc hT)).add
    ((sml_E hr hr' hρ hT).add (sml_W hr hr' hρ hT))).rule fun e he => ?_
  set C := 1 / ε + 2 / ε ^ 2 + ρ ^ 2 / ε ^ 2 + 1 / ε ^ 4 with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun n B η hη g hg hΨ l hl => ?_⟩
  have hn := npos B
  have h1 := Ex_mono (B := B) hr hr' hη l
    (φ := fun η' H => if Good ρ r B (ini η) ε l η' H then 0 else 1)
    (ψ := fun η' H => C * (fun η' H => 1 * |al ρ r B (ini η) η' H| +
        1 * th ρ r B (ini η) l η' H ^ 2 + 0) η' H +
      C * (fun η' H => 1 * |EE B (ini η) η' H| + 1 * WW B (ini η) η' H + 0) η' H + 0)
    (fun η' H hI => by
      have w0 := WW_nonneg (B := B) (x := ini η) (η := η') H
      have a0 := abs_nonneg (al ρ r B (ini η) η' H)
      have t0 := sq_nonneg (th ρ r B (ini η) l η' H)
      have e0 := abs_nonneg (EE B (ini η) η' H)
      have c1 : 1 / ε ≤ C := by
        have : 0 ≤ 2 / ε ^ 2 + ρ ^ 2 / ε ^ 2 + 1 / ε ^ 4 := by positivity
        rw [hC]; linarith
      have c2 : 2 / ε ^ 2 ≤ C := by
        have : 0 ≤ 1 / ε + ρ ^ 2 / ε ^ 2 + 1 / ε ^ 4 := by positivity
        rw [hC]; linarith
      have c3 : ρ ^ 2 / ε ^ 2 ≤ C := by
        have : 0 ≤ 1 / ε + 2 / ε ^ 2 + 1 / ε ^ 4 := by positivity
        rw [hC]; linarith
      have c4 : 1 / ε ^ 4 ≤ C := by
        have : 0 ≤ 1 / ε + 2 / ε ^ 2 + ρ ^ 2 / ε ^ 2 := by positivity
        rw [hC]; linarith
      have m1 := mul_nonneg hC0 a0
      have m2 := mul_nonneg hC0 t0
      have m3 := mul_nonneg hC0 e0
      have m4 := mul_nonneg hC0 w0
      simp only
      split_ifs with hG
      · linarith
      · unfold Good at hG
        by_cases g1 : |al ρ r B (ini η) η' H| ≤ ε
        · by_cases g2 : |SF ρ r (fx (ini η)) H - l / (n : ℝ) ^ 2| ≤ ε
          · have g3 : ∃ k, k ≠ B ∧ ε < |(η' k : ℝ) / n - max (ini η k - H) 0| := by
              by_contra hall
              push Not at hall
              exact hG ⟨g1, g2, hall⟩
            obtain ⟨k, hk, hk'⟩ := g3
            have q1 := WW_site (B := B) (x := ini η) (η := η') (H := H) hk
            have q2 : ε ^ 4 ≤ ((η' k : ℝ) / n - max (ini η k - H) 0) ^ 4 := by
              have := pow_le_pow_left₀ hε.le hk'.le 4
              rwa [(by decide : Even 4).pow_abs] at this
            have q3 : 1 ≤ 1 / ε ^ 4 * WW B (ini η) η' H := by
              rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith
            have := mul_le_mul_of_nonneg_right c4 w0
            linarith
          · push Not at g2
            have q0 := th_eq (ρ := ρ) (r := r) (B := B) (η := η') (x := ini η) l H
            have q1 := EE_abs (B := B) (ini_ok hη) hI.1 hI.2.1
            set S := SF ρ r (fx (ini η)) H - l / (n : ℝ) ^ 2
            set E := EE B (ini η) η' H
            set Θ := th ρ r B (ini η) l η' H
            have q2 : ε ^ 2 ≤ S ^ 2 := by
              rw [← sq_abs S]; exact pow_le_pow_left₀ hε.le g2.le 2
            have q3 : E ^ 2 ≤ ρ ^ 2 / 2 * |E| := by
              rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right q1 (abs_nonneg _)
            have q4 : S ^ 2 ≤ 2 * Θ ^ 2 + ρ ^ 2 * |E| := by
              have : S = Θ - E := by linarith
              rw [this]; nlinarith [sq_nonneg (Θ + E)]
            have q5 : 1 ≤ 2 / ε ^ 2 * Θ ^ 2 + ρ ^ 2 / ε ^ 2 * |E| := by
              have : 2 / ε ^ 2 * Θ ^ 2 + ρ ^ 2 / ε ^ 2 * |E| =
                (2 * Θ ^ 2 + ρ ^ 2 * |E|) / ε ^ 2 := by ring
              rw [this, le_div_iff₀ (by positivity)]; linarith
            have q6 := mul_le_mul_of_nonneg_right c2 t0
            have q7 := mul_le_mul_of_nonneg_right c3 e0
            linarith
        · push Not at g1
          have q3 : 1 ≤ 1 / ε * |al ρ r B (ini η) η' H| := by
            rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith
          have := mul_le_mul_of_nonneg_right c1 a0
          linarith)
  rw [Ex_lin, Ex_lin, Ex_lin] at h1
  have h2 := hΨ l hl
  have h3 := mul_le_mul_of_nonneg_left h2 hC0
  have h4 : 0 ≤ C * ((η B : ℝ) / n + 1 / n) := by positivity
  linarith

end Small

/-! ### Part H: from one reset interval to the stationary law -/

section Approx
variable {ρ r T : ℝ}

/-- uniform continuity on the profile space in terms of coordinate errors -/
lemma unif_space {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ markedSpace ρ, ∀ w ∈ markedSpace ρ, |z.1 - w.1| ≤ δ →
      (∀ k, |z.2 k - w.2 k| ≤ δ) → |f z - f w| ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  choose z hz w hw h1 h2 h3 using fun m : ℕ => hcon _ (hpos m)
  obtain ⟨a, ha, φ, hφ, hza⟩ := (space_compact ρ).tendsto_subseq hz
  have hd : Tendsto (fun m => 1 / (((φ m : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hsq : ∀ u v : ℕ → ℝ, ∀ c : ℝ, Tendsto u atTop (𝓝 c) →
      (∀ m, |u m - v m| ≤ 1 / (((φ m : ℕ) : ℝ) + 1)) → Tendsto v atTop (𝓝 c) := by
    intro u v c hu huv
    have : Tendsto (fun m => u m - v m) atTop (𝓝 0) := squeeze_zero_norm huv hd
    simpa using hu.sub this
  have hwa : Tendsto (w ∘ φ) atTop (𝓝 a) := by
    refine Prod.tendsto_iff _ _ |>.2 ⟨?_, tendsto_pi_nhds.2 fun k => ?_⟩
    · exact hsq _ _ _ ((continuous_fst.tendsto a).comp hza) fun m => h1 (φ m)
    · have : Tendsto (fun m => (z (φ m)).2 k) atTop (𝓝 (a.2 k)) :=
        (((continuous_apply k).comp continuous_snd).tendsto a).comp hza
      exact hsq _ _ _ this fun m => h2 (φ m) k
  have t1 : Tendsto (fun m => f (z (φ m))) atTop (𝓝 (f a)) :=
    (hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hza, Eventually.of_forall fun m => hz _⟩)
  have t2 : Tendsto (fun m => f (w (φ m))) atTop (𝓝 (f a)) :=
    (hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hwa, Eventually.of_forall fun m => hw _⟩)
  have t3 := (t1.sub t2).abs
  rw [sub_self, abs_zero] at t3
  obtain ⟨m, hm⟩ := (t3.eventually_lt_const hε).exists
  exact absurd (h3 (φ m)) (not_lt.2 hm.le)

lemma Cf_states {n : ℕ} (hρ : 0 ≤ ρ) {s : State n} (hs : s ∈ states ρ n) : Cf ρ s.1 := by
  have hn := npos s.2
  refine ⟨scaled_sum hρ hs, ?_⟩
  rw [← Finset.sum_div, ← Nat.cast_sum, mem_states.1 hs]
  have := (Nat.lt_floor_add_one (ρ * (n : ℝ))).le
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn]
  exact this

lemma Fz_observe {n : ℕ} (s : State n) : Fz (observe s) = fx (ini s.1) := by
  funext u
  unfold Fz fx
  rw [oldMass_observe s (le_max_right u 0)]
  rfl

/-- a good particle state is close to the fluid profile -/
lemma good_close (hr : 0 < r) (hr' : r < 1) {n : ℕ} {s : State n}
    (hs : ∑ i, (s.1 i : ℝ) / n ≤ ρ) {B : Fin n} {ε H : ℝ} (hε : 0 < ε) (hB : (s.1 B : ℝ) / n ≤ ε)
    {l : ℕ} {η : Fin n → ℕ} (hH : 0 ≤ H) (hG : Good ρ r B (ini s.1) ε l η H) :
    |(observe (η, B)).1 - (epoch ρ r (observe s) (l / (n : ℝ) ^ 2)).1| ≤ (2 + ρ) * ε ∧
    ∀ k, |(observe (η, B)).2 k - (epoch ρ r (observe s) (l / (n : ℝ) ^ 2)).2 k| ≤ (2 + ρ) * ε := by
  have hz := observe_mem' hs
  have hρ : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun i _ => by positivity) hs
  have ht : (0 : ℝ) ≤ l / (n : ℝ) ^ 2 := by positivity
  have hF := Fz_fl hz
  obtain ⟨d0, _, d2⟩ := drain_spec hr hr' hz ht
  obtain ⟨g1, g2, g3⟩ := hG
  rw [← Fz_observe] at g2
  unfold al at g1
  rw [← Fz_observe] at g1
  set d := drain ρ r (observe s) (l / (n : ℝ) ^ 2) with hd
  have hHd : |H - d| ≤ ε := by
    refine le_trans ?_ g2
    conv_rhs => rw [← d2]
    rcases le_total H d with h | h
    · have := SF_lower hr hr' hF hH h
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm]
      exact this.trans (le_abs_self _)
    · have := SF_lower hr hr' hF d0 h
      rw [abs_of_nonneg (by linarith)]
      exact this.trans (le_abs_self _)
  constructor
  · rw [epoch_fst hr hr' hz ht, observe_eq, ← hd]
    simp only
    have hA : |AF ρ r (Fz (observe s)) H - AF ρ r (Fz (observe s)) d| ≤ ρ * ε := by
      rcases le_total H d with h | h
      · rw [abs_sub_comm]
        refine (AF_lip hr hr' hF hρ hH h).trans (mul_le_mul_of_nonneg_left ?_ hρ)
        rw [abs_sub_comm] at hHd
        exact (le_abs_self _).trans hHd
      · exact (AF_lip hr hr' hF hρ d0 h).trans
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hHd) hρ)
    have e : (η B : ℝ) / n - AF ρ r (Fz (observe s)) d = ((η B : ℝ) / n -
        AF ρ r (Fz (observe s)) H) + (AF ρ r (Fz (observe s)) H - AF ρ r (Fz (observe s)) d) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add g1 hA).trans ?_)
    nlinarith
  · intro k
    rw [epoch_snd, ← hd, ranks_observe, ranked_eq, rk_shift _ d0, observe_eq]
    simp only
    have h2 : |rk (fun i => if i = B then 0 else (η i : ℝ) / n) k -
        rk (fun i => max ((s.1 i : ℝ) / n - d) 0) k| ≤ 2 * ε := by
      apply rk_abs_sub (by linarith)
      intro i
      by_cases hi : i = B
      · subst hi
        have h0 : 0 ≤ (s.1 i : ℝ) / n := by positivity
        have h1 : max ((s.1 i : ℝ) / n - d) 0 ≤ (s.1 i : ℝ) / n := max_le (by linarith) h0
        simp only [ite_true]
        rw [zero_sub, abs_neg, abs_of_nonneg (le_max_right _ _)]
        linarith
      · simp only [hi, ite_false]
        have h1 := g3 i hi
        have h3 : |max (ini s.1 i - H) 0 - max ((s.1 i : ℝ) / n - d) 0| ≤ ε := by
          refine (abs_max_sub_max_le_abs _ _ _).trans (le_trans (le_of_eq ?_) hHd)
          unfold ini
          rw [← abs_neg]; congr 1; ring
        have e : (η i : ℝ) / n - max ((s.1 i : ℝ) / n - d) 0 = ((η i : ℝ) / n -
          max (ini s.1 i - H) 0) + (max (ini s.1 i - H) 0 - max ((s.1 i : ℝ) / n - d) 0) := by ring
        rw [e]
        exact (abs_add_le _ _).trans (by linarith)
    refine h2.trans ?_
    nlinarith

lemma Ex_abs (hr : 0 < r) (hr' : r < 1) {n : ℕ} {B : Fin n} {η : Fin n → ℕ} (hη : Cf ρ η) (l : ℕ)
    {φ ψ : (Fin n → ℕ) → ℝ → ℝ} {c e K : ℝ}
    (h : ∀ η H, Inv ρ l η H → |φ η H - c| ≤ e + K * ψ η H) :
    |Ex r B l φ η - c| ≤ e + K * Ex r B l ψ η := by
  have h1 := Ex_mono (B := B) hr hr' hη l (φ := φ) (ψ := fun η H => K * ψ η H + 0 * ψ η H + (c + e))
    (fun η' H hI => by linarith [(abs_le.1 (h η' H hI)).2])
  have h2 := Ex_mono (B := B) hr hr' hη l (φ := fun η H => (-K) * ψ η H + 0 * ψ η H + (c - e))
    (ψ := φ) (fun η' H hI => by linarith [(abs_le.1 (h η' H hI)).1])
  rw [Ex_lin] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- uniform approximation of one reset interval -/
lemma particle_approx (hr : 0 < r) (hr' : r < 1) (hc : r / (1 - r) < ρ) (hT : 0 ≤ T)
    {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ N0 : ℕ, ∀ n ≥ N0, ∀ s ∈ states ρ n, ∀ l : ℕ, (l : ℝ) ≤ T * (n : ℝ) ^ 2 →
      |(∑ j, Ex r j l (fun η' _ => f (observe (η', j))) s.1) / n -
        f (epoch ρ r (observe s) (l / (n : ℝ) ^ 2))| ≤ θ := by
  have hρ : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hc.le
  obtain ⟨M, hM0, hM⟩ := cont_bounds hf
  obtain ⟨δ, hδ, hu⟩ := unif_space hf (by positivity : 0 < θ / 4)
  set ε := δ / (2 + ρ) with hε
  have hε0 : 0 < ε := by positivity
  have hεδ : (2 + ρ) * ε = δ := by rw [hε]; field_simp
  obtain ⟨N1, ω, hω, hbad⟩ := sml_bad hr hr' hc hT hε0 (θ / (8 * (M + 1))) (by positivity)
  set w := min ω ε with hw
  have hw0 : 0 < w := lt_min hω hε0
  obtain ⟨N2, hN2⟩ := exists_nat_gt (4 * M * ρ / (w * θ))
  refine ⟨max N1 N2, fun n hn s hs l hl => ?_⟩
  have hn0 := npos s.2
  have hCf := Cf_states hρ hs
  have hz := observe_mem' (s := s) hCf.1
  have ht : (0 : ℝ) ≤ l / (n : ℝ) ^ 2 := by positivity
  set c := f (epoch ρ r (observe s) (l / (n : ℝ) ^ 2)) with hcdef
  have hcM : |c| ≤ M := hM _ (epoch_mem hr hr' hz ht)
  have hobs : ∀ (j : Fin n) η' H, Inv ρ l η' H → |f (observe (η', j)) - c| ≤ 2 * M := by
    intro j η' H hI
    have := hM _ (observe_mem' (s := (η', j)) hI.1.1)
    exact (abs_sub _ _).trans (by linarith)
  have hj : ∀ j : Fin n, |Ex r j l (fun η' _ => f (observe (η', j))) s.1 - c| ≤
      θ / 2 + 2 * M / w * ((s.1 j : ℝ) / n) := by
    intro j
    have hx0 : 0 ≤ (s.1 j : ℝ) / n := by positivity
    by_cases hjw : (s.1 j : ℝ) / n ≤ w
    · have h1 := Ex_abs (B := j) hr hr' hCf l (φ := fun η' _ => f (observe (η', j)))
        (ψ := fun η' H => if Good ρ r j (ini s.1) ε l η' H then 0 else 1) (c := c) (e := θ / 4)
        (K := 2 * M) (fun η' H hI => by
          split_ifs with hG
          · rw [mul_zero, add_zero]
            obtain ⟨a1, a2⟩ := good_close hr hr' hCf.1 hε0 (hjw.trans (min_le_right _ _)) hI.2.1 hG
            rw [hεδ] at a1 a2
            exact hu _ (observe_mem' (s := (η', j)) hI.1.1) _ (epoch_mem hr hr' hz ht) a1 a2
          · have := hobs j η' H hI
            linarith)
      have h2 := hbad n ((le_max_left _ _).trans hn) j s.1 hCf (hjw.trans (min_le_left _ _)) l hl
      have h3 : 2 * M * (θ / (8 * (M + 1))) ≤ θ / 4 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * M)
      have h5 : 0 ≤ 2 * M / w * ((s.1 j : ℝ) / n) := by positivity
      linarith
    · push Not at hjw
      have h1 := Ex_abs (B := j) hr hr' hCf l (φ := fun η' _ => f (observe (η', j)))
        (ψ := fun η' _ => f (observe (η', j))) (c := c) (e := 2 * M) (K := 0)
        (fun η' H hI => by rw [zero_mul, add_zero]; exact hobs j η' H hI)
      rw [zero_mul, add_zero] at h1
      have h2 : 2 * M ≤ 2 * M / w * ((s.1 j : ℝ) / n) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
        exact mul_le_mul_of_nonneg_left hjw.le (by positivity)
      linarith
  have e1 : (∑ j, Ex r j l (fun η' _ => f (observe (η', j))) s.1) / n - c =
      (∑ j, (Ex r j l (fun η' _ => f (observe (η', j))) s.1 - c)) / n := by
    rw [Finset.sum_sub_distrib]
    simp
    field_simp
  rw [e1, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hj j).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : 2 * M / w * ∑ j, (s.1 j : ℝ) / n ≤ 2 * M / w * ρ :=
    mul_le_mul_of_nonneg_left hCf.1 (by positivity)
  have h2 : 2 * M / w * ρ ≤ θ / 2 * n := by
    have : (N2 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
    have h3 := hN2.le.trans this
    rw [div_le_iff₀ (by positivity)] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hw0]
    nlinarith
  have h3 : ∑ _j : Fin n, θ / 2 = n * (θ / 2) := by simp
  rw [h3]
  linarith

end Approx

section Resolvent
variable {ρ r L T : ℝ}

/-! #### geometric against exponential durations -/

lemma pow_diff {a α : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (k : ℕ) :
    |a ^ k - α ^ k| ≤ k * |a - α| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - α ^ (k + 1) = a * (a ^ k - α ^ k) + (a - α) * α ^ k := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (pow_nonneg hα k)]
    have h1 : a * |a ^ k - α ^ k| ≤ 1 * (k * |a - α|) :=
      mul_le_mul ha' ih (abs_nonneg _) zero_le_one
    have h2 : |a - α| * α ^ k ≤ |a - α| * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hα hα') (abs_nonneg _)
    push_cast
    linarith

lemma geo_diff {a α : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hα : 0 ≤ α) (hα' : α ≤ 1) (J : ℕ)
    {g : ℕ → ℝ} {M : ℝ} (hM : ∀ k, |g k| ≤ M) :
    |∑ k ∈ Finset.range J, (1 - a) * a ^ k * g k - ∑ k ∈ Finset.range J, (1 - α) * α ^ k * g k| ≤
      M * (J * |a - α| * ((1 - a) * J + 1)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ Finset.range J, |(1 - a) * a ^ k * g k - (1 - α) * α ^ k * g k| ≤
      |a - α| * ((1 - a) * J + 1) * M := by
    intro k hk
    have hkJ : (k : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.1 hk).le
    have e : (1 - a) * a ^ k * g k - (1 - α) * α ^ k * g k =
        ((1 - a) * (a ^ k - α ^ k) - (a - α) * α ^ k) * g k := by ring
    rw [e, abs_mul]
    refine mul_le_mul ?_ (hM k) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by linarith) (by positivity)) zero_le_one))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a), abs_of_nonneg (pow_nonneg hα k)]
    have h1 : (1 - a) * |a ^ k - α ^ k| ≤ (1 - a) * (J * |a - α|) :=
      mul_le_mul_of_nonneg_left ((pow_diff ha ha' hα hα' k).trans
        (mul_le_mul_of_nonneg_right hkJ (abs_nonneg _))) (by linarith)
    have h2 : |a - α| * α ^ k ≤ |a - α| * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hα hα') (abs_nonneg _)
    linarith
  refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
  simp; ring

lemma geo_sum (a : ℝ) (J : ℕ) : ∑ k ∈ Finset.range J, (1 - a) * a ^ k = 1 - a ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; ring

/-- Riemann sum for the exponential average -/
lemma geo_approx (hL : 0 < L) {h ε M : ℝ} (hh : 0 < h) (hε : 0 ≤ ε) {g : ℝ → ℝ}
    (hg : Integrable g (eL L)) (hM : ∀ t, 0 ≤ t → |g t| ≤ M) (J : ℕ)
    (hc : ∀ k < J, ∀ t, k * h ≤ t → t < (k + 1) * h → |g t - g (k * h)| ≤ ε) :
    |∫ t, g t ∂(eL L) - ∑ k ∈ Finset.range J, (1 - Real.exp (-(L * h))) *
      Real.exp (-(L * h)) ^ k * g (k * h)| ≤ ε + M * Real.exp (-(L * h)) ^ J := by
  have := eL_prob hL
  set α := Real.exp (-(L * h)) with hα
  have hα0 : 0 ≤ α := (Real.exp_pos _).le
  have hα1 : α ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hpow : ∀ k : ℕ, (eL L).real (Set.Ici (k * h)) = α ^ k := by
    intro k
    rw [eL_real_Ici hL (by positivity), hα, ← Real.exp_nat_mul]
    congr 1; ring
  let I : ℕ → ℝ := fun k => ∫ t in Set.Ici (k * h), g t ∂(eL L)
  have hI0 : I 0 = ∫ t, g t ∂(eL L) := by
    have : (eL L).restrict (Set.Ici (((0 : ℕ) : ℝ) * h)) = eL L := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [eL_ae_nonneg L] with t ht
      simpa using ht
    simp only [I]
    rw [this]
  have hIJ : |I J| ≤ M * α ^ J := by
    have := norm_setIntegral_le_of_norm_le_const (μ := eL L) (s := Set.Ici ((J : ℝ) * h))
      (f := g) (C := M) (measure_lt_top _ _) (fun t ht => hM t (le_trans (by positivity) ht))
    rwa [hpow, Real.norm_eq_abs] at this
  have hstep : ∀ k < J, |(I k - I (k + 1)) - (1 - α) * α ^ k * g (k * h)| ≤ ε * ((1 - α) * α ^ k) := by
    intro k hk
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith
    have hun : Set.Ici ((k : ℝ) * h) = Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ∪
        Set.Ici (((k + 1 : ℕ) : ℝ) * h) := (Set.Ico_union_Ici_eq_Ici hle).symm
    have hdis : Disjoint (Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h))
        (Set.Ici (((k + 1 : ℕ) : ℝ) * h)) :=
      Set.disjoint_left.2 fun t h1 h2 => absurd h1.2 (not_lt.2 h2)
    have hmass : (eL L).real (Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) = (1 - α) * α ^ k := by
      have h1 := hpow k
      have h2 := hpow (k + 1)
      rw [hun, measureReal_union hdis measurableSet_Ici, h2] at h1
      rw [pow_succ] at h1
      linarith
    have hIk : I k - I (k + 1) =
        ∫ t in Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), g t ∂(eL L) := by
      simp only [I]
      rw [hun, setIntegral_union hdis measurableSet_Ici hg.integrableOn hg.integrableOn]
      ring
    have hsub : I k - I (k + 1) - (1 - α) * α ^ k * g (k * h) =
        ∫ t in Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h), (g t - g (k * h)) ∂(eL L) := by
      rw [integral_sub hg.integrableOn (integrable_const _), integral_const,
        measureReal_restrict_apply_univ, hmass, smul_eq_mul, hIk]
    rw [hsub, ← hmass, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const
      (s := Set.Ico ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h)) (measure_lt_top _ _) fun t ht => ?_
    have h1 : t < ((k + 1 : ℕ) : ℝ) * h := ht.2
    push_cast at h1
    exact hc k hk t ht.1 h1
  have htel : ∑ k ∈ Finset.range J, (I k - I (k + 1)) = I 0 - I J := Finset.sum_range_sub' I J
  have e : ∫ t, g t ∂(eL L) - ∑ k ∈ Finset.range J, (1 - α) * α ^ k * g (k * h) =
      ∑ k ∈ Finset.range J, ((I k - I (k + 1)) - (1 - α) * α ^ k * g (k * h)) + I J := by
    rw [Finset.sum_sub_distrib, htel, hI0]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ hIJ)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk)).trans ?_)
  rw [← Finset.mul_sum, geo_sum]
  have := pow_nonneg hα0 J
  nlinarith

/-! #### the stationary equation at resets -/

section Finite
variable {n : ℕ} {μ : ℝ} {w : State n → ℝ}

def wavg (ρ : ℝ) (w f : State n → ℝ) : ℝ := ∑ s ∈ states ρ n, w s * f s
def Pop (r : ℝ) (f : State n → ℝ) (s : State n) : ℝ := Av r s.2 (fun η' => f (η', s.2)) s.1
def Uop (f : State n → ℝ) (s : State n) : ℝ := (∑ j, f (s.1, j)) / n

def an (n : ℕ) (μ : ℝ) : ℝ := ((n : ℝ) ^ 2 / (n - 1)) / ((n : ℝ) ^ 2 / (n - 1) + μ)

lemma an_mem (hn : 2 ≤ n) (hμ : 0 < μ) : 0 ≤ an n μ ∧ an n μ ≤ 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 < (n : ℝ) ^ 2 / (n - 1) := div_pos (by positivity) (by linarith)
  unfold an
  exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

lemma gen_split (hn : 2 ≤ n) (f : State n → ℝ) (s : State n) :
    generator r μ f s = (n : ℝ) ^ 2 / (n - 1) * (Pop r f s - f s) + μ * (Uop f s - f s) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold generator Pop Uop Av
  have e1 : ∑ i : Fin n, ((if i = s.2 then r else 1) / ((n : ℝ) - 1)) *
      (∑ j : Fin n, (f (transfer s.1 i j, s.2) - f s)) =
      (∑ i, ∑ j, uu r s.2 i * (f (transfer s.1 i j, s.2) - f s)) / ((n : ℝ) - 1) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; unfold uu; ring
  have e2 : ∑ j : Fin n, (f (s.1, j) - f s) = ∑ j, f (s.1, j) - n * f s := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e1, e2]
  field_simp
  ring

lemma wavg_step (hn : 2 ≤ n) (hμ : 0 < μ) (hw : FiniteStationary ρ r μ w) (f : State n → ℝ) :
    wavg ρ w f = an n μ * wavg ρ w (Pop r f) + (1 - an n μ) * wavg ρ w (Uop f) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC : 0 < (n : ℝ) ^ 2 / (n - 1) := div_pos (by positivity) (by linarith)
  have h := hw.2.2.2 f
  simp only [gen_split hn] at h
  set C := (n : ℝ) ^ 2 / (n - 1) with hCdef
  have h2 : C * (wavg ρ w (Pop r f) - wavg ρ w f) + μ * (wavg ρ w (Uop f) - wavg ρ w f) = 0 := by
    rw [← h]
    unfold wavg
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hCμ : C + μ ≠ 0 := by positivity
  unfold an
  rw [← hCdef]
  field_simp
  linear_combination -h2

lemma wavg_iter (hn : 2 ≤ n) (hμ : 0 < μ) (hw : FiniteStationary ρ r μ w) (f : State n → ℝ)
    (J : ℕ) : wavg ρ w f = ∑ k ∈ Finset.range J, (1 - an n μ) * an n μ ^ k *
      wavg ρ w (Uop ((Pop r)^[k] f)) + an n μ ^ J * wavg ρ w ((Pop r)^[J] f) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply']
    have := wavg_step hn hμ hw ((Pop r)^[J] f)
    rw [pow_succ]
    linear_combination ih + an n μ ^ J * this

lemma Pop_iter (f : State n → ℝ) (k : ℕ) (η : Fin n → ℕ) (B : Fin n) :
    (Pop r)^[k] f (η, B) = Ex r B k (fun η' _ => f (η', B)) η := by
  have : ∀ η H, (St r B)^[k] (fun η' _ => f (η', B)) η H = (Pop r)^[k] f (η, B) := by
    induction k with
    | zero => intro η H; rfl
    | succ k ih =>
      intro η H
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      unfold St Pop at *
      simp only [ih]
  exact (this η 0).symm

lemma wavg_abs (hw : FiniteStationary ρ r μ w) {f g : State n → ℝ} {e : ℝ}
    (h : ∀ s ∈ states ρ n, |f s - g s| ≤ e) : |wavg ρ w f - wavg ρ w g| ≤ e := by
  unfold wavg
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ s ∈ states ρ n, w s * e := Finset.sum_le_sum fun s hs => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 s)]
        exact mul_le_mul_of_nonneg_left (h s hs) (hw.1 s)
    _ = e := by rw [← Finset.sum_mul, hw.2.2.1, one_mul]

lemma wavg_between (hw : FiniteStationary ρ r μ w) {f : State n → ℝ} {m M : ℝ}
    (h : ∀ s ∈ states ρ n, m ≤ f s ∧ f s ≤ M) : m ≤ wavg ρ w f ∧ wavg ρ w f ≤ M := by
  unfold wavg
  constructor
  · calc m = ∑ s ∈ states ρ n, w s * m := by rw [← Finset.sum_mul, hw.2.2.1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s hs).1 (hw.1 s)
  · calc _ ≤ ∑ s ∈ states ρ n, w s * M :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (h s hs).2 (hw.1 s)
      _ = M := by rw [← Finset.sum_mul, hw.2.2.1, one_mul]

end Finite

/-! #### limits of the parameters -/

lemma an_limit {μ : ℕ → ℝ} (hμ : ∀ n : ℕ, 2 ≤ n → 0 < μ n)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - an n (μ n))) atTop (𝓝 L) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) * μ n) * (1 - 1 / n) /
      (1 + ((n : ℝ) * μ n) * (1 - 1 / n) * (1 / n) * (1 / n))) atTop
      (𝓝 (L * (1 - 0) / (1 + L * (1 - 0) * 0 * 0))) := by
    refine Tendsto.div (hlim.mul (hinv.const_sub 1)) ?_ (by simp)
    exact (((hlim.mul (hinv.const_sub 1)).mul hinv).mul hinv).const_add 1
  simp only [sub_zero, mul_one, mul_zero, add_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by linarith
  have h2 : 0 < (n : ℝ) - 1 := by linarith
  have hm := hμ n hn
  have hden : (n : ℝ) ^ 2 + μ n * (n - 1) ≠ 0 := by positivity
  have e1 : an n (μ n) = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 + μ n * (n - 1)) := by
    unfold an
    have : (n : ℝ) ^ 2 / (n - 1) + μ n = ((n : ℝ) ^ 2 + μ n * (n - 1)) / (n - 1) := by
      field_simp
    rw [this, div_div_div_cancel_right₀ h2.ne']
  have e2 : 1 + (n : ℝ) * μ n * (1 - 1 / n) * (1 / n) * (1 / n) =
      ((n : ℝ) ^ 2 + μ n * (n - 1)) / (n : ℝ) ^ 2 := by field_simp
  rw [e1, e2]
  field_simp
  ring

lemma alpha_limit (hL : 0 < L) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - Real.exp (-(L * (1 / (n : ℝ) ^ 2))))) atTop (𝓝 L) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => L - L ^ 2 * ((1 : ℝ) / n * (1 / n))) atTop (𝓝 L) := by
    simpa using ((hinv.mul hinv).const_mul (L ^ 2)).const_sub L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    set y := L * (1 / (n : ℝ) ^ 2) with hy
    have hy0 : 0 < y := by positivity
    have h2 : Real.exp (-y) ≤ 1 - y + y ^ 2 := by
      have h3 := Real.add_one_le_exp y
      have h4 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have h5 := Real.exp_pos (-y)
      have h6 : Real.exp (-y) * (y + 1) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h3 h5.le).trans h4.le
      have h7 : 1 ≤ (1 - y + y ^ 2) * (y + 1) := by nlinarith [pow_pos hy0 3]
      exact le_of_mul_le_mul_right (h6.trans h7) (by linarith)
    have h8 : (n : ℝ) ^ 2 * (y - y ^ 2) ≤ (n : ℝ) ^ 2 * (1 - Real.exp (-y)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine le_trans (le_of_eq ?_) h8
    rw [hy]; field_simp
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 := Real.add_one_le_exp (-(L * (1 / (n : ℝ) ^ 2)))
    calc _ ≤ (n : ℝ) ^ 2 * (L * (1 / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = L := by field_simp

/-- equicontinuity of the epoch curves -/
lemma curve_unif (hr : 0 < r) (hr' : r < 1) {f : Marked → ℝ}
    (hf : ContinuousOn f (markedSpace ρ)) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ markedSpace ρ, ∀ s t, 0 ≤ s → s ≤ T → 0 ≤ t → t ≤ T → |s - t| < δ →
      |f (epoch ρ r z s) - f (epoch ρ r z t)| ≤ ε := by
  have hc : ContinuousOn (fun p : Marked × ℝ => f (epoch ρ r p.1 p.2))
      (markedSpace ρ ×ˢ Set.Icc 0 T) := by
    refine hf.comp ((epoch_continuousOn hr hr').mono
      (Set.prod_mono le_rfl fun t ht => ht.1)) fun p hp => epoch_mem hr hr' hp.1 hp.2.1
  have hu := ((space_compact ρ).prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  have h1 : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ uniformity ℝ := Metric.dist_mem_uniformity hε
  have h2 := hu h1
  rw [mem_map, mem_inf_principal] at h2
  have h3 : ∀ᶠ q in uniformity ℝ, ∀ z : Marked, (((z, q.1), (z, q.2)) :
      (Marked × ℝ) × (Marked × ℝ)) ∈ {x | x ∈ (markedSpace ρ ×ˢ Set.Icc 0 T) ×ˢ
        (markedSpace ρ ×ˢ Set.Icc 0 T) → x ∈ (fun x : (Marked × ℝ) × (Marked × ℝ) =>
        (f (epoch ρ r x.1.1 x.1.2), f (epoch ρ r x.2.1 x.2.2))) ⁻¹'
          {p : ℝ × ℝ | dist p.1 p.2 < ε}} := by
    rw [uniformity_prod_eq_prod, mem_map, mem_prod_iff] at h2
    obtain ⟨t1, ht1, t2, ht2, hsub⟩ := h2
    filter_upwards [ht2] with q hq z
    exact hsub (show ((z, z), q) ∈ t1 ×ˢ t2 from ⟨refl_mem_uniformity ht1, hq⟩)
  obtain ⟨δ, hδ, h4⟩ := Metric.mem_uniformity_dist.1 h3
  refine ⟨δ, hδ, fun z hz s t hs hs' ht ht' hst => ?_⟩
  exact (h4 (a := s) (b := t) hst z ⟨⟨hz, hs, hs'⟩, ⟨hz, ht, ht'⟩⟩).le

/-- the stationary laws are asymptotically invariant under the reset kernel -/
lemma wavg_invariant (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    {μ : ℕ → ℝ} (hμ : ∀ n : ℕ, 2 ≤ n → 0 < μ n)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 L))
    {w : (n : ℕ) → State n → ℝ} (hw : ∀ n : ℕ, 2 ≤ n → FiniteStationary ρ r (μ n) (w n))
    {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    Tendsto (fun n : ℕ => wavg ρ (w n) (fun s => f (observe s)) -
      wavg ρ (w n) (fun s => Kop ρ r L f (observe s))) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hρ.le
  obtain ⟨M, hM0, hM⟩ := cont_bounds hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  set e := ε / 8 with he
  have he0 : 0 < e := by positivity
  -- a long time horizon
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ M * Real.exp (-(L * (T - 1))) ≤ e := by
    have h1 : Tendsto (fun T : ℝ => M * Real.exp (-(L * (T - 1)))) atTop (𝓝 (M * 0)) := by
      refine Tendsto.const_mul M (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop hL
    rw [mul_zero] at h1
    obtain ⟨T, h2, h3⟩ := ((eventually_ge_atTop 1).and (h1.eventually_le_const he0)).exists
    exact ⟨T, h2, h3⟩
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨N1, hN1⟩ := particle_approx hr hr' hρ hT0 hf he0
  obtain ⟨δ, hδ, hcu⟩ := curve_unif hr hr' hf T he0
  -- parameters
  set α : ℕ → ℝ := fun n => Real.exp (-(L * (1 / (n : ℝ) ^ 2))) with hα
  have ha := an_limit hμ hlim
  have hb : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (1 - α n)) atTop (𝓝 L) := alpha_limit hL
  have hD : Tendsto (fun n : ℕ => M * (T * |(n : ℝ) ^ 2 * (1 - an n (μ n)) - (n : ℝ) ^ 2 * (1 - α n)| *
      (T * |(n : ℝ) ^ 2 * (1 - an n (μ n))| + 1))) atTop (𝓝 0) := by
    have := ((((ha.sub hb).abs).const_mul T).mul ((ha.abs.const_mul T).add_const 1)).const_mul M
    simpa using this
  have hD2 : Tendsto (fun n : ℕ => M * (T * |(n : ℝ) ^ 2 * (1 - an n (μ n)) - (n : ℝ) ^ 2 * (1 - α n)|))
      atTop (𝓝 0) := by
    simpa using (((ha.sub hb).abs).const_mul T).const_mul M
  have hh : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := hinv.mul hinv
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [div_mul_div_comm, one_mul, sq]
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((hD.eventually_le_const he0).and
    ((hD2.eventually_le_const he0).and (hh.eventually_lt_const hδ)))
  refine ⟨max (max N1 N2) 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨d1, d2, d3⟩ := hN2 n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hpa := hN1 n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnn : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hst := hw n hn2
  obtain ⟨a0, a1⟩ := an_mem hn2 (hμ n hn2)
  set a := an n (μ n) with hadef
  set h := 1 / (n : ℝ) ^ 2 with hhdef
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hhdef, div_le_one hnn]; nlinarith
  have hαd : α n = Real.exp (-(L * h)) := rfl
  have α0 : 0 ≤ α n := (Real.exp_pos _).le
  have α1 : α n ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  set J := ⌊T * (n : ℝ) ^ 2⌋₊ with hJ
  have hJ1 : (J : ℝ) ≤ T * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
  have hJ2 : T * (n : ℝ) ^ 2 < J + 1 := Nat.lt_floor_add_one _
  have hJh : (J : ℝ) * h ≤ T := by
    rw [hhdef, mul_one_div, div_le_iff₀ hnn]; exact hJ1
  have hJh' : T - 1 ≤ J * h := by
    have : T ≤ (J + 1) * h := by
      rw [hhdef, mul_one_div, le_div_iff₀ hnn]; exact hJ2.le
    linarith
  have hαJ : M * α n ^ J ≤ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM0) hT
    rw [hαd, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left hJh' hL.le
    linarith
  -- scaled difference of the two ratios
  have hdiff : (J : ℝ) * |a - α n| ≤ T * |(n : ℝ) ^ 2 * (1 - a) - (n : ℝ) ^ 2 * (1 - α n)| := by
    have : (n : ℝ) ^ 2 * (1 - a) - (n : ℝ) ^ 2 * (1 - α n) = -((n : ℝ) ^ 2 * (a - α n)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos hnn]
    have := mul_le_mul_of_nonneg_right hJ1 (abs_nonneg (a - α n))
    linarith
  have haJ : M * a ^ J ≤ 2 * e := by
    have h1 := pow_diff a0 a1 α0 α1 J
    have h2 : a ^ J ≤ α n ^ J + J * |a - α n| := by linarith [le_abs_self (a ^ J - α n ^ J)]
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl hdiff)) hM0
    linarith
  have hgeo : M * (J * |a - α n| * ((1 - a) * J + 1)) ≤ e := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hM0) d1
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h1a : 0 ≤ (1 - a) * J := mul_nonneg (by linarith) hJ0
    refine mul_le_mul hdiff ?_ (by linarith) (by positivity)
    rw [abs_of_nonneg (mul_nonneg hnn.le (by linarith : 0 ≤ 1 - a))]
    have := mul_le_mul_of_nonneg_left hJ1 (by linarith : 0 ≤ 1 - a)
    linarith
  -- the pieces
  set F : State n → ℝ := fun s => f (observe s) with hF
  let G : ℕ → State n → ℝ := fun k s => f (epoch ρ r (observe s) (k * h))
  have hGM : ∀ k, ∀ s ∈ states ρ n, |G k s| ≤ M := fun k s hs =>
    hM _ (epoch_mem hr hr' (observe_mem hρ0 hs) (by positivity))
  have hPJ : |wavg ρ (w n) ((Pop r)^[J] F)| ≤ M := by
    have := wavg_abs hst (f := (Pop r)^[J] F) (g := fun _ => 0) (e := M) (fun s hs => by
      have hE := Ex_abs (B := s.2) hr hr' (Cf_states hρ0 hs) J
        (φ := fun η' _ => F (η', s.2)) (ψ := fun η' _ => F (η', s.2)) (c := 0) (e := M) (K := 0)
        (fun η' H hI => by
          rw [zero_mul, add_zero, sub_zero]
          exact hM _ (observe_mem' (s := (η', s.2)) hI.1.1))
      rw [zero_mul, add_zero] at hE
      have := Pop_iter (r := r) F J s.1 s.2
      rw [← this] at hE
      exact hE)
    have h0 : wavg ρ (w n) (fun _ => (0 : ℝ)) = 0 := by simp [wavg]
    rwa [h0, sub_zero] at this
  have hUk : ∀ k < J, |wavg ρ (w n) (Uop ((Pop r)^[k] F)) - wavg ρ (w n) (G k)| ≤ e := by
    intro k hk
    apply wavg_abs hst
    intro s hs
    have hkT : (k : ℝ) ≤ T * (n : ℝ) ^ 2 := le_trans (by exact_mod_cast hk.le) hJ1
    have h1 := hpa s hs k hkT
    have h2 : Uop ((Pop r)^[k] F) s =
        (∑ j, Ex r j k (fun η' _ => f (observe (η', j))) s.1) / n := by
      unfold Uop
      congr 1
      exact Finset.sum_congr rfl fun j _ => Pop_iter F k s.1 j
    have h3 : G k s = f (epoch ρ r (observe s) (k / (n : ℝ) ^ 2)) := by
      simp only [G, hhdef, mul_one_div]
    rw [h2, h3]; exact h1
  have s1 : |wavg ρ (w n) F - ∑ k ∈ Finset.range J, (1 - a) * a ^ k * wavg ρ (w n) (G k)| ≤
      e + 2 * e := by
    have h1 := wavg_iter hn2 (hμ n hn2) hst F J
    rw [← hadef] at h1
    have h2 : wavg ρ (w n) F - ∑ k ∈ Finset.range J, (1 - a) * a ^ k * wavg ρ (w n) (G k) =
        ∑ k ∈ Finset.range J, (1 - a) * a ^ k * (wavg ρ (w n) (Uop ((Pop r)^[k] F)) -
          wavg ρ (w n) (G k)) + a ^ J * wavg ρ (w n) ((Pop r)^[J] F) := by
      rw [h1]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ k ∈ Finset.range J, (1 - a) * a ^ k * e := by
            refine Finset.sum_le_sum fun k hk => ?_
            have h0 : 0 ≤ (1 - a) * a ^ k := mul_nonneg (by linarith) (pow_nonneg a0 k)
            rw [abs_mul, abs_of_nonneg h0]
            exact mul_le_mul_of_nonneg_left (hUk k (Finset.mem_range.1 hk)) h0
        _ = (1 - a ^ J) * e := by rw [← Finset.sum_mul, geo_sum]
        _ ≤ e := by nlinarith [pow_nonneg a0 J]
    · rw [abs_mul, abs_of_nonneg (pow_nonneg a0 J)]
      refine le_trans ?_ haJ
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left hPJ (pow_nonneg a0 J)
  have s2 : |∑ k ∈ Finset.range J, (1 - a) * a ^ k * wavg ρ (w n) (G k) -
      ∑ k ∈ Finset.range J, (1 - α n) * α n ^ k * wavg ρ (w n) (G k)| ≤ e := by
    refine (geo_diff a0 a1 α0 α1 J (M := M) fun k => ?_).trans hgeo
    obtain ⟨b1, b2⟩ := wavg_between hst (f := G k) (m := -M) (M := M)
      (fun s hs => abs_le.1 (hGM k s hs))
    exact abs_le.2 ⟨b1, b2⟩
  have s3 : |∑ k ∈ Finset.range J, (1 - α n) * α n ^ k * wavg ρ (w n) (G k) -
      wavg ρ (w n) (fun s => Kop ρ r L f (observe s))| ≤ e + e := by
    have h1 : ∑ k ∈ Finset.range J, (1 - α n) * α n ^ k * wavg ρ (w n) (G k) =
        wavg ρ (w n) (fun s => ∑ k ∈ Finset.range J, (1 - α n) * α n ^ k * G k s) := by
      unfold wavg
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    apply wavg_abs hst
    intro s hs
    have hz := observe_mem hρ0 hs
    have h2 := geo_approx hL hh0 he0.le (epoch_curve_int hr hr' hL hz hf) (M := M)
      (fun t ht => hM _ (epoch_mem hr hr' hz ht)) J (fun k hk t ht1 ht2 => by
        have hk0 : (0 : ℝ) ≤ k * h := by positivity
        have hkJ : ((k : ℝ) + 1) * h ≤ J * h := by
          have : (k : ℝ) + 1 ≤ J := by exact_mod_cast hk
          exact mul_le_mul_of_nonneg_right this hh0.le
        refine hcu _ hz t (k * h) (hk0.trans ht1) (by linarith) hk0 (by linarith) ?_
        rw [abs_of_nonneg (by linarith)]
        linarith)
    rw [abs_sub_comm]
    refine h2.trans ?_
    rw [← hαd]
    linarith
  rw [Real.dist_eq, sub_zero]
  have e1 : wavg ρ (w n) F - wavg ρ (w n) (fun s => Kop ρ r L f (observe s)) =
      (wavg ρ (w n) F - ∑ k ∈ Finset.range J, (1 - a) * a ^ k * wavg ρ (w n) (G k)) +
      ((∑ k ∈ Finset.range J, (1 - a) * a ^ k * wavg ρ (w n) (G k) -
        ∑ k ∈ Finset.range J, (1 - α n) * α n ^ k * wavg ρ (w n) (G k)) +
      (∑ k ∈ Finset.range J, (1 - α n) * α n ^ k * wavg ρ (w n) (G k) -
        wavg ρ (w n) (fun s => Kop ρ r L f (observe s)))) := by ring
  rw [e1]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add s1 ((abs_add_le _ _).trans
    (add_le_add s2 s3)))) ?_
  rw [he]; linarith

lemma wavg_limit (hr : 0 < r) (hr' : r < 1) (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    {μ : ℕ → ℝ} (hμ : ∀ n : ℕ, 2 ≤ n → 0 < μ n)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 L))
    {w : (n : ℕ) → State n → ℝ} (hw : ∀ n : ℕ, 2 ≤ n → FiniteStationary ρ r (μ n) (w n))
    {ν : Measure Marked} (hν : Equilibrium ρ r L ν)
    {f : Marked → ℝ} (hf : ContinuousOn f (markedSpace ρ)) :
    Tendsto (fun n : ℕ => wavg ρ (w n) (fun s => f (observe s))) atTop (𝓝 (∫ z, f z ∂ν)) := by
  have hρ0 : 0 ≤ ρ := (div_pos hr (by linarith)).le.trans hρ.le
  have hP := hν.1
  have hiter : ∀ j : ℕ, Tendsto (fun n : ℕ => wavg ρ (w n) (fun s => f (observe s)) -
      wavg ρ (w n) (fun s => (Kop ρ r L)^[j] f (observe s))) atTop (𝓝 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := ih.add (wavg_invariant hr hr' hρ hL hμ hlim hw (Kop_iter_cont hr hr' hL hf j))
      rw [add_zero] at this
      refine this.congr fun n => ?_
      rw [Function.iterate_succ_apply']
      ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := Kop_iter_small hr hr' hρ hL hf (by positivity : 0 < ε / 2)
  obtain ⟨m, M, hmM, hb⟩ := hj j le_rfl
  have h1 := int_between (equil_ae hν) (Kop_iter_cont hr hr' hL hf j) hb
  rw [← equil_iter hr hr' hL hν hf j] at h1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hiter j)) (ε / 2) (by positivity)
  refine ⟨max N 2, fun n hn => ?_⟩
  have h2 := hN n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  have h3 := wavg_between (hw n ((le_max_right _ _).trans hn))
    (f := fun s => (Kop ρ r L)^[j] f (observe s)) (fun s hs => hb _ (observe_mem hρ0 hs))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- Stationary scaled occupancies converge on all continuous tests, both ranked and with the bottleneck marked. -/
theorem stationary_limit (ρ r L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (μ : ℕ → ℝ) (hμ : ∀ n : ℕ, 2 ≤ n → 0 < μ n)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) * μ n) atTop (𝓝 L))
    (w : (n : ℕ) → State n → ℝ)
    (hw : ∀ n : ℕ, 2 ≤ n → FiniteStationary ρ r (μ n) (w n))
    (ν : Measure Marked) (hν : Equilibrium ρ r L ν) :
    (∀ f : (ℕ → ℝ) → ℝ, Continuous f →
      Tendsto (fun n : ℕ => ∑ s ∈ states ρ n, w n s * f (ranked s.1))
        atTop (𝓝 (∫ z, f (ranks z) ∂ν))) ∧
    (∀ g : Marked → ℝ, Continuous g →
      Tendsto (fun n : ℕ => ∑ s ∈ states ρ n, w n s * g (observe s))
        atTop (𝓝 (∫ z, g z ∂ν))) := by
  constructor
  · intro f hf
    have hc : Continuous fun z : Marked => f (ranks z) :=
      hf.comp (continuous_pi fun k => ranks_continuous k)
    have := wavg_limit hr hr' hρ hL hμ hlim hw hν hc.continuousOn
    simpa only [wavg, ranks_observe] using this
  · intro g hg
    exact wavg_limit hr hr' hρ hL hμ hlim hw hν hg.continuousOn

end Resolvent

section Counts

/-- The active queue is positive, the number of positive masses is finite, and every positive count occurs. -/
theorem persistent_condensates (ρ r L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hρ : r / (1 - r) < ρ) (hL : 0 < L)
    (ν : Measure Marked) (hν : Equilibrium ρ r L ν) :
    (∀ᵐ z ∂ν, 0 < z.1 ∧ ∃ k : ℕ, ranks z k = 0) ∧
    (∀ k : ℕ, 0 < ν {z | 0 < ranks z k ∧ ranks z (k + 1) = 0}) ∧
    0 < ν {z | 0 < ranks z 1} ∧ ν {z | 0 < ranks z 1} < 1 := by
  have h1 := hν.1
  have := eL_prob hL
  have hcount := count_pos hr hr' hρ hL hν
  have hm1 : MeasurableSet {z : Marked | 0 < ranks z 1} :=
    measurableSet_lt measurable_const (ranks_meas 1)
  refine ⟨?_, hcount, ?_, ?_⟩
  · have hms : MeasurableSet {z : Marked | 0 < z.1 ∧ ∃ k : ℕ, ranks z k = 0} := by
      refine (measurableSet_lt measurable_const measurable_fst).inter ?_
      have : {z : Marked | ∃ k : ℕ, ranks z k = 0} = ⋃ k : ℕ, {z : Marked | ranks z k = 0} := by
        ext z; simp only [Set.mem_iUnion]; exact Iff.rfl
      have h2 : MeasurableSet {z : Marked | ∃ k : ℕ, ranks z k = 0} := by
        rw [this]
        exact MeasurableSet.iUnion fun k => measurableSet_eq_fun (ranks_meas k) measurable_const
      exact h2
    have hfix := equil_fix hr hr' hL hν
    rw [← hfix]
    unfold nuK
    rw [ae_map_iff (epoch_aem hr hr' hL (equil_ae hν)) hms]
    filter_upwards [prod_ae hL (equil_ae hν),
      Measure.quasiMeasurePreserving_fst.ae (crit_ae hr hr' hρ hL hν)] with p hp hp2
    have ha := active_pos hr hr' hρ hp.1 hp2 hp.2
    refine ⟨ha, ?_⟩
    have hρ0 := rho_nonneg hp.1
    have hd : 0 < drain ρ r p.1 p.2 := by
      have := drain_ge hr' hr hp.1 hp.2.le
      by_contra hc
      push Not at hc
      nlinarith [hp.2]
    obtain ⟨k, hk⟩ := exists_nat_gt (ρ / drain ρ r p.1 p.2)
    rw [div_lt_iff₀ hd] at hk
    have hx : ∀ j, k ≤ j → (epoch ρ r p.1 p.2).2 j = 0 := by
      intro j hj
      rw [epoch_snd]
      apply max_eq_right
      have h2 := ranks_mul_le hp.1 j
      have h3 : (k : ℝ) ≤ j := by exact_mod_cast hj
      by_contra hc
      push Not at hc
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    refine ⟨k + 1, ?_⟩
    simp only [ranks]
    rw [hx k le_rfl, hx (k + 1) (Nat.le_succ k), min_eq_right ha.le, max_self]
  · exact lt_of_lt_of_le (hcount 1) (measure_mono fun z hz => hz.1)
  · have hsub : {z : Marked | 0 < ranks z 1} ⊆ {z | 0 < ranks z 0 ∧ ranks z (0 + 1) = 0}ᶜ := by
      intro z hz hz'
      have h2 : ranks z 1 = 0 := hz'.2
      have h3 : 0 < ranks z 1 := hz
      linarith
    have hm0 : MeasurableSet {z : Marked | 0 < ranks z 0 ∧ ranks z (0 + 1) = 0} :=
      (measurableSet_lt measurable_const (ranks_meas 0)).inter
        (measurableSet_eq_fun (ranks_meas 1) measurable_const)
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [prob_compl_eq_one_sub hm0]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (hcount 0).ne'

end Counts

end MovingBottleneck
