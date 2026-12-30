module
public import Mathlib
@[expose] public section
noncomputable section

namespace OnlineComparisons

/-- `n` jobs with release times and sizes. -/
structure Jobs (n : ℕ) where
  release : Fin n → ℝ
  size : Fin n → ℝ
  release_nonneg : ∀ j, 0 ≤ release j
  size_pos : ∀ j, 0 < size j

/-- Any schedule on one machine of speed one, made with full knowledge of the jobs. It may idle,
interrupt jobs and share the machine. `service j t` is the work done on job `j` up to time `t`, and
job `j` is finished at time `completion j`. -/
structure Schedule {n : ℕ} (I : Jobs n) where
  service : Fin n → ℝ → ℝ
  mono : ∀ j, Monotone (service j)
  start : ∀ j t, t ≤ I.release j → service j t = 0
  speed : ∀ s t, s ≤ t → ∑ j, (service j t - service j s) ≤ t - s
  completion : Fin n → ℝ
  completes : ∀ j, I.size j ≤ service j (completion j)

/-- The sum over all jobs of completion time minus release time. -/
def totalFlow {n : ℕ} (I : Jobs n) (completion : Fin n → ℝ) : ℝ :=
  ∑ j, (completion j - I.release j)

/-- All that an online scheduler is shown after each of its actions: the time, which jobs have been
released, which of them are finished, and the answer if it asked for a comparison. -/
structure View where
  time : ℝ
  released : Finset ℕ
  finished : Finset ℕ
  answer : Option Ordering

/-- What an online scheduler can do. `compare i j` takes no time and asks how the remaining work of
job `i` compares with that of job `j`. `run j d` works on job `j` for time `d`, but only until `j` is
finished or the next job is released, if that is earlier. `wait` idles until the next release. -/
inductive Action where
  | compare (i j : ℕ)
  | run (j : ℕ) (d : ℝ)
  | wait

/-- An online scheduler chooses each action from the views it has been shown so far, the latest one
first. (Its own earlier actions are determined by the earlier views.) -/
abbrev Scheduler := List View → Action

/-- The state of the simulation. The scheduler sees only `log`. -/
structure State (n : ℕ) where
  time : ℝ
  remaining : Fin n → ℝ
  completion : Fin n → ℝ
  comparisons : ℕ
  log : List View

variable {n : ℕ}

def isReleased (I : Jobs n) (s : State n) (j : Fin n) : Prop := I.release j ≤ s.time

def isActive (I : Jobs n) (s : State n) (j : Fin n) : Prop :=
  I.release j ≤ s.time ∧ 0 < s.remaining j

open Classical in
/-- The view of a state. -/
def view (I : Jobs n) (time : ℝ) (remaining : Fin n → ℝ) (answer : Option Ordering) : View where
  time := time
  released := (Finset.univ.filter fun j => I.release j ≤ time).image Fin.val
  finished := (Finset.univ.filter fun j => remaining j = 0).image Fin.val
  answer := answer

def initial (I : Jobs n) : State n where
  time := 0
  remaining := I.size
  completion := 0
  comparisons := 0
  log := [view I 0 I.size none]

open Classical in
/-- The earliest of time `u` and the releases after time `t`. -/
def nextStop (I : Jobs n) (t u : ℝ) : ℝ :=
  (insert u ((Finset.univ.filter fun j => t < I.release j).image I.release)).min'
    (Finset.insert_nonempty _ _)

open Classical in
/-- One action. An action that is not possible changes nothing, but a comparison is always counted. -/
def act (I : Jobs n) (s : State n) : Action → State n
  | .compare i j =>
    let answer := if h : i < n ∧ j < n then
        if isActive I s ⟨i, h.1⟩ ∧ isActive I s ⟨j, h.2⟩ then
          some (cmp (s.remaining ⟨i, h.1⟩) (s.remaining ⟨j, h.2⟩)) else none
      else none
    { s with
      comparisons := s.comparisons + 1
      log := view I s.time s.remaining answer :: s.log }
  | .run j d =>
    if h : j < n then
      if isActive I s ⟨j, h⟩ ∧ 0 < d then
        let stop := nextStop I s.time (s.time + min d (s.remaining ⟨j, h⟩))
        let left := s.remaining ⟨j, h⟩ - (stop - s.time)
        let remaining := Function.update s.remaining ⟨j, h⟩ left
        { time := stop
          remaining := remaining
          completion := if left = 0 then Function.update s.completion ⟨j, h⟩ stop else s.completion
          comparisons := s.comparisons
          log := view I stop remaining none :: s.log }
      else { s with log := view I s.time s.remaining none :: s.log }
    else { s with log := view I s.time s.remaining none :: s.log }
  | .wait =>
    if h : (Finset.univ.filter fun j => s.time < I.release j).Nonempty then
      let stop := ((Finset.univ.filter fun j => s.time < I.release j).image I.release).min'
        (h.image _)
      { s with time := stop, log := view I stop s.remaining none :: s.log }
    else { s with log := view I s.time s.remaining none :: s.log }

/-- The state after `k` actions of the scheduler `A`. -/
def play (A : Scheduler) (I : Jobs n) : ℕ → State n
  | 0 => initial I
  | k + 1 => act I (play A I k) (A (play A I k).log)

/-! ## Facts on single actions -/

theorem nextStop_le (I : Jobs n) (t u : ℝ) : nextStop I t u ≤ u := by
  unfold nextStop
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem nextStop_le_release (I : Jobs n) {t : ℝ} (u : ℝ) {j : Fin n} (h : t < I.release j) :
    nextStop I t u ≤ I.release j := by
  unfold nextStop
  apply Finset.min'_le
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr ⟨j, h, rfl⟩

theorem nextStop_cases (I : Jobs n) (t u : ℝ) :
    nextStop I t u = u ∨ ∃ j, t < I.release j ∧ nextStop I t u = I.release j := by
  unfold nextStop
  generalize_proofs hne
  have h := Finset.min'_mem _ hne
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at h
  rcases h with h | ⟨j, hj, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, hj, h.symm⟩

theorem lt_nextStop (I : Jobs n) {t u : ℝ} (h : t < u) : t < nextStop I t u := by
  rcases nextStop_cases I t u with h' | ⟨j, hj, h'⟩
  · rw [h']; exact h
  · rw [h']; exact hj

open Classical in
theorem act_run (I : Jobs n) (s : State n) {j : Fin n} {d : ℝ} (ha : isActive I s j)
    (hd : 0 < d) :
    act I s (.run j d) =
      { time := nextStop I s.time (s.time + min d (s.remaining j))
        remaining := Function.update s.remaining j
          (s.remaining j - (nextStop I s.time (s.time + min d (s.remaining j)) - s.time))
        completion :=
          if s.remaining j - (nextStop I s.time (s.time + min d (s.remaining j)) - s.time) = 0 then
            Function.update s.completion j (nextStop I s.time (s.time + min d (s.remaining j)))
          else s.completion
        comparisons := s.comparisons
        log := view I (nextStop I s.time (s.time + min d (s.remaining j)))
          (Function.update s.remaining j
            (s.remaining j - (nextStop I s.time (s.time + min d (s.remaining j)) - s.time))) none
            :: s.log } :=
  (dite_eq_left j.isLt).trans (ite_eq_left ⟨ha, hd⟩)

theorem act_noop (I : Jobs n) (s : State n) (d : ℝ) :
    act I s (.run n d) = { s with log := view I s.time s.remaining none :: s.log } :=
  dite_eq_right (lt_irrefl n)

theorem act_cases (I : Jobs n) (s : State n) (a : Action) :
    (s.time ≤ (act I s a).time ∧ (act I s a).remaining = s.remaining ∧
      (act I s a).completion = s.completion) ∨
    ∃ (j : Fin n) (d : ℝ), isActive I s j ∧ 0 < d ∧ act I s a = act I s (.run j d) := by
  cases a with
  | compare i j => exact Or.inl ⟨le_rfl, rfl, rfl⟩
  | run j d =>
    by_cases h : j < n
    · by_cases h2 : isActive I s ⟨j, h⟩ ∧ 0 < d
      · exact Or.inr ⟨⟨j, h⟩, d, h2.1, h2.2, rfl⟩
      · left
        simp only [act, dite_eq_left h, ite_eq_right h2]
        exact ⟨le_rfl, trivial, trivial⟩
    · left
      simp only [act, dite_eq_right h]
      exact ⟨le_rfl, trivial, trivial⟩
  | wait =>
    left
    by_cases h : (Finset.univ.filter fun j => s.time < I.release j).Nonempty
    · simp only [act, dite_eq_left h]
      refine ⟨?_, trivial, trivial⟩
      apply Finset.le_min'
      intro y hy
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact hj.le
    · simp only [act, dite_eq_right h]
      exact ⟨le_rfl, trivial, trivial⟩

/-! ## The simulation gives a schedule -/

theorem clamp_le {T e a b : ℝ} (hab : a ≤ b) :
    (max T (min b e) - T) - (max T (min a e) - T) ≤ max b T - max a T := by
  rcases le_total a T with h1 | h1
  · rw [max_eq_right h1, max_eq_left ((min_le_left a e).trans h1)]
    have : max T (min b e) ≤ max b T :=
      max_le (le_max_right _ _) ((min_le_left _ _).trans (le_max_left _ _))
    linarith
  · have h2 := h1.trans hab
    rw [max_eq_left h1, max_eq_left h2]
    rcases le_total a e with h3 | h3
    · rw [min_eq_left h3, max_eq_right h1]
      have : max T (min b e) ≤ b := max_le h2 (min_le_left _ _)
      linarith
    · rw [min_eq_right h3, min_eq_right (h3.trans hab)]
      linarith

/-- `f` is a service history of the play up to the state `s`. -/
structure Hist (I : Jobs n) (s : State n) (f : Fin n → ℝ → ℝ) : Prop where
  mono : ∀ j, Monotone (f j)
  start : ∀ j t, t ≤ I.release j → f j t = 0
  speed : ∀ a b, a ≤ b → ∑ j, (f j b - f j a) ≤ b - a
  now : ∀ j t, s.time ≤ t → f j t = I.size j - s.remaining j
  done : ∀ j, s.remaining j = 0 → I.size j ≤ f j (s.completion j)
  nonneg : ∀ j, 0 ≤ s.remaining j

theorem hist_run (I : Jobs n) (s : State n) (f : Fin n → ℝ → ℝ) (hf : Hist I s f)
    {j : Fin n} {d : ℝ} (ha : isActive I s j) (hd : 0 < d) :
    ∃ f', Hist I (act I s (.run j d)) f' := by
  classical
  rw [act_run I s ha hd]
  have hlt : s.time < nextStop I s.time (s.time + min d (s.remaining j)) :=
    lt_nextStop I (by have := lt_min hd ha.2; linarith)
  have hle : nextStop I s.time (s.time + min d (s.remaining j)) ≤ s.time + s.remaining j :=
    (nextStop_le I _ _).trans (by have := min_le_right d (s.remaining j); linarith)
  generalize nextStop I s.time (s.time + min d (s.remaining j)) = e at hlt hle ⊢
  have hrel := ha.1
  set T := s.time with hT
  let g : ℝ → ℝ := fun t => max T (min t e) - T
  have g0 : ∀ t, t ≤ T → g t = 0 := by
    intro t ht
    have : max T (min t e) = T := max_eq_left ((min_le_left _ _).trans ht)
    simp [g, this]
  have g1 : ∀ t, e ≤ t → g t = e - T := by
    intro t ht
    have : max T (min t e) = e := by rw [min_eq_right ht, max_eq_right hlt.le]
    simp [g, this]
  have gm : Monotone g := by
    intro a b hab
    have : max T (min a e) ≤ max T (min b e) := max_le_max le_rfl (min_le_min hab le_rfl)
    simp only [g]; linarith
  have gs : ∀ a b, a ≤ b → g b - g a ≤ max b T - max a T := fun a b hab => clamp_le hab
  have hmin : ∀ i t, f i t = f i (min t T) := by
    intro i t
    rcases le_total t T with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hf.now i t h, hf.now i T le_rfl]
  refine ⟨fun i t => f i t + if i = j then g t else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a b hab
    have h1 := hf.mono i hab
    have h2 := gm hab
    by_cases h : i = j <;> simp only [h, ite_true, ite_false] at h1 ⊢ <;> linarith
  · intro i t ht
    by_cases h : i = j
    · subst h
      simp [hf.start i t ht, g0 t (ht.trans hrel)]
    · simp [h, hf.start i t ht]
  · intro a b hab
    have h1 : ∑ i, ((f i b + if i = j then g b else 0) - (f i a + if i = j then g a else 0))
        = ∑ i, (f i b - f i a) + (g b - g a) := by
      have : ∀ i, ((f i b + if i = j then g b else 0) - (f i a + if i = j then g a else 0))
          = (f i b - f i a) + if i = j then g b - g a else 0 := by
        intro i; split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1]
    have h2 : ∑ i, (f i b - f i a) ≤ min b T - min a T := by
      have := hf.speed (min a T) (min b T) (min_le_min hab le_rfl)
      calc ∑ i, (f i b - f i a) = ∑ i, (f i (min b T) - f i (min a T)) :=
            Finset.sum_congr rfl fun i _ => by rw [← hmin, ← hmin]
        _ ≤ _ := this
    have h3 := gs a b hab
    have h4 := min_add_max b T
    have h5 := min_add_max a T
    linarith
  · intro i t ht
    change e ≤ t at ht
    have h1 := hf.now i t (hlt.le.trans ht)
    by_cases h : i = j
    · subst h
      simp only [ite_true, Function.update_self, g1 t ht]
      linarith
    · simp only [h, ite_false, Function.update_of_ne h]
      linarith
  · intro i hi
    change Function.update s.remaining j (s.remaining j - (e - T)) i = 0 at hi
    by_cases h : i = j
    · subst h
      rw [Function.update_self] at hi
      have h1 := hf.now i e hlt.le
      simp only [hi, ite_true, Function.update_self, g1 e le_rfl]
      linarith
    · rw [Function.update_of_ne h] at hi
      have h1 := hf.done i hi
      simp only [h, ite_false, add_zero]
      split_ifs
      · rwa [Function.update_of_ne h]
      · exact h1
  · intro i
    change 0 ≤ Function.update s.remaining j (s.remaining j - (e - T)) i
    by_cases h : i = j
    · subst h
      rw [Function.update_self]; linarith
    · rw [Function.update_of_ne h]; exact hf.nonneg i

theorem hist_play (A : Scheduler) (I : Jobs n) (k : ℕ) : ∃ f, Hist I (play A I k) f := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0, fun j => monotone_const, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      simpa using hab
    · intro j t _
      simp [play, initial]
    · intro j hj
      have := I.size_pos j
      simp only [play, initial] at hj
      linarith
    · intro j
      exact (I.size_pos j).le
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih
    simp only [play]
    rcases act_cases I (play A I k) (A (play A I k).log) with ⟨h1, h2, h3⟩ | ⟨j, d, ha, hd, h⟩
    · refine ⟨f, hf.mono, hf.start, hf.speed, ?_, ?_, ?_⟩
      · intro j t ht
        rw [h2]; exact hf.now j t (h1.trans ht)
      · intro j hj
        rw [h2] at hj; rw [h3]; exact hf.done j hj
      · intro j
        rw [h2]; exact hf.nonneg j
    · rw [h]
      exact hist_run I _ f hf ha hd

/-- The simulation does not cheat: when a scheduler has finished all jobs, its completion times are
those of a schedule in the sense above. -/
theorem play_is_schedule (A : Scheduler) (I : Jobs n) (k : ℕ)
    (hk : ∀ j, (play A I k).remaining j = 0) :
    ∃ S : Schedule I, S.completion = (play A I k).completion := by
  obtain ⟨f, hf⟩ := hist_play A I k
  exact ⟨{ service := f, mono := hf.mono, start := hf.start, speed := hf.speed,
           completion := (play A I k).completion, completes := fun j => hf.done j (hk j) }, rfl⟩

/-! ## Levels -/

/-- The number of the level of a score. -/
def lev (δ x : ℝ) : ℕ := Nat.size ⌊x / δ⌋₊

/-- The upper end of the level of a score. -/
def up (δ x : ℝ) : ℝ := δ * 2 ^ lev δ x

theorem lev_le {δ x : ℝ} (hδ : 0 < δ) {e : ℕ} : lev δ x ≤ e ↔ x < δ * 2 ^ e := by
  unfold lev
  rw [Nat.size_le, Nat.floor_lt' (by positivity), div_lt_iff₀ hδ]
  push_cast
  rw [mul_comm]

theorem lt_up {δ : ℝ} (hδ : 0 < δ) (x : ℝ) : x < up δ x := (lev_le hδ).1 le_rfl

theorem lev_mono {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : x ≤ y) : lev δ x ≤ lev δ y :=
  (lev_le hδ).2 (h.trans_lt (lt_up hδ y))

theorem up_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} {e : ℕ} (h : x < δ * 2 ^ e) : up δ x ≤ δ * 2 ^ e := by
  have h1 : lev δ x ≤ e := (lev_le hδ).2 h
  have h2 : (2 : ℝ) ^ lev δ x ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h1
  exact mul_le_mul_of_nonneg_left h2 hδ.le

theorem lev_lt {δ : ℝ} (hδ : 0 < δ) {x y : ℝ} (h : up δ x ≤ y) : lev δ x < lev δ y := by
  by_contra h1
  have := (lev_le hδ).1 (not_lt.1 h1)
  exact absurd h (not_le.2 this)

theorem le_of_lev {δ : ℝ} (hδ : 0 < δ) {x : ℝ} {e : ℕ} (h : lev δ x = e + 1) : δ * 2 ^ e ≤ x := by
  by_contra h1
  have := (lev_le hδ).2 (not_le.1 h1)
  omega

theorem up_le_two {δ E x : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 2 * E) (h2 : x ≤ E) : up δ x ≤ 2 * E := by
  rcases h : lev δ x with _ | e
  · simpa [up, h] using h1
  · have := le_of_lev hδ h
    have h3 : up δ x = 2 * (δ * 2 ^ e) := by rw [up, h]; ring
    linarith

/-! ## The abstract process -/

/-- The memory of the scheduler in the main phase: loaded jobs, heads of pairs, their tails, the
single job, the jobs waiting for insertion, floors, service as a head, and the counters `z`. -/
structure Core (n : ℕ) where
  K : Finset (Fin n)
  heads : Finset (Fin n)
  tail : Fin n → Fin n
  single : Option (Fin n)
  pend : List (Fin n)
  w : Fin n → ℝ
  u : Fin n → ℝ
  z : Fin n → ℝ

namespace Core

/-- The score of the pair with head `h`. -/
def hs (c : Core n) (h : Fin n) : ℝ := max (c.w h) (c.u h)

def insS (c : Core n) (j : Fin n) (rest : List (Fin n)) : Core n :=
  { c with single := some j, pend := rest, z := Function.update c.z j (max (c.z j) (c.w j)) }

def pair (c : Core n) (h tl j : Fin n) (rest : List (Fin n)) : Core n :=
  { c with heads := insert h c.heads, tail := Function.update c.tail h tl, single := none,
           pend := rest, w := Function.update c.w h (c.w j),
           z := Function.update c.z tl (max (c.z h) (c.z tl)) }

def dropS (c : Core n) : Core n := { c with single := none }

def dissolve (c : Core n) (h : Fin n) : Core n :=
  { c with heads := c.heads.erase h, pend := [c.tail h],
           w := Function.update c.w (c.tail h) (c.hs h),
           z := Function.update c.z (c.tail h) (max (c.z (c.tail h)) (c.hs h)) }

def load (c : Core n) (K' : Finset (Fin n)) : Core n :=
  { c with K := K', pend := (K' \ c.K).toList }

def runH (c : Core n) (h : Fin n) (τ : ℝ) : Core n :=
  { c with u := Function.update c.u h (c.u h + τ) }

def runS (c : Core n) (i : Fin n) (τ : ℝ) : Core n :=
  { c with z := Function.update c.z i (c.z i + τ) }

end Core

/-- What is common to the two kinds of run steps: job `g` with score `x` and counter `y` is
served for time `τ`. -/
structure RunOK (I : Jobs n) (δ : ℝ) (c : Core n) (r : Fin n → ℝ) (t : ℝ) (g : Fin n)
    (x y τ : ℝ) : Prop where
  pend : c.pend = []
  posH : ∀ h ∈ c.heads, 0 < r h
  posS : ∀ i, c.single = some i → 0 < r i
  minH : ∀ h ∈ c.heads, x ≤ c.hs h
  minS : ∀ i, c.single = some i → x ≤ c.z i
  pos : 0 < τ
  le : τ ≤ r g
  leup : y + τ ≤ up δ x
  all : ∀ j, j ∉ c.K → t < I.release j ∧ t + τ ≤ I.release j
  stop : y + τ = up δ x ∨ r g = τ ∨ ∃ j, j ∉ c.K ∧ I.release j ≤ t + τ

/-- One step of the abstract process on core, remaining work and time. -/
inductive Step (I : Jobs n) (δ : ℝ) (c : Core n) (r : Fin n → ℝ) (t : ℝ) :
    Core n → (Fin n → ℝ) → ℝ → Prop
  | insS (j : Fin n) (rest : List (Fin n)) (hs : c.single = none) (hp : c.pend = j :: rest) :
      Step I δ c r t (c.insS j rest) r t
  | pair (j i h tl : Fin n) (rest : List (Fin n)) (hs : c.single = some i)
      (hp : c.pend = j :: rest) (hh : (h = j ∧ tl = i) ∨ (h = i ∧ tl = j)) (hr : r h ≤ r tl) :
      Step I δ c r t (c.pair h tl j rest) r t
  | dropS (i : Fin n) (hp : c.pend = []) (hs : c.single = some i) (hr : r i = 0) :
      Step I δ c r t c.dropS r t
  | dissolve (h : Fin n) (hp : c.pend = []) (hh : h ∈ c.heads) (hr : r h = 0)
      (hs : ∀ i, c.single = some i → 0 < r i) : Step I δ c r t (c.dissolve h) r t
  | load (K' : Finset (Fin n)) (hp : c.pend = []) (hs : ∀ i, c.single = some i → 0 < r i)
      (hh : ∀ h ∈ c.heads, 0 < r h) (hK : ∀ j, j ∈ K' ↔ I.release j ≤ t)
      (hne : (K' \ c.K).Nonempty) : Step I δ c r t (c.load K') r t
  | wait (t' : ℝ) (hp : c.pend = []) (hs : c.single = none) (hh : c.heads = ∅) (ht : t ≤ t')
      (hK : ∀ j, j ∉ c.K → t' ≤ I.release j)
      (hj : (∃ j, j ∉ c.K ∧ t < I.release j ∧ I.release j ≤ t') ∨ ∀ j, j ∈ c.K) :
      Step I δ c r t c r t'
  | runH (h : Fin n) (τ : ℝ) (hh : h ∈ c.heads) (ok : RunOK I δ c r t h (c.hs h) (c.u h) τ) :
      Step I δ c r t (c.runH h τ) (Function.update r h (r h - τ)) (t + τ)
  | runS (i : Fin n) (τ : ℝ) (hi : c.single = some i) (ok : RunOK I δ c r t i (c.z i) (c.z i) τ) :
      Step I δ c r t (c.runS i τ) (Function.update r i (r i - τ)) (t + τ)

/-- Total service given so far. -/
def served (I : Jobs n) (r : Fin n → ℝ) : ℝ := ∑ j, (I.size j - r j)

/-- The structural invariant. -/
structure OK (I : Jobs n) (c : Core n) (r : Fin n → ℝ) (t : ℝ) : Prop where
  r0 : ∀ j, 0 ≤ r j
  rle : ∀ j, r j ≤ I.size j
  w0 : ∀ j, 0 ≤ c.w j
  u0 : ∀ j, 0 ≤ c.u j
  z0 : ∀ j, 0 ≤ c.z j
  out : ∀ j, j ∉ c.K → t ≤ I.release j ∧ r j = I.size j ∧ c.w j = 0 ∧ c.u j = 0 ∧ c.z j = 0
  inK : ∀ j ∈ c.K, I.release j ≤ t
  hK : ∀ h ∈ c.heads, h ∈ c.K
  sK : ∀ i, c.single = some i → i ∈ c.K ∧ i ∉ c.heads
  pK : ∀ j ∈ c.pend, j ∈ c.K ∧ j ∉ c.heads ∧ c.single ≠ some j ∧ 0 < r j ∧ c.w j ≤ r j
  pn : c.pend.Nodup
  tl : ∀ h ∈ c.heads, c.tail h ∈ c.K ∧ c.tail h ∉ c.heads ∧ c.single ≠ some (c.tail h) ∧
    c.tail h ∉ c.pend ∧ 0 < r (c.tail h) ∧ c.w h ≤ r (c.tail h) ∧ r h + c.u h ≤ r (c.tail h)
  inj : ∀ h ∈ c.heads, ∀ h' ∈ c.heads, c.tail h = c.tail h' → h = h'
  cov : ∀ j ∈ c.K, 0 < r j → j ∈ c.heads ∨ c.single = some j ∨ j ∈ c.pend ∨
    ∃ h ∈ c.heads, c.tail h = j
  uz : ∀ j, j ∉ c.heads → 0 < r j → c.u j = 0
  sp : c.pend ≠ [] → ∀ i, c.single = some i → 0 < r i
  tot : ∀ j, c.w j ≤ served I r ∧ c.u j ≤ served I r ∧ c.z j ≤ served I r

theorem served_update (I : Jobs n) (r : Fin n → ℝ) (g : Fin n) (τ : ℝ) :
    served I (Function.update r g (r g - τ)) = served I r + τ := by
  classical
  unfold served
  have : ∀ j, I.size j - Function.update r g (r g - τ) j
      = (I.size j - r j) + if j = g then τ else 0 := by
    intro j
    by_cases h : j = g
    · subst h; simp; ring
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

section Process

variable {I : Jobs n} {δ H : ℝ} {c c' : Core n} {r r' : Fin n → ℝ} {t t' : ℝ}

theorem OK.insS (h : OK I c r t) (j : Fin n) (rest : List (Fin n)) (hs : c.single = none)
    (hp : c.pend = j :: rest) : OK I (c.insS j rest) r t := by
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := h
  constructor <;> (try simp only [Core.insS, Function.update_apply]) <;> grind

theorem OK.pair (hc : OK I c r t) (j i h tl : Fin n) (rest : List (Fin n)) (hs : c.single = some i)
    (hp : c.pend = j :: rest) (hh : (h = j ∧ tl = i) ∨ (h = i ∧ tl = j)) (hr : r h ≤ r tl) :
    OK I (c.pair h tl j rest) r t := by
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl', inj, cov, uz, sp, tot⟩ := hc
  have hhn : h ∉ c.heads := by grind
  constructor
  case cov =>
    simp only [Core.pair, Function.update_apply]
    intro a ha hra
    rcases cov a ha hra with h1 | h1 | h1 | ⟨g, hg, h1⟩
    · exact Or.inl (Finset.mem_insert_of_mem h1)
    · have h2 : i = a := Option.some.inj (hs.symm.trans h1)
      rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h, Finset.mem_insert_self _ _, by simp [h4, h2]⟩))
      · left; rw [h3, h2]; exact Finset.mem_insert_self _ _
    · rw [hp] at h1
      rcases List.mem_cons.1 h1 with h2 | h2
      · rcases hh with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · left; rw [h3, h2]; exact Finset.mem_insert_self _ _
        · exact Or.inr (Or.inr (Or.inr ⟨h, Finset.mem_insert_self _ _, by simp [h4, h2]⟩))
      · exact Or.inr (Or.inr (Or.inl h2))
    · have h2 : g ≠ h := fun h2 => hhn (h2 ▸ hg)
      exact Or.inr (Or.inr (Or.inr ⟨g, Finset.mem_insert_of_mem hg, by simp [h2, h1]⟩))
  case tot =>
    simp only [Core.pair, Function.update_apply]
    intro a
    refine ⟨?_, (tot a).2.1, ?_⟩
    · split_ifs
      · exact (tot j).1
      · exact (tot a).1
    · split_ifs
      · exact max_le (tot h).2.2 (tot tl).2.2
      · exact (tot a).2.2
  all_goals (try simp only [Core.pair, Function.update_apply])
  all_goals grind

theorem OK.dropS (hc : OK I c r t) (i : Fin n) (hp : c.pend = []) (hs : c.single = some i)
    (hr : r i = 0) : OK I c.dropS r t := by
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := hc
  constructor
  all_goals (try simp only [Core.dropS])
  all_goals grind

theorem OK.dissolve (hc : OK I c r t) (h : Fin n) (hp : c.pend = []) (hh : h ∈ c.heads)
    (hr : r h = 0) (hs : ∀ i, c.single = some i → 0 < r i) : OK I (c.dissolve h) r t := by
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := hc
  constructor <;> (try simp only [Core.dissolve, Core.hs, Function.update_apply]) <;> grind

theorem OK.load (hc : OK I c r t) (K' : Finset (Fin n)) (hp : c.pend = [])
    (hs : ∀ i, c.single = some i → 0 < r i)
    (hK' : ∀ j, j ∈ K' ↔ I.release j ≤ t) : OK I (c.load K') r t := by
  have hsz := I.size_pos
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := hc
  have hnd := (K' \ c.K).nodup_toList
  have hmem : ∀ j, j ∈ (K' \ c.K).toList ↔ j ∈ K' ∧ j ∉ c.K := by simp
  constructor <;> (try simp only [Core.load]) <;> grind

theorem OK.wait (hc : OK I c r t) (ht : t ≤ t') (hK' : ∀ j, j ∉ c.K → t' ≤ I.release j) :
    OK I c r t' := by
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := hc
  constructor <;> grind

theorem OK.runH (hc : OK I c r t) (h : Fin n) (τ : ℝ) (hh : h ∈ c.heads)
    (ok : RunOK I δ c r t h (c.hs h) (c.u h) τ) :
    OK I (c.runH h τ) (Function.update r h (r h - τ)) (t + τ) := by
  have hV := served_update I r h τ
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := hc
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := ok
  constructor <;> (try simp only [Core.runH, hV, Function.update_apply]) <;> grind

theorem OK.runS (hc : OK I c r t) (i : Fin n) (τ : ℝ) (hi : c.single = some i)
    (ok : RunOK I δ c r t i (c.z i) (c.z i) τ) :
    OK I (c.runS i τ) (Function.update r i (r i - τ)) (t + τ) := by
  have hV := served_update I r i τ
  obtain ⟨r0, rle, w0, u0, z0, out, inK, hK, sK, pK, pn, tl, inj, cov, uz, sp, tot⟩ := hc
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := ok
  constructor <;> (try simp only [Core.runS, hV, Function.update_apply]) <;> grind

theorem OK.step (hc : OK I c r t) (hs : Step I δ c r t c' r' t') : OK I c' r' t' := by
  cases hs with
  | insS j rest hs hp => exact hc.insS j rest hs hp
  | pair j i h tl rest hs hp hh hr => exact hc.pair j i h tl rest hs hp hh hr
  | dropS i hp hs hr => exact hc.dropS i hp hs hr
  | dissolve h hp hh hr hs => exact hc.dissolve h hp hh hr hs
  | load K' hp hs hh hK hne => exact hc.load K' hp hs hK
  | wait _ hp hs hh ht hK hj => exact hc.wait ht hK
  | runH h τ hh ok => exact hc.runH h τ hh ok
  | runS i τ hi ok => exact hc.runS i τ hi ok

/-! ## Snapshots -/

namespace Core

/-- Groups are named by their head or single job. -/
def groups (c : Core n) : Finset (Fin n) := c.heads ∪ c.single.toFinset

theorem mem_groups (c : Core n) (g : Fin n) : g ∈ c.groups ↔ g ∈ c.heads ∨ c.single = some g := by
  simp [groups, Option.mem_def]

/-- The volume of a group. -/
def vol (c : Core n) (r : Fin n → ℝ) (g : Fin n) : ℝ :=
  r g + if g ∈ c.heads then r (c.tail g) else 0

/-- All scores and pending floors are at least `H`. -/
def Q (H : ℝ) (c : Core n) : Prop :=
  (∀ h ∈ c.heads, H ≤ c.hs h) ∧ (∀ i, c.single = some i → H ≤ c.z i) ∧ ∀ j ∈ c.pend, H ≤ c.w j

end Core

/-- Relation between the state `D, rD` just before a batch and a later state: (c) to (f). -/
structure Snap (H : ℝ) (D : Core n) (rD : Fin n → ℝ) (c : Core n) (r : Fin n → ℝ) : Prop where
  K : D.K ⊆ c.K
  old : ∀ h ∈ D.heads, h ∈ c.heads ∧ c.tail h = D.tail h ∧ r h = rD h ∧
    r (D.tail h) = rD (D.tail h) ∧ H ≤ c.hs h
  sig : ∀ σ, D.single = some σ → 0 < rD σ ∧ rD σ = r σ + c.u σ ∧ c.u σ ≤ H ∧ H ≤ c.z σ
  fol : ∀ σ, D.single = some σ → ∃ f, H ≤ c.z f ∧ rD σ ≤ r f ∧
    (c.single = some f ∨ f ∈ c.pend ∨ ∃ h ∈ c.heads, h ∉ D.heads ∧ c.tail h = f)
  new : ∀ j, j ∉ D.K → c.u j ≤ H ∧ rD j ≤ r j + c.u j + c.z j ∧ rD j ≤ r j + c.u j + H

variable {D : Core n} {rD : Fin n → ℝ}

theorem le_upd (z : Fin n → ℝ) (j : Fin n) (v : ℝ) (hv : z j ≤ v) (f : Fin n) :
    z f ≤ Function.update z j v f := by
  by_cases h : f = j
  · subst h; simpa using hv
  · simp [h]

theorem Snap.insS (hS : Snap H D rD c r) (j : Fin n) (rest : List (Fin n))
    (hs : c.single = none) (hp : c.pend = j :: rest) : Snap H D rD (c.insS j rest) r := by
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  have hup : ∀ f, c.z f ≤ (c.insS j rest).z f := le_upd _ _ _ (le_max_left _ _)
  constructor
  case K => exact sk
  case old => exact old
  case sig =>
    intro σ hσ
    obtain ⟨s1, s2, s3, s4⟩ := sig σ hσ
    exact ⟨s1, s2, s3, s4.trans (hup σ)⟩
  case new =>
    intro a ha
    obtain ⟨s1, s2, s3⟩ := new a ha
    exact ⟨s1, s2.trans (add_le_add le_rfl (hup a)), s3⟩
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr, hf⟩ := fol σ hσ
    refine ⟨f, hz.trans (hup f), hr, ?_⟩
    rcases hf with h1 | h1 | h1
    · rw [hs] at h1; cases h1
    · rw [hp] at h1
      rcases List.mem_cons.1 h1 with h2 | h2
      · left; rw [h2]; rfl
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)

theorem Snap.pair (hc : OK I c r t) (hS : Snap H D rD c r) (j i h tl : Fin n)
    (rest : List (Fin n)) (hs : c.single = some i)
    (hp : c.pend = j :: rest) (hh : (h = j ∧ tl = i) ∨ (h = i ∧ tl = j)) (hr : r h ≤ r tl) :
    Snap H D rD (c.pair h tl j rest) r := by
  obtain ⟨r0, -, w0, u0, z0, -, -, hK, sK, pK, pn, tl', inj, -, uz, -, -⟩ := hc
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  have hhn : h ∉ c.heads := by grind
  have hhD : h ∉ D.heads := fun h1 => hhn (old h h1).1
  have hup : ∀ f, c.z f ≤ (c.pair h tl j rest).z f := le_upd _ _ _ (le_max_right _ _)
  constructor
  case K => exact sk
  case old =>
    intro a ha
    obtain ⟨o1, o2, o3, o4, o5⟩ := old a ha
    have hne : a ≠ h := fun e => hhD (e ▸ ha)
    refine ⟨Finset.mem_insert_of_mem o1, ?_, o3, o4, ?_⟩
    · simp [Core.pair, hne, o2]
    · simpa [Core.pair, Core.hs, hne] using o5
  case sig =>
    intro σ hσ
    obtain ⟨s1, s2, s3, s4⟩ := sig σ hσ
    exact ⟨s1, s2, s3, s4.trans (hup σ)⟩
  case new =>
    intro a ha
    obtain ⟨s1, s2, s3⟩ := new a ha
    exact ⟨s1, s2.trans (add_le_add le_rfl (hup a)), s3⟩
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr', hf⟩ := fol σ hσ
    by_cases hf' : f = h ∨ f = tl
    · refine ⟨tl, ?_, ?_, Or.inr (Or.inr ⟨h, Finset.mem_insert_self _ _, hhD, ?_⟩)⟩
      · have h1 : (c.pair h tl j rest).z tl = max (c.z h) (c.z tl) := by simp [Core.pair]
        rw [h1]
        rcases hf' with h2 | h2 <;> subst h2
        · exact hz.trans (le_max_left _ _)
        · exact hz.trans (le_max_right _ _)
      · rcases hf' with h2 | h2 <;> subst h2
        · exact hr'.trans hr
        · exact hr'
      · simp [Core.pair]
    · refine ⟨f, hz.trans (hup f), hr', ?_⟩
      rcases hf with h1 | h1 | ⟨g, hg, hgD, h1⟩
      · have h2 : i = f := Option.some.inj (hs.symm.trans h1)
        exact absurd (by rcases hh with h3 | h3 <;> simp [h3, h2]) hf'
      · rw [hp] at h1
        rcases List.mem_cons.1 h1 with h2 | h2
        · exact absurd (by rcases hh with h3 | h3 <;> simp [h3, h2]) hf'
        · exact Or.inr (Or.inl h2)
      · have hne : g ≠ h := fun e => hhn (e ▸ hg)
        exact Or.inr (Or.inr ⟨g, Finset.mem_insert_of_mem hg, hgD, by simp [Core.pair, hne, h1]⟩)

theorem Snap.dropS (hS : Snap H D rD c r) (i : Fin n) (hs : c.single = some i)
    (hr : r i = 0) : Snap H D rD c.dropS r := by
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  constructor
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr, hf⟩ := fol σ hσ
    clear fol
    have := (sig σ hσ).1
    refine ⟨f, hz, hr, ?_⟩
    simp only [Core.dropS]; grind
  all_goals clear fol
  all_goals (try simp only [Core.dropS, Core.hs] at *)
  all_goals grind

theorem Snap.dissolve (hc : OK I c r t) (hS : Snap H D rD c r) (hD : ∀ h ∈ D.heads, 0 < rD h)
    (h : Fin n) (hp : c.pend = [])
    (hh : h ∈ c.heads) (hr : r h = 0) : Snap H D rD (c.dissolve h) r := by
  obtain ⟨r0, -, w0, u0, z0, -, -, hK, sK, pK, pn, tl, inj, -, uz, -, -⟩ := hc
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  have hhD : h ∉ D.heads := by
    intro h1
    have h2 := (old h h1).2.2.1
    have h3 := hD h h1
    linarith
  have hup : ∀ f, c.z f ≤ (c.dissolve h).z f := le_upd _ _ _ (le_max_left _ _)
  constructor
  case K => exact sk
  case old =>
    intro a ha
    obtain ⟨o1, o2, o3, o4, o5⟩ := old a ha
    have hne : a ≠ h := fun e => hhD (e ▸ ha)
    have hne' : a ≠ c.tail h := fun e => (tl h hh).2.1 (e ▸ o1)
    refine ⟨Finset.mem_erase.2 ⟨hne, o1⟩, o2, o3, o4, ?_⟩
    simpa [Core.dissolve, Core.hs, hne'] using o5
  case sig =>
    intro σ hσ
    obtain ⟨s1, s2, s3, s4⟩ := sig σ hσ
    exact ⟨s1, s2, s3, s4.trans (hup σ)⟩
  case new =>
    intro a ha
    obtain ⟨s1, s2, s3⟩ := new a ha
    exact ⟨s1, s2.trans (add_le_add le_rfl (hup a)), s3⟩
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr, hf⟩ := fol σ hσ
    refine ⟨f, hz.trans (hup f), hr, ?_⟩
    rcases hf with h1 | h1 | ⟨g, hg, hgD, h1⟩
    · exact Or.inl h1
    · rw [hp] at h1; simp at h1
    · by_cases hgh : g = h
      · right; left
        rw [← h1, hgh]
        exact List.mem_singleton.2 rfl
      · exact Or.inr (Or.inr ⟨g, Finset.mem_erase.2 ⟨hgh, hg⟩, hgD, h1⟩)

theorem Snap.load (hS : Snap H D rD c r) (K' : Finset (Fin n)) (hK : c.K ⊆ K')
    (hp : c.pend = []) : Snap H D rD (c.load K') r := by
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  constructor
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr, hf⟩ := fol σ hσ
    clear fol
    refine ⟨f, hz, hr, ?_⟩
    simp only [Core.load]; grind
  case K => exact sk.trans hK
  all_goals assumption

theorem Snap.runH (hc : OK I c r t) (hS : Snap H D rD c r) (h : Fin n) (τ : ℝ)
    (hh : h ∈ c.heads) (hx : c.hs h < H) (hy : c.u h + τ ≤ H) :
    Snap H D rD (c.runH h τ) (Function.update r h (r h - τ)) := by
  obtain ⟨r0, -, w0, u0, z0, -, -, hK, sK, pK, pn, tl, inj, -, uz, -, -⟩ := hc
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  constructor
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr, hf⟩ := fol σ hσ
    clear fol
    have : f ≠ h := by grind
    refine ⟨f, hz, ?_, hf⟩
    simpa [this] using hr
  all_goals clear fol
  all_goals (try simp only [Core.runH, Core.hs, Function.update_apply] at *)
  all_goals grind

theorem Snap.runS (hc : OK I c r t) (hS : Snap H D rD c r) (i : Fin n) (τ : ℝ)
    (hi : c.single = some i) (hx : c.z i < H) (hy : c.z i + τ ≤ H) :
    Snap H D rD (c.runS i τ) (Function.update r i (r i - τ)) := by
  obtain ⟨r0, -, w0, u0, z0, -, -, hK, sK, pK, pn, tl, inj, -, uz, -, -⟩ := hc
  obtain ⟨sk, old, sig, fol, new⟩ := hS
  constructor
  case fol =>
    intro σ hσ
    obtain ⟨f, hz, hr, hf⟩ := fol σ hσ
    clear fol
    have : f ≠ i := by grind
    refine ⟨f, ?_, ?_, hf⟩
    · simpa [Core.runS, this] using hz
    · simpa [this] using hr
  all_goals clear fol
  all_goals (try simp only [Core.runS, Core.hs, Function.update_apply] at *)
  all_goals grind

theorem lt_of_not_Q {g : Fin n} {x y τ : ℝ} (ok : RunOK I δ c r t g x y τ) (hQ : ¬ c.Q H) :
    x < H := by
  by_contra h
  rw [not_lt] at h
  refine hQ ⟨fun a ha => h.trans (ok.minH a ha), fun a ha => h.trans (ok.minS a ha), ?_⟩
  rw [ok.pend]; simp

/-- (c) to (f) are kept by a step, as long as some score is below `H`. -/
theorem Snap.step (hδ : 0 < δ) {e : ℕ} (hH : H = δ * 2 ^ e) (hc : OK I c r t)
    (hS : Snap H D rD c r) (hD : ∀ h ∈ D.heads, 0 < rD h) (hQ : ¬ c.Q H)
    (hs : Step I δ c r t c' r' t') : Snap H D rD c' r' := by
  cases hs with
  | insS j rest hs hp => exact hS.insS j rest hs hp
  | pair j i h tl rest hs hp hh hr => exact hS.pair hc j i h tl rest hs hp hh hr
  | dropS i hp hs hr => exact hS.dropS i hs hr
  | dissolve h hp hh hr hs => exact hS.dissolve hc hD h hp hh hr
  | load K' hp hs hh hK hne => exact hS.load K' (fun j hj => (hK j).2 (hc.inK j hj)) hp
  | wait _ hp hs hh ht hK hj => exact hS
  | runH h τ hh ok =>
    have hx := lt_of_not_Q ok hQ
    exact hS.runH hc h τ hh hx (ok.leup.trans (by rw [hH] at hx ⊢; exact up_le hδ hx))
  | runS i τ hi ok =>
    have hx := lt_of_not_Q ok hQ
    exact hS.runS hc i τ hi hx (ok.leup.trans (by rw [hH] at hx ⊢; exact up_le hδ hx))

/-- (a): only a new batch can bring scores below `H`. -/
theorem Q_step (hQ : c.Q H) (hs : Step I δ c r t c' r' t') :
    c'.Q H ∨ ∃ K', c' = c.load K' ∧ r' = r ∧ t' = t ∧ c.pend = [] ∧
      (∀ i, c.single = some i → 0 < r i) ∧ (∀ h ∈ c.heads, 0 < r h) ∧
      ∀ j, j ∈ K' ↔ I.release j ≤ t := by
  obtain ⟨q1, q2, q3⟩ := hQ
  cases hs with
  | load K' hp hs hh hK hne => exact Or.inr ⟨K', rfl, rfl, rfl, hp, hs, hh, hK⟩
  | insS j rest hs hp =>
    left
    refine ⟨?_, ?_, ?_⟩ <;>
      (try simp only [Core.insS, Core.hs, Function.update_apply] at *) <;> grind
  | pair j i h tl rest hs hp hh hr =>
    left
    refine ⟨?_, ?_, ?_⟩ <;>
      (try simp only [Core.pair, Core.hs, Function.update_apply] at *) <;> grind
  | dropS i hp hs hr =>
    left
    refine ⟨?_, ?_, ?_⟩ <;> (try simp only [Core.dropS, Core.hs] at *) <;> grind
  | dissolve h hp hh hr hs =>
    left
    refine ⟨?_, ?_, ?_⟩ <;>
      (try simp only [Core.dissolve, Core.hs, Function.update_apply] at *) <;> grind
  | wait _ hp hs hh ht hK hj => exact Or.inl ⟨q1, q2, q3⟩
  | runH h τ hh ok =>
    have := ok.pos
    left
    refine ⟨?_, ?_, ?_⟩ <;>
      (try simp only [Core.runH, Core.hs, Function.update_apply] at *) <;> grind
  | runS i τ hi ok =>
    have := ok.pos
    left
    refine ⟨?_, ?_, ?_⟩ <;>
      (try simp only [Core.runS, Core.hs, Function.update_apply] at *) <;> grind

/-! ## Counting groups -/

/-- Facts on the state before a batch. -/
structure Stat (D : Core n) (rD : Fin n → ℝ) : Prop where
  h : ∀ h ∈ D.heads, 0 < rD h ∧ h ∈ D.K ∧ D.tail h ∈ D.K
  s : ∀ σ, D.single = some σ → σ ∈ D.K ∧ ∀ h ∈ D.heads, h ≠ σ ∧ D.tail h ≠ σ

/-- The jobs of a set of groups. -/
def Core.jobsOf (c : Core n) (G : Finset (Fin n)) : Finset (Fin n) :=
  G ∪ (G.filter (· ∈ c.heads)).image c.tail

theorem Core.mem_jobsOf (c : Core n) (G : Finset (Fin n)) (j : Fin n) :
    j ∈ c.jobsOf G ↔ j ∈ G ∨ ∃ h ∈ G, h ∈ c.heads ∧ c.tail h = j := by
  simp [Core.jobsOf, and_assoc]

theorem sum_vol (hc : OK I c r t) (G : Finset (Fin n)) (hG : G ⊆ c.groups) :
    ∑ g ∈ G, c.vol r g = ∑ j ∈ c.jobsOf G, r j := by
  unfold Core.vol Core.jobsOf
  rw [Finset.sum_add_distrib, Finset.sum_union, Finset.sum_image, Finset.sum_filter]
  · intro a ha b hb hab
    exact hc.inj a (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2 b
      (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2 hab
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hb
    have h1 := hc.tl h (Finset.mem_filter.1 hh).2
    rcases (c.mem_groups _).1 (hG ha) with h2 | h2
    · exact h1.2.1 h2
    · exact h1.2.2.1 h2

theorem vol_nonneg (hc : OK I c r t) (g : Fin n) : 0 ≤ c.vol r g := by
  unfold Core.vol
  have h1 := hc.r0 g
  have h2 := hc.r0 (c.tail g)
  split_ifs <;> linarith

theorem cover (hc : OK I c r t) (hp : c.pend = []) (Fo A : Finset (Fin n)) (hFo : Fo ⊆ c.groups)
    (hA : ∀ j ∈ A, j ∈ c.K) (hd : ∀ j ∈ A, j ∉ c.jobsOf Fo) :
    ∃ F1 ⊆ c.groups, F1.card ≤ A.card ∧
      ∑ g ∈ Fo, c.vol r g + ∑ j ∈ A, r j ≤ ∑ g ∈ Fo ∪ F1, c.vol r g := by
  classical
  have h1 : ∀ j, ∃ g, j ∈ A → 0 < r j → g ∈ c.groups ∧ (j = g ∨ (g ∈ c.heads ∧ c.tail g = j)) := by
    intro j
    by_cases hj : j ∈ A ∧ 0 < r j
    · rcases hc.cov j (hA j hj.1) hj.2 with h | h | h | ⟨h, hh, hh'⟩
      · exact ⟨j, fun _ _ => ⟨(c.mem_groups _).2 (Or.inl h), Or.inl rfl⟩⟩
      · exact ⟨j, fun _ _ => ⟨(c.mem_groups _).2 (Or.inr h), Or.inl rfl⟩⟩
      · rw [hp] at h; simp at h
      · exact ⟨h, fun _ _ => ⟨(c.mem_groups _).2 (Or.inl hh), Or.inr ⟨hh, hh'⟩⟩⟩
    · exact ⟨j, fun a b => absurd ⟨a, b⟩ hj⟩
  choose γ hγ using h1
  set A' := A.filter (0 < r ·) with hA'
  have hsub : A'.image γ ⊆ c.groups := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hg
    exact (hγ j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).1
  refine ⟨A'.image γ, hsub, Finset.card_image_le.trans (Finset.card_filter_le _ _), ?_⟩
  have h2 : ∑ j ∈ A, r j ≤ ∑ j ∈ A', r j := by
    rw [hA', Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h
    · exact le_rfl
    · exact not_lt.1 h
  rw [sum_vol hc _ hFo, sum_vol hc _ (Finset.union_subset hFo hsub)]
  have h3 : ∑ j ∈ c.jobsOf Fo, r j + ∑ j ∈ A', r j = ∑ j ∈ c.jobsOf Fo ∪ A', r j := by
    rw [Finset.sum_union]
    rw [Finset.disjoint_right]
    exact fun a ha => hd a (Finset.mem_filter.1 ha).1
  have h4 : ∑ j ∈ c.jobsOf Fo ∪ A', r j ≤ ∑ j ∈ c.jobsOf (Fo ∪ A'.image γ), r j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Core.mem_jobsOf]
      rcases Finset.mem_union.1 hj with h | h
      · rcases (c.mem_jobsOf _ _).1 h with h | ⟨a, ha, h⟩
        · exact Or.inl (Finset.mem_union_left _ h)
        · exact Or.inr ⟨a, Finset.mem_union_left _ ha, h⟩
      · have h5 := (hγ j (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2).2
        have h6 : γ j ∈ Fo ∪ A'.image γ :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
        rcases h5 with h5 | h5
        · left; rw [h5]; exact h6
        · exact Or.inr ⟨γ j, h6, h5⟩
    · intro j _ _
      exact hc.r0 j
  linarith

theorem card_split {α : Type*} [DecidableEq α] (F : Finset α) (p : α → Prop) [DecidablePred p] :
    F.card = (F.filter p).card + (F.filter fun a => ¬ p a).card := by
  have := Finset.sum_filter_add_sum_filter_not F p (fun _ => 1)
  simpa using this.symm

/-- The combinatorial part of the main estimate. -/
theorem comb (hδ : 0 < δ) {e : ℕ} (hc : OK I c r t) (hp : c.pend = []) (hst : Stat D rD)
    (hS : Snap (δ * 2 ^ e) D rD c r)
    (low : ∀ e', e = e' + 1 → ∀ h ∈ c.heads, δ * 2 ^ e' ≤ c.hs h)
    (F : Finset (Fin n)) (hF : F ⊆ D.groups) (B : Finset (Fin n))
    (hB : ∀ j ∈ B, j ∈ c.K ∧ j ∉ D.K) :
    (∃ F' ⊆ c.groups, F'.card ≤ F.card + 8 * B.card ∧
      ∑ g ∈ F, D.vol rD g + ∑ j ∈ B, rD j ≤ ∑ g ∈ F', c.vol r g + 6 * B.card * δ) ∨
    c.groups.card ≤ F.card + 8 * B.card := by
  classical
  have hH : 0 < δ * 2 ^ e := by positivity
  set H := δ * 2 ^ e with hHdef
  set Fo := F.filter (· ∈ D.heads) with hFo
  set Fs := F.filter (fun a => ¬ a ∈ D.heads) with hFs
  have hcard : F.card = Fo.card + Fs.card := card_split F _
  have hsum : ∑ g ∈ Fo, D.vol rD g + ∑ g ∈ Fs, D.vol rD g = ∑ g ∈ F, D.vol rD g :=
    Finset.sum_filter_add_sum_filter_not F _ _
  have hs1 : ∀ σ ∈ Fs, D.single = some σ := by
    intro σ hσ
    have h1 := Finset.mem_filter.1 hσ
    exact ((D.mem_groups σ).1 (hF h1.1)).resolve_left h1.2
  have hs2 : Fs.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact Option.some.inj ((hs1 a ha).symm.trans (hs1 b hb))
  have hs3 : ∑ g ∈ Fs, D.vol rD g = ∑ g ∈ Fs, rD g := by
    apply Finset.sum_congr rfl
    intro g hg
    simp [Core.vol, (Finset.mem_filter.1 hg).2]
  have ho1 : ∑ g ∈ Fo, D.vol rD g = ∑ g ∈ Fo, c.vol r g := by
    apply Finset.sum_congr rfl
    intro g hg
    have h1 := (Finset.mem_filter.1 hg).2
    obtain ⟨h2, h3, h4, h5, -⟩ := hS.old g h1
    simp only [Core.vol, h1, h2, ite_true, h3, h4, h5]
  have ho2 : Fo ⊆ c.groups := fun g hg =>
    (c.mem_groups g).2 (Or.inl (hS.old g (Finset.mem_filter.1 hg).2).1)
  rcases Finset.eq_empty_or_nonempty B with hB0 | hB0
  · left
    subst hB0
    rcases Finset.eq_empty_or_nonempty Fs with h0 | ⟨σ, hσ⟩
    · refine ⟨Fo, ho2, by omega, ?_⟩
      rw [← hsum, ho1, h0]; simp
    · obtain ⟨f, hz, hr, hf⟩ := hS.fol σ (hs1 σ hσ)
      have hg : ∃ g ∈ c.groups, g ∉ D.heads ∧ r f ≤ c.vol r g := by
        rcases hf with h1 | h1 | ⟨h, hh, hhD, h1⟩
        · refine ⟨f, (c.mem_groups f).2 (Or.inr h1), fun h2 => ?_, ?_⟩
          · exact (hc.sK f h1).2 (hS.old f h2).1
          · simp [Core.vol, (hc.sK f h1).2]
        · rw [hp] at h1; simp at h1
        · refine ⟨h, (c.mem_groups h).2 (Or.inl hh), hhD, ?_⟩
          have := hc.r0 h
          simp only [Core.vol, hh, ite_true, h1]
          linarith
      obtain ⟨g, hg, hgD, hgv⟩ := hg
      have hFs1 : Fs = {σ} :=
        Finset.eq_singleton_iff_unique_mem.2 ⟨hσ, fun a ha =>
          Option.some.inj ((hs1 a ha).symm.trans (hs1 σ hσ))⟩
      have hgn : g ∉ Fo := fun h => hgD (Finset.mem_filter.1 h).2
      refine ⟨insert g Fo, Finset.insert_subset hg ho2, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hgn, hcard, hFs1]; simp
      · rw [Finset.sum_insert hgn, ← hsum, ho1, hs3, hFs1]
        simp only [Finset.sum_singleton, Finset.sum_empty, Finset.card_empty]
        push_cast
        linarith
  · have hb : 1 ≤ B.card := hB0.card_pos
    have hdisj : Disjoint Fs B := by
      rw [Finset.disjoint_left]
      intro a ha hb
      exact (hB a hb).2 (hst.s a (hs1 a ha)).1
    obtain ⟨F1, hF1, hF1c, hF1s⟩ := cover hc hp Fo (Fs ∪ B) ho2
      (by
        intro j hj
        rcases Finset.mem_union.1 hj with h | h
        · exact hS.K (hst.s j (hs1 j h)).1
        · exact (hB j h).1)
      (by
        intro j hj hj'
        rcases (c.mem_jobsOf _ _).1 hj' with h1 | ⟨h, h1, h2, h3⟩
        · have h4 := (Finset.mem_filter.1 h1).2
          rcases Finset.mem_union.1 hj with h | h
          · exact (Finset.mem_filter.1 h).2 h4
          · exact (hB j h).2 (hst.h j h4).2.1
        · have h4 := (Finset.mem_filter.1 h1).2
          rw [(hS.old h h4).2.1] at h3
          rcases Finset.mem_union.1 hj with h5 | h5
          · exact ((hst.s j (hs1 j h5)).2 h h4).2 h3
          · exact (hB j h5).2 (h3 ▸ (hst.h h h4).2.2))
    rw [Finset.card_union_of_disjoint hdisj] at hF1c
    rw [Finset.sum_union hdisj] at hF1s
    have l1 : ∑ j ∈ Fs, rD j ≤ ∑ j ∈ Fs, r j + H := by
      have : ∑ j ∈ Fs, rD j ≤ ∑ j ∈ Fs, (r j + H) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨-, h1, h2, -⟩ := hS.sig j (hs1 j hj)
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
      have h2 : (Fs.card : ℝ) * H ≤ 1 * H :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs2) hH.le
      linarith
    have l2 : ∑ j ∈ B, rD j ≤ ∑ j ∈ B, r j + B.card * (2 * H) := by
      have : ∑ j ∈ B, rD j ≤ ∑ j ∈ B, (r j + 2 * H) := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨h1, -, h2⟩ := hS.new j (hB j hj).2
        linarith
      rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
    have hbR : (1 : ℝ) ≤ B.card := by exact_mod_cast hb
    have hU : (Fo ∪ F1).card ≤ F.card + B.card := by
      have := Finset.card_union_le Fo F1
      omega
    have hUs : Fo ∪ F1 ⊆ c.groups := Finset.union_subset ho2 hF1
    have total : ∑ g ∈ F, D.vol rD g + ∑ j ∈ B, rD j ≤
        ∑ g ∈ Fo ∪ F1, c.vol r g + (1 + 2 * B.card) * H := by
      rw [← hsum, ho1, hs3]
      nlinarith
    rcases e with _ | e
    · left
      refine ⟨Fo ∪ F1, hUs, by omega, total.trans ?_⟩
      have : H = δ := by simp [hHdef]
      rw [this]
      nlinarith
    · set L := δ * 2 ^ e with hL
      have hHL : H = 2 * L := by rw [hHdef, hL]; ring
      have hL0 : 0 < L := by positivity
      by_cases hP : 2 + 4 * B.card ≤ (c.heads \ (Fo ∪ F1)).card
      · left
        obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq hP
        have hXd : Disjoint (Fo ∪ F1) X := by
          rw [Finset.disjoint_right]
          exact fun a ha => (Finset.mem_sdiff.1 (hX ha)).2
        refine ⟨(Fo ∪ F1) ∪ X, Finset.union_subset hUs fun a ha =>
          (c.mem_groups a).2 (Or.inl (Finset.mem_sdiff.1 (hX ha)).1), ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hXd]; omega
        · rw [Finset.sum_union hXd]
          have h1 : ∑ _g ∈ X, L ≤ ∑ g ∈ X, c.vol r g := by
            apply Finset.sum_le_sum
            intro g hg
            have h2 := (Finset.mem_sdiff.1 (hX hg)).1
            have h3 := low e rfl g h2
            obtain ⟨-, -, -, -, -, h4, h5⟩ := hc.tl g h2
            have h6 := hc.r0 g
            have h7 : c.hs g ≤ r (c.tail g) := max_le h4 (by linarith)
            simp only [Core.vol, h2, ite_true]
            linarith
          rw [Finset.sum_const, nsmul_eq_mul, hXc] at h1
          push_cast at h1
          rw [hHL] at total
          nlinarith
      · right
        have h1 : c.groups ⊆ ((Fo ∪ F1) ∪ (c.heads \ (Fo ∪ F1))) ∪ c.single.toFinset := by
          intro g hg
          rcases Finset.mem_union.1 hg with h | h
          · apply Finset.mem_union_left
            by_cases h' : g ∈ Fo ∪ F1
            · exact Finset.mem_union_left _ h'
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, h'⟩)
          · exact Finset.mem_union_right _ h
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_union_le ((Fo ∪ F1) ∪ (c.heads \ (Fo ∪ F1))) c.single.toFinset
        have h4 := Finset.card_union_le (Fo ∪ F1) (c.heads \ (Fo ∪ F1))
        have h5 : c.single.toFinset.card ≤ 1 := by
          cases c.single <;> simp
        omega

/-! ## The main estimate -/

/-- Remaining work of job `j` in the schedule `S`. -/
def rS (S : Schedule I) (j : Fin n) (t : ℝ) : ℝ := max (I.size j - S.service j t) 0

/-- Remaining work of `S` minus remaining work of the scheduler. -/
def Inv (S : Schedule I) (c : Core n) (r : Fin n → ℝ) (t : ℝ) : ℝ := ∑ j ∈ c.K, (rS S j t - r j)

def Est (S : Schedule I) (δ : ℝ) (c : Core n) (r : Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ J ⊆ c.K, ∃ F ⊆ c.groups, F.card ≤ 8 * J.card ∧
    ∑ j ∈ J, rS S j t ≤ ∑ g ∈ F, c.vol r g + 6 * δ * J.card + Inv S c r t

/-- What is known about the state `D, rD` just before a batch (bound (2) of the proof). -/
def Good (S : Schedule I) (δ : ℝ) (D : Core n) (rD : Fin n → ℝ) (ι : ℝ) (K1 : Finset (Fin n))
    (tD : ℝ) : Prop :=
  ∀ K', K1 ⊆ K' → ∀ J ⊆ K', ∃ F ⊆ D.groups, ∃ B ⊆ K', (∀ j ∈ B, j ∉ D.K) ∧
    F.card + 8 * B.card ≤ 8 * J.card ∧ ∀ t, tD ≤ t →
      ∑ j ∈ J, rS S j t ≤ ∑ g ∈ F, D.vol rD g + ∑ j ∈ B, rD j +
        6 * δ * ((J.card : ℝ) - B.card) + ι

def MainInv (S : Schedule I) (δ : ℝ) (c : Core n) (r : Fin n → ℝ) (t : ℝ) : Prop :=
  ∀ e : ℕ, c.Q (δ * 2 ^ e) ∨ ∃ D rD ι K1 tD, Good S δ D rD ι K1 tD ∧ Stat D rD ∧
    Snap (δ * 2 ^ e) D rD c r ∧ K1 ⊆ c.K ∧ tD ≤ t ∧ ι ≤ Inv S c r t

theorem rS_nonneg (S : Schedule I) (j : Fin n) (t : ℝ) : 0 ≤ rS S j t := le_max_right _ _

theorem est_all (S : Schedule I) (hδ : 0 < δ) (hc : OK I c r t) (hp : c.pend = [])
    (J : Finset (Fin n)) (hJ : J ⊆ c.K) :
    ∑ j ∈ J, rS S j t ≤ ∑ g ∈ c.groups, c.vol r g + 6 * δ * J.card + Inv S c r t := by
  obtain ⟨F1, h1, -, h2⟩ := cover hc hp ∅ c.K (Finset.empty_subset _) (fun j hj => hj)
    (by intro j _; simp [Core.jobsOf])
  rw [Finset.sum_empty, Finset.empty_union, zero_add] at h2
  have h3 : ∑ g ∈ F1, c.vol r g ≤ ∑ g ∈ c.groups, c.vol r g :=
    Finset.sum_le_sum_of_subset_of_nonneg h1 fun g _ _ => vol_nonneg hc g
  have h4 : ∑ j ∈ J, rS S j t ≤ ∑ j ∈ c.K, rS S j t :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun g _ _ => rS_nonneg S g t
  have h5 : Inv S c r t = ∑ j ∈ c.K, rS S j t - ∑ j ∈ c.K, r j := Finset.sum_sub_distrib _ _
  have h6 : 0 ≤ 6 * δ * J.card := by positivity
  linarith

theorem est (S : Schedule I) (hδ : 0 < δ) (hc : OK I c r t) (hp : c.pend = [])
    (hM : MainInv S δ c r t) : Est S δ c r t := by
  classical
  intro J hJ
  by_cases hcount : c.groups.card ≤ 8 * J.card
  · exact ⟨c.groups, subset_rfl, hcount, est_all S hδ hc hp J hJ⟩
  have hne : c.groups.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨g, hg, hmin⟩ := Finset.exists_min_image c.groups
    (fun g => if g ∈ c.heads then c.hs g else c.z g) hne
  set x := (if g ∈ c.heads then c.hs g else c.z g) with hx
  have hQ : ¬ c.Q (δ * 2 ^ lev δ x) := by
    intro hQ
    have h1 : x < δ * 2 ^ lev δ x := lt_up hδ x
    rcases (c.mem_groups g).1 hg with h | h
    · have := hQ.1 g h
      rw [hx, ite_eq_left h] at h1
      rw [hx, ite_eq_left h] at this
      linarith
    · have := hQ.2.1 g h
      rw [hx, ite_eq_right (hc.sK g h).2] at h1
      rw [hx, ite_eq_right (hc.sK g h).2] at this
      linarith
  obtain ⟨D, rD, ι, K1, tD, hGood, hst, hSn, hK1, htD, hι⟩ := (hM (lev δ x)).resolve_left hQ
  obtain ⟨F, hF, B, hB, hBD, hcard, hsum⟩ := hGood c.K hK1 J hJ
  have hsum := hsum t htD
  rcases comb hδ hc hp hst hSn (by
      intro e' he' h hh
      have h1 := le_of_lev hδ he'
      have h2 := hmin h ((c.mem_groups h).2 (Or.inl hh))
      simp only [hh, ite_true] at h2
      exact h1.trans h2) F hF B (fun j hj => ⟨hB hj, hBD j hj⟩) with ⟨F', h1, h2, h3⟩ | h1
  · refine ⟨F', h1, h2.trans hcard, ?_⟩
    linarith
  · exact absurd (h1.trans hcard) hcount

/-! ## The invariant of the estimate is kept -/

theorem rS_anti (S : Schedule I) (j : Fin n) {s t : ℝ} (h : s ≤ t) : rS S j t ≤ rS S j s :=
  max_le_max (sub_le_sub_left (S.mono j h) _) le_rfl

theorem rS_out (S : Schedule I) (j : Fin n) {t : ℝ} (h : t ≤ I.release j) :
    rS S j t = I.size j := by
  unfold rS
  rw [S.start j t h, sub_zero, max_eq_left (I.size_pos j).le]

theorem rS_le_size (S : Schedule I) (j : Fin n) (t : ℝ) : rS S j t ≤ I.size j := by
  rcases le_total t (I.release j) with h | h
  · exact (rS_out S j h).le
  · exact (rS_anti S j h).trans (rS_out S j le_rfl).le

theorem rS_drop (S : Schedule I) (K : Finset (Fin n)) {s t : ℝ} (h : s ≤ t) :
    ∑ j ∈ K, (rS S j s - rS S j t) ≤ t - s := by
  have h1 : ∑ j ∈ K, (rS S j s - rS S j t) ≤ ∑ j ∈ K, (S.service j t - S.service j s) := by
    apply Finset.sum_le_sum
    intro j _
    have h2 := S.mono j h
    have h3 : I.size j - S.service j t ≤ rS S j t := le_max_left _ _
    have h4 := rS_nonneg S j t
    have h5 : rS S j s ≤ rS S j t + (S.service j t - S.service j s) :=
      max_le (by linarith) (by linarith)
    linarith
  have h2 : ∑ j ∈ K, (S.service j t - S.service j s) ≤ ∑ j, (S.service j t - S.service j s) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      sub_nonneg.2 (S.mono j h)
  exact h1.trans (h2.trans (S.speed s t h))

theorem Inv_load (S : Schedule I) (hc : OK I c r t) (K' : Finset (Fin n)) (hK : c.K ⊆ K') :
    Inv S (c.load K') r t = Inv S c r t := by
  have h1 : ∑ j ∈ K' \ c.K, (rS S j t - r j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨h1, h2, -⟩ := hc.out j (Finset.mem_sdiff.1 hj).2
    rw [rS_out S j h1, h2, sub_self]
  have h2 := Finset.sum_sdiff (f := fun j => rS S j t - r j) hK
  rw [h1, zero_add] at h2
  exact h2.symm

theorem Inv_run (S : Schedule I) (g : Fin n) (hg : g ∈ c.K) (τ : ℝ) (hτ : 0 ≤ τ) :
    Inv S c r t ≤ ∑ j ∈ c.K, (rS S j (t + τ) - Function.update r g (r g - τ) j) := by
  have h1 := rS_drop S c.K (show t ≤ t + τ by linarith)
  have h2 : ∑ j ∈ c.K, (r j - Function.update r g (r g - τ) j) = τ := by
    rw [Finset.sum_eq_single g]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd hg h
  simp only [Inv, Finset.sum_sub_distrib] at h1 h2 ⊢
  linarith

theorem Inv_step (S : Schedule I) (hc : OK I c r t) (hs : Step I δ c r t c' r' t')
    (hne : ¬ (c.heads = ∅ ∧ c.single = none)) : Inv S c r t ≤ Inv S c' r' t' := by
  cases hs with
  | insS j rest hs hp => exact le_rfl
  | pair j i h tl rest hs hp hh hr => exact le_rfl
  | dropS i hp hs hr => exact le_rfl
  | dissolve h hp hh hr hs => exact le_rfl
  | load K' hp hs hh hK hne => exact (Inv_load S hc K' fun j hj => (hK j).2 (hc.inK j hj)).ge
  | wait _ hp hs hh ht hK hj => exact absurd ⟨hh, hs⟩ hne
  | runH h τ hh ok => exact Inv_run S h (hc.hK h hh) τ ok.pos.le
  | runS i τ hi ok => exact Inv_run S i (hc.sK i hi).1 τ ok.pos.le

theorem all_done (hc : OK I c r t) (hp : c.pend = []) (hh : c.heads = ∅) (hs : c.single = none) :
    ∀ j ∈ c.K, r j = 0 := by
  intro j hj
  by_contra h
  rcases hc.cov j hj (lt_of_le_of_ne (hc.r0 j) (Ne.symm h)) with h1 | h1 | h1 | ⟨a, h1, -⟩
  · rw [hh] at h1; simp at h1
  · rw [hs] at h1; cases h1
  · rw [hp] at h1; simp at h1
  · rw [hh] at h1; simp at h1

theorem Inv_nonneg (S : Schedule I) (hc : OK I c r t) (hs : Step I δ c r t c' r' t')
    (h0 : 0 ≤ Inv S c r t) : 0 ≤ Inv S c' r' t' := by
  by_cases hne : c.heads = ∅ ∧ c.single = none
  · cases hs with
    | insS j rest hs hp => exact h0
    | pair j i h tl rest hs hp hh hr => exact h0
    | dropS i hp hs hr => exact h0
    | dissolve h hp hh hr hs => exact h0
    | load K' hp hs hh hK hne =>
      exact h0.trans (Inv_load S hc K' fun j hj => (hK j).2 (hc.inK j hj)).ge
    | wait _ hp hs hh ht hK hj =>
      apply Finset.sum_nonneg
      intro j hj
      rw [all_done hc hp hh hs j hj, sub_zero]
      exact rS_nonneg S j _
    | runH h τ hh ok => rw [hne.1] at hh; simp at hh
    | runS i τ hi ok => rw [hne.2] at hi; cases hi
  · exact h0.trans (Inv_step S hc hs hne)

theorem Step.K_mono (hc : OK I c r t) (hs : Step I δ c r t c' r' t') : c.K ⊆ c'.K := by
  cases hs with
  | load K' hp hs hh hK hne => exact fun j hj => (hK j).2 (hc.inK j hj)
  | _ => exact subset_rfl

theorem Step.t_mono (hs : Step I δ c r t c' r' t') : t ≤ t' := by
  cases hs with
  | wait _ hp hs hh ht hK hj => exact ht
  | runH h τ hh ok => linarith [ok.pos]
  | runS i τ hi ok => linarith [ok.pos]
  | _ => exact le_rfl

theorem good_load (S : Schedule I) (hc : OK I c r t) (hE : Est S δ c r t)
    (K' : Finset (Fin n)) : Good S δ c r (Inv S c r t) K' t := by
  classical
  intro K2 _ J hJ
  obtain ⟨F, hF, hFc, hFs⟩ := hE (J ∩ c.K) Finset.inter_subset_right
  have hcard : (J ∩ c.K).card + (J \ c.K).card = J.card := Finset.card_inter_add_card_sdiff J c.K
  refine ⟨F, hF, J \ c.K, Finset.sdiff_subset.trans hJ, fun j hj => (Finset.mem_sdiff.1 hj).2,
    by omega, ?_⟩
  intro t2 ht2
  have h1 : ∑ j ∈ J ∩ c.K, rS S j t2 + ∑ j ∈ J \ c.K, rS S j t2 = ∑ j ∈ J, rS S j t2 :=
    Finset.sum_inter_add_sum_sdiff J c.K _
  have h2 : ∑ j ∈ J ∩ c.K, rS S j t2 ≤ ∑ j ∈ J ∩ c.K, rS S j t :=
    Finset.sum_le_sum fun j _ => rS_anti S j ht2
  have h3 : ∑ j ∈ J \ c.K, rS S j t2 ≤ ∑ j ∈ J \ c.K, r j := by
    apply Finset.sum_le_sum
    intro j hj
    rw [(hc.out j (Finset.mem_sdiff.1 hj).2).2.1]
    exact rS_le_size S j t2
  have h4 : (J.card : ℝ) - (J \ c.K).card = (J ∩ c.K).card := by
    rw [← hcard]; push_cast; ring
  rw [h4]
  linarith

theorem MainInv.step (S : Schedule I) (hδ : 0 < δ) (hc : OK I c r t) (hM : MainInv S δ c r t)
    (hs : Step I δ c r t c' r' t') : MainInv S δ c' r' t' := by
  intro e
  have hH : 0 < δ * 2 ^ e := by positivity
  by_cases hQ : c.Q (δ * 2 ^ e)
  · rcases Q_step hQ hs with h | ⟨K', rfl, rfl, rfl, hp, hps, hph, hK⟩
    · exact Or.inl h
    · right
      have hKK : c.K ⊆ K' := fun j hj => (hK j).2 (hc.inK j hj)
      refine ⟨c, r', Inv S c r' t', K', t', good_load S hc (est S hδ hc hp hM) K', ?_, ?_,
        subset_rfl, le_rfl, (Inv_load S hc K' hKK).ge⟩
      · refine ⟨fun h hh => ⟨hph h hh, hc.hK h hh, (hc.tl h hh).1⟩, fun σ hσ =>
          ⟨(hc.sK σ hσ).1, fun h hh => ⟨fun e => (hc.sK σ hσ).2 (e ▸ hh), fun e => ?_⟩⟩⟩
        exact (hc.tl h hh).2.2.1 (e ▸ hσ)
      · refine ⟨hKK, fun h hh => ⟨hh, rfl, rfl, rfl, hQ.1 h hh⟩, fun σ hσ => ?_, fun σ hσ =>
          ⟨σ, hQ.2.1 σ hσ, le_rfl, Or.inl hσ⟩, fun j hj => ?_⟩
        · have h1 : c.u σ = 0 := hc.uz σ (hc.sK σ hσ).2 (hps σ hσ)
          refine ⟨hps σ hσ, ?_, ?_, hQ.2.1 σ hσ⟩
          · change r' σ = r' σ + c.u σ
            rw [h1, add_zero]
          · change c.u σ ≤ _
            rw [h1]; exact hH.le
        · obtain ⟨-, -, -, h1, h2⟩ := hc.out j hj
          change c.u j ≤ _ ∧ r' j ≤ r' j + c.u j + c.z j ∧ r' j ≤ r' j + c.u j + _
          rw [h1, h2]
          exact ⟨hH.le, by linarith, by linarith⟩
  · right
    obtain ⟨D, rD, ι, K1, tD, h1, h2, h3, h4, h5, h6⟩ := (hM e).resolve_left hQ
    refine ⟨D, rD, ι, K1, tD, h1, h2, h3.step hδ rfl hc (fun h hh => (h2.h h hh).1) hQ hs,
      h4.trans (hs.K_mono hc), h5.trans hs.t_mono, ?_⟩
    by_cases hne : c.heads = ∅ ∧ c.single = none
    · cases hs with
      | wait _ hp hs hh ht hK hj =>
        exact absurd ⟨by simp [hh], by simp [hs], by simp [hp]⟩ hQ
      | insS j rest hs hp => exact h6
      | pair j i h tl rest hs hp hh hr => exact h6
      | dropS i hp hs hr => exact h6
      | dissolve h hp hh hr hs => exact h6
      | load K' hp hs hh hK hne =>
        exact h6.trans (Inv_load S hc K' fun j hj => (hK j).2 (hc.inK j hj)).ge
      | runH h τ hh ok => rw [hne.1] at hh; simp at hh
      | runS i τ hi ok => rw [hne.2] at hi; cases hi
    · exact h6.trans (Inv_step S hc hs hne)

/-- The state right after the start interval. -/
theorem start_main (S : Schedule I) (hδ : 0 < δ) (B0 : Finset (Fin n)) (j0 : Fin n) (hj0 : j0 ∈ B0)
    (d ρ0 : ℝ) (hd : 0 ≤ d) (hrel : ∀ j ∈ B0, ρ0 ≤ I.release j)
    (hmin : ∀ j ∈ B0, I.size j0 ≤ I.size j)
    (hr : ∀ j ∈ B0, r j = I.size j - if j = j0 then d else 0)
    (hr' : ∀ j, j ∉ B0 → r j = I.size j)
    (hK : c.K = B0) (hu : ∀ j, c.u j = 0) (hz : ∀ j, c.z j = 0) :
    MainInv S δ c r (ρ0 + d) ∧ 0 ≤ Inv S c r (ρ0 + d) := by
  classical
  set ρ := ρ0 + d with hρ
  have hW : ∑ j ∈ B0, (I.size j - rS S j ρ) ≤ d := by
    have h1 := rS_drop S B0 (show ρ0 ≤ ρ by linarith)
    have h2 : ∑ j ∈ B0, (rS S j ρ0 - rS S j ρ) = ∑ j ∈ B0, (I.size j - rS S j ρ) :=
      Finset.sum_congr rfl fun j hj => by rw [rS_out S j (hrel j hj)]
    linarith
  have hB : ∑ j ∈ B0, r j = ∑ j ∈ B0, I.size j - d := by
    rw [Finset.sum_congr rfl hr, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hj0]
  have hInv : Inv S c r ρ = d - ∑ j ∈ B0, (I.size j - rS S j ρ) := by
    unfold Inv
    rw [hK]
    simp only [Finset.sum_sub_distrib] at hB ⊢
    linarith
  refine ⟨?_, by rw [hInv]; linarith⟩
  intro e
  have hH : 0 < δ * 2 ^ e := by positivity
  right
  refine ⟨⟨∅, ∅, id, none, [], 0, 0, 0⟩, r, Inv S c r ρ, B0, ρ, ?_, ?_, ?_, hK.ge, le_rfl, le_rfl⟩
  · intro K' hK' J hJ
    have hnn : ∀ X : Finset (Fin n), 0 ≤ ∑ j ∈ X, (I.size j - rS S j ρ) := fun X =>
      Finset.sum_nonneg fun j _ => sub_nonneg.2 (rS_le_size S j ρ)
    have key : ∃ K2 ⊆ B0, K2.card ≤ (J ∩ B0).card ∧
        ∑ j ∈ J ∩ B0, rS S j ρ ≤ ∑ j ∈ K2, r j + Inv S c r ρ := by
      have hJ1 : J ∩ B0 ⊆ B0 := Finset.inter_subset_right
      generalize J ∩ B0 = J1 at hJ1
      have h1 := hnn J1
      rw [Finset.sum_sub_distrib] at h1
      by_cases hj : j0 ∈ J1
      · by_cases hall : J1 = B0
        · refine ⟨B0, subset_rfl, by rw [hall], ?_⟩
          rw [hall, hInv, hB, Finset.sum_sub_distrib]
          linarith
        · obtain ⟨i, hi, hiJ⟩ := Finset.exists_of_ssubset (hJ1.ssubset_of_ne hall)
          have hij : i ≠ j0 := fun h => hiJ (h ▸ hj)
          have hin : i ∉ J1.erase j0 := fun h => hiJ (Finset.mem_of_mem_erase h)
          refine ⟨insert i (J1.erase j0),
            Finset.insert_subset hi ((Finset.erase_subset _ _).trans hJ1), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hin, Finset.card_erase_add_one hj]
          · rw [Finset.sum_insert hin, hr i hi, ite_eq_right hij, hInv]
            have h2 : ∑ j ∈ J1.erase j0, r j = ∑ j ∈ J1.erase j0, I.size j := by
              apply Finset.sum_congr rfl
              intro j hj'
              rw [hr j (hJ1 (Finset.mem_of_mem_erase hj')),
                ite_eq_right (Finset.ne_of_mem_erase hj'), sub_zero]
            have h3 := Finset.add_sum_erase J1 I.size hj
            have h4 := hmin i hi
            rw [h2]
            linarith
      · refine ⟨J1, hJ1, le_rfl, ?_⟩
        have h2 : ∑ j ∈ J1, r j = ∑ j ∈ J1, I.size j := by
          apply Finset.sum_congr rfl
          intro j hj'
          have hne : j ≠ j0 := fun h => hj (h ▸ hj')
          rw [hr j (hJ1 hj'), ite_eq_right hne, sub_zero]
        rw [h2, hInv]
        linarith
    obtain ⟨K2, hK2, hK2c, hK2s⟩ := key
    have hdis : Disjoint K2 (J \ B0) := by
      rw [Finset.disjoint_left]
      exact fun a ha hb => (Finset.mem_sdiff.1 hb).2 (hK2 ha)
    have hcard : (J ∩ B0).card + (J \ B0).card = J.card := Finset.card_inter_add_card_sdiff J B0
    have hBc : (K2 ∪ (J \ B0)).card ≤ J.card := by
      rw [Finset.card_union_of_disjoint hdis]; omega
    refine ⟨∅, Finset.empty_subset _, K2 ∪ (J \ B0),
      Finset.union_subset (hK2.trans hK') (Finset.sdiff_subset.trans hJ), by simp,
      by simp only [Finset.card_empty]; omega, ?_⟩
    intro t ht
    have h1 : ∑ j ∈ J ∩ B0, rS S j t + ∑ j ∈ J \ B0, rS S j t = ∑ j ∈ J, rS S j t :=
      Finset.sum_inter_add_sum_sdiff J B0 _
    have h2 : ∑ j ∈ J ∩ B0, rS S j t ≤ ∑ j ∈ J ∩ B0, rS S j ρ :=
      Finset.sum_le_sum fun j _ => rS_anti S j ht
    have h3 : ∑ j ∈ J \ B0, rS S j t ≤ ∑ j ∈ J \ B0, r j := by
      apply Finset.sum_le_sum
      intro j hj
      rw [hr' j (Finset.mem_sdiff.1 hj).2]
      exact rS_le_size S j t
    have h4 : (0 : ℝ) ≤ (J.card : ℝ) - (K2 ∪ (J \ B0)).card :=
      sub_nonneg.2 (by exact_mod_cast hBc)
    have h5 : 0 ≤ 6 * δ * ((J.card : ℝ) - (K2 ∪ (J \ B0)).card) := by positivity
    rw [Finset.sum_union hdis, Finset.sum_empty]
    linarith
  · exact ⟨by simp, by simp⟩
  · refine ⟨Finset.empty_subset _, by simp, by simp, by simp, fun j _ => ?_⟩
    rw [hu, hz]
    exact ⟨hH.le, by linarith, by linarith⟩

/-! ## Termination and number of comparisons -/

open Classical in
/-- Unreleased jobs, unfinished jobs, and levels that the counters can still reach. -/
def mA (I : Jobs n) (δ : ℝ) (c : Core n) (r : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => t < I.release j).card + (Finset.univ.filter fun j => 0 < r j).card +
    ∑ j, ((lev δ (∑ i, I.size i) - lev δ (c.u j)) + (lev δ (∑ i, I.size i) - lev δ (c.z j)))

/-- Weight of the structure, which falls in steps without service. -/
def mB (c : Core n) : ℕ :=
  3 * c.pend.length + 4 * c.heads.card + 2 * c.single.toFinset.card + 4 * (c.Kᶜ).card

theorem served_le (hc : OK I c r t) : served I r ≤ ∑ i, I.size i :=
  Finset.sum_le_sum fun j _ => by linarith [hc.r0 j]

theorem mA_le (hδ : 0 < δ) (hr : ∀ j, r' j ≤ r j) (ht : t ≤ t') (hu : ∀ j, c.u j ≤ c'.u j)
    (hz : ∀ j, c.z j ≤ c'.z j) : mA I δ c' r' t' ≤ mA I δ c r t := by
  classical
  unfold mA
  have h1 : (Finset.univ.filter fun j => t' < I.release j).card ≤
      (Finset.univ.filter fun j => t < I.release j).card :=
    Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith
  have h2 : (Finset.univ.filter fun j => 0 < r' j).card ≤
      (Finset.univ.filter fun j => 0 < r j).card :=
    Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith [hr j]
  have h3 : ∑ j, ((lev δ (∑ i, I.size i) - lev δ (c'.u j)) +
      (lev δ (∑ i, I.size i) - lev δ (c'.z j))) ≤
      ∑ j, ((lev δ (∑ i, I.size i) - lev δ (c.u j)) + (lev δ (∑ i, I.size i) - lev δ (c.z j))) := by
    apply Finset.sum_le_sum
    intro j _
    have := lev_mono hδ (hu j)
    have := lev_mono hδ (hz j)
    omega
  omega

theorem mA_lt (hδ : 0 < δ) (hr : ∀ j, r' j ≤ r j) (ht : t ≤ t') (hu : ∀ j, c.u j ≤ c'.u j)
    (hz : ∀ j, c.z j ≤ c'.z j)
    (h : (∃ j, t < I.release j ∧ I.release j ≤ t') ∨ (∃ j, 0 < r j ∧ r' j ≤ 0) ∨
      ∃ g, (lev δ (c.u g) < lev δ (c'.u g) ∧ c'.u g ≤ ∑ i, I.size i) ∨
        (lev δ (c.z g) < lev δ (c'.z g) ∧ c'.z g ≤ ∑ i, I.size i)) :
    mA I δ c' r' t' < mA I δ c r t := by
  classical
  unfold mA
  have s1 : (Finset.univ.filter fun j => t' < I.release j) ⊆
      (Finset.univ.filter fun j => t < I.release j) := fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith
  have s2 : (Finset.univ.filter fun j => 0 < r' j) ⊆ (Finset.univ.filter fun j => 0 < r j) :=
    fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; linarith [hr j]
  have h1 := Finset.card_le_card s1
  have h2 := Finset.card_le_card s2
  have h3' : ∀ j ∈ Finset.univ, ((lev δ (∑ i, I.size i) - lev δ (c'.u j)) +
      (lev δ (∑ i, I.size i) - lev δ (c'.z j))) ≤
      ((lev δ (∑ i, I.size i) - lev δ (c.u j)) + (lev δ (∑ i, I.size i) - lev δ (c.z j))) := by
    intro j _
    have := lev_mono hδ (hu j)
    have := lev_mono hδ (hz j)
    omega
  have h3 := Finset.sum_le_sum h3'
  rcases h with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩ | ⟨g, hg⟩
  · have : (Finset.univ.filter fun j => t' < I.release j).card <
        (Finset.univ.filter fun j => t < I.release j).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset s1).2 ⟨j, by simpa using hj1, by simpa using hj2⟩
    omega
  · have : (Finset.univ.filter fun j => 0 < r' j).card <
        (Finset.univ.filter fun j => 0 < r j).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset s2).2 ⟨j, by simpa using hj1, by simpa using hj2⟩
    omega
  · have : ∑ j, ((lev δ (∑ i, I.size i) - lev δ (c'.u j)) +
        (lev δ (∑ i, I.size i) - lev δ (c'.z j))) <
        ∑ j, ((lev δ (∑ i, I.size i) - lev δ (c.u j)) +
          (lev δ (∑ i, I.size i) - lev δ (c.z j))) := by
      refine Finset.sum_lt_sum h3' ⟨g, Finset.mem_univ g, ?_⟩
      have a1 := lev_mono hδ (hu g)
      have a2 := lev_mono hδ (hz g)
      rcases hg with ⟨a3, a4⟩ | ⟨a3, a4⟩
      · have := lev_mono hδ a4
        omega
      · have := lev_mono hδ a4
        omega
    omega

theorem upd_run (r : Fin n → ℝ) (g : Fin n) {τ : ℝ} (hτ : 0 < τ) (j : Fin n) :
    Function.update r g (r g - τ) j ≤ r j := by
  by_cases h : j = g
  · subst h; simp [hτ.le]
  · simp [h]

/-- Each step makes the pair `(mA, mB)` smaller, while a job is unfinished. -/
theorem step_dec (hδ : 0 < δ) (hc : OK I c r t) (hs : Step I δ c r t c' r' t')
    (hj : ∃ j, 0 < r j) :
    mA I δ c' r' t' < mA I δ c r t ∨ (mA I δ c' r' t' ≤ mA I δ c r t ∧ mB c' < mB c) := by
  classical
  have hc' := hc.step hs
  have hbd : ∀ j, c'.u j ≤ ∑ i, I.size i ∧ c'.z j ≤ ∑ i, I.size i := fun j =>
    ⟨(hc'.tot j).2.1.trans (served_le hc'), (hc'.tot j).2.2.trans (served_le hc')⟩
  cases hs with
  | insS j rest hs hp =>
    right
    refine ⟨mA_le hδ (fun _ => le_rfl) le_rfl (fun _ => le_rfl)
      (le_upd _ _ _ (le_max_left _ _)), ?_⟩
    simp [mB, Core.insS, hs, hp]; omega
  | pair j i h tl rest hs hp hh hr =>
    right
    refine ⟨mA_le hδ (fun _ => le_rfl) le_rfl (fun _ => le_rfl)
      (le_upd _ _ _ (le_max_right _ _)), ?_⟩
    have := Finset.card_insert_le h c.heads
    simp [mB, Core.pair, hs, hp]; omega
  | dropS i hp hs hr =>
    right
    refine ⟨mA_le hδ (fun _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl), ?_⟩
    simp [mB, Core.dropS, hs]
  | dissolve h hp hh hr hs =>
    right
    refine ⟨mA_le hδ (fun _ => le_rfl) le_rfl (fun _ => le_rfl)
      (le_upd _ _ _ (le_max_left _ _)), ?_⟩
    have := Finset.card_erase_add_one hh
    simp only [mB, Core.dissolve, hp, List.length_cons, List.length_nil]; omega
  | load K' hp hs hh hK hne =>
    right
    refine ⟨mA_le hδ (fun _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl), ?_⟩
    have hKK : c.K ⊆ K' := fun j hj => (hK j).2 (hc.inK j hj)
    have h1 : (K' \ c.K).card + (K'ᶜ).card = (c.Kᶜ).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext j
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
        constructor
        · rintro (h | h)
          · exact h.2
          · exact fun h' => h (hKK h')
        · intro h
          by_cases h' : j ∈ K'
          · exact Or.inl ⟨h', h⟩
          · exact Or.inr h'
      · rw [Finset.disjoint_left]
        intro a ha hb
        exact Finset.mem_compl.1 hb (Finset.mem_sdiff.1 ha).1
    have h2 := hne.card_pos
    simp only [mB, Core.load, hp, List.length_nil, Finset.length_toList]
    omega
  | wait _ hp hs hh ht hK hj' =>
    left
    rcases hj' with ⟨j, -, h1, h2⟩ | h
    · exact mA_lt hδ (fun _ => le_rfl) ht (fun _ => le_rfl) (fun _ => le_rfl)
        (Or.inl ⟨j, h1, h2⟩)
    · exfalso
      obtain ⟨j, hj⟩ := hj
      rcases hc.cov j (h j) hj with h1 | h1 | h1 | ⟨a, h1, -⟩
      · rw [hh] at h1; simp at h1
      · rw [hs] at h1; cases h1
      · rw [hp] at h1; simp at h1
      · rw [hh] at h1; simp at h1
  | runH h τ hh ok =>
    left
    have hτ := ok.pos
    refine mA_lt hδ (upd_run r h hτ) (by linarith) (le_upd _ _ _ (by linarith))
      (fun _ => le_rfl) ?_
    rcases ok.stop with h1 | h1 | ⟨j, h1, h2⟩
    · refine Or.inr (Or.inr ⟨h, Or.inl ⟨?_, (hbd h).1⟩⟩)
      have h2 : (c.runH h τ).u h = c.u h + τ := by simp [Core.runH]
      rw [h2]
      exact lt_of_le_of_lt (lev_mono hδ (le_max_right _ _)) (lev_lt hδ h1.ge)
    · refine Or.inr (Or.inl ⟨h, ok.posH h hh, ?_⟩)
      simp [h1]
    · exact Or.inl ⟨j, (ok.all j h1).1, h2⟩
  | runS i τ hi ok =>
    left
    have hτ := ok.pos
    refine mA_lt hδ (upd_run r i hτ) (by linarith) (fun _ => le_rfl)
      (le_upd _ _ _ (by linarith)) ?_
    rcases ok.stop with h1 | h1 | ⟨j, h1, h2⟩
    · refine Or.inr (Or.inr ⟨i, Or.inr ⟨?_, (hbd i).2⟩⟩)
      have h2 : (c.runS i τ).z i = c.z i + τ := by simp [Core.runS]
      rw [h2]
      exact lev_lt hδ h1.ge
    · refine Or.inr (Or.inl ⟨i, ok.posS i hi, ?_⟩)
      simp [h1]
    · exact Or.inl ⟨j, (ok.all j h1).1, h2⟩

open Classical in
/-- Number of jobs that are or were heads, or are finished. -/
def cnt (c : Core n) (r : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun j => j ∈ c.heads ∨ r j = 0).card

theorem cnt_le (c : Core n) (r : Fin n → ℝ) : cnt c r ≤ n := by
  classical
  unfold cnt
  exact (Finset.card_le_univ _).trans (by simp)

theorem cnt_mono (hs : Step I δ c r t c' r' t') : cnt c r ≤ cnt c' r' := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  cases hs with
  | pair a i h tl rest hs hp hh hr =>
    exact hj.imp (fun h => Finset.mem_insert_of_mem h) id
  | dissolve h hp hh hr hs =>
    by_cases hjh : j = h
    · right; rw [hjh]; exact hr
    · exact hj.imp (fun h1 => Finset.mem_erase.2 ⟨hjh, h1⟩) id
  | runH h τ hh ok =>
    rcases hj with h1 | h1
    · exact Or.inl h1
    · have : j ≠ h := by
        rintro rfl
        have := ok.pos; have := ok.le; linarith
      right; simp [this, h1]
  | runS i τ hi ok =>
    rcases hj with h1 | h1
    · exact Or.inl h1
    · have : j ≠ i := by
        rintro rfl
        have := ok.pos; have := ok.le; linarith
      right; simp [this, h1]
  | _ => exact hj

theorem cnt_pair (h : Fin n) (hh : h ∉ c.heads) (hr : 0 < r h) (hc' : c'.heads = insert h c.heads) :
    cnt c r + 1 ≤ cnt c' r := by
  classical
  unfold cnt
  rw [Nat.succ_le_iff]
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨h, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc', Finset.mem_insert] at hj ⊢
    tauto
  · simp [hc']
  · simp [hh, hr.ne']

/-! ## Adding up -/

open Classical in
/-- Number of released unfinished jobs. -/
def mcount (I : Jobs n) (r : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => I.release j ≤ t ∧ r j ≠ 0).card

/-- Flow time of the schedule `S` up to time `t`. -/
def PhiS (S : Schedule I) (t : ℝ) : ℝ := ∑ j, max (min t (S.completion j) - I.release j) 0

/-- Service in low levels, as seen by the counters. -/
def Pot (E : ℝ) (c : Core n) : ℝ := ∑ j, (min (c.u j) (2 * E) + min (c.z j) (2 * E))

theorem release_lt_completion (S : Schedule I) (j : Fin n) : I.release j < S.completion j := by
  by_contra h
  have h1 := S.start j _ (not_lt.1 h)
  have h2 := S.completes j
  have h3 := I.size_pos j
  linarith

theorem PhiS_le (S : Schedule I) (t : ℝ) : PhiS S t ≤ totalFlow I S.completion := by
  apply Finset.sum_le_sum
  intro j _
  have h1 := release_lt_completion S j
  have h2 := min_le_right t (S.completion j)
  exact max_le (by linarith) (by linarith)

theorem PhiS_add (S : Schedule I) (h : t ≤ t') (J : Finset (Fin n))
    (hJ : ∀ j ∈ J, I.release j ≤ t ∧ t' ≤ S.completion j) :
    PhiS S t + J.card * (t' - t) ≤ PhiS S t' := by
  classical
  have h1 : PhiS S t + J.card * (t' - t) =
      ∑ j, (max (min t (S.completion j) - I.release j) 0 + if j ∈ J then t' - t else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    rfl
  rw [h1]
  apply Finset.sum_le_sum
  intro j _
  have h2 : min t (S.completion j) ≤ min t' (S.completion j) := min_le_min h le_rfl
  split_ifs with hj
  · obtain ⟨h3, h4⟩ := hJ j hj
    rw [min_eq_left (h.trans h4), min_eq_left h4, max_eq_left (by linarith)]
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [add_zero]
    exact max_le_max (by linarith) le_rfl

theorem PhiS_mono (S : Schedule I) (h : t ≤ t') : PhiS S t ≤ PhiS S t' := by
  have := PhiS_add S h ∅ (by simp)
  simpa using this

theorem rS_done (S : Schedule I) (j : Fin n) {t : ℝ} (h : S.completion j ≤ t) : rS S j t = 0 := by
  have h1 := S.completes j
  have h2 := S.mono j h
  exact max_eq_right (by linarith)

theorem card_jobsOf (c : Core n) (G : Finset (Fin n)) : (c.jobsOf G).card ≤ 2 * G.card := by
  have h1 := Finset.card_union_le G ((G.filter (· ∈ c.heads)).image c.tail)
  have h2 : ((G.filter (· ∈ c.heads)).image c.tail).card ≤ (G.filter (· ∈ c.heads)).card :=
    Finset.card_image_le
  have h3 := Finset.card_filter_le G (· ∈ c.heads)
  unfold Core.jobsOf
  omega

/-- While the scheduler works, `S` has an unfinished job. -/
theorem exists_unfinished (S : Schedule I) (hc : OK I c r t) (hI : 0 ≤ Inv S c r t)
    {g : Fin n} (hg : g ∈ c.K) {τ : ℝ} (hτ : 0 < τ) (hr : τ ≤ r g) :
    ∃ j ∈ c.K, t + τ ≤ S.completion j := by
  by_contra hcon
  push Not at hcon
  have hM : max t (c.K.sup' ⟨g, hg⟩ S.completion) < t + τ :=
    max_lt (by linarith) ((Finset.sup'_lt_iff _).2 hcon)
  have h1 := rS_drop S c.K (le_max_left t (c.K.sup' ⟨g, hg⟩ S.completion))
  have h2 : ∑ j ∈ c.K, rS S j (max t (c.K.sup' ⟨g, hg⟩ S.completion)) = 0 :=
    Finset.sum_eq_zero fun j hj =>
      rS_done S j ((Finset.le_sup' S.completion hj).trans (le_max_right _ _))
  have h3 : r g ≤ ∑ j ∈ c.K, r j := Finset.single_le_sum (fun j _ => hc.r0 j) hg
  simp only [Inv, Finset.sum_sub_distrib] at hI h1
  linarith

theorem groups_sub (hc : OK I c r t) : c.jobsOf c.groups ⊆ c.K := by
  intro j hj
  rcases (c.mem_jobsOf _ _).1 hj with h | ⟨h, -, h1, h2⟩
  · rcases (c.mem_groups _).1 h with h | h
    · exact hc.hK j h
    · exact (hc.sK j h).1
  · exact h2 ▸ (hc.tl h h1).1

open Classical in
/-- When all scores of pairs are above `6 n δ`, the number of groups is bounded by the number of
unfinished jobs of `S`. -/
theorem count_groups (S : Schedule I) (hδ : 0 < δ) (hc : OK I c r t)
    (hE : Est S δ c r t) (hlow : ∀ h ∈ c.heads, 6 * n * δ < c.hs h) :
    c.groups.card ≤ 8 * (c.K.filter fun j => t ≤ S.completion j).card + 1 := by
  set J := c.K.filter fun j => t ≤ S.completion j with hJ
  obtain ⟨F, hF, hFc, hFs⟩ := hE J (Finset.filter_subset _ _)
  have h1 : ∑ j ∈ J, rS S j t = ∑ j ∈ c.K, rS S j t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hjn
    apply rS_done
    by_contra h
    exact hjn (Finset.mem_filter.2 ⟨hj, (not_le.1 h).le⟩)
  have h2 : Inv S c r t = ∑ j ∈ c.K, rS S j t - ∑ j ∈ c.K, r j := Finset.sum_sub_distrib _ _
  have h3 : ∑ g ∈ c.groups, c.vol r g ≤ ∑ j ∈ c.K, r j := by
    rw [sum_vol hc _ subset_rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (groups_sub hc) fun j _ _ => hc.r0 j
  have h4 := Finset.sum_sdiff (f := fun g => c.vol r g) hF
  have h5 : (J.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ J).trans (by simp)
  have h6 : ∑ g ∈ c.groups \ F, c.vol r g ≤ 6 * n * δ := by
    have : 6 * δ * (J.card : ℝ) ≤ 6 * δ * n := mul_le_mul_of_nonneg_left h5 (by positivity)
    linarith
  have h7 : c.groups \ F ⊆ c.single.toFinset := by
    intro g hg
    rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hg).1 with h | h
    · exfalso
      have h8 : c.vol r g ≤ ∑ g ∈ c.groups \ F, c.vol r g :=
        Finset.single_le_sum (f := fun g => c.vol r g) (fun a _ => vol_nonneg hc a) hg
      obtain ⟨-, -, -, -, -, h9, h10⟩ := hc.tl g h
      have h11 := hc.r0 g
      have h12 : c.hs g ≤ r (c.tail g) := max_le h9 (by linarith)
      have h13 := hlow g h
      simp only [Core.vol, h, ite_true] at h8
      simp only [Core.vol] at h6
      linarith
    · exact h
  have h8 := Finset.card_le_card h7
  have h9 : c.single.toFinset.card ≤ 1 := by cases c.single <;> simp
  have h10 := Finset.card_sdiff_add_card_eq_card hF
  omega

theorem mcount_le (I : Jobs n) (r : Fin n → ℝ) (t : ℝ) : mcount I r t ≤ n := by
  classical
  unfold mcount
  exact (Finset.card_le_univ _).trans (by simp)

/-- A run step in a high level. -/
theorem acct_hi (S : Schedule I) (hδ : 0 < δ) {τ : ℝ} {g : Fin n} (hc : OK I c r t)
    (hc' : OK I c' r' (t + τ)) (hp : c.pend = []) (hK : c'.K = c.K) (hh : c'.heads = c.heads)
    (hs : c'.single = c.single) (hE : Est S δ c' r' (t + τ))
    (hlow : ∀ h ∈ c'.heads, 6 * n * δ < c'.hs h) (hg : g ∈ c.K) (hτ : 0 < τ) (hr : τ ≤ r g)
    (hI : 0 ≤ Inv S c r t) (hrel : ∀ j, j ∉ c.K → t < I.release j) :
    τ * mcount I r t + 18 * PhiS S t ≤ 18 * PhiS S (t + τ) := by
  classical
  have h1 := count_groups S hδ hc' hE hlow
  have hgr : c'.groups = c.groups := by unfold Core.groups; rw [hh, hs]
  rw [hgr, hK] at h1
  set J := c.K.filter fun j => t + τ ≤ S.completion j with hJ
  obtain ⟨j, hj, hj'⟩ := exists_unfinished S hc hI hg hτ hr
  have h2 : 1 ≤ J.card := Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hj'⟩⟩
  have h3 : mcount I r t ≤ (c.jobsOf c.groups).card := by
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have haK : a ∈ c.K := by
      by_contra h
      have := hrel a h
      linarith [ha.1]
    rw [Core.mem_jobsOf]
    rcases hc.cov a haK (lt_of_le_of_ne (hc.r0 a) (Ne.symm ha.2)) with h | h | h | ⟨h, h4, h5⟩
    · exact Or.inl ((c.mem_groups a).2 (Or.inl h))
    · exact Or.inl ((c.mem_groups a).2 (Or.inr h))
    · rw [hp] at h; simp at h
    · exact Or.inr ⟨h, (c.mem_groups h).2 (Or.inl h4), h4, h5⟩
  have h4 := card_jobsOf c c.groups
  have h5 : mcount I r t ≤ 18 * J.card := by omega
  have h6 : (mcount I r t : ℝ) ≤ 18 * J.card := by exact_mod_cast h5
  have h7 := PhiS_add S (show t ≤ t + τ by linarith) J fun j hj =>
    ⟨hc.inK j (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
  have h8 := mul_le_mul_of_nonneg_left h6 hτ.le
  nlinarith

theorem sum_min_upd (z : Fin n → ℝ) (g : Fin n) (τ E : ℝ) (h : z g + τ ≤ E) (hτ : 0 ≤ τ) :
    ∑ j, min (Function.update z g (z g + τ) j) E = ∑ j, min (z j) E + τ := by
  have : ∀ j, min (Function.update z g (z g + τ) j) E = min (z j) E + if j = g then τ else 0 := by
    intro j
    by_cases hj : j = g
    · subst hj
      simp only [Function.update_self, ite_true]
      rw [min_eq_left h, min_eq_left (by linarith)]
    · simp [hj]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem Pot_mono (E : ℝ) (hu : ∀ j, c.u j ≤ c'.u j) (hz : ∀ j, c.z j ≤ c'.z j) :
    Pot E c ≤ Pot E c' :=
  Finset.sum_le_sum fun j _ => add_le_add (min_le_min (hu j) le_rfl) (min_le_min (hz j) le_rfl)

theorem Pot_le (E : ℝ) (c : Core n) : Pot E c ≤ n * (4 * E) := by
  have : Pot E c ≤ ∑ _j : Fin n, 4 * E := by
    apply Finset.sum_le_sum
    intro j _
    have h1 := min_le_right (c.u j) (2 * E)
    have h2 := min_le_right (c.z j) (2 * E)
    linarith
  simpa using this

theorem Pot_nonneg (hc : OK I c r t) {E : ℝ} (hE : 0 ≤ E) : 0 ≤ Pot E c :=
  Finset.sum_nonneg fun j _ =>
    add_nonneg (le_min (hc.u0 j) (by linarith)) (le_min (hc.z0 j) (by linarith))

/-- The account of one step: flow of the scheduler against flow of `S` and the counters. -/
theorem acct (S : Schedule I) (hδ : 0 < δ) (hc : OK I c r t) (hI : 0 ≤ Inv S c r t)
    (hs : Step I δ c r t c' r' t') (hc' : OK I c' r' t') (hM' : MainInv S δ c' r' t') :
    (t' - t) * mcount I r t + 18 * PhiS S t + n * Pot (6 * n * δ) c ≤
      18 * PhiS S t' + n * Pot (6 * n * δ) c' := by
  classical
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have still : (∀ j, c.u j ≤ c'.u j) → (∀ j, c.z j ≤ c'.z j) →
      (t - t) * mcount I r t + 18 * PhiS S t + n * Pot (6 * n * δ) c ≤
      18 * PhiS S t + n * Pot (6 * n * δ) c' := by
    intro h1 h2
    have := mul_le_mul_of_nonneg_left (Pot_mono (6 * n * δ) h1 h2) hn0
    rw [sub_self, zero_mul]
    linarith
  have hmn : (mcount I r t : ℝ) ≤ n := by exact_mod_cast mcount_le I r t
  cases hs with
  | insS j rest hs hp => exact still (fun _ => le_rfl) (le_upd _ _ _ (le_max_left _ _))
  | pair j i h tl rest hs hp hh hr =>
    exact still (fun _ => le_rfl) (le_upd _ _ _ (le_max_right _ _))
  | dropS i hp hs hr => exact still (fun _ => le_rfl) (fun _ => le_rfl)
  | dissolve h hp hh hr hs => exact still (fun _ => le_rfl) (le_upd _ _ _ (le_max_left _ _))
  | load K' hp hs hh hK hne => exact still (fun _ => le_rfl) (fun _ => le_rfl)
  | wait _ hp hs hh ht hK hj =>
    have h1 : (t' - t) * mcount I r t = 0 := by
      rcases ht.eq_or_lt with h | h
      · rw [h, sub_self, zero_mul]
      · have : mcount I r t = 0 := by
          unfold mcount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro j - ⟨h1, h2⟩
          by_cases hjK : j ∈ c.K
          · exact h2 (all_done hc hp hh hs j hjK)
          · have := hK j hjK
            linarith
        rw [this]; simp
    have h2 := PhiS_mono S ht
    linarith
  | runH h τ hh ok =>
    have hτ := ok.pos
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.pos
    rw [add_sub_cancel_left]
    have hE : δ ≤ 2 * (6 * n * δ) := by nlinarith
    by_cases hx : c.hs h ≤ 6 * n * δ
    · have h1 : c.u h + τ ≤ 2 * (6 * n * δ) := ok.leup.trans (up_le_two hδ hE hx)
      have h2 : Pot (6 * n * δ) (c.runH h τ) = Pot (6 * n * δ) c + τ := by
        have := sum_min_upd c.u h τ _ h1 hτ.le
        simp only [Pot, Core.runH, Finset.sum_add_distrib, this]
        ring
      have h3 := PhiS_mono S (show t ≤ t + τ by linarith)
      have h4 := mul_le_mul_of_nonneg_left hmn hτ.le
      rw [h2]
      nlinarith
    · have h1 := acct_hi S hδ hc hc' ok.pend rfl rfl rfl (est S hδ hc' ok.pend hM')
        (fun a ha => by
          have h2 := ok.minH a ha
          have h3 : c.hs a ≤ (c.runH h τ).hs a :=
            max_le_max le_rfl (le_upd c.u h _ (by linarith) a)
          exact (not_le.1 hx).trans_le (h2.trans h3))
        (hc.hK h hh) hτ ok.le hI (fun j hj => (ok.all j hj).1)
      have h2 : Pot (6 * n * δ) c ≤ Pot (6 * n * δ) (c.runH h τ) :=
        Pot_mono _ (le_upd _ _ _ (by linarith)) (fun _ => le_rfl)
      have := mul_le_mul_of_nonneg_left h2 hn0
      linarith
  | runS i τ hi ok =>
    have hτ := ok.pos
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
    rw [add_sub_cancel_left]
    have hE : δ ≤ 2 * (6 * n * δ) := by nlinarith
    by_cases hx : c.z i ≤ 6 * n * δ
    · have h1 : c.z i + τ ≤ 2 * (6 * n * δ) := ok.leup.trans (up_le_two hδ hE hx)
      have h2 : Pot (6 * n * δ) (c.runS i τ) = Pot (6 * n * δ) c + τ := by
        have := sum_min_upd c.z i τ _ h1 hτ.le
        simp only [Pot, Core.runS, Finset.sum_add_distrib, this]
        ring
      have h3 := PhiS_mono S (show t ≤ t + τ by linarith)
      have h4 := mul_le_mul_of_nonneg_left hmn hτ.le
      rw [h2]
      nlinarith
    · have h1 := acct_hi S hδ hc hc' ok.pend rfl rfl rfl (est S hδ hc' ok.pend hM')
        (fun a ha => (not_le.1 hx).trans_le (ok.minH a ha))
        (hc.sK i hi).1 hτ ok.le hI (fun j hj => (ok.all j hj).1)
      have h2 : Pot (6 * n * δ) c ≤ Pot (6 * n * δ) (c.runS i τ) :=
        Pot_mono _ (fun _ => le_rfl) (le_upd _ _ _ (by linarith))
      have := mul_le_mul_of_nonneg_left h2 hn0
      linarith

end Process

/-! ## Single actions, once more -/

open Classical in
/-- A possible run. -/
theorem run_spec (I : Jobs n) (s : State n) {j : Fin n} {d : ℝ} (ha : isActive I s j)
    (hd : 0 < d) :
    ∃ τ, 0 < τ ∧ τ ≤ s.remaining j ∧ τ ≤ d ∧ (∀ i, s.time < I.release i → s.time + τ ≤ I.release i) ∧
      (τ = d ∨ s.remaining j = τ ∨ ∃ i, s.time < I.release i ∧ I.release i ≤ s.time + τ) ∧
      act I s (.run j d) =
        { time := s.time + τ
          remaining := Function.update s.remaining j (s.remaining j - τ)
          completion := if s.remaining j - τ = 0 then Function.update s.completion j (s.time + τ)
            else s.completion
          comparisons := s.comparisons
          log := view I (s.time + τ) (Function.update s.remaining j (s.remaining j - τ)) none ::
            s.log } := by
  have hm : 0 < min d (s.remaining j) := lt_min hd ha.2
  have h1 : s.time < nextStop I s.time (s.time + min d (s.remaining j)) :=
    lt_nextStop I (by linarith)
  have h2 := nextStop_le I s.time (s.time + min d (s.remaining j))
  have h3 := min_le_left d (s.remaining j)
  have h4 := min_le_right d (s.remaining j)
  have h5 : ∀ i, s.time < I.release i →
      nextStop I s.time (s.time + min d (s.remaining j)) ≤ I.release i :=
    fun i hi => nextStop_le_release I _ hi
  have h6 := nextStop_cases I s.time (s.time + min d (s.remaining j))
  have h7 := act_run I s ha hd
  generalize nextStop I s.time (s.time + min d (s.remaining j)) = e at *
  have he : s.time + (e - s.time) = e := by ring
  refine ⟨e - s.time, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [he]; exact h5
  · rw [he]
    rcases h6 with h6 | ⟨i, h8, h9⟩
    · rcases min_choice d (s.remaining j) with h | h
      · left; rw [h6, h]; ring
      · right; left; rw [h6, h]; ring
    · exact Or.inr (Or.inr ⟨i, h8, h9.ge⟩)
  · rw [he]; exact h7

/-- Waiting. -/
theorem wait_spec (I : Jobs n) (s : State n) :
    ∃ t', s.time ≤ t' ∧ (∀ i, s.time < I.release i → t' ≤ I.release i) ∧
      ((∃ i, s.time < I.release i ∧ I.release i = t') ∨ (t' = s.time ∧ ∀ i, I.release i ≤ s.time)) ∧
      act I s .wait = { s with time := t', log := view I t' s.remaining none :: s.log } := by
  classical
  by_cases h : (Finset.univ.filter fun j => s.time < I.release j).Nonempty
  · have hm : ∀ y, y ∈ (Finset.univ.filter fun j => s.time < I.release j).image I.release ↔
        ∃ j, s.time < I.release j ∧ I.release j = y := by
      intro y; simp
    have h1 := (hm _).1 (Finset.min'_mem _ (h.image I.release))
    refine ⟨_, ?_, ?_, Or.inl h1, dite_eq_left h⟩
    · obtain ⟨j, h2, h3⟩ := h1
      exact h2.le.trans h3.le
    · intro i hi
      exact Finset.min'_le _ _ ((hm _).2 ⟨i, hi, rfl⟩)
  · refine ⟨s.time, le_rfl, fun i hi => hi.le, Or.inr ⟨rfl, ?_⟩, dite_eq_right h⟩
    intro i
    by_contra hi
    exact h ⟨i, by simpa using hi⟩

/-! ## Flow time of the scheduler -/

open Classical in
/-- Flow time of job `j` up to now. -/
def fl (I : Jobs n) (s : State n) (j : Fin n) : ℝ :=
  if I.release j ≤ s.time then (if s.remaining j = 0 then s.completion j else s.time) - I.release j
  else 0

def PhiA (I : Jobs n) (s : State n) : ℝ := ∑ j, fl I s j

theorem PhiA_wait (I : Jobs n) (s s' : State n) (ht : s.time ≤ s'.time)
    (hrel : ∀ i, s.time < I.release i → s'.time ≤ I.release i)
    (hr : s'.remaining = s.remaining) (hC : s'.completion = s.completion)
    (hun : ∀ i, s.time < I.release i → s.remaining i ≠ 0) :
    PhiA I s' = PhiA I s + (s'.time - s.time) * mcount I s.remaining s.time := by
  classical
  have h1 : ∀ j, fl I s' j = fl I s j +
      if I.release j ≤ s.time ∧ s.remaining j ≠ 0 then s'.time - s.time else 0 := by
    intro j
    unfold fl
    rw [hr, hC]
    by_cases h1 : I.release j ≤ s.time
    · have h2 := h1.trans ht
      by_cases h3 : s.remaining j = 0
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    · have h2 := hrel j (not_le.1 h1)
      have h3 := hun j (not_le.1 h1)
      by_cases h4 : I.release j ≤ s'.time
      · simp [h1, h3, le_antisymm h2 h4]
      · simp [h1, h4]
  unfold PhiA mcount
  simp only [h1, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (s'.time - s.time)]

open Classical in
theorem PhiA_run (I : Jobs n) (s s' : State n) {τ : ℝ} {g : Fin n} (hτ : 0 < τ)
    (ht : s'.time = s.time + τ) (hg : isActive I s g)
    (hrel : ∀ i, s.time < I.release i → s'.time ≤ I.release i)
    (hr : s'.remaining = Function.update s.remaining g (s.remaining g - τ))
    (hC : s'.completion = if s.remaining g - τ = 0 then
      Function.update s.completion g (s.time + τ) else s.completion)
    (hun : ∀ i, s.time < I.release i → s.remaining i ≠ 0) :
    PhiA I s' = PhiA I s + τ * mcount I s.remaining s.time := by
  have h1 : ∀ j, fl I s' j = fl I s j +
      if I.release j ≤ s.time ∧ s.remaining j ≠ 0 then τ else 0 := by
    intro j
    unfold fl
    by_cases hj : j = g
    · subst hj
      have h1 := hg.1
      have h2 : I.release j ≤ s.time + τ := by linarith
      have h3 := hg.2.ne'
      have h4 : s'.remaining j = s.remaining j - τ := by rw [hr]; simp
      by_cases h5 : s.remaining j - τ = 0
      · have h6 : s'.completion j = s.time + τ := by rw [hC]; simp [h5]
        simp only [h1, h2, h3, h4, h5, h6, ht, ite_true, ite_false, ne_eq, not_false_eq_true,
          and_true]
        ring
      · simp only [h1, h2, h3, h4, h5, ht, ite_true, ite_false, ne_eq, not_false_eq_true, and_true]
        ring
    · have h4 : s'.remaining j = s.remaining j := by rw [hr]; simp [hj]
      have h5 : s'.completion j = s.completion j := by
        rw [hC]; split_ifs <;> simp [hj]
      rw [h4, h5]
      by_cases h1 : I.release j ≤ s.time
      · have h2 : I.release j ≤ s.time + τ := by linarith
        by_cases h3 : s.remaining j = 0
        · simp [h1, h2, h3, ht]
        · simp only [h1, h2, h3, ht, ite_true, ite_false, ne_eq, not_false_eq_true, and_true]
          ring
      · have h2 := hrel j (not_le.1 h1)
        have h3 := hun j (not_le.1 h1)
        by_cases h4 : I.release j ≤ s'.time
        · simp [h1, h3, le_antisymm h2 h4]
        · simp [h1, h4]
  unfold PhiA mcount
  simp only [h1, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm τ]

/-- Every action adds the elapsed time for each released unfinished job. -/
theorem PhiA_act (I : Jobs n) (s : State n) (a : Action)
    (hun : ∀ i, s.time < I.release i → s.remaining i ≠ 0) :
    PhiA I (act I s a) =
      PhiA I s + ((act I s a).time - s.time) * mcount I s.remaining s.time := by
  cases a with
  | compare i j => exact PhiA_wait I s _ le_rfl (fun i hi => hi.le) rfl rfl hun
  | run j d =>
    by_cases h : j < n
    · by_cases h2 : isActive I s ⟨j, h⟩ ∧ 0 < d
      · obtain ⟨τ, h3, -, -, h4, -, h5⟩ := run_spec I s h2.1 h2.2
        change act I s (.run j d) = _ at h5
        rw [h5, PhiA_run I s _ h3 rfl h2.1 h4 rfl rfl hun, add_sub_cancel_left]
      · have h3 : act I s (.run j d) =
            { s with log := view I s.time s.remaining none :: s.log } :=
          (dite_eq_left h).trans (ite_eq_right h2)
        rw [h3]
        exact PhiA_wait I s _ le_rfl (fun i hi => hi.le) rfl rfl hun
    · have h3 : act I s (.run j d) =
          { s with log := view I s.time s.remaining none :: s.log } := dite_eq_right h
      rw [h3]
      exact PhiA_wait I s _ le_rfl (fun i hi => hi.le) rfl rfl hun
  | wait =>
    obtain ⟨t', h1, h2, -, h3⟩ := wait_spec I s
    rw [h3]
    exact PhiA_wait I s _ h1 h2 rfl rfl hun

theorem PhiA_end (I : Jobs n) (s : State n) (h : ∀ j, s.remaining j = 0)
    (hrel : ∀ j, I.release j ≤ s.time) : PhiA I s = totalFlow I s.completion := by
  unfold PhiA totalFlow fl
  apply Finset.sum_congr rfl
  intro j _
  simp [h j, hrel j]

/-! ## The scheduler -/

/-- What the machine is doing: waiting for the first release, looking for the smallest job of the
first batch (and running it at the end of the scan), or the main phase. -/
inductive Mode (n : ℕ) where
  | idle
  | scan (b : Fin n) (l : List (Fin n))
  | main (δ : ℝ) (c : Core n)

/-- The memory of the machine: the latest view and the mode. -/
structure Mem (n : ℕ) where
  now : ℝ
  rel : Finset (Fin n)
  fin : Finset (Fin n)
  mode : Mode n

/-- What can be done next in the main phase. -/
inductive Op (n : ℕ) where
  | ins1 (j : Fin n) (rest : List (Fin n))
  | ins2 (j i : Fin n) (rest : List (Fin n))
  | drop
  | diss (h : Fin n)
  | load
  | runH (h : Fin n)
  | runS (i : Fin n)
  | wait

open Classical in
/-- The rule of the main phase. -/
def chooseOp (rel fin : Finset (Fin n)) (c : Core n) : Op n :=
  match c.pend, c.single with
  | j :: rest, none => .ins1 j rest
  | j :: rest, some i => .ins2 j i rest
  | [], _ =>
    if ∃ i, c.single = some i ∧ i ∈ fin then .drop
    else if h : ∃ h, h ∈ c.heads ∧ h ∈ fin then .diss h.choose
    else if (rel \ c.K).Nonempty then .load
    else if h : c.groups.Nonempty then
      if (Finset.exists_min_image c.groups
          (fun g => if g ∈ c.heads then c.hs g else c.z g) h).choose ∈ c.heads then
        .runH (Finset.exists_min_image c.groups
          (fun g => if g ∈ c.heads then c.hs g else c.z g) h).choose
      else .runS (Finset.exists_min_image c.groups
          (fun g => if g ∈ c.heads then c.hs g else c.z g) h).choose
    else .wait

/-- The action for an operation. `run n 0` is impossible and only gives a new view. -/
def opAct (δ : ℝ) (c : Core n) : Op n → Action
  | .ins2 j i _ => .compare j i
  | .runH h => .run h (up δ (c.hs h) - c.u h)
  | .runS i => .run i (up δ (c.z i) - c.z i)
  | .wait => .wait
  | _ => .run n 0

open Classical in
/-- The new memory after an operation that took time `τ`. -/
def opUpd (c : Core n) (τ : ℝ) (rel : Finset (Fin n)) (ans : Option Ordering) : Op n → Core n
  | .ins1 j rest => c.insS j rest
  | .ins2 j i rest => if ans = some .lt then c.pair j i j rest else c.pair i j j rest
  | .drop => c.dropS
  | .diss h => c.dissolve h
  | .load => c.load rel
  | .runH h => c.runH h τ
  | .runS i => c.runS i τ
  | .wait => c

/-- The next action of the machine. -/
def next (m : Mem n) : Action :=
  match m.mode with
  | .idle => .wait
  | .scan b [] => .run b 1
  | .scan b (j :: _) => .compare j b
  | .main δ c => opAct δ c (chooseOp m.rel m.fin c)

open Classical in
/-- The new mode after a view. -/
def newMode (m : Mem n) (v : View) (rel fin : Finset (Fin n)) : Mode n :=
  match m.mode with
  | .idle => match rel.toList with
    | [] => .idle
    | b :: l => .scan b l
  | .scan _ [] => .main ((v.time - m.now) / (24 * n ^ 3))
      ⟨m.rel, ∅, id, none, (m.rel \ fin).toList, 0, 0, 0⟩
  | .scan b (j :: l) => if v.answer = some .lt then .scan j l else .scan b l
  | .main δ c => .main δ (opUpd c (v.time - m.now) m.rel v.answer (chooseOp m.rel m.fin c))

open Classical in
/-- The new memory after a view. -/
def upd (m : Mem n) (v : View) : Mem n where
  now := v.time
  rel := Finset.univ.filter fun j => (j : ℕ) ∈ v.released
  fin := Finset.univ.filter fun j => (j : ℕ) ∈ v.finished
  mode := newMode m v (Finset.univ.filter fun j => (j : ℕ) ∈ v.released)
    (Finset.univ.filter fun j => (j : ℕ) ∈ v.finished)

/-- The memory after a list of views, the latest first. -/
def mem (n : ℕ) (log : List View) : Mem n := log.foldr (fun v m => upd m v) ⟨0, ∅, ∅, .idle⟩

/-- The scheduler. -/
def sched (n : ℕ) : Scheduler := fun log => next (mem n log)

/-! ## The machine carries out the abstract process -/

/-- The memory agrees with the state. -/
structure Sync (I : Jobs n) (s : State n) (m : Mem n) : Prop where
  now : m.now = s.time
  rel : ∀ j, j ∈ m.rel ↔ I.release j ≤ s.time
  fin : ∀ j, j ∈ m.fin ↔ s.remaining j = 0

theorem sync_upd (I : Jobs n) (s : State n) (m : Mem n) (ans : Option Ordering) :
    Sync I s (upd m (view I s.time s.remaining ans)) := by
  refine ⟨rfl, fun j => ?_, fun j => ?_⟩
  · simp [upd, view, Fin.val_inj]
  · simp [upd, view, Fin.val_inj]

/-- What is known when an operation is chosen. -/
def OpOK (rel fin : Finset (Fin n)) (c : Core n) : Op n → Prop
  | .ins1 j rest => c.single = none ∧ c.pend = j :: rest
  | .ins2 j i rest => c.single = some i ∧ c.pend = j :: rest
  | .drop => c.pend = [] ∧ ∃ i, c.single = some i ∧ i ∈ fin
  | .diss h => c.pend = [] ∧ h ∈ c.heads ∧ h ∈ fin ∧ ∀ i, c.single = some i → i ∉ fin
  | .load => c.pend = [] ∧ (∀ i, c.single = some i → i ∉ fin) ∧ (∀ h ∈ c.heads, h ∉ fin) ∧
      (rel \ c.K).Nonempty
  | .runH g => c.pend = [] ∧ (∀ i, c.single = some i → i ∉ fin) ∧ (∀ h ∈ c.heads, h ∉ fin) ∧
      (∀ j ∈ rel, j ∈ c.K) ∧ g ∈ c.heads ∧ (∀ a ∈ c.heads, c.hs g ≤ c.hs a) ∧
      ∀ i, c.single = some i → c.hs g ≤ c.z i
  | .runS g => c.pend = [] ∧ (∀ i, c.single = some i → i ∉ fin) ∧ (∀ h ∈ c.heads, h ∉ fin) ∧
      (∀ j ∈ rel, j ∈ c.K) ∧ c.single = some g ∧ (∀ a ∈ c.heads, c.z g ≤ c.hs a) ∧
      ∀ i, c.single = some i → c.z g ≤ c.z i
  | .wait => c.pend = [] ∧ (∀ j ∈ rel, j ∈ c.K) ∧ c.heads = ∅ ∧ c.single = none

theorem choose_spec (rel fin : Finset (Fin n)) (c : Core n)
    (hsK : ∀ i, c.single = some i → i ∉ c.heads) : OpOK rel fin c (chooseOp rel fin c) := by
  classical
  unfold chooseOp
  split
  · next j rest hp hs => exact ⟨hs, hp⟩
  · next j rest i hp hs => exact ⟨hs, hp⟩
  · next hp =>
    by_cases h1 : ∃ i, c.single = some i ∧ i ∈ fin
    · rw [ite_eq_left h1]; exact ⟨hp, h1⟩
    rw [ite_eq_right h1]
    have h1' : ∀ i, c.single = some i → i ∉ fin := fun i hi hf => h1 ⟨i, hi, hf⟩
    by_cases h2 : ∃ h, h ∈ c.heads ∧ h ∈ fin
    · rw [dite_eq_left h2]
      exact ⟨hp, h2.choose_spec.1, h2.choose_spec.2, h1'⟩
    rw [dite_eq_right h2]
    have h2' : ∀ h ∈ c.heads, h ∉ fin := fun h hh hf => h2 ⟨h, hh, hf⟩
    by_cases h3 : (rel \ c.K).Nonempty
    · rw [ite_eq_left h3]; exact ⟨hp, h1', h2', h3⟩
    rw [ite_eq_right h3]
    have h3' : ∀ j ∈ rel, j ∈ c.K := fun j hj => by
      by_contra hjK
      exact h3 ⟨j, Finset.mem_sdiff.2 ⟨hj, hjK⟩⟩
    by_cases h4 : c.groups.Nonempty
    · rw [dite_eq_left h4]
      have hg := (Finset.exists_min_image c.groups
        (fun g => if g ∈ c.heads then c.hs g else c.z g) h4).choose_spec
      generalize (Finset.exists_min_image c.groups
        (fun g => if g ∈ c.heads then c.hs g else c.z g) h4).choose = g at hg
      obtain ⟨hg1, hg2⟩ := hg
      have k1 : ∀ a ∈ c.heads, (if g ∈ c.heads then c.hs g else c.z g) ≤ c.hs a := by
        intro a ha
        have := hg2 a ((c.mem_groups a).2 (Or.inl ha))
        simpa only [ha, ite_true] using this
      have k2 : ∀ i, c.single = some i → (if g ∈ c.heads then c.hs g else c.z g) ≤ c.z i := by
        intro i hi
        have := hg2 i ((c.mem_groups i).2 (Or.inr hi))
        simpa only [hsK i hi, ite_false] using this
      by_cases h5 : g ∈ c.heads
      · rw [ite_eq_left h5]
        simp only [h5, ite_true] at k1 k2
        exact ⟨hp, h1', h2', h3', h5, k1, k2⟩
      · rw [ite_eq_right h5]
        simp only [h5, ite_false] at k1 k2
        exact ⟨hp, h1', h2', h3', ((c.mem_groups g).1 hg1).resolve_left h5, k1, k2⟩
    · rw [dite_eq_right h4]
      rw [Finset.not_nonempty_iff_eq_empty] at h4
      refine ⟨hp, h3', ?_, ?_⟩
      · rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have := (c.mem_groups a).2 (Or.inl ha)
        rw [h4] at this; simp at this
      · rcases h5 : c.single with _ | i
        · rfl
        · have := (c.mem_groups i).2 (Or.inr h5)
          rw [h4] at this; simp at this

theorem compare_spec (I : Jobs n) (s : State n) (j i : Fin n) (hj : isActive I s j)
    (hi : isActive I s i) :
    act I s (.compare j i) = { s with
      comparisons := s.comparisons + 1
      log := view I s.time s.remaining (some (cmp (s.remaining j) (s.remaining i))) :: s.log } := by
  have h : (j : ℕ) < n ∧ (i : ℕ) < n := ⟨j.isLt, i.isLt⟩
  have h2 : isActive I s ⟨j, h.1⟩ ∧ isActive I s ⟨i, h.2⟩ := ⟨hj, hi⟩
  simp only [act, dite_eq_left h, ite_eq_left h2]

theorem op_step (I : Jobs n) (s : State n) {δ : ℝ} (hδ : 0 < δ) {c : Core n}
    (hc : OK I c s.remaining s.time) (rel fin : Finset (Fin n))
    (hrel : ∀ j, j ∈ rel ↔ I.release j ≤ s.time) (hfin : ∀ j, j ∈ fin ↔ s.remaining j = 0)
    (op : Op n) (hop : OpOK rel fin c op) :
    ∃ ans, (act I s (opAct δ c op)).log =
        view I (act I s (opAct δ c op)).time (act I s (opAct δ c op)).remaining ans :: s.log ∧
      Step I δ c s.remaining s.time (opUpd c ((act I s (opAct δ c op)).time - s.time) rel ans op)
        (act I s (opAct δ c op)).remaining (act I s (opAct δ c op)).time ∧
      ((act I s (opAct δ c op)).comparisons = s.comparisons ∨
        ((act I s (opAct δ c op)).comparisons = s.comparisons + 1 ∧
          (act I s (opAct δ c op)).remaining = s.remaining ∧
          ∃ h, h ∉ c.heads ∧ 0 < s.remaining h ∧
            (opUpd c ((act I s (opAct δ c op)).time - s.time) rel ans op).heads =
              insert h c.heads)) := by
  classical
  have hpos : ∀ j, j ∉ fin → 0 < s.remaining j := fun j hj =>
    lt_of_le_of_ne (hc.r0 j) fun h => hj ((hfin j).2 h.symm)
  have hout : (∀ j ∈ rel, j ∈ c.K) → ∀ j, j ∉ c.K → s.time < I.release j := by
    intro h j hj
    by_contra h2
    exact hj (h j ((hrel j).2 (not_lt.1 h2)))
  cases op with
  | ins1 j rest =>
    obtain ⟨h1, h2⟩ := hop
    rw [show opAct δ c (.ins1 j rest) = .run n 0 from rfl, act_noop]
    exact ⟨none, rfl, Step.insS j rest h1 h2, Or.inl rfl⟩
  | drop =>
    obtain ⟨h1, i, h2, h3⟩ := hop
    rw [show opAct δ c .drop = .run n 0 from rfl, act_noop]
    exact ⟨none, rfl, Step.dropS i h1 h2 ((hfin i).1 h3), Or.inl rfl⟩
  | diss h =>
    obtain ⟨h1, h2, h3, h4⟩ := hop
    rw [show opAct δ c (.diss h) = .run n 0 from rfl, act_noop]
    exact ⟨none, rfl, Step.dissolve h h1 h2 ((hfin h).1 h3) (fun i hi => hpos i (h4 i hi)),
      Or.inl rfl⟩
  | load =>
    obtain ⟨h1, h2, h3, h4⟩ := hop
    rw [show opAct δ c .load = .run n 0 from rfl, act_noop]
    exact ⟨none, rfl, Step.load rel h1 (fun i hi => hpos i (h2 i hi))
      (fun i hi => hpos i (h3 i hi)) hrel h4, Or.inl rfl⟩
  | wait =>
    obtain ⟨h1, h2, h3, h4⟩ := hop
    obtain ⟨t', k1, k2, k3, k4⟩ := wait_spec I s
    rw [show opAct δ c .wait = .wait from rfl, k4]
    refine ⟨none, rfl, Step.wait t' h1 h4 h3 k1 (fun j hj => k2 j (hout h2 j hj)) ?_, Or.inl rfl⟩
    rcases k3 with ⟨i, k5, k6⟩ | ⟨-, k5⟩
    · refine Or.inl ⟨i, fun hi => ?_, k5, k6.le⟩
      have := hc.inK i hi
      linarith
    · right
      intro j
      by_contra hj
      have := hout h2 j hj
      have := k5 j
      linarith
  | ins2 j i rest =>
    obtain ⟨h1, h2⟩ := hop
    have hj := hc.pK j (by rw [h2]; exact List.mem_cons_self)
    have hi := hc.sK i h1
    have hi' := hc.sp (by rw [h2]; simp) i h1
    rw [show opAct δ c (.ins2 j i rest) = .compare j i from rfl,
      compare_spec I s j i ⟨hc.inK j hj.1, hj.2.2.2.1⟩ ⟨hc.inK i hi.1, hi'⟩]
    refine ⟨_, rfl, ?_⟩
    by_cases hlt : s.remaining j < s.remaining i
    · have h3 : cmp (s.remaining j) (s.remaining i) = .lt := cmp_eq_lt_iff _ _ |>.2 hlt
      simp only [opUpd, h3, ite_true]
      exact ⟨Step.pair j i j i rest h1 h2 (Or.inl ⟨rfl, rfl⟩) hlt.le,
        Or.inr ⟨trivial, trivial, j, hj.2.1, hj.2.2.2.1, rfl⟩⟩
    · have h3 : ¬ (some (cmp (s.remaining j) (s.remaining i)) = some .lt) := by
        intro h
        exact hlt ((cmp_eq_lt_iff _ _).1 (Option.some.inj h))
      simp only [opUpd, ite_eq_right h3]
      exact ⟨Step.pair j i i j rest h1 h2 (Or.inr ⟨rfl, rfl⟩) (not_lt.1 hlt),
        Or.inr ⟨trivial, trivial, i, hi.2, hi', rfl⟩⟩
  | runH g =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hop
    have hg := hpos g (h3 g h5)
    have hd : 0 < up δ (c.hs g) - c.u g := by
      have := lt_up hδ (c.hs g)
      have : c.u g ≤ c.hs g := le_max_right _ _
      linarith
    obtain ⟨τ, k1, k2, k3, k4, k5, k6⟩ := run_spec I s ⟨hc.inK g (hc.hK g h5), hg⟩ hd
    rw [show opAct δ c (.runH g) = .run g (up δ (c.hs g) - c.u g) from rfl, k6]
    refine ⟨none, rfl, ?_, Or.inl rfl⟩
    simp only [opUpd, add_sub_cancel_left]
    refine Step.runH g τ h5 ⟨h1, fun a ha => hpos a (h3 a ha), fun a ha => hpos a (h2 a ha), h6, h7,
      k1, k2, by linarith, fun j hj => ⟨hout h4 j hj, k4 j (hout h4 j hj)⟩, ?_⟩
    rcases k5 with k5 | k5 | ⟨i, k5, k7⟩
    · left; linarith
    · exact Or.inr (Or.inl k5)
    · refine Or.inr (Or.inr ⟨i, fun hi => ?_, k7⟩)
      have := hc.inK i hi
      linarith
  | runS g =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hop
    have hg := hpos g (h2 g h5)
    have hd : 0 < up δ (c.z g) - c.z g := by
      have := lt_up hδ (c.z g)
      linarith
    obtain ⟨τ, k1, k2, k3, k4, k5, k6⟩ := run_spec I s ⟨hc.inK g (hc.sK g h5).1, hg⟩ hd
    rw [show opAct δ c (.runS g) = .run g (up δ (c.z g) - c.z g) from rfl, k6]
    refine ⟨none, rfl, ?_, Or.inl rfl⟩
    simp only [opUpd, add_sub_cancel_left]
    refine Step.runS g τ h5 ⟨h1, fun a ha => hpos a (h3 a ha), fun a ha => hpos a (h2 a ha), h6, h7,
      k1, k2, by linarith, fun j hj => ⟨hout h4 j hj, k4 j (hout h4 j hj)⟩, ?_⟩
    rcases k5 with k5 | k5 | ⟨i, k5, k7⟩
    · left; linarith
    · exact Or.inr (Or.inl k5)
    · refine Or.inr (Or.inr ⟨i, fun hi => ?_, k7⟩)
      have := hc.inK i hi
      linarith

/-! ## The invariant of the whole play -/

/-- The invariant of the main phase. -/
structure MainOK (I : Jobs n) (s : State n) (δ : ℝ) (c : Core n) : Prop where
  pos : 0 < δ
  ok : OK I c s.remaining s.time
  comps : s.comparisons ≤ n + cnt c s.remaining
  est : ∀ S : Schedule I, MainInv S δ c s.remaining s.time ∧ 0 ≤ Inv S c s.remaining s.time ∧
    24 * n ^ 3 * δ ≤ PhiS S s.time ∧
    PhiA I s ≤ 18 * PhiS S s.time + n * Pot (6 * n * δ) c

/-- The invariant of each mode. -/
def ModeOK (I : Jobs n) (s : State n) (rel : Finset (Fin n)) : Mode n → Prop
  | .idle => s.remaining = I.size ∧ s.comparisons = 0 ∧ ∀ j, s.time < I.release j
  | .scan b l => s.remaining = I.size ∧ (∀ j, s.time ≤ I.release j) ∧ b ∈ rel ∧ (∀ j ∈ l, j ∈ rel) ∧
      (∀ j ∈ rel, j ∉ l → I.size b ≤ I.size j) ∧ s.comparisons + l.length + 1 ≤ n
  | .main δ c => MainOK I s δ c

structure GInv (I : Jobs n) (s : State n) (m : Mem n) : Prop where
  sync : Sync I s m
  mode : ModeOK I s m.rel m.mode

theorem idle_upd (I : Jobs n) (s : State n) (m : Mem n) (hm : m.mode = .idle)
    (hr : s.remaining = I.size) (hc : s.comparisons = 0) (ht : ∀ j, s.time ≤ I.release j) :
    GInv I s (upd m (view I s.time s.remaining none)) ∧
      ((∃ b l, (upd m (view I s.time s.remaining none)).mode = .scan b l) ∨
        ((upd m (view I s.time s.remaining none)).mode = .idle ∧ ∀ j, s.time < I.release j)) := by
  have hs := sync_upd I s m none
  set m' := upd m (view I s.time s.remaining none) with hm'
  rcases hl : m'.rel.toList with _ | ⟨b, l⟩
  · have hmode : m'.mode = .idle := by
      have hl2 := hl
      simp only [hm', upd] at hl2
      simp only [hm', upd, newMode, hm, hl2]
    have hlt : ∀ j, s.time < I.release j := by
      intro j
      by_contra h
      have h1 := Finset.mem_toList.2 ((hs.rel j).2 (not_lt.1 h))
      rw [hl] at h1
      simp at h1
    refine ⟨⟨hs, ?_⟩, Or.inr ⟨hmode, hlt⟩⟩
    rw [hmode]
    exact ⟨hr, hc, hlt⟩
  · have hmode : m'.mode = .scan b l := by
      have hl2 := hl
      simp only [hm', upd] at hl2
      simp only [hm', upd, newMode, hm, hl2]
    have hmem : ∀ j, j ∈ m'.rel ↔ j = b ∨ j ∈ l := by
      intro j
      rw [← Finset.mem_toList, hl, List.mem_cons]
    refine ⟨⟨hs, ?_⟩, Or.inl ⟨b, l, hmode⟩⟩
    rw [hmode]
    refine ⟨hr, ht, (hmem b).2 (Or.inl rfl), fun j hj => (hmem j).2 (Or.inr hj), ?_, ?_⟩
    · intro j hj hjl
      rw [((hmem j).1 hj).resolve_right hjl]
    · have h1 : m'.rel.card = l.length + 1 := by
        rw [← Finset.length_toList, hl, List.length_cons]
      have h2 : m'.rel.card ≤ n := (Finset.card_le_univ _).trans (by simp)
      omega

theorem idle_next (I : Jobs n) (s : State n) (m : Mem n) (hm : m.mode = .idle) (h : GInv I s m) :
    ∃ v, (act I s (next m)).log = v :: s.log ∧ GInv I (act I s (next m)) (upd m v) ∧
      ((∃ b l, (upd m v).mode = .scan b l) ∨ IsEmpty (Fin n)) := by
  obtain ⟨hs, hmo⟩ := h
  rw [hm] at hmo
  obtain ⟨h1, h2, h3⟩ := hmo
  obtain ⟨t', k1, k2, k3, k4⟩ := wait_spec I s
  have hn : next m = .wait := by simp only [next, hm]
  rw [hn, k4]
  have key := idle_upd I { s with time := t', log := view I t' s.remaining none :: s.log } m hm
    h1 h2 (fun j => k2 j (h3 j))
  refine ⟨_, rfl, key.1, ?_⟩
  rcases key.2 with h4 | ⟨-, h4⟩
  · exact Or.inl h4
  · right
    refine ⟨fun j => ?_⟩
    rcases k3 with ⟨i, -, k5⟩ | ⟨-, k5⟩
    · have := h4 i
      simp only at this
      linarith
    · have := h3 j
      have := k5 j
      linarith

theorem scan_next_cons (I : Jobs n) (s : State n) (m : Mem n) (b j : Fin n) (l : List (Fin n))
    (hm : m.mode = .scan b (j :: l)) (h : GInv I s m) :
    ∃ v, (act I s (next m)).log = v :: s.log ∧ GInv I (act I s (next m)) (upd m v) ∧
      ∃ b', (upd m v).mode = .scan b' l := by
  obtain ⟨hs, hmo⟩ := h
  rw [hm] at hmo
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hmo
  have hact : ∀ a ∈ m.rel, isActive I s a := fun a ha =>
    ⟨(hs.rel a).1 ha, by rw [h1]; exact I.size_pos a⟩
  have hn : next m = .compare j b := by simp only [next, hm]
  rw [hn, compare_spec I s j b (hact j (h4 j List.mem_cons_self)) (hact b h3)]
  set ans := some (cmp (s.remaining j) (s.remaining b)) with hans
  set s' : State n := { s with
      comparisons := s.comparisons + 1
      log := view I s.time s.remaining ans :: s.log } with hs'
  have hsync : Sync I s' (upd m (view I s.time s.remaining ans)) := sync_upd I s' m ans
  have hrel : ∀ a, a ∈ (upd m (view I s.time s.remaining ans)).rel ↔ a ∈ m.rel := fun a =>
    (hsync.rel a).trans (hs.rel a).symm
  have hlen : s.comparisons + 1 + l.length + 1 ≤ n := by
    rw [List.length_cons] at h6; omega
  by_cases hlt : ans = some .lt
  · have hmode : (upd m (view I s.time s.remaining ans)).mode = .scan j l := by
      have : (view I s.time s.remaining ans).answer = some .lt := hlt
      simp only [upd, newMode, hm, this, ite_true]
    have hlt' : I.size j < I.size b := by
      rw [← h1]
      exact (cmp_eq_lt_iff _ _).1 (Option.some.inj hlt)
    refine ⟨_, rfl, ⟨hsync, ?_⟩, j, hmode⟩
    rw [hmode]
    refine ⟨h1, h2, (hrel j).2 (h4 j List.mem_cons_self),
      fun a ha => (hrel a).2 (h4 a (List.mem_cons_of_mem _ ha)), ?_, hlen⟩
    intro a ha hal
    by_cases haj : a = j
    · rw [haj]
    · exact hlt'.le.trans (h5 a ((hrel a).1 ha) (by simp [haj, hal]))
  · have hmode : (upd m (view I s.time s.remaining ans)).mode = .scan b l := by
      have : ¬ (view I s.time s.remaining ans).answer = some .lt := hlt
      simp only [upd, newMode, hm, ite_eq_right this]
    have hle : I.size b ≤ I.size j := by
      rw [← h1]
      by_contra hcon
      exact hlt (congrArg some ((cmp_eq_lt_iff _ _).2 (not_le.1 hcon)))
    refine ⟨_, rfl, ⟨hsync, ?_⟩, b, hmode⟩
    rw [hmode]
    refine ⟨h1, h2, (hrel b).2 h3,
      fun a ha => (hrel a).2 (h4 a (List.mem_cons_of_mem _ ha)), ?_, hlen⟩
    intro a ha hal
    by_cases haj : a = j
    · rw [haj]; exact hle
    · exact h5 a ((hrel a).1 ha) (by simp [haj, hal])

theorem completion_ge (I : Jobs n) (S : Schedule I) (j : Fin n) {t τ : ℝ} (ht : t ≤ I.release j)
    (hτ : τ ≤ I.size j) : t + τ ≤ S.completion j := by
  have h1 := rS_drop S {j} (ht.trans (release_lt_completion S j).le)
  rw [Finset.sum_singleton, rS_out S j ht, rS_done S j le_rfl] at h1
  linarith

/-- The first state of the main phase. -/
theorem start_ok (I : Jobs n) (B0 fin' : Finset (Fin n)) (b : Fin n) (hb : b ∈ B0) (t τ : ℝ)
    (r : Fin n → ℝ) (hr : ∀ j, r j = I.size j - if j = b then τ else 0) (hτ : 0 < τ)
    (hτb : τ ≤ I.size b) (hrel : ∀ j, j ∈ B0 ↔ I.release j ≤ t)
    (hnext : ∀ j, t < I.release j → t + τ ≤ I.release j) (hfin : ∀ j, j ∈ fin' ↔ r j = 0) :
    OK I ⟨B0, ∅, id, none, (B0 \ fin').toList, 0, 0, 0⟩ r (t + τ) := by
  classical
  have r0 : ∀ j, 0 ≤ r j := by
    intro j
    rw [hr]
    split_ifs with h
    · rw [h]; linarith
    · linarith [I.size_pos j]
  have hserved : 0 ≤ served I r := by
    apply Finset.sum_nonneg
    intro j _
    rw [hr]
    split_ifs <;> linarith
  constructor
  case r0 => exact r0
  case rle =>
    intro j
    rw [hr]
    split_ifs <;> linarith
  case w0 => exact fun _ => le_rfl
  case u0 => exact fun _ => le_rfl
  case z0 => exact fun _ => le_rfl
  case out =>
    intro j hj
    have h1 : t < I.release j := by
      by_contra h
      exact hj ((hrel j).2 (not_lt.1 h))
    have h2 : j ≠ b := fun h => hj (h ▸ hb)
    exact ⟨hnext j h1, by rw [hr, ite_eq_right h2, sub_zero], rfl, rfl, rfl⟩
  case inK =>
    intro j hj
    have := (hrel j).1 hj
    linarith
  case hK => intro h hh; simp at hh
  case sK => intro i hi; cases hi
  case pK =>
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (Finset.mem_toList.1 hj)
    exact ⟨h1, by simp, by simp,
      lt_of_le_of_ne (r0 j) fun h => h2 ((hfin j).2 h.symm), r0 j⟩
  case pn => exact Finset.nodup_toList _
  case tl => intro h hh; simp at hh
  case inj => intro h hh; simp at hh
  case cov =>
    intro j hj hrj
    right; right; left
    exact Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hj, fun h => hrj.ne' ((hfin j).1 h)⟩)
  case uz => exact fun _ _ _ => rfl
  case sp => intro _ i hi; cases hi
  case tot => exact fun _ => ⟨hserved, hserved, hserved⟩

theorem scan_next_nil (I : Jobs n) (s : State n) (m : Mem n) (b : Fin n)
    (hm : m.mode = .scan b []) (h : GInv I s m) :
    ∃ v, (act I s (next m)).log = v :: s.log ∧ GInv I (act I s (next m)) (upd m v) ∧
      ∃ δ c, (upd m v).mode = .main δ c := by
  classical
  obtain ⟨hs, hmo⟩ := h
  rw [hm] at hmo
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hmo
  have hactive : isActive I s b := ⟨(hs.rel b).1 h3, by rw [h1]; exact I.size_pos b⟩
  have hun : ∀ i, s.time < I.release i → s.remaining i ≠ 0 := fun i _ => by
    rw [h1]; exact (I.size_pos i).ne'
  have hflow := PhiA_act I s (.run b 1) hun
  obtain ⟨τ, k1, k2, k3, k4, k5, k6⟩ := run_spec I s hactive one_pos
  have hn : next m = .run b 1 := by simp only [next, hm]
  rw [hn]
  set r := Function.update s.remaining b (s.remaining b - τ) with hrdef
  obtain ⟨s', hs'⟩ : ∃ s', s' = act I s (.run b 1) := ⟨_, rfl⟩
  have hT : s'.time = s.time + τ := by rw [hs', k6]
  have hR : s'.remaining = r := by rw [hs', k6]
  have hC : s'.comparisons = s.comparisons := by rw [hs', k6]
  have hL : s'.log = view I (s.time + τ) r none :: s.log := by rw [hs', k6]
  rw [← hs'] at hflow ⊢
  refine ⟨view I (s.time + τ) r none, hL, ?_⟩
  have hsync : Sync I s' (upd m (view I (s.time + τ) r none)) := by
    have := sync_upd I s' m none
    rwa [hT, hR] at this
  set fin' := (upd m (view I (s.time + τ) r none)).fin with hfin'
  have hmode : (upd m (view I (s.time + τ) r none)).mode =
      .main (τ / (24 * n ^ 3)) ⟨m.rel, ∅, id, none, (m.rel \ fin').toList, 0, 0, 0⟩ := by
    have h7 : (view I (s.time + τ) r none).time - m.now = τ := by
      rw [hs.now]; exact add_sub_cancel_left _ _
    have h8 : (upd m (view I (s.time + τ) r none)).mode =
        .main (((view I (s.time + τ) r none).time - m.now) / (24 * n ^ 3))
          ⟨m.rel, ∅, id, none, (m.rel \ fin').toList, 0, 0, 0⟩ := by
      simp only [upd, newMode, hm, hfin']
    rw [h8, h7]
  refine ⟨⟨hsync, ?_⟩, _, _, hmode⟩
  rw [hmode]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast b.pos
  have hn3 : (0 : ℝ) < 24 * n ^ 3 := by positivity
  have hδ : 0 < τ / (24 * (n : ℝ) ^ 3) := div_pos k1 hn3
  have hr : ∀ j, r j = I.size j - if j = b then τ else 0 := by
    intro j
    rw [hrdef, h1]
    by_cases hj : j = b
    · subst hj; simp
    · simp [hj]
  rw [h1] at k2
  have hmin : ∀ j ∈ m.rel, I.size b ≤ I.size j := fun j hj => h5 j hj (by simp)
  have hok : OK I ⟨m.rel, ∅, id, none, (m.rel \ fin').toList, 0, 0, 0⟩ r (s.time + τ) :=
    start_ok I m.rel fin' b h3 s.time τ r hr k1 k2 hs.rel k4
      (fun j => by rw [← hR]; exact hsync.fin j)
  refine ⟨hδ, by rw [hR, hT]; exact hok, ?_, fun S => ?_⟩
  · rw [hC]
    omega
  · rw [hR, hT]
    rw [hT] at hflow
    obtain ⟨e1, e2⟩ := start_main S hδ m.rel b h3 τ s.time k1.le (fun j _ => h2 j) hmin
      (fun j _ => hr j) (fun j hj => by
        have hne : j ≠ b := fun h => hj (h ▸ h3)
        rw [hr, ite_eq_right hne, sub_zero])
      (c := ⟨m.rel, ∅, id, none, (m.rel \ fin').toList, 0, 0, 0⟩) rfl (fun _ => rfl) (fun _ => rfl)
    have hPhi := PhiS_add S (show s.time ≤ s.time + τ by linarith) m.rel fun j hj =>
      ⟨(hs.rel j).1 hj, completion_ge I S j (h2 j) (k2.trans (hmin j hj))⟩
    rw [add_sub_cancel_left] at hPhi
    have hPhi0 : 0 ≤ PhiS S s.time := Finset.sum_nonneg fun j _ => le_max_right _ _
    have hcard : (1 : ℝ) ≤ m.rel.card := by exact_mod_cast Finset.card_pos.2 ⟨b, h3⟩
    have hA0 : PhiA I s = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      unfold fl
      split_ifs with h7 h8
      · rw [h1] at h8; exact absurd h8 (I.size_pos j).ne'
      · linarith [h2 j]
      · rfl
    have hmc : mcount I s.remaining s.time = m.rel.card := by
      unfold mcount
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs.rel j, h1]
      exact ⟨fun h => h.1, fun h => ⟨h, (I.size_pos j).ne'⟩⟩
    have hPot := Pot_nonneg hok (show (0 : ℝ) ≤ 6 * n * (τ / (24 * n ^ 3)) by positivity)
    have hPot' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hPot
    refine ⟨e1, e2, ?_, ?_⟩
    · rw [mul_div_cancel₀ _ hn3.ne']
      nlinarith
    · rw [hflow, hA0, hmc]
      rw [add_sub_cancel_left]
      have : 0 ≤ PhiS S (s.time + τ) := by nlinarith
      nlinarith

theorem main_next (I : Jobs n) (s : State n) (m : Mem n) (δ : ℝ) (c : Core n)
    (hm : m.mode = .main δ c) (h : GInv I s m) :
    ∃ v, (act I s (next m)).log = v :: s.log ∧ GInv I (act I s (next m)) (upd m v) ∧
      ∃ c', (upd m v).mode = .main δ c' ∧
        Step I δ c s.remaining s.time c' (act I s (next m)).remaining (act I s (next m)).time := by
  obtain ⟨hs, hmo⟩ := h
  rw [hm] at hmo
  obtain ⟨hδ, hok, hcomp, hest⟩ := hmo
  have hn : next m = opAct δ c (chooseOp m.rel m.fin c) := by simp only [next, hm]
  have hun : ∀ i, s.time < I.release i → s.remaining i ≠ 0 := by
    intro i hi
    have hiK : i ∉ c.K := fun h => by have := hok.inK i h; linarith
    rw [(hok.out i hiK).2.1]
    exact (I.size_pos i).ne'
  have hflow := PhiA_act I s (next m) hun
  obtain ⟨ans, o1, o2, o3⟩ := op_step I s hδ hok m.rel m.fin hs.rel hs.fin _
    (choose_spec m.rel m.fin c fun i hi => (hok.sK i hi).2)
  rw [← hn] at o1 o2 o3
  generalize act I s (next m) = s' at *
  have hmode : (upd m (view I s'.time s'.remaining ans)).mode =
      .main δ (opUpd c (s'.time - s.time) m.rel ans (chooseOp m.rel m.fin c)) := by
    rw [← hs.now]
    simp only [upd, newMode, hm, view]
  refine ⟨_, o1, ⟨sync_upd I s' m ans, ?_⟩, _, hmode, o2⟩
  rw [hmode]
  generalize opUpd c (s'.time - s.time) m.rel ans (chooseOp m.rel m.fin c) = c' at *
  have hok' := hok.step o2
  refine ⟨hδ, hok', ?_, fun S => ?_⟩
  · rcases o3 with o3 | ⟨o3, o4, a, o5, o6, o7⟩
    · have := cnt_mono o2
      omega
    · have := cnt_pair (c' := c') a o5 o6 o7
      rw [o4]
      omega
  · obtain ⟨e1, e2, e3, e4⟩ := hest S
    have e1' := e1.step S hδ hok o2
    refine ⟨e1', Inv_nonneg S hok o2 e2, e3.trans (PhiS_mono S o2.t_mono), ?_⟩
    have := acct S hδ hok e2 o2 hok' e1'
    rw [hflow]
    linarith

/-! ## The theorem -/

theorem mem_cons (n : ℕ) (v : View) (log : List View) : mem n (v :: log) = upd (mem n log) v := rfl

theorem play_succ (I : Jobs n) (k : ℕ) : play (sched n) I (k + 1) =
    act I (play (sched n) I k) (next (mem n (play (sched n) I k).log)) := rfl

theorem play_ginv (I : Jobs n) (k : ℕ) :
    GInv I (play (sched n) I k) (mem n (play (sched n) I k).log) := by
  induction k with
  | zero => exact (idle_upd I (initial I) _ rfl rfl rfl I.release_nonneg).1
  | succ k ih =>
    rw [play_succ]
    rcases hm : (mem n (play (sched n) I k).log).mode with _ | ⟨b, _ | ⟨j, l⟩⟩ | ⟨δ, c⟩
    · obtain ⟨v, h1, h2, -⟩ := idle_next I _ _ hm ih
      rw [h1, mem_cons]; exact h2
    · obtain ⟨v, h1, h2, -⟩ := scan_next_nil I _ _ b hm ih
      rw [h1, mem_cons]; exact h2
    · obtain ⟨v, h1, h2, -⟩ := scan_next_cons I _ _ b j l hm ih
      rw [h1, mem_cons]; exact h2
    · obtain ⟨v, h1, h2, -⟩ := main_next I _ _ δ c hm ih
      rw [h1, mem_cons]; exact h2

theorem comparisons_le (I : Jobs n) (k : ℕ) : (play (sched n) I k).comparisons ≤ 2 * n := by
  have h := (play_ginv I k).mode
  rcases hm : (mem n (play (sched n) I k).log).mode with _ | ⟨b, l⟩ | ⟨δ, c⟩
  · rw [hm] at h
    rw [h.2.1]; omega
  · rw [hm] at h
    have := h.2.2.2.2.2
    omega
  · rw [hm] at h
    have h1 := h.comps
    have h2 := cnt_le c (play (sched n) I k).remaining
    omega

theorem term_main (I : Jobs n) (δ : ℝ) : ∀ a b k c,
    (mem n (play (sched n) I k).log).mode = .main δ c →
    mA I δ c (play (sched n) I k).remaining (play (sched n) I k).time = a → mB c = b →
    ∃ k', ∀ j, (play (sched n) I k').remaining j = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ihb =>
      intro k c hm ha hb
      by_cases hdone : ∀ j, (play (sched n) I k).remaining j = 0
      · exact ⟨k, hdone⟩
      have hG := play_ginv I k
      have hMO := hG.mode
      rw [hm] at hMO
      have hex : ∃ j, 0 < (play (sched n) I k).remaining j := by
        by_contra hcon
        push Not at hcon
        exact hdone fun j => le_antisymm (hcon j) (hMO.ok.r0 j)
      obtain ⟨v, h1, h2, c', h3, h4⟩ := main_next I _ _ δ c hm hG
      rw [← play_succ] at h1 h4
      have hm' : (mem n (play (sched n) I (k + 1)).log).mode = .main δ c' := by
        rw [h1, mem_cons]; exact h3
      rcases step_dec hMO.pos hMO.ok h4 hex with h5 | ⟨h5, h6⟩
      · rw [ha] at h5
        exact iha _ h5 _ (k + 1) c' hm' rfl rfl
      · rw [ha] at h5
        rw [hb] at h6
        rcases h5.lt_or_eq with h7 | h7
        · exact iha _ h7 _ (k + 1) c' hm' rfl rfl
        · exact ihb _ h6 (k + 1) c' hm' h7 rfl

theorem term_scan (I : Jobs n) : ∀ l k b, (mem n (play (sched n) I k).log).mode = .scan b l →
    ∃ k', ∀ j, (play (sched n) I k').remaining j = 0 := by
  intro l
  induction l with
  | nil =>
    intro k b hm
    obtain ⟨v, h1, -, δ, c, h2⟩ := scan_next_nil I _ _ b hm (play_ginv I k)
    rw [← play_succ] at h1
    exact term_main I δ _ _ (k + 1) c (by rw [h1, mem_cons]; exact h2) rfl rfl
  | cons j l ih =>
    intro k b hm
    obtain ⟨v, h1, -, b', h2⟩ := scan_next_cons I _ _ b j l hm (play_ginv I k)
    rw [← play_succ] at h1
    exact ih (k + 1) b' (by rw [h1, mem_cons]; exact h2)

theorem terminates (I : Jobs n) : ∃ k, ∀ j, (play (sched n) I k).remaining j = 0 := by
  rcases hm : (mem n (play (sched n) I 0).log).mode with _ | ⟨b, l⟩ | ⟨δ, c⟩
  · obtain ⟨v, h1, -, h2⟩ := idle_next I _ _ hm (play_ginv I 0)
    rw [← play_succ] at h1
    rcases h2 with ⟨b, l, h2⟩ | h2
    · exact term_scan I l 1 b (by rw [h1, mem_cons]; exact h2)
    · exact ⟨0, fun j => h2.elim j⟩
  · exact term_scan I l 0 b hm
  · exact term_main I δ _ _ 0 c hm rfl rfl

theorem flow_le (I : Jobs n) (k : ℕ) (hk : ∀ j, (play (sched n) I k).remaining j = 0)
    (S : Schedule I) :
    totalFlow I (play (sched n) I k).completion ≤ 19 * totalFlow I S.completion := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i⟩⟩
  · simp [totalFlow]
  have h := (play_ginv I k).mode
  rcases hm : (mem n (play (sched n) I k).log).mode with _ | ⟨b, l⟩ | ⟨δ, c⟩
  · rw [hm] at h
    have h1 := hk i
    rw [h.1] at h1
    exact absurd h1 (I.size_pos i).ne'
  · rw [hm] at h
    have h1 := hk i
    rw [h.1] at h1
    exact absurd h1 (I.size_pos i).ne'
  · rw [hm] at h
    obtain ⟨hδ, hok, -, hest⟩ := h
    obtain ⟨-, -, e3, e4⟩ := hest S
    have hrel : ∀ j, I.release j ≤ (play (sched n) I k).time := by
      intro j
      apply hok.inK
      by_contra hj
      have h1 := (hok.out j hj).2.1
      rw [hk j] at h1
      exact (I.size_pos j).ne h1
    rw [PhiA_end I _ hk hrel] at e4
    have h1 := PhiS_le S (play (sched n) I k).time
    have h2 := mul_le_mul_of_nonneg_left (Pot_le (6 * n * δ) c) (Nat.cast_nonneg (α := ℝ) n)
    have h3 : (n : ℝ) * (n * (4 * (6 * n * δ))) = 24 * n ^ 3 * δ := by ring
    rw [h3] at h2
    linarith

/-- There is an online scheduler that is told only the number `n` of jobs, asks for at most `2 n`
comparisons, finishes all jobs, and has a total flow time of at most 19 times that of every schedule,
for all release times and sizes. -/
theorem linear_comparisons_suffice :
    ∃ A : ℕ → Scheduler, ∀ (n : ℕ) (I : Jobs n),
      (∀ k, (play (A n) I k).comparisons ≤ 2 * n) ∧
      ∃ k, (∀ j, (play (A n) I k).remaining j = 0) ∧
        ∀ S : Schedule I,
          totalFlow I (play (A n) I k).completion ≤ 19 * totalFlow I S.completion := by
  refine ⟨sched, fun n I => ⟨comparisons_le I, ?_⟩⟩
  obtain ⟨k, hk⟩ := terminates I
  exact ⟨k, hk, flow_le I k hk⟩

end OnlineComparisons
