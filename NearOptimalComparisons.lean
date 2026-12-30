module
public import Mathlib
@[expose] public section
noncomputable section

namespace NearOptimalComparisons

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

theorem compare_spec (I : Jobs n) (s : State n) (j i : Fin n) (hj : isActive I s j)
    (hi : isActive I s i) :
    act I s (.compare j i) = { s with
      comparisons := s.comparisons + 1
      log := view I s.time s.remaining (some (cmp (s.remaining j) (s.remaining i))) :: s.log } := by
  have h : (j : ℕ) < n ∧ (i : ℕ) < n := ⟨j.isLt, i.isLt⟩
  have h2 : isActive I s ⟨j, h.1⟩ ∧ isActive I s ⟨i, h.2⟩ := ⟨hj, hi⟩
  simp only [act, dite_eq_left h, ite_eq_left h2]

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

open Classical in
/-- The number of jobs that are released but not finished at time `t`, if job `j` is finished at time
`completion j`. -/
def unfinished (I : Jobs n) (completion : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => I.release j ≤ t ∧ t < completion j).card

/-! ## Decision trees and selection -/

/-- A decision tree that asks for comparisons of remaining works. -/
inductive Tree (α : Type) where
  | leaf (a : α)
  | ask (i j : ℕ) (next : Ordering → Tree α)

namespace Tree

variable {α β : Type}

def bind : Tree α → (α → Tree β) → Tree β
  | leaf a, f => f a
  | ask i j next, f => ask i j fun o => (next o).bind f

/-- With remaining works `r`, all questions are between jobs in `P`, and the result and the number of
questions satisfy `Q`. -/
def WP (r : ℕ → ℝ) (P : ℕ → Prop) : Tree α → (α → ℕ → Prop) → Prop
  | leaf a, Q => Q a 0
  | ask i j next, Q => P i ∧ P j ∧ WP r P (next (cmp (r i) (r j))) fun a k => Q a (k + 1)

variable {r : ℕ → ℝ} {P : ℕ → Prop}

theorem WP.mono {t : Tree α} {Q Q' : α → ℕ → Prop} (h : WP r P t Q) (hQ : ∀ a k, Q a k → Q' a k) :
    WP r P t Q' := by
  induction t generalizing Q Q' with
  | leaf a => exact hQ _ _ h
  | ask i j next ih => exact ⟨h.1, h.2.1, ih _ h.2.2 fun a k => hQ a (k + 1)⟩

theorem WP.bind {t : Tree α} {f : α → Tree β} {Q : β → ℕ → Prop}
    (h : WP r P t fun a k => WP r P (f a) fun b l => Q b (k + l)) : WP r P (t.bind f) Q := by
  induction t generalizing Q with
  | leaf a =>
    simp only [WP, Nat.zero_add] at h
    exact h
  | ask i j next ih =>
    refine ⟨h.1, h.2.1, ih _ (h.2.2.mono fun a k h' => h'.mono fun b l h'' => ?_)⟩
    rwa [Nat.add_right_comm] at h''

end Tree

/-- The strict order of jobs: remaining work, then label. -/
def lo (r : ℕ → ℝ) (i j : ℕ) : Prop := r i < r j ∨ (r i = r j ∧ i < j)

variable {r : ℕ → ℝ} {P : ℕ → Prop}

theorem lo_irrefl (i : ℕ) : ¬ lo r i i := by simp [lo]

theorem lo_trans {i j k : ℕ} (h : lo r i j) (h' : lo r j k) : lo r i k := by
  unfold lo at *
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h' ▸ h)
  · exact Or.inl (h ▸ h')
  · exact Or.inr ⟨h.trans h', h1.trans h2⟩

theorem lo_total {i j : ℕ} (h : i ≠ j) : lo r i j ∨ lo r j i := by
  unfold lo
  rcases lt_trichotomy (r i) (r j) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · rcases lt_or_gt_of_ne h with h2 | h2
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · exact Or.inr (Or.inl h1)

theorem lo_le {i j : ℕ} (h : lo r i j) : r i ≤ r j := h.elim le_of_lt fun h => h.1.le

theorem nlo_trans {x b m : ℕ} (h : ¬ lo r x b) (h' : ¬ lo r b m) : ¬ lo r x m := by
  intro h1
  by_cases h2 : x = b
  · exact h' (h2 ▸ h1)
  · exact h' (lo_trans ((lo_total h2).resolve_left h) h1)

theorem nlo_le {x b : ℕ} (h : ¬ lo r x b) : r b ≤ r x := not_lt.1 fun h' => h (Or.inl h')

theorem lo_of_lo_of_nlo {x b m : ℕ} (h : lo r x b) (h' : ¬ lo r m b) : lo r x m := by
  by_cases h2 : m = b
  · exact h2 ▸ h
  · exact lo_trans h ((lo_total h2).resolve_left h')

/-- Is job `i` before job `j`? -/
def less (i j : ℕ) : Tree Bool :=
  .ask i j fun o => .leaf (match o with | .lt => true | .eq => decide (i < j) | .gt => false)

open Classical in
theorem less_wp {i j : ℕ} (hi : P i) (hj : P j) {Q : Bool → ℕ → Prop} (h : Q (decide (lo r i j)) 1) :
    (less i j).WP r P Q := by
  refine ⟨hi, hj, ?_⟩
  simp only [Tree.WP, Nat.zero_add]
  convert h using 1
  unfold lo
  rcases lt_trichotomy (r i) (r j) with h1 | h1 | h1
  · simp [(cmp_eq_lt_iff _ _).2 h1, h1]
  · simp [h1]
  · simp [(cmp_eq_gt_iff _ _).2 h1, h1.not_gt, h1.ne']

/-- Splits a list into the jobs before `v` and the others. -/
def part (v : ℕ) : List ℕ → Tree (List ℕ × List ℕ)
  | [] => .leaf ([], [])
  | a :: l => (less a v).bind fun b => (part v l).bind fun p =>
      .leaf (if b then (a :: p.1, p.2) else (p.1, a :: p.2))

open Classical in
theorem part_wp {v : ℕ} (hv : P v) (l : List ℕ) (hl : ∀ a ∈ l, P a) :
    (part v l).WP r P fun p k => k = l.length ∧
      p = (l.filter fun a => decide (lo r a v), l.filter fun a => decide (¬ lo r a v)) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    refine Tree.WP.bind (less_wp (hl a List.mem_cons_self) hv ?_)
    refine Tree.WP.bind ((ih fun b hb => hl b (List.mem_cons_of_mem _ hb)).mono ?_)
    rintro p k ⟨h1, h2⟩
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    subst h2
    by_cases h : lo r a v <;> simp [h]

/-- The first job of `a :: l`. -/
def least (a : ℕ) : List ℕ → Tree ℕ
  | [] => .leaf a
  | b :: l => (less b a).bind fun c => if c then least b l else least a l

theorem least_wp (l : List ℕ) (a : ℕ) (hl : ∀ x ∈ a :: l, P x) :
    (least a l).WP r P fun m k => k = l.length ∧ m ∈ a :: l ∧ ∀ x ∈ a :: l, ¬ lo r x m := by
  classical
  induction l generalizing a with
  | nil => exact ⟨rfl, by simp, by simp [lo_irrefl]⟩
  | cons b l ih =>
    refine Tree.WP.bind (less_wp (hl b (by simp)) (hl a (by simp)) ?_)
    by_cases h : lo r b a
    · simp only [h, decide_true, ite_true]
      refine (ih b fun x hx => hl x (List.mem_cons_of_mem _ hx)).mono ?_
      rintro m k ⟨h1, h2, h3⟩
      refine ⟨by simp only [List.length_cons]; omega, List.mem_cons_of_mem _ h2, ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact fun h4 => h3 b (by simp) (lo_trans h h4)
      · exact h3 x hx
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      refine (ih a fun x hx => hl x (by
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · simp [hx])).mono ?_
      rintro m k ⟨h1, h2, h3⟩
      refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rcases List.mem_cons.1 h2 with rfl | h2
        · simp
        · simp [h2]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h3 x (by simp)
        rcases List.mem_cons.1 hx with rfl | hx
        · exact nlo_trans h (h3 a (by simp))
        · exact h3 x (by simp [hx])

/-- Insertion into a sorted list. -/
def ins (a : ℕ) : List ℕ → Tree (List ℕ)
  | [] => .leaf [a]
  | b :: l => (less a b).bind fun c =>
      if c then .leaf (a :: b :: l) else (ins a l).bind fun l' => .leaf (b :: l')

theorem ins_wp (a : ℕ) (l : List ℕ) (ha : P a) (hl : ∀ x ∈ l, P x) (hn : a ∉ l)
    (hs : l.Pairwise (lo r)) :
    (ins a l).WP r P fun l' k => k ≤ l.length ∧ l'.Perm (a :: l) ∧ l'.Pairwise (lo r) := by
  classical
  induction l with
  | nil => exact ⟨le_rfl, List.Perm.refl _, by simp⟩
  | cons b l ih =>
    refine Tree.WP.bind (less_wp ha (hl b (by simp)) ?_)
    rw [List.pairwise_cons] at hs
    by_cases h : lo r a b
    · simp only [h, decide_true, ite_true]
      refine ⟨by simp, List.Perm.refl _, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 hs⟩⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact lo_trans h (hs.1 x hx)
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      refine Tree.WP.bind ((ih (fun x hx => hl x (by simp [hx])) (fun h => hn (by simp [h]))
        hs.2).mono ?_)
      rintro l' k ⟨h1, h2, h3⟩
      refine ⟨by simp only [List.length_cons]; omega,
        (h2.cons b).trans (List.Perm.swap _ _ _), List.pairwise_cons.2 ⟨?_, h3⟩⟩
      intro x hx
      rcases List.mem_cons.1 (h2.mem_iff.1 hx) with rfl | hx
      · exact (lo_total fun h => hn (by simp [h])).resolve_left h
      · exact hs.1 x hx

/-- Insertion sort. -/
def isort : List ℕ → Tree (List ℕ)
  | [] => .leaf []
  | a :: l => (isort l).bind fun l' => ins a l'

theorem isort_wp (l : List ℕ) (hl : ∀ x ∈ l, P x) (hn : l.Nodup) :
    (isort l).WP r P fun l' k => 2 * k ≤ l.length * (l.length - 1) ∧ l'.Perm l ∧
      l'.Pairwise (lo r) := by
  induction l with
  | nil => exact ⟨le_rfl, List.Perm.refl _, List.Pairwise.nil⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    refine Tree.WP.bind ((ih (fun x hx => hl x (by simp [hx])) hn.2).mono ?_)
    rintro l' k ⟨h1, h2, h3⟩
    refine (ins_wp a l' (hl a (by simp)) (fun x hx => hl x (by simp [h2.mem_iff.1 hx]))
      (fun h => hn.1 (h2.mem_iff.1 h)) h3).mono ?_
    rintro l'' k' ⟨h4, h5, h6⟩
    refine ⟨?_, h5.trans (h2.cons a), h6⟩
    rw [h2.length_eq] at h4
    simp only [List.length_cons, Nat.add_sub_cancel]
    rcases hm : l.length with _ | m
    · simp only [hm] at *; omega
    · simp only [hm, Nat.add_sub_cancel] at *; nlinarith

/-- The medians of consecutive groups of five. -/
def meds : List ℕ → Tree (List ℕ)
  | a :: b :: c :: d :: e :: l => (isort [a, b, c, d, e]).bind fun s =>
      (meds l).bind fun ms => .leaf (s.getD 2 0 :: ms)
  | _ => .leaf []

open Classical in
/-- The number of jobs up to `v`. -/
def cle (r : ℕ → ℝ) (v : ℕ) (l : List ℕ) : ℕ := l.countP fun a => decide (¬ lo r v a)

open Classical in
/-- The number of jobs from `v` on. -/
def cge (r : ℕ → ℝ) (v : ℕ) (l : List ℕ) : ℕ := l.countP fun a => decide (¬ lo r a v)

theorem five {s : List ℕ} (h5 : s.length = 5) (hs : s.Pairwise (lo r)) :
    s.getD 2 0 ∈ s ∧ ∀ v, (¬ lo r v (s.getD 2 0) → 3 ≤ cle r v s) ∧
      (¬ lo r (s.getD 2 0) v → 3 ≤ cge r v s) := by
  match s, h5 with
  | [x0, x1, x2, x3, x4], _ =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hs
    obtain ⟨⟨h01, h02, -⟩, ⟨h12, -⟩, ⟨h23, h24⟩, -⟩ := hs
    refine ⟨by simp, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
    · change ¬ lo r v x2 at h
      have h0 : ¬ lo r v x0 := fun h' => h (lo_trans h' h02)
      have h1 : ¬ lo r v x1 := fun h' => h (lo_trans h' h12)
      simp only [cle, List.countP_cons, List.countP_nil, h, h0, h1, not_false_eq_true, decide_true,
        ite_true]
      omega
    · change ¬ lo r x2 v at h
      have h0 : ¬ lo r x3 v := fun h' => h (lo_trans h23 h')
      have h1 : ¬ lo r x4 v := fun h' => h (lo_trans h24 h')
      simp only [cge, List.countP_cons, List.countP_nil, h, h0, h1, not_false_eq_true, decide_true,
        ite_true]
      omega

theorem meds_wp : ∀ (l : List ℕ), (∀ x ∈ l, P x) → l.Nodup →
    (meds l).WP r P fun ms k => k ≤ 10 * (l.length / 5) ∧ ms.length = l.length / 5 ∧
      (∀ x ∈ ms, x ∈ l) ∧ ms.Nodup ∧ ∀ v, 3 * cle r v ms ≤ cle r v l ∧ 3 * cge r v ms ≤ cge r v l
  | a :: b :: c :: d :: e :: l, hl, hn => by
    have hsplit : a :: b :: c :: d :: e :: l = [a, b, c, d, e] ++ l := rfl
    rw [hsplit] at hl hn
    obtain ⟨hn1, hn2, hn3⟩ := List.nodup_append.1 hn
    rw [meds]
    refine Tree.WP.bind ((isort_wp _ (fun x hx => hl x (List.mem_append_left _ hx)) hn1).mono ?_)
    rintro s k ⟨h1, h2, h3⟩
    refine Tree.WP.bind ((meds_wp l (fun x hx => hl x (List.mem_append_right _ hx)) hn2).mono ?_)
    rintro ms k' ⟨g1, g2, g3, g4, g5⟩
    obtain ⟨f1, f2⟩ := five (r := r) h2.length_eq h3
    simp only [List.length_cons, List.length_nil] at h1
    have hlen : (a :: b :: c :: d :: e :: l).length / 5 = l.length / 5 + 1 := by
      simp only [List.length_cons]; omega
    refine ⟨by rw [hlen]; omega, by rw [hlen, List.length_cons, g2], ?_, ?_, fun v => ?_⟩
    · intro x hx
      rw [hsplit]
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_append_left _ (h2.mem_iff.1 f1)
      · exact List.mem_append_right _ (g3 x hx)
    · exact List.nodup_cons.2 ⟨fun h => hn3 _ (h2.mem_iff.1 f1) _ (g3 _ h) rfl, g4⟩
    · obtain ⟨i1, i2⟩ := f2 v
      obtain ⟨j1, j2⟩ := g5 v
      have e1 : cle r v (a :: b :: c :: d :: e :: l) = cle r v s + cle r v l := by
        rw [hsplit, cle, List.countP_append, ← h2.countP_eq]; rfl
      have e2 : cge r v (a :: b :: c :: d :: e :: l) = cge r v s + cge r v l := by
        rw [hsplit, cge, List.countP_append, ← h2.countP_eq]; rfl
      rw [e1, e2]
      constructor
      · by_cases h : lo r v (s.getD 2 0)
        · have : cle r v (s.getD 2 0 :: ms) = cle r v ms := by
            rw [cle, List.countP_cons]; simp only [h]; simp [cle]
          omega
        · have : cle r v (s.getD 2 0 :: ms) = cle r v ms + 1 := by
            rw [cle, List.countP_cons]; simp only [h]; simp [cle]
          have := i1 h
          omega
      · by_cases h : lo r (s.getD 2 0) v
        · have : cge r v (s.getD 2 0 :: ms) = cge r v ms := by
            rw [cge, List.countP_cons]; simp only [h]; simp [cge]
          omega
        · have : cge r v (s.getD 2 0 :: ms) = cge r v ms + 1 := by
            rw [cge, List.countP_cons]; simp only [h]; simp [cge]
          have := i2 h
          omega
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ | [_, _, _, _], _, _ => by
    simp [meds, Tree.WP, cle, cge]

/-- `p` splits `l` into its `k` first jobs and the others. -/
def Split (r : ℕ → ℝ) (l : List ℕ) (k : ℕ) (p : List ℕ × List ℕ) : Prop :=
  (p.1 ++ p.2).Perm l ∧ p.1.length = k ∧ ∀ a ∈ p.1, ∀ b ∈ p.2, lo r a b

/-- Selection with medians of medians. The first argument bounds the depth of the recursion. -/
def sel : ℕ → List ℕ → ℕ → Tree (List ℕ × List ℕ)
  | 0, l, _ => .leaf ([], l)
  | fuel + 1, l, k =>
    if l.length < 20 then (isort l).bind fun s => .leaf (s.take k, s.drop k)
    else (meds l).bind fun ms => (sel fuel ms (ms.length / 2)).bind fun p =>
      (least (p.2.headD 0) p.2.tail).bind fun v => (part v l).bind fun q =>
        if k ≤ q.1.length then (sel fuel q.1 k).bind fun u => .leaf (u.1, u.2 ++ q.2)
        else (sel fuel (q.2.erase v) (k - q.1.length - 1)).bind fun u =>
          .leaf (q.1 ++ v :: u.1, u.2)

theorem sel_wp (fuel : ℕ) : ∀ (l : List ℕ) (k : ℕ), l.length ≤ fuel → k ≤ l.length →
    (∀ x ∈ l, P x) → l.Nodup →
    (sel fuel l k).WP r P fun p c => c ≤ 40 * l.length ∧ Split r l k p := by
  classical
  induction fuel with
  | zero =>
    intro l k h1 h2 _ _
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨le_rfl, List.Perm.refl _, by simp at h2; simp [h2], by simp⟩
  | succ fuel ih =>
    intro l k hf hk hl hn
    rw [sel]
    split_ifs with h20
    · refine Tree.WP.bind ((isort_wp l hl hn).mono ?_)
      rintro s c ⟨h1, h2, h3⟩
      refine ⟨by nlinarith [Nat.sub_le l.length 1], ?_, ?_, ?_⟩
      · simpa using h2
      · simp [h2.length_eq, hk]
      · have h4 : (s.take k ++ s.drop k).Pairwise (lo r) := by simpa using h3
        exact (List.pairwise_append.1 h4).2.2
    refine Tree.WP.bind ((meds_wp l hl hn).mono ?_)
    rintro ms c1 ⟨m1, m2, m3, m4, m5⟩
    refine Tree.WP.bind ((ih ms (ms.length / 2) (by omega) (by omega) (fun x hx => hl x (m3 x hx))
      m4).mono ?_)
    rintro ⟨A, B⟩ c2 ⟨a1, a2, a3, a4⟩
    simp only at a2 a3 a4 ⊢
    have hlen := a2.length_eq
    rw [List.length_append] at hlen
    rcases B with _ | ⟨b, B⟩
    · simp only [List.length_nil] at hlen; omega
    simp only [List.headD_cons, List.tail_cons]
    have hAB : ∀ x, x ∈ A ∨ x ∈ b :: B → x ∈ ms := fun x hx => a2.mem_iff.1 (List.mem_append.2 hx)
    refine Tree.WP.bind ((least_wp B b fun x hx => hl x (m3 x (hAB x (Or.inr hx)))).mono ?_)
    rintro v c3 ⟨b1, b2, b3⟩
    have hvl : v ∈ l := m3 v (hAB v (Or.inr b2))
    have hle : A.length + 1 ≤ cle r v ms := by
      rw [cle, ← a2.countP_eq, List.countP_append]
      have e1 : A.countP (fun a => decide (¬ lo r v a)) = A.length := by
        rw [List.countP_eq_length]
        intro a ha
        simpa using fun h => lo_irrefl v (lo_trans h (a4 a ha v b2))
      have e2 : 0 < (b :: B).countP (fun a => decide (¬ lo r v a)) :=
        List.countP_pos_iff.2 ⟨v, b2, by simp [lo_irrefl]⟩
      omega
    have hge : (b :: B).length ≤ cge r v ms := by
      rw [cge, ← a2.countP_eq, List.countP_append]
      have e1 : (b :: B).countP (fun a => decide (¬ lo r a v)) = (b :: B).length := by
        rw [List.countP_eq_length]
        intro a ha
        simpa using b3 a ha
      omega
    obtain ⟨n1, n2⟩ := m5 v
    refine Tree.WP.bind ((part_wp (hl v hvl) l hl).mono ?_)
    rintro ⟨L, H⟩ c4 ⟨p1, p2⟩
    obtain ⟨hL, hH⟩ := Prod.mk.inj p2
    simp only
    have hperm : (L ++ H).Perm l := by
      rw [hL, hH]
      simpa using List.filter_append_perm (fun a => decide (lo r a v)) l
    have hLm : ∀ x, x ∈ L ↔ x ∈ l ∧ lo r x v := fun x => by rw [hL]; simp
    have hHm : ∀ x, x ∈ H ↔ x ∈ l ∧ ¬ lo r x v := fun x => by rw [hH]; simp
    have hvH : v ∈ H := (hHm v).2 ⟨hvl, lo_irrefl v⟩
    have hHl : H.length = cge r v l := by rw [hH, cge, List.countP_eq_length_filter]
    have hLH := hperm.length_eq
    rw [List.length_append] at hLH
    have hnLH := hperm.nodup_iff.2 hn
    obtain ⟨hnL, hnH, -⟩ := List.nodup_append.1 hnLH
    have hEm : ∀ x, x ∈ H.erase v ↔ x ≠ v ∧ x ∈ H := fun x => hnH.mem_erase_iff
    have hEl : (H.erase v).length + 1 = H.length := by
      have := List.length_erase_of_mem hvH
      have := List.length_pos_of_mem hvH
      omega
    have hElo : ∀ x ∈ H.erase v, lo r v x := fun x hx => by
      obtain ⟨h1, h2⟩ := (hEm x).1 hx
      exact (lo_total h1).resolve_left ((hHm x).1 h2).2
    -- jobs after `v` are not counted by `cle`
    have hcle : cle r v l + (H.erase v).length ≤ l.length := by
      have e0 := List.length_eq_countP_add_countP (fun a => decide (¬ lo r v a)) (l := l)
      have e1 : (H.erase v).Subperm (l.filter fun a => decide (¬ (decide (¬ lo r v a)) = true)) := by
        refine List.subperm_of_subset (hnH.erase v) ?_
        intro x hx
        have h1 := ((hHm x).1 ((hEm x).1 hx).2).1
        simp [h1, hElo x hx]
      have := e1.length_le
      rw [← List.countP_eq_length_filter] at this
      unfold cle
      omega
    simp only [List.length_cons] at hge hlen
    split_ifs with hkL
    · refine Tree.WP.bind ((ih L k (by omega) hkL (fun x hx => hl x ((hLm x).1 hx).1) hnL).mono ?_)
      rintro ⟨X, Y⟩ c5 ⟨u1, u2, u3, u4⟩
      simp only at u2 u3 u4 ⊢
      refine ⟨by omega, ?_, u3, ?_⟩
      · rw [← List.append_assoc]
        exact (u2.append_right H).trans hperm
      · intro x hx y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact u4 x hx y hy
        · have h1 := ((hLm x).1 (u2.mem_iff.1 (List.mem_append_left _ hx))).2
          by_cases h2 : y = v
          · exact h2 ▸ h1
          · exact lo_trans h1 (hElo y ((hEm y).2 ⟨h2, hy⟩))
    · refine Tree.WP.bind ((ih (H.erase v) (k - L.length - 1) (by omega) (by omega)
        (fun x hx => hl x ((hHm x).1 ((hEm x).1 hx).2).1) (hnH.erase v)).mono ?_)
      rintro ⟨X, Y⟩ c5 ⟨u1, u2, u3, u4⟩
      simp only at u2 u3 u4 ⊢
      refine ⟨by omega, ?_, by simp only [List.length_append, List.length_cons]; omega, ?_⟩
      · rw [List.append_assoc, List.cons_append]
        exact (((u2.cons v).trans (List.perm_cons_erase hvH).symm).append_left L).trans hperm
      · intro x hx y hy
        have h1 := hElo y (u2.mem_iff.1 (List.mem_append_right _ hy))
        rcases List.mem_append.1 hx with hx | hx
        · exact lo_trans ((hLm x).1 hx).2 h1
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h1
        · exact u4 x hx y hy

/-! ## The front and the waiting sets -/

/-- A waiting set `W`, the first job `y` of it and all deeper sets (`none` if there is no job), and its
charge `g`, which plays no role for the decisions. -/
structure Frame where
  W : List ℕ
  y : Option ℕ
  g : ℕ

/-- The memory of the scheduler between two operations: the front, its size when it was formed, the
number of arrivals into it since then, the top waiting set, its anchor, the deeper sets, and the jobs
seen so far. -/
structure Core where
  F : List ℕ
  f0 : ℕ
  cnt : ℕ
  W : List ℕ
  y : Option ℕ
  st : List Frame
  kn : Finset ℕ

/-- The jobs of a stack. -/
def jobs : List Frame → List ℕ
  | [] => []
  | f :: st => f.W ++ jobs st

/-- The job of `Z` with rank `⌈|Z| / d⌉`. -/
def pick (d : ℕ) (Z : List ℕ) : Tree ℕ :=
  (sel Z.length Z ((Z.length - 1) / d)).bind fun p => least (p.2.headD 0) p.2.tail

/-- The new anchor when `W` is put on a stack with anchor `y`. -/
def anc (y : Option ℕ) : List ℕ → Tree (Option ℕ)
  | [] => .leaf y
  | a :: l => (least a (l ++ y.toList)).bind fun m => .leaf (some m)

/-- The jobs of `Z` up to `v` become the front, the others the top waiting set. -/
def finish (v : ℕ) (Z : List ℕ) (y : Option ℕ) (st : List Frame) (kn : Finset ℕ) : Tree Core :=
  (part v Z).bind fun p => (anc y (p.2.erase v)).bind fun y' =>
    .leaf ⟨v :: p.1, p.1.length + 1, 0, p.2.erase v, y', st, kn⟩

/-- The stages of a refill, with the set `Z`, its job `v` and the small sets `U` absorbed so far. -/
def go (d : ℕ) (kn : Finset ℕ) : List Frame → List ℕ → ℕ → List ℕ → Tree Core
  | [], Z, v, U => finish v (Z ++ U) none [] kn
  | f :: st, Z, v, U =>
    match f.y with
    | none => finish v (Z ++ U) none (f :: st) kn
    | some b => (less b v).bind fun t =>
      if t then
        if d * (U.length + f.W.length) < Z.length then go d kn st Z v (U ++ f.W)
        else (part b (Z ++ U)).bind fun p =>
          if Z.length ≤ 2 * d * p.1.length then
            .leaf ⟨p.1, p.1.length, 0, p.2 ++ f.W, some b, st, kn⟩
          else (pick d (Z ++ U ++ f.W)).bind fun v' => go d kn st (Z ++ U ++ f.W) v' []
      else finish v (Z ++ U) (some b) (f :: st) kn

/-- A refill from the set `Z` and the stack. -/
def start (d : ℕ) (kn : Finset ℕ) : List Frame → List ℕ → Tree Core
  | [], [] => .leaf ⟨[], 1, 0, [], none, [], kn⟩
  | f :: st, [] => start d kn st f.W
  | st, a :: Z => (pick d (a :: Z)).bind fun v => go d kn st (a :: Z) v []

/-- `y` is the first job of `L`. -/
def IsFirst (r : ℕ → ℝ) (y : Option ℕ) (L : List ℕ) : Prop :=
  match y with
  | none => L = []
  | some a => a ∈ L ∧ ∀ x ∈ L, ¬ lo r x a

/-- All anchors of the stack are right. -/
def Anch (r : ℕ → ℝ) : List Frame → Prop
  | [] => True
  | f :: st => IsFirst r f.y (f.W ++ jobs st) ∧ Anch r st

open Classical in
/-- The number of jobs of `Z` before `v`. -/
def rk (r : ℕ → ℝ) (v : ℕ) (Z : List ℕ) : ℕ := (Z.filter fun a => decide (lo r a v)).length

theorem rk_append (v : ℕ) (Z U : List ℕ) : rk r v (Z ++ U) = rk r v Z + rk r v U := by
  simp [rk]

theorem rk_le (v : ℕ) (Z : List ℕ) : rk r v Z ≤ Z.length := List.length_filter_le _ _

theorem rk_mono {v w : ℕ} (h : ¬ lo r w v) (Z : List ℕ) : rk r v Z ≤ rk r w Z := by
  classical
  unfold rk
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro x _ hx
  simp only [decide_eq_true_eq] at hx ⊢
  exact lo_of_lo_of_nlo hx h

theorem rk_lt {v w : ℕ} (h : lo r v w) {Z : List ℕ} (hv : v ∈ Z) : rk r v Z + 1 ≤ rk r w Z := by
  classical
  induction Z with
  | nil => simp at hv
  | cons a Z ih =>
    have e : ∀ u, rk r u (a :: Z) = rk r u Z + if lo r a u then 1 else 0 := by
      intro u
      by_cases h1 : lo r a u <;> simp [rk, h1]
    rw [e, e]
    by_cases h1 : v = a
    · subst h1
      have := rk_mono (r := r) (fun h2 => lo_irrefl v (lo_trans h h2)) Z
      simp only [lo_irrefl, h, ite_true, ite_false]
      omega
    · have h2 := ih ((List.mem_cons.1 hv).resolve_left h1)
      by_cases h3 : lo r a v
      · simp only [h3, lo_trans h3 h, ite_true]; omega
      · simp only [h3, ite_false]; omega

theorem pick_wp (d : ℕ) {Z : List ℕ} (hZ : Z ≠ []) (hP : ∀ x ∈ Z, P x) (hn : Z.Nodup) :
    (pick d Z).WP r P fun v k => k ≤ 41 * Z.length ∧ v ∈ Z ∧ rk r v Z = (Z.length - 1) / d := by
  classical
  have hpos := List.length_pos_iff.2 hZ
  have hle : (Z.length - 1) / d ≤ Z.length - 1 := Nat.div_le_self _ _
  refine Tree.WP.bind ((sel_wp Z.length Z _ le_rfl (by omega) hP hn).mono ?_)
  rintro ⟨A, B⟩ k ⟨h1, h2, h3, h4⟩
  simp only at h2 h3 h4 ⊢
  have hlen := h2.length_eq
  rw [List.length_append] at hlen
  rcases B with _ | ⟨b, B⟩
  · simp only [List.length_nil] at hlen; omega
  simp only [List.headD_cons, List.tail_cons, List.length_cons] at hlen ⊢
  have hm : ∀ x ∈ b :: B, x ∈ Z := fun x hx => h2.mem_iff.1 (List.mem_append_right _ hx)
  refine (least_wp B b fun x hx => hP x (hm x hx)).mono ?_
  rintro v k' ⟨g1, g2, g3⟩
  refine ⟨by omega, hm v g2, ?_⟩
  rw [rk, ← List.countP_eq_length_filter, ← h2.countP_eq, List.countP_append,
    List.countP_eq_length.2 (fun a ha => by simpa using h4 a ha v g2),
    List.countP_eq_zero.2 (fun a ha => by simpa using g3 a ha), h3, Nat.add_zero]

theorem anc_wp {y : Option ℕ} {W L : List ℕ} (hy : IsFirst r y L) (hW : ∀ x ∈ W, P x)
    (hL : ∀ x ∈ L, P x) :
    (anc y W).WP r P fun y' k => k ≤ W.length ∧ IsFirst r y' (W ++ L) := by
  cases W with
  | nil => exact ⟨le_rfl, hy⟩
  | cons a l =>
    have hyL : ∀ x ∈ y.toList, x ∈ L := by
      intro x hx
      cases y with
      | none => simp at hx
      | some b => rw [show x = b by simpa using hx]; exact hy.1
    refine Tree.WP.bind ((least_wp (l ++ y.toList) a ?_).mono ?_)
    · intro x hx
      rw [← List.cons_append] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hW x hx
      · exact hL x (hyL x hx)
    rintro m k ⟨h1, h2, h3⟩
    rw [← List.cons_append] at h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, List.length_append, List.length_cons]
      have : y.toList.length ≤ 1 := by cases y <;> simp
      omega
    · rcases List.mem_append.1 h2 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hyL m h)
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h3 x (List.mem_append_left _ hx)
      · cases y with
        | none => rw [show L = [] from hy] at hx; simp at hx
        | some b => exact nlo_trans (hy.2 x hx) (h3 b (List.mem_append_right _ (by simp)))

theorem finish_wp {v : ℕ} {Z : List ℕ} {y : Option ℕ} {st : List Frame} (kn : Finset ℕ)
    (hv : v ∈ Z) (hn : Z.Nodup) (hZ : ∀ x ∈ Z, P x) (hst : ∀ x ∈ jobs st, P x)
    (hy : IsFirst r y (jobs st)) (hsep : ∀ w ∈ jobs st, lo r v w) :
    (finish v Z y st kn).WP r P fun c k => k ≤ 2 * Z.length ∧ c.st = st ∧ c.kn = kn ∧ c.cnt = 0 ∧
      c.f0 = c.F.length ∧ c.F.length = rk r v Z + 1 ∧ (c.F ++ c.W).Perm Z ∧
      IsFirst r c.y (c.W ++ jobs c.st) ∧ (∀ x ∈ c.F, ∀ w ∈ c.W ++ jobs c.st, lo r x w) ∧
      ∀ w ∈ c.W, lo r v w := by
  classical
  refine Tree.WP.bind ((part_wp (hZ v hv) Z hZ).mono ?_)
  rintro ⟨L, H⟩ k ⟨p1, p2⟩
  obtain ⟨hL, hH⟩ := Prod.mk.inj p2
  simp only
  have hperm : (L ++ H).Perm Z := by
    rw [hL, hH]
    simpa using List.filter_append_perm (fun a => decide (lo r a v)) Z
  have hLm : ∀ x ∈ L, lo r x v := fun x hx => by rw [hL] at hx; simpa using (List.mem_filter.1 hx).2
  have hHm : ∀ x ∈ H, x ∈ Z ∧ ¬ lo r x v := fun x hx => by rw [hH] at hx; simpa using hx
  have hvH : v ∈ H := by rw [hH]; simp [hv, lo_irrefl]
  have hnH : H.Nodup := (List.nodup_append.1 (hperm.nodup_iff.2 hn)).2.1
  have hE : ∀ x ∈ H.erase v, x ∈ Z ∧ lo r v x := fun x hx => by
    obtain ⟨h1, h2⟩ := hnH.mem_erase_iff.1 hx
    exact ⟨(hHm x h2).1, (lo_total h1).resolve_left (hHm x h2).2⟩
  refine Tree.WP.bind ((anc_wp hy (fun x hx => hZ x (hE x hx).1) hst).mono ?_)
  rintro y' k' ⟨a1, a2⟩
  have hvw : ∀ w ∈ H.erase v ++ jobs st, lo r v w := fun w hw =>
    (List.mem_append.1 hw).elim (fun h => (hE w h).2) (hsep w)
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_, ?_, a2, ?_, fun w hw => (hE w hw).2⟩
  · have h1 := hperm.length_eq
    rw [List.length_append] at h1
    have h2 : (H.erase v).length ≤ H.length := List.length_erase_le
    omega
  · simp only [List.length_cons, rk, hL]
  · refine (((List.perm_cons_erase hvH).symm.append_left L).trans hperm).symm.trans ?_ |>.symm
    exact List.perm_middle
  · intro x hx w hw
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hvw w hw
    · exact lo_trans (hLm x hx) (hvw w hw)

/-- The result of a refill of the jobs `J` and the stack `st`. -/
structure Ref (r : ℕ → ℝ) (D : ℕ) (kn : Finset ℕ) (st : List Frame) (J : List ℕ) (c : Core) :
    Prop where
  kn : c.kn = kn
  cnt : c.cnt = 0
  f0 : c.f0 = c.F.length
  ne : c.F ≠ []
  perm : (c.F ++ (c.W ++ jobs c.st)).Perm (J ++ jobs st)
  first : IsFirst r c.y (c.W ++ jobs c.st)
  anch : Anch r c.st
  sep : ∀ x ∈ c.F, ∀ w ∈ c.W ++ jobs c.st, lo r x w
  size : D * (c.F.length - 1) ≤ 2 * c.W.length
  pre : ∃ pre, st = pre ++ c.st ∧
    ∀ f ∈ pre, ∀ p, f.y = some p → ∀ q, c.y = some q → ¬ lo r q p

/-- Cost of all stages before the last, per job of the last set. -/
def Bc (D : ℕ) : ℕ := 43 * (D + 2)

/-- Cost of a refill per job of the new front. -/
def Kc (D : ℕ) : ℕ := 2 * (D + 1) * (Bc D + 5)

theorem cost_front {D z f : ℕ} (h : z ≤ 2 * (D + 1) * f) : (Bc D + 5) * z ≤ Kc D * f := by
  calc (Bc D + 5) * z ≤ (Bc D + 5) * (2 * (D + 1) * f) := Nat.mul_le_mul_left _ h
    _ = Kc D * f := by unfold Kc; ring

theorem div_facts {D z u : ℕ} (hU : (D + 1) * u < z) : ∃ a, (z - 1) / (D + 1) = a ∧ u ≤ a ∧
    D * a + a + 1 ≤ z ∧ z ≤ (D + 1) * (a + 1) ∧ u ≤ z := by
  have h0 : 0 < D + 1 := Nat.succ_pos D
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le h0, Nat.mul_comm]; omega
  · have := Nat.div_mul_le_self (z - 1) (D + 1)
    have e : (z - 1) / (D + 1) * (D + 1) = D * ((z - 1) / (D + 1)) + (z - 1) / (D + 1) := by ring
    omega
  · have := Nat.lt_mul_div_succ (z - 1) h0
    omega
  · have : 1 * u ≤ (D + 1) * u := Nat.mul_le_mul_right _ (by omega)
    omega

theorem size_fact {D a m f w s : ℕ} (hf : f ≤ 2 * a + 1) (hw : D * a ≤ w) (h : w ≤ m)
    (hs : s = f - 1) : D * s ≤ 2 * m := by
  have h1 : D * s ≤ D * (2 * a) := Nat.mul_le_mul_left _ (by omega)
  have h2 : D * (2 * a) = 2 * (D * a) := by ring
  omega

/-- Case A of a refill. -/
theorem caseA {D : ℕ} {st : List Frame} {Z U : List ℕ} {v : ℕ} {y : Option ℕ} (kn : Finset ℕ)
    (hn : (Z ++ U ++ jobs st).Nodup) (hP : ∀ x ∈ Z ++ U ++ jobs st, P x) (hv : v ∈ Z)
    (hrk : rk r v Z = (Z.length - 1) / (D + 1)) (hU : (D + 1) * U.length < Z.length)
    (ha : Anch r st) (hy : IsFirst r y (jobs st)) (hsep : ∀ w ∈ jobs st, lo r v w) :
    (finish v (Z ++ U) y st kn).WP r P fun c k =>
      Ref r D kn st (Z ++ U) c ∧
      k + 1 + Bc D * Z.length + c.st.length ≤ Kc D * c.F.length + st.length ∧
      ∀ p, ¬ lo r v p → (∀ x ∈ jobs st, ¬ lo r x p) → ∀ q, c.y = some q → ¬ lo r q p := by
  refine (finish_wp kn (List.mem_append_left _ hv) (List.nodup_append.1 hn).1
    (fun x hx => hP x (List.mem_append_left _ hx)) (fun x hx => hP x (List.mem_append_right _ hx))
    hy hsep).mono ?_
  rintro c k ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hlen := h7.length_eq
  have hr1 := rk_le (r := r) v U
  obtain ⟨a, ha0, ha1, ha2, ha3, ha4⟩ := div_facts hU
  rw [rk_append, hrk, ha0] at h6
  simp only [List.length_append] at hlen h1
  refine ⟨⟨h3, h4, h5, ?_, ?_, h8, h2 ▸ ha, h9, ?_, [], by simp [h2], by simp⟩, ?_, ?_⟩
  · intro h; rw [h] at h6; simp at h6
  · rw [← List.append_assoc, h2]
    exact h7.append_right _
  · exact size_fact (a := a) (f := c.F.length) (w := D * a) (by omega) le_rfl (by omega) rfl
  · have h11 : (D + 1) * (a + 1) ≤ (D + 1) * c.F.length := Nat.mul_le_mul_left _ (by omega)
    have h12 : 2 * (D + 1) * c.F.length = 2 * ((D + 1) * c.F.length) := by ring
    have h13 := cost_front (D := D) (z := Z.length) (f := c.F.length) (by omega)
    rw [Nat.add_mul] at h13
    rw [h2]
    omega
  · intro p hp1 hp2 q hq
    rw [hq] at h8
    rcases List.mem_append.1 h8.1 with h | h
    · exact fun h' => hp1 (lo_trans (h10 q h) h')
    · rw [h2] at h; exact hp2 q h

theorem go_wp {D : ℕ} (kn : Finset ℕ) (st : List Frame) : ∀ (Z : List ℕ) (v : ℕ) (U : List ℕ),
    (Z ++ U ++ jobs st).Nodup → (∀ x ∈ Z ++ U ++ jobs st, P x) → v ∈ Z →
    rk r v Z = (Z.length - 1) / (D + 1) → (D + 1) * U.length < Z.length → Anch r st →
    (go (D + 1) kn st Z v U).WP r P fun c k =>
      Ref r D kn st (Z ++ U) c ∧
      k + Bc D * Z.length + c.st.length ≤ Kc D * c.F.length + st.length ∧
      ∀ p, ¬ lo r v p → (∀ x ∈ jobs st, ¬ lo r x p) → ∀ q, c.y = some q → ¬ lo r q p := by
  classical
  induction st with
  | nil =>
    intro Z v U hn hP hv hrk hU ha
    exact (caseA kn hn hP hv hrk hU ha (y := none) rfl (by simp [jobs])).mono
      fun c k ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩
  | cons f st ih =>
    intro Z v U hn hP hv hrk hU ha
    rw [go]
    split
    · next hfy =>
      have h0 : jobs (f :: st) = [] := by have := ha.1; rw [hfy] at this; exact this
      exact (caseA kn hn hP hv hrk hU ha (y := none) h0 (by simp [h0])).mono
        fun c k ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩
    next b hfy =>
    have hb : b ∈ jobs (f :: st) ∧ ∀ x ∈ jobs (f :: st), ¬ lo r x b := by
      have := ha.1; rw [hfy] at this; exact this
    have hbP : P b := hP b (List.mem_append_right _ hb.1)
    have hvP : P v := hP v (List.mem_append_left _ (List.mem_append_left _ hv))
    refine Tree.WP.bind (less_wp hbP hvP ?_)
    by_cases hbv : lo r b v
    swap
    · simp only [hbv, decide_false, Bool.false_eq_true, ite_false]
      have hne : v ≠ b := by
        intro h
        exact (List.nodup_append.1 hn).2.2 v (List.mem_append_left _ hv) b hb.1 h
      have hvb := (lo_total (r := r) hne).resolve_right hbv
      exact (caseA kn hn hP hv hrk hU ha (y := some b) hb
        (fun w hw => lo_of_lo_of_nlo hvb (hb.2 w hw))).mono
        fun c k ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩
    simp only [hbv, decide_true, ite_true]
    have hj : jobs (f :: st) = f.W ++ jobs st := rfl
    have hmemW : ∀ x ∈ f.W, x ∈ jobs (f :: st) := fun x hx => List.mem_append_left _ hx
    have hmemS : ∀ x ∈ jobs st, x ∈ jobs (f :: st) := fun x hx => List.mem_append_right _ hx
    have hassoc : Z ++ U ++ jobs (f :: st) = Z ++ (U ++ f.W) ++ jobs st := by
      rw [hj]; simp only [List.append_assoc]
    have hbv' : ¬ lo r v b := fun h => lo_irrefl b (lo_trans hbv h)
    split_ifs with hsmall
    · -- a small set is absorbed
      rw [hassoc] at hn hP
      refine (ih Z v (U ++ f.W) hn hP hv hrk (by rwa [List.length_append]) ha.2).mono ?_
      rintro c k ⟨h1, h2, h3⟩
      obtain ⟨pre, e1, e2⟩ := h1.pre
      refine ⟨{ h1 with perm := ?_, pre := ⟨f :: pre, by rw [e1]; rfl, ?_⟩ }, ?_, ?_⟩
      · have := h1.perm
        rwa [← hassoc] at this
      · intro g hg p hp q hq
        rcases List.mem_cons.1 hg with rfl | hg
        · rw [hfy] at hp
          cases hp
          exact h3 b hbv' (fun x hx => hb.2 x (hmemS x hx)) q hq
        · exact e2 g hg p hp q hq
      · simp only [List.length_cons]; omega
      · exact fun p hp1 hp2 => h3 p hp1 fun x hx => hp2 x (hmemS x hx)
    -- a trigger
    have hZUP : ∀ x ∈ Z ++ U, P x := fun x hx => hP x (List.mem_append_left _ hx)
    refine Tree.WP.bind ((part_wp hbP (Z ++ U) hZUP).mono ?_)
    rintro ⟨G, H⟩ k1 ⟨p1, p2⟩
    obtain ⟨hG, hH⟩ := Prod.mk.inj p2
    simp only
    have hGl : G.length = rk r b (Z ++ U) := by rw [hG]; rfl
    have hperm : (G ++ H).Perm (Z ++ U) := by
      rw [hG, hH]
      simpa using List.filter_append_perm (fun a => decide (lo r a b)) (Z ++ U)
    have hGm : ∀ x ∈ G, lo r x b := fun x hx => by
      rw [hG] at hx; simpa using (List.mem_filter.1 hx).2
    have hHm : ∀ x ∈ H, ¬ lo r x b := fun x hx => by
      rw [hH] at hx; simpa using (List.mem_filter.1 hx).2
    have hlen := hperm.length_eq
    simp only [List.length_append] at hlen p1
    obtain ⟨a, ha0, ha1, ha2, ha3, ha4⟩ := div_facts hU
    split_ifs with hbig
    · -- case B
      have hr1 := rk_le (r := r) b U
      have hr2 := rk_mono hbv' Z
      rw [hrk, ha0] at hr2
      rw [rk_append] at hGl
      have hcost := cost_front hbig
      rw [Nat.add_mul] at hcost
      refine ⟨⟨rfl, rfl, rfl, ?_, ?_, ?_, ha.2, ?_, ?_, [f], rfl, ?_⟩, ?_, ?_⟩
      · rintro (rfl : G = [])
        simp only [List.length_nil, Nat.mul_zero] at hbig
        omega
      · change (G ++ ((H ++ f.W) ++ jobs st)).Perm (Z ++ U ++ (f.W ++ jobs st))
        have := hperm.append_right (f.W ++ jobs st)
        simpa only [List.append_assoc] using this
      · refine ⟨?_, ?_⟩
        · have := hb.1
          rw [hj] at this
          simp only [List.append_assoc]
          exact List.mem_append_right _ this
        · intro x hx
          simp only [List.append_assoc] at hx
          exact (List.mem_append.1 hx).elim (hHm x) (hb.2 x)
      · intro x hx w hw
        simp only [List.append_assoc] at hw
        exact lo_of_lo_of_nlo (hGm x hx) ((List.mem_append.1 hw).elim (hHm w) (hb.2 w))
      · simp only [List.length_append]
        exact size_fact (a := a) (f := G.length) (w := D * a) (by omega) le_rfl (by omega) rfl
      · intro g hg p hp q hq
        rw [List.mem_singleton.1 hg, hfy] at hp
        cases hp; cases hq
        exact lo_irrefl b
      · simp only [List.length_cons]
        omega
      · intro p _ hp2 q hq
        cases hq
        exact hp2 b hb.1
    · -- case C
      have hn' : (Z ++ U ++ f.W ++ [] ++ jobs st).Nodup := by
        rw [hassoc] at hn; simpa only [List.append_assoc, List.nil_append] using hn
      have hP' : ∀ x ∈ Z ++ U ++ f.W ++ [] ++ jobs st, P x := by
        rw [hassoc] at hP; simpa only [List.append_assoc, List.nil_append] using hP
      have hn'' : (Z ++ U ++ f.W).Nodup := by
        have := (List.nodup_append.1 hn').1; rwa [List.append_nil] at this
      have hP'' : ∀ x ∈ Z ++ U ++ f.W, P x := fun x hx =>
        hP' x (List.mem_append_left _ (by rwa [List.append_nil]))
      have hl' : (Z ++ U ++ f.W).length = Z.length + (U.length + f.W.length) := by
        simp only [List.length_append, Nat.add_assoc]
      have hpos' : 0 < (Z ++ U ++ f.W).length := by omega
      refine Tree.WP.bind ((pick_wp (D + 1) (List.length_pos_iff.1 hpos') hP'' hn'').mono ?_)
      rintro v' k2 ⟨q1, q2, q3⟩
      have hv'b : ¬ lo r v' b := by
        intro h
        have h1 := rk_lt h q2
        have h2 : rk r b (Z ++ U ++ f.W) = G.length := by
          rw [rk_append, ← hGl]
          have : rk r b f.W = 0 := by
            rw [rk, ← List.countP_eq_length_filter, List.countP_eq_zero]
            intro x hx
            simpa using hb.2 x (hmemW x hx)
          omega
        obtain ⟨a', hb0, -, -, hb3, -⟩ :=
          div_facts (D := D) (z := (Z ++ U ++ f.W).length) (u := 0) (by simpa using hpos')
        rw [h2, q3, hb0] at h1
        have h3 := Nat.mul_le_mul_left (D + 1) h1
        have h4 : 2 * (D + 1) * G.length = 2 * ((D + 1) * G.length) := by ring
        omega
      refine (ih (Z ++ U ++ f.W) v' [] hn' hP' q2 q3 (by simpa using hpos') ha.2).mono ?_
      rintro c k ⟨h1, h2, h3⟩
      obtain ⟨pre, e1, e2⟩ := h1.pre
      refine ⟨{ h1 with perm := ?_, pre := ⟨f :: pre, by rw [e1]; rfl, ?_⟩ }, ?_, ?_⟩
      · have := h1.perm
        rw [hj]
        simpa only [List.append_assoc, List.nil_append] using this
      · intro g hg p hp q hq
        rcases List.mem_cons.1 hg with rfl | hg
        · rw [hfy] at hp
          cases hp
          exact h3 b hv'b (fun x hx => hb.2 x (hmemS x hx)) q hq
        · exact e2 g hg p hp q hq
      · simp only [List.length_cons]
        rw [hl'] at h2 q1
        have h4 : Bc D * Z.length + 43 * (Z.length + (U.length + f.W.length)) ≤
            Bc D * (Z.length + (U.length + f.W.length)) := by
          have e3 : Bc D * (Z.length + (U.length + f.W.length)) = Bc D * Z.length +
              43 * ((D + 1) * (U.length + f.W.length)) + 43 * (U.length + f.W.length) := by
            unfold Bc; ring
          omega
        omega
      · intro p _ hp2
        exact h3 p (nlo_trans hv'b (hp2 b hb.1)) fun x hx => hp2 x (hmemS x hx)

theorem start_wp {D : ℕ} (kn : Finset ℕ) (st : List Frame) : ∀ Z : List ℕ,
    (Z ++ jobs st).Nodup → (∀ x ∈ Z ++ jobs st, P x) → Anch r st →
    (start (D + 1) kn st Z).WP r P fun c k =>
      (Z ++ jobs st = [] ∧ c = ⟨[], 1, 0, [], none, [], kn⟩ ∧ k = 0) ∨
      (Ref r D kn st Z c ∧ k + c.st.length ≤ Kc D * c.F.length + st.length) := by
  have main : ∀ (st : List Frame) (Z : List ℕ), Z ≠ [] → (Z ++ jobs st).Nodup →
      (∀ x ∈ Z ++ jobs st, P x) → Anch r st →
      ((pick (D + 1) Z).bind fun v => go (D + 1) kn st Z v []).WP r P fun c k =>
      (Z ++ jobs st = [] ∧ c = ⟨[], 1, 0, [], none, [], kn⟩ ∧ k = 0) ∨
      (Ref r D kn st Z c ∧ k + c.st.length ≤ Kc D * c.F.length + st.length) := by
    intro st Z hZ hn hP ha
    refine Tree.WP.bind ((pick_wp (D + 1) hZ (fun x hx => hP x (List.mem_append_left _ hx))
      (List.nodup_append.1 hn).1).mono ?_)
    rintro v k1 ⟨q1, q2, q3⟩
    refine (go_wp kn st Z v [] (by simpa using hn) (by simpa using hP) q2 q3
      (by simpa using List.length_pos_of_mem q2) ha).mono ?_
    rintro c k ⟨h1, h2, -⟩
    rw [List.append_nil] at h1
    refine Or.inr ⟨h1, ?_⟩
    have : 41 * Z.length ≤ Bc D * Z.length := Nat.mul_le_mul_right _ (by unfold Bc; omega)
    omega
  induction st with
  | nil =>
    intro Z hn hP ha
    cases Z with
    | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
    | cons a Z => exact main [] (a :: Z) (by simp) hn hP ha
  | cons f st ih =>
    intro Z hn hP ha
    cases Z with
    | cons a Z => exact main (f :: st) (a :: Z) (by simp) hn hP ha
    | nil =>
      refine (ih f.W hn hP ha.2).mono ?_
      rintro c k (h | ⟨h1, h2⟩)
      · exact Or.inl h
      · right
        obtain ⟨pre, e1, e2⟩ := h1.pre
        refine ⟨{ h1 with pre := ⟨f :: pre, by rw [e1]; rfl, ?_⟩ }, by
          simp only [List.length_cons]; omega⟩
        intro g hg p hp q hq
        rcases List.mem_cons.1 hg with rfl | hg
        · have h3 := ha.1
          rw [hp] at h3
          have h4 := h1.first
          rw [hq] at h4
          exact h3.2 q (h1.perm.mem_iff.1 (List.mem_append_right _ h4.1))
        · exact e2 g hg p hp q hq

/-! ## The bound -/

/-- The charge `g` counts for `x` if the anchor `y` has more than `x` remaining work. -/
def ch (r : ℕ → ℝ) (x : ℝ) (y : Option ℕ) (g : ℕ) : ℕ :=
  match y with
  | none => 0
  | some b => if x < r b then g else 0

def chs (r : ℕ → ℝ) (x : ℝ) : List Frame → ℕ
  | [] => 0
  | f :: st => ch r x f.y f.g + chs r x st

/-- Remaining work, counted up to `x` for each job. -/
def MA (r : ℕ → ℝ) (x : ℝ) (L : List ℕ) : ℝ := (L.map fun j => min (r j) x).sum

def MO (O : ℕ → ℝ) (x : ℝ) (kn : Finset ℕ) : ℝ := ∑ j ∈ kn, min (O j) x

/-- All unfinished jobs. -/
def Core.all (c : Core) : List ℕ := c.F ++ (c.W ++ jobs c.st)

def Ec (r : ℕ → ℝ) (c : Core) (x : ℝ) : ℕ := ch r x c.y (c.F.length - 1) + chs r x c.st

/-- Inequality (1) of the proof. -/
def Bd (r O : ℕ → ℝ) (c : Core) (x : ℝ) : Prop :=
  MA r x c.all ≤ MO O x c.kn + x * Ec r c x

/-- The structural invariant. -/
structure SOK (D : ℕ) (r : ℕ → ℝ) (c : Core) : Prop where
  nodup : c.all.Nodup
  first : IsFirst r c.y (c.W ++ jobs c.st)
  anch : Anch r c.st
  sep : ∀ x ∈ c.F, ∀ w ∈ c.W ++ jobs c.st, lo r x w
  size : D * (c.f0 - 1) ≤ 2 * c.W.length
  cnt : c.cnt < c.f0
  len : c.F.length ≤ c.f0 + c.cnt
  chg : ∀ f ∈ c.st, D * f.g ≤ 4 * f.W.length

theorem ch_le (x : ℝ) (y : Option ℕ) (g : ℕ) : ch r x y g ≤ g := by
  unfold ch
  split
  · exact Nat.zero_le _
  · split_ifs <;> simp

theorem ch_zero {x : ℝ} {y : Option ℕ} (g : ℕ) (h : ∀ b, y = some b → r b ≤ x) :
    ch r x y g = 0 := by
  unfold ch
  split
  · rfl
  · next b => rw [ite_eq_right (not_lt.2 (h b rfl))]

theorem chs_le {D : ℕ} (x : ℝ) {st : List Frame} (h : ∀ f ∈ st, D * f.g ≤ 4 * f.W.length) :
    D * chs r x st ≤ 4 * (jobs st).length := by
  induction st with
  | nil => simp [chs]
  | cons f st ih =>
    have h1 := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    have h2 := h f List.mem_cons_self
    have h3 := Nat.mul_le_mul_left D (ch_le (r := r) x f.y f.g)
    simp only [chs, jobs, List.length_append, Nat.mul_add]
    omega

theorem chs_anti {x y : ℝ} (h : x ≤ y) (st : List Frame) : chs r y st ≤ chs r x st := by
  induction st with
  | nil => exact le_rfl
  | cons f st ih =>
    refine Nat.add_le_add ?_ ih
    unfold ch
    split
    · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h.trans_lt h1) h2
      · exact Nat.zero_le _
      · exact le_rfl

theorem chs_append (x : ℝ) (s t : List Frame) : chs r x (s ++ t) = chs r x s + chs r x t := by
  induction s with
  | nil => simp [chs]
  | cons f s ih => simp only [List.cons_append, chs, ih, Nat.add_assoc]

theorem MA_append (x : ℝ) (L M : List ℕ) : MA r x (L ++ M) = MA r x L + MA r x M := by
  simp [MA]

theorem MA_cons (x : ℝ) (a : ℕ) (L : List ℕ) : MA r x (a :: L) = min (r a) x + MA r x L := by
  simp [MA]

theorem MA_perm (x : ℝ) {L M : List ℕ} (h : L.Perm M) : MA r x L = MA r x M :=
  (h.map _).sum_eq

theorem MA_le (x : ℝ) (L : List ℕ) : MA r x L ≤ L.length * x := by
  induction L with
  | nil => simp [MA]
  | cons a L ih =>
    rw [MA_cons, List.length_cons]
    have := min_le_right (r a) x
    push_cast
    linarith

theorem MA_eq {x : ℝ} {L : List ℕ} (h : ∀ j ∈ L, x ≤ r j) : MA r x L = L.length * x := by
  induction L with
  | nil => simp [MA]
  | cons a L ih =>
    rw [MA_cons, List.length_cons, ih fun j hj => h j (List.mem_cons_of_mem _ hj),
      min_eq_right (h a List.mem_cons_self)]
    push_cast
    ring

theorem MA_sum {x : ℝ} {L : List ℕ} (h : ∀ j ∈ L, r j ≤ x) : MA r x L = (L.map r).sum := by
  unfold MA
  congr 1
  exact List.map_congr_left fun j hj => min_eq_left (h j hj)

theorem MA_congr {r' : ℕ → ℝ} (x : ℝ) {L : List ℕ} (h : ∀ j ∈ L, r' j = r j) :
    MA r' x L = MA r x L := by
  unfold MA
  congr 1
  exact List.map_congr_left fun j hj => by rw [h j hj]

/-- One job can be spared. -/
theorem comb (K : Finset ℕ) {O : ℕ → ℝ} (hO : ∀ j ∈ K, 0 ≤ O j) {x y p : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (q : ℕ) (h : q * y + p ≤ MO O y K) : q * x + min p x ≤ MO O x K := by
  classical
  unfold MO at *
  rw [← Finset.sum_filter_add_sum_filter_not K (fun j => x ≤ O j)] at h ⊢
  have h1 : ∑ j ∈ K.filter (fun j => x ≤ O j), min (O j) x =
      (K.filter fun j => x ≤ O j).card * x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => min_eq_right (Finset.mem_filter.1 hj).2
  have h2 : ∑ j ∈ K.filter (fun j => ¬ x ≤ O j), min (O j) x =
      ∑ j ∈ K.filter (fun j => ¬ x ≤ O j), O j :=
    Finset.sum_congr rfl fun j hj => min_eq_left (not_le.1 (Finset.mem_filter.1 hj).2).le
  have h3 : ∑ j ∈ K.filter (fun j => x ≤ O j), min (O j) y ≤
      (K.filter fun j => x ≤ O j).card * y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j _ => min_le_right _ _
  have h4 : ∑ j ∈ K.filter (fun j => ¬ x ≤ O j), min (O j) y ≤
      ∑ j ∈ K.filter (fun j => ¬ x ≤ O j), O j :=
    Finset.sum_le_sum fun j _ => min_le_left _ _
  have h5 : 0 ≤ ∑ j ∈ K.filter (fun j => ¬ x ≤ O j), O j :=
    Finset.sum_nonneg fun j hj => hO j (Finset.mem_filter.1 hj).1
  rw [h1, h2]
  generalize (K.filter fun j => x ≤ O j).card = b at *
  generalize ∑ j ∈ K.filter (fun j => ¬ x ≤ O j), O j = R at *
  by_cases hb : q + 1 ≤ b
  · have h6 : ((q : ℝ) + 1) * x ≤ b * x := mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hx.le
    have := min_le_right p x
    linarith
  · have h6 : (b : ℝ) ≤ q := by exact_mod_cast (by omega : b ≤ q)
    have h7 := mul_nonneg (sub_nonneg.2 h6) (sub_nonneg.2 hxy)
    have := min_le_left p x
    nlinarith

theorem front_cap {x : ℝ} (hx : 0 ≤ x) {F : List ℕ} (hF : ∀ j ∈ F, 0 ≤ r j) :
    0 ≤ (F.map r).sum ∧ MA r x F ≤ min (F.map r).sum x + ((F.length - 1 : ℕ) : ℝ) * x := by
  induction F with
  | nil => simp [MA, hx]
  | cons a l ih =>
    have ha := hF a List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun j hj => hF j (List.mem_cons_of_mem _ hj)
    rw [MA_cons, List.map_cons, List.sum_cons]
    refine ⟨by linarith, ?_⟩
    cases l with
    | nil => simp [MA]
    | cons b l =>
      simp only [List.length_cons, Nat.add_sub_cancel] at h2 ⊢
      push_cast
      have h3 : min (r a) x + min ((b :: l).map r).sum x ≤ min (r a + ((b :: l).map r).sum) x + x := by
        have e1 := min_le_left (r a) x
        have e2 := min_le_right (r a) x
        have e3 := min_le_left ((b :: l).map r).sum x
        have e4 := min_le_right ((b :: l).map r).sum x
        rcases min_choice (r a + ((b :: l).map r).sum) x with e | e <;> rw [e] <;> linarith
      linarith

theorem MO_nonneg {O : ℕ → ℝ} {x : ℝ} {kn : Finset ℕ} (hx : 0 < x) (hO : ∀ j ∈ kn, 0 ≤ O j) :
    0 ≤ MO O x kn := Finset.sum_nonneg fun j hj => le_min (hO j hj) hx.le

theorem spare {D : ℕ} (hD : 4 ≤ D) {c : Core} {O : ℕ → ℝ} (hc : SOK D r c)
    (h0 : ∀ j ∈ c.all, 0 ≤ r j) (hO : ∀ j ∈ c.kn, 0 ≤ O j) (X : ℝ)
    (h : ∀ x, 0 < x → (∀ b, c.y = some b → r b ≤ x) → (c.y = none → X ≤ x) → Bd r O c x)
    {x : ℝ} (hx : 0 < x) : Bd r O c x := by
  have hF0 : ∀ j ∈ c.F, 0 ≤ r j := fun j hj => h0 j (List.mem_append_left _ hj)
  have hfirst := hc.first
  obtain ⟨hs0, hcap⟩ := front_cap hx.le hF0
  have hchg := fun x => chs_le (r := r) x hc.chg
  rcases hy : c.y with _ | b
  · rw [hy] at hfirst
    have hw : c.W ++ jobs c.st = [] := hfirst
    obtain ⟨hw1, hw2⟩ := List.append_eq_nil_iff.1 hw
    have hz : ∀ x, chs r x c.st = 0 := by
      intro x
      have := hchg x
      rw [hw2, List.length_nil, Nat.mul_zero] at this
      rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 this) with h | h
      · omega
      · exact h
    have hE : ∀ x, Ec r c x = 0 := fun x => by simp [Ec, hy, ch, hz]
    have hall : c.all = c.F := by rw [Core.all, hw, List.append_nil]
    have hF1 : c.F.length ≤ 1 := by
      have h1 := hc.size
      rw [hw1, List.length_nil, Nat.mul_zero] at h1
      have h2 := hc.cnt
      have h3 := hc.len
      rcases Nat.mul_eq_zero.1 (Nat.le_zero.1 h1) with h | h <;> omega
    set Y := max (max X x) (c.F.map r).sum with hY
    have hxY : x ≤ Y := (le_max_right X x).trans (le_max_left _ _)
    have h1 := h Y (hx.trans_le hxY) (fun b hb => by rw [hy] at hb; cases hb)
      fun _ => (le_max_left X x).trans (le_max_left _ _)
    unfold Bd at h1 ⊢
    rw [hE, hall, Nat.cast_zero, mul_zero, add_zero] at h1 ⊢
    have h2 : MA r Y c.F = (c.F.map r).sum := by
      apply MA_sum
      intro j hj
      have h3 : c.F = [j] := by
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.1
          (le_antisymm hF1 (List.length_pos_of_mem hj))
        rw [ha] at hj ⊢
        rw [List.mem_singleton.1 hj]
      have h4 : (c.F.map r).sum = r j := by rw [h3]; simp
      rw [← h4]
      exact le_max_right _ _
    have h5 := comb c.kn hO hx hxY 0 (p := (c.F.map r).sum) (by
      rw [Nat.cast_zero, zero_mul, zero_add, ← h2]; exact h1)
    have h6 : c.F.length - 1 = 0 := by omega
    rw [h6, Nat.cast_zero, zero_mul, add_zero] at hcap
    rw [Nat.cast_zero, zero_mul, zero_add] at h5
    exact hcap.trans h5
  · by_cases hle : r b ≤ x
    · exact h x hx (fun b' hb' => by rw [hy] at hb'; cases hb'; exact hle)
        fun h' => by rw [hy] at h'; cases h'
    have hxb := not_le.1 hle
    rw [hy] at hfirst
    obtain ⟨hb1, hb2⟩ := hfirst
    have h1 := h (r b) (hx.trans hxb) (fun b' hb' => by rw [hy] at hb'; cases hb'; exact le_rfl)
      fun h' => by rw [hy] at h'; cases h'
    unfold Bd Ec Core.all at h1 ⊢
    rw [MA_append] at h1 ⊢
    rw [MA_sum fun j hj => lo_le (hc.sep j hj b hb1), MA_eq fun j hj => nlo_le (hb2 j hj), hy,
      show ch r (r b) (some b) (c.F.length - 1) = 0 by simp [ch], Nat.zero_add] at h1
    rw [hy, show ch r x (some b) (c.F.length - 1) = c.F.length - 1 by simp [ch, hxb]]
    have h2 := chs_anti (r := r) hxb.le c.st
    have h3 := hchg (r b)
    have h4 := MA_le (r := r) x (c.W ++ jobs c.st)
    have h5 : chs r (r b) c.st ≤ (c.W ++ jobs c.st).length := by
      have := Nat.mul_le_mul_right (chs r (r b) c.st) hD
      rw [List.length_append]
      omega
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h5
    rw [hq] at h1 h4
    push_cast at h1 h4 ⊢
    have h6 := comb c.kn hO hx hxb.le q (p := (c.F.map r).sum) (by linarith)
    have h7 : (chs r (r b) c.st : ℝ) * x ≤ chs r x c.st * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) hx.le
    linarith

theorem lo_congr {r' : ℕ → ℝ} {i j : ℕ} (hi : r' i = r i) (hj : r' j = r j) :
    lo r' i j ↔ lo r i j := by
  unfold lo; rw [hi, hj]

theorem IsFirst.congr {r' : ℕ → ℝ} {y : Option ℕ} {L : List ℕ} (h : IsFirst r y L)
    (hr : ∀ j ∈ L, r' j = r j) : IsFirst r' y L := by
  cases y with
  | none => exact h
  | some a => exact ⟨h.1, fun x hx => (lo_congr (hr x hx) (hr a h.1)).not.2 (h.2 x hx)⟩

theorem Anch.congr {r' : ℕ → ℝ} {st : List Frame} (h : Anch r st)
    (hr : ∀ j ∈ jobs st, r' j = r j) : Anch r' st := by
  induction st with
  | nil => trivial
  | cons f st ih =>
    exact ⟨h.1.congr hr, ih h.2 fun j hj => hr j (List.mem_append_right _ hj)⟩

theorem chs_congr {r' : ℕ → ℝ} (x : ℝ) {st : List Frame} (h : Anch r st)
    (hr : ∀ j ∈ jobs st, r' j = r j) : chs r' x st = chs r x st := by
  induction st with
  | nil => rfl
  | cons f st ih =>
    rw [chs, chs, ih h.2 fun j hj => hr j (List.mem_append_right _ hj)]
    congr 1
    have h1 := h.1
    unfold ch
    split
    · rfl
    · next b hb =>
      rw [hb] at h1
      rw [hr b h1.1]

theorem SOK.ne_front {D : ℕ} {c : Core} (hc : SOK D r c) {g : ℕ} (hg : g ∈ c.F) :
    ∀ w ∈ c.W ++ jobs c.st, w ≠ g := fun w hw h =>
  (List.nodup_append.1 hc.nodup).2.2 g hg w hw h.symm

theorem SOK.run {D : ℕ} {c : Core} (hc : SOK D r c) {g : ℕ} (hg : g ∈ c.F) {τ : ℝ} (hτ : 0 ≤ τ) :
    SOK D (Function.update r g (r g - τ)) c := by
  have h1 : ∀ w ∈ c.W ++ jobs c.st, Function.update r g (r g - τ) w = r w := fun w hw =>
    Function.update_of_ne (hc.ne_front hg w hw) _ _
  refine { hc with
    first := hc.first.congr h1
    anch := hc.anch.congr fun j hj => h1 j (List.mem_append_right _ hj)
    sep := fun x hx w hw => ?_ }
  have h2 := hc.sep x hx w hw
  by_cases hxg : x = g
  · subst hxg
    unfold lo at *
    rw [h1 w hw, Function.update_self]
    rcases hτ.eq_or_lt with h3 | h3
    · rw [← h3, sub_zero]; exact h2
    · left
      rcases h2 with h2 | h2
      · linarith
      · linarith [h2.1]
  · exact (lo_congr (Function.update_of_ne hxg _ _) (h1 w hw)).2 h2

theorem Bd.run {D : ℕ} {c : Core} {O O' : ℕ → ℝ} (hc : SOK D r c) {g : ℕ} (hg : g ∈ c.F) {τ x : ℝ}
    (hτ : 0 ≤ τ) (hO : ∀ j ∈ c.kn, O' j ≤ O j) (hdrop : ∑ j ∈ c.kn, (O j - O' j) ≤ τ)
    (hx : r g ≤ x) (h : Bd r O c x) : Bd (Function.update r g (r g - τ)) O' c x := by
  have h1 : ∀ w ∈ c.W ++ jobs c.st, Function.update r g (r g - τ) w = r w := fun w hw =>
    Function.update_of_ne (hc.ne_front hg w hw) _ _
  have hE : Ec (Function.update r g (r g - τ)) c x = Ec r c x := by
    unfold Ec
    rw [chs_congr x hc.anch fun j hj => h1 j (List.mem_append_right _ hj)]
    congr 1
    have h2 := hc.first
    unfold ch
    split
    · rfl
    · next b hb =>
      rw [hb] at h2
      rw [h1 b h2.1]
  have hp := List.perm_cons_erase (show g ∈ c.all from List.mem_append_left _ hg)
  have hM : MA (Function.update r g (r g - τ)) x c.all = MA r x c.all - τ := by
    rw [MA_perm x hp, MA_perm (r := r) x hp, MA_cons, MA_cons, Function.update_self,
      MA_congr (r := r) x fun j hj => Function.update_of_ne (hc.nodup.mem_erase_iff.1 hj).1 _ _,
      min_eq_left hx, min_eq_left (by linarith)]
    ring
  have hOx : MO O x c.kn - τ ≤ MO O' x c.kn := by
    have h2 : MO O x c.kn - MO O' x c.kn ≤ ∑ j ∈ c.kn, (O j - O' j) := by
      unfold MO
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j hj
      have h3 := hO j hj
      have h4 := min_le_left (O j) x
      have h5 := min_le_right (O j) x
      rcases min_choice (O' j) x with h6 | h6 <;> rw [h6] <;> linarith
    linarith
  unfold Bd at h ⊢
  rw [hE, hM]
  linarith

/-- Finished jobs are taken out of the front. -/
def Core.drop (c : Core) (fin : Finset ℕ) : Core := { c with F := c.F.filter fun j => j ∉ fin }

theorem drop_sub (c : Core) (fin : Finset ℕ) : (c.drop fin).all.Sublist c.all :=
  List.Sublist.append List.filter_sublist (List.Sublist.refl _)

theorem SOK.drop {D : ℕ} {c : Core} (hc : SOK D r c) (fin : Finset ℕ) : SOK D r (c.drop fin) :=
  { hc with
    nodup := hc.nodup.sublist (drop_sub c fin)
    sep := fun x hx => hc.sep x (List.mem_filter.1 hx).1
    len := (List.length_filter_le _ _).trans hc.len }

theorem Bd.drop {c : Core} {O : ℕ → ℝ} {fin : Finset ℕ} (hfin : ∀ j ∈ c.F, j ∈ fin → r j = 0)
    {x : ℝ} (hx : 0 < x) (hy : ∀ b, c.y = some b → r b ≤ x) (h : Bd r O c x) :
    Bd r O (c.drop fin) x := by
  have h1 : ∀ F : List ℕ, (∀ j ∈ F, j ∈ fin → r j = 0) →
      MA r x (F.filter fun j => j ∉ fin) = MA r x F := by
    intro F hF
    induction F with
    | nil => rfl
    | cons a F ih =>
      have h2 := ih fun j hj => hF j (List.mem_cons_of_mem _ hj)
      by_cases ha : a ∈ fin
      · rw [List.filter_cons_of_neg (by simpa using ha), h2, MA_cons, hF a List.mem_cons_self ha,
          min_eq_left hx.le, zero_add]
      · rw [List.filter_cons_of_pos (by simpa using ha), MA_cons, MA_cons, h2]
  unfold Bd at *
  have h2 : MA r x (c.drop fin).all = MA r x c.all := by
    simp only [Core.all, Core.drop, MA_append, h1 c.F hfin]
  have h3 : Ec r (c.drop fin) x = Ec r c x := by
    unfold Ec
    rw [show (c.drop fin).y = c.y from rfl, ch_zero _ hy, ch_zero _ hy]
    rfl
  rw [h2, h3]
  exact h

theorem SOK.empty {D : ℕ} (kn : Finset ℕ) : SOK D r ⟨[], 1, 0, [], none, [], kn⟩ := by
  constructor <;> simp [Core.all, jobs, IsFirst, Anch]

theorem Bd.empty {O : ℕ → ℝ} {c : Core} (h : c.all = []) {x : ℝ} (hx : 0 < x)
    (hO : ∀ j ∈ c.kn, 0 ≤ O j) : Bd r O c x := by
  unfold Bd
  rw [h]
  have := MO_nonneg hx hO
  have : MA r x [] = 0 := rfl
  positivity

theorem SOK.refill {D : ℕ} {c c' : Core} (hc : SOK D r c) (h : Ref r D c.kn c.st c.W c') :
    SOK D r c' := by
  have hl := List.length_pos_iff.2 h.ne
  obtain ⟨pre, h1, -⟩ := h.pre
  exact ⟨h.perm.nodup_iff.2 (List.nodup_append.1 hc.nodup).2.1, h.first, h.anch, h.sep,
    by rw [h.f0]; exact h.size, by rw [h.cnt, h.f0]; exact hl, by rw [h.f0]; omega,
    fun f hf => hc.chg f (by rw [h1]; exact List.mem_append_right _ hf)⟩

theorem Bd.refill {D : ℕ} (hD : 4 ≤ D) {c c' : Core} {O : ℕ → ℝ} (hc : SOK D r c) (hF : c.F = [])
    (h : Ref r D c.kn c.st c.W c') (h0 : ∀ j ∈ c.all, 0 ≤ r j) (hO : ∀ j ∈ c.kn, 0 ≤ O j)
    (hb : ∀ x, 0 < x → Bd r O c x) {x : ℝ} (hx : 0 < x) : Bd r O c' x := by
  obtain ⟨pre, h1, h2⟩ := h.pre
  have hall : c.all = c.W ++ jobs c.st := by rw [Core.all, hF, List.nil_append]
  have hX : ∃ X, ∀ f ∈ pre, ∀ p, f.y = some p → r p ≤ X := by
    clear h1 h2
    induction pre with
    | nil => exact ⟨0, by simp⟩
    | cons f pre ih =>
      obtain ⟨X, hX⟩ := ih
      refine ⟨max X (r (f.y.getD 0)), ?_⟩
      intro g hg p hp
      rcases List.mem_cons.1 hg with rfl | hg
      · rw [hp]; exact le_max_right _ _
      · exact (hX g hg p hp).trans (le_max_left _ _)
  obtain ⟨X, hX⟩ := hX
  refine spare hD (hc.refill h) (fun j hj => h0 j (by rw [hall]; exact h.perm.mem_iff.1 hj))
    (by rw [h.kn]; exact hO) X ?_ hx
  intro x hx hy1 hy2
  have h3 := hb x hx
  unfold Bd at h3 ⊢
  rw [hall] at h3
  rw [show MA r x c'.all = _ from MA_perm x h.perm, h.kn]
  have h4 : chs r x pre = 0 := by
    have : ∀ f ∈ pre, ∀ p, f.y = some p → r p ≤ x := by
      intro f hf p hp
      rcases hq : c'.y with _ | q
      · exact (hX f hf p hp).trans (hy2 hq)
      · exact (nlo_le (h2 f hf p hp q hq)).trans (hy1 q hq)
    clear h1 h2 hX
    induction pre with
    | nil => rfl
    | cons f pre ih =>
      rw [chs, ch_zero _ (this f List.mem_cons_self),
        ih fun g hg => this g (List.mem_cons_of_mem _ hg)]
  have h5 : Ec r c x ≤ Ec r c' x := by
    unfold Ec
    rw [hF, h1, chs_append, h4]
    have := ch_le (r := r) x c.y (([] : List ℕ).length - 1)
    simp only [List.length_nil] at this ⊢
    omega
  have h6 : x * (Ec r c x : ℝ) ≤ x * Ec r c' x :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h5) hx.le
  linarith

/-- The bound gives the number of unfinished jobs. -/
theorem count_le {D : ℕ} {c : Core} {O : ℕ → ℝ} (hc : SOK D r c) (hpos : ∀ j ∈ c.all, 0 < r j)
    (hb : ∀ x, 0 < x → Bd r O c x) :
    D * c.all.length ≤ D * (c.kn.filter fun j => 0 < O j).card + 4 * c.all.length := by
  have hx : ∀ L : List ℕ, (∀ j ∈ L, 0 < r j) → ∃ x, 0 < x ∧ ∀ j ∈ L, x ≤ r j := by
    intro L hL
    induction L with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons a L ih =>
      obtain ⟨x, h1, h2⟩ := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
      refine ⟨min x (r a), lt_min h1 (hL a List.mem_cons_self), ?_⟩
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 j hj)
  obtain ⟨x, hx, hxr⟩ := hx c.all hpos
  have h1 := hb x hx
  unfold Bd at h1
  rw [MA_eq hxr] at h1
  have h2 : MO O x c.kn ≤ (c.kn.filter fun j => 0 < O j).card * x := by
    unfold MO
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (not_lt.1 h)
  have h3 : c.all.length ≤ (c.kn.filter fun j => 0 < O j).card + Ec r c x := by
    have : (c.all.length : ℝ) * x ≤ ((c.kn.filter fun j => 0 < O j).card + Ec r c x) * x := by
      linarith
    exact_mod_cast le_of_mul_le_mul_right this hx
  have h4 : D * Ec r c x ≤ 4 * c.all.length := by
    have e1 := chs_le (r := r) x hc.chg
    have e2 := Nat.mul_le_mul_left D (ch_le (r := r) x c.y (c.F.length - 1))
    have e3 : c.F.length - 1 ≤ 2 * (c.f0 - 1) := by
      have := hc.len; have := hc.cnt; omega
    have e4 := Nat.mul_le_mul_left D e3
    have e5 : D * (2 * (c.f0 - 1)) = 2 * (D * (c.f0 - 1)) := by ring
    have e6 := hc.size
    simp only [Core.all, List.length_append, Ec, Nat.mul_add]
    omega
  have := Nat.mul_le_mul_left D h3
  rw [Nat.mul_add] at this
  omega

/-! ## Arrivals, and all that happens between two runs -/

/-- Does job `j` go to the front? -/
def toFront (j : ℕ) : Option ℕ → Tree Bool
  | none => .leaf true
  | some b => less j b

/-- The arrival of job `j`, with an interrupt if the front has received as many jobs as it had. -/
def arrive (d j : ℕ) (c : Core) : Tree Core :=
  if c.F = [] then .leaf { c with F := [j], f0 := 1, cnt := 0, kn := insert j c.kn }
  else (toFront j c.y).bind fun t =>
    if t then
      if c.cnt + 1 < c.f0 then
        .leaf { c with F := j :: c.F, cnt := c.cnt + 1, kn := insert j c.kn }
      else (pick d (j :: c.F)).bind fun v =>
        finish v (j :: c.F) c.y (⟨c.W, c.y, c.F.length - 1⟩ :: c.st) (insert j c.kn)
    else .leaf { c with W := j :: c.W, kn := insert j c.kn }

def arrivals (d : ℕ) : List ℕ → Core → Tree Core
  | [], c => .leaf c
  | j :: l, c => (arrive d j c).bind (arrivals d l)

def refill (d : ℕ) (c : Core) : Tree Core :=
  if c.F = [] then start d c.kn c.st c.W else .leaf c

/-- Completions, a refill if the front is empty, and arrivals. -/
def settle (d : ℕ) (rel fin : Finset ℕ) (c : Core) : Tree Core :=
  (refill d (c.drop fin)).bind fun c' => arrivals d (rel \ c.kn).toList c'

/-- The invariant between two operations, after `N` comparisons. `Os` is the set of the remaining works
in all other schedules. -/
structure COK (D : ℕ) (r : ℕ → ℝ) (P : ℕ → Prop) (Os : Set (ℕ → ℝ)) (c : Core) (N : ℕ) : Prop where
  sok : SOK D r c
  act : ∀ j ∈ c.all, P j
  sub : ∀ j ∈ c.all, j ∈ c.kn
  cov : ∀ j ∈ c.kn, 0 < r j → j ∈ c.all
  bd : ∀ O ∈ Os, ∀ x, 0 < x → Bd r O c x
  cost : N + c.st.length + (86 + 2 * Kc D) * c.cnt + Kc D * (c.W.length + (jobs c.st).length) ≤
    (88 + 2 * Kc D) * c.kn.card

variable {Os : Set (ℕ → ℝ)}

theorem refill_wp {D : ℕ} (hD : 4 ≤ D) {c : Core} {N : ℕ} (hP : ∀ j, P j → 0 < r j)
    (hOs : ∀ O ∈ Os, ∀ j, 0 ≤ O j) (h : COK D r P Os c N) :
    (refill (D + 1) c).WP r P fun c' k =>
      COK D r P Os c' (N + k) ∧ (c'.F = [] → c'.all = []) ∧ c'.kn = c.kn := by
  unfold refill
  split_ifs with hF
  swap
  · exact ⟨h, fun h' => absurd h' hF, rfl⟩
  have hall : c.all = c.W ++ jobs c.st := by rw [Core.all, hF, List.nil_append]
  refine (start_wp c.kn c.st c.W (by rw [← hall]; exact h.sok.nodup)
    (by rw [← hall]; exact h.act) h.sok.anch).mono ?_
  have hcost := h.cost
  rintro c' k (⟨h1, rfl, rfl⟩ | ⟨h1, h2⟩)
  · refine ⟨⟨SOK.empty _, by simp [Core.all, jobs], by simp [Core.all, jobs], ?_, ?_, ?_⟩,
      fun _ => by simp [Core.all, jobs], rfl⟩
    · intro j hj hr
      have := h.cov j hj hr
      rw [hall, h1] at this
      simp at this
    · exact fun O hO x hx => Bd.empty (by simp [Core.all, jobs]) hx fun j _ => hOs O hO j
    · simp only [List.length_nil, jobs, Nat.mul_zero, Nat.add_zero]
      omega
  · have hp : c'.all.Perm c.all := by rw [hall]; exact h1.perm
    refine ⟨⟨h.sok.refill h1, fun j hj => h.act j (hp.mem_iff.1 hj), ?_, ?_, ?_, ?_⟩,
      fun h' => absurd h' h1.ne, h1.kn⟩
    · intro j hj; rw [h1.kn]; exact h.sub j (hp.mem_iff.1 hj)
    · intro j hj hr; rw [h1.kn] at hj; exact hp.mem_iff.2 (h.cov j hj hr)
    · exact fun O hO x hx => Bd.refill hD h.sok hF h1 (fun j hj => (hP j (h.act j hj)).le)
        (fun j _ => hOs O hO j) (h.bd O hO) hx
    · have hl := h1.perm.length_eq
      simp only [List.length_append] at hl
      have h3 := congrArg (Kc D * ·) hl
      simp only [Nat.mul_add] at h3
      rw [h1.kn, h1.cnt]
      simp only [Nat.mul_add, Nat.mul_zero] at hcost ⊢
      omega

theorem toFront_wp {y : Option ℕ} {L : List ℕ} {j : ℕ} (hy : IsFirst r y L) (hj : P j) (hjL : j ∉ L)
    (hL : ∀ x ∈ L, P x) :
    (toFront j y).WP r P fun t k => k ≤ 1 ∧ (t = true → ∀ w ∈ L, lo r j w) ∧
      (t = false → ∃ b, y = some b ∧ lo r b j) := by
  classical
  cases y with
  | none =>
    rw [show L = [] from hy]
    exact ⟨Nat.zero_le _, by simp, by simp⟩
  | some b =>
    refine less_wp hj (hL b hy.1) ⟨le_rfl, ?_, ?_⟩
    · intro h w hw
      exact lo_of_lo_of_nlo (by simpa using h) (hy.2 w hw)
    · intro h
      refine ⟨b, rfl, (lo_total ?_).resolve_right (by simpa using h)⟩
      rintro rfl
      exact hjL hy.1

theorem ch_mono (x : ℝ) (y : Option ℕ) {g g' : ℕ} (h : g ≤ g') : ch r x y g ≤ ch r x y g' := by
  unfold ch
  split
  · exact le_rfl
  · split_ifs
    · exact h
    · exact le_rfl

theorem Bd.arrive {c c' : Core} {O : ℕ → ℝ} {j : ℕ} {x : ℝ} (hx : 0 < x) (hj : j ∉ c.kn)
    (hO : O j = r j) (hall : c'.all.Perm (j :: c.all)) (hkn : c'.kn = insert j c.kn)
    (hE : Ec r c x ≤ Ec r c' x) (h : Bd r O c x) : Bd r O c' x := by
  unfold Bd at *
  rw [MA_perm x hall, MA_cons, hkn, MO, Finset.sum_insert hj, hO]
  have h6 : x * (Ec r c x : ℝ) ≤ x * Ec r c' x :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hE) hx.le
  unfold MO at h
  linarith

theorem arrive_wp {D : ℕ} {c : Core} {N j : ℕ} (h : COK D r P Os c N) (hb : c.F = [] → c.all = []) (hj : j ∉ c.kn) (hPj : P j)
    (hO : ∀ O ∈ Os, O j = r j) :
    (arrive (D + 1) j c).WP r P fun c' k =>
      COK D r P Os c' (N + k) ∧ (c'.F = [] → c'.all = []) ∧ c'.kn = insert j c.kn := by
  have hcost := h.cost
  have hcard := Finset.card_insert_of_notMem hj
  have hjall : j ∉ c.all := fun h' => hj (h.sub j h')
  -- what is common to all cases
  have key : ∀ (c' : Core) (k : ℕ), c'.all.Perm (j :: c.all) → c'.kn = insert j c.kn → SOK D r c' →
      (∀ x, Ec r c x ≤ Ec r c' x) →
      N + k + c'.st.length + (86 + 2 * Kc D) * c'.cnt + Kc D * (c'.W.length + (jobs c'.st).length) ≤
        (88 + 2 * Kc D) * (c.kn.card + 1) → COK D r P Os c' (N + k) := by
    intro c' k h1 h2 h3 h4 h5
    refine ⟨h3, ?_, ?_, ?_, fun O hO' x hx => Bd.arrive hx hj (hO O hO') h1 h2 (h4 x)
      (h.bd O hO' x hx), by rw [h2, hcard]; exact h5⟩
    · intro i hi
      rcases List.mem_cons.1 (h1.mem_iff.1 hi) with rfl | hi
      · exact hPj
      · exact h.act i hi
    · intro i hi
      rw [h2]
      rcases List.mem_cons.1 (h1.mem_iff.1 hi) with rfl | hi
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h.sub i hi)
    · intro i hi hr
      rw [h2] at hi
      apply h1.mem_iff.2
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.cov i hi hr)
  have hnod : ∀ c' : Core, c'.all.Perm (j :: c.all) → c'.all.Nodup := fun c' h1 =>
    h1.nodup_iff.2 (List.nodup_cons.2 ⟨hjall, h.sok.nodup⟩)
  unfold arrive
  by_cases hF : c.F = []
  · -- nothing is alive
    rw [ite_eq_left hF]
    have hall := hb hF
    obtain ⟨-, hw⟩ := List.append_eq_nil_iff.1 hall
    obtain ⟨hw1, hw2⟩ := List.append_eq_nil_iff.1 hw
    refine ⟨key _ 0 ?_ rfl ?_ ?_ ?_, by simp, rfl⟩
    · simp [Core.all, hw1, hw2, hF]
    · refine { h.sok with nodup := ?_, sep := ?_, size := ?_, cnt := ?_, len := ?_ }
      · simp [Core.all, hw1, hw2]
      · simp [hw1, hw2]
      · simp
      · simp
      · simp
    · intro x
      unfold Ec
      rw [hF]
      exact le_rfl
    · simp only [Nat.mul_zero, Nat.mul_succ]
      omega
  rw [ite_eq_right hF]
  have hw : ∀ w ∈ c.W ++ jobs c.st, w ∈ c.all := fun w hw => List.mem_append_right _ hw
  refine Tree.WP.bind ((toFront_wp h.sok.first hPj (fun h' => hjall (hw j h'))
    fun x hx => h.act x (hw x hx)).mono ?_)
  rintro t k0 ⟨hk0, ht1, ht2⟩
  cases t with
  | false =>
    obtain ⟨b, hy, hbj⟩ := ht2 rfl
    have hfirst := h.sok.first
    rw [hy] at hfirst
    have hp : (c.F ++ (j :: c.W ++ jobs c.st)).Perm (j :: c.all) := List.perm_middle
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨key _ (k0 + 0) hp rfl ?_ (fun x => le_rfl) ?_, fun h' => absurd h' hF, rfl⟩
    · refine { h.sok with nodup := hnod _ hp, first := ?_, sep := ?_, size := ?_ }
      · change IsFirst r c.y _
        rw [hy]
        refine ⟨List.mem_cons_of_mem _ hfirst.1, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact fun h' => lo_irrefl b (lo_trans hbj h')
        · exact hfirst.2 x hx
      · intro x hx w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact lo_trans (h.sok.sep x hx b hfirst.1) hbj
        · exact h.sok.sep x hx w hw
      · have := h.sok.size
        simp only [List.length_cons]
        omega
    · simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hcost ⊢
      omega
  | true =>
    have hjw := ht1 rfl
    have hsepj : ∀ x ∈ j :: c.F, ∀ w ∈ c.W ++ jobs c.st, lo r x w := by
      intro x hx w hw
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hjw w hw
      · exact h.sok.sep x hx w hw
    have hlen := h.sok.len
    have hcnt := h.sok.cnt
    simp only [ite_true]
    split_ifs with hc
    · -- no interrupt
      refine ⟨key _ (k0 + 0) (List.Perm.refl _) rfl ?_ ?_ ?_, by simp, rfl⟩
      · refine { h.sok with
          nodup := hnod _ (List.Perm.refl _), sep := hsepj, cnt := hc, len := ?_ }
        simp only [List.length_cons]
        omega
      · intro x
        unfold Ec
        exact Nat.add_le_add_right (ch_mono x _ (by simp only [List.length_cons]; omega)) _
      · simp only [Nat.mul_succ]
        omega
    · -- an interrupt
      have hnF : (j :: c.F).Nodup := List.nodup_cons.2
        ⟨fun h' => hjall (List.mem_append_left _ h'), (List.nodup_append.1 h.sok.nodup).1⟩
      have hPF : ∀ x ∈ j :: c.F, P x := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hPj
        · exact h.act x (List.mem_append_left _ hx)
      refine Tree.WP.bind ((pick_wp (D + 1) (by simp) hPF hnF).mono ?_)
      rintro v k1 ⟨q1, q2, q3⟩
      refine (finish_wp (st := ⟨c.W, c.y, c.F.length - 1⟩ :: c.st) (insert j c.kn) q2 hnF hPF
        (fun x hx => h.act x (hw x hx)) h.sok.first (hsepj v q2)).mono ?_
      rintro c' k2 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩
      obtain ⟨a, ha0, -, ha2, -, -⟩ :=
        div_facts (D := D) (z := (j :: c.F).length) (u := 0) (by simp)
      rw [q3, ha0] at h6
      have hl := h7.length_eq
      simp only [List.length_append, List.length_cons] at hl ha2 h1 q1
      have hp : c'.all.Perm (j :: c.all) := by
        have := h7.append_right (c.W ++ jobs c.st)
        rw [Core.all, h2]
        simp only [List.append_assoc, List.cons_append] at this
        exact this
      refine ⟨key c' _ hp h3 ⟨hnod _ hp, h8, ?_, h9, ?_, ?_, ?_, ?_⟩ ?_ ?_, ?_, h3⟩
      · rw [h2]; exact ⟨h.sok.first, h.sok.anch⟩
      · rw [h5]
        exact size_fact (a := a) (f := c'.F.length) (w := D * a) (by omega) le_rfl (by omega) rfl
      · rw [h4, h5]; omega
      · rw [h5]; omega
      · intro f hf
        rw [h2] at hf
        rcases List.mem_cons.1 hf with rfl | hf
        · have e4 : D * (c.F.length - 1) ≤ D * (2 * (c.f0 - 1)) :=
            Nat.mul_le_mul_left D (by omega)
          have e5 : D * (2 * (c.f0 - 1)) = 2 * (D * (c.f0 - 1)) := by ring
          have e6 := h.sok.size
          simp only
          omega
        · exact h.sok.chg f hf
      · intro x
        unfold Ec
        rw [h2, chs]
        exact Nat.le_add_left _ _
      · have e1 : Kc D * c'.W.length ≤ Kc D * (2 * c.cnt + 1) := Nat.mul_le_mul_left _ (by omega)
        have e2 : Kc D * (2 * c.cnt + 1) = 2 * (Kc D * c.cnt) + Kc D := by ring
        have e3 : (86 + 2 * Kc D) * c.cnt = 86 * c.cnt + 2 * (Kc D * c.cnt) := by ring
        rw [h2, h4]
        simp only [jobs, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_zero,
          Nat.mul_one] at hcost ⊢
        omega
      · intro h'; rw [h'] at h6; simp at h6

theorem arrivals_wp {D : ℕ} : ∀ (l : List ℕ) (c : Core) (N : ℕ),
    COK D r P Os c N → (c.F = [] → c.all = []) → l.Nodup →
    (∀ j ∈ l, j ∉ c.kn ∧ P j ∧ ∀ O ∈ Os, O j = r j) →
    (arrivals (D + 1) l c).WP r P fun c' k =>
      COK D r P Os c' (N + k) ∧ (c'.F = [] → c'.all = []) ∧ c'.kn = c.kn ∪ l.toFinset := by
  intro l
  induction l with
  | nil => exact fun c N h hb _ _ => ⟨h, hb, by simp⟩
  | cons j l ih =>
    intro c N h hb hn hl
    rw [List.nodup_cons] at hn
    obtain ⟨h1, h2, h3⟩ := hl j List.mem_cons_self
    refine Tree.WP.bind ((arrive_wp h hb h1 h2 h3).mono ?_)
    rintro c1 k1 ⟨g1, g2, g3⟩
    refine (ih c1 _ g1 g2 hn.2 ?_).mono ?_
    · intro i hi
      obtain ⟨e1, e2⟩ := hl i (List.mem_cons_of_mem _ hi)
      refine ⟨?_, e2⟩
      rw [g3, Finset.mem_insert]
      rintro (rfl | h')
      · exact hn.1 hi
      · exact e1 h'
    · rintro c2 k2 ⟨f1, f2, f3⟩
      refine ⟨by rwa [Nat.add_assoc] at f1, f2, ?_⟩
      rw [f3, g3, List.toFinset_cons, Finset.insert_union, Finset.union_insert]

/-- What is known of the memory `c` just after a run or a wait. -/
structure Pre (D : ℕ) (r : ℕ → ℝ) (P : ℕ → Prop) (Os : Set (ℕ → ℝ)) (c : Core) (N : ℕ) : Prop where
  sok : SOK D r c
  r0 : ∀ j ∈ c.all, 0 ≤ r j
  act : ∀ j ∈ c.all, r j ≠ 0 → P j
  wpos : ∀ j ∈ c.W ++ jobs c.st, r j ≠ 0
  sub : ∀ j ∈ c.all, j ∈ c.kn
  cov : ∀ j ∈ c.kn, 0 < r j → j ∈ c.all
  bd : ∃ X, ∀ O ∈ Os, ∀ x, 0 < x → (∀ b, c.y = some b → r b ≤ x) → (c.y = none → X ≤ x) →
    Bd r O c x
  cost : N + c.st.length + (86 + 2 * Kc D) * c.cnt + Kc D * (c.W.length + (jobs c.st).length) ≤
    (88 + 2 * Kc D) * c.kn.card

theorem settle_wp {D : ℕ} (hD : 4 ≤ D) {c : Core} {N : ℕ} {rel fin : Finset ℕ}
    (hP : ∀ j, P j → 0 < r j) (hOs : ∀ O ∈ Os, ∀ j, 0 ≤ O j) (h : Pre D r P Os c N)
    (hfin : ∀ j ∈ c.all, j ∈ fin ↔ r j = 0) (hrel : c.kn ⊆ rel)
    (hnew : ∀ j ∈ rel, j ∉ c.kn → P j ∧ ∀ O ∈ Os, O j = r j) :
    (settle (D + 1) rel fin c).WP r P fun c' k =>
      COK D r P Os c' (N + k) ∧ (c'.F = [] → c'.all = []) ∧ c'.kn = rel := by
  have hsub := (drop_sub c fin).subset
  have hne : ∀ j ∈ (c.drop fin).all, r j ≠ 0 := by
    intro j hj
    rcases List.mem_append.1 hj with hj' | hj'
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hj'
      exact fun h3 => (by simpa using h2 : j ∉ fin) ((hfin j (hsub hj)).2 h3)
    · exact h.wpos j hj'
  obtain ⟨X, hX⟩ := h.bd
  have hcok : COK D r P Os (c.drop fin) N := by
    refine ⟨h.sok.drop fin, fun j hj => h.act j (hsub hj) (hne j hj), fun j hj => h.sub j (hsub hj),
      ?_, ?_, h.cost⟩
    · intro j hj hr
      rcases List.mem_append.1 (h.cov j hj hr) with h1 | h1
      · refine List.mem_append_left _ (List.mem_filter.2 ⟨h1, ?_⟩)
        simpa using fun h2 => hr.ne' ((hfin j (List.mem_append_left _ h1)).1 h2)
      · exact List.mem_append_right _ h1
    · intro O hO x hx
      exact spare hD (h.sok.drop fin) (fun j hj => h.r0 j (hsub hj)) (fun j _ => hOs O hO j) X
        (fun x hx h1 h2 => Bd.drop
          (fun j hj => (hfin j (List.mem_append_left _ hj)).1) hx h1 (hX O hO x hx h1 h2)) hx
  refine Tree.WP.bind ((refill_wp hD hP hOs hcok).mono ?_)
  rintro c1 k1 ⟨g1, g2, g3⟩
  have g3' : c1.kn = c.kn := g3
  refine (arrivals_wp _ c1 _ g1 g2 (Finset.nodup_toList _) ?_).mono ?_
  · intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (Finset.mem_toList.1 hj)
    exact ⟨by rw [g3']; exact h2, hnew j h1 h2⟩
  · rintro c2 k2 ⟨f1, f2, f3⟩
    refine ⟨by rwa [Nat.add_assoc] at f1, f2, ?_⟩
    rw [f3, g3', Finset.toList_toFinset, Finset.union_sdiff_of_subset hrel]

/-! ## The scheduler -/

/-- The next action: ask, or run a job of the front, or wait. -/
def mnext : Tree Core → Action
  | .ask i j _ => .compare i j
  | .leaf c => match c.F with
    | [] => .wait
    | g :: _ => .run g 1

/-- The new memory after a view. -/
def mupd (d : ℕ) (m : Tree Core) (v : View) : Tree Core :=
  match m with
  | .ask _ _ f => f (v.answer.getD .eq)
  | .leaf c => settle d v.released v.finished c

/-- The memory after a list of views, the latest first. -/
def mem (d : ℕ) (log : List View) : Tree Core :=
  log.foldr (fun v m => mupd d m v) (.leaf ⟨[], 1, 0, [], none, [], ∅⟩)

def sched (d : ℕ) : Scheduler := fun log => mnext (mem d log)

/-! ## Other schedules -/

/-- Remaining work of job `j` in the schedule `S`. -/
def rS {I : Jobs n} (S : Schedule I) (j : Fin n) (t : ℝ) : ℝ := max (I.size j - S.service j t) 0

variable {I : Jobs n}

theorem rS_nonneg (S : Schedule I) (j : Fin n) (t : ℝ) : 0 ≤ rS S j t := le_max_right _ _

theorem rS_anti (S : Schedule I) (j : Fin n) {s t : ℝ} (h : s ≤ t) : rS S j t ≤ rS S j s :=
  max_le_max (sub_le_sub_left (S.mono j h) _) le_rfl

theorem rS_out (S : Schedule I) (j : Fin n) {t : ℝ} (h : t ≤ I.release j) :
    rS S j t = I.size j := by
  unfold rS
  rw [S.start j t h, sub_zero, max_eq_left (I.size_pos j).le]

theorem rS_drop (S : Schedule I) {s t : ℝ} (h : s ≤ t) :
    ∑ j, (rS S j s - rS S j t) ≤ t - s := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (S.speed s t h)
  have h2 := S.mono j h
  have h3 : I.size j - S.service j t ≤ rS S j t := le_max_left _ _
  have h4 := rS_nonneg S j t
  have h5 : rS S j s ≤ rS S j t + (S.service j t - S.service j s) :=
    max_le (by linarith) (by linarith)
  linarith

theorem rS_done (S : Schedule I) (j : Fin n) {t : ℝ} (h : S.completion j ≤ t) : rS S j t = 0 := by
  have h1 := S.completes j
  have h2 := S.mono j h
  exact max_eq_right (by linarith)

theorem release_lt_completion (S : Schedule I) (j : Fin n) : I.release j < S.completion j := by
  by_contra h
  have h1 := S.start j _ (not_lt.1 h)
  have h2 := S.completes j
  have h3 := I.size_pos j
  linarith

/-! ## The invariant of the play -/

/-- A function on the jobs as a function on labels. -/
def rN (f : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then f ⟨j, h⟩ else 0

theorem rN_val (f : Fin n → ℝ) (j : Fin n) : rN f j = f j := dite_eq_left j.isLt

theorem rN_update (f : Fin n → ℝ) (g : Fin n) (v : ℝ) :
    rN (Function.update f g v) = Function.update (rN f) (g : ℕ) v := by
  funext j
  by_cases h : j < n
  · obtain ⟨i, rfl⟩ : ∃ i : Fin n, (i : ℕ) = j := ⟨⟨j, h⟩, rfl⟩
    rw [rN_val]
    by_cases h2 : i = g
    · subst h2; simp
    · rw [Function.update_of_ne h2, Function.update_of_ne (fun h3 => h2 (Fin.ext h3)), rN_val]
  · have h2 : j ≠ g := fun h3 => h (h3 ▸ g.isLt)
    rw [Function.update_of_ne h2]
    unfold rN
    rw [dite_eq_right h, dite_eq_right h]

/-- The remaining works at time `t` in all other schedules. -/
def OsAt (I : Jobs n) (t : ℝ) : Set (ℕ → ℝ) := {O | ∃ S : Schedule I, O = rN fun j => rS S j t}

def PA (I : Jobs n) (s : State n) (j : ℕ) : Prop := ∃ h : j < n, isActive I s ⟨j, h⟩

theorem PA_pos {s : State n} (j : ℕ) (h : PA I s j) : 0 < rN s.remaining j := by
  obtain ⟨h1, h2⟩ := h
  rw [rN, dite_eq_left h1]
  exact h2.2

theorem OsAt_nonneg {t : ℝ} : ∀ O ∈ OsAt I t, ∀ j, 0 ≤ O j := by
  rintro O ⟨S, rfl⟩ j
  unfold rN
  split_ifs
  · exact rS_nonneg S _ _
  · exact le_rfl

open Classical in
/-- The number of jobs unfinished at the earlier time `t`, seen from the state `s`. -/
def cntA (I : Jobs n) (s : State n) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => I.release j ≤ t ∧ (s.remaining j ≠ 0 ∨ t < s.completion j)).card

structure Base (D : ℕ) (I : Jobs n) (s : State n) : Prop where
  r0 : ∀ j, 0 ≤ s.remaining j
  out : ∀ j, s.time < I.release j → s.remaining j = I.size j
  done : ∀ j, s.remaining j = 0 → s.completion j ≤ s.time
  ratio : ∀ t, t < s.time → ∀ S : Schedule I,
    D * cntA I s t ≤ D * unfinished I S.completion t + 4 * cntA I s t

structure Good (D : ℕ) (I : Jobs n) (s : State n) (c : Core) (N : ℕ) : Prop where
  cok : COK D (rN s.remaining) (PA I s) (OsAt I s.time) c N
  busy : c.F = [] → c.all = []
  kn : ∀ j, j ∈ c.kn ↔ ∃ h : j < n, I.release ⟨j, h⟩ ≤ s.time

def GInv (D : ℕ) (I : Jobs n) (s : State n) (m : Tree Core) : Prop :=
  Base D I s ∧ m.WP (rN s.remaining) (PA I s) fun c k => Good D I s c (s.comparisons + k)

theorem mem_released (I : Jobs n) (t : ℝ) (f : Fin n → ℝ) (a : Option Ordering) (j : ℕ) :
    j ∈ (view I t f a).released ↔ ∃ h : j < n, I.release ⟨j, h⟩ ≤ t := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i.isLt, (Finset.mem_filter.1 hi).2⟩
  · rintro ⟨h, h'⟩
    exact Finset.mem_image.2 ⟨⟨j, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩, rfl⟩

theorem mem_finished (I : Jobs n) (t : ℝ) (f : Fin n → ℝ) (a : Option Ordering) (j : ℕ) :
    j ∈ (view I t f a).finished ↔ ∃ h : j < n, f ⟨j, h⟩ = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ⟨i.isLt, (Finset.mem_filter.1 hi).2⟩
  · rintro ⟨h, h'⟩
    exact Finset.mem_image.2 ⟨⟨j, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩, rfl⟩

theorem settle_good {D : ℕ} (hD : 4 ≤ D) {s : State n} {c : Core} {N : ℕ}
    (h : Pre D (rN s.remaining) (PA I s) (OsAt I s.time) c N)
    (hkn : ∀ j ∈ c.kn, ∃ h : j < n, I.release ⟨j, h⟩ ≤ s.time)
    (hnew : ∀ j : Fin n, (j : ℕ) ∉ c.kn → s.time ≤ I.release j ∧ s.remaining j = I.size j)
    (ans : Option Ordering) :
    (mupd (D + 1) (.leaf c) (view I s.time s.remaining ans)).WP (rN s.remaining) (PA I s)
      fun c' k => Good D I s c' (N + k) := by
  refine (settle_wp hD PA_pos OsAt_nonneg h ?_ ?_ ?_).mono
    fun c' k ⟨g1, g2, g3⟩ => ⟨g1, g2, fun j => by rw [g3]; exact mem_released _ _ _ _ _⟩
  · intro j hj
    obtain ⟨hj1, -⟩ := hkn j (h.sub j hj)
    rw [mem_finished, rN, dite_eq_left hj1]
    exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨hj1, h2⟩⟩
  · exact fun j hj => (mem_released _ _ _ _ _).2 (hkn j hj)
  · intro j hj hjk
    obtain ⟨h1, h2⟩ := (mem_released _ _ _ _ _).1 hj
    obtain ⟨h3, h4⟩ := hnew ⟨j, h1⟩ hjk
    refine ⟨⟨h1, h2, by rw [h4]; exact I.size_pos _⟩, ?_⟩
    rintro O ⟨S, rfl⟩
    rw [rN, dite_eq_left h1, rN, dite_eq_left h1, h4]
    exact rS_out S _ h3

theorem sum_drop (S : Schedule I) {s t : ℝ} (h : s ≤ t) {kn : Finset ℕ} (hkn : ∀ j ∈ kn, j < n) :
    ∑ j ∈ kn, (rN (fun j => rS S j s) j - rN (fun j => rS S j t) j) ≤ t - s := by
  have h1 : ∑ j ∈ kn, (rN (fun j => rS S j s) j - rN (fun j => rS S j t) j) ≤
      ∑ j ∈ Finset.range n, (rN (fun j => rS S j s) j - rN (fun j => rS S j t) j) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => Finset.mem_range.2 (hkn j hj)
    · intro j hj _
      have hj' := Finset.mem_range.1 hj
      rw [rN, dite_eq_left hj', rN, dite_eq_left hj']
      exact sub_nonneg.2 (rS_anti S _ h)
  refine h1.trans ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => rN (fun j => rS S j s) j - rN (fun j => rS S j t) j) n]
  simp only [rN_val]
  exact rS_drop S h

theorem Good.bd_run {D : ℕ} {s : State n} {c : Core} {N : ℕ} (h : Good D I s c N) {g : ℕ}
    (hg : g ∈ c.F) {τ : ℝ} (hτ : 0 ≤ τ) (S : Schedule I) {x : ℝ} (hx : 0 < x)
    (hx' : rN s.remaining g ≤ x) :
    Bd (Function.update (rN s.remaining) g (rN s.remaining g - τ))
      (rN fun j => rS S j (s.time + τ)) c x := by
  refine Bd.run h.cok.sok hg hτ ?_ ?_ hx' (h.cok.bd _ ⟨S, rfl⟩ x hx)
  · intro j hj
    obtain ⟨h1, -⟩ := (h.kn j).1 hj
    rw [rN, dite_eq_left h1, rN, dite_eq_left h1]
    exact rS_anti S _ (by linarith)
  · have := sum_drop S (show s.time ≤ s.time + τ by linarith) (kn := c.kn)
      fun j hj => ((h.kn j).1 hj).1
    linarith

/-- The condition on `x` in `spare` is enough for `Good.bd_run`. -/
theorem Good.cond {D : ℕ} {s : State n} {c : Core} {N : ℕ} (h : Good D I s c N) {g : ℕ}
    (hg : g ∈ c.F) {v x : ℝ}
    (h1 : ∀ b, c.y = some b → Function.update (rN s.remaining) g v b ≤ x)
    (h2 : c.y = none → rN s.remaining g ≤ x) : rN s.remaining g ≤ x := by
  rcases hy : c.y with _ | b
  · exact h2 hy
  · have hf := h.cok.sok.first
    rw [hy] at hf
    have h3 := h1 b hy
    rw [Function.update_of_ne (h.cok.sok.ne_front hg b hf.1)] at h3
    exact (lo_le (h.cok.sok.sep g hg b hf.1)).trans h3

/-- During a run the other schedule has nearly as many unfinished jobs. -/
theorem Good.count {D : ℕ} (hD : 4 ≤ D) {s : State n} {c : Core} {N : ℕ} (h : Good D I s c N)
    {g : ℕ} (hg : g ∈ c.F) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ < rN s.remaining g) (S : Schedule I) :
    D * c.all.length ≤ D * unfinished I S.completion (s.time + τ) + 4 * c.all.length := by
  classical
  have hsok := h.cok.sok.run hg hτ
  have hpos : ∀ j ∈ c.all, 0 < Function.update (rN s.remaining) g (rN s.remaining g - τ) j := by
    intro j hj
    by_cases hjg : j = g
    · subst hjg; rw [Function.update_self]; linarith
    · rw [Function.update_of_ne hjg]; exact PA_pos j (h.cok.act j hj)
  have hO := OsAt_nonneg (I := I) (t := s.time + τ) _ ⟨S, rfl⟩
  refine (count_le hsok hpos fun x hx => spare hD hsok (fun j hj => (hpos j hj).le)
    (fun j _ => hO j) (rN s.remaining g)
    (fun x hx h1 h2 => h.bd_run hg hτ S hx (h.cond hg h1 h2)) hx).trans ?_
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  refine (Finset.card_le_card (t := (Finset.univ.filter fun j =>
    I.release j ≤ s.time + τ ∧ s.time + τ < S.completion j).image Fin.val) ?_).trans
      Finset.card_image_le
  intro j hj
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  obtain ⟨h3, h4⟩ := (h.kn j).1 h1
  rw [rN, dite_eq_left h3] at h2
  refine Finset.mem_image.2 ⟨⟨j, h3⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith, ?_⟩, rfl⟩
  by_contra h5
  rw [rS_done S _ (not_lt.1 h5)] at h2
  exact lt_irrefl _ h2

theorem Base.step {D : ℕ} (hD : 4 ≤ D) {s s' : State n} {c : Core} {N : ℕ} (hB : Base D I s)
    (hG : Good D I s c N) (ht : s.time ≤ s'.time)
    (hrel : ∀ j, s.time < I.release j → s'.time ≤ I.release j) (h0 : ∀ j, 0 ≤ s'.remaining j)
    (hz : ∀ j, s.remaining j = 0 → s'.remaining j = 0 ∧ s'.completion j = s.completion j)
    (hd : ∀ j, s'.remaining j = 0 → s'.completion j ≤ s'.time)
    (hout : ∀ j, s.time < I.release j → s'.remaining j = s.remaining j)
    (hcnt : ∀ t, s.time ≤ t → t < s'.time → ∀ S : Schedule I,
      D * c.all.length ≤ D * unfinished I S.completion t + 4 * c.all.length) : Base D I s' := by
  classical
  refine ⟨h0, fun j hj => (hout j (ht.trans_lt hj)).trans (hB.out j (ht.trans_lt hj)), hd, ?_⟩
  intro t htt S
  have mono : ∀ a b : ℕ, a ≤ b → D * b ≤ D * unfinished I S.completion t + 4 * b →
      D * a ≤ D * unfinished I S.completion t + 4 * a := by
    intro a b hab h
    obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le hD
    have := Nat.mul_le_mul_left E hab
    simp only [Nat.add_mul] at h ⊢
    omega
  by_cases hts : t < s.time
  · refine mono _ _ (Finset.card_le_card ?_) (hB.ratio t hts S)
    intro j hj
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, ?_⟩
    by_cases h3 : s.remaining j = 0
    · obtain ⟨h4, h5⟩ := hz j h3
      rw [h5] at h2
      exact Or.inr (h2.resolve_left fun h6 => h6 h4)
    · exact Or.inl h3
  · have hts' := not_lt.1 hts
    refine mono _ _ ?_ (hcnt t hts' htt S)
    refine le_trans ?_ (List.toFinset_card_le c.all)
    refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
    intro j hj
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hj
    have h3 : I.release j ≤ s.time := by
      by_contra h3
      have := hrel j (not_le.1 h3)
      linarith
    have h4 : s.remaining j ≠ 0 := by
      intro h4
      obtain ⟨h5, h6⟩ := hz j h4
      have h7 := h2.resolve_left fun h8 => h8 h5
      rw [h6] at h7
      have := hB.done j h4
      linarith
    refine List.mem_toFinset.2 (hG.cok.cov j ((hG.kn j).2 ⟨j.isLt, h3⟩) ?_)
    rw [rN_val]
    exact lt_of_le_of_ne (hB.r0 j) h4.symm

open Classical in
/-- What is left to do, for the proof that the play ends. -/
def mu (I : Jobs n) (s : State n) : ℕ :=
  ⌈∑ j, s.remaining j⌉₊ + (Finset.univ.filter fun j => s.remaining j ≠ 0).card +
    (Finset.univ.filter fun j => s.time < I.release j).card

theorem mu_lt {s s' : State n} (ht : s.time ≤ s'.time) (h0 : ∀ j, 0 ≤ s'.remaining j)
    (hr : ∀ j, s'.remaining j ≤ s.remaining j)
    (h : (∑ j, s'.remaining j) + 1 = ∑ j, s.remaining j ∨
      (∃ j, s.remaining j ≠ 0 ∧ s'.remaining j = 0) ∨
      ∃ j, s.time < I.release j ∧ I.release j ≤ s'.time) : mu I s' < mu I s := by
  classical
  have e1 : ⌈∑ j, s'.remaining j⌉₊ ≤ ⌈∑ j, s.remaining j⌉₊ :=
    Nat.ceil_mono (Finset.sum_le_sum fun j _ => hr j)
  have s2 : (Finset.univ.filter fun j => s'.remaining j ≠ 0) ⊆
      Finset.univ.filter fun j => s.remaining j ≠ 0 := by
    intro j hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h1 => (Finset.mem_filter.1 hj).2 ?_⟩
    exact le_antisymm (h1 ▸ hr j) (h0 j)
  have s3 : (Finset.univ.filter fun j => s'.time < I.release j) ⊆
      Finset.univ.filter fun j => s.time < I.release j := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.trans_lt (Finset.mem_filter.1 hj).2⟩
  have e2 := Finset.card_le_card s2
  have e3 := Finset.card_le_card s3
  unfold mu
  rcases h with h | ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
  · have : ⌈∑ j, s.remaining j⌉₊ = ⌈∑ j, s'.remaining j⌉₊ + 1 := by
      rw [← h, Nat.ceil_add_one (Finset.sum_nonneg fun j _ => h0 j)]
    omega
  · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨s2, fun h3 => by
      have h4 : j ∈ Finset.univ.filter fun j => s.remaining j ≠ 0 :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
      rw [← h3] at h4
      exact (Finset.mem_filter.1 h4).2 h2⟩)
    omega
  · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨s3, fun h3 => by
      have h4 : j ∈ Finset.univ.filter fun j => s.time < I.release j :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
      rw [← h3] at h4
      exact absurd h2 (not_le.2 (Finset.mem_filter.1 h4).2)⟩)
    omega

theorem ask_step {D : ℕ} {s : State n} {i j : ℕ} {f : Ordering → Tree Core}
    (h : GInv D I s (.ask i j f)) :
    ∃ v, (act I s (mnext (.ask i j f))).log = v :: s.log ∧
      GInv D I (act I s (mnext (.ask i j f))) (mupd (D + 1) (.ask i j f) v) ∧
      mu I (act I s (mnext (.ask i j f))) = mu I s := by
  obtain ⟨hB, ⟨hi, hi'⟩, ⟨hj, hj'⟩, hW⟩ := h
  have e : act I s (mnext (.ask i j f)) = _ := compare_spec I s ⟨i, hi⟩ ⟨j, hj⟩ hi' hj'
  rw [e]
  refine ⟨_, rfl, ⟨⟨hB.r0, hB.out, hB.done, hB.ratio⟩, ?_⟩, rfl⟩
  rw [rN, dite_eq_left hi, rN, dite_eq_left hj] at hW
  refine hW.mono fun c k hc => ?_
  have hc : Good D I s c (s.comparisons + (k + 1)) := hc
  have e2 : s.comparisons + (k + 1) = s.comparisons + 1 + k := by omega
  rw [e2] at hc
  exact ⟨hc.cok, hc.busy, hc.kn⟩

theorem leaf_step {D : ℕ} (hD : 4 ≤ D) {s : State n} {c : Core} (h : GInv D I s (.leaf c)) :
    ∃ v, (act I s (mnext (.leaf c))).log = v :: s.log ∧
      GInv D I (act I s (mnext (.leaf c))) (mupd (D + 1) (.leaf c) v) ∧
      ((∀ j, s.remaining j = 0) ∨ mu I (act I s (mnext (.leaf c))) < mu I s) := by
  classical
  obtain ⟨hB, hG⟩ := h
  have hG : Good D I s c s.comparisons := hG
  have hunk : ∀ j : Fin n, (j : ℕ) ∉ c.kn → s.time < I.release j := fun j hj => by
    by_contra h1
    exact hj ((hG.kn j).2 ⟨j.isLt, not_lt.1 h1⟩)
  rcases hF : c.F with _ | ⟨g, l⟩
  · -- wait
    have hall := hG.busy hF
    have hn : mnext (.leaf c) = .wait := by simp only [mnext, hF]
    obtain ⟨t', k1, k2, k3, k4⟩ := wait_spec I s
    rw [hn]
    obtain ⟨s', hs'⟩ : ∃ s', s' = act I s .wait := ⟨_, rfl⟩
    rw [← hs']
    have hT : s'.time = t' := by rw [hs', k4]
    have hR : s'.remaining = s.remaining := by rw [hs', k4]
    have hC : s'.completion = s.completion := by rw [hs', k4]
    have hK : s'.comparisons = s.comparisons := by rw [hs', k4]
    have hL : s'.log = view I s'.time s'.remaining none :: s.log := by rw [hT, hR, hs', k4]
    refine ⟨_, hL, ⟨?_, ?_⟩, ?_⟩
    · refine hB.step hD hG (by rw [hT]; exact k1) (by rw [hT]; exact k2) (by rw [hR]; exact hB.r0)
        (fun j hj => by rw [hR, hC]; exact ⟨hj, rfl⟩)
        (fun j hj => by
          rw [hR] at hj; rw [hC, hT]; exact (hB.done j hj).trans k1)
        (fun j _ => by rw [hR]) ?_
      intro t _ _ S
      rw [hall]
      simp
    · rw [hK]
      refine settle_good hD ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, hG.cok.cost⟩ ?_ ?_ none
      · rw [hR]; exact hG.cok.sok
      · rw [hall]; simp
      · rw [hall]; simp
      · rw [(List.append_eq_nil_iff.1 hall).2]; simp
      · exact hG.cok.sub
      · rw [hR]; exact hG.cok.cov
      · exact fun O hO x hx _ _ => Bd.empty hall hx fun j _ => OsAt_nonneg O hO j
      · intro j hj
        obtain ⟨h1, h2⟩ := (hG.kn j).1 hj
        exact ⟨h1, h2.trans (by rw [hT]; exact k1)⟩
      · intro j hj
        rw [hT, hR]
        exact ⟨k2 j (hunk j hj), hB.out j (hunk j hj)⟩
    · rcases k3 with ⟨i, h1, h2⟩ | ⟨-, h1⟩
      · right
        refine mu_lt (by rw [hT]; exact k1) (by rw [hR]; exact hB.r0) (fun j => by rw [hR]) ?_
        exact Or.inr (Or.inr ⟨i, h1, by rw [hT, h2]⟩)
      · left
        intro j
        by_contra h2
        have h3 := hG.cok.cov j ((hG.kn j).2 ⟨j.isLt, h1 j⟩)
          (by rw [rN_val]; exact lt_of_le_of_ne (hB.r0 j) (Ne.symm h2))
        rw [hall] at h3
        simp at h3
  · -- run
    have hgF : g ∈ c.F := by rw [hF]; exact List.mem_cons_self
    obtain ⟨hgn, hga⟩ := hG.cok.act g (List.mem_append_left _ hgF)
    obtain ⟨γ, rfl⟩ : ∃ γ : Fin n, (γ : ℕ) = g := ⟨⟨g, hgn⟩, rfl⟩
    have hga : isActive I s γ := hga
    have hn : mnext (.leaf c) = .run γ 1 := by simp only [mnext, hF]
    obtain ⟨τ, k1, k2, -, k4, k5, k6⟩ := run_spec I s hga one_pos
    rw [hn]
    obtain ⟨s', hs'⟩ : ∃ s', s' = act I s (.run γ 1) := ⟨_, rfl⟩
    rw [← hs']
    have hT : s'.time = s.time + τ := by rw [hs', k6]
    have hR : s'.remaining = Function.update s.remaining γ (s.remaining γ - τ) := by rw [hs', k6]
    have hC : s'.completion = if s.remaining γ - τ = 0 then
        Function.update s.completion γ (s.time + τ) else s.completion := by rw [hs', k6]
    have hK : s'.comparisons = s.comparisons := by rw [hs', k6]
    have hL : s'.log = view I s'.time s'.remaining none :: s.log := by rw [hT, hR, hs', k6]
    have hRg : s'.remaining γ = s.remaining γ - τ := by rw [hR, Function.update_self]
    have hRo : ∀ j, j ≠ γ → s'.remaining j = s.remaining j := fun j hj => by
      rw [hR, Function.update_of_ne hj]
    have hCo : ∀ j, j ≠ γ → s'.completion j = s.completion j := fun j hj => by
      rw [hC]; split_ifs
      · rw [Function.update_of_ne hj]
      · rfl
    have h0 : ∀ j, 0 ≤ s'.remaining j := by
      intro j
      by_cases hj : j = γ
      · subst hj; rw [hRg]; linarith
      · rw [hRo j hj]; exact hB.r0 j
    have hle : ∀ j, s'.remaining j ≤ s.remaining j := by
      intro j
      by_cases hj : j = γ
      · subst hj; rw [hRg]; linarith
      · rw [hRo j hj]
    have hout : ∀ j, s.time < I.release j → j ≠ γ := by
      rintro j hj rfl
      exact absurd hga.1 (not_le.2 hj)
    have hrN : rN s'.remaining = Function.update (rN s.remaining) (γ : ℕ) (rN s.remaining γ - τ) := by
      rw [hR, rN_update, rN_val]
    refine ⟨_, hL, ⟨?_, ?_⟩, Or.inr ?_⟩
    · refine hB.step hD hG (by rw [hT]; linarith) (by rw [hT]; exact k4) h0 ?_ ?_
        (fun j hj => hRo j (hout j hj)) ?_
      · intro j hj
        have hjg : j ≠ γ := by rintro rfl; exact hga.2.ne' hj
        exact ⟨(hRo j hjg).trans hj, hCo j hjg⟩
      · intro j hj
        by_cases hjg : j = γ
        · subst hjg
          rw [hRg] at hj
          rw [hC, ite_eq_left hj, Function.update_self, hT]
        · rw [hRo j hjg] at hj
          rw [hCo j hjg, hT]
          have := hB.done j hj
          linarith
      · intro t h1 h2 S
        rw [hT] at h2
        have h3 := hG.count hD hgF (τ := t - s.time) (by linarith) (by rw [rN_val]; linarith) S
        rwa [add_sub_cancel] at h3
    · rw [hK]
      have hw : ∀ w ∈ c.W ++ jobs c.st, rN s'.remaining w = rN s.remaining w := fun w hw => by
        rw [hrN, Function.update_of_ne (hG.cok.sok.ne_front hgF w hw)]
      refine settle_good hD ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨rN s.remaining γ, ?_⟩, hG.cok.cost⟩ ?_ ?_ none
      · rw [hrN]; exact hG.cok.sok.run hgF k1.le
      · intro j hj
        obtain ⟨h1, -⟩ := hG.cok.act j hj
        rw [rN, dite_eq_left h1]; exact h0 _
      · intro j hj hj0
        obtain ⟨h1, h2⟩ := hG.cok.act j hj
        rw [rN, dite_eq_left h1] at hj0
        exact ⟨h1, by rw [hT]; exact h2.1.trans (by linarith), lt_of_le_of_ne (h0 _) (Ne.symm hj0)⟩
      · intro w hw'
        rw [hw w hw']
        exact (PA_pos w (hG.cok.act w (List.mem_append_right _ hw'))).ne'
      · exact hG.cok.sub
      · intro j hj hj0
        obtain ⟨h1, -⟩ := (hG.kn j).1 hj
        refine hG.cok.cov j hj ?_
        rw [rN, dite_eq_left h1] at hj0 ⊢
        exact hj0.trans_le (hle _)
      · rintro O ⟨S, rfl⟩ x hx h1 h2
        rw [hrN] at h1 ⊢
        rw [hT]
        exact hG.bd_run hgF k1.le S hx (hG.cond hgF h1 h2)
      · intro j hj
        obtain ⟨h1, h2⟩ := (hG.kn j).1 hj
        exact ⟨h1, h2.trans (by rw [hT]; linarith)⟩
      · intro j hj
        have h1 := hunk j hj
        rw [hT, hRo j (hout j h1)]
        exact ⟨k4 j h1, hB.out j h1⟩
    · refine mu_lt (by rw [hT]; linarith) h0 hle ?_
      rcases k5 with h1 | h1 | ⟨i, h1, h2⟩
      · left
        have h2 : ∀ j, s'.remaining j = s.remaining j - if j = γ then 1 else 0 := by
          intro j
          by_cases hj : j = γ
          · subst hj; rw [hRg, h1]; simp
          · rw [hRo j hj]; simp [hj]
        simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      · exact Or.inr (Or.inl ⟨γ, hga.2.ne', by rw [hRg, h1, sub_self]⟩)
      · exact Or.inr (Or.inr ⟨i, h1, by rw [hT]; exact h2⟩)

/-! ## The theorem -/

theorem mem_cons (d : ℕ) (v : View) (log : List View) : mem d (v :: log) = mupd d (mem d log) v := rfl

theorem play_succ (d : ℕ) (I : Jobs n) (k : ℕ) : play (sched d) I (k + 1) =
    act I (play (sched d) I k) (mnext (mem d (play (sched d) I k).log)) := rfl

theorem ginv_initial {D : ℕ} (hD : 4 ≤ D) (I : Jobs n) :
    GInv D I (initial I) (mem (D + 1) (initial I).log) := by
  classical
  refine ⟨⟨fun j => (I.size_pos j).le, fun _ _ => rfl, fun j hj => absurd hj (I.size_pos j).ne', ?_⟩,
    ?_⟩
  · intro t ht S
    have h : cntA I (initial I) t = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
      intro j _ h
      have h1 := I.release_nonneg j
      have h2 := h.1
      have h3 : t < 0 := ht
      linarith
    rw [h]
    simp
  · refine settle_good hD (s := initial I) (c := ⟨[], 1, 0, [], none, [], ∅⟩) (N := 0)
      ⟨SOK.empty _, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_⟩, ?_⟩ ?_ ?_ none
    · simp [Core.all, jobs]
    · simp [Core.all, jobs]
    · simp [jobs]
    · simp [Core.all, jobs]
    · simp
    · exact fun O hO x hx _ _ => Bd.empty rfl hx fun j _ => OsAt_nonneg O hO j
    · simp [jobs]
    · simp
    · exact fun j _ => ⟨I.release_nonneg j, rfl⟩

theorem play_ginv {D : ℕ} (hD : 4 ≤ D) (I : Jobs n) (k : ℕ) :
    GInv D I (play (sched (D + 1)) I k) (mem (D + 1) (play (sched (D + 1)) I k).log) := by
  induction k with
  | zero => exact ginv_initial hD I
  | succ k ih =>
    rw [play_succ]
    rcases hm : mem (D + 1) (play (sched (D + 1)) I k).log with c | ⟨i, j, f⟩
    · rw [hm] at ih
      obtain ⟨v, h1, h2, -⟩ := leaf_step hD ih
      rw [h1, mem_cons, hm]; exact h2
    · rw [hm] at ih
      obtain ⟨v, h1, h2, -⟩ := ask_step ih
      rw [h1, mem_cons, hm]; exact h2

theorem play_ends {D : ℕ} (hD : 4 ≤ D) (I : Jobs n) : ∀ (N : ℕ) (m : Tree Core) (k : ℕ),
    mem (D + 1) (play (sched (D + 1)) I k).log = m → mu I (play (sched (D + 1)) I k) = N →
    ∃ k', ∀ j, (play (sched (D + 1)) I k').remaining j = 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro m
    induction m with
    | leaf c =>
      intro k hm hN
      have hG := play_ginv hD I k
      rw [hm] at hG
      obtain ⟨v, -, -, h | h⟩ := leaf_step hD hG
      · exact ⟨k, h⟩
      · rw [← hm, ← play_succ, hN] at h
        exact ihN _ h _ (k + 1) rfl rfl
    | ask i j f ih =>
      intro k hm hN
      have hG := play_ginv hD I k
      rw [hm] at hG
      obtain ⟨v, h1, -, h3⟩ := ask_step hG
      rw [← hm, ← play_succ] at h1 h3
      exact ih _ (k + 1) (by rw [h1, mem_cons, hm]; rfl) (h3.trans hN)

theorem Tree.WP.exists {α : Type} {t : Tree α} {Q : α → ℕ → Prop} (h : t.WP r P Q) :
    ∃ a k, Q a k := by
  induction t generalizing Q with
  | leaf a => exact ⟨a, 0, h⟩
  | ask i j next ih =>
    obtain ⟨a, k, h'⟩ := ih _ h.2.2
    exact ⟨a, k + 1, h'⟩

theorem comparisons_le {D : ℕ} (hD : 4 ≤ D) (I : Jobs n) (k : ℕ) :
    (play (sched (D + 1)) I k).comparisons ≤ (88 + 2 * Kc D) * n := by
  obtain ⟨c, k', h⟩ := (play_ginv hD I k).2.exists
  have h1 := h.cok.cost
  have h2 : c.kn.card ≤ n := by
    have : c.kn ⊆ Finset.range n := fun j hj => Finset.mem_range.2 ((h.kn j).1 hj).1
    simpa using Finset.card_le_card this
  have h3 := Nat.mul_le_mul_left (88 + 2 * Kc D) h2
  omega

theorem flow_le (C C' : Fin n → ℝ) {κ : ℝ} (h : ∀ j, I.release j ≤ C j)
    (h' : ∀ j, I.release j ≤ C' j)
    (hu : ∀ t, (unfinished I C t : ℝ) ≤ κ * unfinished I C' t) :
    totalFlow I C ≤ κ * totalFlow I C' := by
  classical
  have e : ∀ C : Fin n → ℝ, ∀ t, (unfinished I C t : ℝ) =
      ∑ j, (Set.Ico (I.release j) (C j)).indicator (fun _ => (1 : ℝ)) t := by
    intro C t
    simp only [unfinished, Finset.card_filter, Nat.cast_sum, Set.indicator_apply, Set.mem_Ico]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have i1 : ∀ (C : Fin n → ℝ) (j : Fin n), MeasureTheory.Integrable
      ((Set.Ico (I.release j) (C j)).indicator fun _ => (1 : ℝ)) := by
    intro C j
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ico]
    exact MeasureTheory.integrableOn_const (by simp)
  have i2 : ∀ C : Fin n → ℝ, MeasureTheory.Integrable fun t => (unfinished I C t : ℝ) := by
    intro C
    simp only [e C]
    exact MeasureTheory.integrable_finsetSum _ fun j _ => i1 C j
  have i3 : ∀ C : Fin n → ℝ, (∀ j, I.release j ≤ C j) →
      ∫ t, (unfinished I C t : ℝ) = totalFlow I C := by
    intro C hC
    simp only [e C]
    rw [MeasureTheory.integral_finsetSum _ fun j _ => i1 C j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator measurableSet_Ico]
    simp [hC j]
  rw [← i3 C h, ← i3 C' h', ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono (i2 C) ((i2 C').const_mul κ) hu

theorem const_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ((88 + 2 * Kc (4 + ⌈4 / ε⌉₊) : ℕ) : ℝ) ≤ 20000 / ε ^ 2 := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 / ε by positivity)
  have hu : 1 ≤ 1 / ε := by rw [le_div_iff₀ h0]; linarith
  have e1 : 4 / ε = 4 * (1 / ε) := by ring
  have e2 : 20000 / ε ^ 2 = 20000 * (1 / ε) ^ 2 := by ring
  rw [e1] at hc
  rw [e2]
  unfold Kc Bc
  push_cast
  rw [e1]
  generalize (1 / ε) = u at *
  have hm0 : (0 : ℝ) ≤ (⌈4 * u⌉₊ : ℕ) := Nat.cast_nonneg _
  generalize ((⌈4 * u⌉₊ : ℕ) : ℝ) = m at *
  have hm : m ≤ 5 * u := by linarith
  have h2 : 2 * (4 + m + 1) * (43 * (4 + m + 2) + 5) ≤ 2 * (10 * u) * (478 * u) := by
    apply mul_le_mul <;> nlinarith
  nlinarith

/-- For every `ε` there is an online scheduler that is told nothing in advance, not even the number of
jobs, asks for at most `C / ε ^ 2 * n` comparisons in total for `n` jobs, finishes all jobs, and at every time has at most
`1 + ε` times as many unfinished jobs as any schedule made with full knowledge. So its total flow time
is at most `1 + ε` times that of every schedule. The constant `C` is universal. -/
theorem near_optimal :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ A : Scheduler, ∀ (n : ℕ) (I : Jobs n),
      (∀ k, ((play A I k).comparisons : ℝ) ≤ C / ε ^ 2 * n) ∧
      ∃ k, (∀ j, (play A I k).remaining j = 0) ∧
        ∀ S : Schedule I,
          (∀ t, (unfinished I (play A I k).completion t : ℝ) ≤
            (1 + ε) * unfinished I S.completion t) ∧
          totalFlow I (play A I k).completion ≤ (1 + ε) * totalFlow I S.completion := by
  classical
  refine ⟨20000, fun ε h0 h1 => ⟨sched (4 + ⌈4 / ε⌉₊ + 1), fun n I => ?_⟩⟩
  have hD : 4 ≤ 4 + ⌈4 / ε⌉₊ := Nat.le_add_right _ _
  constructor
  · intro k
    have h2 : ((play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k).comparisons : ℝ) ≤
        ((88 + 2 * Kc (4 + ⌈4 / ε⌉₊) : ℕ) : ℝ) * n := by
      exact_mod_cast comparisons_le hD I k
    exact h2.trans (mul_le_mul_of_nonneg_right (const_le h0 h1) (Nat.cast_nonneg n))
  obtain ⟨k, hk⟩ := play_ends hD I _ _ 0 rfl rfl
  refine ⟨k, hk, fun S => ?_⟩
  have hB := (play_ginv hD I k).1
  have hu : ∀ t, (unfinished I (play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k).completion t : ℝ) ≤
      (1 + ε) * unfinished I S.completion t := by
    intro t
    by_cases ht : t < (play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k).time
    · have h2 := hB.ratio t ht S
      have h3 : cntA I (play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k) t =
          unfinished I (play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k).completion t := by
        unfold cntA unfinished
        congr 1
        ext j
        simp [hk j]
      rw [h3] at h2
      generalize unfinished I (play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k).completion t = a at *
      generalize unfinished I S.completion t = b at *
      have h4 : 4 / ε ≤ ⌈4 / ε⌉₊ := Nat.le_ceil _
      have h5 : ((4 + ⌈4 / ε⌉₊ : ℕ) : ℝ) * a ≤ ((4 + ⌈4 / ε⌉₊ : ℕ) : ℝ) * b + 4 * a := by
        exact_mod_cast h2
      push_cast at h5
      generalize ((⌈4 / ε⌉₊ : ℕ) : ℝ) = m at *
      rw [div_le_iff₀ h0] at h4
      have hm : 0 < m := by
        by_contra hm
        nlinarith [not_lt.1 hm]
      have h6 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have h7 : m * a ≤ m * ((1 + ε) * b) := by nlinarith
      exact le_of_mul_le_mul_left h7 hm
    · have h3 : unfinished I (play (sched (4 + ⌈4 / ε⌉₊ + 1)) I k).completion t = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
        intro j _ h
        have := hB.done j (hk j)
        linarith [h.2, not_lt.1 ht]
      rw [h3, Nat.cast_zero]
      positivity
  refine ⟨hu, flow_le _ _ ?_ (fun j => (release_lt_completion S j).le) hu⟩
  intro j
  obtain ⟨S', hS'⟩ := play_is_schedule (sched (4 + ⌈4 / ε⌉₊ + 1)) I k hk
  rw [← hS']
  exact (release_lt_completion S' j).le


end NearOptimalComparisons
