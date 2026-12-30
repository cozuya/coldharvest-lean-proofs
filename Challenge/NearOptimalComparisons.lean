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

/-- The simulation does not cheat: when a scheduler has finished all jobs, its completion times are
those of a schedule in the sense above. -/
theorem play_is_schedule (A : Scheduler) (I : Jobs n) (k : ℕ)
    (hk : ∀ j, (play A I k).remaining j = 0) :
    ∃ S : Schedule I, S.completion = (play A I k).completion := by
  sorry

open Classical in
/-- The number of jobs that are released but not finished at time `t`, if job `j` is finished at time
`completion j`. -/
def unfinished (I : Jobs n) (completion : Fin n → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun j => I.release j ≤ t ∧ t < completion j).card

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
  sorry

end NearOptimalComparisons
