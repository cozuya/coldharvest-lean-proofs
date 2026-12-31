module
public import Mathlib
@[expose] public section
noncomputable section

namespace FamilyLines

open scoped Classical

/-- A population history. Time runs into the past. The local size is the reciprocal
of `c`, and `m i j` is the movement rate from i to j. Diagonal movement rates are zero. -/
structure History (d : ℕ) where
  c : Fin d → ℝ → ℝ
  m : Fin d → Fin d → ℝ → ℝ
  c_pos : ∀ i (t : ℝ), 0 ≤ t → 0 < c i t
  c_cont : ∀ i, ContinuousOn (c i) (Set.Ici 0)
  c_smooth : ∀ i, ContDiffOn ℝ 1 (c i) (Set.Ioi 0)
  m_cont : ∀ i j, ContinuousOn (m i j) (Set.Ici 0)
  m_nonneg : ∀ i j (t : ℝ), 0 ≤ t → 0 ≤ m i j t
  m_self : ∀ i (t : ℝ), 0 ≤ t → m i i t = 0

/-- Every other community has a strictly positive direct movement rate from community zero. -/
def Direct {d : ℕ} [NeZero d] (H : History d) : Prop :=
  ∀ j : Fin d, j ≠ 0 → ∀ t : ℝ, 0 ≤ t → 0 < H.m 0 j t

/-- The sum of local effective sizes over a specified set of communities. -/
def sizeSum {d : ℕ} (H : History d) (t : ℝ) (J : Finset (Fin d)) : ℝ :=
  ∑ i ∈ J, (H.c i t)⁻¹

/-- A. Histories with direct access exist for every positive number of communities. -/
theorem histories_exist (d : ℕ) [NeZero d] : ∃ H : History d, Direct H := by
  sorry

/-- The locations of the original n labelled lines. A deactivated slot keeps its last location. -/
abbrev Config (n d : ℕ) := Fin n → Fin d

/-- Unnormalized weights of the finitely many location configurations. -/
abbrev Row (n d : ℕ) := Config n d → ℝ

/-- The merger rate for one specified pair at locations i and j. -/
def pairRate {d : ℕ} (H : History d) (t : ℝ) (i j : Fin d) : ℝ :=
  if i = j then H.c i t else 0

/-- Total loss rate from all unordered pairs of active lines, each counted once. -/
def killing {n d : ℕ} (H : History d) (S : Finset (Fin n)) (t : ℝ)
    (x : Config n d) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, if a < b then pairRate H t (x a) (x b) else 0

/-- Forward equation between mergers. For each active label a and community i,
the first term is inflow from i, the second is outflow to i. Any merger removes mass. -/
def rowRhs {n d : ℕ} (H : History d) (S : Finset (Fin n)) (t : ℝ)
    (p : Row n d) : Row n d :=
  fun x =>
    (∑ a ∈ S, ∑ i : Fin d,
      (H.m i (x a) t * p (Function.update x a i) - H.m (x a) i t * p x)) -
      killing H S t x * p x

/-- A no-merger trajectory starting with p at s. The constant extension before s
fixes the otherwise unused values of the function on the real line. -/
def Solves {n d : ℕ} (H : History d) (S : Finset (Fin n)) (s : ℝ)
    (p : Row n d) (u : ℝ → Row n d) : Prop :=
  (∀ t : ℝ, t ≤ s → u t = p) ∧ Continuous u ∧
    ∀ t : ℝ, s < t → HasDerivAt u (rowRhs H S t (u t)) t

/-- Select a solution of the forward equation. Only nonnegative start times are used.
The next theorem proves existence, uniqueness and preservation of nonnegativity. -/
def evolve {n d : ℕ} (H : History d) (S : Finset (Fin n)) (s : ℝ)
    (p : Row n d) : ℝ → Row n d :=
  Classical.epsilon (Solves H S s p)

/-- B. For every initial row and every active set the selected solution exists and is
unique, and nonnegative initial weights stay nonnegative. -/
theorem evolution_well_posed {n d : ℕ} [NeZero d] (H : History d)
    (S : Finset (Fin n)) (s : ℝ) (hs : 0 ≤ s) (p : Row n d) :
    Solves H S s p (evolve H S s p) ∧
      (∀ u, Solves H S s p u → u = evolve H S s p) ∧
      ((∀ x, 0 ≤ p x) → ∀ t : ℝ, s ≤ t → ∀ x, 0 ≤ evolve H S s p t x) := by
  sorry

/-- A specified merger with its time, the label retained for the parent, and the label removed. -/
structure Merger (n : ℕ) where
  time : ℝ
  kept : Fin n
  removed : Fin n

/-- The active labels after a list of mergers, stored with the most recent merger first. -/
def activeLines {n : ℕ} : List (Merger n) → Finset (Fin n)
  | [] => Finset.univ
  | e :: es => (activeLines es).erase e.removed

/-- Time of the most recent merger, or zero for the empty list. -/
def latestTime {n : ℕ} : List (Merger n) → ℝ
  | [] => 0
  | e :: _ => e.time

/-- Legal partial labelled trees have strictly increasing positive merger times in
chronological order, and merge two distinct active lines at each step. -/
def Legal {n : ℕ} : List (Merger n) → Prop
  | [] => True
  | e :: es => Legal es ∧ latestTime es < e.time ∧
      e.kept ∈ activeLines es ∧ e.removed ∈ activeLines es ∧ e.kept ≠ e.removed

/-- Weights after the given mergers and no further merger to the argument time.
Initially all lines are at zero. A merger multiplies by its pair rate and freezes
the removed slot, which is excluded from all subsequent moves and losses. -/
def weights {n d : ℕ} [NeZero d] (H : History d) : List (Merger n) → ℝ → Row n d
  | [] =>
      evolve (n := n) H Finset.univ 0
        (fun x => if x = (fun _ : Fin n => (0 : Fin d)) then 1 else 0)
  | e :: es =>
      evolve H ((activeLines es).erase e.removed) e.time
        (fun x => pairRate H e.time (x e.kept) (x e.removed) * weights H es e.time x)

/-- Density of the specified partial labelled tree, including survival to the cutoff.
All locations, including the frozen ones, are summed out. -/
def treeDensity {n d : ℕ} [NeZero d] (H : History d) (es : List (Merger n))
    (t : ℝ) : ℝ :=
  ∑ x : Config n d, weights H es t x

/-- Equality of the observed n-line tree laws in continuous-density form. Only legal
trees with strictly separated event times and a later cutoff are compared. -/
def SameTreeLaw {d e : ℕ} [NeZero d] [NeZero e] (n : ℕ)
    (A : History d) (B : History e) : Prop :=
  ∀ es : List (Merger n), Legal es → ∀ t : ℝ, latestTime es < t →
    treeDensity A es t = treeDensity B es t

/-- The communities with positive one-line probability at t, starting from zero.
There is no killing in this one-line equation. -/
def reached {d : ℕ} [NeZero d] (H : History d) (t : ℝ) : Finset (Fin d) :=
  Finset.univ.filter (fun i =>
    0 < weights H ([] : List (Merger 1)) t (fun _ => i))

/-- C. With d known and direct access from the sampling community, the labelled
tree law of 4d-2 contemporaneous lines determines the total size at every time. -/
theorem total_identified {d : ℕ} [NeZero d] (A B : History d)
    (hA : Direct A) (hB : Direct B) (hlaw : SameTreeLaw (4 * d - 2) A B) :
    ∀ t : ℝ, 0 ≤ t → sizeSum A t Finset.univ = sizeSum B t Finset.univ := by
  sorry

/-- D. With at most D communities and no direct access assumption, the same
sample bound identifies the number and combined size of the reached communities
at each positive time, even if the two community counts differ. -/
theorem reached_identified {D d e : ℕ} [NeZero d] [NeZero e]
    (A : History d) (B : History e) (hd : d ≤ D) (he : e ≤ D)
    (hlaw : SameTreeLaw (4 * D - 2) A B) :
    ∀ t : ℝ, 0 < t → (reached A t).card = (reached B t).card ∧
      sizeSum A t (reached A t) = sizeSum B t (reached B t) := by
  sorry

end FamilyLines
