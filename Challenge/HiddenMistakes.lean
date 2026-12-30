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

theorem hidden_iff [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (K : A → Kernel S R) (p q : Prior S) :
    (∀ (m : ℕ) (E : Kernel S (Fin m)), law u r b K p p E = law u r b K p q E) ↔
      constantOnGroups u r K p q := by
  sorry

theorem three_suffice [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (K : A → Kernel S R) (p q : Prior S)
    (h : ¬ constantOnGroups u r K p q) :
    ∃ (x y : S → ℝ) (E : Kernel S (Fin 3)), Positive x ∧ Positive y ∧
      (∀ i, x i + y i < p.mass i) ∧ E.prob = threeMessages p x y ∧
      law u r b K p p E ≠ law u r b K p q E := by
  sorry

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

theorem uniform_detection [Nonempty A] (u : A → S → ℝ) (T : Kernel S Y)
    (c : ℝ) (hc : 0 < c) (hv : c < value u T) (he : c ∉ exceptions u T)
    (r : Plan A Y ↪ ℕ) (b : S → ℝ) (hb : Separates (net u T c) b) (p : Prior S) :
    let H := (switches u T c r).card
    let n := Fintype.card S
    ∃ gap : ℝ, 0 < gap ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (m : ℕ) (E : Kernel S (Fin m)), m ≤ 2 * H * (H * (n - 2) + 1) + 1 ∧
        ∀ q : Prior S, ε ≤ tv p q →
          gap ≤ |rate u T c r b p p E - rate u T c r b p q E| := by
  sorry

/-- Hold the action priority fixed, including the order it induces on exact ties. -/
theorem rescale_payoffs [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ) (b : S → ℝ)
    (hb : Separates u b) (p q : Prior S) :
    ∃ (v : A → S → ℝ) (d : S → ℝ), Separates v d ∧
      (∀ a i, v a i = q.mass i / p.mass i * u a i) ∧
      (∀ a, score d (v a) = score b (u a)) ∧
      ∀ (m : ℕ) (E : Kernel S (Fin m)) (t : Fin m),
        pick v r d (weights p E t) = pick u r b (weights q E t) := by
  sorry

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

theorem power_obstruction [Nonempty S] [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ)
    (w : S → ℝ) (hw : Positive w) (β : ℝ) (hβ : 0 < β) (hne : β ≠ 1)
    (h : ∃ a d, neighbors u r a d ∧ 3 ≤ (differences u a d).card) :
    ¬ ∃ v, explains u r w β v := by
  sorry

theorem power_representation [Nonempty S] [Nonempty A] (u : A → S → ℝ) (r : A ↪ ℕ)
    (w : S → ℝ) (hw : Positive w) (β : ℝ) (hβ : 0 < β) (hne : β ≠ 1)
    (h : ∀ a d, neighbors u r a d → (differences u a d).card = 2)
    (hj : ordinaryJunctions u r) :
    ∃ v, explains u r w β v := by
  sorry

end HiddenMistakes
