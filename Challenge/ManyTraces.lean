module
public import Mathlib
@[expose] public section
noncomputable section

namespace ManyTraces

open scoped ComplexOrder

/-- A preparation is a positive semidefinite density matrix of trace one. -/
def IsPreparation {I : Type} [Fintype I] (ρ : Matrix I I ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A sharp question consists of orthogonal self-adjoint projections summing to one. -/
def IsQuestion {I : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (P : Fin a → Matrix I I ℂ) : Prop :=
  (∀ b, (P b).conjTranspose = P b ∧ P b * P b = P b) ∧
  (∀ b c, b ≠ c → P b * P c = 0) ∧ (∑ b, P b) = 1

/-- The Born probability of an effect on a preparation. -/
def born {I : Type} [Fintype I] (ρ E : Matrix I I ℂ) : ℝ :=
  (Matrix.trace (ρ * E)).re

/-- The probability of a set of answers to a question. -/
def eventProb {I : Type} [Fintype I] {a : ℕ} (ρ : Matrix I I ℂ)
    (P : Fin a → Matrix I I ℂ) (s : Finset (Fin a)) : ℝ :=
  ∑ b ∈ s, born ρ (P b)

/-- Apply a matrix on part i and the identity on every other part, in the product basis. -/
def onPart {B : Type} [DecidableEq B] {r : ℕ} (i : Fin r) (T : Matrix B B ℂ) :
    Matrix (Fin r → B) (Fin r → B) ℂ :=
  Matrix.of fun x y => ∏ j : Fin r,
    if j = i then T (x j) (y j) else if x j = y j then 1 else 0

/-- The event probability obtained by encoding and measuring just one part. -/
def readProb {I B : Type} [Fintype I] [Fintype B] [DecidableEq B] {r a : ℕ}
    (V : Matrix (Fin r → B) I ℂ) (ρ : Matrix I I ℂ) (i : Fin r)
    (T : Fin a → Matrix B B ℂ) (s : Finset (Fin a)) : ℝ :=
  eventProb (V * ρ * V.conjTranspose) (fun b => onPart i (T b)) s

/-- An advance record is a single POVM M, followed by a stochastic answer rule d
which may depend on both the written outcome and the subsequently revealed question. -/
def IsRecord {I Q Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] {a : ℕ}
    (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ) : Prop :=
  (∀ y, (M y).PosSemidef) ∧ (∑ y, M y) = 1 ∧
  (∀ y q b, 0 ≤ d y q b ∧ d y q b ≤ 1) ∧ (∀ y q, (∑ b, d y q b) = 1)

/-- The probability that the record and its answer rule report an answer in s. -/
def recordProb {I Q Y : Type} [Fintype I] [Fintype Y] {a : ℕ}
    (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ)
    (ρ : Matrix I I ℂ) (q : Q) (s : Finset (Fin a)) : ℝ :=
  ∑ b ∈ s, ∑ y, born ρ (M y) * d y q b

/-- The real sign character of the two-element field, regarded as a complex number. -/
def bitSign (u : ZMod 2) : ℂ := if u = 0 then 1 else -1

/-- Binary matrix multiplication. Each marker row selects a sum of parameter rows. -/
def mixRows {J A L : Type} [Fintype A] (c : J → A → ZMod 2)
    (p : A → L → ZMod 2) : J → L → ZMod 2 :=
  fun j l => ∑ k, c j k * p k l

/-- The finite second moment used in the separation. An odd column gives a full
factor equal to the size of one data word, even for two different vectors. -/
theorem shift_phase_moment {J A L : Type} [Fintype J] [Fintype A] [Fintype L]
    [DecidableEq J] [DecidableEq A] [DecidableEq L]
    (c : J → A → ZMod 2) (hc : ∃ k : A, (∑ j, c j k) = 1)
    (f g : (J → L → ZMod 2) → ℂ) :
    (Fintype.card (L → ZMod 2) : ℝ) *
      (∑ p : A → L → ZMod 2, ∑ v : A → L → ZMod 2,
        ‖∑ x : J → L → ZMod 2, star (f x) * g (x + mixRows c p) *
          bitSign (∑ j, ∑ l, x j l * mixRows c v j l)‖ ^ 2) ≤
    (Fintype.card (A → L → ZMod 2) : ℝ) ^ 2 *
      (∑ x, ‖f x‖ ^ 2) * (∑ x, ‖g x‖ ^ 2) := by
  sorry

/-- Arbitrarily accurate separate sharp readouts coexist with an advance-record
error arbitrarily close to the guessing bound. The fixed experiment also bounds
average success, and the worst-case witness can be a pure preparation. -/
theorem many_traces (r a : ℕ) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ (I B Q : Type) (fI : Fintype I) (fB : Fintype B) (fQ : Fintype Q)
      (dI : DecidableEq I) (dB : DecidableEq B),
      letI := fI
      letI := fB
      letI := fQ
      letI := dI
      letI := dB
      Nonempty I ∧ Nonempty B ∧ Nonempty Q ∧
      ∃ (V : Matrix (Fin r → B) I ℂ)
        (P : Q → Fin a → Matrix I I ℂ)
        (T : Q → Fin a → Matrix B B ℂ)
        (σ : Q → Fin a → Matrix I I ℂ),
        V.conjTranspose * V = 1 ∧
        (∀ (π : Equiv.Perm (Fin r)) (x : Fin r → B) (u : I),
          V (fun i => x (π i)) u = V x u) ∧
        (∀ q, IsQuestion (P q) ∧ IsQuestion (T q)) ∧
        (∀ q b, IsPreparation (σ q b) ∧ born (σ q b) (P q b) = 1) ∧
        (∀ (q : Q) (i : Fin r) (ρ : Matrix I I ℂ), IsPreparation ρ →
          ∀ s : Finset (Fin a),
            |readProb V ρ i (T q) s - eventProb ρ (P q) s| < ε) ∧
        (∀ (Y : Type) [Fintype Y] (M : Y → Matrix I I ℂ)
          (d : Y → Q → Fin a → ℝ), IsRecord M d →
          (∑ q, ∑ b, recordProb M d (σ q b) q {b}) <
            (Fintype.card Q : ℝ) * (a : ℝ) * (1 / (a : ℝ) + γ) ∧
          ∃ (q : Q) (b : Fin a) (ρ : Matrix I I ℂ),
            IsPreparation ρ ∧ ρ * ρ = ρ ∧ born ρ (P q b) = 1 ∧
            1 - 1 / (a : ℝ) - γ <
              |recordProb M d ρ q {b} - eventProb ρ (P q) {b}|) := by
  sorry

/-- Uniform guessing from a one-outcome record attains the matching universal
upper bound on the error of every event, on every preparation. -/
theorem guessing {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (ha : 2 ≤ a) (P : Q → Fin a → Matrix I I ℂ) (hP : ∀ q, IsQuestion (P q)) :
    ∃ (M : Unit → Matrix I I ℂ) (d : Unit → Q → Fin a → ℝ),
      IsRecord M d ∧ (∀ y q b, d y q b = 1 / (a : ℝ)) ∧
      ∀ (q : Q) (ρ : Matrix I I ℂ), IsPreparation ρ → ∀ s : Finset (Fin a),
        |recordProb M d ρ q s - eventProb ρ (P q) s| ≤ 1 - 1 / (a : ℝ) := by
  sorry

end ManyTraces
