module
public import Mathlib
@[expose] public section
noncomputable section

namespace ReuseScores

open MeasureTheory Set

/-! ### The interval -/

/-- The observations with index in `s`, without their order. -/
def sample {X : Type*} {n : ℕ} (x : Fin n → X) (s : Finset (Fin n)) : Multiset X := s.val.map x

/-- No single deletion changes what the learner `A` chooses: all leave-one-out fits agree with the
fit on all observations. -/
def Unmoved {X ι : Type*} (A : Multiset X → ι) {n : ℕ} (x : Fin n → X) : Prop :=
  ∀ i, A (sample x (Finset.univ.erase i)) = A (sample x Finset.univ)

/-- A technical condition on a learner that chooses from finitely many rules. -/
def MeasurableLearner {X ι : Type*} [MeasurableSpace X] (A : Multiset X → ι) : Prop :=
  ∀ (n : ℕ) (s : Finset (Fin n)) (i : ι), MeasurableSet {x : Fin n → X | A (sample x s) = i}

/-- One reference observation: the scores of the judges in `J`, and the trusted score. -/
abbrev Pair (J : Type*) := (J → ℝ) × ℝ

/-- The bounded experiment: all scores lie in `[0,1]`. -/
def Bounded {J : Type*} [Fintype J] (P : Measure (Pair J)) : Prop :=
  ∀ᵐ p ∂P, (∀ j, p.1 j ∈ Icc (0 : ℝ) 1) ∧ p.2 ∈ Icc (0 : ℝ) 1

/-- The total error of rule `f` on a sample. -/
def totalError {J : Type*} (f : (J → ℝ) → ℝ) (D : Multiset (Pair J)) : ℝ :=
  (D.map fun p => |p.2 - f p.1|).sum

/-- The learner picks a rule with the least total error; ties are broken in any way. -/
def IsBest {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) : Prop :=
  ∀ D i, totalError (g (A D)) D ≤ totalError (g i) D

/-- The cross-prediction estimate: the average of the reference scores minus the predictions made
without them, plus the average on the cheap sample `u` of the mean of these fits. -/
def crossEstimate {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (x : Fin n → Pair J) (u : Fin M → J → ℝ) : ℝ :=
  (∑ i, ((x i).2 - g (A (sample x (Finset.univ.erase i))) (x i).1)) / n +
    (∑ j, (∑ i, g (A (sample x (Finset.univ.erase i))) (u j)) / n) / M

def center {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (x : Fin n → Pair J) (u : Fin M → J → ℝ) : ℝ :=
  (∑ j, g (A (sample x Finset.univ)) (u j)) / M

def radius {J ι : Type*} (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n : ℕ} (M : ℕ)
    (x : Fin n → Pair J) : ℝ :=
  (totalError (g (A (sample x Finset.univ))) (sample x Finset.univ) + 1) / (α / 2 * (n + 1)) +
    √(Real.log (8 / α) / (2 * M))

open Classical in
/-- The interval. All reference observations choose the rule and all of them measure its errors. If
some deletion changes the fit, use the reference scores alone. The number of rules does not enter. -/
def reuseInterval {J ι : Type*} (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (x : Fin n → Pair J) (u : Fin M → J → ℝ) : ℝ × ℝ :=
  if Unmoved A x then
    (max 0 (center g A x u - radius α g A M x), min 1 (center g A x u + radius α g A M x))
  else
    (max 0 ((∑ i, (x i).2) / n - √(Real.log (8 / α) / (2 * n))),
      min 1 ((∑ i, (x i).2) / n + √(Real.log (8 / α) / (2 * n))))

def length (I : ℝ × ℝ) : ℝ := max 0 (I.2 - I.1)

/-- For any learner that chooses from finitely many rules, any loss in `[0,1]` and any law: except
with probability `δ`, if no single deletion changes the fit, then the true mean loss of the chosen
rule is at most (observed total loss + 1) / (δ (n + 1)). The number of rules does not enter. -/
theorem deletion_bound {X ι : Type*} [MeasurableSpace X] [Fintype ι] (P : Measure X)
    [IsProbabilityMeasure P] (A : Multiset X → ι) (hA : MeasurableLearner A) (loss : ι → X → ℝ)
    (hm : ∀ i, Measurable (loss i)) (h01 : ∀ i p, loss i p ∈ Icc (0 : ℝ) 1) (n : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n => P).real {x | Unmoved A x ∧
      (∑ i, loss (A (sample x Finset.univ)) (x i) + 1) / (δ * (n + 1)) <
        ∫ p, loss (A (sample x Finset.univ)) p ∂P} ≤ δ := by
  sorry

/-- The interval covers the mean reference score with probability at least `1 - α`, for every law in
the bounded experiment, every finite list of rules and every learner. -/
theorem coverage {J ι : Type*} [Fintype J] [Fintype ι] (P : Measure (Pair J))
    [IsProbabilityMeasure P] (hP : Bounded P) (g : ι → (J → ℝ) → ℝ) (hg : ∀ i, Measurable (g i))
    (h01 : ∀ i z, g i z ∈ Icc (0 : ℝ) 1) (A : Multiset (Pair J) → ι) (hA : MeasurableLearner A)
    (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    1 - α ≤ ((Measure.pi fun _ : Fin n => P).prod
      (Measure.pi fun _ : Fin M => P.map Prod.fst)).real
      {q | (reuseInterval α g A q.1 q.2).1 ≤ ∫ p, p.2 ∂P ∧
        ∫ p, p.2 ∂P ≤ (reuseInterval α g A q.1 q.2).2} := by
  sorry

/-- The interval gives a weaker form of the promise that is asked of splits below, for the same target. Let the judges' scores in the cheap
sample follow any law `H`, which may differ from the law of the scores in the reference sample. Except
with probability `α`, if no deletion changes the fit, then the interval covers (mean of the reference
score minus the chosen rule) plus (mean of the chosen rule on the cheap sample), whenever this sum is
in `[0,1]`. -/
theorem coverage_two_laws {J ι : Type*} [Fintype J] [Fintype ι] (P : Measure (Pair J))
    (H : Measure (J → ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure H] (hP : Bounded P)
    (g : ι → (J → ℝ) → ℝ) (hg : ∀ i, Measurable (g i)) (h01 : ∀ i z, g i z ∈ Icc (0 : ℝ) 1)
    (A : Multiset (Pair J) → ι) (hA : MeasurableLearner A) (n M : ℕ) (hM : 1 ≤ M) (α : ℝ)
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin M => H)).real
      {q | Unmoved A q.1 ∧
        ∫ p, (p.2 - g (A (sample q.1 Finset.univ)) p.1) ∂P +
          ∫ z, g (A (sample q.1 Finset.univ)) z ∂H ∈ Icc (0 : ℝ) 1 ∧
        ¬ ((reuseInterval α g A q.1 q.2).1 ≤
            ∫ p, (p.2 - g (A (sample q.1 Finset.univ)) p.1) ∂P +
              ∫ z, g (A (sample q.1 Finset.univ)) z ∂H ∧
          ∫ p, (p.2 - g (A (sample q.1 Finset.univ)) p.1) ∂P +
              ∫ z, g (A (sample q.1 Finset.univ)) z ∂H ≤ (reuseInterval α g A q.1 q.2).2)} ≤ α := by
  sorry

/-- If no deletion changes the fit, the cross-prediction estimate lies in the interval before it is
cut to `[0,1]`. -/
theorem estimate_inside {J ι : Type*} (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι) {n M : ℕ}
    (hn : 1 ≤ n) (x : Fin n → Pair J) (u : Fin M → J → ℝ) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (h : Unmoved A x) : |crossEstimate g A x u - center g A x u| ≤ radius α g A M x := by
  sorry

/-- Least-error learners exist for every finite list of measurable rules. -/
theorem best_learner_exists {J ι : Type*} [Fintype J] [Fintype ι] [Nonempty ι]
    (g : ι → (J → ℝ) → ℝ) (hg : ∀ i, Measurable (g i)) :
    ∃ A : Multiset (Pair J) → ι, IsBest g A ∧ MeasurableLearner A := by
  sorry

/-! ### Panels of nearly identical judges -/

/-- The judges: one plain judge `none`, and for each of `k + 1` hidden features a judge that comes in
`c + 1` identical copies. -/
abbrev Judges (k c : ℕ) := Option (Fin (k + 1) × Fin (c + 1))

/-- All judges give the same base score, 1/4 or 1/2; those of feature `i` add `ε` if it is present. -/
def scores {k c : ℕ} (ε : ℝ) (ω : Bool × (Fin (k + 1) → Bool)) : Judges k c → ℝ
  | none => if ω.1 then 1 / 2 else 1 / 4
  | some (i, _) => (if ω.1 then 1 / 2 else 1 / 4) + if ω.2 i then ε else 0

open Classical in
/-- The rule for a set `s` of features: compare judges with the plain judge, and answer 1 if an odd
number of the features `0` and `i + 1`, `i ∈ s`, is present. -/
def parityRule {k c : ℕ} (s : Finset (Fin k)) (z : Judges k c → ℝ) : ℝ :=
  if Odd ((insert 0 (s.image Fin.succ)).filter fun i => z none < z (some (i, 0))).card then 1 else 0

/-- The base score and the features are independent fair coins, and the reference score is given by
the rule for `s`. -/
def panel (k c : ℕ) (ε : ℝ) (s : Finset (Fin k)) : Measure (Pair (Judges k c)) :=
  ((Fintype.card (Bool × (Fin (k + 1) → Bool)) : ENNReal)⁻¹ • Measure.count).map
    fun ω : Bool × (Fin (k + 1) → Bool) => (scores ε ω, parityRule s (scores (c := c) ε ω))

/-- The number of features used with `n` reference observations. -/
def features (n : ℕ) : ℕ := n - 4 * Nat.clog 2 n

/-- Honest splitting: `m` reference observations train any rule `f`; the other `r` and `M` cheap
observations give an interval. After training it has to cover (mean of the reference score minus `f`)
plus (mean of `f` on the cheap sample) with probability at least `1 - α`, for all laws of the two
samples, whenever this sum is in `[0,1]`. Adding valid intervals for the two means, cut to `[0,1]`, is
of this form. -/
structure HonestSplit (J : Type*) [Fintype J] (m r M : ℕ) (α : ℝ) where
  train : (Fin m → Pair J) → (J → ℝ) → ℝ
  train_measurable : ∀ D, Measurable (train D)
  train_mem : ∀ D z, train D z ∈ Icc (0 : ℝ) 1
  interval : ((J → ℝ) → ℝ) → (Fin r → Pair J) → (Fin M → J → ℝ) → ℝ × ℝ
  honest : ∀ f : (J → ℝ) → ℝ, Measurable f → (∀ z, f z ∈ Icc (0 : ℝ) 1) →
    ∀ (P : Measure (Pair J)) (H : Measure (J → ℝ)) [IsProbabilityMeasure P]
      [IsProbabilityMeasure H], Bounded P → (∀ᵐ z ∂H, ∀ j, z j ∈ Icc (0 : ℝ) 1) →
      ∫ p, (p.2 - f p.1) ∂P + ∫ z, f z ∂H ∈ Icc (0 : ℝ) 1 →
      1 - α ≤ ((Measure.pi fun _ : Fin r => P).prod (Measure.pi fun _ : Fin M => H)).real
        {q | (interval f q.1 q.2).1 ≤ ∫ p, (p.2 - f p.1) ∂P + ∫ z, f z ∂H ∧
          ∫ p, (p.2 - f p.1) ∂P + ∫ z, f z ∂H ≤ (interval f q.1 q.2).2}

/-- The expected length of a split's interval under the law `P`. -/
def splitLength {J : Type*} [Fintype J] {m r M : ℕ} {α : ℝ} (S : HonestSplit J m r M α)
    (P : Measure (Pair J)) : ℝ :=
  ∫ q, length (S.interval (S.train q.1) q.2.1 q.2.2) ∂((Measure.pi fun _ : Fin m => P).prod
    ((Measure.pi fun _ : Fin r => P).prod (Measure.pi fun _ : Fin M => P.map Prod.fst)))

/-- The expected length of our interval under the law `P`. -/
def reuseLength {J ι : Type*} [Fintype J] (α : ℝ) (g : ι → (J → ℝ) → ℝ) (A : Multiset (Pair J) → ι)
    (n M : ℕ) (P : Measure (Pair J)) : ℝ :=
  ∫ q, length (reuseInterval α g A q.1 q.2) ∂((Measure.pi fun _ : Fin n => P).prod
    (Measure.pi fun _ : Fin M => P.map Prod.fst))

/-- On every one of these panels our interval has expected length of order at most `1 / n`. -/
theorem reuse_short (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M ≥ n ^ 2, ∀ (c : ℕ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ A : Multiset (Pair (Judges (features n) c)) → Finset (Fin (features n)),
        IsBest parityRule A → MeasurableLearner A → ∀ s : Finset (Fin (features n)),
          reuseLength α parityRule A n M (panel (features n) c ε s) ≤ C / n := by
  sorry

/-- For every honest split, with any training size, any learner and any number of cheap observations,
the expected length, averaged over the rules `s`, is at least of order `1 / √n`. -/
theorem split_long (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ a > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (c : ℕ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ m r M : ℕ, m + r = n → ∀ S : HonestSplit (Judges (features n) c) m r M α,
        a / √n ≤ (∑ s, splitLength S (panel (features n) c ε s)) / 2 ^ features n := by
  sorry

/-- So the gain exceeds every factor `G`. -/
theorem reuse_beats_splitting (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) (G : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ M ≥ n ^ 2, ∀ (c : ℕ) (ε : ℝ), ε ∈ Ioc (0 : ℝ) (1 / 2) →
      ∀ A : Multiset (Pair (Judges (features n) c)) → Finset (Fin (features n)),
        IsBest parityRule A → MeasurableLearner A → ∀ t : Finset (Fin (features n)),
          ∀ m r M' : ℕ, m + r = n → ∀ S : HonestSplit (Judges (features n) c) m r M' α,
            G * reuseLength α parityRule A n M (panel (features n) c ε t) ≤
              (∑ s, splitLength S (panel (features n) c ε s)) / 2 ^ features n := by
  sorry

end ReuseScores
