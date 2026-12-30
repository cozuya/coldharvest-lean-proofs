module
public import Mathlib
@[expose] public section
namespace Heredity
open Finset

/-- Probability that a yes/no trait has value `t` when "yes" has probability `q`. -/
def bern (q : ℝ) (t : Bool) : ℝ := if t then q else 1 - q

/-- A finite Mendelian model of one yes/no trait. Any finite number of genes, any finite number of
versions of each, any linkage, any interaction between genes, and chance in development. -/
structure Model where
  Locus : Type
  [fl : Fintype Locus]
  [dl : DecidableEq Locus]
  Allele : Locus → Type
  [fa : ∀ l, Fintype (Allele l)]
  /-- population frequency of each version of each gene -/
  freq : ∀ l, Allele l → ℝ
  freq_nonneg : ∀ l a, 0 ≤ freq l a
  freq_sum : ∀ l, ∑ a, freq l a = 1
  /-- `mask m` is the chance that a parent passes on, at each gene `l`, the version from its first
  strand when `m l = true` and from its second strand when `m l = false` -/
  mask : (Locus → Bool) → ℝ
  mask_nonneg : ∀ m, 0 ≤ mask m
  mask_sum : ∑ m, mask m = 1
  /-- the two strands of a parent are treated alike -/
  mask_symm : ∀ m, mask (fun l => !(m l)) = mask m
  /-- chance of having the trait, given the two strands a person carries -/
  trait : (∀ l, Allele l) → (∀ l, Allele l) → ℝ
  trait_nonneg : ∀ x y, 0 ≤ trait x y
  trait_le_one : ∀ x y, trait x y ≤ 1
  /-- it doesn't matter which strand came from which parent -/
  trait_symm : ∀ x y, trait x y = trait y x

attribute [instance] Model.fl Model.dl Model.fa

namespace Model
variable (M : Model)

/-- One strand: one version of every gene. -/
abbrev Strand := ∀ l, M.Allele l

/-- Chance of a strand in the population: genes are independent there. -/
def strandProb (x : M.Strand) : ℝ := ∏ l, M.freq l (x l)

/-- The strand passed on by a parent carrying `x` and `y` under the choice `m`. -/
def pass (m : M.Locus → Bool) (x y : M.Strand) : M.Strand := fun l => if m l then x l else y l

/-- Chance that a child of the parents `(x₁, y₁)` and `(x₂, y₂)` has the trait. -/
noncomputable def childProb (x₁ y₁ x₂ y₂ : M.Strand) : ℝ :=
  ∑ m₁, ∑ m₂, M.mask m₁ * M.mask m₂ * M.trait (M.pass m₁ x₁ y₁) (M.pass m₂ x₂ y₂)

/-- Chance that two unrelated parents have traits `t₁`, `t₂` and their two children have `c₁`, `c₂`. -/
noncomputable def family (t₁ t₂ c₁ c₂ : Bool) : ℝ :=
  ∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂,
    M.strandProb x₁ * M.strandProb y₁ * M.strandProb x₂ * M.strandProb y₂ *
    (bern (M.trait x₁ y₁) t₁ * bern (M.trait x₂ y₂) t₂) *
    (bern (M.childProb x₁ y₁ x₂ y₂) c₁ * bern (M.childProb x₁ y₁ x₂ y₂) c₂)

/-- Chance that a parent and a child both have the trait. -/
noncomputable def parentChild : ℝ := ∑ t₂, ∑ c₂, M.family true t₂ true c₂

/-- Chance that two full siblings both have the trait. -/
noncomputable def siblings : ℝ := ∑ t₁, ∑ t₂, M.family t₁ t₂ true true

/-- The two versions at any single gene can be swapped between the strands without effect. -/
def GeneByGene : Prop := ∀ (l : M.Locus) (x y : M.Strand),
  M.trait (Function.update x l (y l)) (Function.update y l (x l)) = M.trait x y

end Model

/-- The rival rule: each child independently has the trait with a chance `b t₁ t₂` that depends only
on whether each parent has it; parents have it independently with chance `p`. -/
def copying (p : ℝ) (b : Bool → Bool → ℝ) (t₁ t₂ c₁ c₂ : Bool) : ℝ :=
  bern p t₁ * bern p t₂ * (bern (b t₁ t₂) c₁ * bern (b t₁ t₂) c₂)

/-- No number of genes can imitate a rule that looks only at the parents' traits, even approximately. -/
theorem genes_cannot_copy_traits (p : ℝ) (hp₀ : 0 < p) (hp₁ : p < 1) (b : Bool → Bool → ℝ)
    (hb₀ : ∀ s t, 0 ≤ b s t) (hb₁ : ∀ s t, b s t ≤ 1) (hb : ¬ ∃ c, ∀ s t, b s t = c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : Model, ∃ t₁ t₂ c₁ c₂, ε ≤ |M.family t₁ t₂ c₁ c₂ - copying p b t₁ t₂ c₁ c₂| := by
  sorry

/-- Parent and child can be more alike than full siblings. -/
theorem parent_child_can_beat_siblings : ∃ M : Model, M.siblings < M.parentChild := by
  sorry

/-- That needs an effect of which versions lie together on a strand. -/
theorem siblings_at_least_parent_child (M : Model) (h : M.GeneByGene) : M.parentChild ≤ M.siblings := by
  sorry

end Heredity
