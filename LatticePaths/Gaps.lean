module
public import Mathlib
public import LatticePaths.Bridges
@[expose] public section
noncomputable section

namespace LatticePaths

open Filter MeasureTheory ProbabilityTheory
open scoped Classical CompactlySupported NNReal

namespace Gaps
variable {n : ℕ}
variable {p q : Route n} {w : Vertex n → ℝ}
open scoped ENNReal
open Set
open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical
variable {n : ℕ} {p q : Route n} {w : Vertex n → ℝ}
variable {n : ℕ} {p q : Route n} {w : Vertex n → ℝ}
variable {n : ℕ} {w : Vertex n → ℝ}
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
variable {n : ℕ}
variable {n : ℕ} {w G : Vertex n → ℝ}
open scoped Classical ENNReal
variable {n : ℕ}
open MeasureTheory ProbabilityTheory
variable {n : ℕ}
variable {n : ℕ} {w : Vertex n → ℝ} {p : Route n}
variable {n : ℕ} {w u v : Vertex n → ℝ}
open MeasureTheory
variable {n : ℕ}
variable {n : ℕ}
variable {n : ℕ} {G d : Vertex n → ℝ} {u v : Vertex n}
open MeasureTheory Set
variable {q : ℕ}
variable {q : ℕ}
variable {q : ℕ}
variable {n : ℕ}
variable {n : ℕ}
open MeasureTheory ProbabilityTheory Set Filter
variable {n : ℕ} {w : Vertex n → ℝ}
open MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology
open Filter MeasureTheory ProbabilityTheory
variable {n : ℕ}
variable {d n : ℕ}
variable {ι : Type} [Fintype ι]
variable {d : ℕ}
variable {d : ℕ}
variable {d : ℕ} {p : Vertex d} {D : Vertex d → ℝ} {L K : ℕ} {c θ : ℝ}
variable {d : ℕ} {p : Vertex d} {L K : ℕ} {c θ : ℝ}
variable {n d : ℕ} {p : Vertex d} {L K : ℕ} {c θ : ℝ}
variable {n L : ℕ}
variable {n d L : ℕ} {p : Vertex d}
variable {n L : ℕ}
variable {k : ℕ}
variable {q k : ℕ} {r : ℝ}
variable {k : ℕ} [NeZero k]
variable {q : ℕ}
variable {k q : ℕ}
variable {q : ℕ}

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {q : ℕ}

def segmentSteps (a b : Fin 2 → ℝ) (z : TwoSegments q) : Fin 4 → Fin (q+1) → ℝ :=
  ![downSteps (a 0) z.1, upSteps (b 0) z.1, downSteps (a 1) z.2, upSteps (b 1) z.2]

def realizes (a b d : Fin 2 → ℝ) (x : Fin 4 → Fin (q+1) → ℝ) :=
  ∀ j, ∑ i, x j i = profileTotals a b d j

lemma restored_realizes (a b d : Fin 2 → ℝ) (u : Fin 4 → Fin q → ℝ) :
    realizes a b d (restoreFour (eliminateLast q) (profileTotals a b d) u) :=
  fun _ => insert_sum _ _ _

lemma segmentSteps_rebuild {a b d : Fin 2 → ℝ} {x : Fin 4 → Fin (q+1) → ℝ}
    (h : realizes a b d x) : segmentSteps a b (rebuild a x) = x := by
  have h₁ : (∑ j, x 0 j) - ∑ j, x 1 j = a 0 - b 0 := by
    rw [h 0,h 1];simp [profileTotals]
  have h₂ : (∑ j, x 2 j) - ∑ j, x 3 j = a 1 - b 1 := by
    rw [h 2,h 3];simp [profileTotals]
  funext j
  rw [segmentSteps,rebuild]
  simp only [down_interior,up_interior h₁,up_interior h₂]
  fin_cases j <;> rfl

def winsSegment (x : Fin 4 → Fin (q+1) → ℝ) :=
  (∀ j, 0 ≤ x j) ∧ ∀ m : ℕ, m ≤ 2*(q+1) → 0 ≤ rawLoss x m

def weightedWin (a b : Fin 2 → ℝ) (f : (Fin 4 → Fin (q+1) → ℝ) → ℝ≥0∞) (z : TwoSegments q) :=
  if winsSegment (segmentSteps a b z) then f (segmentSteps a b z) else 0

lemma weighted_slice (a b d : Fin 2 → ℝ) (ht : ∀ j, 0 < profileTotals a b d j)
    (f : (Fin 4 → Fin (q+1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u : Fin 4 → Fin q → ℝ, weightedWin a b f (pairedInterior a b (d,u)) ∂volume) =
      sectionMass q (profileTotals a b d) * ∫⁻ x in staysUp (q+1) (profileTotals a b d),
        f (fun j => profileTotals a b d j • x j) ∂fourLaw (q+1) := by
  let t := profileTotals a b d
  let A := eliminateLast q
  have hm : MeasurableSet (freeRegion A t) :=
    MeasurableSet.univ_pi (fun _ => allowed_measurable _ _)
  rw [← winning_slice A ht f hf,← lintegral_indicator hm]
  apply lintegral_congr
  intro u
  have he : pairedInterior a b (d,u) = rebuild a (restoreFour A t u) := rfl
  rw [weightedWin,he,segmentSteps_rebuild (restored_realizes a b d u),winsSegment]
  have he' : u ∈ freeRegion A t ↔ ∀ j, 0 ≤ restoreFour A t u j := by
    exact ⟨fun h j => h j (mem_univ _),fun h j _ => h j⟩
  simp only [indicator,he',A,t]
  split_ifs <;> first | rfl | tauto

lemma weighted_probability (a b d : Fin 2 → ℝ) (ht : ∀ j, 0 < profileTotals a b d j)
    (S : Set (Fin 4 → Fin (q+1) → ℝ)) (hS : MeasurableSet S) :
    (∫⁻ u : Fin 4 → Fin q → ℝ, weightedWin a b (S.indicator 1)
      (pairedInterior a b (d,u)) ∂volume) =
      sectionMass q (profileTotals a b d) * fourLaw (q+1)
        (staysUp (q+1) (profileTotals a b d) ∩
         (fun x : Fin 4 → Fin (q+1) → ℝ => fun j => profileTotals a b d j • x j) ⁻¹' S) := by
  let g := fun x : Fin 4 → Fin (q+1) → ℝ => fun j => profileTotals a b d j • x j
  have hg : Measurable g := Measurable.of_eval fun j =>
    (measurable_pi_apply j).const_smul (profileTotals a b d j)
  rw [weighted_slice a b d ht _ (measurable_one.indicator hS)]
  change _ * (∫⁻ x in staysUp (q+1) (profileTotals a b d), (g ⁻¹' S).indicator 1 x
    ∂fourLaw (q+1)) = _
  rw [lintegral_indicator_one (hg hS),Measure.restrict_apply (hg hS),inter_comm]

lemma weighted_penalty (a b d : Fin 2 → ℝ) (hk : 4 ≤ q+1)
    (ht : goodTotals (q+1) (profileTotals a b d))
    (S : Set (Fin 4 → Fin (q+1) → ℝ)) (hS : MeasurableSet S) {α : ℝ}
    (h : (fourLaw (q+1)).real
         ((fun x : Fin 4 → Fin (q+1) → ℝ => fun j => profileTotals a b d j • x j) ⁻¹' S) ≤ α) :
    (∫⁻ u : Fin 4 → Fin q → ℝ, weightedWin a b (S.indicator 1)
      (pairedInterior a b (d,u)) ∂volume) ≤
    ENNReal.ofReal (Real.exp 16 * ((q+1:ℕ):ℝ)^4 * α) *
      ∫⁻ u : Fin 4 → Fin q → ℝ, weightedWin a b 1 (pairedInterior a b (d,u)) ∂volume := by
  let := four_probability (q+1)
  have hp (j) : 0 < profileTotals a b d j := lt_of_lt_of_le (by positivity) (ht.1 j).1
  have he := slicePenalty hk ht h
  rw [weighted_probability a b d hp S hS,weighted_slice a b d hp 1 measurable_one,
    mul_left_comm]
  simp only [Pi.one_apply,setLIntegral_one]
  apply mul_le_mul_right
  have hh := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_mul (by have := measureReal_nonneg.trans h;positivity),
    ofReal_measureReal,ofReal_measureReal] at hh
  exact hh
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {d q : ℕ}

structure Side (d q : ℕ) where
  turn : Bool
  start : ℕ
  upper : start ≤ d
  lower : q + 1 ≤ start

namespace Side
variable (s : Side d q)

def peak (i : ℕ) : Vertex d :=
  rotate s.turn (atLevel d d (s.start-i))

def idx (i : Fin (q+1)) : Fin d :=
  ⟨s.start-(i.val+1),by have := s.upper;have := s.lower;omega⟩

def valley (i : Fin (q+1)) := lip s.turn (s.idx i)

def place : Slots q → Vertex d
  | .inl i => s.valley i
  | .inr i => s.peak (i.val+1)

def read (D : Vertex d → ℝ) := D ∘ s.place

def fixed (D E : Vertex d → ℝ) := ∀ z, z ∉ Set.range s.place → D z = E z

lemma peak_level (i : ℕ) : level (s.peak i) = d := by
  have := s.upper
  rw [peak,rotate_level]
  simp only [atLevel,level];omega

lemma peak_coord (i : ℕ) : (rotate s.turn (s.peak i)).1.val = s.start-i := by
  have := s.upper
  rw [peak,rotate_twice]
  simp only [atLevel];omega

lemma valley_level (i : Fin (q+1)) : level (s.valley i)+1=d := lip_level _ _

lemma valley_coord (i : Fin (q+1)) : (rotate s.turn (s.valley i)).1.val = s.start-(i.val+1) := by
  rw [valley,lip,rotate_twice]
  rfl

lemma coord_unique {b : Bool} {z v : Vertex d} (hl : level z = level v)
    (hx : (rotate b z).1.val = (rotate b v).1.val) : z = v := by
  rw [← rotate_level b z,← rotate_level b v] at hl
  have h : rotate b z = rotate b v := by
    unfold level at hl
    exact Prod.ext (Fin.ext hx) (Fin.ext (by omega))
  simpa only [rotate_twice] using congrArg (rotate b) h

lemma valley_left (i : Fin (q+1)) : s.peak i.val = inward s.turn (s.idx i) := by
  have := s.lower
  apply coord_unique (b := s.turn) ((s.peak_level _).trans (inward_level _ _).symm)
  rw [peak_coord,inward,rotate_twice]
  simp only [idx,Fin.val_succ];omega

lemma valley_right (i : Fin (q+1)) : s.peak (i.val+1) = outward s.turn (s.idx i) := by
  apply coord_unique (b := s.turn) ((s.peak_level _).trans (outward_level _ _).symm)
  rw [peak_coord,outward,rotate_twice]
  rfl

lemma valley_step (i : Fin (q+1)) :
    IsStep (s.valley i) (s.peak i.val) ∧ IsStep (s.valley i) (s.peak (i.val+1)) := by
  rw [valley_left,valley_right];exact lip_step _ _

lemma place_injective : Function.Injective s.place := by
  have := s.lower
  rintro (i|i) (j|j) he
  all_goals
    have h := congrArg (fun z => (rotate s.turn z).1.val) he
    have hl := congrArg level he
    simp only [place,peak_coord,valley_coord] at h
    simp only [place,peak_level] at hl
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · have := s.valley_level i;omega
  · have := s.valley_level j;omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

lemma place_levels {z : Vertex d} (hz : z ∈ Set.range s.place) :
    level z = d ∨ level z+1 = d := by
  rcases hz with ⟨i|i,rfl⟩
  · exact Or.inr (s.valley_level _)
  · exact Or.inl (s.peak_level _)

lemma peak_range (z : Vertex d) (hz : level z = d) :
    z ∈ Set.range s.place ↔ (rotate s.turn z).1.val < s.start ∧
      s.start ≤ (rotate s.turn z).1.val + q := by
  have := s.lower
  constructor
  · rintro ⟨i|i,rfl⟩
    · change level (s.valley i) = d at hz
      have := s.valley_level i
      omega
    · rw [place,peak_coord];omega
  · rintro ⟨hx,hy⟩
    refine ⟨.inr ⟨s.start - (rotate s.turn z).1.val - 1,by omega⟩,?_⟩
    rw [place]
    apply coord_unique (b := s.turn) ((s.peak_level _).trans hz.symm)
    rw [peak_coord];dsimp;omega

lemma valley_range (z : Vertex d) (hz : level z+1 = d) :
    z ∈ Set.range s.place ↔ (rotate s.turn z).1.val < s.start ∧
      s.start ≤ (rotate s.turn z).1.val + (q+1) := by
  have := s.lower
  constructor
  · rintro ⟨i|i,rfl⟩
    · rw [place,valley_coord];omega
    · rw [place,peak_level] at hz;omega
  · rintro ⟨hx,hy⟩
    refine ⟨.inl ⟨s.start - (rotate s.turn z).1.val - 1,by omega⟩,?_⟩
    rw [place]
    apply coord_unique (b := s.turn) (Nat.succ.inj ((s.valley_level _).trans hz.symm))
    rw [valley_coord];dsimp;omega

lemma endpoint_fixed {D E : Vertex d → ℝ} (he : s.fixed D E) (i : ℕ) (hi : i = 0 ∨ q+1 ≤ i) :
    D (s.peak i) = E (s.peak i) := by
  have := s.lower
  apply he
  rw [peak_range _ _ (s.peak_level _),peak_coord];omega

end Side
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace Side
variable {d q : ℕ} (s : Side d q) {D E : Vertex d → ℝ}

def down (D : Vertex d → ℝ) := downSteps (D (s.peak 0)) (s.read D)
def up (D : Vertex d → ℝ) := upSteps (D (s.peak (q+1))) (s.read D)
def lowFloors (D : Vertex d → ℝ) :=
  ∀ i, floorValue D (s.valley i) ≤ D (s.peak 0) - 6*((q+1:ℕ):ℝ)

lemma down_eq (D : Vertex d → ℝ) (i : Fin (q+1)) :
    s.down D i = D (s.peak i.val) - D (s.valley i) := by
  cases i using Fin.cases <;> simp [down,downSteps,beforePeak,read,place]

lemma up_eq (D : Vertex d → ℝ) (i : Fin (q+1)) :
    s.up D i = D (s.peak (i.val+1)) - D (s.valley i) := by
  cases i using Fin.lastCases <;> simp [up,upSteps,read,place]

lemma increments_nonneg (h : ValidDual D) : 0 ≤ s.down D ∧ 0 ≤ s.up D := by
  constructor <;> intro i
  · rw [down_eq]
    exact sub_nonneg.mpr (h.2.2.2 _ _ (s.valley_level _) (s.valley_step i).1)
  · rw [up_eq]
    exact sub_nonneg.mpr (h.2.2.2 _ _ (s.valley_level _) (s.valley_step i).2)

lemma telescope (D : Vertex d → ℝ) {i : ℕ} (hi : i ≤ q+1) :
    prefixMass (s.down D) i - prefixMass (s.up D) i = D (s.peak 0) - D (s.peak i) := by
  induction i with
  | zero => rw [prefix_zero,prefix_zero,sub_self,sub_self]
  | succ i ih =>
    have hi' : i < q+1 := hi
    have h₁ := prefix_next (s.down D) ⟨i,hi'⟩
    have h₂ := prefix_next (s.up D) ⟨i,hi'⟩
    rw [down_eq] at h₁
    rw [up_eq] at h₂
    dsimp only at h₁ h₂
    linarith [ih hi'.le]

lemma total_diff (D : Vertex d → ℝ) :
    (∑ i, s.down D i) - (∑ i, s.up D i) = D (s.peak 0) - D (s.peak (q+1)) := by
  simpa only [prefix_full] using s.telescope D (le_refl (q+1))

lemma valley_bounds (hd : 0 ≤ s.down D) (hu : 0 ≤ s.up D) (i : Fin (q+1)) :
    D (s.peak 0) - (∑ j, s.down D j) ≤ D (s.valley i) ∧
    D (s.valley i) ≤ D (s.peak 0) + ∑ j, s.up D j := by
  have h := (prefix_bounds hd (i.val+1)).2
  rw [prefix_next] at h
  have h' := s.telescope D (Nat.le_of_lt i.isLt)
  have hv : 0 ≤ s.down D i := hd i
  rw [down_eq] at h hv
  obtain ⟨h₁,h₂⟩ := prefix_bounds hu i.val
  constructor <;> linarith [(prefix_bounds hd i.val).1]

lemma floor_fixed (he : s.fixed D E) {z : Vertex d} (hz : level z+1 = d) :
    floorValue D z = floorValue E z := by
  have h (m : ℕ) : ∀ v : Vertex d, level v < m → m < d → passage D v = passage E v := by
    induction m with
    | zero => intro v hv;omega
    | succ m ih =>
      intro v hv hm
      rw [incoming_eq,incoming_eq E,he v (fun h' => by have := s.place_levels h';omega)]
      exact congrArg _ (incoming_local _ _ _ fun u hu => ih u (by omega) (by omega))
  exact incoming_local z _ _ fun u hu => h _ u hu (by omega)

lemma neighboring_peak (i : Fin (q+1)) {v : Vertex d} (h : IsStep (s.valley i) v) :
    v = s.peak i.val ∨ v = s.peak (i.val+1) := by
  have hv : level v = d := (step_level h).trans (s.valley_level i)
  have := s.lower
  rcases rotate_step s.turn h with ⟨hx,_⟩ | ⟨hx,_⟩
  · left
    apply coord_unique (b := s.turn) (hv.trans (s.peak_level _).symm)
    rw [peak_coord,hx,valley_coord];omega
  · right
    apply coord_unique (b := s.turn) (hv.trans (s.peak_level _).symm)
    rw [peak_coord,hx,valley_coord]

lemma valid_above (he : s.fixed D E) (h : ValidDual D)
    (hd : 0 ≤ s.down E) (hu : 0 ≤ s.up E)
    (hf : ∀ i, floorValue D (s.valley i) ≤ E (s.valley i)) : ValidDual E := by
  refine ⟨fun v hv => ?_,fun v hv => ?_,fun v hv => ?_,fun u v hu' hs => ?_⟩
  · rw [← he v (fun hv' => by have := s.place_levels hv';omega)]
    exact h.1 _ hv
  · rw [← he v (fun hv' => by have := s.place_levels hv';omega)]
    exact h.2.1 _ hv
  · rw [← s.floor_fixed he hv]
    by_cases hv' : v ∈ Set.range s.place
    · rcases hv' with ⟨i|i,rfl⟩
      · rw [place]
        exact hf i
      · rw [place,peak_level] at hv;omega
    · rw [← he _ hv'];exact h.2.2.1 v hv
  · by_cases hu'' : u ∈ Set.range s.place
    · rcases hu'' with ⟨i|i,rfl⟩
      · rw [place] at hs ⊢
        rcases s.neighboring_peak i hs with rfl|rfl
        · exact sub_nonneg.mp (by rw [← down_eq];exact hd i)
        · exact sub_nonneg.mp (by rw [← up_eq];exact hu i)
      · rw [place,peak_level] at hu';omega
    have hv : v ∉ Set.range s.place := by
      rw [s.valley_range _ hu'] at hu''
      rw [s.peak_range _ ((step_level hs).trans hu')]
      rcases rotate_step s.turn hs with ⟨hx,_⟩ | ⟨hx,_⟩ <;> omega
    rw [← he u hu'',← he v hv]
    exact h.2.2.2 u v hu' hs


lemma valid_edit (he : s.fixed D E) (h : ValidDual D) (hl : s.lowFloors D)
    (hd : 0 ≤ s.down E) (hu : 0 ≤ s.up E)
    (ht : (∑ i, s.down E i) ≤ 3*((q+1:ℕ):ℝ)) : ValidDual E := by
  apply s.valid_above he h hd hu
  intro i
  have hp := s.endpoint_fixed he 0 (Or.inl rfl)
  linarith [hl i,(s.valley_bounds hd hu i).1,Nat.cast_nonneg (α := ℝ) (q+1)]

lemma energy_diff (he : s.fixed D E) :
    dualEnergy E - dualEnergy D = (∑ i, s.down E i) - ∑ i, s.down D i := by
  let f := fun z : Vertex d => E z - D z
  let g := fun z : Vertex d => if level z+1 = d then f z else 0
  have ht : ∑ i, f (s.place i) = ∑ z, f z := by
    apply Fintype.sum_of_injective _ s.place_injective
    · intro z hz;exact sub_eq_zero.mpr (he z hz).symm
    · intro i;rfl
  have hv : ∑ i, f (s.valley i) = ∑ z, g z := by
    have hi : Function.Injective s.valley :=
      fun _ _ h => Sum.inl.inj (s.place_injective (a₁ := .inl _) (a₂ := .inl _) h)
    apply Fintype.sum_of_injective _ hi
    · intro z hz
      unfold g
      split
      next h =>
        apply sub_eq_zero.mpr
        symm
        apply he
        rintro ⟨i|i,rfl⟩
        · exact hz ⟨i,rfl⟩
        · rw [place,peak_level] at h;omega
      · rfl
    · intro i;rw [show g (s.valley i) = _ from ite_eq_left (s.valley_level i)]
  have h₁ : valleySum E - valleySum D = ∑ z, g z := by
    unfold valleySum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    unfold g f
    split <;> simp
  have h₂ : (∑ z, E z) - (∑ z, D z) = ∑ z, f z := (Finset.sum_sub_distrib _ _).symm
  rw [Fintype.sum_sum_type] at ht
  rw [← ht] at h₂
  rw [← hv] at h₁
  simp only [f,place,Finset.sum_sub_distrib] at h₁ h₂
  rw [dualEnergy,dualEnergy,down,down,down_sum,down_sum,s.endpoint_fixed he 0 (Or.inl rfl)]
  simp only [read,Function.comp_apply,place]
  linarith

end Side
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

def cutInput (j : Fin (2*n)) (D : CutArrays j) : CutArrays j :=
  (dualWeights D.1,dualWeights D.2)

def cutData (j : Fin (2*n)) (z : CutArrays j) : CutArrays j :=
  (boundaryData z.1,boundaryData z.2)

lemma cutInput_data (j : Fin (2*n)) (z : CutArrays j) : cutInput j (cutData j z) = z := by
  simp [cutInput,cutData,weights_boundary]

lemma cutData_input (j : Fin (2*n)) (D : CutArrays j) : cutData j (cutInput j D) = D := by
  simp [cutInput,cutData,boundary_weights]

lemma score_input (he : e ∈ edges j) (D : CutArrays j) :
    paddedScore j e (cutInput j D) = D.1 (frontPeak j e) + D.2 (backPeak j e) := by
  change passage (dualWeights D.1) (frontPeak j e) +
    passage (dualWeights D.2) (backPeak j e) = _
  rw [← boundary_passage _ _ (Or.inl (front_level he)),
    ← boundary_passage _ _ (Or.inl (back_level he)),boundary_weights,boundary_weights]

lemma chain_coords {r : ℕ} (hr : inChain j r) (b : Bool) :
    (rotate (!b) (frontPeak j (edgeAt j b r))).1.val = j.val - r/2 ∧
    (rotate b (backPeak j (edgeAt j b r))).1.val = n - (r+1)/2 := by
  have he := edge_levels j (edgeAt_mem hr b)
  have hf := fit_coords he.1
  have hg := fit_coords he.2
  unfold frontPeak backPeak
  cases b <;> simp only [rotate,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,
    ite_true,Prod.fst_swap,hf.1,hf.2,hg.1,hg.2] <;> simp only [rotate,Bool.false_eq_true,ite_true,ite_false,Prod.fst_swap,Prod.snd_swap,edgeAt,mirror,atLevel,Fin.val_rev] <;>
    unfold inChain at hr <;> omega

def anchorX (e : Edge n) := (rotate (direction e) e.1).1.val

structure Window (j : Fin (2*n)) (e : Edge n) (q : ℕ) : Prop where
  edge : e ∈ edges j
  last : inChain j (position (direction e) e + 2*(q+1))

namespace Window
variable (W : Window j e q)
include W

lemma room (m : ℕ) (hm : m ≤ 2*(q+1)) : inChain j (2*anchorX e+m) := by
  have h := W.last
  have h' := position_bounds W.edge (direction e)
  rw [position_even W.edge] at h h'
  unfold inChain at *
  unfold anchorX
  omega

lemma bounds :
    q+1 ≤ j.val - anchorX e ∧ q+1 ≤ n - anchorX e ∧ n - anchorX e ≤ rearDepth j := by
  have h := W.room 0 (by omega)
  have h' := W.room (2*(q+1)) le_rfl
  unfold inChain at *
  unfold rearDepth
  omega

def front (W : Window j e q) : Side j.val q :=
  ⟨!(direction e), j.val-anchorX e, Nat.sub_le _ _,W.bounds.1⟩

def back (W : Window j e q) : Side (rearDepth j) q :=
  ⟨direction e,n-anchorX e,W.bounds.2.2,W.bounds.2.1⟩

lemma endpoints {m : ℕ} (hm : m ≤ 2*(q+1)) :
    frontPeak j (edgeAt j (direction e) (2*anchorX e+m)) = W.front.peak (m/2) ∧
    backPeak j (edgeAt j (direction e) (2*anchorX e+m)) = W.back.peak ((m+1)/2) := by
  have he := edgeAt_mem (W.room m hm) (direction e)
  obtain ⟨hf,hg⟩ := chain_coords (W.room m hm) (direction e)
  constructor
  · apply Side.coord_unique (b := W.front.turn) ((front_level he).trans (W.front.peak_level _).symm)
    rw [Side.peak_coord]
    simp only [front];omega
  · apply Side.coord_unique (b := W.back.turn) ((back_level he).trans (W.back.peak_level _).symm)
    rw [Side.peak_coord]
    simp only [back];omega

lemma center : frontPeak j e = W.front.peak 0 ∧ backPeak j e = W.back.peak 0 := by
  have h := W.endpoints (m := 0) (by omega)
  rw [Nat.add_zero,show 2*anchorX e = position (direction e) e from (position_even W.edge).symm,
    edgeAt_position W.edge] at h
  exact h

def first (W : Window j e q) (D : CutArrays j) : Fin 2 → ℝ :=
  ![D.2 (W.back.peak 0),D.1 (W.front.peak 0)]

def lastValues (W : Window j e q) (D : CutArrays j) : Fin 2 → ℝ :=
  ![D.2 (W.back.peak (q+1)),D.1 (W.front.peak (q+1))]

def slots (W : Window j e q) (D : CutArrays j) : TwoSegments q :=
  (W.back.read D.2,W.front.read D.1)

def increments (W : Window j e q) (D : CutArrays j) :=
  segmentSteps (W.first D) (W.lastValues D) (W.slots D)

lemma loss (D : CutArrays j) {m : ℕ} (hm : m ≤ 2*(q+1)) :
    chainLoss j e (cutInput j D) m = rawLoss (W.increments D) m := by
  unfold chainLoss chainScore
  dsimp only
  rw [edgeAt_position W.edge,score_input W.edge,← show 2*anchorX e = position (direction e) e from
    (position_even W.edge).symm,score_input (edgeAt_mem (W.room m hm) _),
    (W.endpoints hm).1,(W.endpoints hm).2,W.center.1,W.center.2]
  change _ = (prefixMass (W.back.down D.2) ((m+1)/2) - prefixMass (W.back.up D.2) ((m+1)/2)) +
    (prefixMass (W.front.down D.1) (m/2) - prefixMass (W.front.up D.1) (m/2))
  rw [W.back.telescope _ (by omega),W.front.telescope _ (by omega)]
  ring

end Window
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

def admissible (j : Fin (2*n)) (e : Edge n) (D : CutArrays j) :=
  ValidDual D.1 ∧ ValidDual D.2 ∧ winsCut j e (cutInput j D)

namespace Window
variable (W : Window j e q) {D E : CutArrays j}

def fixed (D E : CutArrays j) := W.front.fixed D.1 E.1 ∧ W.back.fixed D.2 E.2

def totals (D : CutArrays j) := fun i => ∑ l, W.increments D i l
def floors (D : CutArrays j) := W.front.lowFloors D.1 ∧ W.back.lowFloors D.2
def good (D : CutArrays j) := W.floors D ∧ goodTotals (q+1) (W.totals D)

lemma same_first (he : W.fixed D E) : W.first D = W.first E := by
  rw [first,first,W.back.endpoint_fixed he.2 0 (Or.inl rfl),
    W.front.endpoint_fixed he.1 0 (Or.inl rfl)]

lemma same_last (he : W.fixed D E) : W.lastValues D = W.lastValues E := by
  rw [lastValues,lastValues,W.back.endpoint_fixed he.2 _ (Or.inr le_rfl),
    W.front.endpoint_fixed he.1 _ (Or.inr le_rfl)]

lemma same_floors (he : W.fixed D E) : W.floors D ↔ W.floors E := by
  unfold floors Side.lowFloors
  simp_rw [W.front.endpoint_fixed he.1 0 (Or.inl rfl),W.back.endpoint_fixed he.2 0 (Or.inl rfl),
    W.front.floor_fixed he.1 (W.front.valley_level _),W.back.floor_fixed he.2 (W.back.valley_level _)]

lemma outer_score (he : W.fixed D E) {r : ℕ} (hr : inChain j r)
    (hout : r ≤ position (direction e) e ∨ position (direction e) e + 2*(q+1) ≤ r) :
    chainScore j (direction e) (cutInput j D) r =
      chainScore j (direction e) (cutInput j E) r := by
  have ha := edgeAt_mem hr (direction e)
  have h := W.bounds
  rw [show position (direction e) e = 2*anchorX e from position_even W.edge] at hout
  rw [chainScore,chainScore,score_input ha,score_input ha]
  apply congrArg₂ (· + ·)
  · apply he.1
    rw [W.front.peak_range _ (front_level ha)]
    simp only [front,(chain_coords hr (direction e)).1];omega
  · apply he.2
    rw [W.back.peak_range _ (back_level ha)]
    simp only [back,(chain_coords hr (direction e)).2];omega

lemma win_steps (h : admissible j e D) : winsSegment (W.increments D) := by
  constructor
  · have h₁ := W.front.increments_nonneg h.1
    have h₂ := W.back.increments_nonneg h.2.1
    intro i
    fin_cases i
    · exact h₂.1
    · exact h₂.2
    · exact h₁.1
    · exact h₁.2
  · intro m hm
    rw [← W.loss _ hm]
    apply loss_nonneg h.2.2
    rw [show position (direction e) e = 2*anchorX e from position_even W.edge]
    exact W.room m hm

lemma win_edit (he : W.fixed D E) (h : winsCut j e (cutInput j D))
    (hw : winsSegment (W.increments E)) : winsCut j e (cutInput j E) := by
  rw [cut_chain_iff W.edge _ (direction e)] at h ⊢
  intro r hr
  by_cases ho : r ≤ position (direction e) e ∨ position (direction e) e + 2*(q+1) ≤ r
  · rw [← W.outer_score he hr ho,
      ← W.outer_score he (position_bounds W.edge _) (Or.inl le_rfl)]
    exact h r hr
  · let m := r - position (direction e) e
    have hm : m ≤ 2*(q+1) := by unfold m;omega
    have hw' := hw.2 m hm
    rw [← W.loss E hm,chainLoss] at hw'
    rw [show position (direction e) e+m=r by unfold m;omega] at hw'
    exact sub_nonneg.mp hw'

lemma admissible_edit (he : W.fixed D E) (h : admissible j e D)
    (hl : W.floors D) (ht : goodTotals (q+1) (W.totals E)) :
    admissible j e E ↔ winsSegment (W.increments E) := by
  refine ⟨W.win_steps,fun hw => ?_⟩
  exact ⟨W.front.valid_edit he.1 h.1 hl.1 (hw.1 2) (hw.1 3) (ht.1 2).2,
    W.back.valid_edit he.2 h.2.1 hl.2 (hw.1 0) (hw.1 1) (ht.1 0).2,
    W.win_edit he h.2.2 hw⟩

lemma density_fixed (he : W.fixed D E) (ht : W.totals D = W.totals E) :
    dualEnergy D.1 = dualEnergy E.1 ∧ dualEnergy D.2 = dualEnergy E.2 := by
  have h₁ := congrFun ht 2
  have h₂ := congrFun ht 0
  change ∑ i, W.front.down D.1 i = ∑ i, W.front.down E.1 i at h₁
  change ∑ i, W.back.down D.2 i = ∑ i, W.back.down E.2 i at h₂
  constructor
  · linarith [W.front.energy_diff he.1]
  · linarith [W.back.energy_diff he.2]

end Window
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

abbrev CutSite (j : Fin (2*n)) := Vertex j.val ⊕ Vertex (rearDepth j)

namespace Window
variable (W : Window j e q)

def site : Slots q ⊕ Slots q → CutSite j
  | .inl i => .inr (W.back.place i)
  | .inr i => .inl (W.front.place i)

lemma site_injective : Function.Injective W.site := by
  rintro (i|i) (l|l) h
  · exact congrArg Sum.inl (W.back.place_injective (Sum.inr.inj h))
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (W.front.place_injective (Sum.inl.inj h))

abbrev Outside := {z : CutSite j // z ∉ Set.range W.site}
abbrev Exterior := W.Outside → ℝ

def siteOrder : W.Outside ⊕ (Slots q ⊕ Slots q) ≃ CutSite j :=
  (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.ofInjective W.site W.site_injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun z => z ∈ Set.range W.site)))

def pack (y : W.Exterior × TwoSegments q) : CutArrays j :=
  let z := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Slots q ⊕ Slots q => ℝ)).symm y.2
  let w := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : W.Outside ⊕ (Slots q ⊕ Slots q) => ℝ)).symm (y.1,z)
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : CutSite j => ℝ))
    (MeasurableEquiv.arrowCongr' W.siteOrder (MeasurableEquiv.refl ℝ) w)

lemma pack_preserves : MeasurePreserving W.pack volume volume := by
  have h₁ := (MeasurePreserving.id (volume : Measure W.Exterior)).prod
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Slots q ⊕ Slots q => ℝ))
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : W.Outside ⊕ (Slots q ⊕ Slots q) => ℝ)
  have h₃ := volume_preserving_arrowCongr' W.siteOrder (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id _)
  have h₄ := volume_measurePreserving_sumPiEquivProdPi (fun _ : CutSite j => ℝ)
  exact h₄.comp (h₃.comp (h₂.comp h₁))

lemma slots_pack (o : W.Exterior) (z : TwoSegments q) : W.slots (W.pack (o,z)) = z := by
  let v := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Slots q ⊕ Slots q => ℝ)).symm z
  let w := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : W.Outside ⊕ (Slots q ⊕ Slots q) => ℝ)).symm (o,v)
  have he (i) : w (W.siteOrder.symm (W.site i)) = v i := by
    rw [show W.siteOrder.symm (W.site i) = .inr i from W.siteOrder.symm_apply_apply (.inr i)]
    rfl
  exact Prod.ext (funext fun i => he (.inl i)) (funext fun i => he (.inr i))

lemma fixed_pack (o : W.Exterior) (z y : TwoSegments q) : W.fixed (W.pack (o,z)) (W.pack (o,y)) := by
  let w := fun a : TwoSegments q => (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : W.Outside ⊕ (Slots q ⊕ Slots q) => ℝ)).symm
    (o,(MeasurableEquiv.sumPiEquivProdPi (fun _ : Slots q ⊕ Slots q => ℝ)).symm a)
  have he (i : CutSite j) (hi : i ∉ Set.range W.site) :
      w z (W.siteOrder.symm i) = w y (W.siteOrder.symm i) := by
    rw [show W.siteOrder.symm i = .inl ⟨i,hi⟩ from W.siteOrder.symm_apply_apply (.inl ⟨i,hi⟩)]
    rfl
  constructor
  · intro i hi
    apply he (.inl i)
    rintro ⟨k|k,hk⟩
    · contradiction
    · exact hi ⟨k,Sum.inl.inj hk⟩
  · intro i hi
    apply he (.inr i)
    rintro ⟨k|k,hk⟩
    · exact hi ⟨k,Sum.inr.inj hk⟩
    · contradiction

def fill (o : W.Exterior) (y : FreeFour q) :=
  W.pack (o,pairedInterior (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0))) y)

lemma fill_integral (f : CutArrays j → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ D, f D ∂volume) =
      ∫⁻ o : W.Exterior, ∫⁻ d : Fin 2 → ℝ, ∫⁻ u, f (W.fill o (d,u)) ∂volume ∂volume ∂volume := by
  rw [← W.pack_preserves.lintegral_comp hf]
  have h : Measurable (fun y => f (W.pack y)) := hf.comp W.pack_preserves.measurable
  rw [Measure.volume_eq_prod,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro o
  exact paired_integral (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))
    (fun z => f (W.pack (o,z))) (h.comp measurable_prodMk_left)

end Window
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

def jointDensity (j : Fin (2*n)) (D : CutArrays j) :=
  ENNReal.ofReal (Real.exp (-dualEnergy D.1)) * ENNReal.ofReal (Real.exp (-dualEnergy D.2))

def segmentCost (k : ℕ) (α : ℝ) := Real.exp 16 * (k:ℝ)^4 * α

def rareOnSimplex (k : ℕ) (S : Set (Fin 4 → Fin k → ℝ)) (α : ℝ) :=
  ∀ t, goodTotals k t →
    (fourLaw k).real ((fun x : Fin 4 → Fin k → ℝ => fun j => t j • x j) ⁻¹' S) ≤ α

namespace Window
variable (W : Window j e q)

def fixedTotals (o : W.Exterior) (d : Fin 2 → ℝ) :=
  profileTotals (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0))) d

lemma increments_pack (o : W.Exterior) (z : TwoSegments q) :
    W.increments (W.pack (o,z)) =
      segmentSteps (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0))) z := by
  rw [increments,← W.same_first (W.fixed_pack o 0 _),← W.same_last (W.fixed_pack o 0 _),
    W.slots_pack]

lemma increments_fill (o : W.Exterior) (d : Fin 2 → ℝ) (u : Fin 4 → Fin q → ℝ) :
    W.increments (W.fill o (d,u)) = restoreFour (eliminateLast q) (W.fixedTotals o d) u := by
  rw [fill,W.increments_pack]
  have hp (a b : Fin 2 → ℝ) : pairedInterior a b (d,u) =
      rebuild a (restoreFour (eliminateLast q) (profileTotals a b d) u) := rfl
  rw [hp,segmentSteps_rebuild (restored_realizes _ _ d u)]
  rfl

lemma totals_fill (o : W.Exterior) (d : Fin 2 → ℝ) (u : Fin 4 → Fin q → ℝ) :
    W.totals (W.fill o (d,u)) = W.fixedTotals o d := by
  funext i
  rw [totals,W.increments_fill];exact insert_sum _ _ _

def eventMass (S : Set (Fin 4 → Fin (q+1) → ℝ)) (D : CutArrays j) :=
  if admissible j e D ∧ W.good D then
    jointDensity j D * S.indicator (fun _ => (1:ℝ≥0∞)) (W.increments D) else 0

lemma fiber_formula (o : W.Exterior) (d : Fin 2 → ℝ) {v : Fin 4 → Fin q → ℝ}
    (h : admissible j e (W.fill o (d,v)) ∧ W.good (W.fill o (d,v)))
    (S : Set (Fin 4 → Fin (q+1) → ℝ)) (u : Fin 4 → Fin q → ℝ) :
    W.eventMass S (W.fill o (d,u)) =
      jointDensity j (W.fill o (d,v)) *
        weightedWin (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))
          (S.indicator 1) (pairedInterior (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0))) (d,u)) := by
  have he : W.fixed (W.fill o (d,v)) (W.fill o (d,u)) := W.fixed_pack o _ _
  have ht := (W.totals_fill o d v).trans (W.totals_fill o d u).symm
  have hg : W.good (W.fill o (d,u)) :=
    ⟨(W.same_floors he).mp h.2.1,ht ▸ h.2.2⟩
  have hw := W.admissible_edit he h.1 h.2.1 hg.2
  have hm : jointDensity j (W.fill o (d,u)) = jointDensity j (W.fill o (d,v)) := by
    obtain ⟨hf,hb⟩ := W.density_fixed he ht
    rw [jointDensity,jointDensity,hf,hb]
  have hx : W.increments (W.fill o (d,u)) =
      segmentSteps (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))
        (pairedInterior (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0))) (d,u)) := by
    rw [fill,W.increments_pack]
  rw [eventMass,weightedWin,← hx,hm]
  by_cases hwin : winsSegment (W.increments (W.fill o (d,u)))
  · rw [ite_eq_left ⟨hw.mpr hwin,hg⟩,ite_eq_left hwin];rfl
  · rw [ite_eq_right (fun hh => hwin (hw.mp hh.1)),ite_eq_right hwin,mul_zero]

lemma fiber_penalty (hk : 4 ≤ q+1) {S : Set (Fin 4 → Fin (q+1) → ℝ)}
    (hS : MeasurableSet S) {α : ℝ} (hr : rareOnSimplex (q+1) S α)
    (o : W.Exterior) (d : Fin 2 → ℝ) :
    (∫⁻ u, W.eventMass S (W.fill o (d,u)) ∂volume) ≤ ENNReal.ofReal (segmentCost (q+1) α) *
    (∫⁻ u, W.eventMass univ (W.fill o (d,u)) ∂volume) := by
  by_cases h : ∃ v, admissible j e (W.fill o (d,v)) ∧ W.good (W.fill o (d,v))
  · obtain ⟨v,hv⟩ := h
    have ht := hv.2.2
    rw [W.totals_fill] at ht
    simp_rw [W.fiber_formula o d hv,indicator_univ]
    have hf : jointDensity j (W.fill o (d,v)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [lintegral_const_mul' _ _ hf,lintegral_const_mul' _ _ hf,mul_left_comm]
    exact mul_le_mul_right (weighted_penalty _ _ d hk ht S hS (hr _ ht)) _
  · push Not at h
    have he (u) : W.eventMass S (W.fill o (d,u)) = 0 :=
      ite_eq_right (fun hv => h u hv.1 hv.2)
    simp only [he,lintegral_zero,zero_le]

end Window
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n d q : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma dual_preserves (hd : 0 < d) :
    MeasurePreserving boundaryData (grid d) (volume.withDensity dualMass) := by
  refine ⟨boundary_measurable d,Measure.ext_of_lintegral _ (fun f hf => ?_)⟩
  rw [lintegral_map hf (boundary_measurable _),lintegral_withDensity_eq_lintegral_mul _
    (dualMass_measurable hd) hf]
  exact dualTriangle hd f hf

def cutMass (j : Fin (2*n)) (D : CutArrays j) := dualMass D.1 * dualMass D.2

lemma cutMass_measurable (hd : 0 < j.val) (hr : 0 < rearDepth j) : Measurable (cutMass j) :=
  ((dualMass_measurable hd).comp measurable_fst).mul ((dualMass_measurable hr).comp measurable_snd)

lemma data_preserves (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    MeasurePreserving (cutData j) (cutLaw j) (volume.withDensity (cutMass j)) := by
  have h := (dual_preserves hd).prod (dual_preserves hr)
  rw [prod_withDensity (dualMass_measurable hd) (dualMass_measurable hr)] at h
  exact h

lemma cutInput_measurable (j : Fin (2*n)) : Measurable (cutInput j) :=
  (dualWeights_volume j.val).measurable.prodMap (dualWeights_volume (rearDepth j)).measurable

lemma Side.down_measurable (s : Side d q) : Measurable s.down := by
  apply Measurable.of_eval
  intro i
  simp_rw [s.down_eq]
  exact (measurable_pi_apply _).sub (measurable_pi_apply _)

lemma Side.up_measurable (s : Side d q) : Measurable s.up := by
  apply Measurable.of_eval
  intro i
  simp_rw [s.up_eq]
  exact (measurable_pi_apply _).sub (measurable_pi_apply _)

lemma Side.low_measurable (s : Side d q) : Measurable s.lowFloors :=
  Measurable.forall fun _ => measurableSet_setOfPred.mp (measurableSet_le
    ((incoming_measurable _).comp (passage_measurable _))
    ((measurable_pi_apply _).sub measurable_const))

namespace Window
variable (W : Window j e q)

lemma increments_measurable : Measurable W.increments := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact W.back.down_measurable.comp measurable_snd
  · exact W.back.up_measurable.comp measurable_snd
  · exact W.front.down_measurable.comp measurable_fst
  · exact W.front.up_measurable.comp measurable_fst

lemma totals_measurable : Measurable W.totals := by
  apply Measurable.of_eval
  intro i
  exact Finset.measurable_fun_sum _ fun l _ => (measurable_pi_apply l).comp
    ((measurable_pi_apply i).comp W.increments_measurable)

lemma good_measurable : Measurable W.good := by
  have hm (i) : Measurable fun D => W.totals D i :=
    (measurable_pi_apply i).comp W.totals_measurable
  exact ((W.front.low_measurable.comp measurable_fst).and
    (W.back.low_measurable.comp measurable_snd)).and
      ((Measurable.forall fun i => (measurableSet_setOfPred.mp
        (measurableSet_le measurable_const (hm i))).and
          (measurableSet_setOfPred.mp (measurableSet_le (hm i) measurable_const))).and
        (measurableSet_setOfPred.mp (measurableSet_le measurable_const
          (((hm 0).sub (hm 1)).add ((hm 2).sub (hm 3))))))

def tested (S : Set (Fin 4 → Fin (q+1) → ℝ)) :=
  {D : CutArrays j | winsCut j e (cutInput j D) ∧ W.good D ∧ W.increments D ∈ S}

lemma tested_measurable {S} (hS : MeasurableSet S) : MeasurableSet (W.tested S) :=
  (measurableSet_setOfPred.mpr ((measurable_winsCut j e).comp (cutInput_measurable j))).inter
    ((measurableSet_setOfPred.mpr W.good_measurable).inter (W.increments_measurable hS))

lemma eventMass_eq (S : Set (Fin 4 → Fin (q+1) → ℝ)) :
    W.eventMass S = cutMass j * (W.tested S).indicator 1 := by
  funext D
  simp only [eventMass,admissible,jointDensity,Pi.mul_apply,cutMass,dualMass,indicator,
    tested,mem_ofPred,Pi.one_apply]
  split_ifs <;> simp only [mul_zero,zero_mul,mul_one] <;> tauto

lemma mass_measurable (hd : 0 < j.val) (hr : 0 < rearDepth j) {S} (hS : MeasurableSet S) :
    Measurable (W.eventMass S) := by
  rw [W.eventMass_eq]
  exact (cutMass_measurable hd hr).mul (measurable_one.indicator (W.tested_measurable hS))

lemma integral_eventMass (hd : 0 < j.val) (hr : 0 < rearDepth j) {S} (hS : MeasurableSet S) :
    (∫⁻ D, W.eventMass S D ∂volume) = cutLaw j (cutData j ⁻¹' W.tested S) := by
  have ht := W.tested_measurable hS
  rw [W.eventMass_eq,(data_preserves hd hr).measure_preimage ht.nullMeasurableSet,
    ← lintegral_indicator_one ht,lintegral_withDensity_eq_lintegral_mul _
      (cutMass_measurable hd hr) (measurable_one.indicator ht)]

end Window
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma Window.edge_penalty (W : Window j e q) (hd : 0 < j.val) (hr : 0 < rearDepth j)
    (hk : 4 ≤ q+1) {S : Set (Fin 4 → Fin (q+1) → ℝ)}
    (hS : MeasurableSet S) {α : ℝ} (h : rareOnSimplex (q+1) S α) :
    cutLaw j (cutData j ⁻¹' W.tested S) ≤ ENNReal.ofReal (segmentCost (q+1) α) *
      cutLaw j {z | winsCut j e z} := by
  have hs : cutData j ⁻¹' W.tested univ ⊆ {z | winsCut j e z} := by
    intro z hz
    have hw := hz.1
    rwa [cutInput_data] at hw
  apply le_trans _ (mul_le_mul_right (measure_mono hs) _)
  rw [← W.integral_eventMass hd hr hS,← W.integral_eventMass hd hr MeasurableSet.univ,
    W.fill_integral _ (W.mass_measurable hd hr hS),
    W.fill_integral _ (W.mass_measurable hd hr MeasurableSet.univ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro o
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (W.fiber_penalty hk hS h o)

def selectedFailure (j : Fin (2*n)) (q : ℕ) (S : Set (Fin 4 → Fin (q+1) → ℝ)) :=
  {z : CutArrays j | ∃ W : Window j (picked j z) q, W.good (cutData j z) ∧
    W.increments (cutData j z) ∈ S}

lemma winsCut_picked (j : Fin (2*n)) (z : CutArrays j) : winsCut j (picked j z) z := by
  rw [winsCut_iff]
  exact (edge_wins_iff j _).mpr
    ⟨winner _,winner_wins _,rfl⟩

lemma cutPenalty (hd : 0 < j.val) (hr : 0 < rearDepth j) (hk : 4 ≤ q+1)
    {S : Set (Fin 4 → Fin (q+1) → ℝ)} (hS : MeasurableSet S)
    {α : ℝ} (ha : 0 ≤ α) (h : rareOnSimplex (q+1) S α) :
    (cutLaw j).real (selectedFailure j q S) ≤ segmentCost (q+1) α := by
  let A := fun e : Edge n => {z : CutArrays j | picked j z = e ∧ z ∈ selectedFailure j q S}
  have he (e : Edge n) : cutLaw j (A e) ≤ ENNReal.ofReal (segmentCost (q+1) α) *
      cutLaw j {z | winsCut j e z} := by
    rcases (A e).eq_empty_or_nonempty with hz|⟨z,hz⟩
    · simp [hz]
    obtain ⟨he,⟨W,_⟩⟩ := hz
    subst e
    apply le_trans _ (W.edge_penalty hd hr hk hS h)
    apply measure_mono
    rintro u ⟨hu,⟨W',h₁,h₂⟩⟩
    have hw := winsCut_picked j u
    rw [hu] at hw
    refine ⟨by rwa [cutInput_data],?_⟩
    revert W
    rw [← hu]
    exact fun _ _ => ⟨h₁,h₂⟩
  have hu : selectedFailure j q S ⊆ ⋃ e ∈ edges j, A e := by
    intro z hz
    exact mem_iUnion₂.mpr ⟨picked j z,edge_mem (winner_mem _) j,rfl,hz⟩
  have hm := (measure_mono (μ := cutLaw j) hu).trans (measure_biUnion_finset_le _ _)
  have ht := hm.trans (Finset.sum_le_sum fun e _ => he e)
  have hp : ∑ e ∈ edges j, cutLaw j {z | winsCut j e z} = 1 := by
    simpa using (selected_integral j (fun _ _ => 1) (fun _ => measurable_const)).symm
  rw [← Finset.mul_sum,hp,mul_one] at ht
  have hc := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal (by unfold segmentCost;positivity)] at hc
  exact hc
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology ENNReal
variable {k l n : ℕ}

abbrev samples (k : ℕ) := Measure.pi (fun _ : Fin k => expMeasure 1)

lemma sample_tail (m : ℕ) (hm : m ≤ k) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (samples k).real {x | m*u ≤ |prefixMass x m - m|} ≤
      2 * Real.exp (-(m:ℝ)*u^2/8) := by
  let a : Fin (k+1) := ⟨m,by omega⟩
  have h := relative_tail (fun _ : Fin k => (show (0:ℝ) < 1 by norm_num)) (initial a)
    (by norm_num : (0:ℝ) < 1) (fun _ _ => rfl) hu hu'
  have he (x : Fin k → ℝ) : centered (fun _ => 1) (initial a) x = prefixMass x m - m := by
    simp only [centered,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      initial_card,div_one,mul_one]
    rw [initial,Finset.sum_filter]
    rfl
  simp only [initial_card,he,div_one] at h
  exact h

def offHalf (l : ℕ) (u : ℝ) (x : Fin k → ℝ) :=
  6*k*u < |prefixMass x l - (∑ i, x i)/2|

lemma offHalf_measurable (k l : ℕ) (u : ℝ) : Measurable (offHalf (k := k) l u) :=
  measurableSet_setOfPred.mp (measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((prefix_measurable k l).sub ((Finset.measurable_fun_sum _ fun i _ =>
      measurable_pi_apply i).div_const _))))

lemma half_scaled {x : Fin k → ℝ} (hk : k = 2*l) (hpos : 0 < k)
    {u t : ℝ} (_hu : 0 ≤ u) (hu' : u ≤ 1/2) (ht : (k:ℝ) ≤ t ∧ t ≤ 3*k)
    (h₁ : |prefixMass x l - l| ≤ l*u) (h₂ : |prefixMass x k - k| ≤ k*u) :
    ¬offHalf l u (t • unitVector x) := by
  rw [prefix_full] at h₂
  have hp : (0:ℝ) < k := by exact_mod_cast hpos
  have he : (k:ℝ) = 2*l := by exact_mod_cast hk
  have hd : (k:ℝ)/2 ≤ ∑ i, x i := by
    nlinarith [(abs_le.mp h₂).1]
  have hd' : 0 < ∑ i, x i := by linarith
  have hr : t/(∑ i, x i) ≤ 6 := by rw [div_le_iff₀ hd'];linarith [ht.2]
  have hr' : 0 ≤ t/(∑ i, x i) := div_nonneg (hp.le.trans ht.1) hd'.le
  have ha : |prefixMass x l - (∑ i, x i)/2| ≤ k*u := by
    rw [abs_le]
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
    obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
    constructor <;> linarith [congrArg (· * u) he]
  rw [offHalf,not_lt,unitVector,smul_smul,← div_eq_mul_inv,prefix_scaled,← prefix_full ((t / (∑ i, x i)) • x),
    prefix_scaled,prefix_full,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg hr',mul_assoc (6:ℝ)]
  exact mul_le_mul hr ha (abs_nonneg _) (by norm_num)

lemma half_probability (hk : k = 2*l) (hpos : 0 < k)
    {u t : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) (ht : (k:ℝ) ≤ t ∧ t ≤ 3*k) :
    (simplexLaw k).real {x | offHalf l u (t • x)} ≤
      4 * Real.exp (-(k:ℝ)*u^2/16) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have hm : MeasurableSet {x : Fin k → ℝ | offHalf l u (t • x)} :=
    measurableSet_setOfPred.mpr ((offHalf_measurable k l u).comp (measurable_id.const_smul t))
  have he : (k:ℝ) = 2*l := by exact_mod_cast hk
  have hx := (unit_preserves k).measure_preimage hm.nullMeasurableSet
  rw [Measure.real,← hx]
  let B := fun m : ℕ => {x : Fin k → ℝ | m*u ≤ |prefixMass x m - m|}
  have hs : unitVector ⁻¹' {x : Fin k → ℝ | offHalf l u (t • x)} ⊆ B l ∪ B k := by
    intro x h
    by_contra hn
    exact half_scaled hk hpos hu hu' ht (not_le.mp (fun hl => hn (Or.inl hl))).le
      (not_le.mp (fun hf => hn (Or.inr hf))).le h
  apply le_trans (measureReal_mono (μ := samples k) hs)
  apply le_trans (measureReal_union_le _ _)
  have h₁ := sample_tail (k := k) l (by omega) hu (by linarith)
  have h₂ := sample_tail (k := k) k le_rfl hu (by linarith)
  apply le_trans (add_le_add h₁ h₂)
  rw [show -(l:ℝ)*u^2/8 = -(k:ℝ)*u^2/16 by rw [he];ring]
  have ht' : -(k:ℝ)*u^2/8 ≤ -(k:ℝ)*u^2/16 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]
  linarith [Real.exp_le_exp.mpr ht']

def halfFailure (k l : ℕ) (u : ℝ) :=
  {x : Fin 4 → Fin k → ℝ | ∃ i, offHalf l u (x i)}

lemma half_measurable (k l : ℕ) (u : ℝ) : MeasurableSet (halfFailure k l u) :=
  measurableSet_setOfPred.mpr (Measurable.exists fun i =>
    (offHalf_measurable _ _ _).comp (measurable_pi_apply i))

lemma half_rare (hk : k = 2*l) (hpos : 0 < k) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    rareOnSimplex k (halfFailure k l u) (16*Real.exp (-(k:ℝ)*u^2/16)) := by
  let := simplex_probability k
  intro t ht
  let B := fun i : Fin 4 => {x : Fin k → ℝ | offHalf l u (t i • x)}
  let A := fun i : Fin 4 => (fun x : Fin 4 → Fin k → ℝ => x i) ⁻¹' B i
  have he : (fun x : Fin 4 → Fin k → ℝ => fun i => t i • x i) ⁻¹' halfFailure k l u =
      ⋃ i, A i := by ext; simp [A,B,halfFailure]
  rw [he]
  have hi (i : Fin 4) : (fourLaw k).real (A i) ≤ 4 * Real.exp (-(k:ℝ)*u^2/16) := by
    have hp : MeasurePreserving (fun x : Fin 4 → Fin k → ℝ => x i) (fourLaw k) (simplexLaw k) :=
      measurePreserving_eval (fun _ => simplexLaw k) i
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (hp.measure_preimage_le (B i))).trans
      (half_probability hk hpos hu hu' (ht.1 i))
  apply le_trans (measureReal_iUnion_fintype_le _)
  apply le_trans (Finset.sum_le_sum (fun i _ => hi i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num;linarith
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology ENNReal
variable {n d q r : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma prefix_restrict {x : Fin (q+1) → ℝ} {y : Fin (r+1) → ℝ} (hr : r ≤ q)
    (hy : ∀ i, y i = x (Fin.castLE (Nat.succ_le_succ hr) i)) :
    ∑ i, y i = prefixMass x (r+1) := by
  unfold prefixMass
  apply Fintype.sum_of_injective (Fin.castLE (Nat.succ_le_succ hr)) (Fin.castLE_injective _)
  · intro i hi
    split
    next h => exact (hi ⟨⟨i.val,h⟩,rfl⟩).elim
    · rfl
  · intro i
    rw [ite_eq_left (show (Fin.castLE (Nat.succ_le_succ hr) i).val < r+1 from i.isLt)]
    exact hy i

namespace Side
variable {s : Side d q} {v : Side d r}

lemma same_peak (ht : v.turn = s.turn) (hs : v.start = s.start) (m : ℕ) :
    v.peak m = s.peak m := by rw [peak,peak,ht,hs]

lemma same_valley (ht : v.turn = s.turn) (hs : v.start = s.start) (hr : r ≤ q) (i : Fin (r+1)) :
    v.valley i = s.valley (Fin.castLE (Nat.succ_le_succ hr) i) := by
  rw [valley,valley,ht]
  apply congrArg (lip s.turn)
  exact Fin.ext (by simp [idx,hs])

lemma nested_totals (ht : v.turn = s.turn) (hs : v.start = s.start) (hr : r ≤ q)
    (D : Vertex d → ℝ) :
    (∑ i, v.down D i) = prefixMass (s.down D) (r+1) ∧
    (∑ i, v.up D i) = prefixMass (s.up D) (r+1) := by
  constructor <;> apply prefix_restrict hr <;> intro i
  · rw [down_eq,down_eq,same_peak ht hs,same_valley ht hs hr];rfl
  · rw [up_eq,up_eq,same_peak ht hs,same_valley ht hs hr];rfl

lemma nested_floors (ht : v.turn = s.turn) (hs : v.start = s.start) (hr : r ≤ q)
    {D : Vertex d → ℝ} (h : s.lowFloors D) : v.lowFloors D := by
  intro i
  rw [same_peak ht hs,same_valley ht hs hr]
  apply le_trans (h _)
  gcongr

end Side

namespace Window
variable (W : Window j e q) (V : Window j e r)

include W in
lemma shorten (hr : r ≤ q) : Window j e r :=
  ⟨W.edge,by rw [show position (direction e) e = 2*anchorX e from position_even W.edge]
             exact W.room _ (by omega)⟩

lemma nested_totals (hr : r ≤ q) (D : CutArrays j) (i : Fin 4) :
    V.totals D i = prefixMass (W.increments D i) (r+1) := by
  have h₁ := Side.nested_totals (s := W.back) (v := V.back) rfl rfl hr D.2
  have h₂ := Side.nested_totals (s := W.front) (v := V.front) rfl rfl hr D.1
  fin_cases i
  · exact h₁.1
  · exact h₁.2
  · exact h₂.1
  · exact h₂.2

lemma nested_floors (hr : r ≤ q) {D : CutArrays j} (h : W.floors D) : V.floors D :=
  ⟨Side.nested_floors (s := W.front) (v := V.front) rfl rfl hr h.1,Side.nested_floors (s := W.back) (v := V.back) rfl rfl hr h.2⟩

def accurate (δ : ℝ) (D : CutArrays j) :=
  ∀ i, |W.totals D i - 2*((q+1:ℕ):ℝ)| ≤ δ*((q+1:ℕ):ℝ)

lemma accurate_good {δ : ℝ} (hδ : δ ≤ 1) {D : CutArrays j} (ha : W.accurate δ D)
    (hf : W.floors D) (hw : winsCut j e (cutInput j D)) : W.good D := by
  refine ⟨hf,fun i => ?_,?_⟩
  · obtain ⟨h₁,h₂⟩ := abs_le.mp (ha i)
    have h := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) (q+1))
    constructor <;> linarith
  · have h := loss_nonneg hw W.last
    rw [W.loss D le_rfl,rawLoss,show (2*(q+1)+1)/2 = q+1 by omega,
      show 2*(q+1)/2=q+1 by omega,prefix_full,prefix_full,prefix_full,prefix_full] at h
    exact h

lemma accurate_half (hr : q+1 = 2*(r+1)) {D : CutArrays j} {δ u : ℝ}
    (ha : W.accurate δ D) (h : W.increments D ∉ halfFailure (q+1) (r+1) u) :
    V.accurate (δ + 12*u) D := by
  intro i
  have he : ((q+1:ℕ):ℝ) = 2*((r+1:ℕ):ℝ) := by exact_mod_cast hr
  have hh : ¬offHalf (r+1) u (W.increments D i) := fun hx => h ⟨i,hx⟩
  rw [offHalf,not_lt,← W.nested_totals V (by omega)] at hh
  change |V.totals D i - W.totals D i/2| ≤ _ at hh
  have hg := ha i
  rw [he] at hg hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  obtain ⟨h₃,h₄⟩ := abs_le.mp hg
  rw [abs_le]
  constructor <;> linarith

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology ENNReal
variable {k n : ℕ}

def precisionAt (k : ℕ) := 1/rootScale k

lemma precision_pos (hk : 0 < k) : 0 < precisionAt k := by
  unfold precisionAt rootScale;positivity

lemma precision_limit : Tendsto precisionAt atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop rootScale_tendsto

lemma dyadic_tendsto : Tendsto (fun r : ℕ => 2^r : ℕ → ℕ) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

lemma dyadic_precision : Tendsto (fun r : ℕ => precisionAt (2^r)) atTop (𝓝 0) :=
  precision_limit.comp dyadic_tendsto

lemma half_cost_limit :
    ∀ᶠ k in atTop, segmentCost k (16*Real.exp (-(k:ℝ)*precisionAt k ^ 2/16)) ≤ precisionAt k := by
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 41).comp rootScale_tendsto).const_mul
    (Real.exp 16 * 16)
  rw [mul_zero] at ht
  filter_upwards [rootScale_tendsto.eventually (eventually_ge_atTop 16),
    ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with k hk he
  have hp : 0 < rootScale k := by linarith
  have hd : -(k:ℝ)*precisionAt k ^ 2/16 ≤ -rootScale k := by
    unfold precisionAt
    rw [← rootScale_pow k]
    have h : 16 ≤ rootScale k ^ 7 := hk.trans (le_self_pow₀ (by linarith) (by decide))
    have hh := mul_le_mul_of_nonneg_left h (pow_nonneg hp.le 3)
    field_simp
    linarith
  rw [segmentCost,precisionAt,le_div_iff₀ hp]
  calc
    _ ≤ Real.exp 16 * (k:ℝ)^4 * (16*Real.exp (-rootScale k)) * rootScale k := by
      gcongr;exact hd
    _ = Real.exp 16 * 16 * (rootScale k ^ 41 * Real.exp (-rootScale k)) := by
      rw [← rootScale_pow k];ring
    _ ≤ 1 := he.le

def drift (r : ℕ) := precisionAt (2^r)/(rootScale 2-1)

lemma rootScale_two : 1 < rootScale 2 := by
  unfold rootScale;apply Real.one_lt_rpow <;> norm_num

lemma drift_pos (r : ℕ) : 0 < drift r :=
  div_pos (precision_pos (by positivity)) (sub_pos.mpr rootScale_two)

lemma drift_limit : Tendsto drift atTop (𝓝 0) := by
  simpa [drift] using! dyadic_precision.div_const (rootScale 2-1)

lemma drift_step (r : ℕ) : drift r = drift (r+1) + precisionAt (2^(r+1)) := by
  have hb := rootScale_two
  have hp : 0 < rootScale 2 := by linarith
  have hm : 0 < rootScale (2^r) := by unfold rootScale;positivity
  have ht : rootScale (2^(r+1)) = rootScale (2^r)*rootScale 2 := by
    unfold rootScale
    rw [pow_succ,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  unfold drift precisionAt
  rw [ht]
  field_simp
  ring
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology ENNReal
variable {n k r q : ℕ} {δ : ℝ} {j : Fin (2*n)} {z : CutArrays j}

def healthy (j : Fin (2*n)) (k : ℕ) (δ : ℝ) (z : CutArrays j) :=
  0 < j.val ∧ 0 < rearDepth j ∧ ∃ W : Window j (picked j z) (k-1),
    W.floors (cutData j z) ∧ W.accurate δ (cutData j z)

lemma healthy_mono {δ' : ℝ} (h : healthy j k δ z) (hle : δ ≤ δ') : healthy j k δ' z := by
  obtain ⟨hd,hr,W,hf,ha⟩ := h
  exact ⟨hd,hr,W,hf,fun i => (ha i).trans (by gcongr)⟩

def meanRisk (n k : ℕ) (δ : ℝ) := cutRisk n fun j => {z | ¬healthy j k δ z}

lemma meanRisk_anti (n k : ℕ) : Antitone (meanRisk n k) := by
  intro a b hab
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2*n)
  refine Finset.sum_le_sum fun j _ => measureReal_mono ?_
  exact fun _ hz ha => hz (healthy_mono ha hab)

lemma health_step (hk : q+1 = 2*(r+1)) (hδ : δ ≤ 1) {u : ℝ}
    (h : healthy j (q+1) δ z)
    (he : z ∉ selectedFailure j q (halfFailure (q+1) (r+1) u)) :
    healthy j (r+1) (δ+12*u) z := by
  obtain ⟨hd,hr,W,hf,ha⟩ := h
  have hw : winsCut j (picked j z) (cutInput j (cutData j z)) := by
    rw [cutInput_data];exact winsCut_picked _ _
  have hg := W.accurate_good hδ ha hf hw
  have V := W.shorten (show r ≤ q by omega)
  exact ⟨hd,hr,V,W.nested_floors V (by omega) hf,W.accurate_half V hk ha
    (fun h' => he ⟨W,hg,h'⟩)⟩

lemma half_risk (hn : 0 < n) (hk : q+1 = 2*(r+1)) (hq : 4 ≤ q+1) (hδ : δ ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    meanRisk n (r+1) (δ+12*u) ≤ meanRisk n (q+1) δ +
      segmentCost (q+1) (16*Real.exp (-((q+1:ℕ):ℝ)*u^2/16)) := by
  apply cutRisk_add_cost hn
  intro j
  by_cases hj : 0 < j.val ∧ 0 < rearDepth j
  · have hs : {z | ¬healthy j (r+1) (δ+12*u) z} ⊆
        {z | ¬healthy j (q+1) δ z} ∪ selectedFailure j q (halfFailure (q+1) (r+1) u) :=
      fun _ h => or_iff_not_imp_right.mpr fun h' hg => h (health_step hk hδ hg h')
    apply le_trans (measureReal_mono hs)
    apply le_trans (measureReal_union_le _ _)
    exact add_le_add le_rfl (cutPenalty hj.1 hj.2 hq (half_measurable _ _ u) (by positivity)
      (half_rare hk (by omega) hu hu'))
  · have he : {z | ¬healthy j (q+1) δ z} = univ :=
      eq_univ_of_forall fun _ h => hj ⟨h.1,h.2.1⟩
    rw [he,probReal_univ]
    exact measureReal_le_one.trans (le_add_of_nonneg_right (by unfold segmentCost;positivity))

lemma dyadic_step (hδ : δ < 1) :
    ∀ᶠ i : ℕ in atTop, ∀ n : ℕ, 0 < n →
      meanRisk n (2^i) (δ+12*drift i) + drift (i+1) ≤
        meanRisk n (2^(i+1)) (δ+12*drift (i+1)) + drift i := by
  have ht := dyadic_tendsto.comp (tendsto_add_atTop_nat 1)
  have ht' : Tendsto (fun i : ℕ => δ+12*drift (i+1)) atTop (𝓝 δ) := by
    simpa using ((drift_limit.comp (tendsto_add_atTop_nat 1)).const_mul 12).const_add δ
  filter_upwards [ht.eventually half_cost_limit,ht.eventually (eventually_ge_atTop 4),
    (precision_limit.comp ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ht'.eventually (gt_mem_nhds hδ)] with i hi hk hu hδ' n hn
  change 4 ≤ 2^(i+1) at hk
  change precisionAt (2^(i+1)) < 1/2 at hu
  have hL : 0 < (2:ℕ)^i := by positivity
  have he : 2^(i+1)-1+1 = 2*(2^i-1+1) := by rw [pow_succ];omega
  have h := half_risk hn he (by omega) hδ'.le (precision_pos (by positivity)).le hu.le
  rw [Nat.sub_add_cancel hL,Nat.sub_add_cancel (by omega)] at h
  have h' := h.trans (add_le_add le_rfl hi)
  rw [drift_step i,mul_add,← add_assoc δ]
  dsimp only [Function.comp] at h'
  linarith

lemma descent (hδ : δ < 1) :
    ∀ᶠ i : ℕ in atTop, ∀ m, i ≤ m → ∀ n : ℕ, 0 < n →
      meanRisk n (2^i) (δ+12*drift i) ≤ meanRisk n (2^m) δ + drift i := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (dyadic_step hδ)
  filter_upwards [eventually_ge_atTop b] with i hi m hm n hn
  have ht : meanRisk n (2^i) (δ+12*drift i) + drift m ≤
      meanRisk n (2^m) (δ+12*drift m) + drift i := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => linarith [hb m (hi.trans hm) n hn]
  linarith [meanRisk_anti n (2^m) (le_add_of_nonneg_right
    (show 0 ≤ 12*drift m from mul_nonneg (by norm_num) (drift_pos _).le) : δ ≤ _),drift_pos m]
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
variable {n d q : ℕ}

namespace Side
variable (s : Side d q)

def runIdx (b : Bool) (i : Fin (q+1)) : Fin d :=
  if b then (s.idx i).rev else s.idx i

def runBounds (b : Bool) : Vertex d :=
  if b then (⟨d-s.start,by omega⟩,⟨d-s.start+(q+1),by have := s.lower;have := s.upper;omega⟩)
  else (⟨s.start-(q+1),by have := s.upper;omega⟩,⟨s.start,by have := s.upper;omega⟩)

lemma run_injective (b : Bool) : Function.Injective (s.runIdx b) := by
  intro i j h
  have hl := s.lower
  have hu := s.upper
  have he := congrArg Fin.val h
  apply Fin.ext
  cases b <;> simp only [runIdx,idx,Fin.val_rev,ite_true,Bool.false_eq_true,ite_false] at he <;> omega

lemma run_image (b : Bool) : Finset.univ.image (s.runIdx b) = indexRun (s.runBounds b) := by
  have hl := s.lower
  have hu := s.upper
  ext j
  rw [Finset.mem_image,indexRun,Finset.mem_filter]
  cases b <;> simp only [runBounds,runIdx,idx,Finset.mem_univ,true_and,Fin.ext_iff,
    Fin.val_rev,Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · rintro ⟨i,hi⟩;omega
    · rintro ⟨hx,hy⟩;refine ⟨⟨s.start-j.val-1,by omega⟩,?_⟩;dsimp;omega
  · constructor
    · rintro ⟨i,hi⟩;omega
    · rintro ⟨hx,hy⟩;refine ⟨⟨j.val+s.start-d,by omega⟩,?_⟩;dsimp;omega

lemma run_centered (hn : 100 ≤ meso n) (hp : central n (s.peak 0))
    (hq : q+1 < width n) (b : Bool) : centeredRun n (indexRun (s.runBounds b)) := by
  rw [← s.run_image]
  intro j hj
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  have hl := (rotate_level s.turn (s.peak 0)).trans (s.peak_level _)
  have hs := sector_centered hn hl (central_rotate hp s.turn) 0
  rw [s.peak_coord,Nat.sub_zero] at hs
  have h := hs (s.idx i) (by
    have := s.lower
    rw [sector,Finset.mem_filter]
    simp only [marked,idx,Finset.mem_univ,true_and]
    omega)
  cases b
  · exact h
  · simpa only [runIdx,ite_true,Fin.rev_rev,abs_sub_comm] using h

lemma run_estimate (hn : 100 ≤ meso n) (hp : central n (s.peak 0))
    (hq : q+1 < width n) (hk : ((q+1:ℕ):ℝ) ≤ meso n ^ 3)
    {w : Vertex d → ℝ} (hw : rootRegular n w) (b c : Bool) :
    |(∑ i, fall c (boundaryData w) (s.runIdx b i)) - 2*((q+1:ℕ):ℝ)| ≤
      8*((q+1:ℕ):ℝ)*tiltSize n + meso n ^ 2 := by
  have h := (hw (s.runBounds b) (s.run_centered hn hp hq b)).2
  rw [← s.run_image,Finset.card_image_of_injective _ (s.run_injective b),
    Finset.card_univ,Fintype.card_fin] at h
  have he := h (by linarith [Nat.cast_nonneg (α := ℝ) (q+1)])
  unfold slopeTest at he
  simp only [Finset.sum_image (s.run_injective b).injOn,
    Finset.card_image_of_injective _ (s.run_injective b),Finset.card_univ,Fintype.card_fin] at he
  cases c
  · simpa only [fall_passage,Bool.false_eq_true,ite_false] using he.1
  · simpa only [fall_passage,ite_true] using he.2

lemma down_fall (D : Vertex d → ℝ) (i : Fin (q+1)) :
    s.down D i = fall s.turn D (s.runIdx false i) := by
  rw [down_eq,s.valley_left];rfl

lemma up_fall (D : Vertex d → ℝ) (i : Fin (q+1)) :
    s.up D i = fall (!s.turn) D (s.runIdx true i) := by
  rw [up_eq,s.valley_right]
  simp only [valley,runIdx,ite_true,fall,inward,lip,outward,Fin.rev_rev]
  cases s.turn <;> rfl

def initialError (n : ℕ) := 8*tiltSize n + 2/meso n

def startMean (n : ℕ) (x : Fin (q+1) → ℝ) :=
  |(∑ i, x i) - 2*((q+1:ℕ):ℝ)| ≤ initialError n * ((q+1:ℕ):ℝ)

lemma start_estimate (hn : 100 ≤ meso n) (hp : central n (s.peak 0))
    (hk : ((q+1:ℕ):ℝ) ≤ meso n ^ 3) (hk' : meso n ^ 3 ≤ 2*((q+1:ℕ):ℝ))
    {w : Vertex d → ℝ} (hw : rootRegular n w) :
    startMean n (s.down (boundaryData w)) ∧ startMean n (s.up (boundaryData w)) := by
  have hh : 0 < meso n := by linarith
  have he : meso n ^ 2 ≤ 2/meso n * ((q+1:ℕ):ℝ) := by field_simp;linarith
  have hu := s.run_estimate hn hp (lift_length hn hk).1 hk hw
  simp only [startMean,down_fall,up_fall,initialError]
  exact ⟨(hu false s.turn).trans (by linarith),(hu true (!s.turn)).trans (by linarith)⟩

end Side
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
variable {n d q : ℕ} {j : Fin (2*n)} {z : CutArrays j}

lemma initialError_limit : Tendsto Side.initialError atTop (𝓝 0) := by
  have hm : Tendsto (fun n => tiltSize n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 5 ≠ 0)).comp meso_tendsto)
  have ht : Tendsto (fun n => 2/meso n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop meso_tendsto
  simpa using! (hm.const_mul 8).add ht

namespace Side
variable (s : Side d q)

lemma valley_radius (i : Fin (q+1)) :
    (s.peak 0).1.val ≤ (s.valley i).1.val + (q+1) ∧
    (s.peak 0).2.val ≤ (s.valley i).2.val + (q+1) := by
  have hp := s.peak_level 0
  have hv := s.valley_level i
  have hx := s.peak_coord 0
  have hy := s.valley_coord i
  have := s.lower
  unfold level at hp hv
  by_cases h : s.turn = true <;>
    simp only [rotate,h,Bool.false_eq_true,ite_true,ite_false,Prod.fst_swap] at hx hy <;> omega

lemma start_floor {D : Vertex d → ℝ} (hc : Clearance (s.peak 0) (q+1) (100*((q+1:ℕ):ℝ)) D)
    (hd : ValidDual D) (hm : startMean n (s.up D)) (hn : initialError n ≤ 1) : s.lowFloors D := by
  intro i
  obtain ⟨hx,hy⟩ := s.valley_radius i
  have h := hc _ (s.valley_level i) hx hy
  obtain ⟨h₁,h₂⟩ := s.increments_nonneg hd
  have hv := (s.valley_bounds h₁ h₂ i).2
  have hk := Nat.cast_nonneg (α := ℝ) (q+1)
  linarith [(abs_le.mp hm).2,mul_le_mul_of_nonneg_right hn hk]

end Side

lemma root_window (h : rootGood j z) (hq : q+1 ≤ width n) :
    Window j (picked j z) q := by
  have he : picked j z ∈ edges j := edge_mem (winner_mem _) _
  have hr := (h.2.2.1 (direction (picked j z))).2
  have hs := position_bounds he (direction (picked j z))
  refine ⟨he,?_⟩
  unfold inChain at *
  omega

lemma start_healthy (hn : 100 ≤ meso n) (hs : Side.initialError n ≤ 1)
    (hk : ((q+1:ℕ):ℝ) ≤ meso n ^ 3) (hk' : meso n ^ 3 ≤ 2*((q+1:ℕ):ℝ))
    (h : rootGood j z) (hc : z ∈ bothCleared j (q+1) (100*((q+1:ℕ):ℝ)))
    (hf : ∀ v, 0 ≤ z.1 v) (hb : ∀ v, 0 ≤ z.2 v) :
    healthy j (q+1) (Side.initialError n) z := by
  have hp : 0 < meso n := by linarith
  have hd : 0 < j.val := by exact_mod_cast ((show 0 < meso n ^ 97 by positivity).trans_le h.1.1)
  have hr : 0 < rearDepth j := by exact_mod_cast ((show 0 < meso n ^ 97 by positivity).trans_le h.1.2)
  have W := root_window h (lift_length hn hk).1.le
  have h₁ := W.front.start_estimate hn (W.center.1 ▸ (central_picked h).1) hk hk' h.2.2.2.1
  have h₂ := W.back.start_estimate hn (W.center.2 ▸ (central_picked h).2) hk hk' h.2.2.2.2
  obtain ⟨hc₁,hc₂⟩ := hc
  rw [W.center.1,cleared] at hc₁
  rw [W.center.2,cleared] at hc₂
  refine ⟨hd,hr,W,⟨W.front.start_floor hc₁ ((dualWeights_nonneg hd _).mp
    (by simpa only [cutData,weights_boundary] using hf)) h₁.2 hs,W.back.start_floor hc₂
      ((dualWeights_nonneg hr _).mp (by simpa only [cutData,weights_boundary] using hb)) h₂.2 hs⟩,?_⟩
  intro i
  fin_cases i
  · exact h₂.1
  · exact h₂.2
  · exact h₁.1
  · exact h₁.2

lemma start_risk (hn : 100 ≤ meso n) (hs : Side.initialError n ≤ 1)
    (hk : ((q+1:ℕ):ℝ) ≤ meso n ^ 3) (hk' : meso n ^ 3 ≤ 2*((q+1:ℕ):ℝ)) :
    meanRisk n (q+1) (Side.initialError n) ≤
      cutRisk n (fun j => {z | ¬rootGood j z}) +
      cutRisk n (fun j => (bothCleared j (q+1) (100*((q+1:ℕ):ℝ)))ᶜ) := by
  unfold meanRisk cutRisk
  rw [← add_div,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (measureReal_union_le _ _)
  have hf : MeasurePreserving Prod.fst (cutLaw j) (grid j.val) := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (cutLaw j) (grid (rearDepth j)) := measurePreserving_snd
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [hf.quasiMeasurePreserving.ae (grid_nonneg _),
    hg.quasiMeasurePreserving.ae (grid_nonneg _)] with z hz₁ hz₂ h
  exact or_iff_not_imp_left.mpr fun h' hc =>
    h (start_healthy hn hs hk hk' (not_not.mp h') hc hz₁ hz₂)
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology

def topIndex (n : ℕ) := Nat.log 2 ⌊meso n ^ 3⌋₊

lemma topIndex_limit : Tendsto topIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have he := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp meso_tendsto
  filter_upwards [he.eventually (eventually_ge_atTop ((2^b:ℕ):ℝ))] with n hn
  exact Nat.le_log_of_pow_le (by decide) (Nat.le_floor hn)

lemma top_length {n : ℕ} (hn : 100 ≤ meso n) :
    ((2^topIndex n:ℕ):ℝ) ≤ meso n ^ 3 ∧ meso n ^ 3 ≤ 2*((2^topIndex n:ℕ):ℝ) := by
  have h : 1 ≤ meso n ^ 3 := one_le_pow₀ (by linarith)
  have hf : 1 ≤ ⌊meso n ^ 3⌋₊ := Nat.le_floor (by simpa)
  constructor
  · exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : ⌊meso n ^ 3⌋₊ ≠ 0))).trans
      (Nat.floor_le (by linarith))
  · have hl : ⌊meso n ^ 3⌋₊ + 1 ≤ 2 * 2^topIndex n := by
      rw [mul_comm,← pow_succ];exact Nat.lt_pow_succ_log_self (by decide) _
    have he : (⌊meso n ^ 3⌋₊:ℝ) + 1 ≤ 2*((2^topIndex n:ℕ):ℝ) := by exact_mod_cast hl
    exact (Nat.lt_floor_add_one _).le.trans he

lemma top_risk {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => meanRisk n (2^topIndex n) δ) atTop (𝓝 0) := by
  have hr := meso_tendsto.eventually (eventually_ge_atTop 100)
  have hs := rootSlack (fun n => 2^topIndex n) (hr.mono fun _ hn => (top_length hn).1)
  have ht := rootSlopes.add hs
  rw [add_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => cutRisk_nonneg _) ?_ ht
  filter_upwards [hr,initialError_limit.eventually (gt_mem_nhds (lt_min one_pos hδ))]
    with n hn he
  obtain ⟨hs,hd⟩ := lt_min_iff.mp he
  apply le_trans (meanRisk_anti _ _ hd.le)
  obtain ⟨h₁,h₂⟩ := top_length hn
  generalize hk : (2:ℕ)^topIndex n = k at h₁ h₂ ⊢
  cases k with
  | zero => exact (ne_of_gt (by positivity : 0 < (2:ℕ)^topIndex n) hk).elim
  | succ q => exact start_risk hn hs.le h₁ h₂

/-- In dyadic order the mean of each of the four increment lists at the
selected edge converges to two, with the floor tests holding simultaneously. -/
lemma meanDescent {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, meanRisk n (2^i) δ < ε := by
  let b := min (δ/2) (1/2)
  have h₀ : 0 < b := lt_min (by positivity) (by norm_num)
  have h₁ : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h₂ : b ≤ δ/2 := min_le_left _ _
  filter_upwards [descent h₁,drift_limit.eventually (gt_mem_nhds
    (show (0:ℝ) < min (δ/24) (ε/2) by positivity))] with i hi hd
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd
  filter_upwards [eventually_gt_atTop 0,topIndex_limit.eventually (eventually_ge_atTop i),
    (top_risk h₀).eventually (gt_mem_nhds (half_pos hε))] with n hn hx ht
  exact lt_of_le_of_lt ((meanRisk_anti n (2^i) (by linarith : b+12*drift i ≤ δ)).trans
    (hi _ hx n hn)) (by linarith)
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {k l : ℕ}

lemma min_exp_pair :
    MeasurePreserving (fun z : ℝ × ℝ => min z.1 z.2)
      ((expMeasure 1).prod (expMeasure 1)) (expMeasure 2) := by
  have h₁ := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have h₂ := isProbabilityMeasure_expMeasure (show (0:ℝ) < 2 by norm_num)
  have hm : Measurable (fun z : ℝ × ℝ => min z.1 z.2) := measurable_fst.min measurable_snd
  refine ⟨hm,Measure.ext_of_Iic _ _ fun a => ?_⟩
  have he : (fun z : ℝ × ℝ => min z.1 z.2) ⁻¹' Iic a = (Ioi a ×ˢ Ioi a)ᶜ := by
    ext; simp [min_le_iff,imp_iff_not_or]
  rw [Measure.map_apply hm measurableSet_Iic,he,← ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top _ _) (measure_ne_top _ _)]
  change Measure.real _ _ = Measure.real _ _
  rw [probReal_compl_eq_one_sub (measurableSet_Ioi.prod measurableSet_Ioi),
    ← cdf_eq_real,cdf_expMeasure_eq (by norm_num : (0:ℝ)<2)]
  have ht : ((expMeasure 1).prod (expMeasure 1)).real (Ioi a ×ˢ Ioi a) =
      (expMeasure 1).real (Ioi a) * (expMeasure 1).real (Ioi a) := by
    rw [Measure.real,Measure.prod_prod,ENNReal.toReal_mul];rfl
  rw [ht,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real,cdf_expMeasure_eq zero_lt_one,one_mul]
  split
  · rw [show -(2*a) = -a + -a by ring,Real.exp_add];ring
  · ring

lemma sample_nonnegative (k : ℕ) : ∀ᵐ x ∂samples k, 0 ≤ x := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have h : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
    apply ae_iff.mpr
    apply measure_mono_null (t := Iic 0)
    · exact fun _ h => (not_le.mp h).le
    · rw [← ofReal_cdf,cdf_expMeasure_eq zero_lt_one]; simp
  exact ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ => expMeasure 1) i).quasiMeasurePreserving.ae h

structure Pairing (k l : ℕ) where
  left : Fin 4
  right : Fin 4
  distinct : left ≠ right
  first : Fin l ↪ Fin k
  second : Fin l ↪ Fin k

namespace Pairing
variable (P : Pairing k l)

def paired (x : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin l) :=
  min (x.1 (P.first i)) (x.2 (P.second i))

lemma paired_law : MeasurePreserving P.paired ((samples k).prod (samples k))
    (Measure.pi fun _ : Fin l => expMeasure 2) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have hp' := isProbabilityMeasure_expMeasure (show (0:ℝ) < 2 by norm_num)
  have h₁ := (iid_restrict P.first P.first.injective).prod (iid_restrict P.second P.second.injective)
  have h₂ := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin l)
    (fun _ => expMeasure 1) (fun _ => expMeasure 1)).symm _
  have h₃ := measurePreserving_pi (fun _ : Fin l => (expMeasure 1).prod (expMeasure 1))
    (fun _ => expMeasure 2) (f := fun _ z => min z.1 z.2) (fun _ => min_exp_pair)
  exact h₃.comp (h₂.comp h₁)

def statistic (x : Fin 4 → Fin k → ℝ) := ∑ i, P.paired (x P.left,x P.right) i

lemma two_groups : MeasurePreserving (fun x : Fin 4 → Fin k → ℝ => (x P.left,x P.right))
    (fourLaw k) ((simplexLaw k).prod (simplexLaw k)) := by
  let := simplex_probability k
  let f : Fin 2 → Fin 4 := ![P.left,P.right]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,P.distinct,P.distinct.symm]
  let : Fintype (Set.range f) := Subtype.fintype (fun i => i ∈ Set.range f)
  let e := Equiv.ofInjective f hf
  have hs := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 4 => simplexLaw k)
    (fun i => i ∈ Set.range f)
  have he := measurePreserving_arrowCongr' (fun _ : Fin 2 => simplexLaw k)
    (fun _ : Set.range f => simplexLaw k) e (MeasurableEquiv.refl _)
    (fun _ => MeasurePreserving.id _)
  exact (measurePreserving_finTwoArrow (simplexLaw k)).comp
    ((he.symm _).comp (measurePreserving_fst.comp hs))

lemma minimum_tail {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((samples k).prod (samples k)).real
      {x | l*u/2 ≤ |(∑ i, P.paired x i) - l/2|} ≤ 2*Real.exp (-(l:ℝ)*u^2/8) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 2 by norm_num)
  let B := {w : Fin l → ℝ | l*u/2 ≤ |(∑ i, w i) - l/2|}
  have ht := relative_tail (fun _ : Fin l => (show (0:ℝ) < 2 by norm_num)) Finset.univ
    (by norm_num : (0:ℝ) < 2) (fun _ _ => rfl) hu hu'
  have he (w : Fin l → ℝ) : centered (fun _ => 2) Finset.univ w = (∑ i, w i) - l/2 := by
    rw [centered,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul];ring
  simp only [Finset.card_univ,Fintype.card_fin,he] at ht
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (P.paired_law.measure_preimage_le B)).trans ht

end Pairing
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {k l : ℕ} {u : ℝ}

def typicalSum (u : ℝ) (x : Fin k → ℝ) := |(∑ i, x i) - k| ≤ k*u

lemma typical_total (hk : 0 < k) (hu : u ≤ 1/4) {x : Fin k → ℝ}
    (h : typicalSum u x) : 0 < ∑ i, x i := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  nlinarith [(abs_le.mp h).1]

lemma typical_sum_scaled (hk : 0 < k) (hu : u ≤ 1/4) {x : Fin k → ℝ}
    (h : typicalSum u x) (t : ℝ) : (∑ i, (t • unitVector x) i) = t := by
  rw [unitVector,smul_smul]
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,mul_assoc,
    inv_mul_cancel₀ (typical_total hk hu h).ne',mul_one]

lemma typical_scale_bounds (hk : 0 < k) (hu : u ≤ 1/4) (hu' : 0 ≤ u) {x : Fin k → ℝ}
    (h : typicalSum u x) {t : ℝ} (ht : |t - 2*k| ≤ u*k) :
    2-4*u ≤ t/(∑ i, x i) ∧ t/(∑ i, x i) ≤ 2+4*u := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp ht
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have hp := typical_total hk hu h
  have he : (k:ℝ)*u*(1-4*u) ≥ 0 := mul_nonneg (by positivity) (by linarith)
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show ∑ i, x i ≤ k+k*u by linarith) (by linarith : 0 ≤ 2-4*u),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hu',mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]
  · linarith [mul_le_mul_of_nonneg_left (show k-k*u ≤ ∑ i, x i by linarith) (by linarith : 0 ≤ 2+4*u)]

namespace Pairing
variable (P : Pairing k l)

def unusual (u : ℝ) := {x : Fin 4 → Fin k → ℝ |
  |(∑ i, x P.left i) - 2*k| ≤ u*k ∧ |(∑ i, x P.right i) - 2*k| ≤ u*k ∧
    4*u*l < |P.statistic x - l|}

lemma unusual_measurable (u : ℝ) : MeasurableSet (P.unusual u) := by
  unfold unusual statistic paired
  have hm (j : Fin 4) : Measurable fun x : Fin 4 → Fin k → ℝ => |(∑ i, x j i)-2*k| := by fun_prop
  have ht : Measurable fun x : Fin 4 → Fin k → ℝ => |P.statistic x - l| := by
    unfold statistic paired;fun_prop
  exact (measurableSet_le (hm _) measurable_const).inter
    ((measurableSet_le (hm _) measurable_const).inter (measurableSet_lt measurable_const ht))

lemma scaled_minima (hk : 0 < k) (hu : u ≤ 1/4) (hu' : 0 ≤ u)
    {x y : Fin k → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : typicalSum u x) (hy' : typicalSum u y)
    (hm : |(∑ i, P.paired (x,y) i) - l/2| ≤ l*u/2)
    {a b : ℝ} (ha : |a - 2*k| ≤ u*k) (hb : |b - 2*k| ≤ u*k) :
    |(∑ i, P.paired (a • unitVector x,b • unitVector y) i) - l| ≤ 4*u*l := by
  obtain ⟨ha₁,ha₂⟩ := typical_scale_bounds hk hu hu' hx' ha
  obtain ⟨hb₁,hb₂⟩ := typical_scale_bounds hk hu hu' hy' hb
  have hl : 0 ≤ 2-4*u := by linarith
  have ht : 0 ≤ 2+4*u := by positivity
  have h₁ : (2-4*u) * (∑ i, P.paired (x,y) i) ≤ ∑ i, P.paired (a • unitVector x,b • unitVector y) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [paired,unitVector,← mul_assoc,Pi.smul_apply,smul_eq_mul,← div_eq_mul_inv,
      mul_min_of_nonneg _ _ hl]
    exact min_le_min (mul_le_mul_of_nonneg_right ha₁ (hx _)) (mul_le_mul_of_nonneg_right hb₁ (hy _))
  have h₂ : (∑ i, P.paired (a • unitVector x,b • unitVector y) i) ≤
      (2+4*u) * (∑ i, P.paired (x,y) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [paired,unitVector,← mul_assoc,Pi.smul_apply,smul_eq_mul,← div_eq_mul_inv,
      mul_min_of_nonneg _ _ ht]
    exact min_le_min (mul_le_mul_of_nonneg_right ha₂ (hx _)) (mul_le_mul_of_nonneg_right hb₂ (hy _))
  obtain ⟨h₃,h₄⟩ := abs_le.mp hm
  have h₅ := mul_nonneg (show 0 ≤ (l:ℝ)*u by positivity) (show 0 ≤ 1-2*u by linarith)
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₃ hl,mul_nonneg (show 0 ≤ (l:ℝ) by positivity) (sq_nonneg u)]
  · linarith [mul_le_mul_of_nonneg_left h₄ ht]

end Pairing
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {k l : ℕ} {u : ℝ}

lemma atypical_sum (k : ℕ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (samples k).real {x | ¬typicalSum u x} ≤ 2*Real.exp (-(k:ℝ)*u^2/8) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  apply le_trans _ (sample_tail k le_rfl hu hu')
  refine measureReal_mono ?_
  intro x hx
  rw [mem_ofPred,prefix_full]
  exact (lt_of_not_ge hx).le

namespace Pairing
variable (P : Pairing k l)

def badSamples (u : ℝ) := {z : (Fin k → ℝ) × (Fin k → ℝ) |
    ¬typicalSum u z.1 ∨ ¬typicalSum u z.2 ∨ l*u/2 ≤ |(∑ i, P.paired z i) - l/2|}

lemma bad_tail (hk : k = 2*l) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((samples k).prod (samples k)).real (P.badSamples u) ≤
      6*Real.exp (-(k:ℝ)*u^2/16) := by
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  let B := {x : Fin k → ℝ | ¬typicalSum u x}
  have hf : MeasurePreserving Prod.fst ((samples k).prod (samples k)) (samples k) :=
    measurePreserving_fst
  have hg : MeasurePreserving Prod.snd ((samples k).prod (samples k)) (samples k) :=
    measurePreserving_snd
  have h₁ := (ENNReal.toReal_mono (measure_ne_top _ _) (hf.measure_preimage_le B)).trans
    (atypical_sum k hu hu')
  have h₂ := (ENNReal.toReal_mono (measure_ne_top _ _) (hg.measure_preimage_le B)).trans
    (atypical_sum k hu hu')
  have h₃ := P.minimum_tail hu hu'
  apply le_trans (measureReal_union_le (Prod.fst ⁻¹' B)
    (Prod.snd ⁻¹' B ∪ {z | l*u/2 ≤ |(∑ i, P.paired z i) - l/2|}))
  apply le_trans (add_le_add h₁ ((measureReal_union_le _ _).trans (add_le_add h₂ h₃)))
  have he : (k:ℝ) = 2*l := by exact_mod_cast hk
  rw [show -(l:ℝ)*u^2/8 = -(k:ℝ)*u^2/16 by rw [he];ring]
  have ht : -(k:ℝ)*u^2/8 ≤ -(k:ℝ)*u^2/16 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg u)]
  linarith [Real.exp_le_exp.mpr ht]

def pairTest (a b u : ℝ) := {z : (Fin k → ℝ) × (Fin k → ℝ) |
  |(∑ i, (a • z.1) i) - 2*k| ≤ u*k ∧ |(∑ i, (b • z.2) i) - 2*k| ≤ u*k ∧
    4*u*l < |(∑ i, P.paired (a • z.1,b • z.2) i) - l|}

lemma pairTest_measurable (a b u : ℝ) : MeasurableSet (P.pairTest a b u) := by
  have h₁ : Measurable fun z : (Fin k → ℝ) × (Fin k → ℝ) =>
      |(∑ i, (a • z.1) i) - 2*k| := by fun_prop
  have h₂ : Measurable fun z : (Fin k → ℝ) × (Fin k → ℝ) =>
      |(∑ i, (b • z.2) i) - 2*k| := by fun_prop
  have h₃ : Measurable fun z : (Fin k → ℝ) × (Fin k → ℝ) =>
      |(∑ i, P.paired (a • z.1,b • z.2) i) - l| := by unfold paired;fun_prop
  exact (measurableSet_le h₁ measurable_const).inter
    ((measurableSet_le h₂ measurable_const).inter (measurableSet_lt measurable_const h₃))

lemma unusual_rare (hk : k = 2*l) (hpos : 0 < k) (hu : 0 ≤ u) (hu' : u ≤ 1/4) :
    rareOnSimplex k (P.unusual u) (6*Real.exp (-(k:ℝ)*u^2/16)) := by
  let := simplex_probability k
  intro t _
  have hp := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  let B := P.pairTest (t P.left) (t P.right) u
  apply le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (P.two_groups.measure_preimage_le B))
  have h := (unit_preserves k).prod (unit_preserves k)
  rw [← h.measure_preimage (P.pairTest_measurable _ _ _).nullMeasurableSet]
  apply le_trans _ (P.bad_tail hk hu (by linarith))
  have hf : MeasurePreserving Prod.fst ((samples k).prod (samples k)) (samples k) :=
    measurePreserving_fst
  have hg : MeasurePreserving Prod.snd ((samples k).prod (samples k)) (samples k) :=
    measurePreserving_snd
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [hf.quasiMeasurePreserving.ae (sample_nonnegative k),
    hg.quasiMeasurePreserving.ae (sample_nonnegative k)] with z hx hy hz
  obtain ⟨ha,hb,ht⟩ := hz
  by_contra hn
  change ¬ (¬typicalSum u z.1 ∨ ¬typicalSum u z.2 ∨ _) at hn
  push Not at hn
  simp only [Prod.map_fst,Prod.map_snd,typical_sum_scaled hpos hu' hn.1,
    typical_sum_scaled hpos hu' hn.2.1] at ha hb
  exact ht.not_ge (P.scaled_minima hpos hu' hu hx hy hn.1 hn.2.1 hn.2.2.le ha hb)

end Pairing
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n q l : ℕ} {u : ℝ} {j : Fin (2*n)}

def pairedGood (P : Pairing (q+1) l) (δ : ℝ) (j : Fin (2*n)) (z : CutArrays j) :=
  ∃ W : Window j (picked j z) q, W.good (cutData j z) ∧
    |P.statistic (W.increments (cutData j z)) - l| ≤ δ*l

lemma Pairing.failure_bound (P : Pairing (q+1) l) (hk : q+1=2*l) (hq : 4 ≤ q+1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) {δ : ℝ} (hδ : 4*u ≤ δ) (j : Fin (2*n)) :
    (cutLaw j).real {z | ¬pairedGood P δ j z} ≤ (cutLaw j).real {z | ¬healthy j (q+1) u z} +
      segmentCost (q+1) (6*Real.exp (-((q+1:ℕ):ℝ)*u^2/16)) := by
  by_cases hj : 0 < j.val ∧ 0 < rearDepth j
  · have hs : {z | ¬pairedGood P δ j z} ⊆ {z | ¬healthy j (q+1) u z} ∪
        selectedFailure j q (P.unusual u) := by
      intro z hz
      apply or_iff_not_imp_left.mpr
      intro h
      obtain ⟨_,_,W,hf,ha⟩ := (not_not.mp h : healthy j (q+1) u z)
      have hw : winsCut j (picked j z) (cutInput j (cutData j z)) := by
        rw [cutInput_data];exact winsCut_picked _ _
      have hg := W.accurate_good (by linarith) ha hf hw
      refine ⟨W,hg,ha _,ha _,?_⟩
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg l))
      exact lt_of_not_ge (fun h' => hz ⟨W,hg,h'⟩)
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ?_)
    exact add_le_add le_rfl (cutPenalty hj.1 hj.2 hq (P.unusual_measurable u)
      (by positivity) (P.unusual_rare hk (by omega) hu hu'))
  · have he : {z | ¬healthy j (q+1) u z} = univ :=
      eq_univ_of_forall fun _ h => hj ⟨h.1,h.2.1⟩
    rw [he,probReal_univ]
    exact measureReal_le_one.trans (le_add_of_nonneg_right (by unfold segmentCost;positivity))

lemma pair_cost {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ q l, q+1 = 2^i → q+1 = 2*l →
      ∀ P : Pairing (q+1) l, cutRisk n (fun j => {z | ¬pairedGood P δ j z}) < ε := by
  let u := min (δ/4) (1/4)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have hu' : u ≤ 1/4 := min_le_right _ _
  have hd : 4*u ≤ δ := by linarith [show u ≤ δ/4 from min_le_left _ _]
  filter_upwards [meanDescent hu (half_pos hε),dyadic_tendsto.eventually half_cost_limit,
    dyadic_tendsto.eventually (eventually_ge_atTop 4),
    dyadic_precision.eventually (gt_mem_nhds (lt_min hu (half_pos hε)))] with i hm hc hk he
  obtain ⟨ht,ht'⟩ := lt_min_iff.mp he
  filter_upwards [hm,eventually_gt_atTop 0] with n hn hn' q l hq hl P
  apply lt_of_le_of_lt (cutRisk_add_cost hn' (P.failure_bound hl (hq.symm ▸ hk) hu.le hu' hd))
  change meanRisk n (q+1) u + _ < ε
  rw [hq]
  have hb : segmentCost (2^i) (6*Real.exp (-((2^i:ℕ):ℝ)*u^2/16)) ≤ precisionAt (2^i) := by
    apply le_trans _ hc
    unfold segmentCost
    have hx : precisionAt (2^i) ≤ u := ht.le
    have hp := precision_pos (by positivity : 0 < (2:ℕ)^i)
    have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hx 2)
      (Nat.cast_nonneg (α := ℝ) (2^i))
    gcongr _ * (?_ * Real.exp ?_) <;> linarith
  linarith

lemma pairedMeans {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ q l, q+1 = 2^i → q+1 = 2*l →
      ∀ P Q : Pairing (q+1) l, cutRisk n
        (fun j => {z | ¬(pairedGood P δ j z ∧ pairedGood Q δ j z)}) < ε := by
  filter_upwards [pair_cost hδ (half_pos hε)] with i hi
  filter_upwards [hi] with n hn q l hq hl P Q
  have h := add_lt_add (hn q l hq hl P) (hn q l hq hl Q)
  rw [add_halves] at h
  apply lt_of_le_of_lt _ h
  exact cutRisk_subadd fun _ _ hz => or_iff_not_imp_left.mpr fun hp hq' => hz ⟨not_not.mp hp,hq'⟩
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {d n q : ℕ} {j : Fin (2*n)} {e : Edge n}

def boxBase (q : ℕ) (a : ℝ) : Slots q → ℝ
  | .inl _ => a - 6*((q+1:ℕ):ℝ)
  | .inr _ => a - 4*((q+1:ℕ):ℝ)

def insertBox (q : ℕ) (a : ℝ) := Icc (boxBase q a) (boxBase q a + 1)

def nearBox (q : ℕ) (a : ℝ) := Icc (fun _ : Slots q => a - 3*((q+1:ℕ):ℝ))
  (fun _ => a + 3*((q+1:ℕ):ℝ))

namespace Side
variable (s : Side d q) {D E : Vertex d → ℝ}

def bounded (D : Vertex d → ℝ) :=
  (∑ i, s.down D i) ≤ 3*((q+1:ℕ):ℝ) ∧ (∑ i, s.up D i) ≤ 3*((q+1:ℕ):ℝ)

lemma peak_bound (h : ValidDual D) (hb : s.bounded D) {i : ℕ} (hi : i ≤ q+1) :
    D (s.peak 0) - 3*((q+1:ℕ):ℝ) ≤ D (s.peak i) ∧
    D (s.peak i) ≤ D (s.peak 0) + 3*((q+1:ℕ):ℝ) := by
  obtain ⟨hd,hu⟩ := s.increments_nonneg h
  have he := s.telescope D hi
  obtain ⟨h₁,h₂⟩ := prefix_bounds hd i
  obtain ⟨h₃,h₄⟩ := prefix_bounds hu i
  constructor <;> linarith [hb.1,hb.2]

lemma read_near (h : ValidDual D) (hb : s.bounded D) :
    s.read D ∈ nearBox q (D (s.peak 0)) := by
  obtain ⟨hd,hu⟩ := s.increments_nonneg h
  constructor <;> rintro (i|i) <;> simp only [read,Function.comp_apply,place]
  · linarith [(s.valley_bounds hd hu i).1,hb.1]
  · exact (s.peak_bound h hb (by omega)).1
  · linarith [(s.valley_bounds hd hu i).2,hb.2]
  · exact (s.peak_bound h hb (by omega)).2

lemma box_peak (he : s.fixed D E) (h : ValidDual D) (hb : s.bounded D)
    (hx : s.read E ∈ insertBox q (D (s.peak 0))) {i : ℕ} (hi : i ≤ q+1) :
    D (s.peak 0) - 4*((q+1:ℕ):ℝ) ≤ E (s.peak i) ∧ E (s.peak i) ≤ D (s.peak i) := by
  have hp := s.peak_bound h hb hi
  by_cases ho : i = 0 ∨ q+1 ≤ i
  · rw [← s.endpoint_fixed he i ho]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (q+1)],le_rfl⟩
  let l : Fin q := ⟨i-1,by omega⟩
  have hl := hx.1 (.inr l)
  have hu := hx.2 (.inr l)
  simp only [read,Function.comp_apply,place,boxBase,Pi.add_apply,Pi.one_apply,
    show l.val+1=i by unfold l;dsimp;omega] at hl hu
  exact ⟨hl,by linarith [show (1:ℝ) ≤ ((q+1:ℕ):ℝ) by simp]⟩

lemma box_feasible (he : s.fixed D E) (h : ValidDual D) (hb : s.bounded D)
    (hf : s.lowFloors D) (hx : s.read E ∈ insertBox q (D (s.peak 0))) :
    ValidDual E ∧ dualEnergy E ≤ dualEnergy D + 6*((q+1:ℕ):ℝ)^2 := by
  have hv (i) : D (s.peak 0) - 6*((q+1:ℕ):ℝ) ≤ E (s.valley i) ∧
      E (s.valley i) ≤ D (s.peak 0) - 4*((q+1:ℕ):ℝ) := by
    have hu := hx.2 (.inl i)
    simp only [read,Function.comp_apply,place,boxBase,Pi.add_apply,Pi.one_apply] at hu
    exact ⟨hx.1 (.inl i),by linarith [show (1:ℝ) ≤ ((q+1:ℕ):ℝ) by simp]⟩
  constructor
  · apply s.valid_above he h
    · intro i
      rw [down_eq]
      exact sub_nonneg.mpr ((hv i).2.trans (s.box_peak he h hb hx i.isLt.le).1)
    · intro i
      rw [up_eq]
      exact sub_nonneg.mpr ((hv i).2.trans (s.box_peak he h hb hx i.isLt).1)
    · exact fun i => (hf i).trans (hv i).1
  · have hd (i : Fin (q+1)) : s.down E i ≤ 6*((q+1:ℕ):ℝ) := by
      rw [down_eq]
      have hu : E (s.peak i.val) ≤ D (s.peak 0) := by
        cases i using Fin.cases with
        | zero => exact (s.endpoint_fixed he 0 (Or.inl rfl)).symm.le
        | succ i =>
          have hh := hx.2 (.inr i)
          simp only [read,Function.comp_apply,place,boxBase,Pi.add_apply,Pi.one_apply] at hh
          rw [Fin.val_succ]
          linarith [show (1:ℝ) ≤ ((q+1:ℕ):ℝ) by simp]
      linarith [(hv i).1]
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
    linarith [s.energy_diff he,Finset.sum_nonneg (s := Finset.univ)
      (fun i _ => show 0 ≤ s.down D i from (s.increments_nonneg h).1 i)]

end Side

namespace Window
variable (W : Window j e q) {D E : CutArrays j}

lemma box_wins (he : W.fixed D E) (hr : D.2 = E.2) (ha : admissible j e D)
    (hg : W.good D) (hx : W.front.read E.1 ∈ insertBox q (D.1 (W.front.peak 0))) :
    admissible j e E ∧ jointDensity j D ≤
      ENNReal.ofReal (Real.exp (6*((q+1:ℕ):ℝ)^2)) * jointDensity j E := by
  have hb : W.front.bounded D.1 := ⟨(hg.2.1 2).2,(hg.2.1 3).2⟩
  obtain ⟨hv,hd⟩ := W.front.box_feasible he.1 ha.1 hb hg.1.1 hx
  refine ⟨⟨hv,hr ▸ ha.2.1,?_⟩,?_⟩
  · apply W.win_edit he ha.2.2
    refine ⟨?_,fun m hm => ?_⟩
    · have h₁ := W.front.increments_nonneg hv
      have h₂ := W.back.increments_nonneg (show ValidDual E.2 by rw [← hr];exact ha.2.1)
      intro i
      fin_cases i
      · exact h₂.1
      · exact h₂.2
      · exact h₁.1
      · exact h₁.2
    have h := (W.win_steps ha).2 m hm
    rw [← W.loss _ hm] at h ⊢
    have hpos : position (direction e) e = 2*anchorX e := position_even W.edge
    have hm' := W.endpoints hm
    simp only [chainLoss,chainScore,show edgeAt j (direction e) (2*anchorX e) = e by rw [← hpos,edgeAt_position W.edge],hpos,score_input W.edge,
      score_input (edgeAt_mem (W.room m hm) _),hm'.1,hm'.2,W.center.1,hr,
      W.front.endpoint_fixed he.1 0 (Or.inl rfl)] at h ⊢
    linarith [(W.front.box_peak he.1 ha.1 hb hx (show m/2 ≤ q+1 by omega)).2]
  · rw [jointDensity,jointDensity,hr,← mul_assoc]
    apply mul_le_mul_left
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal
variable {d n q : ℕ} {j : Fin (2*n)} {e : Edge n}

structure Test (α : Type) [MeasurableSpace α] where
  val : α → ℝ
  meas : Measurable val
  bound : ∀ x, val x ∈ Icc (0:ℝ) 1

lemma Test.integrable {α : Type} [MeasurableSpace α] (f : Test α)
    (μ : Measure α) [IsFiniteMeasure μ] : Integrable f.val μ := by
  apply (integrable_const (1:ℝ)).mono' f.meas.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (f.bound x).1]
    exact (f.bound x).2

lemma insertBox_volume (q : ℕ) (a : ℝ) : volume (insertBox q a) = 1 := by
  simp [insertBox,Real.volume_Icc_pi]

def nearVolume (q : ℕ) := (6*((q+1:ℕ):ℝ)) ^ Fintype.card (Slots q)

lemma nearBox_volume (q : ℕ) (a : ℝ) : volume (nearBox q a) = ENNReal.ofReal (nearVolume q) := by
  rw [nearBox,Real.volume_Icc_pi,nearVolume,ENNReal.ofReal_pow (by positivity)]
  simp only [show a+3*((q+1:ℕ):ℝ)-(a-3*((q+1:ℕ):ℝ)) = 6*((q+1:ℕ):ℝ) by ring,
    Finset.prod_const,Finset.card_univ]

namespace Side
variable (s : Side d q) (f : Test (Vertex d → ℝ)) {D E : Vertex d → ℝ}

def replaceSlots (D : Vertex d → ℝ) (x : Slots q → ℝ) (v : Vertex d) :=
  if h : v ∈ range s.place then x (Classical.choose h) else D v

lemma replace_eq (he : s.fixed D E) : s.replaceSlots D (s.read E) = E := by
  funext v
  unfold replaceSlots
  split
  next h => exact congrArg E (Classical.choose_spec h)
  next h => exact he v h

lemma replace_meas : Measurable (fun y : (Vertex d → ℝ) × (Slots q → ℝ) =>
    s.replaceSlots y.1 y.2) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ range s.place
  · simp only [replaceSlots,dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [replaceSlots,dite_eq_right h]
    exact (measurable_pi_apply _).comp measurable_fst

def boxTest (D : Vertex d → ℝ) : Test (Slots q → ℝ) :=
  ⟨fun x => f.val (s.replaceSlots D x),f.meas.comp (s.replace_meas.comp measurable_prodMk_left),
    fun _ => f.bound _⟩

def average (D : Vertex d → ℝ) :=
  ∫ x in insertBox q (D (s.peak 0)), (s.boxTest f D).val x ∂volume

lemma average_fixed (he : s.fixed D E) : s.average f D = s.average f E := by
  rw [average,average,s.endpoint_fixed he 0 (Or.inl rfl)]
  apply integral_congr_ae
  filter_upwards with x
  apply congrArg f.val
  funext v
  unfold replaceSlots
  split
  · rfl
  next h => exact he v h

lemma average_meas : Measurable (s.average f) := by
  let A := {y : (Vertex d → ℝ) × (Slots q → ℝ) | y.2 ∈ insertBox q (y.1 (s.peak 0))}
  have hm : Measurable (fun y : (Vertex d → ℝ) × (Slots q → ℝ) =>
      boxBase q (y.1 (s.peak 0))) := by
    apply Measurable.of_eval
    rintro (i|i) <;> simp only [boxBase] <;> fun_prop
  have ha : MeasurableSet A :=
    (measurableSet_le hm measurable_snd).inter (measurableSet_le measurable_snd
      (hm.add measurable_const))
  have h := (((f.meas.comp s.replace_meas).indicator ha).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Slots q → ℝ)))).measurable
  have he : s.average f = fun D => ∫ x, A.indicator
      (fun y => f.val (s.replaceSlots y.1 y.2)) (D,x) ∂volume := by
    funext D
    rw [average,insertBox,← integral_indicator measurableSet_Icc]
    rfl
  rw [he];exact h

lemma average_bound (D : Vertex d → ℝ) : s.average f D ∈ Icc (0:ℝ) 1 := by
  have : IsProbabilityMeasure (volume.restrict (insertBox q (D (s.peak 0)))) :=
    ⟨by rw [Measure.restrict_apply_univ,insertBox_volume]⟩
  constructor
  · exact integral_nonneg fun x => (f.bound _).1
  · exact (integral_mono ((s.boxTest f D).integrable _) (integrable_const (1:ℝ))
      (fun _ => (f.bound _).2)).trans (by rw [integral_const,probReal_univ,one_smul])

def err (x y : ℝ) := ENNReal.ofReal |x-y|

lemma average_error (D : Vertex d → ℝ) (b : ℝ) :
    err (s.average f D) b ≤ ∫⁻ x in insertBox q (D (s.peak 0)),
      err (f.val (s.replaceSlots D x)) b ∂volume := by
  let μ := volume.restrict (insertBox q (D (s.peak 0)))
  have : IsProbabilityMeasure μ := ⟨by rw [Measure.restrict_apply_univ,insertBox_volume]⟩
  have h := (s.boxTest f D).integrable μ
  have he : s.average f D - b = ∫ x, (s.boxTest f D).val x - b ∂μ := by
    rw [integral_sub h (integrable_const b),integral_const,probReal_univ,one_smul];rfl
  rw [err,he]
  apply le_trans (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs)
  exact (ofReal_integral_eq_lintegral_ofReal (h.sub (integrable_const b)).abs
    (Eventually.of_forall fun _ => abs_nonneg _)).le

end Side
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

def winMass (j : Fin (2*n)) (e : Edge n) (D : CutArrays j) :=
  if admissible j e D then jointDensity j D else 0

lemma winMass_eq (j : Fin (2*n)) (e : Edge n) :
    winMass j e = cutMass j * {D | winsCut j e (cutInput j D)}.indicator 1 := by
  funext D
  simp only [winMass,admissible,jointDensity,Pi.mul_apply,cutMass,dualMass,indicator,
    mem_ofPred,Pi.one_apply]
  by_cases h : ValidDual D.1 <;> by_cases k : ValidDual D.2 <;>
    by_cases l : winsCut j e (cutInput j D) <;> simp [h,k,l]

lemma winMass_meas (e : Edge n) (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    Measurable (winMass j e) := by
  rw [winMass_eq]
  exact (cutMass_measurable hd hr).mul (measurable_one.indicator
    (measurableSet_setOfPred.mpr ((measurable_winsCut j e).comp (cutInput_measurable j))))

lemma winMass_integral (e : Edge n) (hd : 0 < j.val) (hr : 0 < rearDepth j)
    {f : CutArrays j → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ D, winMass j e D * f D ∂volume) =
      ∫⁻ z in {z | winsCut j e z}, f (cutData j z) ∂cutLaw j := by
  let A := {D | winsCut j e (cutInput j D)}
  have hm := hf.indicator (show MeasurableSet A from
    measurableSet_setOfPred.mpr ((measurable_winsCut j e).comp (cutInput_measurable j)))
  have he := (data_preserves hd hr).lintegral_comp hm
  rw [lintegral_withDensity_eq_lintegral_mul _ (cutMass_measurable hd hr) hm] at he
  have hh : (fun D => winMass j e D * f D) = fun D => cutMass j D * A.indicator f D := by
    funext D
    rw [winMass_eq,Pi.mul_apply,mul_assoc]
    simp [A,indicator]
  simp only [Pi.mul_apply] at he
  rw [hh,← he,← lintegral_indicator (measurableSet_setOfPred.mpr (measurable_winsCut j e))]
  simp only [A,indicator,mem_ofPred_eq,cutInput_data]

def boxCost (q : ℕ) := nearVolume q * Real.exp (6*((q+1:ℕ):ℝ)^2)

namespace Window
variable (W : Window j e q) (f : Test (Vertex j.val → ℝ)) (g : Test (Vertex (rearDepth j) → ℝ))

lemma pack_back (o : W.Exterior) (b x y : Slots q → ℝ) :
    (W.pack (o,b,x)).2 = (W.pack (o,b,y)).2 := by
  funext i
  by_cases hi : i ∈ range W.back.place
  · obtain ⟨l,rfl⟩ := hi
    exact (congrArg (fun z => z.1 l) (W.slots_pack o (b,x))).trans
      (congrArg (fun z => z.1 l) (W.slots_pack o (b,y))).symm
  exact (W.fixed_pack o (b,x) (b,y)).2 _ hi

lemma pack_front (o : W.Exterior) (b x y : Slots q → ℝ) :
    W.front.replaceSlots (W.pack (o,b,x)).1 y = (W.pack (o,b,y)).1 := by
  have h := W.front.replace_eq (W.fixed_pack o (b,x) (b,y)).1
  have he : W.front.read (W.pack (o,b,y)).1 = y := congrArg Prod.snd (W.slots_pack o (b,y))
  rwa [he] at h

def compareMass (D : CutArrays j) :=
  W.eventMass univ D * Side.err (W.front.average f D.1) (g.val D.2)

lemma compare_bound (o : W.Exterior) (b x : Slots q → ℝ) :
    W.compareMass f g (W.pack (o,b,x)) ≤
      (nearBox q ((W.pack (o,0)).1 (W.front.peak 0))).indicator
      (fun _ => ENNReal.ofReal (Real.exp (6*((q+1:ℕ):ℝ)^2)) *
        ∫⁻ y, winMass j e (W.pack (o,b,y)) *
          Side.err (f.val (W.pack (o,b,y)).1) (g.val (W.pack (o,b,y)).2) ∂volume) x := by
  let D := W.pack (o,b,x)
  by_cases h : admissible j e D ∧ W.good D
  · have hb : W.front.bounded D.1 := ⟨(h.2.2.1 2).2,(h.2.2.1 3).2⟩
    have hx := W.front.read_near h.1.1 hb
    rw [show W.front.read D.1 = x from congrArg Prod.snd (W.slots_pack o (b,x)),
      W.front.endpoint_fixed (W.fixed_pack o (b,x) 0).1 0 (Or.inl rfl)] at hx
    rw [compareMass,eventMass,ite_eq_left h,indicator_of_mem (mem_univ _),mul_one,
      indicator_of_mem hx]
    refine le_trans (mul_le_mul_right (W.front.average_error f D.1 (g.val D.2)) _) ?_
    have hn : jointDensity j D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ hn,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply le_trans _ (setLIntegral_le_lintegral (insertBox q (D.1 (W.front.peak 0))) _)
    apply setLIntegral_mono' measurableSet_Icc
    intro y hy
    have he : W.front.read (W.pack (o,b,y)).1 = y := congrArg Prod.snd (W.slots_pack o (b,y))
    obtain ⟨ha,hd⟩ := W.box_wins (W.fixed_pack o (b,x) (b,y)) (W.pack_back o b x y)
      h.1 h.2 (by rw [he];exact hy)
    dsimp only [D]
    rw [W.pack_front,W.pack_back o b x y,winMass,ite_eq_left ha,← mul_assoc]
    exact mul_le_mul_left hd _
  · rw [compareMass,eventMass,ite_eq_right h,zero_mul]
    exact zero_le

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma cutData_meas (j : Fin (2*n)) : Measurable (cutData j) :=
  (boundary_measurable _).prodMap (boundary_measurable _)

lemma err_meas {α : Type} [MeasurableSpace α] {a b : α → ℝ} (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun x => Side.err (a x) (b x)) :=
  by simp only [Side.err,← Real.norm_eq_abs];exact (ha.sub hb).norm.ennreal_ofReal

namespace Window
variable (W : Window j e q) (f : Test (Vertex j.val → ℝ)) (g : Test (Vertex (rearDepth j) → ℝ))

lemma packed_integral {p : CutArrays j → ℝ≥0∞} (hp : Measurable p) :
    (∫⁻ D, p D ∂volume) = ∫⁻ o : W.Exterior, ∫⁻ b : Slots q → ℝ, ∫⁻ x : Slots q → ℝ,
      p (W.pack (o,b,x)) ∂volume ∂volume ∂volume := by
  rw [← W.pack_preserves.lintegral_comp hp]
  have h : Measurable (fun y => p (W.pack y)) := hp.comp W.pack_preserves.measurable
  rw [Measure.volume_eq_prod,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro o
  rw [Measure.volume_eq_prod]
  exact lintegral_prod _ (h.comp measurable_prodMk_left).aemeasurable

lemma compare_integral (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    (∫⁻ D, W.compareMass f g D ∂volume) ≤ ENNReal.ofReal (boxCost q) *
      ∫⁻ D, winMass j e D * Side.err (f.val D.1) (g.val D.2) ∂volume := by
  have hf : Measurable (fun D : CutArrays j => W.front.average f D.1) := (W.front.average_meas f).comp measurable_fst
  have hg : Measurable (fun D : CutArrays j => g.val D.2) := g.meas.comp measurable_snd
  have hm : Measurable (W.compareMass f g) :=
    (W.mass_measurable hd hr MeasurableSet.univ).mul (err_meas hf hg)
  erw [W.packed_integral hm,W.packed_integral ((winMass_meas e hd hr).mul
    (err_meas (f.meas.comp measurable_fst) hg)),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro o
  dsimp only [Pi.mul_apply,Function.comp_apply]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro b
  dsimp only
  apply le_trans (lintegral_mono (W.compare_bound f g o b))
  rw [lintegral_indicator (show MeasurableSet (nearBox q _) from measurableSet_Icc),
    setLIntegral_const,nearBox_volume,boxCost,ENNReal.ofReal_mul (by unfold nearVolume;positivity),
    mul_assoc,mul_comm]
  exact le_of_eq (by ac_rfl)

def boxError (D : CutArrays j) :=
  if W.good D then Side.err (W.front.average f D.1) (g.val D.2) else 0

lemma boxError_meas : Measurable (W.boxError f g) :=
  Measurable.ite (measurableSet_setOfPred.mpr W.good_measurable)
    (err_meas ((W.front.average_meas f).comp measurable_fst) (g.meas.comp measurable_snd))
    measurable_const

lemma boxCompare (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    (∫⁻ z in {z | winsCut j e z}, W.boxError f g (cutData j z) ∂cutLaw j) ≤
      ENNReal.ofReal (boxCost q) * ∫⁻ z in {z | winsCut j e z},
        Side.err (f.val (cutData j z).1) (g.val (cutData j z).2) ∂cutLaw j := by
  have he : W.compareMass f g = fun D => winMass j e D * W.boxError f g D := by
    funext D
    by_cases ha : admissible j e D <;> by_cases hg : W.good D <;>
      simp [compareMass,eventMass,winMass,boxError,ha,hg]
  have h := W.compare_integral f g hd hr
  erw [he,winMass_integral e hd hr (W.boxError_meas f g),
    winMass_integral e hd hr (err_meas (f.meas.comp measurable_fst) (g.meas.comp measurable_snd))] at h
  exact h

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n q : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma picked_measurable {α : Type} [MeasurableSpace α] {f : Edge n → CutArrays j → α}
    (hf : ∀ e, Measurable (f e)) : Measurable (fun z => f (picked j z) z) := by
  intro A hA
  have he : (fun z => f (picked j z) z) ⁻¹' A =
      {z | ∃ p, winner (assemble j z) = p ∧ f (edge j p) z ∈ A} := by
    ext;simp [picked]
  rw [he]
  exact measurableSet_setOfPred.mpr (Measurable.exists fun p =>
    ((measurable_winner_eq p).comp (assemble_preserves j).measurable).and
      (measurableSet_setOfPred.mp (hf _ hA)))

lemma err_le_one {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    Side.err x y ≤ 1 := by
  rw [Side.err,ENNReal.ofReal_le_one,abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

structure Multipliers (j : Fin (2*n)) where
  front : Edge n → Test (Vertex j.val → ℝ)
  back : Edge n → Test (Vertex (rearDepth j) → ℝ)

namespace Multipliers
variable (H : Multipliers j)

def discrepancy (e : Edge n) (z : CutArrays j) :=
  Side.err ((H.front e).val (cutData j z).1) ((H.back e).val (cutData j z).2)

def outer (q : ℕ) (e : Edge n) (D : CutArrays j) :=
  if W : Window j e q then W.front.average (H.front e) D.1 else 0

lemma outer_fixed (W : Window j e q) {D E : CutArrays j} (he : W.fixed D E) :
    H.outer q e D = H.outer q e E := by
  simp only [outer,dite_eq_left W]
  exact W.front.average_fixed _ he.1

lemma outer_bound (q : ℕ) (e : Edge n) (D : CutArrays j) : H.outer q e D ∈ Icc (0:ℝ) 1 := by
  unfold outer
  split
  next W => exact W.front.average_bound _ _
  · simp

lemma outer_meas (q : ℕ) (e : Edge n) : Measurable (H.outer q e) := by
  unfold outer
  by_cases W : Window j e q
  · simp only [dite_eq_left W]
    exact (W.front.average_meas _).comp measurable_fst
  · simp only [dite_eq_right W]
    exact measurable_const

def difference (q : ℕ) (e : Edge n) (z : CutArrays j) :=
  Side.err (H.outer q e (cutData j z)) ((H.back e).val (cutData j z).2)

def restrictedErr (q : ℕ) (e : Edge n) (z : CutArrays j) :=
  if W : Window j e q then W.boxError (H.front e) (H.back e) (cutData j z) else 0

lemma discrepancy_meas (e : Edge n) : Measurable (H.discrepancy e) :=
  err_meas ((H.front e).meas.comp (cutData_meas j).fst)
    ((H.back e).meas.comp (cutData_meas j).snd)

lemma restricted_meas (q : ℕ) (e : Edge n) : Measurable (H.restrictedErr q e) := by
  unfold restrictedErr
  by_cases W : Window j e q
  · simp only [dite_eq_left W]
    exact (W.boxError_meas _ _).comp (cutData_meas j)
  · simp only [dite_eq_right W]
    exact measurable_const

lemma restricted_estimate (q : ℕ) (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    (∫⁻ z, H.restrictedErr q (picked j z) z ∂cutLaw j) ≤
      ENNReal.ofReal (boxCost q) * ∫⁻ z, H.discrepancy (picked j z) z ∂cutLaw j := by
  rw [selected_integral j _ (H.restricted_meas q),selected_integral j _ H.discrepancy_meas,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases W : Window j e q
  · simp only [restrictedErr,dite_eq_left W]
    exact W.boxCompare _ _ hd hr
  · simp [restrictedErr,W]

lemma difference_estimate (q : ℕ) :
    (∫⁻ z, H.difference q (picked j z) z ∂cutLaw j) ≤
      ENNReal.ofReal (boxCost q) * (∫⁻ z, H.discrepancy (picked j z) z ∂cutLaw j) +
        cutLaw j {z | ¬ healthy j (q+1) 1 z} := by
  let A := {z | ¬ healthy j (q+1) 1 z}
  have hb (z) : H.difference q (picked j z) z ≤ 1 :=
    err_le_one (H.outer_bound _ _ _) ((H.back _).bound _)
  by_cases hj : 0 < j.val ∧ 0 < rearDepth j
  · apply le_trans _ (add_le_add (H.restricted_estimate q hj.1 hj.2)
      (lintegral_indicator_one_le A))
    rw [← lintegral_add_left (picked_measurable (H.restricted_meas q))]
    apply lintegral_mono
    intro z
    dsimp only
    by_cases h : z ∈ A
    · rw [indicator_of_mem h,Pi.one_apply]
      exact (hb z).trans (le_add_self)
    have hh : healthy j (q+1) 1 z := not_not.mp h
    obtain ⟨_,_,W,hf,ha⟩ := hh
    change Window j (picked j z) q at W
    have hg := W.accurate_good le_rfl ha hf (by rw [cutInput_data];exact winsCut_picked _ _)
    simp only [restrictedErr,difference,outer,dite_eq_left W,Window.boxError,ite_eq_left hg,
      indicator_of_notMem h,add_zero,le_refl]
  · have he : A = univ := eq_univ_of_forall fun _ h => hj ⟨h.1,h.2.1⟩
    apply (lintegral_le_const (Eventually.of_forall hb)).trans
    change 1 ≤ _ + cutLaw j A
    rw [he,measure_univ]
    exact le_add_self

end Multipliers
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n q : ℕ} {j : Fin (2*n)}

def cutAverage (n : ℕ) (f : (j : Fin (2*n)) → Edge n → CutArrays j → ℝ≥0∞) :=
  (∑ j, (∫⁻ z, f j (picked j z) z ∂cutLaw j).toReal) / (2*(n:ℝ))

abbrev TestsAt (n : ℕ) := (j : Fin (2*n)) → Multipliers j

def disagreement (H : TestsAt n) := cutAverage n (fun j => (H j).discrepancy)

def outerError (H : TestsAt n) (q : ℕ) := cutAverage n (fun j => (H j).difference q)

lemma outer_estimate (H : TestsAt n) (q : ℕ) :
    outerError H q ≤ boxCost q * disagreement H + meanRisk n (q+1) 1 := by
  unfold outerError disagreement cutAverage meanRisk cutRisk
  rw [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  have hb : (∫⁻ z, (H j).discrepancy (picked j z) z ∂cutLaw j) ≤ 1 :=
    lintegral_le_const (Eventually.of_forall fun z =>
      err_le_one (((H j).front _).bound _) (((H j).back _).bound _))
  have hf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := boxCost q))
    (ne_of_lt (lt_of_le_of_lt hb ENNReal.one_lt_top))
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,measure_ne_top _ _⟩)
    ((H j).difference_estimate q)
  rw [ENNReal.toReal_add hf (measure_ne_top _ _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by unfold boxCost nearVolume;positivity)] at h
  exact h

structure MultiplierPair where
  tests : ∀ n, TestsAt n
  agree : Tendsto (fun n => disagreement (tests n)) atTop (𝓝 0)

/-- The back multiplier is close in mean to a function constant on each
pair of segment interiors. The length is 2^i, with 2^i-1 interior peaks. -/
lemma outerWeight (H : MultiplierPair) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      outerError (H.tests n) (2^i-1) < ε := by
  filter_upwards [meanDescent one_pos (half_pos hε)] with i hi
  have h := H.agree.const_mul (boxCost (2^i-1))
  rw [mul_zero] at h
  filter_upwards [hi,h.eventually (gt_mem_nhds (half_pos hε))] with n hn hd
  apply lt_of_le_of_lt (outer_estimate _ _)
  rw [Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^i by exact Nat.one_le_pow i 2 (by decide))]
  exact (add_lt_add hd hn).trans_eq (add_halves _)
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {q : ℕ}

/-- A prefix of length q+1, with its final up step omitted. -/
abbrev FreePrefix (q : ℕ) := (Fin (q+1) → ℝ) × (Fin q → ℝ)

namespace Bridge
variable {s M : ℝ} {x : FreePrefix q}

def total (x : FreePrefix q) := ∑ i, x.1 i

def ups (s : ℝ) (x : FreePrefix q) := insertTotal (Fin.last q) (total x - s) x.2

def allowed (s : ℝ) (x : FreePrefix q) :=
  0 ≤ s ∧ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ (∑ i, x.2 i) + s ≤ total x ∧
    ∀ i : Fin (q+1), prefixMass x.2 i.val ≤ prefixMass x.1 i.val

/-- At fixed final loss s the symmetric exponential differs from this
density by the constant factor exp(s/2), which cancels on normalization. -/
def density (s : ℝ) (x : FreePrefix q) :=
  if allowed s x then ENNReal.ofReal (Real.exp (-total x)) else 0

def mass (q : ℕ) (s : ℝ) := ∫⁻ x : FreePrefix q, density s x ∂volume

def law (q : ℕ) (s : ℝ) := (mass q s)⁻¹ • (volume.withDensity (density s : FreePrefix q → ℝ≥0∞))

lemma total_meas (q : ℕ) : Measurable (total (q := q)) :=
  Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst

lemma allowed_meas (q : ℕ) : Measurable (Function.uncurry (allowed (q := q))) := by
  refine (measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_fst)).and
    ((measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_snd.fst)).and
    ((measurableSet_setOfPred.mp (measurableSet_le measurable_const measurable_snd.snd)).and
    ((measurableSet_setOfPred.mp (measurableSet_le ?_ ((total_meas _).comp measurable_snd))).and
    (Measurable.forall fun i => measurableSet_setOfPred.mp (measurableSet_le
      ((prefix_measurable _ _).comp measurable_snd.snd)
      ((prefix_measurable _ _).comp measurable_snd.fst))))))
  exact (Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply i).comp measurable_snd.snd).add measurable_fst

lemma density_meas (q : ℕ) : Measurable (Function.uncurry (density (q := q))) :=
  Measurable.ite (measurableSet_setOfPred.mpr (allowed_meas q))
    ((total_meas q).comp measurable_snd).neg.exp.ennreal_ofReal measurable_const

lemma mass_meas (q : ℕ) : Measurable (mass q) :=
  (density_meas q).lintegral_prod_right'

lemma ups_meas (q : ℕ) : Measurable (Function.uncurry (ups (q := q))) :=
  (insert_volume (Fin.last q)).measurable.comp
    ((((total_meas _).comp measurable_snd).sub measurable_fst).prodMk measurable_snd.snd)

lemma ups_free (s : ℝ) (x : FreePrefix q) (i : Fin q) :
    ups s x i.castSucc = x.2 i := by simp [ups,insertTotal,Fin.insertNth_last']

lemma ups_sum (s : ℝ) (x : FreePrefix q) : ∑ i, ups s x i = total x - s := insert_sum _ _ _

lemma ups_prefix (s : ℝ) (x : FreePrefix q) (m : ℕ) (hm : m ≤ q) :
    prefixMass (ups s x) m = prefixMass x.2 m := by
  rw [prefixMass,Fin.sum_univ_castSucc]
  simp only [Fin.val_last,Fin.val_castSucc,ups_free,ite_eq_right (not_lt.mpr hm),add_zero,prefixMass]

lemma allowed_iff (s : ℝ) (x : FreePrefix q) :
    allowed s x ↔ 0 ≤ x.1 ∧ 0 ≤ ups s x ∧
      ∀ m ≤ q+1, prefixMass (ups s x) m ≤ prefixMass x.1 m := by
  have h := ups_sum s x
  unfold total at h
  constructor
  · rintro ⟨hs,hd,hu,ht,hp⟩
    refine ⟨hd,(insert_nonneg_iff _ _ _).mpr ⟨hu,by linarith⟩,fun m hm => ?_⟩
    by_cases he : m = q+1
    · rw [he,prefix_full,prefix_full];linarith
    · rw [ups_prefix _ _ _ (by omega)];exact hp ⟨m,by omega⟩
  · rintro ⟨hd,hu,hp⟩
    have hh := hp _ le_rfl
    rw [prefix_full,prefix_full] at hh
    obtain ⟨ha,hb⟩ := (insert_nonneg_iff _ _ _).mp hu
    refine ⟨by linarith,hd,ha,by linarith,fun i => ?_⟩
    rw [← ups_prefix s x _ (by omega)]
    exact hp _ (by omega)

lemma allowed_bounds (h : allowed s x) (i : Fin (q+1)) :
    0 ≤ x.1 i ∧ x.1 i ≤ total x ∧ 0 ≤ ups s x i ∧ ups s x i ≤ total x := by
  obtain ⟨hd,hu,_⟩ := (allowed_iff s x).mp h
  refine ⟨hd i,Finset.single_le_sum (fun l _ => hd l) (Finset.mem_univ i),hu i,?_⟩
  apply le_trans (Finset.single_le_sum (fun l _ => hu l) (Finset.mem_univ i))
  rw [ups_sum]
  exact sub_le_self _ h.1

lemma density_mono (hs : 0 ≤ s) (hM : s ≤ M) (x : FreePrefix q) :
    density M x ≤ density s x := by
  by_cases h : allowed M x
  · have h' : allowed s x :=
      ⟨hs,h.2.1,h.2.2.1,le_trans (add_le_add le_rfl hM) h.2.2.2.1,h.2.2.2.2⟩
    simp [density,h,h']
  · simp [density,h]

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q : ℕ} {s M : ℝ}

def halfDensity (x : ℝ) := ENNReal.ofReal 2 * exponentialPDF (1/2) x

lemma half_meas : Measurable halfDensity :=
  measurable_const.mul (measurable_exponentialPDFReal _).ennreal_ofReal

lemma half_integral (k : ℕ) :
    (∫⁻ x : Fin k → ℝ, ∏ i, halfDensity (x i) ∂volume) = ENNReal.ofReal 2 ^ k := by
  have h : (∫⁻ x, halfDensity x ∂volume) = ENNReal.ofReal 2 := by
    unfold halfDensity
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_exponentialPDF_eq_one (by norm_num),mul_one]
  rw [volume_prod_integral (fun _ => halfDensity) (fun _ => half_meas)]
  simp [h]

lemma half_prod {k : ℕ} {x : Fin k → ℝ} (hx : 0 ≤ x) :
    ∏ i, halfDensity (x i) = ENNReal.ofReal (Real.exp (-(1/2)*(∑ i, x i))) := by
  have h (i) : halfDensity (x i) = ENNReal.ofReal (Real.exp (-(1/2)*x i)) := by
    rw [halfDensity,exponentialPDF_of_nonneg (show 0 ≤ x i from hx i),
      ← ENNReal.ofReal_mul (by norm_num),← mul_assoc]
    norm_num
  simp_rw [h]
  rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

lemma mass_upper (q : ℕ) (s : ℝ) :
    mass q s ≤ ENNReal.ofReal 2 ^ (q+1) * ENNReal.ofReal 2 ^ q := by
  have hm (k : ℕ) : Measurable (fun x : Fin k → ℝ => ∏ i, halfDensity (x i)) :=
    Finset.measurable_fun_prod _ fun i _ => half_meas.comp (measurable_pi_apply i)
  rw [← half_integral,← half_integral,← lintegral_prod_mul (hm _).aemeasurable
    (hm _).aemeasurable,mass,Measure.volume_eq_prod]
  apply lintegral_mono
  intro x
  dsimp only [density]
  split
  next h =>
    rw [half_prod h.2.1,half_prod h.2.2.1,← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_exp]
    have ht := h.2.2.2.1
    unfold total at *
    linarith [h.1]
  · exact zero_le

lemma mass_finite (q : ℕ) (s : ℝ) : mass q s ≠ ⊤ :=
  ne_of_lt ((mass_upper q s).trans_lt (ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)))

def region (q : ℕ) (M : ℝ) : Set (FreePrefix q) :=
  Icc (fun _ => M+2) (fun _ => M+3) ×ˢ Icc 0 1

lemma region_volume (q : ℕ) (M : ℝ) : volume (region q M) = 1 := by
  rw [region,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc_pi,Real.volume_Icc_pi]
  simp [show M+3-(M+2)=1 by ring]

lemma region_allowed (hs : 0 ≤ s) (hm : s ≤ M) {x : FreePrefix q} (hx : x ∈ region q M) :
    allowed s x ∧ total x ≤ ((q+1:ℕ):ℝ)*(M+3) := by
  have hl (i : Fin (q+1)) : M+2 ≤ x.1 i := hx.1.1 i
  have hu (i : Fin q) : x.2 i ≤ 1 := hx.2.2 i
  have h (i : Fin q) : x.2 i ≤ x.1 i.castSucc := by linarith [hu i,hl i.castSucc]
  refine ⟨⟨hs,fun i => show 0 ≤ x.1 i by linarith [hl i],hx.2.1,?_,fun i => ?_⟩,?_⟩
  · rw [total,Fin.sum_univ_castSucc]
    exact add_le_add (Finset.sum_le_sum fun i _ => h i) (by linarith [hl (Fin.last q)])
  · rw [prefixMass,prefixMass,Fin.sum_univ_castSucc (fun l => if l.val < i.val then x.1 l else 0),
      Fin.val_last,ite_eq_right (show ¬ q < i.val by omega),add_zero]
    exact Finset.sum_le_sum fun l _ => by simp only [Fin.val_castSucc];split;exact h l;exact le_rfl
  · have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => show x.1 i ≤ M+3 from hx.1.2 i)
    simpa only [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using hh

lemma mass_lower (q : ℕ) (hs : 0 ≤ s) (hm : s ≤ M) :
    ENNReal.ofReal (Real.exp (-(((q+1:ℕ):ℝ)*(M+3)))) ≤ mass q s := by
  apply le_trans _ (setLIntegral_le_lintegral (region q M) _)
  rw [← mul_one (ENNReal.ofReal _),← region_volume q M,← setLIntegral_const]
  apply setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc)
  intro x hx
  obtain ⟨ha,ht⟩ := region_allowed hs hm hx
  rw [density,ite_eq_left ha]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg ht))

lemma mass_pos (q : ℕ) (hs : 0 ≤ s) : 0 < mass q s :=
  lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) (mass_lower q hs le_rfl)

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q : ℕ} {s M : ℝ}

lemma probability (q : ℕ) (hs : 0 ≤ s) : IsProbabilityMeasure (law q s) := by
  constructor
  rw [law,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (mass_pos q hs).ne' (mass_finite q s)

lemma density_fixed (q : ℕ) (s : ℝ) : Measurable (density s (q := q)) :=
  (density_meas q).comp measurable_prodMk_left

lemma law_integral {f : FreePrefix q → ℝ≥0∞} (hf : Measurable f) (s : ℝ) :
    (∫⁻ x, f x ∂law q s) = (mass q s)⁻¹ * ∫⁻ x, density s x * f x ∂volume := by
  rw [law,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (density_fixed q s) hf]
  rfl

lemma kernel_meas {f : ℝ × FreePrefix q → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun s => ∫⁻ x, f (s,x) ∂law q s) := by
  have he (s) := law_integral (hf.comp (measurable_prodMk_left (x := s))) s
  simp only [Function.comp_apply] at he
  simp_rw [he]
  exact (mass_meas q).inv.mul (((density_meas q).mul hf).lintegral_prod_right')

lemma allowed_ae (q : ℕ) (s : ℝ) : ∀ᵐ x ∂law q s, allowed s x := by
  unfold law
  apply Measure.ae_smul_measure
  rw [ae_withDensity_iff (density_fixed _ _)]
  exact Eventually.of_forall fun x h => by
    by_contra ha
    exact h (ite_eq_right ha)

def envelope (q : ℕ) (M : ℝ) : Measure (FreePrefix q) :=
  (mass q M)⁻¹ • volume.withDensity (density 0)

lemma envelope_finite (q : ℕ) (hm : 0 ≤ M) : IsFiniteMeasure (envelope q M) := by
  constructor
  rw [envelope,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (mass_pos q hm))
    (lt_top_iff_ne_top.mpr (mass_finite q 0))

lemma law_le (q : ℕ) (hs : 0 ≤ s) (hm : s ≤ M) : law q s ≤ envelope q M := by
  have h : mass q M ≤ mass q s := lintegral_mono (density_mono hs hm)
  intro A
  rw [law,envelope,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' (ENNReal.inv_le_inv.mpr h)
    (withDensity_mono (Eventually.of_forall (density_mono le_rfl hs)) A)

lemma tight (q : ℕ) (hm : 0 ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ s, 0 ≤ s → s ≤ M →
      law q s {x | R < total x} < ENNReal.ofReal ε := by
  let μ := envelope q M
  let A := fun r : ℝ => {x : FreePrefix q | r < total x}
  have : IsFiniteMeasure μ := envelope_finite q hm
  have ha (r) : NullMeasurableSet (A r) μ :=
    (measurableSet_lt measurable_const (total_meas q)).nullMeasurableSet
  have h := tendsto_measure_iInter_atTop ha
    (show Antitone A from fun _ _ hab _ h => lt_of_le_of_lt hab h) ⟨0,measure_ne_top _ _⟩
  have hz : ⋂ r, A r = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    lt_irrefl (total x) (mem_iInter.mp hx (total x))
  rw [hz,measure_empty] at h
  obtain ⟨R,hR,hR'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he)))).exists
  exact ⟨R,hR,fun s hs hs' => lt_of_le_of_lt (law_le q hs hs' (A R)) hR'⟩

lemma entries_tight (q : ℕ) (hm : 0 ≤ M) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ s, 0 ≤ s → s ≤ M → law q s
      {x | ∃ i, R < x.1 i ∨ R < ups s x i} < ENNReal.ofReal ε := by
  obtain ⟨R,hR,ht⟩ := tight q hm he
  refine ⟨R,hR,fun s hs hs' => lt_of_le_of_lt (measure_mono_ae ?_) (ht s hs hs')⟩
  filter_upwards [allowed_ae q s] with x hx
  rintro ⟨i,hi|hi⟩
  · exact lt_of_lt_of_le hi (allowed_bounds hx i).2.1
  · exact lt_of_lt_of_le hi (allowed_bounds hx i).2.2.2

end Bridge
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

variable {ι : Type} {b : ℕ}

/-- Pairs of free coordinates to raise together. The last pair absorbs
the remainder after expanding the minima of the first b pairs. -/
structure RepairSites (ι : Type) (b : ℕ) where
  left : Fin (b+1) ↪ ι
  right : Fin (b+1) ↪ ι
  separate : ∀ i j, left i ≠ right j

namespace RepairSites
variable (P : RepairSites ι b)

def put (e : Fin (b+1) ↪ ι) (x : Fin (b+1) → ℝ) (i : ι) :=
  ∑ j, if e j = i then x j else 0

lemma put_at (e : Fin (b+1) ↪ ι) (x : Fin (b+1) → ℝ) (j : Fin (b+1)) :
    put e x (e j) = x j := by simp [put]

lemma put_off {e : Fin (b+1) ↪ ι} {i : ι} (h : i ∉ range e) (x : Fin (b+1) → ℝ) :
    put e x i = 0 := by simp [put,show ∀ j, e j ≠ i from fun j he => h ⟨j,he⟩]

lemma left_off (i : Fin (b+1)) : P.left i ∉ range P.right :=
  fun ⟨j,h⟩ => P.separate i j h.symm

lemma right_off (i : Fin (b+1)) : P.right i ∉ range P.left :=
  fun ⟨j,h⟩ => P.separate j i h

def addPairs (x : ι → ℝ) (u : Fin (b+1) → ℝ) (i : ι) :=
  x i + put P.left u i + put P.right u i

lemma add_left (x : ι → ℝ) (u : Fin (b+1) → ℝ) (j : Fin (b+1)) :
    P.addPairs x u (P.left j) = x (P.left j) + u j := by
  rw [addPairs,put_at,put_off (P.left_off j),add_zero]

lemma add_right (x : ι → ℝ) (u : Fin (b+1) → ℝ) (j : Fin (b+1)) :
    P.addPairs x u (P.right j) = x (P.right j) + u j := by
  rw [addPairs,put_at,put_off (P.right_off j),add_zero]

def shear (a : ℝ) (x : ι → ℝ) (i : ι) :=
  x i + put P.right (fun j => a*x (P.left j)) i

lemma shear_left (a : ℝ) (x : ι → ℝ) (j : Fin (b+1)) :
    P.shear a x (P.left j) = x (P.left j) := by rw [shear,put_off (P.left_off j),add_zero]

lemma shear_right (a : ℝ) (x : ι → ℝ) (j : Fin (b+1)) :
    P.shear a x (P.right j) = x (P.right j) + a*x (P.left j) := by rw [shear,put_at]

lemma shear_cancel (x : ι → ℝ) : P.shear 1 (P.shear (-1) x) = x := by
  funext i
  by_cases hi : i ∈ range P.right
  · obtain ⟨j,rfl⟩ := hi
    rw [shear_right,shear_right,shear_left]
    ring
  · rw [shear,shear,put_off hi,put_off hi,add_zero,add_zero]

lemma shear_preserves [Fintype ι] (a : ℝ) :
    MeasurePreserving (P.shear a) volume volume := by
  let r := fun i => if i ∈ range P.right then 1 else 0
  let f := fun i (x : ι → ℝ) (z : ℝ) => z + put P.right (fun j => a*x (P.left j)) i
  refine (triangular_volume r f ?_ ?_ ?_ ?_).1
  · intro i
    unfold f put
    apply Measurable.add (measurable_pi_apply _)
    apply Finset.measurable_fun_sum
    intro j _
    by_cases h : P.right j = i <;> simp only [h,ite_true,ite_false] <;> fun_prop
  · intro i x
    exact measurePreserving_add_right volume _
  · intro i x
    exact (Equiv.addRight _).bijective
  · intro i u v huv
    unfold f
    by_cases hi : i ∈ range P.right
    · have he (j) := huv (P.left j) (by simp only [r,ite_eq_left hi,ite_eq_right (P.left_off j)];decide)
      simp_rw [he]
    · simp only [put_off hi]

def minima (x : ι → ℝ) (j : Fin b) :=
  min (x (P.left j.castSucc)) (x (P.right j.castSucc))

def amounts (c θ : ℝ) (x : ι → ℝ) :=
  insertTotal (Fin.last b) c (fun i => θ * P.minima x i)

def repair (c θ : ℝ) (x : ι → ℝ) := P.addPairs x (P.amounts c θ x)

lemma amounts_sum (c θ : ℝ) (x : ι → ℝ) : ∑ j, P.amounts c θ x j = c := insert_sum _ _ _

lemma amounts_nonneg {c θ : ℝ} (hθ : 0 ≤ θ) {x : ι → ℝ} (hx : 0 ≤ x)
    (hc : θ * (∑ i, P.minima x i) ≤ c) : 0 ≤ P.amounts c θ x := by
  apply (insert_nonneg_iff _ _ _).mpr
  rw [← Finset.mul_sum]
  exact ⟨fun i => mul_nonneg hθ (le_min (hx _) (hx _)),hc⟩

lemma amounts_cast (c θ : ℝ) (x : ι → ℝ) (i : Fin b) :
    P.amounts c θ x i.castSucc = θ * P.minima x i := by
  simp [amounts,insertTotal,Fin.insertNth_last']

end RepairSites
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace RepairSites
variable {ι : Type} {b : ℕ} (P : RepairSites ι b)

def expandLeft (c θ : ℝ) (x : ι → ℝ) (i : ι) :=
  x i + put P.left (P.amounts c θ (P.shear 1 x)) i

lemma conjugate (c θ : ℝ) (x : ι → ℝ) :
    P.shear 1 (P.expandLeft c θ x) = P.repair c θ (P.shear 1 x) := by
  funext i
  by_cases hi : i ∈ range P.right
  · obtain ⟨j,rfl⟩ := hi
    rw [shear_right,repair,add_right,shear_right,expandLeft,expandLeft,
      put_at,put_off (P.right_off j)]
    ring
  · simp only [shear,repair,addPairs,expandLeft,put_off hi,add_zero]

def order (i : ι) :=
  if i = P.left (Fin.last b) then 2 else if i ∈ range P.left then 1 else 0

def factor (θ : ℝ) (i : ι) := if P.order i = 1 then 1+θ else 1

lemma order_first (j : Fin b) : P.order (P.left j.castSucc) = 1 := by
  have he : P.left j.castSucc ≠ P.left (Fin.last b) :=
    fun h => Fin.castSucc_ne_last j (P.left.injective h)
  rw [order,ite_eq_right he,ite_eq_left (mem_range_self _)]

lemma order_other {i : ι} (hi : i ∉ range P.left) : P.order i = 0 := by
  rw [order,ite_eq_right (show i ≠ _ from fun h => hi ⟨_,h.symm⟩),ite_eq_right hi]

lemma minima_shear (x : ι → ℝ) (i : Fin b) :
    P.minima (P.shear 1 x) i = x (P.left i.castSucc) + min 0 (x (P.right i.castSucc)) := by
  rw [minima,shear_left,shear_right,one_mul,← min_add_add_left,add_zero,add_comm (x (P.left _))]

lemma volume_diagonal (c θ : ℝ) (i : ι) (x y : ι → ℝ)
    (h : ∀ j, P.order j < P.order i → x j = y j) :
    P.expandLeft c θ x i - P.expandLeft c θ y i = P.factor θ i * (x i - y i) := by
  by_cases hi : i ∈ range P.left
  · obtain ⟨l,rfl⟩ := hi
    rw [expandLeft,expandLeft,put_at,put_at]
    cases l using Fin.lastCases with
    | cast j =>
      have he := h (P.right j.castSucc) (by rw [P.order_first,P.order_other (P.right_off _)];decide)
      rw [factor,P.order_first,ite_eq_left rfl,amounts_cast,amounts_cast,
        minima_shear,minima_shear,he]
      ring
    | last =>
      have ho : P.order (P.left (Fin.last b)) = 2 := by simp [order]
      have he : P.minima (P.shear 1 x) = P.minima (P.shear 1 y) := by
        funext j
        rw [minima_shear,minima_shear,h (P.left j.castSucc)
          (by rw [P.order_first,ho];decide),h (P.right j.castSucc)
          (by rw [P.order_other (P.right_off _),ho];decide)]
      simp [amounts,he,factor,ho]
  · simp only [expandLeft,put_off hi,factor,P.order_other hi]
    simp

lemma factor_prod [Fintype ι] (θ : ℝ) : (∏ i, P.factor θ i) = (1+θ)^b := by
  have he : (∏ i, P.factor θ i) = ∏ j, P.factor θ (P.left j) := by
    symm
    exact Fintype.prod_of_injective _ P.left.injective _ _ (fun i hi => by
      simp [factor,P.order_other hi]) (fun _ => rfl)
  rw [he,Fin.prod_univ_castSucc]
  have ho : P.order (P.left (Fin.last b)) = 2 := by simp [order]
  simp [factor,P.order_first,ho]

lemma expand_meas [Fintype ι] (c θ : ℝ) : Measurable (P.expandLeft c θ) := by
  have hm : Measurable P.minima := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply _).min (measurable_pi_apply _)
  have ha : Measurable (fun x => P.amounts c θ (P.shear 1 x)) :=
    (insert_volume (Fin.last b)).measurable.comp (measurable_const.prodMk (Measurable.of_eval
      fun i => measurable_const.mul ((measurable_pi_apply i).comp
        (hm.comp (P.shear_preserves 1).measurable))))
  apply Measurable.of_eval
  intro i
  apply Measurable.add (measurable_pi_apply _)
  apply Finset.measurable_fun_sum
  intro j _
  by_cases hj : P.left j = i
  · simp only [hj,ite_true]
    exact (measurable_pi_apply _).comp ha
  · simp only [ite_eq_right hj];exact measurable_const

lemma repair_volume [Fintype ι] (c : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {f : (ι → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂volume) = ENNReal.ofReal ((1+θ)^b) * ∫⁻ x, f (P.repair c θ x) ∂volume := by
  have hm := hf.comp (P.shear_preserves 1).measurable
  have hp (i) : 0 < P.factor θ i := by unfold factor;split <;> positivity
  have h := triangular_change _ _ hp _ (P.expand_meas c θ) (P.volume_diagonal c θ) _ hm
  simp only [P.factor_prod,Function.comp_apply,P.conjugate] at h
  rw [← (P.shear_preserves 1).lintegral_comp hf,h,
    (P.shear_preserves 1).lintegral_comp (show Measurable (fun x => f (P.repair c θ x)) from ?_)]
  have hh := (hm.comp (P.expand_meas c θ)).comp (P.shear_preserves (-1)).measurable
  simp only [Function.comp_def,P.conjugate,P.shear_cancel] at hh
  exact hh

end RepairSites
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

def repairRate (b : ℕ) (δ c : ℝ) := c / ((1+δ)*b)

lemma repair_capacity {b : ℕ} {δ c t : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (ht : t ≤ (1+δ)*b) : repairRate b δ c * t ≤ c := by
  have hp : 0 < (1+δ)*(b:ℝ) := by positivity
  exact (mul_le_mul_of_nonneg_left ht (div_nonneg hc hp.le)).trans_eq (div_mul_cancel₀ _ hp.ne')

lemma repair_factor {b : ℕ} {δ c C α : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) (hu : c ≤ C) (hC : C ≤ δ*b) (hα : 2*C*δ ≤ α) :
    1-α ≤ Real.exp (-c) * (1 + repairRate b δ c)^b := by
  let a := (1+δ)*(b:ℝ)
  have ha : 0 < a := by unfold a;positivity
  have hba : (b:ℝ) ≤ a+c := by unfold a;nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have ht : c/(a+c) ≤ Real.log (1+c/a) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    exact le_of_eq (by field_simp;ring)
  have he : c*(a+c-b) ≤ α*(a+c) := by
    calc
      _ ≤ C*(2*δ*b) := by
        apply mul_le_mul hu _ (by linarith) (hc.trans hu)
        unfold a;linarith
      _ = 2*C*δ*b := by ring
      _ ≤ _ := mul_le_mul hα hba (by positivity) ((by positivity : 0 ≤ 2*c*δ).trans
        ((by gcongr : 2*c*δ ≤ 2*C*δ).trans hα))
  have hl : -α ≤ -c + b*(c/(a+c)) := by
    rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith
  apply le_trans (show 1-α ≤ Real.exp (-α) by linarith [Real.add_one_le_exp (-α)])
  change _ ≤ Real.exp (-c) * (1+c/a)^b
  rw [← Real.exp_log (by positivity : 0 < (1+c/a)^b),← Real.exp_add,Real.exp_le_exp,
    Real.log_pow]
  exact hl.trans (by gcongr)

lemma RepairSites.repair_integral {ι : Type} [Fintype ι] {b : ℕ}
    (P : RepairSites ι b) {δ c C α : ℝ} (hb : 0 < b) (hδ : 0 ≤ δ)
    (hc : 0 ≤ c) (hu : c ≤ C) (hC : C ≤ δ*b) (hα : 2*C*δ ≤ α)
    {f g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ x, ENNReal.ofReal (Real.exp (-c)) * f x ≤ g (P.repair c (repairRate b δ c) x)) :
    ENNReal.ofReal (1-α) * (∫⁻ x, f x ∂volume) ≤ ∫⁻ x, g x ∂volume := by
  have ht : 0 ≤ repairRate b δ c := by unfold repairRate;positivity
  rw [P.repair_volume c ht hg]
  apply le_trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (repair_factor hb hδ hc hu hC hα)) _)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm (ENNReal.ofReal (Real.exp _)),
    mul_assoc,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (lintegral_mono h) _
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

abbrev TailSite (r : ℕ) := Fin 4 × Fin r
abbrev TailData (r : ℕ) := TailSite r → ℝ
def tailRow {r : ℕ} (z : TailData r) (i : Fin 4) (l : Fin r) := z (i,l)

variable {b r k l : ℕ}

def bump (t : ℕ) (u : Fin (b+1) → ℝ) (m : ℕ) :=
  ∑ i, if t+i.val < m then u i else 0

lemma bump_mono {u : Fin (b+1) → ℝ} (hu : 0 ≤ u) {t t' m m' : ℕ}
    (h : m+t' ≤ m'+t) : bump t u m ≤ bump t' u m' := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> first | exact le_rfl | omega | exact hu i

lemma bump_full {t m : ℕ} (h : t+b < m) (u : Fin (b+1) → ℝ) :
    bump t u m = ∑ i, u i := by
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (by omega)

lemma bump_bound {u : Fin (b+1) → ℝ} (hu : 0 ≤ u) (t m : ℕ) :
    0 ≤ bump t u m ∧ bump t u m ≤ ∑ i, u i :=
  ⟨Finset.sum_nonneg fun i _ => ite_nonneg (hu i) le_rfl,
    Finset.sum_le_sum fun i _ => by split;exact le_rfl;exact hu i⟩

def offsetEmb (b r t : ℕ) (h : t+b < r) : Fin (b+1) ↪ Fin r :=
  ⟨fun i => ⟨t+i.val,by omega⟩,fun i j he => Fin.ext (by have := congrArg Fin.val he;dsimp at this;omega)⟩

def rowEmb (a : Fin 4) (b r t : ℕ) (h : t+b < r) : Fin (b+1) ↪ TailSite r :=
  ⟨fun i => (a,offsetEmb b r t h i),fun _ _ he =>
    (offsetEmb b r t h).injective (congrArg Prod.snd he)⟩

lemma put_row (a : Fin 4) {t : ℕ} (h : t+b < r) (u : Fin (b+1) → ℝ) (i : Fin 4) (m : ℕ) :
    prefixMass (tailRow (RepairSites.put (rowEmb a b r t h) u) i) m =
      if a = i then bump t u m else 0 := by
  unfold prefixMass tailRow RepairSites.put
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  by_cases he : a = i
  · subst i
    rw [ite_eq_left rfl,bump]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem (offsetEmb b r t h j) (Finset.mem_univ _) ?_]
    · rw [ite_eq_left (show rowEmb a b r t h j = (a,offsetEmb b r t h j) from rfl)]
      rfl
    · intro l _ hl
      rw [ite_eq_right (show rowEmb a b r t h j ≠ (a,l) from fun hh => hl (congrArg Prod.snd hh).symm)]
      simp
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    rw [ite_eq_right (show rowEmb a b r t h j ≠ (i,l) from fun hh => he (congrArg Prod.fst hh))]
    simp

namespace Parity

def sites (h : b+1 < r) (pos : Bool) : RepairSites (TailSite r) b :=
  if pos then
    ⟨rowEmb 2 b r 0 (by omega),rowEmb 1 b r 1 (by omega),fun i j he =>
      absurd (congrArg Prod.fst he) (by decide : (2:Fin 4) ≠ 1)⟩
  else
    ⟨rowEmb 0 b r 0 (by omega),rowEmb 3 b r 0 (by omega),fun i j he =>
      absurd (congrArg Prod.fst he) (by decide : (0:Fin 4) ≠ 3)⟩

def change (pos : Bool) (u : Fin (b+1) → ℝ) (i : Fin 4) (m : ℕ) :=
  if pos then (if 2 = i then bump 0 u m else 0) + (if 1 = i then bump 1 u m else 0)
  else (if 0 = i then bump 0 u m else 0) + (if 3 = i then bump 0 u m else 0)

lemma row_change (h : b+1 < r) (pos : Bool) (u : Fin (b+1) → ℝ) (z : TailData r)
    (i : Fin 4) (m : ℕ) :
    prefixMass (tailRow ((sites h pos).addPairs z u) i) m =
      prefixMass (tailRow z i) m + change pos u i m := by
  have ha (x y : Fin r → ℝ) : prefixMass (x+y) m = prefixMass x m + prefixMass y m := by
    simp only [prefixMass,Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  change prefixMass (tailRow z i + tailRow (RepairSites.put (sites h pos).left u) i +
    tailRow (RepairSites.put (sites h pos).right u) i) m = _
  rw [ha,ha,add_assoc]
  cases pos <;> simp only [sites,change,Bool.false_eq_true,ite_false,ite_true,put_row]

lemma pairs_nonneg (h : b+1 < r) (pos : Bool) {u : Fin (b+1) → ℝ} (hu : 0 ≤ u)
    {z : TailData r} (hz : 0 ≤ z) : 0 ≤ (sites h pos).addPairs z u := by
  have hp (a : Fin (b+1) ↪ TailSite r) (i) : 0 ≤ RepairSites.put a u i :=
    Finset.sum_nonneg fun j _ => by split;exact hu j;exact le_rfl
  exact fun i => add_nonneg (add_nonneg (hz i) (hp _ i)) (hp _ i)

lemma change_loss (pos : Bool) {u : Fin (b+1) → ℝ} (hu : 0 ≤ u)
    {m n : ℕ} (h : n ≤ m) (h' : m ≤ n+1) :
    0 ≤ change pos u 0 m - change pos u 1 m + (change pos u 2 n - change pos u 3 n) := by
  cases pos <;> norm_num [change]
  · exact bump_mono hu (by omega)
  · linarith [show bump 1 u m ≤ bump 0 u n from bump_mono hu (by omega)]

end Parity
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {l r k : ℕ}

abbrev Rows (k : ℕ) := Fin 4 → Fin k → ℝ

def rowSum (x : Rows k) (i : Fin 4) := ∑ j, x i j
def oddLoss (x : Rows k) := rowSum x 0 - rowSum x 1
def evenLoss (x : Rows k) := rowSum x 2 - rowSum x 3
def downTotal (x : Rows k) := rowSum x 0 + rowSum x 2

lemma prefix_after (x : Fin k → ℝ) {m : ℕ} (hm : k ≤ m) :
    prefixMass x m = ∑ i, x i := by
  exact Finset.sum_congr rfl fun i _ => ite_eq_left (by omega)

lemma raw_end (x : Rows k) : rawLoss x (2*k) = oddLoss x + evenLoss x := by
  rw [rawLoss,show (2*k+1)/2 = k by omega,show 2*k/2 = k by omega]
  simp only [prefix_full];rfl

namespace Parity
variable (x : Rows l) (z : TailData r) (t : Fin 4 → ℝ)

def joinRows : Rows (l+r+1) :=
  fun i => Fin.snoc (α := fun _ => ℝ) (Fin.append (x i) (tailRow z i)) (t i)

lemma join_nonneg : (∀ i, 0 ≤ joinRows x z t i) ↔
    (∀ i, 0 ≤ x i) ∧ 0 ≤ z ∧ 0 ≤ t := by
  constructor
  · intro h
    refine ⟨fun i j => ?_,?_,fun i => ?_⟩
    · simpa [joinRows] using (show 0 ≤ joinRows x z t i (Fin.castAdd r j).castSucc
        from h i _)
    · rintro ⟨i,j⟩
      simpa only [joinRows,tailRow,Fin.snoc_castSucc,Fin.append_right,Pi.zero_apply] using
        (show 0 ≤ joinRows x z t i (Fin.natAdd l j).castSucc from h i _)
    · simpa [joinRows] using (show 0 ≤ joinRows x z t i (Fin.last _) from h i _)
  · rintro ⟨hx,hz,ht⟩ i j
    cases j using Fin.lastCases with
    | last => simpa [joinRows] using ht i
    | cast j =>
      change 0 ≤ joinRows x z t i j.castSucc
      cases j using Fin.addCases with
      | left j => simpa [joinRows] using hx i j
      | right j => simpa only [joinRows,tailRow,Fin.snoc_castSucc,Fin.append_right,Pi.zero_apply] using hz (i,j)

lemma join_prefix (i : Fin 4) (m : ℕ) :
    prefixMass (joinRows x z t i) m = prefixMass (x i) m +
      prefixMass (tailRow z i) (m-l) + if l+r < m then t i else 0 := by
  unfold prefixMass joinRows
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_add]
  simp only [Fin.val_castSucc,Fin.snoc_castSucc,Fin.val_last,Fin.snoc_last,Fin.val_castAdd,
    Fin.append_left,Fin.val_natAdd,Fin.append_right]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> first | rfl | omega

lemma join_sum (i : Fin 4) :
    rowSum (joinRows x z t) i = rowSum x i + (∑ j, tailRow z i j) + t i := by
  rw [rowSum,← prefix_full,join_prefix,prefix_after _ (by omega),prefix_after _ (by omega),
    ite_eq_left (by omega)]
  rfl

lemma join_start (i : Fin 4) {m : ℕ} (hm : m ≤ l) :
    prefixMass (joinRows x z t i) m = prefixMass (x i) m := by
  rw [join_prefix,Nat.sub_eq_zero_of_le hm,prefix_zero,ite_eq_right (by omega),add_zero,add_zero]

lemma join_loss {m : ℕ} (hm : m ≤ 2*l) :
    rawLoss (joinRows x z t) m = rawLoss x m := by
  rw [rawLoss,rawLoss,join_start _ _ _ _ (by omega),join_start _ _ _ _ (by omega),
    join_start _ _ _ _ (by omega),join_start _ _ _ _ (by omega)]

variable {b : ℕ} (h : b+1 < r) (pos : Bool) (u : Fin (b+1) → ℝ) (y : Rows l)

lemma shifted_sum (i : Fin 4) :
    rowSum (joinRows y ((sites h pos).addPairs z u) t) i =
    rowSum (joinRows x z t) i + (rowSum y i - rowSum x i) + change pos u i r := by
  rw [join_sum,join_sum,← prefix_full,row_change,prefix_full]
  ring

lemma shifted_loss {m : ℕ} (hm : 2*l ≤ m) (hs : rawLoss x (2*l) = rawLoss y (2*l))
    (hu : 0 ≤ u) : rawLoss (joinRows x z t) m ≤
      rawLoss (joinRows y ((sites h pos).addPairs z u) t) m := by
  have he := change_loss pos hu (show m/2-l ≤ (m+1)/2-l by omega) (by omega)
  simp only [raw_end,oddLoss,evenLoss,rowSum] at hs
  have h₁ : l ≤ (m+1)/2 := by omega
  have h₂ : l ≤ m/2 := by omega
  simp only [rawLoss,join_prefix,row_change,prefix_after (x _) h₁,
    prefix_after (x _) h₂,prefix_after (y _) h₁,prefix_after (y _) h₂]
  linarith

lemma shifted_win (hw : winsSegment (joinRows x z t)) (hu : 0 ≤ u)
    (hs : rawLoss x (2*l) = rawLoss y (2*l)) (hy : ∀ i, 0 ≤ y i)
    (hp : ∀ m ≤ 2*l, 0 ≤ rawLoss y m) :
    winsSegment (joinRows y ((sites h pos).addPairs z u) t) := by
  obtain ⟨_,hz,ht⟩ := (join_nonneg x z t).mp hw.1
  refine ⟨(join_nonneg _ _ _).mpr ⟨hy,pairs_nonneg h pos hu hz,ht⟩,fun m hm => ?_⟩
  rcases le_total m (2*l) with h'|h'
  · rw [join_loss _ _ _ h'];exact hp m h'
  · exact (hw.2 _ hm).trans (shifted_loss x z t h pos u y h' hs hu)

end Parity
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace Parity
variable {b r l : ℕ} (x y : Rows l) (z : TailData r) (t : Fin 4 → ℝ)

def positive := decide (oddLoss x ≤ oddLoss y)
def cost := |oddLoss y - oddLoss x|

lemma shift_bounds {u : Fin (b+1) → ℝ} (hu : 0 ≤ u) (pos : Bool) (i : Fin 4) (m : ℕ) :
    change pos u i m ≤ ∑ j, u j := by
  have hn : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun i _ => hu i
  cases pos <;> fin_cases i <;> norm_num [change] <;>
    first | exact hn | exact (bump_bound hu _ _).2

lemma shift_totals (h : b+1 < r) {u : Fin (b+1) → ℝ}
    (hc : ∑ j, u j = cost x y) (hs : rawLoss x (2*l) = rawLoss y (2*l)) :
    let a := joinRows x z t
    let d := joinRows y ((sites h (positive x y)).addPairs z u) t
    oddLoss d = oddLoss a ∧ evenLoss d = evenLoss a ∧
    downTotal d + downTotal x = downTotal a + downTotal y + cost x y := by
  have h₀ : bump 0 u r = cost x y := (bump_full (by omega) u).trans hc
  have h₁ : bump 1 u r = cost x y := (bump_full (by omega) u).trans hc
  rw [raw_end,raw_end] at hs
  dsimp only
  simp only [oddLoss,evenLoss,downTotal,shifted_sum x z t h (positive x y) u y]
  by_cases he : oddLoss x ≤ oddLoss y
  · have hc' : cost x y = oddLoss y - oddLoss x := abs_of_nonneg (sub_nonneg.mpr he)
    norm_num [positive,he,change,h₀,h₁,hc']
    unfold oddLoss evenLoss at *
    constructor
    · ring
    constructor <;> linarith
  · have hc' : cost x y = -(oddLoss y - oddLoss x) := abs_of_neg (sub_neg.mpr (lt_of_not_ge he))
    norm_num [positive,he,change,h₀,h₁,hc']
    unfold oddLoss evenLoss at *
    constructor
    · ring
    constructor <;> linarith

lemma cost_bound {R : ℝ} {x y : Rows l} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 ≤ rawLoss x (2*l)) (hs' : rawLoss x (2*l) = rawLoss y (2*l))
    (hu : downTotal x ≤ R) (hv : downTotal y ≤ R) : cost x y ≤ 2*R := by
  have hx' (i) : 0 ≤ rowSum x i := Finset.sum_nonneg fun j _ => hx i j
  have hy' (i) : 0 ≤ rowSum y i := Finset.sum_nonneg fun j _ => hy i j
  rw [cost,abs_le]
  simp only [raw_end,oddLoss,evenLoss,downTotal] at *
  constructor <;> linarith [hx' 0,hx' 1,hx' 2,hx' 3,hy' 0,hy' 1,hy' 2,hy' 3]

def correct (h : b+1 < r) (δ : ℝ) (x y : Rows l) (z : TailData r) :=
  (sites h (positive x y)).repair (cost x y) (repairRate b δ (cost x y)) z

lemma parityRepair (h : b+1 < r) (hb : 0 < b) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hw : winsSegment (joinRows x z t)) (hy : ∀ i, 0 ≤ y i)
    (hp : ∀ m ≤ 2*l, 0 ≤ rawLoss y m) (hs : rawLoss x (2*l) = rawLoss y (2*l))
    (hxR : downTotal x ≤ R) (hyR : downTotal y ≤ R)
    (ht : ∀ pos, (∑ i, (sites h pos).minima z i) ≤ (1+δ)*b) :
    let a := joinRows x z t
    let d := joinRows y (correct h δ x y z) t
    winsSegment d ∧ oddLoss d = oddLoss a ∧ evenLoss d = evenLoss a ∧
    downTotal d + downTotal x = downTotal a + downTotal y + cost x y ∧
    cost x y ≤ 2*R ∧ ∀ i, rowSum d i ≤ rowSum a i + 3*R := by
  let P := sites h (positive x y)
  let θ := repairRate b δ (cost x y)
  let u := P.amounts (cost x y) θ z
  have hc : 0 ≤ cost x y := abs_nonneg _
  have hc' : ∑ j, u j = cost x y := P.amounts_sum _ _ _
  obtain ⟨hx,hz,_⟩ := (join_nonneg x z t).mp hw.1
  have hu : 0 ≤ u := P.amounts_nonneg (by unfold θ repairRate;positivity) hz
    (repair_capacity hb hδ hc (ht _))
  obtain ⟨ho,he,hd⟩ := shift_totals x y z t h hc' hs
  have hs0 : 0 ≤ rawLoss x (2*l) := by rw [hs];exact hp _ le_rfl
  have hcost := cost_bound hx hy hs0 hs hxR hyR
  refine ⟨shifted_win x z t h _ u y hw hu hs hy hp,ho,he,hd,hcost,fun i => ?_⟩
  have hle := shift_bounds hu (positive x y) i r
  rw [hc'] at hle
  have hx' : 0 ≤ rowSum x i := Finset.sum_nonneg fun j _ => hx i j
  have hy' (i) : 0 ≤ rowSum y i := Finset.sum_nonneg fun j _ => hy i j
  have hv : rowSum y i ≤ R := by
    have hh := hp _ le_rfl
    rw [raw_end,oddLoss,evenLoss] at hh
    unfold downTotal at hyR
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl|rfl|rfl|rfl <;> linarith [hy' 0,hy' 1,hy' 2,hy' 3]
  exact (shifted_sum x z t h (positive x y) u y i).le.trans (by linarith)

end Parity
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
variable {k l r : ℕ}

lemma curry_volume (α β : Type) [Fintype α] [Fintype β] :
    MeasurePreserving (MeasurableEquiv.curry α β ℝ) volume volume := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry α β ℝ).symm
  refine ⟨(MeasurableEquiv.curry α β ℝ).symm.measurable,?_⟩
  symm
  rw [volume_pi]
  apply Measure.pi_eq
  intro s hs
  have he : (MeasurableEquiv.curry α β ℝ).symm ⁻¹' univ.pi s =
      univ.pi (fun i => univ.pi (fun j => s (i,j))) := by
    ext x
    simp [Set.mem_pi,Prod.forall]
  rw [MeasurableEquiv.map_apply,he,volume_pi_pi,Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun _ _ => volume_pi_pi _

def parityIndex (l : ℕ) : Fin l ⊕ Fin l ≃ Fin (2*l) where
  toFun
    | .inl i => ⟨2*i.val,by omega⟩
    | .inr i => ⟨2*i.val+1,by omega⟩
  invFun i := if i.val%2 = 0 then .inl ⟨i.val/2,by omega⟩ else .inr ⟨i.val/2,by omega⟩
  left_inv := by
    rintro (i|i) <;> dsimp only <;> split <;> first | omega | congr 1;exact Fin.ext (by dsimp;omega)
  right_inv := by
    intro i
    dsimp only
    by_cases h : i.val%2=0
    · rw [ite_eq_left h];exact Fin.ext (by dsimp;omega)
    · rw [ite_eq_right h];exact Fin.ext (by dsimp;omega)

def unzip (v : Fin (2*l) → ℝ) : (Fin l → ℝ) × (Fin l → ℝ) :=
  (fun i => v (parityIndex l (.inl i)),fun i => v (parityIndex l (.inr i)))

lemma unzip_volume (l : ℕ) : MeasurePreserving (unzip (l := l)) volume volume := by
  have h := volume_preserving_arrowCongr' (parityIndex l).symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id _)
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin l ⊕ Fin l => ℝ)).comp h

lemma unzip_prefix (v : Fin (2*l) → ℝ) (m : ℕ) :
    prefixMass v m =
      prefixMass (unzip v).1 ((m+1)/2) + prefixMass (unzip v).2 (m/2) := by
  rw [prefixMass,← Equiv.sum_comp (parityIndex l),Fintype.sum_sum_type]
  apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro i _
  · unfold unzip
    simp only [show (parityIndex l (.inl i)).val = 2*i.val from rfl,
      show (2*i.val < m) = (i.val < (m+1)/2) by apply propext;omega]
  · unfold unzip
    simp only [show (parityIndex l (.inr i)).val = 2*i.val+1 from rfl,
      show (2*i.val+1 < m) = (i.val < m/2) by apply propext;omega]

lemma unzip_total (v : Fin (2*l) → ℝ) :
    ∑ i, v i = (∑ i, (unzip v).1 i) + (∑ i, (unzip v).2 i) := by
  rw [← Equiv.sum_comp (parityIndex l),Fintype.sum_sum_type]
  rfl

def alternate (d u : Fin (2*l) → ℝ) : Rows l :=
  ![(unzip d).1,(unzip u).1,(unzip d).2,(unzip u).2]

lemma alternate_loss (d u : Fin (2*l) → ℝ) (m : ℕ) :
    rawLoss (alternate d u) m = prefixMass d m - prefixMass u m := by
  rw [unzip_prefix d,unzip_prefix u]
  simp [rawLoss,alternate]
  ring

lemma alternate_nonneg (d u : Fin (2*l) → ℝ) :
    (∀ i, 0 ≤ alternate d u i) ↔ 0 ≤ d ∧ 0 ≤ u := by
  have h (v : Fin (2*l) → ℝ) : 0 ≤ v ↔ 0 ≤ (unzip v).1 ∧ 0 ≤ (unzip v).2 := by
    constructor
    · exact fun h => ⟨fun i => h _,fun i => h _⟩
    · rintro ⟨h₁,h₂⟩ i
      obtain ⟨j|j,rfl⟩ := (parityIndex l).surjective i
      · exact h₁ j
      · exact h₂ j
  rw [h d,h u]
  constructor
  · intro h;exact ⟨⟨h 0,h 2⟩,h 1,h 3⟩
  · rintro ⟨⟨ha,hb⟩,hc,hd⟩ i
    fin_cases i
    · exact ha
    · exact hc
    · exact hb
    · exact hd

lemma alternate_volume (l : ℕ) :
    MeasurePreserving (Function.uncurry (alternate (l := l))) volume volume := by
  let A := Fin l → ℝ
  have h := (unzip_volume l).prod (unzip_volume l)
  have h₁ := (volume_preserving_finTwoArrow A).symm _
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => A)
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv.trans (Equiv.swap 1 2)
  have h₃ := volume_preserving_arrowCongr' e (MeasurableEquiv.refl A) (MeasurePreserving.id _)
  have hp := h₃.comp (h₂.comp ((h₁.prod h₁).comp h))
  convert hp using 1
  funext x i
  fin_cases i <;> rfl

lemma append_volume (l r : ℕ) :
    MeasurePreserving (Function.uncurry (Fin.append (m := l) (n := r) (α := ℝ))) volume volume := by
  have h := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin l ⊕ Fin r => ℝ)
  have hp := (volume_preserving_arrowCongr' (finSumFinEquiv (m := l) (n := r))
    (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _)).comp h
  convert hp using 1
  funext x i
  cases i using Fin.addCases with
  | left i =>
    rw [Function.uncurry_apply_pair,Fin.append_left]
    change _ = (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin r => ℝ)).symm x
      (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))
    rw [Equiv.symm_apply_apply];rfl
  | right i =>
    rw [Function.uncurry_apply_pair,Fin.append_right]
    change _ = (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin l ⊕ Fin r => ℝ)).symm x
      (finSumFinEquiv.symm (finSumFinEquiv (.inr i)))
    rw [Equiv.symm_apply_apply];rfl

def appendRows (x : Rows l) (z : TailData r) : Rows (l+r) :=
  fun i => Fin.append (x i) (tailRow z i)

lemma appendRows_volume (l r : ℕ) :
    MeasurePreserving (Function.uncurry (appendRows (l := l) (r := r))) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure (Rows l))).prod (curry_volume (Fin 4) (Fin r))
  have h₁ := (volume_measurePreserving_arrowProdEquivProdArrow
    (Fin l → ℝ) (Fin r → ℝ) (Fin 4)).symm _
  have h₂ := volume_preserving_pi (fun _ : Fin 4 => append_volume l r)
  exact h₂.comp (h₁.comp h)
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {a q r : ℕ}

lemma prefix_volume (q : ℕ) :
    MeasurePreserving (fun p : ℝ × FreePrefix q => (p.2.1,ups p.1 p.2)) volume volume := by
  let D := Fin (q+1) → ℝ
  let U := Fin q → ℝ
  have h₁ : MeasurePreserving (fun p : ℝ × D × U => (p.2.1,p.1,p.2.2)) volume volume := by
    have hs : MeasurePreserving (@Prod.swap ℝ D) volume volume :=
      ⟨measurable_swap,Measure.prod_swap⟩
    exact volume_preserving_prodAssoc.comp ((hs.prod (MeasurePreserving.id (volume : Measure U))).comp
      (volume_preserving_prodAssoc.symm _))
  have hm : Measurable (fun p : D × ℝ => (∑ i, p.1 i) - p.2) := by unfold D;fun_prop
  have hs := (MeasurePreserving.id (volume : Measure D)).skew_product
    (g := fun d (s : ℝ) => (∑ i, d i)-s) hm
    (μc := volume) (μd := volume) (Eventually.of_forall fun d =>
      (Measure.measurePreserving_sub_left volume _).map_eq)
  have h₂ := volume_preserving_prodAssoc.comp (((hs.prod (MeasurePreserving.id
    (volume : Measure U)))).comp (volume_preserving_prodAssoc.symm _))
  exact ((MeasurePreserving.id (volume : Measure D)).prod (insert_volume (Fin.last q))).comp
    (h₂.comp h₁)

def rows (s : ℝ) (x : FreePrefix (2*a+1)) : Rows (a+1) :=
  alternate (l := a+1) x.1 (ups s x)

lemma rows_volume (a : ℕ) : MeasurePreserving (Function.uncurry (rows (a := a))) volume volume :=
  (alternate_volume (a+1)).comp (prefix_volume (2*a+1))

lemma rows_loss (s : ℝ) (x : FreePrefix (2*a+1)) (m : ℕ) :
    rawLoss (rows s x) m = prefixMass x.1 m - prefixMass (ups s x) m :=
  alternate_loss _ _ _

lemma rows_end (s : ℝ) (x : FreePrefix (2*a+1)) :
    rawLoss (rows s x) (2*(a+1)) = s := by
  rw [rows_loss,show 2*(a+1) = 2*a+1+1 by omega,prefix_full,prefix_full,ups_sum,total]
  ring

lemma rows_total (s : ℝ) (x : FreePrefix (2*a+1)) : downTotal (rows s x) = total x :=
  (unzip_total (l := a+1) x.1).symm

lemma rows_allowed (s : ℝ) (x : FreePrefix (2*a+1)) : allowed s x ↔ winsSegment (rows s x) := by
  rw [allowed_iff,winsSegment,← and_assoc]
  refine and_congr (alternate_nonneg (l := a+1) x.1 (ups s x)).symm ?_
  simp only [rows_loss,sub_nonneg,show 2*(a+1)=2*a+1+1 by omega]

def concatRows (s : ℝ) (x : FreePrefix (2*a+1)) (z : TailData r) :=
  appendRows (rows s x) z

lemma concat_volume (a r : ℕ) :
    MeasurePreserving (fun p : ℝ × FreePrefix (2*a+1) × TailData r =>
      concatRows p.1 p.2.1 p.2.2) volume volume :=
  (appendRows_volume (a+1) r).comp (((rows_volume a).prod
    (MeasurePreserving.id _)).comp (volume_preserving_prodAssoc.symm _))

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Parity
variable {l r k : ℕ}

def freeTotals (x : Rows k) (w : Fin 2 → ℝ) := w + ![rowSum x 0,rowSum x 2]

def terminal (a b : Fin 2 → ℝ) (x : Rows k) (w : Fin 2 → ℝ) : Fin 4 → ℝ :=
  fun i => profileTotals a b (freeTotals x w) i - rowSum x i

def closeRows (a b : Fin 2 → ℝ) (x : Rows k) (w : Fin 2 → ℝ) : Rows (k+1) :=
  restoreFour (eliminateLast k) (profileTotals a b (freeTotals x w)) x

lemma close_join (a b : Fin 2 → ℝ) (x : Rows l) (z : TailData r) (w : Fin 2 → ℝ) :
    closeRows a b (appendRows x z) w =
      joinRows x z (terminal a b (appendRows x z) w) := by
  funext i
  rw [closeRows,restoreFour,eliminateLast,insertTotal,Fin.insertNth_last']
  rfl

lemma closed_ends (a b : Fin 2 → ℝ) (x : Rows k) (w : Fin 2 → ℝ) :
    oddLoss (closeRows a b x w) = a 0 - b 0 ∧ evenLoss (closeRows a b x w) = a 1 - b 1 := by
  simp [oddLoss,evenLoss,rowSum,closeRows,restoreFour,insert_sum,profileTotals]

lemma terminal_down (a b : Fin 2 → ℝ) (x : Rows k) (w : Fin 2 → ℝ) :
    terminal a b x w 0 = w 0 ∧ terminal a b x w 2 = w 1 := by
  simp [terminal,profileTotals,freeTotals]

lemma close_unique (a b w : Fin 2 → ℝ) (x : Rows l) (z : TailData r) (t : Fin 4 → ℝ)
    (ht : t 0 = w 0 ∧ t 2 = w 1)
    (ho : oddLoss (joinRows x z t) = a 0-b 0) (he : evenLoss (joinRows x z t) = a 1-b 1) :
    closeRows a b (appendRows x z) w = joinRows x z t := by
  rw [close_join]
  have hs := closed_ends a b (appendRows x z) w
  rw [close_join] at hs
  have hd := terminal_down a b (appendRows x z) w
  let t' := terminal a b (appendRows x z) w
  change t' 0 = _ ∧ t' 2 = _ at hd
  change oddLoss (joinRows x z t') = _ ∧ evenLoss (joinRows x z t') = _ at hs
  simp only [oddLoss,evenLoss,join_sum] at ho he hs
  have ht' : t' = t := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl|rfl|rfl|rfl <;> linarith [hs.1,hs.2,hd.1,hd.2,ht.1,ht.2]
  exact congrArg (joinRows x z) ht'

lemma free_preserves (k : ℕ) : MeasurePreserving (fun p : Rows k × (Fin 2 → ℝ) =>
    (freeTotals p.1 p.2,p.1)) volume volume := by
  have ht : Measurable (fun p : Rows k × (Fin 2 → ℝ) => freeTotals p.1 p.2) := by
    apply Measurable.of_eval
    intro i
    fin_cases i <;> simp [freeTotals,rowSum] <;> fun_prop
  have hp := (MeasurePreserving.id (volume : Measure (Rows k))).skew_product (g := freeTotals)
    ht (μc := volume) (μd := volume) (Eventually.of_forall fun x =>
      (measurePreserving_add_right volume _).map_eq)
  have hs : MeasurePreserving (@Prod.swap (Rows k) (Fin 2 → ℝ)) volume volume :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact hs.comp hp

def finish (a b : Fin 2 → ℝ) (x : Rows k) (w : Fin 2 → ℝ) :=
  pairedInterior a b (freeTotals x w,x)

lemma finish_preserves (k : ℕ) (a b : Fin 2 → ℝ) :
    MeasurePreserving (Function.uncurry (finish (k := k) a b)) volume volume :=
  (paired_preserves a b).comp (free_preserves k)

lemma finish_steps (a b : Fin 2 → ℝ) (x : Rows k) (w : Fin 2 → ℝ) :
    segmentSteps a b (finish a b x w) = closeRows a b x w := by
  change segmentSteps a b (rebuild a (closeRows a b x w)) = _
  exact segmentSteps_rebuild (restored_realizes a b (freeTotals x w) x)

end Parity
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n a r : ℕ} {j : Fin (2*n)} {e : Edge n}

namespace Window
open Parity
variable (W : Window j e (a+1+r))

def thread (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x : FreePrefix (2*a+1)) (z : TailData r) : CutArrays j :=
  W.pack (o,finish (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))
    (Bridge.concatRows s x z) w)

lemma thread_fixed (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ) (x y : FreePrefix (2*a+1))
    (z v : TailData r) : W.fixed (W.thread o w s x z) (W.thread o w s y v) :=
  W.fixed_pack o _ _

lemma thread_increments (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x : FreePrefix (2*a+1)) (z : TailData r) :
    W.increments (W.thread o w s x z) =
      closeRows (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))
        (appendRows (Bridge.rows s x) z) w := by
  rw [thread,W.increments_pack,finish_steps];rfl

lemma thread_start (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x : FreePrefix (2*a+1)) (z : TailData r) {m : ℕ} (hm : m ≤ 2*(a+1)) :
    rawLoss (W.increments (W.thread o w s x z)) m = rawLoss (Bridge.rows s x) m := by
  rw [W.thread_increments,close_join,join_loss _ _ _ hm]

lemma thread_allowed (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x : FreePrefix (2*a+1)) (z : TailData r) (h : admissible j e (W.thread o w s x z)) :
    Bridge.allowed s x := by
  have hw := W.win_steps h
  rw [W.thread_increments,close_join] at hw
  exact (Bridge.rows_allowed _ _).mpr ⟨((join_nonneg _ _ _).mp hw.1).1,
    fun m hm => (W.thread_start o w s x z hm) ▸ (W.win_steps h).2 m (by omega)⟩

abbrev ThreadSpace (a r : ℕ) :=
  (Fin 2 → ℝ) × ℝ × FreePrefix (2*a+1) × TailData r

def threaded (o : W.Exterior) (p : ThreadSpace a r) :=
  W.thread o p.1 p.2.1 p.2.2.1 p.2.2.2

lemma thread_preserves (o : W.Exterior) :
    MeasurePreserving (fun p : ThreadSpace a r =>
      finish (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))
        (Bridge.concatRows p.2.1 p.2.2.1 p.2.2.2) p.1) volume volume := by
  have hs : MeasurePreserving (@Prod.swap (Fin 2 → ℝ) (Rows (a+1+r))) volume volume :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have hp := (finish_preserves (a+1+r) (W.first (W.pack (o,0))) (W.lastValues (W.pack (o,0)))).comp (hs.comp
    ((MeasurePreserving.id (volume : Measure (Fin 2 → ℝ))).prod (Bridge.concat_volume a r)))
  simp only [Function.comp_def,Function.uncurry,Prod.map,Prod.fst_swap,Prod.snd_swap,id_eq] at hp
  exact hp

lemma threaded_meas (o : W.Exterior) : Measurable (W.threaded o) :=
  (W.pack_preserves.measurable.comp measurable_prodMk_left).comp (W.thread_preserves o).measurable

lemma thread_integral {f : CutArrays j → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ D, f D ∂volume) = ∫⁻ o : W.Exterior, ∫⁻ w : Fin 2 → ℝ, ∫⁻ s : ℝ,
      ∫⁻ x : FreePrefix (2*a+1), ∫⁻ z : TailData r,
        f (W.thread o w s x z) ∂volume ∂volume ∂volume ∂volume ∂volume := by
  rw [← W.pack_preserves.lintegral_comp hf]
  have h : Measurable (fun y => f (W.pack y)) := hf.comp W.pack_preserves.measurable
  rw [Measure.volume_eq_prod,lintegral_prod _ h.aemeasurable]
  apply lintegral_congr
  intro o
  have he := (W.thread_preserves o).lintegral_comp (h.comp (measurable_prodMk_left (x := o)))
  apply he.symm.trans
  have hm : Measurable (fun p => f (W.threaded o p)) := hf.comp (W.threaded_meas o)
  apply (lintegral_prod _ hm.aemeasurable).trans
  apply lintegral_congr
  intro w
  have hw := hm.comp (measurable_prodMk_left (x := w))
  apply (lintegral_prod _ hw.aemeasurable).trans
  apply lintegral_congr
  intro s
  exact lintegral_prod _ (hw.comp (measurable_prodMk_left (x := s))).aemeasurable

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n a r b q : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma Side.valid_six (s : Side n q) {D E : Vertex n → ℝ}
    (he : s.fixed D E) (h : ValidDual D) (hl : s.lowFloors D)
    (hd : 0 ≤ s.down E) (hu : 0 ≤ s.up E)
    (ht : (∑ i, s.down E i) ≤ 6*((q+1:ℕ):ℝ)) : ValidDual E := by
  apply s.valid_above he h hd hu
  intro i
  have hp := s.endpoint_fixed he 0 (Or.inl rfl)
  linarith [hl i,(s.valley_bounds hd hu i).1]

namespace Window
open Parity

lemma valid_growth (W : Window j e q) {D E : CutArrays j}
    (he : W.fixed D E) (h : admissible j e D) (hg : W.good D)
    (hw : winsSegment (W.increments E)) {R : ℝ} (hr : R ≤ ((q+1:ℕ):ℝ))
    (ht : ∀ i, rowSum (W.increments E) i ≤ rowSum (W.increments D) i + 3*R) :
    admissible j e E := by
  have hb (i) : W.totals E i ≤ 6*((q+1:ℕ):ℝ) := by
    have hi : W.totals E i ≤ W.totals D i + 3*R := ht i
    linarith [(hg.2.1 i).2]
  exact ⟨W.front.valid_six he.1 h.1 hg.1.1 (hw.1 2) (hw.1 3) (hb 2),
    W.back.valid_six he.2 h.2.1 hg.1.2 (hw.1 0) (hw.1 1) (hb 0),
    W.win_edit he h.2.2 hw⟩

lemma energy_total (W : Window j e q) {D E : CutArrays j} (he : W.fixed D E) :
    dualEnergy E.1 + dualEnergy E.2 - (dualEnergy D.1 + dualEnergy D.2) =
    downTotal (W.increments E) - downTotal (W.increments D) := by
  change _ = ((∑ i, W.back.down E.2 i) + ∑ i, W.front.down E.1 i) -
    ((∑ i, W.back.down D.2 i) + ∑ i, W.front.down D.1 i)
  linarith [W.front.energy_diff he.1,W.back.energy_diff he.2]

variable (W : Window j e (a+1+r)) (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x y : FreePrefix (2*a+1)) (z : TailData r)

def moveTail (h : b+1 < r) (δ : ℝ) :=
  correct h δ (Bridge.rows s x) (Bridge.rows s y) z

lemma repair_admissible (h : b+1 < r) (hb : 0 < b) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hr : R ≤ ((a+1+r+1:ℕ):ℝ))
    (ha : admissible j e (W.thread o w s x z)) (hg : W.good (W.thread o w s x z))
    (hy : Bridge.allowed s y) (hxR : Bridge.total x ≤ R) (hyR : Bridge.total y ≤ R)
    (ht : ∀ pos, (∑ i, (sites h pos).minima z i) ≤ (1+δ)*b) :
    let D := W.thread o w s x z
    let E := W.thread o w s y (moveTail s x y z h δ)
    admissible j e E ∧
      dualEnergy E.1 + dualEnergy E.2 + Bridge.total x =
        dualEnergy D.1 + dualEnergy D.2 + Bridge.total y +
          cost (Bridge.rows s x) (Bridge.rows s y) := by
  let A := W.first (W.pack (o,0))
  let B := W.lastValues (W.pack (o,0))
  let v := appendRows (Bridge.rows s x) z
  let t := terminal A B v w
  let z' := moveTail s x y z h δ
  have hw := W.win_steps ha
  rw [W.thread_increments,close_join] at hw
  have hy' := (Bridge.rows_allowed s y).mp hy
  obtain ⟨hw',ho,he,hd,_,hu⟩ := parityRepair (R := R) (Bridge.rows s x) (Bridge.rows s y) z t h hb hδ
    hw hy'.1 hy'.2 (by rw [Bridge.rows_end,Bridge.rows_end])
    (by rw [Bridge.rows_total];exact hxR) (by rw [Bridge.rows_total];exact hyR) ht
  have hend := closed_ends A B (appendRows (Bridge.rows s x) z) w
  rw [close_join] at hend
  have h₁ : W.increments (W.thread o w s x z) = joinRows (Bridge.rows s x) z t := by
    rw [W.thread_increments,close_join]
  have h₂ : W.increments (W.thread o w s y z') = joinRows (Bridge.rows s y) z' t := by
    rw [W.thread_increments]
    exact close_unique A B w _ _ t (terminal_down A B v w) (ho.trans hend.1) (he.trans hend.2)
  have hf := W.thread_fixed o w s x y z z'
  constructor
  · exact W.valid_growth hf ha hg (by rw [h₂];exact hw') hr (by rw [h₁,h₂];exact hu)
  · have hi := W.energy_total hf
    rw [h₁,h₂] at hi
    rw [Bridge.rows_total,Bridge.rows_total] at hd
    change downTotal (joinRows (Bridge.rows s y) z' t) + Bridge.total x = _ at hd
    unfold z' at hi hd
    linarith

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n a r b q : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma Bridge.density_finite {s : ℝ} {x : FreePrefix q} : Bridge.density s x ≠ ⊤ := by
  unfold Bridge.density
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

namespace Window
open Parity
variable (W : Window j e (a+1+r)) (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x y : FreePrefix (2*a+1)) (z : TailData r)

def safeTail (h : b+1 < r) (δ R : ℝ) :=
  W.good (W.thread o w s x z) ∧ Bridge.total x ≤ R ∧
    ∀ pos, (∑ i, (sites h pos).minima z i) ≤ (1+δ)*b

lemma swap_density (h : b+1 < r) (hb : 0 < b) {δ R : ℝ} (hδ : 0 ≤ δ)
    (hr : R ≤ ((a+1+r+1:ℕ):ℝ))
    (ha : admissible j e (W.thread o w s x z)) (hg : W.safeTail o w s x z h δ R)
    (hy : Bridge.allowed s y) (hyR : Bridge.total y ≤ R) :
    ENNReal.ofReal (Real.exp (-cost (Bridge.rows s x) (Bridge.rows s y))) *
      (Bridge.density s y * winMass j e (W.thread o w s x z)) =
    Bridge.density s x * winMass j e (W.thread o w s y (moveTail s x y z h δ)) := by
  obtain ⟨he,hd⟩ := W.repair_admissible o w s x y z h hb hδ hr ha hg.1 hy hg.2.1 hyR hg.2.2
  have hx := W.thread_allowed o w s x z ha
  rw [Bridge.density,ite_eq_left hy,Bridge.density,ite_eq_left hx,winMass,ite_eq_left ha,
    winMass,ite_eq_left he,jointDensity,jointDensity]
  simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  congr 2
  linarith

lemma thread_meas : Measurable (W.thread o w s x) := by
  have hm := (((W.threaded_meas o).comp (measurable_prodMk_left (x := w))).comp
    (measurable_prodMk_left (x := s))).comp (measurable_prodMk_left (x := x))
  simp only [Function.comp_def,threaded] at hm
  exact hm

lemma swapVolume (h : b+1 < r) (hb : 0 < b) {δ R α : ℝ} (hδ : 0 ≤ δ)
    (hr : R ≤ ((a+1+r+1:ℕ):ℝ)) (hC : 2*R ≤ δ*b) (hα : 2*(2*R)*δ ≤ α)
    (hd : 0 < j.val) (hd' : 0 < rearDepth j)
    {p : TailData r → ℝ≥0∞}
    (hp : ∀ z, p z ≤ winMass j e (W.thread o w s x z))
    (hs : ∀ z, p z ≠ 0 → W.safeTail o w s x z h δ R)
    (hyR : Bridge.total y ≤ R) :
    ENNReal.ofReal (1-α) * (Bridge.density s y * ∫⁻ z, p z ∂volume) ≤
      Bridge.density s x * ∫⁻ v, winMass j e (W.thread o w s y v) ∂volume := by
  by_cases hy : Bridge.allowed s y
  swap
  · simp [Bridge.density,hy]
  by_cases hz : ∃ z, p z ≠ 0
  swap
  · push Not at hz
    simp [hz]
  have ha (z) (hz : p z ≠ 0) : admissible j e (W.thread o w s x z) := by
    by_contra hh
    exact hz (nonpos_iff_eq_zero.mp ((hp z).trans_eq (ite_eq_right hh)))
  obtain ⟨v,hv⟩ := hz
  have hx := W.thread_allowed o w s x v (ha v hv)
  have hc : cost (Bridge.rows s x) (Bridge.rows s y) ≤ 2*R :=
    cost_bound ((Bridge.rows_allowed _ _).mp hx).1 ((Bridge.rows_allowed _ _).mp hy).1
      (by rw [Bridge.rows_end];exact hx.1) (by rw [Bridge.rows_end,Bridge.rows_end])
      (by rw [Bridge.rows_total];exact (hs v hv).2.1) (by rw [Bridge.rows_total];exact hyR)
  rw [← lintegral_const_mul' _ _ Bridge.density_finite,← lintegral_const_mul' _ _ Bridge.density_finite]
  apply (sites h (positive (Bridge.rows s x) (Bridge.rows s y))).repair_integral hb hδ
    (abs_nonneg _) hc hC hα (measurable_const.mul ((winMass_meas e hd hd').comp
      (W.thread_meas o w s y)))
  intro z
  by_cases hz : p z = 0
  · simp [hz]
  apply le_trans _ (W.swap_density o w s x y z h hb hδ hr (ha z hz) (hs z hz) hy hyR).le
  exact mul_le_mul_right (mul_le_mul_right (hp z) _) _

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {q : ℕ} {s R : ℝ}

namespace Bridge

def truncatedTest (R : ℝ) (f : FreePrefix q → ℝ≥0∞) :=
  {x | total x ≤ R}.indicator f

lemma truncated_meas {f : FreePrefix q → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    Measurable (truncatedTest R f) :=
  hf.indicator (measurableSet_le (total_meas _) measurable_const)

lemma law_finite (q : ℕ) (s : ℝ) : IsFiniteMeasure (law q s) := by
  rcases le_or_gt 0 s with hs|hs
  · have := probability q hs
    infer_instance
  · have he (x : FreePrefix q) : density s x = 0 := ite_eq_right fun h => not_le.mpr hs h.1
    constructor
    rw [law,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ]
    simp [he]

lemma truncated_finite {f : FreePrefix q → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) (R s : ℝ) :
    (∫⁻ x, truncatedTest R f x ∂law q s) ≠ ⊤ := by
  have := law_finite q s
  have ht : truncatedTest R f ≤ fun _ => (1 : ℝ≥0∞) := by
    intro x
    unfold truncatedTest indicator
    split
    · exact hf x
    · exact zero_le
  apply ne_of_lt
  apply lt_of_le_of_lt (lintegral_mono ht)
  rw [lintegral_const,one_mul]
  exact measure_lt_top _ _

lemma compare {P F : FreePrefix q → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ x y, total y ≤ R → c * (density s y * P x) ≤ density s x * F y)
    {f : FreePrefix q → ℝ≥0∞} (hf : Measurable f) :
    c * (∫⁻ y, truncatedTest R f y ∂law q s) * (∫⁻ x, P x ∂volume) ≤
      ∫⁻ y, f y * F y ∂volume := by
  have he (y) (hy : total y ≤ R) :
      c * (density s y * ∫⁻ x, P x ∂volume) ≤ mass q s * F y := by
    rw [← lintegral_const_mul' _ _ density_finite,← lintegral_const_mul' _ _ hc,
      mass,← lintegral_mul_const _ (density_fixed q s)]
    exact lintegral_mono fun x => h x y hy
  have hh := density_fixed q s
  erw [law_integral (truncated_meas hf R),mul_left_comm, mul_assoc,
    ← lintegral_const_mul _ (hh.mul (truncated_meas hf R)),
    ← lintegral_mul_const _ (measurable_const.mul (hh.mul (truncated_meas hf R))),
    ← lintegral_const_mul _ ((measurable_const.mul (hh.mul (truncated_meas hf R))).mul
      measurable_const)]
  apply lintegral_mono
  intro y
  dsimp only [Pi.mul_apply]
  by_cases hy : total y ≤ R
  · have hb := mul_le_mul_right (he y hy) (f y)
    rw [truncatedTest,indicator_of_mem (show y ∈ {x | total x ≤ R} from hy)]
    calc
      _ = (mass q s)⁻¹ * (f y * (c * (density s y * ∫⁻ x, P x ∂volume))) := by ac_rfl
      _ ≤ (mass q s)⁻¹ * (f y * (mass q s * F y)) := mul_le_mul_right hb _
      _ = ((mass q s)⁻¹ * mass q s) * (f y * F y) := by ac_rfl
      _ ≤ _ := mul_le_of_le_one_left' (ENNReal.inv_mul_le_one _)
  · simp [truncatedTest,hy]

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

variable {b r a l k : ℕ}

def firstDown (l : ℕ) (x : Rows k) :=
  prefixMass (x 0) l + prefixMass (x 2) l

lemma firstDown_meas (l k : ℕ) : Measurable (firstDown (k := k) l) :=
  ((prefix_measurable k l).comp (measurable_pi_apply 0)).add
    ((prefix_measurable k l).comp (measurable_pi_apply 2))

lemma rawLoss_meas (k m : ℕ) : Measurable (fun x : Rows k => rawLoss x m) := by
  have h (i : Fin 4) (r) : Measurable (fun x : Rows k => prefixMass (x i) r) :=
    (prefix_measurable k r).comp (measurable_pi_apply i)
  exact ((h _ _).sub (h _ _)).add ((h _ _).sub (h _ _))

namespace Parity
def shifted (l b r t : ℕ) (h : t+b < r) : Fin b ↪ Fin (l+r+1) :=
  ⟨fun i => (Fin.natAdd l (offsetEmb b r t h i.castSucc)).castSucc,
    fun i j he => Fin.ext (by
      have h' : l+(t+i.val) = l+(t+j.val) := congrArg Fin.val he
      omega)⟩

lemma shifted_apply (l b r t : ℕ) (h : t+b < r) (i : Fin b) :
    shifted l b r t h i = (Fin.natAdd l (offsetEmb b r t h i.castSucc)).castSucc := rfl

def pairs (l : ℕ) (h : b+1 < r) (pos : Bool) : Pairing (l+r+1) b :=
  if pos then ⟨2,1,by decide,shifted l b r 0 (by omega),shifted l b r 1 (by omega)⟩
  else ⟨0,3,by decide,shifted l b r 0 (by omega),shifted l b r 0 (by omega)⟩

lemma pairs_stat (x : Rows l) (z : TailData r) (t : Fin 4 → ℝ) (h : b+1 < r) (pos : Bool) :
    (pairs l h pos).statistic (joinRows x z t) = ∑ i, (sites h pos).minima z i := by
  apply Finset.sum_congr rfl
  intro i _
  have he (j : Fin 4) (m : Fin r) :
      joinRows x z t j (Fin.natAdd l m).castSucc = z (j,m) := by
    rw [joinRows,Fin.snoc_castSucc,Fin.append_right];rfl
  cases pos <;>
    simp only [Pairing.paired,pairs,sites,Bool.false_eq_true,ite_true,ite_false,
      shifted_apply,he,RepairSites.minima] <;> rfl

lemma pairs_meas (P : Pairing k b) : Measurable P.statistic := by
  unfold Pairing.statistic Pairing.paired
  fun_prop

end Parity

namespace Window
open Parity
variable {n : ℕ} {j : Fin (2*n)} {e : Edge n} (W : Window j e (a+1+r))

def suitable (h : b+1 < r) (δ M : ℝ) (D : CutArrays j) :=
  W.good D ∧ firstDown (a+1) (W.increments D) ≤ M ∧
    ∀ pos, (pairs (a+1) h pos).statistic (W.increments D) ≤ (1+δ)*b

lemma suitable_meas (h : b+1 < r) (δ M : ℝ) : Measurable (W.suitable h δ M) :=
  W.good_measurable.and ((measurableSet_setOfPred.mp (measurableSet_le
    ((firstDown_meas _ _).comp W.increments_measurable) measurable_const)).and
    (Measurable.forall fun _ => measurableSet_setOfPred.mp (measurableSet_le
      ((pairs_meas _).comp W.increments_measurable) measurable_const)))

lemma firstDown_thread (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x : FreePrefix (2*a+1)) (z : TailData r) :
    firstDown (a+1) (W.increments (W.thread o w s x z)) = Bridge.total x := by
  rw [W.thread_increments,close_join,firstDown,join_start _ _ _ _ le_rfl,
    join_start _ _ _ _ le_rfl,prefix_full,prefix_full,← Bridge.rows_total s x]
  rfl

lemma suitable_safe (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    (x : FreePrefix (2*a+1)) (z : TailData r) (h : b+1 < r) {δ M R : ℝ} (hm : M ≤ R)
    (hs : W.suitable h δ M (W.thread o w s x z)) : W.safeTail o w s x z h δ R := by
  refine ⟨hs.1,?_,fun pos => ?_⟩
  · rw [← W.firstDown_thread o w s x z];exact hs.2.1.trans hm
  · have hh := hs.2.2 pos
    rw [W.thread_increments,close_join,pairs_stat] at hh
    exact hh

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge

def firstTest (a : ℕ) (f : ℝ → ℝ≥0∞) (s : ℝ) (x : FreePrefix (2*a+1)) :=
  f (rawLoss (rows s x) 1)

def expect (a : ℕ) (R : ℝ) (f : ℝ → ℝ≥0∞) (s : ℝ) :=
  ∫⁻ x, truncatedTest R (firstTest a f s) x ∂law (2*a+1) s

lemma firstTest_meas (a : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (Function.uncurry (firstTest a f)) :=
  hf.comp ((rawLoss_meas _ 1).comp (rows_volume a).measurable)

lemma expect_meas (a : ℕ) (R : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (expect a R f) := by
  let A := {p : ℝ × FreePrefix (2*a+1) | total p.2 ≤ R}
  have hA : MeasurableSet A :=
    measurableSet_le ((total_meas _).comp measurable_snd) measurable_const
  exact kernel_meas ((firstTest_meas a hf).indicator hA)

lemma expect_finite (a : ℕ) (R : ℝ) {f : ℝ → ℝ≥0∞} (hf : ∀ v, f v ≤ 1) (s : ℝ) :
    expect a R f s ≠ ⊤ := truncated_finite (fun _ => hf _) R s

end Bridge

structure RepairParams (b r k : ℕ) where
  room : b+1 < r
  pos : 0 < b
  δ : ℝ
  M : ℝ
  R : ℝ
  α : ℝ
  nonneg : 0 ≤ δ
  tight : M ≤ R
  clear : R ≤ k
  cap : 2*R ≤ δ*b
  small : 2*(2*R)*δ ≤ α

namespace Window
variable {n a r b : ℕ} {j : Fin (2*n)} {e : Edge n}
    (W : Window j e (a+1+r)) (P : RepairParams b r (a+1+r+1))

def sourceMass (D : CutArrays j) :=
  if W.suitable P.room P.δ P.M D then winMass j e D else 0

def bridgeTest (f : ℝ → ℝ≥0∞) (D : CutArrays j) :=
  Bridge.expect a P.R f (rawLoss (W.increments D) (2*(a+1)))

def lossTest (f : ℝ → ℝ≥0∞) (D : CutArrays j) := f (rawLoss (W.increments D) 1)

lemma source_meas (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    Measurable (W.sourceMass P) :=
  Measurable.ite (measurableSet_setOfPred.mpr (W.suitable_meas _ _ _))
    (winMass_meas _ hd hr) measurable_const

lemma bridgeTest_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (W.bridgeTest P f) :=
  (Bridge.expect_meas _ _ hf).comp ((rawLoss_meas _ _).comp W.increments_measurable)

lemma lossTest_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (W.lossTest f) :=
  hf.comp ((rawLoss_meas _ _).comp W.increments_measurable)

variable (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ v, f v ≤ 1)
    (hd : 0 < j.val) (hr : 0 < rearDepth j)
include hf hb hd hr

lemma compare_slice :
    ENNReal.ofReal (1-P.α) *
      (∫⁻ x, ∫⁻ z, W.bridgeTest P f (W.thread o w s x z) *
        W.sourceMass P (W.thread o w s x z) ∂volume ∂volume) ≤
      ∫⁻ x, ∫⁻ z, W.lossTest f (W.thread o w s x z) *
        winMass j e (W.thread o w s x z) ∂volume ∂volume := by
  have he (x z) : W.bridgeTest P f (W.thread o w s x z) = Bridge.expect a P.R f s := by
    rw [bridgeTest,W.thread_start _ _ _ _ _ le_rfl,Bridge.rows_end]
  have hl (x z) : W.lossTest f (W.thread o w s x z) = Bridge.firstTest a f s x := by
    rw [lossTest,W.thread_start _ _ _ _ _ (by omega)];rfl
  have hn (x) : Bridge.firstTest a f s x ≠ ⊤ := ne_of_lt ((hb _).trans_lt ENNReal.one_lt_top)
  simp_rw [he,hl,lintegral_const_mul' _ _ (Bridge.expect_finite a P.R hb s),
    lintegral_const_mul' _ _ (hn _)]
  rw [← mul_assoc]
  apply Bridge.compare ENNReal.ofReal_ne_top _ ((Bridge.firstTest_meas a hf).comp measurable_prodMk_left)
  intro x y hy
  apply W.swapVolume o w s x y P.room P.pos P.nonneg P.clear P.cap P.small hd hr _ _ hy
  · intro z
    unfold sourceMass
    split
    · exact le_rfl
    · exact zero_le
  · intro z hz
    apply W.suitable_safe o w s x z P.room P.tight
    exact of_not_not fun h => hz (ite_eq_right h)

end Window

namespace Window
variable {n a r b : ℕ} {j : Fin (2*n)} {e : Edge n}
    (W : Window j e (a+1+r)) (P : RepairParams b r (a+1+r+1))
    (H : Multipliers j)

def outerFactor (_W : Window j e (a+1+r)) (H : Multipliers j) (D : CutArrays j) := ENNReal.ofReal (H.outer (a+1+r) e D)

lemma weighted_slice (o : W.Exterior) (w : Fin 2 → ℝ) (s : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ v, f v ≤ 1)
    (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    ENNReal.ofReal (1-P.α) *
      (∫⁻ x, ∫⁻ z, W.outerFactor H (W.thread o w s x z) *
        (W.bridgeTest P f (W.thread o w s x z) * W.sourceMass P (W.thread o w s x z))
        ∂volume ∂volume) ≤
      ∫⁻ x, ∫⁻ z, W.outerFactor H (W.thread o w s x z) *
        (W.lossTest f (W.thread o w s x z) * winMass j e (W.thread o w s x z))
        ∂volume ∂volume := by
  have he (x z) : W.outerFactor H (W.thread o w s x z) =
      ENNReal.ofReal (H.outer (a+1+r) e (W.pack (o,0))) :=
    congrArg ENNReal.ofReal (H.outer_fixed W (W.fixed_pack o _ 0))
  simp_rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_left_comm]
  exact mul_le_mul_right (W.compare_slice P o w s hf hb hd hr) _

lemma weighted_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ v, f v ≤ 1)
    (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    ENNReal.ofReal (1-P.α) *
      (∫⁻ D, W.outerFactor H D * (W.bridgeTest P f D * W.sourceMass P D) ∂volume) ≤
      ∫⁻ D, W.outerFactor H D * (W.lossTest f D * winMass j e D) ∂volume := by
  have ho : Measurable (W.outerFactor H) := (H.outer_meas _ _).ennreal_ofReal
  have hs : Measurable (fun D => W.outerFactor H D * (W.bridgeTest P f D * W.sourceMass P D)) :=
    ho.mul ((W.bridgeTest_meas P hf).mul (W.source_meas P hd hr))
  have ht : Measurable (fun D => W.outerFactor H D * (W.lossTest f D * winMass j e D)) :=
    ho.mul ((W.lossTest_meas hf).mul (winMass_meas e hd hr))
  rw [W.thread_integral hs,W.thread_integral ht,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro o
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun s => W.weighted_slice P H o w s hf hb hd hr

end Window
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

variable {n a r b : ℕ} {j : Fin (2*n)} {e : Edge n}

namespace Window
variable (W : Window j e (a+1+r)) (P : RepairParams b r (a+1+r+1))
    (H : Multipliers j)

def sourceTest (f : ℝ → ℝ≥0∞) (D : CutArrays j) :=
  if W.suitable P.room P.δ P.M D then W.outerFactor H D * W.bridgeTest P f D else 0

def targetTest (f : ℝ → ℝ≥0∞) (D : CutArrays j) := W.outerFactor H D * W.lossTest f D

lemma sourceTest_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (W.sourceTest P H f) :=
  Measurable.ite (measurableSet_setOfPred.mpr (W.suitable_meas _ _ _))
    ((H.outer_meas _ _).ennreal_ofReal.mul (W.bridgeTest_meas P hf)) measurable_const

lemma targetTest_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (W.targetTest H f) :=
  (H.outer_meas _ _).ennreal_ofReal.mul (W.lossTest_meas hf)

lemma weighted_edge {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ v, f v ≤ 1)
    (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    ENNReal.ofReal (1-P.α) *
      (∫⁻ z in {z | winsCut j e z}, W.sourceTest P H f (cutData j z) ∂cutLaw j) ≤
      ∫⁻ z in {z | winsCut j e z}, W.targetTest H f (cutData j z) ∂cutLaw j := by
  have h₁ (D) : winMass j e D * W.sourceTest P H f D =
      W.outerFactor H D * (W.bridgeTest P f D * W.sourceMass P D) := by
    unfold sourceTest sourceMass
    split
    · ac_rfl
    · simp
  have h₂ (D) : winMass j e D * W.targetTest H f D =
      W.outerFactor H D * (W.lossTest f D * winMass j e D) := by unfold targetTest;ac_rfl
  rw [← winMass_integral e hd hr (W.sourceTest_meas P H hf),
    ← winMass_integral e hd hr (W.targetTest_meas H hf)]
  simp_rw [h₁,h₂]
  exact W.weighted_integral P H hf hb hd hr

lemma picked_loss (z : CutArrays j) (V : Window j (picked j z) (a+1+r)) :
    successorGap (assemble j z) j = some (rawLoss (V.increments (cutData j z)) 1) := by
  rw [← V.loss _ (by omega),cutInput_data]
  apply gap_first_loss
  rw [show position (direction (picked j z)) (picked j z) = 2*anchorX (picked j z)
    from position_even V.edge]
  exact V.room 1 (by omega)

end Window

namespace Multipliers
variable (P : RepairParams b r (a+1+r+1)) (H : Multipliers j)

def fromBridge (f : ℝ → ℝ≥0∞) (e : Edge n) (z : CutArrays j) :=
  if W : Window j e (a+1+r) then W.sourceTest P H f (cutData j z) else 0

def toLoss (a r : ℕ) (f : ℝ → ℝ≥0∞) (e : Edge n) (z : CutArrays j) :=
  if W : Window j e (a+1+r) then W.targetTest H f (cutData j z) else 0

lemma fromBridge_meas {f : ℝ → ℝ≥0∞} (hf : Measurable f) (e : Edge n) :
    Measurable (H.fromBridge P f e) := by
  unfold fromBridge
  by_cases W : Window j e (a+1+r)
  · simp only [dite_eq_left W];exact (W.sourceTest_meas P H hf).comp (cutData_meas j)
  · simp only [dite_eq_right W];exact measurable_const

lemma toLoss_meas (a r : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (e : Edge n) :
    Measurable (H.toLoss a r f e) := by
  unfold toLoss
  by_cases W : Window j e (a+1+r)
  · simp only [dite_eq_left W];exact (W.targetTest_meas H hf).comp (cutData_meas j)
  · simp only [dite_eq_right W];exact measurable_const

lemma selected_bridge {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ v, f v ≤ 1)
    (hd : 0 < j.val) (hr : 0 < rearDepth j) :
    ENNReal.ofReal (1-P.α) *
      (∫⁻ z, H.fromBridge P f (picked j z) z ∂cutLaw j) ≤
      ∫⁻ z, H.toLoss a r f (picked j z) z ∂cutLaw j := by
  rw [selected_integral j _ (H.fromBridge_meas P hf),selected_integral j _ (H.toLoss_meas a r hf),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  by_cases W : Window j e (a+1+r)
  · simp only [fromBridge,toLoss,dite_eq_left W]
    exact W.weighted_edge P H hf hb hd hr
  · simp [fromBridge,toLoss,W]

end Multipliers
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

variable {n a r b : ℕ} {j : Fin (2*n)} {e : Edge n}

lemma Window.short_bounds (W : Window j e (a+1+r)) (V : Window j e a)
    {D : CutArrays j} {u : ℝ} (hu : u ≤ 1) (ha : V.accurate u D) :
    firstDown (a+1) (W.increments D) ≤ 6*((a+1:ℕ):ℝ) ∧
    rawLoss (W.increments D) (2*(a+1)) ≤ 4*u*((a+1:ℕ):ℝ) := by
  have ht (i) := W.nested_totals V (by omega) D i
  rw [firstDown,rawLoss,show (2*(a+1)+1)/2=a+1 by omega,show (2*(a+1))/2=a+1 by omega]
  simp_rw [← ht]
  have h (i) := abs_le.mp (ha i)
  have h' := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (a+1))
  constructor <;> linarith [(h 0).2,(h 1).1,(h 2).2,(h 3).1]

namespace RepairParams
open Parity
variable (P : RepairParams b r (a+1+r+1)) (u : ℝ)

def pairsOK (j : Fin (2*n)) (z : CutArrays j) :=
  pairedGood (pairs (a+1) P.room true) P.δ j z ∧ pairedGood (pairs (a+1) P.room false) P.δ j z

def success (j : Fin (2*n)) (z : CutArrays j) := healthy j (a+1) u z ∧ P.pairsOK j z

lemma bounds {z : CutArrays j} (h : P.success u j z) (hu : u ≤ 1)
    (hm : 6*((a+1:ℕ):ℝ) ≤ P.M) :
    ∃ W : Window j (picked j z) (a+1+r),
      W.suitable P.room P.δ P.M (cutData j z) ∧
      rawLoss (W.increments (cutData j z)) (2*(a+1)) ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)) := by
  obtain ⟨⟨hd,hr,V,hf,ha⟩,⟨W,hg,h₁⟩,⟨W',_,h₂⟩⟩ := h
  change Window j (picked j z) a at V
  have h' := W.short_bounds V hu ha
  refine ⟨W,⟨hg,h'.1.trans hm,?_⟩,?_,h'.2⟩
  · intro pos
    cases pos
    · linarith [(abs_le.mp h₂).2]
    · linarith [(abs_le.mp h₁).2]
  · rw [← W.loss _ (by omega),cutInput_data]
    apply loss_nonneg (winsCut_picked _ _)
    rw [show position (direction (picked j z)) (picked j z) = 2*anchorX (picked j z)
      from position_even W.edge]
    exact W.room _ (by omega)

lemma risk (n : ℕ) :
    cutRisk n (fun j => {z | ¬P.success u j z}) ≤ meanRisk n (a+1) u +
      cutRisk n (fun j => {z | ¬P.pairsOK j z}) := by
  exact cutRisk_subadd fun _ _ hz => or_iff_not_imp_left.mpr fun hp hq => hz ⟨not_not.mp hp,hq⟩

end RepairParams

namespace Multipliers
variable (P : RepairParams b r (a+1+r+1)) (H : Multipliers j)

def backWeight (e : Edge n) (z : CutArrays j) :=
  ENNReal.ofReal ((H.back e).val (cutData j z).2)

def outsideWeight (q : ℕ) (e : Edge n) (z : CutArrays j) :=
  ENNReal.ofReal (H.outer q e (cutData j z))

lemma back_le (e : Edge n) (z : CutArrays j) : H.backWeight e z ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (((H.back e).bound _).2)

lemma weight_bounds (q : ℕ) (e : Edge n) (z : CutArrays j) :
    H.backWeight e z ≤ H.outsideWeight q e z + H.difference q e z ∧
    H.outsideWeight q e z ≤ H.backWeight e z + H.difference q e z := by
  let v := H.outer q e (cutData j z)
  let w := (H.back e).val (cutData j z).2
  constructor
  · exact (ENNReal.ofReal_le_ofReal (show w ≤ v+|v-w| by linarith [neg_le_abs (v-w)])).trans
      ENNReal.ofReal_add_le
  · exact (ENNReal.ofReal_le_ofReal (show v ≤ w+|v-w| by linarith [le_abs_self (v-w)])).trans
      ENNReal.ofReal_add_le

lemma difference_meas (q : ℕ) (e : Edge n) : Measurable (H.difference q e) :=
  err_meas ((H.outer_meas q e).comp (cutData_meas _)) ((H.back e).meas.comp (cutData_meas _).snd)

lemma back_meas (e : Edge n) : Measurable (H.backWeight e) :=
  ((H.back e).meas.comp (cutData_meas _).snd).ennreal_ofReal

end Multipliers
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

variable {n a r b : ℕ} {j : Fin (2*n)}

namespace Multipliers
variable (P : RepairParams b r (a+1+r+1)) (H : Multipliers j)
    {f : ℝ → ℝ≥0∞} {g : CutArrays j → ℝ≥0∞} {u : ℝ} {β : ℝ≥0∞}

lemma source_lower (hu : u ≤ 1) (hm : 6*((a+1:ℕ):ℝ) ≤ P.M) (hb : β ≤ 1)
    (hf : ∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), β ≤ Bridge.expect a P.R f s) (z : CutArrays j) :
    β * H.backWeight (picked j z) z ≤ H.fromBridge P f (picked j z) z +
      H.difference (a+1+r) (picked j z) z +
      {z | ¬P.success u j z}.indicator 1 z := by
  by_cases h : P.success u j z
  · obtain ⟨W,hs,hv⟩ := P.bounds _ h hu hm
    apply le_trans _ le_self_add
    rw [fromBridge,dite_eq_left W,Window.sourceTest,ite_eq_left hs]
    apply le_trans (mul_le_mul_right (H.weight_bounds (a+1+r) (picked j z) z).1 β)
    rw [mul_add,mul_comm β (H.outsideWeight _ _ _)]
    exact add_le_add (mul_le_mul_right (hf _ hv) _) (mul_le_of_le_one_left' hb)
  · rw [indicator_of_mem (show z ∈ {z | ¬P.success u j z} from h),Pi.one_apply]
    exact (mul_le_one' hb (H.back_le _ _)).trans le_add_self

lemma target_upper (a r : ℕ) (hb : ∀ v, f v ≤ 1)
    (hg : ∀ z v, successorGap (assemble j z) j = some v → g z = f v) (z : CutArrays j) :
    H.toLoss a r f (picked j z) z ≤
      H.backWeight (picked j z) z * g z + H.difference (a+1+r) (picked j z) z := by
  unfold toLoss
  split
  next W =>
    rw [hg _ _ (Window.picked_loss z W),Window.targetTest,Window.lossTest]
    apply le_trans (mul_le_mul_left (H.weight_bounds (a+1+r) (picked j z) z).2 _)
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right' (hb _))
  · exact zero_le

lemma lower_integral (hu : u ≤ 1) (hm : 6*((a+1:ℕ):ℝ) ≤ P.M)
    (ha : 0 ≤ P.α) (hb : β ≤ 1) (hf : Measurable f) (hf' : ∀ v, f v ≤ 1)
    (hl : ∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), β ≤ Bridge.expect a P.R f s)
    (hg : ∀ z v, successorGap (assemble j z) j = some v → g z = f v) :
    ENNReal.ofReal (1-P.α) * β * (∫⁻ z, H.backWeight (picked j z) z ∂cutLaw j) ≤
      (∫⁻ z, H.backWeight (picked j z) z * g z ∂cutLaw j) +
      (∫⁻ z, H.difference (a+1+r) (picked j z) z ∂cutLaw j) +
      (∫⁻ z, H.difference (a+1+r) (picked j z) z ∂cutLaw j) +
      cutLaw j {z | ¬P.success u j z} := by
  have hc := ENNReal.ofReal_le_one.mpr (show 1-P.α ≤ 1 by linarith)
  by_cases hd : 0 < j.val ∧ 0 < rearDepth j
  · have he := picked_measurable (H.difference_meas (a+1+r))
    have hs := picked_measurable (H.fromBridge_meas P hf)
    have h₁ := lintegral_mono (μ := cutLaw j) (H.source_lower P hu hm hb hl)
    have h₂ := lintegral_mono (μ := cutLaw j) (H.target_upper a r hf' hg)
    erw [lintegral_const_mul' _ _ (ne_of_lt (hb.trans_lt ENNReal.one_lt_top)),
      lintegral_add_left (hs.add he),lintegral_add_left hs] at h₁
    rw [lintegral_add_right _ he] at h₂
    rw [mul_assoc]
    apply le_trans (mul_le_mul_right h₁ _)
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add ((H.selected_bridge P hf hf' hd.1 hd.2).trans h₂)
      (mul_le_of_le_one_left' hc))
      ((mul_le_of_le_one_left' hc).trans (lintegral_indicator_one_le _))
  · have hu' : {z | ¬P.success u j z} = univ :=
      eq_univ_of_forall fun _ h => hd ⟨h.1.1,h.1.2.1⟩
    rw [hu',measure_univ]
    exact (mul_le_one' (mul_le_one' hc hb) (lintegral_le_const
      (Eventually.of_forall fun z => H.back_le _ _))).trans le_add_self

end Multipliers
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n a r b : ℕ}

def backMean (H : TestsAt n) := cutAverage n (fun j => (H j).backWeight)

def backTest (H : TestsAt n) (g : (j : Fin (2*n)) → CutArrays j → ℝ≥0∞) :=
  cutAverage n (fun j e z => (H j).backWeight e z * g j z)

lemma backMean_bounds (H : TestsAt n) : backMean H ∈ Icc (0:ℝ) 1 := by
  have hu (j : Fin (2*n)) :
      (∫⁻ z, (H j).backWeight (picked j z) z ∂cutLaw j).toReal ≤ 1 := by
    have hb := lintegral_le_const (μ := cutLaw j)
      (Eventually.of_forall fun z => (H j).back_le (picked j z) z)
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hb
  unfold backMean cutAverage
  constructor
  · positivity
  · apply div_le_of_le_mul₀ (by positivity) (by positivity)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hu j)

lemma lower_average (P : RepairParams b r (a+1+r+1)) (H : TestsAt n)
    {f : ℝ → ℝ≥0∞} {g : (j : Fin (2*n)) → CutArrays j → ℝ≥0∞} {u : ℝ} {β : ℝ≥0∞}
    (hu : u ≤ 1) (hm : 6*((a+1:ℕ):ℝ) ≤ P.M)
    (ha : 0 ≤ P.α) (hb : β ≤ 1) (hf : Measurable f) (hf' : ∀ v, f v ≤ 1)
    (hl : ∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), β ≤ Bridge.expect a P.R f s)
    (hg : ∀ j z v, successorGap (assemble j z) j = some v → g j z = f v)
    (hg' : ∀ j z, g j z ≤ 1) :
    (1-P.α) * β.toReal * backMean H ≤ backTest H g + outerError H (a+1+r) +
      outerError H (a+1+r) + cutRisk n (fun j => {z | ¬P.success u j z}) := by
  unfold backMean backTest cutAverage outerError
  unfold cutAverage cutRisk
  rw [← mul_div_assoc,← add_div,← add_div,← add_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  have hd : (∫⁻ z, (H j).difference (a+1+r) (picked j z) z ∂cutLaw j) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (lintegral_le_const (Eventually.of_forall fun z =>
      err_le_one ((H j).outer_bound _ _ _) (((H j).back _).bound _))) ENNReal.one_lt_top)
  have ht : (∫⁻ z, (H j).backWeight (picked j z) z * g j z ∂cutLaw j) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (lintegral_le_const (Eventually.of_forall fun z =>
      mul_le_one' ((H j).back_le _ _) (hg' j z))) ENNReal.one_lt_top)
  have ht' := ENNReal.add_ne_top.mpr ⟨ht,hd⟩
  have htd := ENNReal.add_ne_top.mpr ⟨ht',hd⟩
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htd,measure_ne_top _ _⟩)
    ((H j).lower_integral P hu hm ha hb hf hf' hl (hg j))
  rw [ENNReal.toReal_add htd (measure_ne_top _ _),ENNReal.toReal_add ht' hd,
    ENNReal.toReal_add ht hd,ENNReal.toReal_mul,ENNReal.toReal_mul] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 1-P.α ≤ (ENNReal.ofReal (1-P.α)).toReal by rw [ENNReal.toReal_ofReal'];exact le_max_left _ _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) hh
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {a r b : ℕ}

def Bridge.full (a : ℕ) (f : ℝ → ℝ≥0∞) (s : ℝ) :=
  ∫⁻ x, Bridge.firstTest a f s x ∂Bridge.law (2*a+1) s

lemma Bridge.truncate_lower (a : ℕ) {f : ℝ → ℝ≥0∞} (hf : ∀ v, f v ≤ 1)
    {u β ε : ℝ} (hu : u ≤ 1) (he : 0 < ε)
    (hl : ∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), ENNReal.ofReal β ≤ full a f s) :
    ∃ R : ℝ, 0 < R ∧ 6*((a+1:ℕ):ℝ) ≤ R ∧
      ∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), ENNReal.ofReal (β-ε) ≤ expect a R f s := by
  let M := 6*((a+1:ℕ):ℝ)
  obtain ⟨r,hr,ht⟩ := tight (2*a+1) (show 0 ≤ M by unfold M;positivity) he
  refine ⟨max r M,lt_of_lt_of_le hr (le_max_left _ _),le_max_right _ _,fun s hs => ?_⟩
  have hm : s ≤ M := hs.2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  let A := {x : FreePrefix (2*a+1) | total x ≤ max r M}
  have ha : MeasurableSet A := measurableSet_le (total_meas _) measurable_const
  rw [ENNReal.ofReal_sub _ he.le,tsub_le_iff_right,expect,truncatedTest,lintegral_indicator ha]
  apply le_trans (hl s hs)
  rw [full,← lintegral_add_compl _ ha]
  apply add_le_add le_rfl
  apply le_trans (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) (fun _ => hf _))
  rw [setLIntegral_const,one_mul]
  exact (measure_mono (show Aᶜ ⊆ {x | r < total x} from fun x hx =>
    lt_of_le_of_lt (le_max_left _ _) (lt_of_not_ge (show ¬ total x ≤ max r M from hx)))).trans (ht s hs.1 hm).le

lemma repair_choice (a : ℕ) (H : MultiplierPair) {R ε : ℝ}
    (hr : 0 < R) (he : 0 < ε) :
    ∃ b r, ∃ P : RepairParams b r (a+1+r+1),
      P.R = R ∧ P.M = R ∧ P.α = ε ∧ ∀ᶠ n : ℕ in atTop,
        outerError (H.tests n) (a+1+r) < ε ∧
        cutRisk n (fun j => {z | ¬ P.pairsOK j z}) < ε := by
  let δ := ε/(4*R)
  have hd : 0 < δ := by unfold δ;positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp dyadic_tendsto
  obtain ⟨i,hi,hi',hi'',hp,ho⟩ := ((dyadic_tendsto.eventually
    (eventually_gt_atTop (a+4))).and ((ht.eventually (eventually_ge_atTop R)).and
    ((ht.eventually (eventually_ge_atTop (2*R/δ))).and
    (((tendsto_add_atTop_nat 1).eventually (pairedMeans hd he)).and
      ((tendsto_add_atTop_nat 1).eventually (outerWeight H he)))))).exists
  let b := (2:ℕ)^i
  let r := 2*b-(a+2)
  have h₀ : a+4 < b := hi
  have h₁ : R ≤ (b:ℝ) := hi'
  have h₂ : 2*R/δ ≤ (b:ℝ) := hi''
  have hk : a+1+r+1 = 2*b := by unfold r;omega
  have hk' : a+1+r+1 = 2^(i+1) := by rw [hk,pow_succ,mul_comm]
  have hs : 2*(2*R)*δ ≤ ε := by unfold δ;field_simp;linarith
  let P : RepairParams b r (a+1+r+1) := ⟨by omega,by omega,δ,R,R,ε,hd.le,le_rfl,
    h₁.trans (by exact_mod_cast (show b ≤ a+1+r+1 by omega)),(div_le_iff₀' hd).mp h₂,hs⟩
  refine ⟨b,r,P,rfl,rfl,rfl,?_⟩
  filter_upwards [ho,hp] with n hn hn'
  change outerError (H.tests n) (2^(i+1)-1) < ε at hn
  rw [← hk',Nat.add_sub_cancel] at hn
  exact ⟨hn,hn' _ _ hk' hk (Parity.pairs (a+1) P.room true) (Parity.pairs (a+1) P.room false)⟩

/-- A pointwise lower bound for the finite bridge transfers to the selected
cut, with one short-scale error and arbitrarily small additional slack. -/
lemma bridgeLower (a : ℕ) (H : MultiplierPair) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hf' : ∀ v, f v ≤ 1)
    (g : ∀ n, (j : Fin (2*n)) → CutArrays j → ℝ≥0∞)
    (hg : ∀ n j z v, successorGap (assemble j z) j = some v → g n j z = f v)
    (hg' : ∀ n j z, g n j z ≤ 1)
    {u β ε : ℝ} (hu : u ≤ 1) (hb : β ≤ 1) (he : 0 < ε)
    (hl : ∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), ENNReal.ofReal β ≤ Bridge.full a f s) :
    ∀ᶠ n : ℕ in atTop, β * backMean (H.tests n) ≤
      backTest (H.tests n) (g n) + meanRisk n (a+1) u + ε := by
  let d := ε/6
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨R,hr,hm,ht⟩ := Bridge.truncate_lower a hf' hu hd hl
  obtain ⟨b,r,P,hR,hM,hα,hp⟩ := repair_choice a H hr hd
  have hc : ENNReal.ofReal (β-d) ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  filter_upwards [hp] with n hn
  rw [← hR] at ht
  have h := lower_average P (H.tests n) hu (by rwa [hM]) (by rw [hα];exact hd.le)
    hc hf hf' ht (hg n) (hg' n)
  rw [hα,ENNReal.toReal_ofReal'] at h
  have hx := backMean_bounds (H.tests n)
  have h₁ : β - 2*d ≤ (1-d) * max (β-d) 0 := by
    have hy : max (β-d) 0 ≤ 1 := max_le (by linarith) zero_le_one
    nlinarith [le_max_left (β-d) 0]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hx.1
  have h₃ := mul_le_mul_of_nonneg_left hx.2 hd.le
  have h₄ := P.risk u n
  have h₅ : ε = 6*d := by unfold d;ring
  linarith [hn.1,hn.2]
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q : ℕ}

def prior (a : ℝ) (y : Fin q → ℝ) : Fin (q+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) a y

def after (s : ℝ) (y : Fin q → ℝ) : Fin (q+1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) y s

def negatives (y : Fin q → ℝ) (v : Fin (q+1) → ℝ) : Slots q → ℝ
  | .inl i => -v i
  | .inr i => -y i

def encode (y : Fin q → ℝ) (v : Fin (q+1) → ℝ) : FreePrefix q :=
  (downSteps 0 (negatives y v),upFree (negatives y v))

lemma encode_preserves (q : ℕ) : MeasurePreserving (Function.uncurry (encode (q := q)))
    volume volume := by
  have h₁ : MeasurePreserving (@Prod.swap (Fin q → ℝ) (Fin (q+1) → ℝ)) volume volume :=
    ⟨measurable_swap,Measure.prod_swap⟩
  have h₂ := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Slots q => ℝ)
  have h₃ := (volume : Measure (Slots q → ℝ)).measurePreserving_neg
  have he : Function.uncurry (negatives (q := q)) =
      Neg.neg ∘ (MeasurableEquiv.sumPiEquivProdPi (fun _ : Slots q => ℝ)).symm ∘ Prod.swap := by
    funext p i
    cases i <;> rfl
  have hp : MeasurePreserving (Function.uncurry (negatives (q := q))) volume volume := by
    rw [he];exact h₃.comp (h₂.comp h₁)
  exact (zigzag_volume q 0).comp hp

variable (s : ℝ) (y : Fin q → ℝ) (v : Fin (q+1) → ℝ)

lemma encode_down (i : Fin (q+1)) :
    (encode y v).1 i = v i - prior 0 y i := by
  cases i using Fin.cases <;> simp [encode,downSteps,beforePeak,negatives,prior]
  ring

lemma encode_ups : ups s (encode y v) = upSteps (-s) (negatives y v) := by
  rw [upSteps_eq 0,sub_neg_eq_add,zero_add];rfl

lemma encode_up (i : Fin (q+1)) :
    ups s (encode y v) i = v i - after s y i := by
  rw [encode_ups]
  cases i using Fin.lastCases <;> simp [upSteps,after,negatives] <;> ring

lemma encode_prior (i : Fin (q+1)) :
    prefixMass (encode y v).1 i.val - prefixMass (ups s (encode y v)) i.val = prior 0 y i := by
  rw [encode_ups]
  have hh := height_peak 0 (-s) (negatives y v) i
  have he : beforePeak 0 (negatives y v) i = -prior 0 y i := by
    cases i using Fin.cases <;> simp [beforePeak,prior,negatives]
  rw [he,height] at hh
  change prefixMass (downSteps 0 (negatives y v)) _ - _ = _
  linarith

lemma encode_loss (i : Fin (q+1)) :
    prefixMass (encode y v).1 (i.val+1) - prefixMass (ups s (encode y v)) (i.val+1) =
      after s y i := by
  rw [prefix_next,prefix_next,encode_down,encode_up]
  linarith [encode_prior s y v i]

lemma encode_allowed (hs : 0 ≤ s) :
    allowed s (encode y v) ↔ 0 ≤ y ∧
      ∀ i, max (prior 0 y i) (after s y i) ≤ v i := by
  rw [allowed_iff]
  constructor
  · rintro ⟨hd,hu,hp⟩
    constructor
    · intro i
      have h := hp (i.val+1) (by omega)
      rw [← sub_nonneg,← Fin.val_castSucc i,encode_loss,after,Fin.snoc_castSucc] at h
      exact h
    · intro i
      have h₁ : 0 ≤ (encode y v).1 i := hd i
      have h₂ : 0 ≤ ups s (encode y v) i := hu i
      rw [encode_down] at h₁
      rw [encode_up] at h₂
      exact max_le (sub_nonneg.mp h₁) (sub_nonneg.mp h₂)
  · rintro ⟨hy,hv⟩
    refine ⟨fun i => ?_,fun i => ?_,fun m hm => ?_⟩
    · rw [encode_down];exact sub_nonneg.mpr (max_le_iff.mp (hv i)).1
    · rw [encode_up];exact sub_nonneg.mpr (max_le_iff.mp (hv i)).2
    · cases m with
      | zero => simp [prefix_zero]
      | succ m =>
        rw [← sub_nonneg,show m = (⟨m,by omega⟩ : Fin (q+1)).val from rfl,encode_loss]
        generalize (⟨m,_⟩ : Fin (q+1)) = i
        cases i using Fin.lastCases with
        | last => simpa [after] using hs
        | cast i => simpa [after] using hy i

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q : ℕ}

def jump (x y : ℝ) := ENNReal.ofReal (Real.exp (x-max x y))

def atom (x y v : ℝ) :=
  if max x y ≤ v then ENNReal.ofReal (Real.exp (-(v-x))) else 0

lemma atom_meas (x y : ℝ) : Measurable (atom x y) :=
  Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma atom_integral (x y : ℝ) : (∫⁻ v, atom x y v ∂volume) = jump x y := by
  have he (v : ℝ) : atom x y (max x y + v) = jump x y * exponentialPDF 1 v := by
    by_cases h : 0 ≤ v
    · rw [atom,ite_eq_left (le_add_of_nonneg_right h),jump,exponentialPDF_of_nonneg h,
        one_mul,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
    · rw [atom,ite_eq_right (by linarith),exponentialPDF_of_neg (lt_of_not_ge h),mul_zero]
  rw [← (measurePreserving_add_left volume (max x y)).lintegral_comp (atom_meas x y)]
  simp_rw [he]
  rw [jump,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_exponentialPDF_eq_one one_pos,
    mul_one]

def steps (x s : ℝ) (y : Fin q → ℝ) :=
  ∏ i, jump (prior x y i) (after s y i)

def kernel (q : ℕ) (x s : ℝ) :=
  ∫⁻ y : Fin q → ℝ in Ici 0, steps x s y ∂volume

lemma prior_meas (x : ℝ) (q : ℕ) : Measurable (prior (q := q) x) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases <;> simp only [prior,Fin.cons_zero,Fin.cons_succ] <;> fun_prop

lemma after_meas (s : ℝ) (q : ℕ) : Measurable (after (q := q) s) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.lastCases <;> simp only [after,Fin.snoc_last,Fin.snoc_castSucc] <;> fun_prop

lemma steps_meas (x s : ℝ) (q : ℕ) : Measurable (steps (q := q) x s) := by
  unfold steps jump
  have hp := prior_meas x q
  have ha := after_meas s q
  fun_prop

lemma encode_density {s : ℝ} (hs : 0 ≤ s) (y : Fin q → ℝ) (v : Fin (q+1) → ℝ) :
    density s (encode y v) = if 0 ≤ y then ∏ i, atom (prior 0 y i) (after s y i) (v i) else 0 := by
  have he := encode_allowed s y v hs
  by_cases hy : 0 ≤ y
  · rw [ite_eq_left hy,density]
    split
    next h =>
      have hv := (he.mp h).2
      simp only [atom,ite_eq_left (hv _),total,encode_down,← Finset.sum_neg_distrib,Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    next h =>
      have hv := mt (fun hh => he.mpr ⟨hy,hh⟩) h
      obtain ⟨i,hi⟩ := not_forall.mp hv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
  · rw [density,ite_eq_right (fun h => hy (he.mp h).1),ite_eq_right hy]

lemma encode_integral {s : ℝ} (hs : 0 ≤ s) (y : Fin q → ℝ) :
    (∫⁻ v, density s (encode y v) ∂volume) = (Ici 0).indicator (steps 0 s) y := by
  simp_rw [encode_density hs]
  by_cases hy : 0 ≤ y
  · simp only [ite_eq_left hy,indicator_of_mem (show y ∈ Ici 0 from hy)]
    rw [volume_prod_integral (fun i => atom (prior 0 y i) (after s y i)) (fun _ => atom_meas _ _)]
    simp only [atom_integral,steps]
  · simp [hy]

lemma bridgeKernel (q : ℕ) {s : ℝ} (hs : 0 ≤ s) : mass q s = kernel q 0 s := by
  have h := encode_preserves q
  have hm := density_fixed q s
  erw [mass,← h.lintegral_comp hm,Measure.volume_eq_prod,lintegral_prod _ (hm.comp h.measurable).aemeasurable,
    kernel,← lintegral_indicator (orthant_measurable _)]
  exact lintegral_congr fun y => encode_integral hs y

lemma full_heights (a : ℕ) {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hb : ∀ v, f v ≤ 1) :
    full a f s = (mass (2*a+1) s)⁻¹ * ∫⁻ y : Fin (2*a+1) → ℝ in Ici 0,
      steps 0 s y * f (y 0) ∂volume := by
  have h := encode_preserves (2*a+1)
  have hm := (firstTest_meas a hf).comp (measurable_prodMk_left (x := s))
  simp only [Function.comp_def,Function.uncurry] at hm
  have hp : Measurable (fun x => density s x * firstTest a f s x) := (density_fixed _ _).mul hm
  erw [full,law_integral hm,← h.lintegral_comp hp,Measure.volume_eq_prod,
    lintegral_prod _ (hp.comp h.measurable).aemeasurable,← lintegral_indicator (orthant_measurable _)]
  congr 1
  apply lintegral_congr
  intro y
  have he (v) : firstTest a f s (encode y v) = f (y 0) := by
    rw [firstTest,rows_loss]
    have hh := encode_loss s y v (Fin.castSucc 0)
    rw [after,Fin.snoc_castSucc] at hh
    exact congrArg f hh
  simp only [Function.comp_apply,Function.uncurry_apply_pair]
  simp_rw [he]
  rw [lintegral_mul_const' _ _ (ne_of_lt ((hb _).trans_lt ENNReal.one_lt_top)),encode_integral hs]
  simp [indicator]

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q : ℕ}

lemma steps_last (x s z : ℝ) (y : Fin q → ℝ) :
    steps x s (after z y) = steps x z y * jump z s := by
  unfold steps prior after
  rw [Fin.prod_univ_castSucc,Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]

lemma steps_first (x s z : ℝ) (y : Fin q → ℝ) :
    steps x s (prior z y) = jump x z * steps z s y := by
  unfold steps prior after
  rw [Fin.prod_univ_succ,← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]

lemma kernel_zero (x s : ℝ) : kernel 0 x s = jump x s := by
  have hv : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
    simpa using volume_pi_pi (fun _ : Fin 0 => (univ : Set ℝ))
  have he : Ici (0 : Fin 0 → ℝ) = univ := eq_univ_of_forall fun _ i => Fin.elim0 i
  rw [kernel,he,Measure.restrict_univ,lintegral_unique,hv,mul_one,steps,Fin.prod_univ_one]
  change jump (prior x _ 0) (after s _ (Fin.last 0)) = _
  rw [prior,after,Fin.cons_zero,Fin.snoc_last]

lemma orthant_split (q : ℕ) (i : Fin (q+1)) {f : (Fin (q+1) → ℝ) → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ y in Ici 0, f y ∂volume) =
      ∫⁻ z in Ici (0:ℝ), ∫⁻ y : Fin q → ℝ in Ici 0,
        f (Fin.insertNth (α := fun _ => ℝ) i z y) ∂volume ∂volume := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  have hm := hf.indicator (orthant_measurable _)
  erw [← lintegral_indicator (orthant_measurable _),← hp.lintegral_comp hm,Measure.volume_eq_prod,
    lintegral_prod _ (hm.comp hp.measurable).aemeasurable,← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro z
  change (∫⁻ y : Fin q → ℝ, (Ici 0).indicator f (Fin.insertNth (α := fun _ => ℝ) i z y) ∂volume) = _
  by_cases hz : 0 ≤ z
  · rw [indicator_of_mem (show z ∈ Ici 0 from hz)]
    rw [← lintegral_indicator (orthant_measurable _)]
    apply lintegral_congr
    intro y
    have he : Fin.insertNth (α := fun _ => ℝ) i z y ∈ Ici 0 ↔ y ∈ Ici 0 := by
      change (∀ j, 0 ≤ Fin.insertNth (α := fun _ => ℝ) i z y j) ↔ ∀ j, 0 ≤ y j
      rw [Fin.forall_iff_succAbove i];simp [hz]
    simp only [indicator,he]
  · rw [indicator_of_notMem (show z ∉ Ici 0 from hz)]
    have he (y : Fin q → ℝ) : Fin.insertNth (α := fun _ => ℝ) i z y ∉ Ici 0 := by
      intro h
      apply hz
      simpa using h i
    simp only [indicator_of_notMem (he _),lintegral_zero]

lemma kernel_next (q : ℕ) (x s : ℝ) :
    kernel (q+1) x s = ∫⁻ z in Ici (0:ℝ), kernel q x z * jump z s ∂volume := by
  rw [kernel,orthant_split q (Fin.last q) (steps_meas _ _ _)]
  apply lintegral_congr
  intro z
  simp only [Fin.insertNth_last',← after.eq_def,steps_last]
  exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top

lemma kernel_test (q : ℕ) (x s : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hb : ∀ z, f z ≤ 1) :
    (∫⁻ y : Fin (q+1) → ℝ in Ici 0, steps x s y * f (y 0) ∂volume) =
      ∫⁻ z in Ici (0:ℝ), jump x z * kernel q z s * f z ∂volume := by
  have hm : Measurable (fun y : Fin (q+1) → ℝ => steps x s y * f (y 0)) :=
    (steps_meas _ _ _).mul (hf.comp (measurable_pi_apply _))
  rw [orthant_split q 0 hm]
  apply lintegral_congr
  intro z
  have he (y : Fin q → ℝ) : Fin.insertNth (α := fun _ => ℝ) 0 z y = prior z y := by
    simp [prior,Fin.insertNth_zero']
  simp only [he,steps_first,show ∀ y : Fin q → ℝ, prior z y 0 = z from fun _ => Fin.cons_zero ..]
  rw [lintegral_mul_const' _ _ (ne_of_lt ((hb z).trans_lt ENNReal.one_lt_top)),
    lintegral_const_mul' _ _ (show jump x z ≠ ⊤ from ENNReal.ofReal_ne_top)]
  rfl

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q a : ℕ} {z s t : ℝ}

lemma jump_bounds (hz : 0 ≤ z) (u : ℝ) :
    jump 0 u ≤ jump z u ∧ jump 0 z * jump z u ≤ jump 0 u := by
  unfold jump
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,max_eq_right hz]
  constructor <;> apply ENNReal.ofReal_le_ofReal <;> rw [Real.exp_le_exp]
  · rcases max_choice z u with he|he <;> linarith [le_max_left (0:ℝ) u,le_max_right (0:ℝ) u]
  · linarith [max_le_max hz (le_refl u)]

lemma steps_bounds (hz : 0 ≤ z) (s : ℝ) (y : Fin q → ℝ) :
    steps 0 s y ≤ steps z s y ∧ jump 0 z * steps z s y ≤ steps 0 s y := by
  have he (x : ℝ) : steps x s y = jump x (after s y 0) *
      ∏ i : Fin q, jump (y i) (after s y i.succ) := by
    rw [steps,Fin.prod_univ_succ];simp [prior]
  rw [he,he,← mul_assoc]
  exact ⟨mul_le_mul_left (jump_bounds hz _).1 _,mul_le_mul_left (jump_bounds hz _).2 _⟩

lemma kernel_bounds (hz : 0 ≤ z) (ht : z ≤ t) (q : ℕ) (s : ℝ) :
    ENNReal.ofReal (1-t) * kernel q 0 s ≤ jump 0 z * kernel q z s ∧
    jump 0 z * kernel q z s ≤ kernel q 0 s := by
  have h : ENNReal.ofReal (1-t) ≤ jump 0 z := by
    rw [jump,max_eq_right hz,zero_sub]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-z)])
  constructor
  · exact mul_le_mul' h (lintegral_mono fun y => (steps_bounds hz s y).1)
  · rw [kernel,kernel,← lintegral_const_mul' _ _ (show jump 0 z ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact lintegral_mono fun y => (steps_bounds hz s y).2

def below (t : ℝ) : ℝ → ℝ≥0∞ := (Iic t).indicator 1

lemma below_le (t z : ℝ) : below t z ≤ 1 := by simp [below,indicator];split <;> simp

lemma full_below (a : ℕ) (hs : 0 ≤ s) (t : ℝ) :
    full a (below t) s = (mass (2*a+1) s)⁻¹ *
      ∫⁻ z in Icc (0:ℝ) t, jump 0 z * kernel (2*a) z s ∂volume := by
  have hm : Measurable (below t) := measurable_one.indicator measurableSet_Iic
  rw [full_heights a hs hm (below_le t),kernel_test _ _ _ hm (below_le t)]
  have he (z : ℝ) : jump 0 z * kernel (2*a) z s * below t z =
      (Iic t).indicator (fun z => jump 0 z * kernel (2*a) z s) z := by
    simp [below,indicator]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ici_inter_Iic]

def ratio (q : ℕ) (s : ℝ) := (mass (q+1) s)⁻¹ * mass q s

lemma firstLoss (a : ℕ) (hs : 0 ≤ s) :
    ENNReal.ofReal t * ENNReal.ofReal (1-t) * ratio (2*a) s ≤ full a (below t) s ∧
    full a (below t) s ≤ ENNReal.ofReal t * ratio (2*a) s := by
  rw [full_below a hs t,ratio,bridgeKernel (2*a) hs]
  have h₁ := setLIntegral_mono' (μ := volume) (measurableSet_Icc (a := 0) (b := t))
    (fun z hz => (kernel_bounds hz.1 hz.2 (2*a) s).1)
  have h₂ := setLIntegral_mono' (μ := volume) (measurableSet_Icc (a := 0) (b := t))
    (fun z hz => (kernel_bounds hz.1 hz.2 (2*a) s).2)
  rw [setLIntegral_const,Real.volume_Icc,sub_zero] at h₁ h₂
  constructor
  · exact le_trans (le_of_eq (by ac_rfl)) (mul_le_mul_right h₁ _)
  · exact le_trans (mul_le_mul_right h₂ _) (le_of_eq (by ac_rfl))

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {s : ℝ}

def basis (i : ℕ) (s : ℝ) := s^i / (i.factorial : ℝ)

def monomial (i : ℕ) (s : ℝ) := ENNReal.ofReal (Real.exp (-s) * basis i s)

lemma basis_nn (hs : 0 ≤ s) (i : ℕ) : 0 ≤ basis i s := by unfold basis;positivity

lemma monomial_meas (i : ℕ) : Measurable (monomial i) := by unfold monomial basis;fun_prop

lemma monomial_full (i : ℕ) :
    (∫⁻ x in Ioi (0:ℝ), monomial i x ∂volume) = 1 := by
  have hp : (0:ℝ) < i+1 := by positivity
  have hi := Real.GammaIntegral_convergent hp
  have he := Real.Gamma_eq_integral hp
  rw [Real.Gamma_nat_eq_factorial] at he
  simp only [add_sub_cancel_right,Real.rpow_natCast] at hi he
  have hf : (i.factorial:ℝ) ≠ 0 := by positivity
  simp only [monomial,basis,← mul_div_assoc]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) ?_,integral_div,← he,div_self hf,
    ENNReal.ofReal_one]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have : 0 < x := hx
  change 0 ≤ Real.exp (-x) * x^i / _
  positivity

lemma basis_integral (i : ℕ) (hs : 0 ≤ s) :
    (∫⁻ x in Icc (0:ℝ) s, ENNReal.ofReal (basis i x) ∂volume) =
    ENNReal.ofReal (basis (i+1) s) := by
  have hi : IntegrableOn (basis i) (Icc 0 s) volume :=
    (show Continuous (basis i) by unfold basis;fun_prop).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
  · unfold basis
    rw [integral_div,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs,
      integral_pow,zero_pow (by omega),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one]
    congr 1
    field_simp
  · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
    exact basis_nn hx.1 _

lemma basis_add (i : ℕ) (s v : ℝ) :
    basis i (s+v) = ∑ j ∈ Finset.range (i+1), basis j s * basis (i-j) v := by
  rw [basis,add_pow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (i.choose j : ℝ) * j.factorial * (i-j).factorial = i.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [basis,basis]
  field_simp
  linear_combination s^j * v^(i-j) * h

lemma monomial_tail (i : ℕ) (hs : 0 ≤ s) :
    (∫⁻ x in Ioi s, monomial i x ∂volume) = ∑ j ∈ Finset.range (i+1), monomial j s := by
  rw [← (measurePreserving_add_left volume s).setLIntegral_comp_preimage measurableSet_Ioi
    (monomial_meas i),show (fun x => s+x) ⁻¹' Ioi s = Ioi 0 by ext;simp]
  let g := fun j v => monomial j s * monomial (i-j) v
  have he (v) (hv : v ∈ Ioi (0:ℝ)) : monomial i (s+v) = ∑ j ∈ Finset.range (i+1), g j v := by
    have h := (show 0 < v from hv).le
    simp only [monomial,neg_add,Real.exp_add,basis_add,Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity)
      (mul_nonneg (basis_nn hs _) (basis_nn h _)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g monomial
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (basis_nn hs _))]
    congr 1;ring
  rw [setLIntegral_congr_fun measurableSet_Ioi he,lintegral_finsetSum _ (f := g)
    (fun j _ => measurable_const.mul (monomial_meas _))]
  exact Finset.sum_congr rfl fun j _ => by
    unfold g
    rw [lintegral_const_mul _ (monomial_meas _),monomial_full,mul_one]


lemma basis_step (i : ℕ) (hs : 0 ≤ s) :
    (∫⁻ x in Ici (0:ℝ), monomial i x * jump x s ∂volume) =
      ∑ j ∈ Finset.range (i+2), monomial j s := by
  have hu : Ici (0:ℝ) = Icc 0 s ∪ Ioi s := by
    ext x; simp only [mem_Ici,mem_union,mem_Icc,mem_Ioi];constructor
    · exact fun h => (le_or_gt x s).imp_left fun hx => ⟨h,hx⟩
    · exact fun h => h.elim And.left fun h' => hs.trans h'.le
  have hd : Disjoint (Icc 0 s) (Ioi s) :=
    disjoint_left.mpr fun _ ha hb => not_lt.mpr ha.2 hb
  have hl (x) (hx : x ∈ Icc 0 s) : monomial i x * jump x s =
      ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (basis i x) := by
    rw [monomial,jump,max_eq_right hx.2,← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le (basis_nn hx.1 _)),mul_right_comm,← Real.exp_add,
      show -x+(x-s) = -s by ring,ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hr (x) (hx : x ∈ Ioi s) : monomial i x * jump x s = monomial i x := by
    rw [jump,max_eq_left (le_of_lt hx),sub_self,Real.exp_zero,ENNReal.ofReal_one,mul_one]
  rw [hu,lintegral_union measurableSet_Ioi hd,setLIntegral_congr_fun measurableSet_Icc hl,
    setLIntegral_congr_fun measurableSet_Ioi hr,monomial_tail i hs,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,basis_integral i hs,Finset.sum_range_succ _ (i+1),
    add_comm,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace Bridge
variable {q i : ℕ}

/-- The coefficient for degree i when the bridge has q interior heights. -/
def ballot (q i : ℕ) : ℝ :=
  if i ≤ q then ((2*q-i).choose q : ℝ) - (2*q-i).choose (q+1) else 0

lemma ballot_top (q : ℕ) : ballot q q = 1 := by
  simp [ballot,show 2*q-q = q by omega]

lemma ballot_out (h : q < i) : ballot q i = 0 := ite_eq_right (not_le.mpr h)

lemma ballot_eq (h : i ≤ q) : ballot q i * (q+1:ℝ) =
    ((2*q-i).choose q : ℝ) * (i+1:ℝ) := by
  have hh := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq (2*q-i) q)
  rw [show 2*q-i-q=q-i by omega] at hh
  push_cast [Nat.cast_sub h] at hh
  rw [ballot,ite_eq_left h]
  linarith

lemma ballot_pos (h : i ≤ q) : 0 < ballot q i := by
  have hh : 0 < ((2*q-i).choose q : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  apply pos_of_mul_pos_left _ (show (0:ℝ) ≤ q+1 by positivity)
  rw [ballot_eq h];positivity

lemma ballot_nn (q i : ℕ) : 0 ≤ ballot q i := by
  rcases le_or_gt i q with h|h
  · exact (ballot_pos h).le
  · exact (ballot_out h).symm.le

lemma ballot_diff (q i : ℕ) :
    ballot (q+1) (i+1) - ballot (q+1) (i+2) = ballot q i := by
  rcases lt_trichotomy i q with h|rfl|h
  · rw [ballot,ballot,ballot,ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left h.le,
      show 2*(q+1)-(i+1) = (2*q-i).succ by omega,show 2*(q+1)-(i+2)=2*q-i by omega,
      Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.cast_add,Nat.cast_add]
    ring
  · rw [ballot_top,ballot_top,ballot_out (by omega),sub_zero]
  · rw [ballot_out (by omega),ballot_out (by omega),ballot_out h,sub_zero]

lemma ballot_start (q : ℕ) : ballot (q+1) 0 = ballot (q+1) 1 := by
  have h₁ := ballot_eq (show 0 ≤ q+1 by omega)
  have h₂ := ballot_eq (show 1 ≤ q+1 by omega)
  rw [Nat.sub_zero,Nat.cast_zero,zero_add,mul_one] at h₁
  rw [Nat.cast_one] at h₂
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq (2*(q+1)-1) (q+1))
  rw [Nat.sub_add_cancel (by omega),show 2*(q+1)-(q+1)=q+1 by omega] at hc
  push_cast at hc h₁ h₂
  apply mul_right_cancel₀ (show (q:ℝ)+1+1 ≠ 0 by positivity)
  rw [h₁,h₂]
  apply mul_right_cancel₀ (show (q:ℝ)+1 ≠ 0 by positivity)
  linarith

lemma ballot_sum (q j : ℕ) :
    (∑ i ∈ Finset.range (q+1), if j < i+2 then ballot q i else 0) = ballot (q+1) j := by
  let f := fun i => ballot (q+1) (max j (i+1))
  have he (i : ℕ) : (if j < i+2 then ballot q i else 0) = f i - f (i+1) := by
    unfold f
    split
    next h => rw [max_eq_right (by omega),max_eq_right (by omega),ballot_diff]
    next h => rw [max_eq_left (by omega),max_eq_left (by omega),sub_self]
  simp_rw [he]
  rw [Finset.sum_range_sub']
  unfold f
  rw [ballot_out (show q+1 < max j (q+1+1) by omega),sub_zero]
  cases j
  · exact (ballot_start q).symm
  · rw [max_eq_left (by omega)]

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
namespace Bridge
variable {s : ℝ}

lemma expand_row (q : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range (q+1), ENNReal.ofReal (ballot q i) *
      ∑ j ∈ Finset.range (i+2), f j) =
      ∑ j ∈ Finset.range (q+2), ENNReal.ofReal (ballot (q+1) j) * f j := by
  have hi (i : ℕ) (h : i ∈ Finset.range (q+1)) :
      ENNReal.ofReal (ballot q i) * (∑ j ∈ Finset.range (i+2), f j) =
      ∑ j ∈ Finset.range (q+2), ENNReal.ofReal (if j < i+2 then ballot q i else 0) * f j := by
    rw [Finset.mul_sum]
    have he : Finset.range (i+2) = (Finset.range (q+2)).filter (fun j => j < i+2) := by
      have := Finset.mem_range.mp h
      ext j;simp;omega
    rw [he,Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split <;> simp
  rw [Finset.sum_congr rfl hi,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,← ballot_sum q j,ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => ite_nonneg (ballot_nn _ _) le_rfl

lemma kernelPoly (q : ℕ) (hs : 0 ≤ s) :
    kernel q 0 s = ∑ i ∈ Finset.range (q+1), ENNReal.ofReal (ballot q i) * monomial i s := by
  induction q generalizing s with
  | zero =>
    simp [kernel_zero,jump,max_eq_right hs,ballot_top,monomial,basis]
  | succ q ih =>
    rw [kernel_next,← expand_row q (fun i => monomial i s)]
    let g := fun i x => ENNReal.ofReal (ballot q i) * (monomial i x * jump x s)
    have hm (i : ℕ) : Measurable (g i) := by
      have hj : Measurable (fun x => jump x s) := by unfold jump;fun_prop
      exact measurable_const.mul ((monomial_meas _).mul hj)
    have h (x) (hx : x ∈ Ici (0:ℝ)) : kernel q 0 x * jump x s =
        ∑ i ∈ Finset.range (q+1), g i x := by
      rw [ih hx,Finset.sum_mul];simp only [g,mul_assoc]
    rw [setLIntegral_congr_fun measurableSet_Ici h,lintegral_finsetSum _ (f := g) (fun i _ => hm i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,basis_step i hs]

def weight (q i : ℕ) (s : ℝ) := ballot q i * basis i s
def poly (q : ℕ) (s : ℝ) := ∑ i ∈ Finset.range (q+1), weight q i s

lemma weight_nn (hs : 0 ≤ s) (q i : ℕ) : 0 ≤ weight q i s :=
  mul_nonneg (ballot_nn _ _) (basis_nn hs _)

lemma poly_pos (q : ℕ) (hs : 0 ≤ s) : 0 < poly q s := by
  apply Finset.sum_pos' (fun i _ => weight_nn hs q i)
  exact ⟨0,Finset.mem_range.mpr (by omega),by simpa [weight,basis] using ballot_pos (Nat.zero_le q)⟩

lemma mass_poly (q : ℕ) (hs : 0 ≤ s) :
    mass q s = ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (poly q s) := by
  rw [bridgeKernel q hs,kernelPoly q hs,poly,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => weight_nn hs q i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [monomial,weight,ENNReal.ofReal_mul (ballot_nn _ _),ENNReal.ofReal_mul (Real.exp_pos _).le,
    mul_left_comm]

lemma ratio_poly (q : ℕ) (hs : 0 ≤ s) :
    ratio q s = ENNReal.ofReal (poly q s / poly (q+1) s) := by
  have hp := poly_pos (q+1) hs
  have h := Real.exp_pos (-s)
  rw [ratio,mass_poly _ hs,mass_poly _ hs,ENNReal.ofReal_div_of_pos hp,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    mul_mul_mul_comm,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h).ne'
      ENNReal.ofReal_ne_top,one_mul,div_eq_mul_inv,mul_comm]

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
namespace Bridge
variable {q i : ℕ} {s : ℝ}

lemma ballot_step (q i : ℕ) : ballot (q+1) (i+1) ≤ ballot (q+1) i := by
  cases i with
  | zero => exact (ballot_start _).symm.le
  | succ j => exact sub_nonneg.mp ((ballot_diff q j).symm ▸ ballot_nn q j)

lemma ballot_ratio (h : i ≤ q+1) :
    (2*(q:ℝ)+2-i)*(2*(q:ℝ)+1-i) * ballot q i =
      ((q:ℝ)+2)*(q+1-i) * ballot (q+1) i := by
  rcases eq_or_lt_of_le h with rfl|hi
  · rw [ballot_out (by omega),Nat.cast_add,Nat.cast_one,sub_self]
    ring
  have hi' : i ≤ q := by omega
  have h₁ := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.add_one_mul_choose_eq (2*q-i) q)
  have h₂ := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq (2*q-i+1) (q+1))
  rw [show 2*q-i+1+1 = 2*(q+1)-i by omega,
    show 2*(q+1)-i-(q+1)=q+1-i by omega] at h₂
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h₁
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : i ≤ 2*(q+1)),Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_sub h,Nat.cast_add,Nat.cast_one] at h₂
  have h₃ := ballot_eq hi'
  have h₄ := ballot_eq h
  rw [Nat.cast_add,Nat.cast_one] at h₄
  apply mul_right_cancel₀ (show (q:ℝ)+1 ≠ 0 by positivity)
  calc
    _ = (2*(q:ℝ)+2-i)*((q:ℝ)+1)*(((2*q-i+1).choose (q+1):ℝ)*(i+1)) := by
      rw [mul_assoc _ (ballot q i),h₃]
      linear_combination (2*(q:ℝ)+2-i)*(i+1)*h₁
    _ = _ := by
      linear_combination ((q:ℝ)+1)*(i+1)*h₂ - ((q:ℝ)+1)*(q+1-i)*h₄

lemma coefficient_error {p r x y : ℝ} (hp : 4 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ p-1)
    (hy : 0 ≤ y)
    (he : (2*p-2-r)*(2*p-3-r)*x = p*(p-1-r)*y) :
    p*|x-y/4| ≤ 10*(r+1)*y := by
  let d := (2*p-2-r)*(2*p-3-r)
  have hd : p^2 ≤ 4*d := by
    have h := mul_le_mul (show p-1 ≤ 2*p-2-r by linarith)
      (show p-2 ≤ 2*p-3-r by linarith) (by linarith) (by linarith)
    unfold d;nlinarith
  have hd' : 0 < 4*d := lt_of_lt_of_le (by nlinarith) hd
  have ha : |4*p*(p-1-r)-d| ≤ 10*p*(r+1) := by
    rw [abs_le]
    unfold d
    constructor <;> nlinarith [mul_nonneg hr (show 0 ≤ p-1-r by linarith)]
  apply le_of_mul_le_mul_left _ hd'
  calc
    _ = p*(|4*p*(p-1-r)-d| * y) := by
      have h₁ : 4*d*(x-y/4) = (4*p*(p-1-r)-d)*y := by unfold d;linarith
      have h₂ := congrArg abs h₁
      rw [abs_mul,abs_mul (4*p*(p-1-r)-d),abs_of_pos hd',abs_of_nonneg hy] at h₂
      rw [mul_left_comm,h₂]
    _ ≤ p*(10*p*(r+1)*y) := by gcongr
    _ = p^2*(10*(r+1)*y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
namespace Bridge
variable {q i : ℕ} {s : ℝ}

lemma weight_error (hq : 2 ≤ q) (hi : i ≤ q+1) (hs : 0 ≤ s) :
    ((q:ℝ)+2)*|weight q i s - weight (q+1) i s / 4| ≤
      10*((i:ℝ)+1)*weight (q+1) i s := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (i:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hi
  have hh := coefficient_error (p := (q:ℝ)+2) (r := i) (x := ballot q i) (by linarith)
    (by positivity) (by linarith) (ballot_nn (q+1) i) (by linarith [ballot_ratio hi])
  unfold weight
  rw [mul_div_right_comm,← sub_mul,abs_mul,abs_of_nonneg (basis_nn hs i),← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (basis_nn hs i)

lemma weight_step (hs : 0 ≤ s) (q i : ℕ) :
    ((i+1:ℕ):ℝ)*weight (q+1) (i+1) s ≤ s * weight (q+1) i s := by
  have hh := mul_le_mul_of_nonneg_right (ballot_step q i)
    (mul_nonneg hs (basis_nn hs i))
  apply le_trans _ (hh.trans_eq (by unfold weight;ring))
  unfold weight basis
  rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
  apply le_of_eq
  field_simp

lemma weight_mean (hs : 0 ≤ s) (q : ℕ) :
    (∑ i ∈ Finset.range (q+2), (i:ℝ)*weight (q+1) i s) ≤ s * poly (q+1) s := by
  rw [Finset.sum_range_succ',Nat.cast_zero,zero_mul,add_zero]
  apply le_trans (Finset.sum_le_sum fun i _ => weight_step hs q i)
  rw [← Finset.mul_sum,poly,Finset.sum_range_succ _ (q+1)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (weight_nn hs _ _)) hs

lemma poly_error (hq : 2 ≤ q) (hs : 0 ≤ s) :
    ((q:ℝ)+2) * |poly q s - poly (q+1) s / 4| ≤ 10*(s+1)*poly (q+1) s := by
  have hp : poly q s = ∑ i ∈ Finset.range (q+2), weight q i s := by
    rw [Finset.sum_range_succ,show weight q (q+1) s = 0 by
      rw [weight,ballot_out (by omega),zero_mul],add_zero];rfl
  have he : (∑ i ∈ Finset.range (q+2), 10*((i:ℝ)+1)*weight (q+1) i s) =
      10*((∑ i ∈ Finset.range (q+2), (i:ℝ)*weight (q+1) i s)+poly (q+1) s) := by
    rw [poly,← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  apply le_trans _ (show (∑ i ∈ Finset.range (q+2), 10*((i:ℝ)+1)*weight (q+1) i s) ≤ _
    by rw [he];linarith [weight_mean hs q])
  rw [hp,poly,Finset.sum_div,← Finset.sum_sub_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => weight_error hq (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hs

lemma kernelRatio (hq : 2 ≤ q) (hs : 0 ≤ s) :
    |poly q s / poly (q+1) s - 1/4| ≤ 10*(s+1)/((q:ℝ)+2) := by
  have hp := poly_pos (q+1) hs
  rw [show poly q s / poly (q+1) s - 1/4 =
    (poly q s - poly (q+1) s/4) / poly (q+1) s by field_simp,
    abs_div,abs_of_pos hp,div_le_div_iff₀ hp (by positivity),mul_comm]
  exact poly_error hq hs

end Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n a : ℕ} {t s ε u : ℝ}

namespace Bridge

def above (t : ℝ) : ℝ → ℝ≥0∞ := (Ioi t).indicator 1

lemma full_sum (a : ℕ) (hs : 0 ≤ s) (t : ℝ) :
    full a (below t) s + full a (above t) s = 1 := by
  have h : IsProbabilityMeasure (law (2*a+1) s) := probability _ hs
  have hm := (firstTest_meas a (show Measurable (below t) from
    measurable_one.indicator measurableSet_Iic)).comp (measurable_prodMk_left (x := s))
  simp only [Function.comp_def,Function.uncurry] at hm
  have he (x) : firstTest a (below t) s x + firstTest a (above t) s x = 1 := by
    simp [firstTest,below,above,indicator,← not_le]
    split <;> simp
  rw [full,full,← lintegral_add_left hm]
  simp [he]

lemma full_estimate (ha : 1 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (he : 10*(s+1)/(2*(a:ℝ)+2) ≤ ε) :
    ENNReal.ofReal (t*(1-t)/4-ε) ≤ full a (below t) s ∧
    ENNReal.ofReal (1-t/4-ε) ≤ full a (above t) s := by
  have hh := kernelRatio (show 2 ≤ 2*a by omega) hs
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hh.trans he)
  have hf := firstLoss (t := t) a hs
  rw [ratio_poly _ hs,← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul
    (mul_nonneg ht (sub_nonneg.mpr ht')),← ENNReal.ofReal_mul ht] at hf
  have hε : 0 ≤ ε := by linarith
  constructor
  · apply le_trans _ hf.1
    apply ENNReal.ofReal_le_ofReal
    have h : t*(1-t) ≤ 1 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht (sub_nonneg.mpr ht')),
      mul_le_mul_of_nonneg_right h hε]
  · have hb := hf.2.trans (ENNReal.ofReal_le_ofReal (show
        t*(poly (2*a) s / poly (2*a+1) s) ≤ t/4+ε by
          nlinarith [mul_le_mul_of_nonneg_left h₂ ht]))
    rw [show 1-t/4-ε = 1-(t/4+ε) by ring,ENNReal.ofReal_sub _ (by positivity),
      ENNReal.ofReal_one,tsub_le_iff_right,← full_sum a hs t,add_comm]
    exact add_le_add le_rfl hb

end Bridge

def gapTest (t : ℝ) (n : ℕ) (j : Fin (2*n)) (z : CutArrays j) : ℝ≥0∞ :=
  if Hit j t (assemble j z) then 1 else 0

def noGapTest (t : ℝ) (n : ℕ) (j : Fin (2*n)) (z : CutArrays j) : ℝ≥0∞ :=
  if Hit j t (assemble j z) then 0 else 1

lemma gapTest_meas (t : ℝ) (j : Fin (2*n)) : Measurable (gapTest t n j) :=
  Measurable.ite (measurableSet_setOfPred.mpr
    ((measurable_hit j t).comp (assemble_preserves j).measurable)) measurable_const measurable_const

lemma gapTest_sum (t : ℝ) (H : TestsAt n) :
    backTest H (gapTest t n) + backTest H (noGapTest t n) = backMean H := by
  unfold backTest backMean cutAverage
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let w := fun z => (H j).backWeight (picked j z) z
  have hm : Measurable w := picked_measurable (H j).back_meas
  have he (z) : w z * gapTest t n j z + w z * noGapTest t n j z = w z := by
    unfold gapTest noGapTest
    split <;> simp
  have hf (g : CutArrays j → ℝ≥0∞) (h : ∀ z, g z ≤ 1) :
      (∫⁻ z, w z * g z ∂cutLaw j) ≠ ⊤ := ne_of_lt ((lintegral_le_const
        (Eventually.of_forall fun z => mul_le_one' ((H j).back_le _ _) (h z))).trans_lt
          ENNReal.one_lt_top)
  have hh : Measurable (fun z => w z * gapTest t n j z) := hm.mul (gapTest_meas _ _)
  rw [← ENNReal.toReal_add (hf (gapTest t n j) (by intro z;unfold gapTest;split <;> simp))
    (hf (noGapTest t n j) (by intro z;unfold noGapTest;split <;> simp)),← lintegral_add_left hh]
  simp_rw [he]
  rfl

lemma gapTest_match (t : ℝ) (j : Fin (2*n)) (z : CutArrays j) (v : ℝ)
    (h : successorGap (assemble j z) j = some v) :
    gapTest t n j z = Bridge.below t v ∧ noGapTest t n j z = Bridge.above t v := by
  simp [gapTest,noGapTest,Hit,h,Bridge.below,Bridge.above,indicator,← not_le]
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
variable {n : ℕ} {t ε : ℝ}

lemma gap_order (he : 0 < ε) :
    ∃ a : ℕ, ∃ u : ℝ, 1 ≤ a ∧ u ≤ 1 ∧
      (∀ s ∈ Icc 0 (4*u*((a+1:ℕ):ℝ)), 10*(s+1)/(2*(a:ℝ)+2) ≤ ε) ∧
      ∀ᶠ n in atTop, meanRisk n (a+1) u < ε := by
  let u := min 1 (ε/40)
  have hu : 0 < u := by unfold u;positivity
  have hd : u ≤ ε/40 := min_le_right _ _
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp dyadic_tendsto
  obtain ⟨i,hi,hk,hm⟩ := ((dyadic_tendsto.eventually (eventually_ge_atTop 2)).and
    ((ht.eventually (eventually_ge_atTop (10/ε))).and (meanDescent hu he))).exists
  change 2 ≤ (2:ℕ)^i at hi
  change 10/ε ≤ ((2^i:ℕ):ℝ) at hk
  generalize (2:ℕ)^i = k at hi hk hm
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine ⟨a,u,by omega,min_le_left _ _,?_,hm⟩
  intro s hs
  rw [div_le_iff₀ (by positivity)]
  have h' := (div_le_iff₀ he).mp hk
  have h := hs.2
  push_cast at h h'
  linarith [mul_le_mul_of_nonneg_right hd (show (0:ℝ) ≤ a+1 by positivity)]

lemma cutGap (H : MultiplierPair) (ht : 0 ≤ t) (ht' : t ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      t*(1-t)/4 * backMean (H.tests n) - ε ≤ backTest (H.tests n) (gapTest t n) ∧
      backTest (H.tests n) (gapTest t n) ≤ t/4 * backMean (H.tests n) + ε := by
  let d := ε/4
  have hd : 0 < d := by unfold d;positivity
  obtain ⟨a,u,ha,hu,hb,hm⟩ := gap_order hd
  have h₁ := bridgeLower a H (f := Bridge.below t)
    (measurable_one.indicator measurableSet_Iic) (Bridge.below_le t) (gapTest t)
    (fun _ j z v h => (gapTest_match t j z v h).1)
    (by intros;unfold gapTest;split <;> simp) hu
    (show t*(1-t)/4-d ≤ 1 by nlinarith) hd
    (fun s hs => (Bridge.full_estimate ha ht ht' hs.1 (hb s hs)).1)
  have h₂ := bridgeLower a H (f := Bridge.above t)
    (measurable_one.indicator measurableSet_Ioi) (by intro v;unfold Bridge.above indicator;split <;> simp)
    (noGapTest t) (fun _ j z v h => (gapTest_match t j z v h).2)
    (by intros;unfold noGapTest;split <;> simp) hu
    (show 1-t/4-d ≤ 1 by linarith) hd
    (fun s hs => (Bridge.full_estimate ha ht ht' hs.1 (hb s hs)).2)
  filter_upwards [hm,h₁,h₂] with n hn hl hr
  have h := mul_le_mul_of_nonneg_left (backMean_bounds (H.tests n)).2 hd.le
  have he' : ε = 4*d := by unfold d;ring
  constructor <;> linarith [gapTest_sum t (H.tests n)]

def oneTest (α : Type) [MeasurableSpace α] : Test α :=
  ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

def unitPair : MultiplierPair where
  tests := fun _ _ => ⟨fun _ => oneTest _,fun _ => oneTest _⟩
  agree := by
    simp [disagreement,cutAverage,Multipliers.discrepancy,oneTest,Side.err]

lemma unit_back (hn : 0 < n) : backMean (unitPair.tests n) = 1 := by
  simp [backMean,cutAverage,unitPair,Multipliers.backWeight,oneTest,hn.ne']

lemma unit_hits (hn : 0 < n) (ht : 0 < t) :
    backTest (unitPair.tests n) (gapTest t n) = t * (∫ w, gapDensity w t ∂grid n) := by
  simp_rw [gap_frequency hn ht]
  rw [frequency_expectation t (fun j => measurableSet_setOfPred.mpr (measurable_hit j t)),
    div_mul_eq_div_div, mul_div_cancel₀ _ ht.ne']
  unfold backTest cutAverage
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let A := {w | Hit j t w}
  have hm : MeasurableSet A := measurableSet_setOfPred.mpr (measurable_hit _ _)
  have he : (fun z => ((unitPair.tests n) j).backWeight (picked j z) z * gapTest t n j z) =
      (assemble j ⁻¹' A).indicator 1 := by
    funext z
    simp [unitPair,Multipliers.backWeight,oneTest,gapTest,indicator,A]
  rw [he,lintegral_indicator_one ((assemble_preserves j).measurable hm),
    (assemble_preserves j).measure_preimage hm.nullMeasurableSet]
  rfl

lemma meanLower : MeanLower := by
  intro t ht ht' δ hδ
  filter_upwards [eventually_gt_atTop 0,cutGap unitPair ht.le ht' (mul_pos ht hδ)] with n hn h
  have hh := h.1
  rw [unit_back hn,unit_hits hn ht] at hh
  apply le_of_mul_le_mul_left _ ht
  nlinarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace Smooth
variable {N : ℕ} {k : ℝ} {x : Fin N → ℝ}

/-- At boundary j the forward recurrence has read only entries strictly before j. -/
def past (k : ℝ) (x : Fin N → ℝ) : Fin (N+1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 (fun i v => (x i+k*v)/(1+k))

/-- At boundary j the backward recurrence has read entries from j onward. -/
def future (k : ℝ) (x : Fin N → ℝ) : Fin (N+1) → ℝ :=
  Fin.reverseInduction (motive := fun _ => ℝ) 0 (fun i v => (x i+k*v)/(1+k))

lemma past_zero (k : ℝ) (x : Fin N → ℝ) : past k x 0 = 0 := Fin.induction_zero _ _
lemma future_last (k : ℝ) (x : Fin N → ℝ) : future k x (Fin.last N) = 0 :=
  Fin.reverseInduction_last

lemma past_step (k : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    past k x i.succ = (x i+k*past k x i.castSucc)/(1+k) := Fin.induction_succ _ _ i

lemma future_step (k : ℝ) (x : Fin N → ℝ) (i : Fin N) :
    future k x i.castSucc = (x i+k*future k x i.succ)/(1+k) := Fin.reverseInduction_castSucc i

lemma smooth_bound {a b : ℝ} (hk : 0 ≤ k) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    (a+k*b)/(1+k) ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (add_nonneg ha.1 (mul_nonneg hk hb.1)) (by positivity),?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [ha.2,hb.2]

lemma past_bound (hk : 0 ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin (N+1)) :
    past k x i ∈ Icc (0:ℝ) 1 := by
  induction i using Fin.induction with
  | zero => simp [past_zero]
  | succ i ih => rw [past_step];exact smooth_bound hk (hx i) ih

lemma future_bound (hk : 0 ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (i : Fin (N+1)) :
    future k x i ∈ Icc (0:ℝ) 1 := by
  induction i using Fin.reverseInduction with
  | last => simp [future_last]
  | cast i ih => rw [future_step];exact smooth_bound hk (hx i) ih

lemma past_eq (hk : 0 ≤ k) (i : Fin N) :
    (1+k)*past k x i.succ = x i+k*past k x i.castSucc := by
  rw [past_step,mul_div_cancel₀ _ (by positivity)]

lemma future_eq (hk : 0 ≤ k) (i : Fin N) :
    (1+k)*future k x i.castSucc = x i+k*future k x i.succ := by
  rw [future_step,mul_div_cancel₀ _ (by positivity)]

lemma telescope (f : Fin (N+1) → ℝ) :
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0 := by
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [Finset.sum_sub_distrib];linarith

def energy (k : ℝ) (x : Fin N → ℝ) := ∑ i : Fin N, x i * future k x i.castSucc

lemma transfer (hk : 0 ≤ k) (x : Fin N → ℝ) (y : Fin (N+1) → ℝ) (hy : y (Fin.last N) = 0) :
    ∑ i : Fin N, x i * y i.castSucc =
      ∑ i : Fin N, past k x i.succ * ((1+k)*y i.castSucc - k*y i.succ) := by
  have h := telescope (fun i => k * past k x i * y i)
  rw [hy,past_zero,mul_zero,mul_zero,zero_mul,sub_zero] at h
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,← h]
  exact Finset.sum_congr rfl fun i _ => by
    linear_combination -y i.castSucc * past_eq (x := x) hk i

lemma energy_past (hk : 0 ≤ k) (x : Fin N → ℝ) :
    energy k x = ∑ i : Fin N, past k x i.succ * x i := by
  rw [energy,transfer hk x _ (future_last _ _)]
  simp_rw [future_eq hk,add_sub_cancel_right]

lemma cross (hk : 0 ≤ k) (x : Fin N → ℝ) :
    (∑ i : Fin N, past k x i.succ * future (2*k) x i.castSucc) =
    2*energy (2*k) x - energy k x := by
  rw [energy_past hk,energy,transfer hk x _ (future_last _ _),
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination -past k x i.succ * future_eq (x := x) (show 0 ≤ 2*k by positivity) i

lemma past_sq (hk : 0 ≤ k) (x : Fin N → ℝ) :
    (∑ i : Fin N, past k x i.succ ^ 2) ≤ energy k x := by
  have h := telescope (fun i => k * past k x i ^ 2)
  rw [past_zero,zero_pow (by decide),mul_zero,sub_zero] at h
  have h₀ : 0 ≤ k * past k x (Fin.last N) ^ 2 := by positivity
  rw [energy_past hk,← sub_nonneg,← Finset.sum_sub_distrib]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [Finset.mul_sum]
  apply le_trans (h₀.trans_eq h.symm)
  apply Finset.sum_le_sum
  intro i _
  have he := congrArg (fun z => z * past k x i.succ) (past_eq (x := x) hk i)
  linarith [mul_nonneg hk (sq_nonneg (past k x i.succ - past k x i.castSucc))]

lemma future_sq (hk : 0 ≤ k) (x : Fin N → ℝ) :
    (∑ i : Fin N, future k x i.castSucc ^ 2) ≤ energy k x := by
  have h := telescope (fun i => k * future k x i ^ 2)
  rw [future_last,zero_pow (by decide),mul_zero] at h
  have h₀ : 0 ≤ k * future k x 0 ^ 2 := by positivity
  rw [energy,← sub_nonneg,← Finset.sum_sub_distrib]
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ) < 2)
  rw [Finset.mul_sum]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin N) _ =>
    show k * future k x i.castSucc ^ 2 - k * future k x i.succ ^ 2 ≤
        2*(x i * future k x i.castSucc - future k x i.castSucc ^ 2) by
      have he := congrArg (fun z => z * future k x i.castSucc) (future_eq (x := x) hk i)
      linarith [mul_nonneg hk (sq_nonneg (future k x i.castSucc - future k x i.succ))])
  rw [Finset.sum_sub_distrib] at h
  rw [Finset.sum_sub_distrib] at hl
  linarith

end Smooth
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace Smooth
variable {N : ℕ} {k ε : ℝ} {x : Fin N → ℝ}

lemma energy_bounds (hk : 0 ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    energy k x ∈ Icc (0:ℝ) N := by
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i).1 (future_bound hk hx i.castSucc).1
  · simpa [energy] using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (mul_le_of_le_one_left (future_bound hk hx i.castSucc).1 (hx i).2).trans (future_bound hk hx i.castSucc).2

lemma square_error (hk : 0 ≤ k) (x : Fin N → ℝ) :
    (∑ i : Fin N, (past k x i.succ - future (2*k) x i.castSucc)^2) ≤
      3*(energy k x - energy (2*k) x) := by
  simp_rw [sub_sq, mul_assoc (2:ℝ)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,cross hk]
  linarith [past_sq hk x,future_sq (by positivity : 0 ≤ 2*k) x]

def trimmed (m : ℕ) (i : Fin N) : Fin (N+1) := ⟨i.val-m,by omega⟩

lemma past_diff (hk : 0 < k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (i j : Fin (N+1)) (h : i ≤ j) :
    k*|past k x j - past k x i| ≤ (j.val:ℝ)-i.val := by
  induction j using Fin.induction with
  | zero => simp [show i = 0 from le_antisymm h (Fin.zero_le _)]
  | succ j ih =>
    rcases h.eq_or_lt with he|he
    · simp [he]
    have h' : i ≤ j.castSucc := by simpa [Fin.le_def,Fin.lt_def] using he
    have hh := past_eq (x := x) hk.le j
    have hb := past_bound hk.le hx j.succ
    have hl : k * |past k x j.succ - past k x j.castSucc| ≤ 1 := by
      rw [← abs_of_pos hk,← abs_mul,abs_of_pos hk,abs_le]
      constructor <;> linarith [hb.1,hb.2,(hx j).1,(hx j).2]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_le _ (past k x j.castSucc) _) hk.le)
    rw [mul_add,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    have h₀ := ih h'
    rw [Fin.val_castSucc] at h₀
    linarith

lemma start_error {K : ℝ} (hK : 0 < K) (hk : K ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (m : ℕ) (i : Fin N) :
    |past k x (trimmed m i) - past k x i.succ| ≤ (m+1)/K := by
  have h := past_diff (hK.trans_le hk) hx (trimmed m i) i.succ (by simp [trimmed,Fin.le_def];omega)
  rw [abs_sub_comm,le_div_iff₀' hK]
  apply le_trans ((mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans h)
  rw [sub_le_iff_le_add]
  exact_mod_cast (show i.succ.val ≤ m+1+(trimmed m i).val by simp [trimmed];omega)

lemma end_error {K : ℝ} (hK : 0 < K) (hk : K ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (i : Fin N) : |future k x i.castSucc - future k x i.succ| ≤ 1/K := by
  have hh := future_eq (x := x) (hK.trans_le hk).le i
  have hb := future_bound (hK.trans_le hk).le hx i.castSucc
  rw [le_div_iff₀' hK]
  apply le_trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  have hp := hK.trans_le hk
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
  constructor <;> linarith [hb.1,hb.2,(hx i).1,(hx i).2]

def discrepancy (m : ℕ) (k : ℝ) (x : Fin N → ℝ) (i : Fin N) :=
  |past k x (trimmed m i) - future (2*k) x i.succ|

lemma sum_error {K : ℝ} (hK : 0 < K) (hk : K ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (m : ℕ) (he : 0 < ε) :
    ε * (∑ i, discrepancy m k x i) ≤ 3*(energy k x - energy (2*k) x) +
      N*(ε^2/4+ε*((m+2)/K)) := by
  have hp := hK.trans_le hk
  have hi (i : Fin N) : ε * discrepancy m k x i ≤
      (past k x i.succ - future (2*k) x i.castSucc)^2 + (ε^2/4+ε*((m+2)/K)) := by
    have h : discrepancy m k x i ≤ |past k x i.succ - future (2*k) x i.castSucc| +
        (m+2)/K := by
      unfold discrepancy
      have h₁ := start_error hK hk hx m i
      have h₂ := end_error hK (show K ≤ 2*k by linarith) hx i
      rw [show ((m:ℝ)+2)/K = (m+1)/K + 1/K by ring]
      linarith [abs_sub_le (past k x (trimmed m i)) (past k x i.succ) (future (2*k) x i.succ),
        abs_sub_le (past k x i.succ) (future (2*k) x i.castSucc) (future (2*k) x i.succ)]
    nlinarith [sq_nonneg (|past k x i.succ - future (2*k) x i.castSucc| - ε/2),
      sq_abs (past k x i.succ - future (2*k) x i.castSucc)]
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum fun i _ => hi i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add (square_error hp.le x) le_rfl

end Smooth
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace Smooth
variable {N : ℕ} {k K : ℝ} {x : Fin N → ℝ}

def mean (x : Fin N → ℝ) := (∑ i, x i) / (N:ℝ)

lemma mean_bounds (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) : mean x ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hx i).1) (by positivity),?_⟩
  apply div_le_of_le_mul₀ (by positivity) (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hx i).2

lemma mean_mul (x : Fin N → ℝ) : N * mean x = ∑ i, x i := by
  by_cases hn : N = 0
  · subst N;simp
  · exact mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)

lemma future_sum (hk : 0 ≤ k) (x : Fin N → ℝ) :
    ∑ i : Fin N, future k x i.castSucc = (∑ i, x i) - k*future k x 0 := by
  have h := telescope (future k x)
  rw [future_last,Finset.sum_sub_distrib] at h
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => future_eq (x := x) hk i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at ht
  linarith [congrArg (fun z => k*z) h]

lemma future_shift (hk : 0 ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    (∑ i : Fin N, future k x i.succ) ≤ ∑ i, x i := by
  have h := telescope (future k x)
  rw [future_last,Finset.sum_sub_distrib,future_sum hk] at h
  nlinarith [(future_bound hk hx 0).1]

lemma energy_mean (hk : 0 ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    N*(mean x)^2 ≤ energy k x + 2*k := by
  have h := Finset.sum_nonneg (s := Finset.univ) fun i : Fin N => fun _ =>
    sq_nonneg (mean x - future k x i.castSucc)
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
  rw [future_sum hk,← mean_mul x] at h
  have he := mul_le_of_le_one_left (future_bound hk hx 0).1 (mean_bounds hx).2
  have ht := he.trans (future_bound hk hx 0).2
  linarith [mul_le_mul_of_nonneg_left ht hk,future_sq hk x]

lemma shift_correlation (hK : 0 < K) (hk : K ≤ k) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    N*(mean x)^2 ≤ (∑ i : Fin N, x i * future k x i.succ) + 2*k + N/K := by
  have h (i : Fin N) : x i * future k x i.castSucc ≤ x i * future k x i.succ + 1/K := by
    have ht := (abs_le.mp (end_error hK hk hx i)).2
    linarith [mul_le_mul_of_nonneg_left ht (hx i).1,
      mul_le_mul_of_nonneg_right (hx i).2 (by positivity : 0 ≤ 1/K)]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at ht
  have h' := energy_mean (hK.le.trans hk) hx
  unfold energy at h'
  linarith

end Smooth
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical

namespace Smooth
variable {N L : ℕ} {ε : ℝ} {x : Fin N → ℝ}

def scale (L i : ℕ) := (L:ℝ)*2^i
def cap (L : ℕ) := (L:ℝ)*2^L

lemma scale_low (L i : ℕ) : (L:ℝ) ≤ scale L i :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma scale_high {i : ℕ} (hi : i < L) : 2*scale L i ≤ cap L := by
  rw [scale,cap,mul_left_comm,mul_comm (2:ℝ) (2^i),← pow_succ]
  gcongr
  · norm_num
  · exact hi

lemma scale_step (L i : ℕ) : 2*scale L i = scale L (i+1) := by unfold scale;ring

/-- Leave m steps before the cut so each short competitor stays on the first side.
Averaging over dyadic scales makes the energy differences telescope. -/
def earlier (m L : ℕ) (x : Fin N → ℝ) (j : Fin N) :=
  mean (fun i : Fin L => past (scale L i.val) x (trimmed m j))

/-- Start after the cut and double the corresponding scale in the first average. -/
def later (L : ℕ) (x : Fin N → ℝ) (j : Fin N) :=
  mean (fun i : Fin L => future (2*scale L i.val) x j.succ)

lemma earlier_bound (m L : ℕ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (j : Fin N) :
    earlier m L x j ∈ Icc (0:ℝ) 1 :=
  mean_bounds fun _ => past_bound (by unfold scale;positivity) hx _

lemma later_bound (L : ℕ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (j : Fin N) :
    later L x j ∈ Icc (0:ℝ) 1 :=
  mean_bounds fun _ => future_bound (by unfold scale;positivity) hx _

lemma later_total (L : ℕ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    ∑ j, later L x j ≤ ∑ j, x j := by
  by_cases hl : L = 0
  · subst L
    simp [later,mean]
    exact Finset.sum_nonneg fun i _ => (hx i).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ))
  rw [Finset.mul_sum]
  simp only [later,mean_mul]
  rw [Finset.sum_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun (i : Fin L) _ =>
    future_shift (by unfold scale;positivity : 0 ≤ 2*scale L i.val) hx

lemma later_correlation (hl : 0 < L) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) :
    N*(mean x)^2 ≤ (∑ j, x j * later L x j) + 2*cap L + N/L := by
  have h (i : Fin L) : N*(mean x)^2 ≤
      (∑ j, x j * future (2*scale L i.val) x j.succ) + 2*cap L + N/L := by
    have hp : (L:ℝ) ≤ 2*scale L i.val := by linarith [scale_low L i.val,Nat.cast_nonneg (α := ℝ) L]
    exact (shift_correlation (by positivity) hp hx).trans (by gcongr;exact scale_high i.isLt)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ))
  rw [mul_add,mul_add,Finset.mul_sum]
  simp_rw [mul_left_comm (L:ℝ) (x _),later,mean_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  linarith

lemma error_total (hl : 0 < L) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (m : ℕ) (he : 0 < ε) :
    ε * (∑ j, |earlier m L x j - later L x j|) ≤
      N*(3/L + (ε^2/4+ε*((m+2)/L))) := by
  have hp : 0 < (L:ℝ) := by positivity
  have hi (j) : L*|earlier m L x j - later L x j| ≤
      ∑ i : Fin L, discrepancy m (scale L i.val) x j := by
    rw [← abs_of_pos hp,← abs_mul,mul_sub,earlier,later,mean_mul,mean_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun j _ => hi j
  rw [← Finset.mul_sum,Finset.sum_comm] at h₁
  have ht := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin L) _ =>
    sum_error hp (scale_low L i.val) hx m he
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,scale_step] at ht
  have h₂ := (mul_le_mul_of_nonneg_left h₁ he.le).trans ht
  have h₃ : (∑ i : Fin L, (energy (scale L i.val) x - energy (scale L (i.val+1)) x)) ≤ N := by
    rw [← Finset.sum_range (f := fun i => energy (scale L i) x - energy (scale L (i+1)) x),
      Finset.sum_range_sub' (fun i => energy (scale L i) x)]
    exact sub_le_self _ (energy_bounds (by unfold scale;positivity) hx).1 |>.trans
      (energy_bounds (by unfold scale;positivity) hx).2
  apply le_of_mul_le_mul_left _ hp
  have hh : (L:ℝ)*(3/L)=3 := mul_div_cancel₀ _ hp.ne'
  linarith [congrArg (fun y => (N:ℝ)*y) hh]

end Smooth
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical
namespace Smooth
variable {N : ℕ} {x y : Fin N → ℝ}

lemma past_meas (k : ℝ) (i : Fin (N+1)) : Measurable (fun x : Fin N → ℝ => past k x i) := by
  induction i using Fin.induction with
  | zero => simp only [past_zero];exact measurable_const
  | succ i ih =>
    simp only [past_step]
    exact ((measurable_pi_apply i).add (measurable_const.mul ih)).div_const _

lemma future_meas (k : ℝ) (i : Fin (N+1)) : Measurable (fun x : Fin N → ℝ => future k x i) := by
  induction i using Fin.reverseInduction with
  | last => simp only [future_last];exact measurable_const
  | cast i ih =>
    simp only [future_step]
    exact ((measurable_pi_apply i).add (measurable_const.mul ih)).div_const _

lemma earlier_meas (m L : ℕ) (j : Fin N) : Measurable (fun x : Fin N → ℝ => earlier m L x j) :=
  (Finset.measurable_fun_sum _ fun _ _ => past_meas _ _).div_const _

lemma later_meas (L : ℕ) (j : Fin N) : Measurable (fun x : Fin N → ℝ => later L x j) :=
  (Finset.measurable_fun_sum _ fun _ _ => future_meas _ _).div_const _

lemma past_congr (k : ℝ) (i : Fin (N+1)) (h : ∀ j : Fin N, j.val < i.val → x j = y j) :
    past k x i = past k y i := by
  induction i using Fin.induction with
  | zero => rw [past_zero,past_zero]
  | succ i ih =>
    rw [past_step,past_step,h i (by simp),ih (by intro j hj;simp at hj ⊢;exact h j (by simp;omega))]

lemma future_congr (k : ℝ) (i : Fin (N+1)) (h : ∀ j : Fin N, i.val ≤ j.val → x j = y j) :
    future k x i = future k y i := by
  induction i using Fin.reverseInduction with
  | last => rw [future_last,future_last]
  | cast i ih =>
    rw [future_step,future_step,h i (by simp),ih (by intro j hj;simp at hj;exact h j (by simp;omega))]

lemma earlier_congr (m L : ℕ) (i : Fin N) (h : ∀ j : Fin N, j.val + m < i.val → x j = y j) :
    earlier m L x i = earlier m L y i := by
  unfold earlier mean
  congr 1
  exact Finset.sum_congr rfl fun j _ => past_congr _ _ (fun l hl => h l (by simp [trimmed] at hl;omega))

lemma later_congr (L : ℕ) (i : Fin N) (h : ∀ j : Fin N, i.val < j.val → x j = y j) :
    later L x i = later L y i := by
  unfold later mean
  congr 1
  exact Finset.sum_congr rfl fun j _ => future_congr _ _ (fun l hl => h l (by simp at hl;omega))

end Smooth
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal
variable {n m : ℕ} {i j : Fin (2*n)} {p q r : Route n} {w : Vertex n → ℝ}

def kept (b : Bool) (j : Fin (2*n)) (l : Fin (2*n+1)) :=
  if b then l ≤ j.castSucc else j.castSucc < l

def keepPath (b : Bool) (j : Fin (2*n)) (p r : Route n) : Route n :=
  fun l => if kept b j l then p l else r l

def keepScore (b : Bool) (j : Fin (2*n)) (p : Route n) (w : Vertex n → ℝ) :=
  ∑ l, if kept b j l then w (p l) else 0

lemma keepScore_meas (b : Bool) (j : Fin (2*n)) (p : Route n) :
    Measurable (keepScore b j p) := by
  apply Finset.measurable_fun_sum
  intro l _
  by_cases h : kept b j l
  · simp only [ite_eq_left h];exact measurable_pi_apply _
  · simp only [ite_eq_right h];exact measurable_const

lemma keep_mem (b : Bool) (hp : p ∈ paths n) (hr : r ∈ paths n) (he : edge j p = edge j r) :
    keepPath b j p r ∈ paths n := by
  have h : p j.castSucc = r j.castSucc := congrArg Prod.fst he
  cases b
  · have h' : keepPath false j p r = splice r p j := by
      funext l;by_cases hl : l ≤ j.castSucc
      · simp [keepPath,kept,splice,hl,not_lt.mpr hl]
      · simp [keepPath,kept,splice,hl,lt_of_not_ge hl]
    rw [h'];exact splice_mem hr hp j (by rw [← h];exact (path_iff.mp hp).2.2 j)
  · have h' : keepPath true j p r = splice p r j := by funext l;simp [keepPath,kept,splice]
    rw [h'];exact splice_mem hp hr j (by rw [h];exact (path_iff.mp hr).2.2 j)

lemma keep_diff (b : Bool) (j : Fin (2*n)) (p q r : Route n) (w : Vertex n → ℝ) :
    score w (keepPath b j p r) - score w (keepPath b j q r) =
      keepScore b j p w - keepScore b j q w := by
  unfold score keepScore
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : kept b j l <;> simp [keepPath,h]

def fitsSide (b : Bool) (j i : Fin (2*n)) (m : ℕ) :=
  if b then i.val+m < j.val else j.val < i.val

lemma side_levels {b : Bool} (h : fitsSide b j i m) :
    kept b j i.succ ∧ ∀ l : Fin (2*n+1), ¬kept b j l →
      l ≤ i.castSucc ∨ i.val+m < l.val := by
  cases b <;> simp only [fitsSide,kept,Bool.false_eq_true,ite_true,ite_false,
    Fin.le_def,Fin.lt_def,Fin.val_castSucc,Fin.val_succ] at * <;>
    constructor <;> intros <;> omega

lemma side_outside {b : Bool} (h : fitsSide b j i m) (hq : q ∈ localList p i m) :
    ∀ l, ¬kept b j l → q l = p l := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
  intro l hl
  rcases (side_levels h).2 l hl with h'|h'
  · exact (Finset.mem_filter.mp ha).2.1 l h'
  · exact hb l h'

lemma side_edge {b : Bool} (h : fitsSide b j i m) (hq : q ∈ localList p i m) :
    edge j q = edge j p := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
  have hc := (Finset.mem_filter.mp ha).2.1
  unfold edge
  cases b
  · change j.val < i.val at h
    exact Prod.ext (hc _ (by simp only [Fin.le_def,Fin.val_castSucc];omega)) (hc _ (by simp only [Fin.le_def,Fin.val_succ,Fin.val_castSucc];omega))
  · change i.val+m < j.val at h
    exact Prod.ext (hb _ (by simp;omega)) (hb _ (by simp;omega))

lemma keep_local {b : Bool} (h : fitsSide b j i m) (hq : q ∈ localList p i m)
    (hr : r ∈ paths n) (he : edge j p = edge j r) :
    keepPath b j q r ∈ localList (keepPath b j p r) i m := by
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hq
  obtain ⟨hc,hd,hf⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨keep_mem b hc hr ((side_edge h hq).trans he),fun l hl => ?_,?_⟩,fun l hl => ?_⟩
  · simp [keepPath,hd l hl]
  · simpa [keepPath,(side_levels h).1] using hf
  · simp [keepPath,hb l hl]

lemma keep_same (b : Bool) (j : Fin (2*n)) (p : Route n) : keepPath b j p p = p := by
  funext l;simp [keepPath]

lemma keepScore_change {b : Bool} {v : Vertex n → ℝ}
    (h : ∀ z, (if b then level z ≤ j.val else j.val < level z) → v z = w z)
    (hp : p ∈ paths n) : keepScore b j p v = keepScore b j p w := by
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : kept b j l
  · rw [ite_eq_left hl,ite_eq_left hl,h _ (by rw [path_level hp];exact hl)]
  · rw [ite_eq_right hl,ite_eq_right hl]
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal

variable {n m : ℕ} {i j : Fin (2*n)} {p q : Route n} {w : Vertex n → ℝ}

def sideCheap (b : Bool) (j : Fin (2*n)) (e : Edge n) (m : ℕ) (i : Fin (2*n)) (t : ℝ)
    (v : Vertex n → ℝ) :=
  ∃ p ∈ paths n, edge j p = e ∧
    (∀ r ∈ paths n, edge j r = e → keepScore b j r v ≤ keepScore b j p v) ∧
    ∃ q ∈ localList p i m, keepScore b j p v - keepScore b j q v ≤ t

lemma sideCheap_meas (b : Bool) (j : Fin (2*n)) (e : Edge n) (m : ℕ) (i : Fin (2*n)) (t : ℝ) :
    Measurable (sideCheap b j e m i t) :=
  Measurable.exists fun _ => measurable_const.and (measurable_const.and
    ((Measurable.forall fun _ => measurable_const.imp (measurable_const.imp
      (measurableSet_setOfPred.mp (measurableSet_le (keepScore_meas _ _ _) (keepScore_meas _ _ _))))).and
      (Measurable.exists fun _ => measurable_const.and (measurableSet_setOfPred.mp
        (measurableSet_le ((keepScore_meas _ _ _).sub (keepScore_meas _ _ _)) measurable_const)))))

lemma sideCheap_iff {b : Bool} (h : fitsSide b j i m) {t : ℝ} {v : Vertex n → ℝ}
    (hv : ∀ z, (if b then level z ≤ j.val else j.val < level z) → v z = w z)
    (hw : ∀ p : Route n, Wins p w → winner w = p) :
    sideCheap b j (edge j (winner w)) m i t v ↔ Short m i t w := by
  have hr := winner_mem w
  have he (p : Route n) (hp : p ∈ paths n) (he : edge j p = edge j (winner w)) :
      keepScore b j p v - keepScore b j (winner w) v =
      score w (keepPath b j p (winner w)) - score w (winner w) := by
    rw [keepScore_change hv hp,keepScore_change hv hr,← keep_diff _ _ _ _ (winner w),keep_same]
  constructor
  · rintro ⟨p,hp,ep,hm,q,hq,ht⟩
    have hp' : winner w = keepPath b j p (winner w) := by
      apply hw
      refine ⟨keep_mem b hp hr ep,fun r hr' => ?_⟩
      exact ((winner_wins w).2 r hr').trans
        (sub_nonneg.mp (by rw [← he p hp ep];exact sub_nonneg.mpr (hm _ hr rfl)))
    have hq' := (alt_properties i (Finset.mem_filter.mp hq).1).1
    unfold Short
    rw [hp']
    refine ⟨_,keep_local h hq hr ep,?_⟩
    rw [keep_diff,← keepScore_change hv hp,← keepScore_change hv hq']
    exact ht
  · rintro ⟨q,hq,ht⟩
    refine ⟨_,hr,rfl,fun r hr' er => sub_nonpos.mp ?_,q,hq,?_⟩
    · rw [he _ hr' er]
      exact sub_nonpos.mpr ((winner_wins w).2 _ (keep_mem b hr' hr er))
    · have hq' := (alt_properties i (Finset.mem_filter.mp hq).1).1
      have hh : keepPath b j q (winner w) = q := by
        funext l
        unfold keepPath
        split
        · rfl
        next hl => exact (side_outside h hq _ hl).symm
      rw [keepScore_change hv hr,keepScore_change hv hq',← keep_diff _ _ _ _ (winner w),keep_same,hh]
      exact ht

def signal (m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (i : Fin (2*n)) : ℝ :=
  if Short m i t w then 1 else 0

def halfSignal (b : Bool) (j : Fin (2*n)) (e : Edge n) (m : ℕ) (t : ℝ)
    (w : Vertex n → ℝ) (i : Fin (2*n)) : ℝ :=
  if sideCheap b j e m i t w then 1 else 0

lemma signal_bound (m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (i : Fin (2*n)) :
    signal m t w i ∈ Icc (0:ℝ) 1 := by unfold signal;split <;> simp

lemma signal_meas (n m : ℕ) (t : ℝ) : Measurable (signal (n := n) m t) :=
  Measurable.of_eval fun i => Measurable.ite (measurableSet_setOfPred.mpr
    (measurable_short m i t)) measurable_const measurable_const

lemma halfSignal_meas (b : Bool) (j : Fin (2*n)) (e : Edge n) (m : ℕ) (t : ℝ) :
    Measurable (halfSignal b j e m t) := Measurable.of_eval fun _ =>
  Measurable.ite (measurableSet_setOfPred.mpr (sideCheap_meas _ _ _ _ _ _))
    measurable_const measurable_const

lemma halfSignal_bound (b : Bool) (j : Fin (2*n)) (e : Edge n) (m : ℕ) (t : ℝ)
    (w : Vertex n → ℝ) (i : Fin (2*n)) :
    halfSignal b j e m t w i ∈ Icc (0:ℝ) 1 := by unfold halfSignal;split <;> simp
open MeasureTheory ProbabilityTheory Set Filter Smooth
open scoped Classical ENNReal Topology
variable {n : ℕ} {j : Fin (2*n)}

def localTests (m L : ℕ) (t : ℝ) (n : ℕ) : TestsAt n :=
  fun j => {
    front := fun e => {
      val := fun D => earlier m L (halfSignal true j e m t (assemble j (dualWeights D,0))) j
      meas := (earlier_meas m L j).comp ((halfSignal_meas true j e m t).comp
        ((assemble_preserves j).measurable.comp ((dualWeights_volume _).measurable.prodMk
          measurable_const)))
      bound := fun _ => earlier_bound _ _ (halfSignal_bound _ _ _ _ _ _) _ }
    back := fun e => {
      val := fun D => later L (halfSignal false j e m t (assemble j (0,dualWeights D))) j
      meas := (later_meas L j).comp ((halfSignal_meas false j e m t).comp
        ((assemble_preserves j).measurable.comp (measurable_const.prodMk
          (dualWeights_volume _).measurable)))
      bound := fun _ => later_bound _ (halfSignal_bound _ _ _ _ _ _) _ }
  }

lemma localTests_ae (m L : ℕ) (t : ℝ) (j : Fin (2*n)) :
    ∀ᵐ z ∂cutLaw j,
      ((localTests m L t n j).front (picked j z)).val (cutData j z).1 =
        earlier m L (signal m t (assemble j z)) j ∧
      ((localTests m L t n j).back (picked j z)).val (cutData j z).2 =
        later L (signal m t (assemble j z)) j := by
  filter_upwards [(assemble_preserves j).quasiMeasurePreserving.ae (ae_unique n)] with z hz
  simp only [localTests,cutData,weights_boundary]
  constructor
  · apply earlier_congr
    intro i hi
    have he (v : Vertex n) (hv : level v ≤ j.val) : assemble j (z.1,0) v = assemble j z v := by
      simp [assemble,hv]
    simp only [halfSignal,signal,picked,sideCheap_iff (b := true) (j := j) (i := i) (m := m) hi he hz]
  · apply later_congr
    intro i hi
    have he (v : Vertex n) (hv : j.val < level v) : assemble j (0,z.2) v = assemble j z v := by
      simp [assemble,not_le.mpr hv]
    simp only [halfSignal,signal,picked,sideCheap_iff (b := false) (j := j) (i := i) (m := m) hi he hz]

def averageGrid (n : ℕ) (X : (Vertex n → ℝ) → Fin (2*n) → ℝ) :=
  ∫ w, mean (X w) ∂grid n

lemma averageGrid_eq (X : (Vertex n → ℝ) → Fin (2*n) → ℝ) (hx : Measurable X)
    (hb : ∀ w i, X w i ∈ Icc (0:ℝ) 1)
    {F : (j : Fin (2*n)) → Edge n → CutArrays j → ℝ≥0∞}
    (he : ∀ j, ∀ᵐ z ∂cutLaw j, F j (picked j z) z = ENNReal.ofReal (X (assemble j z) j)) :
    cutAverage n F = averageGrid n X := by
  have hi (j) : Integrable (fun w => X w j) (grid n) :=
    (Test.mk _ ((measurable_pi_apply j).comp hx) (fun w => hb w j)).integrable _
  have hh (j) : (∫⁻ z, F j (picked j z) z ∂cutLaw j).toReal = ∫ w, X w j ∂grid n := by
    rw [lintegral_congr_ae (he j)]
    have hm : Measurable (fun w => ENNReal.ofReal (X w j)) :=
      ((measurable_pi_apply j).comp hx).ennreal_ofReal
    rw [(assemble_preserves j).lintegral_comp hm,
      ← ofReal_integral_eq_lintegral_ofReal (hi j) (Eventually.of_forall fun w => (hb w j).1),
      ENNReal.toReal_ofReal (integral_nonneg fun w => (hb w j).1)]
  unfold averageGrid mean cutAverage
  rw [integral_div,integral_finsetSum _ (f := fun j w => X w j) (fun j _ => hi j),
    Nat.cast_mul,Nat.cast_ofNat]
  simp_rw [hh]

def prediction (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) := later L (signal m t w)

def differenceGrid (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (j : Fin (2*n)) :=
  |earlier m L (signal m t w) j - prediction L m t w j|

lemma prediction_meas (n L m : ℕ) (t : ℝ) : Measurable (prediction (n := n) L m t) :=
  Measurable.of_eval fun j => (later_meas L j).comp (signal_meas n m t)

lemma difference_meas (n L m : ℕ) (t : ℝ) : Measurable (differenceGrid (n := n) L m t) := by
  apply Measurable.of_eval
  intro j
  simp only [differenceGrid,prediction,← Real.norm_eq_abs]
  exact (((earlier_meas _ _ _).comp (signal_meas _ _ _)).sub
    ((later_meas _ _).comp (signal_meas _ _ _))).norm

lemma difference_bound (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (j : Fin (2*n)) :
    differenceGrid L m t w j ∈ Icc (0:ℝ) 1 := by
  refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
  unfold prediction
  obtain ⟨ha,hb⟩ := earlier_bound m L (signal_bound m t w) j
  obtain ⟨hc,hd⟩ := later_bound L (signal_bound m t w) j
  constructor <;> linarith

lemma local_disagreement (n m L : ℕ) (t : ℝ) :
    disagreement (localTests m L t n) = averageGrid n (differenceGrid L m t) := by
  apply averageGrid_eq _ (difference_meas _ _ _ _) (difference_bound _ _ _)
  intro j
  filter_upwards [localTests_ae m L t j] with z hz
  rw [Multipliers.discrepancy,hz.1,hz.2];rfl
open MeasureTheory ProbabilityTheory Set Filter Smooth
open scoped Classical ENNReal Topology
variable {n L : ℕ} {ε : ℝ}

lemma average_integrable {X : (Vertex n → ℝ) → Fin (2*n) → ℝ} (hx : Measurable X)
    (hb : ∀ w i, X w i ∈ Icc (0:ℝ) 1) : Integrable (fun w => mean (X w)) (grid n) := by
  have hm : Measurable (fun w => mean (X w)) :=
    (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).comp hx).div_const _
  exact (Test.mk _ hm (fun w => mean_bounds (hb w))).integrable _

lemma disagreement_bound (hn : 0 < n) (hl : 0 < L) (m : ℕ) (t : ℝ) (he : 0 < ε) :
    ε * disagreement (localTests m L t n) ≤ 3/L + (ε^2/4+ε*((m+2)/L)) := by
  rw [local_disagreement,averageGrid,← integral_const_mul]
  have h := (average_integrable (difference_meas n L m t) (difference_bound L m t)).const_mul ε
  apply le_trans (integral_mono h (integrable_const (3/(L:ℝ) + (ε^2/4+ε*((m+2)/L)))) ?_)
  · rw [integral_const,probReal_univ,one_smul]
  · intro w
    have hN : 0 < ((2*n:ℕ):ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hN
    dsimp only
    rw [mul_left_comm,mean_mul]
    exact error_total hl (signal_bound m t w) m he

lemma size_limit : Tendsto (fun n => (topIndex n:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp topIndex_limit

lemma disagreement_limit (m : ℕ) (t : ℝ) :
    Tendsto (fun n => disagreement (localTests m (topIndex n) t n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hv (c : ℝ) : Tendsto (fun n => c / (topIndex n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop size_limit
  have h := (hv 3).add (((hv (m+2)).const_mul ε).const_add (ε^2/4))
  rw [mul_zero,add_zero,zero_add] at h
  have hε : ε^2/4 < ε*ε := by nlinarith
  filter_upwards [eventually_gt_atTop 0,topIndex_limit.eventually (eventually_gt_atTop 0),
    h.eventually (gt_mem_nhds hε)] with n hn hl hh
  have h₀ : 0 ≤ disagreement (localTests m (topIndex n) t n) := by
    unfold disagreement cutAverage;positivity
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h₀]
  exact lt_of_mul_lt_mul_left ((disagreement_bound hn hl m t he).trans_lt hh) he.le

def smoothPair (m : ℕ) (t : ℝ) : MultiplierPair :=
  ⟨fun n => localTests m (topIndex n) t n,disagreement_limit m t⟩

lemma cap_limit :
    Tendsto (fun n => cap (topIndex n)/(n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (1:ℝ)/meso n ^ 94) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 94 ≠ 0)).comp meso_tendsto)
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold cap;positivity) ?_ ht
  filter_upwards [meso_tendsto.eventually (eventually_ge_atTop 100)] with n hn
  have hp : 0 < meso n := by linarith
  have h₁ := (top_length hn).1
  have h₂ : (topIndex n:ℝ) ≤ ((2^topIndex n:ℕ):ℝ) :=
    Nat.cast_le.mpr Nat.lt_two_pow_self.le
  have hc : cap (topIndex n) ≤ meso n ^ 6 := by
    unfold cap
    rw [show (6:ℕ) = 3+3 by decide,pow_add]
    rw [Nat.cast_pow,Nat.cast_ofNat] at h₁ h₂
    exact mul_le_mul (h₂.trans h₁) h₁ (by positivity) (by positivity)
  rw [← meso_hundred n]
  apply le_trans (div_le_div_of_nonneg_right hc (by positivity))
  exact le_of_eq (by field_simp)

lemma smooth_error_limit : Tendsto (fun n => cap (topIndex n)/(n:ℝ) + 1/(topIndex n:ℝ))
    atTop (𝓝 0) := by
  simpa only [add_zero] using cap_limit.add
    (show Tendsto (fun n => (1:ℝ)/(topIndex n:ℝ)) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop size_limit)
open MeasureTheory ProbabilityTheory Set Filter Smooth
open scoped Classical ENNReal Topology
variable {n L : ℕ} {t : ℝ}

/-- Weight the hit at j by a prediction formed from later short gaps. -/
def response (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (j : Fin (2*n)) :=
  if Hit j t w then prediction L m t w j else 0

lemma prediction_bound (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (j : Fin (2*n)) :
    prediction L m t w j ∈ Icc (0:ℝ) 1 := later_bound L (signal_bound m t w) j

lemma response_bound (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (j : Fin (2*n)) :
    response L m t w j ∈ Icc (0:ℝ) 1 := by
  unfold response
  split
  · exact prediction_bound _ _ _ _ _
  · simp

lemma response_meas (n L m : ℕ) (t : ℝ) : Measurable (response (n := n) L m t) :=
  Measurable.of_eval fun j => Measurable.ite (measurableSet_setOfPred.mpr (measurable_hit j t))
    ((measurable_pi_apply j).comp (prediction_meas n L m t)) measurable_const

lemma back_prediction (n m L : ℕ) (t : ℝ) :
    backMean (localTests m L t n) = averageGrid n (prediction L m t) := by
  apply averageGrid_eq _ (prediction_meas _ _ _ _) (prediction_bound _ _ _)
  intro j
  filter_upwards [localTests_ae m L t j] with z hz
  rw [Multipliers.backWeight,hz.2];rfl

lemma back_response (n m L : ℕ) (t : ℝ) :
    backTest (localTests m L t n) (gapTest t n) = averageGrid n (response L m t) := by
  apply averageGrid_eq _ (response_meas _ _ _ _) (response_bound _ _ _)
  intro j
  filter_upwards [localTests_ae m L t j] with z hz
  rw [Multipliers.backWeight,hz.2]
  by_cases h : Hit j t (assemble j z) <;> simp [gapTest,response,prediction,h]

lemma response_ge (L m : ℕ) (t : ℝ) (w : Vertex n → ℝ) (j : Fin (2*n)) :
    signal m t w j * prediction L m t w j ≤ response L m t w j := by
  by_cases h : Short m j t w
  · simp [signal,response,h,short_hit h]
  · simpa [signal,h] using (response_bound L m t w j).1

lemma signal_density (m : ℕ) (ht : 0 < t) (w : Vertex n → ℝ) :
    mean (signal m t w) = t * localDensity m t w := by
  simp only [mean,signal,localDensity,frequency,indicator,mem_ofPred_eq,Pi.one_apply,
    Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_div_div,mul_div_cancel₀ _ ht.ne']

lemma back_mean_le (n L m : ℕ) (ht : 0 < t) :
    backMean (localTests m L t n) ≤ t * ∫ w, localDensity m t w ∂grid n := by
  rw [back_prediction,averageGrid,← integral_const_mul]
  refine integral_mono (average_integrable (prediction_meas _ _ _ _) (prediction_bound _ _ _))
    ((local_integrable n m t).const_mul t) fun w => ?_
  dsimp only
  rw [← signal_density m ht]
  exact div_le_div_of_nonneg_right (later_total L (signal_bound _ _ _)) (by positivity)

lemma point_correlation (hn : 0 < n) (hl : 0 < L) (m : ℕ) (ht : 0 < t)
    (w : Vertex n → ℝ) :
    t^2 * localDensity m t w ^ 2 ≤ mean (response L m t w) + (cap L / n + 1/(L:ℝ)) := by
  have h := later_correlation hl (signal_bound m t w)
  rw [signal_density m ht,mul_pow] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2*n:ℕ):ℝ))
  rw [mul_add,mean_mul]
  have he : ((2*n:ℕ):ℝ) * (cap L/n+1/(L:ℝ)) = 2*cap L + ((2*n:ℕ):ℝ)/L := by
    push_cast
    field_simp
  rw [he,← add_assoc]
  exact h.trans (add_le_add (add_le_add
    (Finset.sum_le_sum fun j _ => response_ge L m t w j) le_rfl) le_rfl)

lemma back_sq_le (hn : 0 < n) (hl : 0 < L) (m : ℕ) (ht : 0 < t) :
    t^2 * (∫ w, localDensity m t w ^ 2 ∂grid n) ≤
      backTest (localTests m L t n) (gapTest t n) + (cap L/n+1/(L:ℝ)) := by
  rw [back_response,averageGrid,← integral_const_mul]
  have h := average_integrable (response_meas n L m t) (response_bound L m t)
  have h' := integrable_const (μ := grid n) (cap L/n+1/(L:ℝ))
  have hh := integral_mono ((local_sq_integrable n m ht).const_mul (t^2)) (h.add h')
    (point_correlation hn hl m ht)
  erw [integral_add h h',integral_const,probReal_univ,one_smul] at hh
  exact hh

lemma localMoment : LocalMoment := by
  intro m _ t ht ht' δ hδ
  have hd : 0 < t^2*δ/2 := by positivity
  filter_upwards [eventually_gt_atTop 0,topIndex_limit.eventually (eventually_gt_atTop 0),
    cutGap (smoothPair m t) ht.le ht' hd,smooth_error_limit.eventually (gt_mem_nhds hd)]
    with n hn hl hc he
  have h := hc.2
  change backTest (localTests m (topIndex n) t n) (gapTest t n) ≤
    t/4 * backMean (localTests m (topIndex n) t n) + t^2*δ/2 at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith [back_sq_le hn hl m ht,mul_le_mul_of_nonneg_left
    (back_mean_le n (topIndex n) m ht) ht.le]

end Gaps

/-- The independent exponential grids satisfy (H). -/
theorem gaps_law : FiniteGridGapLaw := by
  exact Gaps.law_of_moments Gaps.meanLower Gaps.localMoment

end LatticePaths
