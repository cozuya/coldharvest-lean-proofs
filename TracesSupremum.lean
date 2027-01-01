module
public import Mathlib
public import ManyTraces
@[expose] public section
noncomputable section

namespace TracesSupremum

open ManyTraces

/-- All absolute event errors of a fixed record, over every question and preparation. -/
def eventErrors {I Q Y : Type} [Fintype I] [Fintype Y] {a : ℕ}
    (P : Q → Fin a → Matrix I I ℂ) (M : Y → Matrix I I ℂ)
    (d : Y → Q → Fin a → ℝ) : Set ℝ :=
  {x | ∃ (q : Q) (ρ : Matrix I I ℂ) (s : Finset (Fin a)),
    IsPreparation ρ ∧
    x = |recordProb M d ρ q s - eventProb ρ (P q) s|}

/-- The worst-case errors of all finite records for the given list of questions. -/
def recordValues {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (P : Q → Fin a → Matrix I I ℂ) : Set ℝ :=
  {x | ∃ (Y : Type) (fY : Fintype Y),
    letI := fY
    ∃ (M : Y → Matrix I I ℂ) (d : Y → Q → Fin a → ℝ),
      IsRecord M d ∧ x = sSup (eventErrors P M d)}

/-- The infimum of the worst-case error over all finite advance records. -/
def bestError {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (P : Q → Fin a → Matrix I I ℂ) : ℝ :=
  sInf (recordValues P)

/-- One isometric encoding for which each question has accurate projective
readouts on at least r distinct traces. The traces and readouts may depend
on the question, and the total number of traces may exceed r. -/
def HasReadouts {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
    (r : ℕ) (ε : ℝ) (P : Q → Fin a → Matrix I I ℂ) : Prop :=
  ∃ n : ℕ, r ≤ n ∧
    ∃ (B : Type) (fB : Fintype B) (dB : DecidableEq B),
      letI := fB
      letI := dB
      Nonempty B ∧
      ∃ V : Matrix (Fin n → B) I ℂ,
        V.conjTranspose * V = 1 ∧
        ∀ q : Q, ∃ t : Finset (Fin n), r ≤ t.card ∧
          ∀ i ∈ t, ∃ T : Fin a → Matrix B B ℂ,
            IsQuestion T ∧
            ∀ ρ : Matrix I I ℂ, IsPreparation ρ → ∀ s : Finset (Fin a),
              |readProb V ρ i T s - eventProb ρ (P q) s| ≤ ε

/-- The optimal record errors of all admissible finite examples, with no
fixed dimension, list length, or total number of traces. -/
def exampleValues (r a : ℕ) (ε : ℝ) : Set ℝ :=
  {x | ∃ (I Q : Type) (fI : Fintype I) (dI : DecidableEq I),
    letI := fI
    letI := dI
    Nonempty I ∧ Finite Q ∧ Nonempty Q ∧
    ∃ P : Q → Fin a → Matrix I I ℂ,
      (∀ q, IsQuestion (P q)) ∧ HasReadouts r ε P ∧ x = bestError P}

open Finset
open scoped ComplexOrder

section
variable {I Q Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] {a : ℕ}
    {P : Q → Fin a → Matrix I I ℂ} {M : Y → Matrix I I ℂ} {d : Y → Q → Fin a → ℝ}

lemma projection_psd {T : Fin a → Matrix I I ℂ} (h : IsQuestion T) (b : Fin a) :
    (T b).PosSemidef := by
  simpa only [(h.1 b).1, (h.1 b).2] using Matrix.posSemidef_conjTranspose_mul_self (T b)

lemma errors_bdd (hP : ∀ q, IsQuestion (P q)) (hM : IsRecord M d) :
    BddAbove (eventErrors P M d) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, ρ, s, hρ, rfl⟩
  have bounds (f : Fin a → ℝ) (hn : ∀ b, 0 ≤ f b) (ht : ∑ b, f b = 1) :
      0 ≤ ∑ b ∈ s, f b ∧ ∑ b ∈ s, f b ≤ 1 :=
    ⟨sum_nonneg fun b _ => hn b,
     (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun b _ _ => hn b)).trans ht.le⟩
  have hp : 0 ≤ eventProb ρ (P q) s ∧ eventProb ρ (P q) s ≤ 1 :=
    bounds _ (fun b => born_pos hρ.1 (projection_psd (hP q) b)) (born_sum hρ (hP q).2.2)
  have hm : 0 ≤ recordProb M d ρ q s ∧ recordProb M d ρ q s ≤ 1 := by
    apply bounds (fun b => ∑ y, born ρ (M y) * d y q b)
    · exact fun b => sum_nonneg fun y _ =>
        mul_nonneg (born_pos hρ.1 (hM.1 y)) (hM.2.2.1 y q b).1
    · rw [sum_comm]
      simp only [← Finset.mul_sum, hM.2.2.2, mul_one, born_sum hρ hM.2.1]
  rw [abs_le]
  constructor <;> linarith

lemma best_le_record (P : Q → Fin a → Matrix I I ℂ) (hM : IsRecord M d) :
    bestError P ≤ sSup (eventErrors P M d) := by
  refine csInf_le ?_ ⟨Y, inferInstance, M, d, hM, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨Z, fZ, N, e, _, rfl⟩
  apply Real.sSup_nonneg
  rintro _ ⟨q, ρ, s, _, rfl⟩
  exact abs_nonneg _

lemma best_ge_of_witness (ha : 2 ≤ a) (hP : ∀ q, IsQuestion (P q)) (L : ℝ)
    (hw : ∀ (Z : Type) [Fintype Z] (N : Z → Matrix I I ℂ) (e : Z → Q → Fin a → ℝ),
      IsRecord N e → ∃ x ∈ eventErrors P N e, L < x) :
    L ≤ bestError P := by
  obtain ⟨N, e, hN, _⟩ := guessing ha P hP
  refine le_csInf ⟨_, Unit, inferInstance, N, e, hN, rfl⟩ ?_
  rintro _ ⟨Z, fZ, R, g, hR, rfl⟩
  obtain ⟨x, hx, hlt⟩ := hw Z R g hR
  exact hlt.le.trans (le_csSup (errors_bdd hP hR) hx)

end

lemma example_near (r a : ℕ) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ x ∈ exampleValues r a ε, 1 - 1 / (a : ℝ) - γ ≤ x := by
  obtain ⟨I, B, Q, fI, fB, fQ, dI, dB, hI, hB, hQ, V, P, T, σ, hV, _, hPT, _, hread, hbad⟩ :=
    many_traces r a hr ha ε γ hε hγ
  have hP : ∀ q, IsQuestion (P q) := fun q => (hPT q).1
  refine ⟨bestError P, ⟨I, Q, fI, dI, hI, inferInstance, hQ, P, hP, ?_, rfl⟩, ?_⟩
  · refine ⟨r, le_rfl, B, fB, dB, hB, V, hV, fun q => ⟨univ, by simp, ?_⟩⟩
    exact fun i _ => ⟨T q, (hPT q).2, fun ρ hρ s => (hread q i ρ hρ s).le⟩
  · apply best_ge_of_witness ha hP
    intro Y fY M d hM
    obtain ⟨q, b, ρ, hρ, _, _, hlt⟩ := (hbad Y M d hM).2
    exact ⟨_, ⟨q, ρ, {b}, hρ, rfl⟩, hlt⟩

section
variable {I Q : Type} [Fintype I] [DecidableEq I] {a : ℕ}
variable [Fintype Q] [DecidableEq Q] {P : Q → Fin a → Matrix I I ℂ}

/-- Measure a question chosen with uniform weight c and keep its index and answer. -/
def measure (c : ℝ) (P : Q → Fin a → Matrix I I ℂ) (y : Q × Fin a) :=
  c • P y.1 y.2

/-- Report the measured answer on a match and guess uniformly otherwise. -/
def respond (y : Q × Fin a) (q : Q) (b : Fin a) : ℝ :=
  if y.1 = q then (if y.2 = b then 1 else 0) else 1 / (a : ℝ)

lemma valid_record (ha : 2 ≤ a) (hP : ∀ q, IsQuestion (P q))
    {c : ℝ} (hc : 0 < c) (hn : (Fintype.card Q : ℝ) * c = 1) :
    IsRecord (measure c P) respond := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hp : (0 : ℝ) < a := by linarith
  refine ⟨fun y => (projection_psd (hP y.1) y.2).smul hc.le, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [measure, ← Finset.smul_sum, fun q => (hP q).2.2, sum_const,
      card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm c, hn, one_smul]
  · intro y q b
    unfold respond
    split
    · split <;> simp
    · exact ⟨by positivity, (div_le_iff₀ hp).2 (by linarith)⟩
  · intro y q
    by_cases h : y.1 = q <;> simp [respond, h, hp.ne']

lemma record_answer (hP : ∀ q, IsQuestion (P q))
    {c : ℝ} (hn : (Fintype.card Q : ℝ) * c = 1) {ρ : Matrix I I ℂ}
    (hρ : IsPreparation ρ) (q : Q) (b : Fin a) :
    ∑ y, born ρ (measure c P y) * respond y q b =
      c * born ρ (P q b) + (1 - c) * (1 / (a : ℝ)) := by
  have scale (q' : Q) (j : Fin a) :
      born ρ (measure c P (q',j)) = c * born ρ (P q' j) := by
    simp [measure, born, Matrix.trace_smul, Complex.real_smul]
  -- Each question contributes the same baseline, with one correction for the match.
  have row (q' : Q) :
      ∑ j, born ρ (measure c P (q',j)) * respond (q',j) q b =
      c * (1 / (a : ℝ)) + (if q' = q then c * (born ρ (P q b) - 1 / (a : ℝ)) else 0) := by
    by_cases h : q' = q
    · subst q'
      simp [respond, scale]
      ring
    · simp only [respond, h, ite_false, scale, ← Finset.sum_mul, ← Finset.mul_sum,
        born_sum hρ (hP q').2.2, mul_one, add_zero]
  rw [Fintype.sum_prod_type]
  simp only [row, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ite_true, ← mul_assoc, hn]
  ring

/-- Measuring the requested question with probability c removes that fraction of the error. -/
lemma improved_error (ha : 2 ≤ a) (hP : ∀ q, IsQuestion (P q))
    {c : ℝ} (hn : (Fintype.card Q : ℝ) * c = 1) (hc : c ≤ 1)
    (q : Q) {ρ : Matrix I I ℂ} (hρ : IsPreparation ρ) (s : Finset (Fin a)) :
    |recordProb (measure c P) respond ρ q s - eventProb ρ (P q) s| ≤
      (1 - c) * (1 - 1 / (a : ℝ)) := by
  obtain ⟨N, e, hN, he, hg⟩ := guessing ha P hP
  have h1 : N () = 1 := by simpa using hN.2.1
  have hb : born ρ (N ()) = 1 := by simp [h1, born, hρ.2]
  have diff : recordProb (measure c P) respond ρ q s - eventProb ρ (P q) s =
      (1 - c) * (recordProb N e ρ q s - eventProb ρ (P q) s) := by
    simp only [recordProb, record_answer hP hn hρ, sum_add_distrib, ← Finset.mul_sum,
      Fintype.sum_unique, he, hb, one_mul, eventProb]
    ring
  rw [diff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hc)]
  exact mul_le_mul_of_nonneg_left (hg q ρ hρ s) (sub_nonneg.mpr hc)

lemma best_strict [Nonempty Q] (ha : 2 ≤ a) (hP : ∀ q, IsQuestion (P q)) :
    bestError P < 1 - 1 / (a : ℝ) := by
  have ha' : (1 : ℝ) < a := by exact_mod_cast ha
  have hD : 0 < 1 - 1 / (a : ℝ) := by
    rw [sub_pos, div_lt_iff₀ (by linarith : (0 : ℝ) < a)]
    linarith
  let c := (Fintype.card Q : ℝ)⁻¹
  have hq : (1 : ℝ) ≤ Fintype.card Q := by exact_mod_cast Fintype.card_pos (α := Q)
  have hp : (0 : ℝ) < Fintype.card Q := by linarith
  have hc : 0 < c := inv_pos.mpr hp
  have hn : (Fintype.card Q : ℝ) * c = 1 := mul_inv_cancel₀ hp.ne'
  have hc' : c ≤ 1 := inv_le_one_of_one_le₀ hq
  refine (best_le_record P (valid_record ha hP hc hn)).trans_lt ?_
  refine lt_of_le_of_lt (Real.sSup_le ?_ (mul_nonneg (sub_nonneg.mpr hc') hD.le)) ?_
  · rintro _ ⟨q, ρ, s, hρ, rfl⟩
    exact improved_error ha hP hn hc' q hρ s
  · nlinarith [mul_pos hc hD]

end

/-- Corollary cor:sup. The guessing bound is the least upper bound of the
optimal record errors, and every individual example lies strictly below it. -/
theorem traces_supremum (r a : ℕ) (hr : 2 ≤ r) (ha : 2 ≤ a)
    (ε : ℝ) (hε : 0 < ε) :
    IsLUB (exampleValues r a ε) (1 - 1 / (a : ℝ)) ∧
    ∀ x ∈ exampleValues r a ε, x < 1 - 1 / (a : ℝ) := by
  have strict : ∀ x ∈ exampleValues r a ε, x < 1 - 1 / (a : ℝ) := by
    classical
    rintro _ ⟨I, Q, fI, dI, _, fQ, hQ, P, hP, _, rfl⟩
    let _ := Fintype.ofFinite Q
    exact best_strict ha hP
  refine ⟨⟨fun x hx => (strict x hx).le, ?_⟩, strict⟩
  intro U hU
  by_contra! hlt
  obtain ⟨x, hx, hlow⟩ := example_near r a hr ha ε ((1 - 1 / (a : ℝ) - U) / 2)
    hε (by linarith)
  have hu : x ≤ U := hU hx
  linarith

end TracesSupremum
